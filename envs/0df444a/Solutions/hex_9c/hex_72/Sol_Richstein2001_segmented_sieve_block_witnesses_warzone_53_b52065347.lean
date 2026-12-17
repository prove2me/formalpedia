-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065347
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:03.270335+00:00
-- url     : https://prove2.me/submissions/4d19b5e9-b572-4cbf-ac1a-c65a9e3d77f5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065347. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x80738d00105080ec0803703032f78801e0850fb10000dc8414cd4cfc000a08004cf00768080120816b1f000e1c8042bfa6180002080900700d8a4803a28ec60001e4ab29c002a042270003205030c01ec03943400a0094e3c001a02f420011208153b9000e34801e08007d301a640803e080374f003dac80541122ac00880801bc50054fc80560800dd3019820800c917678001c0800137498bd080ae037a9400da0800025260c8084b6968ac4001608004e101c458806c08016b500f8d0808408095f9002148812c0276f0006219586c001e082237f0002908018802b800010080a18d002d60805a0800b150e702480320783c8004835bdf8000459aed0002c080179f000b08802854d5780024082b90f0000c080500817daf0000e0806c418fb8004e08cc0eb000014800ada30b8002a08004070147cc80200804e850053bc805e080008b25858895e8,
  0x8e1fdc003210f3b8001c08009ef0ead8080080800599037e7080460806fd7000cfc80188871cc002404d37c00384566140210080665b0073e4808a02ce48003ab61c6c00060808077000228801edaa294001e02b1d0005478484800540800373774d80804408004cf176f388022080128f00951c80242eacac002a199608004408003050b1fd0801e080909b000c94820aaf684000c601a5540274080dfd50028d4800c0c7fec008c6ea0dc00fa0800c318bfa88802c0800347050f3080540819de1000cb8800a11fa0c002a56694000320800419433a14803c08f6d0d000064801e8df0680016080032b0e637c800808001fd0157fc803a0801b55001698800c080032900762080843847c800260820ab500044c80e416a30c0024080118301a8b481a2800e680020080f26500051880cc0a6c6000040801fff002808804404d8f00040,
  0x6b1004000624ddd8000667291c00060800665002e9080282111a0001e08141d300047480cc0819f21001f5c80081ce76c024c04b49c04ce02217800ea2921fc01321d6690013608012fd122ba480d4080077902df1c800a080024b0658c88006210504000e0800959001d80802e0355a4000c17cc1c004808023950014c4800c73fd64004408003cb027314801645f570000808001af0561a080160802beb000d8c802c0bfcbc003406ec94001208096e50003f0801e080013308e1dc80240809b170010448012080009d0484f880840647a0005a08052150014f4800e05ed500040080052918a5f08012080132d00909c806608000432530e0802a2e185c006c0f9384006c08019930044ac80260ef530009a080139302715c801a0819481001a78807c08002ab0cb79080780e3400062c080076d1ea468801e22e88c000c01afd4001c,
  0xd4b824002408015c50e75c4806c2dcb4c006c087a28b00012c804e38ddc8003c8d85e000500253c000780800377408cd0802209464400a8089e3c500003c800c01e684002a1bbe500006808dc4001e08c21c500007880781d73d800661c3bfc00260800b9b002a80813803cdf0005a02947c002808000d3033f24800c034794006008032cb00369c804e072a080006080060d330f9c80061c9f80002638639c008406205c007c02b44c00380873340018081611d00011c80f40800eb100408c848c1de8b4014c38fa4400602907d4001c5e06ec002008024fb0118dc80b8066a5c000806622c00060805ca70265b88052080015b1401cc803632884800f8080588d0012f8804608919c001e891c300020072ef0000a0800133080028d019a7d003c0802b27012864800608000e3076f988002,
  0x32fa3c00900390b400260dcf6000167d208c00aa08c379700002083ca10deec003001f164003e08e090003a0801223003ccc84ac01de64000c080031d0acbac808208019c70109c8802608016250cf07c80640804937005acc802a080049302652080080800925b278f08042094054000405b44c007a08011ab000eb0801608043690099cc8048080096b0d7c4c801a080629f006220801e0801f75004bdc802a0803401010010803a03186c000c3cd9ec0006080282100f5888078286bd80006081b08b0005348060080006b080018511d475015e0804ec103db80816c0800b93001908806208adcdb0000ac8058081855f00012c812e106d0802d0d92c08001c0800053080009504b00102d203625c006416905c001a08000c708001a3029ba1002a08014b7386fe4800a080022d0f7b48801808045a3004de8800e08003b9004b1c802408005d50052248036673da80004061a10001e1f9e540024,
  0x811767002a88846604017c00320b9a98004c053f70001402e29800460802fc30094d4807205b1b800086c45e80064025e6000300495c00014085f3e1000028800404b330005608951c001808054a902a86c80f0080132d0044b4814e080064d380e38803608013431e60fc801a08027d1085708804c0800b037908008024080013d080021d0c2cb9004a087ecb900001c80040804dcf001bfc8002080083f0b7bd8807c2078a00042080e5930001a480800800b65057efc80400804ce100b334804e08001b1324d808168080a04f004830862408000251aaac8800808000df01731880120801813001e7c807063e304002c08183bb00090480101ef21c006e08001f3028a00803601e1fc0012083f1eb00011080600808e730085d08016043404000c1f710c00067e9420007a08001c108002950085ad0054082904005a0e9b30003a0814ed5000ef48024080008b01c86c802001ed840064,
  0xc3fbc035408005a700717480b81cbf6c021e080014b92c480806408107f9002e688044080189b007d908018080004f129500800a080a3b7000d2c8006080038b0139e0802a08226bd00099c8044ae5aa400420800c5b00598080220800b1100147c8098080037300dd2c8034143844002a0802fab029d90806838cd8001a80800bb9061ef080a80529e0021c0306d8040e0811d4f003a44802009c903700001480540800151014b648018080b82b007ff4802e080013908001991caa19004a0802db3008b848024067ae400880800209080044f010cd500540a5d4400060807d9f000258805c0c3ec0001e080312d089f2c8046080015b0fd4b880325a5c7400300812c95001874802208e9a6d000030800601bbac000e0cfbc80012080016108001cd02c7ed00482a7c34000a0800ac1004e0080800803fbf00070080061c4aa402e0080023bb1e8bc801a080036d009100802208082f100033c802694ed1000820806a67000eac810a,
  0x800511c0a6848072274f18006425b4500008080001f080017b1ca561006c06e578001e150e3c0630081008d002eb4800408009e305ce44809c10c1640014080492b000c4c80223683400078080bef3004350803208137b90018bc80ca080166d00142880020800fad00d72480060803145000778802803820800360802d9d045abc80260800617076340819808000830759b0802a08002330424648054044bfc00460b9058006c08000f1080024103d891000603897c00486ae924004808022b7000da48012080092500d0208090080001f08004b10cdbc101be08030c700dffc8108a6f4ec003c0da4ac0004080894500077480720d69b00062080003b2908c48034092e36b00000c8038080ac4f0007ac8088080cc1d006624801e036828001e01be640024063a7400a802232c00780921b4014a08870dd00009081561172f4000201dfe000163900b40026081d66b000458814a,
  0x802e370020ac808c08002770800623008f6d001e080011901f690802801992000a8b5d790006c6808c8000c08006b9002b2080bc0800e5d02ec788406080204700cb7c8018080391d0034d48002050af800b8080841100121880600f2bc8001a692a1c000c59800c001608441170000c083620805f3b00a6548034080152500a11c803c055d040050082d7bb000134803a080118d074838809e08001c108002830084f500de080063d053e3080220a9880100000c803091485c0026130f600012081fe3b00092c8028080029508002c502b16500060800c770053a08018080161b07a61080600804f67001110807e07c61404c208001c900b910801a0812bd100065c803abac078000209cb2c00d008016250150fc80123177c0006e0807af900800c801608001df0800371015fa9007804d628003234ee0c004608033410287288008080017508004d500b339002a021dfc001c06de0c00320800b930014c8800c08001c1199ac08012,
  0x801f0102951880280800cb90c8898800e04a51c004608001e708001eb008e21000608029870006cc803c2614d4009e080010108002bd0212e1002208002e30d3d04805c03f454000a08002a5005a3080b40cff1800e604f88c0226080014b593430805ac1523400060812dc1000e10803c672f78004a0800e71032df4832a0800137032830809a0802d1f028d7c802a086799f0000788096d2396c001208000b508002a102a049016aa3ff8400047b30fc0038080214f01822c8078080b70500132480a80805e2100556c805a94bf680052080052706dc2c803e0814fef000da880240bfe30001005d3300024080088300ceb8805a08007e1002ae48018080337f0018fc80b408000d308002830a8f6d004a573cb80016085e10900003c80360801471045b10809c080032901f6f8805a0805a1f00d5fc8122080062f93062081bc08018d100c688820e0801cb5030e1c8026080065b63c8c080100800a7500b3a080240802ddf0008e880088b04f80022,
  0x4a8a00028064350002c3656f8000c0e9f20005208008f5199404801e0801777002880827e86270c000408005cf536ba484ac08005ab00367480fa080006d08004c703c4b100200802d49002e7080781b0e000048080148d14a3b08012080045504d27c800a08000d308001850148c9009809fe3800040800175020400801a12cb14005e865950002a08210eb00099c80680802bf30a439c815a06358801940921dcf000010809409674ad000018812805a4480004129e10000608025f90ca9ec805c08002ab00eb648016080bfad0004e0803e0483ec005a080625100a990803a06edcc001a0807c190009f880043ab84000065adbe400900800af346838480440800269018a4c8214080002513a9c481aa081254700417080c22bb7e4000c29dadc0078080260f00308c80400811ce900258c80aa0800dc700179081da08ca921000044801e08000d3058dc08186b6ea4400482f702c0006,
  0x80094d0093e4808a08207530012a8805c0800869305a20801609c7ae300000c800c85f3ec005a080bcd5000eb880300800137091f38805c080026908a73080ae0801a691b20cc82f8187ee401760a9ffe1000008804201dc7400640da7840054080028d08005930058ed0006423a980054046ad0000c0800e172e2df88038037d4800160800815002f4c80622d93f8010c01d0a002160aa7c6700000c81a07aed14002410db7c002e35d9f0009080e5900006ca2e34005c0fed2c000c0817317000a1c801e0827afd0002d881140801c2b0045b080761a8dac00b0081a5930000ac803a0801a510787b08362081725b00252480ba365ca80010080049d0083b8801e07cac400b408000710c015c803608034570773b8804a05e5f4009c088c7a90000f480040801bef001bfc80546308ac004e081285d0002d0806e08018b3258e7480720801c3d004990809408cf32900001880d4,
  0x2122d4000612ab300038088bb790000a0804e081070f0001c480c0c4d86c004e0df70800a008030590576a880660800fd101f3748018022884001208006d905050880020801faf00b4d4810008377b3000294801e080051b0085988018047688003c082eab9000060805678ccc400be08003d1061d288068203d0801800800eb90ff06882a00805c090002f882da0800067080011921bde5004a080116f00856080f60800b5d08a494802a83b360012c0fd97800fc08008151c6cd080b2080011b0ffabc801238a798002c0800fa3006a10802216be4c000c17b2cc003208023c90149b0800a03537c001801a54400120b6268009c0805c75000f3080180cc72000060a2f0af00000c801e045828003208012b9002cbc800a08039af0025e0802408007d305a2b8802408014bd0dd31080681da70002ca08003fd01e224807003681c00c608009890d5900801a02df5c0010,
  0x83de4004208edd0007a080010d041294801e0801b5911ddc080280800edb02a03080720801357008b8c802c29dbec00061a55980006187b44008ad4fee8043e26182c006c08015c10028c4801c13284c00140984f4003a080621700ca20801808285530008d08012026dcc00360800c9d01afa08044080bbc900038880420805dd70009a483d006d1ac00380801b3710555480340802db3000a5c801e080245f0007e080140803bc3000688806c08002ab0060e0802806f2700048080038b02f70080024dd4cc004208000dfa991d8801e08004fd005834807c043f1400060807e7d014d4880260b8b5c0052080d597000348802a01b8040014080040f32429c808a0299c800de07a78c00be080014b014e808120081c14b0003c0800c6749e80042050f0400f20811aaf00014082ac08004e10b0228835a03ff8c001008037c9000f0c802a0800cb51046408012,
  0x1867b0000ca036380018083670f0001f88036080008308001cd02610d001e0800ed528ef00810e08001010222b4839808002330189a482d40808cc5007a7c803ed14af00010080033d17f250805004e9d00028080061f2d9d80800e080d933000df4801e08013f3025a38800a052074004e2e3278003809696800100800043080023303d57900246b1a2000aa1f043c00189548fc00600600a40082080007f08001610fd45901160b303c0006096c7b700002080300801fa5001b40806c503818000a0800aab0fb00480d4c62a7c000c08047dd0003bc8024287e54004802c384004807c994000408001d306d31480500801f4b0e904480220802f0505964081b8080143b00161080ee38a1440186080fdc90004388126080138b00885c80900e8c8c03b013e1940042087e4810000e8802a25619c001c09cfe4003202ba18002407cfa000400802c930048608036,
  0x144bc4004408004090a992480100e70e40002081b38300109080400cb3100006b5647c001208003e50044a0805c080550700a7f8800a0800e6b226884800c09f3aa700000c8074c285a4007c09546c002a080024b007c0882880801ba70016c88044080031d005b908018080033506bd40806402bd8800301012c80264c563d00008029d40002a085ceeb00004c800601a360008a09055dd00001c80a6080052f058680828803f5d000f60805ced002ed4801e3dd6e8002c080014b11e510801e08665e1000074806a080004708000490fefa1000e08027a70010b480423968c00036040b940028080262702c10c81a00803b39018aac8036039a280042104c5c00a20800e870fa0f08054081242d00018880121e5a94001e08005e7020668801c080003d080009d5c1ed1004a22956400ba0803445000e3880ae13b00401da3f7838000625d9bc004608037010601208018,
  0x8002a102d888804808008c30140888014b0c4b0006c084915f0000f8800c0800b2d02ffc0815c5920280016020d8400420800407006018800c08626db0000c0803809986310000108072068e1c00889fe5bc003c8bec0c007a08001a504e070808207e50400662a55e000380838f000d608002e300564c81b002415c02580811d53000aa481b2159310002e0238a4004a080ab4d0005608024020c08011e0800ef9001914813a08005ad0109e881140802029000c808004080016f00c108801804a508002408010af024c008026bde9d4002e083fd990000a88068080377f003e1880880d6f08000e080033b07658c80c6080039702c0b0801c43ba38001e234c84006e0800a31003680800c20bc2800180812dd3000718803a17ca5400605be71400240801a69004d6480360815493000570802c08077b9001d78814a080c029000bec83d0081d83900009c8024,
  0x80405d000430801e0dfc1c004e01b9b8004808196390003b8800ad8dfd4004e0801a2d005e38800808092f300896880520c25ec001472ed7c0040080276d03890480127adc18001e082ac4025e0818d9d001440802a300cb40014080a3fd001c0c801e080e9150007a8803020e208000c0801dd700997080360800b5116b5bc806c080097700185c800608016090421c0801e08193b500028c818c080064700e55481f008312c500021c817c0800823014384802207bdb00024087c145000168800212991400f608066610003b8804808022250006b8805e3354fc0012117798006008005770233b8803807b32800dc081485d00234080320802b3d0005d480540be059300000480d8051134003a0808ec7003810805604e8d401ec08ccbc000a080015d1cd838807203aeb40018080281f003bf481a446a48400b60f9b500102080b6630025fc82ac08006fb004cac8136,
  0x8a66af000024802a080011908001cf0b2201006808139670006b0800a02b074006c0804ac301a5d480440801181414a24800a0804c610069788014080006104d080801608000c506bd24803e08001d300e6388010080ad81004f38801e41193c02a608001a500bfd0802c08012730606688082b52b04003201da5001b008008a503dff0829241681401a608005172d0fe080aeb1d4a4002a0342b0004e646e4c002808c5b4900002480324898e0000a01bb4c007a57a558006408778630000f080200800c5b00c4f0802e082150f00033c8032080043f06ba70800c080189b0fbba88016081b94008402d5c4009c0801a7d001554805408011a5000d74801807d61c005a6aa1c00020080050b03bd80806c1f41e801cc2000007734550805428de9800420823de90005f481fe084a201000468853487bb80000203fc04000c0826e750002b480780802c59000bbc8004080096b00e58c800e,
  0x800029127b60800e085af7f000034800c08004c7012764800a080014b138918805c671720002e08029a100a92c807e0800409006a08801208002a10143dc801a0805da90003b0809a080119b02016c82ee552ea00230080259701790080123648f400120c8248007008001e7080025f0093a9000c0800bdd829140800c1badb800060801b31000a14808604b35001180803f79039d2080180e0e50028a0890e4100010c801030ab3c002619f7f0003c080a7fb0017d880420800577c737fc802e080068500a60880620800d030732a480280820f09000114809e08068ff012778804045220802fc0804133000e50804608140930003cc80180bcbbc005015508400300800529c819dc805208025f90adfd080022683f4009c0269bc007c15782400327e62c8001c080017f01ce608056031d9c02521523f003d208017f501cebc800a34942800080800b6500503880ac08011d7032550804e,
  0x96e9c000a18132000200825b05000c2083460823437000a14811011aa3c02dc08000f101f49c803a0800b1b2869f88020457138000a939f6c003608004a901cab8805408008e18ab9a080f22eae5400060800223080025104dad100580f3cc0000c080ab9d000168803008015d7001e48806e08002dd22151c803c1cd68400040802291068b5c80c60808e7500096080f00800097080021d18678100aa5c04f4001e0800371004b50805e0806809005994801804a52c002ca4d52c002e08009f7141570800211dd0c007c0daea4003608005cb541ae8800c0800455530610800e65645c005a07eb00005a08008bd01840481b4c10f5c00d208005b3004740802a0801741000bac81100ce09c00d018093c042c08001af2ab4e480140916cc000c25e82c001e08080cb000788803c08001cf007a60801e05cd0400f008015bb0045d4802408061c7000f34802a0800313008ae88004,
  0x1fb6fc001208000a308002770f4f81002409dd580030019ea800805caff800280804937000438806c0800ffd3034b0800210a5cc005208ef677000018805c0803a8704ba30804e0801af3000f34800608016330c5c1880343fffc0006e0b5f040076355ed800ae08013190494dc80c62b8db0003036e55001aa02e6a4018c0801727186e4c850a767eb0002c13a798006019cc88003a080015d035d6c8050027944002a080006d0306b0800a0800a8b003d2c8008080ee4f00397c805408001f70800209010805002a0837ab7000350806c080033d5b43d8801e081186d001124801008097a500701480f2c127a8001c0ab6c0004a08006110dfdb4800608011ab007060800c0808b07003d188028082c573000078804432f950007c090cf4900004880060551dc009227a5b80024080b9f9000140801e064fdc01200bc2fc01060ab1080068080011500f51880ba,
  0x803bcb000db48394080158f002f6480380800aed03d2d48582080016700c710803a08687400380822433000464805408003fb1c647480640800e6b0e523c80a4080149f042b9c802a08049e100134080186dd2d000040810a0f0001f8800c08016ed052fb0801e052b5400180800925056574803808606e500013c80221b0c90002408047a5030ca88042506004003205f6e000640d4b98001e080025f08002bd013ac5000e1000083041c00801809d090000c083b8cd000398809a08121cd0000cc8074080033522b10480640806109009dbc800e0803c8502052880060645640018210b54007685f9b0009c0802a4f04b978803612095400bc0809e3300afb483cc34181c041a080a2310002788006aa8a44005233907800bca8e6800022276b34003c080026908006f700bd85002011bd8400400a64c400061a6b68004a08021af003bbc81000800dc70029ac801208058d3027e40804e,
  0xf3c10001e0abbfc00960800223aa9908803c02e930004603a5cc000e9e3c18000c08006b90238d0808808001994f92008012083709300009c8024080003d04b894804456216c004808014bd00412c8010034314001808009770223148042080015d2e24f8808408005ab02c9a080303c8ac0006c25d5980054080a4ff002f4080846349c805f0085b28008a19c7bc0070147414002408033250088a4808a08018c70fe7d8801e08416a500006c806025239c000e0801ec1158950805a0800d79001e7c80105ad704001e0808a5f002ca080068e0cec004e083e6650004988054081890d0003f0800608011d70cd34480420800a611ad780804208204a70003fc8002089e249000038801e0803f65008cbc802408062d500419c805e080017b0174d880a80847323000168806e080071f0030d4800c0a0b9400240800527017f2c80101af55c000e0803b210007f080220809d9700027c80b0,
  0xe6df00236035ec4000a08021f5000990806c085e279000048815c08000e5165a808426050e5c00780802c9300273c800808026c9001e14801e020008000a08114c50029f4800808a88400400800233064eb48080063c040036554698003c09d31cb000010804e01a1f4001e08002837ccbc880420711ac004c12ae8400260800b93349c1080480802a250372e080100803ebd00168080504c05e000a8038d50018aa036a4002a080047f01b318824008009a303bda8804a08000710436cc802484c704003c08046b10312a4801c100704000c13158c006c501f3c000608004c70298e08056332df4003c08019b5000adc806608012af00961080300507d000180802135000760801c08010af2e7358802640cb1c004e02bd8001680801f8500101081d808000c108001f7159f01022a019ae4033002e414001c08098c300489c802008002575e00248012,
  0x34ec401c028799400300800029080032b0724d50008216f14000419782c009e2775b8009608008e1073154801c08009351eecac80665031d8002a08004250097d4804e10a1a8003e9029fc011a0805491002458829a08010af524054803c081714100033484440804513001d84803a080086997d1f08018040080002408000c7027ee8804a08006df002ac4802854249c004e0800dc70030a880bc08005c936344080220861fc000e08031c70600a0800a0893a5100005480028a1f88005208021b5034ee48096153798000253e99c004608fe10b000018801206915c0056080032900d4c8805208028bd0157d4804e0801ab9003c1880aa080026907c46c810e080055d018f588010081acb7000108806e08581a500002c801e053bd0006a080de9700012c80120846601000108800208471e30001cc801609c355b00001880b4089145d000060802608005e7478a24800a080e7cd0003c08048665f100150,
  0xdc2bc02dc0805e0700073c8042028d38003408010a5068880800e091de5f000044801008005d139842480300800209a60b3c8006080009d422b6880080835111000098806c46019000760fc2ac0060080122b0020dc805008006f770884480221a802000200801c81005aa080040965c4d00001880060800e9503f3cc80327c9b8800280800509016698805a19295400e4080106900c48c80aa08004d5040eb8834c08004e107f950858408009c70022b880060801c4f0dde648058a0b894000e08004553a6a30800a072abc00120e92c8006e094cb400120801a110073d88048027268001608411b900036c805a08036bb000eb880260800503d1cc0c802a0812d19001f48805808006a1325fc880440caab000461ac724000c25164c002a0801feb004248800c0802d4d000d80806216d074002412a09c002e086b069000048804213acf4000e029a38006a049ee400a4,
  0x84305500012c80960808e73000258802a08198d300033c8026728a08004070d71800d205bca403c6139818000e081095b001f3c802ec127800026025d54003607fa68000a1eff0c001404588c006c080009508002690f63ed01e402f73c03960808f1d001d40801e0804f67038d0c80265f1298001c080003d080018508c4010018049fb0000c0806ae7004bd880080b0948007808001190b613880120921fff000014804e28be180004080156705955080b40386880020080002f08001250bca09003605bbec0046032c700050080150507d710805408001c900e3788010b74458002c0478f0000633dacc00240209d400b2026c8800a8081c445000ac8803004e52800362ce92c000c08000c50185ac8044169b2c002a042f08006406f000010a08006fb0f0a3c81260802275000c2080d0ca7a0002300f99e0013e,
  0x80083f023424800c082924f0007d4800c0804135001a4c801a08050fb004fd8803608003fb0045d4805409599c01c6080a5290004f8800608011ab24252c802008000a708001cf040a25000408087710006b480600801073003354802a27d7a00038080136d00a7f0802e08002513853d48090080038f00d4348020080085107dbf4803c080094f0efbb4800a08017090d2348800208028c10aa20c804e080277702edd8801c1c9bf00020080d58b000f508030325db0000cc20d580028080144d000f78801808086cf00802880c2082e97b00004c81bc080110b01d96c80660e33b001f808003ad15fe20845616fb6400ca044ca0000c36b448001a080006d09d83480100a0e78100000c801a0800653006a40802a080681701565c801c04ff74004e080023b03265880723e5734000806d4fc00040800da3018e64800808002810e35f480340800d81003b64803c08005ab0b3c94800853c95c001008016b500c3e4800c0802573000b048078,
  0x95b700040a4bbf0007e0802b3f001fd4801a01c0c000cc48b1f800400277f800140804f2502aa00804008008dd7bbe8080120804dfb000a14803208756e90001b88012089fdaf000094806008009710084ac80061661d8000c28b730006c7a834800580800d0f1586e880b002eee804140801e4f0089e082b20801fb50017b481680800419013a0c8034080b3770040ec805008000d308002810196cd00e40a951400166c129000305dbaf000200801a7d101cb0800c0751a80064080392f00f1b080127579d4000e08001cd741d90804e05744c001608009e3116e98801208000897660d48048080010f19086c80080801147000e0c802e0196f80036080013d080067900fcfd000c1e992400080809c4d004054801c081619b00099c802084c724002e080006108005cf027de100069ddf94002451f2ac0030080077900393c812cceaa74020c0801e2f000cd485ce02e260002a,
  0x804393006b5c80060858a270000288016c310740002081aff5001df8800a0801c2d1a0904802606755800288a73c8005616313c00240800ddb016c1c802e08049e7019ed880360e9e2c00e00859bc900004480160803a2700ea60802649e424005a08004c764a860803c0804d95002158803664f7d40066080abc1000a308496080390105f43c800e080047f00d528802a01af3c00b40804e1900b06c815a08124090035e880e60288ac006c76fa54001653a408004a08008e1001fac800a0800859800a0080cc08080ff000c78800c08001eb08002a502de11001401af1800706b14c8001e0800d038593ec8044080e4eb000d0c807c08012fd04971c80620807de9008cf8803a080c8f9002094807a080283100206080584906b0051808013c3048e8081ae0801e4900b01c809602d498000e022d74001e0806727007460807001be4000180800d8b03acb080060ed86400480801541004ee48002,
  0x8015c5001ed4801e03a9e8002a025c24002808020ff0282e480c8080021d0ff62c80eec09bb8007408191150000b0820824c720035c0807ba100021883121d7af4003008000f10c9fdc80660800c894180e8803642227c004c08008db00fdd4802a080183502c7c080269029b4000a08001070794a0806208041ef048c94802e080055d051240801802b0b0003c0802f51004c08803c06cea000a202fae40036089b500006055f14002c5c13ac00420803ec5001bf8801e0846b070000648084084273f00005c80825dfcc00048043290001808003df008b80801408029d5001c8880480804c55005848803008ff080064080113923c16081bc080b2d3001758851c0847e030004b08012080017b08006cd00a0d500140802e570103348078045304002e0805a1f001e1882f41dc8b000621d2db400040eb29c0020089c0c002408001610b674c8028080b61b000744802c,
  0x8008ef84a9c0802e031a4c0032b68280003c19b0b8003c08015650608b0807c08001a300adb8801a03c76c003026e12c004208b442d000080801e0800db726593c8046444ac8001808020ef0359b8809210079c00c408139270006cc819e034fe000260801b3b001514802e080df090001f8807208002230cd86c803c0804847018b1c81861ece1003320475cc0048d457a400060806a2b00a21080240802dd301d078805808031990105488044080469d006b30801e1e88cc002a084320d0000808064080a31f000648800208fb34004e01bb68011e606dec036208003a900e558801004e9a800203371480016080046906d8b4800801b064000662c590001e08162c50000bc803c080095900196c80040801091028bfc80380800d55007ad480220800593055e0080060801bf7009f0c802c9f42bc000a08000bf024c188006099263b00000c801e08013ff0033c0806e,
  0x80315d061274801808003298acfac8004c84d8c0006a5a5a8006008003550a309880120baeac0018080b31d000444800608003c758b52880420784d4000813cd2c01060323b801a00804f8702208881b64e2f54008208004e139076880740a3c3000222a4fd400d808009f501fb548284081a98f0004cc8090086054b0000a4816e6a6168002262a48c004e0816589000258800c0433e000f003dc80000c08c56cb000018808603d21c000a0c42a800205c4338006625172c002a067c18004c080095f043350800c32329800a20201240006085019d00007881340c9980003408000df95422881260800a392f069481640808d010001f48036080708d000958806c14174000100802969003120801805f5b000f00800305004ad0801e029c94013808068d100e87480440800e3b0824548280079ac402a66553b00068,
  0x805cf9000cb4804228f188000e2932dc004c01eda4000c1f764c00441c499c000a036c00002c08003b30e3bd8802a0daaec001e07ac98003a080027700dbcc801e08031b100c5e8804e0800ae70142bc813805ac5400320801cf300663880e256154c02a83ff0040078a1a1c40036086f6800700800cb96ff7c88008083ed5b0000b8806a0801a2f023f3480180800b29003ce4803e06ab68002e080047fac31048140030994000a08005b3008d1880fe08011ab005e1c80640801337002154801a587d70008e080619d003894801a081bbb7000160843e6de56c0234086529900013480060802ccf0089b08058080152500eac08012b1df8c00300d03bc0018080015b19edd4802acee6f8006008008c300868880bc02b40000de08001af038a7c800a042db000620800de500182c806420f58c002a08079b10035708018d946a0001a,
  0x801a351650b8801c19bfc000260800c310027ec801e3765b8001c080001f08000c1138001005404cb78012208000b305cc2c809429bf44025a08012c118234881c8080bcb9000b9881140d918000ea4e815c00fc02df6400ee655ea8005075d288000a0daed400022134a0005a94fe440036143e0000280800685737e508026061da4007053667c0012027ae0000c0717d80006080015d02d834803c08002a1005eec81b208004bd0378e080b8683d300036080ade7001f44804804767c00ec0800097080028103a96d00700cb61c003c01c1dc034a080046300743080cc081049900071880180813f55000d8880ee08026c30085d4800e080427d023dd0811408a2f7f0000c8815c19ccf0000a85ea14005c0800581b509b4803a080078b01a1f080060a2c0c004e080496d00efb880e408000d307eae0c2c008002d70111e0802e0801e950c7344800c,
  0x7c5140005a080a54300524c806a06fb58008a02481c00fe08011a5009458832882c008003c035ca000f8080421f0012d0801804dd400424086acf900004880064a91840002053318002208004ff060aec8092d7848000280802b4b01725080da080191b0051dc800c800584007008003c70186e4801ea03a28006e0800d79003efc801238d53800340271200024082ee0d000108804202f46c001a0800b230042e080220803e0906173480240800d030552e4803208003cb0d561080363bb894003076fe1400160801b25002448800e080217d07333c8070080002f09d1ac80129fd4880072391344017c4f14f4065408002ddb559a48196080067f3aea98803604230c0074080a1c30003c4801e080f4030000e8806a22a28c0012080064900642080240800161080020b018349002a0a1ff4005005b2d400160800b6f0019988014286c90000c,
  0xda4f00032085bd400a608013bb00840082d01003e002b80800eef001b30846808030fb007f20800c08000bf08001190415c900140604a00018080715d001070801802ee80002e080050904b114800808298750001dc801008001b11ec18c800e0800907076ce880340802f81001830801a08085b70001cc801e08000490fe600802a0800cf7002294803008008590ac1d480b20800f250b63b8803808b6d31000038800608004fd0145b4803608004b1043900804c0800a310064c880180267a8001208068ed00222c801443d1c401c008478eb0000b48098086835900013480841831dc0006080616f006b08801e4711fc001e08002e30093d082e6094018500000c846a037070003a091e9c002a5a1bd8001e080103d023cdc8024080cd6300036c8002080142107a4408058080033705ea7080181443600008072650001808009e31e8c2080100800b29043080803208002870c72f4801208000e91ae4c880100800199080022300b2f9008c,
  0x14cfc80016069dd40018080032908005cf0060250050080490d00074c8006080f4a3005960801205b8440018150ee4003c0802ce90006448012085a58900005080128349f40018a6d02c004cb70324000208016db000a0080305657e0002e08004cd325bb4804202d3c0003208034f10015a4805215a278005c0800cbb0fcb0080ea0800fa3009ea480ac0198fc000811429c00360800a7b39cb388060083243700026880ac0800e870f654080840f5ef801fe080001f08002650a3ced00ba080023971bdb8845202360c00f6080031d004fd88046080222b00d6ec801408019ed1588e48076c59f58001e080103f3d0ee480ecba1d74000613d698004e28e16c00ca0dd928000e08003e53d3f0c80760809a250015c08038091b50003424d5d80008080013d068468809c0360a000280808eeb004d70802c08022b70044d88028080052f005358801e080658f001584801e,
  0x80011901f558804c08043cf006ea082480818f000ee082f8f90000cc80747d3f74002a080080f0032c8805e0812f97000174801a1353580120046a680004024d80000878c17000cc0803d1f048f28800a546c9c00367993c8000e090d9e100003480e2080098f4cdef8800c08127d30001e0800e08001c9013e8c807605c6280444913bf000420800a6f008ebc806e4fff1000fa06912c004a030938002e084899b00003c808608032c9001580801005ffa00242195844000c032f3c007c0800355319434809008000650399fc8014080241900e21c80186c5a1400340808a6d00045c806e0809dc3005c50803c080010102d2388006080c24b0060f480220800713b98758806e08004a939149c80040801d890048b4802c402ebc002e04be7000d80800af14f980082c4c4f78800060800fd9004eb485640fd6d4003e08059f500377880dc05bef00044,
  0x80044301b99881903615d8007e08004d501c7dc814a080c9eb000438806e764a9400d03db2f4001e081d34b000660801a0e16dc0028080dfab001f5c801a076b8800640802e010751208080080018d060da0827aae75b400140800ed1655b34801c08016751aeb54803e08001910800373031e510028240840007a0800c4163afac8058089a3190000548014744a1c002a0800ac10032e0804c08026830052f881e80805e57000298804897b6e8001c2352f000860203fc00280e8d7c004435ca6400040800455016584800e2761d800820800a5798b3748056b164d8002802ea58003c03cf3000ec068fd8003c08789e30000a080460b63dc0138c0a0740014080c6590001ac8010024474006e0801d95035d8080040800c5f0ad2f8807e0809a610022448060080214900a464804a086050500008880dc0800e6b03249083088e97e0009408005ad5d50288020,
  0x2063d0002c08078790004a880fa080521500309c834468872c002e05e74000500800233006860800a0800377097af48108033bdc00381e7814008208018df213e2882701483c8008c080a4590010108006042cac009635c938003a08075b500213c8036917c280066080c70d0001748008080340f00320c806602543000460800e2100471c801801f0bc00060805fcf023b3880eaa96e84000e35aa28003c049ea0001e798284006c03d39c010666d20003200803e0900134081320891d0f0000d4807e7440200330080159b003200803a3be68c0036081f3b10011a08012024aa4000c0244a4002411b8b400360871c9500009080260f29cc00581e75cc008c0324f4006408a8e750000cc802c65687c0006041a1000280803e29000420804803147000120a16e2700000c804205ccb80050,
  0x81cd2d0009d8806e080223100341c80660888b97000040800a1232dc0080080298700f244816202bec80274080554f01dd00818c83af78014a08776ed000054802a100000d08002a51419010014080975d00bc9880760803cb5002004804a325c18006a03cd1402e80da574001408068e1001e2c803a08007610333d880260cd438b0000048016080013304092080024050f4000c87c1dc00121a65a00030080457f030700800c399218013c087c6d5000090803691de8c009e0363580472bc3fc4010446fc240024526b44006a0800d3f1467c0800208005ad01fc94800a0800ac1044ec88014080127d038c8080285a8a3000d40803f41000d7880e205850c004a0808e7900c4f0805e0d87bc0032080127903edd080340803109012c78800201f564008408d3f07000074821607a570000403dd280002080004f9f92bc80b802856c001802c634002a,
  0x8058030014cc804647d708000e22e934001cc6717c005002f65c001e080060d007b98801c080017f180f90803c02bc98000c08018fd1224608002080b599001d2c801001ad6c000c01ec6c000e146438004208005994502cc8046080062b011058803608211d50003b4803c08470b70004a4803c0800463085a9480440807aed0003dc80be0cdd88024008006173b857881a40fac50004208039a10003e4807417a9bc04ea080011902a810802c699fe8006c08008830096a0806c080095500312880063b53f4004e08006b900c2208024080e0b7000ea8802208618400084a720c0036472d08004e2d3b2c000a0481380008080047f0800655003ae9006c4b4b8000280801079084db0804803462000141b5a58005403dd90002208112b7000174803808077e100f01c806a0800241080031d00e179000825a8a80024080004f080006b7107d100b46536d80010,
  0x80044926dc0c80a464d194006a3c447000501e3e30003a080d783006dbc800c08096d100d50c8030c829bc00a2080051701f8608002182774002811613c0048023184000e193ba000e20818cfb000c24806207a52800c0086f2d5000068838e20fc1c01a008000bf08000c10b67ed00d6052050002c0806a9300069880400800647030eb880660801e0b004b0c8032081a993000308803608005bf0c47bc806a080037700712880420800295006cfc80540e5be4001209b478007808046130341b8803e0800abd02b5a4801808016090100dc803608024c5015f10801c575c88008008037d50008c88034080085f0022b08032080033b00463c80400800373012f5480ce08000b508002810ae0b100040800f6b002478807208321290004a480a208001c91874a080d40801343357248833c08017a5140c80804e03ea74007c02e7c400200802e2d033afc8028080b4670091d48006193890002c08024bb00479880ea,
  0x38b824003608001cd1d898080300800935031560802a1d48340002080e159005ff88060175318001e0800bb7001e64802808007370454d4804e2fc22001280806ffd000c10800a2bc2cc001208025130006d8805c0819c250010a08028089a163000030819a03bdf4036013f544012c03f9ec017408387f10001f480360801597000c50802208031c700143480360804b07018f00802a0445a4003009ceabb00000c80120b94d800140eec000040081cfa300018080080800313297ad082c408412e10000c8801c08004e10234f080365d07bc001eb678e8001e08009d9bd53ac80b6082c825000620800608068d700058c802808016330051cc80540805441002acc80240e8ecc001e0800ffd02f5f8805009e278015686f23c019250c13800c405f0a0000c583fc800ba2da0ec0144507d7400da0800eed008ea88016978a1400140809f73000c2c801c,
  0x32b338002c80dda0000a0b8a94001a49e8c8004808271f30000e8800a080011b08001e7010a4d000816745c003c5a7c24006c5fda9400f6027788002e2b7a3c044c027c7c00780cf4f4002208000c5307440801a1f570c0040045e64024008027af001a04809e047530001803aa600016080015d00cc6c825808003292a108c80080757ac00666fc15800ae2901dc000a080106905c20880383ca5b800040814a1300030080200827e8d000140800c081aa73000368801c3a2e1000c65ae334000e0a3e9e7000008802a082904d00010c804c0803167023f648008080040701b61480c4ceb164021208013af01d32083f0080568f00ee40800a08032a700381c809c05097c004a9b5f600148080033d06ccf0800c0812ed70021d88020080014b016f48805808000ef05fb988026321e3c000c086cb2d00005c810e080c313000308802e,
  0xa4b1e00012080ae4d0001c480220801f67000b8880140832b670000d0804675bae40032045520005893a1700048026a60003c134d4800140809a910002c0803008004c1010d60802808005b3030570809608002dd0bb92c80320b2e80001608023f908754c801e08043570031c883aa0800b6f006284852817f32c00e80803029079584801209df80000807c99000700f9150000202753c00420b60980024069d4000460800b6500d4dc801e08182530005888024769cb000200a4ebed000010802a273c44009a0802ff901fc388036019d94005008009c701595c800c1a50c401960975180168645168012e08085a90018648070021dbc00140684ec004c081ef1f00102c80081c4794004c08002d7052cbc837e081fd7700019881561903d40158081afed000124800a2d32e800366390b4000e0826cdd000d10801c,
  0x2adbe8004008022b706940880803e6a980058080023901ae38800218c004001608091c9000c7880385e97d8002a08116fb0002bc8022080000d080010719a101004a08005c93b597c8024080161b00998c80940806c05000c9c801a8fee2800480806d7f013bc8801e548ddc00960800c7309f290807203f4fc04680242e403fc0e86cc002409f364003602b3d0003008123e9000d708016080125f0027548038019b14000408dd863000054801a07a1b8009c06f200000a080061f842634804a084e74f000188800c093940006408005cf0065b8803c173400003008000df0a07a08078080245f000810805408046df0023b8802408000b5022bc0803c08053ff0012188042080014b02ffac812c2e1034014001fe4c01660804dfb01afa0860c0800821028c0880a8081600f000858802408101ff000c90801a080058168996c805e08003d70040808026080026b00a15c8060657874002a,
  0x80006b657408802c294b00006c0833f6b0002d8800c1033700072d9732c00180801a6907838c800a11e36800260800e9500b20c8012080bcf30014d8818008083350008d880b4083dc090000d0830a08041bd039c9c800e080025169ba20801808001cf080048b019c9100c438026800560800aa902ebbc80164b3c900012080002b080016f6b745d00540807baf0004448170081116d00011c80943ecd6c0014080037100418c800a080051b03ffc08048023f70006e291e2401320801993012fb080640b76180020080121f000c58805208413db0001d48008080317301a0cc80300237a40066080021d044e588016080011b01bdec80e605e13000280802ed30876c0802a0a683c009c0806b0f020a6c8008088bd4000c0802239126ed48058735e7c064e0db54000060803121000f0c801a0803b890484008018174f50002e4def1400120f7fb000440800407009b78801c080050b049a108014,
  0x54a99c01a436d2dc00e8ca59fc005a2c082001443b8ea8007a0804c070032b480d608025070e344884be0fe5e400345b8f2400140817d4700024480400800709344184801a083c68f0000c880281d47c800440565a0004822a470005436fae800040db1e00054064ea8001a080069d01b754807e6ad57800400803a1501495880b002b708008808017e90018d88012b0d41403ae0800bb700a2a880320800b51007db4805a08374cf00050080403ff7800006080ada500558c803e080aea700092880129c8d94001808004a94f73cc801c0800fb3001a34806e080387100077080a808075fb0008c0816c9293b80294080005308000df09da410024080055100421880201582280006052aec000608308f50003a08012080ac9d00227c801e080d033000340801c0801c55001c9880080803a870018e880e808001b1057cd8808a06e82c00c00801a03001554801e,
  0x800b29002aac800c4ed0e401848b1de402120800abd06d4608268543810002a0800cbb10269c80d20800455008e08800e0fd9cc011e0803d7b00a500803ec8f614001208000610399e08094080025f4799b88084081ee090000f08066080e0530005ac8080080cf8900274c808e08002a5053f588030665d780008912518009c08028130a102080180583700048b19d60003008005a70800623002c8100a603fc6c00141e22ac014406f704025c080092b08adbc828a0802795036068817808002230b6298803221db7c00280654fc004812d11c002c13c864001e5201b0000a104f34000608013810456f0806c022938000c0852a1d0001e0808c080028300ad98803c080074f4f4cf08004105dc8001408009230141a0804008fb200006071fc4001a08003a9086060802202d98400383d078400788a5d7c003a08004090058c8800e,
  0x80004708002831863c1002a01f80c003e09e8f0009a0e8b240038180134005808436f100005480fc1482fc01f4080048b023a4c82b0082984900042c825e080ce99000ea0802ccc96980042956f54003601c438004e07c22c00160d5870002001b65000360800209bc73dc802414190400880e2a04012e080ed8b000d9080120406640028080016101ba44802c0294ec0060080090700788c80120800d3d008f00804c026a78002c281c900004be34e8001a0a0324000a08003711a04c08164ba1c48000a08022bd03c7a481fe02020803aac6503c0058080038f1ea80c800e2367f8001e080038b2bd8e48072080059303e548802a081090d00238c8084074bfc010601aac000ea0a1b7cd00000c800c080236b0350ac8086083e353000058809a080006110d0f480360ff768005c09642df00001080120800515175dd480b4,
  0x80230b008988802c2538d0008ea1d66c00242075c4003005b34400320803703029008806408009eb00f24080205cdc800112080aa6b005ed4800e08003b3018d40807c08005cfaa3ad8818c08018e50027f080c8019ea000cc0807e7d001e68803c019cf0011e08233dd0001148054080082100438c8078106dac001408020c503b44c8082080035f0e66d0816e05cf34018808014bd06d1b4820208058f1003ba0803005a0c0001401c6b80030106cd8003c080df13000140800c0527c8000a0800b2d0631d4800c69677400720401b8001a594244003602d8c8018a08626050001ec81fa08006d90217108108080aed100272081660a4664008a08003e5060480803820fb90012605e75c000a080385f0009308018080049d4bf48080080652700076572e74004808ad7770000b4800e1c6e38001e080e6950052248018080082900961c8016,
  0x2461400300801145017c3c80161435500080080130d00e83080220800dc70b03f48054080089b001f44805c08000b501ee24801c0805e1b0003b48002080881f000230803cc35cf80028022038001e3792cc000c07ca94015c081f66d0001a4803608008dd0048f081500d011002660800827db77ec8226080048b0767e88056155054007c080368f00044481520800cb30784d0800a080118d001bfc808008006cd65c14c8036150c50004e0929c3b000044805808008ef0155f4803c080044530e10c80186faa6400300af5fc005c06059c0006d10038001201c90c007008005d10041dc805408051c1009264803c0800f0b50ca54807e08001af090588805008005810abce88120080337f0011488130079788003c08000830779a0803870e4d0029e080042700903c803608004eb2df6d880a210ca64023008012cd001154804c08018550024cc808c30b7a4006c88bd1c000a,
  0x8003591537a4802008058ab006724802e8781c0001e08019490281ac80240e238c00181b96fc003c0803f3d02972480502b9414000a080152b1e29a0800624e484000e218f98001608006553d98fc80140820f230000dc809a08001eb080061f011a91006e5e35ac0072082d5bd0000d0804808000d37f21a0801e111afc001c0803995059ff4801ec9ba90001e17094c006601a388003208046cf02b624803408926690000fc800c0b44d40068324fdc000a213120005604d36c001c08a06c001a1474a8001808009eb0f608880240b4cb00052080c92f001dc480260c3c200048080041907b2f08108080254f0102408054082214d0013b88186040e0406401e3594000c7c9f5c0014036fc4002a0800ffd0694a880960923e1b00001c801c08002d702394c803c11081400301de284005008000c70c5744801608350f9000690807a,
  0x25717800a4080e521000b308004080007f5dd278804a080d88f0001e48012028e10001e1e3b740066081f1d70001a8801608054df00429c803008002ef0191ac809212c6080010080ae13000888808a08017f323bb3c806601ada8001eb7b27400240800f4d001dc4800c0806cfd001584805003c824004c03aefc001a023f3000e494e2c802100800223097888858e05505400c6080098f05d7a0805a3bccfc002808001991ab29c800e0800f6b38a080802e04c6440066a2e3e8000c080add10006c0801a088bb5b00008c801805b2dc0064081883300042c8072080009708002231034d1002a081012d005d8480120803571001a2880d82a3af8004e0804c7901eb64801422212400103fe784001e0800f0d0787688002080079f00251c801c08000c5080013d0156cd0024052674001e08002695b9d88803c08039bb0007b0801a01e2e4002a7b102800f04f098807f6,
  0x8606d300009c800c0806253000d5c802c960be4001e0805e0d018850800a0a39cab00000c801e0800443014ee0800808064ab000bb080821e7104002a5a5958004a08001f300757c802a77cf900012084abf7000044801e0661d00028080552b000de0807455f1a80028688608006e0800dff005204801877558c000a845928002a3bcc34004e044f5800c002ee78002a08007db026424803e9c479800360ba4a4100000480a00803f67000abc80ce080065b0089c081cc0800059209da881a408100c30013e0812036ada0009208003b902368c80166f2610003209842c003a0802b1300256880500801525001b28805a080fceb000f5c80167927c80032080144501232c80281136f401f805d72c0044080048b2cb51c8066080698300d180821a0426fc002405bc8c006808064db01522480100a0824700000c802c080047f0267ac8132386ac80430,
  0x8009a92da108800a080970d000234802c038f3c000c0800df3003304802a3bf710001e08a51fd00002c803c080682d004a2c80ba3ca448019601be3400bc3b0a5c002808024c50009cc800808028310173cc804004a514001a0835b31000050801608066d1000234803208016e1000d00802e01e0240290080bbc90042d482fe245a18002008928cd00003880122c054c02020806719003720807408000e508fcc880280800c8334a7d880200800bcf002cc8800c0830257000170809c5b0dd800ac0800dc71b0f0080140acf88000a082d70100006c802408475910001d48014a6e16c00543a7c24005a0851e75000088800c080277f009f20803c0422d8006a0810051005a3c8012092670000c1e68880012080075501734c801869e69400780aabec900000c80320801e4f07b310805a043b7c003c0ffee4026e0800c2f0264d8836e08004c192cfbc833408002d703e1b48024,
  0x39abe4000603c2700024080028d0077888008080122b00d3a8801602d8ac004a75e2580012094c1dd00001c807620b818000e01ff94000a0800cf1002da8820608002f9004dd4810e0801f7b0548b0834e1c3c3c02ac080b1bf002d4c816e080088300a0c0802250156400080803a5b027a248070088c44100009c800608001c10800301029281000e026294003408a6bfb000054802608006bb004a50804c02e728001e5e49c400023bce78001c0803dbb04e8a08006055e6c00560d464800046e6820003608724c004a080135d033f2080160892ed50000548054085cf69000054804808023630d7424803603441002100800e75064470800208239c50003a480100801147056a54803c81702c000c12ad9400440806f170126c480722b6c1002a408143cb001c9882b24090d400c075bacc002a0800a750085b080145e140800a00800293a180f88050,
  0x8001f763cf2c803c0801421000c44803c088d240028080030513ccd480fc01c4640012080030142f4c882820afb0c02eaaca740004225ec740006080fbc5000cd08094080ba0d003fa88084080151121570080fc0800d010027788026084c4f30000dc8034080963b00608480060800329006588801e4582bc0020080fa5b000104803c1f320400460800029080006d24286900180cf0d80026019c34000a0802273000fa880aa080564b00aae4801e05d968001608000b3023bec801a080691700ea3880123d1e1c0064081228f0031a4800c0800ceb01ad2480c808025e1015644800a0813e01002b2080080fb2d0003c0804c67006938800408007510024f08620084df00166021c9c02820800af32733008014d858d8001e29bd1400547ea1d40036083c7800480807e9b0120988030080b249001858801013f608004e080b9dd00726c800808017e922cd2480286b718c0030,
  0x1ce44016618b178000c0800c9d039c6082120801bd900373c844e0810efb00396080620800083080013901bb0d0012086c3800464d9cf4004a087f3d50000b88096293b040006080067f09a7208018d7aad0004808060bb0014e0801c080db91000288806ed5b864008e35913000d208911bf00009c80b008001e7009a4c80280808f1d00e9ac80680800b57008c748012021d8800340800829018fc0806e080015d08005930176d500b87e6c3c0048036aec004e0fa1e8001e34d5a4009c08013bb002a2480b4083635900024c806208009250038a88046052aac00aa08001c90083f881fc0593d0014c080113900501880e20804a45002484801a0bf5c0001e214154008a0637d0003a8095bc004e0814ce7000ae0802a08008cb003bc4814008062270002e4817417d47c012c029bcc00100812ee700018c800608008efcd00e0801a0802d3b02c164801e0800eb1040e70801e,
  0x8090e90009ac804c267d7400d20800e3536582080b40812c1f000738805608100b7004f9c8018196e74003a08159cb0001f8803808033a10442e880180e1f98009c092e94100001080640800ac13ae018800c5eb2d0000e07891c00b80b4e64002a08004cd00a410800208007c3182bcc808e080b3a5001890808a080e639000174807408378bf00005c82701ea9f4052e0b2f78001e95ed24005408001a3080049d00954500127e95f00040080040f00fdb0803c060eb80018788bf800d28deb4400060814ebb0009a880389721d800dc05b950001208001df0870fc802a081a42b0008e8800c0801733012360801a0800f0d011f14802e1a63100008080085101328080420800dc9001ba4800c086b0ab00006480222615a00056080413f001cac802a02066000301000013a6694080160807d4d0002dc80660b7d38004e24bcf40024080085f005724802a04c1d000e6,
  0x2282a000c8080360502b4b080a6080ebc1001efc802a08857350000f08036ad2e3c00180b009400140a25d4018a08002e700a12880c802255803c008008e9002608833c080314b003430802808037f10012c0810826c010001803ff00001e03bb2c0038287ffc00720800af1021770800c0801ae30525f8801e0801e490315c4800a07e108007208003fb012e348006080685d00f708803c0466e000300802d1f06a5c08020644b000022084752d0001448056071110006c080012501a7c88016918e1c001e07ef90000e080307d011d4c801c739fbc000c08061e10015e480720c2580000c02e60800a808007c30b7258800c080690b001e00803c08002510174a8808408035d503468080300800dc92f7060806c5ce0980144159cc0001248000035ba0f4c1b608002ef00b1f081e6264a740428083d5a100013c800c09199b7000014801e099d400012,
  0x8060730160ec80183e861400b608141a30017c0802803561001b8080110b003200800408040eb007428804a028e940006080637f00054881c629577c002c0800bcb001a0c800c080004f08001d3042165008a0805803016bc8815a1ecaec03080805713000394800a6bd2100038080041b07fd0080280357f0002008011d701a39080580804ed1027240802a10fcbc00a26977e8002408003050800337019e6100fc08052c90092e8800608003f1030c54803e08027e3031a60800c080bd590056c880100802263019278800201a9b4007002facc007a08031270305308078ca1ce0006402ce38008610d14c02a40e1fcc03bcaf5d84000408050ed03a89c80bc03065c00960804bf100a4208060377de0000c08dbdd300002880d2080026b0187cc80400269ac0012080def1002a00803e04850c001840d1a400240802135002c5c801008008590047f480120800fb502f1d88054,
  0x5b238009a097a75100000c800208148ff0002e08010080065b00d200802008d9c4f0000408010082ef3f000120806e0559f4000608017e90013a880060806c6500940c801c05d48c003808004e101f12c804e021b78007008001754426388008080028d04028880a2066d0c00040800b890254c4801a029708003c0801ff3014080800a280464002608d606d000020801208006fd03eb84803c2a88fc01f63f7c68032601ba8400181747e40030080c9bf001234801c080016f08001eb05a7ed001e086621b0000a880021b1214001c4e4b24001e08001398059b0802c0400b800305f8a98000c0800b29005300802a2c281c049c103c5c00c2076af0001608000bf04bf3c800e7482e8001808008f94970a88004084e8b90002108012080033d010f2c8030080341b000ffc808c081b7c70002cc80ba05e760002e080296f0015cc800202c00000245e11c8002e,
  0x2d053400b0023c0c0016081b101000168800c08420cb00030080261e724c000a8a0660012e0823ccf0003a4812c080326b0004fc8070080166d05315480600800aa902e0a480a44374ec00e408000b5782654824ccc9a0c009608002ef619ec881903ac0c8003e08086b3010c5480c60800a390f4d3080220806e75000e648018080027701ed2c800646b990007e087648d00003c801456d59c001e150310007c08004ff004338806e08014710120bc80102c919c000c08022db0049ec80261827e8005e0801f390017c4801e11dea0006c08015490355c8803006c6d8012647e8b4006201de5800780db028003a32c97c00020aed9006b803d8000002080036d013b7c8078080644f0088b4801e0800c5b283270804215791c005e081ce7f000090803608011831fe1bc8018080024b080cf4804408006470c100c801213b0980048080141b002b488030,
  0x800e172e241084a4450aa8028802f008003404af70001a30574c009608000b3024610807c08000650bdca8800c089ccaf000060801a0851fbf0002bc802a08bf1f700003880c402bb90005008105bb00053080100c039000240804dc9000e88801805f4a8001e0802813006f6c801a06e3480034080015102b08080301478a000f008000c1080075101464100da0bcdec002202512800120800d21002ae48086080065500a0e883a88e6958033c0ad8300072080356f003e5c803c071fb4002ea966f8002a45144c0012083fa000180800095094b90803c08001756c9f18803e08003f12b7d7c8010080003515e76c807801b42c00f80803f0d001354802a08015bb0ad9f8802804099800500800071080026b07fd7900f009fbc800362fbbd400407f34dc002404320c003c0a61c8900000c80740800161a8b3e4808230534000540f6a38017a,
  0x434454005001b1cc00180800d810d50a48058603b6400140cf31400340800c31098a8480f22697080306080259f0575fc8028355224001a0800eef02c668801202f93c0052080128f1c824080420805435000b7c8002080310303944880e8080475100154880125e2bac001a08037f3019d508084095a41b000028800ab2bb6400847d103c04d0046db4019e04df5000a608021e90fceac80120806265000420801e054cfc001e0800871081d9880320800101310f6c8010030924006091ab1400120803b810057c0802686f81c003a92f280001801d4f0000ccef6e8003c080085f0318c080120810d9300170480b025632400ac08032ad01269c8008080029555f37c800a04944000980800bf50403d0801c0800a61081408803809cd4c5000008800a0f165c009e033128001e080609d000464802a08087f700041881660800eb70e894480b6,
  0x8029e90035708026083d9b500004c800c0213f400360f18a0001cccb0b8003803b81800045e1df000500a2922f00001080be56ea94006c080046905571c80c20801b31000c8881086f7d0800f0021398005e01d82c0002bce808000a53655c008a094fe0003808170770000b0804026da50003065bad001583c7a6001de086267500006c802436914401ce08023c9001a40809607d1cc002008012fd031364800c44cf5400400800a6f038ed48038080100f002f0c809408000350d503c8066bfc11800b00839ee70000c880fc080119b006a00810c22d9b801c4080dbad00026080f03ffc80000a43a1cc00620800139371b58800408009f5014ca0805408001d301fcc8803c080336707a8808074739688046e2671e4001e0239800028081a43d00015080600800a1300a29080360803eef00e5a4802a0831b610000f08012,
  0x803f3d005f70801a61081400ae0800a9f049220800aa972bc00061a7840002608150a7001714801e24021800a232233c006c08007e104d7ac8024423584007e080035502a2d8800408419cb000570807e099354005a09f0600090080010d49fe00800e080092311a4dc80360ef438002e043f5c00d4b334f4015c1909ac006008001070a581482a6b6ec90001c080005908005cb04e139022a08894e30000c480ae080289f03c3388006085c3c90000f4801c04d7cc008406c5c4003013e7a4001ebc7de0005c02a1580042150f2c00040ea56400240800649011544803e41ee68006ada643c01a60800133030fe8813635486400365c93a000c840cc90008801cd40025a06a5ac006402fc9400500fff1c039408161fb0020dc8014a2859c000457047400260800aab002a808028,
  0x70aec004262fa4000760b745c0032cd0e50010c080041916e978801e080049d39510c807208006d91add68802619034c0046285ae000081187300004080103d012fd8803808000df213a18817a0801ef712dc9481d802f97c011a0877c5f00018083a2023124005008003e5003c4480120923d80022080675b0022d4805008081b300083c8018080bc830007ac80280800133080025f0a5c3d00560abd180018c22418000c08000d30bbb208072019fc4001008009f5009f24800204623800e2083c8470000cc80543800003ab4f4480d8025c8c025e01ddc001f42c57a8009603f9dc00181a2f3c002e0800065057ea08032099c59100001c803608001e708003d700d63100100de630000e917f540066056c9802e6080c34700033c808a08000f1962328805008002ab00b1f88048080011b060208803a0802b3f004efc801e21838800866cb17c0046,
  0x17e3ec001e0800a497fd310801a088004000a1007e80018c2e7b8006c08005db267cc08012080051102ad8c804a2c3078003a0e6de400620800dd53dddd080544a32780294080143b047f808060023b40000c08005cf06f5c880120c6c14007066dfa4000c08005033182f4801208b968001201a52c004e0800de50022c880141b4480000a080684d000c84800c080033b0211ec803c0802b99004b3c805a080042500ead880023cce0c00160802c0f0040c880a808018d1064158800688245c000c094085500003c803008003a98562e4803c01e2f400d2080e027003f1883a202bac401c40800d870099d4801208003ad029b78806a1000035940974800e8186c8005a0476ec0070080d685000654805c08d917b00001c801c08002ab006aa4802a081202b002370801410f22800240800de7042020802213f4c4001a03582800841c4620004e,
  0x665a5c007c0808aa30028ec80901a79fc0030c1337400900804d9501122c82240803e650007cc804808006110027a48012080483d00cbf8801c08006a1002580804a080044500a18c80b80802f57018954800e08022e500236080120801a2301587480a215e428001c08139bd001a4081eea76ecc001cc08a2400060881a0001804da90003c285ee80012080421f0056f48168081640300191484280810e070028fc807e05b2e8007808026b3000b188022080037705d03c803808355550002e4801808002cf04756c80400d91dc005466fd2c008420dedc006c08b206300002480121251d800080800161531388800c19e79000160800301020d248062080a6f700bfe0806c0801b9d0b6158810e0800c0b0031ac810808076c300a9fc80340803635000f6c801808855950000cc80480b91cc002c080263b037c64800a0800e5d00466880ae01c44c0032081ec3b00029886a80350380016,
  0x3c14100048d5fb4000263be3c4006c019a3c001e42f9a000c6080c6b300868480782f0aa40280080962f00237c800c041f6400080801d63031e44804c8b659c001a0800cf10275b080b2a31ba400060d860001a0119a4002dc0802fcf0005a8800c7c00300046080e7610012548008080127100265481669865980018080661d003678807e0808cf3000b7c805a0800b03020b98804e02e88400380244e4001008007d305ee84801e08028bd0012c080840800a7513add880020ad04400220807e7d00021080420800061080046902a2f5006008060230247d4803c08005ab010a7c809004d12400080f31b4003c0ad7a40070080013703e64c801e24c4b00054036348000ea23644000a33c9180042ab31d4001e080ffa7002178803c08000ef080010102a96100240800fad009b588006080052f0102fc801406ab9400c608004550142188006,
  0x801da5002e90802a60aaec00122267a800180800a93006cc8802412e260002a0b1664000cd2467c00360800e4b0df4188006080472900367c80d0242f4c000c087d3a10000848024085ca6d00003c8036b5fb9000602ce4d0070a0292b400603b63b4000608005c9022c30802808010390070e081168cea0c00a2214f90001c1062a8001a080085d044594802a080094d022790805e08005810048848030080187f00d68c810a9db7c0004220cb040004088f1400180801df500950480240803daf0004bc803c08013eb00231c8006039ac8004249677c008a0809395002ca081b80802d7101dd7080d20800af300a4b4820e0814e73003090808a080069d003294800c029afc00740f850c003a0828ccd0006d881fa0c5d74006a0802e7f0169e080120800713004df48036080107906453080f208006d900bfec80a63bf2e00036080013d080027701bd450012,
  0x80480b000314804c776c4c004808003b301539c80362170b001c8052620000c030a38004408003a100d700803c478cb80028080406d000ac880020800a5706b87c803c4d608c000a080028700bd78808c0801b411ce3b08034a35eb8001a0802e19000604808a052ae0011206111c039608000a312bd3080ae08001b706efac80364257d80038aab358003a87090c002003a16c0114099214010e6c0ca00138031af000fa0800e270335dc803e0800ec305d380800a080127d09b2ec80060f4560003606e7cc002ca4fcb4003408015830024548080100008b0fb7148036169b880042082cfc0046086e4d7000048815865cf18006a081fe8b0000fc800e4f1278008a01e3d4005808017a5001e6c81b00800653b6628c84c8080ae4d00a0d4807e081df8002a346c740008656d1400547cd2040006,
  0x800097041584800617d728002208001071d541c804808000ef4531d4800e080804b00a448804608044ad00510c811c082c009000644800a0822cc90007e080500823ea30005c08016d8a914005c08003d704064c8016080341b0014d0800e080d04f004e04807e080009d080010146b2d900303cbd08007633c0fc00540810bd700456c82f4080edf7004d94808608015bb0035f0801e080094f007e8c801c58d55c0014019cb4001c08004a38387f4819e01a16001340b3e88003c78a4c000460806fd30081fc803e0388a802a40805afd0020d080480800e9b0026a08008081a981000370801208010870084ac80280801271001224821802f9ec001e094ae0500001080360a055c004208002f50e9380803078a120001c0802ec1039dc8807a080098f47d20c80640800eef35c9ac804e05e0b00156080854f000d14811411415c0074d2e60c017a08294670001a080b4080a1530017d8804c0c9060000e,
  0x801c2b0fc7d88022085305d00015c801a486160001e08109d50000dc803653fdc8004c080022307e36080e008005650089e082ee080f8d7001abc81484c54ec00126e0eb0004e08027350358bc802a2c7360016a1f3924009c080090708a4548046080085d006af8803c0801da70025b08024080083301282880680808eaf000f088016080006b08002ab0716c500022cee8802560844fdd00003c81b819382c001e08074fb01b2b0801681bf940032048fa001000828def00006080480800ac10b6670801204e59400360800b111e89408038080058100961080280800017080004916b60100680805aef0176508156091bc39000034805829ebfc00620805b3d00b590826e0800f4344f6dc800691c488005c1cfed0000444461800120834540012023be0002c0800c770062c880461a0364003808c71ad00001483be64ef9001505144d00054138f780056080ecc90001dc8054,
  0x65efc004e081357f000118813608af84007a08030a90004e8824a08014750218c483607b360c014086074c005a967870010c080037373228880080c7f780090142078006658cb14001c080013302b74c801a09e63000062d0664000a3898b0003608020ed05f25c800c1b5f94002a080024b009918802008002930235e880880803491018b28807824817800bc081827b001c608024082cc1500005880b2080010173f1dc8098049ae4003c01bc940010080380b06f9b4810413d56c0004080382100734484e02d5a9c010a4045a800340803259014820801208020ff01323c800e080337f06f7a0806a0804ce100203480de08003771f2390800e080d783000afc804201a090001808031610014c0800a08036610043d4808a080003d0ad988801404cb10002808192b30012608050080305b08d280801c1d341800aa0284ec01c60a28880128,
  0x802905022c5c80b078d63c007622e1080026620d0400640830f401b20801f9d02237080a805fbc0001008107ef000ae080c008034af000d2080680828c9f0001f08078080136700c320805402cf08008e08019cf01721480120b77380018080132d00f9a88020094d380004080145900f600804a080092f003314801c080088311e98c803008152ff0024b480de0e80f8002c08004bd4c204080ee16587c05064433a801a4080038b0765d0800a06f8040018033e04007e08020e704ec30805408036af0040c8800608031c3004d4c802c080a5a700019c80160813b890025c88080060cf8000c08005db0ddc00801c08000e9026f58800808006a3018da88016080b2ff00024c80bc01c35400160800df32f5998801e08085b700ccb4801a0279b8005e0800e7d00f2ac801208035a100106880300809af30003a880500802b3103fde88042080261501522c803a0804f250031e080500800b93372a008096,
  0x8001cd1057b0800c056ce8001208021f500489c80b41e0894008c082cb130002ec8006080316d0012c88012080094d18ebf480a6058758012e01ab9400820831463000618826a3406bc000e0837751000058802a4a82bc006a2b6b00000c0d11a8003e06ae7c00060800fb50a8f2080289b2ad00044065878011208553cd000174842604d478013208201400080805fd50061548018272c2401560802b8d00d528800407a4c00074630788001801c9b8001e08031f7001454800608000670801e0807676812c00d21a6f1000020803d75000404801807d6b4007e085a0a30000e08018080ece9000d10800a08003a9003edc800c08004fd026d548120080a1a500e5bc802c03935c0012117b78000a0caecc002c080007f08000e979358d0010080010d08721c803e08000f10800295025b81006c5a0b68042c080095f0062308006104a4c00b8,
  0x80029500b4bc82080801ab9192c0c80f80970fa100002c804c0facd400960874e670000308092080a27d0033ec8010080025105975480080801fa5004964803402da8c001208018c702919080960800e5901014c8066080020bb67498804408158c30001d0801008003975652908204080013dc54018801e28e4d4003e69e09000120800c5f18ecb483400800e950034ec802404cefc00200802531001784806603e2b8006a14a75c00ae080095f004758801a03eccc002408515c006c080062300911c808a080211300a5a0803a08091d900222c805c08008ad001e1480c0080026502799480060800551819dd880280802ea3011ec8807a080078b33ad24807697d898004801b6480044020ce0023ab7178401780801f85017b8c80429bc3280066200c940042082faf70000d880200801a89010d3882ce080163d027d8c80204f2374000c8a39ac005845441c0018a281b40072,
  0x80076100f550800408002e302daf8802c2cc65000220803d9d002e148032082e343000b0880160804eb500a134801a0800239045e48800c050f90005802b20000320805d1900ce2c805209421e7000018800c08002a100c420806208196b70000f4801c080005302dc6c80860815adf0002c88114080079f7f4f90808408480a70001288204042460005408010e70c3ea88010080649f00cdf8805a080fd0d002c3480781b21cc003608059b1002988801eb8efcc001415bb6c003a3358b0009009489b500003080240801eef04aad88012084fbd10001748048080026b59991c801410ae64000a25834800d21446b4003208000d31630f0812c01e4d801ea08000a3230e748096080002b0c8b68836e0800833091ccc802a04dfa800ca7c73dc00480804df9000e7c801408007c90021dc80ae08043c70457a08028080033d00561080020800a21006284801802f3e4001c0800dfd24242480443720440054,
  0x8006d30a1614814808007bb0285cc811408005ad8ae5a4828401e2a4003080b63c005808000b3080041b038545003c08337550001bc804208000ad046740809603ff3c002408013eb00279c80320801fd30c7678801267f68400700802f4b00209480da080a8e5000350804c08eea80080080c8b7001598803408dec67000030801e3553ec007808014d505c1e4832405ac0c000c2abe4400026807200030080006102d8c0800405c538001408125db002b9080281617c000ce02308c00460800ed100bb0880980800b23002b58801602be9c0012080092f002778803e080c27700065c806a2bfea8008004527800d608219f1000b1c80f202daa8012c0859767000160803616d7ec059a13b5c0002811ac300006486e7c00180637ec00480801381000eac801e224f880026026e9c00643cc14400b40802195005a6c804e6c47100050,
  0x202f68003c0800b3f0312c0809c56b69800140800fd30d08e080180a03f590000108154034728005a036444000804bd6c0016080b44900a308805a02e9ec0018041e14002a0800ec30221a0801208006f700b5d4800e08003e5051260809c235fb80048081db7f00192880281a0a1800020e3eac0076b770c800c80d6c18005e0d560c004443a71400fa080496900039085f00800089080015b07d81100128036e400820802f6f027a38800863e6c8001608000590a54ec80444c77f400b8c488340030080daf5004074801e0805b1f0009d8802006bf18004c3a3da00084080177b0335b8801e08032f9003bc4800e020cc0001808008a50037908034084795700043880187a2158005408000f101d6d0803c080010f02ec08815e080019904b98c800a09bf377000018801a080aa81005524805a081bfe30001608030681bc000a8080364d0007d08072,
  0x42d22c0040093513100000c80380808245000c1c80be0801ce104c3388032080169704ae84803a08003df0156908194022438001208029e900161c803c15b2c400960800049037b4080b83b8410002c2250b8005e0800d1f06341480a8080026500a4c480201d27b404026a77f801ce080c36700017c8022080151f0cdbd8806c02c85000120800607380d9c801e080243d00e790800cd360c800664e47f40032063298001c08002a11ca790804408013870609c8808291493400020803af3000880802a080038b00f2a4801c0804dc900833480080800a7b00733c80d20493400186080013304eee480e8080236b00d3bc8050090806100001c802a13dc3000360802947004e2c804c9b6904007e08000e32f22908224a470c801b00800035042fb88160ac76b801be07f99c000a080017b02a348801433d570001637e72c00027b45e0002808001d3020910800c,
  0x8016b50011d0801e080d84d0001a480200807fcf012ac4803a08001391b8fa080080d64b00048a5e9c00058081331f000210807808012b30557a080c2022f0c01180801b0504008c830226939800160801b370ad9ac800e0801b23000fe080a2056194000a08000c52a1278804e08000d30800185011c1d000208007450231b8805402540000280800c2f001e90801e0244a4004a080045d01d9e080ca6f06e4000e1bc35003100875347000030805608063c500241c804208153a700046080120483a4007e1d7d40000a90885c003603894000141223f8004607d9dc00500800bdd9da20484d4085c2c700003480cc06da14000408000830466bc806238d920003c0800b8951899880340ff600004208342df00015c805408a8bd1000084801e0219780012082badd0000b4802c080652100110c800608004b107751080b80800f17020fa08014081d5d50000f8802e0800be95ff4248014,
  0xe0a54000e049be8000608007790065848054080673100145480480801d6917a6ac80184d435c0016d7aca800e0023e7800420857aff00008c8004c89094000e080050902bd008010080b249000420800601f98c008608021dd001bb880120807b4f00025c801c1060bc001208000490bca188018050268002a77fbd4007208015c116f860800e0bf60c04bc080007f08000e5146895004c080199902763c8032086c0a300005080700800d1339a950803c0909e59000018807408009890c6370803412bf8800840800577099420832608003cb299fbc8004080021d0c86c480061128c000960800653013464803c02307c00a436c91c000c08017f5010c4c801e269e00001208006df11563c804e08006491007c0801c0800119010b18803c6779d0000603b01c0008080be8d000784805a19e0400096083110b0001848114ce24cc00be964050034419bf38004c,
  0x1b24c001408001a5012bec8004440f04005401c6440060080049d1a57f4804a080074f0a48488018080059318f428800a08fcf59000024807e0800a9f10cf68801e1e30cc010a3332f80190024258005a080085139abb4838008e6ac0084061e1c0064080a44d00162c8024019dc4000203bc180018080089f00ff88815c08013490014e0802e0819e0d000a2c801e2d7218002a0800407008dcc803c08002d70519b4800e080a795000560806c28ca9800280832f590005e880b60b942c015008009d906ec6c800a0f7ff80012032784006001b1ec00360810ca30001c880d4085f0ed0000a0800c08010bb0726e8803408359dd000360803c1c864800120896545000054801e022f6800440801645303a408046081097f0001a4804a249020014e0807d8f0006b480c208000e502e28080ee11f364005a08001250800737010951006e0835a4f00085c85dc2ebf1c001c,
  0x2a6f8002208919c002a08731bf0000f0807a0804f67002ce4805807793400b40801541008ebc80de08009250a66388030081436f00016880625ab5fc0022160fe002f693e4dc0054d5d174005a03ed08007c0272a000020a558c00ae0800ceb00e2c082685e29f000aa17e684009a083e39f0000d880920251fc0084080914500a6c4803408c0ac010408001f700e4ec806c0371fc003408636890001ec8036080c0d90094e0801a08010f153180c802e08005cf009e7080124da7440072026b98001a58dcec004808017ff01336c80640811aef00189c808070e9ac022612771001640801ec7005d58814a7bff2c022e044a08005208000c5080094901676500864bed880004c13ec000560800f7f001f8480b40814fef0029e480368cd7c0007008003c77e1320804e08005110283bc806008042d30290ac802a0806a07014910801e,
  0x21c3c003208001b718c9508090d417100018080af9f0022008022140b14003808015cd03614c8010082ae6b0006fc805a0801433003d388074080042700dcf0812c363c380172564fb4017a080001d08005ad0b6e21003c082f38002408027ef081120800e0806f0d00183480460800239020658804228eb34001a1381c00028080052901293080f20800907007f0c80dc0800eb9001614810a082fcc50005c0820e0802a9d000c3c8144080050b1b3594806803c544000c100004731912c801003ad040032080010f08001cf0149b10030080210d004ed080ca0803b9b06237c800e08012bf000fe0804e03f6f400a00800151274644818c0b56ec013ad80f3801140803e2f000f108028080002b080009d1635c10006080008902d054804a0815d69003260807e26228c001cca7a84003e1dc210001808009ef1798c0805a0800ab5001a1480a21429b802b601986c00860801025061eb0810008041bf0006308014,
  0x13498c0088080535d01b054800e080157f003440809a080009517ec14844001c1ec016c0800ab502b26c806c14a42c00023de05800960800377011a8c8046080006d02f2e080680801b59019810802a0467bc005208007570266e8801402c2d0002e2f0ebc005606b34800461d15f40006080016f0800191136231007816dfa000622f503c00220800133227bc8800c082a12b0004808078cafd10009608052b1001d648266081d1800c00800043080017b0f9da900220807d3b00309c8032117c10000a097ea270000248068863be40016080033d006ae080200802d1f01eca08012082b2a90002e4804e1006a0001e0784e4009a0809b77001e30814c06d5b801a4081048d000d1081c6a0c53c006e09510800520ce3c40012082c23f00012080540804897004b4882c608004193ab98c811eae48f0001e01e3cc008c9eeec4001608023ad0d40d0801e,
  0x80235908abe8881c06d4100018080083f0c870080140800fa100ed68802a091b47d000034807e08000c7021ea8803608132050026a480429ffd58000c037480003a080385f051fcc8002082c8510003b8800a0800191080022300c69d00200808c17001b74805894d1b4002a95c3d00042080007f444f6c8002054f68008a08c1e5900008c800a031b00001408003970399b8800a080023b018d4480783c15cc0008080064d03fb0c800609d099b000008802202c4cc00320800823708610800c0a052800780800a6f0449a8800c08049e1006790820808490bd00036084a608006a15cc93c821a080002908000890da52100bc09cbd0f00000880840804b07000820803c08010a50dac78801c425df0000c0802b550c6f488018057138005408001c142eac0800c08044db045df8806808007cd1caf78803a080141b00e43c80080206fc00120804e67003010809c02af280004081059d002070803c1426c8001a4bd60c02ac,
  0x89981500009880460800a5704e8c480300babc4001408024050629a48010d4499c002a080a5cb0049208032a2538c0012080325d0017c8804605d4ec003808091c1000bd480a6080005916d730801e0801d3902de4c8062080141b00e530800408007d300cd388030b35e48003e03474400840801ebb00bffc803a05e2f0015c47b4b8053a0800a6f068e74807a080003d0a1bd0804612ae6c001e6f0888004a080ffa7002c54800608062d500a6b8803c8f48f000a829f2600028080002f08000df8ee211002a0803ff1000b7c804a553658003a242d6c0014080148d01526c8066080c179004900803a0804289000fe4809602b260001a08425290001b480242188ac0012083ae770000408058022dd0004a080064100f02c8042080041b14322880660800dfd122714800c0800c9500188c807c022adc003607893000320bd0a4001c08005030320dc80a21e705000b4,
  0xd0c5c01dc17d404013208003050b3e48803001a758002e0800a210079d4801208006a10b9b08803c08006c56b9970802a1fa85c01080803d7b0004bc801a089d42d000098805a08027b30007348144080b3c500090480220871689000048802a1a2a4c001499f89c01260800e8f6518b08052413f34006608005cf076e608032094d63b00002c8052051ac8015e0801a030edacc81e608001a50136f081080353c002ee08003f100380c80d215044001d462d7d8001008000c108004c7016ab9003208112130039348034080023308002390194c5006608008ef00b520800c08011ef0290888072080002b2723f4800208000bf080017509b5a10004177a3800062e386c004e0800ab503d6b0800c0802a550cf378805a080149f00369c800801b46c002425da04000408029ed01923c805c203b7c004e09593001260808cab0097dc862a4866b001bc0804e0b0303388064086fbef00009080121c70040002,
  0x834eaf000428803008d2a3f00002880ca02ac84001e0802b6d00199883842b989000140803c5b0052d8801208544400668e22980016082cd11000a448032080d951002408803004f5280030082161d000b688030080010f013ef88070b6695801e008014e7003e58818808005810131988204080891100ba1080fa045abc00062bb990000e0800d69001184800a0801147006240802008007bb00208080b20326ac0024080f9a90004d4800e01ca38002a700ea400ac0802a6b00e82c80780805abb00306c80300800e9520781c81a491332c00fe07c1d80078080335f00f698803608007370021bc8136080013d190830803c2bc6f800564c8c4400060809b350084808054080d28b0001488018083f3b90002d880182879d8004e07646c001e38ebe0000a1b5634002a03250800660800b472fe53c80cc080068500338481b87a387c0046080224b00eb08805a,
  0x206d40030025ec4001608020650070f880780801bef026d18805402cc1001e808073df00112080b4511d0801a4080b2f9004c10810008d32b9000030805a0986eb300000c805408001370c5664809c0811fa5000ccc80507f5e24005e080017b00df8081b8080206300bc50803c080587301dcf880340f46b000063e969400e00867c4300007c8018053f74000608001d30a45b8802e341a840020080d17700866c80420800e6b068a98811869136800780237d80038080cf6d0006e8801008063d900421880a8ba98b8006637aa3c02e26139c8001408006475549b08016081304b00030c81da066cf003c6082f21300012c8018080025780861480140807e73004dd480060806253016a80802a080485b002654803c2acf1c004808010a50040cc800a082931b000150801a08ff443000014803c08004fd0050b4802a0807d45008d108012080ea4d00503c803c29c5fc001608069650002888050,
  0xb954b00052080016f00be4480b60819dff00010083ac01b85801b80800f170158c880a02e9728004e080033b051bac80f80800a61007f1c80b43c7cc4001253176000100332400008080020b2a7310802808001250800371064ce100300d5c0000300801df90a6560800204f5c4003608234e30008308022080e76b0003b480201e5924003c08002a56528a4801e1f6a08002a0807c1b009e5480120800ab5011f8080940802a25011118806608041e7009bdc813a0800e75449d38803c01b92000180800a6f09eff0802a9cde5c04ea089568002a052e5400020827151000e90803c08002c501b17880100801cb50a2d08800608014cb2007fc806c0801ee3028ca4800c030c84032608006bb02ca10804e0890ac10000c4803c0b7734000a4d5cf800140801159017a40800408058270013f8801208001754e13bc8090080184901515c802607d468001e0806b110008e48012081d6e7001bf8805a,
  0x7ed8c009808031270541dc806608008db27a400800a035dfc00149cfb2c001c0801da704cdc4801208017b31b01f8803208042cb000cf480220800dcd00aec080060801a0300b274804877bcbc0018438204004201e0f0005c053288001c0800ae72aaf808014034eb80058080042d341118803c062e5000540822d8006c08000fb08002930190510014080cd090087c880b2080092b076b3c826657afe800280b1e88004e080d141001af480124a8a280356d0dd1c017e0800089022f20814647c5fc00ea0801b730bfbc080585a6030003808005cb00502080100ecd000014132008001e86896c005e211860000610f794005408094e70009b48002849298003608012cd027d34802e58b7e000680232f000d60805e2702633480ba0e20b000440835503000278800a08008cb080664802a08001a319cc80800e0800955155534802a,
  0xcf784002408011f50016dc807e2815900034090c2490000488042081736f0003b480420803afd02b380802c0c13e80006084491b0000948076d8033000780805c7501e0c0800201d93c001008000c70800139019f15005a082b469000078800806a7d800b80808c5300229880740801ee3031c008408080038b02c0b083340800161473e98804e142a040038083730f0000bc80b8080397d04c434800c037014002a08085a90019e080b608025810054048036194338003c0804a57001430803605be4c006c080078b072ac48046316c8000d40811b550041f8800c08093d7002140802806baf00030080b8190003308042080034763c8dc800e0800305006eb080dc04462800660208bc005408028d505796c812208003a900a6008606aabf5400f008064f9005c6c800c080098f139694804c0802195025d4c8036081784b0008588012b1ca740026169288001601d0c4001e190e600012,
  0x8018d1084c84800c080f3d10035dc809c3b8a9400aa080002f064a0080a884f19000602e763001187f8240008a491d0c003c08053b9003f54808008000890b46048048153364004e0399680052080177b07b66c80b61a67c802861597bc020005213c0016080005908001eb04dc41003c0800d0300169880243f660000da04fdcc0226080328d002400802007c2400004d6033800cc211b6000680a2770007006b7f000442105a8004806ec4800101765380050040ad8012406c5d0000c0801faf006558804a08441a300023c804608000c70abfd8801a1eb5c4013e2e140801d2afcd4c0036026358058447263000240802fc300138880280800be900d72880800a3efb1000008802a12cbcc000a083a90000e080909d00541c80c40826a230001a4801242f7f8000e043ffc009c,
  0x8014bd2de54c8022609408009608003c78aca2c80b0080016108002f503382500a80869eb70000c480c008019a91509dc818a4180080104086d7c300008083d00805f950050a08036086bf09000054801208053f5002190805c749458000608002e3089c24800a08015f705863880c00800b9902d048800608289af000234802c0bd89f1000004805a08002872056a0801608082b500c8f480261674f800dc0800e2f6b47b082f62ae2ac0048d25a740048080018d08001f300c125001e0804d41004988802208005f322541480140a0ea4000a2c63b80032566a340042128500006c0811ba5000218809408000710609008030080c8cf00012080540aba98030208001d3045c44810e084848002e05180400ea08000971278a8800c050250001a080157d000adc802808001f30ce07c803c0802a6d02ccf483b6080067f105ce88072080027701678480183bd46c006a080016f08002930516c1000e03fb6c002208001df081ea0801e,
  0x195fbc00600807ebb00077c800408019ab010d04801a0803401020fb080700a63b00048080013910f3808030080ba55001fe080f006aa40010e080160900f30c8048116a54000c08d8f4000e035ce000423c3dfc004208002d717fbd8804e08001a300e7d480f4080413f01eccc803e0800a6701a3a88024033b30005a0801591001aa480166ef6d000120800c3106a20c804a3f4d0800460803dbb003984808c082439d00010c802203b550003c0801877075c1880201d157801d8080098f002568808008008c30757d880a20806371013b7c838208000350691e082b4080993b00a73880342cc0d00026080080512784c801016b63c002408020ef069e34804e0807859000540800204ab34001009ac2c00ae04eb400056080056501741c80b8080189d002d9c800608005d107ca88800801a048000a0854469000234802408001af06540c80080519ec001e08016ed017e608012,
  0x895d0001608008830d66ec80ce0a88e3300000880160806989000ec4803c084475900012c803e10185802a40800067080016f08b9e1007208047230003b4808a0800c2f002aa8801407544000121707ec005a09bee2b00000880160bd4d4000222dbb800300800c0b00467880524396a40062080035b0a2170803c08059db00660880b40509b0002808004bd003840804408003710774288130080317f000648831807282800ae92ab34009008007094ab8b48020bd0ab40006080007f023aa080340801b3100aa58808c7ef760002a0801db3000c2c80420818ebd000488802808332290003488014082c981000050805a1c6d6c003c29631400e8080045d00c32480420221d0000e08312dd00007480060801421003508809008019b504425882c4080083f006a40828e080cbe900528480120800443160e80801201f8c400464be790001ed15ac400081e254c006408045ef00363c8068,
  0x1c50c001e1206d8001216f554005a080be21000180802a08006479cab6c800208001330134c8800c078d90003a080010108004bd024b7d009608002694a8d1080120801df9007c74806202a4e8000c08025e1001a90801e08021e501465480480800c2f487ef480820e5fe000661502f400c835180c004c080b3a5002544805c5b5c64026a08321830000a080cc0800b2301ded8815a080009d08000fb01ba45003208114eb002cb0802aacfc0c00640802b69000b4c8024080775d01b0cc80060c0600000e0dce44001602f5f80044667f900022080139f2d74ac823cd000dc008a080b0b1001b20803c08005090180b8800a0378e4000c07896c0006083bee50002d080720800167010ecc8024080c4010025bc800c86490c0056080900d0001c0802a0b926c00461800005d3cb60801808001af0800419011c71003207f964004607be400450080040f01d22080ec0800f250013e8809c,
  0x8008e900396c823c0801e4914ee7c8012081a3f3000280800c08004b10046a880060808f9900905c80040b9c34003209f170500001080d004ba50006609710400060801b37000df8805c323d40001c18a90800b041ab980072225eec00cc08047bf003884819857dc94012c0800d8d068204814ecccfd8001e13f2240158080113900bd9482cad8e468003a080074f094fd480180800aab028ddc80183b9fdc001408002ef00a33c80100802b270041f48072080152b21d8a8802c08072e30073308034082076b0000a88060081e75100016880480434e8002a0c8184002c080267b0012bc801608000670fb5e080c01a3be00182090120d00001c80540806b2d012bcc82fa0f8b00003c0800bfb0a4e1881aab17a74005e0236e80030219e88004e080050322c554804a233698000a080040f2c67b4835a083219100006080a20f62dc00180802813008ba4800c,
  0x80132d01c23080064157c4000e58bcc8006008009852f5f7880425faab4002a9a111001e08ac47000880394200014c3c038003c081779d000340801820e93000764d56d400140800119080020b011a1d0048c883840082080f82100457880800800ed1015ec880820800bdd1fbbac809651ef2800840803fbf03315083360811fb30034d480c81cb3dc00603cf94c00d21ef7d000ee0800397054354802022183400b4a2af1c0016080059902e9e0806e080232f00a91c801647c17801980b4b88001a01b5240018080626500ee1c801e4f5b680048080157d003068801ecc64f4004c080bf4d0097a4801208000a3080014b35d6c100cc080007108000a704dcb9007408003590104c0802a357d340136080067f004b0082c408001990485e8801e0800d6914211c806029450400fe080008902f680807279394c001e07c720002e21cf240174,
  0x14920800381cc558000a080787900af5c8008080588d017edc8076081afe9000f78802c0800c95021b0081de41f6ac00da08143e1002e90837c080063d043c088368083a1990005988012080fb1b004cac800c02ae6c0004080387106c414800c7ebea4000201bfe80028080314308aac8803008087dd000528803633042c00ae9b6f70005008008e1010330802e31d6940008082748700029c80160844437000048800808130eb000f58801c08009d90d8090805a3000003ae685cc04473c3cc0088722ea4000e0f23f80016080011b11943c805008002a16ac6c48016021c9000ce084128b0002148108080127d0050a481a208001010e1d20c27e1ee24c03b808000e9010a048108179e1400261e927800161e7be40018080e1e500033c80200802d4900d55c80180823cf5000164803a080ff8f000138808408531610000308018080634f000ea0801a28e19c00229a4898003c,
  0x811fdd0036c4803a0801087001638800208001f3549c8c80ae7d8dd8004e1859a4007808000bf2b85b480ee44c0a001e804b1f0010e08008530062ec8046433f980024027720000e083f5b300022c803c08007cf01e4348018080c76300235c800a8d0a9801e60800823062e748032080048100f8c880c0080003d1e0ed880521071e400420704d0001801ea8002b4d3829800041c48b0002a1dcc3400320807e910019288030150a7800e8048cd80102961704001806df5c0278a16a14004e0a8a7d1000008803a059b8c0080080025f00b09c800a01f7a0003e08009ad00420480c60e3408000c9202c0001e0609dc001208066e30006a080a20801a21000f148036080a55b009e908010080122b00735080080ee580000428876800480811a91002bc88018080ce4d001998801e8394cc0050a0ae7c0082,
  0x315f18005608256ff0003d481240207e4039008000e9d53b348252731ca00020080008b2832a08018623d500018353d800060080018508002950243410006aa977c00ea03e0600058019d100014086b0ff000068801c08000bf048b70803e03c9f4001e10ae48002a672fa40028336bc40008bf1a9c004e01b5a800223b81040056403c88000a01bd14005c39201400240802e3f0887cc803c0800427011264800a080092b00b178801a0800281d25edc804e01eef800e208067df013c5c8480080008318f72c801e083573d000168802003005801420b309400080808c810001fc800639e128005e0c6e04005a0801efd00ed78829a10e9cc00140a2c0400188ba32400300aa71c00120805471017c48801e1050140006080121f013fc0804c0c76c8002035fe28008e0550740038,
  0x8000971f17cc803802b0c400720803a1f01eaa8804c0884f050000608014a066280004080010d15b61080c208008510800871001f9d00100802fd100defc803608000b532bf2082e4080085300cde880240438b000be06e25c002c03f6bc001e080041b004e40801008003a9006de0801808036f7010b9081860803463002ba483300803f59054a44805601e4a800120f07c40048080038b026f9c8058081328300015c80660bb6f800444395a000c608001390293248004080152b327e1c8018096771700000c80246bd96c00262ecb9800b208859c900003c800872edc4001ea03da8011408007ed01049081b63a747c0274052bfc0036ce1570001a01aa2c009008000530eed3c806408002f503669c808008016b50d6f0c803a08002bd036060805424bb0801aa0803703013704801408018df20e234801c84393c0032080bee50043a08040180a20007808001df009c30800c,
  0x8031f7089f4c805015734c001608028810df08080260801a69057f8c805808180d70000b4800e0d136800b2080035b005454800c081794b0001bc80ae0804f91000cf0805008018f5025b50802808003b3005ca080ba080ebb7006b04840a0672e802d6080122901d75c80100800cbb11dfb4802a08003010b0148807a0814cc90014d480180801433000f4c802a17cc80005208b6b3100006c801e080188510b5a08042d3205400560801feb05ca1080a67da4ec00a208001cf08005f3009961003208000a3025ff480100800eb908e71c80360800c3100acb080a808093e50050a080780801d750e6730802c372428000606762400942b4f0400de08006ad06cc78804a08621c02e00888a4700003c812c81405c008a060c180020081128004608023c9000fb482e4436a5c002a1bc4400024c6d0a8000408000bf016e30801208039010007bc808608db5ad000040801e019d8c004c08002e30081248030,
  0x69ea10008408047a5001778802e091fa4003c38d5640014cb5334005a6519f800101487e80030080064d1e5ce88060c7fed800ea6eba64000208000d304888080880800c0704ddf0803c04e6d8004a0800dcd58688c81800802aeb013834816e08001b70158f881b408002a10e89e0803c0800f0d06d5d88008368a9800180813913000868806a2bd10c02360801fff001a48830c08111290006d0800ac4df64008ad548a8000208012bf0dee44800429d8c4004a0800047d4ac688006080a47500212c80103015e4000e2e5500000a0f04a40006081a6ff0004e080120814b850001ec8006106b90000c08014b12e4898808a0800c2f2a33e4803c0f7fa400860802c590bf60084fc08012c1027eb880b0082af91000068802408480c700046080460802923000834804808008a504a7e480628fc78000cc1e9958019e5a4954012c0800e8f00301c8004,
  0x8407150003ec804e08fe58007008000490566b8804808001cf0125b8801a08119a70031c481a80d145402e86e9b5c0042080092b0dd1c0801e037e8400500891ea700001c800a0800355066c30802c080f8f90000e8802a080210d011044804e232e38007e080066510a56c80300f610400ac0d0f8c007208035d5000570803808000e91f0000804208004b104f664806408005bf026a0c802008ec94004e20e29800580803cf7012438800e080e833005254802407e40400b80800e7d077c9480a80805b790211ec81384b81b40044080062301246c8112080629f0023e880080239a8007e08008db00662c800a080031db0c118803e0795a4010e08023b100cad0856ec47bec00020553900088080002905dcc08090282ba0001a13c82c0028080000d293004801a080135700cab880580808369000dc880120808f450007bc8080080092b17909c800a749580003c9d3068005c,
  0x801ad7022adc8194083020300010c855e080970f0003108058080035906cfc0802608058ff0024dc800a0802cef00b4608018c1ab5000200bb45000040800373032d188002080244d002224800a082da810000f0810259760c00a2080045d018588808c1240d0001e084fba100008c808a080250702eee08046080928d0025d4801e080d40f001ed880020800065056b1c80541788d4002808023330ea6248014082d187000454802e02e15800543b151000240807beb0020588068297c680010185268001239bc04004201c8f00024080010101a83880ea080064d020214815c7e858c043a0217e800104749d80030082225f000648802c08039950005b0808e0960ed900000c8038080fb0f00058c804627e4a800ea0800b896cfc84816e0800b1101f60880140800a39091dc080343c5298007ab40f2c006a080833f000a508036080b5ff0007ec801a08001c936727080360f2f840030,
  0x1a93e000520884ae70000b4816808002234b3b4c80f20a914c1000008804e0801de100337c80160800c5b0c66c080080800ae74a7c70800c073b5800520825efb0000cc802c04841c009aa1ccb800f622326c00860804135000770801c0e85a800540800abd007a1080120483cc01340803aa9012cdc800c3ea0d4003c0272140106082b8e300013880780810729000228824e1a2954009402ecec000608003cb019f08802c0806929021d3081ce080a4ef009a54807c0802113000cb48066cb2d70019a0264bc00940849a65000054801a48842000d22126fc004c0806d2700056480726f42c000680802f830049d08090080f2bf0002508028ac830000141719f8016808184a90000b880ba02944400a20801e4f000f50807208013ff0ad4d48078080363500299c80780801855003d6c804018da64000c08050b7001374806c081d6ed00009c8006080009d0ee590801e,
  0x28fcc0042943d3002d008014bd0799708018080052f007220800a4c7a6c00060826ebd000d80802c1b17680052080015d0699548068ce6cb4042008090b9000484800a0801e89004da0803007e60000060829b550003cc80180800d1f0082bc801403c644001c08003970b28cc804824e31c01ce4ce6d800060802eb100f99c803e0918b0000c05795801f80c54e8002206cbf4002a0801c73005a3082420809d3d0079e48016080032b007b608062095d51d00001c800a0e6dd8001208020b102bc8c80360800bb715d8d8802c03e66000c0080c64f000aa0800a080307d062b74800c369f9c0048080016f12f68480547d484c00ec080e2870008bc829a06c4d002440800029080052f05f2f9000c1fbed0001a08092b900fb748010080010d080033b01905d001a05f16800a00800fa7573528805c080038f55beb080120962ea1000014802a08007db0029d88046044b5c0056,
  0x80033d008a808004086ca0100010880080803cc7000578803a052b9c001808020ef0007d4801408016970718e480160800067080c7080600803b45004a108002080014b01933c80d01c08cc00809158ec01a80ccedc034a0806dcf0072e88024080013908c1e0805a080848300044c8046d47ba0005a4923fc0030080152900d824805c0c731c00dc021804031808079cd0087848012081e4070000788032b2c0b4000c0a01d400120800043080033521b499003408005815de3408074080018d070ce880180802333001198804636a56c00200801f9d03d1b480dc16a3f400b00802a9d0008fc800a233250001e080024b8d1ecc806204b8f0003608007c32f325480420802a1d0050c08006037b8c001008c696b00003c80540b58840054080334100180c81400802a890c3bfc80700800295005ab4800e0ecee800640805df100f90080260a6ae40102d86df000c0080061f002db0801e,
  0x8003b300f6c0809c08080d70067c880240818ee9000240803811dcd00016080c3710023348008260e1c00220807a5700039080500801517001030830022fb10040e080003593e0548096080ee21000208808451cfa00138080ff2f00457080420800301112844803408498bb000144801201f4a0006208002f9008edc801046113c00540780cc001408087dd004f0c8040080116f005d54802a255c780018080363b03c01880543d6680004208715b70001bc8038639e0c0022080139f0ce4d8800c0800097035bb0800c02c47800300829873000bb880a8026cb8001ebe5d1400960800017080006dd57801001a0803979002eb4800a08dde99000048805a031bcc004a0814b330002f08004021888002403882000360f161400a27317f003e6093c9400a8944fe4001e0802a6d01443880820807c190017348014080362304b44c8094080010f0253a480e6bfe858003c,
  0x81e2410004b0803c0801367000d98800c15c4e0002a52d5bc001208019970032b880060800b89004ee48014089e1c004610888800ce080264b002c548100086c34300003c803cbebc84001808036d10141fc80260b1038001e58db7c004c080011904d8d480068a88f800780cba180014080045d7622e081b62aac34006a35766000180bedd0004e0291e40020080006702f9b480060801fa500297880220800449cbbe54800c0fcec400e4080357d00108c80840cd7f40026307c7004ae08003f56a467c802c0800e2112fb448078080215b0074d4801208008330b0df88006039dc400340db27c00080800e1d03f70480160869263000078800208001a500cebc80420800119d2ae70833a080994100027c8024809454005408002e76af92c80180807e430006fc801a0808c99003ba880300dbe68000a0c468c011401b99c001a080098904d888801c,
  0x83f5db0005fc805408018d1019724800a0bfc2800480800cf100c2e880602d5d48002004c59800340800a9704e9c080140408e8001e080835d0015ac801c080111503867c800c0271a400300745d400ce08003d10812b08040223650006e0801a2102e4fc813608265eb0001f8808c0801a1700a330813202c65402b60820dc5000660810ab3336c0276d81ca0003c0800e9b0029a8803408000bf08e800805c01ebf8000a0800097041db48006036228002a080c0b3005fdc802c05601400400800c7302981480481b4b6c000e787c3000a60800883aa03ac80308d99cc000608005510035588050082a8b1000178805801c518003c080cff1000150803e26165c021c0806b59002b6c81bc080eadf004a6c83720341c000c008b12e9000040800a0800be90fa284802459b404002a08001c90f86108020080038b00aa308070056df00018108b400048,
  0x684480054080115f0333c0801e0c6654006c0800139025dac8048981e0400680801c19000cf48010080c8d500066c8008d4d64c007608032d105d390804809672000120800fe902ef2c807a130838001e01e404076e08002930154d0825209cb54003c080843b0061cc8016081077d0038b88014080004f03db808030101f200004080017b00b2f8801202a6fc0050032ce4001c860e74003e0801b4f001360803008011e71f4540800a081b0050000fc807408002e7099224801008068b10010a4803608000bf13ea08804e080a55b00a04480200810217002bb4802e0800011711d80806602138400301e731400a22707500020188770002e08008bd7a50bc80360804f6d000f48807217493c00960809c6500049884da0806e9f00030c84220814075000100804808180ef000370803403f558003804ac0800400e14980006080062b0411e480500800397080052700e745003c,
  0x18180c002a08000491cf38082360489440114080c6cb0022e483c45b19940090080a26b0005f4802a08a680d000030800e9a4bfc007e080766300daa88012131f440046080774b0015d88062031bdc00820800071625f20800e08121400044f81ec002a0833811000348800e0ff34c002e08248cf000c30801e09987c003608000a70800971018e29002423a780010e08043a50482c4806c08042e30041048002a5435800180e9738003a0892fe3000024804408005fb0ac774801e1428a000cc08003a10c1a78841a4d107c04aa84b500000ad9dd6c008408002d746a8d4800c08026dd0078848038c6d924000a068fb800201f6dc800220800eb1002574803608b848d0000a8803c66a7a00002080044f0280b4800a0801b590051188002110ee4002408023b104978480525d93780002058fe40048080062f00370480100b32a4001e,
  0x2077a0002808018d711f79080ae08000e54d3cc4800605521800840802c69013ce0810408127210032c880220800e7100a95c8036528558001a05b21c005468807c0144aea66c008a362f90000c0b37e130000088438623f4800d8080871d0012c880221449b4001e080fd970003d880120829cff00012c822408051a700030481c610008000120802add010b6c802a024768000c2077b0001e06d53c005a0800c8307110080420372e4000e22fca0002808011c50018f0800608008cb0087b4803c04419c002c08787910000448010019bcc000e2af6f8001c01e840000c080a3b700208880300803703001398804406f7c0003408010252b62d8800c08000e50627c08042080139f0d677c804aa95a2800ae08093b300072480360800407011fe080d008000e308001190d41c1000c0836dcd000378807e081c19b000dbc80d40806e77003d548058080594d0005c480c0,
  0x80079d023b50809608002ef7d2b2480080253fc000c0800bc318c0ac802208198d30022f88018978e28005a08110bd00096c8008081a4c000a0800313195870803008047a500219080a4080bce1001a3880b408056d50103408138040c70004c080144d018768800c100003b0f1ce080020801f670057148178083c62f0000b4803e0829300010080038b382dd0802485fd580044080059905ac408010a2b760002408001af21d878809205968c001801c6fc000a0800647010d708024080014b01aa1880542aa38000320800d8505bf6c838e01f800046a046b640042080011911c0d8801c76d7f00084080018d017868802a080042501b27c804e08002a5031218800808048790104f88028080137b257aa88002081b1cd00008c803a3ecd60000e08006a1003cac800a0dd9d00020080e129000c10806a78e8440030066714001806e814002037ab4c00100801993000f3c8026,
  0x1c28700018080228500f720802408007550059888008021628000608000e5223334805808001df01d78480200801ec700115480360820029000220802eb9d56400262e85a8001608003a9014c34807e0806a4b0004b080020be55c004cb13f9c002408197bd00018c80920c24e800fa08002653e448c80200241040354086b8cf00004c851008313d300035c80282be6840072171cd8001a0800bfb318fbc800401ab8c000e027440002208846a3000024808a0697f80014a9cf4000840804e9b00087880280449e8000c08015910a8030800e50084c00460804429000b5880c85db398001e080040f007dcc800c0800b1501250c80364e320800461bc62400302ad0d4002007ae1c004608004ff00876081760801c2b001ce48022080064900bfd086f0094eef5000030808c080036d01f9588010080454901a8088036080005902c2448072a4e968000c,
  0x37bd6c0072734c6000520800313063fe48032080953500c6888006042644002a080614b000388802e0802b3d014ed4808608005b30152f080820800815006bf48038023c2400060802add01547080060800a970251d480f0080217303de64821a080028300cab0830c087d380320080e40b003088805208231a30000b4802a080b281003ae0803807e730006a0800481016dac80060ad43000780800d1f08d36080805dc520002208001b11005b4801408006d3002d04804e088e28002a0271fc003408007cf29d50480120a32d8003202cda4006a0800d8d406e008014111608000621c50c001e0f6cd0001c080095f045ca880240803127020910805415dd28002602821c0034080115f00fbdc8008080878f00166c8090081352f0000ec803a0deb100314080061f00c9b881e008000b501c5e8846c08001b700d770801a0800f7f01225480ae08067850136c0801008020690034e08048,
  0x2af0340006084dfed000110800c08013812551e880040802e0704adf080260802f0b021e2c80760802197002e688170067a68055e0803605007624803a08000a7c373c88066c0a104008008427810001cc80166d3830000c14eff8003804bfc8001217b52c001008094130022148038080023302a184803a1256a000602c18a00038080108700d1b08052080065508a98480ba17c4a8005c0801afb035de0808a0803d2100370c81ce080337f049070803c088360f0000c880d2b0e6cc00e8021e7c002a08002410b67f080060b96f400122f658000200801885103240802a01e184005a0811d7700459880b208002830800443018f9d003e02d788047e794a9c0024080070901c47c808c038bb40022083f8800120815f0b001dc4806c080374900dd9481740801369316e24808c0830acd00071c8066080159701759080946e31d80030080187f0010f8800c083e1790002d08026,
  0x864cdb00005480a8080044f080062f00396d002a080177b094848800c0800577123a2080562303d400820200d001a40800251248628836e0803ffd000e8c80420d2f6800be22b2dc006c03c7a40026084a7f70001b880760801d350ee9ec80660801d39000a50808c035ea800162f8b2400d408002f900674c80ea080ac7f001bb0804808003fd01dce080ae0271ac000a08773770000308044116cf800840800b2900e1e0801805fd10000a08176f300017480600800fef13e5c4801e08003cb00a1a0808a080ff4d004cec8062148a98027608062ad001aa481ba085ed8019812dc980018080013908001c10f0df90126080305b00309c808c080c17b000b8c805e08019fd0617b8801a0800c3103e0fc8022080eb5b000c908024080335f0056288006086b00f00014480260801fff05ee50809c0809215002c688052080050900936c803607a8f8015e027adc00180800af1952994806a1a8248001a0801c81002e54800c,
  0x8ee18002601f76c0316080263b00066080020800f5b0226dc80160800ae5a8015080300a9dd000143d69b8002208165790001148006030c78004a0818b29001c54812c080325d00bbc4800407893c03de0802089000d3881d6080003d55e274803c08005d10aef8c8096080d7830002688072080075701ea34802804373400120800481008ac080362786dc0060080188f0032dc80260803b53041e18811e0801c2b001a1c820607ca80000c25fdd8007e0800fb329692c800c08267bb00007c802a08000a708002bd09d401001e080189b09b20c8006080015d0881f8800a0800043080007f60b3dd003c08030a900065480360b0c40000611439c00aa0434e002e80802e1f00fe30810e525e24000625a5a80046080028d029784801e081efcb0010e08036125ea40012889110002698f68400b20801f7b005d60801831719000ec046c7801440801b4701b3b080f612d7140004,
  0xb2ff4c000608008cba3218880cc864770001201ab1c001e202f10001c02f988002c02d860001c41a25801ca8e92c40022087cba9000030801a08017cb09bdf480281dfea4000e08001070b3b30800c08192d3000ce8801c3d73a0000208043cf00519480c60800c6d06b3b080d0114270016a08016250fb8e48160086138b00015c8288080082100f11480ec184fb400220848d5700039080420c246c00140c3f94005408044db020fec80840800b9900262480060a6e2800040801c8b0a950080900801297149fa0801ab0c18c00a6080142f252ba0803e08023290026ec80d0089078700003c80020803d8503104080c008003b93862c0807e093bf29000014822008001c1061d7c81b20800449009ca0804c05e968000e08001eb01c33480ae34f570000c08004eb085148807839a1f8002408043af001f4080a008003fb06d3808054d787b8003208003470186f4802e,
  0x8003e50eba8c8052037b30009c080008b0800107255f49007e03015c02060815fcb0012b0808e0800a99004b54806c0800e5703f83480384848d40054561b54002a080088300c1d08054134dc8000659776400580800bb901985480b6102400009403e1a800562e1bf401722bd268001e99cc0c005614e96000285d8fd0001e081ef170001ec8044c3f484007e062690000a2558f4000625be7000aa0808105000274838a08070bb007b98800c09b5d31000010801c084558008008009590165388036080024100d69480a6080348b0027c0800623c28c001a05ac80006c082edd10005a880040800257a456e08012086133100003c8018080010d080015b0b082d00180a58c400ae01f14004a408027730009d8813a2eb22c001c874dc4003203992800fc517ab0004c36bd48007a080310902f6b48064423a140014,
  0x2cf118006808018c7016c188016080571300222c802c089a59d00001c815a10e270017008127d3002c30819808002e30f13608064358c9800021b31fc00165da428002c080fa430036d081080804165000e008424080002f08004930e28a90006080041908005b30083c5004812285c000e0801273001700801c08001d3007b18806c080016f018330800e08056ad02de3c809a2296200036080022d0193a4c00801c3f4004e08115f90013e880642c964000320206cc004608001cd021c30803e2317ac003a0b9ca0001a080148d0b756c81300802a01001b9c839e080013dd5eb308096021b5c003008006070b365c802e08010c10103c880060fbb5c001a0804adb000a28801c062790001808001753b5680804e080005303ea6c83480800347124224815e1cc898000a08f4b1700003c800872c86c004808004c11ef60480b44d9d4c003082e8fc004c0801ecb011cdc8024058d7c0014,
  0x8013f904b818804e0303a400041a8fd400240816ef500012c801e224ca0002003fe20000c080b1a90003f880ea080396b00041c83a80801b05004c24827a0803bb90028b0803e0813e8f00026c80040307740042040128005a0693fc003e393c980034db3bd0007e0805029001be4800e34d828003a028d64008026116400dc0802a8b02af6c8030080022d2520e4802a080045501b6488014080dc99007df080720801655007ad4804201ffb8001209187c000a0809a1300027080ba50a7ec001407dad401ea0807603008820810a080023b080025102c3e500581f9d4c009204ce8801bc0800067d53e80828608c40c0042d838d0002008395e3000310810e08008150088fc801c080017b08001a502790d000208003295dfc98807808024190031a8801c1718d0000c080e6630071b880200801a17003d28806c030d000028134550007a08de540022,
  0x181ce0000e0800139113bfc805e63592800480803fdd02abb880240800b51001950803c7e89e8004415d43000a60800e4b007614800611c17800a80806fd7000d38800208028db016814804608fb3800de080453100834c81b010fc1400e408ae59b000024813807eb04007ed1d198010e080aa170001a481c42ab8940006080312d000d28807e34c694007e0620c0008408bef8002a080065503df6c803c495cec004281b7080054b8fe40002808000ef014c10801ed2af7400180a1c04004a0802ce3000670801e0800e6b00eddc810c08002ef006cfc820c01d8040132080021d00c9e080ea0800cc704ab5480464cfbc00006746bd4001208004450205b080b621df5400280815bab0001a48084030f2400240802a1d02b014800c1c2a14001e080001d080004962df91000c08119ed00229880d212d9a400ba064f80011c,
  0x8005152b2e6c808208235000c6080e92d001af4800e044e280046080277f002a24801408546df0000ec800408009eb0ca7ac802a080016f08003470271c9001808131cb000108806032593800783935280108742698025803532804340801aab00e65080820475a4001e080016127c810800e11aa24005408008a51051ac804808000970800527027435000a080060721d7e88020080107b4f44e88006080313900094480220800e2f07e9488002090105f00003480060800071080062303801900480757b8006c080119b0328c0813601e12c00620e04500054084f38004608208310001ec80060802543000750800608001df0800223077a3d005004b03400dc0c8cdc048838786c02d00813c0100109480301b1cf4006608010c9003550802e080031d004d94807819170c002a0800ab557bcd080380800301aacd80804c08012311d9e9880300805e450002e880384eda980090086c161000058800a08025010013d480a2,
  0x8036d1019d5c8030081394f00196c808e080004303fb888030080266f000d0880a408001fd1125708046023b4401e24bc0400274080011b2bb91882240802c8700ce90800c8de2d8004c080399b003d20802c6db2d8001e57aba4002e0807861000f90809c7f59a800a802a798002608ab74011804b03c0050080114500512c801c916b84000208001070800481013d31008a04abc400160800329080043f006db1002a1a7d74005012040c00580862d2500003c805453832c0050027974002ec120780012080e4230002dc81220800a81001ee080a20b23f4015c1feb740028080fb470002648066080072759fda882de080135707999c82ac0329bc004008004a304953c801e0800f1700184880b4080005908001bb0450f1006e01d33c007e08004250c0c5880160804bb30015cc8008083a8f10004f48006291f70001c0800d850caf6880a2228da4007e08003f10041288002,
  0x801843034bd48022080025703c7b08078080024114be60802c33cd78003cd43d50002a02e52c0106080055d0425708038080022d377c0080186c82100078456fe000a6b0b71c00681a3944004c3fc054001e080181d06f8d0803808a7f9b000080807c1aeff8007e12dcec004a08008f50034d8805408013f3002830804c0807895000ee88054085392f00003080060800d0f00450c81dc08012c1000bfc80a00803a87010e8481701213fc036608006d923e82080a6cbbe6c003608946df000018800606687c000603771000628d5ee4000a0678d8003c08005930048c080080801f3908f93081800800035080024b07a751001c0800853007bd8801e083285b00015c800807a47c000a08009590ade0880660800eb7008e2c806021d7f4003e08002416ea41080040800b292aef88804a1a563c00e80808c170007bc80800800f5b01459c809a263610009c0365b80002,
  0x1dbe34003a13cbd800840cefd0010a088c7c70000dc80ee082272d0001808006080085986868c800811e2740016080003b0400f88032080015b06c65c803a01c920004e080844f00ae9c8002084db730002c0806608013f90207bc803a0801d53002b808044a885b800641a0c7000c00801337004d7082e2080953500f92480680be46eb00000480b20800d21011778802001d668006a01a52c00200801ce100127c8052a613400008195bf000ca080059f040df4801e0364e00026080085f03cd3c8016139038005a01ba8c00620801583003730814a02aa5400060805deb02a6d0801008c29050000908012a3b0b4000c08001af08002f501413d002c0800a85005a948048c84254039c032dc4000a08000430800137359641042c0800d55001e48801e080092f51b154807e026b50002408001f303f9d880444bc0e000240a5bca7000008804c08000a303be80800e083627500068c8048,
  0x80141b010b8480300ac4f4005a08008ad3b1708800e0805363023534805408001510298cc809a0800397087480803822f8100018080e0530002e08058080008b08000b501fef1000e1c4fb4001208017410088f0808808018430317a0801e15cc8401620539a002d21d251c00420812ca300269880583dcde80024d29b40001e18059400260800b0321873880c0175b5802d008002f5006cc882b605400c001e0801e3d02457080020800e1d0017fc8028080398b00a8fc806c0a61aeb00000c8006135eb800560b0b1c00a29b6b2800668320cc0012078b98002414533000340801e4f177ca8801e080001308001991fd04d002a30922800306382380030020a18014a0802353001f14802a190d700044220e68041adba1fc00162d18d800f8081800d000958800c036880005401a36800a608027b303c3fc80d4080094911270c80fc,
  0x5fceec000c0800aab0dc62c80720800c7306715880305a81a80032d64204001c08002a105580c81b20cbc3800b8027a98000c081bdf10000f0815c08018c7141be8814c0584800084059a0800160a72fe900000c8012019f980092194504000401d3dc00da0805125019e88803a0819b9100123c809602ab58009c0802467040e30800e538024010602faa8007a048c5c00420813b1d00319080700800061027150803226d07c008ecda4f0003830e50000840858991000028822e081474f00019c80401ab3a400b60984ed3000010829808003a1058080800c080005302adc8803c08024cb06c1b080e00800a63026210818a08010210091bc800e08010fd001d0080160cd77c013a03a6a001ba080037701cd04801408192130012d48022019f80005408631bb000048806e0804253002b5480160d22d000080708400010080010d018720808a,
  0x800ffd01547c8150043edc0042081794b000d48803a179d8400060871adf00004880f0080136d0030d880300804faf01db98802a338f1c0012080010103b0a0805002cfc0001c0800ce500cfa8800c2316900006c868d400200800259011fbc80360bd668009408058a90021908048033d80005405a318003e01d02400223aa748001209924c038a080077301f9e081a6b1ac24025c02174400740a29a4000c064c3c00160350d0004a08957c006a152e3800a808006f11fffc88042081ee930001d4803c2ff04c006602b11000800400f000e84b6ea0000241beac005a080055730f578802a06369400cc16e35c0010bc7e6400060800cc7008f708026080066504538c80420800503004040802e5897c40062081402f000520819e0800e2f027c9482c4080cc4d006a7c801c2ea79c0078,
  0x804133000af08012080436900581c802208008a56048a881220c4b4ab000004804e08010c9003598817a096c6b100001c81bc179f5402b20800aa90025d8815c08000e3080015100fe6100b40803517000988800408001cd00db30800e377fb400d808039b3004d14801c8ed9f400120800269079068801e08016bd29dbdc800c2239bc001e0775f80012080195101c854801208008f90bbd708092083b04b0005bc803667f5e0002e080006108001330bff950054080547100063c803e027ce000460298ec008a085c6630000c081860ae66c00320801ba700193080489824c000a20801d2300308c82aa3c9ac8007e041c1c00620800b111102b884141335400010080038f015ba0802c08003cb29c918802809075e5000018800808005510838d8801608000bf381a5c801e093f000020080129702ec4080e4053218001c080e34d0021c080c008004c7176f4080081a3dd000045b072800420d52dc0134,
  0x800745062958818e0796040268080cf65001d6480c608006790bfd00801a0388ac002804782c0020779ffc00160801499005430801a0806dcf00979480184aaa04002e08848e70000908024d8ed1800c60800407249f0c8020080169f001294800408000c707d13c8002030bb0008e0803e2901446c80240882051000024803e0824a25000cd080b80802e33002fa0820403e148007a080009714e304801e95a87801ec395a70005e29e02c000e0e225800c40800359cce37081b8080005957f500823e12396c001208131dd0001e0804a08001f386e7ec800409e2ddf00000c805408024f50006848026a16350007602811c003c661524003c08000d33980ac808c12d24c0018080b2c3000c4c805a054f0800bacfc46c001608002f5013e4880b60800f470172ac8064080743900b304806e09186850000388034080222b000c60803c07dcb8003032a8b801ac,
  0x471fc00a818b514003602e2f0001209066c00440800083032f8c809a081276100063080ea0805c29008a3c8002036358001c01eae000aa080032b194194807e0813b25000170802401c22800340260a000a2834d74001867004400380839b330000bc801c080160900386480380800b6f00289c81420a5c30003e3fdfdc006604b5a800761cd40c0074080031300908c80181abf24064c080033d032634806208003fb0b86b8801e08039af005a348024080d393000e148004080617900039c806e06da8000a20811c2300458c804e647de00006bf48e4002e08a5787000018804263c2ac000e0864487000068805432bff0001602b5fc001808030e50091a48078081157f0011dc800838240c004c082feb700081c800c1f2f0c00120b01c0007408345b30000988040023c88003217f35c0460081d71f00068480de,
  0x42d44004808002bd0ab054800802415400180801c55000b24801006545400020c67000022929934003008074b7002bbc8006080205f000f90803e08002ef0102348090034e8c001830e96c003c0800175080055d00c07500cc058504001e0819d2100009880c6080015b0136dc821c08007731183fc80f00841dd300008c8004080a85500045c80263ad9c0005a046024006a019b7800420267240042080003b08000710fc031006608001e708001f705f79d014c08032f30028fc828e0800edb0086f081b008002090473b0800408035dd010548804e092e2c002a09a83c3000018806808006c53ef76880101d803800240805d13017ca0800eb623c40064209b74001e5a198000066a38e4001e08030d7000528800e0e30fc001008168110004ec801808002f50064a480d808496af00030c81582da7d40162080051b037cb8821408000c70dbd8080800de680006608016e500715c8034,
  0x8017230042548032080042d15a8108012032ef400040e0c1c0026080264b079e28803a718224005c08003d1007684804e08101590017b080061e971c00060800e7d02834881920802f51012f0480661fd8d80060184c28002a0800137080022300df3d001c08008f503537c803c080051700f03c800803732400600880bf30000ec80d83b98cc00900809b9300091c827c080204d137d7482620804be9002508804a0819e67001d0c80240802203000eec80a86a2a9c0084080202d007e0480300803be106307c80c0080129704cb1c80520804a5700051080b0258bb000289a2480007ed55544001ed9f81800060ab84c005a08003130c3bb880261be4a4000608000590729d080100ba630004e0800f31208c14807206a7d0009c08001c1235e18810808004ff00694880560802239000d7c803406221400e00809e9500437c821a08000890be5c080a20800053031dac838428f0d40180,
  0x6200c004e08001afa430b0800608002c551c374801e71dd28004c080121d000e10805c08004cf3d0f5880e238fc1c00140807295000cec80be0543f00014284c380084080127109cfe0876e252bcc0006080023b04df388034080fb4d004470801408011471914c880e808305150002b8800208000430800097057e3d000a08001010d7100805a32affc005408007c900ec1c8060088f06f0000548030084c3cd000264802408004ff02d96c800604a9d000620800059037d8c807820686c002aab9fb800881e1ab800fc08018d7014ca08084080b587000228801a08004930ea074801c080058f27bcdc801806fc54000608066cd0117f080660801bd108fd54801201b480006801a35000100804db3000c90801e0804045002484836004c26c0282080002f08000b305f3d1004408001df06b498803c048a9000668c34dc001226bca00010033480005408000ad1f9818800248626c0010,
  0x800cf706f4c880443be2b0000c885478000a04680c0002080d28300026080a67a0f4c00f2080b9930002308036080033501f9fc80220800b7b0117c0801ea322ac003c041de4004a104b5800460801f750027b4801211afa8000c05b830000808174f700032080040426780140102118001008000c508001cd015f1900f008001fd08002810324d9003c0800209080026b008161005a2848bc0014d01dbc0028af2684004e080463d01c398803c08000b5020fa080728f40b400020813171003718809a08000e38791d4c05c080010d0243c481c60800047080007f05ee0102d8bc67d003ac08030950869888038080013303da088066127924001c081fb31000174802a0801db3012ed0802c0ae2ad300000880ba5e9afc007008712570000e48048081507f00162c80442ba3d4003408002e3124c8c800803fdb400284f9b3c008401ed44001833b93400182af93c0008,
  0x73f48000661de3c008e08000fb0bf9a08014158b78000402bb9000140e4fb80024080009d369e80810840981000100feb5000120815bb1001adc80540e0904005002dd240046113fe8013e2e1db400da10dc4801ce080430700114483c0a71aac01448f21d4000602b9a8001ccc78c0007417082800100241f80072080004f07794c802608003e578fff88084080cb1700880080100819ab10001e0806c080068583b1888006080d9f700018c806c08032cf0028a4801e080012500f018801a0803103000e6c8046086ebc30000d880240802531017b2080688fc6b000b828176000960800185080018d0160150030080019105e59c80203ad9fc042401b09c00260800d2b008d40809a03879c001e04afd000721052dc000c080033d29430c82a286c0f0005e09fd2c0278081d7f1000104803608118fd0002788010,
  0x8005c926cc1c805008006cd730b2c80360804555000760800608013810041b480460800de5005a78800229faac002408019a91c53948028080774b00237c88481cf5ec000406b31c00060820c1b0008b880420d8e4c00500c2e72900000480120379c0001c6a61e8002a082c6ab0002ac800895c3240022080004f05fca0802408002ab008a4881620811c1d003a14801e06df980026025e34001c0803bc301110c805408006fb04350c8008080107303c4b48042080739300c8088042324494002409ffd0f000014800c081b5c500011c810c08010bb01386c805abb5468000805a638002e01e174008c080075700574c809008054df0005cc802208000e5035940802006f7000030120560000a0800cc71bde0c851e080131900d090824436e898004410000678ce4c08004080187f006468801e4e0ccc0032392af800182544f8001608065210004ec8012080179f0198188068,
  0x99d52700000c800608000ef0361b0800e0c4d87b000004821c080442901f82c806a080091d7008d88074067660003a39339c000c0b313c003208002830117b081900800355a3a430836eb560dc01ce32994800722fbef4001018818400320815f7f000d70801c08000c11f01b88024a06b90006e08070f90176fc801c080202d001cbc800608117710001b08056659ee4002e0802f570006188020080d32b0009e8800a08839e90000cc809808005d1074e6c80f42179bc01fe080003d556aa0802a0c30b4002c2e6ad4004208036610005f080482109e000e20803001005f7c816e0591c003c005784000a81d7570008c01cd480006080570b00034480660b1580000c08037a3013688800c090e5d1000010801c08033fd064ff8806c289ec000140801b9d080e5880460803139000ce4804408086990015bc8034080003d080045d04a75500e408001e704b78c8032080013308008bd00c4310142,
  0x1763d8053408022b70040108066034714002ec44cb800f02e7bf800060803f8b006a4480060800c9104d0d080720800d87220b848030080009502becc802608000a7080045d0717a10126941624001c08005fb00492c801e37ed20000c080b68700af3880301c4a18001408038c9013180801c0512e8001e080174115c87c803009da93700000c80180800bb7005d3c801e05d9c000060897cc00480800f290f558c808a080043f1d91f080e63bcdd4001858110400848f84840024080048108e6fc82b6080138102d6a880440800053056e3081360206f40410080112d0026bc804c09510c00ea281778005621e4d4005e14d270003c05da38001208001850fe0c480a40801dd70cbc24801c080103d001d34802008016db297a9480283e157c001a0dccd000840831b3b0000688006080065b015dcc8006080d2f1000fb08030080074504c690803c0825ab3000818802e,
  0xcea22800c2080293f00a96c801207a7b000160808353013cec800621caf800141755d0005408000e508001bb012ad9001c080384b04ba50804e0805003000324802496b754001208370f90006a880620801b4f000d84803ca9e8a40162a445c80058355d28001a0800241080049d018b0d001608038570134e8800c080c9110015c0806c02fc880044ac6b20011208000a70699cc82040ff27c04ca10b6a0003a09a914000c080417b008694803608004a98ea4a8802008010c1184598807008004c7029f5880020fe11c002e0800f430c5b9880140800fe900320080824b8fac001e080f8f90003c08002080393d0068cc8030080082900503c807009429a300000c801e08012cd0063c0806e081095b000b14802a0800c9d860b30809c0805d4700129880521647e400328f5310001c044e08000edbd9ac001808407870000ac807208101a5001ad8804c080183700117080ce7f73cc019e,
  0x2ee4b80084081d0110003a0800408034af0022688024c43530003208010c9009094804c08037a90016448032248ab000720a9b2c0004024a7400201c251400c601f0d8008e79e1a4002c0217fc002e4c54c800080807d03017528805408058c1000d108042080194502a08c8018d1a07c00be081f06700024083900827d790000608486080524300f36c80380804b13001fe4800c08000b306a0f48054038dac0006080fe8f0020a880700801a0300e2f8804e08006175423c4800e0311c00010080044f3661e080660803a270007a48050053d64000c03fa64001c0800d2d0047348038c862f4009035b58c00dc01be9400120805ffb0057a8801808389800140800a970d87a0800a08135c50007d480360800137391560806ea2c4c4005a080aaab00b8f080cc1563b800be0807db7003c6c81ca0804339014258831e080035ba58d74801e08006df02fb1081cc,
  0xb722800500802b33002ff8801e62da5400362ba6c0001e039d4c0028080150506a0d48026,
]

theorem S0 : RSFrame.seg 52065347000000 52065347998024 0x410400000110500114004114100105515411154555145104145145111155555145144555545505145545555155555445554555555545145555551555555555154115555555155555555155555555555545155555145555555545555555555545545555555555545555555555555545555555555155555555555555555155555555555555555555555155555555545555555555555555555555555555555555555555545555555555155555555555555555555545555555555555555555555555555555555555555155155555555555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555545555555555555555555555555555555155555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065346991808 0x0 D0 7651 = true := by decide +kernel

theorem F : RSFrame.finOK 52065347000000 52065348000000 52065347998024 0x410400000110500114004114100105515411154555145104145145111155555145144555545505145545555155555445554555555545145555551555555555154115555555155555555155555555555545155555145555555545555555555545545555555555545555555555555545555555555155555555555555555155555555555555555555555155555555545555555555555555555555555555555555555555545555555555155555555555555555555545555555555555555555555555555555555555555155155555555555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555545555555555555555555555555555555155555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065347 * 1000000 ≤ n → n < 52065348 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065347000000 52065346991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065347 <= b) (hhi : b < 52065348) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065347 52065348 RSData.cov b hb hlo hhi
