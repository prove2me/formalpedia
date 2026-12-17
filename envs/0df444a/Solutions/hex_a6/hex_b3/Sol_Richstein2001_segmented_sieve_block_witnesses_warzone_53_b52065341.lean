-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065341
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:36.053302+00:00
-- url     : https://prove2.me/submissions/d37b0f4c-8e30-4f27-bf08-5f85ef7565fa

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065341. Every even n in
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
  0x18c660008c0b26237000008811e08008516109a480020820b4b0000e880700857d27000108804408018d9000d608064220968015c08013450023a080a4080a22f00083880300634b8001e3c812c000a9cec28007e08013810010d4802001b314002a08035e7000478806a083365f00024c802a08043cf006f90810e080a03f00029483740801639046c3c802208021f5001038802c08001bb6cbb10806c0adae8007608050fb02ed3480202b57b401da0802e57035bb881680800a971ae1a8819684f95400021419880010080a24300076880060f3e4c001e0801039020310800805cfe0004c08012cd0ed6d880661905b4004806ac4400140897b1f0000f4802e08006a333931880020651bc0004037e6c00ce0800b7b23a8c080120a222c0006ab91d0009a345bf4003240a318007c08006df061380803010cb600012028f44003816db3c160a,
  0x80345700d4b0800a080a70f0021cc80140322f4004c081267d001254800e08004ff3398e080460803e87012c9c80660817a0b0000d88078080058110117880d80273a8015c0800b03464e5084a612c1e4002e08072d70006a88062080045500e8b48010082cd11000414801a7b67d000eecaef9c00425e0b30003c090b151000018800205404c0034516654005017732c002a080075140077880247e667000d6086f2ad00011480f808055fd001094800c08bda4000a72c8e8001a68d01c001e05075800960b741c001e0802bbd01e1908028080003b08005e7088a4101ee0800a9f00820c816e0908569000028814a080107901be5480906514b401440800c773831a48174c67dd4001608373270003d880f02921b8000c0800251010d4080380800581082370803408003d1026d7880d808015b500655880060800161be75ec805a08009ad87a518804422b6700058a6e3c00090,
  0x2dde8003a0801733062a24801a080f463006200800452e408005a33c6e4005a0800233011550801a0401d40012080103904356880520800241080036d0213fd00324e9f70000a01a424008c0817cb700065c8172080009d5cbc20802c084f22f0000388028019bd80086082d6830002d48030594c8c038e143f700012021d8c001a0800d8b13fb08802e082d5db000a8c805a08660fb000168802a0edc84001422034c0010080039700c57c80180800347063714802613a8300298071f4000264da0c400660800eef0069f8802e08005db00d94482ba01ea5800f0080156702baa880900f5c98006a08000c1080015b01a13d0024080e84b0002ac80bc4f97d400280be50c00561d7d780052080f865000a8c811c0d031c018c04b244000a0800a970030c0800808ac381000070800a0818f05001aac801e0800f53436ce080240800b7b004c388036080341b001f5c800e,
  0x698b4000c07da1400164b0810007e027c2400560801b650861b8801009b8980018093926100001880360803bcb012864800209a94800520a28ceb00000c80ba080223900405080d408079f70033b880820800b11007d64817a0807fc30045f08156080052f646cd4802c801f7c001e13d410004002e6b00014081430b000bc8805208001cf08d324801e6abeb8000c08014a1005fd0806e33031c0102026750009ad224b4000e0f54e0005456a628000a08027c1007bb480200226e4013008002a101578c824802473c019008019b5003144806e08041ef02cc388060398b48004201bd34004e060f38000c08002a10a394080100812e230001e08068047dd000f608000b57f171481f60aec78006e06d964000a080189b0041e88012080568901e0b4806608005b3007ba8801a1ca93c002e080006b1924088042022524006e,
  0x83cdfd0000e0802861c4d0008c3f111802ca0800f290022dc81741b95fc00126564e80058092a18002a10ccbc00420818c7f0021f080200800a7b98477080280800c835d8b80803c30ed78004a0801697002df4800a0807f5b00072080e403aab8001a080d015000c74803408130af003cb480de13d6400200080042737ef40815a0a8bc400c80800925003c14814845372c013a0800185023af8806a383fac012808040df00f554811804fa1c00120851c73000180805c080465d00eac88072080074b00d6b480546067b4000a080069d2478a880500801ad5000ad8802e08daf63000024802408652c000e08001990109d8802a08001bb04130c81246dd964001214d9a8003e2fc924013c080010d017e2c82c6080430f0009c880720c8625900000481240836895000174811c9f3e0c01b0080047f00f1f480461a97a8004e080a59d001704804808789710001a480bc,
  0x8041f900ff9880120823add0007dc8456081b4d3001e68802a63578c001c08008290de1448062062188019808409ab00009880100800b8d00ee088014080a289000160801006ea0000140801639054808801c0800eb7006d20802a085145700012c8030a2e94c005c080079f0157ac81ae1fccc800c0846a08005c0800ce501ee208028955f50007243a60400d80800a7b00a3ec80f0080016f0f82bc8012080281b0011e881be08004a905375c816c0800065080008902451d001a04243000220800b3f0087248006026ee0005466787800320801f7500980c800c4aab5400540801c27002a4c802424dd3c012c01c9c401c87cdf6c00d208030bf00b2c08102085b04900004c81bc08bce31000034809402e2fc003c08010bb015e6480547261ec002408003a191cbfc800c0404dc0042080085300cbb880240804831001ad080180804ecd036960804a1eaf1c00a0284acc0056,
  0x800e9507204c808e08f8285000060808c08002a511c1e880f07e54880408080393d00dd088168082405f000088812c07feb0006c08002ab006bd8804608003a100b574802a085ff80030080289f036be88044079e50001e080cae5004f24801c03cd1400060806fb5009e10802408004070c2da8800c021450001e0c71f4005c080063d16e1cc8046084f9000420800151112e0c805408104530009e4801408006d305365c80640800071080009704aafd005a0800d1f029160805608045e3040204803a080202902eec081b256bc1c0328295a7c01b6080006d066360813208138230001bc804a1d12c80060080013908004eb016689000608bf2e500006480d008527e300006c805c038464003c0c67dc0004161fdc003008295910006b4801a08000d301c63080667981b4000c085bd2300014c805a0800d87013228800a402f84004808003e5100a9480123599d001a00818e8f001070807008000b5114810811c,
  0x807a5f0004588066080478303af8480185aa9fc00820805a3b007458806c34b3f0003c0266b800ec08023450a8e0080700800047b81be0817a059e2c000c05402400d2032eb000440a33b210000088004020a60002610000472ae0cc805e0801d1b00178880363aeb64001a04163800420a41dc005a08008bd2e31008148080018d00f5d086000318f0000e08004430568b48006433ce8001e040e4c003608009eb0022a0802459a6b8003c080f0a90005608022092244002c052acc000c075e74004e030ef0007808017f30075e0806008014e7005660801e032804007c0801d4b08e41c801e9ce790003808005c9017800800608119e10007b4804262809000220802cef01497c802c080003d08000710bec550054080748d0052cc808a8777d80004080007108001a305e2f1001e080092b02eee480360803299000f488024080547101f1a080861c27fc000c,
  0x800065436c5080324fa98400de082dfbf000110801c08000c51be29880a208017410016748014b10e8c005a0e342800340807a5900ed90809040e2d0001421eed800100802ce102fad8807808017a5218e0880060802eeb00ae9c803c085d4870000b483000ce5ec014c080004908ef6c8012b38f780010ace1c800120800e7100c1a4808a0800161c9c840804e08003f10136ec8002a776a00064019b180002080159b00239c811802e47c00300be3d4019a080011508001b71c57f101ec0803e77000b088048080017f011fd8800a0816fff0005948042435990000e6d3c9400a0045abc000e08263f3000098806a10d424007408009c7006644801e080004f6f63a080341ecd98002a0800083080043f034015003c769e3c0018060864001e08020b904e18081320802b27002a3c820608189b300215080a2080321500c55c81200802149013c3481180834fc00060843d350000908014,
  0xd94c28002a0800097021ad4802c08002f500598c8040080074b0e7264805608021e5033b50801214735c001065f58c005408013f900ea0c81be089f6250000e880a63dabec0096048ab001800341d0012e083489d0000dc82500800a1f73a3f480983394f4005a0804b6502d430800447fef8007a01e94c00160800971047148805006ae0800fc0e0b7000a835b820016808003010073d08076080025f00aadc808609d25801000818ed5001428805008032590829d8801c08000e30acc80803c0231a8002a084074d00003c80020801f01030a10801c080021da651088048140c880020080615700117880b82030e800780801a23000b28803e03a5d40028080010f24c714800210545803780802f2900b3d8809a094032300000c801e08051a301ea38807e080059905670c8012c91848002408934fd0000908056080058f00d4bc80d221dae003d2135c440016,
  0x612318001e0801fd3003a4480067c7700003c29b488000e0f26540172093206700001880ce0803b1b014a7c800a0803853006378806008005bf1f7d1880500800e8701083881ba0810e4002a080020b1002f08026080150500199c801c08001b100936c80180c981c0014080c013000c64802e08724bd0000788002031c1c000c0800e71019fc4805e30dda0006e0802f7501fdfc803c080046300509c818c080022300a9fc827008006b946d14480520802149008070820c03bb180094a77b100002080089b001dd4801c0802a97098874800208047ed00173080a60801367001dc4804e223db800982ba548009a08ef4cd00002480ce3c435800224009440030082d27500006c80840edb0400720819d2700040880682aeed80094080faab0003c080e00f2b0000d608035bf00089480aa080020b2aaa0080ae08040eb032e948204080071f14ddac81120803f91000d3880c80809c2f0001888010,
  0x9bac0800220801087000e7c807408492c001c0802e970005c4805021361400280800e170061a4800211a35000280800d214d3be0801809fd5000da08a90b100001c801e0cc2c0000c033488007605592c003e02aa40007c09672730000188168080041b196728811c02d7c000a008002ef0800373027001026a04e1ec02760800107b700c080441804b8002428b5f0004e066974006a080179f15b400802c080015d08001851beeb9002a08183bb00028480060809ebd0080988022058a94004e09bcb800ce0835d8900012481f808003350102648058080a7c90010a481d67f7d80003405350800567fe244000608003130050e08006871fcc00220823b0003c080fc59000ee8801a0842bcf0001cc806c4b0cec002e9ebb900044109da804ea080035f638f1c800208004e164ab108052080031d400f5c801e0877f21000090805032f1d00004,
  0xabca4001e08f0a67000038809ccd0240000402fce8005a083210700048c80480800be102d81c803c1511dc000e0a6420001808004a946d51081248b4388013408002ab00a90082328ca4d40006080016709399085ae02fbcc0006080031306b468801c08564d1000030807a08013490ff9748004080c7a50003b480260802c23005038800c08030a9000710805e08b7df3000054805a08036230366608050243b800016d53f54004e1ec2e8000c08006550af6e080440800985418898802225b74400320847ae30000708030759b30003408022a3121fc88026080033d09da6c800c08000c10126dc813e0800fef009088805a0807f6d01778c80304012cc007801c6340010082a7c00800cd4b3b00000484f60803f79008418815c08000a729b800847c04bbd8000616352c003608001eb08002cf05f211000437a478001e0802d4000c0814927001efc80080802b990005a4804e,
  0x14d2e8001408002dd009500801e080226706806c801203a160003c080038f03fea8801801bba80042080995300026c80ca080025100b460806e1430e401ae08004d53b4ca8801a0832c51000344805201b5d0033808003730348e08030081297d0002008060084370f0000408168080006b04829081ea08068d1002ba4802a08000a7462cd88066080ece90004bc800208007db4ced18807c086d3db000180806008005090a584080260800d4f0c25ac802e080017b3239b88042770a0c00120804e53001d7080c0cd0770000e24d59401f6080521502d8e880145ef4c000400800e574ad84080260806d7f00a084801208051a1009650806629d73400a60804a39000a0880920804de1000554828e0b6818035403e71000220196d400180801b4f003384800e01ebc000580800029080006110b5d1001808003b3056ca0802c02a1d80016080191500a80c801e01f860004e16b6fc0006080032b0e4df88062,
  0x3368c0042080949700401080a8080020933ae40802eda1fcc012c62c6940036086ec05000060800e08045d9005af480060803a2b041c9880a60804dc9006d44800e1a2010003c14ea98001e0801ca500109480160800713017610802c369d48004008009eb002a78819a080016701bf04818a080011901c47082e208001c9036bdc8090080017505d414802608040210003e08006148ba4000c080030501f93c804e08003d10780e080d839f190018a2b8e4c000e080015d00fac0801601ba8c006e37ee08004009d9e61000018803e37b11c00400387e4016e079fe00026029a9400400802719011cac8008080406700508c801c0215c4007802aa8c00780fb01c0104abcbcc01865314a8018608268b5000cd481ba080b309004038807208016af1380fc805403693c00060800b1b00174080ba08000590afbcc8162080045d0225a880120809c01002d0c801e,
  0x8009a9003b28804e787fbc001e0800305045ba0802a05e85400420c54a80024154800001a080287500c5e48036083ed1f0000e080180d2d10000a19b98402fa0800223019668803c08296150000f0801201e84c00140803d1b03eac48006905918001c08000c104bc6080081a9c30001e16682c0022b4a11000268b328c000c03274c005808008233fec648044080fb2f00062c801e0801091008138800c0802203001a20803c1cda08006c0228d0000c080046901ba1880f04feb9800964445ec00ca0b431800aa08000f10de584802808002f92be1a4800683d1c80008088f2bd0000688010838f9801160bcce5700000480100802f09000e64848008039e500a71c802cd80d6c00580867aef0000248258080002b08003010799750002082124d000130808822632000080833b0f0000d0800636e1bc001e080059300398880121ba94c0048,
  0x80010f2fa94080968c7c4c01da08321910000e0818c50534800ea0a06b4008808007552eaf048012080052f010bc080680800c116ea470805a07357400640576240042080096b002eb0800608158ad0001bc801e081634300136880240800b2d4f1fa0801e0800c31015054800c18942c00740222dc00520800017080014b0fca81009e0bc7cfd00000483ea082cbf300005081200c9050004008011270035d0803c095838002408020a1002790801e0cd38c00ae73a268006008039910005888006080035508003fb016a7d0008080823300271480165a3270000626bf74002c1f5164007c080059f003c9c8014071384000420da2c000c0803c6b002dfc807e08008ad036ab0801208051a70025d4802a05ec680048080c205000138805a02a54c00aa0803f3d00a42080e40b47a8004e089945700004c804c081eb510002ac80a408134d70002a4813208044450009b88574080385f0031b0800c,
  0x80276b000c6880c605f69c029a080024b01e56880ba082b169000074802208023530008d08006080071f00aa04801225fa400012073014003c080098507f74c801e08003a10d84c8800e08021c70165ac8054083899300013c802e08458090000d880780800e7500a218803c02a420020c1eb58800cc0eb490000c0803401001ac88004080050b0098108054084a93f000048802007653800be08079af00c45c80c608020e30026a0808c0691e8001c08003f5004fb0802a08bf585000024804230cf480060389bf8001408061870003b080367a873c029a082bd00022080a87d0046bc800c080a5d3001dc4803c026e4400183c1224003c036c0c00ec098625700001480300800443018014800a08000df36f738805a1ac67c004a0800713006320800ab34dec003e0ef410008806aa40003c0f0bb8008a0807d1d0001ec801e0811d11000d08825204727401ca,
  0x800f590129d4800c080a3af00026c801608852c1000090808c35a6c800300800d13002a0880a2562dd400e8080036d03d61480120800d4f008d60805a3aa3340030080132d0023dc80da080d26100017880d8080056569f4188198080092300294882d008024b5000c28811406b9b00004038d1800560802cff00136c804c0212f4001a08045c70009b08018080009501a980804008003c7020400803c080689f000558801e08064c9000714802a080118d00994880a83926b801ec0800c2f01df10809608002f932616c8048bc71d400f601bb580032081561f000a9c800c080062f00472c80040807a0500093c804e08a6b3b00001880501011f80024080013902d8e0800a2e545c005a08ce9800561a3884021a08033b9000a08810404bdd000c0080058f00467081008c8890017c080277700147880180425f80040082141f0006d880180800abd00f588802a08008c30249e480260804bdf008f088048,
  0x80003b04b4208026080079fcaa3a480100816cbb001cbc801a027e8000640801f67002e38800802b828000c08ed019000010801208008531dda248048080a355000a04844842f66c00320801a6b0b538882580816c80318080eb09004ac88024810ac00028222ab000360805dd700e274804e0c0be8000208033f100340c804208002e70615a080281384b00002080033b29334480400808759000e94803803190c002a2276780058ca10e80048080bf3300028880500800a7b077798807008102830002b8808008012af00248880a090b268006c080002588c6b0802a1fdcac006008066b5010d6480de081d23f0001e08062081b4d500041c82c208005d50186d883d2080ac570089dc801a08010730a4480806422efd80078621e88000e02c774002423798c000608c4d3b000068803c080404300b1a0807e56b97c00360801acf0504588004109d1000500801ba70ff0b0801e,
  0x800595007cc08114d9fe9800d60be05c006010000132718cc839e23a5900040aacaf000e605c3bc02260800fb5009558801a080b9f900a5bc80880ca1ac00f003bb140032080badd001130803c08046d300129880460801ecb16bb4c800c08001c9008ba48078080b01500b7b48020080047f026fec805e08e282f000018800c08001e705ea10800208351710000ac8060151c94001e08567730000b080240815f79000b9880061beaa4008a0800653003398805a027bbc001017a3e4002425676400fc0800bcb003a8c806608005cf00ec888008163bc801500808d9b000238810644d5f40198081587100143483bc0802b3d002e9c8022046440000c080eea300043880121377e400a485f7e4002e0800f0b058c2081da08002d7080048b0070a5001224fc48004a90ae74003c0812479000eb48024080076104c07c805a04a380010e086e84000a080008b1877708018,
  0x8ac6dc0010035ba4009e0800115014128802e058e3c00f008027c100c3cc83061d0f700020049df0000a080055d002a9c80180802e5b0050f48060049e0c003292e0a8000a168f540026a55df8006608009050843a480060800a39001db080a8127e400016076d7c001208008dd002a908014080051110f618800618203c001e024280001811257000284a430000320803ca7002d0480f607e23000880800cfb0023a08072080112d002f3481041d46ac02d60800985003a488516767584011a080044957a0e8800a0803f3d00516c80428b4430000e214afc001201ba90000c08009eb00f99880041a0f100032cf3c64004608e740003c08004930158e8801e0801c13001df4807e1c4010002408012d1019938803606c4a4004e082737f0000c0801e08019310589ec802408002510f58a4803809afeed00001c80c6,
  0x264c000120db9fc000e14108000040801d411859b8800ed76c1400120810a0f000208803005e028000a0809151003e34803808121af00031c8040027ce40020080a29b000f648022080036d08006110063310050080016f009c108006393cbc0054032534000608001af043030803a08005a72efd04805008036cd0048d48196080015d00f9f0860208000c7025124802808012710057b480320828bbf000098806a0864def0000fc8002c1fa20013e08020270a6ccc80220854a00032086f8c002e0812347001320800e2746dc0010084cb910002dc807a080039703a610810202eb7c00a20801337001fb8802208001c90800463008cf500128169c000020800bfb05b97c807808004bd00307c802279ff08000208005ab002e7c80b2080006b080006d04d161002a0800133036d44801208000a708000d301c969009c0803a87048a50803608009d97dfa6c804a6e17900046080152b00ba84803250d28000be08058bd00051c83f8,
  0x224bc00425163580094074e2000320802069000d4c8058081f84100030c807a023be800a60803437000fcc8050085c3570000ec8004080122905f9dc83c20c64a001d408072cd00a8c8815408035dd00057080560800fd3013a0c80240804639000764816206770800040800c77004d10806c0800f5300124880440802c9302f8d0806008000e5080020b00fdd100600800251980ad080040823765000f1880060800a93141fcc8030500994000c080013700ec0480540b703c003c0b7bac001e261d680044080011b08003010293c1001c0800b470016f8807a0802d490005548012065db0005408000c5293068804611a5f4009c089a23d00003c81ca0e699000e8177960003c0800bfb0106f880300801105455148801a0801741056f24800a2ee90001e6080008b025cec85220800b6f0102f0804e08008cb1329fc8020080080f02f054808a08096fd00310080120801b6500116c801e08be5ad0000a08018b04bf00058,
  0x8009710d239c806004d85c01580804c1b000e5c83e808002ef01db2c829054ad74003008674b900010c80d2083cbdd0003288012216a9c002208522c100003080a8080909b00240080080d8a9000160801733050dcc80021779400058cd851000661eb0c4000e6ca1f8002e080044f2abab480720801993000af8809c0800cc7002e508024080006508000670394690030041748003e080076d0033a480126cdd6800340800e27001e0080120800a7501842c800219a348001c0323a00020063920000a086427700003c80327045b8010c08434b900027081101c66f0004008284db0000908080083cb8f000070807071fa300402d23bc4000e063f50002808017b3007920801807665001c808007cf14d1208012080487900045c80c608006a10834f0800e559954007804ea9c002472c70c002217a468001a0803c43000adc8036080491f0003888036,
  0x1c4ae8006a8b7784039c030b6401980995c0100000c8024090142900005480024fa0b000360802beb01333c80120438e0005a05510c003001e3d4000a08308710008e88008080063d002c988046080628300330c8042080022d006a3880800a34780024b09650000c024a1800d676a244009069375c00b40806f61002ab481ce961c98002a08509db00009c80021a9270009603064400b4080fbe3000164809a0800167099198822a2e98ec0262080014b0452708116028a8c00160800313042318806008762c500004880140808a4f011ab080900800bcb4906d0800c130d38001e0d2a9c003a039c18000c8c3cd000260863d4000a08651f70000908038080594d0002e0803c1c6b0800420ceddc00180c77107000004801003e15400240506f400e499da1c00503ddcb4004808197e1000a64801c,
  0x800115142524800c0a7349100000c800e0801421018050801608005090142448026068a5800240806dcd010570803c080014b09e018801808045af0208b8800a0ffb3400320a0c100042139eec00220807eb900db78807a080dcdf00777480160c043800621a5f5400c0c5c3cc004608b0deb00001880120800295825d5c803208082df000230803a0225e4000208005110096c8809a08009551286dc801a10c39000de046a9c001e080074b7feb6882d6080018d0b7634811e0806e03000b70809e0c1b140120ce6b8400840800611007a5c810608015c5051ba08026ceb04c004e9d4f1800040800c0b02f010807e930f6c00a411bfb4001005c6ac002a09c6d81000018802408cf700078080003d0d59c0816e02559c006c07751400060800a93021d8080065cc4e400140800af1009884801e0272b001080800065095800800a0cb5a4001a,
  0x8047bf000550801c08024d70007988036080050333cb1c801408049b500cf74803a08176390000f0803008028310169b0800c03eb98000e0801b2300136c807808ac28f000074801008012bf02aabc802011c8fc008a080008335f098808a557a5c00280815749001b54803e0864da5000028803a90651c003808621cb00002c80b4188c1406e40805f3500377c8010080336b03c5f480320818c710013c080fa08003fd08006cd00537d001e08ae61100003080300808c53000750800208002d70d3b6480d2890f380004a50a8000741f35680006080046306cfd4800a08000f1030228800c080354101f020800c08002dd1476a88024adbb00003eaab094001e08177df000268801c08036cd0220b080b4080099b1b66d8805c07c99000780802a97000700801c08002b302104880120804c7f0011f480360800fd1003108800c08004a306a260801a0881bc00760ccf00000c046398011c080033d367ed08166019b240690,
  0x811a91000d8c8054080032ba7778c8140080073700e06c820296c3d8005a080642b000aa4803262a8f0000a7892c4000c7df874003632ecf8002a1f89fc00909cf69c0042080006b101ee080020801835007ccc83c60a9490023416a768006c081048d002530800a3879e400180e60c4001a2961e8000a0802b27000834801408004497e4fb4806608160c9000b3081e6377dac002a08036af00721080160232140030ae6c6c005008004fd7a42d480280801381000b7c808c080074b61d53c809a10001f304a5c88060b68b18003208108df0035fc800a2986500066080148d005d3c800608ec203000018800e27b4bc003a080470f002aa880140631a0000a080166904688480120e545800cc0800eef039ff0801e0802f110014f483c20807ed3000350804c07249800081e22e8004673179c001e08030a900126082be0801aad15aa7c819a,
  0x856e0c0002369d58007e08028bd002ca4800a0800355080038f00bef9007e08050ed0151a48018080007f08f814802a08078970034f8801e465a14008408023ef0125dc80600802573022b0cc04a207cb00028080023300a86081a00800cf11bcaa08006080476f04588c805e032f5801a608006fd01471c80cc0800a67087c7c818c01eadc000a85e46800b40800f430d4ee0803e03dd6c000a080295d03ed9080840533e8005408260f5000060801a0c5b4c00e40807a1b00735480422484a0000a080017b058f2c836c08007eb13e024800e08013d9006b3880044c2a50005c08006175646c88010081bcf500052881bc0683400212088775100001c80220f4ae80014074ed000cc3c4118001c084a4ad0001e080e09e5e200024080006babfce8811a1a0f24002a0801a35000c5080044091e80098173c480040080e3fb001f38800e0800a6302747c8036182210008e,
  0x800241024570805a0d77840024043b24000601d35800261a984c00481cc0dc0016080092b383700805a080048100479480b06a1adc008209f8e800de0800097051edc822408027b900941c84480d19640008080d45f00040c802e096374500001880320802351007dbc802e03b148001e0818aa300027c8018081b1c90000fc8042080374f00076880720ab4ec000211035003360801c0900398c802ac6e1d0001081abf0002a080514900093c802a2c0148000605b1940002044e88000c1051a0008a0c35e4006607934000580976b00066080023304bf0c80421f2fc000021e7dd400700805e130007148006080030500fa50806e0802db5051c34804002106c007e080238311f058809608016a90023dc816a0802027033ff8806a080109100849c81aa080397d00621080a419efb800c00806b4100278882ee080055705be148028,
  0x943e40030442e74001e08005f30032c880d0080817d0003a8806e520c1c003410b954000e164488005a05780c001008005fb003f0c801402f47c0040d40afc002408008f503c30c802a152370003e0801025000e0c806c080137b026044814a24450802507f3ba800143eb36000d0019bc001b8080486d013370839408001fd14f148803821f008000401ef300084038838000e18cc7c005a08016970fa7988010038bf8000c0810b25004f20800603ea0c001839c8c400260800755005a2880700ff5e80012080cca30013ec8008221fe400480801e8900355c80162fd4c801ac0902ba5000050836008015f70051d0800a080136d20a564801401b9d400188afc940142074f40002c080299b0011488054080042d0055c080060800b510174ac802808ebb400320800db7005680805a18da54005e,
  0x67ff380084778da0003208297a300026c80120805c6f027328805499b1b000820810b95000114807e0836e7b000270809608005cb0729e48042191880003c0800b2d117af8802c0806e81000490800408296b10002e880060800b1b0c8a9c809008140330033e480320826fd50001a880461280c4001426125c018c08003cb007a748040a40bbc000c05c07c003c0804ab10008c4800e080013dad4fa0801e0851b400426f06a000040602880164076d50006a04d97c005a080d721000e888104080118d016d008040325680003216e4cc00d2155e5800220800e9500144c800608065fb00b178800e0800d2d00791c801608001fd08002c5011ee102c008027b304bce080be0802c5907905c8414080f96d0020ac802408039cd016344801e0800aab0081488108a463b800320f4ce4000418800400240800c6d0a5a5c801a0800727007ac080240c4c48001801b9280102,
  0x8194890007e88078092ed80066055e1c00040846e2f000054805610004800400807195004de880061f89cc000855e4c40010080b07b000dbc802a129828001e0515040018080124111660480320800a75025b08804e6603a4008402f584009c0800bcb002ddc8034080619d00bf648012080517100519080d2cbb0ec02c40800cb904c1ac82f02c07f4001c07358400540800dab0049448030082197d00030c8026044fa8000606b944000608034e10021208094584718009c0809fc100df8080da08008c3052bc481000543b40002c7e6380018064a9800ba080712100995c803408007ed025aac8002080096b001958800a0800125080013312311500920805d310002808162ce6e3c00180998fc003c080075509fe248016080058f009df880540801ac9179340824e1acd1c034e0805b4b00cf08804619143c000c080076d003e348030080125f001284804e,
  0x800fd3018fb080ee080028d0058a4805c08040df00670c80160800c6d565fb0807a097c64002408be65d000064807005febc004e0826fdb00016880080b6a93700000880d208200dd00010c805a08021130008b080a00cbcd001682e0ce0027c3db8b800c2080214f004dd481f6509cb8011a067404004e081bc37001248804408020110f84a08024037058001058ebe80014363ad000662755ac00660860d25000098806c0305600028084a419000150802609f2d0d000014801c0889cef00002482000903e8b000014823a08000c7080017b064d49000408001fd023b50801a08368290002e4800a08001e73223c880300862ff30000488006827b2c00180c6f3c000e098b6890000108028336c00010208001f732d78c82007e3c4c04682ef66c001208001510800277087b39003608000f18ddacc803a08037d5050b68800c1fbb1000660800fef08c37c80360e51e80078080015d0e9e3881d0,
  0x8000a37bef80805202337c006e2dc10000b20a0f8c016a080cbd5000418800608095270077a48082080010f0800577023b99001e080109d577914801e08004a30d3140809608090b900a7ac800e08022bd000d58800608053fb01901c809002414c004608001bb080062b00bc4100320802755012cd481fe136de0016e8604440006081b9d7000368805a0cdf9c008260d140027608000c12c8aac8074080716300cecc803009d91c001608002934c0fe0801e022b3c005c0212cc00e292e09801dc080f0170002f0805808003f1547ec0805c20f3380012080e86900064480940800e2101c494805c0804f2500d2bc80460800059575388803008114dd00052880e45b20900144083bfdb0000488122d1dc0401063ac2480224081f90900011080280806e15008220805651e92c007863ff44002e080013d0350288024080007108000df95c5e100440b35a800165d555c01b2465658009c,
  0x800a6f00db6080020daf2c001c349be40048271a04001e0803a7900076880080b3a88003c3c8570005e50af0c001e080cd630005e8859606301c026808006fb05efec8078080163d003174802c08003f57f094c80040bab4c003c05286c01460800ce30379b8803a080390100789c800208007cf00a09080365164dc007208df800012080015b2ac7f48048893ca40024057f8c001008029bf00fbdc80560800d81002288800c0809e170014e08016081136b003a2c8026382af800160731c4008c08008ef01292c80540804799012964802a0802903003368801c08000250e44b0802c04cad8006a2abb8c002a02a03001920513e400a20f6df8022e080011b017064800608073bd000420800e080383503aea4800c0807edf002f8c80240805c2900ac948018c8d66400cc083c9f500028480a00801f010ee4dc808408100e1000a8c8080080aee300016c802a,
  0xd9b32c0084364bbc00240801e2f000a7c8016d575f0015e0ea934000a080008b08001c901f68100847f9a88002a08007d301940480b008040310004c4837c024e1c03a409086e300001c802e0858c45000078802c080453100a270803617778400cc082904d000814809425c3bc0008080046900946c80040803e29001efc802a08003cb034b18801a081071500026c801ccb39ac00360658e00042080022d5b13ac801e0574200036076b6c002616c858008a60f94c00a008013d5006dbc805c37085c00a8080249b00bb84806a08009ef072078840ac3a21400f424cb340170081fcd500076c804601c2f000324a5d44008208010fd1d1ac880180800b5d07a83880d208045d90262a4813a77476000ae47079400120821ab70000a080942b8b28002a70b3540072158940002c022a180054080095f042d4080ba08001850696148016,
  0x805bc9000268800a052974006c080ce7b000534801408014e300226c800c1ef40c003a0801855000b8880a209756c006020fae4004802f3340012020ee00018080279b0010b0802670ba3c00a208007bb1a0f608054080159701f268800a08002dd02831480140919cbf00004c80280800eef33d7948056d4254000100802d3b0027608098080bfa10029f080d00559b000c008002b30062d081700800a75019550809a08b8cc01b2030b18000a06b004049e0880fb900016880320d1dbc00c028763c002e4000003914698c01411776000040801ab9166cf88020090e780004376170003808089ef000b2080220cddf400720516d8000608018c7008184803e833ab0006c045058008e3098dc0014080038b009d6c80220ba33000740882a150000c8801c080074f81a230806e01e12400100812505000204803c082b30700009c8038,
  0x3201a800eacecea400fc040a94001a08004d50355e8801e25eff400180231ec003a6461b800140810a11002110804e0802bf3003c14802203f090005008000b5016c7080040802af1003978803208001c10f8d8c81e404017c016405b45c001e925448000a081d7bb00066c8054221124001e496d4003860905d3700004c8076c0c2e8003202728c008e08a1af5000048800808001fd0a8ab8808424c05000b4088bfbb00006881dec6a4dc004e37ce90000e05a1e4000608003f5d8f9c88004080b0ed000240802408006d300d728805a08001fd031ca480d40af4e400300aafb4005e16b90000442e5448005a4b4d1400fa20d27000080807e61000dc0800a08016190169a48036081bb830000c080e60803a510047e4807e0897c990000c880e4357650046091fad0018802daa00052082d5f900009c8002,
  0x80003b07418480448ba5240036037ef8003c080051500fc70809a080655300024c80200804c0f001234800a08005c920e0688026080e37d000cc480460a5e700050082ed57000470803408002ef00d368803c08057070004b0802a01c38c014a08010c10022c8810208d946500003c806c080dd350002c480d2080020b062a788074080120d025040802e082946d000564816210362001a0628ae000c0080c371000520800a71f1cc009870878400300803437077ecc80663a0870002e08113cf003cb4804402e1ec00ac08003b9003d2c8018087c93f00009c804404e5bc0030080205f00a9c4801608005e700dd10820a04f6d4001a08103e1000a78804e0a190c007e49c610003010e4d000302b471001a208000650fff9c82a808005b3006ed4805402dca4002e144cd80042080227506aefc80b008486470000648018066a7c001c3ef67c00620834c2b0005788058,
  0x80017b017a9c80540800a8b00426c801488f2740070080558500236480620800bcb003518818c041930019ec4d3cc03424587d00094081d7cb000078800c080059fb01390802408dbdd9000018807e083dd9f000084804208000250800293267d990066080084104e5dc801e080759d0183c0803e0800eb70275fc8004080085d0303e4803608002f9887970801e0806d31000954803206be7000c608036f700116c809a080030102a6f08074080035f472d6880b80800cf70730f880bc1b6620002e2e281c003808036110045ac8126076c4800101dc3e80026c1848404800816d35001c94801008089d10065f4801817634c002608002cf0056808070080022d008d60804e082972900057c80300eeb2400540804b5900036c807208024cd000a08801e0802a6d011934801e0806221017b2080200800d0301aea0801c34f548000608009a9037dc48024086b4f500003c8032083f06d000230804601c6740230082e93100008c8214,
  0x1c5ac012409518400260800a8b05fe6080b802871001b208065a100e8dc818c29d0ac03248b015c016e4f037000580800905081d20802a1b138c0072033e58000606d3140038080127d0a7864805a2b2b68001c0ab0c0000e08001618603cc80ac5e6854002403f444001403ab740016081908b000bd08042083e61d0000cc800601aee0001a0f399400040800bdd00a374801a274070000a035b74005a080007109625880367cd42400360800d87001e3080ba0905a91000024806008001a300d2b480a80801acf025a64801e0496500048080023304614080300800eb96ba060800608005c92ea3dc807e0803b9f010518803e08b8a410000a4801c03177c00680800acf941cfc807c080125300ed3c802c0801c4507d5fc80a6080015b024f4880ce23a254004608000b51550d080140802653005c688090083487900038880840c90400112,
  0x8174bb00104c804c0629c4002009ef1f100001480480800347050eb481de08007bb13e480800c080035f061f98801a03f734004c047214001208277c10000d8809e054074005a0249c8003c0800053080006530769100de3d998400be0786d8004e08008690a8264803c08012d1006504801408021b3001c84801808006ad00308c803ac1c5480014080041b1d5e10808a0845fbb0000dc80164e0f90001e05555400c8080022d010ffc807814f2f4020408080410005a48118091ebb3000024803e39efe00064080153d010f6880bc08158e1000160804808073e50061308016b2de5c003c76c6ec01d603310001f2080056545d3dc80be349860002008060ad00076080760800059080044f04446d006e0804f8503a958801c08002cf00bfa0810806f69000b0084470002202b314000804784c002804a844000e04d1b00022080065b004aac8048080676f0003848014,
  0x8008150147c8800c0803f7d002bc08034080ded7000c1881f4080489b002650800608047bf0006348022080015d01962080420802c39009dd480560829a37000130802e21f084007808144130001a480f2080050b0836c081b4080062b0647b880180c43f8006c08000bf042630805a080305b0007448026080008963f95080342c56c8031403154001f60800f6b1985ac80144d60d400b208004cf009108809c0800ec30983108054c88fc8001a609c34001e5f4d78007c080758b009300800208020ff0032b480c0080366b009374802a08329cb0001e880760801421000ef48008080ef930068ec802a7ec248005a03bcbc00dc08021d70015fc800208003c7080051b004739001e0693f4001c084c29b0000e480aa01c2e000a60801d87002574802415e97c006e02c4d0005808023c908928080449339380094209010006e0803c8501210480f46b68440030080539501764c804e49d3700536,
  0x80f60d000150808c088678001c080006d158880807208001b700dcbc808013064c01de080001354d62080260199fc004624070800020802eeb09716c807c80d8dc00080832093000554809408003b30182f4801808000d30bb374807213c140003202408c020a222ab801d4131920002a04fccc000a0252d8001805cec800140b30e0000a3c16d40026ce0980002a080ded1000994804208003ad00b4c8800a0815cd7001af4803c081538f00021c80322eea78001c0800139080022d00f18101e203410c01800e87d4029a08006ad0d1c1880281053d8000c08111eb002a6080780800ab5018270802a080044f1fe234806c0810ca90011ac8032b2ed60000a0802f4b00cccc803049e7ec003c0800239b48afc80440f0644000a080cd930001f8803e08000e5027de481d4080b32d000344807008045530029f4801205937000360689c40056,
  0x68e17c003c01e39c0044a9568c00a838f4c4002e0800347027a508498082c7a1000b40802a080015d0127ec800805f65400580528cc000606aaa0007408017b912252880180800f4300332880b808004696cefe880380800f0b055a18802208002cf017c1c801a0804f81005570804245ca7c000cc8f0fc004858f18400240800053037a3cc0180803ec3027c1c80120806e9501e15880d8080100f001ee8801e46bea4011a080006708001e7241e6901c20892029000104801608000c108006a1027109000c07c20000087543900016291ad4005404ba2c002a1addf80032a2b23c0078081dd0500008c80720800fb3024a3080240800a390023c88160091338700001881be085a64100005c8244d5e37c000c6f7df4005421f1bc003c2e1a3c00440805e69000274800a0925401000030800608002f5024f6c8024654114001e08001a3013da0805608ea2ad0000648052,
  0x8822dd000024805608013eb005a9880c008023630d838880e4080006105d8808052080018d00a35c803609af5000367d9cc400060800e8703aa88805408003710ddd30802c2e2dd8004e08009ad00cbfc800a0800fd3001248803018b3b801dc05561002800800c77008eb080c262278402522987c802be62e1e400240800dff01192c801e517688002a084036f00032c802e080003b0a0a58800216de9c004e080377f00f5a8804c8ffbe00032081eb39000364804c090ee4b00003c804e08000831f7238805408000d3042c6080120800ac100288c803008001c90110c480421d1cd8001808005f3006f48800208023c9001e8c803a0802e3707515080663e4b1c0032a25800005e1acd6c0074095aec002a080127d091e08816e0801d53034444812408001b1013b3c8072024000003814fc30005a077614001e06a5e0009a0800b8d0985a4809c043044000c,
  0x1ddc6400ae06752800100807af50178c8800208008a50031c4805e0800abdb93208800608011691caa0c81400805189000a648022084319f0000488024080139f019d70804a01cc54006a080020b052e1882e8162e8801940807bef005ed080720eff2c026808000130e1cfc807e0800dff0174c080420800269795a2c800e137620002453acc800ca08032750058bc803e06d298004208022a3000b2c80300bb4fcd000004800c084fe4f000064800407968c0074080162509f04c80042fadec004a08a83f500004080462964b4004282b8d00038280640005808005dbdc0cb0802a01d1b400680813d1500025c80963e53400018080a0e50008f080545535b8004802b988003a01adcc0512080d7b300014081744c77680012080009507b37c8030088b855000034802e2ada5800780805a2f000eb8803008002bd0222788002080329f00694c801208008290034008046,
  0x3a861c009008231bf0000bc80d8080048b044e6c808e080016100ed78800c544ef0001a08000e909e5ac81c60801faf0027f0801aaed4a401840c336c020a080002f080003b314e81002c0453380076d441ec0024080004351060c806e0434f8005a54fbfc00340800761c8391c802008006f1007bc480c0329bf40060080166f001054801c057aec00181dbcd40074681acc011e08005c92c56b0800e08010af447ff48084090d4fd00001480d065529c00060801d990796e08030080fb47000cc080d40802273063a78806c03b0c004085351f00028080881b000a208194133678002e079fbc000608005d10179d08080d98f100028080016720e20080480220b0001808010c100414080620805da30009d48064089d93900006c80127f035000120800f950028a48060080402b04920c805008003c701a41c80b40800745008e2480100800a93004344805a0800641722a908116,
  0x80c8ef00111c8018aaf8ec001a13f8d0003008048310334108042a03acc001e965ed0001c08011ef01e94880960823dcb00006c805c08306a900010c83a006315c04b6093450300001880ae080277f0020ac80080803121002a44801c285d74001a61ac50001216d554002a0803f91002108802210923c001a07e5200022ba4af400c808d8bcf00001c800c4e6a4c002a0654200012080062b09af4c802a84ac58000ad2386400140802831003d0c80700802cdb002b148068a3a6cc0006080043f08cb70805808488890000c0806603786c00a42740b4000c080024b032a64803408028bb02e3448050087bfbf00002c8244081370b001e248020083137500004c80044db86c0048161bec00681dcf14008a080020b007bc88178019f6800fc08000ef06ebe08014080201103d1a880220ad6ac000e0326d8005208000590486fc8050,
  0x5f616c003008167cf00252c8156803400001e0801a1101a5a4800c080047f29d93c80060452a0007202714400da08019fd000c08808a08174d3001a0c802a0804e67001720823408029f3001c28801c0801931199500804408007c32409c8803001fd4800dcb2faa000de080055704ccd4803c08000e91e954c8036080004308000710b2bc1001e1b660c000e08000b5050018800a0811abb0000fc806e8f5ad80028a09a280018098b080030045fd80036b5398c001e08000f10147f0800e081357f001064807801ed040040080001f7af55c810e080900d00187881e88d6c8801da58a1bc011808045e300e94c801a4296e0001608009f7408d2c805c4c8d0c00460806f53001110801a081ee9300134c8012080a135003298801e2ed354008e0800013152ac080302a7860000c0d54f8000e02451400220801e0b001ff8801e7be00400cc0a6efc0030,
  0x1519b8001c08015b522545080421848e4004a57ef9802500309a80194080115900a8d0831c0802e3f0007f8803208003a90107fc804805596c000a0824be700009080801fc430005408183a9000598804634b8dc001a080d4e70002f880403715c8003008067130002b8801208911f500003c8086081e2630017d880640804813002af08018081cfe5000180801e9018cc0002082e0cd0001408078080003d07003080220910bab00002480260800bf5001840804c080089b01c66880a2080013d080024104491d0032d51d80015605f2c4005a01eb20008e03182400e0086700300002c82220eb900038a0245cc003608006a3403e8080b8723a50005c0800ae5001658800408001c1066c908012573d440030060f54001208005b3044208805052fbc8002446cfc0001008009895db2e0801214bdf400ae08005810069608024050b0800420a2c3c0024,
  0x8000b504d65880b408011ab000ea080200817945000be081300800ae550ef80800809ecd490000108016082eab9000054801e0846a75000288803208021af03887c80b20800c2f163440805008086f500022081ce0801669005954800a2010f000920807ca300849480b4cfefa4017e547728001208007d37b6d44801402365400360800a8b1e481080120802a9d00059c8070080033500906c800608118fd0001e08050d37c00000a6348cc04b2319bf8001c080283f0da9d0801e59f664001203c09000ba081a0c500009c801e0809fa3000cc0801e0828efd000ad4812208017f308a4c0802476e4b800160801c0900a0ec805608007b5d62020802a01ad4c00120802987003ce88034025bc00030529ce00050080a5f700c74080100dfe6000362f4684004a027760005208026dd00528c809c021ad401800837f6700041480aa080450009a01a84400500c05c43000004802a,
  0x802a130010d881180803079005c88807401ec40005207f4f4008a080023b5b5588803c08002810712b0825808020470c5be08024080143b34c728822204cb6c000e080ac61007838803c0808245003640800ab4b0dc018c080003b08001a3047785006208211df000070805e037c8c003208013df00aab080fa0801867004ecc81c20804c2d02095880b00a3bd2f0000088006085f2eb00005c802401fd9c001208015c5122f20802808093ef0003f0807a05b8c4001803176c00221dae88001e07d28c0098080008b10b9a48040a60fbc0060999d14006e0800107015d60800c8b3618002808023bf000af88044038b30006c0802eb70343b884bc76f660008e3b226c0020090874002e03bbc800181318c800da0772840030047eb400040800283007bcc8006080161b0057308012080286700060c80920a0cf4100000880c6080056509053c80fc020f84023e,
  0x807aa100d688804e0801a11003d6481420823f0900007882a808001613a8ba8819201f2c4008e08189dd000fa880ae0803f910004a48014027ae400067b3f88000a82f32c00241eeb1400140800761008674817a080283d003cb0808201cbcc009c082cd9d000144805a0219c00042080500303438c80f208014450013b88030086efd1000028803a0254ac000c27798c005cb67cd4001208000e3188cb08082d4a06c023c08004cd0442fc816608054a9000528808c08002392127d0803a6eb3440006080059512fdb08042080017bcf399c806201a438008206594c005a14e770008ca6e99800dc08322ed000060805c0801d3500fa7881b0080460302fdf8811e20b79400ce01c8500028080486d0022e08008081bf2f0001708052d9bec400560800b897042c0808208000bf08003b301b8dd001208006c50b5008800c126d800008080079f0cbe10802443427800a8,
  0xa4fc400500804d4100ef9c801e0a2670003008013af065750813209351400285cf3f40108080061f00ca5c805a0801b7307e3a88240080095f0469c882061923740016080116f0017a080f0328a4002d8193a9000820808dc50001d480320800c9d11a5d8800c08121d5000a308036086c109000044810e0861487000188800a080118d01b69c801809dac400300209040044081ccd9001d2c809c0eb2040024093d6400543ff934004e72bb580034028a1000540800f0b00e1d881e00802c87000f1880e6080042d00860c80702817fc006619deb001fe08093dd000bc480124a6730008618457c025608021730c35588230020ee80016024b7c00386f7e1c002a080034700a8688010b8c848000602e3a40068080335b0506848018bfb7140010080026b00b28c80020800c915fd95880163bc1cc000814800c005a,
  0x6c7ec00260800af33e0a4080240801b7f001b388006080b2a90013fc80121ae79800122a272c00120801ce1000e0080d2739f6400d80b82c40406080006b0b9e2080d8080003508001013ab511006c083426d0002b880ce082b05d0000ac803c080038f014ef4800a0802d9d004d10805a080a81d0011dc80085aa8bc000692fda0002408fa38008a2b484c015408003c7010c14802a19b438000e85d44c0022717d08006c08838550000f08002080bcd50063ac807e0dc6d001ba05fc1c0138ab2ea401281379fc001e08098dd00026080280800469020790802408007550028f8806208018df000a0480fc0801c13000e0c821c0803b890009dc800608025f701ef28801c0e9c1000f636305400ae7b21480108083066b0003a8809e0802f450464ec80040816705000da4801808000d30327848060040ee400060bdee8007a03e44c000642c1b80016,
  0x8e7f1000180804111002f40801a080d1d500049c80580800de500518480f00801499083d54807208122470019088014080040f02ab50802a1d22a4003656f17003b80e5740012212e60c008a06054801ae0800061d86f84803c35dd2c005a8c1f6000200801d1b007ee0800c24abc80084d82f0000f6087add10000dc8078082e5cd00088480340838d7300042c809c18e544000c0fe844000e364730003c081c43300008880ee0708240030080154102790c800c04155c001208006cd021a208036b1159c006208016d9010f30801e082546900028486f40800c6104da54801e081d25d000750801a0800b111847d480040827f2b000114800cc08ebc001e01a4c0003205e7e4005a19d378006a08004550160bc80a88bc50c000208002dd36c400801808050e3005a10806a083ba130005dc801208005513573d8807408000e5080038b021ef100a60831e5300038480cc,
  0x3d704c00142616440012375de8000c08002f5057c808178081668500051083860875bc300006481b00e974400d8268db4014e08001510800239015169002a114bdc000e080048bc607e880100800eed030c1880060802f050007bc8062a26a5800be168d14004a080007f080017f0e522940060804219003194804008030a30047948012080195b221b68804a08000b50468bc801c080a7bf000b4c803e45b5100030123250008208000ad58ce6c8006080d34b000300802409f0a8006208003f5acfdec805203939001500937b000da08019ab22bf4c807808007450075ac81a8080125f25827c80063aee1000ec10000470933b8825608003f10e4f2482962171000046080454101a4fc806208000b5080015b031af1000c0802a01054ae8801eaa092c00040801f9d03d85480420800cfb0065108030080078b006ed080266803440034080002b080020b0e40cd405c080307104b9f480300823be70001fc807005234401aa,
  0x80509300800087da0805e070040e4805208002cf08003050326e900060815967001d4c802608005290dedd080241825a8004c08023f902ba7080780800755016f80802a20e0bc0048170664001a0800b110469d88018027bf800220805fb300036c80200800db70053fc800a1eae600090084804d000180803608476dd0001bc8032080051502d850800c0803acd000de8801608150fd0000e4804e022bf000142cb2580040148a58002c08017630f053080ac08037f1002f58800c0841e00024080026902239880960806c7d004ecc83ae0800cf706d650843808225070001e0803608004b10dca94800e17d5d800181fafd8000a080017f080027703addd00660800955877c0880240e7540004402f93800464261bc003208271fd000178801608003f501e0b4806e31c7c0000c080c623002b2880f00f3ec8001008001bb00e5088066192fe40044d03a0c00240801ecb002d7480400809103000a748054,
  0x802e370356608052081387d00053480140804115000ed4807e080a29b0041a880546eeed0001611aa140014567e54001808002a50156d4802219a2c800480800d85043c68808c0805d470002c0803009a97830000208124d705f800060809f8f0008ac80360800509369f6080c8080089b07fa5080ea080204d0e476c805e0804729003d80809c0800e8702b338800202c434009a080800f0003f08060028b90004a080281f000664804e08000a704fb20807803ec30019808001850b1800804e17585c06a0a8329400440800097d88b84800a06a0c8006c0800209006db0800c0802a97004c98802608001d308002bd032015000a08003d703946880140802173025f30803c337f480018bba8e800b456e600007608056b1001e0c800608000132d673880720801e2504368c803c0aaed4000c01ac1c00424047f0000c0d690800020801d530043fc8010080074f09e03480bc081a7af00070480ae,
  0x816e730000f0806804b04001f808026c30022d0816e080025f080048b00caad006402b26c006e4d9ed00046048d2c008a0818c2b0001b0801e080015b2e80b480061edb780074198280007878847000d055a310003c0807b770078a880080c6db8001c080002b090f30804808004a30c972080120814e1300096c800c080662900300c8026070a480018085c929000238803c08001cf017d10809c1497e800160800a1f02d564805c08b971d00004c82680bd08402640811b55003cb4801e080001d124f8080022c3764001009bcdd900000c801408249f1000c8c809a08001911c9e00814a1d259c04040801b9d006dc4803c083e92d00062c803608056d502b18080100804d2900c1208012080751f00861c803202dad8005e08013df00a374800808cc2cb000064800a080bb4b008d18805008027c500ac5880902bcf88001c080011907770080020800d010016cc84d8458b2c003c08003730202d4801a,
  0x3da5000120bc59d1000004805202fbc800240802abb001e00802a0802da10037d4806208003a101e57880220808ab300050481220802e9d0023e080f097148000a608003a905670c80e408065a500027c80cc0804c2100192c829a080071f00402080b40800c0702e128808c080a475000b2080dc42ee08004a0800a811908dc80760806689000528813408000ef018680803c0800b990047f880a64ff31400380818b4d00026c8066801680016e621cdc00e20817d19000120807418b708004610b2c400e62bbe200016080042d01509c803ecb0bb80094097110007a90e06c006007187c005a035818000a080098509fc5480500834ed300080c80580806cf500138c80540a0c14008408051cb037b24806e0800a7f00158880060803979064474800a0809f0500d9f8801208004c7017ea480ec08003a1005ca48030080671901f00c834608002e7023910805c08005a70388b880100805f990081488084,
  0x80431f024cac8066bca2f8003a08097eb000a14800e0801ddb0ba0588006080268100067c8084b9aee40024080125f1354c4822c1087d4047c10000433607e480fa542868005c08004eb00e5f08004080022316ff68805c02f17000a06440100158b76e00001806d210002208012df0038dc8030c53eec00029c0088001c60ecd000b40820ce30007f8800c08008a50591308002080055d00d39c8012080247f03b8b8806455e7800030081b8bf0001e0805a080155f004d948020031f3c00ee080004708002f91ccd71020a24cf3c018275eee801a49be1300126080327b001f6c807012d2cc004211f1c0000e080267b0b012c803c0ce79400105fffdc003e081f841000d3081980800167080076100cda10058080db430006f0801e08013ed00117c800c05562c005c0817d8900068c8012080772d014500804e50814400a00803d75000ef4805603236800b4,
  0x1069e0001408147790020a88054207d7000180cda20009a0947ff500000c805a8a66a8001a0801f1b0fa8948006218918006c0800305004ae080245225980070080032924b1488264080044301fa7080c00800223033e10801e100000bc8bf44806208888130000708028da83e0005c0803cf1004298802406fd60002a080326f001bac800608c64bd000040803c08005fb988dc880240803ec902498080280800ad917c010800808014750051a080062575f400240800617005a2c803a08008150510d8809808005d5002bb8800408016391f33e080e00813f6d001b20801e1987e4017e08001f30075d883c630b22c03ea080118301183880920393d40024080629f015e548004081538b0000e4801a1119e00088080011950f190803e08030370968cc8016080016f0800175192d99001a0aa71c000408001fd1205c480ae5805900020080970d000190802298b974001808008bd0339fc80060800ac10022508056,
  0x1ee4801802f98b80010080baa300109880060eadd40012080028735395880320802f05005ad48012080005308000f1178cc10052080009d066e648032a987180052027bc400cc0a7643700000c806e0251e0000404267800060800595013cd4800e08005570146308082080037700563481a60791e0010e0803991049f3c8078080041908007c9005c150058d9f944010e080475d000c188042865a6401140802c870a284c802ccb59ac01a86890f400de1c543801400f0068006a046e24007a080c6cd000a908058080008301af40804e27f4a4000e0256b80048086d9e10001d8803675b08c0004080089b43caf4800872c11c0040080e363005afc80268ff128024c464650003a080036d08005cf006f85024813d974004608014d51cf5008014270bd8001202f9a400700801327037c74806c0802e5b00191480ea03217802d6080006103bfc4810e,
  0x19acd0006e0802683006a04801608003b9017ce8803c08033670009f081340ce158009015f5c800400802e6f000f1880920852bef0002cc802e08001c920a28880480807d33001a28803c080017b080035f030301006c08025810008e88030022db80042080006b11cd5480620801d95005080811808001e70163b0806e04329401180805449009234816408153b900070c801e01bd40002aa94b9c00700adeec00deb731b0007e08026d50598bc805a080263f01c020805008006f1009b0080960800089080015d2be635012a080040903b580828a080d715000b6c81080bc45c005808019ab04608c801e4e2370001208002c50a329c80d8080e80f0009e4802c080007f08001b108372d000c080849100148c800c080b23f000d1c800608183650016e8800a0800a1f0830dc80fc080001d08000a717f3f503186d4664005c08003f1027dc4802e08003c70062e8800c080074b2c9ee0800c08000c7017bf8800e08020470013cc803c0800e75227b0c804c080019131b77482a2,
  0x8646af0002348372843270004a08edad9000034801801b7dc006a0800a3915d6688020081e923000118800a080173313d634801e08002ef007788802c08723bb000070801004dfd0002c081eab5000aa8800a0800ffb004c74806818e18c020a0ad7a000e40800d130935788010bc7b2800c64dc7e401f46e1b5c002e040098000614fa240080022f7c000c3bf4a4004c06c9e400ccbe950c00e60800a6f004f58824a0806a9301bfe4802a08014330364e08030080013708003cb00bf41000808002c55cb970801e2d973c000c9ccafc000c08059f30049b480840803623009964802208003f5003d38803214317c03de0765b801440800c417df7108082289fd4002404d2bc0020088964b000064800a14aff0002a0800ad9001d3480448bf81c019801e0ec002208009a30091e080300800043056400805c0805189016dd88016081682b000c248006,
  0x80025704d0348144080006507c974810a0a48e800040aa4000026081e335000ba48058428d84003608043a500463881a65d0b6c0238022ee400b01c1aac0042088fb1b0000388010080abdd0007088002a179ec008a19d8400028080000d20fdf08048219660001201d0c400443ea884000a020a60002008007c300d2a080465737bc005a080061f53bce0801e0818a7b00030c808c0d154c01b6086a843000160816e080179f00128c80d2080ab110004a080460801ba7014754803808002ab00ed1c804e08040b700ea088040080150b0c4488806c4191f0004e19d76c010436ba5c04145e903c001008071c3008a24800c080075501809c8008080269b09c97c8042080204d05081880b20279cc00240800089091c8c800c03eae4003e0802359000bc880647eea3000081ec440001608098dd000444803c03e85c002a02a4f8008a,
  0x80035f03c0f0801484e6f8000408001390800239020461002608b6ac016e28389800220eac2401b608006f70072d8802a0801d3513ce8480440800fa709752c81ba080b8cd00712880fc058f800092786964000c040d9c00665091b8000ab27de4009c0804b43000654803e0ff3100006ca8844005403446c001608000ad06cff0805008e12db00007080d20fa5a4007e590330000a46a85c001e0800199047040802c081640f001378804608007f707e1a480e6060d9002201109d0003e0acc9c002a081b9a700008081064f686c014008042610089a4841417d2540060080121d0de964802e074130002008001b708003590133f100a230b98c000408022a3015fe4803608000a708001cd018289002a53e37400120809517003e40800608000df7cad3c807e080042d010668807e08d05400200800f590025f480120809ab7003a48812c01a18000ee,
  0x802e7901886480241f7a0c000c8574fc001a045ca0005e08009fd02c43c819a1ac3f0039a080235909fd14802c066acc000c76898c004626f700004406d978040cd682a00060140820004e082c24b000084800e08125c9003bf8800a0c4d04007408002f904510c801e08077810006d08034080001f1251d8802a0c25bc0062080d7db007d50800402dee80008047228005a022eec00161983a8002c319d60001008006d9072e4080381126f0014aa2f10c00760813e97000cf0800c4b08e800c208003dfc6688c877e02b30800ce080023b00dc54809a08000b309e14880307bc8e8000208021d7001b14803401973400180802d3b000b64802c08a61e1000044803a063420000e6de3940010084245b00003c800c08005f303bbd4801a02f2b80040080e161000318806e08000ad045994801e0805f0900e7808058,
  0xa50894000608005cf1372e0802005cc60000c0805a1f007f8880f008018711c3198820a0800bcb5e817c80e40801b050052ac803095428c0162812f3800043464a0002a080027701be7c80120800bcf075048805008034f1007e5880169d0a1c002a0801241016b18800c5214f00054080015d080025703bef9002a08000c708001c102c4fd0108080017f60b4b4805a08b0f4d00003080240800295029a188066085a9050002ac800c08065ff00023480183dc29c00020800509558f70802802e2c0014a081551500012c8084080062b45b37c80da0800e5701211083ae0ea14c00241a2024001eb56510003c63f3e800d65460cc0014080ae23000d94801c0802333001b6c800c080576d00240c8078058284005c06341c006a080862f0037c882c00801349115c2880880c7f38006e0727f4005208044f9007218803c0ec7f0001406c338004208ff223000034802e0800c9d008448805a,
  0xd7efa8004c080025f3abd80806c080062b006438808c0ceab00142033dec00d42c7d6c02320800779020700800608003a112f4bc815e081ba0f0000c880522a37a40038091edb90000448048080033503f91c803609dccbd000008819ebb2ecc02442b8c9c002c0c6db4006a080d9450006d88032081391300119c802e0800e710a1958801408005cb0d90f080401b04b0000c3800003be23c880200805b49012ec8802a08039ef0032ec80d61cf4e800fc0801d9f0b5680824602f43c00fc080890900951c800e138be003160800ad9013c8c8084088c74700003c80267442200048718db000840800b032fb6b8801c10db5000962cc0f4000e080edc5000298804e080026b024f8c807603b4c000320c8dd4001e02512000160acdac00080801181001e1480700eaa1400060e5188001408075eb000a30802a0804f250058fc80b40801c3d000d348034,
  0x86d6bb00003c803c0800a7b043b84801e2726d0004a28f97c002e0801b5906cc00806c0ac66800362a6fe4015e080062b007000801c080009706c7c88108ccd36800bc0802cdb0863c08030080425300c62082e808162ef0000b0803a03ddf4004208006d90025988078080112d007398805605159c00eec119a0027e0800209183274809a0800bfb00d0b0804a850a74002808007371633bc801e082dde5000990800246cfe40084080028d02d0ec80060802fc30399f880a6080003b0800463147aa5006c0bd21c00320f7f10004c08000e3080016f0337c9003201f4e4001608000e5049368809008039a705785881bc55e1b0010a080134f002c84808a2a0da8001e3060a40042a3a19800840808023006400803a0800a750073bc8212080214f07d338800a067314000e0c4598003a080062300b61c825a080341300e4d08082030ccc001e02d39000440800e350508488018,
  0x5dec801c80808095013c7882fe0a8869100000c800808004a300aabc801077a5ac000208052eb0003e880c05203d8000a08012cd061f2c815608002b3031a2880e40800095080030101c2910038080138701f4c080600e7f80004e04aa2c001c029d9c004e080356f06dc50801a08038d702c88480061b8ff00076100002908000a3180fcd00020804159000be0804e99952c005201c7a0000e083f1bb00011c80461741f800923db09401a201ccb000680322c000582c1a5001d60800ddb019a3c8558086a6c90000c4806008262610007cc80400573e4008c4bc9c40016080003d080004908bdd1009821c100001e080060d006334802808013d50e849480060801bbf00d1b8800682df1c001208008cb05d798802a0804c4b0002f4800e337b08007003bad8006e0802e010070e480220800047033198807e264fe400a8347cac000e0820f0b0001a0804c08032cf010c388192,
  0x801b5913219c805208003e50146408020275780002e080091d5d2e448480080368b0060cc80de08002f90a8c18820a080e50700537c804408746c0028047ed40006081027d001050803e6837c400124276d0000a0801eef0009b4800ea765a00030080472f0044c0802a0800c8300160c8010037c5c000c040434006e11906800840800e21015a30800c0800665035b488094080189d1b1530807808352001a0080060d002f2082dc0800a9900b5b8826e04715400980800199037e7c80ee0c174000068eca6400de08004cf011d78800e6e7ee40012080e311001ad880760815c400260800139021580802e0812d91002034801e080051100da28803008001070a7f8880329425ec007004eaa4001a08002b3032c308066083fef900016c800a080240b00213080a208016bd0054848024080009508002330488dd0036080013d02dc1880b0b1dac800f018d6e8009a49959c0026,
  0x2f2a44003408033a10220ec808c080be93000bcc80120805d7901c300801e3f4d44002a08005ad0a57d08022080649f0011ac8072080006d080009dd37fb9003e043e2c003aab46f8001408008dd54667080061268b4001808ac5e300001c800a0e93a0002c08037f10007b88078080091d005a08800a0800f310018fc802608008f5001bf880580531180072080302305e74c803e6ec5b800a008012df1336f8801e14e0bc01680800c734c7454842808abf2f0000c48004080217d013cec807e08001e7023808800c080017b01059080360800d852038148038080081518e05c805a09466000fa0800101080016f03b04d0158059e0401f2200908002e3257340014203c0c0066080003d080007123147900300f07e80016080246b000924805001ebcc001c080c82700177c80380822807000a548058080195b00fa2c80421b4200001e1aac6c00180509dc002a080008b165540808a028e3c0164,
  0x22fb000a26066b4008419077c00243328a4002008002bd0211b480060815a4b000130802a6f83bc0004028434003c0804d9501896c8012080a6e700436880620802897005e2480281becac0002c9f74000060801633171acc8022837e10001a1365f400d20800425084b6880dc0308a000a401b0b801d808002f5024f7881940800be900134083cc0782a8012a10d3c4002c08001514ebd64804e080025100c9e080464147a4003c08010930138e480321df0d800480803c6b015178806c0800737003c5080520822cc90005948014081e0790016fc803c08000710800161037ad5003c039e8400645acb1c004e08005cf003570802c0629c80004080019100a2f0802a1526c4001886d264000608005ab51978080f0080159b12426080b40800727bfdc1880ae080134500149482360f4b5003468c7ad4000e080224f0091e882e608011d1020964802c,
  0x8138230007e0800c1202b80030087b28000c080085f0617d0810e698b44001408001a3015f5c80b808a6acb000054807208003a92249288038796c48018608003f100be3481ce08070ab019fa08364081c92d000888803ed5c79400120820651000178800408000a308004450185d1003008049e70004b0801208001e701b6cc80660801fa50ff1e08036c509dc005a08024f7003540807203728401c40870829000104801ca34f04002008d27bb00008c803402e4f40050020f5c001c08000d38957c4803e0900345000020801008000253b3a00802a0800851021bc48014080057700349480700800679008e2c803813ff54003408000ef080042702cb1500de0592b0006608000954502dc802c5ad7e400ea082c8c900029883ee02688c02ea080262900063880180514e8009a0497040026080f25f003cc8807678eae4003c0812707000e04801a01f2e0002428d04800c637a89c008e,
  0x4a2030003c132f38004201a06c006a0801091000f008384259d88004e061e84001a491e180042b56bd4006408001d309d9a480a4a04b1c00460810d9b002a488054089e20019a03b96c009a40327800260d6b8c0054080015b01a6fc8058080041b0300cc808a033cc000840800ad90116b881680800089142c088042081a5cd0000e4800e05f8b8003002f0a80052080041903b73c800208c0785000040801808002510111d0808208001a50435fc802a47fb08017a082c68f00048c81140f264c00082dcc5c0024080061f020a7c802a40e61000180801afb002a4080ae64432c048c0801f1b001d3c801e098194f0000108210080a7d10005f08046080406104340480445b4c3c003401ee4c00021b8c50004ea9153c00162bd148007e0800cfb0561cc805a031278000c08002f514cb20800e08001250109c480b2,
  0x80013d02f13480220818ca1001968815008095750050288068ca7fc8004e02843c004c834714005408000a309e79c800c0800a8b064a1c801401aabc002408023530326a48052023520007ec6012c004a080063d0d8b9081ccb39838001e0803e81000d8c802408012c10025a4800e08992e90000b880100eaa9800b60800425004f9c80a846618c009c080632f000524819801d294006c08008db03535480ae09332b300002082e2080307101d474801050109c00540fee74002a0800de516cf80801e5d5ae4002408002b300722480480261fc002a0bccb8001a1138ac011808014b10a6eb4800e82676800724cecdc00a602f178019a08bf31b00004480d00be20c0014572b94010608012530f432080ce080031d1e9ac4801602ce3800320800d031eeb94800a080050307dee08014080b791000d18801636d3bc00ae080931900cc308050,
  0x33bf400204d1cce8002c08005650177e080ae08003c748a4d4818008115f10011ec80100806c6500810c800c0801ab90050dc80620805a0100ce3880d2080127301220c848008017d503f6c4800a08187570000f0804e080006d03c87c805407b47400245adac400ae08000ad08000c501ca890024087bd390000608018679470003e33dda400220660f00020144bf00078066580003c08001e701079880ee08001df00ae3c800207e838000401bf60002670478c006a058b0000061e41ac0012d0bc30005063b090000a080320900048c805a1185d8001e1bc68400264280600048080170f008e7080301e84d00004080050b1903088006080010111db7c804a083d0b500036880060800d1f0863bc80280800cc7001f2c801e0800251007e90801808000f101c080803c60bcb8001e0801813000aa4801808022250d30bc800c08006cd0710348002080004908000b50590810012,
  0x800373007f20800c0800419006a688002aa818c00f608013c325874880480826e730000c88034080010708001b714d1e1003208002830785d48006080183702857080107cfd7000720a77c4f00000c80c20800ac1008ed8801008008cbca32488018080c8a1008b08804808177350008888006080002b0ec34c80840800d2104ed5c800c0800cbb009f5480320813f690017a88210080003d1f563881e01a250801b01cc2680018080081501a3a8818c08032350015d0824008004eb00415080340804d51018fa8800c2ccd30001e0f03540038080018d025904808202a6c0003208008ef2896b4800453670c0018080b47700509480fc08280850000b4801e0255300048116d60006c0800407630d08800c6e19900074420628002a08001cd03140c8034080220302c49c801e0803341026af0803897b2e000100800101080013301ce01002c08062ff000cb88028080149900202880c8083030d0003388022080c8290018848012080285b000d208090,
  0x8021e900187880441724b000464b84e4001813800c0032080135d0cd9d0804c6a3308001402279000d00f7470002a08136bd0003848066080050b017d30806e1d822c000a080416b002a00802a187254040462edd4001601da78006c08000b5015060803021ad400008083a2010003b080400722d001f4080005908000e90532a903460803bc30246e4800212e998001c13470000146b99c8000a080062b036eac80480af1940044095a74700001480ee164af0001ab8259c003c03eb6400280800d870272ac800e0802cb30033588034084e4bb0002d0800e53600c01aa08013f9000fa0809a19e96c00500803581002cbc805e1585500006024bf40042053340011aa57f2c054e0818ebd00023080480800133080020b018761003c080445100119880060801f9d0024c4802e04f980001e0805d6d0021b4804e080299b000a688024,
  0x80076d8f0c3480f69fad40000e07c6c4006436eb2c026a0868dd100016880e4080008b08002d701a341001403d9d80006c5001400961a40e0003008003c7006880806a4c5cb40066080161500726080500801d710008c0800c1470c8006a0801709003a8c80c26e1a30006a0f579c00325d3278000c0825e41000c80818a0a28b0900000c804408002d701388c80b41ffed401380e248400d6080b60900042080060800a9f00b3dc800ed7ec88004001a53800ceaf05bc04da080011b6128a8801c080040704b090801801ad00001201a34c00a2081c79f000858803c08021e50007e080380802a8906b290803408003c701ace8809608001b72e386c80360894811000030804e0871a79000174804408004c78df8ec8040080d2fb0003cc801a20d2a8001c181ce0006008013ff04026080620806d93000c5c801e08196ab001ee0804e08006ad040cf4800a08134ef0031b0800c,
  0x2df628009c644f8000880804a1d001d10814412ca9800e4081c14b00036082880804ed70202b0800804b4000054080083f0f8528805a0800823005aec802e08006c503a5a88086080078d0026cc804e0821c53000820800c0eb49800160802f450055bc802c0800c5f003f94807808147dd0007fc8006499318012008c0f1300003881aa147b1400e8022f74001208001af1414808024065508002408011450087f0806e08003d11d151480842eb62c007e17be100016080135d00a80c8002042da0007e067ec40024080102b02125c80e40c12b790000048034080427301e00c80560800f1700dfc08280080016701734081e80907f95000010802e086735d0000548026051e08000a028c7400ce08000978ef1c88004080010d045390804205603400502d500c02ac061e1c004c08000ef06914480f6080022300fb7080780804b2502dba0806e01eea4003602bca800d6,
  0x38d5000040359e8000c08dbd0006e8560c40058687a14000c01c14c001804aab4003c0804e950027fc801a07891000120888bc002e0283b0012245130400fa08011630037388008080024baf1318801c08093f700af508032080878f000c4481180800083080040905e4350360280cd402a201cf7800ca083dabf00003c80143bd2ec0018492c34006a08000e5011aa880320876c2100008c803020512c002a080081500c580804e089615d0000c4800a080d375000330800e02db0c004652e0d800087ea0b8005208013190296ac8080080073708aa0c801c08001670146ac802c0384bc006a3cb0100050080055101add080661a917c003a066bd001c21e9e1c012c080030501b00c8068085fc3b00003480120802dc5001720805408001f3021b688022081c5ad000bdc806008a54ff000024801e21b2f80068088893d0000b88078,
  0x613a64006c080191b12f45c8018324ffc001a0806917000338804849e78800480801e710243e88076236c34001801e8c4001e066f00000e0807fb50005bc802a08000e330b33080520863b110000cc84340800301399d1c80fc0bb45401da080078d2a4c78801c08026cb011fa08012080275f05931c807ab7ef9800165cf754010810dd9c0078085bf0d00009c80e018e5e40058080d12f0009248008c84cc4001e080009510dc20804604e29400020800c070059b08028091140003008085a30125a0802a08c13c100003c802608012370be6c0805216ea2c003e18a46001180cd350009608019330469bc80440947d210000148064080037700d05c826a0801b3112e8e082d6075bc4000e0800bfb001a08809c397160005e81b6340084185fc40086036530001e080062300a81c801228d410006c038428012609c3bf500001c801e,
  0x18af7c003c0c6eb4000c04bd3c004655753800080f1828003c06a0c0001e0800a1f95d3ac80480809f7700835c80420804357012a7080540b262f100000880c408004fd03da40804801977000061896fc001808000bf036d148062826bd001d408012c100cfb88124080116f06edc0805a080195b008034813808132f70006e480b4080207701c1948032456b50000a50ac3c00960499b00044123d88049e0808d0100dcc48060204df4005a082d6c1000148800a08066b900033c800e283d48001eb94b74000c89cb0c000a08004c71251c08014030568001810f588004c080011b0ad8b08026043eac000a0b2a10003808044d7022c008010080010d19bf6080420800047049c1480c00804dc90020ac823c08001a50215148184094a940056082e93f000170808224ac140098129274000a0800f310e512880487d6a480012,
  0x83d7f9000618800c080055101155080440814017001d38800a032b2c0012d15590003c9985f800069744e4006804b4ac006a08a8bff000018807208016f702d57c807e080006167acb880068a7bcc003e084089d000440805808006cd235f508008080299b028d808066415744000a0801003357d20802003c1a0005a09a97c0076080f5b10003c08266759fd401a8a23f0c048e07a168004e01f7ec0078b1ecec00240800419490024802a080c2e3005320801808429ef0000b08010080033b011490808c348a78007c0a7700007402dde8001c0800ddb6749a08018a69bf0003c080029591186880500342b8001c0ae060002a99c5f4004e1d4b10003208cde430000148078080b1b300503c8016c2901000200811cf90003b08022080188503de2481442af5dc0030080cb9f0013ec803208000c5024220801e08001b111581480c0,
  0x2ad2c800406d6c98006208d4821000064807c0801c4500957c801ec92280015e0800b03002924805813983c00b60800a674f5ff881a808013870094f880180801d9906cca8805c080669500b330804c08002b32402e8811008032cf0019a88168080af7f00036881de0800167013fec816a0ff128004ec29174009608005fb0118f08004080019901cb488042ca3e24000e080107901631880604670a8000c03af100028080031316dac0803cc21948003c0801d5300243080260b820400a002718c00320257600028061ad0008c08003c7004358801c0800649c73740802a50f334008a0b41c803f808013ed02f7c88042805e44000a0800139034cb0806208016bd01cf1c802e0818b1d00015080380807115003d408082082472700012c8098081dab300013c837203db6800040885aab0000608014081f93d000808806a08068ff00113480181e450c003c01c104002a,
  0x21fb10002a03c6e40084080035b0ac7f48012036b70002a08027350006e4817608013d5104a7080c40aced8021008002cf080049d00cf4902b8093cae9000018817c1a69000034588108000205ab440058405bdc00a8085e46500018c80420315f00074080187f00f668807c08001cf011d308068071da0000684de2c00280801ca5019b248036080015d080018d00eb090020210db800a2080038b004a14802ac09ec0001c315fa801560800c31003edc8026080a37900661080848f1778028e08001e78c0bb4824a08003370d5c1883c807c828001c080017b04065080120804bf7000d8c800202fcd80028080303700124880080800bf501c468800c03df90000a02763c000c080de6100066c8006081a47900010880b008013810639f8806c0800511558800800608021b301779480fc0800337d0eb84800c080201d001e2c801084261c008444ebfc001e080001322a8808044,
  0x2f130055ea5975c00720806ebf009450801a57b114013c38eddc00420802b55002580803c08020ab007f088026080aa950008e4801e39ad8000720822ac30000ac800a08008051bb89880d208004090153548026080033d027e4880365c75d40012080062f263c6880e4080c8270044c0802ab97cdc003408930a70000fc8068339f4c0138080094f002b848208108aec002a59b860003834565000281231e0019213095c007a0806a6900177882100800a7f00831880300800b5163578880de080cd3d0065548016078ae0009e027c0400640805873000b04809e6907a00028080004708000fb1623f100320b7e5090000048004081f5e30007a48096196e1800020800d010050d4803a0801fff0ec700800208000b304fcdc8028197bec005608002930ef600800c1aa9f8005813f21800083cf33800040329a00014080a939002428802e080008b02c07c8066,
  0x8183a100014c800601a75000460803a03018b9480aa04cdf0004008001f78b3650800c087af9b00007880ae08174230000e4806c54cbc40084081c055000624811c0811b0d000ac480dcc24a4402962305a0000a0802a250c60fc80180803b110018cc806e0800397072a00806408198830000d8801208000a7066b7c81160800b032c10c882140800c6d0018c080300800ae70018608020080ef63000620800c18b94800240802bfd000640803008001eb1af2608016080045d13d97c80860a8ce8002e4af7cc000c080371b02598c807a61d540001002d1e0006e08055e700105480a06eec2c0008044314000642318800100802e0d06c8b8802608004a91409b480e805cc4c002a083397100013880bc08008ef0035208054479498001208000a358372c801c080006b080025f06cf0d0012080c6eb00619880180800943005c2880268c2634015c0800af123fa5c8052076020008c09e098007c,
  0x2562000da080767300184482b66cba000134083e9d70003988040080c56f000558801809966250000188050080c41f002348800c08002a12363b08048083acdb0003e08052080c8d5000f54816e1ae32000c81e5050030a0daf7c006609d170000c0f23e80014080e507000130809c0814b4b0008c880060807f61002084804ec4163000ba0aabb400720801583281ca8803c532ac00016083adab00015c803c085ef610000fc804a0804d0f03ce98805e080435701299c8014c94174002a0800035080013d47b331000408013df06dab880740801633057fe08030032b0000dcd47828003c08189d70019b0805c33422801bc0800445003860820a0827e9b00008c83461ecc0000662ed13c0050080317f0092cc801e4d2a38000427c4b000b008000251a9a50801608001f300f63c8006080402b04bfa8800208578c003401c20c004e0226500044080006708007d303a5f90096,
  0x80c6f0001e0803079004dec801c0801da7003f6c8032209e8800c4081b3e90007b080fe3b71c40196546768014418000070800083899821007e080560b00510c803808004694d47dc803a08000df0c69c08078081f49900027080b008003c72cc69080c4083aed1000288836c09f33000320921bbf000014808208071c300b658802607ba94000c080042705e40c800a0801c810013b080200f4810000c0473f80004080128f000ed0811cc7ec9800660800e6b0d3b04817a080008b07ae5882fe17b23c00181121f4007e080018d0c75f08006036d2c000e080013700f3c880241c8ac00096080abb90029d4813e0344a802bc22fc2000920825295000c04807003ab240002080015d00aa98803c560da0003a080004708001af0d94f500361f86c0003c0800e3b00a9f88056729854003a08000e3080029302f1d90002026534003435c574000c080008304869c80060803fbf021e58803c,
  0x801a35022484800a0800cc701ac70800e18fcc4000484e064002a080001f080013d1b7e490018080062b05a738801809f5e8053c0801bbf0029c080340c3e88002008b9b800481f20080054084db4f000160807c04114800b408002f5015000800c6a1658000e080433700325c802e0260d0001a0806949000c9480340827b3f0000e4810408039830076dc801608b5343000060801ea7d8f4006c0f55d400e60895215000040806c08016091311b8802806286800680ba72800121382e400160818af7002178800e080d0cd00036480708086bc0054080003b0838448362080065b0023f083ea09b42c000c3d14dc00100817e310000b48012080023300a0e08018080550002408003ad08004fd008e69001a080006703086c80040801633216864803c404cc40084080068570b444800e01cf9000120839b6300022c80423aa5b8002e03029400420308b8002c,
  0x13c2d0005a0802c41043d9c80181758440028080064900636c804a08073e5001b6880280414a800208127b8001c08028bb00cc00800c0430c800260802335001bac80100800eed0026c48024156ce400a80802ff502483480261a3fd800a003a548006201d60c00463436f80036037b24004811a0cc00c6080264b00dc80802a048f24003808004cd00bb9480760837def00009080b608005fb108e8483240435d40306080032b032e7082e805fbc0003a08010fd01197c80120988e2d000018802a08002bd89c394800808116bf001a7480220800047040200801e09b7540020080c1c3003e5c808208001f3331c80806008019ab1e5dc080140800175117bc8803c17dfe0002a081090d0001dc802808aec4300002480060800139171d50801e0fac74002a080ede5003660800c080b6d70095588084231b4000cc3f6438002c080067900b39081180864925000060827e,
  0x22f00020408018b306ae9881d47a4490002808046d300150080120800751091cbc80500943cc00640806c77004614800c0ddd54002608008f5020990801c080003d1802288020183f08006c0800463618ec0803408001b70ee638801808001cd0d6548802424b76000120806f830006e4800c08004450b48ac80664e82c8004e080109d12375c8270021f240114111e1c007a083b4df000040801c9a5fd800260f5fbc004008002390867848042135318002a080013d0236f48048046cd400780c7aac00080800581c9b24c80340ac06b300000c805008004cf0e4bb48006b821400052080e07b00281480300802c5704b2f480181576a400560802beb0009a0800494dda8001408023950015d080c4080072703e1188032081cd9b0000ac8042080031302fcc08054356578040839ccb800041e7980001808005fb1d085080680dd080043e02b61c00ba,
  0x80299b005144801208006fb18b6e0801840a0f0000a0b6484003008004fd3b9c4c801e0817c1500024080564274a400700803325025224802a08036ad0199e0804404157800460805a1102100c804e071d3000140804e370060f8800c132e50005eae4224017c081485500013486a2d116f80006034ce40016080184d0693c0800c0802e1f07e438802619128400940fe0f400320801849033610805a0805e31000bd48018080be9f0016cc800a0800515255d088012080078d01b1d480120805ea50037b08006496974004e08002bd087378808a080009d0e26bc80260804cf3002338808808000351293188006080033d009984800e090b92b00001080b208001bb08002b3051805001408689410000f4800a0802467008f1080060803fcd000a4480180804409000684804808bd4c00c69faba80074045d7000705a9510003e0ebc0c01200822cd30008fc800408022e10017f480ce0800dc709c1308198,
  0xd1e668000c3b079000080800abdd0e3808024080952100a3d8804c08000df034260800c070d8801100803707000b788064080015103102081b8ac07f000780c71c0042c06e288024a080eeab00285c806ec59c6801000b02380008889fa8007e08005037adf5c800408000c105ecec8062080001f0aae60801c080079d14ecf8803c08042cb0236d0801e0259bc001a080047f82a380804c0421f8001e08008232400cc803608002c55ae1c0803808000676a5c7080160362c4003e08027e30054b8800408000350d6c20804a0f235400ee1faa9000bc0f4be80196080d97300015c8578085e34300005c813643b870006e445b5c005a133be0004008002a52170e08020080166d07cf60802a08069d300040c80640803941001614801208000d3c0daa08020102e20003024158000040800d87066c18800841f7b800a063f4f8000c1b84f00026,
  0x806faf00075c81dc08008ad00399483d6080029508d048801e080157f277074805c059f0c00300800d8b03787c80280e3424008a0800f43006090800e0807d3f00022c80583198b4000608016d3276a98800e08008a5b047ac80a808016a90020bc804810244c017e0801bf70019e080aabfb76c000608003e5309d008076b3cdfc00023df8b0004e080136d22ea3c800a080015d08001a30da221001e0806c55005754802441163c006e181c0001da47ee9403ba0800bb710fc2880be0805ca7007eb480840804d510004bc809c08014450c059480120800869d2eaa8802408041e7000510801418bdb80004080017b01c380805a08005cb00540c802a080047f00c55880300323b80002080251900350c802a08003f50040c0803a087af6f0000b480cc6898ec00d817e4f4004a033af000300800ed5001430804e1ec1fc00300801eef00176c8046080010f02c1a88020080062b44f72880b8080933b0017588018,
  0x80033b3b3f008076733e6c002c0810a1100349c801e975080005417943800709dc7b800082c1d58002e08003fd03927c80d8080095f162dbc803208023d5004718807c08031ff07ba8080120802d4d0006248080078fdc00720803571005fa881542035b0016208001bba0fd7c803e0802f2708f1b0802aa4a9f400060807a2700065080360800167046574809c080023b02446c80666cb74000460842b230000b4818808003fb009544813601d208029c080f743001180801c0cec28005a240ef40014077044006a486be80014127070006408383d50000a8804a08095090003f48054080121f00209c800c0826f410009048082201870005404d44801560ffbf4012608001990399f0800808005cf0c48e0800c08006470405f880300800b11362708805808061f10237a880500318080072b60be4001e1b96c80012080bac100029c80dc01bd440048,
  0x8000fb013a80800a135a4401b008bcd400300800dbd00fb64801408004fd6d4ecc80247fe4e4002227ef580062c4af2c001c1ea38c002c11c264001212db80001e084155100010480e4085821d0000a4800450b3bc05820720f0028a0bf0ce3000004801013b66c001e0800151bd39008014457378002e082145500006c80081214e4003008174fb000d84804808026cb003b8c800c085668100007c800a02df900044082758f000458804c3a3050001e080142f001ecc803205d1900066030124002808023c9041ba4804408018e504457c802e020190007808053950008a0804a08001010523e480460800971007380801808011ab00489080240895f1700004880a208045d9000bf480da2b1590002838844000240497880090a6c6c801880592b800b40800025becee080760803e0f00c1bc80a207aa30021008000970755108248,
  0x5917ac00c4080010d0745ec80c808006fb09a7ec802e749cd0003e02ede4000608005cf9bd4b880b8080064103a9c8815c0800e95013920832c08068d10017f881c00802db306fa68803008cb125000018800667854c0012300588008c13ee200066023f9c001c08013071e82ec8044286a2c003608011e707abb88018799268005e080024b0063fc806c0800de5004164806c3972240060874194001e08019fd0b38b0805685e9f401980b29b400044afb44000c2278d4000808019db1b2a1c80a20802c9f017a80801c0801d690265088012080ce4d00137480262d8be80066073b04014a0800a9f2f6bd8867008023dd0ae9a88092633254000a5bf320001e02a414004210000114dac60802a02471400120804a6b01ab08800c0803901033c90804808002810220808006080014b00f03c80300806b5700053480324e6df0001008000bf0bdf908008,
  0x80018504478c801e08d7beb000050803a0a6f140066056310009e7ac29c02260802063020118818202e15c04ba574a10005a08011ef14e5e4803001da0c00420800b119b0fb880600805f47024678800e33d5dc004208c59dd00006881020ea274001202c8d0001e3dec1c001e96edf8000c200360006002b3600004083f13100046880420962d630000248066080014b097d88801402a3a000283545d0006820834001b629b27c000a0804f670051c08048080008b033f308072088c4b300002480f608001e702e1a0805647a6940160b30d2401dc08a810d00003480e808009a9293c7c8020c96b44003c080356f00c89c8034024b4c00e40800a67020e1480da080080f00fb9080f408002935e669880320acf4c000402a744000e08169b1002ba0804836593000180811d77000760802808000a352263080cec0ade40018,
  0x8000fb0a3e6c80c00802719009b34808408011a5066b4c80e4173f94000208131a1000548812a6bbe54019a0814d710014b081660800aa903ea6c80c80803cc7000974805a080018d018ce080460800b8d00b0048170100001308000a364618d013804bdac00360a193800367a4d94002a08005291290588072a6e9f40064037914005a3d5fd80038089698000a08010c90182f4809608fa480026080c665008284802e080048100b46080b40806265001ed88054080357b004ad080fe0807e4300065c83b21209f0021602da2c026a080016f1d32b0806c080142100bf28805c0804729028fa080960801f99017f5c8022080017f01f650803608274c006e08116b30044d8800c03fd90005a08004431265ec800c08216af0001ac80486a6c04001c081320b00018c80500807f130013b4800c14b3fc001036ae84004e080399b01bd088020323908000c0874d000060814a350032fc800c,
  0x151c8c00bc1941d40012087e7c3000028825c117c3004d604159c00d092331c000c088f8c009e0800097080010118209100520a1467300000c801a080036d01b388804c4de080001428d8580010077268003c5fd0c00030080013308004d5012d210014033358004608a1ee50000cc807473753c003657d41800542cddd000109ed5d000240800371082638803608302110001bc800e01b5c00064229038022208012bf0010bc804a11f6e000429491bc00640805567000bc48488aff6dc00521d7ea000fe08000b3080034702c00d002806b82c00aa081a35d000380801e657544013e083539300009880640800049080008905a9010020b8f7c000360801dc502341480163d5d380018035b98004a08397db00014c801608000df08001911958e900bc08000b3080037101c9410006036a6c0040080149900d11c80204241540028080a82b000654812c,
  0x10000c10daae48414080134300e09480020801a510b606880b42387b00006083480b000064801c08000e3011de4801e0800b99189450800c5e9cc80002080058f009f3480ee0806b39016a5880720b7474001a0805d67003e8080220808491003bac8006077970001e080232f04518c802a0bef20008a08005957eea3c804a024ae800b208c4fc002608007c9071c78804e50f6e4005a1d2b8800c0141ba80300c20fa804b665eda40010080683b000654804e0e3430001408034e100cd888034080004f080007f51edc10020cb8a80000a03840c00440b1a9400a2080c6f1005b60801c5c938800300386b8003c1ebdf0001e081e67d0004d4802a0800599002d00806c0805c4b01198880060801837002874804e080377f02808080480912f00056404674001e0298d800400837e410000a8806c08001a50a443080200803a51054770802e4ab8840018,
  0x8003970061b480063961d0007c233988001a137b5400060800617006608814406d2b001d4080138113b728811e05f28c001e5162d0002a18d65c00140808e910002e4801e0a34f80012b3c9d4000a0800443045120803c67e5b8000208003b344b45c8040035ab400600ecb4400084f89ec004c026f4c01ee080011500f0e0825008006fd039e40822a20adc4001c8a0e04004812833400080774f4000a0802d43091f8080267194a4002809810c0020065ddc003a083e8bd0004b0801401aab8003012c59800be081bd9900066c80143ff34400a013668c00380857cef00014c802e0808641000348803008019a302bb7880420308c4008c95ba6c00047f89b4000c080490d001914805a0a1928002654c2b40078080fbb100016c802225ef480122057b1402e0,
  0xd9629400527f5ac80054037650002008005950800611003251003c0877035000028865801d3b80042080049d2c1924808a091770001a084615100004c800a0acde80042080286703645c803c08005d10058d4800e81d07000220805d05002e8c800e039fb00052022fbc0018080749b00867c801a08006fd1772788028080114544adf8801a0800a4901b3dc805a08001616ecad0802808016a9001c2080d2ac77cc0126080f1d50026d080320803d19034534805431961c0004080119b009a2c8012074658007a882d9c000c8ebddc00181248ac00665c30f000340c1f0800c00808a790021a8813e2becb40470080ffa90015bc804c127d7c00260803f91000aa8801c08002b30af5f0800c201288004e0800d3d57e9dc80ae1564800092084544004e080137b006ec0801e089ac400f609254800c606acf401660209400062,
  0x8006530035ec8028080050b0234e48006040740007245e1840006080a2070002d0804a05832400360c971000ac21c348002a0d96ec001a087ce910000d08004080b27b000c488074a4f20000040805047004398801a704f6c0010080003d0548dc8006080efe9000f7880360803991002784805003664c00ae0800409bc0f90825006f450010e08004a3087a8c81e00815cb500029484e0080a0e500072c8018080061f06d314800208007cd0022c08060080077909ce00805240f464000208002f508e6a8806c08021e901e980801e0cea14001c08017f50177b4805431533c000e0a65880022082f80900084c803283c4200012080259d00e4d480720801ead0149688006a36de4005a1ef3980028af6ba8006609d4e6900000c8062053c78010e0803bd70006a480161213b00098080116f0d9e80815cd3b4d800820801de10556748056088f9c500005880ae,
  0x8016690296ac80a20800fef01c728801e056784005a095f88001e739b3c002008001bb2bbc8c8042086519100018880100b8cf8004e06074400240800655004b6c8110080f925001054803408193ff0000cc83de09fd50045c828c48001e080408700a11c802008003a9019f6480700800a850cc8ac802608004e10043d08030084d7890002508040285d500012080074f00738c800e08215ad00017080365f0b8400160808bf7000258804808015bb1824488002080019124023c802e1034e8009808023a70eb838802a0806253000c8c80722ab720005a08188a7000a0480040b86d4005021cbd400760801723023a7880621085e40096080028d01464880b40802b3d0470c0802e0c8ff4001444c44400d63f6930041c0800191052cd88492080006108000e902fbad00040800841003dec80060807f8d004920804a072ae4000a1d05f8004e03a70400060800eb9000f90801a,
  0x81ac5d00009080201b1270001e84205c007811a73c007220f740003c08009f5014fd880520800329024cfc830202c0600066036d54005203519000c8080bacb0034a08006093dc1d000014803a0fc7e0018663321c002a0800fa70021c0801e0d1b14003e08009ad49fec8808809253802b802905800087a1a58013801b688003c080002f08001eb07a6b10060504970007008000e9015d50804e718734005a0800e8f01b8a08014089d28001e08018c11eb93c804e01d960004c1c7cb8005408000c7080026513c3e1003c1e3a3800c8080141b002db88006b46e540114074f2c000a080227500ab90802a0800f5b012c0c8092231a88009a05ebcc002a0803cf10005d082f408003470b1dc8821e0801183001ebc81b66f6800005404e6b8009604a14c007c0930f4b00000c801a0800515013300807246225c0028,
  0x800269080029500736d000a08011590186a8800c443c1000069fda9400ae0800b8d00c5e8805a08002590f588c8018080a075003c0c802a080001717f7f08054080052708006b9003529006e0801d3f01982c802808032ed003c6c80240801613027024801827ce94005604b7a800589614e8028e080b16500606c81ce0831bc10002108056917e540370080004f05d62480c6a2bb980048071fe8003008eab8002c080013701ce70800c0401d8001e1041640012c05518001c080002508000832f760100140802d61007af8806c0800053080038b13db0100061bdcf4007c0800971002b44802a08000350589f880500805d130255f880540369e00004080062f005ad8802c08000e31e3a008010080079f201ae0800e546bbc004c08003fb00978c82840809815000a84817e081a3b90002e8801815f7380036082a8b70000e4801e0d347000060802b13000684800208002570b0a40801806d8500040081a17d0005708180,
  0x8002cf08a258802c44fba000be942114008a9e7c30000c126f7801ac3ab1a005f8080d7b3003e70803e05d0d4002ac1ee20002e8b32fc002a080078b011df0807ab8619c00060514d000167deac4005a029a900002080a53b00adec802e0800da30900f0800608021130028ec80260800c9d002678807808402250001788070080094f016ba88024080001d07b0c08014242ae800cc07e38000a6080050384123c80080807685012fec805e0baac8002408002590112208014080024b08002770060990034080163d069c30801201b48c003c08090df00312c80e00806037003c4c83ae126b68034e0214e400c002612c00160770d000cc0800cf702182880180800edb0368b8807401af6000220800827002f04805a024858002a0816a5900108c80c20490d0002e13f5e40044264ebc0060090120700003480040800445209f1c8014,
  0x80226301e75c804e080036d14f400804e0800e75040ac4803608006650188288024080035b103830802a203f9400245f64fc002a6372c000c22beff400d8080092f03bac4813e0b20d00100b84d30001a030c640022080bac1000af8806008001b1134598802a042f9c000c08002cf00ce348018080011b013d3480140802ec30004cc8024615a5400360800e213be7e080880800e0900423080cc186d68003c0800617036b40801a291a24004e5d0c70019c0804633000cd881e6031e8400080431a400040800025d222a483da022220007c214ab800d40800a570bb60080ea3ab4dc000607ace00024019bb800520285cc0012080006d08001df0541510072924ccc003c0824db1000d44802408013bb11ae7c802a0800c41262d88801a0447c400cc0aa96c002a3c167800762c8be400620800761002c3880e419ad800064,
  0x80067f002350802a0542e40070c1d7b400180800b29004bcc802a5738e800c0080448f009a688002040e64005802b0a4008a0800841221eb0800e089c98500001c804c080036d009a748066080373f0012f0803808df957000020801053c1c0002471ea58005c08000b30182c0851a080b8eb000a44802ab6cad8005a080017508008c3009985001808018770042248042029c7000500faff00016080a09d00563480c828d6fc00a80800b9b0418fc80040803901000444801808006cd00e6c480a471dadc0058080075706f504808406caec00ce42e4d000f011cf300048084f8730000a0800a080078d0b7c3c802c0db62c000611d1b8001c08005f3707550803c0805f6500550880780800f31053f88801830100800807216b80034080a7b10095d080980806593001700804008044a5034c80807a080010d08001a315fe1501c28a6cb802340803a030212e08046080f6df00372c803c,
  0x80bf9300330880fa080002b080017542e40d009c0801e17011c9480320a6ac8017a19e58c006c092ca97000014800a08006ad005b68800c0801feb01ab20805a02940c0032019eb8007008008bfc9175880680800101080031d0261b9003caad3a000607c00a000ae0cbf0dd000004802206b7c00056080038b0f529c825c66981c0038158a5c0054028bc4002e08016b5018798805427e940002a0800fbb54dee4816e08fd9000a8080283d0033c0806e08051a300064480c001b7240052080015101a34080240803ffd00a27880200daea800301a12980024067370006a080657d000a1480ae0827b6f00006080080803f5f018d90801e15e14c020a4ce580047e08057ef0004bc80080c919c000a1fd0a000480804ac502a87080420800119080016f0735b5000e0885795000070800445865800240801ef70650a0807408000e5012a48801e171b3c004e01e0e00228,
  0x80048b00e460822208516bf00005480560615d0003c94d608000408000670afb30800e0d8f4c001e08b330b0000588226a2fad4002c08002c5556a748010af0d1c002a080069d006cc080b6aa3cd400280808e5100071481a00803121005bfc8046083779f0000a880920305a400427364f0004608001d330896480080892540016462738000211a8fc025608009e30c9f188078080003b080011b1d7889017010509800cab3cacc007a084c609000040804e0800f29135d1c801c0396540128080c97d007a74812a94b6a800c0309d080036085e5c5000264807a0357280078080752500d0e8813e0800af1004b4c803407b444005c080a6cf000e8c8006080115f007bb08028080063d046f80801a056884012a0800755ab9a38808c2afe200058080098500d4d08104b131b801a2080113900b58c821e033c9800221cbdec00780d16940086,
  0xaf5500004e08028d5000bb4800a080143b036ed0803e04c054001610b88800380800b931879588070019de8002c081dad7000200803008003c70147e080420e890c0118081342d0000fc80023f3dd8006408023e3010fe08156080008305ff9480060801c130d5978800208001fd0e5b6480840848cef0001ac801c080055d0031ec802c0806f0d0077a48054083a95b00007480400831c910004d480120805f9500528081ac0801459033bd880d2080177b069c7480be595e7802de0a2fdc010225f7d8005808043b50061c88036103734008a4fc24800aac7b424016098703c003e08005d50cfc68805a020a04001e05648800600800eed003728806413821000180800089080016708baa1004e080003d0800049c8cc350002709b4000283582f000180801003019440810804f0500044066b480046080074bb5e30c81200383dc01760226d0002a237674023e,
  0x1cf30001e105db4004c0509c4002a033df80020080926b0094188072035ccc002e905478000603ba2400360801c9907de5080d821228007160803ebd001a6c804008000bf64b954806003cd14001a080bb970004608012081620700019480360a34f000a8052300003c08001f7080031d0106a9005e08078bf013b6c80180ce28c001a17b018007809f09db000008807208002cf64c64c802208049d3027a50800c1031b8002c08104ad003a60804801c930000a09f81c000e08006410f0020804e08032090023848028080e8330003248020081589f000db48178061cec00484f1184000806f644010c260814006096efac06021d9fa80076637644002c080189b0db064802208005ab3f8d00804808011812ff670809eb25eb40034080004f0c3f3c8018962ed400060800dcd0011d080020ca4fc006a08068c5000e28805c,
  0x8e33d500002080884ff6b003c00800bcf16b21080300831f870006f0803c080095901abc880382a608800600a36b1300000880240800a49019dc0802a01b37c000c01a584001e580198005a08003f10fa39480186cdb8c007e08024dd109628801c08002ef0703808012080025900d67480080801b6b0b7e2480720800a7501edb8802e080275500195c805a08242b700010880140836500118080005309fc00807422658800f629c2dc05700562c4015c0804577003f5c8022080110b00ef7080148fe8e8001c08234430005d08080104230000c0800053282e98800c35edc0004c0800419004a88800c08036d1001350801e7603d4002408005154d5764801807ac3400121c153800362e512c001204af58005c02e7b000040800e9b308cb880060842ef300009c80120808df50003d8806208004a918bf3c80ee0adcb800ba08047050019ec801208000b3080055d0262810098,
  0x80127d019d4c81260b514000fe031f8401862d681800700803d730039d880f80588e8013c080018514aab0801a0803541050aac802e99eee000d4027b98001c082c80000c1000061128d188008080715901bb988018082187b000148806c5bd99000880802a25017c40800608013450457448072080766f0012f0800c08058df010e78800808017c9027e088010082664b000888808c0805e2d004bb08204929708009408026c3005ac0800608002d7006b6484280bed43f00000482a008007db03424c8036080058180ec28801801a9f8002e080048b00f63c80185c47440042b2bc4800182a9d98001408008bd3b22e080106c6f000012290034002608033730020308078af38e0000a856164004a5d60c8007c08007c33a1a0080726dc6ec016e0522c0000c24e02800900809739000318805022a4580030080013704af78824a080089b0473f480aa,
  0x6fe78001c08002a508007d3005401007e6f5b2c007e08013930d027880020812bad000e44811a0805fbd00bb10801c08086630052688006c0ca8c000610ea80003c084b2bf000288807e32768400ae069d5000b005f2d0070c082c771000108801ac46e7c001c06f2dc001a042b4800d8027e98000a080018d0776dc802a775f80000808001eb03d3108022081f3e50001bc802c3c556c004610168800321a132c005a050470004c0800a5700b80880c80800ab50016188012080427d009404800c103cdc00100bd6b4004819c86c00320816a23001538808a08090c100058c800c51c5bc006608285e50001c080220801231003ce48174180000777cbbc806608002d700c0d88002080102b003fa4802e28264800320e045c001e08008bf06c778815403f660000e080262901ff8481c824d934002208000b308006fb028291009e021b540034,
  0x8009f71bde9c800205ec1000247368980010080163d004ba88222019794008610090250003c882b2227f0c008a031b80001008003c702f16080480801e95001b3080d40da2d801320834b55000374800408001a508001cf00894d000608000f108002930164110066020ae4001e1db848004e028914007808002693411548020d5e404005e0271e001200800c9d0022208012080085f0040ec80d481f26c00820878d00056c9e5540022196320001a0269cc0082081f3eb000be88078080137b047688800e0804043019b5c800a0800e9506efb880380807c3700a35880162474940590080008910f5dc825e028910001808004c1169de0801e7af2940004381564003c081bb2d0001bc8050c4ea040022065280004e080002b31cf2c807808002a105b914802a080001720f220801a07320400480810a7b0031c48058255714001807d3dc0062,
  0x81037f0043f4801e080030504e7b88096081b9eb00032c847e080269b01296080ec697738002a0813f27000524805808000bf08006ad0266c5000e08164650019e880240800047839e60803a3296c4006e967bb0000401d5f8001208865c10000b48012080004909d380801ed5018c0038084ad650000ac807c02307c0306080118d1a5b90801a263eac001065a7ec001401a59c005a0a71e000100800067109c80804a080ec5100068c80b2080007f0d4bf880980803e77000b48807e08009d90017fc801e1ca0200058080bbcf0005108038080154924e80080060800f530022c480640a81740008c9668c00dc0802be70025a4807408009a30048d4802808081a7008f7c801a0800d0100c008800c080043f0555e0802e03ff54019217f16000123bbbe4015801dcec01189d509c0056080031d016c70800c0caaa800700805455014268800c0800119012ba080b00321400046,
  0x8007c900b2ec80600800ceb0e25cc800208009070b2b20802801b930000208000c10bcefc806a1b1818000e0b706400720baef801d2db0c84002476b3e4000e080c5c30056b082ec0e587800d40802a8b007d3082f81947c0004e860f1c00428468a00006080041b4dbd648042080049301725080e4203ad8001a43af3c00420800bfb0018108028080061f0e7cc0805408043f1007a28800809da1800060817a1f0003dc802e08022a3003d20804408001f30116788010080142f005688807a080123101057c80661a7e980034085830000808113bd0011c08034080099b002718807222ae44000c080068500f29480200802add033f6480a6080016102343080e0080195b00cbf0818408000490800199159259402c0803b890007908042080158f0013c480e4743e240066080026901605880a008000a316e018800c0800a7b02d6c0800609d16cb00000c80242c712c0006080007106afe0800e,
  0x8000a702467880061ec5dc001e366f600024191028002c0805ebb001a80802499ad4800960806997007624804e0801efd0008508156080055715fd0c8022080443b032e80801408185f90001d8804807947800be08000610daebc80500800e7537bbe480d204a6c801740800b1101472082949172e802100d8298006408004a30bcf70800c08001b701273880601ebd180006080550700042c80120ed2b80066080029501c3d480360802351003e70801e0801b0500510c800c05085c002a080093500193880304104d8002c0801bd701609080d008013f900141080d80803067000720803e0802fa504310c800402a99c0018080065502f004802a5b6e180008082496b000cb880040800137909f00809808006df07b65080a8080227f00218080be338f94004208097d9000180800e08002810332a4802803c50400601557cc002a0800013080003b224701002c0800c070118a88046080671900063c803c,
  0x2e5a4c0036080075110d170800a02fd9c005a08cace5000018806608079930007748038080067905332c80a20801f0d0b21a880063de0ec01380470cc060c09b134000a118e000068080a4930001d0807810ba40001c29d2b8005434a22000382b77d000d21060e40058073fbc0036086bd97000030803c0811339004f98800c0b5b600018080002f21baf0804a16be54010253f408000a080d577000384805a080005908007270310b10048719280001a080134f00397c80460822a5d0000c08038051730003a046c5c0050191fec0048b651e4003a12f25800060801253007b24800c167fc400c20801feb0007f0801008006a392be9080480814c8d00132080061f9fbc0036212fe8021008007f7170c2881fe080d469005ab4804a0800eb7076528822cc404a0004803bcd0000c080019944fd48802c3db0e0007c,
  0x800823008ce080222d0d8c000c7a292c005008000df040f64803a080fc59000450804208002e70dbbac83ba08014cb03c558826a0800c5b03fbc4805c08013ff00328480120439b8000c5af770009c08041110143f8809c0801807039c40806408001eb00e5f8801a025cc403000fc2bc00340805eb700a08c802c08079d90032fc803a08008ef004ad08042081ba13001884805008005d500e2c480045c43fc003250890000520827ef5000eac801e08cbb3f00006080ce8f7334003408009eb01cc748110080526d0016fc802808002b30345b4824c804c54006e0801c090a308881a2080074f21b6dc82881ef144013208001d303a38080600806e170012c0802c0800e8f0037d88028080101f01a3e880120800617005f7c80260800623390c38805e0f992400620800aab01cac880420f0404001e09e065f000008802408000df05d320804622c17c005a0245a0002c2f072800780802627004868801e,
  0x80d1c30009e4800e03593801560800025080002f06c3a50012082988b0006388028091a580018405fa800420cbae4000e080f175000248801209ead400220800b6f009e10801e16d7240042222bd0006609294730000248006080035b01db68801808008299c78a88006080959b004aac807e0d04400032080dcdf004c94807e1c6e20000418c048002408458a10002d080c0082ab5f000150802609fdfd1000014801e03fd18007608490c000208013f900575880040802ab9062b508012424314009608000b50162c0825a084be930000ac866c08058df02b954807c86292c008a080023302b81880026bd854003408017e9019eb480060801a7b02a210803c044c28000c1dc2e0000802d190001e08008f5019424800a080001f08000c50d23c10032043864004008010af17e524804a0b70c800363453ec000a080103935aac880240815a5b000900802cc128780024,
  0x80006d08001614038f1004e081d5750007ec800c0801c191b36cc80120800727004428802a0803b8103ab2480508a5ad4001808009f702999c800608046c70277b8800a080032b14b824800c08009710a7f34805c019cc400180841a3d000044800a080033d080055d0058e100aa08077f30004b4804808005cb00440c801e0801b370da840805e080010d01077c8042080001160ae00803e13257400e206c6c00018069e70003c9a7e08006c080003b100004304344102f608223250002d4835417195c00345ad59c003c08000e91946f4818c0e1fcc0050504a84000a15f30000020ec234001e1000017157fc0805a080074b1fd704800a0839575000078800e08148fd0000ac805822b2340032471758005a029e6c000608027c10106288004511e00004e08001f7080025700c865003e09e93800280e590800fc0b4f600206080091d28f37c83840b877402fa080134500d8f8800602c0240004,
  0x12e9a80040d0ca58011c2fa610000a2d4a340020085c4e300007480120805989003718809408002ab0800503005551006e06ea64003a01f800000e08005110120a4807e080247f00eea8803c0b0330005a1bc1240004080f5b700078c8020bee334002201a9d0003e08000a30a0c1c816031fa3403c6110a48026615b6ec0024080f8b7000ae4804808040eb00076c80162f5fc80026080305500ee84804e08006a100d5d0807e08061870062748010411edc0008080234501ad8c800c0a409c005e080001f08003a1074911000e08008330fe8cc802e082356f000678800e0804eaf026eb4803626bc10007808003d7227b4080aca0918800181c3f0800202f4ab800280804db1001f688054080007f9d1d00806008003d1006cc0802c0497d800360800b510f7a2c802e0805d190002a0831422c468033c973880017a5afb6c0156080398b0006e08028,
  0x8013370042c080fc0800c0b0118c88018032a48004e08fd3c002094e2bc0118080159b108e7c8080080061700a634808208006411b5e38807408006df00c02081300afd40004208077e100fc24800e0479e00030080792b006a40826a1172ec01869b0de0003408000f101d538802c080015108004eb00d7e100829b2d94010208004b10052c88060080514700139880180200b8003e8e4e940040080018d089a9c82b207f9f8002c08001750800283044411004c08463c90000d880020bf55400224f13d000c8283880001009c720007266adf400967d3e50003c073818003208016a9001f6480120800fad00a0108006027f440016080013908001cf0d39c900182706180168651c18009e08002510800281049bd502c2080267b032a188006080062b91b06c80740800097080046902446500ea335330039408004ffa3b2b88050080016701c3b88028056658000c08308c3000060805c,
  0x34da28005e030ccc00120809f2f002778800208089db00e4c4809a1c602000020708dc00b202d5e800720db96c003e0846d2300006880460822c21000aec80140800a9354779c860c0844b0d0003748006080019103b8c0800408005fb00f4c8801ad32e2c0046068ef8005c917bc0001606515400060825d65000e28800611076c0006080042d27687080b408002d701b288801e080008b3eca9cc0a20800da3002da8800c0aaf100006080005308000df02f725005c080d085004c6c80340800d690029dc80780fe514007e0800a850016f8802022be4801c808058b5001ac8801659bf8c006608216ef000450807808031b1009360801a08dc74005208014d50193988030076308002408034190508e0818e080009713e424806620c1f802ca080062b01ac54802208021730e27a080380809a25000970807c080122305de288060080040f295128800c0302a0001e08029ab01caac8012,
  0x9591c000c01be04005c0853ac01480825e1f00030c83cc0800f29066924821c080247f0052ec801a2b0d50003c6c5c08000c08015c500f820800c54903800480baed8005a080986b00448c80121f9ea000a0080019101a460800cc37368000608227690003fc800853769400060803e110018e0805a080f69b000124805e08049e50017d08032080021d0430048036082ca370005e0801c080095f87f8e8806e08f28d500006480de037f90000c3c350800240884e15000050802275cb7c003c0ab071b00000c805008018d901de648030080ae590003dc80a20ca1b0040e080009d080016739e2e503a0358644000e02db08004e1384e4000c4cc40c005808008e1009354801a08079910050e0802803fab000562d8744006a080262700537080cc0b4c18001e0370d40038670afc002a7df21800520f170400a408342890000ac802a,
  0x80236b0052bc8066083d0eb0003a88062027074003a0826a350009c0807e080092b1d718c8006d1c47800780800d0f01876880c808049370008988012480b14000a0800ad9004500800c150888004808746d70000d8807a024ae400640802c59000e1c8038089d99100008c80d22a5198006c3ffe5001c8156ca00360083f60001008053ff0009c0803c3f0858001a4919fc01260272c8007808005092064b8800408230950005d0805425777800120800be104bce4802a3702f00026019a14001c042aec001803012c00320800281098338801c08000b3034da08030080721100d080800208a5ab500008c8034080a5df00015c80e4080056500a26c809e020270007c63e8f800122766cc003c1d66f400260803ebd0003b0802808005a7003360802c0800abd1fa8a8804e08068b10002bc810c080fbf300161480ba02f5e000d2080902300084c8054,
  0x1eb7e0000c04c3d8000c08001fd056c30809c0a03580004118350000601e2f400600800b4711da2c800e24005800ae3f656c002424b17c00be02c118051808001e700f81881320800209124de481720819d9b001170800206f0a4009038d5fc00280b019c0018c9d8fc000e9dbd7000a24505bc006487e994007e0800e6b001ab88032080055d024acc804808077210003f480164d98f80024034bc0003608003591cc9bc8054080a1c50012e48018080230900582c80620801a2f0011a880480801aab0039888070087648001a3bfa7400762661a8005643decc01fe080006b08003b9030e01017a0801c8b0483f4847408042cb01614480061840d8008e100003b80532c80020828b53000a48805803de7800860816fc90002b480403d587c000c0646a40032080010f00e740800408004a928e6a8801e321c6c009c,
  0x116b3c0084080be7f000244801608077350003a88128405508000a021b04004a02bc7000580492000054224b980206a6dfa401cc1937f4025e03af38000e0800185051afc801c0800607646f2c8098080a9df000874800c027454005408001b1080042701d85501d808000b59cbbd4c1380800a611cea74801aab72e000645c6ce8000c0800161031380802c121688003c0807d53001b50803c3b28e8008205de7c0018122f040002160d00004e080076103812c800a329cd0038a08013af00122480ec08022730006a4810c03702c002c0806fcb01b98c8084080b0e900546480120b07b29000008803a0800b5715552c8036080675b01819881fa0f754400360805c05002c4880120802d4d0015c480960800059203e7880c004278800b20c2cac00f068febc000c0801541000c3c80240bb29c006c08001a308003b301ec9d004209c751b000018802c,
  0x1b22ec0014263ce400c405337c002608025f90a478081788b185003f8080d9430008208450080205f013a00803002db600010082384f000480800c0802531027678800c023d90001e1049f4000808000c70800313093f950072080014b50d0a08004836268000c08000bf080017516f80100444098c800240803901003df08046080038b01ac6480441eddb4006a08150fd0004c8802a03e1fc012009a501f00000c800c140c1c00180879f33000054801e08000970fe7f0800e080115f23b474801e0808249004918802a42fd24001e080094d14039881126e3e5c00540981b4001408d716100004c80280c87b4008c0ad15c00c408163810003b4809c08000ad2fbfd480624837b800b40802ff505d80082d40800c2f00b9b8807a0809fdf001c4c80100e50ec000e0479f80040081aebd0006d8800c08012c1000ff0806c08024df009648800659562c001408021f108bcc48054,
  0x80fe75000440817a08013270eca4c81aa080032930a168843008018df000f78805408011d1003510801808000533f2f40800228616c00120405e800600800d1f12b9c880100800f7f00c468804a18ea7c00d805b3240028080002b08003051b44dd001e388b7800a40801d7100952080060adc140040080013308006fd00df8d001e080014b02119880920800ddb3668fc8040295b9c0014080018d00b8ac803c0800d2b21f74c803a030d200060797d60021e0801139003bec8342080095501fe20806008167d70000a08022437a6c00c6067a10030208119e1000ca4806c082dc55000244800a080005908000611568a1001ed108440018c8e6bc00081967cc0034080309500656480120ecb98001e571e3c005c0801ae3000e5480040817a8f002394800e057a000010823320003c7dcb68001e3abdd4003e080292106103080220813b11000b1c804a0f017800221135ec000c,
  0x801c8b000c8480740800a1f006914800a33097800120804bbf000894801808017e9011c648042083f6fd0001b080020801f0f0027ec803a1ee778007208006b900321c805c080269b00248c803a08026c30005e880307e4cf80032080175d05cef48022a00200000601e564002c0cdf9400107ed7040066084dab90000308038db2bc0001608007ed00fb048134072d64032e08217001680802bcd001080801e080591b001a948012080094301de20805cb97608003c1b06100016023874004a03d7f0003c221d0800180801d09031a48808283c904007a219ef00208023e8000420630240062cfd29800f00c0de8001eaeae8c0004080321d00093c800c0802a01007df4805408039cd00bfac800ed6eba800164e1f4400088be7ac000611405000100410d000060802b330250bc80300804faf004adc8092,
  0x35b1a800400800edb0199688056080bea9002c14803004af6c00a00b79cc007808006cd003e34800c3c689400a40bd134008e88fef0006e080025912cadc8072bba390001208000b50b4dc480de05cbd00040031a70000208003e505d7b4800a08002f508005650075a90050080557902e2988148515ad80354028aa0035a080021d2bea8c80661ac16000e01084a00040b72160002408dab9f000018800819c078001c2e1df0001e08018370039e4815e08000b50e774880180800af10019a880300519f80034078ea000142ed3380018c81cb8004608b95bd00006c8050069af4002a29c318001e08d20c003402c97c0056037be8000c08083cb000aa08054ca5d5801ae01d70c0212081a3570001e88204a20c10040e09741d300002c8016246558004443a3e000224e45cc00fc,
  0x81849f000540801203b9ac004808633f100017480440812efb0007e480be080137b0039a880a208001c1b57754800c067fa4000e1e5ad0004808000a714000080941faaa800fc08028d9000d20811a08073e500054c84f844439c009c8185bc00800802c87000a7c805408e6ab5000034801e0648a0004e07e2840018229d8400724bc050002a08004bd00968c80840b8fda90000048030080e6d500010480548e74bc002e08010f3125430801e0800f29031fec8008080172300647c80065e7b48002409c6d00004085b8910000a880306bf4780062080ada1000d84803401d55c000808019fd003c648066080d4590033a08088095a90003e08d4281000014804815a19c0016070518000e0804b310007348036080fad90004f080427896ec00660800529019a00803008073df010960800a0805219014b748036080079f0020a080140800679142928804608000c51bef348002,
  0x800b030037ec80320f65c800400929ccd000018804402d8c000348ff208006609624c006205aea800481496d80006080042700a424804608009050311a0800208007373b9cbc801208006bb2c2e288126b1666400cc0f454400b81b94bc03c808033b903ba4c811a03e72001322afebc001808016a9001204803c0814be700032c800c0800db70024748004080392301b444800208165b5000eb0802208347210000848086080be9f0008e080400800095281b2080060ccfcc002a081a953000780806c024df800060802d1d002dcc804a0802f0502f948802e21408c013e2cf8b0004e08003cb53802c8030582d8c025408001f30185d4862a91f2b8006015e4e8003601c0040046080007f08005ad05da81003808002ef741a108010271e30005a0801b65001d1c801a0802f810011a8803a02958c001a0800935003220802e08008e100bd9c802a2156d00078,
  0x1e7080008035b78003c080289700b9e0800a09213c000629100000787e069000ae080078b261d2c806813a5ac004608024dd0036488044038810026a09c604003c08006f701ae6c8592080075102b26080e61275f400ae974b58003608039eb00be4c800ac17388002a0bfed4004e08115ff003a68804808009231b6eb8801a08038dd00b0a4801e080128f076688802a08002950d1ddc80160800e35037518805408000490800551049ce1401e35e344005408a8fb3000024805a19e318000c080c1ff0061b080aa08116ab0032cc80c408011e7000d5c80080843040024085c50f0000f480dc080e73d00023480080d8ab4003a583680003c0de648028205b32c02822feb0001aa08dc84008608000bf04cfa0807225d9a4001805b03c007808110d700088c805a0326d8003a7cd6ac008a1a59e0002c080279b05a508802e,
  0x276368001e4baccc0120142e8c00d2080953900a7c8812408002d7080057701023100ba01b68400b402c31c0050080078d1c9e2c830a080685d0013208278acc6f0003c02a8c8000a042edc00120315c000181bb1f000bc080815f00bf18809008307bd000098802e0800a8b21b22c8008081d66f000524807284e6c8003405afc0009e795f340052020520005608000bfd4731c803a083e6230000c080a4494138003a08006f10c4dc48054083d47b000204809e6b48e0006a0800167080064d00a46500200780dc008a08008db003028803403c0f001d00b4a9002ec7182a8005a080188f000f24804852a1e40006552648005407e6600092171c7c03cc074e0c00c00808f99010cf4801c922efc006c08003e51ccadc801e022f38000802b79800160801b4101395c801e01a5e000327d0a8c000a,
  0x802a6d0d3a84811e08053470023a080c608000a708003c701b235000e080033d00b9a880486f86f802b2080d04b008cd481bc080013308004bd03535d00340bc0ac00363c0a08000608980dd00003c801842d65c002459eb24001e08cb00f000078800c08478eb00012080960866f400140813e8b000cd480060800959018400801622cbe400bc08000c50fd30c80a60d5f3000d208010c10367ec8008080217300547c801ea56320002a01f6540196080374905ece0835c080289f0024b881060199d4002a08000957274e880620dbe44001c08181030004ec801408010733a384c813e080833f000338819008cbf8007212414c0032026a80003c342cc8003428f5600042080b74004e5e7880003e080d12d00170c80d017283c006804852c004c0ab9e4000e081390d0002208028074fd0000808020c510298080280800035080003d09dad1001208004c10c5d0c801a,
  0x8002650de2b0801e07a1ac009008686cf0000a4842c01fed400343bff6402ae4922f80004191250003c080157d012168801e08037f300c174801a08043f10142a88036081a281000254807e0800fad2301408004082293d0002b8804e0ce46c002a0891e37000048801406ede0000a080353b00095480122172d80056834274006a91c15800060248c4004e080663b00024080140800071080022303909900480942aef00002880340800fd9021420803c0800ddb05ce98800c080276d00d7708072099c87700000c802408226bd000444806008074b9000b048066735a3800da02a97c001c08094a5000e348018021c8400141af87c007808076f1000e14802a17be500022082155d0005048024080025f010e54805a08061f10008108006080057700b00480540800a1f014b8c80566d303000ca0ee02c0012080061700f168806e025b3401b6080422f01123080f40801bef0cd3f880b6,
  0x1d55b800fc929d70048a0803a1f019cd4800808000a30c9cac805a1637f8002a08028130103b4803408027b900b03480960801c8100e6708006dbe73c001e19eb28000c2d32100050c1a9b000661557c4001e5f36f8000a434304007e080062b014b68801408019930479f08018dabd200090080012508e60080700804bdf0005a080a804f95000321d0824008e29e410000ca5c5b80050c830d8001c08024f70023a0803e0800a49003ddc81b4355fec048c080164502b88481640805e0700232c80600826ff900022c802e08003fb51018081947825e8000627d954008e117030000801dce0000a38f9dc0020080160700c02c80280473040002090aea3000038803008008ad432ae8807008002ef00e9588024031a10001861c8c00054082e873000768803cac122000fc08003fd0423d88026080e9b90028ac8066,
  0x80653f000420800208054610166ac804609957000865ae6e4000608009e300aca8800a59309400260b2348001e14ca7c0024080146f000ee4805e080038bc25de8804a080ded1002f2c800a085599d000030801a01c16c00483f0944001e100090004808000bf05f7a080de08021850011cc811e08003353130f882fa069bac02041be99400ae21e430007e080014b0f1d6480361ad6d800620805a9d00c81480a208036e9022c6080480800053048290803c1d4718006a08001f701bf6c817a080ebc1006690800208000e301237c80481df08c000a08000d3d9b288c06e0277b400102e2e7c000201e02800d208016af1b565c803611264800249b25d0000c602d2800784db148001e08008bd0035ec8042080283d08c60880102445a800300800f6b0035b880420801181014a6c80d809867c000808005d145e09c8070080136900135c81ee,
  0x804e910005488078080594d004478800c0800d03095cb0802408007cd00255880180800815003e38802e08005931feb7c8096bf53b0007a0779440012080c15b001f1881600805b3d002ec88002080f3410023cc804c0f4efc0020080534b0037c482ce08007c9001fe0803c126678001ea21c14003c41292c00c808007eb00242c804608014b70813a880cc302c40020c0c281801920801fe700427c80400863e41000024808c0806839000254804e024cd00010585bd0005a0800053080005906e1e5007e08053f5015600803008380b1000060800806aa900030059410007c08007f7004c98801e2109840026080038b0266b0805a0decec00840805cf9001bd480c6064258010608275d10009e4825e0865e0010e08004a365472c84da08001f32087d080501b283000180800cb5001d00801c97dc2800200804a6b00c808800a278c64000ed2182800d6c329340006,
  0x80078d299d0c802c08001678c0e7c804e0802aeb002c68802808000e5087dc880440801511000d7082fa03d8a4000c0587a4061c08101bd00036c805c08013df08c80c803a08001c101f140802a114c840078080df550004ec800e08020b90756a0801008000a308000e5040741000207218400347eb6c4003c56b9bc0080080006b0393ec80660811d530001d0800a1cf644007e02f580000c08005cf0273788008080040f0061a880a283b9ac002a0800101cc9040804008002771cc5c0807e40620c001a08005990028f080466b439c00d41d25ac001c08004811caa8480020800ce30095e08012080f9710001f480160803dab002610806605e98c00140701cc023408565f1000134811e080033d00748883840801ab900ced0804e12f9fc005c0804955003d3480286e4144004208017e100ba1880200801ebb00cbf8807603fc3c002003b1bc0076080a63d0053708030292dd0002c,
  0x8030ef07ba98806e0801ad703113c801e08000492292a0800c07c0a8004c081c3df000270801a08a0f4f000034801e08a154900004080300b9f60000a0803277000534803210e32800ac1cea500056ac3c6c002a0800e6b1f0570800c2bd52800100801b370023288008080210d016df8801e10000e91dc614807c08012fd028aac8198046bcc00080806053005b8480220800bb904ea5080384f82e0000a0802ec300ee4480d8785afc01e60800199644f10869e080135d0deb8c8006a70d28005a415424002208001b7029cd0801405f7c80012080430700adcc80100893055000024803204d200001e082c1c700014c809008481f900031c808e0800f0d003a088036236b2c00241f9d7c000606736800a4022480001e1c580c004208001cd00b2c0805a095899900001480e80c3fcc00aa083a8070003f8801c080005308000616eaff1000813a720003608154f10014d4801c,
  0x816cf300053884fc080b939000390802c34a258000a080109d1610dc8014080251900167c8052,
]

theorem S0 : RSFrame.seg 52065341000000 52065341997656 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000445140500515455455414511551514455555551545555451455551555514415514510555555455555414555514554155555555515515554555555555514555555551555555515555555554555555555554551555554515515555555555554555555555554515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065340991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52065341000000 52065342000000 52065341997656 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000445140500515455455414511551514455555551545555451455551555514415514510555555455555414555514554155555555515515554555555555514555555551555555515555555554555555555554551555554515515555555555554555555555554515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065341 * 1000000 ≤ n → n < 52065342 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065341000000 52065340991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065341 <= b) (hhi : b < 52065342) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065341 52065342 RSData.cov b hb hlo hhi
