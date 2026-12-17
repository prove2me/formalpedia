-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065299
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:25.880594+00:00
-- url     : https://prove2.me/submissions/60fac84a-a3fa-4dbb-8cf4-d6df0729fc60

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065299. Every even n in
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
  0xa0f0f800f00dc81805c4080972b006fc0807a1ea4ec0018080588d0059a48006082fc95000050800408066b5020cb88050080959f004b68804e0800313011b6c800608003550846408016080c5db000b04803c080085332f7e4800e080374f01dc00810e251bf4006c080030104d1dc80120800067080007185b539001c084c3070000308006320e5c00264c488800780814c75001e68801c0575d0006601d28c006c0e0a9c003e080a3a9000fd0805808006a107f9e0862415a75801b69e3b44000c09a621300000c80983dc58c0028083e34700006c801e080065300d158800e0800c0b04ba04805a07740800dc1a1ed000382f66e000040800e8700b0e88084196d10001408004cf43c088803a086e2e70000848024c59f4c00440800c77002924800c023cfc00300804bf100444480a2021878006408002dd00a2608038a2247000302d6d9000100e47b0163c,
  0x80006d027cf8802e083d7d1000054801238dd6800300800097080010173fcf900180801279007de8805a0943d4007808d576f00006c80060818c01000528806843cf2800cc080146f008f00804612501c00141214e400405600ac0152136f780028080a8970074b8802008b486f000088802e21fc6c000c08002230068c480e666c7b8001c080448f048f6083ec58cda8019608057af00711c81144be5bc0074080260f00242c80d608019a9000f608068085a3530001f080786a85200004080001f08000c70d9ea900300800083080010d02b0990018251a1800505dd2b800540804577002fc080480d70f00018085669300020080063557b4002807047c002c0821e290003bc800a080002f093528804a0da29c006a02e4d0005027c17000220800fe9003a4480365cf280007e080060d0e7384803e0800a75a236b8804608ab6bb00003c8072192f1800ea0800dd305cb74828e,
  0x21f5e80116080074b140a4c801080939400920802fa505f348808e01f56c003e057d7000040804db300385880500800cfb00e48880280542580090105b88000c5d9240000645fc54005008008ad0185ec808e01c9c8000c01d0a002ca0801ead00473484ce2d26d000201b80f00082080028303c6cc802608003fdd3b3e080ba6ebebc00065ff1e0001e53ab74000c0800fa30ac00c8024080043f0095b4802a08007c90990708036ad2ebc000a50655000445c792800fc0802851000610802e08004bd004d9480080ceefc000a3aaa90003808003056bc540801c0803145002448800802d0c800480801d5d003578801c28f7d0021602be0c00080be1b4004608077c50049f88074080038f1eec8080a6ae0144010802ffdc005c0801a930af564823a080068328746880fc0801a23006100814ac08a740222,
  0x3f6e2c0088050b5c0008080055100533c80d008000ad08000b5592dc5007211cd000042081ab4b000d5c806209110801b40a0d10001a79b6d400a20800b5d00243881c2020bf4008a143fc0004648015c0036037f680024482100002a0802275000e7c805c080090700310c807c08161a100018c818808009f507b3f482160800ac100a840811e73edbc012602b57800bc071440001c04873800a408029bf000ec080460afbe40030083c5990002c480c608000d30bca4880c80805b1f0022d8808e93c66c0084039c6c006e035878001e0960940006045290000a11dd5c000801e8cc008411f6fc01300802b97002dfc809c08002090abedc817408008210037a481a609056fb00003880900ff8c801805d9ea8018c080021d74c3c0802a080018d00de9480ae0803841001c10800a0821cd10003e48026080db73000250801c,
  0x12d12800a80825d81000678800248de1c007809de4c003c0807de9005414801c045c8400a20401400050080fabd000ee0803a50b6d400482ed964002c01981c002208008db0ce580801275f7740390082df8b000174803e0da7400144080749b00ccc88064023850000c030f4800020200a400480ecc2c003c10744c004eb3abb0001208007cd005d5c8036080015d08006b900f2210154081ce5900046880380801b9102be58800a6e58fc001201ecf000743387f800400806485000588834407d4a000360801ad5000c2c80465b0998005c080099b00a19080580802987001080802abf1c2400140257740016080b5670003788188075c6800c6080d3a50002a4803a0806c050016f880c808052b1000f28801c080004f07c5008048082808d000870812e080051703a74482560828df5000168801408002d703afc0804608001af00be8c8008,
  0x8068ef0003f0800601a1e40030080044541f784809808052270168dc81f2029c900028045fc0009008001fd009720821c08823690000a8800205df4c006a88239000121065b4004a071f08001e02c3cc0042020b28003608298df0007548192082f4bf000218803c080008b08000d33190d1004c0431e8012c08593950001e080200807f330008e0803a3cbe8c0002bc8e3802ce08c3c1100003c81ca9777380028ad28a8007201c4dc00060c376800cc083b08f000120803e16c624002408015d7196d24801668fc1000060800bcb080bbc80f20801093005c80801c77c9880056106a2400b808013df063bac82784e89b40064080153d002184802608012bf00344880e2142af400440803bf503b26c82e208005d5075c3881e0082aa6f000118800c08053ab003f40803c10379800a61f5f84000c0213cc003208092710028008004,
  0x399200000a081bfef0000e480fc080438d007cec802c08008e117810c802e08000ef2475c0803e17689c0034080010104a16c808c0801393002efc87e40800cb904d66480740ece64002a964640005223424c0038082b59100035c801e049b10000a0286a4004e08001bb03a44080180800a3d408db0808a080028700a4c4802a198b580012053cdc003293b3e0004808002d7006d7080940802e03000708801208004bd50e494802c496504006608078fb006620801808000e9139c7080040b4fd8009e0800251009a4c803608010f100af4082e21dfc0c001001e63c00ba0800b7b003c48802408014e306d1a0800c0985e8d000018805a87c414001e08003a10057788116a4ac0400a008001cd00f4ec834286d9a801bc0802eeb058ad0801408a57c3000058803c080012533aab080660800f0701d5c48018080075702941c80220800f0d0016b08020080a4c500a730800a100004f2867ac8036,
  0x80f1070002d4827608086d1000bc08016080a1410002f4809c2baa84001209ec955000018803c07eb4000200801d3900460080deceb084001c080356507bbc480140805cbd001dec8018dba6e4001c080013701f5b480420800407008d48809c082f3990006c080c601ae2c0050085c2310000ac83e4087b3d300002c80166923a0006208010b10092fc800c08743ef0000dc8028080010162a00c801e020c88004e080c253000b4c802a0800595087348800c0248d0002008004ff0090d080ea0bdebc02fa080094d1ca6d880b8030a6800240804c93020fd0801e034314000e0800c91018c98803c0815aab00022080760800f6702979c80c8080026509404c80460800d010011b8803c0775e0006c7a5e1800020800bdd009034804208001b100c340805208016c300b874801e13f560000c08058550004c88024766c8000602cea4000120816ec500009c803e01c4200024089e8a3000028806c,
  0x1adcc004e08008a50f058880620801bd904d9a480301143dc00100804963004c14804a0c929000c0d117d0019215506c0166080062f00f78080180800443004230806c080028304969880026837dc009a0f2040001e08009e300654c818c043074017c0804c61024ea4801e0800bf500cf2880580990a53000018800c0b4090002608042850097fc8006040a18011808001b103091882480800dd329c0c8801008206510001c8801808012d1048d088006080061f002cdc803e114400006467d3880048a4fb98013408010fd0d804080040800be90034c8801a080025f27c6bc805879929c00144c481c0006080010f08002ef030da10024022768004e0e0d64008408040db03de8c802208001af28a4f08056a1e3ac022608002a5009948827034cba8002408053ff001b308020029290004e06906400e4096886f00001c800a0800025218c88c0680800ed52204c8810e,
  0x4b6f70006a2b3764003c0807c690091ec808a0805e7500c57080120800b150a7364800e04e8300040081596b00015080ba01fb0c00720897f3d00004880c2078b6c027c080b465002234830c411424012603cf9800120ec4140004080821f0002f480440c1fb4002807b294005a01a3a0000c088fe2d0000a88036082f0750000e4801e0800fd304afa0800c01bdc800140c9d60005e08006c500839480300807e67008de480d80802bcd0041ac818011b56c003e0ab1d3100000880f00801a4d0deda8802e08008ad01200c832c08015bb0520cc80100ae84c003e08002512717f8801c080504700567080ba97464c001208000df08002e3014689002606ba1c003c080d76b0021ac805a0800dff00dca08064080019101a47882a801c8b8003cd309f0000a138b340194778bdc00180800a8b002194802217f82000b6087f2c0012038dd00016,
  0x809ff500910880362b8e1c0002080a1c5004da8804603af5c000c080345700069c808c092ff3b00002c80123f482800b2080009727e934800c0800bcb001a7c801e080028d5a627080e008000ef04e97081360801bd113bf6c8116080e7dd0002c88118084d2c10002e8800c0835a1f00021080da0f091c021a0470b800020800f6b0314cc802802361c001e080064700ed78801e08012c118a8cc807409907403a80800c9d8cf47c8004080186701f4ac801a9e2468007201d8b401301aaad4002a0800d2b0070b080085c0ec000300802813041d20800a08000ef01d9ac8066088f800042380d6c00020cb18800281124e8014a08007ed001d4c8206083727f00033880a00dd6e8000c170070005a08002510221dc804a080545300030880f608031c701976c8054053bf4000a02d540003c1e2b68006208001d3080052f013b1d00e208069b300024080b62041e40012,
  0x805fe300bd70800c0864bfb000098804c0800013237c60813e222ccc040a097410d000010802a8d966400242da21c000c22c0dc002a03b848000a0800de73b4c0c805a065ac00036080004f0800151045295011408019c71f58f48036080018d7410c0800686d8f4009c0800925987d448018217c74004e0800d85004f50803e0e3284000a0726600008080015104103080b434ba28015a8424b400ec08013c30013b4801208112b10010888094080028102a030805008018b3000b908016185cac00120479a0008a039dd400180800db700d91480060801367041130800c080019905548880d20808f69000f3c804a0800ce34990c084ba080150b15fbc4800807ba94002e0803a630062a08054b6f6580056080d5b5001624804c080009d2fdb9480620801bc51a843080f60817bbd0002ec804c080d04f0001ec80060800377008160801e3ef6ac005a08017e1026bb080f808003ad5e2dc080c4,
  0x803463015268800acec2bc00562bf5f801087c9aa8019208173ed00067c800c6db74c005a08097490014d8805a08089ff002af4801c0800a67019d34805008051a1005c448004080005908432480120800bfb0014d0800c031c98007e0c0e7c006808029a100947c800608527c50002808040080ac45000300809601e144005a0891bcd00006080140cf748008a9308e403d60292f80044828a90002e080067f036ef4800c08091f9000384801e080026b039300800e02ba3c00943e99f40062072178029245d3ec0072080011908001f300cc3100600800cc70131d0803808000bf05374080047a7558001a080a421001174804208028bd004100803608000a7080021d028815002e0802ccf02c808805010a6a8000402d09000360835da300006c80ec0e9a64013e080385f007190825608000a72fb1c480080800d0f02bf1c800a764400003c05f958001808001010703988104,
  0x8f5b8003008284ad0003c8803008000b502a14880c0080f1ed0025d8803422c47001a40812dcf000fa8815e6c59fc01de09b97001b65ca8dc022eb8c1e80020080514702753880480800c4198e258803c0801459008320801e0910eed000044803a026f70002c189398003608002f909dcb480a608691150000608056080003d6c0a3480361771780028080768500400880123837e400143c1ea4007e180001f3c8a10802408016e50d5b48801075d0c80234080023301ff2081a00800239008b6080c019d9e001000801f0100bee0801a02792c00d0197f34000c0800b6f15a68c80320800be1001790801cdc1b6800080a16a801b68a00f400a603c21002760800c0b002d9c803808016eb252f74803402202c0038080299b0149a480040802573025f5c8014031e6400a008a0805000024800c080016f0288e4801408172070000a480583a11cc04ca,
  0x1f60dc00060800071080030504a3090018085688b0002d8803c019fd0006409179130000188038080036d00bb58802ac20df400120807e910017208030080b6b30092c0803c0807fc9000b48800601c32400060826939000910800c0802333000778802408006a1024070802a2438bc005408126670023cc803008002cf01495c800c01e77c00181fbf2c005e03fa5000320800727008c54800645400000a008003fd0b91c0803e4709b4002a153670003010621000c004caf0028c080014b0c03d8855e0f090c005008024cb0eac34800c08064c7000334801c0887f4005601b56000060800b890096dc803a0803d33000c60805c0af9d8002808006c50a4088802008003cb139ca880343735f0000808001c101eee080280205b00164036c58002208034c9001c2c804e3e07d8003c08002b31a397080f80800e9b003e008042080c18d0003bc80d0080052f00fcb48002,
  0x8000df08002b3016431007697254c01b6080008b0c4ab883ba080078d02c16c8032312be0000a080045d008724800e0800a750d225080ba3e8f6c001c06a86c002401eeac001aa6fd18019618b244027893031c002a2fcc98001808002cf018d78803608023e3016444800608018d100df3080060c613c0058281a0c005a070a40003008001a302ce2080320806a4b001f7c804608011c5000ff0805a08030cb000ce480540801b59010b54801a7ef220002a81907c004808a1b430000a48072290ac8001002a97802e2086dcdf00006c8186049ff800740809949000c40803451e02800a408002e308008210078110060025c10006c41b3e800100801c550a6d288132082cd1d0001a4813e080059300c7f8805a0801021007be48074080059500b1ec804c0807957000744801e080001308004cf10c729000e08093c7001c1c803c185834006a01b8a00002080afa3005614800c,
  0x4fb2f4000e7216880366080201100bcbc800c13e91c000a7d2da000a4bc0108001e5c0bc4001008016f904ca7c803638dd50001808000470ddfa0805a080472f0019bc802a08035810005288062574db4034c080398b000954801e08882470000c08014082db53000158803a080035b0302648126021df80114908490008c080048116b9f8801c080023b1f2f6080026c9db4001e0800f0b00776080901e2380003a080029301500c8020050ccc003a080013300d99880843179d0013e08001f73a7bbc8110080074500f23c807608001b70ecaa8817c0e6150008a048b0c012c080c22100240480b208007bb02820082c008037df0030808016080b40b001fec80380801a030067fc8102096be7d000020800a080254b001f5c806610950000020836013000434800c08608c3000044800435ee840060080023b00dd3480303291fc000202ebb800122fb93c00a2,
  0x800bb9007850800a080eee1001dc481522487f800ba080048b08005b3009b5d026a2884f00048241a600012080b8af00014c80641eec6400ba080b17300048080480801145015f90801e7ee06400b6297158002e5e76f4017c08012df00160c8004080019108001bb09815500120c541800300ac668000cc3267000140803605084a58801c08027190012f0801e0cb0f4005015a96c003408026150d4db48026080497300e4a080be0801e89020d5481f408019a313be0c813c08402a30001bc80060800d3d16bf48803c080004908001cf03480100680c9a30007e08000f1710fd48378080025f00db1c811208010513bd1e0805c0819213001d188004100010118e0a0801a080154300f52480d058854c00023bcf3800460800943046ac480320801bef01040880943ca470006e08090530061cc80e40f34e4021a4a8668001a181ef4001e080357700957880400a756800840813561001fe08036,
  0xc76cd1000004802208002099474a8804808004b1034368805408055070002a08156195a1400542af11400261ccf400012080044508005270037dd0052080cd67000198800208017e910af0c8004410f34000e0f1c10005a18556c004808001cd08001eb07a36d0042080033b01ed4880e401cf4002700800455b8b3e0812a080044f0097a48090075204004e08005514abef0827831eb20003c1f3ce8004e082436b0004b4800a2f1108004e04bdd400620802e6f000778802a02c68c001c0e232c01ec080bde300021c8014049b74001e12a7500046080394d0332ac800e08001a302303880460804b3100063c80bc080042501060c804e08000e30a4f38801808011c5087358801c05f6a000240890265000048802a080df99002724800203ab4000b233d9d4003208020ab001388828e0c61fc009640e4f0003a7ab3d4001a080017f45fdb8800419a8800008,
  0x800df3047d60807808000c50800209016171000c08021b30031c880209f61d8001202169400160800e1d001cf880360800443021eac801a0391b800421a534c0004080949f00044480500b711c001019d46c0002080013908004450181a9000a0837e130000cc803c081041b00024c80a808002a1040e8481400d046c0004067e0c0032135050028e07ae64025e4cac7801e608009892066ec80040802eb10943ec803c0800e5704d60480422d7ff800304368d800b4aa2f2000060bef5c0008027a0c00469f9c1800740802e19003830804008002b3005b5080661820ac0036b2bbb800a4ae9d7000060ee5ec0004080144d0026dc801208009c71f54c8801208018c1022104803e080008b0494a8800c729ce0000c9647d800b408000479db3a082684d3cd000c2b6432c0490080006d05cd8481160808a6d00028080040801d75001908800e,
  0x81307f00024880160ab45c003608000a3048ea080544d968800da0808a41001a2c80dc8468f4000e081b42b0008508004131e08001416b4c0005e704b2c0042080016f377a0080560801085063e9c8094082715d0002ac80025ded38000601b97c00824ded88002c080a43b007640807e08002e7044d7c801c080361100b60481b0080017f02207485b80817c57000fe4805a0801bf7001098802c083ecd70001f0800c0804453003d18805e6e694c001409178e300002c803c0855df500007c801c98fe5c006ea76e88002a2a008c0058080072711d54c80447630040048080580d000acc80700800c9d199c8c802c08010fd015ba4804008640a90000548030083738d0003fc802008001df01c5bc805a0646000078c0757000eec779dc000207be9000c6061094006c0803c4300165480c02e596405cab4788802b80801eef01ded880100800869009fa88024,
  0x80f20f00293c801008002dd006f548020108f1c000a0705180020028bf800221000115081e1c807e080085300a1e8806e0cd66c007e0801d89017cf0802a02167c0024080975d0002748018082c8ed000524808208023ad001ec0801e0498e400780ce7e400de3c55f801b212c70c0294024b3c01c20800d3d003ab884080800199021a48801608000c5017604803807822c0016080004317b650808c0800209013358805802a138000220cca40028087155500003c800ec0c5a800180802beb00050880220816bd300009c800c390d5c000608006b90790e08002080521f00b2c48028030e0400320802441001e388010bf167800b4a222200002157ebc00405a4eb4004205719800181bf25800060801e07198da480364f8db000ea1e9cb401b00806ccb006234823c47b8d402bc338dfc006e20a050003c,
  0x8006f105ca288244080006b080009d2721f1001208001f70248c4806c08021950012cc8036203478001a0eeba400160800d8d4de8d880080dcfa8007208004ff00895480424cf9d000600803fdd009770813c080253d000ac880c008017b32775a880141fccd0001218608c004e23f1d0000c08016db0192f8805408002d7089a708024080169700aca8800409816000ae08077e90001ec803e22a85800460820f4d0000b4801e0800b7b18678080180801e7100d410803c08022310127f8802c08008e9004780809c10a458001e01fbf400300866fd7000034808a0801df502a5f88250075978004808026d5001818801a080014b08001cf0294150004083e6170001d480261be3200562080149f0053348066031e9001b60802e9d070134808c08003730082b4800a08005c90911b8802c080038f0047608004706068002a02376c002a082c0c30009f0804e246594000e07632800a8080bb1f000e188066,
  0x2eff8001e080682d011a84803808afd5300008c800c108b44000c0800a8b1529d4801e939740001001ffe00018080047f006990805008008f500b39080468fae34001808035a10330e48002082d6c100005080ca0ddbec007e64ec00009024fc600042021dd40264bf1954009e080cd5b003d58801808000c14b086880160803cb505424c80500800f5b000fac80a003ee14001a08001f3046348802a08006072a8be4839a2bf1a0004a8decfc002808011ef1042ec8018029814003e096850003a0823e2100057c814c9f6904001c080010f080023305088d00920807879019bc88088062f580038080991700ec18803a01cb6c01a4087620d0000cc80b6af154000160808bc003e08010bb002d6880060bb594000a081e2ef0004388054080015108004ff00fe7100922a32e4001216cb680016080015b9cfdec805c02f50c00520801d87002b8084f4,
  0x27a5c00960806b5f0003788002080156708d734800c0802c0f0016ac80340800de50315e481323a8360009008000490a8540817608784bb00003480f6080042d8666d8844a0f331c0010047484006608210b90004388012080568300b544803e149a38024c080586f0008308016086ea6b00003c8054041ed400ce4a3e400028080d933000690802c03791800b408127bd000770800a07206c00180274bc000c0801b73112d94800c3a93bc002a0800a6100550880562ee1f4001c08016db0b8a64807823b1340054080015b149f948030039b34006e280910004008003b921e8b0803215e9d4003608017e9000b20800c08004eb1b6638801e027de4005808002bd1c557c80ae08026b30b5500801a021cc4003409054c01e015db3c00780327e405840800dab01d4dc81d20800f6b0f0f488038081b1cd0003c8805a084c33900028c802410b5bc0022,
  0x226944001a871af800400882fab000108800e048af4001c08000e5080019108c515001837d8bc001e080039700f978802441424000720980c3700000c80720801ddb013ba8803e0801e4d006734807808046430078dc801808110c9000fbc801e0803659000b20803c08142c9000128800a33405c0054086ec2700009c804a0e8e28003acce64c025a081153900067083542ad92804500803aeb000a48800c1342f0003008028c10680f0801621690c007208003295ce920801a3ff6ec0064022f74003c080401b04958480480e2e840008106e04000a08011d7009c18802ab4318c00021173a000220807673000684800e080094301028080340800b5100de78800e080040703aba4807c029a9c00080b485c002802907c008c0800035080024b2a8655000a0379380030080aa5900c67880180800a1f32806880260803991002f6c80522453280024215cd0001e,
  0x2fb98002a080206900125480240c95ac004208000a70a5408809c30c690005c0800305006cf8800a841a0400660316080018080309100373880184fd4a8004e080034708003f10155050012067ba8000c0801a030c22e0807808002d71f5450800ec37bec00280807b3700f5048026044438001c100002542c0c0800c0804963001818801e08000ef23840480500d84ac001c9ef19c001208009f500eaf0803c0800d210cab78805408024bb015990800c08012d1007e488024080038b008430804e02339400142801ec00160802e93060180801808036050081f08030066ed0009e045394001608011a50033488060025638000e0397dc001008008bf0060b480180800e5d0188c4804201f908003c0b796000602553600030092640000c08205ff000108806e081948100086c81fc080012500c7448332072dd0000408016d318b6e8803008017630263e88006,
  0x7417a4008a80331001400c64d00052080138b01734c80080a10731000014803027364400660800e5705a5f0803408005ab00898880260fcecc01120800241012be882a201f21c0124080018513b4ec805a35fb38002a080d51f00066c803e0800be92342d88030055e08009c0c1fd0000408b6a8900001880429b42640032080042501ca808090082f69b00026081320c0a9c0090555eb4001608029d50033308006bb40040086cb30c8004c08002a5070800807808001b101df108020080220f043f70805a08026ad00694c8210082090f00148c830009eef400280818659001ca480240ecd3c005a080087179ac1080261fa92c00700800e6b0177e4801e080065b005b3880120803383015e34804402c61401081b3944001008006a30026ac80c00bee6c00620316280288178078000c0800a8b56d100805e6318e4002c080fd7b0006ec8052,
  0x80ba5f000a9880a408035410005b080d8080d6d90013a080cc08002f9795e9881380801aa7000a88809414559000243515e800240caf2000122adefc00300800dab004bb4809e080bd1d0029208060080010f12c0e0804e463894007e080fb7d000248802a03b89400d604dfe804100800cf706c0c8803ac95a3c017a080080f0972c0800cb66a1800980801feb004528806a087ec8b0000b4802670b128012408004191e1ef0801e4fead4006c04a8a401260801bd7000810812808011f5019a60800c0804e67000668800c0b06f0004c0850f8004a019b1c006c6179d400cc128e84024ca303ac0150043ffc00104b29dc00d8025ecc003012a8b401aa084528006c08101a5001380802a08239e90007a480146347ec000a261690003808010a31d3080800c0829927000088803c08025cf024e90804208075f50001e48004,
  0x55ad00030046530008c149fa80010b781d8000e08b546b000044801008000470e3e4480ae080038b0b26808048da427001ee0804465003794829e0801b3701b6a88024080c8530029708032214924004e098f799000010809408364e500007881040245e0001208002dd03e0ec805a08183110000e8805e08051110185948050080044308008530036d500a20ad8d9d00000880d208002770403b48112a82d60005a08904c00320f27c8009a08b6f9f00002480a2beb75000065226b4006e073d48002a0800cf100142c803a08106000c62c3ab400320d08d000900d8a30001c081dae90005288620287cc80070080b573000ac8800c1c63e0004e0820e0d00074480500c097c003c5b6c4c0016080003d0800107516181001a0c6f4c002813638c001a03240800b8135b58001843e138002602218c00c008000a72f6e3480e2,
  0x5c97c400120809b450039d0803408013d9000e28802408183b3002040804281b07c00060800b51020490804416fa3800700800277c78be8802a0800cb302dccc800208190670006b0803c0800abd0159b88040177b28002a08241a900012c81ee08021b5000ea881f008003a10e7d38800c08009fd066f90805010003c700413081140836dbb000098806408d3c00086020e840066d3d9380168019ce8016c083c4c30000c0806e0804b310268ac80a00800827002f3480325a8ec0006a02dc54005408009595afe648032076960002808000c5214ef08006206ba40006080015d048eb8800c081ab130002a080500801e2f000a40801208003b9d3807484b0080035b08d5cc8046214ad000180800607007b008006080159b06f7d4808608391bd00006880180800db700252882da0800223080023b00dac500b060500c001c4fef24001408019a300358c80700807357009bac800e080208900eac8801e20ea14002e,
  0x4d7d800320803cf10053fc8036080341b018fe8802e0800de54e9a44806e08005d17acf60801e74552c00220833fa70000608060180000d33e82082e20802f0505796c827208321a7000328833a084364f00003c804e523f68003e0c10ac003c08000b3080044305b39d00724cca500094080a78001405f240006407066800140baeb0000a0a0a79100000c800608001bb0c1a1080140a7a2eb00000880422647e4000a080045d02103080120806a2b00342c801a083f93d0004a88054035b700094532848003e0800dc91f292c808e080064d00849080300828093000270802001cab00090652ab00402452e04053a05e748002e0803c290128dc80660e367000540facc800240800b8d00aaa0802094ff60003a080096b0698ac8032080100300bf688022080050b007fd480120800133013e60803c081f5e3001308802a040fd400260804783008668802a159a040030,
  0x8023d5000750802c07337800040922b000da08030010042a480120801d7d0028e8802e09f8f400ae080205f0018c0805a0800d550f075c80d208009ad002ce8803610faac073a08007d3041008801008007db007a8880060801db71aa3848032474ad800360801e4908ac5c8036080166d0400a0803a02d474004a080a90700221880c407a670001808011c547dae08024280fc80018835fc80008086562900003880340800dc90013508038085d3790002808048068f50003a08001f776dff48026080079f009110808402433800f0073618001c08008dd00a77080067ee3040074080144d01769c806608e4ca700001080840840b80154080049d852ae08044a098980204033ad0038e068904001e2321b80068084b3ad000128809c2320700004080bd0d004ea8800202eb04001c07bc6c0030102ad4006e082c30005808002390b4180800c,
  0x800823006540803c08022210007f8801e083e81f00038480505bedac00121490f801da080074b0031e48034080481d00db54801e0800dcd034410803663ef04024e08022db0008f8844e724a3401520818a2b000c88800608009ad0b167c802222786800480805e45000258800c08431dd00009080080537a0004004bba0001210614c002608000c1016670808e08146cf0010bc802610d6c8001e080083f00213480940723b4000c11b76400980386a4000a2850a800080800a67276ed8805e080a7fb001e9c801a0802717057d78801e082d56b0000dc802a08236150000688064080074f0023d082be36344401762858f8054a91d0dc007e08137cf001938805a0800119117c6c8024080079d28389c8014080703300ade4800a080028101b900801407cef80012197c14003c0805f3300568480421b8018000408000b508001250f141100625197e4001c08062ff00708c8042,
  0x2d8b800741e6910004e8a26d40046814f08052a080e18900167c80be4f9d88008022c168001605964c013a0809413006e48801813527800c04044e800240801f0f1133c0800a08000170d4ea4800e08001992bc990807c02e398000c080247d087f0080080800aa92a3fb080280802861000ea0801a1d819c0012082153f0004b8805808002090084a8803c0196e0001208004cf009e948006080058f09c0f080d2080af9900051c80081803ac00342635bc00920fa73000340cc7c8003c019e30000808000953db1c0800a080013706cf8480841a586c00c80808f8300050c80060a1f00d000008866008092e7000668804e0800ceb002f2480040802d4d0015248006050328005a06caa4000c0808fb300af8c809808610790000f4803a0800a75055848800e08006fb0d66fc800404953c001e08009f7005b9880660458940014080075706ec44800a,
  0x80303b0060c88006080181d0a4df48096080152500770080280898b0002408027370018d88020967498012c08003f508006fb0053f1029a1735e4008e08000e509948080660a7e3cf00000c800c08d28c90000548038080164f017c1480123e34e80034080026b448c20800c086a8550000d88012080038f0bb6d4803618d51800180555d800420807d53000804804e0802c87028e4880b60800c6d08d394855810e37400161cafa000180802113009990801e0b08a4000c08399af0001a4804a082bb91000bf8802408012b3114e00805a348e24001608000c10232e080060800b6f00165c80500403cc00ca08007b5036ba0802a08009051604ac804e08005990c9630803008002dd0c3b708018086789b000060801a081f0e700047c805e0800449016770801224d16400f8031bc4004c08abee900002480ec08058b5012d5480de0800c9501a41080583a5480003c08042d30068888062080392300101c8022080118d1ecc008024,
  0x35ddc4001829a86c00180811eff00130c802e05f8c8004208000650c330c800c0803995003234806008164a10000e4803608105cd003240804208840cd000144803608000a72bd43080300269d0004e13631402d20a14500372080080f00cfd481f679e660002c08001cd080048b027f290070027ee8003635289c0030080635f00779480c8335e54006c3ccf4400ac25ac7c003008019db00164480202757ac00100826f87000eac80066569d0003c1f1f88002c0800fbb55b800804808004eb039170803aacc9ec00c23d4a38012408000e308005fb0223b1029a089167300003c807808001150317f480180800eb9017d9c8018a51314001e080adc3004170801408024a10ba3e8807008009eb075af8802c09e71000782c0c20009c08137d50002f88456080069d0f9254801675dfb00020034550001e24bb54000a0803dc900648080960809ca3000264800e,
  0x1b59e8005c1045f0001601a15400b008008f9073cb4800604e9b8010208002e3080042700c1dd001208007c306ec30805208001f314b62c80122c2d88002c72e0900120d8835000e4871bf8055c08001e7184ef0808008005e7007990800a03c4ec00440800d3d01111c801e080274d0847b8806a083b97700006c806c01e23401702372ec001e08006cd0590b0805408159cb0009f88036086ed590000a4800a080e1970001988014086b29d000040804c239898001a1ea7bc005e0800515085338805a0802b8d003564801e0802fdd00c5b8804208698ad00003c806c9c656400320816165001d68801624093c001e0800373009f60800805077000a208001fd023c6c859407825402081d0bd400421c8330001a28ed94002808171df000ce480200895c05000074804807e67c010c8ab904005c0894f9700001c8010080004f080017b0543e500621467b800a2,
  0x810b7900222080142db8b8007e01a5f40028080081501d8bc818008014b70e01cc85040734340050080d0bd002d9480540fc9ac002a6a7e78006a0800d2b25d67c805002ed74001c08180d7001ee4804208002ef037608801e26151c0026080048b0b003080062248ac0088198c9c001e080101f00c8b88072087f9c000608000e5026f2880380c6ae800be084db810000b4800e080a49b0028c080040823b2d000af8807208002ab00cd44809e080b31d007fa8800c0a1380001e0803055098af4806608015372ccf48806018332800700464e8001a02fd94006aa9fef0004a0b7e14026e080049301716082f008033a300718080de08068c501aca4802e43e88800da34b0f40064057eac001a0802eb1007858801e08041cb020aec800a080050900820880900800f4707ccf88164080016700a880800a128334006008011f5060b1c800c0741cc0006,
  0x800a57002f048020080042d2b10fc8004027f54003607774801d60272e402a40801d6900306c8050080eacb00055480480800db759746480d2080004904367080220800ae50085148008080ea110008a4807e0807f1900038080467ef7bc0042b2cdd001aa02349c014a0800eb9051888801440eb60012408003fd003a68804408014e3020530807608003594f209c80240e0d0c0008080065306042480602effc4002a080009d075878800a080015b1806b4808c080935500238c827401e18c027008011a102c88c801a664c90002a04bdfc001e080006102e180800463b1a8000e081be3500034c80428777a8000608011471dafc4801608005d101e420806e08024f700072480f60800d81156278809c080e329004de0828e080510d00338c802a7320d00012046214004c61b12c0024080038b0ba1bc805408031a900135c800e0803991004328800a04973400540448140066,
  0x2a73f800080801e17000dd8800601b9dc00ea11fea8005208062a500092480980d08340048b9bd6c001e081909f000268801229693c000a02a00000380c27100022b0f5bc00320801a891327b8804c0800db7008a908038080475d02c9e0807c08012af095f2881647650a00286666bc401040805e85000ba480340e2c74002a14f250001e01dbd401facc93e000362fa61402b008079a30004a4809e080089f00e4e8801640863c0026080146f001ea0802a08013910103fc80484ab964003c0466b40022080074f5b3500802a0a779c000c0807bc700048c8066081006f00463880560801c2700754480f0084e84b00006480ae0414e00088083130028e08022250063b48026080009701a5a880060803f7d0004948024075d7c00400805c390073bc80180803ebd00bcf4800819111c00cc7bcb5c022c1bf954000c,
  0x8010932787f0802aa6596c0038a0364c003a0816f930005b88072080074f0a0c2c803c08019492314ec80960812a73000150817a57f24c006e82dd40003a08020690b804480507d84ec02020800359009a688134080010d035840810619b0b400203aa474001208021fb006ad0808808013070057c0833016fb60010478c0e8004c08009052d0b40806664bc540012bdf3300008080044f054bc080041e79c8002608078830017fc80520803b7b008e98804e5c21dc00440819aef00073c8016080006b02e338805cd94140006c08045f701b238800c0800859003cb08016cda9ac00320800b11017bc0803020c96000ee08000710273e481ee080109100c488804c35c91003ba080155f030b64802c083408b00034c80220507000006322c14008605f468002e02ca0c0098080390100071c808e114b4000ba0fdd1c00e6080009504a800819c,
  0x84629b000258803c088bba30000f08278085bb5f000080801e08002510cb5cc81140932d4000408296bd000ad4802a080aec5000540801a08010f30033a480046ef97c007208055970091e080cc1dab880038587a58002411299000221c089c001e08002ef08ea70800c08001a310a9288104080031d062b10802a07837c00886c3d14002a08065e300d818800e0813e7d000bd48088080015b02ee3c803c080035908004a300614500860800dc704fc288168080dea1000c2880d804f2b803f6649f3400ae0800e3502fc8080160452040080080037199e5cc80160800c6d0016f8802a080006d080018d0cd585003015534c001408032290011448004080004304fe3c8032080204d00df60804c0800ae53a888880260221d401080261ac004ebd3cb00016080035b08003fb0193bd00301000059310254804e050ce80024086ca0004e080368b03219c802008001bb00e954813208000ad01702080dc24ef28000c,
  0x809ea100216c802a0c36f000aa0800199080022d00bf850076080075101cb9080b60a74dc0180081d65d0001ac807208004c101d260800a5411dc00120223f80068080137b0057388024080116902e9f08076080353b001ca480f2080006b080009d0c490101ce080bf40012030ac000c675d61c007008004930061bc800c083c4210000548002072478000408000b503fe1080600807e9b0019b081322b7244014c08006f73b1f2c80d070eedc02a8880cfc0072080d7090001608006080ce150001548054032b940004080067f1cf7c4801e0804ffd00c948803808121250040a8800a0500ac00aa08043b5002b10803a0801aa702e0d4805ab0662800320eaafc003a0eb4100098080114701daa081560406c400be0808b13000228801e9c39cc0030075654005c028dec004008015c10075cc8090080136900987c801482e794002e0801b2f00498080e602db8402e6,
  0x768e9000a80802a6b023660802808730ed000030802a08006fb2f03348068684e74009a01fb18002a05aedc009026ea34000608052810002e88060080011b218ec880a211dfcc004e080067f60493880200800fb300167880484ea62800363aa65c00640b880c000c07c8e40084135ec4014c080a553000994810203c098030408002a500a8f0827c080005308002233ca7590008bb0fb80004d8138000060800a81004134800c115fbc003e08004c71e8ba080b208016e5005d0c80d20801e6d001ba8812e080045510b1e4802a081124f00054880047e4c20003c7aede800aa04bee4005ad0e5e001ce080055107939c804008043ed00090c80420800925001e0080120844c290001bc80140807f3d000fac802208016b5002970802617ea440034080d8cd00150c8014095654020e08023f9001f088336080025f17235c804e08005ad135810802c0800a575776d8800a,
  0x88674005a05fee0005c31c328009a0800a1309d08c80181691640012027f60004a094599f00001c805e08036af037c50800208004191d9f5c80360c952001b4080a373004d588200085e237000148800a08003d11ae764806c1b4554005a0382980030c470b8003e09199e7000014804e080028d0501208018670a90011808a9f030000c0810412a478000c08005fb083c60805808027e3019cb08008080014b00eba0805e0e61fc001a0815a43000190806c075518002a80d34c007003e33400c60809e2d0028c8804802ac48001408006c535986080e80800c616a06508006080011901f0a48026080045500a648818c01b22000d808000592d9790829e080024b080026900da350036030798001a0839cb30001cc801626f7d8001a02d8ec029408057050011b4807e0805747003050801e11023400429766700054080068300e618800a1478ac0032,
  0x8016130037f0826a0203fc0432080028d6931a8801208002cf148e448076080683f001728801e0800bb90073ec8006080009d080024b037e01005408fe88b0000188014080042500385080700800053080025f045ab10078080149f0b112080e008049d30004a0805a087bddf0000ec807801ae6c00d809a31c001c0817a3500018c80c023c88c000e0a6b90d0000088058080029504dc2880200801b6b007b28801e0800bdd3dd5ac80c608008cb0095c080785a911001f2080774100053c80040867ca3000174801208001e701b3c0800c0849eaf00004880300ba138000608003cb04a3048066222bd000a40805b0f000298811e08000c55fdf84806c337d4c0446055928007608b6c410000b480320802f750200f8803a0802029013c44801a080328d0005b08064137e380054080a141001920800e0809f7d0003048010448d340006091099b000018807e080194500bb44802c0813fff00064c80120800757230ea08024a1dea803ba0800e272339148028,
  0x4a8e000e033a0a0000608012af054dcc8090706f6c0078019724009601cda8011e08cf3a300008481c2259008002cacde40003c0880e800961f12e4006c083edc0174080276d0015ac80ee080013d0d7a00808620950c00e20802f4d000a5080660800c410bd414802008034c9001c4c802e08026f5054b288014080006b08001e7198f2101a8039450001e0cfeac007e6ed22800140800d1f19f190801805dbc0000a05f40c005608036e3002800812a08b8b5300006c80ec0802209000e8c803c02170400220800f0b008c88807e12fe04035a168e58001a080b8a50001c48046989fe8001e0800e1703db54802c08003d701f12c800c09c810700001c8036080028308007eb0099d1000611d8a400540c70fa5000004806a0db0a80086080184900179c80f402028c01d408000ad02f97c801830f56400140235f4001c08000c53465cc8026,
  0x5f9e8000e0992740042027278002a080a3ff0008fc803c15287c0040086bf5100014480140695bc00640806f8500132c803008001c9008484814c08172f10005cc812c0800b57001a9c82700a1a640046080002f08001c12fed41002c2e66b800160805617002a3c804208046cf0349688018081bfb500064880800806c31008c68803a08001370cfe7c80e60800e090010b8836403f900002408002230deb28810e321da4002405c10c006e043508007008010b1002e38802604b8d40048081f62500016c801e06058000460804c210389348048080a4e100977480623cfe2000b2082982d000b7c821608001e7186f90803c9447a80042080a39f00146480267e6838001e080092307b0dc80ae05093000420802113002f0c801e026050002a0809397000e9c800a08079f3000348802c03c9700004080094f0088c880c063b7a8000c08004bd005d3080aa16b9ac002e,
  0x25ee4c000c0804faf00d05c80120809665000c90800e204034002408838af00004c80462e06e0003c035bf80042082dc4d0002c480060838bf7000078801808004070119888012080349d001df48006064cc8000e0801d5300325480060871f710000b08052080004303fad4803c0800ffb05c3648080201ff4006a080f7310031e0810a08b9fc00b407d1a4027a0801aa7032a308024080a40f000bb880080257a80072080ef63001174803c080044300845c801c08001390a28dc8020080432700aeac80ac7a421c010262b54804ee07f37c0040095424d00000c800c35db94003e0800f5b4965b880120210d4002808207df00030c8030080082100216c8002088fd070000a0804608000c108000e901cee5004408011f5000cd480640f6894004a0a0b4db000010801208014710a89bc805a08003591a37b8803c2710a0001608005cb002f0480501b064c000a080079f86c4c082dc08008bf02ee188018,
  0x803b1100d41c84801e414c00240800bb700e964802003d25c0054293be40006080008928020880580ebd580020087268f00011880040351900008080434f00e440807e082a31d0000f4801e08b5b8005401e92000480800a7f1bcd70809a08071e100105c80360800259080031d009c3100aa08025d90024648016081b10f0009f08018080d951005b80803808000e504e29080e40800d8b103ec8804e83fcd400ae08003f101d0f080ba08083a701093c803074537c002208006d900e3e8803c346bc000389c4630000a080154103da4c80020800581460e38800c5cfc20002408000f10402c882640978b00516080321d0004fc802e35410800aec85ddc00660670e0002408000b502c538800e54eb64002e080018d03f2a0805a08002d7013c2c804e080018501a550801e080101f0025a4800e080017500a868800a080008303c714800c08010a3020604814608000f108004d50238c1000c082bb9b000058802e,
  0x8004a90ab6fc80124cb4f80080957158001c080008b08000bf02019100a414bb6800be21c3e4006c0801639000ce4806e08002c508009eb005439002808002592e71d88072080032907c4c4800e07b718000a9b0db400021d0830000c0a3058000a0afe0c006c4361c4000e08dcea90000108004080016f00dc38805a08004691dafcc81380800c5b006b1c800208002cf01ab6080160aaff4001aac60c0009008165790009a08088088c1410000f080620809127000b2481aa036a28025806dd3802f810b04800242634f0000e0872cc1000034800608023c5004358800a080014b080015d00c9cd00f00801f7b00198c809e080364d00071880c0277dd8001c08000f1160c8080183d035000020965ba100001c800612ee4000222d366c0074228544004e080c8cf00083880400411d8013e1c51ec004808068ff003dbc806e08032750039508124311aa80222,
  0x803d370204fc807e49fc20003e0e2e8c0004080348b07e24c80180800773002f4c805a0807b3500d1b8802408a878b0000308050392b100018080076164b2e0800a297b040006042fc000183977d0005689884c003c08024b50062cc8018080063d00329c804002849400120800029080035b06c139017c0c5c6001cc0800833005208831a03542c004e0676480010080959b00e5f8804249e2ac001803153c000608549c10000d880144b12d0005a0813339003664801c08059ff018fb48038021004001808170710005e48012097b800054080729b005d38806c080029348bb00808a01a3240046cb4c60003c0812e8700241880500802f0b02136880cc0800d2b15d2108018080019102db80800a0800b1507088480380804fcf0003f4804c025cec000c080057700858c8006084248d0000c0801808004c7329af0801e04f224000c0acb97b00000c804a42138806be,
  0x8000ad08002e7068b39012e85d60c0012226f1800960854b4002e0828649000060802408462590002b88036128304002c0e062c00d008001df08002ab04e69d0084087d4b3000114801e089023f000030804408011d70777b880ac080652101965081e80beb40036408000f1027ac8805c17f8400190080b21f0014a0806803c11000460803517020d84801e33f438001e1875fc002c17a3440016075dc800a2100001f08000433ae565000843bcdc007c03a3bc001e08001df008dc0801e0815d2b000cb48078080010d017ae48086b591d8000a08000e557f054808c083ed5b0004b480480838641000064800c083833b0005cc801c07f404000e7c9f6000060800b51001d2480400800139534894800e15bf68000408001af09bfd0806c0800b990093a88110080031d041bd884ce080078d021a7c8240080050915ae1c80040800119056b14801208009a30ba9f0801208001df009714812e4ca59000ca,
  0x80001d08000b311ce2100201f89e000060800fbb00287c800c080016708003a101c28d0144080010f39dafc809c0800cbb037d0c80fa05368800c2080431f0003a484920802b4f002de08046080de0b003ccc80502a85fc004ccac254009818c7cc003008025cf00260c80b2080591b010cc8800c72cbd0002a08004fd028fa4805008212e700013480e4080052f0ac0e481ce1305080034080d9a5000bd08018080048b2d67e080c80800e750027d080042c9e98008408000c5017100802c04f34801360807c67018d5c80ea0801f9700efb88272543d6c000408026c30dafdc803e61d3000010080006502a8a080500eefc000280802b4b023eb0815e0798740292080065b2f7e10811a10000134060148030080109322bc24803805901400120801aa7000f0881660892740002031438000a0803db500471c805c0800b9302fb7c803a08483c50003a880304f2e28000c080b3f90004208008080b26d0023508034,
  0x8b307500001c80120800241080026500c591000c04eab8003c0808c2700b200802e08001eb19ca9480262de7280024080004f16a1d0800a0cf7bc004e08026690430e08048080124711df3080300b1270003808006fb1e6b00800c0800b89003cc880120e7d04002e04b678002408000e30a46a08090080006108001c104c50104fe088662900009c802a08000d3329eb0818c180000b4e5e088054b322300086080833300d5dc804008020a1098bbc800231f96000060822c5b0001048040080115f01b5648014502dd400fa08000e97f9d58801e08001e701940480620e6e58003008242e70005c8808e0800cb90041f4801a08075bb00b1b8801e0b170c0018158abc0048080425b002174808a0803b53019ee8800608060d9010fb48066022a6000180801c810284308060080017b26c4b08018082250d000400804291fd84002a092ff800120814719003764803a3b4a5000240808b910004f88008046b98010c,
  0x5e0c000040800283080055101528900200cf358005872e5c800200802173001318804eaf36ac001608415250000c0807e0800af300245480080801d39030f74804608002337d3148801eb1f7140086101de002100820d47000140803c0907a7900002880040b8140001813e1500048080083f00e880801e08034af027aec80480813a1700018c80022eb4f0016608002f501152c803217698000b2080be8d00030c807a01b308054c080094d0c26b0809c0852e8006a093838900003c8084080056579ff14803008001af2235e4801e0800977004920806e080010f0134d4806412b5ec000808da71d00001c80820940a5b0000188042080017b048894800e1b18c8000c80c05000400804541000ab0804e0804bdd03b49c8062728b700004080677901e1c880240813dc5000b408012081f0a30003cc8048080541900210c8014080d1690010cc804837a39c00be08007e1027618827c0487e00056,
  0x36e38002a0828a570009a4801c080358f007584801e0800047080008b07380100300800e4b0b9460800c056448001e0801aff0760ec800608017410e6940801408027c50553b880420dc69400d81679fc012602ade8021c0f60a00006081fd8f000154802208021b500a290804408001670741c8851c08008f900d7f0802a08012af01e5fc800c099bbc003a09bdf0001208002770ed4a480b40800eb90094d4804e851778000208564d100008c80220801ecb009000801a029374000cae66d4002804c8e400b608016e100d5b8808208000bf029e44800608006d9da0a488018080283d02db588018081313b000198800c08007cf0d0c50803c127de800186deb58001208029d50111cc80024cd12000940801115006d98806205731400ca09c2a0007e25a52c00ec7b652c05760800593004160801664824c00240713f400b414fb2c002008f7cbd00004c8042,
  0x80e129001520804601cbe4005604ac68009608388a50006048028080033b08006d3004bb500360800a9f01c500803c0e7738002c9e4f70002e0e63f4004e0804fcf007ea88012095844000c080dd1500018c80560a775000161931c400cc0802a83000aec83a201a238040e0361ec00966a3e00000608001bb07446c801e0800071068bf8801408008db01d17080180800269080032b024ca1004e0f922c000a0818775001d1080144377b800120832bd90007ac800ac008d0007e08010790a34ac80360e18b8003e05116c01da082c9b9000718805e082fc990006e4800c3db06c003e0800fa30754e8801c0802f450080708032089640d0000dc807208c95cb00003880a808003b300b78880b2080076d004e0c812201eeb0004e020344000a0800223009b408600082ff930000c0803609e853100000c802a0813fb7002580802a082235b00014480140803e3304a2e480120d9ee0000c,
  0x3a6b6c003e08004eb09344080a008002330800269063d8100140800acf0131c8810c080014b25df40804808ff70018608049ab00030c849a100006b6937908046080468d005994800608011d700ea788026618044006a36925800020802fa501390c803a080325d000540800e0b7f64001e08021af0c7078806608040eb0082fc80ee081a54300024081dc08007bb0e708880040800af101188080620813ea1000c44800402e5e4004208007f70e7270802c9fdcb800600823ecf0001b8803a0801777002ed480682d78f406c009b56d10000148090080146b013f7c80100421440044a81e4c000c08000fb08004b1020b35001602815800660800f7f001adc8008041914003a0800ef9036b2880300807e6b0020b8800201ba6c00a0080b1a90030fc80622040d000cc9ac82801020802e9700a58c800a08055ed006ae0800c02437800140cb8a000a008021f50059a0800602a294000608001990159488014,
  0x4821b000840800e2f080b2882b2bc56e40012080023b080035900ba81000a0800ae5002034807a02de0801660803e1d0212f4801a08034d3000f58803408000bfcd41f08018084eec90000608006080010704c37480440803b230046c48048080013900c09480825d4b48001208005cb06bcdc803e0800cb509db9880580804bb30251b880f2080700f002224803c3a802c0004ad42ac001e02284800781bbaa801bc08003df032d6083080804f6d022f7080fa0343bc0012080262900067880260802c9f00422c800a08025930f6798808c590240003008000df08000e53e5a610018090124900001080581e438002d27dbf6c007e08004ff025ea08024039898001e08129310035bc802429abe400a8080a3af0006ac802a08011470360108046081515500120c80200804a5d00524c80100809b63000174800c08040db00bd248002276e1800460800d0f28e9e480840800a970f4d34801a0800a31031e20808208007510098948030,
  0x81f29b000308803c080092f56b970800a0800a750323c4802c08024850007c4801e08024b505e958805829a6a8005408026b30054f080a80800ffb000e40804e4a381400d208001011aa90080123477fc001808032b7070dac800c080018500c69c801a0c6160000a08001b11e648c804e080004908003d112375100206af6d000340533880020080010f03e2b880c40801a2f0594c0801808000b503d710803c057768002408018a7088d10804408057130012b88040496608000608157a90000e4807208003f1167ec8811a08a163900005480aa176a7000a8080a5c50023808100d02a80005cc03b180058088ae801dc5441e000762e254c00960832333000138801a0803d9d00725c803408000df033fcc801e080007111463080f2082f3a700005c80c408261b900057c8084080177b00ab54806608002e70800337007c510192258c9c00720801471009648800e0270dc000c08013d90014cc808aa887e00168,
  0x800c6101099c811801bdd4000c08000e508002810487ed0012080ed79006438800c04f4700020080eabb002270808208296b900069c801e06a4100020461290000409e1219000018800c080e2d30004b08044ad2378008208003f1c46ca480067110a8000602c40c01260805c3900edc08006087e4c0014080472f005884801c95418c002a0800617124f8080a8080015d63735080540bbbd80012080a4f3006c0c80080a94740034303a2c0048110c0400380e5714001e07be5000840800cb3011cd8808406226000a8080233500a190844a0894979000034801e080004904dd80800402ec380012121434000c0450b4005a0805fa100523880060803c4f0268bc8006082b59100009080f0a53330000e0803c1f000c3480520800185010ef0804401a438044405e9c0000a03ba9c0012080013d08002e300c439000208042d301302480e8752eec0056,
  0x418d00024ba0dd8001213b89c00360803c430085a8800c08002d78040e08010080040723460080667b6a4401101765cc003a08005950082e0803c06625800620800313006464803608007b5011de8807206d2dc00d64520e800ba579684003e080007f045f38815c0820c000b4378f8800e808036b9009768804e0800c6d686ea4804808000bf080082301523500200805b2b00c70c804c0e84dc000208010f3005780806469dcc8027e0841d490002b482e03f19740050080dc9900016c800a0806c9b00055881e01868280038194588005808055b1020f88800e0800fd902d25c8006036bc000223bfbbc00440802f29004c0480180411d4000608a044b000028801c01f20000380800af14b4390800495e2a8008401ba80006eab38e400160806bff0002b881ca0326a404aa03445000780807ded0016a082c40801459000ae88042,
  0x256a74004c0679440030080b8f90001bc811a5e155000f20199fc0106080010d010b00836c0800335a0543883fe0282040030a4bb040012080716900117880460832f510000cc80200a47f400340800185090f0c801e0800989001d28801e037c14001a080763f004048802a03b77c002a02fc2000280801f3900ad108002075874005eb076f0002a26b07401ce0bb8600030080010708003fb035341001408001eb7fe478808a08005c900370c801e0800cbb7c0688801e05941c0046390d800048080c7630004b0812203f3f40084022e64007e08000f1014d6880180841b7f0000388084240350003c0b5208000633e7bc001c145b24000c0806377001f2c813801ad5402044f0adc021208007db2c8400804c0800a8500709880ba0800e1d004d9481020535b000f608040f701b3248356080074b2f57488016085800900003c800e,
  0x25c20001808010f1012270801808b15110000c08014200948019208133630022e48102080214f00259082620811b3700101481ec379ecc00620909b8500001080420800df308a57480161b2e20000c0800d6900fa38801a091d68500002c802801992c001a04e550004008245c30012308014122798006008012b91e8738807e080004f054fc480220805827000a9880321ab8f400180fe1d400dc14480400a20803dc900043880c60a98cc000608036f707f2c0802c760058000a080a76500062482fc0804c2d039dc4801206ecf805a40800053165db08012080026939d3bc802a08040f9048c78800801c5080012227c5c002a08156f10013d080486e0860001c6a78980020cc5e18007803aaf8003a080edbb002de480260800577115198800433a830005a02d36c0006084b700008374fe0016219987c00b208027e30017e8800e,
  0x5fb58c0022080128f00147080320809737000fd480cc02e65400ee0d513800140806a690075d08004081296100109880ae08011e70057cc81a4c1a8ec02180847d6700005c805408026c30311448022295998001e0800061031674819a01adf800108bc278000e080cac30002ec80a0316854002a78c408012808210f10007a882cedb23ac00140801d3f0010c48066061f580058901e480054023a30001a112c2400042e5a14005c080009d01cb4480a6075d50000e045f2c001c080026508002cf01536d01b811418401ae39d8f001ca08099bf00044c80ca08051a3013f0880660818ebf0008f480124ca898001208095890001a4802609f2c8900000880be080019902d1448054080044f0af6ec80620800133a745e080163b337c02d8023e9c0078023f3c000a0800115c858c08026add59c002408064c900ab74803c087316f00005c800a,
  0x148f6000cc1c2fe8002a08000430507048004080049302e44c805c08067370009c4804608003ad0091c885ee0455f40002080531d0089f880220805a1f000c84803c3261540050853f640030082523b00050c8030081116d0018ec80660800577c58e20800a61266c000208026c90d87d8800622d8dc0048082688700011c80060d24a0004608f9f40006458ce8000e08046e500c59c806a08002f908003b301cfc900c60800665091fec803803cf4c0042a08ec80064080004943f950801e08809410000fc800e08059ed00a1388018080518f000ef8803408009f72de8e0806e08000fb0e336c82fe08001f3064b1882a2168f3402bc08000830421a480562521a0005a20cbdc005a023de8000a080263f00c774804a080176312f5f08004100001d080004315e059001a08001250922048042080015100a870800431fc080024b17380002008000a7080010f060bc1001008003f143e2a0802470baf80032,
  0x16cc04005a080fbf3000cf8800c0870c9900007088680801c8d1314c080800801093004540807608069c10024cc802c135d24000411b44c0024057804000808625af000034810c020b5c00360801979001578800e21b64400060800ce50011b0801c089cf35000018802679e884001808013f3001d14801c0ccec4001405ad3c003a0800059031128802c4af3b0005a08001d30179ec8022046b7800602c0bf801140800acf01365080140800ed100ac588084228b80000a32e9a400260801ee302b52080180800095070e10815c168778021408004a300b3708144080010d0b36b881b008017e104a44882520800b6f0030cc80240558fc001408002a1768ff4801208026690128b0803c7dec5800ae080243d0010b4802a087188006c35c6f0003c03a018008208037a90189548060100019129580c802a0800d55020ee08054080fe1d00274880260afa2c0006,
  0x3b6000034080004f080013d2626f900c610000532dc59480fc08001cf00bc4c8020213a4c00e403242c009c080d6a5000e6c802e20cfb8008a08008c31654ec809208004a30edf4080ae080f731001b64801001a64c0002335540001e0809f77002c9c803406a74c005a0800481005aa880060801837000f0c8020080059f014c6c8028185c0400120853beb0000d88002037c1c009a080008b080027702e53101403895d001e60a08ac00dc0800bb90a33a4819a4d2e9800fa022a4c006211d98003ac109a88006e04be0c004c0f624c00260815d63000ea88010080006b615ac8800c08000ad09ebb08018080035901c800807837ec3000060847f0300003c808408010c1001c74800c080064701b4bc801a0801003010130804808006fb0676a080061ae6b4002a08023950673408034213498007e2c217c01405668fc004608005150556508020080b7ef005a50805a,
  0x8d52a000e408009ef183968804611cd6c002a22b8b800302e984800140801d7505a370806c01f228004ca89b40001a7d3c3c000a0c0dc8002a0cca2c003c4710b4002408167050000cc80b008006df0237ac801e31865800240802363071c0080a02a2c4000086055700034107958003071ac4800180726a8000c0472e000062afc9c000c810dec003016e50400841957d400c601c81800c008c2bc100001883d40d69a0000a06e88c0084080088307d78480785330c400120806901011610803845eb40000a0805a4d008a3c84d009ebb4f0000148004477ce400140803307020c0c801e082660004ca14ac800080837337000068800c01f360002a84802c001e08016f90654708034080138100439880140578c0003605fabc0016080e2030004388014,
  0x9346400284f4ae4003008016f9000a14802a15c120007e080071f01256480aa0800115017dd080e8080013d080ac081340c4a9800b80804ac3037548801a01b26c007803f31c01d208000b505aae082cc08000d3014bb880780399b8005805b4e80024066d20029c0b5318000c58ed30002e080009708001331704e5000e080ca93000638802e093483d00003c800c0a73f40002080077300e4e0801c0811fed0014b8808a0802e330151bc802602e1680060021d5800d808276b30002f8800a080300108c60480027d674000480802051001e108006080032b15a0f4808e080ca39000378807802b338000c080020b030a8080420c876c001e0e6640006e304274000446e684001e080153d0d01a08014d21918001e08002f5004edc8006080844f000730805479e14800f4080094d0bfee080c80da3f0052808001a387b0c0821c08004271495788054,
  0x8014a1006a18800c080121d028840801e08005297d1f748006348d78002a080065501ba94803023252c0172031c20056408002930656888002080046329ec6c802a5321c0000c080199300974880121c1dac003c860d8c0042080db23000418803408004cd0fee208014080134511fc388054096f81f000010804606c27c00420816853001a40802a08000c70e9eec809208034e10029a880ac08001250a3c5080e60800cc70011bc80cc052e8c00ea080ee19001c288070080094961492880320d4b34000a08000a3026520803c0800883205d28802a080076d1e6abc802a080030119a7c0800e1dc24c03a808027b90a00fc82d003c7b4001015d77c000c08007db0074c4809c083460d00060c806061d874004401a65400100807c1b0056c4802c08002dd005344800a27a770002a0803071000ffc8018039c3c00865a33a0015c0824d80052cc453c001a08000d3c499908036,
  0x80286700ec24801e0800e6b45fc5080280812b11000540801a0a7ffc0028082fd430000cc815e19fe80007008002513526e0806c0801253022ed880d816c9f8001a06cbec019c2e986c01f22915580072080022d08004cf00c00d00e4020b4400028e167800100d84c800080804ecd0006c8807e080bd4f004034801804a20c003c58330c003607bcf8017408024fb00941081c00801505014790802608c48c5000014803c087d2eb00017c81fe43cd30001c08006554eb9888006080078b00213c804208000c56103c880020821f65000a24808e17c32801040812dc100094081d208006fd07092c800811f0ec001e1abe100052081e71f0000b4802608085f9005c60805208001c905c094830c0a3584015608000fb010398806e080664101279480060802ec100d1f080220953d3700000c80380809a4b0059d48088083386b0008948144081a4fd0000fc80066140e8005a6a7ea40056,
  0x87b42700013480280800c6d02e254806208007db00350880840a022ad00001081300800175015930803e0419ec00160800d1f039b58808033425804680cc2a8018a0800c9d006654826a094e30008c2fea68007608017b90101ac800e456850007008002f90056d0800608009ef00765c8008082b0c10000a4802e0801ca30047e880140cfa9000600808cf3000230805208006b9002a2480120213180078080763d001c9880da08032cb0095e48022080d2e300714080bc08635ef00002880b401b9e000c0082a20007e53deec001614dd6801d082fa08021c08119530000e081e60801241039454804e1fd9f800280801271042be8802a01a4b40096035778001e08002e714319c80ae09ab9000180801c4b0a0da0800c0807b170009d8801201c734005a065d900024126c4802660802e6f0279c4802e08048b900180080ba08000c70192e48012080217d000dc8800e,
  0x7ce2fc0130091a667000024802a0a81b0019a080292302de9c804e248aa000c04672600054734cf8035a08000d306725c81d208683090000608092117d64003a04fde8005a0869c400300800577246c9c802638d6f800460834b370000cc8006139950008008a01000300803d9d02bbb080160802ce300059480200803d9100a72480400b77d4000208062e900118081300917a00006c72c0c000c081bb810014ac8050028c8400101ef63c008c082605300079c816008000df08002bd01082505ae077e88022e087027100019c801c138684000202ca50001e0316ac001008862c00240804bbb000fcc8090080dc9d000a2c800207e928003c0800049039850803408007c933e6888026c80744002801e21c00480806731000684806e081eb2f001940802e080032b01aa3c80360e08680132c7d58c002c0806791004d3c8048,
  0x8034c9003ea0803c088758013408001075dc14083041b8088004e0801297181104803c08007eb42e67c806602b2a802ae24f99401aa193b280196a87104000826768c0036361100000c0800a1f39af2880040712200048080008b01e0f0801208149c500053480180801f85000aec802a025cc800260800805352a9c801008002e701f884805009535c300001c80100808477000f0c801a08038d700192881624300c4039608646f300006880ca08005e705de34803608015d7011dd8801a08002cf047e8480100247d4000c378bf40030080085d303e6481d608000fb00e7e08124081fcff0017b880e6083105d00061c81980800b9900490c805e08002091402208024058818003e83c93c003a2d79680018088368001a080010f07b9bc80484836ac001c08000430800071063f9d00c2080464301b0c8804c080a9310005a0803608004c720562c801e0808bff000df880a8083f3af0002888002,
  0x8037ab004c8c803009c99c0002080037700437080b403d7f803ba4655cc02640805c4b014f8c8046080229103c96080cc1d81580078c8aee80026933074010e080b735000b508016a5df1400240802dd30010a480a208001b1326e68803809156670000388004080132d03cc0080305b04a00002080824f003884802e2883c000201b530000900881a63000020805a2507d4006411c85c001e3c5ec8001a28918c000a0819649000d20804808017e9001fb080fcbd784801e008010690de8e8804a039cd4043e050a38004201d16400820802501000f00804808000d303b1308030187d10008a0800a3d0025ec80020482d800c6080467f04b224813001fa34001408058b5008ce4803a08e8f0004426742800a208142870020bc802a08003130054d080300804e5f00a910803605abbc0004083aed300018c8078080044500a8248036,
  0x180001d21bcfc807608024410006d8801e0e88cc004803885c004e04ae5000620800097026ee482aa0828ae30004f8803e0802d070ac05480363e293000066d9f940054ca21ac0046291090002a080013d08001b7081a750032d797b800583c2088000c08596bd0000f0800c0800679011ec88012080036d4f4034800c080550d00258c805c03a3b400960866a8005408080470001d0816c0800fbb252d68810a0be7f9d0000048028081f7690000e484380846c37000084820003091c00760800821006ca8801808095b70002288008080d0ab003e08804802e6e8002a27503c0010592d4c00360d5438000608073c9019d3480320800737971be8803c09d30000645f8638006e38aa0400121f1df8001621fc3c002c01ce4c001213045000d008005f37e4230801e08094c3000dd48068080f743005444806a3e8050008c0332480022,
  0x80b0cb00af18810013153800240800abdb47440802c5aa4f800d6080012508002330781ed009c080006d0ee38cc05a08008690024f0809c08c1efb00007880540800373010d70803801a680003634667c00460806cb30175c8824c080146b000b7082960801c8d002fcc802e0801421104c5880080c7b98003c081ca6900026080280479d0000c0807e7300025880020d2914001c081ab4f001be4807211f688001a08003730133e485a00800dfd17d55480528b5cc0001e080afd50091ec80121e97e0001e080010f0800241013e85006810350400780278cc004c02b14c003e06f5b0008e0823c510002648050410114003a246de0000c081b4070000a8804208003c7021b4c80320808563010d608036080061f042ddc808802853c001e0800049080006b1df44900480e23f80050028b58000c0b8d20000604f09c001c080decd00057c803808006d91fa984848c08010a3001cf480d8,
  0x202ff4006c20abd4004e4d2760001809ef643000010801c068178003e2b2b9c002e18f8a000c0080013300c120800e08ad27500003480180a7ee4006a0b8080001406b01800304fd58800940803941000a5080680c2f0000303001a0011e80a06c04dc081409900016c800c0800709198a4c80280827ae1000b948012080006b035fa08050080246700b380810c02cbc8001408019330d1ec080286063f00282028aac00480800c9d053544800e07fcc000640800aab007758805c08000bf0490c08028080049d02a990802ab9cfac005608044ab0003d0801e080009d08000a31750b5004c081ee090005f480360805777001c50805c08040b100048881020801c990009448112082916500033081d6082e20500005c80fc0808fef002ec4807e0800ae700145080a0080157d260f70805a08008f5050c94803e08000493d06c080700855b4d000120800e1091d40016080b3810001688008,
  0x7b4e440144080095971a314805a051bd8000c080302302c8d08016076284006c0801df5019104800c08000490eb8cc80020800e570036508040080013d044a90800c0800cb3028fc8801e0800175080020b025a1d00140807edf0037b4800c4bf83c00460e739001d40801db70090d8804ab0a454047e5ccf280018080b5af00b14880841fc3e0006c080031d1d06b881c4080029300d0c0810c08000c71f8eb88066962d3c0026080b179009cb0800a0d548c00180765e4000808006530038cc8054080a5e30097348012910c90003c08b42fb0000388006080013d08001c10a10ed002e08024cb002f10807410cfe8014404b1a0003a01bd2c00bc080c8a10009ec80220c95d0022208001c90e4bc483186d69d401ec12ab540032690ec000240800359080052900494900120e97ac00180943940058080038b0358a4801408000832ce8048066080098500b600803a0801d7b00e574805c,
  0x90e60001009a3800012ac6d4c01b8a38b3c00a272d73800403114a8009e02ead4004601c32000202fcae0005e0818247001a4c800e2ce708001628f5fc001e5210a0002404b34800200804807008438801c08059d1008160801e06471c00140800a49085174805e08000a3366300805a08441610004a4801a0802b270102e88432b9989c0010023e74007a08006cd2d9b60803c01bfe800700800bcf0087a8809c081a23f0019508014081e3530000c882440484e000a80804735002d30816e483e9400420ca3500002059e04002e0800cb501cad0803608006651571ac800801fd7400300c1a240036080363506d828801211af4400120802c170a3cc0800a08023dd0a7244803608009231c80c0801a08009eb2588a4808208864a1000108815e080038f0c24f4800443e9240404090074000c08010c12a962c80c0,
  0x18b85c002c080018515274c805a080109d00d378805a08012710016b48046ccbe980042be010400300801f75001134800c08003fd007ddc8078050f640002058708001c751e30003c0ef17800206f00980060081c80b00008881b4081ddbb00063080ce4ba76c0186080022d00a528840e7c5fbc01da0800f3111c8d8800a083753d0000e4803c08001bb02aa2c80200802b7b00173c800608000e9066ee080a8080015d080052901715100b80801931016c2080020801e4d00613c804c01aacc001208017cb000a20801811f01000120800d55002184801801b4d40060080005304f7f4802c14c7f400fa45e19000240800727421b48803e082a8b300052c80100845bc9000084809208001d30090c8801e0817e250016dc841e026fd0003808017f5190c6081c008014b70115e0812809533c700001080340800053080006d20a379004e0809cfd001cec800e0800593015a7080060840a2d0001c4803437b48c000e,
  0x80cd1f0001748044087afe10000d48088080174100bdb4803208008593a20e8801e08069c100a1ec8040080030531d6c480060801dc500d29080200a8bb0000c020d88000ca9f52000240803ba70006688034080017bd7d870806c0800655089d78802a08068d10079d4802a065eb0003c2c5b4802ae0848089000154853e01b3600048326df000bc8623480082080051b00fc0c803802a794001e0b36d0d000008810608079b100e75480120800277011fb8805a081e1f10002ac801e080041900b8088014c05d2000060804ded003ab4801e0800757388f18801cba396000020894a8700001c800a081534d000288800604ddb4001e0809d31001680803ea02e3c004208000ad5001808084097c755000028830408016db00873084b0080024182611080da347d94009a080046900edd88018349c3800380806d7f01986880601319380012021104003414f51400200c15a3b000004801c,
  0x821d150013b8802a038cb40058080413f02c1e4801ab4e26000460a4463300000c80028ddb50003008010c1002810802244457c000c02d6e4072001df34003cb37e040066378cf0003c089418000e0197740010080028303f4bc805a181a2800324d8dfc006c01b22c001808006c507234c801008003fb07a34c802a080006708002333027a9009e331c7c00100800c2f0ae0e48006080130d004ce0805c488e180024080017f102820803c0800c7714c0d8800c080410901135080121a96fc00160d3a40005008029d705bae08096080013d00b7d480b4080421903122c804608000590717008008650b10002e1772ac0542082277d0013108048053a80007608004fd00eb8c803e30b7f8001c019aa000cc1f66c8004e223aac02c40801b9d1d16cc80620800aa9082520801e0be2f4003611bfa800300802b1300c8788022,
  0x1a9f7402263e6088009208031b100089c803408026290034bc817c210a0c00e801e5040044080850d00242c80cc059c44001808003f10271f4803605e4f8007e332f2c01560374b0003608057610013f480282e7f640062084ef8f00007081540800aa90b0ad880300800dff0313f880120802ccf007a64806e0800be1060418804c080c71900051080a80800d3d00d560804208009c705f8bc80562fb0f0013608002230526ec81bc1dda5c0236080040f00a760804e2ced8c003a5c751000200802e0701be50800a55110c001a039308005e04542c00c60800b23096000800e825914001e0802a73001d18837608000a30800137019795001408014bd26929c801e080007102a698800cb3eb40001218acf4009a08264910000a880b40ad280003c080150b06f4f880240e13c0001208062fb0164ac80200801a11000dfc8040080dac9000774822a08003c7006b988018,
  0x8a2c3b000018807a0801ff307b224801c92283c0008081a46500026c80044ddd14000e1e93380018080014b16e3b8801654a8fc0030637f14002a4ee448003008000e308001190103c900480816c450020288050024938001e080a9eb00540480100f5604002008022e1001f948016d4af90001209efb2d00000c8048727a9400240832c0500012c80360811d35000e2880ea083300b00017481e208044ad001e5084c6031e6c007a26fe10002231e09c000e4a5e50000a1d436c006201e028000407ce900042080cd3d007e5480540801bd7027a4480ce495598003c39afd0000403b958006e08642e500013c806c069d24007002910c00725968b00068080e995000580803408016d9005e08803617669400ce0ba0d000c4080004905af78806c0800a9700f1508096051d440072080f11500042080a808001bb025710803e,
  0x8003a1005418807e0800bf504b354801e0810c8d0004e0801e19946400180806e75000aec805008121a50047fc80280f99b40038081b99b00020c801c0800a5701403480024e7cb8006c08000c7080035507b10100600800dff0223c08084d773c800660802f4d0030a480be081edeb000090800208027190197b48040230b44008c41825c00e2080a09d00acb083f202735c024a0801d69006b5880080a482800700800409003a988008a7f0d8004c080002f0d0680801208001370a9be4800c0666cc003608006b908008050030d900020b2cdc0082080177b007e908044080fe9f000268800a080b0510001bc817c080cf610002b480ba880208002e0dad5400200311cc00a20885380046aefa8c000808019cf007ff4801208001e7042e7880160800fb300773480300800a93004e8480de08006c5009ae083080833ba70000b08322080069d0330cc8248080422f03b494807e080018545b000801c080011b6049f88018,
  0x81b569000424806c16f08400400e57c40084100000b0800061a34cdd004207b6d8015e080023907b2148028b3937c002c08007d300370c801e080062f004b0880540a2340009c08005c90349d881fc0800665007d70851008000d3598050800603c0fc006208014cb004ca0805a0800fb5189a6c8030080037142e9ec800a080d7d10009d8803e08001914699f4800c02cb7c00a608023350029b880a20800bb7007af480080801faf021ebc8040131bbc001a21c190003c080489b000e388046080006b080010d16c86d001408010c9001fcc8028080184901584c8018080758b00078c8006085491900016880ae08014bd04614c800e06e3e0002a0803dc90066948046080187f011580803e2223a4001c0371f4000203332800060810a6f0007b4800c11ca4c00b2080a7c90042c0809803d450043208009351c238c843204c678008e02c22c0012090f663000018804a16e0bc002a0808c8100f8e08004,
  0xfe130005a080373f00053480240801ec50035048014046814003a04bf18005a3c38c4003e5b7fa800040800a9301998080740803e6300072880285778180024080071304fb0080020a71f400301262a400160800e17003f3080083b47a0000401b7c800d208012c103495c80a8080be6f00027c8006073c38038408000b53fa1d08038089ccc70000208082315fcc000804b9ac001e09cbe290000108028481140009282b334005a08009c74a7f98801696c51c000e080049d00d6a0803003e1400028080a49b00777083e070e79001020b4a4c007e08083ff0040f0826408002cf0205588018021ab800300c6f28000a0810b89002754801e1a8e18005a08013df03042c800679bb88002408003ad006000800608f3eb300003c80120800ab5003e10801a33b554004c08009f500371480662047f800060746ac0020,
  0x8021590195fc802408006f70106d480125782b0001a081794d00061c800c080037708003b900f6a5001208315f700040080b4062d98001e34ad44004cbb008c000e257af8002a080365300049c8082146e5000187b8820001e08006df002694801a0801fe70c97708012088242700001c80701a20d400ea8c4e280006080017f0437c4872602328002b242651c000803accc002408073c1001214803a0e859000420f5e5c00180800d810b7fb480020485d8000653b2a4001cc4401c000e025018000c12b8a00030080078b1e7f40805a17524c00340805bf3005cf4810203c7200026027c04001208074b90079d080a20802fc307b1c480e43c4744040208068570002608004080a34900e208801e08370d500006c800608017b9012d50809c2ddcc800f80825def00006881085a090802500806b750042d8802608003cb8d524c802e,
  0x8032cf0021d0800a0805e07011e1480b00a9a5c0022080003b03d578805a07776c0002292700001c080056503700880200805aa10002f880280803fcd004218809601aff4001e080050901ec30801e0808a190003fc800e08051710004e880240527b000a82944a000420249a4008223d918018e0800c250046e4823805526c036e42e290010014f610003808000d34995808016080040f00e88c801a080052f008e60800a09ab5400728de958006c099750002c08033730006f8809a08021d70410348072080058f002ca0800205edd4000402f13c000e09cde8004c08006d301c260803e08c3281000064800c2019a4004801f0640042860c6802c8c83bc805b4080026b08002f900e48100340800cbb005fe880320479fc00243eef7c00480e11c40066a225f0006a080116900506480180a0243f00000c8006080000d3435008012,
  0x803b39038c84814e060b7000f808000950d220080340800e35042e8880b408d0fd500003080540802e030317e8801a023d14003c2096740030082d73100025c800601f990018a0801b23001d6482ba080368f001108801808000710dd0f8807c080b2f90057c08078240a50004a415144003a40b9d8008c3c66d0001607449c000c080686300048c80f806784400528c3e68001a07e98c00040807ea7006e94800e03ad8000b4080076d2e1c088006189044005a1832a800940819fd500009081043fe2780198080122b1e2d28848a6c581401a03ab46c005a0800cc71495708034080118d03e418801e4d0d3c002c080743900091c8042080038f0041508016083ccb900008480126617a00014080023b1fc598803408012730099f0800c080008901daa880500c48b80022396f6c00ba080085108cd6080900801cb7001b008020080214100e24080a8,
  0x8042290003f0803e53f87c000ac84d80004808000c7080010f3105f10002048a64001808187390025cc802e119be00096276c54009c1e43bc015c0f2fac005c0803feb01624c804e08094b50013708006080014b08002ab02485d004e086be93000098800a0801357032a24801a083f3a1000200805a4b4804025803fb14005e0812f2b00012082ae0802e0d00085482c8096ec4002002d5ec001c080006d08000ef04dd3d003e08007611a8000800a22c68c004208001c10284b8803609591c0006081113500129080ce080108700ea048006061508016808001a30d34c88070268578000c08004ff05ef80806e63519400240515a400ca18d6c801827cd48c007c08005813763d480080800d1f05521c809a28ae980374082421d0003a0801008082bd00c780802620318c001008000ef279a2c801e08000897dc2f880022d100400280800e17021f0c805a080003505a0f08122,
  0x8ba0700062c815e400e201a1d8009808008bf002af882880801b2300e81880c00450880030080b7d300173882460802d1d007544826a1db88800040803d1f000de0801e081077d003e4c8006b4d8a8004a8476f4006435490c004814d0b40032ce778800e2080026b0256d4801402220400180804a87000544800a7053180006080b3ed003c3c807208006d30026888042080c4f100056480320800f435c9e00808e03f12c004e0376680036191e2c003202282803000af1080030080033b09f998800a08002f5010cd4804e4a1c18000c080332501a6d080c008009f707857080140a70adb000008801c03ce10002a080125f025df4800c0800f7f00267c80060809d9f00043880264ae8dc00820800af10aaec88110a69d9804d2080091d001ecc8038131e4c004670d898001408001af01c8408034080ba650004c880060323dc001e,
  0x329da00010080156b010740802c08022850055588042080169f00121c8120080355102662c865a01b4f000160803bd100abcc801846098c0054083db6b0001ec80385b46e400640d13ac00060c4068005c080215f013690801cced768006c08007e1001ce080060832d7d0002dc806e06f6e800401cdc8800f0085d580068591a88000a081dfed0003cc802607cee8005ac014bc0052080b1f500219080c8080149903470080285ed07000420801f490017f4802c17e6dc002454118400220823927000d3886c80801f7500d01880480800397036da880700800d4f0301688056989b24002a180000b3ba038c0580a132800cc1c5f00000c02ab5800e01d3018002e0f6f0c00120805bf1005fb880025a56fc00300800cc70047e480160803d370496f8803c3323a00036019a7c00140807f3301208c802a0800b2d004f888004,
  0x2d74f800d0080076d026bf881b8080387100045885a60800b99391bd480ea080223901ee188058080175d08fc28804a08136790003a48022b45ee00020309ee000280800bb70c5df0803602a96c0006080002b2e8948801e08009e301127480086c202c0066034a800040080017f277200808002090000123b8454009a1159f8003c080049d01c050804e0802443001fd48006248a48007a025e040036080285107f68880540804bdd002680802e08007510ac70480600803b5901e8ac804a0804831005570834e09365c046e153ba8016608a60fd0000248030080015108005bf00d855003e0801ee3002e70800c531c98003a0277d40050be348c003cd4fc8c00342debbc000608011390741a8800c0800a1f08b0808014c08eb8000a02346c006cc9e9c40008141e8400220826ffb00010880080800841002a58814808009f52b8228807e08021b5007824800e,
  0x1a268003808001332125b880120802089002104809408005ad08006cd004165005a0800a67aed1e8808caeef200028080025734d55081ec2169d800f008000950a38a8810a080206503a77480280673d40086080227500c2a8811a081159d00050c802403c26c0030044914032e6cad1000120801ec10957cc80b401ae8c000e0800ce503b7e8800a7caeec00861f2578005408001cd01fa0080340802cdb000b8880749ded1001ce1d1254003401ea5c00608d78cc024808047a5010d3c802e080033d0483008012080097700c0fc80cc080562302a5348066092f12d000018806c4764600080080023b0245e080120bf834001e33ca4000040f26580048025038001246ba8c00320810e7100056080461e9234002a0f6b4000a812baf00006080307d00dca4800e052528006c080017f080052700bef1004808001af0707e0803a24ab6c004a,
  0x7a7ec00960800137043aa8801c4b44a000c8483c1000660803e87004f9c8004324bf40068080009711980c803408000bf0ebadc8242080058104f90080ea31939c0052149b980096051ec40072083c28002008045770003988034223d700084a75638001e080017502094c805a14431800120800dab77681480020800a49001d908018024f8000540800511334928801c08011454f01a08068af4bd0006a0fb1e40276027c90001402ea68000a0bd9fc003208001b710fc7081a803dda00456037e84002608004491267a8800c026a10002437d9f80016080082120ac3c80022e0e3800d00889da30000a8801a0800a99001c6c80060877345000098804c123ae0009e0746540042084ca930002208046c0f69c003c089a435000054806801a264000c0800199024f7c80ae08007d30781d88090083e9ed0001888028,
  0x8293a50000708064080043f0260b8801a08f704010803239c007008002bd008bec80e6092f36b00002880760801b2503f03c803263ab8800880800d210022c881d0080e8db0024588028091e48000206ba94007208183a900184080366672bc0028080254f00473480d809668fb00000c80304978bc00ec080008b0ab9f4806608001fd01c93081247d62c80056aa9e240028080025798ceec80560800fb502efa080180806727003230808208004c7004e6c810a080006708000df068d2901fe081075100061c821c085433700016c801008004cf01c3a480360800c892993b880180857d150001088068083a7a1000598800a134d6c00620d8b8001201742c0000408000e323cbc8800608003cb027744800c0800eb7001be480b68532f800dc080098f0acdd080d8080009d1338c08048118b9000802ed9f0011e08044170003cc80800800d3f0014e4803a0801b23000f0080a406e8580298080024b01b0188002,
  0x66b11400160802353098d00802c3bdea800580838869000198803c02568000126bd12c005c0818e7d0011cc801e21a5b8000c08114b9000130805a02401c004e0801fff02050080660801b59001abc80b808000e9034d1c8144166284014c08003f119cdcc812a6b6c7000ba7dea3400500800407062fe4800a0aafb8007e082e50500006c81c808006dfd0472482e8080246b0007d4801408065530002a4804008012bf00f6fc804a7e0190008a1046a4001c5841b400020802f27000dc080185fd47000240801609007378802a0802eb7003cc480120e55100030b382d0001e757fac00240801bd90023bc80ba080fb8f001c488028584c88022e247e840056039ce0001008004b12f32808002080285d008e7c8030081a97b000884804e0d1080002a080222b03c62c800c0e83f40024b869f400b8080a9850001ec803e0802fd10048e08018,
  0x924ca8006608050e3002c648032089d615000058805a08077410053bc80120be0a0002808004a30de210804801ce00002a1a67b4006008001b700b0f4808608015110c00a081da08606c0088080085101173c803c0804bdf042dbc822e0801d75009a68801a08001751ce674802232b6b0000803b9c0005208c73cd000084822808007b500230482520801ca50016c882224a8d1c0008080008908001390ab4c50024080bb270086cc80221bc708001401c76000120801b91000c94800c08026810098ec805a22c3f000240a0dd80022080095f001b548056022d6800360803c5300083c80160800dd307faa0801208029a708d11480320d746800460238440008180000b7e944c80760f83d0005006af30004008021c1000bd0c09e01c2dc010c0d95fc019a08002d708004630087b90136adfc34003e0803b8103c1408156181c0402387d08d400ae080b173005e68800e,
  0x80183b0487f08052146db4000802ebd401f20b6b4800520800f4300483c8048080040f05c49c8030d4607c00841e1adc0012100a28008c08119e90009a0801e13954c0294723b9c006a080015d9d1ad88002051dc400280396fc001e0ee81800d227b06400180a5420900000c8182082264300028081426083ac00ec08079b1017b54806003eb4c002285a2e00068020570004605787c001a0802ee7008350800a08005cf51339c8024cf7ddc005624bb4800280808fb900313881ca0831b310000d481900197c40050bd96d4001009945c002c08003e543b5bc8048081b0b90006f480820800517007c38803c1388a0003e0235e40070089fd9300008485a82a2a64006608028ed0d6fb8800a03d38c002c9b906c0034080be070024cc800813a62400460800427061ed880061a739c0042,
  0x4858200002080201b00adcc8012080620900221883fa0802ba50025bc816a026d1000700801093147a5081ee080184912aa24802a08020c3000aa0805211370c000608056890005d0801801c80000425e7cf40024160554001208002a50867f0803e4563bc001823ae5400b80800119080045d00f5c5009c4312bc000208008f56e88b880180807991004c5880220404dc007802f3040006081d4af00040880120389940038082dd330002ec80ba68ecc0005e080e4530009b4800208011a12ac380807099096001d60410cc03dc08265d50008348050069b2c0022668ec800126e6f4c002608002a5008c78803c17ae300168080036d0807a0824c3d1ed8000c080312d01cd90802a082ff4004c080b0ed000534800c3c28140018028ca400181b723c000e080023909a37080780800871033c80805208009eb09627c802408030670006cc8002,
  0x8002f91e46a480140802b4f0bc8dc80060803307000a28804601a34c00080805bf300578c8034080004708001a5101a6d0086083638001209b2b4000a08f670000208044bd02c29c808208462130003788044081d945000e00806c12054800160e68140080080038f78dc3c80905d1db4009a5af2280038b6bfb8000a08002c5036e4c80080800e5d08632480121229b0005a080c46f00105480300804cf3007f7c806601ed70002a0806e9500395c800c080e755000dcc806408007cd05052c80060824db70000f0802c17f518008a33a7ec00e8af42bc02ea0800883006a40801806113001bc0803ca7007168845c0603a00030080030502ec00806a094999f00000c80020801a7b00359880224b912c003002acb40002313b8000229c198c00180c1914002008016930410bc800408940c003c080008b0500048018080177b0016148014086f8c000a,
  0xfd7f401dc08009ad00422c804608058270013b0806809e1400028144e100122080ea6d000efc80ee0802881000930805a0d3dac000c0800f471d7aec803251c0a0000609c8e17000014801808030c7025124804c085584002002fe4c00100556d400025348780030081556b0014d8804c0803b45031b30801408003712687f8805a0b9ceab00000480c612075804fe0802bbd04d1d4800a080067f002b9880d210000c15b575c8012080037702c070807e08023a7009714803c0874c33000024803208001c908006d300c7b9004c080260f00924080981d7550002a35ec04003021f6d4001c0806ebd00e8bc803c104f64010262ff8800ec05657000428d48ac001e08007cd02f030802808005f3232bc080180801c45185c10803c363d9800740270b0001c25657801bc080d181000a80860066d9800050020e600018080043f1f05b0800c08b4680046,
  0x801ec70c1860801a7af1bc02bc08c998b0000248342080089b00bc10801851aec00038080003509b810805e0986dc0014080398b000694806c08006a10029cc80f0080007108005d105cddd0012095ae5b0000108018080015b052f608052080556300ab0c80ba082758700025881bc0800fa1001fb0800810ed40002408008510707a8800c0800e2f00a5a080480800f29002450803c0801ea100e9788006083b9bf0000bc806408059210003e48060080425b003c54804a080a6f10012d0802a080033d03163c8052080876b00031880028b47ec001808001df057b54807801bb24001e0801de1000e1880460805671033804802008b79d3000014804e163c1000ae08000bf288f8c80d20802c410126d081b4080b40d00019880d40800d030038e0801c084e03b0000a880020802d49000b5480400801d1b19e6cc80b00807aed001dec80dc045024014c22aa2c00240803b590322f4801005211c00500800dbd00658480c4085873f0000b480a208036d10022e08066,
  0xdab080012556644002a0803d3f0161a080260811d4d00080c800a0800061080061f04e0c100120800e2f201924802a08001d300a848800c05b4d00002169384001e0803fe9001390805e080953900285c804208000b3080051104b5d10030080a86d0017d0807a080101f00185c8022080032b1a5398801404a2d00004020478002a083a6b7000054806e3045280004081d50003602340c003008012c11a0d9c805a080131938a63080480c9a200020093667b000020821c047cf807c6080037129805c8012080006708005ab0723d900080318580082080059900b5a4802a0805afb000510800808024cd006400801208004fd17b82c800aa67f28002c08008f91543308010085309f000150805408000e5060198801208026150009248008120c74000c03041c000a0800b99006a6880cc6c92d0005008168970029b08012225694002a030008001201c814003008202750011e480128eddb00028,
  0x12a8d8000c89a42000680489d0018a08063c1000324800c080065b647b74800808017230056b4801059bbb4001e08b2c97000018801a01a8b400ee0e8ae8002a08041f3002514806808008ad016e9483c6080329f00150882d40801b410080d0800c0800eb900ade8800e08009d9013fb480820802dc50087a8800608003130fa71c800e080242901e1d080120252ac00289636540002080019118eaf880460800a810472ec8012080043f00349880440803aeb02a800801c058578004a3ab0040016080033d012e8880060800137080020900c15d000808010a5017744802e08092030027f080d20838431000084800608001f7754fe080720807b4f0029dc8080067e2c005808005cf014ba480aa080218500b10880820800dcd126a7480a421d4cc00a80807633001afc806c09b328d00001487da075490000408004d5153138803008024d9006738805c08088510011f080067b5c14005208001c1053d00801a1682cc009a,
  0x80003d08002930b528100480453d000120800949001c7c802a080004308001f7103da90078048d78025c0880dad0000308104ae3c280060080264b0005c882568b2ad4001a080213500a53880220b0f4c000eac3f880034049fe0013e04f7ac0110025b4c010c080226312a104806c020ea4001e045c180078a4afd80018080151700346880060800167242304800208008e101b77880b4080004f03850080060800ae500145c804816ba0c0108081507f00088c83002a1b8c022e03c3980028080026b7b9198800e0801a89000afc80101ee22c00020803ee100752881cc080024b151b90802a075294009608006bb0f66908014080065319542880401208880006080ae6b008844800e080b3ed002180802e0801e170007ec8018085352700008480183b1dec00a208000ef013680803c08033a10088988006080428300f384803c08018710dd874803208057e500046081fe0800eed02dcbc8016,
  0x80a43b002b2c80b0266914052077eee4003c0223bc003208002dd024d88803c7439c0004008105bb001140807e08001f7018114800e08001a3049f88806a27bd0c007a0801edd06a8e0816e0801d9f0dcf4c80f4080026503e9ac803c7887e4006235d0e000040896685000048803803dc48007c08b1d0004402cb8800c6080397d003494803a08005ad012ee880180804c61002fe88020082ae2f000178806c0802975000b60819679419c026408543eb00003c80a208006110d23d880600801afb00e028802008047cb0179a8800a08070ff001dc4802a79230000780803bd100b43081520830ad300017c8298080753d007254802c501a24007806d184005408000f1080011917887d00120800115040498803a2aad4c008c080c3ef0056e4800408025070083c4800830d6e4000a0800047321090801402d5c80004050ac000065fd00c005008172bb002bfc80220ac2900068,
  0x80979300500c81ae080258100130882e8082d7bb00028880aa081b0110003ec809a080151f0cc66081d408002770ae768802008285df000ce8802a080039701c0c48018984cec0004080078d08031c80d8080da71000aa4803c12459c003204f5e00010080741b000e4080080801b7f001030800a6018e40042080249b000a98804a0e06a400109dd39400560800b03017338801205c5ac00303fbbb4026208320390000f0808a4eefc4002008784d900006480b20c1d58005c0802821000a008280080009704290080e00800281007ac0810205a674006608008ef046990802e7c30bc000e080555b001138804208004eb005e4c801c69707401be0802527098240801208033eb00167c800c08071150140ec805e176ce800060800407023d6c803002e434003808dd84004608007f70047a0800608168e3001884802408008dbb6db0480ae08004a300ad10803c0c4878005037e5c800b2,
  0x17f5100256080563301101c804804e90c001471c9b40012080817f0018388030080032bbb52488028080071f071928807e4c95cc003801dc54008e0616b001c80801bf7009720807a0800c890355fc8028084bdcd00003c806210aa08001808047dd000508800608054df01180c806020297c001e08016c30480208004405e580020097b08007c5fe86000569011cc05040815ed10000ac803a919878000208ffe8100001c8022abff300006080958f000d1480140801343000cd4803026ef34001e081c1bd0004a0805822a01000801a5f7000520bb29c006c08790b700002480d408000c113ce148030a11c04000408000530347dc8030080029306084c801e17db58006208067790103cc80360800dc9005138801e0de46400ca0864b79000138805617aa84008410f90400e2080040706be50800608000e301b71480c6317e3800f2,
  0x8249fb0003b48032af0e680010082dafd00016880200b0a5800708646a800780800083232ae8801e36974400d802ac9c00fc092244042e08009559c296881c808380ed0003f8800c0800d2d00f4108004080008b080020b01ff0900141f8640004005934000180803d9d001050800282939c002208008e91fd5c8803864c07800100820c21000f78801e083b6bf0001a480480f602400500235f4013815a60c0144080055700abdc8006080615b0005a8803a0938ac017402cd3c003208000e907d548805408004d501bd6080222e35840030080017b2ad08c804e08000b50262e08060926220004e080364f017934801e34e46800a808000e5381378802c136a20000403778800740808819001b50800408003cb00fdf8801808002870316f880304be08800260801ca50026e48046080003505418080920803ae5000aac804e3986c0019c08005d50f2898838c,
  0x21574800a43ef2d004fe08007cf0337348004081bfd90000fc806206ad18004c080253100123080180b0460006608013491426bc801809fa2c0018080260f0086f4801a0840f030004c08078060eb0000606751400580801a23056c4c800c104cdc00560801a51031e708030084c06f000290800408004cf0a04b8801201dd6c009e8076e8001803f658012a08006cd04db5c8050080927d00ab2c803a080049d068310803c0240a8005c080319101784083b4088808004008003fd014e68806c080008b08000e90fff01008a08000b308817c801a31ee7800a0c860580038080cbc30001b8833c412810005a081d5e50018bc807e43b4a0003c080048100486880223892a400604eaf2c001e080597500157880241e32a000120810f0700167480605e1e140044a6333401de29c688000c080007108000bf113ca100f854a150001808279ad000580800a,
  0x8027d1006fac80de0801d870007a080280354f0004e086612700020480845ac66c00129d42f8018c08002dd013b9081f8085d75d0002408044080002b393c58800a0859a8b00003c80620804e1d016fa08010080001f0d104080120800a213e273480320bade8001e7200dc00581fc23c005c0238040012080096b00703080b205e1f4001a0801c130026a880b2190f44006026040c00500ad8b4011808003370800409004e6d00e00800751009eec814808013af0483b4804e245f8800920800c7303e7dc812c049a54019e323e4000180801bd70f9c70808a08023530133e480300a7be4006a1a3778004221e724001ec2d828003e08502cd0002b48046080392f021a8080440800d815fbbf880be0800b9b080fac803e08005033f280080520400bc001408050e300266c800a0800e9b007c2080183eab1000480801d7b00276080c808015c512557081c60802c0f00090c8126,
  0x631340001608005277fb42c80240b5a7c001e08003351dc4f0800ea21bac002408006551f7e9481f60800347b874c080660801b3107494c80d257f4b000781d86e000aa4eb17c004e17d010001c6367f8004acf476c003c095e7d700001c801808018c1000c74803c0d939c002a0800b990059b08192080160900417480c006ade4001801f7cc0018080074f00f734808e02b650004a080203302521c81c608001c1011c70802001c150005408011470d2ff880822c77440002022600003008001a308003cb020aa1005403a498002e0803b7103fb34801e08005db0071a0803e053a5c002a2c9770003c08e52d900003880060808acb0002fc80060804807007f0080300802bcd00c9a0801e08000a766841c80420800265007a60803c0802bbd0bfc7880a00801bd904318880140800dbd00980080722165b400ca080003b080048b08476900e00af91800ae083dead0002548168,
  0x8048ef00b3f480c20811b55003bf0802e0800d4f748104802a0800c89002ee0802a2c025c004e54c810002c1e158800f408011a501c71080142e23e80036080067f34e82c809cc9dc6c0004300e4c00745e3c1c006a03cde0011c0b24c8002a08000e308008710100cd002a0214c0064808001b1282350801e080340f00224c80405ff40c0012080002f373230801e080020902a90c8056080fdeb0011c88070080064d0e0628804ecb0e8c000c080290300daac800e04ba18007632bcbc00560808d29000fe0800a080005908001250b52cd0020080107900c5e4804e033df000180800151a2658080706bc820010220d4d40050a1aa0c0066081834d0000b0805e04fa34005408010f1214be480800800e59006f04800c080007104ccdc803a0800065ba50408156080139100329481a43761640084155c4c00ae0807a270013f880cc08007ed8ed2b080200803b1b000f7080a8,
  0x8003c70417a880140800c83002da08064080d0330016f8803e08043ed00b444804c77b61400320804b3102c020802808000972ccd90801e080078b00600c80200801e1700323c80cc2ca8b4016cd094340374086fcc0192081b22d00059880e2080629b00056480b60806179000298808409952b1000020803a0234540012082d5a70001688008751f18002a0800b3f0028dc801e031e9800820800c1160e3348012080540d011e8080200800239080033d00884101360c08dc002a080016f713880805a2b54a4002a08008bd002928805a082df40056d9f288005202687400060803ff1043b18803608215470006e4802a06a5a8009027a428003208002cf012dac8064080037700bab4811a080038b048198800e080010d01fda480d62710200162d2eb2c00200800b15005144800608004d5002f308046080014b11cb14800c2a5fdc00320faa08000633a60c0124030ad403f0,
  0x3d0554000c0804bcb00183c8006080026b080051700dbf10066165594003003af8c01ce080031300d728839c0801387005130803008000b5017190800808013ed007580800c080ca01001fa8800a0802e79000984801208000ad058a708062799684000c08003b3050474801c080e4d3004dac8036080055d0035d082dc667248001e080507700cc84803008002ef00f804801e38922000200802e39004ee08030080a469000580800a0807e55000264803e100008313021080ba081e1ed00125c801e080884300e2408018080067f5b1b90807e082715d00008c803c0800bfb0015a4801808165c00040804de100035480321fee00003c049fd800400819d590001c8815eabea940100080188f15858c818c243ffc0014036acc0096019f6000304eb4800084095d98001e081ecf700142480d204b29800221a2bb4019a1d0020005208003e504f0ec8014082a5a10000dc802861fa1c001e,
  0x80094dc7617c802c080230300073480be1902900090080f2230001508146080082101b0ec81f0083442f0007bc843a0812c71000d90801c0801025292818804aa8133c001c0803745012054801408000fb08001071a6bcd0024083ffdd00007c80b8080016705c7548012080c655003a988014092360006c08090c10018e8801603dbe4005c1387dc00b40801c990393ec807e17468000227067f40030080044f00c0e4802a08002c5023478800808008f94bfd48804008534b300004880a80806703000228803806291806301e3428011acedecc0096080927500185880040801ba7009b1080020800da30bc084805e080050b053eb0806c0800745002c288012080083335019c800ca8ec64002a467838004e080010101fddc803c082961d0000e48006d486f80020076ef800120d3184000a043dd0006602e19400260802a2f00206880542349d0004c083ad3f00004880840838b0001e,
  0x80017b16a2088090080038b00e1d8804408029bf039c1081361364c401b20804adb00f02080a62ac63c003208448330000508034827e080042080d1770020dc801a0800e0903e0b08058506ee00002080175d003bcc8006c544f000660808ed30004f4800c08129b5000bec803a052ea800c619fadc000e080026b496130807607410c00240803c3500951c800232dea800ac08000bf0393c0807427beb800282d490800900470e8059c08a8b000220800d0f017814801a041db80006080313901da04813006b76c00600804be5000a2c801804dbbc001408018a705fc5c80248d9fec0030358ebc001e3920f0003a03762c000808000ef080018502117d002a023c08003c0809e3b0019008048028670000c0801e6d002df8804e069c14001e37a180003a02f184004407ede4002e08001cf035f8880360800463167bd4800c,
  0x800dff001584811409633b500000c8060085f55b00005480c848748c0060c952ac002a05a0b800460aaebd300000c802608001190316a08066080e7df00011c804e080045d7ad9888054080004308000e303a911004214107c003018befc000608ad6000d00a8cc0009e0846fe7000064827612eff8004e76f874010608017f30494d0805a08065ff01f28480723695b8008c0801b4f0808c08078025730004608000a30800115781b0d004e7107d8025419408000660416a4008e0c70680102080063d003a5c813a080d99f0003a0800a0801b6b0923dc80448a056c00ca0800ac10157b080325c45440006080ff9d0002808034049b480038d2c9e8001008017ff0016c8803c038f7000140800cb9130828801c080227f0777f0800801e32000580807d1d005c1080423e2e9c01c808000671ad894843a0225e8002406fbe0000c3553b80058,
  0x19ce6400640805c29001ddc8056080032b1d17c08010080b5e70005a080a40802da100e9d8804298b96c00040800b479aba4480360801db7002be080cc404c8801ac7afcb0015601b9d401d4052184017e397620001a0907340070080501d00f12c8018bbedbc000e08001370b54c080061a742400cc080107b0013b48034080f0ad00030c803c08010b1075fe4802c08c8cc001008049df006dec80500803c170105a480541132b4001e080051b02d3408010080001d0a9ce080b44dcf88008a4effcc00423547e0001808052eb0006f080a208003d10266c4803007ade4002a080028700895880d20800445d85bbc80125f379003480f25e001c8021630000e0800ac11a3804800c5cc77c00a808361d5000074806025a9e4001808033f101149480520800d8b0284888026054604001008002e70b2824803208039950061d8800a080146b005a9c80a8,
  0xefcf4008a925a8800ce081c513000e8c838e08003ad629ca081bc08a84bd000018807804add8000c115da0000e2dc41c005e08190970014b88020080644f008d688016030ec400300800871046794800e080023317c720803c3989c800060800067026674802a0806b75000db8800608001e70800269007cfd00880800683ac743c8006b3d120008c0801cb705a578809a0c573c00440803bc30039ac8094db798c00da173890011420a0680564759580024001a900000c3bb1480058080028100d548800c080031d365d608012080360701101c800203575800060248140022082c6830001088026080eec100067c801e199e2000220805cf900b2bc800e0808d9b000f40804008000890800305021cc1001a080341300d84c8010080068525b90c80180897edd0000248038080076103d03c800a024be8003c08003fb7da84080ba080fb3f0001a4802a0825e850000a880b408113b700033082ae,
  0x9451940040019bfc00065310c00014080363700ab2880460800fa100273c80080800eb7001b8c802408534c00ea080067f0c8260803a08001070390e480541afed400ec0800257161a5c80280800b237028948188080529d000674809c08028df000b1481600802a550beb5480260800053048db8805e080055104bf6c80200800565017bdc8012c1eb0800104f9b78000c031dd000980adb40007001a3a00122080b8670014bc83e80800445021edc81760eca2000180805d6701f070802a032b64004e8a47c00046080894500894c80020800a3901c9f0804e0800cb928e1c480580800c251685dc806c24d9ec0020080543b00fdac80220be27800061ae53c00360800f5900ce10800e0829467000214803408001a5111534801411344c00520285c00030073e6000b604e56c0300090d1c7000014803408003df0419ac800c080074f83af0c8012080010f0aad308012,
  0x4c232c00183d7954001207214000a6080008b04416c80680800f4d141494801093a974002403705c00381a21ec01d4080016f0eafa483d80818c2b00020c80060803bb7040f5880c408000c73672608012083f0350001bc80660b0d300074080314506e668806c020ab0000406b2c800146c7d80008808002390081308020080017f068c90801cbfacd800a403c650007e04ef14002a0833d450000a0808a0800047080010f04bb8d0010080020960e97c803c4030ec0012080033b005a3080380efb6000640a44d8016a28e8bc01ba0800d3f023f1085dc073278002602452c000a0802c0f0027d8801e08496bd0001a48050080d5650004c48012019b08002e3fe3c4006e08009490486408078064e70000a0536dc002408001a32f439c806636a42800022a51c400063eb0e800a0080052f7c17a8800e022f6c0078,
  0x99fbd000620800b110ad3a4801808015110b63d4802e025f800354081ad0500019880240871ca700003080020af99c003a082a0790000a8805001c94800060c3bb4005e0815f0b0005d0801e2f37cc00920803d2d026f50800608436f10000648070080e55700018c80da5d2c30006c08002691b8b88800408001e7180870802a34c79400086736b4000c080150b0e2c9c8012c5c2f0016e0800a21001c7c8096711de80018bbf898016008000e5032b08818208001511853bc8184080177b0042e4818802551c00de055420003a09350b300003c80180429cc005a080098900484880321528b40010080457700155480b608002f92c2238802a07bbcc0022080384101e180812c49f0080020746e18012408001cd0263a0805008001010a420080484671b0003a0800a130048848066186450007e08108c100065480263cde380004b263e00026,
  0x8018c1000bec80060800223041ac88028d69188002692477c003405616c001408000bf0755bc80522260f8001e8be27c0002080013922e2988024d8fc7000820800dd50715d480260800aed00b9e0801e0806f9d00fe8480ac70b1ec01b002742c006c02e02c003608001f708002dd019e49006820430800e208188290000e4830208134d700121080180802e6f005da080046051d80008080035945cd888004080013308003a101f44100f8080338307a8d0801608213850002c48006080161500769880e60800c1162f9bc807815958c00d08c81dc02540be3d9b0000048096029ee80012080056573a50480305d01c4001e08005d100bf18801c08193df00009080549872e8008a0f1dc400960801e070134e8800c22e5d0004e0805ed900201c81880800f43015d54801e09419bb00003880281ae008002a083f98900009c807408037f700305c80fa70519802be039984001e,
  0x53fe1c003608009f7003be080100801bd908ef80803613fa040032040670000a7425cc0006080027727abf080680829299000740836a080009707b21c802408034ff030c24800808164e70001ac800608076210013588018080127d03188880760808cf30038f4801859b9a400440808f6500450480768c737800ea080052f004d0483d8080008b03e9dc8050033b0c002408001c108001f300b12d002403d5f4005208015c500147080d43b1c8800222ce254007a049930004e0b74ac005a0800e3b171040800407dec8003c13f440017c08dd051000068818674e63400b201b64800500800a6f00ac58803ca283c00040080011b00f240803609d71c01ee6f62080370080028106dab8800c0e8380002c080a4210019a88010080048101f9688036cac74c00a208004cf03bda8802c077e000028080cb350009f080c227c1dc013608003d702de408056,
  0x82ee9500025c803603b2d0003a080048b1a2c14801e0804963009600802608019b500a3cc801608000590390a8801e08002d7076ee48002db572800280202f8001e0807b3b000f6c803e0250c0000a01e9fc008a08005a7022008803c12ebe0003847c3300034080163903793880180800cf700b9588026080366d053464803408021e50ce06481080800595005304805420af84000608011470011a0804a0806e8900043c80a0086604d0000cc80c86ba94400d0080077900639c82703d4c34005407451400b019d7ec008250e4d0026a9da42401fe57bb2000320805e85001e9480300231040064080275f01fd4c80680dfe2c001008001cd08001f700e755000209d2a000429b7c7c000c080020901192c8022080010701f500802c9de208001079a4a8007e080011b27b1cc80a8d6371c00380808b0d0002d4801c080009572498c80260803acd005528801e,
  0x3361800300800eb716a1d880484d9c88001e1e24fc009208000ef054e98801609f03c0060080fc950001d480140801a3f0ef84c800a08023a701d0d08032182fd400220a7d4800240cb1c001ee0bf794009cd370e400e812ae6c035a0774d8043e080759100df8c800608040b10493e08036080188f0118a480260a7228003053c84800160829ff500008480020800a3d0c687880180802bfd0092988048815678001e0801139036ca4801e0806427008a2080049d381800260918dc0010a871c4000211d488005225cc5c001a080179b18d4b0804008004cd0072f0803808085d50002e0803c3401c8001801d438003c08002bd014e40801e08059f501e874801208ff20009408002f54251d8802c08a7651000020807801bb500288080006d065720803408001912909588620080831b0002a8800a4ccaac00320800f0704e3408012,
  0x80006b03f9e4823c083c6e900010c81720847f7500009080c8080008b04bf8080941115e80062199b2c00100ce55c001e01b618002607e674001e0978fc1000010806608002811b49848088080016f010f2c840a0812d87001dc0800415e6280018080082700f378808c080131901b9708046080015d822624802008057b50007dc802208000d30124e0802008007d30294a08034081e5cf000a38800828d6d8007063fc48000c080151f2bcd1081d096ffd001ba04331402660862f5f0001108030022690001e08001cf080045d00be7d001e08000975ed6f8801232a5b4001607a628003805c018006a080f04700383480627b28a000ee08007e14a199c804a01f3f000125409440012080540d019d988118080487900052880843485700060084a16700015081ce877c7403c24e2510003cc995f800f0199958001028dec8003828619800a0,
  0x8362170000a880600808b07000948803c46911000200800d8b190690800408066010002e880140800449080062f009081000abdd8fc00624ebe180012b24bfc005e0860ab700022880e0392d9800d20eeb9400ba083abcb000250824a0802a1d02bc8c80509f89a4002208005158da1e88038071818000402f700003005eda000980884a310001308022080602f00ca8c800c08241510004ec800e08036350009688006023e9c00a008004450f3da48002082e48f000428809608188ef0004cc810c512ebc023c08003c715b82480160808e75004d40822e6e9a5402a8080100301440480240a89d4000c08030fb03508480520835e01000150803c080276b000918805608004cf032b4c800acc5c28000c18b640004a080375d0433948028080035f116184805608003f5080041b0127f1000c0202180042080688701576480d208020b104889080480800c9d295720803408001372a8f88803c08001339a2d80808a,
  0x8005513b51a4820eb8a1a8002c080775f01a8d08034080024b0ad2c8803c080002908001e745231100140824fe30002a8805e0800a9711f934801e512490005408000c1029688802a08001c10bd45c807a100000d360800801008ebeeb0000608194080a53b002c6880a08dffd8005c085b3f90001c08030081ff1b000c2080120f17fc00a2128b480028080074b5e9248802a08006b903f3b4806e08085a90002d8805e0996bfb00000c809058dd3c018e08062ff00028081b0080b2010003a080060801b3100a2648004082a7c01340800265ad81bc8028697224000c05f97c00660800101036e10806e08002b3017a6483ac0813627003abc80e408af061000024805008013ed211034812a080015b128b80800812d5700036436184002a81ebf0001c080568f00e8c880120806ffd000b7c8012080f38b000330801a08080e100025c8028081231f0012b4801e8bebd0008c01b4e8003a081b8170000e480b408013ff0294e4832a,
  0xa5d2270000088058022c680014a15d60000410000e510f48880da080002b080036d076ead0070198054002c3b8d24020808002411a02a481dc0800cf70b10ec80360801ead000d78806010f0a8002e0be6a40176021730000608003ad07d83480041881540042080010f7f99c8801808024170096a8802c08a4f21000070801e026104000c08831c500008c805a0805491003b38837838dc58000408ba70001e1e0b1c00500800137b32eac803a0800b99005a0080121a5efc004a1e4be8001c15e190001808005ad009ea0804e08002f9015e1c801208000b5080014b03dc2102b408108050015f882bc08001f7080042d00a741000825a170004e495cf400100842ec900024c802c0851da9000034802a08001990fb1f8803a080130d2285f480680803b5905d0f4803c2a311c00642327dc00120807a690005a0801208093d700026481e0080013300e9f481be08000a3018940806a0800f1702ed4c8044,
  0x829519000210809c0801a050ab8e88008c130e80034046ec001400805afb002140847408024bb000b48801201e0bc0010080475d000fcc802a4da6c0005a08021c7001cd48030080958900537c803c08000a308000b32b99d5003e08014e70023c8809a58128c0024273d8c006c86ae4c0074087274006c08044ad005d94803a1378b00002080100f0039dc800a1d0b38001e6aa514008cb17b340030019c1c0156080049d029eb88046080035f0caac4802a3915180008764df8000c0800137017050800408099490003188018b67fa800120a8a5c005c0a14ec002e080003d0c1a40800e225994001c02ce5c00306912e40086047f0000dc08002e7086148801207e1bc00960730c8006c01c32000cc02854800fc0801933001a108114080044f23287881ce080110b00878480020860ca10001a8806a0d70dc003e,
  0x800eef012c30804e0528b4001e05be7800b678e60c001e0802089000a70801618a65c0006080008904cf68800e09dd7400245df1c4002a08001d3138340806a035e14004a080157d00f0f8801c0809feb0018608122080150b016544803c08020a1019b7c816c081cb4300192c802650fcc0000c081c5c70007e8806a30fd2c00088955a40054080102500fc7c80700808369011a3c809e045d00007e080e9630004fc8628082bb4000608486d7000078800208088f30002ec800608154d50005688022080048b039dbc802404e3b400e008026530012a4801c0527c4002a0810f79000e40809681d02c00380b25ec002208c733300006080f208012b300b5b480720802ecd007d38800c080107300be0080a02bb9c0004a7ecb8400b2a2e268004208004cf778644801a080beb7003470802e080266f021f0c8048080a45900017480d407b70c00ea0800f0d01b38880dc,
  0x801223019b8880700800e2707e0d883300800445cfa4b881e008006bb003138800208016690f784c8012550eb0004e0827d2d00028480361f2f38001e06c34c004601f020006620f4e402ac20ebfc007208016db006588809c08029d7000f60805a080092b002ab4801e25b8100002135d1c0078429b2c0004080006d080015b34b57d000e080040f018838804c080467f005040801a080032b097784803012802400240a2e8c0024080062f003bec80660800de500bc50800c0800a810104f88148080017f01f4e8809202476c022808012c125574c80ee08008230020e88122402f4c000c98984c0012073238001008009430206b88014080022392909080064d4c5c014208b800029c1d7608005424e4e0004c080be79000438801e08002cf12db6c8090080454100b994801ecbac9000064667ac001e08068030007f8803c08175f90000f08054089bb91000018806c,
  0x2c094c00e40870e010000b481d0186cc40024080134900a5dc807808e7da9000064809a124f50006e08010af000fd4836a082ebd90000c080a40801a7d083548811408f3b00052080d7210001a4806e08009430048d08064080036d09d4b8803608092470001ec8030076c4400249ec814000e08029d500ac488006080503f0024ec802438dc4c005a097690019e0800bcf05389c80104939740018084ead5000084801807f86c007e0b947800184ccb1800c808ed980154a07910033cd1ebd80008026df8007c0ec850001e0f5d6c010208003470152708090035970001a0893f6100008c802a080018505daa8806672a4a40046029d90024c08003df216ca8800207976c009a0800fd90422a0800ec3119c0042080645d01d7808060181540007e38163400965caf58003cae9b6000220809ef9000d8c8062,
  0x80017b65127081b008094690001b08536080055d0081d481da1088b000ca0b6d84002c352714007008013f3074874805a0800509013fb08036083091d0001ec80060806f7d000258800e08002d700a114800a135ac800140801697001660805a08000e50176cc801e08011a53e6150803a080040f010cbc80302d06cc00300db294003e08000670346c080460800175019dac803e080201d013be8805a08327eb00005c80f0080044300674c8010863dfc01aa04c9b00126080307100206486ae080006b080025f069889000e99dc040006080008b080034701c1e100540800515095908803cdb80c0001e01d1440012080004f8a6a60802808019c70c4770803c08065b90002588096080018d0cc90c802c0804c0f00154480280800a6f0fd554805008015d701c52c80100c0c9c001208191b9000360801a030104007e1be6300012080041b047924807e708c500076083276b00018c801263ab00002c080203300074880b2,
  0x801faf002230815a080052f03ddf481f41274d40094080387d001aac800201dea8001c08005e701e8d080b0080001d0800053787b5100460785c401b00846bb500003c81a406f93c015c08001a500fe7c80560800c250d0ec8801008006a1005898808c60518000040801d1b043ba8804408008bf007010808a08001613bd79c80120196e8002295ba1c005c153124000601cb100018030280001c0800a8100cdf88032080024b015b0c806c08000c10800223043b350076080309102da2080ea2a345c03fe01ffd0010e2e4d1c00940800065031ee481d608007550bf6e0804e095ccc0016a0ce7800e408002cf03b010801e082395f00102c8002080b08d001030806008054b3004f7080162138c400a80b17a4000e0e31f8000a06a7c4014c0205dc00040252b400200800b03001964804e7661d8000ac0161400021b08f0001e0462bc0052,
  0x3d3cd0009a223bb400266e3750006c1342e80048080013d03c0c8809416f3e0001a852674001808004d50034c48046081c037000b10807e04476c00783f54fc00d8084b74300012c80960800043197aa8802a08d4917000024802a019b000008060670003a01fdc40030080a3a9002de480cc0801e49001c4480300800053085f5c800c3d2f240024467afc007e38b758004208002c50c10d48036c5fc580158080082100f7888090080a535003968800a9db8dc015208459e9000230801c080137b0083e8802a200000508000674edb3d017c03fa8400ea0b35e8009c080263f0422c080282fd4b0000e08000671781fc803a08004431cc8608084a7bed800120800c8354a38c804e2fa1980030541e4800180871cc90000d8802a60f90c0018043dac001e946a28000c02bc5000482326e0000602160c0032,
  0x800db7007744804008024c500144c802a081dc8d00012080260800b110e8d2c8012080a0f1003070801c0819db30005b8802a5b6e54001205e800003819c510000a238f740024080259d00c0e48018080041905d54c803808020c302f33c81307fc974001401cef40036080015b2da220804c6ec208045c0873dbd0000f081ac080821f00a1f8811801a5c8016e025df40090081ac3300014480ba080803f0001c88008080095f003758802a415124009001ace400240baa4c0010d53c84002a08060530061c880023e4164004e21b1e8001e1c8274006001fbf4000408069d3000ccc80620d9850000cac84e80030356ee8001c0800065080006b087601000c0800c9d00dcc8800e080bc5d0008cc804e3ad75000f0069170003a2fb9bc00260a501000063409dc004221f2000054081293b000538829a08000c701642c835a,
  0x2f5e200016080b8f700018c806c0802ac503bcac80120800067080063d05af79004e26d684001416e3a40016100248001408012790033e080de080388f06e96c84300800949036cfc804e08007cd03dc0880da95abb4003c08058730049848048080491f0003bc802e0802777004e30802c0800b1b27edc880760800d7903591c80b61f3520008808003053955b0800c0804faf038fb8800808ab6800420803b2300041c805e025ae800480800851005f28810e08024170170ac80020bf3f80052041a6c0036103de8003c080074fcc7c508020080132d001bd0800408045d9000888802c2157b000340800443473da880ae0801d9f000d8c804e86a7b0002014371000041bfbb8000e0800d3d2a5944800c01b11c00b408004c102f79480c603a3c0053a06bddc034c08035c30026dc800e061a9800240801b41015790802e08000170c0e048026086e4c7000098801608003019f83dc8044,
  0x8025f7001ca4804aaad5e0007008026350033c0806008009776e2800800c080229d003eb8800c080019900db30800e0d741c000c0805bc9001edc802207d8f800ea080050b08942480840800cb501eb048012058d5800140808021002590802e08001cd19746c801490ed1400b808016e117355c804808032590321548036080509f0024c0801408031c30099b8808a0803c8900048480960888e1d00003880c41513b0053c08083b9000548802208029bf00240c8066aa5d58003008002a121ac98804e0806c5900d584801226ad38002a080fc79002724804a080017f00de4080420800eed00222481c00801543006e4c816e08697090000608008022ed00016080085901cefc80440800851060d64800609cfd0001e2d84d4001803c10c000c09bedf700001c806c1180ac004e0802d9d00890880fa0864fc00c21b89e000a8080632f0011f080ba0d7a2c0180086498100011c800a4cd0580014,
  0x4b4ac00f60b22a5700000880285b6a28004208001bb09cc84808002d2fc001e114178000a0801bf7087bdc8038055784006c5789cc003c0803f37050234804c08033a10019d481ce04a5b001bc080733d01a6e88062080046905908c801cd49b44003209b258001e043f940012082a7ff0000b88024080092b0451d0801208005a700adcc8070465dbc005005b084016c58b714025e080083f003fa8806e6a9da4004028eb1c0038080193300262480540800c83001a6c8028082856d0006b480061a17c800920260fc00480803037001534800c025844001008403b100012c800e02ea80001808005952ac2b0802802100000060800b5100d2cc80ec080019155940c8004143ea400260470a800a270abcc004045608405241c8d540276022e10006a0801b5505dffc80624457f8001010a3b80072,
  0x373b401064d59e0000c0830f790001f880120800c5f015504850008018eb0125fc805402423c0004048894005a3a5e400038080015b05cc5080240808a19001b588004081d7bb00018080f0030ae0000e0802b8d001d14805e0804dd7007b1880a8063ee800b408020ab006270805008000431c2910806608083350001dc801033d2b400740809ebf005e948030082e37b0000a4807808016af005d2c80b20800061080008b050d49006e08003fb00a384803a0800af10743e8808c55388000245427080054090660d0000108018b70d600084080599f000cb8801c08276fb00006081c23f7bb4034a12deb8002e08035bf0173f480680800f4f0088dc8006080031307ba708022080227f0056c4803c166a94003804caa4003c0837f9300035c801608002810b2e00821c084e99d000288827613a214003e0871acb000020802e0800a63949bfc80020802a73001000806005ef40007824ecf0001e,
  0x32b8e00036185eb4003608009852d959881740800a4900296082ee0793cc005408009c7018bcc80280800eef0039b4802a08009050242e88018947bc80006031ac40018d7c0f40042080260b01c27880304bacc80032035bfc00840803d9d0006a480be0800d0309c540807808022f707d910804491d5280064702780012e08c193100001480ae080f30b00060881f20c64c401b00801181079d14809a145ad000380800119d896a080f608011c30021d480220800bcb00345080d808000e3195000801ebacffc000c036b940032133118001e080151101195c8052080156b010218807e027bdc00206bb394001c08003f101af7c801202793000ae080e23d0004bc8014d3fc1c004608006a30372c0804208000c50800115073eb50054086dfc000808034c9000d3480225a84c000600800d2b4e1380801e030354000e400888018a08197b100039c8014,
  0x256c580016c62ba4000e38f5600046080086900329480140ccbf830000048078691a9c00220803e0500190881740803341000c3082420800a130231dc804692094000d2080098526f94c8018080048141ed34803808025730008cc800608004a9006d70801807f840000609d04c00280800fbb00ce9480b408016071cb84c800e5f0420000a09adf6700000c80d21e82980090080103d0050b8800607adfc0158b505dc001e0aa35000c05db750019608048cd00b004812e802918006a08078850006e4806e080006d080016f030b990006544e74001c08012df000f9c801a2b1e600052080071fac48ec815208001670607188046db37bc04b208001a3028ac880b2023fc4000202d8c000160801a4d00228c8006080254b082458803c080027700d0508036082c7df000054802008001510405a4807208003c701d4808088080004308000473bbdd10026100004f4b7ab48052081201d0037808050,
  0x8caf004081bcde0003c080af75001ed882b224f78c012002583c00147981dc002a1115c8000c0800bf5001f30804e081136500010c8058067aac00141448e4000403a44c00620801ead001390804608093f700ebbc808c0810d9b00037480240806b75000c14801608533dd000078802c080003505b1c0802208001df02fa9c801a080f3c10001d8807e08008e14294c480360813b79002a2081f20806a7500a3cc80e408bb6c100008c80c60810d1b00024880a603f6e4003c1b70bc00240803b9b0006cc81fe0800dc976b4208230045ec0009a08003d702fab480060803d7501ba80802c06309800060800f4303d00480161a3490003803a180006a0800cf104118480540802d65014e2c80c808006f100a7fc804824a414003a0800029080009d180f9100380801549001c00802255b90c00c8024094009a0800d550014e88272080279d0055ac8066271ac800180591880018,
  0x8005ad9c3270805c1d8e6800520800823063b7c805008078dd007f34808e08003550056e880500809c6700d5c881cc0801fbb0284a0800608001c100f4ec80620810811000590801006d530008008010210386b0802e09bc13900000c815008115f100153c8096080f79f003798800e0800c1100e8fc80240b3b9400421aed200072080056526d0ec80ee01a2e00032080f4bd00089c802e22b36000e60800c95002734800c0804339001acc80540808077000efc801e7782c8009a08015290011048050080457f000544802204668005a2351f7c001e0c68000040571380002c084c2dd0003c880244bd9a00004080addb0059e880420d293c0002095e7000220800f0b08fa3c803619ea20008608007518873b480ca533100000e2e529c00460800d21008f5880420dd1b4003008001af08003e500dac5005a0802c2f0978c0801209810c00b61fce500100080271709bd9080c0,
  0x801aab03fc2c8004080020b05be24801a0816237001ab0806608009e3058b4c800c0767a4009608d6e0001ebcae1400066745280018080060d19478880280800c77117c48802608007cd0153ec8064081912d0000b4801e04030800022facbc001cac50e401e00800f0d015edc82520802ddf0008b8803209656c000a080017b098cd0807408004096030388030080ab0b001b98803671773401180809d5b00045c8074080281b01436c80060804c99000ba880280800851006fa881cac3148401ea0205200002a17b5c00cc02e4740004052aac00960800827015e108024348e5800500854c2f00003880480582c802dc05b6a0004c080aa830003a8801e0800089080026b0499a5003c1d7e4c006008015f70042fc801208123470009f0806602c88c006c0800f4f0127bc804e08003e5007cb0800e0808d850004b480600ca454017e803b68005c080cde5001e2080b8,
  0x6ccb04003c099624001808001193326dc80120802d4300936080260800257104fb480ae0420e80162c5f374002e08004eb0175c8803808bfd8017208003f500bd9c809008001cf008ed4800e0804799005cd880be080efad0001d480ea019d28009e12fb9c028c08529c022408047fb038194809a0f934800060821a8d0003fc8002080012503d35880066a5f6400241fd7d4001806f944000a080006104f80080323749e4012653047000600800e1710c6308022039b7c0026c10c0000762364fc005a0800f31016320804808035e70006908066084ad61000114802602820800304802f800160800511d104fc813803bdb40024085764f0000cc801a08001c9014cc082565149a4007e2afd68010a08001b1009244804208004eb0cad00800a080266505d264803e08003d13b6d1080880821d430002a082580804a0f00381082d60830f9500084c802c,
  0x802965000844839a080083f0fe448809e4347ec00061f3fa00004080160f013f0880368e8b1c00265b6ee0006660bd0400c0082817100028c810226c170005208003477a919c80380412e401e0080eedf005dac803008002650c208c800a080721700346880ea08007cd02df8480a20803d1f00045080241e17e8001e,
]

theorem S0 : RSFrame.seg 52065299000000 52065299997746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451410550010450500001155450055455451514114555555554154555454415555455555555555555511555554554554514515555555514415515554515515154555545154555511555555514515455555554515554555555555515515555555554555555554554515545555555555555555555555555554555555555515555555555554554515555555555510551555555555555555554554555555555515554554555555555555555555555515555515555555515555555554555555555555555554555555555555554554555555555555555555554515555515555555555555555555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065298991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52065299000000 52065300000000 52065299997746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451410550010450500001155450055455451514114555555554154555454415555455555555555555511555554554554514515555555514415515554515515154555545154555511555555514515455555554515554555555555515515555555554555555554554515545555555555555555555555555554555555555515555555555554554515555555555510551555555555555555554554555555555515554554555555555555555555555515555515555555515555555554555555555555555554555555555555554554555555555555555555554515555515555555555555555555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065299 * 1000000 ≤ n → n < 52065300 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065299000000 52065298991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065299 <= b) (hhi : b < 52065300) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065299 52065300 RSData.cov b hb hlo hhi
