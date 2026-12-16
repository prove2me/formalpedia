-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999750
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:17.90663+00:00
-- url     : https://prove2.me/submissions/dfc11fcf-7536-4109-8ce2-bc6b015c5b7e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999750. Every even n in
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
  0x800a85150b2480d25ae840000610556c0004d63d4c004a0800e3500e48880300800cb9009da8801e01cf340084080033b005cfc80880b08a400b008f26330000448018024d7c01ba080c9b500762080124973f4005ab9b8780024080042764a04080081f6730002a871dd4009c25711400fa0800ed5018ab080021a03bc0042080429d004af8808403a16006100800e1d1ff38081322b7f4c0066080092b010770801808000e9071e20805a14a6b4008a08061c7000858802008008ad02db08803615d15c00160800f250c2880801442281800840800c250c4a30801e03716c001008b51d70000548054080001f19c25480301d2e3c003694ff8000500800d85319ae080a80831931000070800c8aaf18003002c3d8000608b1a090000448018028bec005a08050d5000518801c0800a490057308036081ee1b0001d4805608156bf0002f895f0,
  0x808bd5000234812c080017f0f4ddc82cc095afa500001c8006080654b02509080040c3768003e080035b044e6c803a8d61080002080006b04d60c802a080298f017cc0802e49c254000219fbe000723d184c01bc0ed0d4050e080511700b358800237b05c000660f7e80004180000708000b558eab10012080c3c700018c80088e8b2c000c080561700ab148012705da000220800511005a24804e057f00000c277c6800140804d1b0004c0802208716ad000024801e096cc0007208082bd009c84801e5c6220000c12af68006c08083cb00ced0803c080545f000498810a0800af30475c4816808010a34dad7c80220cdcb0009c080083f9898c880961597ec00b40a17cc00206ac96c006405c01c0026181930000a0808207001a1c80060812d9d000270809608006fb00234c802c54c56c010008000892fc0dc826a08138230003188102080049d04b99c8008,
  0x801f670731b080fa08000a30188dc813208032b7063b58801408000ad067c90803c01ba78000a080135d3370ec8024080bac10058ec800e08003d7051ec0802a08000fb080031d0306ed00644f610400de0801e710494b8823c6119900120db45b001b608131a1000154803c6c6ca4001e904ed0001c76b048000c0808351001a40803e0826a8f00018480ba0906b4700001081360811519000324802a18a47000120824cfb00026480320828187000068808802e2a80114080ed410004b080e402d648020a080371b06ffcc81ca08004cd0ad72080460800fb30ab594803c080052701a13c800222701800f0080164f13aa888058080074b3e725880b603b59c000a0de1980020197e4800600800cfb0024588042080c7c100083c805404dc3c0066080001f08004a90958d100b8080018502976080960d692c0018080245f02fa9c8018080259d0096fc80504475fc00f0952ef40060080018d02488c8004,
  0x12a56c002c38360c00340800e3b02283c803003408c003208000e9164510803c261668002a08096a90057c4812c23521401260807e0500130081a49d4d58039408002c5017fd080440804e37002e28802e080036d00606c802414f4e40006086afd90001688080080081535aff88060123cb8006c1800013251240813202c4f400fa08003774771c8805a080062304514480240864987000084804208001610522d8805a080021d007c74802a0800f9508652080200809c350090e0801e2a56e400642d054c0078080044519464c81520800ae51a0098823804daa80110081154f00413882040823dcd000770802e080077901437c801a080059300686080280809b1d000690808c08019311ad808805a080015b4311ec817468dbcc01ec0258ec00580811e3d000a4480240800eb101bdec80ae1998f00012080003b080074504d815000808ee8370000448064080594d002064806009ab6c0036080a0fd000558802c,
  0x8000d308004b10333d900029cbdd4000c0ef5dc002e0800d210096f0803c104028000890bd08002e298d64005412c63c0036041e980050184dd8004c08008590149a0803808001a30228b0800a080128f0012cc804a1ea238000c080410b0036b0800408010c9001f0880060805aa90009248030080413f0170f4805008092f3000824802208001f71bafc88026080132d0026d4802203871800e4080631d000e4080920805b3d0008cc80360996d0008a0e815c003c08014bd00229c802a04d890006001efb0004c3ca69800140988669000010806a42f2340014080cee700026c8748723d7400120800c31002460801a0800dff6e20dc800a0800df30060a8801a080271903ff4c80ae02e68800643cdb00001a122fe4001e0ea7f0002208451e700018c800e0802a01001d30801e08032990316cc807602479800020807f390003dc806c08007eb033c5c801c,
  0x80016f2baa3c801e0806ae10039908008080062f04eac0800a0800cb97437cc80182047a4002c0bd0367000004800c080135d00170c803a04c4e800ae080041b05d8c4801e0818239000600801e0801885001c8c803c311364001a0fe398047808001670146e880f00800b89007d5885a01d6358000204b4fc00040801dd701292480060800151080028d00c27100740801d5d0014c8800a0806c050008ac800e04038800100800551310128801408020c3007990802a04334c002809479eb00000c80080800985a3ea6c800a086516d000078809008060f50013988026080031304355c801c1f78a4000e057f68007c39c03000140861469000128806608025f701444c80903fac3400d0080730d0002dc804423fb04000c0826ecd000bbc8076061ad00050082746d000f50802a080224f009274803c2d415c03b42a3f8c003a0825f1500013885ea100016f02b34c801c080024b0080ac804eab43e0000c,
  0xdc3a640024020fc40044532aec001c08e330b00003c802a070ed8003c0802da1090870800c08008c3030dc8804e982dc4003816ecdc00100803c43006b4c8014044114005808022b700fabc812001efb40008194dc4005a0b57900028080014b01c500801a308024001e0800a8b15c050806c252398004c080826100ac208002080661d000a3c8034080446501d154806e0800a9f00416880100810d21000a688086083044003c08007b510ba24806003a51c002a08039a1006fe083f00bddc0031208002bd0f196c800a0818ae1000be8809c080055700339080800735d00028080b477000180805a7ab2840038088824100005c800a08001bb2bc96880184de638002a01a3c4001846302c000e08011630037b880a004b01800b025fc48001c08100b5004620809808269410001f080427b203c003438c004001e7b81d8001e,
  0x1bbf54013e0841c6b0000508118080065b00cc6080480805cdd00d8f0800608027af01df048032dabc600028090f771000030819e8ab46c00480373ec001a01fe50003c0808eff000578802a080009715b53c802843d2d40008080ee210007948022080085d143fa080c8080017b0666b08054317af8000a31f6ec001e141d98006e080518900992c8028080033b01c704846299cd9802700478c8000e08000df0fa66480160801a9315bd00804a4ba04c001804345c000608006c50aab70802825fe60003808134bf0021708018080071f53c9c0811e080587b0014648020315f1c0078333874000c0802c9f000e84802e08003cb006720800808039e50154d08006080098901e2a48090085836f0002a4814a6fe270004c08010bb0edc78801208000652d3f24801e080236b029e98800808005952c3e18802205e044005608010c1001018800c0ada8001741799f8072a,
  0x800b5d277b1081d40a07a804ce093e54001e0800ef9109370800409ff1800300804f81005bc8802480b14000740800ec3052408803c089e29f0000e080b208009073ce0048042080906d001e18800c08002650315608026b1148c0028068c1c000c3ec13c001e0801445028d70801e0801b7f1c832480186e9ba4000e0d92e80004080024101776080060807e6100048c80180801ab101049480aa0800a7f481030803a22142402124e98c8020208b5061000054801208001e703b6d080023d379c0018081638b00046480a608002930235b080a477e018005a06b34401120800acf004170804e0801d1b01e5dc801e08000ad050b68802009f4ca1000008809608f35c005ab503e800103067f8002c021800016608007cf3c2724804a080ac27000b60807c082277d0003188020080025902a058803408019972469008012025c74003c02522400c80800c4100940c8264,
  0x8013ed07e594801451ac640024a1bb5c00220801a3f008cd08012033f9c0056d437a0007c08000f100f3d880241f4b20009c5fbc38001808051a300c138802a080485b00056480480802e930067bc80c0080052703a62c807e023118011a03c9b400020806b750048e0801c0804f630006d880380806ca1000548806a0ecebc000808006b9003574800608019150031b88016080147100d9bc800808352df0000c4803c035594011801d604000e0809469000a8880ca74c6ac018c08012472c615480f804affc010008032b304ef9c828808691390000e480080802e1f01d02480540806c3500193481860805c2f0123c880c408007c30022b0800208004bd026c84807808001e7009bfc8006080675b01f5b0800408470e1000198802603325c002808002510e435480e46a2e34001e0802b6d005b0880320895b6d000094800a0800409bd5a30806003c8100032081fb6500037c80c608001b701a5c08168,
  0x8033a3000cbc801c0fd97400060ac338001e021cfc003024b82c0008080010f39817c80840816cc70007b48070481b0c002c08026dd000704802a08b82f50000288012041aac000a081c3af001e60807e040b6c00120802659003180801eae9204004819a454000e08002b30800313008699002208011390b1dec802408511930000e480b6080357d0044208180160e20033c01b2a802a00800d3d010958809a08045bb0021cc803e080086918cc98813e0805ae500118c803c08002bd120064802a07a35000160800fd3019d1c80120b14e000480800e9b01aa30804e71a53400122e22d0007e0801f39001344802c49870400160801e25010d10800c08019c700559880440801723003890801c02a2580014025550002e0801169008154803c040c7400bc080bee5006b0c80100dd3ac05ba0802921003e90800608016af06dbdc803077138c000606bcc8000a,
  0x80004f080008b040d89004a080771b002b2480341fbc0c002666901000be137a3c000c080553900ff0c8060020184000272b7c80024094e9a500001080106c98d0004e08049970005c4801a0802ac50007c080360bae9c000ada4fc000b40800355080085d005929009c1c36e0011a08000611ffc5c82be084320d00057084bc081e4b70007c8804e0800dcd001fec800259e8c80024080006b080019903a1b1000408001a308002e30487c90062080052702b36c80100804c070004bc8020178bbc012acf2a30000e08007db33a8dc803a08000131c7a00802008005770046408024a02f88005e08d5ac002608001d3008390805a080c24b0003ac800c50fcb4004e0c1e58001c08022670029d081220316ac0118080028100f5c480c2d3b6080030080177702e7488018b84ed800d00805a5b0024a8800208086090011d480420800049080004f0d67e1017a08003fb462c8c829a25f3b8024a09f36c0104,
  0x802507071c9c801e079588007e359a1c000411f9ac00180801c8d118c2c809c0839faf0000fc804408044d7008cbc80120800943024310802a08000bf08004090169c500120805bb102447880401a839800ba080009503ff0c80140803f3d00ccc48016080146f002cd0800c080352d001a28804a1b11bc002804fa040036491dd800560f9dac009c6825bc002e08607c100007880905e4448001e080f4630005c48042020aa80044049d0000c0080040f070580812a08058f10002c4834a080134f006fb88070080895700ad58805a90e22c006c08525830001a480266160a0004c032388007262d96c003208000b508720080900da6e0000c0800aa900519880121341ac00240be33b900000480820800ce30031c88036ab50dc003c08521bd0000cc839e0804e1902cc9880ba13f45400040828e050004448002073e38002808002517b5e08806203e59c0046,
  0x8007bb059d9080740808ab3000de8803411700000c00d1280003808011a11670b0809a9d8a5c0062080244305691880640943b000480294c0002604fa3c00100800e9b01428c800608005b3010e1880a476bd0001ce081315d0001f481a4a1020c0046080004f3376b0801208c7840036340b00003eda79640088080c1030093e4804408000c118845c85020a53480086082748b00037c800aafd7d800180321d8000cc3ac80006c02d49800685d3d78002a080026b00b084800605f2a8000a0804a0f0025bc80a40800481015224800a27b8f8000e080187f0018ac800417bc140048181734001a1f36a000348317c8001a080028102b25c800a0801b9d00db30804a69f6bc001008020b901cc74802a93ea1800f808342d9000128809a02f2a4008a0800107080057700fff101b215406c05f875d1ac005c,
  0xce537c00040802c390409bc802a08008db09cc188050a22168001e0a30dc001c08054b300165c804eba13c80014080029501342080b83c441000d2081d7a300008482f40800ef9008afc806808003b9183fac80f40811a4f0001ec80360824403000540800608014cb0addfc8006083da41000198800e18674c001e4e5bd000ba080c293001e94801c2add940026140ac800220800ec303a4f4815e081e8cb001078829a088b2b900008c818a1d89b0004e0800d210015b4803802e4bc002224a140002a08cd9c001a080014b20a9b8808a08123cb00010c80220801169280f208030052800008c0562480034024480001a21836c0096045f2000700ac44001ec080535d025ba880f20801f0f003e9c83848946ec002e853fe0021008001e70471008020961540001c035478003e51d114003089dcec00220b8698000c,
  0x29fea0001208008bd006a8480106e5674001403be9c00c6b8a9a8004e02bebc004808184450012c4803c03709c00460800c7300e058804e0800e35573744805412b5a400e408b5e401560800b9b096540802c080092f0176a8805208161a500021c8020080191500277c801e08013df001cd8801208008db00404c8084084a95900007c80460800e750165f08060035af003de08009d900744c801a2109a000301f6000005814d75000c808001af56a040801808000f1080016103f851003c89f4c800be31d0ac001e08085eb003720803821e170005e080924700066c81140806ff50052bc8026080de4f0010c0804808006d301e730811208002e77a3fac806205867800940809bb10009608068080059f002cf0809c0814a2900011880180234c8003a08001fd03012c81340800c31036f4c82b2080017508001b10f9f89001601d9dc0020081f03700055c80120ec3f800280801c2b018eb8801a,
  0x1d82800065116dc007e4d5760003a080057701410c802c1191ec000c6babe400060800fd90198708078080033500cf808028ab261000c87f2920022e080017f009e1480060819ecd00083880640801b05007d1080720696e400f21a9e8805b805ad18002808ea8800262dcee4000a14f4a8001a0807a2700fd6c80ca0807771003840803c0e28d8000e114b74000a16651800083a907800300801855004498801696e1e400b640e7d0006c05ed68000a0800a312c48dc80b409a4e8100000c80380ce7f400240c9494005408066f500d15c8078080b2b7003334804c021b7c006e08bca8007608006ad03ca74803c0805fe30003b4806e613c880148080025707c6c8810208001e78dd41c8150080019914c784828802181c02d21f0a500058487fe000480800c25001fb0801a0d988c001e,
  0x11255800102606b8001e081bd7b0010ec803e084ee0b0000a0805a080004f04874c801c080093530c4bc8036708d68006e0801b471aa05c82683a1064018068366404160800419003fd080d239301c002ed5aad0020c0a117a70000088052ba2214001e0800ac1a1ce08800c23892000080228d000360878dc300003480127787c000a008026ad033a8080480801aa70ccd50806e06544400820fec70001a0802c0901c78c801c0801b2305f4cc800e080003b07527881381531580046080cc23000b648104080484700362c809c0801625000a64803c01c69c0076172e18005428c8c000241cf938000e0341a400fa08004d5b06e98850a05bfec0188083a8a7000074800a2d95700006084b64d000294803015f9840032080139d003820800c01b9b8000a04d6ac000c080004f67173c80080800dbd053e1c800a23f6b80008,
  0x193df4001e0800f7f02a3f0802a0800f470100448026080096b0c4f908040db0ed00168080033500ca2080ba07e75c00e601bb20028e0801efd0614b4813e0c8d68004608240bf00023480980806ef9012dc48028080a4750042848072080b99900049880a408001c103a3308010080664d000270801e0f05f40036080540d000a688006161b140006080b6db008b508008b6326000880810601000150800208054f7000ba4801608004bd0061e0801205dd2c00a80804cf30036cc800c080067f01b33c80781acd5400440814e490003dc813c03e4e401b60800a8bb1aa888002080b7050003ec8010080015b00bc34804408002a1005ac4803408004d50b8e0c85d208035a1000640801c08002a50278e8802408009e3238a4080140804ecd0022b8802e08025130242ac801e0800071022b00800e88fa0c008a082930001e084c0970002748030080024102770480525dc81000502daab0001e328c7c001e,
  0x8026c3012d9c8042080399b0061c080940800151acdf88856a080404300303c813808001010a7cc4804e1a4ee8004a80be0400120800ffd00370080300dc8a000040800af1249fa8803208356b9000094801e080003d09c208800615ffbc00a208008bf00c9688022081449500269480440801613024de4807e08007d308b2208048084d38900041080180ffe2000761cb77400380803c4f000b74800c08f0fc001808452c001008172f10000b480de7ba6e000740720f800520800bcf0147e48008813efc006a08219a700033080363252fc02a20801aad047d80813e02ae540288054eec00221e54f0002a62b50c000e0800cb909be4080c008000bf17e1c0802a0c3d3c005a3778d8020a065e0c007c08013690276548060080083f08d68480240ad73c0026084e98002808974170000a8805a635184002008008ad00341c80300801aab00493c8034,
  0x80100f0022c480300800c311b647c806a3344d0002410e708002a080d2a30001148084097224001a0806011006dd8808a04cfac000c1cfa0c005825545c0002080fdeb0023788040444768004a07cba4009c0b89ef9000004806a0802849013d58812608000e501932c80543218340002b24800001245d7fc00101b0354001a04f768003608058a901394c80180820095000074803c082ba7d00064c80246577ac005a02183802f808005ad005f588114080035915d560819ac460e400341bd98c00320800167056f2080463e523c001424eb2400520800233a297f8804a0811299000acc80100802a5f00147c801a01ca2001d8031f5000443486b8001e73021c000a08001e708001f300d9f9002c4262c000640821ac70001f880e4080673f0005d0816eae96fc00200805689000a3c800a82ed800086080f69b0002148018,
  0x817ca10003c080ae53664c001e080e2fd0003188036055f7400480802ee70157d4801408165290018c4801c080259f00225c807e1dba70002408001b70800239008c29004408016f7251f8080d609291c00de0800199042b888078962b08003808005f300c8c8829208069a301184480b02c569c0088080006d080058f02e20d0090144fcc00507f67a400d820515c00de08011a7001148801c080014b794dc08096080135d0038f48206086f40700005880ba03847c00c6080042701d2e8803a080142f02ac9c800c080006508000b5113095003c0ac5d8d00000c80080800cf1008084809a08004e100e1c08056a18d44000476482c000808a37400520809d310024a880d808009ef096258801e0808fab00065480320806929000e38803408007cfb08c20814c8e817800401e5958002a080227f0435e48054080059900897c80e4030ec400de089698b000018849807f878000248a57c00605e08c40048,
  0x78d228003408000e941070080380800377030ad0800a0802ff5006d8c80180821ab50000cc8044080051b1afb94805412b9240004086545300002480de08011390115f8806620f9dc006e080051100407082b00804bf100f69083a408005ab02835880c408152bf001f8081f40800239141f9880060803b5900c48480460bb50000320804e3700196c801208009f5002108801e08001df08003c701334d00346970a4005a0b5620003221863c009a01a3b8005cd32a70002808001850c9180802ccdcee8007808000e30d8008801e0b7e2c0042086583900020880161c4dcc00a8080edf100308480505ed8dc005e08012df0052e080ec046028038e081f4d50006cc80680806b5900034c81f806640c01600dfc14005408003f120dfe48078080017f0421a480241f548c00442b774c00187c11bc006c08139190036c4805401d3ec00120801fd3043c90802ab7b414002e,
  0xefa6002a075d2600026088184500015480e8085eff700006c80420800bb7618240811c0af0507000008824608004d5067844807ca9f014003626b5a80014080568d00c310801e14da1c004805e5dc00360f1c1800180b0f48003a06de84000c083447100005480bc08009430024f480b266eee000ce052894008a7decd0000a080003d08005a70734ad00120e7b5800020811d1100019c801e01fd08003401d67000560948b250000148078086799300006480360800f5902c008807e0397c405e6080f4130029408018b356b00006080a1ed005d0c80020804a39000e8080660b8bd59000004809a07d8800072080028d0a50cc804e0800035080003b050a01014a0805dd30008348126080119b1190a0804408017c905d5c8802a08002390455e4801c156b94002008001397d36fc803c01eff4001208023950026908012080d0bd00166c8030301d3c00660832d010000a0803c,
  0x1c7f4001a0253d00022b733b400020800bdd0330888010080059502e248811a03c08401f479a33c00be0801633001290810a565a24004205187800101ee448001e080d51f001fa4802008433330004ac80700464dc0038080314b014884802a08016e50031188064080033d30153080020abc7c00462c53e000184534b00146064354005aafe95000365546bc0040047bec000847a96401120743d0003684456c00780de38400ae080178d00a3f88164b310b001120800d4f2da6ec8152104ed802c8080c70d00013880740917121000010808e33bae4000e3e72d80024080a3e1008ed0802a8139bc0010ae2a9c002030af3400be080028328b720809e2403bc001808004cd080061f00649d002e08006f1035418802a4a29140012778920000c0801597011328800e07528c00a6,
  0x254f4017c082803d00026c813ea327180232080f503000d5c803602629800560816c4900049c802a0803217000e1880485a1b880004080d405002c40801e668a0c00020803be1039f80801831e3b0007e080049302e7fc809a081cb7100012080ea04a784005a0802e7f0a9788801408349e10000d0800a08012b500270c80183341dc0042080051500637880f2080050901cafc8016080074506478880c008013f322ffc8804408006a307e7f0819608025cf00653481b0724e6c00e4080008b08003470372fd007e0803f370579c0804201f64402b2081565b0009d8808c080287503a840800c4cd728003c0800b65002a50806c080042701e3988004080011b010a108024080079d0061088020347708008408000e507e4c0801803e6900052be82dc000208008ad00ca788042086199900002c8082b6ee6001461e00d4033475519c00504648fc01201dbe8c001008b720300006c8054,
  0x800425019118803a0800a990f450c80142286dc015a08002bd29953881be09ef2f5000014813e087ce7300007081b008000e915e87081200801d870033d080600802f51000df083b40861a6b000038804608866fb0000fc801208007ed052e188014081a4dd000550802208070c3000264801815ff6c001ad9c9d8002e0801a2300641480666384c00006080022306210c80480f38f4000c0709d400122007d8001e08064f10175d4803604c740002c4aea180142080040700729c807208004c70f8400801e0801f1b151dc4801a080800b000410808a0a97e400a6bc41b000f83c0d4000ba080a9d9000674824a08012530059b8805a340dc4000608018b90176888002888adc002a0802a2f01532080283262b0000608062a5010c5c803c0803cbf00c1d4800c080015d0e6c4c80304fd5bc004e0803d19011388801a08001150c9e6c8004080319105883c80240c62ac005407f9440138,
  0x804f19017a188024080277f000e408050082cb330000e08088021cf0008c080386f000fc882881bc0c800c4022f2000380809efb00023080720800241080029500f92d005408017410346e48048080246b00292c80a008001c901ad9c801e0804e5f000d9880c21b1d5c00580810073000444803c0b0d0c00509416cc0010021ef4003608002330b7180800642909c004a2a0f20011e083787d000324824e09d14eb00000880361dc42c005808002696a179c847608003471df800812a0905c4000804352c0006080173304c37080dc08007c90183d8809e32df44003419b3e4000e6883880046080018508001b700b76d000644fb800030b48b20001a08071db0004cc8006080227300e720801008000950800239025441000808022ed003af080f408006830023b880c6080078d00ee5c800c080709101340480086dfe34001e07884800300800cf7456dd880343408f000080802501041c008084,
  0x800305099ab881bc080064103203080520e0ae4005408004eb008c34804808056170004ec8018081087d000234803804efac005a0804c6100a0a080164cd1e4015008003371c371c80a40802ea3014dbc80124bfb180034028f80010a080a75900050c800cbb51fc003408000c1067f448044080125f02d014808208011ef001860800809fdbb5000010802219da3c00fc08020b916617c8062080e8930001708048043ac001840800b472c6598810a3f7214001808283630006bc823808183cd0003fc806e080b5d5003ef880e8080148d366768802608008710106e4807c31d0f400060403f80066080156b0069fc80380800e571db52c80480805c0f00876480b8134dfc010408010251d569c80463dfae800da01f2f4008208001f700a980803c0801da50011b8808a0800097430b0c80200800d69014cb4803a08000f111904080aa080026b01502c805a085cc8900002880780800a1305a118835e080276b040fd48042,
  0x816bdf0003dc80ea08058bd00d5b0808a08004a90800833004aed002806c00c007208018f500fa08800608009a984a3148008080351d018d24801e0800e5d7698d0803404d058000808613210000b880400800dc7001ae8801204e1ec00088c96e4002a06c61001360a878c02a29c89e000047ef07800ea0349ec003808018ad000a94801e72bcd803f6080083f01ae94802e0800e8743bb7080180800f43036c608066090ecc5000054802689a188000a0979440042020a90004a026e5400340886ec00549f57240038080534500bad480242fb91c0016080031d005928804e08004cd01127480360800ab5034e60802c0809409000388802e08021f10383f4803c08018851d59ec802609c1f21000008801c086c7810000f0802024d4300076080c88d000e4c805c9577940028080d4e100014480f608000c108002770653d1017c812ca8020811c05800d20861a4500015c824e,
  0xbbeba0000601b18c0096b29ed8002008029d502be588078738868003c080160703f20080040490380018363678001a088776100001c803a082d14b00042080086788b000641044d800320802e1908b54c8124080071300384c806c080006108000830bb22500500802ff5001aa48112080001108001a518ae01001a08006cd4adddc80180801da5044a7c803a01a358006c514f500014033248000a0800b89254d9c818ea89358011e08eaf4054e081e7e10001a0801e08762590000bc80460812cf7000108803203607c00280e2b0c0030080031d0062ac805001b97c00181a1bb4007e0a4a88009408944ef00003080680801ad5023f808048be4450001008001f702e950804e080178d00c09c802c045ee400160800223080037100d9b1000608006491f2b4c801e0817d73001248806e1e814c000a0818ad9000bb8801208008ad3f5784807a080060720e9a080300809043005600801e,
  0x10ca280008097b25b000028806408004a9033f90805a080002b08001f308f30500260802173000cb0802808001bb50ebc0806684d5b40194080735700388c804608005171a454080bc1b39c8004c08111e5000330833e0a6aec01cc08351e500078c810e4bd8000060296f400026081ed73000e3c8006080069d02648880cc08014b1001ed0803a0800dc90387fc80120809a8b000228802a0812e69001b6c801e0e8f08000e0811ddd00014c80427d8ef8001608005b307599c802a08178ed000108810ab4ace4001e08081b3003e088004217830002408005ad5c0508800e0b6e3400100804ea10012fc801ecfd230011c0800ac1002d38868a0800aab0060c4802a08a2aa5000050805a7a57ec001e082ebdd0000a0800a08003c700af1480204c2a4c004661488000060800269ad97e4800c038d9c0072093fd800080812e27000a1881b008115f10032388022080d493000bdc805c08000f1017b248016,
  0x31eac0148033e4c002a080099b002b20805408000ad048408808c090a5cf0000208010907e00011604144401180801237007cbc81380a599c000c080010d0999248014081622300064c800c080004905a01c801e080022d017ce0803602266c000a080bcd10034e08078080035f006210811c0800517056968807e0804a6b006224805e57da40034408157450013a882140801e4906ad1080c004f710002008029e30a2550807e08bfc770000148048080855d00e14c811e0800dff0013f8807210000972981f480440802ec10042a4800a0801e0b000ac8808408009f7004c8080062b958400020205d000340809037000588804808005cb02a13880a408002f5246650809a080026504d55c804422a4d400c65a6088002808004cf013a2880b606f734008e095610006204720c005406f48400a8088e71700001c80060801bd114991880160801c13009894800c08004c00d407946c003a,
  0x29f5800420800c5f0090e48024303fb4002453c9c40036080158f00eb0880ce0cc2cc00040804c9900a20c801e08006d3472de8804e0811baf00108c803e19ae90004c0800bcf14a078801e03c384004403478c00700831b2b000294816a08018710b73a082dc036758001c08034d3000630801a73879400220800cb90c0c1880240801a7d046d108096032cc400fc0802fe70056f480900a0112d00000c806278fa88008802476800020802b6d006004801c04182c00860803df3001fd080a802684002f825cfb0000e28829c001c0801655020ff4801e0809445000e40800c08004a3061548801a08002510331e48022080009d1e387080320c79a71000004802408001b1072254808208052eb000f00802c759988000608d4e61000014801608000b30f88b0807e08005e7004014810a0800a670084a081360806ccb00039c81340800049073e048006a7ed8000ba048fdc0024,
  0xc2b1400446704d4004c082777b00009c804a033d4000040800bb9084c488026080003d0b75d480480801a93001114801008000b30827dc80c2080011900dad881020b70d4013608000e93542888162073a3401ac08002dd047894822e0eb87000340800427100128801a0801e0b000b3c804634b34800187d6ad8004e080022dd2b61c800e08045c70040c080040883893000138801a080e56700023c81e608017a507668880460803d97013074804491f9840126166ee80244080032b89e9b0807e12975c002068e8f400183d1c44001c08f84400ba0834979000378804ab6eb8c01500801df504c3f4829a0802a83056ab080100800277015f908018070980001810a9d0001e01f8540042080a141000ab080240800251032e3880440367c000b86fc15000261871e4043808000ad031a24817406238c001e084ad3b0002b0803a527934002a,
  0x80d97900074881200227980028080c59f002d18801e080018d0268ec805a05383800300800f07027ee8807a0803c1703048480ba39964002b8080139d00ebd0802805c700000608006a300dee4808a0804f6d010da0802a02835c004a5d5218000a0802c8109e52c80080800ed105550480100d0a4c003608002818c689880020c7c01d0000048058449f040062080062f00c3508028b23680006e0425540046080b5790018d880ae080050b0925ec800828bcf4000c0804c07004d8480767caec8009608031f70019d4800c08000e3080026504010500ae0bd3d801da0800a7539387c8026a737f800640800029080003d0666c102a6045c84005a0324c000ce813fac0118080174100d6a48230080464302db3c805a01e560003a080061700270c802617f7a0005402c698002e30c6cc000e082d7630003808030353aa0007e0809a4b00121c814e08001b703bbf8808a,
  0x817d110024dc83ba080509f00380880520808df5002a54801a08000df080010d057fd10022b1e49c001a081e4550006b8802808032ed01baf8804877caa800380af826500000881da09583cf00001c81d2080353b018e108002163ec40040080005362985c80360800ae5a46d0080d202b79400064f4af0001e08032990005f480320805c3900a33080120803fd300190480348e068c00060806cfd0205088050080653f019e388034029cd0008008032c9060a90804808000e305d38080c013c00000e208006470b14a48122258d48001603ac4402d608002a16506a08042080335f015bdc8032080a1ed0044f8801c05df00002007d240007208021970069bc802407efc4000404c6d400921cbba801001c6038003209cd9c004608000b3073de8800cb125e0003020c100002a080006d0407c4c042022bd800060803bd706396c80242178fc007a080058102b4e081ec,
  0x80671f0021d080120850bbb0002ec803a055a280048082201b0002b880067f4f64010a0619e8006005e26800b208002ab1d5974802008032cf0875b4800a0c30f0001208002d708724c805008191e100037480220800943033e58809c3d28d0002a051b9401680afcbc009e080010104e6508444059128001808189050000e88030966cc8002e01afac009008016c301d45480f208003d1074e88805a0800fb300f34c8090263f7400345f69dc000e19df0001e618dbd4002a0784a00010080009d019bc0800e883f0400160801541001098804e351ad400600800be10475ec80c00800d3f04d01c800e045c80009c02b2c800ac0802b3f000b108012085798900030c8030080006b02c45480480800d8d0042cc800e040ac000640800199029f888024080183709de90806816b3200148080040f0094b0800c173c28018c064e600062,
  0x80014b035a608006080082384b5d4803c6433a4001e0802b130488a0800c080611b002dd8801e0536dc0024080832100081c802008000e909b26c800a0844bed0002d0802608043cf0034f4808eafda48018e080d2c700655c81fe1b15b002e8a2fd600010080018d15f7808006080012506870c801e0807ea7000c788042083e81300003c800208008e103af10802808019cf00c420803008001bb0c030080c0316980000238ead400048a89ac001e080031d0120d8808408000d3092e5080140807baf000488802809cf18015e03aad40120282334000462580c00b420bcbc00200803f41001064800a0efaa8000e080c6850016c4802e0800097080015d03498103b6080146b22a7bc829e085e5a7000048800ebf1f5c0016080011b34e63080200a3dcd10000108010080352d0140d0805c2b7528004e0800b290045ac808471f44401f2080166f002fb0800ac45aec003808009e331d5fc801e,
  0x3025c8002cdb8b60001e08d256500001c800a08c4acf000030802604e7340012246760001808007510067f08096d3b2a40450080164f01e70c805a0800c2f02ca50806a0800089080009505589d001e08015670076e08038080002b080005929f951000408144770001c880ce08081a7000c448064081f80d00137480720800c0b017fa08096a6aebc00724867b000420d037400740801087002bfc803a0800a130088b0800608035e7039eac800e324bf80190080094f001de8805c080a3a900ea1080186a91c0000a080446500bd0c8006080017b18bbe08036040a1c000608001250d73e880440893f290000e0800ab7f09c001818c51c01e20801d6300c428840e08188290000c4800c0800f4d005aec801c59d4bc009205517801560800ac1b8b1cc801e0800e2701b3a081b012fa4000d80731f00004080a1c300355880420800f4f02bb0c80540259ec006cda8eb400140800611080095f0029cd005e,
  0x149d18000807b398000a0801ad5004cec80844f8714009e2ae6e000768ad2fc00480803d190029ac84d60802ee706ef78800a0800b9b003bc4801e0ef44800300807d59007cc880e618e044001e080f863000100802803339000020927e6b0000148034121584001a27e1d0027c02106800180492f80004080003d2d8be08006021234003c08000ad0800101047ebd00d20800623005dd8802c70eaa0001e05944c007008011ab0089f4805009256401aa080157f04e4308238080062b0dda60816203af44006208191d700110880220ac05c001e2df3a800080912c800e48f9300003a080093500224480067eee80004e0809e95005394818c023fac005c78391c001608077b3003a0880aa786adc00b2451230011a0800139080013d0808bd001a08003b302b2b8804808006a1004538803a01a6ac006008160570000e48006,
  0x214218004e080813b00053482004072f4041eb3ba40002401f5780030080089f00571880380803d7900596880420e623400060800b65114bf8805a080dda100472c805a02c5100072080032b4d152480600436ac001608064f901ec60804808009eb4e7b30803c0803fd30004c8806c490500002408c947b00004880c008009a90142f881b2325c3c0018039f8c00402a0c840024080a85f00039c80fc08d66c002032815c00060a1618005a024ed4003404bf3c01d0080193302a52481840214d401ac059efc015608070f9011590804c111eb8000c081aa29000d2080021618b4001208001f7012f98803006587800100fcc780054038d900002080abc100152c81360807255006360808626c41c004e022e28026e0800fd92d34d4806859e0b4000cb0b864000a0800469019320805c08010f10555088070,
  0x8011c304436480200800fd3001874819c03ef34025a08071ef0115708004080040fac69988056080e9d700059c801eaee120000401d058003e2e46a4004008000672c9274807208c903d00001881d6080090500bbb481780666e4029c080017f5a784480121331c0005208002f916dafc80320831c210001e8805808001392becd8801e3fb31c00080800641002c5c8046080045d0093908006064a94001a36c3b00022085dd030000cc802602632000169e04cc004a07e620017208012c10069248302113fd800160800a99006dec800c8f7c3c003002682c0032657d90016008002a538f490818e080233300184c801605c928001402b5800030080014b07a4e08036085cfab0000f480720802e5700e030801008001df015150805617320c001808013450058c480580c23dc004e08c58d90000788002ad3f9c00580803bf501872c819408104e70009bc800a,
  0x8030b900157880b4089a171000030807e080022d035904807e0824767000078803209c1fef00001480640a1d9c005a08129b500016880a402d25003c6088420900008c804803bb2400dc080074f9ea5c48008580afc000a36b208002a0801181002d548096080035513327880060811327003dbc801e080006b0630f080920800b030053bc804c080113900210c802c102d9c002e08003cb032a00805004a420005208050470063fc8102081261900061880020db3f4001e0806f8f0103a881c0080f8dd0009d8810808006ad08009770021a90014029ec0007608007eb0cbf4c81564a7cd8000e084b44f00009480540801e3d00177480960820659000f38843044edb8007808422d10000a8800e0800ceb060f44801e08013c3002ab0800c080032917bbc880300b1ba9d000008802a0803995012f3480180811d4d000ac48004825a7401080885fc00020801ad500ce3880460bb7dc0006080132d35a2a08008060bb0000a,
  0x493d8008825ac8801e03406980018080067f0073f88008080035f0117e8801e081883300031c80660a853003120800bdd169054812ac8812800d40808dcb0005f080160a532eb00000c807808095e3002424800c03a4ac001e08002a5052920800801e53000280810c8d00048081320800b15011604802008001a5080032b05279d003008012bf00164c811e02a3c0015e05bb740208081352300039c802c035f540024258d640010087a9e70000b4800899bb94002e0800acf1be26880420800a610289ec8020080ac3900c8cc801e08076030015f8801012f8e8003c185df00164287ee800be080485b009444839e02909000840805171001918802449f42000ea05017400ba080d7150029d880060c460c002805b59c002c10084400409a9c5c000c0964d4f000024803008016eb080b8c801e171690005a16da8400ec0800fa70505248136,
  0x81280b0001bc802031ad94011808019ed0032dc842c253e8401220d02e8005e4d9ae40008080b03f007f948030083fcb5000304800a08001cf00f738805a08004c7062844801e0801ba7006d988036080019900c21c80085630ec007808009430d622c801e08169e70003708018080009d862e80803008762000604b26e0009a08008693f539481520801f5102bef88028146a1800480801949229cf8805c08016b500cf708094c0e14800200800599014a08804008044ab0005588036054864009808002dd033eec81a401d86400189044b402e6080972b001158817c653ab000460750e400b6a8a9b8002406d030014208f77d500003c8090080098912059480bc0800fa30010b4800a080b647001bc08006080d2f100282c800c08005a701665c80020807e9b000f68804202011400a01583040096080a493000be881f4080bcb7003a40802a0801ff3002134801e01e7d00054,
  0x80116f02158880a40767200528080006542db70809a08278a50006e480260800a8b0023508034080489b0041888006085fa0d000114802a08927af00007880140800251080064100bfe1000a0806c5f01fe3c806ec3dd90002205621400625dc0880078080010f080041b03d44900160234fc00300392dc0014103cc4004c071d9c005c5d4c24022e08000fb024908802a0803821002fbc803ad31a9007400802ccb09c7908010080022300f2d080021a33140016080020902730080088067d000340804a410297788068081576d001d68800a0804e05006e04801852a5a40074082bdc90001ac801e08042f1028310800a0802fdd058bcc8066080017b03219080180800047080008ba1c941004208253db0000b480200800e21002d2c8046080ab01000150808a03c8ac0044080267b00fd4c805a08005bf03d2e080340819b25000ca880120804f3f00570c805011cbc4019c08005651ecfe480080805e31004a3c81363df4400096,
  0x80c3c70001808018080031325c3b0803c080002f061c688062034684001c08249c100009c80ea4dfc5800984eb108014e0801fe702a45c837aac3fa80156858e8c01dad0e218001e2aaf9c00180804429015f5c8022080033d11ba88809c080015b0bc10080680800c6d0017f0808e0800a7f0017f4801408003370618c480040a82d5100000c800208000c1080024b127821000c2611a8002e356604000c0cbe44003e080217300164881aab332cc00340800bcf00eed480120800ffd5cc8c880664d1714010893fe3400a8a77f6c012025f404028808004a300ba6c8162107b080132081474001a2547e0001cb8c578000808b6b0d00002880224f44fc0006152c2800360800a390646d4805a0802113002c588014080388f001940807808006070028308018080031302c620804808040b10061d0806c0da1b800ea080033b1589e480e408001cd798614809a,
  0x11b0500096a2d764001a3358f000246a6438000408004e10040e080667a97fc004405357c00e8082aa9100012c825a81902800de050114002e08005b302139081dad560e4022e0807f5b000ae0804e08befab00003c801808064a3003e04806c040d64001e080097136018080060402fc00aa67186000d60ccc9c0012080028108967080680875c1300008080180805e450010d0803c0dcda800185380d8000c7bb1d000120809a7f002f54802408049630017cc80247c90f402fe080035b01ad6083ba08000a7080010f2039dd0120063d2c000608657ad00006080320800869026914800c04469c00120800eef050480801808063f50006d0802408018a70010888064080202d0069c0804a0804c3300523c801e0547f0000610162c001e0b61ba3000008807c080006b189e1080060712d4003e0802329135b78801e4479c4003408303f50006e48042,
  0x36e6e400420bdaa80012087738d00005c802a0801f7500e18080580805f57009ed0801e08063403c208008515e0310809a052e6c027605769000a2a04754001218ec88004a5a04fc000a080280302b620805a026a5400081bc16400480802c9f0020a4800c0856dc100002c801e08013433e2298801203bdec003a027060003e08311cf0007f48006080064d002b7880460340d4004808dd7400a408007134fef4c8252093d7d1000010800a080096b002b44803c0806a910157ec805a0803991000b7081fa0800239080056500ee1d0018038224005a5b0be800400803b810080288024093810001808006d901f800807e22928401d008011fb344c1481f208006f70d5e8080580359100002080074500823c80ac08eb79b00002480260801159031858805410c880001c0801e8914ad38809609f39c00da4d109800660309f4001208599290001188034,
  0x8004694976b882308b7d88000a132b1c000c08070ed00093c802a0800209033588800e15fdf40630080273500499c800c0ae7fc002208000bf08007cf01ab21000201d86c001608001a505ee9080200800907041810805e0805eb700078c800c03e1fc004438ba9c009608000b5253b58808432dca000c608f4d40028b4045c00600803f5f002b148072080dde70004e080725a3e4c00120803455007d28802a085044004808005770ebbe4800e14e928014a080050b0066ec800a08273d30001b0804a5390fc00a00811333004044804408008f941a15480549d93b403c408008bd017a6c80ce2e57a80198025bf80058100000b19ec1880184fdec8003c0fc780003005976000480800b230803d08062084ea3f0000948076085ff8f0001e080680801a87035e9081d206221400140281cc0004080179b008a5480240815ccd0013748032bea230008a,
  0xb2a0000644858380018080069d07f308805662ceac020e080035908003a90047410390110160009208000670235fc81807a995c018405e3440014081cebf0000dc801e01aef0003a24167400203f05d40046080002f29d330806e062d7c000c81b5ac00120800355005b188094031f50000e0800e8f1fb2a48066080024100e548800a05b9bc009e0800a8b002ac8808808573790000a88108080e7550007988038127af8027ccd213000224dabc4005a0930b6700001880360800e3b00c72c815c1f00a4056c080003d08000f1057e3d005408017c9000f34801055647c00180280bc0008033f7c00160a81f80038082be8001807bfb8000a080be930002dc80060beff8001a0bcf6c00040811a1f00039c8068080088337ae3c80420801931001468800442ca500078081a2c90002a0803e0c36d4007e080e101006d888028,
  0x7b082c002804284c000208004a9005908803c0803e330038c080de23b4fc001808034630307c48072080b32d00b05081cc0f4578000838a9280012cfef14002e080fb1b0004988014420560002e080026baaa30c805a236310003c22d41801220800347005e4c80b209cab005f00b4fb000060803c3503598c8040421344001a080e219000a30807608cc04002003e41400101b894c0008080032905fccc802e081556b0000a880a41e39b0004608011150092c480541028c4002a246fd8006c0386100008b03f60026408079730012b88016d72bcc00084cd9a400120800b570017488036080861700ae0480c40801d87001be48080085094500005c800c19288c00180800b6f8e170480c60991305000010803a080108754d1ac80540809aff00024c803c0809feb00491480080574dc004682cec0001205bcd4000e,
  0x80152b000c1480600cb68c016c0807e050028bc800e0800fb509266880a60812ac700063c83f60806aa30024f082641d71980086085b6a90000348004080049d01f074803c0825cc70000e4803808002c508004cd006d850034175584003e53069801203353380018b90d3800720800d690012c480100800c0b1482fc805641e3580048080691700ede8801c080011b01ab808018080297502f550801a1000071025c9c80120821623000178803c08ee80007e07f21400300803079000ee48084044f24001c08505e700020480482a42e400241800011893ab4800e0f3010001c080025903d6688006027bac001a080008b1c85d8801877f8480004080863f00a5c080960801e0b00d64480d4080bacb00236c8100080c7d500792c8384083e1ef00003c813804aff40048080082708008510024b5000e7a61b80024022d00000619597400121f1cf0000a0e9d3c002008014591ecea48078,
  0x1d5500000817a310002808030230077a0807e0549b4000e08a2a5b000068803a08002e704b92480fc08009250071dc8062080005908001b10b8a390192126b5401ba080260f0015c080306f6ba000e60800d2d00d7e480ee0f1d8800e408017b9001dd0801a080015d0daa7481960872d000020805219000cec80fc1462cc0262080017b157cb0800e79ca8c000cd8ca0c0030033a6c00520889aa900007880120b38a400360800b290024a8802a0800e2f17e6bc805008028bd02228c802208156bf000c9082fc08000c527f48880ee08045f70470f481a60800c8300137081d808005b32c520080e43df188009e0aa5dc000408129470031bc80240800cb527fdbc80260800517011aa08004080a0db0003d8800c0a95c0013e0802531076074803c0f8724001208026ef0142f88032194614001805eba4001e0802d1f0365c880305174980016080146b00423c805a1b8358000e,
  0x806a93005c6c800408092e7005d548018b6ba7c002a0899b8006808b89800401d2a280068081341d003478802a06508c00220801af30fe280811c080020b2fbd3880a806407800fc0e2d0006780801f97027c70806abb527c005a0800cf7001de8805408001d308002810719a10014080b9630002c8800c440a20007013c740001208001f71ca73c802a08009f721df08801a08001bb559e948024351b0c0004a643040096064f98000cd216800050088720001208023d5007d548040558864000816bb2400820d3338002c058c300040591d5000ae0800b0334f94481b6080099b002328804e08051a70003248056085549300004085400574c000a2da5264005802bfbc003201c358004c0802f290009f080307412d0007808001fd008b808048052dd00032bebab4002e07cbf0000208002f50091848016,
  0x2f4ff4007c5729c401d00b917950000048036aa8e2003969b675c00362235c8002e080c81d000d5c805ab81d48002008018eb000c3880160800eb75f23d4837a0290a8004c08022db0025808018080016f0582308012238fa4003821518c00040805ddd00039c80661739e8002c04fdb0005a080033708007f7005c2d004c08194e30002348032681ca000e2154884009822976c0010d90c5c001803dcec001e0289e00030080008305cd00805c053b48000c0800ac1001eb08018080135d01e800806003fa400036080f0bb00133c817e0208c8076e0801327046ecc80145f2bdc00124c0630000a09423c0026049bd000400351300056024a1c000a08001f3023c10804a080021dcc4fcc8016221670002c08041330005d8800603db4c0030681374006c039904001608056b10035288062,
  0x988fc006a046f08015008007570068e880fecc10540006169a0003d00800089021a20801208056e70125948006080862100051080300aebd000080801253000dc0803ca831a8000408006f7006fc0801e0807aa5000d44803008027ef0163ec8020182d040108b6eccc0054080024b00c95c825e03799000281904a00002080045505620c800a0fc0a8001e1dbd3401ac0807c07001ccc80160804513019cf8806c080247d08ea70801e1646c4002002920c00660800ad939a65880ac080041b092eb0828e082395f00011482a2080758b000790801e0b8904007e08001e70df5b8800c08420470000a0807802d19000280806fbb0005a081880800b2d0056f0801c1603c800140812521000550804e05dc44000a08634000180806e290164d0806601cc5c001e080307900dba8800e3fbfcc0066085c2b10000a08052080001f1e822c810257091800aa,
  0x5da88006406de0000d240a3f4003c0800e95125b5c802a37ff5000a80213c0005c080188f0ee0e8801e087ea91000064800c2435e40016b31be8001e09b7b4008c3cc004004208089450041f0813008004bd18bd3080560802ba30605a480ac08008dbbdb364814c08001bb00d724838e083594b0000a881460800199008e948048080b8eb00665c806c0bc69c01f22ba1400046438f54003e08bbcdb0000288016080103d00834c8030316dac00c613caa000060800b6500294c8006080015b079068801e08027b300fd5c802c184c04005a106dc0001008013ff39fc6081766f9b14005a0805897001d0080040800727511bd88018080383505d858803207945c002e08013c30036788234080acaf000c60801e4b849c006e0805f3502a368801c08006bb007710801e080075500837c809e01b3e800880800313005cb8800608128e300111c800c04ae2c0014,
  0x8005096dd900800608023f3011134801c0452340078080406d0281c48006080058100324080320802c3500f52480361253b000400800a853d5e1080484719600320080007fc6a7e0807608000f1ba95f4803c085511b0001ec80020802b55001408802e0c44dc007208007eb01ae38805a0d3ac4002c0801105000fc48046493da0008608a6f2d00003480be0ed3180152092d1a7000014811a2c6600011e0800bb909f9548096057f4800d223deac00740802485002144801e309e300064143148007408031c3006fe08022c3975c00ea797f280084b5d1000044083264b000098806a0ca1f4003808224870003ac804e0800623002e888220081160300010880ce727cb400700801aad0de60c80680bcc5ab00000480a601d4c000020800d03001e0480243bcd6403940800dc702382c8006080121d008ac0800e0805d1300f07480280806f8300456c8074080011b06110c8012,
  0x805c890121b881440329e00016081969700029480300b295c002404baa400240249b4004a08231250001d08078a9b400009483f4a800120800137080013900cc9d0008080254f0198dc804629a2580006082f2810001ec8030414cb4000c036f0c000e640018001061b9d8001808024bb002ef88020084798f0000c88040020cb800061e80ac002a219a98008a080283f0008348044306014016c63a5e401ac080e3c500015483340800a6f00a26c80e01cad94000a08007c304c80080c604400400660800dc942967880260620b401b40802b6d0402b4800e08162c70002d8801c08004b1203fa0806838cd1000220800fd1007d4c80360800517015ba08030080033b004740804e080002f100ee4800e1585180078189e98000c08002ab25f6008036080016702abec805a02042002d001d44003c00801faf059a408052055794000e,
  0x345aac000a08049b5037908800e021bb40016082559d0000908036772fd4003608002a1093d98801a33c824000408007c9003fe4802a08022910755e8809cbe113000180805179000360802c080189b00437880cc08008690031f080480800a4901e920801e039f4c001ed332c8010c08004fd6e4cf083300800b8d00a350822872ace00294a9300800020808f99001ba480a20843093000070801e8be3dc006408004b13a7454801808becc0068087015300002c80060819b2f00022080040e2788006e09959a300001c8034080732100519c804a081872100070080c4080353b0094f880303c2b6800200813d2f0002988006080bfd500097480344175f4006e02c78800060800eb755fe6480488d271400b2b0d4c800140848cd90001a0802a08008c3001d2480545bd2e4007805ccfc026a05b760007e87c3ac002e08001370d5ca880420803b530007bc83ce,
  0x8001a500de308014081972f000de88102075d0c00e218dd40031a0800a310067cc837008020e7053814800c41ca6c00680529e4000a08008f5002eb08024081ad71000438803208000290c22cc80542068dc001808009fd04770480709fbe74001e104370001e085bde90001a4804a473440002823f13000080800595392960803008002f5051b808028080001108000bf3ad4f101ca0816da7000f9480060b0a10000a080b2c3001044804ea45aa00020d491e000100800b11002580805a02d99c000e48b71000540803b89055108806a77e0ec003609b7181000018803c08006d300c0f08038080548f0009a080ba080080f05f3d4862258ca2800900800be1008b6880261d512c00420b0fe7d0000088004cd5e7000261451cc00160800089080010132a5e9003ca27140001401f23800423aed84005296e970001211843400561912a000ea,
  0x1573140026081ff8004603567c00b004d2dc002e080403f00336081b208002574e91dc80cc1305d400b208008830a26c0800e080247f00ea2c803a14ecb0002a0814d370000cc8044080b755004c3c802808004b10233f4808cafbb8400520809311000468801208002bd098b8c806270b520000a08001d30521348086185a4000185643b0007e07bf4c00642db034005001e0bc00d00800be9070e0c81220807d450018c882aa058d4c0302080e8eb0006d0805808004bd06534080b0080010d0160a08018081102d0008b0800a08011fb157e248030095fc4001208001e703c978800c041a0000b60208f400820801c5504f6b0811a3011c400061185f0002c3be70800820203340008047ce4003008004690051f48036081b13300015880361fc99c007e0811ba9000cb0804208beccf0000148064086b62900021c801201bb400048,
  0x80467901107c8056347ae00006119464006c04918400160800061046230800e080092500388c8018da2acc006608005fb50df9880fc080006507d74080460bd24c0146224c98011a0801bf7049da480760800257080042501abc9008c08019fd0025908046080d88f000204806e0e2058004c8352f0000e1336e4042a839b80002c02b46800240690e0002e041154003608005270030a8801e08011a701df0480140808483006cec8022063b10005408000c7af03388012021a5c004a080229d03dc30802208001eb02cd3c805005d6f40070080927d002544800208010690068c8803008496270001b880cc072a700198d48ba0010c16186800e6080011b080015b00e27d00b8c2271c00ba9b40d80044080a153007af0803654cf4c0028080490d00072c81348f0c14004608000c7029220822a1b3f34019005a0fc0012081270d001bd8802a,
  0x51ff8c002a080147120a5f8801c0de690000c3992e800180858c9d0000a880720816b0d00054c801a1dec30005a0800dc913ad2c8024482f7400120802a2f013c1080780a180000a0081045d004bc083fe080392f076b748022080074f0b778080260c1f3c006c0935440058080079f08f0dc802a083b5df000618806264194400a608013df036888836208018a70153ec80460800fb322279880200b135800060802335007f548006080037700fe20806a8c49fc00720287b8001a38cb4c005808007eb0a9e3c8018146de400060418c800c220a154002407a27c000405a804005080adfc001e0a5e043000008803a176c7c002608000ef14acb8801601ae8c031e03189002520800b11015fb480d8080276b0dea2c80de0801efd08aa2080b40802897085638800e08004a90171048006ab65300028074400001808005db0304508162,
  0x808af1003904800a082aeed000120803808150b9000410802202553c000e10181000ac081103b000e8880860805435003e8c8042080152907a0f880760801e6d0821ac80f63a3e900288080085fc56c408188087d900010080029308002c500da71005a12a944002608e3ffb00007080dc530ce801dc1006a00010080003d052f8080a205133c000c080006b080017506d79500080633340156449a38008847a978001e080758b000a14803c087e3c500003c8032cd5140001e08222df000514807c08004ff0a29b48056392ba0003c387368023a0804b6d02047c8166db07380024080139d0103208044080022d1582888010140fb800a249f1c4003c0a8da40044080100f00625480225fb2300074431df8001e480cd4023e0800fb508f1308182081961b0025dc811e40473001aa07d3ac001408034f100e204800ad19340004e0a96a40014,
  0x2578c009c105ecc002e0800617002c88803c080010d0882c080720802fa5000da4804e62e14000380aebb0002439437800641473c000ce29822c013e080015b0192688258080125f014048801e0a9264007c041ae4004e042f18005408010790d80008006086eb2d00003c8026a0350800040803e8702f8e0801408008a5003c8880100596e8002c080008909af00806c08007791816b88046080169300e04c806608005f3005790801203134400300802ecd0065dc8456080f6eb000120806008037750004e0800808006cd0056b0801e83f30c00b20800823011fd0801408000f10cee288004081239d0003008026084e0f10000d480123a237000340fdd28004e080016108001e702f97d000208051350070b8802e08036e9004cd4802a1f4e380018080007f25bbb8827e779b0401687d4224007e0800065116fe08052080052f004344806288077800340804fbb01d790800e,
  0x80107904a95c803c08b6e61000014803c17f17400040800f6736a47c807e08002b37af490804a466b1400c40894cc020c0547b4009408000f10b6bec83a21fbab000420817ed9000264803c0800a7b053fc4800608009a900b98880740826bc7000be0802a080a463000164806022e02c00106f1584008a0801e1702d1388002085b9cf000044800a84ed00005404381800b008004ff01124880286f163800b4cecdc000565cb714006c2a587c000ca372e40090030284008802d834021243a3f000e40802911009878809c741b900300080783d0054708006080153d0462c4804c0800cf10d0cec801e01eed000a435d2080024089bb1b000020806a21645c003608008590021608008080545f0242f0801008c4099000030806608000b30574a4801405ef9c009a04075800180818f73000df8805a080503f0010ec80320800035073900805a,
  0x5c8bc015c0803ea1005124810e0808717010a588012963ad404326ef160006c02afd800022913440030080606b002384804e05cff8000c23a8b0008e6f15fc002c2cb3e40126332210001208024790018ec801208007276a986880180800ddb0215688010081568b0002b880fe0cfa0c003c0416fc008408001150126648018d2ea5c002409037c006008091bb009b8c8016a035d8022e08692930000b4803e626d20003010a2c00036c66154002208003050077d08024080319f0015a880141acc20006a47007c00900800a3100f24c82064062e00244429eb8003c08034190022208014081c70b0015e880160802c93000594800e08042730058d08042082349b00020c80102ed664007208071d1000498806814b3180060250ca801a20a4251f00000c801a0f11e0000c08041bd001478801208001150e3b9480c0,
  0x8005f3569a1480047cda24002c0801e01080adc802e08010f31358e8803c0920bef00003080148261780058080a6cf009eb880200802033027a58808a10000b5023ffc804e08014d50058e8807c080061f004cb08012080393d001d3480142a3ac4001c124fbc01260ba7e0008c080018d136f1882ca086a0b100007480960a4ab803121a4a1c033c0824e0b00031c8012085b7710000c8801608000df1cad9c802472ddf4002a0800067080014b0407410014356b78000a0ab57c002a0844ea9000150801e08026cb00069c804e0863325000078807808005cba051688050069118002808027550026e8804808018490a2b58807e0804b650021cc802a080005908001330df5490002080135d172c24806c0800821058ffc814a9c777800de226d24001c080e0030013ec800832104c00a6080bd67004458807e58ac6401b23fa1c800060251d4004004d9dc00262d4fa000469d46c4000c,
  0x361bf00008120b00000c043e28001e08bc40100002c802808000a33c822c800e78eb4000a00585000090080004705d0608026080085d6f70ac8004083d679000054800e08034370005b080180334400006080e04004208004818171f08006080c03b00026c802208003fd023d608032083c90700005c8042081be65000118800a14eefc00320df700041a31108c018601f040000c0800089120998809c095c08b0000108024996ea8002e64e45c001805c844006c07c62c01a40398ac002008006550d093c802e0800de5057c60800e0800a21007444803c9e150c003a08004cd07a2c88032081745f0005cc802e08000ef34d478800c044700002c0809a4b00cc28805e0802b4b000f6c84b04424f402fc0819bdd000ee4803408016db121a1c802c098344002a09088000040805003001038800e03a154007e0802bf90007608004046068007a,
  0x80020b0287fc800a0800949361a40809e0287bc00040a0f46700000c800e2895e0003472b988000e18994c00ee080007f080008b0c7f810056dbf85400180fb44c001008003350482f48054080281f07ed2c8012081bc77001ba8800ecb9f14000a08000251e9e28801a080a229004c04807c0449c4009c0a2bac00500803e1d000f64801e08008f50125488076a3d484002401be64001a650fe0019c0840f43000318823008002f50ebdc8807e06ad4401ba06d8a800206e3d28006c08004070062c080ac0473e80062080083f01093c8030084aa4d00019480341a061c002020f294003c08001190208e4802e45100800840f834000320801697038c5c801220c28800d8080259f0105f8800a080124100104480a80803373000aa482d0157014019808009f7145f8c830c2cabdc012c08000fb0e6154802608001af10e0e8802408058f90039b080a0,
  0x8002810fe874804e08000a7080013723593900323148cc00ae080684500045880e20802bbd02fae4802601ca680004053820000c080015b041688803634785c002c08020890319cc805a4e91d000100800a1f00e1308006080bce100260480e608156470002988094080004908000c704b1b1016403d41800a2080092505da34803a202410000c39e92800780806ae700a1b8801408818000823a7f64001e0551400068070c7004e670129c004808065530013c4817a1583600018080ef27000110808808002390e0520802a41fc1c000c0727740006080080f016818810a01b5740036080088300e73880103b0c880036080f281000984801a08014210148d8804005fd78007408001cf074bc0800a0800c8900375c804e723150006602c5a4000666eec80012080006103a6d4801e307698004208003a1080060700aa05030208015671e2e7082380800b6f045ea082c6,
  0xaf77240032041b90001e08006532389e480180e854c00542851fc005e080062b034140803e44480c01c68ef8d8000e087713d0000bc802e02d9c0000e0800b3f01e904800a0800a7f303c908014110e48006608465f7000034804006a35c002008039a10228bc8294080c4f100256c80ea1ff760032a028dbc009a08181f10000a8800c080044948a440803008003014ed02080488f9850000c1f1778003e08010fd09721c80461b9ed00012080020b50c61c8066080010f080013d1f53c1004e0801ea100e61c80300800e0927fd44814a133ad000aa0800eb900c454805e0800ceb014b20801408007090031b880182af1a80078080044f016ad88018080026900b8a8800a08037f30012548062b6e8b000540805071019e58827401ee4004a639125c002408036bb028624800a082b1690005e8803c031860006808000e314ec10802e08012b90017f4803c01e9cc0054,
  0x8033f1047e08802403fa200050080013900fdc084da08001370a7554821c0212a4001c0802afb003bc4801808bc20d000054800621c1e0000e0e314c006a118f50021e071954001e084430f0000b880064d3f0c000c0804adb0420f48016026658003c08000df0b1c3080600800e7d00a290809c0806e7b0004988014083a9150006d0805a0803d21007244804c0806f6500021c8018080002b12cb4c801e224118004a08024bb00870480040800fd1022dc4804e6cc1e0002a08f21e50000248044a205e4009408002c50d65b480026fe8e8000403b910001e05361c001e536f28011c087a84500002084a81a199000140800125080068500d8b9005a0721dc00e809deca900000c80621000029800020802208b578100006c80320800f67365a58805a0828d350000d4810c085ab0f00009c80a80801f6707f224804a08146690002c8801002b278000c0922b3f00003080240802c230006d8802a,
  0x718914017486c7b400f609c3f000140941a80054026960009c2a9ae8000c0fea10003408000670398e88020080078003a038f4c00740809aff00859480160800af13e346080a46de3580012080f3590003948010080166d00788480f20a9c900034084d61d000228800c081604f0001b0800e161c9c00060a05e8006a080008308000fb1426d5003208cff0004e0801d410051ac803617d7b80042444afc0024084decf0000c4807e08000c7050f008046080047f03d02c82e806a56c0464020eb4019c074e8c00300fd38c0048a55ba40018080163900ba24802c086047b00002c804c0803f9100b15480260800335036f6880060bf8ac000c080179b07f06c808e08001510effe880b608020690299ec800608009ef0252b080160800ce50047ac80026336a0000408007bb6ad988803e0801105006f7c8066049870000c08001150166288028,
  0x639b7c00500bf63c003008042970339dc8028045eac009e05fbc0004008017b300c240803c08009fd007b18812288b11c0034080bcb9003ef480420800577004128801208d4e8700008480320939d41000010800a083e7cb0000548002080788b00a43880040b6eb000060af6a4000208000e5052160808e0835ee10001148036714708001ab9a59c00645901fc077608132f70014b081f80804859044e0080040214c80006099123d000024807e08001df02c3108018100000bceab408002080007f02515c8012370be8000c08016bd21cc80802a08155290019c480280807bb30037748006080051180de1080382a17e0003602b1cc0016080069d00a66880120a5a2c000262836000f0080010f09fec0805808040f7000390802a897dbc002607def000220802029152d3c80b40803f0d014e8c80f61543c8006e0800167013a0c802e080041b004860845e080257306c96480d0,
  0x45d8a800320815c41000cac811290cc90002c28c5c8000c08011270a70008006216a24000a08005030050a080e608006cd24cfd48016046338005a08001f300d7f4852418d264002a08010fd19d9a88048080159724f448804208022e5027d3c8016080004f080006114abb9004e24027c001a0851ef90000e8807e0de724003a01ed08020a0974dc00cc080de1900105c802608009710d7720801676d76c0054080050b164d0c8002647288001e08000bf1f822c802a080009d0e9df8804808ae38004295509c00046f2d6c00260243700058b05860007a08330c10002a4807008001c1060114801a0800fa30021e8802a080b50f002894802e571a28004208000ef08001b704368d001a080025f42a9f08036086d31b00010c80e23cf000005a1654a403960ae360005c0800cbb011a08800c080045d01c79080a20800337027854829a100001108000c15e74c90084319c900082,
  0x807f3d0002ec81a4080bb6d000cc480428908f0003008023ad11a410834208012b32fe0e4803a4f6578006e08033830024a480040801feb007c44804208001eb424410809602a1d400900823f99000a2c8044080028d006d84801c080052f6535748014056edc002208240ad0000d88032103b1c000604fee8003408002a508a6008012080013d02d924801e08000492e9e6080020f4a6c003a01a1a800320928c4003c7de1b4000408008c3005a0c809c08022ed08a4bc803055fc14000c08386db00029480aa08009a9011e40808215bbd4001e080005902940080480802b130234f081381a6700057202cedc00400801a69000e7c80060800241080064900d0510056054694001226f9c0005808004a3ab6b70800201f2040060080103d12c1e48106080189d061bc0806c08009e3335328818c0f71d0001408006550070d8801208bb11d00007c80880802b7b003ec4801a080c4730016c08064,
  0x891871000110801e04799c006a080002f059400801a080cd3f006af4809a080eb3f00022880620c409c01d408189dd00044c835e080008b01af70800c0217f8000615f6e4001e0f84300008c1c700004608000d301b0b4801e6cbd78001e0a4dc2500000c800e0800a1300662080100800d0f0018c080b6145a3c006c08006f702879c80ba0802b4f00905881d4080018d1ec32080880af530017608070a500058480340a8faa700000c801a080033700f898800a0802ea3004bb4803c03d0a400300802429002acc82783e4554000a9c41b8006608004d521df14815c55cd640050080010d080055702d245005403cbfc000408019b50c1524801e0d849800543a87e0002409b9e801d608000b51fef44817e0681f00020080535d0005b080120803ea1000d0c802a04fc58004c080a18d0016e0802402e7b80024b27af0004ada371c007208033eb017848807e,
  0x8000c102fba0800a08003a127c27c80b033f6bc001c031dac00501ad214003408014e723420480e608008ef053a2081ea0800043037dac808608000d325d18080605ed440008423c07800424edb34015605f8e8010202151400dc08091f100318c81760800c31a3a32080780715300084080808f011ac8800a302acc004208381950000f08008cedac00004080012508002c50348a900128cf94c003051c5f4001e7fc0c8001e02c1cc009c02d204001e254f28020c093cae3000010820e080d9d300066c80fe0803bad000c68801608001d30821f4801e08149e90000f08008029260001e0c8ad40006034778004c070bc0005a28538401d0080044900b26c80242d0f64002a0803dab0008308028d97d000006080043f003f6c80181498ec003008001e700c6fc806806c76c01c8080f08f00035c811202bfe00068,
  0xa672f900000881c804b7b8038e080035b0061748072022ab8001210000a704f704803608094c3000228804e080009d08004e103af150012c5e068000c08005c94248008012806a2400260803749007bd080100800fa1002bb0802408007ebd722d8801e2d57e4000c9baf54003c068094005608829430000d082820800101080025101db3d003c0800f4d29fe6480340814aad00044480300a91dc002a19b3a80042098d6c00d2080095f0039f0800e080098500a54c801c0802275000744800876f8c4002a0802881001a18805e08056d5031f8c80180c8f94007a0800e8702f69880302405c800480800d2b255d78800c0810f57001b70827c06b4e802080805fa1002dd880200802e250ab298800a0800aa90a26fc801e08008db00589880540882009000150807e080001f091b5481da3b29e0003220a4640082043218000608eb30f00003c80546556a4001818408c00020e17300018,
  0x8018710565388032a41cac005208000ad08002dd03a201000e179914006401a46c0042b029f8002a0db174002486f8ec00ae747f6000f2088dc7d00011c819608052e50011d08018396ba0004a086ba9d00007c80180800859001c3c8082083eddf000138801403cd10000c0801c45003b188010074ce80036080da3f0003cc809c080c697000b04805c14b8a40006238bd000040800e95009468803808003f1acb7d8800a1c2ccc003e0800727051d8885580803e2f000a48819ca8be2000140867b8b000208800c0803ebf001120827c088441f000088800a08000e5029244802c107d8c001037f1dc00360802615057b1080060800e9b0ea12c805a08009c702253080480800443d2f960801201aab4001a0c8e78008a080334100055c803ab2548000200a19c0000c08000c70800761018aa9004c392d3000300806fb500021080504cb5f0005269648c007a,
  0x800a6f006be080960801df900149c81200800761125ad4803a031140001a08012470122a481b404bdd400e40831663000234803804aabc005802dbc4006ede0460002a16d2c401bc080179f00a96c843c08112b10001bc8030238e6c000e08058c701ee20800439fb58000e042f94002e35922000667208940032022150004e082fbd30009a4809c08005810800665002bdd00580815e59001224802a0805b3d0004f88068170a68000a08000fb169314804208a0a9f000030803c085397500013880860801ae300119c81080816813000a5480c608000a3028550800c0800aab03f748806a08002a567a2a4805401bb64008c026e4c00700800443008964805a53b350005a030f6c001e0801951000ae08006080006b0800115ba3f9d0072187350006e08002c5005cb480101355c4000e084f7a10000388082cf956400320a2303d00001082940859e9f00003881de080028d0455048042,
  0x809133000c608042100018d0a80fc82ba0803901001198800420532000420802abb02ab1c80ec054c14025e051478020a0800cf792a6c4824c01f7840036082d9f70003b08010c71370005a08010b1001824802608057ef004ff0800a08024cb0008f4804801b6fc0048080146f001c74803c01ead4003c1f73340026082e9a90000a080180f0b300028080032b13a9a0802608006a1d49adc80460800acfa19bf8803e05687c0022b1ffd8001e0812be3000594802c1a257400c40981b8500002482ac0302c4000236a130006a62073c001e445d40004808001373a6170808c08001fd030cb8829e0801181006ce482040814be700117c802a1d6a0000084e0190004c080187f0046f88026023b3c002823c0ac00dad9b36800120800a9f0b0bfc800c2965e4006408011450109148044080063d092adc801e08008274b70c08088080158f011d308008,
  0x800c6105bf14801206c318001208012c10c9e04805c084234100051481663a68f000c208013272c461c811802cfac01ca0822b89000f2880400800e9b010098801401abc0004008027ef002f40802a138a44000e5b8730005e080150500eebc803c087ae750000548060080211300185480140803103023234803a08007f70312c08042c75624007abcd33800a0082687f0007f8812e080068302912c81320802da1014c18857a080048b003ad4801e080316100a7588020081d9cb0001a8801c080dcb50001e080260800f29002a8c80105cc46c00740800c0b02cc2c807808003d706ae1480643bd6fc00180800a8b06801c80080804847002edc803c01b19c00b2025e180098080089b05cc78806006cb78000c08205b5000230800c19ad08001028dbf8002a080003d08000df06e0650036080ecad001b78803c222480003c3f5ec80030080079f002628800601ee04003608006fb0206108048,
  0xae03800280801d870e2248800c0800cc7310f5080300806c310022b080c8402d60003405fdd8009e3d7584020a080004908000f10443c9044408019310483e080120bed83f0000048222080176304214880a688572c00360cd680004208029d503606c8024080010f00d23c80540819dab00054c8006080002b080017f07350100180260d000183394e0000e087b23900002c801608001f7115fc880ba9085bc00900800e950152c480080b0cbc000c5945e4001c080064700c0fc80200801c8b00e13480767f18f8003c118bc0001e0803fd301419c802a080026b053a90801a178694009a08003b90065288012080045d003d5c801a080072701c7b0802e08003b30224c48012080020b080069d00f9f1003208c272300001c801e120cd0001c0e47c8001e2a7e0c0018a197b4003c081c231000d2c802442192c00200eb2ac00460800f2504c7a0801228143c00ae0755a00012,
  0x78eb80005a056634003208029f30007d8807e08013bb04e2748298a0956c014608000a701a9b082ce0801d8905063480420ed270006608007c91040648096080c24b002aa8803c08005ab38a360804401b18800720811c1d00010c80341447ec001208030a901da18800c0800a6f024390800e52d05c000a0803a4b000ba0802a0800de5051b1c80480bc7240012080c2800860543140064080692f006f3c8038056eb400c0080009d0285bc8016080470f00220882a8ba53080004083b21500009086320801a69004d14807c082dc4f00006c800c0813e6d0008ac8066080201d01755080121681a400327b1c1800400880f8009e958d6c00280800d4f5018dc803e080e41700254080121fd2dc004e46a780000a375a140062042c28002a080002508000d32810a5002a0800209014900800628d344000a0887a000540801c730244f8806008113ab0019988020,
  0x221fa40046070950022208012cd02a3cc81aa08024f710867883360800e6b00266480c0080abf5000174804e08027550b79f080260803b3900094c80640f50640012080025908006fb00b269003207b814001009456c001e06b118008c080074f02af20804e08002e72b732c800c089bca50000ac801820fdec0004080366b0054b4812e05eac8006002c308001c080b051007860803c0259f800740800239017740804e01c384006c0bec1c00124cbb68001e08032ed00056c802a02f968031608001010b124c806e08001a30241d08048082966f000080807008001cd0091e080803355a00160081c35b000120821c321f78018c0800047080015d054e71000e0d198c001808132970001c4800a2aa290003834b1c0006a04ea5c003e414b3000060807a570002d480460805f35000c48802a08f0dc700003c80680892a7f000074802208cf76d00003080380c70000040,
  0x3d1afc00142bfbbc004e0340a8000401ddf000900800185055110802a0803ae1003ffc80200730c400161ecc900038296620003a341e8c000e080003b057cd0803408007f790c76880240805a010005a0802608006a318935c8084080098f006004802244b39800a8082a580020021118025e08003a10062d485d608002812067b0807808035d500376080120800241094acc8064080c7bd0004d4802a148aa0000801a570006a080e8ed000a448002080058f004858809a01ed440018cc7bcc001e02770800060802b990107f48012080fe7b000dc8803803c9b8002e0800d690f591c8044080bcb700980c808e01fe4800920810399001414803a334da0001e1f473c007e08176ad000738800e1524340064162f0c00869c94180034080475d009090801a08027af030854801608006df04797080306f38d00054080044f01c8788086,
  0x156bdc009c08381790004ec82120800da3008f98822642866404fa080034700a498804015c888001e05d5dc003c0fe64c002401f134000808008e1268b8c806a082ff570001088024080038b01f8c080542a3228002a84957c0020081381d0004e4803004496c0066061a7800240800313ac39f0802208021e90196bc800c650a9c0036710ec8000208000a708000bf2b4d8d002a080204d0206f08078080043f07ef808064840588001a7384fc0010a31d84002c80578400cca64be4015003fb3c00ae081cd4d0001d8804808001fd00c928807208008c3006f1c861e083593b000088804003f108001e08127210000fc808c09d50e500001c80043074f4004408000b301480c800479266c00ba1ac0e8002a080cb9f000174802414013c00d803a22400cc4354d4006e08012d1021e18800abf1d5c00660ebc080066,
  0x7fc80c00e602f108003c0800a67001dc0801004f860009c18e9b8002606a12c002808007db3c1b5480080260d4002a0800fa7006cf8801c08001d3080024102cf110030028530002a08007f777d7ec803c080032b035b74802c168cac00104e4bfc001208002830141788078080aee50042788048080009504d32880f8156458007008005a70800607004f390050029d38019e0800b2d001bd486e40801849052f54800a0210600018080662900099080204ee050004008000b508004270250b1003e5daf84003a02eb000018080a56100387080200581f0001ec50c3c002208005bf00ced080540812497000b58801e164c64003c01a3f40002075730000a179a3c00aa08074dd01a8b8800a080033d0175148030080006d0c983480120269d0000e104c2c00ea08a5af9000040800c080260505caf8800c0a605f3000010803a0804a0300f2948072080035b2bccc8805a,
  0x18dad002662fe7e4000a08001510ae5708012080078b0e0604800617f9a0000c080044332b24880140800e4b003160801e60e30c0016633c780078c75a9800a808004696e8cc880d408015432ee470835e080010d018edc80060800c6d01bdc88080c9881800340804d950027608020080125308456080a80216b000343d3d28003836e52800060804f75028b34806c28bca4001208000890800097184611000c20f45800ca03443400aa080010101be5081fe0801c09000be480c41500cc003e0800047080007f174951003a17b59c006208004b10048b88054084250004c1a3148000c0800f7f1757a0808608028670778cc805411825c002e08002390fe610804208b0f470000b48018978b1c001202704800125f0c1c000c08001750dbce48038080087100833c802a080009d0187b88016082d7630002c4803e08061790010d082040802a4f001c4883f04134380112,
  0x80e7c5003bbc800421e46c003e0807beb000aa0808a08003d102099c8106080049d0052808062080823f00bf24800408028970199d4803007d1cc00320d86d0007c4b892807380800463006678815e13e66400060664c0000c024428000408007b5047a608006081aebd00047480fe2b03a8001c170a60000221c91c00360804801003950801e0e9b0c000c01fd240052080109d2576e880600969a800e00717e8006a091404001e08000ef046458806e0801d2105aed4800c081763900152c8046080384b00a48880620e092c005408063430003dc806418b46c0092080153d0a835081c60ab7bc0020a4c8dc0054080a6bb002a4c82b808461f300007c8096d0ee8000be0802e0300543c801a0800647012430801e116804001c08185ff001ee4803208de68002a04dc24009608847800b25793b400840803571005604810e,
  0x3ed8c003a7a598000ae0800287051f6c80deb9dbb800e6092d34003008359ed0000f48552080224f0f23f880a808061ff009638801285f354000a080279506b850800c1122d8000c9dcb600060023460002a2195340006107f40000608002690802448080d93c0c007002aad400540801e0100a50c802a0801c0902d528805a080a4630029f480a40808c890023a48036080061101a39080640803095072a688002080023986f7f480520804307000900808008009eb04ba00810c08207af0000d880b003e5b805bc08bb829000030800c0818d73000d38804a080141b0f2884802e756d38001a29539c00e80685a40030088c90900003c803204d440005e082acad0001bc800e08004491b243880a0b60ef8006808044d70014f8801e081328f00394c800608075d900bc30805203de3c00480801da70085ec8002080bb5b0016888006227c5c001c151a7c0038,
  0x83c60d00026c80a2080015b08001a504347900e40800f250f7e40839c08059e3002e5880f40806085000360802c135cf80012081209b000adc800a0802c23070ad080148e0288001c08023dd02b830800c08046430156a8803614dce40044080048b005d948030080146b04054c80b40802ee70064dc808e08000fb156540802a081841300185481320800685009c18810810002770166f8804a08003b915718c80f61006e80120080e197001588804cbe896000240cb7d8000e08019fd00097c800408002ab0d31c480120806d25000690813808015970029a0863c080552700436880321dc5dc00400815c13002c948026080303b087fc88004a69350000e0809bbd00416c804608051710329b8803e2b00fc003608080c90005e0808204f62c009002865c0056082277d0007f0802408002e3873ea880700800eb70059e8814603c454004204e1b8002808025cd029088801a3ae01c0054539fcc003c0803bff02cd648060,
  0x80002f08000e3b07c15401e070d50002a0802cb3001d1485ec0854a4b0001148024083fe7d00024c80060800b571d8710805c080011901b778800c080189b1b1b20804e0db50c002411056400042ca7d4007e02512800d41922b000365c9e84001e080048b00ac488022080065300c9e4808c08076b500092c802e02f8b000620bc61eb000004810c080944b000924805a03a020003c0807c310037c880aa1553ec023a0803d850047e0812408011f500cf18805a125cc401fa0807673005450808e3134f400c203e6f002700820929000d3080168b37c4004a0f8450002203b7fc004202cb380030838f0800380425d8001e0806be10002a4806a166068003c0802221014f70803608001eb0243b480f208000e5084800802203ff54000608001b1080021d00b4f10014085c2c70000c8805e0800cc7003a8c81b249ca48005a085853d00007c817208012b9054f308002,
  0xc0cd8001201b29403c286be10029e0800469c01df4829c04792c00184cd5dc001e0dc49000161c0a4c00600800599048fe480300801391010e9c803801b2bc003a0242400026085943b00008c80a008016d3000bf480180800ad96573b4801208d9441000060800808010870122f0803c080335b00881880a00800463010428800808006a312f4b880180ab8a8001286db0c001621af68000c0800d8d0043b0805008f460d000010809603c52c0040066bc40248080081500496c8094a6b24c0212cf1ef8002826a6d8000e70c1840022080029509c7f880720809f610007ec80c008010af222834806e080092b031c58801c50f760007408006fd0066b881ae01c614002a060b5800b4080b807004ce0804a03ca0c001c09864c0020d8727c0040080586d00066c803e0805395000ed8807206a72c0022098e500002,
  0x83052d000198801e27a3ec0012080050900df988054031320000608007b5090024804e080195b001788800c080023b080060d008ca1000e0e26c4002e084d893000078805057fc88000c08cc5d700007080ee08348790001a482ca0803ae5000540801224270c03b60918567000010801008038ff003450805a0800b2d08deac8096080183502e650802008007db006950800a08000e3080074f014515003603df50000e080cd4900474480fa08006650a12e080b40800329248058806e0802eeb00205c801620000057eaa10800808180ef0000e0800a080089b65df3c80500800ed10018348066026de0003c080cdc1000e38805a0829b15000064819c080044f14e4f480d42c0264009a01d5e0001a6f4984001008004d500ea9c8012080045503a7e880140800e7d012f80803c0801a051843d8800c1f6850006608002bd00a33c801c080f0e300021c80f008001d307380c80620805aef001d6880468f75f4003e9eb4c000160806521002754804e,
  0x1bd6bc004e182568026c08091bd0008c08018080836f0008f0800a0803001017b2c808c0800593009c7480280801b4700c174801e0b5b180024a8c0f0006e0806899015f0480300800e1d03661c80240224b4001e080317f002fb0804c711ee8009e0800f25001dd4800608014e300227080248c9df8000a10f7ac004a08016d3085d80800408001cd0800239018bb90060080146f002bc8801e08007ed28cb3c82060800e57005c50812c2fa5c8038408001cd0b3b9080a8063ec0001e3f3e14001c08084950144b48024029bd4000842266c008808496c30001d480187c5cb400da064a000028080ff8f0000f080c20252a401980897247000034800c0802ccb02fa8c8010392664001e081a0a5000348800c080025f335010801202cde4002a3297a8007805f268001208001151634c4803c0800989003f0c800e09f51f9000010806094bbf0000c0830c7f0006c88028,
  0x8001af080033d04c00500541f117c01d22000005d7ffa08258080038b08004090087f100142775b8004e37b19c000402436c002008006d308fdd480241688fc001812e23c0012025028000a080493700089480ba28374000de080009d02790c806211aa4000be4bd8e403a402ae540058081911100093c806821f86c001c080257310b4a4800e0445780004080037328bd20802c06d1f800120801eef00157c80046460bc003208008a5001c18810c08298ff00036080e408003f52895d8811c0356e000b808039dd002e50804a0800b15066b7480a60a3b9000026fffa400181fdc0c00286ecb740036080013d07c0e080388f6db000066402440046081dab3000438801e01d2a4038c461434003408000c708000df76b895005439cb7c0108278dcc015e0801327008ab8801e080ab7100016c803c4e367c00400947c401e0,
  0x806cf5000a148176405298003c0366e0001808b326f0000b080289a0320032a08027af035c1c814c080036d02060c803649c418000a080b6b300225c80244b10a400200856c0b0002b4800a41b84801fa0806b230002d4816c08001a33b63f4808a080001d08000f10adb390002303cdc00a608029ab0b63b880740eed00001807ea10016008001850c5df0801e080455300378c806e0808509014e88800c08008833045a08052080bc1d00042c80080800b3f1a924c802a0803f8b000ae88012080cd25002f3c803a081e38b0012c0804a08022ed000fec83580eaf9c0050080047f01eba48052080004f08d58880140812a0f000b30801001be10004a07012c006601d3b00010279ed0000c080253d002028806e080076d00d61c803089bd2c003a01e8280006a1750400560802a6d0073f08046083ffd70001a481f808000c101ad84828808069c5000354807821a0ec00142eb4dc0030,
  0x8001b7018588800c030870000c0800db7004398802608499bd00043c80e8080096b56ee84802408157c1001af4804a3ce98000120802ac500a214809602e51000820a07640066042d2000120add84003008168c5000744800c0804f81016d7c80480886c2d00006c801208024d700063080c05f9910010a08e1f53000064823a0c7088000c2e8a700028080026b015960803c1a293800120802a2f001d4c80a2080013d01944080300803cc701bc6080446d5748000a08003e523667c8072080401b0190e08140080abf5005f60811403e8a801d208002813cafbc811604031801665842ec002a0800eef007488801a0328dc0006854c980004080021d00a800803c5bfcf8002a0802eb70673a48072080085100bdf0830008001677283d08062080021d006a0480300802a25009df48006591260004008005d50997e080320803e1d0015ac80783995d400a03e2c440084,
  0x833708011a05457400ea38f8400010080161b000d2080de0805b4b01ed8c804e0785280030023718002408002099f642080320802275001864802e04fce0000c3cb808004208000b501cc748048084b4c70001a48054392ea40074080013d00f97480760800b99001908809008221ef0005e88114ca9bf0001808130450000c0803e03fe2c008203654000b008003f10060e080340800dab003ac880b084089800b4067ff0012c24509801ea230cac013217f5e00072082132900069c80fc08009ef26b7f48048094dd61000024808a0800eb9004ce0808a08003cb23c0f4800e2d4430002a0800a1f0079dc800a2239c8003208008e10b5684807e080a0ab000208800c02c6300078182920024a08070f901143c814c0b11ac004020433c00c20800d01083a50806008157b70000d0803c080006103acd8843808009fd07b5d8800408006fd1d49c0800c,
  0x8015670014f48008080061f1ad86c80ca25d4c00050080001f080016f0cd7610066379a0c001c0808365004d6485e208f58b700004882a8381ea8002e0801f6702a2ac80300805c7d00033c80260814953002a80802a01a2dc002a7859a800780801f5101a548807e611bc400340801c8b1b1f8c800c0fc6e400449e888c006a0801ec700c090802008215ad0014f080ac0801b9d003918801a080fccd0004e48052080144507242080ae03bb74001e089928000e1359f40040675234001a01ec8800ac080059900df208072080114704b35480260805dd30008b0802a01ef7c007e08001cd04a060804e080048b021554802822ce240092328ab001f2080884300839c83f01d7f7c000c40cfac000a08022ed072660800c33a4e80006080010700d9448018143fc4002c02f5dc002ea9f3c800182e54680066122fdc00b608036230107908114,
  0x803cf704c1b8800e08016e500829c801e0800dc7089600808a08127f70000dc802a04fe88002e08000d3050364801e08019fd11ac0080020800089038f2c801608002570cfc90801e08009490d9ee4804e50cd78003c4f5d800054080039718ef58801e097816500000c803c1cedec00188442b400320800a93384c7080160847ec00f0080846500d854805a13d850005408023330010988092b8937c02ee080387100570880940800a9f2b5900804208037c900054c846407ea2400cc08019b10016dc803444a09c0038080055704ae848030dd66ec002a080009d06ea508034080021d079368808c0bc7d0003c36e308001e085ef7f0001c4800c061514003a08007ed0b87708026080063d7005948030686e540004080127300447c800232b648007c080095500e220803e080023b015be4800a080420701653080144ede28002808116f5001e7880541512f0004e0800869004a348078,
  0x2dcbc4006607cb000018080083f010230805a080032901be3480500800c2500529c8006080064901487080480807a230061a0803c1000580006125614003408002770633e4800c06510c004e08001eb044ac080364c628400c628a08800ec081956b0014b080887fbc6003ba083259d0000fc806808000e31273f48034833bd4005001b62c002208248630000908072080bbf700027c80ba0843cb70001388002082b1ad0007948004037b2400120389e80020080854f0001d880b80800d3d04f1588048437bc800021e01b40048081e3cd00109480280801f0100d3d4800818492400420801ec106f490804603f95400c20801835001d80802803a3b0011622435405ac082853d0000ec81740b95340150080044f04fccc801e1b52d8001c0800061040cb0800c083fb8003008000c1080074b01cb19002a579dec0008be0ccc005ea9bee80060,
  0x8008ef004374802046f6e4003c081981900086c8012080224b004850801c08456f700007885ee080c941000864800605fa900012080042d073a3480667ca0a0003801de700018080265901cf00803c1261580018b10bd8002408003f10049f0801208017c9005494800c4ce59c00180801231073b34801022485c009c05ce2c003205fbb8000a0800dd301584c804a08003df0f77c080100800653b79c6080140800755018bc880d2029b1c016808002c50054c4802a06a73000580800ffb094980802608081af009124827c0800dcd00734c83f008030a90019e4807e08034bb0075a08070080006b08000c114f2810012c0168c002c080030103a5948046080831b000b588006086e4bb000024802a0804a8005c043e20001e08d397b00001c80640823d1f0001ec806008007f7afc4c4801e080016f1c8120802409dd7bd00001880781ec8b8004e032fac000808013bb0010548034080092b0aebc48024,
  0x800f43001cc884620808cdd0014648210026364000e0800eed441658805208005150138b480d2080001f7609b0806c080d117000a9880020929c4f00002c807e0801ebb009d58803c080049d02d820808a08022a30039a48006a1a0800046b71e6c006e08003553b7db880280800a5700a3f8803c43a610001a047c0c0022080028308003b3006c79002411e770004408005ab007228800412300000440864985000028800c0873f6700016080524fa214028408003df2884248018080009708000d30194a50016083e35300004880380803dc9002fa8801e0800a81002d8c82280800665c7e314856a09de169000008801008004ff0033d8800608005abbe94348014080121f08aa0c807009834210000248006388e18000cd69890000c0652f8000c080022d139800804a0803bf500817c805e8572b0011a080007f0657e4802c557174000c080166900f6a480300801cf9014234804203be880040083efc90001c882640814287003660802a,
  0x803b1b00745c82ec0800377006edc80140802afb0a97cc801208001cd08005770097d10088495ba00018080062f430a1080240a46e8001e08031ff00330c80360801271035280801a08017b301055c801c08000591e3a7480da13a920000c0801ec70c7a18804e080ff5b00484480220913f8003608040f901013480723a27380008080556701c1d8800c0802ec1001970801c368508004a08000c103ce6c8012073600001608012b900591c80c25c18b000c0b6f3f00190080003b996c9081b80800b8d37ec40813818fb300148080017b1cdf4080d40800bf50015f880c6c5d76c011208003e5077b98808a09329400240531b4007e1eedf00092081a99f0021d480120a1a28001e3b10f4001e1545d000180803eb9002560801008018d7026280802c5bca68002e080026b0993fc801e080078b0ede70800e08193db000ea48010080335f02316c8006083c2830000d880d25d7d7c0036,
  0x812eef00090c81701a3b3c00b207bca802d6080022d00a77c80680800aa900423480220804e190006a8800208002d707a1748018084325f000364800a0801a2d0024f08032031ce400d231556800a054ae78001e40560c0060c2729400500f401c00760800ab5067920801408011690020788028bf81580044080004f08001250ffaa1016208005b30210c4804201b8c803fc081a3050000a0802a08010a5075c9480580803e090017ac801e200000537e2a080720802947001fbc8036c3987000687507c000b208f7b4003e08037df0027e080fa080387101a67c800605bce0004899fb10005a6ce5440014080045d5a16e480280800101b3660480aa08027e302ae90803c0804fff0002f8800408805000800963b0000c080103f001a9880040832b0004808002cf00a32080540801b2f00feb88026080c59b00050c803008001a3080036d00abf5001603f1e000444c1a080462,
  0x4a1d4008a01e058000c0808b5d00b4d0800a88cd34000608000ef0179d0800c548628004e081eaf700012c8072080011b00cf4880303e7e2800262dbf540012080279b006c38803408030ef001a408072087838f00002480620da968006439c8100062468f5c004e0801c3d00c0b081c80878f2900016080b2082ef0f0001d4800c08046e500b8bc803c08005f30792cc800e08013670e225080520725c4004e0801e4d07f6b0801e0814dcb000f24800e08008ef002618808208091bd000d44817050c65c00f40dfbfc04b80c35ec001608000b3080016f01a5b10062080928300707c80065000002b3d67cc06a080c21100678c802c355a440028b3f7240072462a20001e08000d32cccf481560800b6f01f4e880620808d41001a4480a20808baf0060b0803608b654002208002330c4800800c2cb96800080801e8f0008a8802a35e334000688d4e800660517240118,
  0xaf86c00a8080019900d05c802c03962c01c008900400d4a5b1c40022049a40006608bf74005408000970446f4802c041a4c00480800301cc6ba4808e02f68800b0047ed8028608015831297a4827e285ca0000a0373ec0008080408700071c8036080444b000650801e0800d8500afc48036c1503800640800abd035fa08020084a6ef0000a0802808a750003608004190a506c809c0508d4011a080067f997a8882780801f1b003428806c080064d05899080d0709d100066080067900860481aa08007c3009810805c08080150002f8801e58e29c000c2067f4006a0811f0b000510804a0824e710000d480ba1400f8002a08062d5016364807808000e30279d4800a025710002c0801df5157f28807c2bdbe000900800d2d023c4080ce02e0e4006608005650139e8808ea223f4000c19b87c0164080ad5300251c805208003d100523884ee,
  0x8008055fb72c838e080035fcb845880f05130a80128080229d0019b88096038c2403a80802d3b006854802e0800a3d0677a08044261e38006408000e5035a30800209054d3000014800a044b38003e01baac002e080033d08003f500e76100068f3454003208546ad0002f0801008005170a9dd0800c55990800120800355984a2c8018080079d0245648006455268005c080871f0059e080ac19f9c8005608eb6390000148016080029520efb080a808177dd0001e08200200000b80e7e080fc08002bd080c988088ae7ba8005a08002cf0300fc802a080008367d730800608092bf00204c803c0800c6d40bf6c807e0800709007650842202b9cc01de0800bfb016ad080684c5f80000a08000b508000e304e27d002c28135c001603667800502ff87800040800d7903c8408042057fe4000e080cca700056080240800cfb00a2f8805801bc180024100008b046ce0808a2244fc0006081a2bd0006c08036,
  0x21f90800d00801bd700fe5880684f1678000a080051705307c806608007e1090258804208000ad01caac8026081d72b00009881d20245ac0026c0705800340804831000ed0800808020470057a080700261c000125b3f5c0008080b7c100015480162a2be00044036808002208051710006b4805007e38c004c55286400302bba8c000208155d70000c880d608655610000cc801a080f377000118805a0800f0d0016e4805208032cb000e4082581e08d00114080742d005e98834a0c8f14009a0800cf16b5e60809c080245f01d088805c080154127dd308048080644901c2e0804e08164390001fc801610ae380018080bc410080588042a0a99400cc08023330023c4805401fee4002008542b70002cc805a0800293a634b080420800f2503f6ec806c42a5ac000c08005ad0027ec803608003130c1f90801002ffd0002c04e8080036d6082c005208000e50b4f788002,
  0x80a52b002ac4801cc6d70400620db5d8002808950800aa080065b8fedb4801c085167300005480020805f47002be8800c0800751060940800a080169f00528c8020080e93b006484817201aad8019a1e575c0388071bbc000e1e2bb8001e046f8400420a22e89000008804808026ef0266d8808a0b6f84004008369b3000204803e30137800460800c950229ec806c080139f008f0480600828967000a74803e086fa670000c8803401b0c000de05523c00e604ff5800420a885401560b27a8001608016e1004194801e08135fd0002a0804407340800a00c4398002408b410002008356d1000050802820000030800107acf30100540801da71744c8806c11178000ba08005510245c4803808188ab001244800a0804b25001f088024080017f0800329056041000209f794006a13ced800060800d2d11f6dc801aa0bf680174271240060a08002f5012b1c8002,
  0x814a13002060800a06918c007e343ef000540800bcb001758800208033eb02056c8030080064d1f04cc8052066c60004e08003552e38cc803e01cc2800041080c00050583ba00046122acc00600800a810049d480c0154cd4003007b3540002080293f01e9508094250b4803fe058f0400100802afb00174c803c346eb400060801fb501147880a8080055104c81880560800ab501eaf485dc07a11c002209d5f00026857744000a0683d00002180001716a87c800608a77a3000040805a08002b30191e480460dcf80000e04271c001062a81c007405146c001c081d08100057c801e080172303ead8803c0858319000090806c0641b8003c08000ef033360800e080015d080070901030d00046f5bd4000c080074f0c150c80140b548c002a0801349001d7880700314b800264b27d400ee0aeba002520800da301983c8104,
  0x808ec70003d880d8080092501342880183d1808003c0200400008080007108000a7affeb100300800e3b0079d0801e080102104a8fc802a2b8040029208362ff00006c84620a0fc8003e0615a4005829340c0170080006b1466fc80420f0ff800180a4d88004c08020ed005b80801e080122300d1ac8014b9dc44000a17ad980044080007108000835c8481000a080116906402c802a2999580068bcaf3800360800a63003544800c0ac5c400300be2040024080800b0003ec8016080061f004290803e08008f5018134806a029fa000680800d79059c30801608006bb1b41f4803c33fbf4002c0804c2d00d2a480228af15002d808001c901d1a0862e0804c5700663c8008080014b0136dc8004080021d0398348050080259f05078c801022db5c000201ca080070082ff80042080016f74d90c80200814dcd00218c80a6100cc800384192a8003c080b303000d308018,
  0x80eec9000f3c806208007bb002d20801685ea44003001a4cc000c08809ed00003c806608005d500bfd08030080005308000adb5f95100845e6c9800065e611c003808018670038e480101061ac008a080026508003770066190524b0453001d208000bf1b4824802008bf20d00004c804e10001190ff73080484000002c34904c07608541df00003c801833a29c003817b7540016080819d000a088008087c7e1000028807c08003e5066540801802a39000600c5b5001ac354ea8000a0801639000f6c802612b4e800120809007000284800c080937300080c8016085012b000030808404f668001a0801ab1001004804e08003c72ed068826892c08802a208035ef007dec80be10b618006e081db790004cc810eabbfb00028080673f004980800e08013570058b4806c080085f0053fc800a080b22d0054d88014080199307b110802a081c4930001c4805a9b15780030080001f365c1880220e4a7400c6,
  0x80160f0065b48004080022d007254805c039a9400c008032e9002f9c8210080050b03f37c81cc047d24023008072b3006fa480160800295b5d56880380800d2b00f6c880ac0800175039e408078035070027e01d83c000c081378d001c848016080b107003a50807e08066eb0003e480240800a759fe1b4802608111290003808048080098f0aa2f08018081183d0005c0802a0800e75003f5c80160800dc9022a40803857ead0009a0351b4001208868c3000078802c080cce5000560801c0293e800aa0801607002434806409d2b40096080481d01d8e080021683f4003c1dac4c00a6080235100f7f880c008000b504831880f20e864c01c80805bfd003bec82ee08000b5080069d019209019208000590800101382a8d0096080567500d1a8803408067c1000f3080244dc9e8000e0800493264074800a0800e8769619880689eb5e8007ca783500002080299b005264807e08040610012708018adf1e0006a96d49400b4,
  0x221f7c01be226c4801800800c6100f4e885583cbd8800360a68bc00540800f7f0093048022301680004852ea500014080061111a538806a04de2c001e0f48a8005a5affb400088a002c0024090f5f700001c80b8080795d000b1c800e0801fa501ea608012c3341c00400ea62400064ccc50002a0876e4000608012cd007d10800609beb7900000c8006080020911b458805408022030006f080186596a000063b154c00a80806f110003e4816a07b4f0010c06c7f8000808137c3000208800a0801537323f348012080793f00033080ccb33da800fc0802b13003f00846e50331c003608007bb002dd88080117a88001e05891c003c1a737c000a1b99f0004401a908000a080254f000a44804808036af011e2c803e08029e90907e8805a0801feb0032cc801e40e218001608004fd003654803ca962840014,
  0x80013d109aac80428fdeb8000e0773d400e21c69f80060068a180042080003b08004b105f94d01d601a5b8005e352464001208eab80038080013708003fd033089001007c0f80038080116301b9b8807c463d1000bc0807bd30031b88058080862100034880260800ed5168674806a0322c80032091736d00002c809c1eed1c00d60800c8309c4e0803623211c002409f0e40392080051101fd7881da080078d001f1c81200800e3b2163bc80be06c138002a0808b930002f4805a080006103fe10801408001eb05202880a0080d369000288803e0ff61c000608000c5014320805e08007b5003b7c801a080008b3d4a508058080dc51001500800e08025cf000c5c8030080395b0064b4800a08051f5002850809e0881fe500004c80041eabfc001e08010c1423db080120800059028a6480180422f400c6c1ae5000504a3450007008007d3d7f790801e080010f00dc4480602a132c0048,
  0x80070943563480ee080009708001cf1981c9002a054024005a403ad0000e08000a3166e7480041fa9ac00062fcfa0001a080047f03d84c805a080109100273882ca02c3b4019e08002c5127b98813008000c13ac9c8803c080042d3154b0802a7379ac006008001b14a71bc81e8080307904823c80048a086400260800943009808800a08001c108001cd0094d500020801d530010c0809c728cf800042f6580005a08006f7004b6c80660800e3b202800804208000c7080011501971d003e05bf00003a10000472a72548026080009d2c62c080fa0805b1f00051c801408035510008ec800c01ccdc007008010bb13c8fc8218080b9390053ec8264306ca400401b89ac005008fa4ad00004c800604ebd80028499d2800e44f73d0000e070b4400460800a7500dfc8814608087c70006d480d8081a0fb0009448006251200001610a24400480867dc900002480740800abd01b634803a05d4c80126,
  0x4ffe400ba5c799800dc080099b0fbb80806808010a30069b081f8081682b000340817ece59140036080c4330005e880500802197016f2880300806023015088801208007b508007ed0023b5002a08116fb0001a0802e047c7c00240808e250009b4805008023d500794c80043d42d4002c03f3940016080037313095080900800d550075f08048b14fe0006608010a5003474801406b02c000c080205f0da554801c7c9bfc007e0518a000d20801997005b8c80600802dd30069cc80cc0803dbb012f6c803208001750151c0818003b44000c00800083c733c0804e083012b0003dc807e0805e39002f4880ac080012500cb7080bc2e1908046c08000b50800137064501002c080201d00baf8800408045e302d2a08002ce953c0016ac1010002a080061100354c8050080136d005a34802e2bf7a000bc31e878003c0800281012a30803cb5a5e8000a037aac000c1cadcc00e4080143b0204848188,
  0x84f9ff000280801648c96c01b60374880008bdcbc80006d8db44001215390800280800115051ca8801408056b10044308012080052f01142c808a2d786800102cea28006c040e000012080009748df8c80ae9c828000140801f7500108880580b55d8000208014e3000f1c807c080052700de3c805408006550070a48038081e8c00fa08157d30007e0800e5428cc0058036c54000208562b5000110852e08df5c02f4083b1c7000164803c1796740006080326f000488803a08009a304f1948042055d1000061ae104006c08001b102af2480060e2da000c609b81cb00000c801201a6d00012090ef95000054806e7b6a700004080024b049488807808005a70046f88038080005309065880404d8f38002a080026b04401c805008066c50022ac80600803085025684834c0804ad500f78c801208000e303b7d8800608059b10002c480720827b750005e8803e,
  0x800fd9003cec8034080147507bfb481c2080052720748080720800e4b00d1ac800ec44980000c1299e800ba6959ec00b408063ef000a64857c080605300b60c80b40818efb001c9480880801c27001af48012080e08f0006a8803608002570edb4c8038080108700705480460809733001650801e0824dcd000534801807aba4003208000610290c08006088f6c00360a45a800060a9274005ebbdb80004825e210000e0880ea90000c4801049b6fc004a4d21e0011408f10801620801a350027ac802a15b9e0000a7694f4000808338ff0000a4805e0800175019800800c607578003201fb740004157adc001808037f100087c8044025c9c00be08032f9011c8880680803aa90005a8811e04effc012008010c1004a9481bc0836ea10005348062080230b0e43408352085995d00029480200390a400c01b25b40028035ea4007280206800d4,
  0x80570700085c80d6080700f006e588104434a50003608078d901b07480f026b03401140801bef012bcc801c0805fbd000ad4803e08000ef080038f013839004608000e502f57480d84564ec00660800101184c2081228d9acc00c60801645001c70808a56f08c00a00435b4005a54d45801bc0820a4100027082c424b238001204fbcc00140e78d40024081495f001afc80180800f6b008164803408029c306642c803027a1940036080006d0815d080125ca864001e08014e312d3b0809e8051d400100802419004e54806e24483800d202f57c01e410272c012ebefc30004e080006103d06c800403074400bc0b0e64001c2a8874005610e470003609151c00400401c400241609d4007a20bd6800b8034bd800120801951009b7c80120801dd700285080720801391002f7c8038084449d0001f480160808bff009f308032,
  0x27b550000202253400ac081603d000534801407ac14006a08001f70be758801808000e9080042502614901f815d878033656cb74004802b01400020239780042080011908003b9042825004808001d30bab5c802a08021a10845f08028080722f002160808608027b300203c8112080052f04527080c008001e703855081e6082956700012c808cbe4efc008a047f08000a08001f700aee4803e08000355c7bc8801608002ab01d8d4801a0800371049b28804808003731f0c48800c057be0002e08003d1a347cc802c02d92c007e285970003608172490003bc800c0806d270011d4838a0806b890012e88106080127900122481ac08c7f1900008c8048080341b000c14803a080006d032cd0804e0809e170015e4800c080188f0080ac80185a69cc00a40800d3f009b8480360802d07000a48800a08013af0021e48024031a1c00c00803847000b7c802032ff5c006a08067cd00046880f601e2340176080011908001cd05dbf10066,
  0x8013bb002154802408962f90000fc800608012d1001350807802dc600050087e55100008080466d3c14003808048590027c4805419fb6400580800b6549787480e408001d308001f3053afd002c02d95c0012139658001008014a109e028803c10533000a208027c502a60c8032080c98f001a1880280806b8700025881f44d8eb00004080a625000d68811608059d10169b480480813d0b00010c805e080008906d5f080ec6f0728026a0476cc01020800043049ac08214080058f052ae8800c462c0000120c834c000c080006108000d30b44bd00c20800265151fc0807c08003134951688030080016701123880b608002d717020480160b01f000740828dd50001b881ce02732c001e080037702a61080160800c77127e84801e0802bf30022988036080092f004fbc8050bbddbc01ae0806e7b01c2c08020080033d0800925004d810064080016102b0988066080072701a124806c0802ba30007448086036a280120080057700e188801c,
  0x804177010a4c802c2899f40022c1b480003c5328a8001201ad9c004e0801d4b00088880027290d40028080007f080013d02817d001e080002b1b92e88036083e3f3000054800e1b9af000100801c3d031d1080780440a0003c08003f104d26880121410e4003e08001510128f8802401b440009a182e2c003849daa400340c8a0c0012080194902c79080320802027000f64806408003c701cd048048151c2c001e085a6250000d8800601bc0c001816521c00d208ae6cb0000188024080283d000e708014071a6800160807e7100641480181fa814002c0894bc007212b9b00102653bb4004e13c030000609abc4004e0800b930053c8802e080392f00537c803e08af70002a08009fd015b8c8064a8480c0020069bfc02d6c2acb802a06330b800b21e201c002c1106e4003a0805b97007818805a,
  0x8006d305251880a8cc85980044082026700032080e80800dd3018030800cb7bc2800441c2010002a01f4e40058093237100000c80060876edd000120800c0707880018098a180030bc062800d4226e50013216eacc01cc08002772c68d4842808007550e132c81fc0801b370097ec80200800a7b0157e480240806c3100125c803a08018df0fb190803e0857b9b0001048022080011b08001d301b3910008086a5550001008028084b5b7000030801408016550163a8800a0808e1f0003cc801408015f7130a5c8070080f4df0011c4801208065fb00a5d880d40801a890314e08046084d8b100006c8008080774101ad1c801605d07800dab1f76401a408013d90e8f6480a80808f99002e7c807c0a62540044081881b0016c4804808002c5037ae4801c190d1c0060aa2e0c000629cbf8006c0339600078080001d152a9080780de24001920800cf1171d5c83022d4b580094085c2d9000090802a,
  0x4799580024200000b6af170803607e804000e3635d800940486c0003008004490035a0802a080d4930023dc800208081a70092c880281bebc8005a0817fad000204821c0dab4401e20937e8008a0807b5f0034dc80a6064098002c0800db720fe10803a08006fd04e0fc80500801bf701528480ac054c6c000c08037010621e480ba0801aa7002148806c0800f670aa100809c5315280122080073703920c8220080a3870005048002080008308007e102b341001ea98454007808000a70a3534801c069e040014080116f03f49c80160810691000708802a0803ca7019b6c8066056fe8009288039c01f2080143b000b6083de0800e2f04c0348082080001d3ff420803e5f909c000404b0e400081284ec008e1cc2900014083fb0f00008880300212f800160805e070093cc803608005275407b080240eda38006c08001f708006f70091b1003c20920800aa07624c0016,
  0x8ce4d0004a08165650004fc802408072e30112f4807008028f7012cb48002080059f2b93d08012216524000a035ef80012178b84000c0801c33006fcc801208024f500268880860800a1f006a6c803a08002230c4e78802c0804273001e40803a08037df01923c801a080013900df2880729a65ec0070433404013a08024a10096e0804c105ca801580a114a500000881c60325d4002668d44000760800c4114eecc812e0418e803ae0a4764003a0af1b80014080a2f7000c8080160800b1b0187d4804e080001d0c7f3880120802fb3013b24805a31e1e000180800fd11dabd0801a0800d8501c5ec800a22eac800a4080269b000ce0800a08392d1000144802605f3c0000c085af010000388010450708003c0805a9501af70800c01f1580026082d8d700028480b80805e27002a0c80b001c48402a0151544005a2a8668000a0b7534000c12ae0c0042,
  0x65cf4001e0914c5b00001880087deda8005211469c00060800e7162e9f8807e08037750050c4807e08203db0000f080c20800eb1004ab4859a0bacb8001608325c000c0800f9509be8c802408016bd01940480062c340000060802ee700dc8c805a0800a63003fc0800e08ac44005808004a3a10bec804408051790006a480ae0809ac30007f0801c01d1a800440fd1b0001608085d300233480320868f4b0000408060690b8000040804d510347e880420bc07c003c24e7cc001a02d518000a01be94001283ddb0004e080001712e1fc815e1a0d880340080031d79b798849808c0637000048800208018d10046648082080128f1d7900801408117050023c880528664e4001a080065b1c8800807008002390800259028aa10072236b14001a0800757597388803013b778001e08002c501783c80341752b4004a0c8bf00006106b34003608217130001488004,
  0x8dc1a4002c082758f0009a4800a054ae0009809466ab000010804c0800fa101b28884e208004e10033a4808208007c902b89081bc322e4801b61763dc005c05914c005e08011d10050b8800e08004c102c23c802801c0bc00780815c410003b480a2089d3bd0000a8800e0801b250e357c801e369500001801c0d0001c08005cf0cbfe8800e08006b900de1480300260b4001e09586890000208012089e04005edcc50000124dc904001408046e50010ac80e41dbdd4037e02491003f639fe5c019e081996100105880280802881003558800c0a3e6000360801115273174802c0801b550056bc801008002e7037fbc800c080008908003b90404ad002a2ee030006e04c0e4004e083bbbb0004d88082080031d0b0004806c04845c007e08018770018c0806c0fa9c80032080033d00614c802a06ab5000121265cc0010b59fd40050b3bbac0004,
  0x2a494400361201e0000e08025b1062ef4806a054090006008002c508005b30071d1004e0813fbd000534800c08091c9002cac812825bd5402fa1eebb800580d2348008408472af0000c0802a0800d8b123b34801203d4b8001e089ac930000cc801e08019a90cdd108092521e24000a0800dfd0dde38802ab53254003608001df1de338801a0803d0d00c6ac801c171b9400323bd39801140806fbf0059e080ba22234c001608006ada7c6408030080006b02dd2080260f40dc0040081099300257480246a6f74006e132f100010080348101aeb0804e081a4fd00108c81e007c6a4023c080abd7000d04839c01d324002a2189f0001c023b98000c06d5600090080021d041d00803c08002a1032748801201b27c00080801f1b002fe480160800f17011088801e080103f0173c4803e031190007c0813f6100079880140804903000670806408022bd000eb8801e,
  0x8018f526a1e08038080030516b7908040100004747187080305fb590008a2a195c003e0819481000c80801237304c002e0b5b000096080061f0179ac8042c7263000300802abb014f708060022350001e0805117004fa4809608011d71c00c8801e01e00c0026080151f0536c0812a0801c3d003cb482ca0afd58045c3c88e0004a06abac001c2012040014080010737c2bc8006080085f0043a0802201f0440008062cb400b408136130001f4800a0800047080010f03db31003008000c701335080202c2a9000e80896a000066aac94000e1260f800c008022b700bf48806038b648006c0801b3b08e7e0817e080ae59000a14813e08099cb0005888036080103d012b34801a080055d1ef658800c080059305c8f0800c2e2008001e08010a3008404804c1049f40014080047f0bfe6c82043344cc003c7b24d403c63c6770000408010a502c7d8801e,
  0x56f600006147904007804a434003a08016931e2b5082d208002571fc78c80540800b150026b480426dd9e000360800151080022302a2bd00760c5568000c08035bf020c70800e080268f0008b4807c0800821178fd480f2042e4800420800a1f017d7c8046037cf800540ea0c000540802615002748838a0803871004adc801408000f10729bc8028080222100411c80b4080009d34beac8012080025930918080080906c81000050801c08107db00067880720322ec006e0f75e8005a4b29bc013c3e20d4003e080136d294230822e56545c007e080132d00cde880ba090eb8300001480120bbca000f409804f9000018800c01a1600018110e500018084e30b000180801202db04012e9cdd0003a808049e501b110802e3359c4001a084760000a08026c300c9cc80540800fb300140480420855ff90001e080140801619153308801c08142b1000d8080023e79d4008e,
  0x8251e70000b4803608002830899a0815e0e86cc0424a91964017c0804b6d0012ec81780e2d4c00028cfab0002e02553c001e0800935282f18803e08012fd02df1480280b4b7c002095ce7c00820ca48800960838e1b000444800208734bd00009880040800137019b30800c04cc980008059738001e080033d004814802e0f153000ae01f35c019a023540007208b79c00580bcebc03ec2403040274031134006208366f7000118801e0353cc009069c08c00185b5a0c00282a251400420806c83007c98805408588f5000060800e0590140016080008b066c188018080021d00ea48800c0803f3d000a5080480806929000a8080140805ffb00a5e880120800e950024f4801e112e9800e810dd48008c08004070800493003f510016898584002608038e30132f880460677340050082fb5500013c8030080127100bdec8036,
  0x800fd100a6c8843ed1246400124f9488002a08045c70058d4802a05f100002a02030400064048e00080080257301b220800a10925400aa0b6a8800520c597c001435e24c000c0379dc0048080177700833c80060478d8002a1514bc003c0834e49000374806008eba4002e0b69100008080181d0205c0802499258801ba08000b508000c7180d4500fe0cfba8006a080007f0800151022d95002a44442001460843c9f00036482fa1eb3600054446188002e0800029080006707e2ad00260801d71002c90803c0800905303f0880880800e9528c5788030080025f3ac4b880140880000042081a2510018d4805e0800b8d0638408024848ce80084c8edd00018080d4f50027c0815e0357ac000608a8c8f00002880220800ed101422c8054020f640038047fec0064060774006c08004eb546cb48078081ca8d000804810a08b46790000988016,
  0xebee400600801ebb01c77c801e9c0588002c44cf80005a08005fb4055d480f65e0820013617bb6c016e0800b5d002868801401def00012080683b000284801e0e61b000580f726000361ce47400560897a4d0000288018141aa800040800709002cd0807811cfa000de5f382c0008080065b290a448732080017b0217f080480800abdd2cf20800c0620a800180800c89041768802a0553ac002208201e9000180800808013370866b080580809127001a408018080202d003e708038081bad30000a0804604b1a4002603ca480034080cb3b0010e0802003f220004203420400360858643000070800a10bdd4003010307400a49ec92c00580346a400aa0292d000480803dab002c208022080089b011f04801a041c98001c817cb0004e6c9954004408021d70009448034080020b24b814810262b0e0036c,
  0x8000f10c2b68804a0805029009ba480480de364005403721400600534bc002208003c7003b5880860800a612aa03c803687cb90001067e3300002045fec001c750654001a6726a0005a0645a400300341cc036c080007103788c825202ae50006620cb1c004085cac4009008011ab030aa480381bc0ac0018019fc40012080004703b56081b602a98c004608764b3000138800208002b308004d50056cd005e08006f72789e8803622a24400500804f850003c48016b33fd000140801e2b158c68800a0801a3f017304806c080312d000b94803c080be5b003324803608080bd001e488006c0d4940054080137b0041c480301da2f400120800607005040807e1fac64006004c37400180800a3d01ef24801e08000e53aa5c88036b4a1ac001808000a708000d33168cd0024aab62c00360800e6b0c7fc88096080a8e500a23c81981148c4000c,
  0x8000a308003fd02f059003e884dc4002a0801319059018800623873c000a01a0b8000c08024f70156f080ba0e83a4001805f004005a080dbeb000318801a08006ad00a5ac802e2000003d9ad6880a40828b97000a40809a080be15000aa480440803229000a64801c08006c5012654803c08001f3250a04800272ad30004e08000df08c28480460801ecb00184881a4080014b0cb46081800846e2b0004e0806e3dc18c002416072c0024330b3c007801ef5c012a117b70014008000e50800119137ff100580801bd900a5008012080707500027c805c080009505747c808a08017ff0040d08046081381100107480380801391087a9c801808b34c0310089693500006c801e08013df001ed88098026b1800780862d6b00009880044aaae0001e1a0244003c43080c00cc08024f5004ddc80240815ad9000c9c807a08001cf71144880845547500006021e540084080041b0f2044800a0805bf10037c88018,
  0x3f887000300800d790f16d0801c03cfa80006082f2ed00036c8008aa2d5c002e0802359000a8081a40828ca500073880e62f2e7c01e0080074f0025b4806a3543480072dcd40c006e3a571800240806fd3000c10804608005950d04dc800809a1cc00280803dc900060c803008182c5000474802c7ff9240364d59624003240df0000300802ab900f320803c080391d013bc88096157da4008e0292e00074082d78002208009a30a93ec8026080924700048880a0614ec80002081642f0015c4804c08000df080011b41e26d00660803ab70012c08020a79a8000580800f59002c10802a170544001e080042d008640806c01b648001808058f9002388801407c91000361c345401f81534dc00b2149790034a08268ed00032c80c032af74038405f29c000a081eaf3000ae0808c29d908000405d3000054080097705b8188030,
  0x3e7df000fa675aa4004e08000c7014e2080023d7194001c08002d700867c802698a5a800040835b2700075080c81775c0001808000f10e1d9083ae0803533000bcc800a08000d3080025709d621003008005811454408072db156c006c0800c4101be04803c080363104c644804a08001256b075881c608018b303449480b60800035080004908cf01004808005ab03e6908012082546900006480280801ae3050b2c800c08028750766a4805c0800d55002884804e080038bd3b6d0806c0801c3300db3881740801b65083c9080d002ad50003c080164f0b5ab8800c07c4a0000c028368003603fb7c00180c51b403fe334f9000240831580048080020bca9eb88094080006d45dad0810e285ce40062813d90000a08cc647000054800608435cd00009080382532800012080266f000fec805a188a380070082ad5d0008e88392034fac003c08002c5009f7c8006080005308000c7049de1004048b4600008,
  0x80009708001850df4d1001807d4000026050984001c081a95700012c80140800fef0045c480280801f9906147c80f80800397005c0c80b405ecc4011491cafc0028382014004408002770207bc800c0414dc002809cb9ef00000c80120800649186120801e06cb04009608003a102f898803c08016390045c0802a11a7bc004e08017e129e290800c488f58005a3ea36c00081c033c00b208010b101e87080d20800053080010f21960d020055a33c00ba08004ff003398807c080043f065d0081dc0800151010bc88280292128002a080041b00792c804803b49c0014081116700030480240338cc002a08006070ef420803c334ac8001c080127d01c0b0805008025b109a930805e0284dc002029c26c001c153a14006007bcfc003806185c0094846dd401d608a051f00003880e45f16d0000c0810f6100036880b2080021d4a8ecc810e08c966500007880a4,
  0x806e890003f8801008001cd09b4d8803608eefc0018158afc0054600f8400b6023ae8007e08002dd011d64801c32e20c00200806929004394804649dce8000c0800c6d001f80802008654000282e4c70001208005abd3281c80622f4f680022089f73d00009c804e1200180066081ff99000354803208003d1027d18815c080f257004fc0824c06317801dec3c7a401f40801aab0dea0480ca57b0700090083d6a9000450804a3c5c2c0100080664100053480bc080b06900bccc803c23270c000a463ab8003002776800020e2ffc00162a29b8001e080071f1a9ed4801a086128001e3d0c0c00181d647c00400800b990132b4801e082e41b000270801808013931c182080600800b239134a08048080046904989080080989000010080348b048720803c86a1380224795f200580047d600032b4c1840046,
  0x2d494006a0800101014e38803ed37164002808008e109b13c85600b0d44017e080020b00ae6080140da908009a1c7784009e0adab07000008806a08024a100098480020800a8b0587f0800408085d5010368808a1283dc007a043520009608001f7a5dc84801e69b37800e2080010d1613f4802090da2400100a5fc4f00000c800c02b32c00b6082657b0004f080b225a9f400024bc248008e0565ec0068080227f087364804008021c70036e4802a058c38002c080637f000fb08066080275f0033a4803c42e79400727ffef8002408010af20aee0801608071f500417c805a0800029080003db6538100a25d882c02de1bed80004008007456a6b0085ee2d5154000ec06fc8004208000d303eddc804e0800823015b9880283165a8002c08018e5012ec0800c0811c230000f8809a08020890e49cc80560564f8004c08000e5026d90800880d8e0009c,
  0x800b9917a198802c08007ed213f208054080044f00cba8823209a7df100000c82ca0804faf000300802c6ba308005a020aac0034a9146c005008001cd080029301e37d00123173a800165f8a1c000e0800251036080805208004a90a143c808a0924de9000018803c0800b650074d0803c0a7ec8007a2800007a889b480664d801800421d00b400040805c2f000d8c800c06db6c00428ef350005a087450300003c8008056e1c001e0475700034071c2802d240018402440fbde40242304aa80090348b4800180800e5700e88880880807159000288801e15f174003208007db002ab8802814d588009c0800e6b00663080e608001e71f34d4802208001a30840c08008449f500048066fa00028156b10003c02abb8002c0803ebd01e980809c05d6c800040800de70389408084425bf8002c08017c91c4920801008021e9007bc080c2,
  0x1357cc011808017e901e99c806e40c2e80022039c8401340c2774001c0443f40020912bcc006c08001a301eadc80461f86f002b20800761002f1c80ae8d2cd000b00800265006e508022180d2c00123ab7080080041ac800d202eb1c001c3a0be400562cad40007608ffa75000024801e08000890259c880146ee3700084082fd7f0001a8806008016250616e880120e318c004208001e700ad00801c0804735003f7880bc08002bd10e410814219011c00aa087450700005880344728300068086b40008408003b309be888124406b3000d408036350005d881084cdea800f601ea9c029e088b679000090809c22a358000e0bd004004008000c515f21c800c13761c005a0847c870000f0804408005810cde288052080013901728c8032080688700c760806c08047a50008788004080005922c500806c0807c810125e88018,
  0x8043eb00267080621e48ec003408034f10066e4808427614400d208004490535c8801a06fc8c0040080092345a50c808c080d37b0002d4809408008f900c24c81ac080335f005abc8036cfe840006a080010101b90c80b40807385002334800208006a1020080801808032b30004d0801808002f90e7320802e08004ff0037748116080161b00149880fa08013072deeec82d208001afcf5e008006125624009a08004698df8408030080152500bee0803865dd9000480f9560002208002cf08003130095ad00240800397004e848036121f6800080804a89004e38803003f3680270082965f000a188216081bbf9001274802e0809fc10021f08044027b08002e4fe144001e0800a810f5670800c0801163019488800c08012370587408042024ffc00020800a1f01d0d880040800cb3003f90801a08c2d23000014800408001a300dfec807408058ab017764803a08095890006a880360800a49001e54803202bd7801b002c3780042,
  0x8008150264f0800c27d008001e0801877013fec8002063c98000ad5eebc003c080090500ecac8026023e600046080002b057ef480120800985006c9080204d891000040807cd50020e88012c952ec00020212800036080332f007214806408011271c53fc8036080c1030002a0803c358128040e08000d3439d4c804e08000c7129870823a01b5ac010e0557a0012608002c5045f3c8044081f0f100049c805a08030ef001a18801e08f0b41000014803c0852f7f0000dc80460800665007e188018465a68004e08022e5080eec815c08207530003fc80021105f0000602e4440024148724001e080009d3efb408010080042d67f020800e0800427023a0481720f3360012808e26c700005080280805f3b00bb8080680805567000590802408075d90004d88018081e76d000698803008020b1013558805a0800b2d5443e4801605632801f821be680266054404003c08006f70552ec803a,
  0x34b480014080035f0dd77080220a67f400ec089bc630000dc846218d81000160801c1300c474805a0800223008310807e02eb6c003e3bed08003003a0e802260800a135dfbc481b8080030500ce54804008002f5008e1480440ac324001608013670b41388024080038b1e32a0800c0817995000108801e0c62ac00020803dc100ecf8804206edac0016775248008a08190c000269cac0002819a8500008080023301bee0801cc307380024081611d000120803008000c703000080240899a99000018802a0800347007c74800c220cd4001a0d7b8800ac0dfd40000e09dd44015c039f8c02ee0802da1000c5083660800a7504727c800c083754d000404804c080016f23c9f480ae0209e8004208001997e1d64800c62f874004e080010f080016100e1010068080009704e970806c080055d005c1880100802a5f041358801e0c5f7c00720801f3914ad088024,
  0x65b1400620800b6f3ebe80800c0a2518003c2e2bf0003a080009716092c805c02ff540078080684d0032d481a20811a790008708044464be8000a0a2b8c900000c800e0fef18005805584800540816e5b000a80809c08e482300007880445afac00006157f2400be0800371021588804a08381950000f48022080f425005d60801e080658d018fe4803e08008bf7080f8800608057470260fc85be0800df30e2720812c1385f8005408000d30189e080c6080069d0053ec8034080770500318c80a8081624900024c80120862083000078802a0900d53000024807e08009230674e880aad0135c000a080007f01dd00806e0686ec002e01e738003020ba880042080159b017cac80920800c5f0115c0802e08000df080020902ff95001208006171b81c080380cee70000a080836f0045b4803c080299b0121a48018080066500273c801879f1ac00560803167005e48801e2df224002a1a37b80028,
  0x8093dd000a0c80428e26f8007808050d500a17883f414712000140801fff01ae28807c0800c0b01e300818e0832db50005d48178255f0c003e076f48002215860400120862d7100027080240801df9004638809c08000df0462f080620298cc001208009ad888538803008041210008d880400803bcb003fd8804e080602f000b7c813e08011ab000f30818c08018710050b88014d4b190001c080ac090001c88020301fe8000a0828dab0003cc801215a140003c08000c7017d488044081689d00014080901f38e0006022fba0003408003f505dbb880c001bf7800ce7b9bfc002a0f14d800480875f8001e267f34009a0800ddb079a8881f8080151f00793881f40771100024385c58001851e5b80024257ad000060800d1f32e52c80067133380052080f60d001764807a08009a90046c081141763a801d806f8e8004808942df0000a8808a,
  0x800d79002d24800209b0d8002822d0b8001403ba8000720455e400220801241308d18801a080563f001604801ebe98e8007e70cb5c0022080052f0040088374021c4000061ea004001008003c700c3e4800e08072a30003b880480800a57046a78822008274870001f88240cae1080002155894000a08009eb0139b0802a0801e490fa76480a404a8b4005e08001c90400f8800c0801dd7002520805493a308000c4570e001da080276d0097ec80186b142c0056137cf0001e0802a9d001ef480363a6a48000c0800935002170801e02af1c009a08490a3000060819804b8d001dc080007f0e98788114230fb000ba08000ad0a904c806c091bdff00004c81a80800313011d24800608006790d963880140801b370016408024075548002408011d10703f08022364164000e109ed00016080001110d2a480020b50a00034055d58009e,
  0x8008f9003140801c02bcc800c008004d500b9b8804208003b908007130074dd00f00f123c000c08007511e846c8048,
]

theorem S0 : RSFrame.seg 52999750000000 52999750997732 0x410400041150500115050115500011414410055451105545010410551044011015555011555415450445551451451455450551455151051450411511555450450551541055455551451455551451554551551551555455554551511555455555555555555451555555554555555555515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555455555455555554555555455555555555555555555555555555555555455455555551555555455555551555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999749991808 0x0 D0 7700 = true := by decide +kernel

theorem F : RSFrame.finOK 52999750000000 52999751000000 52999750997732 0x410400041150500115050115500011414410055451105545010410551044011015555011555415450445551451451455450551455151051450411511555450450551541055455551451455551451554551551551555455554551511555455555555555555451555555554555555555515555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555455555455555554555555455555555555555555555555555555555555455455555551555555455555551555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999750 * 1000000 ≤ n → n < 52999751 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999750000000 52999749991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999750 <= b) (hhi : b < 52999751) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999750 52999751 RSData.cov b hb hlo hhi
