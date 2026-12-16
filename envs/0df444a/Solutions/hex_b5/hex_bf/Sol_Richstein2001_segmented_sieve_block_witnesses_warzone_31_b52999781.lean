-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999781
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:19.16524+00:00
-- url     : https://prove2.me/submissions/576a92ba-82a1-4ff6-b010-608d4e3e0183

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999781. Every even n in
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
  0x803e2f00131c80b40800463005b3481f208024dd0285c8815678f394008e447630001e08004930388448042080116900fa50809001af70000608a6f8500003c800e080d489000a18801c0e65b000062277cc012e3e5a08000408003051715a0800e0800aab001ce480461666c8011c08000c7644140849e2225d4002e06e2f800660767ac00202d7b74002208004692503088036080035f01b0248056080035b06754080ba85a44c00d20804c990244488090087cc8003c21113000341ba008001e08008bf00a4c4801e08009f76cec108012790794003608050fb0388208078080486b00bb5080241387c8001a516f7c0046093ccc1000018804208336230000b4801408005d101381c800a01a0b8002c01aa5000120801b911af5fc8012080410b035368803a183bc40036080043f01cde8801201b954003608006fd04d568810a0800eb753f9bc95e6,
  0x8006df00352c80040b352c009608032cb00dfb0801804c3e000a2801b340042053868002a8e99ec009c080007108000bf7910dd00920803ea101013880f00a052c700000880720a705c02267036f8015e0aebec0018080041922f1e480420f726800160490d4003e0805e45003400801e0810e4d00128c80520800a1f0022e0805a08000df080010f06e73d00780e364c0026080349708cd50801c1aa978005c0812d910032c0831c0800617008cb8804a08000fb03f11c801c080052f5e8954816208020ab003ac8812008012b301fde880440219d000300801c130008308034100002bcfbb3880360d91f4003008003a101c19480080d43b4003c0a1789500001480520800829019ad0808a080043f00567c83861fc2d00006086302500005c802ab64a900048617fe0000659eae400f0033e6c0006284078002218b754005c0801ca5003bec80640807597000b7c8020,
  0x800e570012ec8088080299b00db3c802c08021b5123244805208004fd0054608032822e2c00960243b0015408044bd000438801808000d3628848803c080092504d04080aa0cae140040b77434000e080380b000d9080e4080028120e838808a0cbe30f00000480340802965009a7480120d3b48007a082dbf300026c82ce080125300db48800c08000adc0e04080487ae9b0000c089611f0000a8802c0800397085940800401edf800140800125080015d015011001c080c8d5000168806203d04c00d2227d700006a3bfa4005e08006cd0c6a388020700aa801aeb406cc00aa0802f8100084882c431f0d0005e08005cf00413480740800e7d02d34480240801ecb01934c804203ee400028080031d3eb1108054a2c108006212c2d4008a0800c41002030805e08012df006744821c08384400aa08052e50016e8804010000d32e2978800e0800a9703c20c801e0802c35000c108060080019908002f9028c710006,
  0x810c87000144807e335ef800b00802a5500f838806c080262902678080ba080f2b300128c8040080061f005e2c805003c52c003c080028708003d70216f5003043c3e4000c039f4c006c182f2c01de080025f00a6f8858808005d1013098808008013450727d880240ce330003c0804d810055e88010028ea800060802c87012624801e0803c5b006f908066080387d03471c800208002c508004a9007de1003c01f208000608011c5074a0480040878bff0000248018080034701a04c802c0805ed900cdac805a0802a250b463882da03b85c00146160c4004c0805b0f00e72480740b392c0022080817d00730880141f04b0006001fe10002208000a7060744806608010c904bf00800e08174070024d48004080082900860480240538ec005008030790453348006080033d022b288040083b0170000a880bc0812c770020b081d2070c8c02365f99e00018c8f110006a08103bb00093c80900801e710020f480c8,
  0x801e0b0161b8801209ea84003005844c005c55189c0018100006b04495cc02e030b10001808044bf002a008060080032b005dc080de271554049a081010015c080da0f00030881b4080004712fdb0803c0987903000018800e0cd362100000480481bdb0400180802627002c14809a08005d501159880060803f6502cf7c80180803bd10269ac800e09ec7a3000010802408006b9b6985880340801951001860816808015830249f0800c0800c9d0068588048080b04b000318800804e008000608df0b500007c8070081984000c08016f7000a2c807e8dc0a8000e0205040012080080517d8d8802a01ba04006c081d63300094c81b60801147092b4080ae02294c037c564444010808000df080050b01abed01be08013ed24b1e08058444c90005ab7b07c00321557c8000c34c18000460800eb105f9dc801a03e6c0001608012b5003054803008007db0d8234800c082e9750000fc80b4,
  0x80008902e800806c0804739001068801806403800123502440050ae6f7c003008008ad0085ac8012080224b1318108018515a80005808025f7000e10800e0493fc00a00801807002694801a080048b025e4080b20800515046494830208002e700698884e40801f0d087a5080480803ae5000a80802a13c35c001a23a898000c5c9120001e081afa7001c6c80520800199894000806824abb0000a08440530001ec8024270b1c00360800aa9001a88800212901c00b250a900000c08000e91e1ba8801838c14800320cc57e7000004801e08005cf0153c880120870c5d000034801013220400060eee78003208011450034b48126081fa87000338825008002f555be28821229ed84019208000e5080024b0573b1033408da3800500d0c88000c080630001e2305cc007c0759fc000e1a2e40002a0215e4000614bd6000220801d3900987c8012,
  0x80158f0015cc802a154ef00020080277700a790806c08166a5002f48803a675264000c222ef401040800cb503561480482aa91c000a6940e0001e080260f00125480c60395e80074081005d0002b080220813301001fec819a0421280016080035502d7748030080015b094d9480600803ea100080482aec04850013e029a3401a2080024b044bb0804e0f42e4016402ff5400060800199a27e2080340800d0101a5f8809804e1e8002e0800f533eafe4822a08009d90232b880460809af70022bc803c02ec740036080384b001e48802c11f690001008010910045f08002081cc030003ac80709b43cc00560815fe9000ce080c008006410107208004028db8004e081014b0000fc803008030b9000a1480360d40100038028a00001e0f6af40130080010d02b7948122042520011e08000830800097047cad0188bc7f74007e4a009800c41fc1d000a8,
  0x10c7d800a8085bfe700002880b40800de500311080a0085890024246565c00a203d748001c0800611ac8450811c24e158015c08000670ed620824605851c0064080e4f50044f4800c0225fc00f03b4fcc0014080188f077cb480180801993010d2c808e080141b002ee0806608107fb0001bc802a08000ad080020b078541006e51f03400186df4a40022073b30006608010f3165f9c8024081bd5d0013ec801401a284001c0b4fcc001e08000ef9acd40804802b11000e6076cdc00be0800e2f018d088194080819b0010c0804c0803d43013c68801408023b101d600801c08516b3000108801856a43801e8080098fd7efd880fc72fc70024604dbcc01d420bb94000c080052f01b35c807c74c09400503949f4004608002ef08008710055e10074bff3c8006408023950017d0806c080090722c7b8802408006a30061b0800c0800e272e09c8805054d468000a,
  0x80120d008004802403ecdc007208016ed001a10801408011c300249880ae3b59c4001c022524013a024aa0002208054b30012cc8674094159b000014802808002f508002f900b965006e0547b8003a080630d000c2480a4d10854001c084219100003c801e16276800660b5e9c00b60801b650022a0800a080013320ccac80800802e3300055c802e02769000320800869047f0c801e08228d9000070805e0803871000a748002690c70004009b4f0004a0800eb9024bfc801008fa5400240833ba500032480da0588a0017a080b8eb0002bc80fa42880800e0084280f000058814808018350f2f28805c06fe3000100813a57003b1080c6080101f2e7eec801a080003508002d7071651001034b75000a208006550068648006081d7fd00072080c80254f00004027d9800c00802a2f0536e881260803901002c94804a2b05b8004213343c002a08085f900037080044011d80080,
  0x8008cb002060802830d89002a80807741000440813c08004fd6b4618803808000c5066cc8801818186800341208400030080064d078060802c12e4c801180ac63801dc11c360002a080b131000dac801e02fe9000180800b2d1dd1a0801208043af000a1c807e0890a6900004080361374d4000c368adc00720801ab102039880364ba204000c08216b3001604800a0800b1b17ea408036080116339f264800c09247f500003c804e076e600024080033701e2e880600800b7ba24ab88078080011b2d5898802608001b703400c829e32a6600506b3de5c00ee08000531f6548800c0c50a0001aa7f1d4002208000670b90b880548d0000005008002830651e0808817f490000808000f10115c080100806863000360800e04e844000c0802813000f5c803008025cd000bd4805802225400b40801d211668cc805a080035524c84080140801b59002b4880e4080005908000d30db8b1000a,
  0x8001af38880c801a08004c7036358803a0f37a400780801051004554803c08004a300858c811a0800167430e1882582cd918016208017b9005124830c08001fd007a64801a554fd800280800c951d9a48800e0cf0f4007e0817f830006e0803a2b4f4c00d408001610406dc803005f32c002a04ff10003c0804723020468806601e124003c08000fb019fcc804c0c075c0014083fa690001b4801e08002e37b4fe8800a060fb4003e080103900e2b8800c080014b04985080062d9dc4000408008234ce33c80800f4c7c00b408002c500cf44801208003ad01019081720b271c014a081080500085880d2180001387720cc0500805c2f016474805408016d90051ec80dc08045a3007584808008b80870000148126080078d002b7880be663b1c0168080657d0003b48090082e8cd00090c802008628cd0001f480ae07e7a0012a01ebac01160800139056ea0800a0806f8f002f94802a080007f0f2b08808c,
  0x7ace18042a06c804000e0802507027de880ba023e2400a008012af003e94815c080346d0011f4804a080092f17c878803c083f9dd0000808034080009708005b30198d9000e148fe4004801e0dc003608000b503800080dc0644280038190e38003001eb98002e03f0b4008a07dc8800f80800959001fb880040829767000b10800e1fb6c400101deca4000808c982d00001c801010158c0056082d251000688801c0800aab0d4c4080b0080024b006920815408004d50deb5884a60803775000e6c816208040bd000e08802e46383c000608212a10000c080122117c40024cfe97c00060801aad02638880240800907003480801e08000ad01f19480120802abb012f60807401ed78016c1b61e0004a083955f000134804206ca5800242b060000360875e4000c2f8dfc0004d4abc40038100004f168dac80342ed604002a08444b30001f8801e,
  0x803091014ff48042084648002a2788ec00060843d89000198805408003ad2bd43080de082b6b10008c48030080374f0070a480780d464c00c0020934015e08172f100032880301b968800640800685491700803c63fd38000c08009ad011430803608cf34000ca552bc001e080283100a4108062080031d04f2ac8096132c4003cc02339802dc08709570000d080e40800ae7002918807808013070a20f880220483cc006c08033a1051bac80080800c83001e14801c08075d90002f4801e08052190169388054163a10001208945400083247940004080a0e5004944800c08622750000e4803608003551dc8508038080021db074c0803a0fc0b4001208004bd1519688020080d45f0001d880340ef7000060080018d08001bb0c15c100b40800b1502afa8805408007cd6fea30802c08069bb000e18801008011d100109880060e45340002020a98002a081e04900013480589064a4021e,
  0x800b890015b080460807dad00144c804402e4cc032201be280036080003b08000c12e128d005407eef4004812488400b008135d700295480d601fd58025e08019810024cc80120810a8f0004f880c80804813001148803c0811aa10025c0804008001cd0372c0808c4fead8006408002ab03a920801a09b33c00ca080b9890089588062025bec002208026ef0058508008028280001e080010d228bd48016080008b02e788802605af14001c084867100018c802c080002f080061f06391d00120801c2d00cb48802a080770500074c804608006fd012d08806208015b5217f6480180803cdf00f8e4804c52de7400960800049080085f03138100a41fe368013e0539cc009408004cd0084e481100801021005c5c811408013c300ddbc808e0c25b00026026f5400c45cd71400c27da38801f814742800e404e3e000a208002cf008c5c802e9cf780000c9b0b68000e16b1cc0028,
  0x2cc10001a0dabcc0004080028708008cb005e2d000e0307e8002a0801d23016cfc85a46e630400204c24e40018083554f00038c801814e504007c01c62c00120a82a0001e0806929001464802ac7d1f0002008016bd003cb0807c08189550000d8800e08009a90287a4806a2b94880006080dd89001a4c801a08021a10076e8800c090bb000e40d31a80016450fcc001a08018c1016d3880824fff4400c008012d10124bc830c08002770ff4ec851c2fa2640014d115bc00fc083d5230001f480540291c4000601d240003465a9d800509d8788000a08015cd006a148002126b60001808002f500abb08054196918003406e220004a08003d101ab3c8034080183504842c801802238c0044081c51300086c80461223a000621d707c007008006bb0537cc802010eca4018001eefc00040803f0b01a6f48002,
  0x805f7700618c800603d7400024080028342ddb8800e04d4640010022cd4004a080afab00239881fe080631700774482e039702c005a080035b00ed18803c080377507fa40801808016450340b08020082657b000af080ae080f227003a24803cca78ac002208015c11bb898800c0789600050cac6000054080dae70010588088145938011c28cbd002a40800397080065300a759000204d5640064082d64007e0f4500003808027e3000f1080540807f6301329880ae181afc01d408050ef008d0480900806c2b00bccc81f80c607ab000004802e0817edb0017888054929b5000a2140424004e0801cc9015a50800208001fd0abd24803a28e4f8001e1654bc0006081b2a70015f08018080059f04d400808c57f2f800e803bad8000c080007108001250a89010006080413f000894805660c038031608048b9001fbc80b0080094d1608dc803010993400400800f472ace948006,
  0x58a85000602fe5900084020ce8006610743c000895cb34001ed3b4100012080065b002684800c12ee64001c08029030cebbc803679f53000d2080c97d001e6c8080100dcc01f00800d038549ac821e0802ab901469080a00800c0b004bf08044059788002ad1c19400046021b400620800a3d03d198804680f45400381ac20c006608019b1007d0080fa080001d2b24ec80c2b7bd9800100800c2f010c98802a034b6c002a080036d00ffc0800e1b9634001009f4d9500000c80a4080116f002434801e08001d317870080ea080102b5b1c8480be0801bc5002af0822e080b8930005dc82fa080095f8982608164080690d023b488096082c99900016480460873099000120800e081603300140c80786e2b74002a0800397004a8080120c03ea1000004800a081ab9d00013880d8080d3970007c8801e307df4004a0801ad50666f8801c0800de7005af0800e4296d40094,
  0x174df4000408017c90053f4805034f0b4002a0f2e40001608002bd240c3c8014cb0a1c003008006cd0414748072080139f0017088100080022300b65880cc080098f6bfc70830808000a3045100817485a1c8024a080032b0132fc80ecbb5e140054095b2bd00001c80180c5ac4002408015cd001264801e0fac10002e624a5c007e025c38002c080f8dd0005608046099569d00000c8120789b04000c3866040006111cf00014080007f15e0c8801608000e50255cc813808039bb000444801e480630006e080a7ed001864809a01abe0023608043b500568c836028b04c00de0803571014078804808050e3001f28803abb55940062080055dab72d080ae027a54001c86b9ec0032082d1870004888028037848003c08015490188d0800c08008cb00edd8800c08002b3026d008042080062300639c804408ac97f000044802a087b4450000a080040800e1700199880b4,
  0x80184d0012748030080205112e9cc80b208006c502dfa8801a0cd41bb00000480100800f3101c674808c08013570076ac821a082d88031a080141b2f79f4802808002a533c744802a0336f0006e080c44002e0800617002d7880d208a46bd00003c804e079ed80014080042703cb308018080085f09d960802408002ef005008805e0804a390046ec807a0366f8001e729f040006082a2590003208078082e95700023080340f0498004e046f8c008c0800d21017944807c05c064000e080010f3e0e008010080068301902080a425fc18011e0829981000cfc842c08003d10bf75483fe0811695001198805e0812c25000aec8006080096b02cdc080060807ed3004a4c800c0800f170059dc80380887649000034801808fb6c0006090924f000010800c0800e4b020918800c080064109f9408088321690004208000df20e7c48006512ca00090080565d00408080a4062338006408022a30192f0800208d65530000148018,
  0x80108700180080264d1b9c0040080008308000df02886d01042300d4002808196d300108c80a41bad840064080023391ed5c804a080027700f59880300873d7b0001b8827008050b7004598822e0b85e0b000004839652fb70000a05c9f4004e72b34000360803e1d00755480080d276c000408065a501022480741ab24c006408090fd000b0480120d17d8005a080892d0002dc80660839b6f000708800c163ef00014080067f05321880524989fc00242a20c4003e0929277000040811a05c5ac001808002f9469aa480c00f28b400664f1530002e21bafc0078080013900ec9480a403a36c019c08077410005f480a89fffe4015c08000ad01b60c802c08002930373cc81362752080128087bd1b000028821a080da050001d480cc080ecbf00117c803811f8fc00180804e1d008dc4800a0800871055d2880d4808e80000a91dab4004a01d2280036,
  0x82b57d000124807008079b101424480144c930c018a08155570023d081580800a9f013280806008000352479408030075a6000660805e9f00052483d20807a9f0002b080ca080094d3c426c804e0815d85002dc080d4102fc8003c0b69200064077a78001a18658c010c0807415002244802a1520e800260fc1f4000c08ae6f700008c80340800a9905b044805a081c7d1000f48801e0800ce300a7c480b408023ef011844823c1526d400040801e25001f148024080048bb78c04801a0825da70005c880300828c250004e88034080017b080035b00fa5100142913c80022033f3c000e080095900497885e00872b8006c02f6700102424fbc005c08009e3001f04800c42698c001209f7b800044d3670009c04a62800200800043080010dca9419001c0801b9d01ba80800e08001b708001e70097fd001208000a30644c0801e08003add69cf4800c0800115032c8c80041b3edc002c080b80f001ec48046,
  0x802593001594802208042cb0006a8803664653c000608001911d9100807208009230022d480145418c402fa080002908f60080240800f0d002c38801c19ba8000660801f3906534c808a04572000020c98ec003a0800a633409f8805008028bb00a55880460d58dc00020669b8001e0405ec00280800bcf8b9674800c081939700018c8060b5b6b40002084773b000050803c08605e7000208800c0806b0f003800803a08022870152ac803602a2a0008c0800649080074b0029c900d808017e90012e880b40e3b7000be17b8e402b2080103f0928b080c012f5d003a4080018d02781880300843ebf0004a880160a4d84003c0802d610013d48018080446500875480420822e7d000090804e473214000243fc90005a5f84d40010084372100012c80080518bc001808091f30006bc8046080030103579080bc41d818000c0800de5002840808a22667c0022245d48000e,
  0x80134307d840800c08006f73d8e1880760815aeb000504800c08001f700f95480b43e595c01220800d01016e5880060801ebb0008fc800c0841c40034168ad400242f8e9c005002254c004e12ab9800c008fcc8000a08002f92c07cc804890057c001e080102b010d58804e343cbc00660c0ae0018805d97001bc174fb8040c08008a551be80817616c1fc003c080083f002b6c80040811f51001bfc80060800bf5347a4880060800dd30039b480240856d5f00012c80500808da7003e6c807c9b5b6c001a0804327000668800a080077300378c8008650a14000c082a33b000bcc806425416c00200c439400ac39368400360800c9d5ac2a0800208046130006048004a13bbc006c080349700063c807e08005ab564c00803607bfe400080802f6f003bec800c081c94f00155c8096081059d00134082d00225a0032803c2d0003608003712389ec8014,
  0x803ca70004dc80061676d8003c0800d81457d30802808038990368a0803808db30021402a3d800aa0802ff9000f34817e09ac9801da08216c10004a48042413a0000e41731d800ce08002d70428e481120912553000048815e08304ff000a6c800c081a69f0002548010c5e20c002008002e340d8f4804208024af002cc0801608007ed7e8d6c80503af96c006c7c7fec00960800b8d002b1080100234900042038e8c00e6080055701a68080700801acf0af26080120951b400502412740004080062b0027e480b00800fa701facc803001e68c007008279b50003fc80620805a2902707081542c05c8000c6c381000c608353e3000054803e1c11c800460814227002e2c80cc08001df0af2848030080b6a50055bc832607f92801f095e338005008196f70006e8801e0830181000124801e080040f02b7e08030080048b00e1808076b723ac008c0486ac00de,
  0x5f694002a084d6fb0001b0805420c8980020051838008a029f4400de080000d116ea88040080b4f700028880060807b7101179c8044dcd6bc024a12dfb000da0e3d4400de08001c9016e20805e082657900101480a40c310c028008003e55be0cc81c8080490d049cec80060801c2b00390080540805a3b001ff8803613e75c001a1c82a8000ccba8e00018492e90004202b53400520800097022398802a01dba400ec083b94000c0802e9d001b74800a0800f7f15a470803c019f68002a03705c02240800053080038b0722b5020a5ea378021c01c85001b63ccf2c003a08006230071708084080346d000d6880567c6afc00dc09c061300000c807809654c0078080003b480bf48020081a4c50012d4800c28d7ec001c082b2950004ec800e080018509e78880822347ec006208006ad017710802808013c305ca60802a080076100d164802c,
  0x43a5c000c0823693000adc8018162d6400360354e000105a86400054080501b000768810e026cf4080c0800a630028348010045fe4003c5fb38c0026228200000c03fe9800ae0264ec00f001e74c001608000a3830b80800209407c006a080144d0062b8803c058ad0000c080023b0317b8802008002d72a9ea8800c0811e930001c0806c08031d50032a8800a019efc0008080025103091c801c080013d03b9dc804208000b50181f880bc080076d0bf57080e2082c563000114815808580bd0000bc82920804d2901a298804a0f775400040800e57001434802a080015d0236b8803e08003b900606480060803b5303c38085202e3ec0005008007b5ad92608034080016f08003fb0204a90032115b940012999df00094080236b03efb8800608013d90a43ac80440807edf000394806c0804f7b001a2c800c08038dd002644801608038570168d880420256d40018081bd2b001dac8030,
  0x59e9800aa02aa6c00180801d890083e480360800977a6974880c001ce58000414e5c0003c030528003601db2c0018080007f0ba1ec80060340e000c008003d700f960811608002dd00a13c80900226ac000c08005d52d7e5c80ae08002ab84bfe0806a0814fad0006e481eed7ddd00040080064701dd908020025e50000a08321830004d4801208007bb00e3e880f208025f7000a24805e0801f990993a8806e092090b00001c802e08000ad08002331064a100500801b410ac0c0805804c2f00024080269b00d218803808035d500fef8810875ae2800100801ca3163878821c080064912f2d0801a0819f3f00015481ea08005d5021f48807a08000a705c27c800a8ac720003c080009d4d28788236145b1c01320801a05022c5880ee0bf6040150adb974004808005ab00a4c48018276aa4002c02206c001003dac400080800abd023efc802e01f7b80014532490001e,
  0x4426a40036080016100b718801a0819d9b0002e48058080ddcf00035480724449c002360b9fe0f000004801616ce48000201e2a400700816ba90012e48054080159b1fc134800e19fb800070080045d0241e0805001a500004008000b308004cd02628100061b1d4c000e08026cb0213388036080019905b4ec80100d8f6c00242e1ab40008081d03b0008cc806cb2cce4018a65a49802f40800269080042700cc61020a0bf3340026344cc0000c080137b001768800c08039290476b08072443e94000a0c4668002c0847483000040801e21e18c0012080215b01a72080520813b8900093c806e19e26000a812241001300802e0d005bb0815201bff4000608002816de28080060801b230011cc80220802089010890801e0810127003864805408103cd00051c8024081033700252c81b208735490000208148080696b01b990800c0807b370026588488a618d8001c080238f000690803c,
  0x800be100212081180803eff0179d0804eae4014001a080033d47f9e0800ac39f84001208017e90196f88078080103f0030d8801e08008ad07ad0c8006083859700045080380802c69024ac08004080004f10c308809c080008b06f0008050080026b654e208042382624003a08009a90051d8800c080144500da70801ed783a40102052e3000980800409019d20806c0801ef7055448815608086d700058c80342dc114009c08034630036e4815e082956900010080660806965002abc8040a04c4c02ac1fa04c01e2a3f5e800400cee6800120800b7b03c5c4800208020ff004a508010080e027001590804e08034e1021c6c8056082dd80004246780007a08030e5017e6c803c08000f1080032b05c65d007c0207e4002401b8dc0002025610002a0803c6500254c8012084d49b0001a880dc08075910070e0800208021730013b4847a0cec9800e40834af5000560805a080098900218c8160c5d1a4003c,
  0x8002a5ba0d908012080090501d7f4800c08045c7000bd4803a08020b901cb6080480807d9f00fbd080320c1ec3f00000486226232c800440800b6f8c24e0800408000bf08001330133c9002c080089b08fc80800c08537bb00011880121c293400460800449080063d004159000604116c000809d1e40024080016f09f54480482ebe2c005e15e1d80008455638000a0e2c14000c08000b379254c8024080158300945c806888cdb4005817bc140056081239d004838806a080492b0003548012083f9c5000060804407d938005a6a3c7c00a808099cb000b9c81c80804bbb012ea48054080c1010011d48018325e64010e13d1b00654545ca80010081de4b000108801e08028d9002124801e02061000182cc1600038db29900040080076145d2908008080142f0015e0805e01d964003c0bcf0400441462dc001c080002b0617c4804408000ef0433248034105144006e,
  0x2fb08c001208058270170888498080150b007548800e08075d90014cc8084080072700304c804c0800bf50022ec801e080af99009240803208388fd00062c801230f4e8001608013bb001e3c805a0801ec504e4f88020683e4800280800a81198fd8800808000b514fca880cc080008308001bb01e3a1000672bf1400820859a550000f0800202582c004c17ec2c00ba0800095054a8080180801c4b03ebb0802c0817ec3001138803c0800bcb020780801e0812c71002fec801001bcfc005c6f994c00220800cb3393b588044080006b09746080483c8f30044a135104022eda9120001c5c5098003c0801051004d708036081d2790000cc801408360230006ec80060800445c48c10804666ce4c00b008000d30684ec823e08002bd015948800c080002f236e5080360801999013bfc806e081f16f000da8802808022910224588030092ef80020a129d80024080030508003290073f1001c0800617053f588054080048b72c1b08050,
  0x28000073ac99c80289b8aac004a081a957001750800a0801471223b6c806047f7fc004e15ab00025a01a3ec000c4c9abc001c08001c100efc4800e0800aed007ae0800a0800a9f080c7c80380802683002c9c805448901c00461399c8009c08002a5011a3080260256240042081fc270016a0809039b5000054c0e67800a0019e48013808006df004db880266947e4024a3829c801dc0801517005ef080a60801645017cdc8012127560028422424800120d5c14000c6ccd7c00c403e64c001801e4a4004208060df00ff60800208000b3041d5c801c086789b0001148002080138b001ea08036080b9b70002fc807e08052eb003a4880b8080011913bdc8806e67ffe400045b0a1c00360800065080bf8800c033420001208bc8ed000024804408c37c300008c80b8080028d351d748032080179b166460805808231d3000e708062083b4af00008c8310,
  0x80fbe3002370804808005ab08007ed003de100a22dc5dc00f2083dac900018880e40800683002b90800c0800eb143cca880100802bf9049cc8802608081890020ec800c5b500400280817a1d0006cc8080080f175006494801e0744e800b4c81ee0043e0837ad100031480540802c9301130c800c5664f4003608fc18015c08008adc83b40800a100002907224c806c080052706b7248008080429d0022ac802a04669000ac08003d718bbf88026080e34d0003d480180807e0100eb84804208002e309fe9880042d8970003c171048001208032a70009b4802a15e52000800800fbb1f97e080b2080006b0303cc806605de70001408004690244a880160ecab400a80822a7500015c81f4080034702d16481ba080121d003d5080300804b430012f0802a08efddd000024806c081032b0001d4801e0800dd303181881dc0295f001364c842c000cdb9e94001e01f3b000448bff58001e201f8c000c,
  0x8018c101ce90803e034684007026d60c015c1419b4001e08bec000300805afd016560803e08007f715cc8c817a0800a932a6a30821c08593c90000988318080038b006b08807201cdb400220494a0000c057468002027d888002e080a4c5001314802a080024b009df8805c0476e0005808004254427d0801808016b5085bc080726710dc00200800b9b00512c80c60800665011c908018080008b025a608094c3d728004e08035e700f00c80060804333005310808c2a227800c6080fee90011ec83dc0874ec0026133df80004080006b08003f10319e100665eeb0400146406dc00280800301694e6c8018082df59000114806608000975b4fa0803003dbc00018adeb30013808001a5028c2083800433a000760800acf0030cc80020979f0000a1c3d4c003208228830000c8802a030284000a080006d140010803c0802b33001d58803e080f7f10002ec80d6,
  0x8006c50b6100800e080078b0228dc80be08001670800199011e09005008001df5f7c6881c0bd01c8024c080008b01af708032080146f000cd480ba5cd0680030080cf6500257880160801e89000ad480127991280014080015d0394008048080051b20ec10801e130234001e080abd7002d6880100238980026630cbc011e0801aa7001230801a0800c73004ccc80c014191c001e4e7c6000640cf9a800ce06531400360800ce545de10801e01e46c0012080023b0f66d0807c08005a73c4b1882a2048d0400fc08002f50f597481ba0800e2f0082688120028a2801c4056b40001608011c5000da480240805f570119f4803c080135702f094802a0800397006a8080f2080018d021ac480042a216c001e23d19800204fd37800047ea5f000c8080d495000580801808e1f3b000010801808047350135a0801c0800dc900cdc8800e97460c0024080a37b00079480300802f090008bc800a,
  0x16eeec02e8331cac017a8f018800cc08001e700806080220800ef9069edc80668078700032080006702650c80220307680024080006d0800107910aa1006817437000d20811731000a9480d00e1804008a02974800482012b800020800b03006614804e58b3c800ac05cbb000a405ebb8006611074c00724e3aa800040dbb10002a0bad7400300863af7000024809c08133810002dc803001aab4009e08009a321d79880fa057ef400aa27c4a0000acddd5400c0029c4c01b80802ec10098b482fa080562f0006e880100c75d80036080806500027c80260599b00034abe0580008db38680042081013300016c808408113ef001edc8016080023b0b69a080743de8f800160800419003c3c802c0800305005144812c05f194002808001a5630a4480720800185b1ec88828a0800649007f5480fa05d8a000f0,
  0x8001370187888154080021d00bc10827808043f100ece080366011b400040802a5f000a2c805403ab6c00740bd30db0000048046991c5000140803833000cb8819608046d500291c802c5d0604006608dc3a50000288018068798001201a2dc0016080064d018f1880324440ac000a08004d5035fa0800e21fa7c000a0801145296d90800608006f7005004804a080be25000c708078755ea000b402441800a01b2d7801080800be90cc6d8834408017a50072e08022080122303884480260800223426fd0814e3912e4007802e41c003808203db000dfc8016844f0800420803be300234c801408016391cd7dc801603093000b6080153700bc8c80c06d268c00820801da50037e080ea0813b4008699eb00000608e669900004c8018081228d00113c802a3bd3b0003c080189d0f047880120802e850a2e8c803ac6b6a0001e0c042c006c0803fbf006c2480c8,
  0x80180705c210801c76f6f80006027e04006209092800de9428140220049a04001a08015290076a8805e0b9a9c00840843b4024e08035e700408880225afda400b480afe400cc08e2a0b000024813807dab400320e9a2000040800083080013902c029005a0cf62400140801069005174801049b4d4007a060c68010208041bd00247c80366f8bd800040800d2d05e3b0801404005800060e7d1c0004080263503ea9c809208000bf080014b0740f100540b26d5300000881322d7cfc02e208005d1007100801618dca4006c0d9fd4009608002930247b080440800c11014b1881200800139014f08811a0800287009664810e085b2710002f880362f4574012a0556c8002a080a057000fe48012510480004208000b307bc84801a134df8011808061c700db48804e08003d700a3448012019ed80036cb609400181065540122,
  0xb0d880003a0803b21000f848002080005907be0880169496bc00060868d3700009080320800e09216fd4801608000971782c0803c065748002a407b14005003ccf4000608002694058d8802808024fb02f62880180e1948001a0802dd3002cb4805e080016f029238802a06f6b40056083482f0000c88046080108500369c80cc082c52100006c809c080089b0059c4803c1b5d3c00cc0800eb1008cf480a408003b303185c822c0801ddb0d6bfc80ec080a6730002bc800a081a6810005a080e61c7384004ea5a8b800ac07a3a002fa0201b401b602bd40005c08071c9007138800c08073df0017b08004080226703fe88801aa12064003a080e16d000240805a1e3564003208052190002c880060596fc0028023904000208031ff000cf880ac0324f0005608b804f00002c802a0800ae74df710809409c80c5000018804804a088004808059b1015288810a01df5400a2,
  0x3fb880000208002810291dc80b408039e50037cc8012083fb5f00019081200802d430027d0802abbac9c000408007cd001d7c800608001518909b8801e0802b3f0010a4804e080317f006ed0800c0801e8f021c788072073494001205fa90004e4486bc000e0be88803a864ebc8026a080091d01edcc812629148800d20800cfb0295c480100815a690011ac80240802cad027f8480129646680024081fc49000390800622ae8c002408003e5080074b007315002c08000a7075c3480221d07c000060810ed9000624804e0800611012e28802a1afcc4006c3da04c002a08a668d00001880c8748bb800761ee0ac00a8080049d00e13c800208002931dc188800608020650122cc802208022e50114a88048081066d000738800e08040870274cc805e0520b0004e0d274400260809da9000ce8804601c7c4011c051a4c00a2154ee0033008001071bcec084500800c910146608150,
  0x807e6b004c8880540801cf30010108004124278006008002930457f880a208102bf000ce4805a0802f6f01fb3080085990e000040fc2280002045e440046b47cf80014051020000608003050f9e0c806c02e39400f4081732d00027c80300803df3000a8c805c08001e700fe5c804c0808d290001bc800208001b719cee080a2080049d17b32481567f83b0021008083a700059083540801ec5023c7881ea080007f24c2f4801208f6dc1000030804e670a34000c081bcad000c9c8050032a34003c28c54c001202a1c000580803f7d00bfd080500505d00034333858001e08001330cdf8c80a208014d5144d38801a0c67fc000624951800240803d19002a80803a3bf6c40038080023b0c715c830c22ae2402c40273a402c408006a10030d4800a08058f900aaa08098080587b004a30801008002b3006a50800608006a30e4bac801808310c70009e48002c39b500028,
  0x802c3901f0b0800c08071ad000e8880129bc8a400540806c7700318c8128044c9c001e04e380002a08011e7000e9c801cc105b4000e081c93d000998804222ff3c000608001990152c8801c3b8d100074d9bbc800c00801d1b00def880460803bff00927c800c02058c000c0800329040b24801e0528900042068b1400b608003ad4ab24080c6080003d0593bc84f8080644f01d3cc815c3492ac012c083a26500026c80a2080b573000790801e1f6844000a256c2000121d75f40050098a1e300001480220eb5480036a2d404000c31815c0048088d17500005480120ce220000c0d9638002008001010bb1188028080002f1cdd488018420078000289c18c005e0390780024080008b01e780800c1eebf8002408001cf02a0608032080214101e61c80ae4683a004c6094dfcd00000c84be0fedc800520849b110003fc800e,
  0x80157d08f6c08034080010103f3d88024540c90001208018b300993c8074ce398c000a0801181007770800610287c000c0800bc31c9d34800206edb80036a2675400168c75d000722097e40006100015104a4c0803c0228a8002623129c005403ac7c01f008019b10e193c81ce02857800360421a4001e0380d000c6080b2d300044481b60800cb36efa7880c609b8a4001a081ed73000128807e080340f00cbd4802808006f10048e480860800e1d0011e0800644dd240016ccfc480062648c1400708d83c4003208007d3109720808408006df0a23688100080b4e3002aa88036080595700066c8086a3d960002a08042070008d4802208013eb019a888008080be8d001c78806c080078d00c76080a8080014b041950805446a4280060080179b005278813206763c01f8089983f00005c831c0b7b1c00a8080071300e334804e0804fa90154508120,
  0x85b2350002b8806c262b00001e171144005008023090359cc80be02b0c8008421b760046e0800955004fd480d208002ab0154e080147f3b280066081970f000d84800a113a7800080812aaf0008d8804240f46c002480e814008e01dca0001e080422904d5a480c60800071020148800e058c4c005a498bd8014808c4a8000c0800107014ee0800e053e3c003408001df0f5a3c80126da2f8001e01f3a4000e2bed60001e082146f000a24806601b48800f4100a1000b00803b2100af90814408a998003c08018370024d085fa09551c0016294c30003001a190005a080036d0cf3fc809810000530b1454807809abf1300001480520815ad9000588801e622cec004806711c00180500340024be2624001408200b10000bc80a8080015b01505c803401cb54008a0800035080051504b42100481066500008,
  0x51889400ae0804c0100044880d860ed980076080132d011acc80020864e4f0000c88012216c3400a208007370a6ae0800a080252700a8fc800216b988004ed091fc003a080026b0df1b8800208001c90844f4803604af08001c084b089000090802a097556700000c801e08005d100ccc0811402c2680012085ebd3000054807a74cc00015401cea800b40800025080002b0e23b101b279818402da080043f0412c8806c0801f91047a0081e205ed0c007e080021d03c8c080342bedf8001a080013d010f0c80b80804ed102cf0480140825dc9000394804c0802f2900051c80240810e4d000bc48044019f0c001e9c6998000c31b530000a15cbdc001a080062f0359a880042b6500003608011fb200154801a202fa0004203e5e400700801273019a34800c8fd5c40038081736f0000dc8016db358800ba3b69ac003609f8280042300000389937c8006,
  0x9e82e40056080658d001270802a08000f10248e480a80816fd90011e480964fed400082080033510c32c802602fdd0002408006fb0072f8807838de08004208007730d6394807803157400a008013af05bb6c810e080013901a748805a080c18b00102c80ea9b8920015c166998043a0831b850002fc803002e42c00ac0801777023d3c80aa53282800180803001000c88804ca265a0006e0de0ac00281f989c005a08000fb6eb5008050081878d000fe080a668a90c002ca1233c007e0a4240001e08003a1027ed4800c035a8c0082080088305e818805a080285b00a134801e6482e80030022e4800080801b7f00d8c8800c08022390a08708040028950001201d7b4003209590800c6080610f000a3c801cabd31403720800dff012fc083ec08020c5001178804e0ccd04001c0809e3b0005648030081b9d7000504807e04eee8001a,
  0x803aeb001734803c16a88c00081448cc007008017f501a25c8036039060001e0ad0640018080016108003ad03e6050002080147509ca90805204d1cc002a0a09c8005401b93000320872eb700007c80a20806d9901bf088148080008949582880d40800745003d90800406b928002c080025f080033701049100604d4550004002eb90009c19b64800180812a5b001c688032080115f0132bc8040080004f0800259080e2d00020800dd50142c080360811933001de480ca0801471029f4080481a4b1001d404765800a2206cc4009808185cb0010dc8072041390007c05ce080006080051b016fec83d80803c5b025bcc801409298ab000034801208005650741d0808a080002523fc548048836d14000402f7b4003827aeac00160800c3103046882c684c01c00340800b510291b4805a0800955362640811c122d880024080015b08001eb100241004006e7c0003e03ca3c0004,
  0x31533c0060080037701aacc80e408004ff17f1e4802403477c0014082a1190001c480100801fd30595ec8026085d53b00007080220800b0302d0848006080023b24a8c08020064f0000280802a13003b108030a4d9300090226bf00014087248016e080416b0028e482be084054f000190805e08008e1001ee4801a0802a97003d4080360803607001bdc8046080064707f338801403346001b45dcbb803c008020ef1650a880301371d800a40802581010ff08010081b4af000090800e411014004e02fbe8000c09e860000a09d17c00080aec2c000408013690d73c4806c080a1c30002f48066083593b000270824809d9c001aa081952b00029c802408000651d29648054080011b04b76480b2080b9e70003d8803c0800377011e208012dd4dd4000802d0f400040801e01008bbc8026160d7800ae03b9ec0546080006b99b3b0802e08003fb04b294803c08016af00470480b4,
  0x8003fb0068c8826a08042d300c9ec80a808c9af1000064801643f8180020ad64880004080136700a71080068f5cec0072023f400074066958005e0233940006080b249000390800817a400008e0818e9b001a9480f8082b3190000ac80ba0b1680003426b5d80020047a08000604799c00ac080c640548a6897c0028080018dc1764c802408026b3031a1c8024080310907ff5c805458ad24001802519401b608000890684c080080800c415e09108046080669b0005f4801e60f94800028469bc001607be280012080021d0c7704805a08002e305e1a080080800fd3450a908060080478701ca5080307f68b00048065420005408008e1002f1881c808024cb0078f8813e97a5dc00f6408c80000a084aad10000fc808c09c9ac007e0803f5f0003b8802e0800b3f0069b480300801efd0009b48038072c340414080207d0008548088,
  0x80003d42f6e4803604ff20000e083d1a700064c80361433a8000a0811339000114800808017e9014f3c802808001a308208c803202404000340df5a8001e080026b00aaac804207de0800181c43e8000608010f13010a48020892f9c00ae2d55c00022080028300876c801e08002410171c08060080003b2142008086aeb71400402461bc01dc080477d01175c827a33901802761b735c003201b818001c01cd40000c053ce8007a1363240004080578901e33c800208002390a13d8801e08010c902867c8016a73340001e08012370096fc80260804be30009888046080046901f734800e0800c0705845080588866e000a8b0e05003145c7fb80016080a28b0001a481c20c6408008005e618001eba8284000a080033710c068800c0368d0005008006fb0fa4b0806601afb400640800c9d0b79cc803808000ef0f7e1c8132,
  0x1baf0c033008013d5019db48088ae720c015c0811645000ad480420808ecf010f38802c08037c901d4e08048c71230008e08000e30233c480560800b8d0037e880520b1c9c000c36d4340006080d4a50009c080680833f850000d080e402b59801c20b255c0016019ff800300d108800300bd7c80048080109d04ec78806608001370306fc808c0801d35002884800c9e87440096080024bc1f28083100815161001f2080140e0e8800900809b2f0042988034858c9000425b377c00aa080038b0800503006e7900340801fe716a430804201a2a40014044bac005204b5a000021c9a0c002e087fd390000c08072080a243000c9c8078aa13b4002a0801cb50007c8803018bd18006e0ca8753000004809c08010f30021c4805208048cd035e80833813e17001b60802683056c3c84201228b4007279fd8000120800047059f7480040803e6505b4ac8024,
  0xee4c40032082d1ff0003c8806a08127df0011348014080109d0178fc801e03292000f608000df09f95c80360808d2900023880ae0800d4f0c4d148060080023301342c800a459ca8003c3237600018020b50020c0a214fd000008804e029af40058480a74005494068c002609666800226ca8fc0006080013d03d8d8802652b98c00187107d4004e06257000641967e8005a08004c10092f480020801d5d004730808808021a105f3a08128020150020e0804d5900300c823c080101f07e9ec80fc080020901be448064081412900195c80f61a26b000e0080006108001a5403151000408018ad0027a88024c537c0001a089044018a07c098000805ef18004e375adc00660800b7b004c00804221ed1c0006071d10001008037f3000690800c15d24800b4c17fd0008408012cd00724880624199b400a2080008908000c108954100ae,
  0x2d5c400060802a8308dfd8807e081d5750008ac80321614f8001c082a03d0000c0802008001a5c1e800802a08043f10028f480160803e77000d80802409af380044039bf0001eb0e2d4001e0800d0f01f59880b40800025145750800408022210046688032083338900014c801e08000c505d088801208000e30800241121485010608136fd000138809c080006d0266408596080032b0099c48048080026b02d2e4802808004b1792444805008002b3b7be3480363e32880012080836900613c8034177abc002c369ea4027a96f030002601a2ac0004087ca7500018c801e080175d011ac0802c0800b470777f8800a080032903c9b48066083ec4b0006188014080387d00776080289105f0005a020f94002a074bc800960838b73000084808a0809751003f48802a080857b0059f4805008016bd0009d4802a021d000004019f3800860800f59005044807808597a100004c8232080ba5f0007388234080020b9ed8d0805a,
  0x8001a501cae8808009bb48003408013bb1bb8e0805008006fd016940801e08027730d924c80520802d4300ab60801e080006503a044808c057fc400c64bdc0001bc5d53f802581a2e8801aed5a734003008653930000e4800602a75000420800ce500804c804209f2b800d2051324005c08011c52e130c803008039bb025a6c807805aa3c008a5e91180100080016f01039880ae082195f000114810808044bf0009548050080009502a82480760882fd50000f080bc0800c5f002bb88156c7586c00ac0800acf02accc818c2b3f5c003e080029501aa4080b202b9d4001a0b9828001e0cfbec000a0a05a800327d24bc004208030c7095dd0800c062068000c0805bb10097c0800a76da6c001208006d90096d88042080648500ee2c816408001a508001bb015f75019666f7b0005007fd500142080044908def481521c45a802aa2b022401c8,
  0x8028670355c884803b3598002c08064c9020aa080044b0d3800028a97ac0028295ecc001e16ce18000804f38800240801e6d001730800a66fce4000e088093900004080340446e8009209418e3000014801c0588fc00200800a8179fb94800430ba3c000e080392500c6b8802a8e16ec00660442d80006305fb4002e1418d0006018000131b2d30809610000353a94f4803e08001010800281025c590078080122b0328b8800c064360002408006650417f8802aab4d3c004c08005110a62e481b80841baf00011c81bc0402440204080298f08c77482bc08077b900057c8060080a0ab00027c8042080029300a8c0805003e260004608008152180f4801e080156500205880960831ead0001a4801203664800d2080575f00a89c80062c51b800720ab946500000c801e486678001a08003970bf6fc801e02ae38001205c48c001c080504700416480d2,
  0x4107e400c85e75040048080068303bce48024080013d02581c803608001eb1a81a8801628b6cc002408193ff001dc4802080038400be60d428003207fd2c00ba08000df03c2b08004080d58b0030188084082f4a700018080300763200186124f5c0104083004f000274838a0807b3b00cc5880be362ae400f2c2a8f8002a080be09006ee4800c080100f002014802e40000034dd730c0080800f950032c08028750a50001a147fd4002408011fb15c50c80280f4efc0096bcd5b800c60800065048d2c80c00803f7d037cbc8048080efe900503480aa080008b5a6cc8802a034d2400180b05dc00646743ac001e080036d0c2400803e080002b080026950887d002802531400260848a8d000038800622938401087086d401e408023b1017154807e2216880092047f5c0018080518900827c807e08056f3007888802808006a11d43a8809c080037303aa7080fc,
  0x8161210001e4807810588c00160801357015798801409533000340802a6d0261a88020024c88003012bde8001c305070014414dd980080081a7e5000b988070080148d03508880360601740032129cb8002803a06801be08126590000f484029119c8008a12325400c4080b6470001bc810a3a7c08003408095e30003f0801208033f10030848036080267b0068a0800e0802ccf00056c80280800025160b6c803808023ad0031fc8010107fac00320809749001cc080660252ac00a80800301d0e314800415c36c0024080d20d00021c804e09acd7d00001880363c33fc006c0835d5f0001a4806208028210075b0801e7c763c0036030d2800ca039ad4012208ee15900001085e60800907001b3c80f8081140100034c802e080007f383d78804a080089f00397c800608021dd09b158801057a518002408003fd8af93080141408e800460801e1700387c8078,
  0x80089f104cf880b408033ad0005f08112080b1d30053dc829a9347e801381a08c802309a254800123b1fdc0172021de0009608001d308002ef01e475000203581000e82c80e00032080f23b0005bc805a79c8f8002263e13c003e2e06a8002a08002b3006a0c801235e49000304b1f700034080032900c648808023cb280028205c08005608022f70c058c80060800449c5314080120800e6b190b74802e08001610165c0801891017000147abda800180801433000e68804e080090706a41480340f1b0c0422af2df00072080cfd10005a480103006240008080062f1d4bb48036031a50004c08086cf00343880c221fc04006408e785d0000248002080076d002f4880fa08016d9001adc810403f5e40280080017f01d304800e1555f0001820e840003a08047990014dc8036080545f028ce0801a08057d300094c804608000bf021a208026,
  0x160e840018d308cc0002080358f002af88012043d6c00400818af70000fc802666d20800661b596c00580537b400140800e090013c480b808002a50800529008b1501dc08007c96bf65c80720806cb3004d38802208043c000608002f955ab988074196a9000281b6de0008c080299b073988800a080130d003bc4801e080071f0b5428800208007ed0070fc8340080c8ef0032c48036080018d080074b009439003608826ed0000248096212850001e0804679014db48002080fceb00067080545de0680052080264b04fe0c803e0b32f9900000882fa0996bc001c080091d42f03c800608358b10001b0800675407400120800257080044f00e701006212a37c00280804c8d0095c480120862225000048803c08001df035eb08042080254f0134f4804407fa24002e080153d003cd880140281c0004608167ef0000e4803828ef04004c4f0524006e05875000281fd10000e07676c00024,
  0x80097703226880120800cfb001c8c801a08008cb01dfc0801008007c32555a08026080011992051c815008013c3000d948376081370f000498806c080510d00b8508056080754d01c0f480060f0f58007608000890554348020680f4400040800265009d5c805a0b81d000240805a0d01300880380541780022c7566c026c08000d301b91c8006981a7000286275a0017c080307d01c228812003578800ac0801591003cf0801e0800dab021ad481fe65ede8008a5dc72c000608003b310111880f8080038f1bef0880660b04440018472cf400661ad880005203705c00300857e9b00003c805c077134007e0802683005828800408001b708001fd06114100265f2e0400ae080d57700299880360363c4000c079c3400400820d1100147c801e09d999b000018826008000e90242f882d60805cdd0004e482040a24e4003a360930002401a4d8005c08005ad5d54d0809a,
  0x800841018730831e0800a7b17b664805811f12401a60802a8b005a28815c0801bd110cf0080ea08d28c00fc3341fc00bec595c8005a0800823002e148008080029300e05480467525f80012080007f08000b53855cd005c080125f00122c8010080753b0014ac803608000131023008048080009701bcf0800655c404004a082c7a3000130801c2fc5980012080011b2cbd34801e0801b31010248802a0524ac004e1af29800d25c0634011c080e90f000524808a0b37db900000880c60279d400901638640010080096b010734840a0817fd10005a88030121d6800660c05ec00460800043080004f03e04100ba0393b4033201bf98000a0d413c000601d748001a081365b000154803c08000610e01dc8004094373100000c804208000d301419080140276c80052080045d0067ec8026080082300a988807c08036e9008b80803c079668001a11155c001e05e7680040,
  0x88c3e7000064807c02e34400140803f8b000eb48006080028106470880460800f290074f4802a78ba7800440423b000c00fa4f0002a4cd0d4000416086c000e01fe3800160801feb0010ec801e08000e9080032b053a910012080b1e50003e4804e0804a2301eff081f4100009d034288805808e758001801f75800bc0856be1000050805e05225400b406588c0006080005907cec08134080f8c9001e3880220298a400140800685018fdc801e0d225000428a3b2401da08003019cc338819205bb34002208077810008108306410f1c001410b66400100803a1303354c809808016cf001ff4803612aba0004c080007f057af881080a0548003055ced8004e080049d017afc80c60822d510006308036579ef40056327628005408074a70001f0800a0dddcc001a49d7f8000408000df08002dd042c6100200801d63000da0808814aff00110,
  0x80085f0f12fc80141000f400580800b9300135c800207bea8001605a26400060806d4f001ec080180240f000140801ca3043988803a080114703348c803c080cfb3008dcc8012080427301b1c880660809ebf000d5c804820895c002608d12d3000050802808017410619e0804a0ad35c002208000ef0b1408802008007db005ac88004285840000608030bf022074803008004c7214a34814c082fb4f000064812c7568a400dc08062fb020b5c831e08913000500ac810007e0ae78401264ee7c8028c071070000208008710053bc800c080a94004e08072cb0004e8801e0804a0f0114d4802808000c108000f101bf0d002a100098006808ae20b000098801608000b301abbc8054080d82b002c048012b13750002a055f440062139888000aa5dadc000208069bb005860802e072eac01100825ae3000ddc810c0800e6b00254484e2080b37700a43880520800239008acc8080,
  0x24054001e080027708005a7007cb10018080017b08001b1098f41001e093917b00000c8032803660003c597958003a0c2b2c002a080016f08003a90298e1007208036cd0017f480561325b001cc08006c5005b388294080013926be30808a02168402a60edf300120080015d01c770800c0800175151878800c42d2c0004e0641f4005c080dd170002fc80a22b337800181252e8003466ce70009e4d5ebc0036081b7db000658800c30d0100024080514700075880229a314c004e0802cb300169880200395d8004e0800d8700bbb4800608f3c000d60805a01001404806e12f218002e0802b1300a284805c13d40403b4080f6eb00041c800403d4ac05b4080d2a30023fc80820d8fa8003e080608500b4a480543d784c005e08022250a4b088014080035f2be740801008002f90066608018090f9f7000030802408010af007458800c080004f13371080120e682c000c,
  0x6cc118000c0f8600000a22a2bc011a07cba8008017c8d8001c080032b1e7f80811a08009712a60b4835c0838807000074801002a69c001e0fdd88000c08000e508001850f8161002c080c24d0013e8806442d800000e08001eb246cbc8046846f7800660800025080006d5303f5001808015910507cc801a0adf98001e091dd73000014802808012cd001f2c80260265f0004208cf80b00002c803008946a500004c809c8704cc009008e9f9500003483c008005db0078c4820408007790ea76c82b20802add00081880280252a8003e057184009a044bc800060805df100639c80301cc1c4007a08004ff704c9880642cb500000e080f15500047c80108f67540062090400003408008ad0064c8800c080113914bf80805c080a2bb0005f8803a08000495e0f2c805001b41c00480802af100095c804008f90400140f4ba400a608040b70025b0803c080021d418b788006,
  0x2e388400721fda48003208002f902dd7c802e01d3e8001a080456103cc8c801011871c0020c26234000c08005510409dc801c08000e96dc4348140080205f08a6148066080085902f5e880301a4368000a0ac44c006e031298001608031ff01c0a4809208345e300048885d608074e70121f480e208005115030e880ea058adc008a08b1d0002603f3f4001249b5c00066080020b283fac805214bf5000063c324c00380800af30a3b7c8078080113900b2f48040080034703ad34802a080290300177080540800fad02be48805a08005d100e00480da080269f006880802e08062210127d4803e0800c5f1d76f88048081651f0003588052080baa3003a8c819e283f6801fabdae94007e0802c810a41c881b0c5d9b8029a035f2c0028377fc400360800dff07018880440a799000721d4bbc000a0801aff002868803c09990000060800c410013ec806e,
  0x22d1c00180800a571acab4801a1bcc40008208000d38b3a94800e5d24a0003008b9400030627aa0008a080067900751480dc04623c0156024108003e08057010023a480a8066f1c001819bb8c001ea27690006c09d2c8011a08003b30a1b0c80103fa6ec00c019abbc00560804291000ab88156339bcc009608217c1000a00815c131be800360b91ac002421475c002809caa9500000c807a37a2d0000cad3b88004c080044f0fdc20802a08e74c001e0846a030002d08026080707500377c8016037de800300801525001908809c0800aed1f1a00813a047e04008846da9c028e08013570dc260836c0806c5f00f1f8803c11f31000263342a40012080018da9006080480802113003fb08096188e4c00121edac0001c08011e701108880b0080245f01050880c4080003b059e2080087bd910000a,
  0x7ebd0029408001df02bf98812008008f9001f08801808003d1014b0881380803335006be880120389f400440892029000064801e080145907508080480803ed70004708066080070908e984800a38f370025e60417c003e0817f09002618800608010a30b1c1c801e0800287095630800c080134900ab68806c080139d013be0801801f75000e808006175353208036080028300705c80500e146401263e6a68019603699c00c20808617001f8881200801faf0192f880720433fc001c0afee400060800083080019905d151002a080004708002b3041d85000c081cc8b000504805c02f3fc006a0828b2f00007882de0800425014c14804c08018550024cc808c0800e8700f6f4800408002e703ebbc809602f38801a00529b802e608008ef00720c823a0938b15000018801e3a770c004208000890fd1b880140803055005ab0802e0803c7100d80c80181a6214004a3d9cf000486d7a8000240801505005258800a,
  0x84d1370000588010083c1cf000618801e080159b01226480180a401c004e080061f068d9080600d1250001a539e1c007e030200005808056f3001ad08002039fbc013039ddc400aa0de538002206636c0014080011901ccfc802e0921b3d00003080060800281008fac802001bcac002ab7a310003629b07c005a0838c410001308070080009509e61083500800137be4cf0819205b1e400641c50840086080013903cf88838e0800a310037d4800e09ab5bb0000208006080392500ff4480220800c2f544e908024337ba80006228c240008138d84003608006530028c0803008002dd0ca3a0800a0800161367644804e0beb30001a0802b8d00e464807c08233ab001134801e080181d005568807a080148d15028480ea2a3d000006080033d080050300d08500280387fc006608032b300046880060800151182afc807897c02c009808007cd013934804e080590302db508250,
  0x3979d40012034050006008014d51c97d080060db18c0012080015b0507c08014042e18000408008c33e99d0802002b0f0001ca97ef8001e080049d1338cc8012080e851000618802c03286000c608022a30017a4806620a51800040800083117900802c0d4588000a083e36f0002ac8480080151f025f14833e080037720bfa88004c867300048080017b080030100bb81005c0800527018aa8802e08a7fd7000024807e0807d0300a290801e0800923002fc4804e01a2c800380816a150019b8802e0800cf1004f5c800e02a3b0001601babc002a08079690012908032080133702851c801208072f5000a78801e395b34001e0839253000050800c6faad8009608002d7a21f1c80a80809e2700ab2c80e457268401ce080021d0583b880522d6654004497aedc0054080404303b464808a0204100064080cf0b002958808a3382a40086083438d000058845a08005c9667a9480ce,
  0x8004450ac2fc819ad7a8f002400f9d1000040818ac700220880566e36fc001008012bf0324fc8024082c5310001a48002ae62b0003a08019c002a0ed4c800420800a85046914803808015bb01df2c81840802c0f01367481b69180c00044c1ad580006020ccc000a025db80072080048108004eb00960d001a023a8000720564d400fc0f3ee402f8050604008a08001a5478b608006080f517000894805a0355e000240831cd5000168821609286cf00000c801e0807aa50067b0801a196aa400040800e1d029cf4801a0802cb308c8c0807c33e778009e16fde400de080010d08003730725310042080073701c19c80c6083a9ab000040815008072770040a080584ef27000120803e330014dc801251595800320802a5f00394c80180816ed9000fa4804c2922fc011c1045cc052e08022db000a1880062bb94c009c080194922f13c801c0801ad7096cb4800c,
  0x801a3f000f9c8092044f380076081824d000234804273a5080032080025f07b4b4805e0431580048021528005a08073610021b4804e0801253006948800653cc340006087278500018080741ff6a800461c668c00260800a1f001840800a08041ef001494805c080183b00b02c8004b137a4007408005290127dc81241818b40038083dce100011c812c06c89c0028080351d04155c802022efd400cc082059f0000c4804c3dc58401f40800151028ec4808a08d390d0000388052080051100fec4800814ae44003608013811e5e48800a025e0c009e08002a5005938803408016a90080a080122de22c001e080037300b400803608151c30036b48054367a64003e0800d0f5915f0810c1af59800f219d624011208015c500a1108068d6f48000420e237c007e08003590dde008022721a34027608003fd00b37080086ed04000ac4a9bf80012,
  0x708dc005208004270051a88060787ed80042080a58b00ac14806204edd0005208005bf01014c804408306cd0000bc801045ae6c00421127a000120832bfd0001bc804e2662e0004e08008e10954b480060802c090017b8801a08008f91241fc804e93d718005e081ceb900039c800608009c7046ce0808480d01801260824d6900075c8498b55edc0008080015b08001c900b4bd00d208206f30007e881246b8aa0002c076018002e03195c000208acdfb000098814808000a30ebde88102080045d00c744802c0c617a1000004804845a12c00760801c27038ac08038080cf4d000df0800c08004193ad7e8800a1e68c4001808080cb001134801425d4dc00400260dc002a080004f080009d0b0ce9002c0800101080024b01c1e100121b46540042081124f003628806a1d4aec00ce08005ad08005fb003639018402550002a8080015d3aa1d08126080006108001b703afc502d0080015b00b59c80300809a550001cc801c,
  0x80363b0004748002603008000c519c50005a67f5dc000adcc8d8002673ca14004208000ad0800493030f69007c081362700072080022cc9bc004e080de4d0001c08208087fb1700009081700801b5908381081ce3cc554014208366430005108042024c0c001e080002f34a49080080381e0001e08031ff0007c480820bb020001a0ff1e400f00206cc025208021f50027f880ac1f25700066022224000608003c70ff9a88014be1e30000409e860300001880500809f95002758802808016d9001998800c0800115021600805607303c00d60c0f18006c080187f008730815e08014e3003c7c84c20801e0106dc90800a0800d1f09caa48008080a9d90005fc80b80802417003cfc800c07a39400360a6fc8000208055970012d4800c31c09400120800acf005348801c064800006e0e1584003408004eb04eda4807a0d061800e441140000d2,
  0x8000d308003a101aed5005405f964002a08b1d0d0000a88042341ebc00e6080275f03383884440809883002e3080104d511000020804c1500035c8046080036d02a4e0808c081f213000208801208000e90177bc80720800ac100ba8080120749140054080b9a70004ac80ba0382c0028c042528004808010c91144688012080019932d504801208023270e8e9080260806c5f00284c800489ef740056080beb700a97080460efd3c0060080401b0053dc801802cdfc000632bc6800060801a23000a14807208015672a7b4880382815b800300800923015f08800408000f1021000802acd320c00440800d0f055324802808000e90800301073a350002083348500007080760843bb500009c803e08001250eedf880640800593048ae081aa0800049113b2c82a608005bf3aec0080f20800083053584802a0823d830008c880160e19fc0068080906d004154833a6584880168084c78004406d700001c0800df3028848801e,
  0x6955000cc080329f074f0882680ef718021208002c5045cf4844e08009711bbaa88030080d1bd0036d8802a0800f4001a3e2d60000a201bdc00180800a850150b48006080001708000c7112531000e0800151033b2c801007dd24003e1be4c8001e06a61c009a082bf3700022880e604042c00420801e2b08d928802205379c0012078b7000203e65900114080074f2138d8810208015c100dedc80c442aa6400da35eee8012a744924002a0800a31270960800206c40c003608006fb004bb080109981f00018125a60003c043e48007236717c015e0bb7c803fc067a5000ac080363500b8988012039534002a038640000e08021c70e9fa48010236f1c003808025930025e480368ab8b802ecbb677001f208031c703f804802c22ce1c00040800fd1002064802c0800c2f049954800c08023e3055ccc807c,
  0x800ce50ba4a884500807b2b000da8804e385dec008a08002f50090b88004081fff300048080120800ffb024414808408003fb357954806608f6b80024080009508000c523fdc1005082816000127228e400182953b4004e08076690046f080ee080010701de2c8006080821500997880061dcacc0018080116f007c8c801208024a1004ff88012081ea6f0019148014327b0c00480802b130084ac812a0881dcf000168825801ff6800b6021e84039a0824d910000a881bc24e490001e1c095c003209b5c9500001080241f98b800060804fb7016a4480be04830000208a4dc0004c0802597062d4880147a360000481d80d0001827f140007cca1e68003811eac8000608001d3912cc480720801ac9000f38801c080152527879080a208005cf79d15480800800223047b84802e08002d700c330802408000ad1cd8c8801a01bd3c00540dc39c006a08006170052f88014,
  0xbf434003c0803a1503ba5c813c080bb690001448150080109d594b348054268254021205882000f0080950900068080e208160b100059480d803f084003204d0a8003c0802669042e508034080017f080082300cc1900020809665004da4801c22f74c0050113aa400462063a0006608001a501bfcc80540224dc00600800e2f0350dc801808026ef0018cc801423896400240607c4025e030890048a08002f906e8ec8038081cc49000a9c803401b4a40102080045d003d2080740249b8007e0830c110005b4805204993800020801181004ef4803608051a7004598800c0af9100072061624000a1800011a6dbf880062fa15c0026a0d0800024080698001c196200003c469488000608020fb002b148036082738b000d5080240805c1d02aac880842efa4000c2073a2c000408028750014f48066080016701303880a802d3a80320,
  0x8042550018b080481649e0002e080010108001911f73ad00f01bd86c03f808030670007c4802e0800e8f237558800231b2b400ac0803c43008424800e080007f2814e0807208002f53900a4800c0807187002b6480c457939c009e1143a000ac08cc54b00007882600804e79000638801808108af004228802a0837e8b00004c8042080c0d30050008004080b07d0020e8803c032b80003cd2757800060800f53001a0480200804739001a6c8064a8705c0104080e4d30011fc817408002d70a78e480d60bd52803cc0802173027240802a218f1c001422e44c01240800d21003e04805a08001bb0a5648801a0800427004b8c800c0907840066080013d00cf5080120800e9b038bc48012180a880054080028d3a5140800a08005030077ac804e080315d0099f0801a08053fb00523c800408090af0082a480a27d07f000360ab7bc00ec374b4c005e08010792bfd70802006dd3000ae309b74015c,
  0x800dff0a8c4080a00800fef006a8080360808eb100171c800608082d5002ad880680807d4d0035d88052080245f001a948038080611b0047a480340803cd1018dd480b00800335009fa480960803c290005b081b408132e9000a08819408011e70c916080040800115071e38801e082550b00090c800808000e353924c80b2b99c5800a45f1ee0015c55bf68007620037c007e080e2fd00240080380800119011030803408002932b75f8802609ecff5000014800a0801b7f005d48803608037a9005a0c836e0a0b80002841e770000609066eb0000248014084dd11000074809a06e1a800126ac14c00a4061d2c016c0800d6901044c8038080110b007da4800a08180bb00030080800800047052400803a3547ec020608005db01078080600802ecd016340804205295400ea085f91d0000688082081264100057c80ba01df10000e09d57c007608008dd2183e88074083783100080080220800989cedef4801a027478000c,
  0x807f330028bc8018088990b0000fc801208000291a90a0c04e08c454001403dc4c002213de38001e0321fc002a08a1e97000018800608004a3003714805c08445c100020c803009b6bf50000148076728028002008002ab00d778801ed28e94013032f40c00d208054df01a118818c08195df0005a08288070650001a08009e3abd52c807ec8bd6001ba08000e501a37c81b00800cf70120b4806808a15bb0000bc8018082f70500059c80b484b864001608377e30003d8800608006a3005b2c808c01cc64001206cbf0005a08117f70003f4801608000e9080017508bdd1002c0800515004e0880180330c8006a08007cf00d65c806e1ed1c8009a08000474c9a04818208004ff09f460839c2f18a8001608007cd12960c8008652a2400ac0800abd0179948018080665b00044480ea101eb0001414e8e8000adb086400200832c050006f4803c030ebc00184c22cc0036,
  0x474a803c60fabb400f00333840006080007f01e8d08024ca1c28004414bc6000d20be1323000004800a0564180002080059f06007c800c0800ffb021614805208006170025c880740800199473380808a08004d5082574809c1038f4009c2264ec003608010030c63b080720801253001f3c808403b11400640a2e7c0048090654003e0807e73000e908060080076d3a2910802a080060d068b7c800a0800aed046ea8803e0275bc0012dc19480016391f44008c5bfb14002811a2f4000e080654d0061b880600800151043a98801e086980f00002c802e08001fd09e700814c080016f04b838803a08028c001e08046010025f88122081948f00017c8012aff5d000361be34400789ca30c001c08009d9137a54803e080107b4682c081b00e726002bc09ade8008005b7c8014a47144c01980800f9505cddc803001c6340028,
  0x85392f00017880180813b6d000968800c0802afb09a760803a0800fe904094480200800c95098e1c804e080245f0015b0802a0810f1b00025c8036080188f00641080ac47821801ca087880b00003484620800bdd0047e08048022c100070080035905c7308012040a34002603b9c0003447a8b8004226e584001a09332000060764e4003a08006cd0164a0802a08020e70139d4803c08006f701e65480b60803d0d002f98829a02b0b400700804f4900864c8018080c9370063e4801a14d9d0003608003a902840c8082082683300090080300800b4748f060802a464334005a07daa8007808002230800449022879003c082a2cf000090800ecfb25400a2080033500bdb08156083138b0004ac8052080026b0a4b8080264fbee400840801777223334809a080dff100121880020802d71028ce480524613d00044080080f035638801e0a3e94000a53c3e8005408000e504509080780800c833c56a0815c,
  0x8001bb060f00801a3673ac00a0080002b0800305054e05002008004813a2d0c802a080004708000ef13e2f90066692e240088080003b08000652f9c35004a0fbbb8052cddd450004804272000ae7b93cc003201d260023490d4f800f005cd9800166bb5fc002a0800ffd022008803008208e7000258800e1de03c0082514008008c08ddd1d000080807e0800cf100afb48016080013701af58801e0800527014ae480080800ddb28f76c80040800ae503ff3c8018080036d066edc8090404154000c222354000803653c003408014e71b6954800e0c76d8024608019450019b482ec094576300000c8036246ee800a808038dd017a48803608005816d90ec80500c0d54007808014cb071fe48082640218002408002b376d5e080361e8ea4004a0800851077f20802ad82f0c00460495c000e4ca1c88023a080149f0613bc801408014e3014dc480520748380008,
  0x80008b10a8f884e00e4c780210323628000c080033b00f1e08066080059900ee8c8080080384100328c80960803e0f000b1880360248440018080d6030014cc8070182b44001423ef9c003c2db324008e08002f5862f50805a047e7400120630d8005008325990002f880300803b9b0010a88048088748004e08117ef00014c800403f8c4005c08082b50017b480063d9d20003c08000c504161880ac080de19000ab08002029d1c002e0800313b3ea70809808007f7002680812c08007cd0158a880d8b2ad2802bc292500009c08089cf008a78834408214bb000140800a744a14001419c36400900800bb919a9e480280800be901317c80181eeebc000208023bf001720805208006cd469404805009d8a40154087a92f00006c80d2080085d00e430803e05f1ac007eb154b8000a019e9c004a0b9ed00012080008b08000c70533e5002e8a2b500018,
  0x801795130f38800c080052f1ed140802403d18800ae080047f774ccc801e080063d1373a0802a080dd5f000ad4805401baa40018080078d4259ac8002087e6f10000b0801c01a328001e1b85d4000287a94800405266080032080d8fb005fcc803408193310001a4805a01d80803b00a35080036a07474002208000ef232608801a080023b1afce48366080081528c078816822a6a800161c12a4002a0803145010c38800c079ec0001408031ff015c288004080bd4f00015080180413a0000608036d1031e9c800c13a7cc002a080013324a9088030080004f033a6880683650a8002e08004c1c06ad480a8080b0cb000b4c8038bc236c001e0800427c667a0804208055070002bc800a6de5e800208109380028081279f00010880300803299037a28800e0b780c001808017cb00644c800c074be400160800bb900c5b880500a0b17700000880160800a1f001a348012,
  0x2812d800040811de50002a0801e08013450593c4802a0bff700060101fd0000203d4bc003a17de280008306548004c061b900044080e22d003ce8802808000a30800209016ed901d4080003d080044305c2b102d8080013d00bfc08066102a8401f23114d0001601c05c00fc89bd640030081dcb70002948008080152b1abe1480521f7c280002081e977000ac4802e0dc4e8000c080043f0f05a0802c246338006c080116f194d70804c0800067080041b0447a900720801a03000cfc803c06b4e400080834c27000104804e08170ab0008f080700310b00012203a54000c08002e700d05c802a08335110007e080f29d5cf4000657d6900034080006d03df088012029d24001e086732d0000788048080230b10d058802a9c85a401be080a44d00020880fc080199313783081740809cf100c028808a01ee5402faac02a0004e02c74c022e6fbbe80028,
  0x820377000630808c05f36800360411c4006408484f700009c810408000ada5771480640800db7002a3c806c07d7e400203041e400121a40c8010808005cf0449d880641a148000080801cc902a070800c0e5e080090080205104df488060080010d0204e8806c035d200070080a28b000240800808c030004608060730031d48056058eb8007c0802af100b8808032080635f000274807e293a2001602a17a000365030f400060804291009d0880ae10e27c0050080be21000934801877d8ec01da085afef0002d880960820a4100059c80460acfb0004e080051b0034bc806c080594d0002f48056085a74f000170832e05d81c00420dd670001a08546c0162085ba0f0001788036080136706224c804c0586d4004e0801b37014388800c080035b355aa0801a0881c73000064816002e7c4000c08180e500095480542c358c00e00956cc0222,
  0x8001c1034f8c809030ec7c002a029d00001a08003d7c4fb948040c06aa4000e122b700042080644f0006dc80420897de10000288054032080022e0803b1b000b0c823208001370204c08302022034005e080032b3003008032080296902d46c801608009a30a54b0803c0811f050029b8800808028bd0137088016038694005c08000490c670c801c02187c000e08cae2f0000708028055fe0006e08074a70020fc805e35fdd8015e6d814c0078b14b74036a0803f0b00a128800c0801835000d50801806e400002008003014fccc080222096c4006262acb8000608012c1021cf4806a080046327004881dc0802ccf000820801e3334840036080ca8d0007488094902190001a08afd5300004c80ba081e199000368806c15209000580376e0008a08009ad07391480a2080048b039be883140735e000160800a630038f4806c084bb5f00006c816809e31c010e,
  0x5cd3400880807d4d0035f480660800083073aa0800e08052eb000e8c801287c460008402b70800240801d39017390800c0a8269b000008801c0e9ac0009008004690096608032080065523246c81a8080147101afc4808c44ff8c058c0810f0d002e5c8050aadea40004021204003c04911c00300801145002db48044080b6e100715480341541f4000c080031d0787a4809208012cd077d7080342ff9b800207a565800b4080179503860080b4080082101764880120339dc007056dfe40002080289f000ad08006080302300b6bc802a0c6a9000e204f194018c08086c500375c8044080bd350010c4802a0804d65000a58809608030910171ac8054026c9c023207134000f8080501b01957082a00800f6b160a30816608030df00687c8048080094f00b07c8012080035904dbb080140b6dbcd00000880520800ac1006aa4802cc4979c003a0aaef8002608000a737ab04801c,
  0x80008308003010920b10058081dda10000c0806c05d4f8007204dd9c003c09906c00960804423001620815208031a900185c810208174070001b880781918d800e805734800b027f2380052082f303000474812008006c5067adc811a080001308000a76ebe01002c1e876800901d35d80036082f89900082480160813ddb0021f080720813c750002f4830208003d100432880880800cb3021948800e028e5c0006081e6970002908012080021d27eadc802e064dd0005696ad24002223a12000ae9f02c403801f9664004c0832b2d0005048038080ac4f0003ac8012094898003408009eb016350805c08028d9019448802e08018f501e93c8066a087500084267768003e06ddec007c05b08c034a1cd680009008e76d70000208040080013912e0a0802a0a044c009e1fd4d0005210aacc00440745e4002a08002a508004c700a87140280800bcb08ef808002,
  0x31431c00660802cad0329e880f85b8c9802860800a9f2c41d482180801357039214801e0807bd300034080cc0bd57801bc080c2a700251080700804a8f00a3b0804a08e4a3f00001c80841cd84c0018080993d004e4c818422cdac0014080529302c05c807608302dd000438805009cd88000a0805bd5000384803c08095b90005648032080a913000e3880340800c772f54d0801e01a2740008b9f44c003408088a5001dac801208019ab0106f8801408001a5a7fad0803c0800b293df5b884860802a4f0184cc817e08187750002d0800e708fec000408029230aa91c8098369a0c002210099800f89144b8001c0801a2d00807080120916d400244985c4001808018df0b0a2480481f70ac002a0800257080033d025f51003216cf94004808003fb05a6dc8040080ee4f0022a480241333a400300800287021e04802a0cf5400026080406d000a6c81421166d000c803a3a00078,
  0x80122b104494803c0802d43000df4804842d5c40022085fcf500003080300800b3f00d650801e3ab00c0008154f3c00a001b1d400680800a1f16a21c82b0080a829000bac80de0806fbb001188835614164c02800800fb31e8e2c805408003b902ef14803008010fd0372e4803c12258c004a08000c7080011b0149a900100802e0d01b5588032b9288c00305ad24c002a0583400034295038001a09ad5400461453f8002409f0300038080094f32e420802a04a87c000c0801c09001c6c806a33216000c80809af30025308084080015b00e0f882ee283db40382080058f14fa78821c080109347e230801802e1400032a094b4001203a078002a60487c002801c404004e0289f800c60803661068fc4800e498790000608016190cf404801ca5597c00500800c2f1407d480061b3860001c080156b08c77880440236e00016,
  0x2f2cf8005acf93b4003019986c001e080179b1eb298850a080448f0010a48002122920038e0802285086b5c801a0519b0013808021a1057da08058198ff0003c1e6288002c080442901f520801c080008b20c9e880180800d2102a528801a0805cc3015e14803a0810543000630806e0801da700136c8016547e78000e0800da301378c803a2b08a8002002fc780072084442900007c80cc0804357000d5480d008003fb051d74801e080010f022ce080860800dab01f2a4825826ee44058808000350688e48022080348b005670801a3321c400520800397031c98800c1541a0005604a95c009a08368ed00060080120801349004cbc80089feb9c002808001fd216aec801e1000007100000bb48ac1019a4f595c001c01a574002c08003fd0293e4802805406c002401f764003c4a30f400180809e2d000b4c8062080101f0204b8800408033f10248708042080215b007ecc8008,
  0x8f954d00004880540d2b70001e021ce4001a0f8540002414eb880058128538007a416aec007e01c9a8003a080a291007bb480840803edb05141480b603deb0016802e2e005522c32cc002e08001b7024ae08054030e28007814a5e800300800d1f0a600880120c0abc006e08010b1067c2880900800abd2f1a7880280801565058e18804208000a70ad37c802a1745a0001e08011a1008c048030082794001e0e9ef800e008008bf009f28805a0713d4001002b5fc006e080c02900a0788036389764003c08022db010514800a0bf2e00074084776700011880580803cd10490f88024080132d0426c0807e0800ddb02e98c80141ceb84007043b4d4006008009f504b23480200800935234fec80400801997062c94801a08695990001b8807c080243d0062108012082309f000a2c807e08006b9005fd080061da2dc003087ce64001e,
  0x8b3de50000548036080375d008da8804a088ee7d0000a48024080d82b0017ec80f008010e700848c808252dcb8046e982c5c02be080aaef0001b08026080090703d33c8060026f14004808083b900215c809008017f502d3c4801e075e7800220c8a9c001e8b903800360800c07094e24803008003d1203e74800208097cd0111f880300801271006d88800408001e708c160801214ca54009210f08800060801549000d1c80300c1b6400240801c8101256c806a044c7000aa0800f590046c480120808c99000c88804e14bf04000c080110b00a9e4801c080017b012174802608016db0090e081180800cbb00f930826c175ec804b6117fa400120aa584300000880120806641001234801626a258002608005f3195064802a0804e2b0037b880060800335005174803408066d1002184802a02fcd0006221082c00900802861028594800401ee1c002408007370417b4807e08412000e4,
  0x80035b01790881d8083eef70003d8829037a3a800346490b0001e0802f6f06f1bc800e08e5fd5000068800408efc2d000030800e0f15bc00289a947c00025e49e0000a084a6ad000144809cbf5f2c002a0803b23002400802a0800a2117bf44804e0801933006330800818d300005412f898005a081551b0002ec810e095c980010080387d026fe88054080035f0a2cc080140809f730020d8802e08259f10004ec800208004d5069b78800c7e48a000d2403b1c00187c355c010e0802395000cb0809c5545a8004e46d344039077c69c02ec082d00100006c80060845a0f00022880720291540012080059500ba908036141804001401a944003c72d0f400820a7ac00072c8880c000232ca58001608001910a63148048080062b02f3048044080151701a26c802408003f104cf248016080152501b120803c02113800d4081e8cb0000808016,
  0x25e00001a0388c40336080156700b1208066080ddcf0013dc8024091e4c0052083cbcb0000d880440800449139a2080469733440054081742f000444801202af78001e6681e4000c24d4f400300802e9d006a8c8030080001f4329848002099ce1900001082ec0822409000078837808017f500c1c880321616a4000a09ae30005c01d99800900802275000bd880d8080098f15920882260801723000ec480180811ba90001bc807408053db002d64805208051f7000ae0806208000e908000f100f5b5000408003c71062b4804e0801fbb0e4198801208000ad2fe7ac802a080009d08002e3051601004218a3d4001e080259f036fc0803820695000240249c800300adc7090000088024080cd1f0017e0801802d590007e76ef64001e080017504aed8804008cbe43000018800e0825831000ed4800608069b30004f080e808018fd003c00825a68332c01ce4b2650004c08001670cf918803608004cdab1d948182,
  0x80040f02eab88386080273500140c80ba0801d35008cd8800c05a190001e080580d000e9c801608001255a496880a208cc04d000024801808001610126fc8068080305b009af4800a08c61c1000030801e3164ac00da082820001608059d10018848062bdac900034025fc800440615800028080980b002fd0801e080249b005a3c803c0840e770000b480b408049450025448026080085d00e6988048caeba80076080016f08003d70268bd00500800d031a510c801027336c024e0802e010014b0817aa72424051c083416f0005b4802a090d90001208208250001f4805e0682b0002408004cd2631a8803008033c1000a98809c08001391db890803608035bd000c0c80060833245000228801429a050001c080139f0041e8804e08006df01811480480800757564fe480300808d9b0003fc801e0800049219b708012080145900138c801e02f79000360812adf00117c806087fcb4001a054d900006080026b01705c8022,
  0x8000ad01ab4c801c080048b019c5c800830c94c009608000bf1276b8802206ab24002c08018ad0d9754800608dcb0002e62f6c400e0080074507f30c8022069390003808068090002c0804208148400de18cc8001c80801d710008b08088d429e001700801a2d09500080fc0801ff3001c78801c10daf00030082a61f0000f080260815dfd0000d48090083c3310001b480a224a1c0030008030c700a0c0803a08000e5029ff480180af86c0012080834d014448801a1a3e3c000a0800c8904e5d080aa080149f0014e4801008096c100036c80722864580018bea358000c083d4b1000390803c5d19f8001e0537e400aa7e8168007c0867835000090800c080df37000ac8801e08003c700a7948002080e43b000218802408a0991000070800408263cf0004f8801e0800a39002bec804299e65800b40800007bdec40807413caf800a00804357038c88818c080003d0800047090601012c,
  0x1aa0c401144f253c00221cf9c8008408000fb0d7040829c080002f09fc8881aa080827b0001fc805e1a8cf8046aa1857c00106f38640042080033d356a00800e080130d001384804802be1c001c080294700f1ec805a0802f83049ff880065c9904002408364510000b4801e02f5080018080ed95001cf8800e080783d000934800a092df15000018800e0379dc001c08062dd001a7c80320812a63000dc08028080150b003ed0803001fd700020082f3e9000230801208001d31c48e4801803f134000a080c3ef0008288030080022d011148806c087930002a082ccc9000bf480c610ef3000b6080023b0c574c81720c120000b601dbf4001c1cf58400540800eef0e049c806c0f7f2c01f4044aec00701dbf440086080072702669880be0ea38400de080266500285080442552080106116afc022e0801b3700de6080060801dc5166b0c8014,
  0xbd89200030080011b030b00804808005ad0b4850800414efc80024080631701ba20805661655c0004abb58c0006080dee30001e0802676649c0004251514024608045c70082808312080406d000a14806208016e1117b3880060802c570021f4804e14eeb0002485f088002a02abfc001608001af08001b1053629003e106d4403fa0f8a78001a0813f99000284810001e984000e1cb3680048080058f6940d88034080292303f7b0806c08571c3000078800e0800cf779bd4c8010080029503816c80020a1b4b5000008803c087002d0000208024080032b6f0cf88034a232d000540800191008e388014080abc10086e080180800b89021cd080283eef200068080007f11209080160aa4540050080076d07a7a4801253c9200010db0300008c107eb8010e08119ed00226c8016080011b042360804a080051b017fcc8006069500001202e72c002408007090022dc8030,
  0x3acb8001c4061a0043e0805d0b00147c800208023ef0038e0808202646c001479e60400f408017950c4c14806e0c1130001008000e5029e50803c08010250155b8806c080005309b400801a08085e100040c800608075910076c0806c209eb8017408007550280008018026a10000470d928000e6949dc005a08025e10142b8812a18aa4c037a08024c5000af0830c03b7b8003a02ed34001a0e21f000401b45f0001aa818f40004b4e87400ae401958000c1d1240001802cfd0002a081eb150000b4805c080068300349c803408007e11db6d4800608281ab0000f0801e08012530462e4805a08004ebd3c02080e003fbe0006ccc1108000a080266f044ab4801a26d5c00006081cf2b000164806c0e5e9400b20802987001c98803204138400a0083861500012c8200080cef500023c80820801105247a10821c080760f018978805c,
  0x5b588c00460801b5900766881a00a5ee2f00000882aa080009508000bf42299500321e181000220746f40006088680001808002c50139b0806e06d82c016c08610c0104080e80700013c800a082680000c0805aa300796880a48358a000e255fb5400bc03739c0018090f23700001c807004242c00d20800493d1e1d08006080016f0bb134806e79d2b8001e0ef984007c0991bc001401eb140040022dac006e080197900691084d408036e90096e8805808000610633188042080152b00a47c800e13739802a60805449017e1c801208008db064388805208015c100120c80260804e91000f588004080006508001153b8a11000208026c902b4248010080017500bbbc80181cb5ac00380800821d5b3bc803a4aa828005c08266f9000140803c080109d048aa8802a08fcb7b00001c80d0080041902268c810807f8cc00f0043e9c00680f8a1c00280800a3d0043148056,
  0x800d814642e0805a28bf540036025980000e056c8c002a728f30002a0803145005d0480280800c0b006c9c807e08012b90b4390803c1dd498011a1d4e1c009008000830907ec8038276794003001eca400a6073f38023a0800d130217a4805a0800d55017fa0801a0c75ec0012021ec800400801c4f0541388008020eb8003611da8400d04330d40074080025108006ad006f4d019208020470019a0803608025cf00127c812a211260005c08774b300006883580802f27001d88808a080a135001c2c804a0802851006df08010080010108004a3027cf1003e082202d00044c801602a7980024081d933000180801a3cc1640112122b9800386a5db80018080035507dee88022080e2430007a480980800329006494800a0802011002a0080426af02c001444cbcc00047f10dc013e39663002d8c7f4200004089c5c9000018804a08002410119b48018,
  0x3353bc00be080d1710013808074080163301fef8802a080cc89000f8c801625aec800060c2004003c09a71c000ed34af8000c133fa0009002ce4004d8285210007a0800c5b00aab4804e0806377000700802ea2d14c010425f76c02860800515005550801201e9b400603d5ec4007e080051b0818d08012081c62d0009b480240800de5011c7c8062097280006c08003e508007d30057f9001c2d3690002ac5d7440012086b6030000a8802c080016f7420a0800c148b68003623bc94002a533a6800400509580042209d9c055a0820897000230800c2827780076b4bf7c000e9b3f90001c0818a310003788002080092f2e6334804e0800e2701e9588070080055701b5b880c205227c0036020498030c0eb6f0005802c880005001bda00016080006bbb011c800c2622240032080e2ff0002c8804c,
  0x13a7fc00240813e37000c84801a08047710005a88028080316d030948804a0803a1302dc0480280a0374001802a78c001a03b1800048990c500192045f8c021a0611e8014a08032f3010fa4807a0800641108410803c057488009c04fea0040208014bd004bf48012af230800880d7808001eda3a9c001a04feb8002e08000c79642cc803208000a30295b8808e0800a21075e34803c5fd9fc0006080088000c0809e0b002940804ac500ec003a0800a490017b880080566a800dc086421d0000f08014080020b080044f0126890016a4cc4c005c08000670be4e4808803620402000803e81004ae4806c08089b9000fdc807c0802a2500483c81fa0805b9700fb90805e08005997a535c805a01b7e0008c08006b900285880100ab108023a080029312a7dc811c080061f8d424c80880801f97009f248036b51f40001208003fd00d17c803808d3bc0018,
  0x102ad40002a47818033471505000480807ed30002a080060ec004000e5fa038002208003356329ac802a0fae6000ae08005a72e08fc802405cbd400440804e6703b474800a26dde0002008028bd000fa0c01208027c500289482c82edd6c00ae0f03f0013e0815db1002d9c801a08000a708000fb09f3e100a2080299b00afdc81ce0800b1b0a3100800a0801df9015b34802a081167d003198802606991c00240823c510000ec80060b4d0530000088100080067f008b38811a08003cb005c0480380847b5b00019c802a5d6b00002a6ca67c004e080062b26ca5080220808f1d00075c801808047e103f8dc813ac4b1b800060805827000d6c803604f93001f008e135900003081260800359018fe480b008014450010c4817e17ac78000c0800f17006e7080a8080120d048e4080200800e5d035380808209bcf401ac07858c0052080008b07398080f208020ef00499480d68f82f000ae,
  0x8016f70146d481f60b0400021696beec008006b7bc00060800665004d98801002e0f80050080ef950067a8801008002932a1278802c0dc09000a608190210005dc8044a7032c001e0807aa501138080220800d8d5f5e0c801a026c4800040801d7100b100811039cda001180916843000030833e0814cf50000d480d208001a3010f7080040801a690025c8807a07cf4c0058805cd4003c08004cf002f4c802a2a1bd800320982a7d000014801e22bb68002801ccc80078080026b13b4388002026f8c03a0080002f0800035211f7500720806d7300051080140810b610008d8801e08003a90fc5cc803601bec0001628215c00180bee0c00a808002090104ac80085b43d400040802f57001fd48096257490009e0817deb00052484660265f8000ebe4c6c0088080007103326480200802c3901a89c80283c31ec00320804fd9000fc8805a027e0c01cc,
  0x8024af009e78824608005d100481c84c8037984003008008f5001a8c803a069f7800020800095043c048010081ec3d000204800c21c7bc006c08002ab0296348006086ef8001e68abf4000e142360000a030fe40018080010d1b492c803e01b5e000cc08079d5003d28814a080038b5822fc80f6a7bbb8002e0c420c004e080016708001c901e75100141f0a48000a24ba0c004a0800c252893c0801670d22c00065aa93800485ea238006c08009c7005be080b65216540226080214f085fc8806208000bf0150a4801c07a8d4011a07a9b8046a02ee1400040800ae545213c80120627d800381a6b78002e080146b01ce54802c0802c9f0142ac8046098628000e3e80ac00820801bbf005a48800608423a900015c8038864e8c003018dacc004608002a5020a00805008006b9494aa08034232248001e08013df004af48068,
  0x3445800420814cff000dec801a0834cff000140802808000fb012b108020dc32b0001c08002dd61c30880361edeb40036028260005c08028d50458f880460281f4002a080142100604880200352b800061bae7c003408001eb00eba4810e0800af104ebe8802a0aac6400383bbfdc00ae08000fb0116f8801e08008f90d7bc4805a08017e113b86880600ca55802b60803bad002cdc817005ee7c031c07698c02ae058088001808037a900858880109f6768006e14ad9c004c01ed5c000c080033d1832ac802a08006a3002fe8803602abf4000c9614dc003e080082910b478800c125e4000060800fbb001c8480049bc004005408241a90001bc8024080011508007f700ed55005608006a10b1ad08094080008b0800139037a890038084a16d00003880580f6d68016a08003fd03fc4481320cedb0001c08001618e8eb8801e7e31d400540979bc0056,
  0x80b6e300279c801405cc7400340807e9b0058ec801208204070000f0801408069bb01ab58800a0801d3f0436d4808601f5980004080028308002a101f5c1007e08375df0002ac800808020470f1ad4801c04aa9c000e0288a0004650d45c00ec08021dd0145b48054cc67b40088080009716821c806e019e380370080020900c91880480800a13084f18805a090089100002480c808009f5b09a4481b608023dd00dc78816c08013f3172110802608004fd01b91c801c08284ef0001a4800c0800a3116c1f48038351b2401860800fa1002348814a0225040006080bcd10005d880d80a61a8004007c4280024080011b08001c901b6c100500800c0b08156080702b6a40007e3db78c001808001b1299acc80120805d410013b0800c0800b650714d880300808891000258805008003138cd54882e206ef5c000a0800257014b80828e1d0f0400120803db50012c0803008b4b1b00006080560800107080064101015d004632cf880018,
  0x8001f3080043f017de1000a08003d7128694805a080079db5f33880268beb54002e080283f006b1080a4106c28004808076db0003988012080ca9300259c80360815c19000368803a08004d51af0f48018037b3c000e0803373055a9880485164b80102081d47100039481c6081c85300040880080888bd1000028817e085b59d000054856008b6b0d00002c8036026150001010f0b00002084ecc50000648052067b4800082f96a80028080384b000438806c080132d3a1eb0804a0800cbb0228f4806608253610000708088d1fc40003c05c7d8000e27d39c000a35e668005008001a3432f28803c08002bd015c80800409fd68001a0800a130d9334804e082342b0000e88028021fa8009608007c904fa1c8380080028758b3ac848c0801edd00077c822e08082b1000c0880701000a930035288002081fd6900097c8004080080f83b37480060853dfb0000c080120e0b2c002404e8ac00420bf1f00006,
  0x59accc0030080004997ca048014040b7c00040550ec006c080169f04d2ec803608099170028b080ba0807b01019e2485cc0804393001ae481c001c1f401869e0a1800ec08000a75ef70080a60808893004adc80380800a9f004894800c0802a55048214800a0815e450002b880200b07f8002e08000c708003d101539d0020083765700020c800a16dfb800029092fc006a02e1d0005a219e7c001e080003b0800223339d210026266144000a080028d006600802444eab8001a0804fa500b7ac803c01c1ec00340804a03003d8c800c02205c004403823c00820800d4f001b00809e0801ba709a20482441122cc005a05c5f806660f2acc003208024190063b880401dd258002416d490001a08001b737a31480220800fd90014b880ae08011810019a480142a2ddc003c0c616c001c082f2db00012c8062473b60007817c990001e3a4284002a,
  0x80957500b35c802e7d91f0005a086421f00003c80c65c42100006080425b002034800e0a8178002408003fd736340802211f1b4001808068d7010764806e03f790007009094b70000308030037ef0001e0800eb13f9b94800c208e84008003c0ec00161be370001408004c7276c2880be12b1cc0104080269b0285a481aa08005cb00947084ec65ef2801020805a7f001cdc825811167c0022ad06a000500800af30052c0800c0808d410001e8801c0807f4b002d30802408193450002e8800c080aaab000ff08044be7488000a0801a05002ab4805a5e89c0002a465ec4000e01bb900028100000787990080360806b0f00069c802476e744005010000f109d46c80100813bbf00030c8002068738002e0804df903a3148006087113500006080240839ccd000078801239aa0400181019ac0020080d7270024dc804c08005e79274448020080013908002a100e8b50094,
  0x5db768001803290800243fff70003418e38800960218640012080f0a900034880e018b28800180844bd500017880400802a7302026880260806863000604806622415000b20800a21001f2c803c08149050000b480c60392e8000608003130eb5548036b11170010404d9f8028e12fac4014208010b10c01388108533c8800de08000b50cb3f4828e08002f503ab0080540804d05033a08801808019b5024588804808051f50067f88008311948002a6e37bc001c08058df001704803c0800d0f0098dc80604f31dc00a40822b590000a4804208089ef0006f880780800125080027700f5390018952b8800f008008e1029288804c080fc4300282080147b3688003c1c5940005a0808261000ea480ea1a79e800f60254b40504082bc7f0000a4800c0801069003acc809a32e2d8001a04a32400121c4ba0000c080142f041458801c7b65700002,
  0x801ebb0012e0801208009f7268cdc803c08001e7081aac802e501378000e08009070411448058129e04007a3409d800660800a1f0242ec8054080384b00d13c8060080033d011e6c803c081c4150012f4806c10bff400c61ce2d8056e080144d04095c814c080015d036b54806001f094001e0802947002b18805408002e700b6008030d7e7e0015c51ca78001008041350021d880300343f80012080142f0029f4802c080e0b90001c4800606c520001c24eb38000608297cd00006c8012080406d0508f8803c08001911af10080482eb2700078080002908e980802608336c001004938c00140800c9d0f80ec821608231d90007c0814a0808281000c14853202b4b80024021780001e080033b1be49c806608002770440e88032080093502f33c800a080007f030c00803267ea1c0172289f380066083347500059480141e568c000c081263b0007ac801008019ed02097c8032,
  0x12203c00e40806a4b00b4c480ea08000a74cba7084a408009550643e882703636c800280800eef01333880423577bc0018d814940012130fe0002a082dbf3000054807e08002dd0368d0800e2e8cbc002e0817239001518813aae55dc004e08024cb000a8880065fac1400220c5ce8002a08006077939a4801e911628004e080bf8900159c801e08003df026a3080120e883c001e52cbf0002a25917c001a08000b301a8a880060807a57007b4c800a08006a108007eb0039d90012dcdff4006ca7da8c00440815cb500280c801e0872780078205c480090c7b998039a08007cf1260b4864808001510333fc802008098dd000e84801e0807057000538801c02eb0000300808ab5000960801e08049b50156e4801e0800397273a08801208128d7002424801a12ec500024080430f0065688012080014b080023b00d835002e0800577022a588006068c7c000208006791686e8800c,
  0x806d7f000c4880429f51cc014019675403ca08008f500597080ec0804783002eb8800408586a3000030800808060bb003560804808516370003b0801003291000d20802f41002a6c803097f0740090086c29f0000fc801408017cb002dec8012080775d002800819802a05001b008018350a3f70812008eec970000108018080001f095300801c080022308003ad00c829002094de18004611b4ac001464f7cc000a083463d0002408012080403100e5ec8012cd92a8001e09488df00000c800c08183650008348096080509f001e788012d5821405cac5f940008c0f0758002208001af15891c8072080c42d0036008006081da0500009c811683b8e800120801ddb02489c800c315dac004e080065502189080cc780098008808001850d9a5880627bb2b40010075654001e0801d690053588030031398014c7499300010105db0007acc9424006409ce4c0044,
  0x4a933800ca57815400a2095477d00003080bc111b3801544bf4b003720800517080059f00318d0014080144d11753c808a08065110009108072080e1010002248082080007102c9888056b414b4003a08002e7010db8803c0800e6b38e350801a0810c030040fc809c08040b7004664802a56aa30002a123b8c0096035f3000220801147376a4c8006080a8e5000180802c08004fd1356888022080302300795c8066080050307300881460b6e5403f41a946c000822a254008406866c002a08000e50181588018027a2803ae036d1c002808013870a5fb4802c08000bf052f34804c0820efd0014dc803063c204000c08001a3311f64802c03f00400281e7dc4003c081686d000804807806ec64001e5258b8001e82386c0042080092502b728802c198530006476a268001232a3540032450940000c0803577017ac88036037634000a,
  0x8005a7caf95c8054080137b00d224805408a24c01d4080038f0040ec803602ae5800121449540062081267d0042408148080625f00075082120a870c002e0f0ed0002c23f548000a0804061002f6480600800641032544802c04910c00c42a018c00320802fa508e7c0800a55749c0008023d4c004201ad98006a0806c650002f480060871401000078802608011c5010cb48018080c2b30003dc801e49b80000101abc20008c4a42380052adb86c04da09161230000308458cb31400010080122b00636080080803c8900323080660801d87000884800c0472b4003a0746580002081d63f0004dc80304a2dec001c08184eb0001ec800608003b3020970803808096fb000320803c05b0b8002825f2d8008c062840004e1e624400a02baf4c002c0304cc0030080010703898c807208001a31b4178803a08174070024e48056,
  0x8759a10000788044103d20001001d40000623a08d4001613fe9000260801093021c4c802e13072801d00802905000b78802a08024d900898c8010064cbc00722e3110045208022030a9de4810602f040012008002a13e1480807a54287c004808168c10000d48010080044316dfdc805c0802e3f000674803a06d4700140152ed000040cf348002c0b00f000a6100006137c20c80441c153400a6021e10007a08006c500706c80960807e7d000370805e080107b00324c80181fc11c007e080e91500469880800802bf300114885ca083034d0000f4804e890218001cd302c0000e08000e37f74f4803c2caba40010080187700d764805c025bbc00a20802b330012d08006080023b05521c804608027a700f43880120815a99001b548014084054300011c80729af55800280800fa1042e8881d63a798c0070080183b00534c80a802cc340048,
  0x8000e95d0aa480144d8c3400780828a090007ac80063a9a20005a11711c00643aa0dc0158080429700243480fa172ec0002c08003f10bdea8802e0808a0b01382480365284e000240c0f780006080321d03d884801a41c64802e64d3dcc0164038b3c022803652401260825f75000f5880e40804dfb0005e080480800b890171d0800a158e14005a080f0c5000198803610e54c000208003973c12e8807c07aca000180c4a10003c0808245001038801e08039a7018054803c0805921002acc801e035aa8000c080045d037410805a3397bc00260800c0b002650802a09e256300001480160842d00074080aaef007e08838a08008f50021ec81320800ad9006a9081d808007e10335a08074081bb0900024880460800b3f07578c802a04cba8005a08009ef24057c80320797c000a00800115031b00802a0810e170002648006082677900102080ec0800133019be88010,
  0x80085d002314801c086713b000024801a08000f12da6d8804c0804be901239080ea022fbc02ac1d96ac05040801fa5091fec801e080094d001800802008006f10bdac080241ae2f8002a0216bc003a3d9f50013808003f50e25c080300800ae78305e0800e08006cd24028c80640800097062d3c80060c003000200803325001e70801c0802bcd00070880140801cf903a430801e0800d8d008e94800c021ea4002a08015910bcd88801253c6b4001208375890000a0802a080220f02162c80480800905093004803c2d21940018070b140046a0f0f800780a2528015e0801e950007cc80a6781f50001a042c34002a1726a8002adabef4013e081c6a300056881cc069ba003f2082347f00020c802a08048a1018e6880123e805400340333e4002c080a9eb000214802808d9240006081cac30013c8802c0806f9d005530802208ad64b00002480062334c0001e,
  0xb8ee4003c0305c4001a3e78e001da7f6e8c004e080007101f8b081d8086aa7500006080320316e400ba0cff8801c20cf3ac00a0080574000208032990008c08066080509f014b64801c080006508002a109c39d00320801b650016a88070028068003224562c0052080018d08003df00927100f0080100f02b1d08008080026b00620080c604aa4c000a0800449093120800c0800d8d3eba2880240802263001800802a0800e4b00657c81bc16dacc0122ae9530007e068dbc004e023318009a0801ac900bbec8122080006508001375c722103120867da1000074809c6c09a4009408007cd18dc4480140cdb44005a01cb80001008004ff01e7208078629a90003808001cf080041903220100b408548c50000988042080139f01942480640800529006a2c80660b6e80003c01ba680026080aefd00015480d0085a6d30001bc80240932fc100000c801e080dde9006ee88014089890007e,
  0x804c2102cf4c801408064c900337c801208031a900070080060732ac010022a6640012080098f091c508006073efc00920800713682d6080280800d1300177080da07903c0034dc602c0048080991f0007d4802008137d500068c80ba043850001e06d9fc003a08004a303eac080960a3a7c0024080afd50007a4801408001c1025a14804c04d79c00080800821001eec80420809b270062d880280800a6f00f0a88024c775e0023c08024670031788228811948032e08ad740036080582d000cf080120801c45007f44805432433c003007e4740012080024b191400804808e825f000030802a0800af3142944802c277fc40036080125f3d9f48806c080006708001b10cc881007c088e1800080bd78800f60806f7901a80c80c43aba5c008a07be700024080010110ea38801860ff4800c80801ddb016b3880940819c0004a02fcfc007c080402b00c69c8054,
  0x80457f001e0080180838f4d000150842c030498002608000490ab69480180b3f5c00040399b40060038db4004a0586a000540801faf0175a8801208cdeef000064802a0801931004b80800c0573b8009408034c902ff408014275848010608009ef032b7480e60803ed7005fc08030044ae0007e08005b37b3094804008001bb2a3a5c81dc1ab334000a080f293002bc8802008000df08001f3015519000a08002335b84d48176080552b0004b884f2080010f02a2ec8022dc39b00018080021d0dce00803c14275800b60bbc24000a38e93800260825a2d000094804001f1640012100003d05f5c880b60800fef003d94800608004a910bbe08006080dc7b0014cc802e08005ab01f518808a08012cd006b4c800eca911800287319b8001231ac04004408009f7005614801008441110003248008028c04005a9c5cc80334a9464005120801c3d0014b4801c20f19c000c,
  0x8019fd209a1480280800dfd02e7948056d9d3f8000a0808f8d00fbc480140423dc00100800d2b13da248032081b155000098802227069c00a4b3907400120809151001a18809487f330005c05b798000c2039200196080529d00180c802c01b3ac012402b3ec01320802af1000a50830207d6a401d808093190004d4800c14cff4002c0805e1b00454480660d124000a20b643400428277c800040411f0009e0a832c003675c50800240806b27000a00801206e4040022081503d0004c8802408016e500c450804a0800a8b059374801e080580f000e80809460d128006c08008c306e88082309001600004080014b010cf880264f9afc000a080103d0bc2c8800808008e90b2c58804c0800b9b050b50815c0800301095fe880d80815e0b000c1880900811fe300028880c05f5f380068299768002a080051b0051a4803609ee48013c,
  0x1478e0009a021414002a0a2dc80090080059f0bca188026045bfc000a1c0a280026080062b179a94800a0800fb51e8a488002112cfc002e08027ef0454f8802a08008f90086c4803208001eb0b25208036601a3c035808003350800607008125057c01ead4000e080092f003730800a0803e33065d6c801e080064d007b60800e0e9194002e080201d005d1880060800251023ea481280800a6300260c800c0b5594000608000710d09d8801808004a90054e880101ef048000e08039af007b44800c03e90c00400800eb101d85c80908280240026085ca1900002880180801f9100bc1880100842ec5000258802643e244003408000c10340bc802c08032d1000d9480300753a400ca080170901a148804a08a844300001c8072080033b067a308064097764700001881d4080e23d001e0084e0080065b275dc0800e0446a400066030980006166fb400780dbf14006a02e5180002,
  0xf9018003806d9b8005408000ef8277a0801c080adcb000348805a080add5000294805a074400003e080a6bb00ade480d008000ef080019921f9e500f201e8000058080771b0002d0800e0802ea307141480540803383041344802a0801843001798800408000478e90b0803008007ed013d7080a804a88002b40ef8d8027403dd1000480800511079f208002080a1c5000284808270378800c21ffd8c005e3ecef800b065f0d80070080c4870008e882d808126ad0045e88028098252d00001880020858f5b00006480120800de71e269080243a3c88005e0801181168cb4809608009f51c0740801416f6a800d608041bf04fc74804e08023a700069080120804dd700ce3480920846bcd000388809c080035f027790817e080f35f0003b482580a526400982acd34012c080aa6b0002548094084741100014480140803509000f44801e09adb000786231e0001c08061c700e268805008022850016588054,
  0x8125d70000f080a808003f500b2e0807801aeb00060038010019a080100f01513484600801b310c861c80d2bffc88001a8a3f7c004e0fc758000c08001c908001e7050231003a043c44001a482578004c2a43b0005038e5500004c4ca88001808021a1064998800e491df4001220145800342c181000080822db3000460800a11f9040110023b94008213ccf8003008057af0073c8800804d4580024082dfc700031080a81f5520008808168fd0001b082280801115262c808002289a0c0094080031d02fdb4833c080040f05e8fc830808012b5001d5c804e08047bf026870803409ecf97000018800808003732117d8800cb4f1600018080763d0197f0808408000710716d8801e0800c83011954800a0800e09020058802008025b1000e78801208021590b35c4804e1f0088001008002a508003fb01750900a408000e304a630800408037f3000e28806208004fd014ec48016,
  0x80b8c10079688002119d1c000c0800b9b37438c8042477ef80016080172700428480060801faf005d90803e07d1f4003c04561400160cd29000b60996ea700001c801c141b4c008087a1cc005e0802231021450801e1bb664001493f94c001808001f700b95480400805789002b2c8092030328001612816c0002080e22b000748800c028b100018080349d019ac08034059178003c08129dd001860806e829ccc009a0942fa900003080e01d9a10019656561401fa080703300bf9082640811ccb001fd8838e08005ad01b2ac8002082dd0d0000e880b2080e46d0002f4800cc48d140006080000dc91800c032080abdd000794800c082104900050c80300800191080021d0207ed001c081e71f0000e48002080179b04e098805a08002ef1dd184803a1e50400048080694f012750800e099ecc0012cbca1000b408000f10cc2a880c01aa998001008000c108000ef152959003c,
  0x5ef7dc00441800011217e7c80280800191885a8c8024098c07f00000c80560800641008f18810c36ecd00042078b94003c080008908000ad048895001a420ee000280859bc700003080060802f81000924804408006fb06286c802a081262b000118800cd8e8f0001e1a401c002e041dd8000e2d13840010081370f001cbc800e08007db0a61208024080024136434880d801ea5800460800a49d4c724810a080564d021ea8810e03468401840800ce5086ff483ce080013d0756688132057e44007e0822f210002c880101236a80018a60fc800141ca2700004489f48000e080413b00d154802a0800de500702880060845f1300026c80a20800107033d7880fc080a459003f50807c08062fb0049c8801e080011902250c800c08021b301b8dc80720801e0b000e408030080026b0613e08002080585501d08480066b7b50002a0800ed1001d3c802808004c70041ac83360800059080015108784140e6080a3310016ac8556,
  0x80051b0064b0804e19a6f400440804f25015d0c801003d0ec00d20801ad5000b5880260807e2b004edc802a0893983000038815a08011d1003f0c8050080445300bfa4802a08052c3012be0806c080006756bfa8852608199130001bc80140854c61000194805e066bb80006338cac003c2e583400205724d400ac33777c0026080018501739081900801f9d054e70800e0802afb002dd480221a63d00020080015d0cbed08016cc9b34005a06fff000b0077c30000602008400041f695c003608012b3000f30805603bcb40064274d340066080084100b6d0814a05c2ec01ca08040bd003fb8801802fca80024073790005486dd1800100437e8002a02079c00da01e74000d608011c3011a8482f0a9ff6c00a035754c004408062d701f0e480666576a00028574c500090080263f00a2f0805a4fec540024,
  0x518c00046082140100014480068852280002ce3e84001c08755390000248048080008304cdc480445724a400ae081273f000e188030080305500d7c880ac08018eb0228c080b0080007f08001f32ea8a1014202ea7c00807c30ac002413cf4c00dc0b840400860361d0024a08000a325d9f480321616a8009408009d980a69080300810e77003390802008068e10022d0801e0801d7d003cd4801cd200b4000208b4e27000038802e080ce0b001fec8014b9c71400460800101031ba880429121bc00a808009fd001d6481e60801ca30035b8819a0802231042e848004080017b21bd0c811415c54c0194082150f00014c800c3dd8dc007e080016704e59880cc090c50028094eb1001160804b0d0006448030080a0f100b98c804635cf28002a081d4790000cc80020800cfb0507408082080d7db002c9480cc08009f7014d5480480bc82c003c22c73400f2080cc9b0024988154,
  0xb8ae380006082d79f00009c800625a3a000320801b37003d04805e08026650192c08012076fec00ce0836f8500010081c8080249b0033d0804c085d9fb0001688096087790500003c8012080006d0598c880380802dd30033f8802e08a354005a080007f0800727029929001202f9c400420802573000720801a4ea2dc00542383dc001c17e074004e18e9d000541d6628001e3c27b4002405bfa40050080074f0079048058019fbc00fe080037101f4a8804e0800f0b000eec804611c01000682d364001c0080097704e3c08020c82180007602f52c00e408000e301629c801e080013703fcf080080800515003680800c041c0800309e89d8001e080452b0097e4812c322714002a081352f0006e080403b0ee0013208006cd13635c812204580801c008017b305e45880f00a627800381f22980154241380021c03a7880044,
  0x25930001c08052db00fbb8804a0c88d67000004803a08146f500027080c00804f850003f0802608004ebc9f6ac80342ddd34005401f7c40020080b33f005ec480040640ec00068651a000200aade0003c08113950047f8801c5e1af0002a0807f31007d048050022a54013c094e2d7000024802c54769c007641f64002126eba5400c002b664017e0800a8b4a6a60800608001b1115a94806608a8e8029a083d5bb00039c81620800199010230800c046f380036087bdc007203f678001e06713400020800d4f321d588024080460104646080180832bfd000110804c065478006e0800cbb0027ec803687c650006a0aa0dc00200800b9900686c801e080569b005d8080300802c0f00dde08016080125300b55c80440800b3f001ff4809004e9ec00300809ca3004c2480a20f0e980198080046915852883360876fd500005c817a080033b0062688010,
  0x8021590c7720800a08033a3061d4c805a521f2800cc07458001340e193802e60808b21000a74803e080631d0046d080120800ac19761cc801c1f0eb400960802d0700c0a880960820a0100030c801408b413900006480d0080cbe900261c802c5c9bb4002a02a638001e05330c003608001c100890080189ff2f0001e0802335000a34800a01b480002a02d00c00e608413b3000260819e08037a30074bc814a080076d00565080ca282e7c00a8065424001e0814c3900015080060725ac007e1b5c88008644f3ec004c08000c511295c803c080156b00ecf4800e08127fd0013f0804c080366d05d9a8809008368ab0003188044084fce10002508372082745d0006dc8222080018508002650220d9025229d34c00040824c1f00024c806802931400121d30080016121bcc007a080092b010a3880c40800011080002b77f88100300800f310344a0802408000a308006cd030469001e62214c0026,
  0x8000b508003d10181f10016080064d0041f4805a08006f1024870819a08000c70d176482bc7004940002082b085000080806408002e71bdf6880260805abb004c6c802a080193107aea880183ce33800040800ec30040e0801e1935b40024080052911bca480680801813020dec80247bfe8c000a0824ae70008108066080076151d59c80140800b2d43266480d040db8c024e08000434d420080f408000f183c7188042026c7c00060801a1701228880360809ce9004e9c801402092400060800025064d388010c98538000c023e5000d4968938040e3ce88400520844fe70000488014521aa0006c0369f8000a081b040002080028d33d750801c080087101276880600800cb37007288056087ebb900004c809c1736bc005e32aa9800080800ffb007d98802a3d9e04004c01a4b400360801b251fbdb0801207aacc008c23cb9c001cb3d1d40360028d4c000e,
  0xd33f040094080083301b2048020080b70d00038c80060599c0000c026528006c08003550707b0805a08000a30253b48004080032b7861a480060800f0d00700880664962e4002403fbdc007808006a300293482480513440328096bf400300802fdd01b57c802a062250000817a22000ca0816f7f0015cc8080a7aa4c002408009f5069fec8262099240006c082147f0000d880746e5d00001621f2640002094fd000280802beb0cac8080480800371009bd0806e0801ba7000d048006082179d000c58805a080046301304c8066080a9c10004b8808e08007090b028c81580805e2d02334480363e39f0002e08310c00020804c57006130801208009ef436d14806a04570800b40303f000aa04f904003c0472dc0010027a74027e1aafc802681576c8001208000610800119046f45005a08002b3caa400801209a1dc00480ba51c009e,
  0x868dfb000110802e0801a5100156c802a0398a00008080041b015cb080103f5730001a0802c2302b82c801c08251c30002f4803608001b1c0a2a8810401a3300300080a2230001908040087e7f9000030802c0eedc8003408164a1001950805c0802a8b003fb8817a08055a9000d8483dc09033c00481df93400120862cbf000048801a655b7c009482641c003895a38c000a1dd07800140801b2f04abd08052080048154beec802a05bd28005a087968b0000848026487498004e08096d100169c805208009e30043088086080013301da4480100311dc00360878691000060801e080006b041d9c80060800ed1231978806808011a7001c5880f4957d20007e29354400f0080074f0026c4806e080464503ccb88042080183701e51480ae0801223100d788040161d7803741faaa002b008000c13d464080026b189c000601d590003c0397b80004080552b00f9f0803e,
  0x2bdb8000e0802d89084fdc80223a70b8001e45f8c40024080026b0fd404813284d14000e691f29401741db324000c080010100e76480246bfecc0016044b80003c080005905a3a8800c080016102013080260b85873000004802e3d6338007408026530031a0806a08010510bd81c83f00800ae702eee4804a08004190057c88012b5e58c003c080bb4b005e248018080238f00098c803608001bb6409a0800608238b5000664800aab71400006154a6400cc080fa9d000f9c80cc080259f0071dc80360924a802fa08001b10809dc818006b574000e29076800a808085d50102e880180817177000158802808bca35000018801aba42bc000c0802f8303a664800a08001010e434880245b503003fe0acb34014e0800c7315dde880441ef010002e081afa70017c4800207e4f000165e488c0002081593b0001a0806c08954800060807d7500077c8036,
  0x48350003c1072280028075828004809d338004807891800180801127001ae88042080a67300165c8026080177709e528813c083e3d10001508098082272d0000a080665c578400340800fe9001e0c80380800b9b3a780c804608028d502715080984a668001fc42ff18030e043e44024a08029f3036c78816419ff700024080025956a338803408015cd00be20804e08000653d66d4803008021e500185480320800469068900802a03a9e4008a02ccf800481373d800300800b5d0053a88034080187f0047408012b88b04005a437bf80024086d6000303cb4c0000c09b726b000018806808005e700f188801608004eb007cec806822d974003a0f3b5800987723b804de08001390800277050eed000804f1fc0010082a30100048c807e3ddf100002083baf70000c4808430455c002e080155f1ea398803c080013d12fed0808c08002230095d88028,
  0x802f810128d0805008029d50103708028080151f00d6e0801a080f95f000f8c801806f40400ba576e08000414388000380808153006b3080b2080389902b80c8114080006573fac4819407c2dc01d8080020b01c67482160800c07318d80815208004cd00def4800a080130d237f1880261a5a2c001608001012d32d08032024bb4001608650b70000c0804e584a3c001eaae0680008080a7d1007cd8806c0807b1d018500807c01f8480032055b1400460801bd100a54880080801e01000de8801808011ef016d38809accb2ec006e1a4818008808e0779000018817c02324000a008000c515078080bc06978801ea06e13c02ea15c6a000a608000df03476480121c4010007e080393d00114c804a080b173002ea0806c0800923150338805808009070124c8800e080ac1b0095fc80d808023bf00479c80ba08022a300db9880240e1190007008023d5005790803808000530d6700c048,
  0x8c212b0000648034080eb09002f0480240f5214000e08003fd0de5c0803c9a2a2800840800509002cc080580803bb90664b080aa0723f400a208004bd0061d883c00613580042084c20d00008c800a06a0e0001e020cc4000c080385700096c802a08052ab00178880120809bc500e8a480060819469001938801a080172308a3c4809c42e83403ae08149b70038c081c00801c4f006540803203a82c0028080024b0350ac803608258310007e080360a8a74005408056890009cc8066d527c0000808000d3056d7080120800257008da48018080082702e8dc804685d79000740a5c58001e01aaa4000a08001a333a248803278562c00ea08009350021e0802408005f30b8358803042bbd8002e0806c770078248030080609d0004bc801201cae800080373d800223a3494002604e778001608349bb00006c80448ae51c0022192cc0006c229008000c,
  0xaac9a0032c043cd8000401b24000622d67b40016080039700405080140876c800300800a630066b8801610ee9400360801345002e50801e01f9bc00ba080013308002e701140100320364f4000a0e05080042b8db5c011001d60c001208142b5000dc0818002aec0010c080023b08002ab018bb9003008000fb0c9f1880204b675800b2081d5ff000b04811c080160f003c0480040803bd104425c800c0577ec0030080391d00051c800e45e6900034083357b0000a8801a3c6c340036037dc8000a08067310010448068080387d00f75481960803d910295988078035d4803fc0811ca70025b080367f6dc4002408f67970000248038c36784006c44608c00420800d2d0a2bf080a808002f508e700803c02ef88000a08017b9000b6481c808016bd0db24c81ec27edcc0002089398009c080166f001250801e6d5544004c08020630015b48038,
  0x8003a100437880e2083f10f0000b4837a0802527001ea0808e01a0c400600800d2b009354809046737c004e08004e100d1888032084c9030000dc80d60844cb1000138804a148954001e0a80f8001611439c000808624c000644896000301be0c0013608005774310948192623f70007e08000a31e4b3c801443a83c0018080277702731480900800e7100214c802e0810be5000420800e2c9d1c0088513b3401fe38ea88006828d0080048080de410012e88054080319902c5d0802862fa600072080ce21006c3c800c08000d370e8c480269656380060a3686800641fa370007e0800b2300ac448090080045d00ff84810a1055e00102081fef700019c8018081180d0000ec8028b63814023c038e6c006c0bcef3500000480120801ba70ccf388016086682100015c8014080095900c44c802e202c0801860804219019c2c80b60800101206d4080d0,
  0xcec66400a20adb38002c080010103b3608024080123100110880340808365009270808a0828d8d0003fc8062347608002a082aa3d0009ec80460800043080004f29cef9012608002d700a9448032a9d7b801f00208c80036053634002c080022302ba44800a080059f0c8e5080060802e2d008b5c803c089726d0000cc8032083b25100063880d0051768006e0800d031e809c8066abc9e0006442f28803ec3eb7800016082661b000384802006a39400100801ee303201c8054081076300104480501c19a400a608002dd22cf20800e08002e702744c803a03e67001c208006bb04536c8050083b32f0000dc80583797c4000e029120006008003f1056b6080244fa2a8002ecac86c001408078d3001504816608000c70800175083b69004a08028490009f4805208677590002108014090938003001d4f8005a0ef7c40016080071301f2d8803806209802568e4fdc001a,
  0x80021d0154a480ba0800b2300e6b88078aac8680042a51f2c007a08006a32df290800c08002d7008998800447cfd000062d6c240014080576d0092ec80100705e40030081d7a3000bdc802008017b9001acc819835251c013808018d9000d3481d8c64a4c03ea275a7800aa0492f40006092252b000028804e08017410c02cc8024aae74400360800833039988800c059dd0003a17904c001abcbb3800240800139080017b0889a10004373d88007408003fb2046d0800c08018a7009478803a081b6c70005dc800e2b78b8001c0802b7b0380d081320827149000c9c8096080a625004800807208009f7023b44801e27eee0003c1b11e8014604339402460837bf5000050812c61e06803240819ecd0009d0808808006857fb2a08012080d72700390c80f00a71b4001a173e8800a60fbbbc00120801537015f78800213676c001804682c0004,
  0xb83b3c007a540c68000c0469900016080156713e0b48026145c28002e0809c6700027c81560801f01046b90806608000111c0b0c80260811fff00200880180801a7d002d3880540805c4d000800806008010a30065c08042080013908004630162ed00a808456430001dc826808041330004448170066afc00ee0eef2001bc080006d08000e90ad9e900424845cc000e08638c3000058804c083ef9b0000f0809e0819b91001b64816808148d5002e948028080a6cf00804c810808801400482d82bc0006426fa80020028ce8006c080a56d008b108034080072708e9088050083c6cd000298802408002e708003770089c100222b0c2c00027d95e800760806c3100b334804203ae78007a047284008a080156b017e0080cc080010108004bd01037903521f0ecc02e408031ed000484801eb63d400114089ea47000088800405bf50000c08008ef0098b880060800ceb00828c80320899db500002880d0080177b003ca8801e,
  0x5f9130013e17913c004808006790055ec802c09571400fc08005950a53d4803a2cc8200024035da8005416e990005008d430004808006f7169540801c3812e8002c3f5e1001840cb59801340816fff0002c0812605b60c01f008044bf000a5c81a008009e3012f44800601ad38004614544c005a9aa1780012080017b080020b05718d00f008007ed9d034480d20800b8d008be0807a0866ddb00017c803c051fa400400ef1e400620407b00046080363b0007d4800804b1cc00720800095046f1080ae080fe7b0008e480221240b0006c0804b310393788018033be800320fe0bc00fa080003d080063d06375101d00a0b88f000010857a02a42c001801ddfc001e0747f0001808001992ad200807e0800c5b009e7c800e03b52800b835ec9800321876fc001008051df01086c801a080100f003ec0800603cc44001c,
  0x80290302f3c482e20844119000150801e0260c4004e08005650cbc2880120801b8304ff5c801a08a80b5000020801008019ab04344080441c5ec80022080017b027e7c805cc6087400063edb90007006b9d0015e0254840172080011b0415b081f26def0c00180859a170000fc804a0889aaf000088809c0824feb000430802e89de4c0230027b8c006c08af5bf00005c8006c7937000b8180001f1c1dc0801a082a20900029c80121dbbf8001208000b308001a5122c6d00cc08057610123ec81a208000bf08000c71c94290012353e140020052004001c4b9ccc000811fefc00221bdc68000c08038330016e0806805fef000180761e0006a75fedc0014080dc9300020c82dc08001a302298480960a348000162bb8ac005a08006b92900a0806c080011904b1688194080067f68d6e0803a0802e1f0006b48210080002f0d6ca480020289e8003c080944b0020f08070,
  0x8005e70bf8a4804e080017b02f94080180801e4d010b9080a408005290345c88028080020b01d328808601f01c001c0818e7d0000b4802a08249970008a0808008069650015e08072080019900e06c8184081000100248480320577700016080025f0cf7a480ba0801619004a1080a408038e3025fe880060801f49015acc801606dd70002008b090003a3b0b74006c1dbdac00482e3e9c00ce117e0803d60222cc01860800007708000814008085cd00a780800c0ae908001601f764008c0765ec01140355ac007008004a937d61c807e6af560003808000a708001e7066051000a080023b006ce48054830c1c000e63356800460800f7f000e7c8020080e80100406c800a431f58006c040620000610000a73cdaf4800208027a7025990806c0572680156082996f000064807c0804eb501620c80bc9720ec005808009e308c67c8008029b0c00540802861001c9c8070,
  0x804a450148108288862d60001c1787880024082201b0007e0808c174d18002e09037d500003c80140809c1100ec54800a04245000120450e400661e8e80009e0800515130d14802208014bd068d0080065adadc002a080010f00e6a081d00801fe10269008150080260f015860813e4312e4000a0950c29000030800208017a500c92c801c08104530002c480901e3c0c001e080316d0010088008093c88008e080007f02726480480814503002a24806e0800b11064ae083e4038a68004e086e81900004c804c061e9c001e01a508005408011630348c0800666b67c0068080b2130002548004,
]

theorem S0 : RSFrame.seg 52999781000000 52999781998172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410045154500555050115515451515510055451105545455411551114515555515555555545455454551454555555554555455555455555555555555555115555555555455555515455555455555555555555555555555551555555555555555555555551555555555551555555555555554555551555555555555555551515455555551555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999780991808 0x0 D0 7531 = true := by decide +kernel

theorem F : RSFrame.finOK 52999781000000 52999782000000 52999781998172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410045154500555050115515451515510055451105545455411551114515555515555555545455454551454555555554555455555455555555555555555115555555555455555515455555455555555555555555555555551555555555555555555555551555555555551555555555555554555551555555555555555551515455555551555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999781 * 1000000 ≤ n → n < 52999782 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999781000000 52999780991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999781 <= b) (hhi : b < 52999782) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999781 52999782 RSData.cov b hb hlo hhi
