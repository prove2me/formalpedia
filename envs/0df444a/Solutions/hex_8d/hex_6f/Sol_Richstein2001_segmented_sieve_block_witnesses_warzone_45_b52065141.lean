-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065141
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:03.839268+00:00
-- url     : https://prove2.me/submissions/99f067b6-d85f-4483-a7bf-8f600296d484

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065141. Every even n in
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
  0xa57ecc005a0800c070028c8801814bb48008a7aaf0c00080800419093b5c80522120400042625434005608000c5014f908022096a81b00000c806617d18000125f342400067736d0000e08048e5001e7c804c0825ebf0008f4803c9d2ec4004e285b280020b024780154080015d020160802c080141b000b08803c0906b002aa08002e34e618c80f80e299400ac0e5ac4053c50259400480c14575000004805a081e7570013b88012080042d044aac80042b8b040014239c0c00402a3bac000609853800060807d3b000744803608003b92b0e60808a8684c4003e0a038090000108024080c317001108805426d5200040081bb2d000120807808001bb086c70800e0d025c004208001c10245b080103b59b0000605931c0050080f21b000c948022426180005a1ee94c0036080040700b3a080748b0f281600,
  0x8005ad007584800c05427c001e34537802e40802abb01bda080e409a1f80036019b6400de081302b0002f0802e83834400ae09f6a8005a3e181c001e3efcb800124055ac003e084d383000098802e080074f27b06480480e090400026dab48000a07311c005a02e4100008049c6000e408007cf015568807c4fc320003c08000ad0751c880300840b110002e88062080319100472c80d00800af305d63c808c09ffac001008d44a700006c8038080009503b0ec801c083057d000084801e0834c1b0000a880667304c400440885a9f0000348082080006b080006d091cb1017608004a30078d485e20801d21008d80803c080076103a568802e08009a30056ac80080967b400a00b33dc004e0800281012fc0804808131290003f080060800a7f0025a4800e080062f100f7881660bab94009e9a6400004208029d500a6248006080374506a63080700800ae5016f508012,
  0x81942f0001a4800201e950004608000ad01b714817cd437d400c6363ee00054877bf8003008009ef7bb37880700800be12c5ba88198da89f8002a02114400c62d0b5800244d4d2000ea08183cd00015c800808018d7000a64801808004c700757c801008008ad002ae4800e3e6270002203d4f4002c0813d5700046480ba08008530099408142288cb4007a027c3802640800565034600831208008c3075e5482e60800277080076100a831004808001610538808044199aa8001008010e7030d388014080cb2900013080040515e8003c022a70003e34a6bc000408759e9000024800c0858c2b0001a48050058e94002a28aae0003a08003e507407c801e0800727066f3080500808f990001908106068ff40024082427b000f6c8042964ea800c80812ac10010d883000802a13006b38803c0355d00094081f51100007880840801df90054c080320808ab30005bc8010,
  0x8007b50023708354080187f154698828a0899493000034805e0366d8000202a29c00043a806c0042034c38000239ec440030080b49d0049fc8012080106911d160800c042bf80054069160029aa8875c01ae45d530003241026c000a258348004e0800133018624800c08077b30038f4800c6f75e400320398f8001e08001a34d983c800c080006711630c80e208001f308001f7016e91010419e308000c0802c57014630853a0b764c001608009a32240d0801e2d62c40024222084009202e318001c0800469a58d30806008006170077708018126780001408005ab047b78803408015b50097508038ad72800022080040f28dd3c80140807b9b0045bc804e081da6100029880a6080018d080023901fdad005c086b36500017c8054278114019e08078770008f0807c08007730024788008080010d0800191079ec90316080184d00f1a4805415b4fc004e080263b02b2488012,
  0x801421005e20806008003e517c22080501b2e400018080184d01727080220f45e402bec1fd10001e08101f500069c802649bfe800a6027a2c003e08107ef002a8080523d25dc001a08006df448d18800408046d50149a0803c089dd35000018804408002f908004b100d2a1001c0644b8001ab7de2c00180818341000224800c0801e250aede4801608005570480c08008019eb0008ec68ae400142304d40042082d3eb000058806008002930aa33880580b224802580801e3d00337883a86a7568001893bdd8002609da44000a0802bcd0017e8809ed0e97400280800d8520de94800e0da440004835ee50004e0800a7f0a9f64800604e0c800fc0807de9000410800c0386d800d00800f7f07348881c4121bb0005201b27c00140807d9f0082f480225eadc0000208025270011bc801c08038e101f1ac80140805aa300085480709c9b040066,
  0x80059500bac8803a2e5d8c000807d884001e08001d303ddd8801c01d730004208010912bc0a480081b55ac0028080ec6f00093c82c429ed3405dc44e83c003c2b6ca4006e0819de10007a8806c9d5560001008000e50800107036a8100080801723015350804c1bbfb800020800f2501ae6480120f7730004808072c700fe60800a08005651f0b6c808a08004fd01cd58800c0800833008520802a080125f022b24801407f834002a07d830007208015f71a059c80061266e000060802027001e6480360803d3700521880040c5d60000617231400e008013df177d6c800c08005152169d480a0a2626400c8025814005808003d714bfec802c08400b10005bc8066033cf8005e0803e2301fc14806e080285b09fc80801008012bf03342080382e46900004080d55f000f48801a0801271004aec8058044f040068080017f08003fd033a350070143664011c5384bc047e,
  0x40a840001c0a8c18006208140f300035c80de0d181801b008005cf09579881020802f4b0041cc800a69a47003e60394f4000a080001d2ef77080480803139008ee08008080345502521080480802903074600802e0800607002b2c802a1e357000780807b3b0005a080b40802755059e98802a15a52400d8080c77f0094bc8024081f5850005f48032080082905da88801e080177b1519dc804008011ef00f86480bac4d148004e0879b9700006c80023530f80018080386f00059880042841c0006208ee7c010608a86e300003081c4b04628033008004c70895a8801609f9f6f00000c809c0800067746214803e0800a5713d468800c08148d5000c70801c080883d000528802a080a7590001d4800602ab8800020801541003fd48052080025f05c6d080480800c9527744080720f04a400b60801181000f50803408b3069000018801e0812b69002d6c801e043d70009808003d10c80e080300813b79002000800c,
  0x97838c00300375dc011208011151149c082ba0807f6d012e74812a076278001e01ece4000207cf58001c0800a61457680803c1b78a800123ecbd40036080649f0004c8801a082caef0001b48004080002b080008306c81d003e088179d000040804203aad4007c080028d370bfc801208315f700006080022d930401ea080001f26e36880300808621003708805c0800b5104dd1081120801cb5029094812802ae8400ba080240b0250a88022094ac4001208002a12d9ae0800812d130003c06c9f8001c080006b167ca0803e149e840034081c6210001ec80b408002c5146b5c83de806868020a080009508000fb1e5e45009c080214f018d44800c08318a9000054801a080013d00e18080700801147002ee080680852d000062df424004020334c0024080bbf9001e3c80e01fcbac0060080e61b00017c803c0800329011cec80120294e00072080c8e700019c800c080ac9d009fd480d2,
  0x8010f1021c788018080184d002d4880305b02a800080801885000e38807c0842f4300051080aa18116c0108080af2700059c8294080e4cd000364816c08002831536cc8030746ea4003c03f69c0018087c5d100017480060800e9b0057a88030597cd8007a0452540090ba4784006a08419cb0002d0803208023d5063de482bc08032cb05175c803c43119c00120820f800380801615000ea880360849dab00007c80b8020dfc00aa0800e2f2aee488012080020b00f97480280804531004b3c800c08003b9008ed480249270b40018413844001a0803dab007b80807007d0a000020800bcf03386c80dc1c90a400b6beb5f80216080e6830006c4820424fa9c00a60800607159f78800c080cdd9000ae0803c080cf610001988026080541301cfac807008008c30f39fc80fc0800a8b0e57948006359238002c0813d05000d60800a0805125003fe480080800cfb001114801003d854002c,
  0x500f00040080149f0014d080e40564d800081fe578000c0248e00010080110b07f98080180ac8300002080028d2c60ec809021f104002208011c3001a2880b608153b900298c8012080008b08002ab060039003a080a49b0003fc80fe0800bb704100880880d6e4800964344b4024602376005480849817000070805808468df000060803808004d50040d0800c817f18001808002417531e8803a0800b1103204c802a080012502f6a080180816bdf000270801410f61800360803c4f000de4803c080027717962480060806b27002e88801013be28007403c9b00028080001fb3f4c0802c01a6380012039cac000c0802597004214805e08001df338fd080a40501f800c008002f508002f9016139022e0f9acc000c08400750000bc805e7f2dc800060d602c007e08011d7368a30806e080204d006eb4800c08000c79446448052080475d042df88054080060d00921080663f906c001e,
  0x370dfc02ac0803b5f004f548018080009d08001c10ad2250066080279b002cb08052455f7c00080800481022a2480300806869003ac4806a080011508e21880120c0cb400063db3d800360860f7f000144805c061f7c0004080016f00e88c81a6080115906842081ae0659dc0048080395b02073c801e080010f080011b021d09000808c168002205a3e4002c082957f00010c80180863f05000034800a0807033006d68804808385a30005e880440392f00082745c7400d4080c43700014c821a080012504b030807a0800a990f0c8c802e080013d01c200804806aa1000380800095cccd00802e03ef34028e7bedd8000c0829ad7000a50803ea15c04000c08001e7be9b9480101a025c002a059868001a080a28900c4fc8408080095f002ddc80ee3b1ee80182080017b00cfd4806c0800b2d09236c801e02603000820800e170ea39c802401f65c0050080c22f0006dc80ca081e6e30002d08050,
  0x859b1f0000348024080017baa035c81120813b11001b78837e0eb5fc00c2157508002844551800aa3f907c001c019f1400481001c40008080197916736c801e0800047167380803c01bb480090635468006a08077cf0056f481e22923d000de08004bd00a46c8010080621d0037148018134dfc001a08000a75a0550800cc615e8000c08006ad0141a082b04c9f8003c008000b5046b00800c08003291858c880423911c400540de1ec007408e2ff100006480a812fbfc007c02c91c001a0801127331dd8806408006b9097e90802a1e0924004a0800139286198803008097490027588046095bd4005a0800b1b00469880bc04867000780e0060000a0800b5780b164803e08105cd00061080a6080082907b474805a0840b8500039080a2035c640008080c7390062b4802a45c38800480800f4f3089a8803c080384102536081c013ea20024e,
  0x4b63c001402ad34007008042e300441c801a089358100011880180801307015b1882020856fff00014481fe08003550857b8803c02004000ce080561500121c801c09fda1300000c8002158ca800121d3414006c06cee4003c0800191057224800c087724b00004c807e08e76230000208036080a11100016c80600804de10014cc806a08003b37b9420813a11bb14012409d404000e080005908001852b2c99000a0800dbd0be77c8032179f900090138430002423ce58001e1800011159f5c801e0802063010870802808017cb0012608074d0e5a8005e080315d01bbf4801e0812cf1000c008036080051b00d10480c801d884004025c74c00380800ae5088a248016080164500d2788008038038002a0801db700580c80720996f5100002080540805c0f000e688042020c140442168ed00030af653000660806f0d000dec80060800565309198800e0826f65000c04801e082d0010000e0801e,
  0x8028f70512a880a608692cf000084802c080351d07049c819e080775900c488827603b5fc004e080077900302080340800293080033b006589002a3b0eec004a08003a9402830800c08003ad009538803a0e517c001e01e768006608bbb4008409021c300002480a21b735003060800409013f5c8032080fb930002008028087ca770000908032081068b00019c811e07a4300258460b6000440802351010eb8802a439f6c002474e744001608003f10057f0809632bac400080beab4004e080232f002498824402d45000e620e5bc0022080240b0073208098080259f001730800a041a240012082af4d0004988014080949f00121080a6080124100f024801894fd940026080083f009f3880481f3378007608002a108002f90233ad003208010850f368880660c507bb00000480ba08002393df2c8803cc40910002a080394100c97c8130094413100002482580b7abc00f01c8ec400e4,
  0x3bfa84003e0801d7500b720809408337330000d880840802bf90843f0805c2a3728005808004a902adc8800e0827487000754802208057d1021a08803c080319f005e50805606874c0178080064d1f42448168a9340401b6019f080458080029320604880180e8348001c08001990d6e00801ad9b3d4001008001d30361bc802c0800fa71496e4802a080002f100005950870100040374280008040fe8001c7981500048080001d5df4e0807408006f702e46880181d8e58000c091194f0000108064080669b007188802cdad1700042030f4402080801e25019b2480bc080709100190482c808009ebd0ab44806c0853d0b00005483a2dbca9800425362ec00320999d77000010806a195bc400381a78cc00ae080555b00c4d08010153150000811f420004206fc9400243a56ec000ac05580008608003c7009d9c801c3cc56400140809c7f00d16c8006,
  0x557420001e081316f0000bc8048096ee4001c0801e0b108144806208007e106e66880040c21900018080003b080059509ab61000c1f5c48014408054f7005e80800608012290f567c80360801e8f162bb880b0089254b0000c8800c18f9100058685560003c0800d8714c508800863cc28004008002f5015d98801401eef00064d6f9c8002a08204970016a48012080017b39069080500807edf011950801c080955d001d88801204e83400de0803541047388808c0c12a0003c07b9f8000c080366b025330808e08005fb006684800e84128800360bf2be100000480160802b3100e340808a12978c0128080dd7d00019c809a0c89280302080037104e79c822e0296a8000a060cfc00ae382a8800aa080038f02dfc4812a0242100014481a08000605a73400340805a17000384802002c5b4000a03dec000bc0802c93002be880180801d210f4af8805e,
  0x8032f901043c800a0800043080012537b451000e080102100bce4803c020da4000a41b8480050032878001803e4980016080069d009bdc8072048b28007267b66c00c008116e700120c82660802681000c8880f6081b4750006f4800c52d57c055c47fdfc005a080045d08007cd003619000808004ff004688800671978c007008008c31d2194806608001b10dc800803e0802f4000a079890001849ddc0003e0802d4900053c800c08b88070000a4800c1b37840010080085d093864802a079560004e08004e10c3ec4803208007574b28a080160ad8740062091eb000760812fd70005ac80980e0eac01605583fc0026295a6800121c10fc004008002b3013d34800c0cc054000802374c00763c4290007a0b1dc4019208017270e8f2883a00a2c4802360b500c001e037cf0000408103bb00067880060804273001674800e,
  0x8029f30191408020039c800052080033d004fbc800e080001f1d66c080100800dfd2bf860806e080cc590090448042080ee6300014080225758d40012080110500dff8805c9b2de0004602c85c0030080850d000534805c08009712dafcc8058081021700014480d4080a23100025c80c40800f250040ec80f808004ff00aa6c80a208000df08000ef1b6d1901187f9c98013808021e50008888152082c09b0001048202080011b0107a0803c08a30010000d8811461f08000021f7e24006001f7ec00d6080b48b000570806e080556f0159f4800c0802eb1000a94803c080440b00c82c80120800869002c808016080021d009c84805a08004a9004fe0801a05b8c4004605f820005412391800aa0478b400ae0801253085288811a0801a7d003b9c80581638cc007826a1440014136d3c02ac0857785000074803c0805c0901001c80068b1ad0001e0806ceb007ec480f04abafc000408199a50002dc8044,
  0x801093019c548178a27ac4006608001070207a8804e03c12c00f059f22c013a08003f500405880d80801c73000de880661d1f04000a0220c8002a080100300105c801a35e210007808543d1000140801808021b301e610800408003731c939880180806e450146288044080089b03f2f0822802420002be080abfd0001ac802208182210000c0807805355000182642a0001e0806caf0105e480060340980018080069d01be588006080612d00086480380803c11015794809c080024100d91c81b60e8658027c08009eb190d90805418df78003408333bb000780804e1719cc0048a0682400180237b400322e04c00060126b000070db3960000814df700022076cec000608001610eb8c0804808023ef0049b080122b3be400120809cf1001638805a080018508003290162cd005a08002f95c9e8080a4080006708002dd06eba901c001baf801b80802be7000a788244,
  0x80032b88ce2880361c5f94006a0805cd100f108801208042f10013d48060080538700ec94800608013190bb7588030033ee80006080976f0053dc800e01c8800052080065500dfbc805008011c30055e4801c01ab1400d87c03ec0050080025f037b4c8082083805d00021080b411572802b8084714700013880d808011ef0018d88002080091d001b2c807608007271a05688002080534b008f9c802a34376000900d6dc0004c2ae778004208033a304a2a4806e69a16800642000005080002f81180100ea08001cf00ec6480620f68680046050c4c006208069470105b8801802247800060a029400b408005ad005a6480b40804133009cf480224dd798007808031670048d8801e29a294009e2d84a0001208002e3ab787c80ea88e6e800240802f750064a0803c0816b0d0002f8802a06febc008410757c0006080025f0123408018080bc6f000250803c09cf2800d2,
  0x800edb00c4f88006080374f001f8c804208001c100b658803c0565e0000e8d61b400120802f57007a20800c0802acd001028801c0803b890492308024158bf8011008004eb00426880a208002410112048066083baaf0000f880180800167019108802208055fd00b6dc802605fe88031e08018a705398c82f20800a85004b18808a0800dd501bc2480a251f960001a01b14c00100800577003f2480060803d9d002940800808000ad083110808e34a6ac001808000430800047370ddd008c0dc534006a1a39e8000802bc1800060801ee30e84b4808808001f7010374814a08001670800233013e49002c080067f0045e0801c448848006205c06c002862affc0026080eedf000388802422b38000640800de50033a8800802a3b80030080004908005030892890052095246100000c806208368090000a0801c08003719133088476081c6db00076c81180802ccf09faec80aa10000a316ebf8807c0267c0008c1483580078,
  0x19b2f400063993d80020baafd8000a060eac00120805c47004ec080800801d7d0aebc0800a080020b00fffc8108b3cf4c002005341400125551e8000c0800f7f0060a0804e08020b10040fc81361b5a180390027be8004a041f74015a08001cf0c5730801a08006b91b1f84805a080cf5500048880940800f2929d4e0811a0707c4002cbd72dc001e0d5118001008082d5001c98800e2f98ac000608215530007d08048021b0000a0022d40006049cb00003e2d193c002a080249b001610804c11e27801080800455006af881b6080a44d002544850402600400300808759000894800803c53c001820506400225f2fb0006e0800083048afc8072d8bd70003aa48ddc00442a6de4009c0821ea5000074806c27d4ec002a021a90003008003b3096110804c0800071247668816a5ea86c00ee,
  0x803079002964803c880aac002a080033507053083380ef2c000a608000b506372c8086107ee8001c0be7100174080267b01f008822a08008bf25550c8004287a9c004227cb88000c07599000080800151013dc080aed587bc008e0e1048010830c1f80032721acc001e0806a37002438807e08000ad08000c7016c35006c05df2c001c18b67c000e0805a170015b080420802bbd013934800404bf54016207752002a8081518d0034f08010047bb00026035bac001c0802a9d06471c8020070d8400b208000bf08001190306d9000e0f2c5c006a9cdd5800e60a18ebd00001481360803d73030660831408006492d08388018178f28001096b808000c08000e5080024b019051001e08011050050dc801e08c67d500007880f808013bb0d84d8800a087604f000144802cc7934c002e0800af101c9e0801e0265a4000203dd6000b401c4f8009a,
  0x33b974006c08007c31700bc807808013450051dc80dc01cbe400120800683017d90803606261c0038083b7d70000dc805415e06c000608000e508c1e080165c8d4c000876f994001c0800e2768fe7480140e0f8c001003a0bc0006080013900b838801e080046306d68c80a801bdec007a0801a8700575880940818c6b000f30800c02faa8003c08003f5489ea08014099b38003a0299c40042417840006c080025f01ca28801202565c00680804c33026ccc8042022e70026a08dd6c007c02abf400080801877006a04803401ad540038080094d0101ec80700874f4100003c801e08014a10010e0801e08000d313c4dc8018080b3e30053f4801817a8c4007808146e9000264800c08000e503438c8036024b7000740f7148009008002230675088030080d7a7003388815a02175c002a0802f11038d6080024eca9c000a0353580006,
  0x8013df02ebbc800a02ffd000720d56fc00f808ea6c700005c805a0800e27003748806a05a144003c09ee1e300000c802a0801675005a78800c0e73f0001e08006410122ac804480a8a40028246d8c00d20800bcf0018d88102080040700c30c803642f8b8006e08b334004c037c140018080a223000c9c807a089c7850000d082744ca598017a0801d7d002634802008001f30e32348034647afc000e0800f5b002570803c089b399000038800c0989e001800800fb3385fa080d20848ca900019c80d20800821003938803a03e94c001a0805cc300167080460807c31000264812e126cb8004ebe72dc003c2589a40004083925300063c8066081bfb5001b6080304b5940005008009f7009da080ca080305900108c80ba08003372e5b588018080078b036f48802408011691c43a0800ea35424003c0816b1d000e3c835a0801cb50471b884260335240022315a08001a,
  0x8001df080033700c54100083d56b000300801efd003110801e08007e105c13480660286e800520cf7a4003c1bf3cc00600800c2f01296c8018081565b0000cc8060069654003208002579d9ec880180801a6b0028e8802e64689c005c080609d0086e4805208000d303f09080143427a80028080038f017568801a09bf8c004008289db00023480360800d130012188014080800b000a90809c3795b800220918efd000024800c080048100d32c800e080178d02c2c0808a4abf0c01ce0801a23002290866c08ccf4300005880c008004a30f4a38800c0800347108da0803a08000ef0fa35c800c0800427dbb784800ca591ec00540beaac0006067de800080802e97000748803a0801bd1035a0c800209260df000040800a092baa700000c80480806ca900ebec801808005ab016d94808c080e46d001ae4805e6328f8000c936f000024823818003e03750400f6080c8270006d0802a0814563000ab4812c,
  0x8004fd0068d8801c0250500002080580d001e8c802885afac00262c6dd0005208154b5001fa48026080018d080028d08864100d6080564d008f4c802608002f90070a8805a0800aa90123f48004045474000608004a90d6b00800ec7fea4002806a74c002c080266f01c04c834808001af080061f008c6d034c08020e7002994806c10188c0008085e45f000044801008000bfb263d4803608002dd2410e080740800b47096448801208008330134ec80300802a6b03b89480129ca5b00084022948005a03dd24000488c86c001a08006fd00917880120807735001a9c800c6420bc00640809e0b001dc4807a07826000120820e2b00042480180319f40046021cc0008a080031305ddbc80443fe74c0004069e1c009608018e50036f0803c151ed8001a01bd3c007839bd2c030a0800fa108cc4085544210d8005829ac48001e080076132ffdc80146a00040022,
  0xca8c00018080066501c3b08036080686901b7bc8078097faf100000c801e7fb1c8001a01eecc001602dca8004e3885fc004a08106bd00014880340802c77002a0080065f382c01b80803f59002d8c8238080025f086a6c8024084aeb7000444860e08003df1e8030803c080009708000a74c01990028080fd3100019880080802a250081e88058080021d0612d88008775a98007c080038f1c66e080020ee25c0030046e14001c0801d750013ec800e080008b01d27880060801ca5029734800c0ac2d4008808019b10d6044805a080034700e280802c06aee800d209966400160801d230008b881862382cc00e601c180000a080011b18cd14802403e9f404f82b4c1c023608111fb003f6880d8080210d00bd588010080006508000b329a1f9005a0b9c1c003c080029515cf0c800201bcc800582878c800140307f0004e01987c001608086a5001d88803e0801b371623c48012,
  0x41526c003608011c5001b4880087db0a80030080132d2d3638801242859400040b96dc004208005bf674658800608001eb0076bc800e0800a99002e30800c0800107b97968803653b59400580801eef04dd6c80507c6e1c0016080511103897081280804bf10010408082080009d08000ad04e44503a409a514001008043e7001134802008142430026fc800409e5c0b00000c800808be27900001c80460800edb041b50800209163c001c080013d03e6c4801a0802363002d80800408c6b2f0000188014946df0003cd9b32805160810d23003c7c821002cddc003a08296a1000078804e080235302a1bc80140802b3300079c802a1e3200000409c70800080803745001948800603350c008808000a3097f44802c08162b30005cc8022537930000c080120d215f8880440800c41856550800a1041240020027044000a3f913800061ce9cc0078080076d01773c802a076128000c,
  0x813c0d000b98801e0801273112ab4801611c1000008ce5550004608080230120e48072088980000808001b700acd0802a01c40c004608008330235b08020080092f003670800a080055700ec9480180800e6b0052d480480802fd105940c801208009f505a678801a08008ad816fec803a0846e8f00027080500800bcb0085d0803a8a3dec028808077f9000abc8614038e7c000a4cdfd0001e08010f3000dec80140498bc00120873bd9000038803a08002cf19fbcc80780800305080042700e5ed0002080061714dd6080520800313045b7c803808cd6c3000014803003f424000c0800853041a8c8028080040f0b796c81162677280034082d35f0000f080200804e0b003010806c2e6eb8005804a3e80002067ffc00720235400154081b37f0001988086081cd830000948282acf328001e0807aa500100480469e5d40001e080000b080001730bcf5006c2863bc00420801b73094ff88290d192780262,
  0x80017f08001a30ade51005c0b8e98000a151fbc000e157cb8001e082bdcb00095c800608000b3288ac080340800dd5028518847408001f7080020b0a1551006c0802173000f78836008001d30280f8806e734954005a1982f8006a0802197048a4480b6078d7800060cc1f11000004804808007eb045e0c801808004c1308c2c80180801a7d00467c80226577f80050c21458002a08078830005e4803608017d50015c880060800833004e8c801801bc3400280800bf5006aec803c0802ce304479c802c08075f500b4ec806408a51a300002480140810b9500137c801c08006071cc35c802006d2d4005808061550003fc80024b6cb0000603dec4009002bb340048039704009608000ad08001b102f2e900420800167277c84801e3631e8002801b648003e19240c001608006cd0021f0805614c9cc012c08002d7036a24809a0806b2d01fed8817608026530d606c809608005b305350085ac080062ba6af188120,
  0x15eaac0042022b40000c0806a75001fb880280252d80014027dd00064546528000c2f63d0004e03d5cc001e0800b89082398800c080285b0013208048080002b0cdfb0801208006174e867c8098080033b080051b008ce500940800c2f005784829c0802b4b007fe4807008d86950000248344084a459000044802808023e300357c800208002870176608036085d74001e3fde6800240894c39000050801808001b701b2c08078080697100077080ee100001d1935e4802a025e600060027420003e68174c00103efa2401ce08000f108001250d7b69003e08034a501c274814817b6140002081233700150880be509e14024e080754d0092808012186884000a0800aa908257880540800d03710fa0800e080247d000ac4800a0801e8f02caf0801424b108007e080fe2f00336480b2080163903bec8803c08034e1044e5080080506e000b47752b800fc0822ced000100802e08003a1015444805a,
  0x8000b343f1f0801606ddf400b40800d2b09af14815e08001c101dc6081b40804ea1009fd885ee08000b30322d480cc082232700048c8008081af53001144800c0237dc002a0800fad002188803a080033d09393c801403c5fc00887b9ffc000e079a000082084d0590002dc80267bc190001e08012310100cc801201be5000421bece400360790600010080074500414080080261500024033c08000a0c0a1400600804e950010ec8078080044319b44480300ea87c000808008dd2760dc801808001af08001b102c80d001e2d30c8000a082bd0f000054802c0800fef03bec4807206ed58024603ae14049c0800edb000f84824808027730019f4802e324558001803589800e0080259f000958801c18bfa000480750f0001e611694001a080004f08004810549a1000a0316ec000201af68005a080076102470c803008c7a4000a17d7e0000e,
  0x82df7900023480060800265012e40823c032e8801e4086208f00018080420800301006324840a0800b15001be880884ca2980030080055797f5488018080015b22ba98805069a95800a808002bd007fa8801208329110002fc801e0800e8f0018088016a31a9c00a210004a900a42880448a2000004008018eb008b80804401e0880024c630b0001808001eb16b580800a080abfb00027c80920802bbd00f09882f2064a1c06b688ae78000a0802e1901997480080f380c00420d34300024084c9e50000c8801c234e1000020957dc5000014800a0adef8006e08003d702ae54801e08016eb286720801675512400320809b1d0002f0801c0802d650ac4b8804407cd9000240421e8001e7cdbf4001029304c00b6080002908003a11feac1000a98b7ac00027b12980028080bafd000198803c0800ae507a8e080065ca8dc000e080bdbb002fd8801c100006b898b0080c8,
  0x14fdac005e07c5c000aa080aba700212c806a7fd7a8003281397c001610000359fd5188006533c640038082ad5d00007c804208013f900359880640800fb3583a40802a08ad02700002480120800e71006978803c02eb30003c0216d800540842841000150806812fe2000180e2150000a0eca9c005c080078d00e744803008fa9400be05ba88020608030cb0155a4828e0805d5b0011e08004581d78000e080a3c700022c806a25dd7800200800049d53dd8802a08015830a647480c45390640042686da800744667200184080004704a3288146080eab900031c807e2cef700040085e84f000030805a9cfb340042289e48002608023290555a48024076b5c008813bec400023d08d0006c0801da5004bc880a2080363b000454802e0801b4f002bc880fe30a01c006496de9c008a342f60000e081152700362c801c,
  0x80d4630038e4803408000a7179a6c804409fc64002a080064705228881720801e13002094805c0801d3500106c808a081753d000208800408000290c1440806c5dd188005c27e5900040024750003896c8c0002408005e7002af8800a08003f14e753c80620223a0005e080075145846c80300317040144180fcc03c00801a111272b482480806011008aec808e2e6350002008074410022f0801c080b5d5000168803208004690362548058080009d021d14800c105cfc000e081e2bf000df080cc0a09b01000008811408055630033d080420a07e4004e080004306d8508082369654000208021a1005258805a03f5d4001802ab44000a08003f5033390800608ed5ef00003c8032080341b006f4080e808004931a5230804808022ed033f6080500804541033ac080d0902e20046a02ea8403300198140006023ce0000408013f304c1b880960210e400660b90a00032,
  0x11b37400180809b9f0086dc803c080348100e724801850fe8c00740ee8ac002a080da3f0045b0805a0993d0f000014801c080292301f0d481ee0800427005978806c723a3000dc0800f4324c7c8802a08000e5d43ae4806209a24001ea060c0c001808020330022bc81a00800a21028b0480a20f0ae8002e080064d003ec48014080652f000acc80184f407400840804c2d001ba48198080ed2f0002b4802e0808a0b00bcd0800e08533f30000a4813e080051501fdd880a008002230217c8802a03a34400c62d007800800801df50038d8804604e9240050030314006408016bd02a984800e0800301cc59d8821408041bd002a0080600802f51000b40803c0621d800320548440004080049d007bb4801208045a3003828812c2f5560035c156668004208259e100011c81f607078800b681a8a40016080010f3d90e0801803bcd000e63c098c00a2d90ee00012,
  0x804b13002e40801e0803e0f00071c80640801f0f0257c480260800c11003230806008010e70012b080be08003056326ac80140817a01000644802e99ae30002008d01000460800371161cac805a0800a6753b1d080f008044d701065080b6082dff100007c847208020a1005100801a0b2f54001e08370c70002908046080bbc9000c8480189acb0c003c0373ec002448843c000208004d500f55080280806b95015cc0800885af9000601496300042080018d08003fb02c09d008e08009a908d2d083540800119014ce8801e08003370100448042078d980002080021d007bc480060801d7b00c758802808014bd0a68a88074019a200054080d2b3001ac8807c08009070eac008060040440001a089d9790000c4801e055d900018080517100c22080280e115000202b507000de08000a3107e0c827c8df1840088d50bf400a408020fb09157c807008268ab0000b4808640d54800401e013801aa,
  0x5d24280018436898002807bd3800d403c7a000c4af3db8029c18802000aec1259c0184080280300e0c4800c0a4dd4b00000c8048080072700843c802c155f7400180830c490008cc802e080690d001a1080240808dc50001c882060800745114b74825e0800ec30560608034080008302ed888002080127309a0f480e808000890de75c8074326a7c0054dbc29c003c05b44400222e77a800140803c6b0015b0802e7b3774004204443000125a786c000208001750185388016084c3e10001d48060070e6c001e080064190708081260808b210101f481b608009350b4e8881980800095bfb8d8800c0803b81020580804e08063430242dc80140813b250002d48066063a1000ac08029bf002e388110100002914db9881a8080d84d0002b88014156e00000c6d0b28000a0305ac0084080002b08000c70d8e7d016408001a33bdf4c806a085b949000030801a05eccc001e,
  0x80003b0800139126985008c7bc44c008a0800185110960801e0800409952564802e0800043080018d5065c9003808365b30006b8811a082a57500005c801c029ff4003208002935fd1888048080160f04d158810c08000ef90e160815c0805efd000a3880320803ed7015574818a084a62f0000308174080463d0059b8801a081fb31000f64800c081a0ad00083c8016348f30002c09c1b802206fa57802c4055d700002080bb3d0020fc803c08013f900f66480160807fc3000ee8801e0804be500a04480620806863000a1880242ce7c0001e06568c002a034990001808013df0f5b008040080013d0800407041881003e085db210000dc8012dbad600024080982f000298805e04d9c4000c878f340134c8c32c038e0801183019bc0801e30b97c005a5e6e3000020e342c000c0802ccb00586480640800e57235d4c80020841d0b0002188018b23d6800220bcf1c000209b65ff000010804221a4440012,
  0x8005d1007af4800c28ff74009008005e701ad84801e083a76500009080240824cfb0009488032235a2c004c0a10f4002016811c007e0805ba30026f080820860ac00060800e170163e0809c08006b904a44881340800ffb01e740841408018f520d27880160805e8b027a4480061c002000180800043080031d0374d1001a080025977aa4c803002e8a4000ca5698c00520877df1000060801e02fa9c00420800125029820803c0202f8007a0800277109bf4808e428bf8000808003df1d46888016084a24900042c800808022390947b480460800455005dc080721a367c0030323f4c003c0e1e7c003801d4a4003439b6c4000c0805d6501364481d408006fd235adc80300827b8f000d2c8024048cfc00260804f25009a58805808006c54887a881100800edb00146881ae0808365004fd4823c01fda401c0080dae700033c805a0cf5a0000c0800f9500d7e8805608009550024048028,
  0x8032b707457480ba08004691f60e080b40800f0b012f1881fa08043eb00838c81966339180014081ed850005f080181e2a40013c08002f5a0ffc880720236c4001a0b5f90001e080b6a500574480400804e190044c48024047f04005c0803b5900099484060800b570030d8800c080a0d90087908038599de0001e7261cc001c22254c00060800305010b608054081e8dd0015d880920800a21011ad4806c067d140028614c1c0002787e280006099cf1b00001480d295ce7800180800107372b68807c695fd00296080a5a90010cc823867cf5c005c0805da900058c80a00ea09c003e0c2480001c08142810008e8800c837c90008c5a8dc80012086578b000104800408001f305d42c800e95d37000100800ae7012e708056055f64005a080830b00ff50823408003f100f2c8801025a8c801a6095b6c017a0801693001298801c0dc9500036,
  0x2f13000780805bf3000540800e1ee14c003c0814d790029ec800c02ef9400120464f000a60ea30c001406a9c4000a080864100037880500800acf2f3c18807e75622c02c40385fc0064303f24004ecf9ea00014080041b49b6c8801c0804253001380800c1768f8005a10e6cc000e080127d02b438803c3015a000541f04f800365d580c00fa0fe5f8004e72df4402480818ebd00027480d8080134502d67c81c0164bec002c098e9b300001c80060813f49000778801608002a504430480120285d8005a0a6963300000c810a0fb0c001f00800a970394e0803c09dff800b63c8e2400521364e8002c1fc78000660800833002bac8066ac4128000608006fb04fbf4800c080164f090fc48034049314003008016eb1e740480620ec5d8002e08045310018fc806208002ef1a492880300804d6b0291088052,
  0x1c3cc8001403e8700006080051b03b87c802e080013703b44880620c814c00641e6084000e0802e5700632080124f54ac0004b8a4cc00d20800eb9000f3080f808fded900002080660803dbb0003ec808208011a54d05b08056030584003408021c10ce79c805cb29dec06fa3d58100020083372b000470801e07fbbc008a0800b23004c4080221781dc0012046ab8002a05ecec001e080033500547880720abbf400360199c80048080094907180880140826fdb0004c080124011c400a00800709c8eb248014080028d3c674c801e08001d302739880128fa37c00520802a6d01a5b0813e08006fb02592c804a080503f01be20802808004070b9790803808000950b1760800a0804c670187a48050080020b288c8c807c02166c00c60800a61022a28800c08312110001b0801401d438013606d0d4042e0be6a0006c080550701f918800a194c640042,
  0x80317f003bd88036635d04005820f2a4001a28b21804240ca38000f008000e31156e080d408011270110a88058035ce8003608008590229a480560809fdf0043f0800c24ce0800480800aa900614880be08003b90100ec80ec2b87cc006a019ce000120801b3b002394800201d1e8002208000e505b4ac80180815a1f0021cc80aa08001c101e47080640ae16800ce03d534004870c1140016080055d01b2d08062068efc00160800751080b20802608010c90989cc80040801f8500f2dc801e080275300153080380dcfa00012a0c40c00640800b93a4f2d483d808333fd00018c80320ddc60003c08008ad001f4880960a0234010008a569d0000548072893ce803fe080682d0007ac8024029cfc002208013450072908026342cec00d8031084001e43da380004080011500e9d08012019bcc0026080122900346080400802ee7004f208024,
  0x3d2e8001e0802cad005834800401ed14000808008150021948066080408700131880b2a5dfa40122064720004e0801aa70447dc816c080055da78c148006080125f003a20801e0826a9b000474803062df84016a03e99000d0024d50007455979800300965d8005a3bc09c00e8051f3c001856de94003c0801c3d001044802c23ac8c00ee08002e7068808823c58abd0000a08015491348bc8038094fe400220800eed002b68806e08021850062ec80780817e87000ae4808e06e1c000860803307001c5480540801f0101cccc80b26625380156080138b0ca11c826408003370693b480142dfcac001e5aee90005a08008f5003de480a6080151f00bc70801209e8bc002a08001070165a88002080946d007654801008069d300789c803e080a98003c08005d512d540806408001cd04b1688036cf5d0c017c9b9d14001019026c006e,
  0x810c9f00139c810c08003470048fc810802d114044c0c1474001e08009d9038ad08006080a97f0001948040031f140102080085f4a13c080120228fc003803455c00280800241027504801a0801b3b04ad588022080c2a7000684804e0800af300cee8802408001b70108008032024b3c00180800bb7086fb48012041258014e01985400380800c9100125c82380835c8d0005c481320800ffd3b4b58801a0efac400a2080b201004310802a12c45400ea080035b00c548800405fc4000265be26c00fa080011963948080180804b49003090806e0800dfd003394803008e0540010080010f080022d023185004a04aaa002761061ec001007710c001a08017771b7fa0805808000c5014430813801fb000140186580001804f390008e0816217001f2c806c07a1e400e00832d850006c480460801fd3000990821eb253bc002e0801aab07d89880bc0f7000000c,
  0xd470ec0030114724000c7e0e8c0012039ba80024080fc01004f00801235c47c004208044fb004b8880240817a3b0003d0802201e414000228124800840a4cc000300800b29001720801c08168df001128800e4a8174007851c6d4003408020fb0014c4802c4afdf4002405adf400466c7368000608000ef02565c805009ca54001c0804f6700579c805415d104008c062c24008204986001280a207000c0085f3e700005082100c1850021c0801807026b788016080068303c65480c6080283f089a0080244aaca8001208ccbb7000054800c0804b25022134800608185ef0004b08030080042d1b38d0813808018c10b54a080d2080421f000ec4800208001eb0432c8801c08002b300ce408026081103b002aa4802403ab2c006a0800b930016f8813a080007fac49bc80060852e470000c8802208002ab21d7648038019924003608007cf0388b880f6,
  0x800737008e20825e08007cd036f9c806e037d98000c13b3b00006102acc00223b0ca0003c080092f08f6e88026035ffc001205d1e80022080085f102e3480384fa6bc000405907c002008005170ab3f484c808087f70133cc809a080004708000e90753a900120816d750000b48014080112d001054801eb983900034080244d0333a880a80800bfb0d92d8805008742310001b8807608119ed000b64800204a498018a72fa5c00500c0dac0012080019908004070203910060b123b000400800283061bf080bc08061b500066880760804b6d000ef4800208035e703b76880700b49a8000210000471fe13c800a08054710012f0809c08000d3015e2880e44403700360093dc1d00003080665e182c00260813ea1000d888048080227308e798801e03196400460800ec30114c0802c080b54b000b38802208098cf00d61480240804739001c14852e080077900dc80801e0800f43003d8c80a4083953b000044800c,
  0x8418c001a088d87b000070800a080ea5f00017481280e87d4003c08047510009dc806411640c00540c6d44009c77bca4006eb5f75000780800233027200811e08133d30038f4819208006cd43c9e0809cc94278000e08152c90001ac80240ef4bc0034081ce470006cc811662c990033ad537bc01caa1e268003c081d0750000d080100a593000360801f7b02f2a4800c080c2ff001044801a080b9ad002878803608016eb002f2c807206f2380042029d1c00c6420aa8005808073e500052880c80800ed503f7288190080006702a73880fc0803e570007e0823c080019900d7a8804e0895ff30000ec801608003a101c620801e04359c003208009ad03a880802e5d1fec00c2095d3bd000020802e27b424003608030fd002e9880902da8d80048080bd41002c88805404b480000e08052bb02cedc8066081ef290000c880220814347000114810808032cf000f6c8132,
  0x805a9d001fe0800e0391dc007c08018ad04d514800608001c900e04080144f4dc8000a08068bd0003cc80920800449008020804608001bb00e1b4826a0800f4701f200811c080273500b8588138494c980022080da5f00719480b00423bc0042095c900004080085f00ee3880424482fc000e08038dd075478807208182c900046c80700560040008080065b11fa34803c1ddd8400703d5f54020a0803e2304c2a8826a0495fc0008081d1310000a4801008032ad001f74800e0265180064080063dc61320800c08024d7020b98817c076cf0001e080037309bd5c803a08003e5004e60803608001b7080029500d7f501dc084ecbb00004480cc08314650004848066080016f8eb148803c0877fed0000208022080031d0b4cb4801e109920000c080c3ef0007f8807aa2eef4010235b5b001fe142f1c01ea082e5fb0003c0800c08000254bbad8808a02817c000e0e84c800360458b40004,
  0x80003b2da290800c08005fb00f0a8801a0df96c00043f0594006e08019a30c73008012084d5bd000034803a0800257006a6880500803bcb014fc88036094294004008078770001ec801a08004bd01a948803a68dec400600492540006080326301456880303b1d68003c02a39001e8080082108444081a201a51400740802089040bec8024080076d2f24fc80040800191039edc801e159df8005a08078d90001ec80620800d210400d08070059910001e08002bd732b0480b4080986b001224805608001850524e080181ab390005e1d0724003c0800529d721c4803808d952300002c800a08004cd0b8ed88038082e61f0001b880520801bc500192c81dc0705f400f49f25bc01ec08376c001aa8a1d800120937e2500001c80b8bf774400b0088e1e70000bc80ae082c8e7000598801c08025e10073508008080028d00a760800613465c006a0800fb50623408110287ae003a0,
  0x80095f00e540804c4c1aa800c204067c01da080201b00275081a455af1800044545600014082a14500012881183b5ea8008a01a004007a0800463951340800a93bd240044362a0400120805f95003280801e52caa400f608000ad0800277058da901a41837d0001008002cf042450805003cf50003a0800e3b002ba48066080cea7002670804803468000841480c8006208076c3006ac480240b579c00780800e6b0022048042ccaf1801a8084ca210001f8816208044650102cc81dc080489b021644811a08022e5004ad880ae2e936c001c56790c00121631400072084af09000204834408002dd0085fc800c0803f8b0256cc8066080097100f71080580800265193740805002c020003ccc941800942000003080006dcae401003c10000d307e6a88002080e9a10002ec801c08005e718a7f4800c0801d9f00081c800208003012ba59083760416f401e2080146f008c808028,
  0x8030d1000abc8006431250004808002a503972080b40800283019d2881320bad8c0038081125d002eb4803c0807e9d00d4fc807e08000b30bdbf085e0708bd000320924f3300002c825c080062b00260480503030c4000c08012b91c613c805e08004450043e0802c1a0ff800160800d13004a4c804e08002dd02a000801a080178d051b2c8024080857b001004803407e1d400120801a2f1470a8805008028f70011f880d20805297011d6480360800e090093388028042828001e0802c410b2d94806c08016a900122482720815493001a00838e0801e4f009a2c81b008003fb00731481b008006070104f4806c075b3400020800493010808804c0808c5d00219080141d17e800061b2c7400a60bb530000e0800b57003814805e083917b0002e8800201dc54001c0804a890043ec801a081ab8100029880ae0812659001c7c809c2189a4005404a5b400460800101012420801a0801b3b00095c80881586dc000e,
  0x80014b04f26080060800fa74ef174800208054eb02add08034a135f8001a084761d00008c80040806a2b00051c801e0833245000750801a080017b012584801e098f8000b217840401220806f2f005bd880f001f448000a0800eb7014c4c803c080115f01ff8c8036080052703f300804e089a0e500003c802a082a4990001b08008080071f14c8008034c6f8880050080031d0058b880a237c0ac000a083058f00072080240812e87001428800c080310902bbc08078080013901089080e40801ebb002aa88156080156502ffc4800608b0057000030806608442c00de38fd180138086e0290000488236caaecc00a20fab58000c08085630006b08024080b3c5005de8804e9746b400ea0836bfb0006c8820a08003cb0387ec8076090c91f000048802a080094900a434800808001a5060e2480281135a400081a804c00723c1550005a0802a1d003104802202449800020800d0f0b8aec8064080aa810001a48018,
  0x802635000c14800a08006cd0f2550806e0bea84001629d0d8000e0803cc7000484807e06b5d00072192e3c002e08018df18baf0810408003f102fc38823203b69404fe164dd800020805c7d02561c801608002e3032928801836a6f800aa433d4400600800c8903be9480060817a590003e8800a080085301442480141cb75400483c920c006a0806b57000dc8801808004a902fce880140800089080008b039d71000c0800b6f004558803c080283d02af40801c0815f530000d8806e0820a110000ec8016042300004a084f5890001dc806608002dd8ebb608096080556302213c808e080f83500046880020800be10153048010096bf4005c089732700001c834e08043e700e96080180802b8d015bb085ac042f5800220800dfd0629c480182a4494000608149b10004c8803c083b77f0000608024082b9ab000c4880420802e5b0004ec8026106d9800d208036f70343e4800a05c19000c009e6100018,
  0x8008e900fe3c800c08016550032a4805408078bf0002148036080296f04fa68808238d12c007863096c02ea080083fa3f240803606d80400a8080202d001ff4801e0813483000e3880480801c19083df88052203a0c004a083a80010608011c31e89948026080025f00a53883e40b81e0008a02747c001608035e7001320803608002d7006d8c800208000e3012d90804801ae60000a060a14002a08000df080015d172c69006c3a05600030115f8000d408012bf04e698808269d9a401b8ce1ab401d20800e1d05c64080b6080836f00035c802215ae30002c080585b010fe8803c08084cd003740800608008bf0883e4800498535c005013b074008208003d700ab48807a0b66fc0118080dca900029480b605b7f80106080076d03fdec82420808f8d00752880c4173e200020080c9df0038e08066080235100682c803408112b7002ba480360fd80000600803d79000cc0800e,
  0x80028d49a6dc80480b74bc001e08026ef006f90803008029d50a3590805c06d088000408012af104a3080560802cb700085c80281f7a0c0086082723f0003c8837e05b19c005491e32c000a0809985001170805a0800c5f0a78bc803e0813705001060808808000650289b08014124058001608003ad0800455004a7d001214e21800e001976802040805a5b00ae10800c0fff38001c08001cd128f408066080129715a0148032c8b2d001a408000c509b278802a02377401000801d8712c5dc80180800dd30016d48030080006108b8248024b209d4003c01db5c00aa6cc2b0001608a5ed10000b480444383dc00a00850f1d0000cc803c082e30300069c818010001190f717c807e08324370002b884020801499008bbc8024080187f0f4ca480260816bd300059080660610e40054080078b02df9480400808a190019a48060080336b0140f480440805f7701e7b48012037370005e0b23140080,
  0x9af5000721560b4003205fcd8005e03fc84003e08001bb0169108072088e7f500001c81c608001d3b6262082760993b25000024800606bcb8000e811cfc00160325200018087443b0000308072026a9c001a0387f8007885547800240976ccb000020806008006550353e0814e08009590112a483d2080467f0013e0801208032170010a4800e08c58b7000020805e0800f591384bc80240f2fac0032156bd80030ba5e48004208052c9005f54807820ef0c00186ff17c00240808909002f2480d801f06c0024256a840018040744003c0802e01040acc83a00822acf00009c80300520440050629e54001c01d364007a5d4ee0009a0802e030004d481a008015d700b0cc81de080009708000e501eed10018b46a800030090060000208088d3006814808431042c003a08002a101b7e080f2ab382c00120804b490011c8802e,
  0x9ae724002809684c001e1643d0000e1f24dc001608001c969fd988054cd10a00030080036d018900805c08024d900a948803c080023300d670800a0803fdd0027e4804e3f1b6000b40800301080035b017a7900e60c472400640800ddb113a2480200801619005cd480ee08003df013b4880c6583be400c01ea32c005a7271e8001a0804e17000a0c81da27cca0008808000b3080041901b751036201c10c001c08334210000cc800608054e9006cd880feb3c984000a053628000608006d9003edc802402a054000e0413a8000608289400b42a824c0018080002508000a34bfd55000402de94002408050c901e48c80b6080010100ed0880f408004cf2da08081160810345003adc80ee0837ccf000438806e085333300008c819c08001fd080040700d4c5025a0802b3f002f908006084475b0000dc803c0a6964001608006bb02fa008030080136d006ae0801e1c6a4c002c080109118d38480be,
  0x41d5f4002a080080f042e10801a02ec84003c1f4ec400b2080031d0105c08168081296100027080680c8fe001c2569f5402b808b4d3300002c8010080089b15a38c803209884800122e6d6c00120801ddb000820800a08001c1020094803cb59794001873ad6c008c080314b00f9a48024080016115877c801608393e9000198808008d1580094080f0790003f08042021edc00743988fc00b407bc1400580800cbb01ec9c801e0344d00024080b6630006a8804ea8419400ba0207a800e00806efb003bc880101a587800060b163c001e052bf0001a4b76fc000c080048103566c80dc080106900f8c481b608012b5007440810401f65803660804207000ba4829831bbc4005005e88c00420c7178004e08007270420ec8006080bc41000950807608039a10292ec8012080511702ac6080620fe71400460931381000030801a,
  0x72103400a20ffe08001e080062f016144802208015110010388014081cf690006508072080041900434c8006153d0006180335b00022080005902c964802a0b0e08000e041174000408115090001ec807e08006fd35aca8807ece87dc005a0805189005f888032080051509638c800421daac00720800df37462f88200978cc8005a02da54005409e3fc007c7af07c00302bcf1400a208053630008a08012080033d080065b004d1d0036036db0000e0800281020e94800c0801c2d020f6c80ae057e0000243fee18000408284d700015080064a05ec00120f7c80000608006532d85a48024602e44004e081178b000330800608022730359ac80240b9eec028408072d7000c74813c0800151532e9c81261b04b000800258b00034080c3a70042d880720800f4d1d9fc4801e08006110c74b8800e08003010068e480480821a2b000f74803609863000d6,
  0x781c8000827eb880406080110500182483ea0800b6f017118801e08001df503cf48014084c04b0000bc80780800cbb071474801c29546400184613dc00da08009ad365438800c0d7110000408001bb08a94880240800239100440801808006c5616710803e0b1ae4001207637000704454d000201ead3000f0079d900012b9be14000a080ded7004f3880140800371007490838e55242c006804b7cc030a1188300024322fc800380804ab1002368805a1d404c00600a1e83d00001480fccb512c00100802a010d5c84801808efbc9000054801a0c35d800160802ea505f154804e080ae490002a08038100001d0bd310803c18a4c8005a6edea4003a037ad0001e080007f03128480027e5830000a0801cc917553c8014080103d086134804e443f9800a2088d8c00060273080046080f155002724801e08000976734a08002,
  0x800cb90220cc80901db0c401da025c78000a2dfbc4000608009d9130ed88042080018d043e6c8014080ddcf0017b4805a0801003006ae8802e028cbc01981b47dc008608019a90419508016080c3e900167480240804aef002904803608f2cf500003080c827c500003c081c88000408004433a39808018080087125ecf080080800139054c408004080033b024d088050080040f0084c8815a08409270000b4802a08001bb5540d0804e0eb08c00300800c2500420c80424eaa1000da080035f00672480a60248d0001e704ea4001e1493280050080026b0353f88226089889300009c820415e36400182c099400060800089179478803266f7ac00180c307c0022080022d00e4f0804418bed800120800bb7069de4800c02abd4004ed5c9d00046a0a8440096b8ca88012803b43800101eef88003e08001c18ca2248046080084102a900803c,
  0x803cd10003e8802a08032cf054f04805a08001f721bf80802e2c3c1c003c86a3cc0036080441700354080c6102d2c0098080099b1644ac8042080103f421000800c01aa6800120801d75023684807cbf08bc000c080015d05d06c80140e237c000a27c318001475dd3004240800b89009468815c0823f6f0001508050d96c30004808041f90040a0801e0205ac006c0802f110047fc803c28e464002a08010af001dc080300800b2306bfe0800c0b08b1300000880600e2fb800c60b17e4000a08210df0000a8811408001250141c080500801877000d608018080003d080d508070100770002a08148ff0000e480da080472f01a4c88030080195b020b18802808013910033d880660801093013e84800e08053f3001fd080420fee0c0028081436f00012c8162080404303c1f88132080433700641480d40800f6700bcbc83a80801d1b003e3c811a0801d090516f8800a080006713ef848012999db0001a,
  0x8000e30ce7a0804e080014b54676c807cadda440018022944001a080061f4c2a1880100801a87010ab8804a080756b00089c809a083ed7f0003008020097f40004008005114e864085b402e2080042080038b083374803c087737500006480160806b41001dd0801e027a44000c0802d43000f2480c60363900030aee9d00008144e6000720822b1f0000f480100968dc00480800b6f015fcc81020801247021c48801452e46000100807e73000480806c0a50a8004808001510120d8801409b0b000060272a400d2146a4000280800dab024810807a08000ad02cffc80840801a510613fc804274f810003608044ab0005e481f00800293009d448012080aa39000300800e080298f023584809413e96c033872e95c027a0f2a48015808024170d028880309cc868005286a1ec003c0800713006b6480300804d0500065480141a7fac0040024a1400ce,
  0x800b5102163c80240800b99001734801408003470f878c80180ccb6c004c9cbf1c001e080512502df00800c080010f08001190bdca9001e032cc40062039148000c29eb10001e4aecfc0064b989a4003c08001b7142b3c80660a8cd8002408001af09f9c08068826b7000a00800aa93771f08018060300001a051aac00300800f470603f4801208155930005c8801822f3780024097c7000048faf7800120802a5501e9fc8002c88ea000300800427008bc0804e3efd1400044371cc009208001b708005db0101a9000c08002dd30946081d808a6019000090851008001a5080024b013dd100fc0864e310000d880020a276400240804e53015b4480121fc79800cc08b25000240801d9502b62880d808175490026388012b83b2c00520e90d0002602bdd400421564000016c5eeb400140911eed0000148012080259d000748801e08024a10b11e48036,
  0xec8c0002e03fa5c005408248b90000e4804a08001330800139034ec9005a1dff5c007e3c1ca800040800d551537508084080087108ea58803c080025101455080122b5fcc0072080258100aba8800608004eb00ae8480180800175032ebc81dc3c2d9401cc080390100780c802409768c300000c854e0811e570009b880240800851a501108072092bc5f00002c803c634d24002a08077e9001300802e08001150318e4806c1f743c00061275c00054028b78000c08001c10519008014080052f1eb9788012080010d1dc8e4800a0800509005ca080481cda90000808003b3029800802a53d004001c081d3db00026480900804177003edc80480804897004944800e08001eb00d198804808001fd019ac8805808019ab004938803e0bad24002808003a100f7bc80c60f0f90002c081b893000c98801008006d30060d8800c0801b31008e8080a21e504c001a080c07f00012880ea080033b026ac48132080312100e7b087ae,
  0x8005fb493458804808000b50d8408801468d7300022100001fcb8b24806611e680005408016190176e88024080001d1bc33080680800b29001c408666080e72f0009dc80f609459a5000038805e74dc84003c08005d101f314819217d75000420800fad3d179c800803dc6c000408013d90b312480065a4068007202da5c00320800bc300e6c08006041fbc002e49ff080062019de400d0080071301b60c803020e53c00ae08456d900010880140974b53000010801c08005111ba8788026a970b4000608000c7023980800608107b70001f4803a0800b6f003f0080ae08002b304e57c83800811a3d003a7c80c00816a1b00015485b808006ad0065ec801e052bb8001008032b3005898800c0804f07006fc0800208013f900430c804c08013bb02da8c803e0802b4f068a6880121270b40058828dbc00500800b150340c48034071a8400303a30ec001ea5d590002424a1280014,
  0x802a830051f480780809c2b00251c80041cf1dc0032080110b0016708018ca50e00046314a3c0038093ba4003604f828007e080033d196294803003c07c0042b5233806f6080016f0220c48192083f03d000278802a0800c1103ddd4803625a04800221d94fc0006272fe80024080058f027c308018023100001808032e9027990803814a2e0002406b8580046071d2400080800c071281ec802a082c1bb0000688010081563d002d78804e071784000e0a0270006408003fb012f78811a6e4d2c00247a64e400543fa98c032a0800ab506ca508126a5bc9402a272a58001b6083366500026c80367dd0f8005e0818749000114802a0800ec341e998802c0800419009640800601f1bc000c2f04bc009c0801e0b00106c804003fc9c001a099370004002ea1000081c5f20001e0876da100008c808e,
  0x9e7a0000400834cfd00048080e40802cdb005868800214ab6c004008002b300d6a4802a13b1e0000c08191ad0006a8803231f46c011e152b680038080048b6b8cd880720615ec00044b8f04000c2fc784001208011f50668708096082ad8500039c805a1b35d002603e387000d205c0440148094930b00000c8048080035b01a70c80621503c800427fbb8c003603c3280048087d1bb000028800ac14a6c000e143e78001c100003b323580802002494000cc2d1058000408111fb0002a080140b55765000008810059dc48038a0800593009324800808000b317d2a4804c1bafec018c0800bf5003aec802408004bd06bb5c834208007131e9a6880060800af33ea4a4802c08137f500013c801252f310009c08017f3007a7880100802051008e68806208032ed00055c8006125a580070080815900142880300baf78001408007eb1d15c0802a,
  0x811c7800880870ff900007880020819859000ac4801c080326f03ff84800e0801025004fd0801009ebb0002a20d44400300800cb50031ec800e08011d7035540802e100001d31c2fc803c0802f45001f2c85d253f9f8008a0807a0f000824802808ca54001e47f358004808000d3054d0880140800a1f2ed650810808058d5001ca080580804fa5020910801a0c04aeb000004802208004e1048e5880240802327053b50801a16720c00b8aae98c00240801c2b1563fc80444a596400e80a2f17100000c82240800427444fdc8042080d7270001a0824608e6fc0030080096b130b9480040955bc00064e47a0000c080006d0800455091579001e3268ec00a808015b508c9ac80b608015910156d08078080385300046080c025ffa001d40811b6f001888804ed22b5400d80801bbf00286c8010082e73500012c80ae29f3d00072053d84001e080078b15bbb080680800655a4a80082c2080026560990c803e,
  0xc3c9c004408041e7024fa4814a080064d028870801616949400a856d81c0066024cd800080802905000ed881f249616c006008004cf006064802819d39400a82c86740020081ac15001624807c080e76b001d94806008007ed03ec9480b0080045d00ee84800a08001cf2c5e4880ae080dbeb00710480c826287c047e0800aab00ffc0804208001d30742d480262d9d90000687f9ac005e080476f000828802a081543f002d3c8044083aec0004c1e27c001e18f5280056080082714c6ec8160080bb4b0013ec800843357400280cbe14000c01c1c4002c11ec54002208022db01ebe8802c08284b90000b0824c080e9d7000de881560489c403c00806fe300046c811e08c38810000308086080004f080010f07075d0012080aef50082008072080009508005b301ba3d003a0801d5d0294d8800208008cb01a97480f03cff4c001e02034800040819de1001980804201d0040032,
  0x803c89001b0080780ace300008029200000a09c8e5700000c802acba0d8000e083a5a900005c801616f8f0001e319ee4000e834a88004208000e503c3d4822e080045d005f9881261fa4a4001c08000950800827023605002608284110000588040080024b007cf8800c8239500012080004f0800409082d650024081207900357c8048081195300099c805408018df2464d480120627d8000808000fb73e3f880ee0812b2300039c8072c717d8006608033cb00930c8008083b7530001dc803008064f7016a448034097d1ab00000c84a67614f8001e03374c00b208077410016f880201ea0b8003a0801b2300371480663a3cc80012080010f08003c701c9bd002a08007bb0238508074080305b02d238800a080374900174c8014133d2c00962e48400010080220f027c6080681c2d90001608225c500012c80d4090934500004c823a7493a802400c0248001008222df000d38801202c4e4003c,
  0x80094f112704800c081764b0004d4804408010911ef1f48036080568f004f30802eaf6374000e1dacc800060a9ccc001206c6e8006010d558000608014b701645480760825601000210800e154c9c02da0809bb700e5e081a4019ff8024e6ef5e400c60805c0500a370828e08176d50001c480280802a89000aec801208088fd010e60801a08029bf017e4c805208026150a219880720817ca10017dc800e081bf2900014880601063b80010080002f8bd8c8804e080065500b8a4806008007371d9a9c800e0611f0000c02a6e8000408016c3008c1080863e944400340800fa100279c80fc082457b0000e48236591658004808004fd0052588046284c04001e146d60002008f0527000020806c43479800700807027004ed8815e082e9c90003f484ea2979a8003e080011908003b90622c50006cb1950000c75bc78000a046c4400128aa740003e080048b0033a48022,
  0x80158f0058848094427b8400de1c5de001ac080326f000868856e08021c10408548024080194500447c80300808851004dac801417ccfc0048ab39640010080a1ad002b5c800c0f89f40030488fdc004801f4c40032086c2ed000040800a2ce22400020804bbb00144880302ad29800301e20f800480800047506638805278543c003608020ff0974e8804296573c0038080fd1900035c801e080003d19a66880402cdfd8001a080027700e45c801e083898f0002a8802808018c718cb588002087d74f00003480d8035b0c000cb3cb9400461000013080013324db0100c00ce280023a6c61d4030e0c36d0010072d53002be0800f7f0013bc8006844ae8003273bc4c005a08025e1004990802808001bb193800803808066f5005bd0801008015c5004dd0804a091694003c08bea11000074801208001af0280c0800695039c003c080007f3e4f348070,
  0x110dc8003408046270006c0801401f088000c3ee600006a080033d0c3d5c807a0800eb70317a8840c0800dd53f95a080f20820af100049c805eae4680006c0800577006eb8801208113650025bc800e080240b0582b8801801b868008e0802659075c24801e080fa97000d20809e0808ab50036448036ad2a68004e0842aab00010480e408034ff001a24800608015c1012dd880ee06a9d401e890ad44008e080002908001616c6001001a0823383000e0c802808095810002c48042080040f205d58802c0230e0003408006a1010ab884280356c8026808004b10081d8803c08000290e9ca08012080335f0009b4800c5db22c0002280120002408058c7000328802a081cf2b0001cc800c0c3a4c000605a160001808057e5008170804609ed9c00aa0b375000300800dfd00f7d080120800a31744a1c800484ed840066080b04b002628803024874800260802f750006a4802a82c928017a,
  0x244b0001a08016090165dc8022a57f6800120809da90006cc804e080002f7b490880020801b31007db4809a4301a000e008021b500856082ca08133c700077c810074517c00141531940070040ac400125c2020004808006d90022b080cc1f7448013208019ed01ae14801e0825b13000078803244f2b4005a04b140001e0800aa90d260480122c9e6000341fe70800c2081267100014c80120a6c70b000010800c080022d0073b8804c08012bf138c60806e0801d350038cc8028080164f000c6c805c25f2dc004c04865400f00800b9b01143c802c3c307c003c4623bc0012267eb0005a03fc64001695091000260800d4f17f3a480ca08011a701bed083d208003e51fbe04802c0a1ee4001e08023b10009f8800607e874001e0800581051d10801e0801a8900422c803a08001e7059820800e08030ef0006bc802a0800a3d01e43080125e74ec0012,
  0x805e75000c18802008003a9011be8800401998000300d69e0003e0801069067a8c800408002f908003ad0208a5005408239a50003cc80980814e4300112c802808204bf00009c81822d1270007094749000e408038c900043882460520140032030cf8000c091b2e5000040803c08001c10800599017489002e080051b0038048008080042d01e32c80ba0800fa707cc588058039a68048646f62c0008112924001e4511600004067068005032a5a800f621970400600817dfd0008548088080003b04dd3c8014084d1a3000104802a080ff1d004b80802a065dbc004008068e10021248002080115f007558801c08000e91500f080a208011a1096c6c80120801c2b0154988020080d21100020880d20800f59013024806c42a3540172080036d4722a8803852ed5801f2080af13000674812c047a6400520800581366d68801a0215d400dc080e20300012c81081e6c54008c0803d2d053b6c803a,
  0xa4251c003608186a3000098808a08001016ba88c805a08001af00dbb080121d20240016080388f000d2080fe082268100101c8046080007f03f198806e080786d010c4c802e0800f470010e080c0a4766001920800e3b00f1bc803021576c00027b7a480006114f7c003c08c2a1100008c80a808310b100013480ae3099c80046141c5400065175300056a6e11c000a0800827013a7080562ca7f40090024bd401da08018c700793082160819e8b00081480e20802f4d00f72080020c05bc00120abe3800060aa734000a1ddc78006208042530006ec827cc747f40108080146b16a804803a060c48000c080020b00b100809e08008ad8efe7c801601ecd800120801369005334800ca6bcfc0032080f635001808803a04cbe4016a08225d900059080701db4d0018208852950000dc8300101f8c003608029110048a0803a0801fa506eb2c8012,
  0x8026c3002a30800e08000fb0874ac801c0824551000d2c807e08003370112e080141c890800780242180016cffbac0032080189b1edef8808a08053830144ac8048821a2c00deb034880124d6ac700054080846500301881882391c8014209e66b500000c800c28a7240026080501d003290802e29d6fc00180807e6b000bc4801e0801aad0ca8d8801a08038c502839c80182f1f64006c45b654019e0f4390009c354b48021608048ef0007c4807c0807925016434802450259c0026d966c0004e080fabd0004c4801c081842b000144805a080083300472881b21c4b4c000a0800481451440801a0356d4001e081a8a50000d0814e08222e900062480c608019a3002d7881400803b2d06d1788076933dec007408017b9003184800408502f70002dc809008000b50176648048080033d1f9f448026329890001c080008904f308812c01dc4002820800be100168c80ec,
  0xba158011a0fdfc400e801bd74001e01f9f8004a0800067080010d47f3fd005a0802e0d01a530818c080089f0078f8804616857c00420a3818012608007cd04adb4802c84a46c00de1e5668001208009c70f3e9c80220803ec302dba080140feba802c20800fa101b96c8036080aced000ee8829a081095d00018c817c08a3ac900007c80be08032c900d1a0802a0a5fb40008020d1c001860f044006c0a742c00040801357004944805008014cb0016848088020364007808019151340ac8198bdc0b400360804aef00057080aa106ccc003c0801ec1000dc480a20249e000907f8800005a080115900529c807008008dd008cdc82d02fd5dc017a05f8c8000e08001f7ad581c8006096c7000540800259110068804c0802f510024f08002081345100256c807016095c00086c7244005e0800ffb0027c0808055f24003be0c5ea4014a,
  0x10f82c00160800ec300cf788044080302900e9e08034080030101bee8804a4a6eac0064080072703b25c80201753f4004608000610800071041af10008080a757001100803608051f70002d4802e10bd08002408010a3020130807208267e5000084802a080244d000ca880789258d8001ebb083c000c9169d4001299bb50001427cb08000408004ff00f06080682e3bd00004080a1b70035588008080217d028ac880300801d3f04efc8800a026bbc00a2080004708000530c6481003225858c01ae0803367008340801408001b700be7880040803f3d042d5080d2080580d000fcc8348bfa08401201626840302438e480048324b0800400817ce70000a880140800a21001e2080186dad5000100800a9f002010801e080b33f005b14803c7585bc001808002d700ef94801ab4c568000a0801c8d1bcf54800c01ded40008070dbc00be080179b016a40801403bb5800c0,
  0xace0c001808023f90008dc802c15f4f401ec08082b5001c9c803002cec4002e080264b0015a88056080169f008f448226080096b00e5e080360674f4001833f924000608062a5001008800e2ca3f400ee080008901e3c08098a7f950003a080174100fa8c800802792c002a08003c71441788282c12344001022a244007a0362e0003408021c1000fa8804e0801db308181c81ca03569802e608001cf07f314803c0819f2700189c80200876c5b000034806a049ad000720801c0900636c808c068b8400a6080013d0800167033a09003201a78c0004080051b00b6ac8012187e78002005316800940801337002fd08054019908001201e87c00080800241008354801e08010a504c838805808009eb00aa588032023e7c0024900df4007c43a60402c079b30405640804bb30004b48012056ab8008409e6763000010800a17ac840014,
  0x8004fd0544f4801cbbe5f400140800de7785e4c80660e3fc8000c08000290825e08030a89b0000661299dc00302a9d6c0034080132d1054d480380802d1f026c8c80722131b800067763840012080012501acf88010502038005408000c50d09e080600805efd0002a0800e0802c6900403483ca04bd5001b002ab70009e2d6ab40118744594001801e9b4002a080023300ed60800e08b13c100002c801e08227a70002c8804808c52df000028800c05ed6000525c2a04000801ac54001e8230f000640800abd00814880141f6b800066182e7c00423c433000700804285008790806008073f3000450800e260b04001c08340e10003fc803e0c58c0003c097168015c32113001c27f961c01980291ec0016be09b0001e083ea4300030c804eba3c48005008003e557e37880c408082d5001cb0801e,
  0x80dd5f002670810801d04001140937380054c619b0000e073eac00600800f0b00e974801cc2f67c005c08df34003c7125c400780803d73006aac8042526958003a032afc00d208005ab6260a08186884bd400ea01c7400110167d2001300800f1701f44081388106f000a4b8f778000609d212300001481249d9c2c000204c55000060804d9b002224801e0826a550004888048038ff8003aabbd3c00120800397245640805c08013ed09d6e880b450e7e0000ca48208002a3c9c940148100002954b43c802604e368004608030a90257c48014080018d1a449c810808018850737d480dc50400c002c0800e8f034694802e021fa800ae08001af75708c836802455400a0080024100cc9c801208004eb07cff880327872340042107c90010026acf0026485e34800e4080037709d620803e,
  0x519d0013c0817acd00013881fa080116f17399c8024087df4d00008c801c229dac004a030b9000de0332bc05ec0800e9500ba548026080022d00c4308016085eccd00003c80660801f7b10d98880380800ef900749880640802d9d009f00802a79089c0012080052700364880180801b4703ab78801a232bdc00420800469006b20802e0800e350be6a4800208008cb00ff40800c08095350041d8800a0801d35004a34800e0800e4b07619880665a0b5400460c8fa0000e08000f108008db01126d000a080034700f930804a5b759400ca080048b0098588138133f6800080a061800161ace7401640360a4001861cd5c004c0cb45400360825c2d0000608006ae7a94008c08000df00fdc4805a05436800ba080015d1f0a74805408011f5002e34830c0abf74028c088529d00003c80020817357001cb88010ad9748004a03b734000a0802273052ef080260803feb01507c800a,
  0x2594400202c7884009008193a500043c80480786f401da21086001f208008270034348070954d1400440c66483000004820a08000e3352480805401d0680010080036d04e8e8800e08025f9000734801608053ab00357080622038b4002e080112d002370801e080138703987c800808368150001b480ac3cffcc0102c7c758002448b0a0001e1bcc840072080049d0366c08132088d9fd00002480901242840012080016105b248806808bce8001c0801241004b30807408026b300bc78820411cf2001da08047dd000a5481f60802851006900808c01f1a801980801cb700ddd8810829fd28001e178e94006a08db733000018802a01a70c003c0800ae505bfa4801e08002e300fe10800c13705800260709cc001c0804997010c2c8048080443b0015cc802c080e90b00124480044c9e6c007201fb60003c08167350002b8804205b854004a,
  0x8003f1104a9080069d25dc004a08002770a8350808808030d10283e080ba080483d000e7c800e08000d33f6f70806a1b2bec003015416400061cfd70000e080015d07c65480820899049000030800808000c1080043f0240e101ba0800185237e64808408321b500089480300802531001e54803c08c472d0000248024031a640002080058f07c880800c0801a03003ec8801c0804be900069080028fbd2c00423e9ed8005a23c894000c019b7c006c079a84004c14541c027ec4447000f60792ec0054bb73ec0034979fa402840800191017b8480520f7f0800025698c40052080732b001ce080680533300106537e4c00320447a00048081a1d1000dd08046080085f029a3c8014081e44f0011fc80302496f400580565bc00901f36a4026ad635a8003c0803aa90005a08012195804005027f6740016080061f0da0708156,
  0x5eb9b4002a0e730000180800b5700c2d0800c3d9b18003ccfd8c000180297f0001808029650019e0800c08001cf0091c8806c06e2b0002c4f7cd8003402d990005a74a1ec005408ac51d000084803e3823b80004080013d11fd90808c2323a8004c0677a00014b76088009a0800f7f1b8a8480249fc6e4010208246050001988002081723d0002bc81a20803cc7004cb080684764a001d407f5f8050a080026502c61480286ef1cc00182ea1fc009e082409d000098801008098830002e88054080014b0419a0801e01a4fc001e022e180012080015d080028302010d001802f7fc001e0d3a580006214f44004a08008bd00f688801e0870c9300004c800a0811eff003e28803203748c00060807d1b00c2d8807c08000a308001010180c1002c02741800840800a85019d2082ac080034708ffd883a022d7a800141e2c200028,
  0xb708000be080003d5329bc80140801025048e3c801c037134002408002c500564c8038080243d00533c80060b356000cc20d4280010080006b293718805405c28001dc858338000a2eedd4000208be207000070803a02aabc00500800af10b6ddc800c951c4c004208009550098008024080051700ef18800a0800a7b0bc244803c454a1c005454303c02c6087a32700006880700801f5101501880c001b01804a4093990003e0800599092c4480c609daa80012100894000404cc44002a2e40880068080055101419880ba56146c000a17eb3000245e5d08000eca2cbc0012080f1750006e8801075c258000c08123710000f0803208007c30696f4803a0801567090bb88006485fc400080cebfc005a080113902873884bc08002a5042af0819e1db13c03840d4df400542b615c00060801b550788f88022,
  0x8000a31aec8c80a80800fa701bd14808a080011b04e3a88018080094303b6e8803041c6e8004a080cdf1001ec480c4080028d00765c80c808004fd208ba4801e080ca9d00041082f80803af30036608020041f6000420800305244b8c805e130320004408035bf010bf8800404a0700008080401b006380800c080546b001ef8803008000ad080010d02378900481753880024080759d000730801224fa1c007c080017506438c804808000e90251dc804208031a9001e0080020800e7d103c248058080065b00846c80f034de740332a367d8008209fd34100000c8018081268b0001d480b4080005908001d3121bfd0062031948004641eac4000ea2d10000306d976000be080138b23b65c80d8080683f00698480a40cc69c9000004800609690b700002080160846d090000b48012080110b0027f0803c084c841000228801a080219500343c807608000a303f5288074bf6db0028218b56401240805a290032f4807801f53c034a,
  0xcc8654002408024af08570c80060ce3c00010080033703c1e08090080159b0a098080326bc91400420681280036080078b45cc1480220cc31800060201cc001e3c222000080800b7b00b690800608419ef00029c80e20987c0003008009e334cfe0810a195404009a2591b800380759580172080472300048c82cc560b6400060c896000b80800083072990806e02a34c032a080004708001d35e25810018735f100016080059f034cec8026080082902e6788010067d88002408009a9880950801806b640008c0800151023fa8801007951800503036f8012c08000c102f5d0803028dff000720815b400760b23e0008408002d7007de8800618efdc001401c60c00220800a9f00282080120802f510097a480980808425004ffc80160800da3004320800608002c57d751c804e08010b1004578808c81ffa00066080141b0cb1ec83f4,
  0x802047005d0c8084080de830001bc83360802513042948801a0391ac000c01e04c001608015c1002cd0800e08005cb0a4a34802a083180003c080001f43e928803602adcc008a3ceb88003008001370800175051dd900180800ffb048fb880243edf5000220b9784001a080756b00039880124a190400ea48d4c000f008001bb080047f0279a100247dd7b800240800277011bf080300806f9d001790800641146c004808000a73cadfc800c04ed84004617f850003c18cd980038083ea05000518801e08154ab00118480408cb50c005c491bf40058080384b00048c81c863084c005a080b1dd006f60800204b6040028039fe4002a1b9a38002008170e9000818806c01f160010208124090006a486041e48e4013808022ed09a4dc800830e56c0036080008317e3b880100800685055848800e08005e700311c800408018850131048060080055708994c8008,
  0xed4e000dead39c4018e086cd6700002881c0080214f0265c881e210165c0036080010d23fbd880180abaa8005ab965240006020ca800220a2aa4001e08a61800980805ced002698800a0c29ac02b404bee4000c04738400940826887000204807e0800097626a0080546d5a68007a09a55c000a42f4b000320895c2d00004c806a73e588011020d068012c043ae0004e33e4c40034080812f001fd4801e02da2000c00802beb001f2081940804bdf008ff881300800a130032e88182070054000608299650000f880780800377080062b006bd90022080219714f3c4801a08a1ad7000020800a080790100024c8026080122b16888080ca0801d9f00c414801a0800419031b288028080015d132108804a0826779000a84802e183dc800140803577000cd080520807a230001ec809221501800100ccac8004e01a2a400244667c40354,
  0x8008e900d5f0801ac39c14001608006df002a3080622e290400180800e95019c34802411e77400c008001334be164803008004c10385ac8036047c1800baa3bacc01001d5f2c06e6196a18001608029230006e4805a080024b006bb88078637b1800420801c4f00b484806808360e300013c800a0805ea500057080020800f471252fc800a0a8378002c08004ff0045e0801e080d577000284801e082188f0000e8802a080064d017aac8034094f86900000c8006080a45900a4a0800e9e1d84007001d364000630e7d800020813b8f001b14802e94675800b008013270174388040058ed8001e324324001a131d68003a08003d10380ac803c08000ad0265a4802608001bb08002ab05f5f100c0080e851000110808a08002570872e480ac08018a7000954816e0cb02800ba044f9400140206bc0060037d0c001e080202d07e1d08078088f3470000a0801208003fd380bb4808e,
  0x804207003bd081744a5998000808000b3026d08803678fe84001688b66000060800e87001734803275bc50004e08002cf01619c806008029ed0012dc80940638ac054808047e1000914801807e6d4004c02e6d4006043074c0020c0e5dc005201cdd0005404315800500801d9f009578802a080bb4f001f7c8012919310005208008bf005d8480027b858800340838d730001208086082dbe1000a3480228574300020080b33f0016708012080191b19136c800c080426100563c80300af18c007608024cd002058809e0852687000344813008021b500348c8246080002b080028d0f4e6103560c710c007021267c02280b2dac00243c9b7c00180800955009a2c802a08000ef0850c8801a4b3e6c001e08001a5412a08800c0bf830005a08022630841dc804e0802d07018a60809a0255b400861bd5e0009c0875f3700003880040800c0b1661a08018,
  0x20e8f40010d190ac003008002dd00c1a480680395d400a803436400e40800b9900397c8040053b1400060952e9700001880ea1e92940042315210000c080021d217b1880080809017005a9880360f3efc00280818c4011412bf64046e080050b005928803c08134c300015080141f9fd8000608c292700004c801037d964001a4bfb18006602b6b4006a08006f196dc38800e084abf70003bc802a03b04800dc3349e0036c080769f001068808c92a3b0003c12f45800401b5c5800741a1350000c0ffc98002808296b90005888014056380002a082ffe70003ec801e468e9000061d30bc00900804831000374801c0af3440020075334015a0837553000078803c080003b048c60800c081f9f90006a8802a0831f8700057c801a08001cf08003e5026981001858b410003609aa44001e434b7802bc,
  0x26b90002a621dac00120800b6f00191880480809e17001c28803a080013d026eec82900800d870011cc8072080024101cdb081c80812db50000e0813008004fd005d0082d208002690264ac80461c99b000720800565004f2c805c0800355012d54800a08035c3024720803c897768002021bb88001c080cd51008d90801e0806d0d00021c802608002a100df2880048f436000f208030b900546480423baa88000a08193090003848072a278c0038c01b1d8002e17b56c00140805b3d005854800405e05c000ca219a400500213ec001e08021c7010948802e085c7b900021c808608010690b9540802419ed58007c02cd00019802f250049a0962d73000014800419a64c000e5a4ac8000408000c701c23080140a8179b00000880120803b5900206c8198084471300040480d208448b70000b0804608000a36d43dc802a0afd70001e2c5ac400128ee2d0001a,
  0xac6f08037a02523400b2080317f0403e0806c038a18002c08007db015af08036be4e540028081c8c100014480480800a1f7fc8e480300815db10000cc801e08001e708002b3022ab9005c14e01000724fee140270084a2a500007c8046080396b0009c080247887d80030026718001408142330000d0801cb63a780090080745d000378800602e2fc00360fe5200012080091d036144800c536244002c080125f002a8c800a080064708e638802c080219501276080060800d69001ec480460852eb50002b88006a6eda40072320ce800362b7934003e0800455003af0801c08000ad01ff9881ac080006b034120832202172c001e497b2000600800277007b608018080cb5300027080300800a7f230cd0801e0408e4003ec69bf8005839d848006c0809ef50010b08042080179b008d9c804e01f6b000c00801c450edb10803208b4e9300007c80240c93c4002a,
  0x800a971b25d8801603c0cc001e1643a0000c083e057000318805a064cd400908f49e4006e080e2d9000d28800c0800d0f04dbc0800a7c257c006e0806fbf015130800a08000ef191cac8098080044945ce5c80520804e5f0357d8802c08058a90004f082b80800b9909d8e080ee08020c5124fec828a0803edb005890803008010f341e5b080780b9e60005e0800167080026b07e21d00120a1280000603c0fc001e08009a30054a880746cd030001c083111d000048800807c49800b8080043f00cc18801e084129d00023480aac2cff802b008010bb00a5a881140818ccd0001808020027c40002a732ff4004c0802e33020a9c8068080427d009d24802a5043b0000a0829717000e1c80a40cc1f4002e0c40380092051be4014a0238c0006c080109d00495880160800a9f7607dc8098529c4c002e081b593000390803601f3d400b009f5fc002424455c0172,
  0x801115058c8c80543f1c740134a3556c00f6080025f01d488800603286c002e0803aa504ec00815e03b3bc003c09527c0034b07f240002080207d00dea0809a118e6c00ce131e70006408080cb00049880c608019db002b148024080087100b91c81040800841019bec80480812b69002b848004080ded10005348042080008906699080c8080474b03f3408154080011b09c7988242080213500cc14820e04f788001a0339140064bbdd0c00d208007cf005d48803e08014cb2c882c804201ba88001e081e07f0003c4800cd5a00c004811221c000a03ace0003231a80c004658d3d00006032bbc00720cac8002b808003c7004b908068080022d0336408094080446501de98806c081b9dd0000c0802008006ad0e740080540252e8004008001990165488140080059f00a0188342896324026a3d8b000016080028717fb14802408125d70019448002,
  0x80064729af7c802a080904300f7288034364c8000420800fef06336c80440553cc001e08021f105cf98802a5381bc002a60fb900012085f0f90001cc800c0800a1f0088fc80165245380006082e8a9000a8c801408001398aec2480042b41e4005a19ca28006003ee68057008c29f300004880240800397007d708006046ee400141b7274001853bcc4001e08118fd002450801805f18000060371fc00240814a470025ac82260800065080018d168721024c149118006c3be6b0001809abc00050030560006c080990d0001d8800c032170003ab6e10400747ac3fc001633f4c8003c03ec10006e21235c00cc516434005808267c700027c81fa081ee1d000608802a623194001c02bfec00540801eef009b1c801a08081df00fdf0802e08005a70055a48038100000d1fc6c480180916ac00ba026d4001ae,
  0x8006bb12a5f0805c0980f8000c080127d39746082040804e6702dec8800a07212c001e0800665009738805c31fc9000ea01c454005408008ad0121fc8034bfd114005a0a7508001425d050000a080026b0276b48036080529d000f30803837c4e0046e69d88c01c60801e8f00edd880420879bd3000024803c0802fab01a82c805403a8b4002082bc34008208088930040b0800c100ea80066080161b02daa480242fcd6c007208015bb0cf78080360807415001b3c800e0801ddb0017d8806410629000320fc344001608004091cbc6080260806901004c3c810e080c349003ed880300828b250003e880d67837d4000e08001b12e6e70803c7723e800107cc878002689ac1401ea1cf57800b61b2464001008060df01aacc8072366af8019e090df9500005482d00acb9c023489ebcc00ce0801e2f0d0bf880060c9c5a30000048060,
  0x80199324379c80062500480004ab3750005a08003df0209ac805c08000b50194ec818402ccdc033608000950883b080183aa5e0006808196e100185080520800d3f0010a4818608000b508003c701cb610110080062f00cc40800c0803d7900105880ea0802309022564802a08030a902300080660208ac000c08005bf044e3c802e080a37b0003c080123a5ce4007a72cec800760800b8d0244bc805698db5001441a92d8009a0800d3d003744804220fc70002c694e88000a0d67c400c80800709a65d6c80eebaaf68027608000e502b5fc804a0800cfb001af8804602661c03000801f850233f4801e0e55900056563194000601c8c8002208117df00162c810402e4540006083d0bb0004a0806c1a6728003008010c90085e880580378a80084885450002a2cbc7400320244d8004808003b3031d688004040aa0006e0800aed007a9c800a,
  0x80010d0800241030c3100d4082a8f90000b8805ab6a3d4003a080166d000fc08060080004703900080680802543008ad080160803af3021d5c80b015142c00700805a010163d481160803a2b008098815c528260000408000ad080011b047d49003211266c00ca8de6a0000e082a3c100091c806a080016f00d0b080e009d4f0003c047fd800240a1830001008001eb014190800e0803c71006c648006080018d405358801884a67800040662d00024021438001208000f1080042d01941d003008002f901ad9c801e6c97380078080006d23089880903407580236080034702123c8142099822f000018814008580a30000388574080044f7756808072082761d00027c802008002f900a9f4801008000bf035a84800808009c70576ec8016080013d08001a50393010018966b100038080289f0006e0801c9dd2c8001a174164001e080085d002cc8804e08009d90050e48094085d4a500012c80961a98980014057260004e,
  0xc4bf400ba0800d0f009de880220802b4b0554348018080431f000684801208008bf06a77080b608010b10099448058371d24005c0803d2d04957c802e3b2e600018080094d00ddd0802003455000b4080ffd900108880120804f2d0100c4800a080380b01f4d080240800977458478805601c34c006408142db0002f4801208008290130508042080019918470480060800355005d6080363d998c001408022b700153480160831a630001e08228080a3d500aef0816e0862d65000084815008ea5b1000024802c08155fb0000c4801e0800c610308c0800a080109d0c5a9c80ae0800de50079b083360811e930000fc80500801241004804805808003b951bb8c80140800b1122a834807657b700000e08019a90008bc804e0200480060080b81300024880180801bc50dcd78800c64a0c000726532ac008e080038b67b9c08032055dfc003a2e924800ba0805149001adc80d209b97001081000053053040812208055b10002fc82b6,
  0x800511118bb4801a08004a9107cf08012080e0b9001db4802408014bd0014d48004b9f40c000602b7d00024080062b08006a10044e90018080293f00118880a8073c38018c71a8d0001a082db8900038c81fc080052901e5ac81926d4dc000562131e400b80816cbb000e6483063cbd48004a1387540006145e08008e0800f4f0012fc8032053ae8001e080153d03de648012080044303be88804608017e1000f8480500801c27003af48048080011502d58c802a50bf78002e2d82d4000e1765f0000c0807a570027e880220800083043f74803208235450002b0802a122adc004e5c76e0002208016a9005c04800808de007000014801c048504003e5ca5a800520858547000114804e264a08003c11b020002c2d68c800600a60b8001e0835cf300079483c0080c757000f64818a08001bb9792d882240824fe300007081920ed20c001008018a706b3648008,
  0x8006a32f498480420f1db800481a7318004403f9b00024080f961000148804e080064711355483cc08020b901f4a480100223bc0062a7f750006a084ae9f000054801808003f101d004802a0800623047478802008160800b4087c40f0000d0805808006851f96e0804455c498001008004e108005fb004429007223cd9c000608008ef05cdd88012080078b09bd6c800c04ad3c0032067e9800a60800c4145d56c806e080e383001900816c0fe7a8010a0267dc00ee080043f080065b005269001e81cccc002a0800107521e08805408000e50800101029d0100602646c0004e1d2aac00020bed20001c080045d00a6c8809201cf6400100800923117f9c800e08012df0045f8801823652801600832f1b00007880cc081daf7000480824c0800649004bd8809208008e1427e0480d808000ad1428ec814a0e008000d804add000ae0bdeabd000004800a08019c704f7a0800808023ad0008308016,
  0x80146f014f50801c0950ae7000018804a080082902306c807e0809bc5003038802aa6679c0082082ca67000870810e0826d61000a8c82c60419d802522fe0c40072080080f073c6080100805d95001380808c0800199009c28800a0801afb01b534802c080cbb9005d4c80ba08006850f4c2880607f3b680034080775f004fe080308cbe00012e08abaf100002c8082117ae00002094e60700002c800a080025749b7c880e408090c5001d40801a0800c95016c34801e068c500010080035b0045308114089aa800de0800ac1108d1480420807ded0038e883b00a0497900000880240800fbb002b6080040807f3d007428808408003d70554d0806e080037301cd8c800a080009732c9a080ae0812f490000e4808c081589f0000d48070080bc2300198c80440802359013f1c80d209f0a000061c8cec00c40800f0705ab04805a418638003260c764001e573c58035a0bde9c0034033b1c002a0809ac7002d18801e,
  0x8001af254b74808a2d36a800020801c8b0010848004c3ddac00423ec988001a08085a300088480540804f9100ff04810038924400b4080011b080023904536d00486f9e9400c0043b6c02e808022090012b48068025a140042168e5000780482c0003408000892401f8800808ec5a50000388028080206300493880200800bb7006ce880660a577c00060800ce500eaa081780802b8d070b30839ca4f2f800b0193b9800240421d00012102004002a2f01e8002a089a54d0000a4800c08001a310a3d480180802a8301ed4c8010835e54000832900c00460216c000080803a6d001810800a08052ab0013ec80320509d8001c080069d036a80801a343ea4005804ed440024080024b605f6480e0080215b0057d4809c08334d30000d480100800e7d01c464807208003c7003cd88270080071f22d86880060801d1b00588c803608000a7080023b15ab010002bc81b40006,
  0x80629f01b9a8803c180001185ce3080080884e0005808017332b7eb0801e91dc640026bf0408000c107890001e080094f3d7854800420a8340038081654700097480460e8cb004a00a58f0017808399cb0005a080180800955163b3080305cc0d00024080062f0fac98800e080285b005944801c0fb5a40008080f4750009f4804609262800ea0809e1700144c805c08546d90001ac819808091850005d480be02dc60009e081846f0009c480180811545000d04801c418bfc001a13e2d8003c7ffbb0007008005993b6af0802c08013eb0222e8824014fc080432080010d03862c8018084e4330003dc802208000a308001d301878100300808df7000960802c12ff5800a616560c005052844c009a67210800120800e1702dedc80120234600030080f787000900803277a1fc003403ca14009eca21180052331c74008c0820eb700010480b8,
  0x8084000096080025902667483a2077fb00414080741500cd188024032e60007c17dc18004a0852ff70000d4803c08fa1330000448016054510005008000b5027830801808011690d7ce080580f2e5000600829bcd0004508032080143b00110c8004cffaa4003008006b903eb5c8036080063d04edf880262943f4001c01d5ec00122e3ad000660bbfbc000e080125f0153088022089d23700006c801e08003fd0abcd88014087fcc30000408052080273701f914800c08105e90000fc8006029bc800b4042b70007e0823f5d0000cc81640823c9500026c807008000f1080044f016fed00b00c909400dc0800805002afc8074080056503d7b486520800aa9019728804480df40000a8167bc0078082a2810001a4800e0800239321aa0805401e09800481ead4800360920c6100001c801e080446500034080400803995002040805ac2f10c00208bbadc00e8080035b08003fb007525002a,
  0x848ebf00031080280801f1b0013e08014573ff8000a0801ee300078c80f80613b40040150eac000608003c716db68804e18618c00500804d0500835c80900f80b4000a08001fd011ad88002205de4004e1b2848004c0800713020a00806e80d8fc00aeb6d90802a03524c800220801fe10e988c86249a8a44000c08000e501a4548056502208001601e474000801f184002489ad6c0028080124700332480140800e170052ac8060081bc1300008c8022387528006e080031d010c248018080006508000a70376b5002a63e09800520801993003c24807e0976c8003c08002a1015b408024080377f001218800e08d4f4d0000348078057efc00960812ea70001c0806408565f7000048800e08002570067e4806a09fd98007208027b90296c4803008007b500fa14802a095190000608007f710b5dc8018080f3fb000dbc8044080bd0d0001f4806c081b8830009bc802a,
  0xf752c00ba104128009c0800b7b0016d0811a0803e3304114481720821e9300046882a008001c1212d78804e080748d0006b48012082bb590002588054080136d206f108038789380006641a7fc000a089f701000060802664ce2c0004081e707000b948006080034712ad40804863a95000020a4494000608005ab21d7208012181e6401180815bab002034816e08019b515759083567ad2d400060811b150046e8801c080010f014b80803808048310264b0804607dae4003208053ab012ee080060800593020c44802e08002e700fca880120820fef0001bc800e085c935000068801c080b8750003c08014416f1800180804c33006c58802208002331e2004804a08044ab00d4b08012278b8401089c18ac042a080041b02c08880da0811cb90001dc807c08620b300002480240808cb10116dc80c20801669003f1081021000011080006560aff5010298d6f80028084facf0000a88084081cf150002d081a408009490027d8805c,
  0x8005ab03babc82f808014210bb2e4805602c4e8002277726400320927a110000208190080127d0078c0803003e220005adb0834003042d524000202bd080024080023b028e80801009cba0007e08011d701a52c802608001850168888004054ed00074080db67004d18800a08279ad000e64824845f4e4003a0800277014eb0803e08401f300022c80240803ae1000674802a055a78007cbfcd00000817ba50037c0807eeb011178832ad69a4c00360a798800720809829003234804427022c00160801d3f0034e0803c19bdc8002008016af002e28802e08000292a8c948026080247f003640801e0c6adbf0000048024cf0cdc004e0197e0011a0805ddd0003948018080913300301c8040041bd4003808020e700692c800637dbc000400808785002c4080320801241001484821c0bb1540052080003508000b32c880100cc08008c33610088036080e40b0015848050,
  0x2e14d00012080089f0033a4800a02dd98008c0ff5000046083ad8d0000b48210080ef9b00015c827001fa1c00320bf7d0001c080048106c13880027000cc004208006fb3e0f9080060480a4005e08017ff01b5b880f2080004f08000df16fd8d0018084b559000364800a08001cf0760e0800878a4f000160810b9b00156c81340803ebf0009d4805808819b500003c80089ada140006d61b300046c1f284008c08003a100d7d4810c0885b4f00002481fa0800d3f0034c0802e0ee80c012c080107900291c803c0af4dc0014080268f00da74804002442c008c0854a2d0001fc807077408401160b05d8025239278c001e081393100074880ac0843b35000090801a08013eb003ee4800a080035f0fd638801808d5913000018807e0802ec100855c803c08e651b00003c80120800049460e00802c0da8a8001c0800e4b0fef10801e080011b00d85480c2080403f02f6f0805e08014990042fc8128,
  0x53485c00340804a2300102c801418e1c40078035d7c001e080064d00c14880661780b4006a0800e95004c38803223065c048c0b6c84003c10367c004c07c4dc005c08592eb00017c8034c65cac003202b37801186005280020d8caa8009a19aa8400721218c000b61092f400187615fc00161dc9280054081c703000ed080324bfcdc000a080035b005358803c08001f30071a08080080fbb70012e0804c08001cf064e48804a080025901092480fc0f511c010c0800833513ad4819808000f10800443051ded0008080915100a5ec804c02b8e40044084602100003481240801dc50090cc804a815f9801000f45a80284080085d1985e0804208004c77e7744801808a523b0000d4801608000e3024900805001a0e0002207c65c007e08003df0299a081b0080003d1cc740807e099cb9700000c80ae040fc800202ab5d8006c,
  0x8001070c03a0800a93b304005a100005302aaf88026095f5400f408000ef08001cd081d8d00bc0800047a682cc801c08000a7080062302d78d0006080fc9b001968803c08002415c03d0802408000113b7c4880f20801f01000f1c802441d4cc0082a99758017408029e301c2f08080034a50011a623c0c041263cbe8000c08000c10151e080300800b93648d8080b01731e0000c01d858005e0800eb1004e9c80120adcb8005c73cd3000180442c0001808100c3003490801603a1f4001e0804bdf0004688056080ae9b0024a480900808981000a0c80b4063314013c2ee1a401a61d2c100012080025f903ae480180afeac00040801115001f14801e0383e8006038278800360811f0b0000fc82583d326c00ae0801e8f100b60814c6d0378002808000a308002c50189a9001e352e3c00e469a49400145dc74c0150081a2eb000d7c802e334650000e,
  0x8193a50019088044080bcff008cf080ae97a05c0010090d4b500003c806e080035907cad880040f5070002c0801a2f0e95a8807c08003a90d6980806c0828e7100016882fc08002d7009cb0813c0800a630017e8813a08002410d5cc481080801d530469b480d6021cd8036801cd08004606177c0038706d2c00160213f000440800dab014ed8800403f780001a33eb04001e080783d00203080340820d47000108801e08044f900bf94800c080116900690c801e08023f302cb68805008006b91b2818800624511c00280800a61c2fb1480180814f470016a4801a0844180022060c9c00b408141290006b485060800859025300801e02b124001202e660004c08000b5017478802c08004ff03de108028042120004a0808717000d54816e0810033000610811408093730002d8811e08000b5139a348066031d400014234d880120082bfc10000c880160813b95000804801a147fc8000c,
  0x6291c00a85570c400920800cf107bce0809c08003370800871004719003a0803d0300051c818c0801bd700b3ac8524694b64002a0801b7f002000802408003b91ff348800408088f3007590801a0dea4c001608005c9130650802a080aa9500114c804e080006d08001a5122821019e08000d30140f480360a66c800aa3b7cdc00520802195016bc0800e0807c6700976c80120800c5b00968080342c1768009e08018c7240eec8058080fd850010a48002251308001208001c102dd84803a089fc0d000090800208000490585ac8028084fba700003c80120801127002bc88036080470f002cf48044080078d09f7cc802a0803a51028e50812a080247906f234804409563d300001c80f008000b5080040f014dbd05500e6b74041a080160f004140800208031910088048034062574000c2f96f4000617fbb000080800fa316b82080060801d89010d8c801c0805003009cfc807e03a620000e6e462c000c08033a100f0ac800a16f9f80030,
  0x80464300034880b608091ed00c0d4852608013af046140802c0803c8900c2488022761b5c00140806d6100045480340800e5d06b454804a080026501a500806a083010f0000b480180803e1d0007a48092080e8750001b8807c080668b0004e0800608181d50003fc80aa0802221002a8080366bfb64003c080f595000db4807c080074b011e1480060265380056102bec005208005cf016ba880020820533000874800454c0b40036080b5d5000930803008000c701e0f0808410df5800d20374640048080034720b80c801a080155f056900803608006d30a339c801e0804553000c88801e080dd8900032c804c08013f901890c80860857b630002688258c3b3480078080fe41000c288132080a529000334835208000e30220b08018286ce0002c804e4800a6080179f036f8480122a3918007e35100c000e0800b8905df40800c0810223000778801c08061870005d0800c080078d0113b880060845df700003c80027c37c8003a,
  0x805563000c6c801e0801c270654f080200800a39002db08064254fe8006008001f7234c48812e6d32c4000ca3c0ac002a0802acd000b20816808154d50002f0817a0b572c00ac08020a108f7cc801e0807d8f000318808c080146b1e607080f005a43000d20800a610cb524810808039e501324480640800503004fbc800232087000ac130c38006c0800f530457e08018081e26500183080081da620005a2ae23c001c117e340002080009d080011503169101de1b842400e408049e1000aec833e03f650002208002390a086c800c05cb74032aa554c00132080020900d9448008157c0c003434dd84001e081d20f001ab88018080c739000be8801a0800cb55ec9b4801e0808dcb000f2880729d61b4001c08ff1c00e602bf600006150cf400060811d0d000b08800a2eebac00140802d7100089c80040802c2f0007a480141f67bc000c08008cb0800935001acd0046,
  0x195a44002a080035f00a230800c08001d300fa08804808004193effb8801a0801933005c6c80300800f290015ec803c042a6400421e2978004002e788000681f924022208000c5080026b032209028205c73c036e0800cb3010bf88036080322900c2fc80120800443010d18804608004450871bc80020808e730005a8801c0800371004c50802a08007270dac7c806ec48620001257fa4c000c0801115000cf48022080c41f001da0800e33ae44003008000ef08003ad05b61d005208011694f58408012054bdc008406180c000208004cd082630804006aad001dc08222e900033880360a484c0054080041b00536c8052083cf8900012080ce082c32f0001f4802a06f050001c0825165000618803e3221b400420c30080082080010101c7f481aa1fede004be08017e903034480163e41080080041248001008001e7014b98801a08007f708a3f4803409f1db500000c803c080384106e9dc806c,
  0x8002dd133794807408185d1000a6c800ab154c0005608001f715971c808e080013306e7d880a80802af101024880842bafa0003808109570002b0803408005810055c8800c0806511000db080240803f79001a5880ba0801b2300126c815e084a0db0001d883f0086c6b9000058801008475570002288032a079bc00280800071080034704b175010a0800259b75a508130a11b10000608002b3080051b0138fd003c08028d500395480240808cf300738c803c080a0db0004ec8002080193100b3a8800c275f900060081ca7b001a9080480827d250000e0801c080004908001370bdb2900b6080c2b300262c804290f75800823df7dc013808036e3012da48014080122b1c5f3480220818ae10000d8801e99f45c006c045bf4005011732c00941e3ffc01d40800db701fb24842e196ad8002a019e4c001e08006a3007e68809a082956900009c803008079570119ac8032080026573baf0800c08297a10001588024a0f690006c20f8b8000a,
  0xa3e9dc00a2084957d00023080043e251800188ca67800680aaa4a100000880b245bab4002a0800115058230807847826000560b017c00724dbc90004c0802467052a28808c0802353000920801808004b1004310802808143450002a080f8080a5fb001310826a083547900043c842a3123a800140800a3d124960802807d1f0005a080038b58e264800e4f2d0000be083260500008480ea08063d9006cf08026072ca400120804903022ac0806608000a3026ad4800a080003d080010104dee1000c0807e73009a98804e084f19300003c808c0802afb001d748022051d50002408037f70543a8805a0a6734001e0800151afd778801e3e9e140008149e64002404a75c009c080041b00ab7c80cc24ee0c064e791168004c23e080001223e32c000602817000e6213214000c08021fb01f874800a24a068000e19be6c003c08005650b2b948004,
  0x9d7750019c02395800366b41d4000c080020905dcb480c6081600f0000a8801808009f72d86e8801404bb500028225c6000c80800abd702a9080b4024938000a086db490001bc803c65f9c4006008003771d0ba4803e080005308002590f83e1000a02b854001e080009d5c1390802a08016b50802a4800607c530000e4ea1cc00fc080018500b31480940831c5100009c825a10a4800040199e00003801ac90009c08007731c86f880a808013c30ae0e880a021dcc801e60800355006384815c080003b04e3248012080006705dde0801e69a1f400860801cf9004e88802e0880cef00003c808408038990067148038038d34002a2a6070003c5ad40800281800005630168c03e0802c8700055480520ed13801fa4e2b5400dc079b6c030e16de00002419edd80018894ed80024c411400016080082300279c800827499c0078,
  0x37a1900018668160004a0897b2300004480a208005ab01ad3880300855a830000588018069c3800280800df300dc3880420faaac00a408102bf002f54801e0800eed006fa0805a06c39400ee03a6b002e208008411833fc809c4c0d04001a649ba000460ecc34003e9e37580030080018d080026b0157e900125b330400ea7ca540008208003ad00bb2c81f20e1bb802100810133001488800c0802ec3008520800c080285b00f3a8803808001fd01847880100310c800080801c27007d18810e080326307db3c803c13f624000c2dba8c002224be9800380867607000058801808028970042f880040811f870007b080381ad9e0001e1c1b2400660d8ce8007801fe28014495afe00330512c0000a808007bb00629080044925b80030192468009008004eb029898801aa3d464000c0838f0500007480780b14b4010e,
  0x8001194fd1a8800caf059000360800a6f033924800601abc80036080015b03b9dc800e08000fb044470801c0800ae760d5d8807aa3b5a400b29ea48000bc0c2968022262e35400100800de7005a3c8018972b940026085f78011e08080db00c62480560a18c000ea080160f266ef48234080127101b98c803c080563300110c80340f4e2400420806b27012a2080aa0802263002a4481a4c2052400c60293f8000408006d30026d0802408004d5a6d658800208002230aa3fc800408243130005ac80140836bab00013c80d6080043f010098800c06ab30005a080004f0b589c8084080b32700123c808408118bb00117c804e0802ba30025b080f020ca900048080062b054d2082ac0801a3508f92880240ce340000656b31400680806295000b9c801c05a33c008c080f29300034c801e080004708001b711f7f9006008011e700fb08824408002390ac4d0821e1c779400300805539000b8c8052,
  0x800e1d0c6a38803e03371c004c24dd1c0156080316d02df48801408003d17dabc0802a08000c70e5334801e0801223003dd08004516a68000c0800fa10020d080200824781000250809c92a238004008007f7002e98824c08005cf244c8080f808000953079f080dc1c3638041a92d75c001a022730004e098014002a08169ff002780801c1acad80012026034002c113b64005e1cacd001f808001cd30d6e0800201e83c001808b159f00004c80060803e33000b20802808008150148b0800e08005e7363d84800a08000b36ad3a08002085d1c100008c806c0f559c0010080125300f8c4809c237c2400441590d40066093328005e231f3c00aa080163907305885740804f49000960801808000c10800251019711001408013d5005d5880282cfce800500802beb000ad880060800e3b34914480ca080062f00c1388084084d2eb00003080aab591b400245ebba40016,
  0x800fd95067408004080863f0023e88002d79fa4006c0808eeb0001dc8046485b5000020819289000a94807c08059b300251480980801c55000f14840e08023e300153881aa1786b4004e080092301efe88058080cd81003228802a080fbc3000d44800608098c30003a8801e26787c004a1cc5b80010277a58008408000c101ae50801804482000249421680030084868f0000d8801806a8780008024f68023a08034af00c1fc800425dacc00320823f15000128808801a74800360804a5d006714802408006230065f48018acfadc001208000e3d7e2008030c8fbe0004808000350832b0803c089bd3d000018811608044d700051481261efb20005e06cedc0086027838001c0800abd031ce080660ea21c00f808071ad00044c81b613c95800a28d2f5c003a46b8400018b4d8f00066080b7d100017480240456b40018080099b408ec48012,
  0x1dba7c003e081fa470000888072080618b00aa5c85fa080067f004a00801e080074500a10c808408363a100044c80160800dc90258308012080082700f834807808001f3025e54803e8c8f0000461a471400c00ec514002416899c01200808c1d00024c8074080174104dffc8024080427d0041b480de03b080004808001078fc3f080040646980086a2193c00345dfc84005a08031c7002ac0803c04b678000e82c114005408502bd0000a4800a3e943000320232cc004c7fbdbc00aa08126190000e0831c08001c9738528823607f544004808006d3bf1cbc802e08001cd00acb08252058644001acb6078027632115400360800655194620801601e24c001407d06c003a0801f010078188002080cac3000764800a080a5cb002280801e05892c00128617e0001e08000b3082cec8024c006b4000c0806c590006cc80300b06640032,
  0x800a817ee1cc8044037fe40106080011b0797e88084042e70015c17e788004a082fa0500013c80300817cdd000e5c80a808001c90086ec802a080134f016e20801cb9d4f800140a7440005e0801ec705d48c800e0899c8900005880460706a4008408000ad080032901cc1501f212771000f60800d0f0bbd94815c08000b31a064c80bc100001172af9c80160c99a8003805d7b8000a02688c00b6081c85b0001188072080076d0902e4804608000b5035f288056080062f1d527c80481d6dec006a06751801ec4066e0011605b0fc0018080078b1b22c4803c0804dc0028c48fcc00020e543800f40806593024cf083e00270b0002245b40c0042030d68007a033b3c00340923ac0024080006b124c7481580802077001b0480122a9050001c2c1258006c0800a3d09a8c0800e08078250001dc801008cba85000084800e25f168000a,
  0x813b9400541912ec007804e6e40006021210004a0807b17009db4801c080b44300030c803237fbe000300800c0b00248080640d4208005c080017b00b900808e04bd14003c3eedac001a080112d00231882ee039bcc002a0a4998001608016c3001674802a08004c1cffee88018080021d7ea7588006085108300009c8008080004911ddf480969a6150006608051a700ba44822e0802f5706c03881ea06678c03620800b15078c1080044ec0a8000c080388f001290803005cbb0006e0aac7400120806b41002cb080040c8178006c01f650000c0802a2f02dc488018082ec310005e8802a54c144003c081ea970006cc803e0812763001ba080880207900014080c8530048b880701451b8003e04d9fc004808005770158d480120a69d670000088030080d687000208805208d30ab000054826c0801df900162482044cf2ec00de0801afb0a21488136,
  0xa02f800a2262cac013c021f540018080057712cfe4800c0800dc7007854802409f81c003c0815dd9000a14803c08000a3222054805a01b28803320fd6ac0232774de003cc15d3c800080800281007dc8803c19f640000c5e3b5800280800097036eb880120801e07016b0c80080805cc3029c1480160801bbf000f7880269c4354001608000893838808002080c491003334800625cf30007c08105a1004158803208005bf41410c80162afe88010a18e584003a41376000205d5a20000a08000e9019e2480300802923004bfc800607bf60000e0827adf0006bc80240806e7b0006448006393eb00070b418f0046a04330c04ea16b6d8000c06dc5000061dd0fc002c08100610028c4805a1d1db8000a081b5c30007748008b6fbac000a08004eb6e58c0808008003df00cd4080047116180008080157d0022d8803a,
  0x80745d000d8881ae0802ba5004f2c802a22c7b803bc0260c0000a02be6c006803c76401c0057a8c00ce04b94000340800dd50a5528802c080007f023680802e08079af001e3c804e19c608005c032e100198037060000a08196ab00042c80320802eb7000ef8801612b9ac0008c50944002843b63c000208000c7080023b03329900ee06954c005c0cd5dc0154080b8b700099c8200822dac0048c3980c011e073d700066295d6400120805071000960803008003b9009cc0805a08594bf00017480323d70a8007021fe5800c603e1e401c4080684b002f4480b4080062354c194814208008cb04bc48804e166c14006808002b300a87c804e08001cd080089f008441001072e3a00078134190002008030bf03f4308004080008308000df157d5900140801675059a40801c0800cb5010ff8803208f030100001c806c08044ad000bcc804850fabc0012,
  0x80014b0c4244806693947800580804159000c788054080004f08000c166114100261938040030ac9d5400240800a5700766c801c09f133b00000c80200809c5f0061ac801e19bc5800543041900078080da5f006f8080100800805004da0800e082bcb5000ae4804608ee45f00001880489f6f78009e04e2a4002a08026cb00629880780313a801860800641004d6c828e08019a9012f8083d808018e51a8c7080460803701016af48032213260008e04a04c005c061d4400b208005f32124d8802a01f08c003c080263f013b5480420803e1d004188800608198590008c4803c080b0e100633c80363affc8002c16cbb000520848761000114803008020ef00723c80bc081061f000154805808049ab002fc480ba086ac1f000090800e76d864004cdb3cfc00420895cc500007880b65ad04c003008023b10017d4801c9360b4014020755c007c033b34000c042c6c009e,
  0x803217001acc80225a77280006080a3c7000bf4800825154c001608075a7000d20806e080069d00db74801e0800043cb0188806c095b9001c808003730066e0807c73915800540801cb50444c082d8080183703bdd08018080446f0005e0801c080052f033d08800808000710c320880040a5270003c081d5a90007388042d11474005008092ad00321480123c331000662bcfdc001cc67c74004208002590467e880ea115d3400cc08007bb9eb41c80d80f2a3c0318080229d093594800e9155e0000ad5416400500803f6500255480300801f49036794805208005b315454880680824680016080346301fc5c800e083f41b00029080420825e3700035c804e0800b51017530803635207c004e169bf8005401a3c0000613883c002a039ca0017e0809a1b0065948240055f8c00025fbfa0000a1e51e4000c107c040054080151100d1048014,
  0x831e490000f080189a54e00006080122b0aaab4803008000c708001b10251dd000c02a1d40020080028700595c80520ca2180006080004f1756ec801808000590701dc80a412809c004206d2d0009008004810de730809a08002b3005e5c80c014211c005a08059f3000be8801408020ed0082c0802401ac480082021e1c006665f9b8000802ab980058055728002a099f84004408001f3080057700d0c5003c0267d4002805e17c00022993c0001c958d5800180865d89000138801a08037d50453a480a06f399c00420804133003ea0803605ee3c000e773e58002a7d8c9c00600808fad00184c8126080038f03d8f881de08f49c017a08006d30ae1c8857808001250174f880d02635f8002003d79800160807d7700b9ac805a0802d1d08a1f88048023448002414a3c0000208007ed2c2024801e72b20000483220700042,
  0x80269f0029fc8276118d60002e08002ef010af480363735d8000639e694004e0800d79003e108006313e840024213a2c001e080002b08000590b8561003c080183b0013388032080076d1b5e7c80342459f4001e08000b508001912bdee100260c0bfc001608399250001c880260804177001c348016082f78b00027080560815f350005bc810015b85c002c643154032e2256900078036a2000b4117e58002a08001cd080022300f115012808003b917ca8c800a0817aeb0003c08020ae548000a81ef5500004031d88001a1a3e0c00640a7274002a08011ef2fd28880bc0f60e00030082c89f000100801808002691adc50807808007b501916080066d060400049f455400420800377005e688020066c38025008000e9063048807a080dab300048480360800b990030c880063f68a4000a990738004408013810069e0803a088cc6900012c80d4080b33f0032bc85da,
  0x81dae3000e1c801a08013270135a08040416fa0001808057d10140108012b5361400320548f80066081011100027480340831fbd0005948006080119b082758808a0255240042080026502f010800603a2b4000e25dd880058080022d01093880509f0ce8002e080013d518604807a080094d00516880049a9e00009008017630085e0805a080011b0469a480360651c000300800b9b066120804819d9700032da560c0316080083f054e4083f2032ddc00303c286400b208005933ef988812205e0340024dbedec004ca8537c004a08002230069208004080d7450004088024324a500072893a8400020a47b8000ac0a38c0012062df0006019d55000260807415005be480300813199000104800a080092f04209080c655e7bc008c0804e3500423481740ac0940396087a18f0000688022080e1c100726c819a08009250158c0811a,
  0x800c89770d7080cc0801b55005f98804271e21c00d8062114004208023ad0026c0803654841c000a08000fb1d6f40804208001d30800347032425004e419fa000a208004c1099264806e0d070001600801d5d007140801e080037700d17c80503fd7e40042817ca0008231bda400c001980c0252080128f006dc882245174f0002a08030370740b4800a04abf80074081b60b0000a08018081bb2d0000b0801c918348003808e4c800460800151080021d03ccfd00241f161c000605b15800203c9968004e080013708002950305d5007206d4d8004608003cb169524803c01d4b400188cbca400422ae370001201f59c024c08ee3b500003c811a0800f0700ae00801a06a2640028080010d39c444800e0800ae7029f208012080083f003b24803618ed100540080009508003d101f93101c20bcb1c000a0800a850048d8804a1f8044006c084a95900008c801c,
  0x80d25900027c81640aa47c00220804f07005df0800c508188001808013eb0c02e880720803cdf0004bc806e068f18006a0e64b400b03d8b8c003aa42260000c27ee08000c01fcb0001e0e1fcc001208000fb080015d00ed31002a028efc01040806a87008d64803a4f6c8001160f2d9400841016fc035e5269b0002408052db02a078805c080e90b000370821a03f2ac000e072ac000de0800c31064bbc800408025f700e5d4808408000b301e294800e080120d01820880c60c9bfc00520802653000e58804a122bfc001008dfded000024800e08013ed0828b880880e9178000e080808d00021480f41ded940006b308c800480800101011d78839808000b308000bf1dcf6900e8080e93b003a38803008016f90026e8800e28cccc002409e174005e08001a308002090a1f89005008110150014a8800a08001c9018d748006080009712ec8880f00800611028cf880bc,
  0x80010d080040f01ef31022e39c03c00501000e4004e080050b0295b8801e08002230196cc800c080283100200c804c080025910437c8050064f1c00360802735000620802a0800907001b748010081be99000474808a0804393011838810a0801f99000c5c80c6080625300060880ee08005f3009984800c080063d264b6480ba5579700068080119b01894080e40d0b38001c5b86c0016a06a7d40028080b11f000a14803e08012b5065620801e0fa3c4003a0803b11009510804ebf4a5c001a8ed860019602772c00800808231006a6c80c40800053080009d0dd37d004208089db001ab880aa080f805001b448058083ee87000174802403a3bc0086080a2bb0010d080280b5d40002c01b068001c3ceb5000a808001df02aa2080b6080a1ab002a9480b4080178d0dc1cc8106081834d000d8083fe0a93fc00060ceab80030090668004608027ef018dec803c0817983000ad4801a08043ed0007608022,
  0x12d4b400640800e270f549c806c0a93ae900000c80e6080a6cd001d488022128fac010a080141b00ebc0842a08001333718a483d2080ab110006a8801e0801a51003dec80c608001f708d180800e02589400060801835016fa880be084954002c0808acd000784806c035af400160800e75001380801a080b2bd000d348054081aba900043c8006ca86b8000a41508c006e08086f5001e288046080015d00b5a480260813301000770802e080008301f1dc8008080385f000e3c80304b2b340076990d38016208083e7000984801208030e5000c30803008011a700b070803205bbac00061041a0006c08119230022e88006081f16300010c80a208024a10fb798803c08005bf72c04080180806c55002870806a039ef4012c08000df508b248096341ef8006c7439a0001a0801f8503ac9c80189f178c004207bbf8005416fe100034a22538006e080033502024c80aea857d00280,
  0x800dfd0019f480600b2b4c00960e777000a80800e1d01d500810e4aca1c008820d39c00965fbf0800062165c4000c17f10c00f8275aec007829758400a2080044501826080100802ea3011640802c4cbde8004201fbf400a00804d41000ffc80cc0269c4004408004c1023974801e081212b0002a88030068488001e2aa2ac001608005b3ad7f008054080102b2a6c488054080010f3f28b080420800f0b008b5c801e08004bd08835080b401a32800b0080044f1318e880640800bcb003de081e20817861000784843608005db01ce3080480a58a0002a09122400440bbafe5000004800c08177b500077c80a8069f4c009c0804c2d0020fc800c08020470d35a480a055ccec00360800dcd0017a080c80bce9000a6080230300666c8008088b7e900013c801e080166d03fdd880160803b59000dd48030080119b00ba3c800221ae080070029cb80062,
  0x8009a97dcec4804608012af1dc3a08024604cf80026080b22d00736c8040080040f3f7674805008015b5037bdc8070079a4c000608003b3006cc0803c032e3800ae0804255000bdc800808023f900442c80060807ced0034708046080019100f2ac801a0801f910007908196042fcc00a8081cfd3001aac806808002a100ef5480e8020f04017c1cd5fc043c269d54001a08049370094308004b08638000c01f1d0001401b418003ad68d5c005408003a112570c800208009f50099c88012080259d008f3c806a02b4700270080055d03c3f08120080085d15d0b08014080143b002288800a0813847000c6c8044080224f0053e480343206040002080228700ca60801e0c527c00660800949005d8880280805fa10252a881ca0335e40120100006124bc24819c05c304004808000ef3d08fc800603b2e00050082d989000500800a1c53cc0054a9a904009e11a5180066,
  0x80006b046260803c4ae698001a0800dd506d10c805208000a319bf9080440874b15000038813808005ad00d6d882525b928c001008008ad4d6ebc801e0808d9100034881162003440060300544003a08017e90c9a0880249828f0003e09d34f100001480040d43f4004e080045d00801080620800071080008306cb750082080050300e26880149692e0002832cc10008608ef4c00400802da104a064807e09082a7000018804a019b1c00229fe8b00282080161905478c81f808004a93e2e54825808022a3010ca480e60800b1b0026008072a53e9c00160c6c30001e0823b0f0006b48018089142d0000e4800e0801b410b9158800c08001cd08002a101e7910024080219509bcf880180b5858001808076630082b880ca08029bf015504800e0481d8002e01a43c00140801acf032b7c8070080058100c054803e4e755803e408007d30275b0830a0801c4b000c24804805f6f400c808044290050148018,
  0x804bb302658080080257300064080008308000a3bb6f09002a080051b007914801e05d708006e080131900158c81620bcca800224533e400140800cf1002a34802a08e7f8005e08001d3056ea48048080045da25d3c80960800c115472c080140803c710133a8801c0821641000120805c068c180082080390100468c805a080146b10437080540805f570020e8807e080003508001071c7d85003e0831043000610801c471378003008099910042d8812e0800a6300ee0c8228081b97f000d9c8016085920d00006080900830d5d0000c0803209648400164751d0004406dd9800cc5da0d000a82fe7c0001c0800bcf0029288074081db57000ee0816c0425280042080024108004cd00adc50086082de5300014880341c11f000360801777003d748006083c017000078805008002cf02a9688028080187d024d388012080af270003cc801e4ce768002a083f9bb0000b4800e390f28019808072fd00194883f4acf9800030,
  0x8015bb262614805a0877c3f000030800808006859ac5e0808a02a4fc006401d76c005408003f10101c4802a073e7800a81160280002ba166400060806ff700ea38800c0800a8b03ac90801c0801813051888805454297000300802597001ad0803e070c1c01980824ba70009048700276bdc015001b1d4004e087918000c080004308001012babb1001410e0c8002a8e51e4001601e7c8000e0867ac002e045a50000608002cf7933bc8036080067fd3b588801a0a562c000c080b821003314800608032cf0196a080d80807b71006d7080363394e40004019e6c002a0801795003fa88018080004f0800097092c89002c0aaea000107a8e00001e080944b001e6c801e01e3180092049564000a083aadb0001b081582b1c60002a080001f0b296c801e07337003b40866d9f000148827603590c007208092a10012288070089088003c,
  0x11ed9000a0080021d08005b3008131047a08031a900056481bc08005cb09de9c80062611c80036080061f084ec480e601df2000180802a6d004190805204158c002c644b1c00cc08003b3048bcc807c080017f00e58c80fc080a3ff00867c8044377ec400120800fb55ab180803604cb34004ed5bc08001203dedc002a080411500440080a203a1440012080055d00cf988010083f10f000048801e184dc4002a08001af075dc88032289b64005a080df69000550802230ee1400a4080043f02fefc8082abd14000fc0800239d715b88410080085104e688801231bcdc0028080305500a38c80560e0bd8004609b18400181922dc00740814057000c2c806c0ccddc001e04b35000880805b25002c408054080051b05cf28803808004090064b8827a03201c00500e87cc00945d79ec00440235f40010080003d09813c80184094640018,
  0x808db5002c04818e088f10d0000288252084d2b700010c80240ff2e401023b709800100801db70239288012087b2cb0000cc804282fc500086080096b0225bc82aa87ab3000e408004ff004698804e047e1400980803ae506655c802a080a4630003888022080078b00cd74800c08002c500eb14808621e0600010bdf9c00002080058104aa4480340800359dc1d6c807e080266f00205880620805da3001b8c809a08000f10341a08012080016100d3a4800ca7e1dc010408021e9002c0c804e08000e5080013322ee810276080033d080040f00ae750118080052f94f1c4804408011a745ffbc820808000df080011b03c5050138746184002608000a708001fd06ca31007e08000ef08001a501632500640ffccc001a0800a970221c8800408057d3017550802404003800086015b8006a04f1940162080220907b4e08038080050b3895708040170550005408998b9000018800c080067910cbf08008080008b0249e0801e080d44b00121c8006054b080024,
  0x80045d4aaaa4801a16f7c8000a09db54001e08040b703a5a8800c0800a210021c0800e080a2d700025c80427c60a0008255332c011a1adaf8037a02d6ec00522bcd100060080026b01d3d0804e0803dc900d74c8014145aa4001e81e870004c08031c300109880a4080025f27aa50800464e798000209ca0c009c080279b01f57c81020804f7500cde880c0080166f110c388058080686b0035b881d601d74c003408acaf90000b4804a0843c1b000070805808380e10001208008080c4f7001bd080d620b9140312080013d401280802c0802e8506fd7880540800a390d8f80814e080085d003024802408003a943836c800c06dca4000208011a11e4e8080ca094680700000c800e0811f7d003dd0800a080095903c7a4805a080146f002a78800e2fbd1400780982cef00001c80340811a95003c6c80620804d27001e10803c0ab218004805ba08008a08005e703d3e4800a08d54bb000060801e,
  0x1547d4004623469000080800f0b004f6080221ee28c001804f9a40002081c4b3000c0880a0080032bb84a488008080064d00dee88054197e30004208005bf24fb8c80a210000650df4a880163a43f4003e359c80001808825e900007080220bdb0400c0080644f00a05c8012080f0010003d8810e07800c003c08002f900f084802a0809413001f80800e08069c10214c480e24dd42001700800d69005fc081e6080058f65e7fc831205b1f000b42115e8002e22c4dc0050083414003408031d5000fcc82f6080cea5000e38805a081a7370000dc80040800c2f003924802412a05c00180800d8d061e24807223bb00000c0801ad70093a8800c045870002008012df3b9270803c080061f09f2a8804c080009d080051505e381000c08308a70002e88078080df130008588078081265300301881d608002ab00c34c806046690c00ca0800335006e288084080009708001e705418100c019d1000012,
  0x80b2b7000490807e01c1ec0078480c4c01ba9bd2700044080300d001108803a0800d3d7fb6fc800e08610eb00006880a008000b5015d98805c080156701fc0080240800a676fe16885fa08000f102595480183d730c007c086e147000174802408009a900ed0c803008030ef028dc4800208009070030d0802e8257bc000c05f37c008402c16c00124f9e900074080017b070e38802e08114350001148008026e5402460804f49005e90801c4ee3b80014127210001c08002a1018768803c0800b1b0ad520804808229c1000f30801ea6998c00300811c1d000dd4801e080000d61b4f8c01402459000460800449007f4480080b815c00227282500020041890004e081e1490001e480300859e9f0001cc80220800355360f308042191ff4001e080c3a700069080ae08127130004a481e02a018c005008675dd0000748694080017b0f6e34804a6b90080012041834000c,
  0x804c210004248162487fa0001008002390861008008058810001807c040006c08002410099e8803a080245f035664802a29b620001e0808285000474800808002d7135fd48046080048b049c98802a08001c9013fec8002379d50001e123b2c001c08008590059c480c608050c9000330802408060e9001ae8801e03336c00604bb4b4007a08394f70003f881960a388400480e1294015c77418c0552080001708000e9a4a061006c080098f001a888014049ea000540577a8001e080d9910003bc80304b175c0004080149902301c801403854c00ae198ad00004021b2800da0208dc00340a33d4001a0800b47001438804808051070151588016080526101debc8038080183700b5e480280843e850003cc80540802c39000c5480561825a8005a0c5af7b000004804008003370678b48002,
]

theorem S0 : RSFrame.seg 52065141000000 52065141997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010411455414514455514454514454514515555550555554514514555554544515555515555551514555155551555455555554551555551555555555555555555555555555555555554555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065140991808 0x0 D0 7640 = true := by decide +kernel

theorem F : RSFrame.finOK 52065141000000 52065142000000 52065141997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010411455414514455514454514454514515555550555554514514555554544515555515555551514555155551555455555554551555551555555555555555555555555555555555554555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555554555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065141 * 1000000 ≤ n → n < 52065142 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065141000000 52065140991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065141 <= b) (hhi : b < 52065142) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065141 52065142 RSData.cov b hb hlo hhi
