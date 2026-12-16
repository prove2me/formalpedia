-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065033
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:22.579296+00:00
-- url     : https://prove2.me/submissions/b0ebc6df-6cfe-46e5-aca6-41bfc537345a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065033. Every even n in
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
  0xb6370006827d180004c0800f0762e158815e080378d007f648232b5fc98019408007c305ada0804e08001cf366bd4800c5c1ab4004c0806a75000474805006d0c4005202d810005a2dd7ac001e4c7ee0001a14a6bc00042ed874002a0800c8363df5080bc0800f6b2e964880240801d5d0e7c10803408000c510f608801260f90c00420447c0000e3b396c04260802a8b009c68805a058e1c046811e13c0232060f900008025d2000847710c800046103b000120390b4001e031a700032081703500217c800a0b62c8000c08000c17ecf60800612b484000c0477e4007e4a9dc0001a0e9a140028231864000e0511a0000c2c21a800040800a7b06be808008080368b023210802e080010703dca4803808012530b29dc8004080033b00c78c80240917d97000024809209295015dc,
  0x800dc9012f60803c0faba8000210c094008a08004cd019bb080103a2ed0000c080b8bd0044e880180800409007728801839c828000c085e8c50001e0802c08021f10738c8808802d8e8004a063764010e08083cb002608819e0804c8d00a37c8064080062f008c7c803608008cb023b38805a081a94d0002ac807e08000a708001a5073db9014c5c43100040080050b03fbd0803008003350099308030080152b05e2908002080137b0045ac808ea2b310000e08004bd1ef1ac805208008ad558b1080e00800a8b3c26b082b003573000320216440012080363700408880220800a3dd8bd24803c1dc46c007894977c01500445d400e608002a5244ff080900b6e70001c0800053080009d0529090006064b0c002001de34002225d178006c08007cf026fd0803e04ae24000665df38007808ffd330000288048080044502c7e882c46e73a000d608019330046448006080035f0233e8806c,
  0x8000bf08000c50895a9005e21639c0044137cec001208006d9015c20801c08970d300001880ae0849e402720801f1b018328802e0803e1d0032f48018111e34002008003fb00454c805808028bb00ec9480c00808dc500021c801e0848bf30000f08062103d840052080003b0750a880081feb4801b405fd90009208011590d85a482920b1c4801580801c8d085c88805a10d62c002e08024d9000978802c08009f5003f50806a08010bb14a8c480020800a9f85eff880ae29cd74008836ff9c01760acc0000780804633014c5081180854a8b0000608018086a5fd000030800c0801b0500b478803c128d6000ae08040210045fc809c4f491c006806a5ec00be08001011a1fc0801a08061f1000dfc81e403b1cc00860891c8001e050cb4005e0802ce30141c0800229a454026a060f98025e99e20c004008130190006fc811069048400600801a69027b3c8016,
  0x80224b08206c80f40bb2b40098cbab74001608000590800137028459008c2ba000001008072d70002a080202ca6a00036080145900449c801029e44c00080858db700007c81443df7a4042a08004810032588146025acc005e080244d03d6e08132087e3d700005480122a2e68001a65d9c40016027498001e0800d3f0016448032080011b1d2bf880280ac968002a33168c0048081947d00018c80300253bc024e0eac28001209a3c030000148034080008908001330275ad00260800025080002b444df1009408000c506847880724fd4e4001408016ed002fec801e05cce000485db210047a247354017e08039ef0021608044080e04500782880460800cf7003e1c80081b6ecc00221baba8001a08000c50800277052e6500700801d950fdfd480127134c002e409c117700000880101c29a8001e080051547135480380800ec30011bc8012080188f0139588078b52fc80048,
  0x157fc8000623610c00962a1560004408003730378088016111bac0014081657900011c80ee0800425242298801208002ef077a9c806c406704006608019fd084120808405a04800ec03364000f680da2403f60803a510008d88042080008b126c5c802232c2200074a8bfa8001c0805957001c80802408000a708000e511ac1900240803229001470804a08020b902278c802e080794b0057008018080042d00a0b0802a0800e8f023ba4806c8934e4002c08006d916c054803a081d83900007880480af308011008044a100056880540800dbd014a80814425745800160b991c00500e500c008808018071a64cc801e08002f9009060806c155718015e08c075500005c81b402cd54001a080227f00b27080540a5158003c30691000d0080018d16d2b08092080155f0b2ef48034080009d080045503fad500c6ad2038002c0800623745880815c080284905cd288028351a38000e,
  0x8004a95f2398800c08000131d9bb0800e020d1c002e083264d00061880c00800cbb0048d8803c0826ff900066080440800869118bb880160823561000bc4804e08007553c1770804461dc78000a9be854000c080c07d000474803c080006d232a1c81b2a514c00474044648005e08024af00fedc80240800c91038514800608071c9000438800c4d7bd0003008000e3463890801408017b9001d38808e080452b01134c800608009ad71790080b603d7fc016808002f501d36c80e408006c500cc448016080029526e3508030080184d000b70801808006bb11a0c08002422a7c007608013910149d080420801979001bfc804a080332f002168800a078c840008046604000c498afc001008046df005454809007cf5c0048080c853004e3c804e979bf0006e080d69d0003dc80162b6698010a08001f708002ab03fa0d008420a2b4012c08035810229f480be04b558001a0731bc003408000bf302ab48012,
  0x338c00012080a9a300bc148012112538001e08161030029cc800a0820c8003008003f5019368802a08003715f56a480440803a1301179480720ae5fc5000008801e0800a991cf744802a08017e9006788802e0801b310021fc812c2000005cb868c800e24b248007e08068ef01bd64802808036e30004ec801405e04c000a0800ad900c120804e184b6c0090080031d080085d006f3d03c60800c8305599880ced47604019e080e417000100812654bf6c0016ab3828001a0801f390009ec8064080341b0010a4800c33f6540008022b6400460801d7b03b9e880ae080055d16f14c806208092cb0039288066080015108003350684bd007c7dd9b40020080a88f00aa3c803aaaa0c00042080006128b98480301ea9a4003c0804ffd00e5a4803e088f7bf00008880721354640144080028710a8e4867835154400ea080900d010948801221dcac001c0808699000324801e0805aa900fae0800e02f8c4002e,
  0x49b980018080010f1fd0788010080090700964881b20a35bc002a031c40000a08011c3004efc8014067cb400a20834b310004c0805a0716bc00d050e254073408003051032348010205d64000e0800c8904f5588058062aa80024031530003c08000c1046ea88054053eb000840800049080009d8ec699014a08001334a993480180800445168894803e08c067d000028801225220c00700cf42c005008004632ace5c80280487ec002002794c0006080a2d1000e188006039ab400580802f7d0012e48012761da8004e080283d003b3480b0080006505a01c803c1bfc3400580808777000534809208008f9005800806606f9640046a2bb3800026d3e8c000c0480ac001c0800b9303471c810a61a140006007f18002fe08002650da55c819208002ef03366083800803e570169a080240808ab500042880dc083d3cd0001208012ad40fc003e,
  0x800aed08ec088018080003d55de68801a0229dc003c080013d080030500c8e500240800119080094d00c91d00120804b6d00643080661a6aa400b80640bc0384081e60b000144800e082f593000110805a06d7d40012b91dd8007c275760020c102b78014a08019a917cf2c802a0a852000282dda7000260969bc00040800b5d01176c802a08002f908003e5005449001a2ea3ec00b844bd64006c55ba14007e0ecb50001e080096b0023c4800e4074f80048283898007c080629b015930805408001cf0083e8808a67596c008032b91c000608fec8f000058801c08023a70342f08044080b03f0022d8805e0800c4108421c842008028db00cfe480de08001c1080031304ef91003808001c90800515010f61013608001a30c5bec801808000f101dd84824063966c00020968c000b212ba84001a02c108006c87bbf00016084b7af00006c8008196744004e4bbe780018,
  0x4559001360800329008574801e081a4c5000c78800208b2a23000014803a4b36f0005408002ab4ec2b8800808000290593f880120bc864003c16618c00400800b51006b4c8012080136d13e408801408116f50001908016083b59d0003e480bc0fd55c0048028b1400fa02a16800660e465401221761880202080010708001331459bd00905bcfa400c6080c4010042188062250ebc024a0808ec700dd1081b8082a859000440816c098538002c08052450020f08024038f48003c08006d90119f0801e0bb9e9f000004800602e11800246b954000303e4b20000a08005b30187d48078080245f0a8b7c803e0800295008a2080b2081ecbf00008480720841191000048800c080da09000300804e0801d870030cc80020804de1000da0805808003cb0587d0801e251244019208013af0185d082d80800101080028702bb210058085d0310000f080b40a2cd80108081399f0001f8806008337a50000788030,
  0x801e9500ca78804208119390000dc8058081ee57000084812608016690010c881200800e4b001338803210294401f26db4900258080041b4b0da082c20816fc900009c8006080009d08000b303fcf1001e080033b010a04802c3eeeac00120fafd8001046222800b0aab5e8001201a15c008416c18400400800d1f27fedc80c008002e714a21c800e0802bcd001970804c0800bcb0027d8800c080013303d1a0800802bed0009a41357400320b10bfd000008802426f6b0007c0516d8002c080010f046de08084019f78000c08091c90002008010082e5670001208066a623cc00a85e70ac000ca4775c002a0aed98035cc9ade00426449e1c00100617c4002a0801d95000a208006080143b003fcc803c0800a991376dc801803e8d4006208043f1016468800c080355101be30804647777400480221c400600d1754002a721c200038,
  0x8000e502afcc801a3391780004d1e5900068080202d0252a080ac080015124df08816e08073f3001824817c2092ac0030163e1400ca0802e070012c080b472b2f8009e08068c500077c806a08503800120800aa91a889c81b80833fa100070480120807dd50050f080820803f3b03125480446b134c002e0818cc5000e58801a0800fef002e04802a08028d90648a0804c15442800240ba9c000240371b802ac0800cb500156084280be13000881f41c00006080dc85003d2c8068080025f0453ec807c0802acd000b4c8038080494500045480120ae578002e0801e4d001f44800e0805ca7000560801c080006d08000832eee89005a0807b3500846c808c080e57500035c8016037ad000020b7cf63000004803608003c7993bc080160800de502d4ec80860895a710000b8804e080759100bcec8094080000d55a6f4806808a94ef000034807e080a585000758800a044e44003297bf80003abfdc9c001a,
  0x80018d00b25080380416e00054d78028005a0cb80c004609d292b000018816408004b10117b0802a7e47cc0034298b84006e7bcd1800ba03bd44000408003fb18543c8006080015b01bd50803c08014e3000f788012091fb99000024800c024aa400020624b8000a08031db009b7c801208023dd0045608078720c90002a04ec54008a080001708000978e0969006601d094013205b578020c080281f0020c082f87580d00038032da0009608002937ee45c8034080015d0ba6e4801e080008907323081b808444b30000a0815408000b30cad28808008026350012888016088402900003c800e08e93000220800061027cb4801e328b30005c08031ed001388800c080723b0003e0801c4d62c80084080090767086080c60800be9017ebc82e208011c301d730806808030e503148080840803c0d004e288036181d44001eb4bfb0011a08003550ad0d4801c4c63ec003c,
  0x8063430111bc806a08002e709975081b8080028305e0608016a4f67c009209465f10000108004080001308000e514e5190026080098f90e804801866635c00241a15e40072683320001802e6f0009a050b44023c08066890036a4803c0dd1f400280801d2309c6fc809c080002b06f414801e080018d0342d8804a03aed400d62c26380270140da8029a0802e9d00528c8032138d10003605c1ec002408f1abf00004480240b28d4004e0806e7b00b948803002a4b800180803701000b088096232ab4009408006df00fb64801208001df0800281077d3100500813895000cd08022076fa40006d0548000180800a3d001650800608003df0406148012080010708002cf050a61005c0802beb007378800a17109c00bc0800aed115cfc800c01b56c005408056170005fc80880a5ce4018836c7f40282086d61b00005880b40814c45002c9081c208001d30164bc809c080fa0d0052948022,
  0x822da50000cc802a097304b0000188072082188f00018c801e035ec800180803f0d001758801e08020b900d46480060805111000a20800e08004431ceb74802ac96470002208252e9000534807e03e8b00060080002508009eb0647d1002c089fbd50000e880f00801bef001328824066d52801e00905aab00002880e856ad080030080202900cdc8801808001190db5588074080052723d9d0805895220001440802e010009488050035108000c120bc0001001c7a00014080169f0020088040b7f3780090099bbdb000018804a08064090075c48094080016701674c803c080010d080015b04446d005c08071c90132ec803008002331c550c800a0800dd301b468806208006a1613cc4803601afa800a60812cf7000174801e748d40013204f7ac0248080051501e28c8370080271700e0348014080edf10027ac80100a50afb00000c800e24fda8003c08055b1000c108018026d20002808004077135b0809c08039b3006288801a,
  0x803b03016bc08008076e70007e1998dc00467511e8040ac23af40016b9c148004a04ea7c007c0800443052b54800e0800815049640803c0800551002f6880340800a7f002ca0802604331c001e085bde3000088802e05a50400a4080043f021484804c0800a8bc75b34800e058f0000480800c5f01ee908022095f8b700000c8006080521302d7e080ce08003d100701c80820809041007f80804e0f68ac00380806ff700656c8004063bc4002007e9640040080138b0c9f0c8014096e2c004c02a51c004e05643000181ab3e00042cc85d40060080224f00068480140623bc00120322f0005a08019db02b844816e080045d0e690085700803367000be08018082b3c30000b08024080a5110015b880341067400078080064d16c23080061a7c6c00384e448c003c1fa9cc004c03b9ac004a0ab9d0005807cf80005a,
  0x80082303ce6c801039e58c016e08002c50a48c882d0123d9800262e494400420801d69001ef8808e080009502c22c80de0813f690018c080f008003350110a0808c08001fd01299880fc0373f00006ac4b6c0030848144002a0802d7100c530801c1907b800500a6868005a08002f500c8cc80400800a93057b0480240801d4b00084c803261fcb8001e08002334881dc80046f8afc003208002bd00a790800c0820a2500134881b4b222d005400801bd9032f10800e0814c650000c4801e17e65800240800f172a30b0812a403df4001252b048007a08c2f4007e08349eb000508800a0d2954000208017090041508066bc69540016035268004e0a3d4bd00000c804499695c00162bf84800020802531031edc803a080135d35f8b08006080629f00287480ec1ccf54004caaccc401220804819005a5080cc3f9c68010c08004c102dea08210,
  0x814a4f0005388078080038f121b6880820801a05003e34801e45a278000e0803341011adc80b4080005308000c508234d0150080026500a8a480d608001e70800209040849003c01ac4000ae5635bc003e01d0f800580801d1b004d8880200803085007978809a080028102217c8032080218506616080c41909c80024047130007201c7c4006208a58bd0000388064571aa001a0406a200208080402b0003f08042080be7f0004bc805608012df00212080a80800fd15c23708070080044f0040b08008065d2000a0080368b004aa08002082216b0003d48046080021d1c7af080620802113011f548034080061f0dd25c81ee080042d08007cf00504900280995d0f000018805608001df45340480120816eaf000218800c205670001279391c00b4062a7c001e494d88005e4c8e64004281e298010808005cf005fe8805c5aec8000462413d40044c22bdc00120800be9033298805226f0940050,
  0x801b910122c880a0087239d00016880e60803a2b00076c82fa9e1c580016530e8c004a01d618005e153c84002a080019908539880180818b9f00019880380805deb0045e880220907ec0036311ec8001210386c015e08002c5023c08800c0800b9902207083ae0803a5100453480dc5debec00060f2fd00032175bec00300800ed508ab44800a083bd8b0004988042080026b0096e480a408b5427000034800a0803637002e38806608005cf029964806c08001cf00cf84801e0288d802be08011fb08b16480a80811f8d002a848108233a6c001e08009f5002040805c0204e8001e08024df0f43fc800a552138002c06cfe00034080dc3f0057a8805c0800e27028840803a080729b001284806e080bab5002710808e09591c01fe3763c801b8080028d49f02880420801433005224802a08000f12d28f08028080a529006cc080680837a090003508054082f9d50000f880c4a67dc00104,
  0x800301008d9080360b30dc0030080037700bc948008080946900687480120834357000170805a0808baf013c4c8004082735b00024c80920802029002890801608005950036248062334ea0002a08063170002bc807c01ab74003c03e64c029c281ec4001e080003d080021d1f3419000a029d6c00200801319002dd48064d17b040038083ba7f0001548058080010103006c80960803f3d004c80838003968000100802cff003a208030080666100060080865a1ad40016080254f022398801e08000ef29286c804a0800f67003bc880340800251019050805a5e9c1400660803cb5023130808c0702f8009c02ccc0000c0801aad005d98814212f39c003208003ad9c9ec082b008018eb006720800e08006f1017b04801892ff9c000c0800a3d054efc8172cae1f8004408170bd0009508022033b7c00060800c7307f5c0801a080735b0020b4804c07632c007a064e8000160801ec700267c8056,
  0x8019a900277480400800d0104cfd4805ab980f80042080006108005ad02f8154008082fca70000c4824008046b1003a3c819e080097702d5f88048080dee3000668801c08001151497c0800608001990e4e64800e0800b653dae48801033b2c800180859c2300019880485953f80018081f0a30000a88014080092f0a282080240814093000e388018d65338001c080002b080015b1395f1002408d7f80078c1b34800060496d4000602f760003c080085d05e8a8802a050dcc01a6081cd230001488196080163d00c0e481228a4cd801d405a9d00034080017501a0b8801801b678004e9cc66c00560802fe7000fb080828b0c7403c208006490800851002829000462d9c000080800c251431d08006b3c1d400160801ba7001ab8808a03de8400248e1d9c007401bdb4001c0b193c002008044bf01561c804608003f1036e70803208007c9004d4482d008020fb003584815cd11a0c0142,
  0x8079f300039c80360804f2500f13880060803b1101cf74801882b3e4003e0800eef0014f0804e0804e1903d1b4800c1e0d84009a080016f12b0e8801e080157f00270c808a089d7e9000018806008002a516cd28802a080810d006e64803c0800b7b111e1c801208048790015d8800203f28c00d0080007f01fe0c803608006df0042a883f0080005340d5f880440ab7900054c31708003c0890f0000a08001a30adc348084080b1dd00a7f4807e08031c3024c48803e0804fbb0049e48046122fd0000241f48c00282638bc008a03c228017c080889300047080ee7529ac01160bc3c800100f2b68006208137e300022c8030d62a7c001c08040b700db0c800206c2780012287bb4005a04a1d0001e1093640016432ee8022408022db0923c082f408035bd01d068804c080c7ff0021c08032080082902141c80d208002f904c3888034d590f00030080013308002c500ef110032,
  0x80191500c9c0802408093c70001988008080acaf000ce88012080f047005c44816009b822700000c80060803577035ad880982d2cd80070080018d026f58808440266000c208002e701b25485700805fbd0042f48012080028701053880160816a510000b4800e73841000100b3010002a082398700089480140ba49c005807d064000c0751ec010a08078e500b398800405adb0004208c8855000054802c100001d899d14805208000171a0f70804408025e1033c38805208024cd0052ec800611a378003631d48400060805747009ba0804423a8c800b808002c5006c7880740caa00005e081224d00165c801225d0a0004e56e074030803fe5c01fe7561b8024c452f20003a08031670013748030080660701445480420800bcb015138805408001a30c3060803e080010701d18c803a044d30000c0800abd0020588002080006d0370948010366b94004842ba6c0018,
  0x8c237c009c0801fb5000f74803601c2d000781329e000040800a631ace988066080172306a8cc807820a504006e0837f3300004080900270e0001011d900001808001af080026503cc91000c872418005c08062090152008154080051511f808811408002bd021db0808c0dcf1800a6080022d20c304802632228001a212c4ec002c0801c45016ebc801008efbc007a0807741000dd081b008012313efbf0807601a184004263f90000d808059b100c090807e08013ed008124802620cfc800480566a8000a08003710083f4810e0801b550048a88032d3c4e400220804e2b0003608080080064929782080fa0800223013b2483bc2463ac001808046790430c4803ccf833c00061e3f8000100800737cc49e080a40823323000788805a1181b400540973cc003a08000a30d3338800c095fbdb0000308066080363b00075c8104080099b00f0bc81140a6c84003a,
  0x801bbf0015c8802483ef400078056ff00040080004917cf70804e080003d080032b06e58d0008080071f03c14c80880800dc90028a481340804625005c5c803a0802a830642a8801449a390003480c178000c06483000060804ce10058d481260800565003618800e45ae2c005e1507e000145643380346080c1e7008a0c82d029ab94004e080009701ef30805c080201d00ec18809a09442ff00000c801a08004190667108054ba09b8004c163d70004a0801a89013a0c801c637dac0044080f21b0008d48034080010f00df74805a0370e000140800e8f005a98808a0d0f840012080007f6b434080220801e2f01f53c8050034b4401143df5d400ae0270e8013c0807f43000f6080b4019bd80038367c58000608006650105a4802a056af8002808003b3004f6880840801e0701aaf0805a97bfcc0038080061105295480fc085c91500004483dc20f6340044,
  0xdfd70014a081f9bd0000cc80e606bd7000100b6fd00002080101f0010c4803c0800a85008a4c801608007e1647748803801c688000c27e3c0000a0800f4716374c80741f27cc00a204448001923f205c00820806c9b00b058801251b10c00840800a8b0065dc80080800d137ffe04803a0877c510000d8814602cc6c050e0802cad00360080fcdbf0d8000c4a1e70001408004fddaf0f880100c04f800680800cb9138818804e01df74001808034a504e58c80060800b231bb200800c08097f7005ff880240459a000ac08002ab109ed8802608001d39f9b848022d619e80078082b60d000198809e9ba94c0016080031d080038f00f2a100b60807b1d0006dc80dc04b51c005a5d826800360aaad7700000c803808003df06a7748006080099b02f62080460b47bc01340ba585f00000483d0080079f05f9348044088f24009c08138430003f48144045334001e,
  0x803f5f0060848192080038f003f48800c74bdd00020808e1000420800f950600a481200c5d90d0000048018080074b134a2c800a08005570398888062436cdc010c081fccd00008482de0ab850004805e54000121df264002a080016107b66881de328404002a080051758d2088006022164001e0e5a1001bc080b04b000c18804a05da4c00ba9e07d0028e08356030000448016080142f2707688012080075704737c801a0d9130001808796ed000020802a08055c902ae2c805809395190000248036081c4950003f08212080c437001a6c81785629ec00020834f45000488805407a5f0003635914400340802ecd008214804e08018c7182880805691fbc4001208019490091108052080045d008cf48042aa8278008c08000bf080015d3d46910034080030525684880300828ed9000078806e0800067080029304e4e50036093160004e039dac001605cfb8002611de54026e,
  0x80303b004a7084ac4e7bb8000adacab400020a3d80000a08018d10ac764803070bd2c003c08019ed003534803c080020b0330cc80020831589000068800c0802fab013f00805e0802ae30006fc805c1b2efc002a080036d0132e8809c0800115080039702d4010016080774b00146480c6086122b000048805608027e305cb048054173d0400a002849400d80817d2f0001bc806008008291730f480c88a8edc004803fa04001c08067ab021da48020200a34000608001330d9ae08036080f971001c24800a620e200318080c6a90003f08240080008308000d302de110044081d37d000ea88022080a7e3005d248014083b7bf00039480120801e4902f0f8800c08040db001340800a60522c003e08001fd013b10801201b6bc003008539470002448012061f48001807245800060822981000224801e26df70003410b55800da1f512400063162b80082086bc63000024801a06b5d001a2,
  0x811f4b00048c804430f484008229dca8001408016c3002ec08048080033d01c0d0803a08019150d7844801201b28800b40a2990002a648f240048080460303b1e48006083a4590003c0802a08000296d8d448024080ab9d004824800c039d14000c100004786118c80960e410800b07e00e80070685e48001808001dfc6b68880063f8004011006f40c016008003f5003c0c80e408001bbb2c55484ce080136708f3e881a608009430672f4804e037de000120800d8d0565cc80128853b80024080145900341080880800139080016100ff01000208020e70f59a480065314f00036943d3c003c081b407001c7c800a085534f000228802a30b55c00420804c570014a0803e323d5c003a08929a70000f080e008df9f90000108112080078b033bdc803816d3cc00b208002ef047aa8802a169f4400c60804e19025428805c57326000f40800ae700730880860804de10002ec817e,
  0x3c00c00685d27d4006c0208dc003008003cb01706c800608004a9060758802208132970001148060080002b0800313358975003003bbbc0062080005303340080122bf2bc003c080150500104c800407107c0032050fd80006024b9c00220801b250371e881560809df100027c801a0800067080013d0370790012555a34002427aafc004c080abb90003fc800e08691b5000058801c0823d4f000270800c046368000e0804b13008d94804839aef4009a080ab7300760880ec08006df1ac3e080ea08009ad28e6d481f83f725c049201e5a800361575c4008808406e5000054801e08010934ed20080de0f00b4003008019b5007a7c8014080a49300052c802808021e5000aa4804208001bb14ed88800608003fd00936c8068104a7c0046076f800036080006d08001f702ea4d000c08095e3000b7c800e080134f031ee0801c0800059173b9880260e9b24008e063b400024080a4b90002888042,
  0xc76d79000004804812616c00822641680132080085d00a3d4804a08273f50007608004080044903f2e8800e108c8c001e080743f015140804e08140d100256c81660809d97006468818008041f300bf28800624bf7c03204bb08c0036099b31700002080e20800257025ac480060805df1011af08050219fb000420803c290050b48052677778003c0808a41011f70806e060e8400ee20f328003271c30c0192075d100060080175d039b9080484aba00003629c3140022080032b13ebd08018080008b0800137084f61000c0807f33007ab88006116d54005408001a300fc0c80180802f7d00531c800203fca0003483935800420800a4903c804801e02f3e800140ea310006a0600fc003608023350aba508020080003d58c190803a0d469400c0114054005408059bd008424839c080095501a72484b6080e6c5004ad0808009e9cb5000010801201d1140058,
  0x809a9100172c8072022778000c0800853247e80823e080129700e2d48014237f14007cb3c1fc001a08da94d000070801c67d418003e041d7c007e080411503a7008040080008312168080149772b8004c0801d1b0137408002080146f000e8c8034c1011c004e267cd8007a11a31c000a080040f0157b080ea05559c00860ad8d0013e022c5402462b7c4802046c92c000101293600072457cbc00ea2b33680192080280300264c8120080872f00a944800c4dadd4000e13b4900022083fb6900018c805c01ae6c004e08006830b59e8802e080096b015a1480ce080026b008240802e08011d103062480e408101bd000354802414cdcc00260800067080022d025e090066bce1b4009a08011a715a21883d808027af01681880500800d7909858880481bc6f8002e0800e17165c9c801413f66400b81f227c002cc0bdc40018,
  0x22ed00016c080144500751880fec457e4047401e2cc003c09c904009c080062b003cd4807c20fafc00300c30b400f801c4fc002e1a83b0004208000c5c07164806e08007cdba33d0803a026a5400180c183c00200800119080016f0e18a540100801db713284c802608724a50001c0802e09b026900000c800e4c0868001ed26934009a26fda8006c080202d018d80806e024be4001e4cc95800ac080059f0701d082d64b2214031ac04790000c0801cb504cdc88022080035f21561c80320800f31041dd0811e08000835defc4810410000619df85c801e08838cd000070801e107384000a03f5a0009c971aa801440801d3f001620802608000a718bb8480240873a81000034805208080210018d8807a08002e3004d5480100305dc002009b47d50000148028082a52300021c802c08106510005ec804c08979c003007eabc059608013450141388006,
  0xa2fb000100801163317310840e08005fb005a5480a420a784004e080821500c4908004080024b0174d8801e1dab040024080024100d7dc800e08000c502873880420801da7013204800a0805723000e10801408002ab006ab880160839cb30002dc804808045bb00044480d20800e7d2362388132080b1f100021c801408021e907ddac804e051ce0001e08001cd07112c805a0ae05000660216c400160802a89002f88834a0803d1f000704800a8649f000740802327001798805a08008c36718e4822e08004c128b6388078078f98000a12de54002c0804c6101166c801c4187dc008c16795c01ba068ce8003c0fb5800014080015d0478288058080f6ad001158810e11385c00180800bc3012ec4800e085044d00004080b808092b90001b0814a2c85b400080828de100008c805408bec4b00001c811806438c000e0800cf7040d18800a4105d4004a0a7f900006587ee40042,
  0x8001cd05511880720800b2d00c05c816204661001800800139012650c03c080ddcb007588800a0800dff019a948024690b640078091ebeb000024803e080018d084850803a08000fb01734c802a080658f00d9f8801222209c0078021c9c00420812700042358a040012080189b018a08800c11ffd000321329140004080b9d1000abc800822831c0042324c700726612aac002820a99c0002053b10001c12d638000cb043c00014080325d0020f8805402beb0002e067494001408027c501a9b4805e08003470062d08006036f9c0036082fa5b0000d8801e08010bb05325c800e080ece70016a0809a08005090067ec8026080074f8a83608070080047f3bf700800c032ec8000e3efc5c0028a09cec0018080028700cbf480120fb56800e40a7d6000720802753001ac4816a08011d7079d4880540800683077e008310080ca4b0002a08098,
  0x3ba840002080006d87769080100800185051db080540847629000048804208003590556a4800c0474cc002408004b102118c80ec717efc001e080046315a3f0828008003971c63b0809c08003710138a8803608006cd00c69c800e20c710003c019d18004608028c10013a480b008005f3004184802e08000672ae4f0800c08009251faad8809602e74c0062081c631000208803a080024b0800305014a6d000c4cfbe4004809864c001208032d10074b8802c0804dcf0360708418095dc00060c1650000320871c6b0001c4802a080079f006ce8805408387b50003a08022080038b458c048096083a19500009080320811b8100410c80160d12e00026162ba4001806889c00060802507005038802208027a7000f248032b19a7000480ad4e00370031500001208018ad000d8c80084417540022080044300451880188e4358001e08001eb999b7c803c05ced4003808012af1ab5dc807e,
  0xd8f12400104f69a4001e3d17a80026024f740070279654009208178bb0000c8801c0827dab0007208002080737f01327c8078536e34017e08000c11a7c90805c0c3e180010080028d396228801e66f7740032022268001eb1a1d400be080002913344083cc08003cb40885882fa08005cb0030b48006080023396241880ae071814001a0800e1706b648801808025010029d8800a02b044003208037d5000a1080120254fc00780800b11007cb4805a08e0359000058808401aba000d60838f4d00005480660c9888002c0456b00012d8370c003c1f2a24000687bdb8000c113d70006c10c418001802616800640800cbb083dc0800c3ce41800180809a1b000fd8802ad3e83400bc01c84400be080266f000630808608002770c9ed480c00835ecd0000a481265734a8057c08000ad084f20803008032990005008016,
  0x9178c004208012230018b88004080035f0a3500800c0800a3d373758801a4095ac000420e17c00ae08002ef03be5083da093c44046805d34c001e02f9f0002407c6880040080018d0140e88056217ef400c4748bcc009c0801cf908b7f480720803afd00f6d88050029038000a199df40036080277300583880180807d8d003ac880500953d8000c0802669008ff0805e03eed4002a080035b0835e080663900b4001a0f8ba0025208007eb02086c801c0828f03000c6c80300886ec002402aa74001e09afe0000e080a93700428c80281f24d4007208356e10001b0802408006cd06edd8801eb5fdac02820800065052a58839209382f500002c8028ad60940054082f31500069c800e4d71900016080038b13a88c803074b1940026080043f006518800c4e2b6000c0039e200088082407f0000f080120dbc240014,
  0x80018d02feac84020800dd3024200802e08034e101235480f208000ef52a3c0802a5b6874006c0800ad914be4c80f6082e579000058800604fa6c00125b6318001c0800ed5001a40802c0800a97035b18807c0336f000680814e0d0008e0807e0803d1b00097c8004074ebc0006085ca790000308036080008b07a9348066080258d0022088014080587300d2d0800408007bb2837e8804a34cffc001c080109100891c800208342910000888030080008b0c40b8803c3b060000b8071010016808004cf02514084aa0475d400e6096bb75000020807203376c002471458c002a0800d2b7a54e0800a4e753c000e080031d08a7d08060080067f419dd080a895fa20000604520c00220816811000f90800c08016ed08bd58800804683800180fa0b800d00640c800200801543002ca8811808018c7017988814a019a34005c1d060c003a03c378004e0801f0d08c6048020,
  0x39a1c00760474d8028a08005a7027b4480f0080120d0e94d480ac0803d03050ab4819a0800e2f0367b8800c08197cf000670802e080020901c6d4806e0805135019a988028081eb750002b8813a08007c30cc53c80601d6aa40036377ba8001cc656100098080013d117d00801e0800b8917a914808e088c3b900004880120800067080010f02afcd002008003ad11314480040e297400660808369005af080300819f75000b70802a0805e49000ce4805c080d8730031dc83524fe3600012080089f004ca4804e08000ef01c4a0801a083ff550002d4801e0816b950009d083480bada00064082ab5f0000a881680805ba30296888086080110b1a14dc800a5cce380132411b7c001e07e348003808015c51e0a28802201ef0c00920817c170027b0800c5b379800300802a9d0030e880120812125000cac8040026c7c006c08008ef002364801e02f1c0000e080ca010023cc804c08010792e1cc480360801369023160800e,
  0x80001308003a1106f8100441477b800aca38720003608090e900ae54804e08ed557000018800608001cd0170dc802a08003f50056b8802c0b30e0005a1b11cc0268083b711000384819a081b37f0001188036080952d0003dc805833e52c0024c885cc0006081aa4d0003a88080d5273800160800061080011509635500362bd520003c08002ab3f6d9883020818e830007c481d23d2900004e0c6f6c00200c0296700000480120801f0d0ba200805a06c94c0012279fe8005408005298ce48080b202a3fc00480805d5500342c817008005d500a2c480be16f23002220800fb3003e34801434a884000620c2d8002e08028130032dc801404360c00160800565006d98813e080e94b0005dc80660381c0003808008ad010370801808000a30417e080c005c2a0001c08ea1d500001882fa0800397042ce4800808051f701180c8006333c98000c0800acf0026c080820815c8b000b7c8014,
  0x800071132cec808208005818b8c00810a0811737001cb481720492d800546221a0018608003b9040794801425352c008e0808077002f108050580030007e08001a3563ccc809608018d100593880226dec9c001e0800059080015d0865f90008084338b0001d8808a080148d0ba34c80220806d390035a0805008018850013c0802e3211bc006c0805da901ee34809c08001eb08003fb023755006e11f4e80010314868001e08000df01091480200805c2f00101c8078080ba41000524801cb5aacc00027a07d0003c08002e7019058801202e66c010208000950ccc10814a714914008e08003355762a081b8080033d7e9eb0824408042f10008e8821e1e570400120804193024158803a6131c400200801f0f00d00c8046080013308002390505c90002515f6c00302c243c00700805f7b0003e4803e939da800040801b051bde00804278eacc001808015cd001254800c08278b9000654804e0800dd301c848800c,
  0x80321700106880a40802b6d0006508030080401b004eb0803a088998f00003c80180800167080071300cdbd00120809d2d00028880323164a40046709c08000c01db80001e0281ac005608087dd0014c88076019e840024d76904001a0805219008390808e08005adaaf1b4801e05698800960812475000234813808c045500002480da0804ce7000478806a086dcf7000024800208002590094708012059654005a26cae8000a467844001421e77c04440811abf0004c482ac08174bb0004f48004484a340032080f743000310800a0215f4003e081cb4900014080340800133080025f088d59000208001e700b45c8004080e7dd00051c8098080aefd0030d480400800c0b22788c804e1131000026109334007008bd2cf0000548098080c5fb0015ec80540800503897eec8016080005908001911745d100b40889fb300007880780804751029298802c24a160004c03c8e8004a033e6c00760800b570109088302,
  0x801da5001fbc801e0da910007208042d30027b48012085dfad00007880a4080183503410080100802b6f006720802a0a1fac004eac62f00080080a693000290827c08001b700d2f8814808039fb00c6a8805a0db8dc002668f3a8004808000bf0f1058802814f17800840800119452880801a02be4400160806d990042608066024a5c00ba08000f10f1860801e08000df0b0bbc80bc5005e400640313d40216080028700e3e880f2080018d172da4803606c5c8004808011c3002738804e0801f0101f88c8114084f0d900028c81260808e8d00e8e8814a32d49c033412b004001416daa400425835200010080016f0a8480804e0804f07030f54802008158690002bc801e0800d217f7588801c6683d000420801ee306abfc80060ca620001e080178d000fb4803c8099f400020ae4180030043738002808005c90a624880722613fc0302080202d000970822c,
  0x6bfb100006080057703122c800a7c4d90009608004b16a82f480500382fc0028080dbcd00012c8032082fb3d00019080520800fef376efc8030062994001808039ef00c96c800608082090008708080134ff000409485d0018e0802fed0010cc82820b4a3000100800c911202108054502188005c0800e1d1be710800a0801edd03e82c80060359d0001820f280007e08002dd0071ac80c815ab44012619c40803d223476c002835dd1400440ada3400301027e4003408001b117666480440802363000e0c8016080065300a7d0801808002f9135180803c08006850669d8800601979400622df538001608022090006cc802a080044f0060d88096080181300303c8066cadf400018080228507cc508038638020005a0802507027904830008d4cc011410f64c00281c275c002406002400140802b2700247480720800ac112c2e0800a,
  0x74220003208002f900c454808a0800a5761e808800402f0a000020804bbf001364800a08002872686c880060811c0f002db4803c084617b00003c8048100015d4b67a480600a2837f00000c802008001cd08004a3008715007008010a50015fc805601feb801e4b07ea00188081d4f10001f080f403b478000c0800053080025f238e310122080010d07b21480dc080083301136480fc0810ad700213c81aa0800a9750ce9880ba0800dcd023d6c805008036590024648082080010f1484708024084605100007880680800df30026f8804e0819ff70001b4801008479510002c480020801e890f59d88082325cbc0026090e671000038809c47a530003c25bce800060802851067fac80ae08006230055908010080150b003ed080200801fff0588b0804e030f34005a0b9b400012b666b4015408016f710e6b4824e08003770b850884c80800a39332998804c246cf0000635f2a4007405aadc001e08004090037008004d158480014,
  0x2da0ec07286f6b0c001608008bf0075c08032080011501f0ac8030080025f02231c80401028ac002c12b60c000a08839dd000030800e080824f00c974800608003b313ed4880220800be90d49c4804e060c4800023737d400280804c57000e6480060821580048b69ce80032027cf401fe55c058003008008290e2a088040019818001a080112d0011a480220802bf9000ba0807e06498c000e3e9db8002808001f7083b38800608000e50118748018093735f00002482a809710c0438036244001619b5d0004202b674004a02daa80022349c7400060212b800860803e29000f7480060800089080049d02e5d1001c267828006c0800b89001a40800c042768000c3db51000784fb360002408004a916f3c880bc0230600046080269b0302948018080d925000ccc805a08009f70093f0802a080283d004c8c803004494c004e,
  0x258e1000020c4b64005808ac77b00003c80120800e7d00c3188014138c70000c08002930c41f8803c080002b080006d07148100220802077008c94804ac02b580084080179f039da080120bef0400240800959013a8c807e08231470001b880ca082bfc10001ec8104080420503022c800a0ad0b80014542d20010041dae00444086c39b000078824207eb0c0010028a4c00a40cdc0c002e08129d900117080180859f7b000060800c08011050c9b58804a3a3f34000a23a7e0009001ae8000200800175080031d04eac1008a023c0c001e08015250025f0800c0804f250003988004080b573000210802608008cb01b07c803a080223100087080cc1a7b28004a0310f400243b5d9c00068798300018080010f03be6080820802263002cac803c01e2f4000608000e936a998806808009550038f8804208008830e8ef480488d5c8c008208013af06c9f0821e102ae4007c,
  0x80293f01c4a880821800005c734f4803c088d98f00003c80505aabf40076080103905ec208038da8970002e08001f308007db007c75006c08003e501e4bc843e0802d4900840082700816f9d0007e08020155ae0001e0803263055e74800a08000132ef7708020aecb90000c038d2800240800d690086b08090080950900dab0807222cc1c01e6080003b080007130dde100f4045b58000e1cda5c000a08020ab001578800201a81c001e06f5f8002e0592a4003008346e7000084801a08017c9101438805808004ff00b448801a08277070000a480280805d41003eac802a28fd70001e080174100d32c82000f7d0c04ba0803d190007208056077c6c001e08000bf0602f8802a08c1f6900006480e40801f0d00d3b480820801b2f000dc8803e9432d4002844325c005a08003590de378806c726e40015e183d4c005208094c300d3e0800c084cc2700010880ba08020270ebca4807a080dfc7004ba08028,
  0x215b140090021474003c09437dd00000c8090568a0400bc0228bc018008005f377309c808a0801d71000a4084fe43169c028e01f6d80018062918000408003d703cb708024080127d388698800c085d75d0000f0802a082b2010005c4800c371094001808014b7004d34805608000d3036068807264fc34002208002f508005ad007f2100420805045003bf4804808436df000474800e48d7b0000a08259490000fc800e0801a2d002140805402dec8008a0802ba500292c807c082a61f000d14804208005f3007b48805c080241705eb10801001b33002c608072c70028c4817808002bd005cf4811c088911f00001c839a080028d026688804844f5c800140853a190001708060082d30000c02a148000417f490001a01d8940048a1be7400e81ce4ec00960bbb30003028e5700026082ff93000064804e08059f501fc18806608009350159dc801608025310682b08044,
  0x90a844000c1eaf7c002a70808003ca0c39b400900827fe3000084800e0b7410020a081bea7001084800a08022e1067578802c08022a309ec30807c04a418001219b7d400500800b8900184c80dc08171410000b480140a954c0022080cce9000750803637d2bc0036080aa590001f8801a0802225000ebc801608010f119dfe8812e8b3da4002828f2240062080405d01fd3880d20801e0700d444850a02b570005808000b57b5c4080020809bdd002a94801c080013700c47480960812deb0001c880481a317800a8066ca800140f5ab00016192684003608484010000488024080263b002a30809029445000180805293005e20803828b550003008001910b0c90806608063f5001a8c800a0852f73000270809e0479cc007808000c702050480880804541003e64805008021e90570d480220878dbd0000308032080722500191c800a08009550184f8800c080040928a040801e,
  0x8006bb02da8c801808013ff00fe7c800804c9540060080763f00bb64803609e2e800580800067105798805a080664d00173481701d569c000a136650021e02e7d4016c0806c9b00087c806e08009fd00a9c080c408008f9074b0880f00800b1b44da68806e04211c00120800e5d060ea8805e080101f0f7e0c801a0801ca503041880b80839e8006c080179b01536081ac2612f8008407d8c0001601ca4c003e7df788001c5d222000140802f1100de88803a10000f1026124806e0805e07006428814e08045d900207c822e08038d7005bb083000276f0000e080d2350002d4801cdb46d40030d3cdf4004a1ffcd8000601ba940012040508000a0800a63003d4480d808001c905d57c808008023590b1d84802a934760004c1c5318000c085350000808020b1099160806408079f300043880080801f49001688802808282190002b8837408005ab734db08012,
  0x8002e30050b8805402a6900042081cba9000084801231f84800440805fa101aae081a816c3500122038b4c002408022670949e4803602fa68003005a32800c602301400b8080007f080015b4a08d501b2080033b00ad08802a06fcd4003408b1f40006080085f0f9450804a08028d500d2f48016c7dd3000362d73ec002a024bd00002081e8a500055c84a40804b5901ffcc802808009fd30195c80122243700014053dc800fa080062b01014c803258be90019008010af1f33b0816a0719bc000a0810c030009d8803c08000bf065e508014080062f3bef48803a0800ce500ab0c806e059228006408048f70085b0805408029750100c880fc080078d2121f0806819ed60000c081a66b0005c8800a0800599002ae4802c080042d5205ec82bc0800d85009b34816208017c90dabe08048a17cf00078057c6000204083e0002878f930003204e70c001c,
  0x8001b70a9d8480040ce3f40042080e6cb000120801208001cf2735ac80ba41383800f00800f7f55e52880c808bbf801ea0f42b4002054fa240004431c940102080143b0041b880b60801d8900214c801c0801acf00180c8008081f9e500044c8054785c5400643787d4015c02cbec013e08001c1348d20805a080dd89001eb480200805b2b010a8480160444c00032229dfc0006080079f8ff6b0801e0416cc005ac2dee000ae1a10d402680803805004254800808011e70487e480060802fdb000698803a0c9e34005009152bb00002c80c00801b25002a34809ab682f002307c24100220082a0b90006f080320f9b2c004250a41800ca080a43b00065480140802da9019a8c801e251390001e0bbd3c007c236db4003808006fd018a4c80183b2b4c004c175ee4001801ff14000808044bf000c64800a01c350000c,
  0x81876100023c80180803dab0007dc803a083e399000348800c092987b0000308008080013734a620806608024050c2b7c8042080062b03b3f0814e0db44400260800f290f89f8804604392c002c5ca584000a025590001a080074b0a6aa481300800409004e54852808015bb08fd6c826a09a7049000018800208653e9000134800608001f74336b8807c080075100ba308018080010fac5900c0200803bd7007e4080280800d3d004290800c0b5bd8001405bcf0005a085c4e300005c810002424c00d40369d400180804c01000524801c2d258c001e0800fad02e1108038024ac0000c02492800303d8fb8006a070674004408000c508c5e48082377bf80056d46a440018150b0c00120801b650024688018085d9b9000038804609b6dc0054083afb50000fc81ec080014b0322bc8026080032908006a1008e6102402a4de00006495df4002a080025708006f100a581017a1236440090,
  0x4aeb580010080023908d19880e0092128005205439c00180f161400060801ec7001b18802c080092f11252080160800871015414805c0804f8500d8c482fa08008a500a1f8802208004c700a52480962746680090080128f002cb8802464e7b000681c32e000c608013c3001dec80900821c850002248030080014b09a64c800c040b7400220aabc8011008009ef002968807c080006d2e42e08080029b60000608008cb01377480c436d1c4003608006470038a0800e081ba15000374803a08010510f1d10801e05b194000c084a7d90002c4800ca2144c00860a6bd410000088010111168002408008dd0491108012033384022a08248b900009880be0836f5500080480ba08011a506b1d8837a04bc8c001608001af08001cd0811c9009608003f52d542481087fa2a4016408001b1080027705fd350094080f7870005c4801a1e6cf8001c609150003c16f9f8000613b9cc0050,
  0x800373076e2c800408000efa5be2c8038081fa8700036480280884c3100006c803c0440f40036b5dc5800d208001df1773b48038080dc510007fc8084080219501186480ac080065b0c810c8614080033b00525480240496fc001208000ef08003f102f00100c4080031d02ede8804a080095901fffc80483c5a5c007e0802d650158d8803a12458400062347c80024d1529000020836e7100072480165a0f60003808000590292708054036f28003aab489c000c080326300db848006080136d08ceb08078198840004409f698002e0801645000a5c806e080016101ff00803608039290301dc8066042748046808000e308003b901c41902e6d3caac01520807e0500041880160800a611e5064802a080102b00bd18800c10ebd0003633e54400905a006c00060bd8e8006e0801cf9003f1480660801b37000af0803a0a8a8c700000c807e050f400008341db000100800f4f226890802c,
  0x3f588008008015650069c883340346200020048ce000060e80fc00180b5f6400300ae34400180802e0d004cac800a08008710933c0804a080161b018f8c801002b9140090081a2af001614813208002cf005a4883aa080044920809c801608f66250000188036094ec1500000c80500801ea10b254c810608000b318f51080c0081e6e3000990805c08035b7015a888040062b9800146464b000061c02c4001e0812521001df88042080477d0045c48076026a780002064924001e0802605032de8801c278d600006d9014c003008985b10000cc80440881c85000154827a08021c70217f880da0dcc0c00120819200442081afcf0007bc81340e177c001e0801c270042c880600800d2b01b848805e08057a900adc480b4cc62ac0018080e6ef00032480da080b947000230801c0813a2d000498800e6f9efc006001d39c0016a49d90007a76c84c0024,
  0x80443f01bed8802e8b8e4c004808002a500909c804408017f5004a84807e0e61380150080bf87003908819e0809d2700e00c802e075b700080a2647000820d2b6400a40802c2f00064c81421c0560002c0203f8002a080228701066c802a50f66000b2bfff7c000c0b2f1400bc08005a72adba4807208021e5004958800408001e7079d4080483000005516ab0811a0801c2b06260480500800ffd076904847208000e3023e38801e08002cf8f064c80620376780042083be1f0002fc808a0646a0001602c1fc00147b28b4004c08006cd02ef2c800c0801d0907ad248050080010108001df09b9fd00940800a7f01ba4482fa046560003e0a5844003c080023904caec808a35ace800422cd5ec00360800c2f00c7188012153484001e081e45d0002a8803a03c0240042080bae30027f08018080801d004e60803c0ba49800500813f49000e7880e808029230015188138,
  0x210b4007a039350027008015d700e9b0802e02f79c00900801e07001a1c805a7fac40001808002b36eda5080180803145002520806602c2440024080854f00083480200805a0100991c80840e0c9c000408033070080f4804a0801a6b00752880520800c610034148024080006121bed48048081ce61001a3480f60806065000300802a08a1740050b77d0c01840801aad00086483020f170000040801475016ab880260250940022058758007e0811081000e4c800e03de70007e18b7bc00360800d3f01427880c4030a2000980e9290000c237448024a08006ad0a8f848062604cc00046080417b014904801e02dc180098279a4801c613f2fc008602e3f00046087d6710000248056027cf8002e0857e6500003c807a049f580048080045d003c988004080004708000a7083251404219074c00800800cb5186e3c808e1026f001ac,
  0x8010e7247f78801008012fd130a5880a477b9c0003c7566c8004e0800b29008b24800a08007370183a880180800cb3005178808c0903b0000a0800287595d0480c824bd74009c1b4f04001c0801cf3000b4c8122950a9800c008004a93a6588803008073c90051e880240809a1b000790805404f7a8021c083e4ad00025081da0deee4003486d50400361b682800b02b9fe80010249ac8011c5ee590011808000e912e40080302240a0000c5b91e8008a8f1ef400120928b0000c029e0800a8140f2800a808003a9012558800c0800119034f8080083b5c7000420800f59004cfc8096080010d1409c080060800e7d001f7c81440803a6d00748c805e084e35300003080b00800209014030813e080008b0800107028db501560a7fa21000008801e080486d02cf5c80066c7be0007015d8c00006d081ec00060292f80018080220f00ac98805a,
  0x133170004405d0c8000406f3c0003e096a83100002c80b2080a3ff0016e081040800ceb0092d880f6442fc401740cb4bc0036080da7b00054880960f3ac400220803cf100c948804adac4bc03dc0800ddb01494c80308b3dc400363d1bb00006089514002008220df0004c480164b77b80042080043f046914805608058b500276880b29f64d400060294180002031c7c007001b474005a6ef8e00230081429f000e80804c30eda801da0867fc008a14406000bc080b8b70005688022d7d75c002008015c104efdc80180b204c000c87107c000a02aeb80032080091d00652c80186688dc007808450b90000d480b208001f359cb2080260801271007094815475f3b401ec027a2c036608004e10b36e8800c080e24300045080082a3f20001e08016091187ec801601c33800060805ba30187a48002,
  0x80ee0f001fe080b6080084105b3e4803c4b5d8c00e8080004703d76482160806a6700c9c0803c06f5280006080095f003dec8030080035908003a90117b500020852b130002188024029f90002a080089b67a44c81ce0800949c9286081aa2f9cfc00a205abd802d60800d3f0070dc804602007000060800fb300384c801e0800185055698800e10d7bc002e0d5990002c081773500068880160f1374000808b3bb500001c803610f9900012080ebab000334806408007cf1dbcbc808447b19400ba5d74e801a40adbe000840800515004c68803c080a87d0079e082e2080018d191a3c80b401c2cc001a08007610bab00804204897c0082673ba800500800665003728801e080009d38ba448102080026b080060d0107a901ea01a66400ce08021dd1077588012379564000c08c879700002c80181e5584005208001cf08005d50173b90072086acc00ae0806b39017bc8803e30b2540046,
  0x800a8100169c801c08001fd103ac480bcccd034002e08002e708006170063910026241c3400de08032a700dc48801243481c005a29f930001619e74400140d4af400100800dd5008cdc803609b670000e030fc4008e344388002a03327c00120800043080006b04308101200812a0f0000c0802429611801760807e4100326c872c28a95c00040800fa3008eec803c080052701f16480180809809002ab48006565a58003c0803ba70004808002279cdc00767dc0100020080074b07111080040bd19800183d58b80002080110b03850480160800a8b0015d880622f883400180803fcd003f1480a008065fb0002ac81460973e6f000028800c0818707000310801e7846340096446eb800ac0808c810005d080aa3ff074004e0448a001601117e00150080223900d20080120800cb500417c80480736a40008080963b000bec8046080003b0618908048,
  0x114b9405121c4f38001612384c000c0870489000024801e08064c70028088030081c7ef000d98800c080002b377220802a08086a50009e48014468524001e0803983001fa880f008560cb00003880100815a9100061880020b74f400520804be500558080267757b40012084d98300005081301dcd300008080127301f7e0802acabcac00120b95a80094080143300870080501aad60008ea3b62400260801421004a388094080085d001e9080385301e000540851e150001a8802e0d27d4005a080160f001cf8801a080010108001b701976d009a080011915f6c0804a074bf402c808024dd0a65cc82c00405ac023496f004018c27f70c002208006ad0897a880180c98e8001e080146f02232c802404d28c001e0800bc30055f8801e080016745ab6c800e0801a7d001c108012080864d0012d4806608001330536e08016095ea4007e3cecb80036b163e40008,
  0x800a85016444822001fe540068121a2c000a08027b9006750803e4b6f44001e0e1538003a0801393022cec801a08004cd02c990803c05a838001e0800745003b14807826844401ce080107b1058b0805e9a0adc00ea5563200050083bbe700004080dc080486b02ab8882a2040714000a0803afd000810803c08a5fbb0000a8802608018d709d904801608000e308004450180c100060241140018080060d6c0234807a084ca5d0001308046beceb400560800e273fd3d880a0168438022a0e9384007e02d898001608000c7026ed4801e0800043050e20808a153114006e7e991001ae08004931a322c8026138d58004272b1ec00be02b8d8001208001eb08002c5007465003c065154001401e5ec000608018d1000d78807c2a7980007e38fc64001443de04004608068ef00ae3080200801f97006d108096414fc401740803335006e2c81c0,
  0x801813002364802a0801e0702ca188024080193305f580802008005ab041b40801208005db023efc815a7169b8007407dc80001c08000897bdea88126167e44002a08002d79d1658802c0802e5b01ab908016080008302f5bc849215ae0000a27483a4000c037b2400186c6384007e080024b007e7881020800af10a046480081c3874003c08001510800239031575000a0800e751876088008085ddd5000038804c10e6f0000608000470ef48480360801c4b00a2d880080803139012d8880960807d33007d7480660810073000f1082b84a68c00084080004307dc18804e080045d090574801c08005c90ffb64802c0c46f400660864f15000040800a080006508003cb023f05006002ea7c04c4080017502bd548016080f9770001988002d7c4c4005a086353500020080c4080b60900412880a20677f4009e01a6a80046080041b88ba448008106edc0040080035fdb78548048094ca40012080157d0024d8807a,
  0x800c0b5da7408032028f04001e111860001228ad5c000c0c8f84005808000612db25c80365ced5800f8581518001205f62c006408005294cc0d4805408004fd0d071c801e029d48009e0819b67000124800a083af370002b880780802db500cc18808c0812fcd00103080420803a1503d7148174080f87700085c81f24cf3a0000408006070026588044092f9000181a9ba000580800283009c308006080dfb500066c80182a81b4001e080b587003468803010c188003e0800779002794823a0b7f88022803f518005a0311cc002208004bd02a660801808543d7000030803008003b9009ab0801e0809725002cc48032080009d62c0f0810c0805c7d004158800c08001013b100080180caa1000721e2c340092186ad801c807d25802340c77b000960860b0900007c801008007ed2ea61c804808045bb00e4e48012677eb00020048770003a,
  0x802d070079108006cb2e8c00967da9b80036080006103373c804808006fb00418c8112080d597000eb8815e022f6c00900814d5500011c80be0800f5b0e37c08068166b70016008eb0e500003082420dab1c00100800b2d41e32c8086082a011000100800c27b3d8007208788c004c411c3c001e08017a5000f3080540f2dd800500353f8000428c1a000206f5120007e03811c00a20822319000160806a080f227006834808405e4ac029c08012fd03da748066188f8000be02a77400362646180008080017b051b18804608002590b715c8024080eabb006a7481408b66dc000a08f99b300006080a2080218500083480301503e400b402af840002080187f002b7080540801b4f001a3881fc081d50f000750818808009c70e152080900807be9013cc080d20803cc7001f9c824a8d4368001e0805a17001164803c08002ab009ad4801a089668f0000a08070,
  0x8013370094f8805a0801c190468b48020080048b54a45c803a08001fd0234f0801e080011b0eaf54800e0800d0f1a5618806c477d4000ac080051100e50880d41fc54005bc384a98008a2884440008025cfc0106080003b209658802c87b8c000720806ca900025480040cbf4c003008000ef057ef48072256d700092080316d000a3c806c08008f500d18480160804c7f0024188054080051501164080180801ea1031170802c0800abd0047488012da6bdc0040081c06d000324804a08013c3004d008052083e88500003c80fc0800859018d7480200865a0100003483ac06459c00500800c25002c84801c93c9cc00560822a1d0010588154080151f00c060820c08003d1004c8881f631d0dc0056623590000408039b301b04880240800fad032460803e0801fb50036148012080006b02d500803408000959e25d880440812641000f50802808003f500744080d20801f670c10d480d23afea800020931dc0042,
  0x800e21005e8880700c36d8005608000f1080025705818d00160807e4700294080665ed60400380a1344002408068e100ed7c801c10689c002a0209d0000608003a188881c82ca08022b707a01085780812c010001a0814a080006d02decc801008013ed001d4c800807e014000c05c38c000a08000b31a1210803e0e136400161abab80026081f75900091c80340831c910003b4801208041f9037a10800208099310032bc80360800277015bc08004080028d025098804208033d3000cb480f20810345001c70800c2d52d8021c080003b08000590fb481001c0824131000078801208ac31b00009c801e080392300079880320276ac002e0800295011e388056080dabd0010cc807601fc500282080044972f18c80da0802a2505de38827609820c007208077810085b8801c08078770004b0800c01b0d8003036f76800120b7c24002a020b2000f808002c50593f080fc080d6310002f880967486b4003a,
  0x4eae4000c084839d000194802e1949e8010e04ceb4032a0810f03000258800c367aa000ec080021d00c2988004080068507164080427c3884000608509a500003080aa05696c00585bb81c03de08024b5009d5080420586a4002c01e28c007608007cfbf6418808c2f9590001e975c5c001e0802d890005788018080014b1978a8801e0802b55005c148030416264007e0808131000830807c0b161800421231d400240800fbb27318c8008080008b0f181cc01e1b3c4000be080cd5b000a748092080179503062083b8080027701d79081b6202d4c001808023f90b9afc800808018c72548248004ce0e5c00a427a57c00400196ec01ac08010730dda2c8022086e53f000048801403d5b00030081cded0002f08012094522500001480822f8de8007208080f500714c801a080bc5d0007d080701f08300038080510d00058080780800b3f44e450800c,
  0x5a7410015e080085d0179548034a8140400540809557006c9c801857b454004e0865e6300007880ae1248fc0294081dbbb00011480620800fd9008bd080600814521000250807e16b35c00ae0336880112080729b01815c8008023a14002805aec4002608012b904a5788028081e76d0007c880380245f8000408008cb00eee0800c7677a80032189c14001c080055d002d54800e0800335013db080940806449015f18820c3484300450088b70000c0800eb905372880fc404e60000a0800e6b003bac8032084cceb000418800a08161f90013bc802a3873c0003c080099b00d5d880060c8604008c09635c0022080002508002f90852610036159e1c0054240bac00b0150f9400ac080033b01467c800c18de3c00980808ed3002e1c80220803acd04aec8802a02bd7c003c0801aad2126048018398484003c1d08a4001a080024106626080a2,
  0x3630b40030266034000813bd84000a080024108004bd01a74900480bec68000c081181b0002a0800e064e7c007c080065517ad44803c08152a500042c800c1504ec001208013490cdab8803e70cc0c002e077c400018080c3490002108062080275f0094b48058080068319521c806c080004f03471c802c85855c000c0801ecb0101d4803c0820e55000c5c805468f05c00ae0802f6f039ce8801c080122b002ee0806649e084003c063ef4000608125e70008d088d808001f301ab608150b26a000024079ac8003002ab380064083b7fd0002708002063ee4004628680000680802ea5015bb0806608003c701c354800a082d8b70000f080020208f4001008030df0011c4800c2e15bc0018081a7710001148006027678000808005a701350880100825e4300028880bad11b7c00200849e37000044800a081c58b0011a0815008015c1011ac081f4080f59900441880f4,
  0x80062b1522d8802408003ad0388c080289377d000720801e2508d71480aa080337f008648816e080034701012c81500d3d44000603fc5000480283a000100800061080017b045901007a08002930134d4801e081c1ef000b908058080f563004260806608021130006cc80fccbde1c00de0814ad3000c608128031510028808085fd0004408010d74720001eb273dc001809409c300000c80b00807a65000994815a021a200194080015b01a9a88058a20d9800f03f56e800b0085642900012881720802267001d7c80360801d35001a88801e088f18900006c801a08011e71aa788802e082ee5b00018c800608009490401a08014278c38003008006fd039da8808208008270066b4800208003057d9290805e08221c90009e480120805dc101e27080aa080268f007bbc80ee0a7940020008002b3014fc0808405cb8800f6a641f40414083177500013c805408039bf00198480be0af38000ae08007b505e2e4800c,
  0x8b549500003c804e0801d2300510080508f092000340801e4d001ba88002068dec00c6031538000c0800cf7018410801c02b458005a08051d3000a14803e080521b007f7880240801edd14e5e0802458db28010c0516c0002a080899500606c802608002f90800301004ae10046080008908003df031b55001a0800685009520846005f2200018080364d01119080140801f750007e8803c0489b000b2080006108000f103fcb5002c08041f90005cc804c1824b401ac03904c000608003df8ea858822e3c62ec010636e4f00018044d00001808006a30c89d0806c080103d45c2e8806e08001cd00e984802808006df003354803e08006ad0256d0807e04042400400801039037224801e1ed2180030080144d001f6880840e9f10006e033f34006c87475400280b46540494080224f01fabc805808074e700021c8026410948000c111a7000521d6bec005a0d150800c8,
  0xd04bc006c08032f307825480960753f800700e74c800120828d05000084805a08095cf001920801e080086901a304805603ec68006408028310006f0806c0800f0b0022c8803008021f10038b8801208066b50017dc83c608898c90000d88014112a2000e208002c5007b84803208001d319a2a8804e080438d00034c806608008bf0045b0803a9b81dc002008021f500c274801e088a2d50000a080180803a63053350805a10000254262d4808a0800f53006598815612876400ea0800da306fd488090045338000a08067ab000b3480266be3d800540808d7100160080781000053080009504fa310004083a2530000a8805a08074b70081b48066080006b045b2880144a79a000b219263c001e0ca740002a01a25c00020b2e90d000008806408008e9006c608026080521f00060481302f2d6400b008f35402b008029e9008cf481b808700401a8a33404004208047990005d0800c3d38a8001e,
  0x16bd000238081008d000150801e04ed74000c08011c50141e480ba080260b1033f880020d952c002e2b4ce800320860cc00642702ac0122080002551ebd8801608011d71b4d4c80082bb19c00067d8010006a08094450006cc802a0265c8001e068e7400b0080009508000972562a5000c08003f105c8dc805a0800e7507b16080c008060790010a0823202586c01221fc14803dc082ab510000c0800607797c005c0220c4002846e36c00140800bfb00305c80120801345008ce0801e5dd55c0064096aa4000c080a86d00099c8002080409100dc4080428f473c00c00809ac300044c801e08028c100938080163520bc002408060bf01ad8480600802441000e34800608007796e5140802637500400a045f12c00781000013adb32c8056080a937002998824a0803b2d0291e4811008003a908008db00480500060265580054b30c30006a08233270000e48020,
  0x801db3008bbc801a0800db700101880303be7380016d6ba14003c048e7c0048080371b0371948044080529702164c8054032be400b807617c00360f4698005a0a3567f00000c80060802d1d00673880cc891210002a6f5cf4004408a10390000d480063f2fd806c432cd0000368a40ec016e0800f2916d7a88012082cac5000114803e0b7b38000c0800151021b00803c0804459000e988030102a480016057804008a0801bf7005a78805c0b0c30001602849400320800f4300cc20803008122c90004c08046080701900992480020993f13000010801208d6c5d00005c80961547e000160808d9b000444802c080357b04609480888adb2400361900e005a6080325d024f9c8044047584000c9dde3c002408001af00eaec800a080001708002ef0dba3900140800a9f02689080301b4c1000480800029118000803c08007c31861b8804808019ab03737880fc,
  0x8009890180548002088e9e7000070803c28f628001e01b76c005a252728004c080b2d30004b0800e0801613003ac4809a0843e850000c0803608011270db1d4804e08003fb00778880a208001af04080c80380814ad900022c802229a2400078081297f00381081f2080036d0088a48170080f2a7002dec83d608053f501176080a2056394000808008ddb89ebc809408003df0c4d048002080075104b460800a0800617cc1f14800e17d9b001440815daf0027988022080382100d89c80242610fc001e0800b0308f5e0802c080024100af88802408b330b000040801ed16fbc00b4080207d00b54c806406549c000e1330e8001c080006b113a00802a0801d8700e2bc8014052aa4002408001a3c30ed4804c08123dd001e0c80a8080006719cac480b4080226300411c805c71bc3c07d416aa04005403d2940030080051108008290035d5000a08008e100663080180803c43001bc080080803edb004090804635b3140084,
  0x82f8090000fc80060274c8003c0801df5006a20804e0d12740032048d6000060291dc007008079b700137480720800ac103e010804a186a1c007e080092310924081480800c8902583080566a38ac00480804d6500337c80b403c3ac054a080025704d65880060801ca50e3d3c800e2ed17000be4fa8a40042215f70003e4e985c002a08041bd003400814e0b86d4002a0c12f0000e0f973400182943440088056a0c00120835b25000210806203ae94000a247188006808166a30007b8806a024b940030080277700165c8032080a5df002ab0803c08091d900d37880640800209038d30803607cdac0006044148002c10000258d01c08096026f54066a019bc0001408001d3502e8881260800a7558930c80cc5d2bfc005a0805ad300058080760800805374b14803202a1700058080013d387a80801e0800db70bfa6c8018,
  0x333b1c0018ba0dbc016828acf4024008002f5005934803e373b88001e0811ba5004b8c801c080058100663c800e041c48008a080957500c01c800a647850008c08005b300c2d880360b85d4008a080741b013ec8806a080a9eb00294c80021a2ac0003a087b93b000054804a1774a801980358b80130a7f4780072080564d0045b4803e092889f0000288198415f88008e080038f00e0c4802a08043f902ab288074670e4000960a59d403760811e1b0029e880086f22180030080177b16299880163f5c04000608116c30001808018213cf000a8080004f048300801e08006d9003354800e030518001e0800ab50b3f54804c08dc0c00da0932ecb00002080e8080009708000b522dfd1011004f6700028086d3eb00012080420423fc006008f7309000024800e082bebf0000808048055c30033c01a1280084080036d054790810602a6b40060,
  0x8091f900dd9880d6080286700302480c218821804e023c738002a08054df008194800604e518001008008690089e88012080070918849c80080ceeb400460801693009b28805408002dd01bf0080384bff5000220805dd7002b8c800e2aa010000403b7d800660800065055674803c0c5244002c9464b400280800eb70988448018028524000208005173d6c188028081a809000138802602641400760800c9d0e178081340feac801ec0829ac10008c0830c030ef800040278a00014080321d000bf8800410fe300050080004f039470800408083e70012a8802435970000c20802f7d03fecc803408002a5005b44801e08001c9080029503d909003c0b60a0004209917402763e2a10000227476c0046080013d3acc20807e02130c001a0800509005c50803c09ee9dd00000882bc080036d023f4080320255dc001e0805989011020801c1e20e80042,
  0x80d98100131080460854c730000b4803e09e8dd300000880460803ee70004d480020800fb50066c8824c08007eb0081e082aa080ecbf000f5480181f245c0002080eb09001298805e844254003808001cf02849c80160800cb58d9e408008bf7430006408002b3005898800e081799b0012ec803608050470013a0800401a3e800260802f5100f67c8030148474002a0804973013858808a0803dab008b648016080022d34447880c00802f4d002b38823c0819d59000c2083420d31140306038dd000121dd7c400d20801c2702fb48804643bb4c000e44a5e0000a08021b30032f4807e0803d7300da70804e264f9c000208001370b07708046080c6850007bc802003697c0016080238f045d68803003a00800480800449012588802c01d63000221243ec00080a0c05900001480900833ceb00011c80180818d6900025c80ac526fd400720806f530073b0806e08013ff001184805803e67c00b6,
  0x81db070009a88012081cf4b001014800201b250003a27a08c003285c4f80166047b4400200f24d4027c01f744008e23e3f8006c08016330118e080140bfe580028025998002a08002dd007ecc804e08013c300bbc88056a887140028080fb7d00087c801a080023301281880406709c8004e0242f401dcae0b4402a00905eb7000014801c06eebc000208000a7080015b2a60e9005a029b6c00780bffcc003a1a7960001a01feac002e080006508001cd05a4b100302d3e70005c08008ef00cf0881b008d278000a1e2de4002a028e30001e08004b1003d5c809208bf08900005081ae08004450fa35c800c22856400260800a630031108066085fc4d000214817e080337302d1c8805408083b9000360801421131803880ed3a8007a186844007662ecf8000ca7eb900042080001f3e94b4804aab8bd80024,
  0x803d7900fb3c8022080157d003978802008001cd08002dd008b89001202c23c002e080298f00058880140445d000880dd9a00066b9ced40014080003d315134804e08440d7000050803c08008e12c5178802805aca800322fd49c00e4082e62500004c803c02554c0252025400034808005c904a2d08016080018500a31480382b981400220201f0000608e29c001e0316c800720805da9000e3480ea0800089080017f07cd71001a0459a40040086bdbb00018c807e07f0e00062066664017ac72428004e043b1c0010423d2c009047943c004208000259498d8803008098c900028880327d0d14003a08001bb0d485080500cf2b0002820fee0002acdbdd40002086d2f1000098804017e5d8002406d9800030080158311f52080e408d9780104065ef00238080156b027960802a0e7c8401d008000fb01f4d4800a,
  0x80753d0175bc801a08022db010a2083000811a3b000d60801008009350020408002080dff3000604803a08008f54c9368802c0fca90000c03c29800a69133a4002019b94400a6021600000c080016f00e268803606b4e40056080008302ee5080a8080283d01148080b423f8780004493890004808000ef08002e3021d8101daa7235c001e080064d1c7a30802a0800bfb0283d482c6025990005208163330001748204085119f0001bc81620802063002f40801a06fc440006907000000a68343c004208000493de9d8805408003975f5bc080620800d3d0194d480301f3c54001e08000711068a0807831fc9000040801741001db88104096d201000020803c99a7d800120808c7b00065c801c080024b075ef480500375640214058f1402cc03802400185bec7c00240c1a89f000004826e0a9a88002c080006d080017f25b881009a080030101b8ac80200800199009d6c8018,
  0x557a2400120800137090498800c0802203012510800c1d75e80024081952b0000f08002065654001049a274006e08009ef0062908070080020b017bb08090086c1000080e5c6001d20803d3f01356c814406993c0012080157f005370804e18b73c001408418f100022480341882ec002c080483d000e5c807802346401a208002c5008aa881c808052a501fea88360442278002a08b5bc5000054800615fa68003289d3d400180311bc0030081208300029c800c020dc4001e08018130034a08018c2395001380ca6c000461201ec0008589f64004860a7d4007c03e4e400241ab1ac000207c2d00034023598000e0895a530000d4804808002330a1e6481680e01dc0012080c1010006088340082650f000168801803cee800425def94007a0800337004ea0812a154974012e742c90002e,
  0x8000c5101790801a19ef5c00062e66700004028f3800240801615001a40804a1a9284001e08008ad002db08022080029500cffc806eca879000ac19d3b800a40803995004fd0802416b3b8007002038801aa08019a3018da4831208008db00f090833c080018d044f2880c6080de9d001af4805c080ce9300061c80424cb3d0006a52995c001401bca4005408000f104cf94802806e73c00023c9b78003608209750000f4800608002e3010ea0801208009551ac47480422f57c8000a6dcd340026089653f000088808e01d124001e0801b9d03c48080180b8e900038c9d360009a06c7d4009840405c03a282d3180040093888003c0999c000300800ae5036c60814c080cc190003c88468083558d0006588028086ec8004420b2a0004079e2a0000e0a2e9c002a080357d001450801c0272280036,
  0x800c31001e9880d0085ec870000488104080174100e810801e173eac006608036110018c8802e023c9400d20f6b5800a46bd7a0004e126e3c01740bbaeb700000481da029fd8010e0acf84001eb7daf00082025674000c0800c890050dc807213e15000240801d231515a880c03a7aa801680801fbb0051488044080096b024310802208005bf1a0ea4801e0d91100024080428300052880321000017b056e4802a08006cd105370805a0801ae3009e2480127a7bc8000408029a70921908030048db000142ce898001e19afbc00420fc808002e49db8c001211374801ac1d5b50001c094040500001884a0080095901b8a880848693f0001293131c001603876000084a68d0001c0433c8000c0801b3b0ccfc080aa31181c00880800bcf01914c807a080843b00179880840a2aa000343b9b680054,
  0x824e09000184801008002a1031f748020080b62f002d4c82381494fc0050080283f001a548118080b1bf0003fc811c080228702f2fc818c08028d503733480fa080185517518880c6080154112a92c80ec02a6f400640261fc002c08001eb01510c80101355dc003604c4e800c8087f8800280810ab7000228800624d974002403366c0036024d080038caf0a800c00800c8900185880a208007b54f19b480a624dc68001e080457d0113dc8116cb876002803097e001328c0db4006208001916076188076080014b00d85480140aea2400780803103003fd4805a0643c0003008013d908c3e081d2a47e3400a41bf5b4001e082e6a9000098802a020ecc00760671b8001808041350007688062081b5d7000c1c81060800be110336881321588d4002008000e5080022301afa5003008004eb5fe0948016278c88006e0827235000424801c7c7a0c00ce,
  0x80ce51002a68801603b2a4007a08006f700245882aa0800167075b6482c00bdb6c000408000e971826c806e0800ceb02228080844460f8022eab8374003a080006d0b3e9880300800e590123d880188a9c78003c0831a4d000060805c08000c508000ef01c359000a0b472c000e08d7d800221664f4004e87151801800800aed0a3158809202948c00a218629000ac08002a5008478803c0ef5e0001219140c003e0801ab9016a008024080332b000a7880962e2ee4013e08003a9018230800a10be9404ce08000c11d3520809c080ed37000a988006081882900198c8008082c66f00007c804607278000320805107005534808208002b3006348801a05e4cc008a074830004808001390dcc408010080d9f70005a081b0080042704c140804408168bb000e38813608296a70003848020220f1c002a03039800cc0a1b60001e08022a3000f5c80100811d3b002bbc8014,
  0x8002b3080046900972d0090080026500b274800e0802e1904b2c8803614d1f400100804bbf0251f4800e080a7e30001a08066128c24004008006530454bc829008079ab00377c807208000d3080020b010b51015608e552300001482820800593002d208034481cf800380800043240bf880040804729001980805408004630566e8803208004c700e26c8052080017b017d90805408001af032c88800e08006a1bb4c148096080015b017420800408023a704d1788038097df8000a02eecc000c082e849000294805c0807a1b0002748082080164500b880808a080c45700155480982f986c03460801da5033bd0826a080110b02ccc48236080041b02fb9080246dba28007808002770768b8802a088c50300005c802e24766800d40800eef2e86a08004b9c298001a080fd6d002b348022081f9a30008a080600800371036ba08048080675b0006f08006037bb4005a0816ebf000510800201c62400d2080051705d818804e08474f1000134805403664c0006,
  0x241104001e0804fff00feb8802a0800dab00945c804873c1c40024086cc400c808000bf080062f02a9dd058c0f338400b0085a97f00005c803a0802291000a20803e0800ae703b2ac806401f8fc00120800ad900f4f8806e05ca7c0060080010100ec248006080420500a4908006080114700152c802234a10000720801471176304804a2e31a8000a70aed4003008006a1030da4803208100030007d0805238f2bc0026529cc0000a091b84900003c822822f494002608005d53baa108012080352d001334802a080092304d87880700826b6d000798804408000ad048df082ca034cb40244096eaf100000c80f61a9898007a08ea3c000a89322000083395f000a0663a5001702e721000220800d211275cc8038080591b003b44800a074b3800240a25a000440821d150000e880a2080e02d002ce480220800f530d9bf080328daccc002e187ad001e6,
  0x60358002836d6f8001a08003fb18c80c80040800053080059303aeb5003c080201b001c74804ea04628000c08004e111d510801e04578c0080080006d1d5754803a256e0001140804c79003be88074737f30003606bf24000608004690ac5f8801694be9400d408003d10d1dd4801e080922f0002c880540806d5d003bc08016567804000808b21e100003481320354a000100800257093300800e080088327611c802896f3cc00aa084175b000340804c027ee802c00800b29131048836c080a6030032f08022082baf50001d48024572c7c000e5fbe88001e03cfc4009a080109d188d18802a080274d014244801408000ad01c28c80764c4f1000021336ac00220800305022db8807808058d30013c8809c08005fb0041a08134080132d00f53881141fa0b0004c08007090039a8803c0cfe40002609f74c007e08184c9000248801c0800115080014b0474c100442d2a08003a,
  0xb30e1400f232f66801cc028aa0026a086a6c007e0abb7000440d10c8000a08156fb00014480200830ddf0000ec804e019d68001001f728006010ca8800c616ee94024e080e351001030811482d16800060836f4100005c806a1cf0980020080017b029d2880520285e4007802f82c020c043784002a026b88003a08008f900e4b480200283840016110ad800445d2aa000124174940010096d6ad00002480540801b4f025a64812e0800f0b068d58814a080403100795480767d1dc802008c4268001608011a101c224801e347430001211711400540f23f4000e0809ba70001d8801e0c1c1c00160800029080042d0bd7e100305c6b80002a08029050c399c85de033d70002a0b65b4001e152aa00078080080f00545080b203b5a4017410d814008608006a327efc88018,
  0xba890030c97c4d80172a9acc4002a0806e0301ecc080d20802fc304755c801a08005bf1a0888800c08013ff000e308016080378d026ff48096082fb63000108806e089875f00002c80c420351400140800c952eb7c4801e0bb850000c0b5e95b000008803ad2b43c002c08358af0000c4801c08004bd0833ac8048080017f0097bc807e086bc69000168804496598000220801fe7002bec80f64c977002be080b2fd002d3c80fc0c0e34020008034e10553e48190021054006235609800be08016070019bc812e08128110009e0802e088c4a700003c802c037114003003cb8c001e080df09000490807e0800047080008914bb75000408038a7075324803821092c0084489554004e92d74800e8080009713c51881520809e270009dc804226054000240809145011af88004080233500c3908006082714f000bf4805c067ae4015008033a3006a6c801008075eb005a9c806c0c9eac009c,
  0x818ae400540dd0ac00180800fd101e93c802c32f4a4006008035a106397c81b40c4f8c011608440630003b8801c080003d08003c714feb1006c08003970875e8803c0bc2e0003808005930098b0803a6e2b24009c0806d4f0004bc800275a1c000120813a6b000f4c80e202ef3800b023610800340802cb300ee50800808001d3049e8080aca1ed58008059184800540800bb7001d808042024d24028208032b7001f5881d40807b1900799080540e21c80094080f6530001808038c195100004080005913c998801208120a90007bc8036aefe58006e0802b3d000e5481da081b5f900144880284218a800060804f7b00e7e480260802bf3008b4081ec08001c1021f28802e0820ed900021c80180800065080008b02e68d00060839d0d0000f0803e0811359001e3480640804b490333548084251b5c00124d78a0006c08001df026ef8808c048e90003408003731b4788801a0800d790c93048162,
  0x800c911395b080c408000c1019578801802f77802882a196802360aa0240004080050300887480daa488a000c00811e99000520804c080f8b30002b88048080068509ad58808a06faec003e0f60b8017a08070e5002fb48240093a5400040bb7dc0024048234002608004a3077188801e080042d04a74480460800b3f003c90809808001750906e08064ac5bb8001801af880002629044000418c4a4002c0800f6b017aa48034080ba65001eb480f2200798031e0800b1100bfcc802202cb3800cc27a3e000ae03e7fc01dc08fcac700002c818002a5a400100803dc100042c80500800a8b038f8c8004086b79d000084805c01e824003a08297d10009a88060080009d203328801a04e22c016e051f680048c1c838001608002a102f34c80120801ba716dd18801e08002a500c804804e080004706e37080e60802ccb0222a48064080003d080009d45ae0d0348,
  0x20af580294080413504c6d0803a08001c921e99480660764d0002681079c001e523bc80112089d691000024801208000258d64e0801e089ba8500003c8068080107b00482c8010080044900bf048030b17944002c1ebc9c0066081925900011081ea05028c002c0800923004354804c080156b001344800e0860a910000b08016080640300837c8030c899f400aa2cd7f000400884c1d00015080601b6b70039e031d3c01da0804ed700074080a0080007108dd80800208061090005b4805e048fc0004e0800eed0551c48024080612d0004d4803603ccf00002080205101de6c80541b7b5c00248f2e7c010c080044f027ce48012080015130ffc0800808000e901f6908028516ea0000e087d84b0000ec80340800de700284480386a8ca400dc5cb7dc008008002d708008270064ad0022080016708001fd03f271003cbfa73801c4cc59f0004c1a1288007a037ffc002a,
  0x4bcd8006c0801357001a40801e080006b37ae748080068d04003602b2b800de0815ffb00016c802e08000c1080011904bf01002c035d88012605b73c01b0048e54000a08000ef01dbc880360e8e9c005408001150369b48036769f6800c8462568002a08000fb47bd0c801e08001cd0260188010080364d04477880783778c8003e14b9f40196080051700e49080502f8f30022c0676980078080c23f00709881aa0f837c02a0080297500a7f4809c01974c003201b5d8002a085b4f90000dc800a21b1f00020297eb0004e3f39dc00ac02fe14016a1d610800101c5228000e0d39e4002408016131fa374800c91c09c001608049b50471c08044080622700221880120868c51000104804608023e30025f88008080033d007498800c08007790141e0803c09c838003a082694d00009c8060035d9c00aa01a5a00024,
  0x9c904f00000c806c083963d000054802a08004cd035b088050055358009006d1d800060beda97000004806a15295800620800c0700595c8004098e833000024806e061e50004808028bb000ec08088080264b000690803c08001070196688174c39f90008a0300fc001e08005ab016800801213920c001a080099b00b7f8801c0800061036630816a09e95c01a28e291801ec0427800242080107302c554801c080fa1300056480209ebc4c026208003d10285c0800655971c001808876890000cc80020d7980001e2ba59c003c3220b40010084d43500003c801e08001b10d1970805008036cd001db080223c150c00900805dd30004d4800c5c8f14006e33da38003c080e3390055008106080037716d07c80120636f0003e0b970af000004810208041e70142d08220081de51001890826a080099b003dec807a44648800300800745baf27880060865f050000448022,
  0x8005d10453e8838808041150012788066080055109eeec809e080388f02759080300800101012c508016080f521000d7480260666e800460800257022a4c802008079070001dc8006080215900f2e0811857285000200800989060310807808004fd07be80801c06f8b8006e0827b6f000164800c08008f50061e480281d991c001e08000d308001610244c9001e01b0e4005c0c070c00120805c4d000f50801805fa80001c081b9790001988026083e1e500058c805807857c001e090ee09000030803e080006713b8d4801c03b6f400028b8a58000a080064d00b78480b408000591048d4805408e01470000548090086621b000204801e0567a800d2080094dbd18e4800e081faab000bd881e00801343039a888076080015da3d1e4800e0800f07100f70800403ca08005a47e32c00720871635000150807e1a459400721bb2b0019a190b940006080031d3b0950838424e36800a21a4bcc0040,
  0x8002571befdc80de080ed07003468804e08051f70038ac8012364188001e08018d700ef4c8018080032900570c80120800b15642c18805c0a7ef0004e0813b6b0013b48010113bbc003c08040bd0007d480020827881000a288030a6c2680006080d169008aec802e080009568b7d0805408067370005e88068a9e2d800d67decd401b608000c751360080aa08030bf0072ec80462d7da000f008007e114a3c081ce0451a40398198d9c00a6909a38002057e4c8004615bdb4006e08f48000700800b510031e080300801181006cc080320804f910083cc800c081e76f0007f4802808000d307d7fc80060800407027e58802c080055100d9f08016180000b710e748008080386501805c8024080ac6300a0048052812ec8002c081eff7001030801e0800d0f05212c803c0802d890888d4805e0800c9103b9a0801a04b10c001e0800b03008410803c155648000608017a5001d2480460802359002b20847c,
  0x8de95c004e0800337045b0080a806b110007225e50c002e0800095030690801e08006170829bc80020800869032870800408001853040c880140826e73001000802408011592c6d9880760804283002c34802004d74c001c080dde90004a4812e080862f006a1882e650919c02360801b550074c0803c0944780018087209d00005880ba038b3401ea08086cf0010b0807ad889d40012083396100035880063c4a140042080028d03ce3880221c416c00420800035b4b9a08012080003d0b553c80fc083aa0b0000b4801808004c10272648060084d90500003c8012d4bd10005412f9d8002608000b311420c8078080166900797c80a0080034700dc1480d429addc001007f0a4033e05505800600807b770029a8846e3aa5dc00420bc93800360803cdd000904806614ad700016119afc0006c33288001808020c50014b8803e936544000a08009710020288012,
  0x8003fb05990c800c0801b6b103fdc8076669810003008008f9001a70800c08001df01f428805a080006508001c93d24bd003c0800b512221bc8138087b58f000084803e080597b00088080b272b3dc0038084d15f00007c8480080a3e700323c83c022ce6400fc080011b019ed48012080035b47905080220980ff7000024800809bf47900001c801c080531d0053ac801e0801b9101d26880020800af3434c74800a810cf000300800b476526b08030080134302b9508036b573dc002003989c009ab37ab0001a05e33400040803f7d03dcec802c0801e49001184800c04055c006a08024cb0b7390802a1ef024012c53fb8c03e00807a9f00182c811e08000952a1bd8802a080112d0030cc82a602f148001208048130005ac80020399e0003a019914000e080755f015dd0802e08001e701d36480240800175080076d00a0a50044080aac500712480b408004d5057464803a446bc8000e0800da30947cc805e0c3f30004a,
  0x218a14001008031db0114fc80243d5d8c00140800cbb193c84804c08004c700378c801208008c3459b28801808014bd0084d88030d118e8000c024ff00044080144d027f38813608607270001a480c0080181d000dbc8012048cd8004ab475a400104ed11c00080802f6f04aedc801821a784004e04a76801720b32a4001e08002693d88588044053500000402422800380f24e800b80800f29006a08818608147dd00044483da3a1f680052080b3f9000d5c800e1cca1800225f834400240817cb300093c80300378b400080268f40040204384000e0800133080025708d801002a024004005408462c004608015291d9b6882700806a9100568880ba08009a351258c80d218f48000320806c2900059c80300e3d7c001039e40c002c085b60f0001dc8058b18fdc000e0802e79002f4880540816cf30006d08078080b8750002208066,
  0x13c79800040197a0016e0800bcb3342e4817432745c007e08008ad00cea0800c08002090800923008869003e0536bc006608004450274408036080bee700802c8066459598000c023cb0001c0800d810109c8801205e62c01b003375c00020a5896d000010800a14d7a4002a098358005008341470000888006046eec00120801a690c0d188006080c4b700202c8022082f993000288807a08063430002bc817e08095570006788302080040f019ffc81de08002cf12f9a8811608c85a300002c80060800e593851c08054081a701001fe8803c0803bc3000ee0801808070790002908084231178001889f7f800289734580038050e28000a4b9aa40036080148d05bbd880140801693098ff080160800b11002d3c8068149e2400120abe90001c033e2800a808003a1069738800604d934004e022c80000c3c92e8038c0800b8907d2f082a005399002a6,
  0x803e2900573080f271450c006a058a28003c08000a3077a00800e08318f70008bc80a0080119b03ec948006080af750003d8801a08084f70022ac805e08009d936ca9880020803aa506caac8048081f7b70001348010181c140042283f50005601a1440084080d2bf005f5c803006322c004e0800ab50145c0800a1c98e4007208000e31494a880080caa0800be080122944118c806e080028304dc60803a16fdc400200800f53006d4c804e0800a310756d0843e080aa71009cec81fc0b8ee40012064fc8005a0379740036080eacb0051488008080023b04f70880d20868a1700007c80060807885000b0880180df11800ca080155f002ed480e40803c8901607480260817ca1000dc0804619530c0090081023d00108c801e08004fd0aa5388068080132701004880c408001e70079808008ac97b0005a0605bc00240800c91012be48028595674007a078d700292080040700b8a482d2,
  0x9c5fe400c00800a85003b24803a080002f0e3838800e032b3c00820800251011a1880b00329a802bc082b295000300800208099d700071c800a08000df3135a8801803f2e8006c0804eaf00c5a0800808406e5000050802a10655c00160803d79009270802c08006b96bb1188060086b299000158802405695000821cb81c000c08007b50036cc80620266b001d80635a00084714e58033cb849a0002601f69400367ee5d80024080015d0800301035021004008002dd02fbe0806008645970001e0800c0806ebf000d388050080026b00c0888060025b28001e32f41c00c037e68c01f206d28800480a64c8005808001f3022ab880202bcd980070080045d00eb3880140803fbf0059008016402bac0054785ae4003608203330000c08056c4723400340801c19000a148012b54778000c080010101d01080ae07c3ec02c6148438022c,
  0x310bdc01205a038c00640800d8103cfe480903b8b6c00020828c13000ce0809406f498004e08203d10015548014080186701483480348104ec001a0538580072c4eee4006a01ede00038315070003c080098f136cd8806c3ef7200142047d3c009c15d52400720800fa34fd10080260875d970001ac804208000b50476908478080f485003540826c080055d620378806637b634008808003f57ab8cc8020080e7cd0006448006080f04f0004c0801e04142c00a609e2bab000018804243a27400120871b750000908098425c20000a080078d4449cc80780683940026080202700df908018087baf1000020801e11143400a8080c28f00080c803c0c67dc003a0801357001b7880420803109000f6c80120306c0002a080bb690022a4800860f85c00ac18cbdc003603bd7801320803401011eec812008014e7009bc4816a0806e150071e081da,
  0x80e915000720801801aa300056d095a4002a08003a97dd2f080120824de10008e4800603f8000004031ff8002a0827abd0001a480480998b4500000c8120080010f0547a4802658d27800340800151080060d012661000e02fdd4002e080015b363378806c03393001fa427fc400b20800fbb01702880440800527005a50804608df15900003c815208018df001dc08466c5f37c00b00802e57001324806608044bd0042c8803404afa0000659a204001801c074002408000d308001b1024f55003e080023900e320805808179b90000f080181cb780004a080060d2d912480c0080012501b274802a020368003a080139100e8bc8180080094d3579cc80da11d430000a080010194d2448042080068500544880020964c400ee08003cb2d23b8800c0801271188760803c9a0038015644d9cc00440800251070d8c8072064210009608006d905fa3482e0080048100aa64800e100002908000d30fd449007e,
  0x802e07000ef083be080aca900899481ac225a64005e08000bf382140809208019db035fcc8028296f64000c0dadcc004a080a74500242080400832b1b0007e080060800685013b0c80240bbbfc00e6023780004e0800209080064101253d006408005e76884948090090ad2b0000248050080049304c24c8066d1bfd00006081e7f7000c1c801e4442d801a816c7e800680800293080043f0104990084bdbe6000168510940066080052704a86880b408349c90000c0803808000ad027bf08016083f8ad0004a4807e08021d701e918802001ba5800183994a80042080020b007f948004087cceb00002480260800d87405c20800c084fd93000038803a0e4c0c0206062ae8015c08bdc0500007083e80801cf90f6e40831a08c87b500007c8010086b12900008480328e598800100800f6b261888800601bd8c00260800089065cb080540801a210cda68800c0809f89007930800a08005c91f1484800615045000a8,
  0x62654000c08138ef0002448018080023302d454800a20d0d8002602ef1c002e9926100098a8976000d20d136c00040803dcf00321c80080801a69003cac80520819ab7000cc0801808025f70cfe10806e080006b080010d07378d0024080005308006c5031b05001e087d3e90000708072923fb40004121f2c00980666f4005a08039b30009e0800408010f10b53f882640800b930cb610810414561800360800b2d0025ac80821736e8000e08003c7007eac802e0803cdf033f60800e03eb2400060800bfb0112a8806c180e6001f0080094d40f8c08230b1c8e000b80801ec10015f081329aa184002a0800c5b016ff8805c0800a63003b0080120d406c000406060c007808223d900078c800622e7c8013a0800a8b00180480102e50cc002a2551b00014080541900e158809613e2cc00240813c9100077c81740832a49000424802a0800fa331ef288046080103910989c815e,
  0x80299b009c048012763648004c0800329080033d00f5410032080c9890011748018bad69400402d26dc001408024af005af481ba080078b005d3080f8086ad270001a08102081460f001dec801c080023b0085748066277608007a080010d080011501c15500160802c17000858800630deb4001e080100f042630800e0fe35c00222130f002d2081279f0000dc800a12577800bc08298f300016082ac0817693000cc8801608063ef00a824809208003299294888016080165500f7ec808a04738800da7fe1ac00460801421028f3880720805b25003dbc803e080161b0039c8800601cc640052090311d000018802609e7601000014801c32a41400020245e000220804ab1000c8480320820d5900026880188b3168005a0b52f400ac08005ad01046480de0801ecb0555c0844a0814e6100173484e60807dbf00042080062a11c4000208ddc81000010801c0801ca50083b8800807d7280042423ebc0018,
  0x41ac0c003e02ce7001480803b8101c560840808031190017708002082112b0001dc80fa080016703529881fe08ab45b00009c800c080654d000bdc8062065d800048080c2050039b0803076a290000a080a56d0035dc80b6080ac5b0028308060080092f004f10801e080118d1953ac801834d1d4007c0808b13000c2480846df4ac0026082d5d5000158800a13632c0002080007f08000ad0750810018080a9df0006d080062ec3040198080215f07715c808806f804015e045158008a55b49c00ee24c8b801f8083b4650002b880544a7240000641ba4c002408703c006e080008302891080180800aab0020e0801c080023b00b778806e080020b0107a4803408006cd015c24801ad9f2100004080f607001698805429c400001e08014b1008b8c80064e85c8000e0814f15000454805408c2981000034815608005a7008c48834c03855001224b5b1c013608002a50081008002,
  0x28464004a090e74f00001080281731c0007408002830057e8800a080012521ac2c802a024810000c0800dff00e9b880140801e13002110811e03d0ec005c080f4ed004bdc80960802beb021c5081bc7da8d8006401c0b000300800da34a3c70800c0831d8002405b3b0001295c85c00601323fc00600802f4d002724805008018fd000974800a08000bf06925880a8080b8cd003b58803808540a70001d884e00801ead000bd88168125c480010053aa8001a4c20c4003a0800209080032b00a7a1006291c7ec00463920100036080afd50004448036084f5770003d8801e0800dcd0106d4805003ef14009a08a8ebf000048802408004250125a0804205646c001a046e8800300804423001da88022115e84001208000d308000ef1b53a1001808002bd014c70801808026590405c08068080137b0063d0802e3d4db4000219c2b001ae0802dc5012f8480e0080009d08001a51da41d0004,
  0x1ef0980028080061701a2088056030b6c006625b7f000300803acd0016f08036080401b0016cc8012080052900578080961eb48c000a0800989070bc08008aa5450008408000f10309588012081857b0000ec80640800061084f848032080058f042cf880428aec540010829f740026057598002808014710184c8810808254290001088218080028764e86880060800c5f158354807e40ee30000a081a25d0000b480440800959848e94801808004490ec8dc801e849e18000c0581f000060323d40012080094300f200802a0800f590bba44800a01ebb800cc01b000007801c1d000300881b35000030802608307270000dc800a38000037c3670828e851e44015ec43898002e080f27700012c8036034950004a03aa4400d808024670023a48288080060d01f5ec8228081003f00196c800a080131901594880740216b0001c08013f9002118801408030fb042df08046,
  0x801b6b00ac3480be0800dbd00850880aa0803299004e0480304fcd5400de100003b6ad258804c080030117ef808008d15bd000880287a000060800745004b3c804421e084002408a1a7f00002c807e0800b0300327880220800e7d0523a48114509934031808002cf5d0114803008029a7049a3481a4051dec00320801a510038e080642f19a80032080b1a900b20c803a080827b0009c0803808035bf011fb0803a08001b7043e6c835a037c080002081619f0000ac8016080017b00a9f8801408000e90874f0800603f5d40072080103d549e60809a0800665023bec800e082c90004208080c9005c7480180805e31015f44802a088834b0000888006b71664005208007bb0ca57880aa2bf5f40012c33020010c08001c10b03588270080089f00754880024118440030096f2c00ca67c89000d27a69f4004e08008590380108282315384022208132f1001518800208058c100809c8096,
  0x26ed840012569720006c03a9a8000c0197f0001623720400900256bc0056019b8800a0075ee8035001e128003a505974004e08007550d6e1880920816a5900068c80a8027aac009408001151310dc803e08002bd03137082823e769401c00325bc00f808064c90002bc803a01b7c8000e026fb4002440e79c004c05f73c003808002cf020b34802808009710064148014080014b080028d015ff500540802605006394802208009ad0020b880d4081dff30002308004080058f0d7a48803008424f30000d880ceb70d94005e867c9002e42df8180052089f9d100009c80c63f5dd8008a0801421011454811072160c00488e6634007c08000e9067bcc80fc082091b0000b4817603857800122f19c4004c080065b6f9234807e080811d0002408008082e43300011080700803ba7000b70801a13f7540004080129716aa2480c8,
  0x70cdc006c080394d00df04806498b884013e080489b0024908012080146b036654800e0800e593ed95080b201c05c00320e832800a8032ab8011422d770013602f57400180800239008d6c800e229f88002a650f3c015a080010fa2b250801208002c50ed6b480181e408c002a0e3f280026401efc000a0804e5f00d6688020080bb804a4047aa0013e08001b708004fd00cbfd022608007f722fd5880260805003000d3c809608002f9006320802e0be404001803af1400a410013c000a081cc330005b88026029e6400b812ef64002c67c10c000a08008bf034dd08038080cbd5000f208010080013900d200803c09d698003e2578b4003a0805f770027d8803e08079d900089c803408011a10092ac801208013070039f0802a08190f30001ec8006080062b014730808c0277b800a008053990008e880181189c8001e0801c73002cf48014,
  0x8021fb006e9480e609afc9500002082ce07e204008c080a44d001154801608009ef0537c08092080067f69602c80d608001cf08006df007f510018134040002408005117f3308806c879660009c0800af3008bf881380815d690019c88098075ef800d02055a8020a08044230015e4803808078bf000d6480180812077003adc802a019ba0001807ccd00036183d7c005a4831100264080329f0053a8822e02dcf4000608006f714b1208010080321d0229808024080d157000708803c08080a50003c080083498d000c0080127901e410801c222cd800d808000d308004190169f900060800eef092f7c800e0803f5f049420800a0800dfd00318c809250d778001828e698007c080098f01a94080ea0899c8b0000248008039a6c002a0602c800a832ebc801c60801d21008c0480420804a4500bdd88044080abd3000160804c91be580012080051719fd648030080247f03adf48008d289ec04d4,
  0x5961ac0118082248100107480060800061080008b026e810072b1632400500803edb004a44802208001b71a8cf8805401aeb00014080035b2610b8801c5d183000020802ba30011d4803a0800abd43d4d8800e037444003608171530027d08018041980008e083756d0006fc8012564fc000ba226bb4008608002090151c0805a03a4fc006c50aab408200252240012080008308000ef0536d1003c08004bd0084d8805608910ab00004c80220801b65003258801a26ed740046080241700a3c8800e08027c107fd5c80181d0e1c0052037ab800060802d43000b0480480817387002b148006080035b05d5d0804801f680001208005cf008bbc809201b20800720804ecd009aac801608001cd08004fd00f709001407580002ca08065c5018604814a08146690001e880100800025080010d4f25b9002a4ca2440014080103d009e8c804c2107ec002c195db4003a08003f10062e8802008007550035688016,
  0x4d3b000160817d470004d480060803ff1000bb88072080e0030006e4801a08004cd0033e0804e044e040024081993700013480c608099e5003d3081ce08deff500002c802e0f73c8005c7951400268080181d116a90803e08004cf026e94822814aa4c001c05454c013408004190e7eec80522daaa000840803d85006b288012b73cfc003e08019a9004d18810c0800f590cf8a0801e08006df08dfcc8050080069d3a6f2480162de508000808005f37a1ea880760802903003dd48006ccefd0002c0801ddb002db880a0082f3800200409e8006408012bf0827d0800e01cb3400068f9828003a08003f500bc9480149c2fec007008062fb000a1480080c720f9000004800c08003d102b37c801c0ecc4c001e088802500003080d20800eb123673c805a56674800560800709d46eac8090080358d008e9c800a2f7bb803bc1a0600004c030408015e0800371008e1c81f8,
  0x101344007c20765400a2080087103b358802a0549cc000c02a2340006081ac5d0005a0800229021c001c08001e70078b480da4349900024064b2800cc08000470697708018288820001c05df48003c05aa50000208ae9a300004c802835559c00203b9ca4006c08031910045ac80ca08002590490b080362b4e8c00420800295c4674080c6080143b00329480380801727001804805e080242900292880f008003b901198881d4080037115b58081022fee5401e00801741018b4c802c084644500007c807608008bf04a17882be0802c6908e17c800843fbd4001217c2d800783e4a5800240987d0007801ed6000c423b158008a183444002c0802f410077cc808a4df698000a0800a570b8e0c802c0803a4b007324807e06a63000120800ef901351c803c08006178460c4802a01a2c000120d0ae4002a2767a8000c,
  0x1ad30001e01fb54004e08001afadb8a8800e083aad50001ac804eb33180004c070d88000208003cb02be44803009a49c001808003e5055a5c80066212380052259824001426ed3c00181bd2ac004258257800660802eb107ce948088086a7d500009c82c65edba00144103e38047408004e12dd09080a01d5d10005a0956f400027fd4b8006a08018df00e0c4801256160000480800ae700339080180800cc70032408038181550000a3a6fec0014080115902fa448016080f02b000108809802efe80064089068b00003080245400d80018080599f0004c880d2acdea4002608021dd000b08805208013af0e01e48078c3000c001a051040001608018c7007b24803e0a31aaf00000880101c70280044088670009a080359b0031d480200801afb00df9484920808909000ab882b8080bb91000398805895ff280092,
  0x8005650c33208028100590001431d2d80004180001115792080060803263000654808a120180000c080020908007c90084a9006e0928baf0000148070080101f01ee648056080041b00fe00802a080020b01d68c810c2b73c4002a08000292f10c080aa08006ad0779d480b8aa474401262baf1003f6930e3403ea1568700014080010d234c38804e0808e91000784802a08052db019a08801e0806c670003948040080074f004bcc80020801e95006478801c080364d0248a0804a01ba0400464e18c0009e238afc003c200bac00180e41940042080d7a700048880280805e850066a8805c080b9dd0045d0802e204e1c00020800463005f5080a20d178c000603286000065969cc00460801ab101fcf8801408012970021e0801ec4c8d40010080314b000d5c804e57f5e80452080395b00086c8394080027703843c820a089b68000608007db3f462c800c2761a4002a,
  0x63834008006ce6c001c0800067089fdc800e1db9f00030489d10003c080078b00da98801c08007ed00246080020800eb1011e7c80345f58e400bc237ecc028c080141b00545480480bceec00081902c4003c08002576578e4803008005d500b0cc82a6025ea000b408082b100399880240801df50341f080b40fad18002e081c94f0000b4806608005936ac920c0026bac1c00100800067080051502952d001808004eb00ca14802cabe684002e56ae58007e08022b711826c8096080005308000b50a3c5100a208009f703bfac800650b1a000720805f270014ac82300802abb010d2c81b0372d1c00a008fec5700002480360800a8b2c3bb0807a0837bf50003ac82c44bcb9c00ac080006d0600cc803c0d8dec001e5e8fa8001808001a504171880ae02a27c017c061504005210e960000808043ed002b30801655a4240008099a0b300001c806003b60c00ba,
  0x8005b326e5f0802a01fb9c007217a1c8000c0ede4000500800ab5029ae0803c080015b08004d5014079001c080028d00651082e413b38800720803a5b000524807009018cf0000548074198dcc00220958e0900001880180800647005d18805a08005d50e04e4803e080011b019438800a0800a614c802480020812a4f0004408010057660001e023664002002509400961f83f80036a9cae4007604bc600084574cc800fe0800eb7005cfc80dc0805e0d00207c813208034a5008280809c0801511002418802c08004ffcc8f908042080484700044c801621ef4000a824eaf005280800c5f006ea08012080e02d001014804201ad1800380805a85017188801610b624001a08001e7080033b00f4b900185e3988000c18ba2000180800ceb093eb0800c0a06b8008408002d70109708012080026b76c6cc80188a766c002e080013307bde0c06608041930020c480ec0cb27c025c,
  0xcc6b24001e0800f0d01f678807e2e384c001e3a6dc0000458a988001280e3140020188d7400d266e570009c081f18d001358808809cd0800560f229c00220800aa900c678801214e20c00020802ccb000590803a08002330678b480e62440700030059a1000a00814855001770809664853400a8080462700b424824e5276a8003608002a100613c80340b94540240020db4002c08debc0018080222104a03c8046029910005c2d66f8000c0220a0004808089950003d0824c08762dd00006882800800359020c58800cb7a6e0000e021e1400360b5c18006a086424000c080010108001e717774500f008891400180800ceb001e8480301158fc00621586c800121aca8c005a01a3e004140e27380012080602f00071c805e08000c5034338802c102b000024080204d023d088094,
  0x8000d33eea70803602b08c007a080061104cf9080706dc0b0004808007731896008072050a6c00240800f4f00b01c815208d1f000fc0e6af8003c080a7b900034080244de3d800b8107718004a0800b150595848574081df4d00044480ba08058c7000ca8800c08020b90bcd00800808f930006401b91800320803c4300f0dc80220800b3f09378080303e8c2000140800b5700bd5880ee080ab5b00326481b608190bb0001508020317d100018080074f07a2c0800608011c500565480160cafc800300800b6f043c388020ba6898004c04ac700020085e769000050806608680770000348066080e81b00018881720eba1c00ec13eaac021a03c0d803060864183000054803c069eac008c0807993010bc480c01f609c001c242dfc002a01d5e0001897d190004a08039790388dc802808003cb00c354803e0656f0003608014a1001e748018,
  0x8007eb11b4f880220801c2d006ccc802c04914400345645dc003c13752c00120804ab10018a880ba08008692350d48060091f140014979f3c032808038530082ec81e20809ebd0019788054080040970613080222a3f240020080fa6d0001cc8040081b71300008480d8080dcc005c01d24c00ca08023b1077370803c5a4c08001204ed1401a40800a4900321c8014080021d07a6e4801c0800f29001c5c806c0f8334004a0801223003d608028080307900b3d080980c35600012080085d9fa1cc804e080008b0d02a0814208001370ee0ec836e02c3800054085aa6f000218806c08001b70e5000800c0802287140e48803c080010f0fb150804e08594130000a4808208020fb004e90802408008bd015fa880060800fad0023ac8018031d7c01b059946c00480802e0700ebd4801a092ae8004808005db0043588036080071300d1cc80782c600c004e117fe0005a0800c61001d5c808e,
  0x8003730a336880840800a67009d50837808199f90003c0800808035b700f290805a164e9c00429a9718001e080783500032c80e408066950002ec804c5eaa3c00ba080013d0ab7c88074072b00002a9d68d400960800065041680802e28a0ac00020804bf1000be080be080061f06f0cc80020801f51000920804e0803e8105c29c80481fa4d4001e0800fe90d5b488048374bd80090080d8fb000418800a5d7d94006e0808321003f388018c6c268001e6bd8ec003c4c2c4c0034080009708000c1018e1d0030019e0c00240b59a4007208002f5c6c84086ce080abf100367c805428c8a4000c022cf4001608008530025388020303fc8009c0b66c000221234a400120800e591219c8800c080a5df004bc0801e295ee400440bc056b000004801e9f4c40000c53f948001c0890d1f000030803e01f20400543aa38400721b86d80030,
  0x801867000c74837c0805539004c74807e1846b0003c080562f009948801e081744f000a14800c871cec0008080079fb6b96c801209a1cf70000108040143a300006080034700b55c802001ac84005a08000e30c391080280803b21002940801808007cf002c7080267be8ac004e260368001820a958002408001390171b0800c08001c98229e8803a08006791cce9c80fe08009d900bc7880e433d460043008001cd017a00801a080197913cedc804605c940000c0b2668001e080363700c18c803cc2d7d4007a080098f007780817a0800ffd00290c80a86dbdac002208002ab0099d8801a08001a562221c81ce021268006c08000d301fbd0801c0371e80090080366d000648801a0801e2f0b62f480100accd4001e0800167108108800e0801a110055e4805a0802fe7000e68800a30b00400547306d400780800ae7003b6480300806fa3010be481b00800655043d7c801e01adf0015c,
  0x2fbd400022fa400000c01dd68008808000c5c83868805a606594000c0938b2300000c800806e8ac0082080f8650061f8801802a9480044091752700004080160801d71000f248030081d1fb0001bc80081662640022080058100cae0808005bf60001604409400ae1f7718005c08019450290e08022080289f000e6480a8d65654002a081267d00154882120b1fdc04680c0a1f1000004819802af1c001c080068501b81c803e01d920002a235abc003a08000ad4833488062250f8400d20670f0003408009fd0027d8803008001010107b8802a02ac9c005008001151b75c4804009bfc400320800a99005390801c080336b0011b8801e06594c00621f3f88000a08028130314ac80680540a4003a0800119181b008024081b145001ed8800e078ebc00640bf7cc027e0815aab0024b8806c2bd60000dc09060f700001882a2,
  0x2f4f000780801867001560814008006fb015920808206d53c04740828de10008f480322f3dd0002a0806745005924808e6b11e000080255d001bc86f64800b2050cac008a11b020001408016d902ca88800a20a68401946f271c0012d39d78002a400a2c0006080015b08004cd016059003401bc3000120803feb00c06c803c022254002aa66e600014b0d9c80052818bbc001a08003710a0be0804e06b05c02d008242c0016082e20500016884746702f00002202dec001c0801ec7037c44807a08018c70627e080463554f4000c08013f3001b9c80d8254cac003e03c07000101f8030000608000a70fdfa480060796f8003e0800a13001aec8012025c8800040800bb90d1910802408003770136c88030092fe8002a08014b1010d4c8014b81f3c003a02c9b8000e0800a3da75334801c,
  0x1b97f8068c08005cf006fa080060cda3c001e213a18001808008a54b2c7880100801499185178804e094f74d00000c801408067810002d4802a084a9e1000410803c08028ed00480880ac0800083084ea080303053400002080283104cc64807008002d793f66c8006b2d8b000200c8710000a080116904964480440804541005b7c800a135420002a080006d080049d0206c50084048cfc003646b708000e080036d0071748024662d4c003c0800af1004a8c80ac0803ee100b1e48020080064100f364812a080534500483087ee080cc190002bc808414d694000a080003d03d30880200800c7714ae4880360809e8100964c80700e1ec4005a4dee7800140800eed3fb0b0801c08dfd80018090b880006298fbc000c0800dcd0015cc802c2054ec00b208004bd899448801a2c157400400a00bc00080800821585c648076224ad80042080823f005e148036080417b00b718803c,
  0x328fd4000c080052902706c8056085655d000068800408003fb0aba50806c0800cfb039af8801208048f7015f9c803216523000a60840e670000cc801e03eb68001a061bd4003c08001a306087480400a7d4cf00000c8038260ffc003a0f5c28000e0f88b400a80806bef0006a480040800133332ed4801208010a3016e60803003d2c00014024428028e0238dc01320800b2d5b3538858e0804a7d000434805208005ad00e4a88006080010706b1fc8030080003b08000d39a550500021cb308000c08002f50388708064db6f48008a080184d09f36c8012082d2ed0001b0803c2e852800b00d3288000a211b240012090540001a23faec00340f4344015c08050a100678c805c10750c000a09132000020800aed00ceec802e088bc0007a03122c012619c780003a080042500354c801e13e3f000b008b38f1000070800a08008e900c8ac80d2,
  0x80951700cf0c800c0801a4d071dcc803608091850054f0803264b1ac004c03d7ac013a3c5860000408098c30002e880a4095210700001080280804d59000fc0800c0800a9304d8688206bd90dc002808021dd01a85c80840800b6f0788f480080803f3700079c806c059eac000a2f63b8000e0811651003604806c0807e7900d42483cc0c59e4005e0802395007e008048080007f08000efc70a11004a1e0364009008012b9000d9c8010a4b764006008001515c801480960819fd50004b0805008006b955a2d082700803ebf0017b08042a6af5400280800d4f047a54804e080264b01344080b4114198005605cc6c004e0800f4d00191080120801b9d02498c803a080b69b0078488024380910001a08039910021d4802808091f100021c801e06441000a23ae2ac00ec0f92ec04144cf2a402f40800191080028303b80d004c10167c001e030150007e1ca124003656ed280006,
  0x8007c906e61c8036082112700075080e608024df00749c832e0804e05000798800808425d50004d880de08a6a8d000034828610000c5afb6f080840800c31004218805a0716c4008008009a329e27c8010be302c000686ecc800328ac8d40034080a0df00114c80d4080116f00c6048010080066507a88c81860856380002b8026400060800f31001088803608038e30233b48094242fac00140800dd30044d480460801273001950803085d5b00018082459b000480800c081651f002388801e08005c90165cc80327014c80006080188522b08c8036033d9000dc08019db000f18816808007ed002a48801474c420009401f2a800320803e57007d5c80340836d7500005481b208147e30028e8836a885e7c001ac586c0025808e781700001080660800259046c6c800c08011c504e5cc800c08001b149b5cc804e9ffe38000a0df56c000c7c6e5400f8080443f000754808a181898003a,
  0x1373040008899f2c003a080137b027750801a08000c10383a480360580d0003c390338004602e53c00600805df10013bc854c08021e50f6054811070774400461c5c4800445d958000040800f4d003798803803266800180800be906f8c8800404a190007a01f34c0034073f44007410f1b4002802058c0032390458004602a9fc00200bd0ec000a080002f08004eb05e129004408000fb0ec4b0805e0e166c0122080564b001ed080160808fb30064d4808c679e340316ad850003f80881cf5000050802823f640007a08133e700163c8012485af80046019cbc002a0800bfb0ad62880502ec37800944d2b00006c0801cc902ff8880748ead4000362c31f400242f71ac001008005f3011bd480200876013000034804845fbfc00180808c8100bc148010081131700228c80627801a80016,
  0x845b63000198836c080064106513080080800b292707c080060f8d4c005a08000530d6700804c080021d05d1388072080031d1384bc805607e65800660801433016d0c804c08009498d971480f669cfd803000808f71000198806208003d7010964802a08141b90000d08046080d315000e7c80083ea1ac008408b25c003a08001151770788008049d4800de080240b026ad480840811a3d00056c802e080005908000610f2269001a07a0a400720a5b500054027598014808008e100e088801e0800a4901dd6c8050164b6c003c17500c001e080238301c598803608201ad00127c80a0080058103e66480d8080152900df5c822e035f100342d57a940026080023b2308c0800c08039b30162088012080025f08004cd00993500400800821b8eb0480060800b930043f8800c075a20001a18667400063b9c6000728134b40006071cb00040080066503b190823c080d603000ed880ca08005090093cc8078,
  0x887c90000c514c780042058ebc0022080214101a790817c08013f3008df88394033270008610077b900040c800a085b85f000090801208001c10a0644800632dd80000e0801ef70013dc800c0802d4d0022dc8042228008001c10000e3158490802c08007bb004a088024032bd00154753ee8009208338770000ec8006081230d0000c88048080095f037cb880105c2de80042080c8ef00726c80300801aab003e4c80aa1c9ff001023f643400be08001cf8c39d08084080cfef001de880740812be9000740803609124ad00001c82280c2b31700000482e20e104000580802da9030ed08084286398018c080267b096b70801e01af6400840801633139e6c80300486b4002c08016f9000be480485e138c0022080015d473d6080321b5e2400160289b00080080587b000c5080a2080411101705c8064080099b01c0d4800ea93b080022aafbbc003e32ce180040,
  0x3c534c000e048778001c08004250aec9080a40978680006080008b809ef480041b378c00621f325000420e0e9400540809f3700375480520267c00072080326f01fe6c8074088530f0000ec81540800e57163aac809e08003138cf510804201c39c006671c140000a09cfcc0066080020b020be080e65c1f4c009408b608900003c80264c3960000418a2d8002608002f908eb348018a15c7c007808002f5020f0c80100444e40026080d495000d40809008000bf0673a08042080402b004d0c816e080055d00c34083a240a5cc0004081614700024c802a080000d08003a139ada1403c0800ed10013388014080002f26c780801c0df1e8005c0800fef005c3080520804d810308948032080042d00f218820826d738001a0ce32c0070080102b54f2f481ec087268b00009c802a08000c704e438803c08023510069c0802c08012c10c24c8804808009d91a6698804e01ef940036,
  0xcfdc9800b604eff4001ca3790400d2801f00001a08024dd02a2fc803c080166d03720480520800841002fd0803013aa9000c02791b0002008000a30b35d080ca30a71c019a0802b6d0005d880dc054f30004203f534001208004190cd038805c080406700037080185e7d800058080024101d190804804c440006e08064ab000ac484b00b08b400040b813400ae080009d214e6080780328b0005608008bf4096f48060080063d0150ac80786ba50c007e08005110d4dc8803408003a901737080120b18dc006e325a50003c22305801629ad4c4001c67f7ac000608051890111308066080a7b900021c800c148d94006008000c5080013705624500c0062fac00aa082b1050001188046cdda84001213b0d80068031ec8003a0620ac02e80800f433972e4833c081473d000c9c801a0fb85800662e5be4001c,
  0x800e35003ff08050a59e30001208178c300139c81cc100001fa6fdc4811c080006b259364813e0801e890afc40800a08000c501e51c804202f59800140800a390187008004021af8000869002800dc7c8990009ebb92a4010008052e50175bc801a0206c00028080026505bef0803c70fc380054080031d7db53080a808002ef0800445009301006282eb3c005e03d98000560804ce100fadc809a0824ba7000de0807218ac1400366ee770002aa7a6e4004e0807be90004e0800c49606800264d6794004208000ef030c08829801a6e8003808207df00017880400800e3b00196880142577b0000a03a3ec0002088bb80022080048b1182fc809806e62c004e08030c700b3f884bc0479f0000a080235901278c8012d080d8003c080103f002be08032033ca400060805ebb001190801095c6d00012a4bac4001e1568d00054,
  0x40482c01ce02c160021008000bf08dcc080080800557004910803cc4ac680006155c14002e080001f1b7470802a088855f00005480260802a650039d080122b5524001e09d7191000010802e021a8c003c08d1761000024800810005c9004f04810c046794005c0852f4004cd888ec005c71e15c000c08001758d3284803a0800419015540804a08c84c0018080024125061c84f821181c00e8a027bc000c091c2c001e08078850007988042080025900bb448086723c680436080332f02345480200801b7f000c5c800608001eb0800257008b61000c3e4a28000a08371d700024c80200821889000094802408004d523cf6c80460800b510d6ce08036b466cc001208071630003f0806046dc70002c4d9258003a0800a13024b1c806e080375d0021e881ae08024f700102c808602090003c008010870123808028236f70000617c49c001e0802b6f033f18800c,
  0x80034727e7688004080261501d580803808142e1002c50803608789c00701703c4002c08e29010000748040080201d028704806008005270091a48002080310300bd88804608044590006cc808c0d666400a03c6c0c00d22aed6000aa0800dab0026fc8018083588d00010c81c2081f2dd0009b8815a40077c027601c18802e40800e3b07ce7081c231e9bc002808005db03e454800c0806fcb000234803c080052f2280cc80200800aed0136fc804cc4368c004a082b9cf0000e08042080049329e744801c0801b3700438c80145488c400185f275400060807bf10005c0804008002a10402c080780800185080037102a511003c08166690002b88008487768000a0800035080018d4417a500a4081bc61000d54800a08017d50239588018100002f04b55880b00830a2700008880640800083080009718a981003824d01000286516c0001227350400ae080010708004bd013d41007a81731c00d2080236b003f5884420859ce10000fc8114,
  0x515b0c00487f00e4001c080150b02559c801808018df008e2c800c0807705005e2c8006516b70005408033a300b23880068553cc00d45e48fc002e08025b100fc78807208073e500035481be1e08780028080087100451880ce08048ef000b3c80100801d71013614801e0802573083c7080661e755401e60e5d28038a08106930059f4802c18c29c007c3ed2dc00a8821c3400440252f40010080010f3ad3ac8014081c30f00145c8010667074004a088500d0000208022081009700018c805c076f3400462ffe68000208028d50032d4801e023188001e081db3d00037c800c0801e49000754800604247800122e081c002a08008e10050008022080166d005394803c01c224020408003550c92ac83980801ab90844f4841208016a9003858800808019fd1cb718800a0bba1c000e01f738001c080025f559b90804e199fec0002080062f17c5108024,
  0x30eb40000c0a3268000a0809fe5000594801a031e20001e0808f8d0047a480180900bc002e6b93880062036064001e1629680088102a68002c0813297003e90804c080002506382880080809af700018880820815b7700048c80142f438c00160873f00024071a4800ae1241dc00620800c5f01d2a8825608000a301edd481fe08006477562a082000801f7515e7e080880801b83003630802403d63800060b340c005a08000d311b72880500800727012f98801c8ebb700074412bc8004208020330073b480660801d7d002978804e0804fdb00042480640d050c004a036980000a0a1fc6b00000c8260076384002809453c002403888c003e21077801b607b07c00d80800acf06659c834201eec800220801c190422f480081c2dfc00a03eaa44004a3c0bb0001808026b308ea6080225eda240038,
  0x8001b1080091d00938d0004080335b010d7c8024168f8400560804ce70011808052080326300324c81889343340342080095924a53881c8082e219000658806001f9280142080055d006354808a09f420000e06134c000a6c8f100068ab38e0001608126ad000e4c802a332e20005a0a9b6c004803be74001208079070002b880302ce36800480968880020126fc80010082ebd70004388032ca29340004080073767fbe4805002d6dc002802751c00180a2f0c001803f74400441c3f5400823f67e000146a2c28001c08138a7000480800608000a70188f480ba080a3d5003c008018045ff0000e028a2c00460800d853533e883061151dc00a8081bbf90000b480303ab2ac003828f09c001008012b90ef6dc802c09f7e400424b460000a008001fd08003f101dc4102461a8adc01c40810e7f0000d481b6,
  0x80386f00181c8036041900000a08712ab0000548014080a4590027a480663c191800640213300008093020003c0befd800a20800f9500499481480800137011514803004419c002c08006530fa81c8036080356f0005908108035c2001180af770003e08001af00891480540202cc0004080103904a454800217474000287cb090000e1f452400640800257027bc4806e08045af01b1d08010080281f02b47081621ed734033606efa00216080134500ba0c804204f830000e6f5894001208001d3020590807008031d5000e70807e08000bf058b248126080074b010db880f8513778005a08352c100011c80120800139023f00c02a0801cb70c7864803c081aec90000a48030215e94001e0800a6701209880c6080061f57827c81060942000012026c340018166a4c001a7a9ae8002a025c4c00361fd5b800120801ff300122c800c,
  0x1f6440008083664900038c8010080b4dd0009848050ae2384003008c1f7300002c80280801a0507b3b4806cac10ac001e080982900ba18804e396c84000e0dbb20000c06ab28010c100010f095eb0802607b3f4004608000c1084918806c0243c000660802acd02f97c80324d61b0000422e828007e02e734000c05eecc010a08271b70005e085b8119e700030793d3000a8ca21400052052b8400120800a8b00439880508f8a98008e087392700003c802c0800095c3064c802208002a10db96080180859ec700003080d20801aff0122f480562a4060004008046810013e0805c080134900542880962aab94003a080819b000678803005bba8003003ea7800b40804c8d003c60802c0810631004aa880e83575b800240c16b002a001ff500116049afc0346151848002a1b867c00360802b3f0009788086,
  0x86a4e3000050803ac9cb04000e084281b0000e08096080357b03535c802e080160708e728809066eb98014c17f32002a6187ea402740826add000e4c8014b65b34003a0810715001050800608012c104faac806c2e758c001e080031303b610800808116b9001ae080460805b2b00029480080cbc3a300000480540801db302857c802808008db00d91480424eab48001434f96000420804ea1012ab4801c14c154008003f6ec001e080045d011a0880280800cb9007f088020d6635800764fca7c001e0808bd5000690811a03372c00f20a7623900000881d406db1004060203ac00ec1e5dbc004202a8f8002e,
]

theorem S0 : RSFrame.seg 52065033000000 52065033997724 0x410400000110501155410514541510554514454514105155454451154414514104555444514055554415515511514514455555555541414455550511515511455151551555155551410514551454555554511415554415554511541454455445545554551515515515555515555551515554515555510511555555555115554541554555551555514504555554410555514555555555454555515455551545554554554515455515515551515555554455555554511515455554515505554555550515555554415555511554555515554515544554554555515555515515555514555455455514555515515455555515555454555554515555550415554515555555455555555555554455551515555555555555551555555555555551555554555555555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065032991808 0x0 D0 7533 = true := by decide +kernel

theorem F : RSFrame.finOK 52065033000000 52065034000000 52065033997724 0x410400000110501155410514541510554514454514105155454451154414514104555444514055554415515511514514455555555541414455550511515511455151551555155551410514551454555554511415554415554511541454455445545554551515515515555515555551515554515555510511555555555115554541554555551555514504555554410555514555555555454555515455551545554554554515455515515551515555554455555554511515455554515505554555550515555554415555511554555515554515544554554555515555515515555514555455455514555515515455555515555454555554515555550415554515555555455555555555554455551515555555555555551555555555555551555554555555555555555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065033 * 1000000 ≤ n → n < 52065034 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065033000000 52065032991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065033 <= b) (hhi : b < 52065034) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065033 52065034 RSData.cov b hb hlo hhi
