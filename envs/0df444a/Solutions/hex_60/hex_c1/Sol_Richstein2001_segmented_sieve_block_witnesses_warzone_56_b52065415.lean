-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065415
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:51.684477+00:00
-- url     : https://prove2.me/submissions/39608cc0-e2a4-4622-99bb-af6de38eb7f8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065415. Every even n in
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
  0x80a7150026ac80c608fdc0005c08001cf080035f0132b9017488e9e004f205ac8c00d808471c00a0081738700215480240801a110273e48036080b8f700a90880123be1ac00840800d810c567c803625ec00000633a1f40006040f38005408002f908004e100eac100562bd414001c08004816bd24c801810e50400201000043341f1480a628d16000020828c3d0000ec801e054760005ad264e4001ec57a70003a08119e90031ec801e23514000ea7b09b4002609ba20002e0812c710017f4809c080973300de9c807841865c001e0801051002d608014080042d138e98807e080055177f2cc80340800047af35b480063cf19800a40800313040d0080420a81f4001608000bf4159b08014080413b0023c880460800aed0019148002080075100b7f8800c0817407000b80804e08009d92a27dc80160800d4f0e4be8803602ab4c001e08180e5001e308060080058f6592b095ec,
  0x17509801561d43b40012ae4bd8002c06b2d000369cfdcc0082a6224000380449b0000608027c5005adc803408c2740066526cb000182075a0002a1d9c64003259bd98009008005510038a880e4291f4000a299dccc001c59eddc00140520cc00160801163005310801e080009709729c80180aadcc00d4bca23c020a7bb788001009376800560850a31000044802253c71802ea32ecdc030c01a54c00b81ffbb400060809397007fb0800608036bb017ebc8008080022313b0ec800408001bb02e77c8084ae46bc007e08002510b8b78804e08040210091a4803219c68800360800b5101b964801c080038bb60bd4801e0800a6757b4a8800c080ec1b000330800208001b121d6f4804208017b3021b3880300800133abd6a8809a080337300237c80082b2ab4008a080a9070001d0802e08000ad080040f0164c50024,
  0x8060f50117d0811801f8c0001a08099cd005494800608000e981b00080040e7c78000605c3dc00200803497006044801208000830346e8805812c3d801101000017d5ac78802a589b14002a03445001c808015c100758080d008006fb3259e080b0082a34700008080100324600084027c480060089ca61000018802408026270016b0805a3b0bd400c20801cb700fae881540805f7b0009f082284552e000cc2f9c28000e5b6e8c00a0be07f400060801de1011220806c2c2638009c5acb100038080098f00f5e081c0afdd6000020c2b04006c080132d01cf64805a0800f67001010804801f70000120af73c010e06254000de080b6e100022480580803b89002d0c8002081e1ab000130804c08001a58197c8805a08001b74163c4802a154e90002a0504fc00183eadec005c44848c001601de680044081e6b90017c086f4,
  0x800c950058ec807e08014590270c0808c08003970571a880360801b4f005b84802a08041f3004d98803a08004c700303c801a08002ef0800745007ac1400c08125f50001b8805a490e4400640802c870070bc80180800c910012b4801a08014712d75f880364ed64c001e01cfa00010080004308000e309d801001e993dec000208024a103f940803008004e156cb60807205067400d6080af270002108216080538f019c8c853a08003b3330bd0826a0801a3f0010bc8002038108000a080122900909c8002318340001c08004cd014b68803e08001e700d3e4806c081123f000e24802a080021d0223a08010047940000c0800b3f0e28d880325d5084000a08011a70040b080680800e874fd7e0806408069f70032888036069084001408bc9570000a48034080008b08001f302466d000e080114507fc0080600292c000760808a2300258c80380804ab1000e6c8024754144007608005810061b080020800067cd1cd48018af8fec01e6068fb00120,
  0x803cb5001fac803408898b100012c84220832a0b0001308162035d1c0042080020b02aa18800a01dd0c005c08380b90006048052070cc80014080368b019010800a39e904005ad94e9800920800301005324800408000e903c9e4803c098f80b00000c802a080036d0233d0801208008cb04125c80080800f7f003f5c802208431b70000d88032023ecc02220801f390019f08126032b34002809bc7c00087a424400a2023da000360bfb3a700000480160513d80012082301b0005948038194b1c000a08005db005d6080680802c590737b08040080010d01a8508014503438002e0806bff01257c802a08018d70232f8806634c5fc0042084aec300019880240800509007b608006082ddd50000b480bc6bc51c0090025bc400be08002c5028ec080060b38a400d2082c84300051080d28f66340246054ba003f608030fb0019a4814408169e1001884800608002337a53e08012,
  0x80394d0007b0803208008db005cfc801208000c7080018d016199007009ac0a1000018800c0804c730028b0804259aaec0072080048b37c428800804365802aa08072190046a48018080e58b0035dc804a080177b0017808012363314001808008dd057df4802e080026b0a9a108014080230300c14880a008030df000ca8805c08002932168f0800c031e68001831b298000c0c5710007c0806d7f000df880740805179006c7082b20803235001bbc83e2123a08002c0317b0002a084ed6900017c8052c77148003c0808cad000a808012080a11100387c80625f20280034080004f12bd30800c714df8003008003fb3fcd9880aa024dc400fa0301b0004e0823bcd00095480b607c1c8002a022e14002a4d6cc0001e08003a94c887480180df4d401121ceff0000811eea00040c5b320001408429130000588040651e280054084dc750000908066156d2c00a4,
  0x1fde000300c3640000c08108a700026880060800e3500f0948036730d50000608004d52810fc804260c5600076083139d00006c8002519f7000820813bd1000a74805008000a3101b1c80280800da3176eec80ae08022db000ae0812861b9b000880832459000780801e08097b100774c804e0801d7b0d6d88802a0801f5102646c80800d9d74007c088661b000024805c0808f2d00185c80cc0805e8b0005cc811a080bdb3000fc881ce080271700d85c804e080100310a4a0803c08003b3259a18800408001071064a0801e67c14c0026cb56480010227d18002c080b6e30039a0802808002414b3db081ac08021fb0155188036037ff401c00802f450005f4822407cb14005a3d91900016cc669c00120452400018935bb0004e080017b00afec80b00810e530006ac84780801a1700d68c80260800d0f0076e8800c080035f0091c0802a04ad14003608005e7026000808e08005db006504802a,
  0x815fe90000c880400906e6b000048807e08020650007bc805a025e18001408004079e2dc0803428a568006232691400720832f510004d08240582f50006c030da8002a08060e900535c8054d6dc6c00120678c800121b808c007c15cc84000818b53400a620a540002408079730028f8815208005cf07750481020801b55003890831e07960400540806aa30036ac8028080015b3b1fcc8012080024b011058809e0800d136b61448028082329f00042c8036080011908001f70f768100480808c9f000b708026042dac002e0800161bc93e8801e0f2d0c00426e0598002c080063d0800713002f910010031d100132080002908000b51464b500a210d6b800ba0803d750601ec806013ee6400681f9ae4004c080029500e58c801808003a117c8ec800e4aca80001206d934001608009eb9f4710801a3e34dc007e08308c300010081fcd178e805ac085af010002708008,
  0x800223009d10804c0f78d8004208003a1006f5480d40c4d5a5000004803403239400181e617400481c3c5c02c0b1e6b4004208000a308000c503e26100f008001f376cf00800a080179f005e74804e08001af080045501c7d1001808000131fa76080ce08054b300b6d4801e08040f902093880163c5a3c000e08009050106008042080013700dbc48012078b48005a344114001022191c00120808c3b0011a0808c0a4cc49000008838a080157d0012ec80d2080006d080008b19829100060815db700046c80a60805c2f018588802a31c014000c34ef9c002401971c0012080004713596080680ab07000a0080ba2500039080240800dd30025c8807a06c494003603e858001c084be4d0003f08006080139105880c805c0813a3f0002bc802a01f6e800280800829054f48800c958bf00230080f7810015b081000f9c900144119cb802e20394bc0014080343700235c80ee029f400014,
  0x329c9400180800b932b7ebc8024746afc00181dacb40018727f8c003c0800a1f0fe69481340804dfb026f5c81680804fcf006cac807208018df131a988010080009d08000fb08ed29002a08002ab01035c801a08011813f88f08028093ba0003c068d78003c08001370c1dd080244042380012080065b00b1b4801e08001eb41b3f880660800623028af485c60806d3f000290804e0800dd30052e480128b1db000040800d550019f8801208003df14ab7c8030080026502157c800c08055390004ec80a40817cdb00031c804e08260d50001a8810c0800ce51dbb908032080008b08000b304a45d003a61d838005404bb1000ec081683b001d188034109410001808311590007208078046a10003808001af02d6408072080222100069480100804a5d00b52c805a0847a25000078800e0800b6f3cc4c4807821bc4400960800eb9415ed0809a02a1a4012208003cb0a956880a2112b8c00340800d8518c99c829409ce30b00000c801a,
  0x800557024e64801808013af244a34802c0849783000314800c0855d4b00008c80120994e800546242500046056ed40014080032b080045d00649d006a0308e8001408009a90e6da08004081bce30000a8816a70edb4024016d35c000a086010003c080109110b378804a08012b302080c80c4100007f1d34cc8002058c48007665d7a4000201fd08001e08000e513b694806c0800841da067481080806a3700e534813e025fb8008a080df3300010480160800653020cb8801408000a7037520803408003df00fb588054080009508000ad0aa8b1003605121c0006028ea8000602ef4400680a8c44000a084ecc500004880de080e1f700452480503a3504004602c880023c080130d0031188258082543f000c2880e40b77f0000c0daac800be080051b02d9e4800cd7efbc00e402f4fc0080025d8c00ea08064db003bf8802e08001af096ce4800e07cbd00046,
  0x800a6705699c816607a418012220000053d6d2c80706b486400120823200002861b6c00121ff47800843d02b000c00319f0005a404a14005e08008f52a690080ce03070401ae0800be1001488813a0855f510000348006080044f59a598801c080ed2f005310801e08098fb0002ac805a0810189000120804e02612401f8080be5b0010d483446ff784000c080062f0097b4800a0807907000360805a0800e3500aa94803811d5e400b4d367bc007e87c9c800180bbe98001608025e100477c8014d8a34c000442fec4001247fe08001a1f464400360804aef005d68800608003fb03c40480ae0219a000940811c0f000258803006e418002a10002bd019a6483aa17195000040806ac1000a68801e85077c006e08005030110f0811a03239c04d2098ce8007e08004270201b48012080076d01e3788014034130003a,
  0x8002f9243010803ab486dc000e3b210000e80800c95627b70801e8ca66c0080415bdc002a19796000220803d97018594800e090095100004080660f91ac000a0811d670004e0808a03794406e60801b2f04b580807c594c18000c083cd00056080028d08002d7029195002808008715a3ffc801e13ada800c008006114c4178800211a3d40004b74e84002031a77c00660802329000ee08010080006b251280809c08004bd00b148806e080201b0195d48028c2fab400f80800b8901972c8010080061f07af648020b236e40004037aac00264f295800100805cbf0002b8803641429400380803833000a4c81a408005ab040274810e08001a30091d88088081b2530001c884b80ba508017a08096a900e45c8016092cb800307b24d8000c080013d033f00805a2262cc000254d528001e05b63c001c084361300039c804802eddc0008,
  0x50b25400140801ad50e07bc8064c54bdc000609222000e001f660000a080ff2b00036c800e080041b25fc70803408003df01cbd88072420f0c005a559770000ebb1fcc00423b96f0001c4226b8006227def40040080d069000e1c815c067ecc02d248ce680450019f8800520811c030007448026817d08001008000e915910880623a3834002a6b5c30004203bac4003a080f8b700154880060fa50c001a06a6a8001808222910002c8802e1ce2c400b408004e13728dc801e085639b000078802a0802e1900d28480200c796ab0000048118080078d0026c4807408ea9d7000014806408014bd03708c802a08a84690000c0803c080026500943884160805dd30087ac800640a950036a3bada400fc080295d00065480084d98340018746fa4004202c80000484c009000043c4d28009608004fd0c4b9c8056,
  0x810a75000330802474e9f802e8082a02f00067882c40800dd30048308044643838000c08f82cf000050801e0801b25000e9c8066023e48000a080268f033654804e02fb9800262032c4001e656ed0007e676c6c013c3de30c01588a52fc00ee022f5000e608042190436cc80105e4e740038081e8ff00013480040809f7d0003548050080cf0700016c800c0801c0900e4ac812a3ebf80001a08175910002148006080265301edc080660801c4500223480be080a03f000d088104c04190001008000970721b081640800fef005338800a4244dc0018114c54001a080332b0053b0806408080c900b418806874606803d60258b4004a27672800120800dd5007fdc802e080457f03ea78801e686dcc007a01dc6800700e7cd8007a0803631008614805a08000b337bf80804c06b7d80008d05ce8009c1a3b60006025de600022,
  0x3e890009a080abdd0006e48116080783d0007d082f20845d1b000084827c084b58d0003fc809611a0a8006e0244dc003008645bf0000ac803c179884000c2dcd3c001c472e24006e0234e800542585e00010080006d0992408036080ca0100080480261abaf8007008003b35f350880020489ac005ac5be7001140802ba5001d38803a13fa1c011408044bf005454806826a6dc004012812400120800265ceb78880500800a390021e8800c29b400008202a5640174080133700129c80fe4525d801b00807af5009d5881600803d1f0005b8802058b728010c0809ac700036081f408009a90549688058206598003e080080f003db4801208000bf080015b26bad9009608cada700006480ca01f488002a0824ea100045c806002a594000e08001f30171e8803c08006b901fc0080601c304000480d7e70004e1d473c00040804d41004a94804e,
  0x803c5b0009c882a608001cd0563a4824a0803ebf016ed8800c080009d080014b214531001208058df0154d4804208004ff00bcb880ba0800f7f008cdc8072080684b012690802635e3cc00340828d170003b48056080018d015130800408045ad016cf8801a0800059080021d0b1d650048080922f00052c802e074c880246080089b138d8c80c805611c00160a152000de23dbac003008ace0d00009c8002075d40004e0bd514001201ae00000a0800b3f037884800808014e3008344804204ca7803d8650c0800f401a640010a08003d1007f0c807c08093110047ac8020080159700104c807c08105bb0036b4802c6c0c2c003a084403f0000f08008080310903e96080340800ad9134ef8803e08231c500031c803a0841b7b000348809e024094020208002f9019788807a08013930d00048010183c9c0066080a469001788800c2a28b00014d187f8005e0890faf00009c801e080254b0036908014be60a8003c,
  0x8008270068288042080019908001df08019d0072787e3000262b97a40010081f3a9000714800e2961f800342a6cc0004e0800829027da4807e7fbbb8005c080c9110073f0801cab1ea8005a08023950076448032080357d007460806408000a7043278800208029d500772480d2035c500034080016100bef8805a08035bd02a5f482100822f3700030c80025d9d30001008006d32469f0803c390c4801041faf30019298b78c03f6080169704234082340818a910005f880222af54c000c080037700414c8018067554001420110c0060080f5290011d4800a0800959b3e47080080601400016080077900438c80249f93cc0084086066d00006c803c0800dbd0e7d2c803c0802fdb011afc8014bf5364002406761c0022b6a360000602ca3c002a0800869285b40800c08002cf041058803208025e105452c80ca0800aab0329708054080046301951880480291a80068,
  0x2a6d44002c1c7a74000c08066eb006f048028080005908000c1033a2d0020978db400280819dab000ad4803e0255380030052a6800780aed4801180800cb500d4b88030089e680014a729c001f280063c01f61efff0013e1f3764000e083e73b00021880580801ebb1038a880d40b69800378590dd0002808007f700744080020800ae701c93c800c080187d00854c80280842ec5000444805608004cd0800517005e89000a08531a300003c807202f7f0006e02d274001c0801bef01254c80144f7d34000608546cb000128801636d29c000c861dbc000c08005fb029334803c0800a6700153c804205aa50003c08004a300502880c00883e0d0000a880745ea9300016080035f0382d480fe2df3b8004c083066b0000f081ca0261bc038ab362280366080009705bde480588c3c1c00264f80800034082f9ff00085880620803f650197bc805e,
  0x80041b04ade482dc0801d1b007efc80420802135049968801e55b24c0006080f367002bb080260800557009194800a1edef0001e080b5790002ac804e1711c800b672b3ec005aac21e8002a080fe57002074800625776800220800679413c7c80300824c530007a4800209cda6b000010807208183110000bc80340800115d49964807807e93c00b60d71f8001008005c9081b88802c07bd700042d998d400d608075a700b2808098080033b0499f0811e17e47c00aa6796c0016208078610070dc81f2081aebd0004a88190080099b0028388134080adf9004150808e080a6bb0002f480a8048b34000208086b70078e0800a081aa8f001854800c08008a506768c8018266db4000c08002f508005e700dd050030080007f08000bf97470d003e049070007205870c01c657bfa001100805761000dc08040082426f0006c0803008039af0048608050dac0c000e83b967002e2024534000c,
  0x8017f3001438802a0236a4005a080629b01dbf08054c66c0800064a3404000a03d518002613ac2400661bcbf0000a080004f080024b045ead000e0813f69001c40809028c5e002e6080005342d95c843a080c07d0001a08010080003d08000c167bcc1002050fc80005407caa80004a82610005045efb0004003c330002627ccd400300a7f5c002a090508f0000508078080410b0008c0802a69df04000a08105a1001b18805c0805a17005de08006082059f00042480a2872770001608036d100215480320800761009940801c08217e700010880120800cc71044248014081cb230002e4801e08000bf257b00808401b038002a0808d37000f4c800a080184308613080900802e3700a2f0804aaf1ef4002e08011590fc480809608aaea3000054800e081f0f10006c8800c111b2000f0080001d0a9340825208062530062cc80a08f19cc002c0800407142e1c8012080095949ab608316,
  0x801b83024c00802a030b4c000cd01a54003e4089080046083356b00009c803808000c1037a3c801c0800287013a6480a208000f1101ee0802a5b815c00c6308040047c080373f0005088048055e38004e085182100002c80100801c8b0b17bc81203be5cc0012080001f07bc78803008005bf004ae8805c08019ed176b0081026d312c003c01d0cc0028118b84005a081bf3d00018080a408006fb035eb8801608fa84f000054803808026ad03e2c4805a0802a6b006608807802b8b800a00800209080047f018769006e0d523c00c64219f0004c3b6c2801d00643a800060800aab0025fc80060ef60000780800a750f6a9080040369d80006080020b0e05ec80500800d0f0abcac803037c8ec013608015c5001bf08168080834d00cb40800c080001d7b5e088036d44e1c024c08f3dc90000248156080041b004068802403f750002c080a1a50017d88082c14fdc00fe,
  0x8eb8400440801bbf006de480540805a130016c4801008b66e7000084801a080f35b0002788010036678001e6949d4000e185750008a4cd17c00100800e8705a9fc803e422d40005e081cfdb0000848032080028d01cbe08024080189b0255088016150924001a3d422802ee08005b303e4348088871b5400624782f800880802291005bc8807e080bdef004adc80cc08019cf00f804808c0a98a4016805264c02820802b97000668803c080019901874080040e3478004402b510001c0f19c80002490d5c0016080353b03085880120827cbb0002c4800c080319104f5b4801a080fda9001b58802a08028db002894803a080015d21903080e405ed28005cd338d001680800f533b8940817a0801a89011264801e08006411cb9d080240433e8000a080185500126c803c1701b4007e4ff74000780812d610013b08054dbeda800360bbd34001e,
  0x800611314928806009069cf00001880b0c2c9780036175b7c002e080035b007cb08096081b9910000b4806c0801b2300141c803284dd38002208000e50cd02c802a02be90004205a30c004807a3c400087010fc031608004691ff86082be08000839ecd24802a08016550406b0801a0802d0701eb54807cd3e39c01b20800755003280809008111ad000e20800c136ee80030080016f0115888030062cc80016046644008019ed94000c083afff00029c8006028b9801000801c990092288024031a100012087f61500009c800c080f82100594c802602a3880048064f78000a2e4e74001401a66c007c01b0cc004208001a304362082422037340442080843b014e6880360805da300cedc801208003771bb958803c08006f1028230804e0800f314b651c802c09a5bfb00001c80825ea0b8029a08033eb0005f4803888217c001e62f6f800a6,
  0x800517bff1d88024080015101cf2080086f40d00010085512f00009080f80803daf00368081900807385003ba0801a06dd2c00180c868c0058080061700639c80f00815ccd0000b480b4080013900c59480300804e910344c4803208018c1000ec0804891541001d408006b92e8848808e08036e900396c808408018c7002c34803c0d57a4002008002d7011234801285c0d8007e080bb5b005e94801608001df027ba082d00801ecb00924080542fd40800180803cf7031578801e080051b028fd48024846dec003c0d0bfc0014083059f000434805a020b1001544a2548014a0800059080007f02baf5004a1c94c000040800133080016120152900c664e2f40246080002b06cc60812808052bb0016f0802e0c9114001a02f44000a80805e4501e4f08006c6a45c000617f5e800180800841002de8812008000650714b8812008003fdd4fa58802808016bd002b98800e03357400300800083080010708c41d00e2,
  0x8005292f2060817a080024b0800301008a0500820d5bb800fe08003130c3cac81de080085304533080d21467fc001e0800a677c7c70804a0805a950015dc801e080175d00df408078080085d06cd10804c08085ff0026e8835a0800f1700267c803606fee80056026b7c00180808c1700439c8024080163316301c8028080139d0018cc8036080044508007bb0039d90008080bff300020880040808af5008b2082160802e2500072c80c2082f8cf000070815408002ab2c077882a0080371b002c2880080855c3d00023880240d5710005a08194890004cc808e0800d87005be0805008000d3078640800408005c9142428800608052e500111c801404180c00eeab1728000e06d904001e6aac50000653e0f4006608000df0800139016739010608026cb017f4c810208013c307e798804a2ac9140078080135d0011748012080e9e70001c0801e080443b00b54c8048081d081001bd4804e0a85d800a6d3814402c0080037700c8ec803c080103d0b30b48016,
  0x80062f13b924802a0800b99004e608012080463d0010a4803e080321d003740808a1b94b400820800067050d48805c638b90003a162114008c05a9c40028080023900891c80b64413b8002e082dc9b00017480540805f6501203c806e04a248000a1f6be400205407fc00040b04cc002404af1c003208384a70002c0803608008ef001de480161a4bb8011a08016451a8bcc813802b25401bc04314c026403681c01980802f810005ac8002080359902b5708046080024b08002f500a8fd000e8adfe800180432e80006080312d01433c801e080c22f0021508178080004908007c903fc0100a20805eb700048c807a081248b003f28801208091330012c48042080c51d000260805409a5f8006c22a060000c0800b6501eaa8806609970c0112115c08003e080170f002ef4801e08001675990208016080833300039c802641bd380016248c1c004808022250153cc8146,
  0x804e9b003dd080c0080008b0275b0800c080019104c1c8800608012c107138c804208057a9007808803a08007db0031448030ab4e24000e07b2d8001c28a6a000080802bf3023ff08046492384000c03057c002401a7e4005608ab48b000058800420799001f40470a803040241800278080014b015dd0801608001cd040824802c09dd0c00060802027001600805404e218007008419cb00007881a40813e77000a508014396ea8004008000c7035268801a9ded4c00520e1810003808004eb1bc640803c0800cbb4a381880180801a3500d8c8802e06437400380800d8b146594804e09841001cc08006550231788012080001f0a14b4802a08093dd0017a0801408000b51253a88030029c98055c08000c70150608170080020b08002f900730100de58d2f400102667e4001e089f50500001880380800755002a88804e080127100c3a4801e08020b901a3208010082c94b0001808066,
  0xc1804006c0208ac025203aeb00616082088d00111c819201ce60001238f34c00120801139015d088024039570001ecf8e8c0050271b44001e08021dd000d5880181b7d48002e080010d08002c507755d000e02713000060800cc743da44802804791c000e69b4b80096134efc007056ad74006c9ee644006608011470fe17880020801a9300154c800c0804f810005cc800a08002f508005b3006ac9010408019b1153190800a08000711089248012082c03f00010880260800dc70641cc80f0080dfc300170c83e2081dea5000a6880082d3b4803de0803ed70044a480120800b6f0de41880400810b55000ee88030080051b02dc48805a080040f011a54801a080915100bd70804808005bf006680803c4fd8780016100003524a0d4805009301d100002c803c089f7d300001c8048080033700766c8040099774001836e97c00603b1a5c0024080023bab76a4800e0800ac102e6a08078,
  0x7b3c0001a2963bc0028025ee4006e08009f702bea0801e32ec6400484c1d64000a151f80002632d44c001e071648007e023894008a1e6c3800245de2a00022019c2c000608110e1000390800e0928a29000044801e082a34d0003288006080132d042b24805a09dac8003c8190400034535458008c080059f2ab840800408006f7377c28800808003ad00c7b8803c0808189001370805a87245c0048080275f003ab4807277202801720801ad70148ec85de081f7450003e880641258e00002850b4400100800e7100354c803208164a10010288042081fa0300070c801c08071c300069c806208003b901713880940800125a2cbd08020c61ab0009a082c41d0002ac80423289f800260805a9d001f6c80102cfbd4006008042e302100c806608011d7028b008080080a31f00280080c00cb680001208006f73bf0ec804602cf100032,
  0x41ad500138080041b003c6080ce582104004e22a7f80042125dec000408098c300123c80480821ecf00012c806e027010004e0aec14018a3f24c0023032eae002408017a0001608019b10012fc801209dbf0009208001370951d4804c08b909500003c80ae08d1749000048808c08000bf05bb208060080096b0440208034299748000c9ae8a000900b280000061a86ec00c80e8f34001808008a500433c809a080139d0b7f00806c21022800800810715003a18804876f3b800460800f3100b784802008006ad22f4cc8010b6adec002408039bb00626480261e4aa80066259754014e0ff45000240866b800da08007ed003efc813c06b46c02dc08004ff319e6c82ca080080f00291080780801b2508cd0080084252300024085194d00003880181aa878003c45ac00001e091754002808022ed0023c4805a,
  0x80114508b9c48052080000b198600801220b89c001e0800f5329922080480955d1d0000308042081d66b00012c80b608004b1055a208042080d28b00077c802e08093f70015c0800802c17000465b30bc00da08006fd4a60f086c0080143303db1080420801ac90073fc804e53b0d00048216ac0001c0800bfb10a59880622a2524000a08008bf452c70801e080077900396c806c63186c002c654cc4001e26508800280af278004e08000bf03aaac800c0802e3707e8ac8014080dea10024ec80880800175051d44803c532b84002a1ae50000661660bc008c168b9c00e20800593158dd8812e0a52e4036008033eb07701480180800c6100218c8016080006d027420806c0801e89001038811008005e70030e8800412daa0024808f49d5000010800c6e0c080046b78cac001808009432a9c6c803008014b7003ccc803003f87c00265a01d0005e08099530005f480d2,
  0x80041b008088801e0818f610000cc800c08029a7000ef4800e247b680024080417b000fb0804201b54400182ecfdc003608019cf0012d0802a08002a105512c80f0564dfc000c3a057400707bd47c000e6cfc0801ce536aec00646d62e4008c041f3c001208127390000e8800a08d45bb00006c805c080015d092b948034c994bc000c071424019e080002b080079d0613210162080018d01329c8050b0ac2c001022e5dc009037dbd40002080021d080069d0079e9003c080048100ddc0801e0802fdb001bdc829a08000e501cb1081901d4cf0004808077f90019e08020080003b080006d0e42610006090dd77000014808408084f100052c801022fdc40066080e749003de08018614f100044082e0150000e882464554a4007e0802987000820819e02d9bc004008016cf003a1480840800269050c1c8008158a940004087507d00006c801e819a68001208000b30330cc8020,
  0x12f15405aa08014d500e0b880601aea28000808000d30e6558802408005270c86608042a837ac0022074c28001204817400080801e07000e24801e081561f0029188058089eff300001880320803143000c8c806ab56a40003208018670319b4807c1c2954000c080283f00111c801e033db000080800fbb2d29008036080018538a51480a007439400aa03500000760800755b95adc808008004cd0ecc9c80840800dab03f3a4801c0a5dddd00000c809608006a30c6a3880180805989010a58812c02cd6001a0ae35200006920f24048408158b100012c800c08001af00a7348020130d5c000428d5a4010451ddcc002403f25400060c4f90001c08008f546eeb88020080eb81000de8806408009f74e3810801428d228003c080694900a870803a0800bf50049a480600809203002eec8018088a0470000248086080121d0166408010aeb3a000f2080118d0029a480ca,
  0x800c6d20b23c807837a604015608043a5019e00807e0810ab9002d24812622e2580044080fb0f00041080360802fe708ca2c806c0c2dac0024292b2c000a520bf000360801c13001704801a27cfd0003c05e13801420b6d3c00b4080be25004ac4806224d958001e098485f00001c81c6025500031e0802b6f079f2c8066080813b0003d88002055d3c0006080051502a058801e080033507c0248172d49bf801da596094004e05e2a80014080017f012650809c080a59d0007e8805a0806bbf0002fc8096023d58000c0803cf7000aa0804e08098c9004a6c8004080267b00399c80020d40c80010080116f1c0ea880680800fb507e238804209d17bd000014805e5e8a68000e081f295000074801008011c30023c4806c0800cb513c49480144b908c00b48c3abc002a80fef0010203038c00dc0800515005c4c82300800d3f00394c80940806f1100e8bc80e0,
  0x800e95001ad4843eaf21c00064080055db93fe8803c080002f3b5380802a964c14002408007db9e0db48006935958007e0236f400320803ee1000398801c8e37400020a4ab00000485e8b800242000007414510800ccb7be8004e080235100972c80260430100064a148b8012e080582b0005b480f0152584000c081ce9d00007c801c0816d7b0000b4800820e02400160800175097c20800c080035f0123d8808c527110001008002bd00723080060800ae58553b4801267d2e00012080002f11d5dc80360809cbf005d90804e08000e3080081500fe35002a0801fd300d6e080360837d6300045c815e04007801440801a6b004af0800a5823240060083a3c00c2b84608014a03e4d4004c080106921db848002080dd8700192880280aefd8003604c6740006081eb750001e08018080161500fcf0c090728b50001e080078d003684801e5b9a5800de,
  0x8008a5166558803a1c5bdc005ca7149c0028080b8bd00014480183f76bc002a18a7b80086080040f0069c480060800b471eae10800c17c5e800062375d4001e080015bc84c108006080137b00128c80280803127001494802c4eace400460864d8f00009080020809e3b0006a4802a0ba668006c06fb8000166139bc003c08000952d5ea4801a047b88001603215400e608164a7000550825c31d778020c2121200516a20b5c006c0808a5f0006bc802ea2438000060264e40030095bd4006802fc54001009e25c00208cd8a4000c13463c003c2296b4001c08003590308f4800c080d94500051c801e054a980078080442901d8c8801e08021fb01ab8c801208011f500caf88002796b7c003402ea6401b617efe0003209d285900001c800c03ab6400760800bf51215a88056498d0c03a8,
  0x804337001a008016083648100042c80320823c9500017080040298f800181e3e880020afc2c8001c080080f21024080020a04e400242b45e40046111a9800780800013481908806208000df155a74805e75b62800780802eb100bad8804872871802ac08005570052e081d0080158f03d100801c0cffa800140249a000283eda500018080062f0077a08050454280002802a9300026080aec027c0c4f0c02f80ab44d300000c803208e1ecb000038800605e3ac003c1ce2a4003c0821bc0012080175d07e938800c080eadf00016080ba2c9aac000a08001852599c880780800e3b006798803c08001e7063ab08014080061700a3488016080006d08de4c8030080015d02970c8068082b6db0000ac803c080efc30025cc80be08a008100001880e60800abd058d1480100d4ae4001e080009503921080081c054000520810525000654800c0800f2903f20486ce,
  0x37826000280800b57608c70800c080d4890012a8807e0784ec00729f9f78008a69ecc4003c080371b06045c800608334000240800b5d205068801a0800a63008e1c80ca0800fbb093ed08026026174002a0814099002570805808001c10097e080660dca4c0044080006d020d14801e0f037000220b64240042080020b0273a880a2080017f080028d00d92d004e0800d4f038b0881686765d800aa08003c702f0e482ee08286930001b8810e1023a4010837e8cc003aa21b4800ce0802f050007ac815608028070062c08012081d8bd0014ec80160802ecd03def0808a080c6550002dc8014071edc000a0800b510142e08068080004708f630801646adcc001802805c00720800e9b1ecbd08012080169f0040ec8008b00bc4008e08000c108001393591c100124420bc0050080084102634480e8d064ac012010164c04c40801ba70ab97c800c08001cf026b9c805208018350127688014,
  0x800119080028301aaf100660802b970c824480540307ec0026aa48b00070080016f05133080120a5521700000c800c08000bf01ec8480180bef44009c0441e4001a08001b7530ea880167783a4002429f82c0002080010108002e3019fa1002a76a1d4007e0805035004750805e3e2104009208317c5000470808208000c103150c8104080029500a00481420bbda0038c0e7c2800220950a2b00000c803808048130042dc80160800049040c68800e22a69c0286080000b70cb008084196a280006080e2f3005034803e8b97f000181bbbc000c665cc44006a08006cd4f6c20808c106cb8002408248000100800293022560808c0d4698001208004270340fc800601b9e800b208013f3009cfc801408042b5003dc48046b77800000cabe83800268a4aec01ce0808baf00040083d8329b30037e04ee140012080003b0a95b0c0160804e190013bc8032,
  0x80e6150019c88032086e9f300006480346d3ee40002080f11b001bb8804264f064001c080016f22875c800e08156a7000a10805a08024d9000c4c800608030790113b080049becf8005c02e3f0038206a1c4006e0800b9b042af0801015fcf000f60a335e100000c824808071690022cc801608027af0006188020080b43d001d1880101d63280002080422f006acc807608ec2c3000018805608002a101d5cc80f40cbcf401740af6a400301d41a4003208002d7565088802e08000b505f7b4804408e998100001c805a587f20003c080db23000368800a04836c0024080296f0165fc8002227338004808139bd001318805a073714004208033c103ab40805a688d2400ae094e70006c08004cf00d0e88004123c30006c1b13f80344696df002260801ff30a64c480b608000e9b6a4b8804808169fd001c78804e9d2a4c00840807663000574803a1e22b00120,
  0xa7ce0002411bc2800120801ecb0011cc8048285c44000a08004552a3c3080b4080022d9bf988806208005171be41c802a08000531f7cf0801c08001df4114388066080580d003444802650000028c75f6c06008017a502c2c0839c0810ec50022b880d808016550058a88040080226701636880660417e4002a081fae3000468800208021c10062a4801001c494002608169cf0000f88028109698003e159064007809e5ac00e47dedb400c40803e810527f48036948570002046e47000340633d8002408002c500b8e0802a08034a50030fc8504080012502d45c800e0249680228085c280066080977f00e05c807e0800d210012b080040fa9f800f284f2bc00223a69e0003c08011ef033d68808670febc00769c2bb0001203d254002cba4ff40010029724001e087048000cbed34000365663c400680800233009cec8016,
  0x803805006214801008008f90e744480121f35c0007808003d7080040f017af100020804faf02959c800608001b100ab40803408882dd00004880600808819004e18802a1613f4005a17aed000f20812f17000484816e08051d300115081c81b57400204b22b1800b4835a90014a080134f217b0480228c3e98004e03a8b4004808001c10a991480ae08003c70055b080d29cf8f400060399c0006c0800295009a0880120800a75001eb4803c03ac14000e0800151011bf0801c023f88000c08005b300522080c2d92314002208004495901d8804e69cfe4002c044474001e01a58800040804193009d208060080a1870091e08008081875700155080c0082bcfd000950803c8e6f28010c5b9e000276082c89100006c80a27e2c70006002dc30001808043c7002220802608022910021048024080130d333be4805e0800853160a7081140804f3f0041b8818c15e5b001b8,
  0x802ed3003b7c807e0800f17096a08807e08075b900e70c81d423e2e401886fde64001c08026d5000684805c8d3bd4029e080079d020f88809e03074c005a080109300698881c8169958000c08003cb00ae10806c0808ba3000a48805e0804955035d6c80ba080277f009b88801e0f660c0038abbbdc00040801a89002394802408000c7014db4809221c118002825f4b8000201b064008805408400023701e0004003d56000740747e8030a08760270000848308081f951000074803a1a35e000082cd670006408002dd009a38801401aae0004612681c005a08000c5034da08012080e9d70038dc800c080178d1de23c8014080028d01d2f4800c0317e4000a08254c90011108060081ecbf00009080b408014210033788014080149f001b4080601673000058080517100f09080f80807f130038e080fc038c78009c09b29230000108052080214f01b9548044,
  0x803c4f024c78800e306854000c08000ef0800277027f4d000a0806193000c30800808006d92227408052080008b08001990283d5004e6f5280002c080088300221880f0080009508001b72016b902be046f9c004e5e7cb00042080063d033d1c80040f6fb40048080139d0031a480900d26240036080013d0ebe18805a08cc2e700002480660800287337758803008003fd00415880b462d3c0001e08d9b0b00002480de080555100049880aa381fc400d007baec004808004c100480c803808040b103802c80162a844800a808052db006f188032080510d002fbc801c080c145000fcc825408017630025fc81f8080beb10010e4834e0da918003a08004fd01256480082118bc0034091d640026c95f900012080a3a5004154802a08083ed00ffc8802a0391e40006030c5800528527440030045f54003c03a5cc00180806c8300687c802a082252b0011888036461f94000c08026cb0007bc8048,
  0x8060bb00235c81f60800d8d0d2d98802a0801d3900d71c802a07a13000080a19e0007008006bb04080080f60c6264003c082306b000f3c8020780e5400a2147898014eb5cca401264261b000920dcd7400100807d1d00060c801a131d98003a10a88c004208074e100114080b008008bf0037a08030080102b001300807e0c1fcc0012080022d012820816808005a7095d50806a0802b3100123c80ea08017a5000eb881be0813b1f00031c80b8081a70d0018b48066080051b00fbd0816e0b8efc00ae08078a1003d38824c08006b931422080020804c07002474805e02376000020800427021124804e172e800082384774001e080013d0fa44080020800095080009d0212150036099214b0000108042030fac00300800337009a8480060801e2f000c2080b808004070800515007771004a0802e5b00401c80a25641e8003a2927c4008412ea3c05240910b400040805bf10008c4805a,
  0x8021fb0014b4805208253490005e880140839803000080800a083c49d0000e481220858c8002a08029d70008e480400802051002d84802408000e301bd44801e02f1f000362cedc4001810dcac001e0800685554c5880203be558009408f5179000030801208000670232bc81800800305013f8c8006aaa96001107b2bc000302dad20003acb45dc000254df5800900853815000218804040ec480188080077913deb884c60861eb500008480482ab364001a08017d5005c088064080019108001bb0565e1001e08c67c003e08007c3002458803a01a8ec003e119218000a09d254003822ff9400700801c2700a80c80a4168a7c009002c3740046100001f7c31a0808620af64003c08e702f00001c802e08014b1005f408042ba9eac000e0803c1f021be080a69be3d4004419195c00b20802597012228800c080107b05103080563b60bc02d0,
  0x8005930378d480280c8fdc040ed021c8007808001190111a88002056a2c0004cdda540032208fe8008a025e940078080dd7d002a048082080227f001c8083c608aa6b700008480ae97e678004238d59400140802b4f007bbc8084080102502af94801241e0c00036080194524c65c801e76719800663a36fc004e096307f000010804e16772c001608053db008a78802aafaa840014080049300c7e4802408f1c4004683b968009802a128004e080319f000d3480160839abb0002a0800239b54c00280800d033ac43480143a8f640040080574d00039c80183fdee4001208000c708002ab0575d1000c0801bbf0764e8801e080011b08002c501b6b5003e183b80001805ea50028010623000c20835ed9000044844408060230030dc8072080051b03fb20800c01b9b800402797080038085939f00002880c6084b8c0006112cc000ba,
  0x71b8fc0012075198000c0802e0d002340800208037a9003a4c805a08004450518c880ae053c84007e08009a30d05b08012337844006a54d8a800a2080005308000b33505d5006e08012fd0020a8814e82ee4c000608000890294f08284023fd8007c0810747000330803808000c1080035b05e40101fe7de67c0096212548001c081a7010001208030080a3a9004740803cdb69d800120804ed70031a4809608023b1001e488024c640500042080007108004430a51a500366f98400252426dec000e382880003001e4600048080031d0067108084c43d18000402178000b60800dcd0024a480523bf43000b00802eeb00067080189c66e0007e091fec1000034816c13377c032aad3e080092080374f005644803c0800d8101af248034080108701a43c8096021f4800b6087ee4002e08003ad1116c0801a0839bb700005c801004b834001401ca0c0078,
  0x80355100aaac80b60804bb50005f0800c01b3f801ea0802ce3000984810e080eb39000138800608001d308c1fc804a080f1e7000268800608001df1a6df480349c129c000e08000a7017288806a39c2040032081b3ef00050080f408096cb000378800680910c01da080014b0101e880683f489801d8405fd802a00804e95003ee8803208041f900124c800a08023ad0cb3a080380804fdb00d0f0804205513c003c0804c55038474805a08035d501370080c4180000bbcfa4880c608025190a79c48098023104000c0a76240030080035b02533c801c080044900563480ba081f76f000138815008d3d8000808007512dcda8807c0800a6111df308048080020b00afe08006108204002008dcbb900007c80460437580050515c08002408005090312a080ae08326c00941eadac02c60800c258afd9083e2022464005648436000220804969011964800e443d400018076a50000a,
  0x824db7001024805a11b4c0001608006fb005ab480b608000c1031648801e08212a10010c481420812193000d6880a80801253003a3880c01dfa4800621446f40058080011501647c80621582a001da08044830008548412091a54700001880144d46a0001c080510d0019f880f808bbced000028803a6890c400b40804417051a5c806e081a1a900020081140802683011a38807c01fce00042080283100101480721ece580038086f7090001d88018badc88004008227c9000cd88012056acc003c38d9fc006e850a20001608550a300015c804e1f3c6800120800443921ec4807e08008a501090880264682440042080554f01c208802a55f67c00160801e0708d85880080815133002af88142347004038c0800a9702074c82020813adb0021d8815e01f27c000a8c7c1800720802e2d001f8c800e08002efc8f158801c0801091002490804408031910062c88028080096b03d278801e,
  0x800d7901b430801e080071f903b44802a0816237001900805e1c3b0c0056080092300f1b88052ce9cdc001a08b6dad000040807e068e04000408000592c9a6c81320687d802066e7adc03c019d0a402560801529001c20801e119694000e116a28006008004d500ab68809a0f12b4001e08d348000605d96c00620208580004080cbd5000fc0801253979c0054080020b01806c80861ed808000c08028db0014f0801e079cac003a0801c4f02c760801802adb00038080058f551980805a0801541012484800c08086b7002e7c80726f5110008857d14004c40776c8005815d5a800b414bb6000180800f67002bb0800202570c01320801da500174880f0080cf4d00011881860800d8d0a6234802208010a51ba608805408090170036f080240803d750033a8806280381c000c0800095080033704d27d004008296bd0004148072bf31d8001a,
  0x81d9c30002bc802808002ddcc3f6c802008032cf022a2c803a080001d0d9a5881680237a802340800805003a80816e6f43d4008a0812d8700099080d8080fe93000c608050080320900ca408022080bea900156c805c13f72c024c0800ab502097480240dbeb4000608013070068d8800408008c3161e50807208001df057cfc803e080c4cf0005f0815639ac7c0024021b0c005a0800b470841d88006092924500003480580832471000354805a457ae800560802c35018c44829e080059905601080d204533c003827221c00281a60dc00122a1c380012080586d0093e480680802e0d00077c804c08002c502a15c809e090e1fd0000208082080927500f3e480ae080673f001ec083ea065d6c00300585cc000c32c94c001a080fe4d004c408028082e4d50002d08002082588f00025480120812275000668807268f20c006a0801bd905127080140801d9f038d3880161e087c003c01dc4c001a,
  0x66687002ea7b106c02d00801a6b001eac807e12bc8000c608011e700154c800a080038f01d0a0806208003d701e1cc80280800e2f2ab46c802a08038c5001bd8800208033fd011d948022080078b189270801a0719cc00060f0050004608004c70048e4801403c2e4003a08000f106c94880060803a2700c6cc802408003cb1236e4805a08103ed0003c0802c038eb8006408000530460e080d80800d55003cf0806808004bd03c3a0801013b000002008016090029c082920801aad02e91480b6080136700223085b0080392f000450800617d7140056045da8001e03d48c003008176b3001604804c08017f3076194800e2c6888000c080007108000b36a4c3100220809e330024e4801205ddc8005a0800d030032ac803e077be800dc08011394ca0a080ce0823f3f00006481126d69e000148fbaf80090654c9801061cab74001e110490000e08012fd095c5c80781a5e2c0024,
  0x80289f077d848002080074fa922c0801c080310900de48805c0837769000050803c5ba7e802d013422801d8080003d08000d3097819011a0800e1718ee5c815008000ef062f34803e03e528004270e1ac000a080247d01b36080480800301094e30806e08003a1006d2480280802fab000b04800204a4a000840c0298002808ace170000488062080067906a204802a080033708004e1008b31001e02df94001e01d6080006061364000408008dd00348c8012d8e1c001f208d66c00487a5bb4044435022c028e080016701f398800e080121d0011b4800608016e5000e80806408004070657a8808ccb8e2000be14c0040038024ddc005a080011b01f00080240800097031498801e081b2e9000d8480481f006c0006080083300b420800a08502cd0001d48006080013d00edc0803208ebee500002c804c57c36c00aa08028c10115d082a617455c0028080164f02eb3c8054080042706ab24801e,
  0x80033d0113dc824207d908002832c65800b408008ad0110a08002080041b01b0948022080f2330051a880b41dc3700132108bdc00080425bc000ac926b8003e0c4b1c0016466140008c0805bf30066c880240800199012fa080846cb0380018080091d07aba880580800167023058802408000bf07c9b0809204bbe40006080009708003e508408100160d27ec00080713cc005e2a298800120800a57041e44801401daa40046080899500acb0822e08009232352e48318089cbbd00002482be08000df094848801a021afc005408017e100374c801e080195b0011f0802808000a702d24080600807507008e80801207c8b400920cddf8003c273040000410000135e2768802a37a2440018393c8400062d0f7800da103bd4005a3185c00018094431d000010801e09b14b900001c804608086b300cac8800c0802d4d00495080320924bdd0000348004,
  0x590f54006608000fb010f908112791b74001e04dd90006001ae5000aa080061f0800815002e7d000c0802cad004f7c80123cb360003a08052bb000624800608006c5012720806c0b0088005a080b6b1003fcc803808020a1007504803cc26eac00420807b9b0001d88054091b6850000408046080719500d68c81aa0800463033660808a199ecc06d8067af40060085d92300003c8012401d18005c445c00003c080e6f30004d8801e165bfc001808000c1080025103284d002401b6ac002a3ab680003a08000a7050eec80620a6688003c021f100048080bfb900014080180807295012590802801e240001408271d90003f880300804813000d78802e080077900b814803c08008e101119c80240a70340008059a14001c0801d750f84e4802a075180009e35848c00cc08015cd00117480b20c553800140301a0004e205954001224e1a00502,
  0x1bf72800600800eb900be88805208000bfd85cac80020cc9d000100800647891db0801ad71dfc006c27f11c00ee0809413000e88812208041c010608004b1d65198802a080fe2700204c808cdacf240046061140001e080b0690020c4801e09238e10000188012080b70d00320480320a72c0008eb44ecc03d4abddfc0036080085d084d708052080089b046974808a0805f110011b8808c279640014e4e33fc008c080d9f70004e480520803995002ce880060804ccd01ded4801844b29c0062081f3a90000b880a804b5c800040802f51001ad0802c08bfb4b000058800a08005114465bc8020080010102e2ac801c4447bc0084082b71700021c803e03bf68018c0800269080052f0076f101380800ef93ebde0802208000ad151e3c85761a2470006001ec90000602dc840018080025957cb94800208075a7006c70801e430094004e6246b8000440f4d0001a,
  0xfe934004a063c38003003f0b800d0080004303b088802a0802077011e8c807a08123650000e080640801633001008806c08001670273c0800c01d50800c8bc03c8016801c25800220800ce30b57648692080017b914560800a5833ec002aa3039800141ec11000280800097028f8080081df290003c6b7e9800ac0d40a001885665f0000408013872345e8802408002cf00dbc08018894e10000e25412c003a08000fb034080803c04d7d8000c080024b21fe70805a0800f4d001104808c080040700b444806c095d4400301c1104001e1332700054759cf802aa08058f9006aec800e034588002e11baf4001208001b1027ac8811604b2bc000476281c0012080009d065dc0800806b030019c080042541c598810a0800a630021dc80ac0800277006dec80120805281000f4881a60802e9d01e7948076149c70011c,
  0x5942400020801b05152d6880040644d0001808693c70000c0800e0f6ae4052860fac4000a08004d500a440808a0800a130094d4818e0b839001740886d1900002880ae0801cf3003bfc800a0823b7b0001c880422ec7dc003601c9680006047d24002a0810f3300067880246050a0003c068868005467920000260338240054725fcc00b408112a90020d4801e080044900dcb8803a08005b3087c54808a080051b423060800e0800107080011500e7c5004655f8a800180800d0f02710880022e895c0004020a84007e0e4c00004e02c0ac00242eeedc012c081da4d00008481260809b17007ae88248596df8029e0805b87000f24800808bd84b0000148022560988008603b75c0054081a95100020c803a04be10001408015b50023788046072ccc01800805b25000aa4800e0806b93000f20802a055eec00120805aef00bae88016,
  0x80069d002334802c080747b0008ec80340819e910000b4800e081895b0001788064080e1bf001980806008002390218408320080d387000280807008066470062a0808c0800ad90136b880de024ee4001c26efec001a607c6000060801bc508ed54800a05a84000500794e0009c0846f8d0001188028080640300ee98816208001e70c34a4804a080001dba7e4080a0026580002408144ad00010880f60800107022c2c8176149c20003c92ec88006003293800d00e1288002c0800607002570809c080a41d00050883cc6621a000760806e33001b9c803c033f3c00cc098c7b500000c807a1b4f7000d235920c00060800bf50148c0805851b1300024080009d0372d8802408004cd639480802c08008f9198448804608004fd0065dc8054080463d00abb4802408001513eb044812808d7ac008a078068008203bfdc000c020a6c00da0baed8009c9277c00022,
  0xc2c764031c0804021036f2480441286a4002e08046d3005ef8802603bb6c002a148cd8001c08001b766f600801a08004c70091cc802a0801f9d000e38801c0800923151a40802a02817c000c080ac61007e6c80441e418c000401c1dc00361fdd18002c13dd80008acbe60c00cc03228400a008004632c6094837a08001990800293019ae1007e024c5c00ac02a69c01b80800a3900281c812a0810ed900052880680e74d80004080037305655080183ca680005a080a5d900036c8014080025f08002dd0456d500760803d910153d88120ab18a800f60841ba50001448006080128f021480800811f450007c08008530077b88008197288003006aa48002432ecc0002e080368f000b7c807a1dd5f00006085a1df00023c801808163070002748060080019900aaa480d608009050b67a8812814342800f60800071028cfc82fe0be9b000320891f3f00008c8004,
  0x800bcf010e7c807c1191b4002a59e54802dc08004eb5b3f5082e208010e708c58c803238655800f412510000680a87900052085ca9500012c805c080e16d001d0c800a08006d30222c0803208006fb91bd048048661e04007e59c9f0009417830800140811357000e808064162dc8005c081c0c9000a008004133098006e0800b3f13dbdc801208291f10003f880300296a8039cc8e46000ee05351400660800f3100fdf881ee085a2d100007c807c0800065080009503fd8d00087189b4001610d508001408006bb06d4808012cd0ce4002801db14001e08000ef08001cf1b74710002155abc000c1322240006c5ad280040560718000608051470042cc807808014bd0111fc8012aaf1780032065d1c0010020034013e08026830179b8803009d8780426080010104406480260804b8501685080589857a00194a5837800a2,
  0x8000e5080013701b43900cc080109d0295b081380802e37000540812608395390002f4803e086d08b000028803008d2817000068804808011f501c3b880761a1c840066080a85f00c990803e03c16c0016080cb29005a48816203b54401be08007cd002a2880900806d7301e0888018081fe79000698814823944800480800e1d067968802408001010a4a3080200255d0001c08040a303931880920800329015dcc81f0080141b00ee5c80440819f7f0006748004d7606400020c826000180b6ed00024080994900c308800a08185e90017c480620821b5700035083e8080ba2b000d80818804325000361b1594004c08005cf06a95c80fe0801f510099b0804c08000f1080017521cbe9001804f0f80018030eb800562720440048080984100053c804e0800397c741e0800a080075120b31480f201ca48003c080045d156710805207689c011a0fc5280050080026b20ab78800608003a103085480c042f514000c,
  0x4030b0009208001330800199014b35000608003f5003c2080540e1b780052084d35100003c8036053f58000e0800281008f9c8018093cd4002e08008cbafe540802a0800be1666e1c8044082afaf00010c805a080187f000bf080d8081ebc900058080820860afd000054805608002837b92b0801e5af6f40112080580f0225908254080843b002ff88334080031d0996608036198ccc001e080289f01f8a880a8080118d378af880140800d790050c080422f4f74000c68ecdc0028080022d0800295006c85000e9cc1a8002208003fb007a7c800c07deec005c080ce7d00614c801208003297a8000800a7c65b400d21c9ff80020080b8270006c8800a0801c2b1178f480663f87d8017a0809eb300579c8050080359900130c80306291d400a813e77c0024090cad700003480040803bcb0673748060080046902f5d480080800fa10014d4806a08000490800067886c51001a05023c0004080305b000f0c80240256a40252,
  0x813339000154801602cd480026080d82f003b2480040252e400aa058df0006008004a30036b08106246564071405a1ec000e0949fd7000020800c082de2f00057880581e3468002a080376100ad3480021b50c0004e080041900d1748028080016f7bd4648062090db2b00001080640801b7f00b718802c0800449024eb0800c08007b52dafe880280801073069a688054080043f0034e0801e0800373126f6c804a080149907cc70808e080c4b70013a4800801e4dc000a100a1000260b9e24002208009050c3fc0800e3a52cc000608025d905de688006080082934de24801c09561c0096080059900283884820f4c3c00240801d3509e48c82d41f527c005c04d41400400801bc51a8c44801e773c40000e0812b6b0032bc8030284254002a0427300012025a6c00120800eed00cb6880540800b1b00e4808006081e1990003c480402d6abc00ba08773bd0001808018,
  0x2cf4dc05d0080217304b8ec800616ed580006080010d080037107378d001c08983290000e48024505fec00360802a5f0012f0801ad4ec24006a08991e1000018801883923800200a8e080078080e25b000488800a08031090004ec80180802519044424805608063801ba08070910003e4813e082d7730000788012098460700000c800e044918001c080274d00339080140800649015748804e07a2ac002a080024146e99880d00800871025cf8805a08001af0c351c81c8355fec00bc0bbb0400824a38680048224bc8031e0839e5f0000e480240a1060500000c800201b76000120801e2f000964802a0800d1300a258805208001c109753c8014080011503b2c4802a08019db0c440880220800a61004df48068639ddc000c080df01000b8c8042033428000c48f8c0004808165b9000c10801e11cce400309d214c000c0809535009e24804e62c7e000120806d7f00080c803c,
  0x80016108002f901fda9001202c9d400a8982bd400f06b930c000a080157d0042f0802a080316100af8c803e147c40003408ee0790000188012080084105997c800c080715d0049a4801808015f70021cc80020800d0f0016a8800c0800c5b4b13d080100800cb3008a90805c084a41900020880341cab50000c081b5c500112880722c729400661146a803240800641129780810a020bfc049c3de4ec0062afa1b0000602cc2400600800029203bf4800428b63c003008247ab001074800609411db000030802c0800655178eb8801cb89f2000202025a00048052ed00024080103d013c18800c080128f00c590802e08421430001ec803605cd18003e03b3ec010e080317f002e7080400802273003a50801a965e54003c0807e7900146c80ba0804109036fb0800a0268a4003e0809c2f0057a080ca69d8240038addcac00e8080214101c254806610104001d6,
  0x810b13000318805c19de7002100801bbf003f50812a0805d05005d84809e080336b0071808040080b5ab004500801e0801e170010bc806c08149e100102c8014080030508004c700d445007804fe3400467d00280008341a88002a0800b6f139124801c0804a1d000f54802a032d480030080486d00190880fc080025741eb00802c080720700eb58807601ca9400f802a47c00de0e00f0030004f330026a0e84d400060f4030001802c3000082092814008c08029ed0025ac80dc44fea400020800a210d8ec88016080db6b002c7c805a080059300d6c8803808005950779f88040a48cc8001e08270eb0003248014080078d0052ac8046080202d0010388006391fbc005c53fe1c0022080071f07d160803008011a510cb0080120810217000b048018166884004a080035f0070d880420850d7700038c817809fdbc036e29d8c8009c0f8710024033e050000c,
  0x6c6f2c00460801273008c1080680800de70026e08052083677b00011480265c32f0000c03cc8800041796d0002a0a3c14004a537388001804c62800342c32b0004e3a653c001a6d474000181f7ad0006a080096b004cec8036197130005410000e31f5e5881020801f1b09b424810e0800bf525a508837408004cf0036e0807808008e1001a5081a83a45e0010a04265c014e08001611bad7080480814731000d2080620c2924002e0800115068280800e0802ba3002504805a084547b0002b0801e08009892c146c8022086b23f000090801e08162ef000bdc8014080046906e96c80580802e0100f21c80024a5a7800766d1ab4008077b7740022295fc80038080a585000178803619e2e400b408000fb04640c800a080011b0129908182080f7e70006dc842a083929b000408801408b87000580801607119a6080083a8c700018025460001c,
  0x807e29000da0801808089630002f0802818ab60005c081e79300045880d80860e830001b8814208026f5005acc8516b504e8001e087e3d100015c801a03fbd8004848e858003c0805a4d000950801e08a5647000044801e080029500780880be0800b6f07b99c80980b645c001c0800dd300b9c4801e0803401006ee88012080473900477c807a08012af2f542080c6030afc000c047864001008026ad0264fc801a088b9ff000038805884d7280038080a5dd0010e88034063420000e08004bd02363c8018066eec0016034698000208013f300d7ec8006080146f062ac88024080006b08000b30a0a31005e7dec5c003608784db0000a88038b46728003c080352d00f940801e8576b40082080013307dd0085660864bfb0001cc8258080f93100247c8018082694d0000c4801c08007eb01aae480300800c3102216480300804a0f0027cc803e08005ab7aa3a0800a98c04c000c0801ff31393d481c20800a7f03a290801a,
  0x1dccf8002e080130d065b2c803608116c30026d0804ebc4e040020080023901e8e4804e080044900b15880960800f67471544802a9d49f8005a08024dd00ad6c8028080e1b500027c80e6080b069000998803c0812f490004d08106080215900134480180808fd50009cc801a0374c0000a080002908e194801a027bc8004e091bf810000348070080007f03519c808c155f5401a2cfca20000c788ef800260ad11c0046080003d041010804a64fb6400a208016c30154a8850408052c701ad5081540a81680048080357b00e718803208b84f9000014800a080010d050be080441314e800065bfb7c002808000ef1b82ec8006080050308005d5004dd1005a08013eb001a7c800e50ab20003a7568ac001e080042d26a5d0801a827a7c00cc06f1540028104f4c00080201d4009a08017bf0088b080bc080022d01ed28806a60b9dc001e06f37801c81561c8002c,
  0x800617014f8c807203ccc800b4080c71b0082108006080d4810001f480180801421033eec802891047c007801e024002401e0b4002a2643d802fa094a3d1000024854c256c8c013e08001df080026906a111000608000950e1aec804a0d067000ac09ce2800360802c5700180c80540805e2b00ecdc807809552c0018484a4c002008002dd02ec648006068768001e01976c001e08000970631a08048036610000a4c9d0400380801319006c64801e050ad000180918e000840800101191de8804e084abdb000044801e0804f7b00038080d263134c013e0818ed70000a08022080a141005b148146089cb000fc080608500cbc8800608007e119171c8022080c2a70001c881400805f33002398800a11c36400620805a2f0032f0803c4d7b7802380fb80802780806e9f00d5988064079d1000e4059f58002a08001a32193b4801e2d3a980020,
  0xdfbf0001807dca0001e29637c000202b5a0001e099824001002c7cc003608118e500379880c20d040c00780805b870004cc808e7b41e800bc69dbd00018047ce00070d04c40001208001a508af9c806c080afc000c0c9bf400aa13a9a800640800be100a3508048022680000e0816ed900019480180800c950034648064453c3c001e1294b0005a0e5854007a08028c1000d28804c056310005c09d815f000008803408008cb00351080e04463b0002e6f636c008c97c6fc0030083834500007c879208000a7047ba8803a2e3e3c002a8b3710006c0800371929dd880320819c1f0002fc803c080312d004cac80660800b8d010db08022305ba40006a4bc80005c2741f8003a080229f00ec7c800c080089f01ecb4802608013ed0027b0800a29fe14000c080127d0c82d4804208069df000e408002,
  0x5d963c0398042d8402bc0e6e44021802adcc000408003b300de3c80188659ec0066213d08002608000a7037594801009dbbd300000c80681c9874006c0804d050401b4800a06ccf0000202350c0060a82bb4001608001f703c3c080480803a6d00e910812008045bb0004b0800c603be8001a0800089037f9c80a2080f359000320802a1727ec001e89b310002807398001200800097758dc0804408016b5072f288048340e680064081032b0023a0801803d1700036080024105a1748002042f40003404a98801160828b8f0006a4803016dd4c00100d251c00600802e5708d1bc8032080037102028880a208026d5000bbc80d80cc98c01ce080fd31002008835a17ec3c003408000bf08001370281f5001208000b301d298801808043c70230b8807808062ad0023b880a8380dd800a80580680018a73688008c5695100010,
  0x98f50009a0801c8b00d5b486445413dc0030080451300d37c80840800bdd001eac8010080f0d90025a4808402f36401580e8114001208006cd002330805208717890000548006080006d9cea0080080842ab100007080040350b8005abb4cdc001e0801ad501a2c880660800ad900c9b480081ac1ac00460801b7315567080620800c110a9114803403435c006e1306880024036ac00064080044305da38805417307003c808095ad000640803c081a9a700020883960807fcf00021480100806439012b7c802608002e300d150803c0800fa7001f78801e2ca0ac00063d5a300046020244003c6fd7dc0060080af33003e6480b4090084002c08003e50c805c8022041e680006052254004208009234fcc08806c08043af003cc0809e080188f011044805808001a3011c04805675de080076184cd4007a0804ce101503881480800b8d016218802a08005bf01eeac8018,
  0x754f400046080085d001cd480306bb464002a08002dd11ee00800817a530003c0806c59017df8801008027b9024fa88056045254003008000df052dcc805a044558005a714614004c080021d01efe480680800d8d0021bc808843e30c009011f994000208023270010b8805208008f9004e24800c08038470006e480360800bdd0380a0819a0820f4025c199d6400081428140004131bec008608001cd00ba1083e2080bd6100171c8296080159b002060805e0a941c005040a64400222536800002080e1350002148042090c22f000028800a1e48e400126ca2c000200abb8000048e4b68001a0e92dc00720800e71002aa08046088db0500006c8030091b84003c0da58c0030089738500003c81400806695003c6480220801e17014fb8803208001cd0131d480063fbdf8000a0805a7f00092480260e0e780040026388005c,
  0x8024190012c883b40800a3d01d0b080ac08031190276188012080546d00b0f480440806c91000434802208002870a4238800639075c0078080a5c100015c800e0278f000303393700004023e0800540f0cc000200f8c00001e08055fd0004c4801c08018350142d480ec7d322401e60800c25022da8812639990401720802905091698806808069c5004d9880161121dc0216080038f005010815e080019117209480ee0803749001998801a19907c002e3d8888001e53db34001e0803bad009f9080360806c1900c6cc80981d1dac0048080074b00c22c806062425c00340800509015edc802a0804ac502c2f88006080118d00ca8c80023c5ca8002a029ce4006c080a02100026c810c080095974a1a48042080035510767083bc3af1d804541e7d10007808000430acc20802008021dd0024e08048080715d004ed0800a646ddc0012081d6b7000078808608010f30cb5948006,
  0x811cdb000244829e0804d59001d10817008004430089508018080064d00df4080a20800e59003274809608055d9005cb0837e0812fb30005d4800a8ca9c0001826fb500012080001d3081e4808a08082c7000378800c080052f0209408018030990004a0fc87400160802fd1025710800e77d4c4001c08010a50091bc803e2ace00005808007d310d4f0803c0800c95008aa8801402e070002ead74d4000e08bc48008a08006230067848078090948f00001483dc080362300059480ae0712e00092081895500031c803c08051df01f51c8052080006b0800551030661009e0800cb501f0248034080060700f12c80d2080011b2fb1888012080100f27906c8078966834000e032f180006080bd8b0066ac80160d4490004402fbd800340800d0f041dc08050080158f002c60807202c5dc00307d941c003a080007f42d5d880780caff800540806c05006210809e088c4c0058a3dd2401a6,
  0x80f4bd004a4c82a8170fd40012080ab4d00061080400800dc70121508084080d1d7000678803629eca400020800aa901e0c8800c0b4400000a48216c00022166880028041358000e0800f07014dc4808202e0f80014080017f08004fd00e631003416d6b800c6080281f0008f4805609c0500018a4198000603676400036027f440006089704b000068804e02eef400480800b2d017894805e08077350003608024085ab5d000048801e1ff58400b01b14bc00e40633c4019c0825f6d000bf480c6029730034e0800c073a1154801813cddc007203054000260572ec000c080d17d0031e4801e08019970012e0801e0fc4b4000608002a501c16880340812e870002d08048080017f00a0e0806e06667c002801c08c001a0de10000060800f67014dbc80300809c2300b17480780ba5fc0078d2de14001677aac801be,
  0x65a33c001e080012508004cd033df9000c080038f0c44a080aa982c54004016a1b400187972a400060800d133026d0803c08013af009bb8805008003351a9c68800a098f86f00000c805aa1bc5000960341c400ea185eb002b8080c7570006008026080b7d10001e4802408067190002b4809c042cbc001e64f4a8002802b878001a08036af00080c803019cccc003608035e7037238800a0e2344002608018df001888805208040eb00da4c83980800e4b00938c820a99e7a0001817b030000a080036d06771c804208005c900a548804208038e30034bc80080867a59000034804008000715bbb1c80484c9e84001a080041b0152c0800a080003d08000c52e820500840802f270015b48012051180003c08100a3000348806e05c29c004608015911f2660800e28753400ae08098b1008c18802a15636400fa0800be91e4920806e0802bf300094c807275d2e000dc080109300f2b884f2,
  0x800a610455f08048089900001008008cb0385e080f008000e5080071f00ff01000e0800a5720a0ec8036302be80006080010d21b30c80460806343001620807208e5a09000024803208ac0801e408006a1006cf0806c08078d300a2a880ea0829b19000204815c08001e70094ec82640800eef0012b480b4081ca0b00153c801a080f661000b18809008027370011488030080147100bf78800a0a1bd4005c027fa4003c08009ef1ca9a480d809199a1000014804e0800905060f98800602b7ec0078080023301a41c8010080003d2458ec809608019c70426308044080230b0031e88010080183b003d3880445da88000100801c1300bbe0808638506c000a083b01b000240809c02ec08015e0801f6700239c81860dba4001f80800511035290829e01a844000c08008a501329c804e07b1e0007408002f52e4a68806608002b301142c80120804c57004e688022079704009e080035508005ad0042b90090083f3af0001a8801c13b810007e,
  0x8753400bc0800e7d002c8c810e1913a800a8080469d00129880048fa7b0001a8d4ba40124080326f0040a48014080042d02536c803402430c001a02f71000a0080481901a8b0802a080021d14deac80120aec1800304d8158000c08001cdad1600800c08037df0023e8809e080bdef000c4480542c741c010c20c964018206ad4804b41618800002080071f8501a4807c08001c9790584809c0800101148c2c800608004b10648c0803c0800653d36008803008000a307b34880360e763c0074080544100654480a0080618b001b9c802a08005db03228080140800097080013d241eb900d22356cc001817399c0012080010f08001c901c0a1002e0ac19c700000c802406699c00e0080360500b3b4800c08217f10011e482a0080526d00c8e4828807367c00360800be9028b38800408007570020a08002080276b00ea74805e0800bcb07cb6081141787e8008008001af04cd9880100803701000fd88044,
  0x800095120438802408000bf0e8fb0805608060df0008a4805a08008ef04b2f08378108ee0028216726400100807f4b001914802a08000473bf418801a080185501abdc80a008013ff007af4800c080001308003b925029d406c5bf3a400c8063554018a08545bd00012081e00d55a0003255ea54001208101110003e88022830a9c00540813ecb0002ac805c08043f100231480ee079b4800420800185015f6c8006080e07100133880660800e2104a6f4801e080047f02460080304b8ca0003008178bb0002408020081100000c861ea80048080033d03620880300804bbb0004b8804e06efb401d85d9cfc01e008004c70069fc800219c2b8002e084b95f0000b480540804ee90005f4800832edd4002a08012bf02b180801e0800ceb3bf9e48010080157d000d5c81ca1d729000b40335a80196067dc4008665b1900108080139f0930a0810208017270073dc800a08002e301c6388036,
  0x80078d0058bc815c3daebc0020313f24000a0a36f800500cd32800062a6ee4001e07369001a40821c4f0003e883180800a81002f78802a08472af0002148010061314000201eac0006c08001c908002cf00c3c900280804e3d002328800c118080005a3197f4004e080188f14e290805026d8b002884a6980003c95a9680100035bc8001808004b1101b3880c20876141000044809c069284004804345400520808f990085388006638c94001a080358d01ab8880be529e54006008006790068c4801ec94050004e0421140066046cf801c208170710017ac81d6344f6801e408024cd00309081fa4a180c001e08002b300596080160305f4001a0c0ec00024080156b014558802883e6f8003601e4a4001e05f100006e08ab46d00001c807c06fa14000608055e70040e08050080013d08002dd062a810004,
  0x800e8f240bf4800602dc4800569a20f40076c5838000b60800b15065a04834203a310006c08003fb39c428802e081ccc700009c80d408029750a25e480160803599005dd880600803ec90186a880541480e00032d1dc14001cbc3874003c0804787001914805008061ff00a21c80160d1ac000aac9547c001c0800a9fab8574803c08000f10f9c54803208003d75d4148805a7e1c4c00a0080158301593c804a44f9b000c60800985065d0480280dfc5c022e080003521220880026f3bd4004808001b1205eac80280800b1b050f7c805408020890af68c80aa10ae5801900834b310004c8832a0801a7d000fe4806627c5b8008070c1a8002408011450087b0804c080007f064758800210000291c4ad4800a080142f19ec008014080e7df000e788070247ff801f24261ec000c08001a300a374806208003734ff8c8802408045f700071080060a1974005a0266900046,
  0x6565c000a08002c52196a88054568fe00012083e0330001a4805003d07c004804abac002e08009a900c87080ea6a416c01820560f800cc083b4b30003808204088c0cf00008880a00800071080015b072bb9000c08018070014a080c00800125013f20802008a385b0000208120b3792000460882bfb00002482cc0800a49010e5c80460801cf901953080360804ad50033248008ce21ec009a080003505724080800802e1f00d6c08028790b9000300800259080025f02ad51000e080756b0035bc804c0812ef50004748020083c31d0002a4801c18f27c0018446a0c0018080074b00399c804808010a502394c838408032c9095b1481c2080085f0029b88036408dec001a0801b4100525880280804cf3000348801e019cbc004408003b307120c800a02976000140813df9002d688078080af2b0003288054080008931c8e0806c08086f5000ed8800c39f1f0016e0800d0315b87c822808000fb067f848072080018d008ea0805e,
  0x8007cf051750800265543c001e08004eb1c2d708054028768005e08018711a6664804201cc9800ce081b1f300017c80360e59a000c685042c001245353006ae080016708002810298c50022045b10003606af7400567295d8000a080008308000ad03a62d00060813a2d00025880320803f5900c224801c981654009662a210003e571714008e0800f670cce2880060800bcf002b14800691d2e000180802c17006c30806e080023b05a9bc8040706ac40026080164f0014c8805e1c6194004a08001a500be18818a0aeda4010488c67c00be424c20000808040210007d0804836f7c0000a080084100365480300624e4001e08021d7000a50801e0800e2f0fba548014080440b0016e48084030de4013c080246b0138cc833e080033b0069b0823213e1740014094ee73000014801e1bfb48002a0810b7d0005e4802442268c005e0374d0001a,
  0x9f0d9c0084648cec03820828bcd000dc881fa0807dd500030480340ea2f4001281925800fe080082900bfec80b208004bd5eb52880d203f78c004a0800209029d80800a08cdad1000054803605c100006808029a70062b080160800c9d0020ac80383f92ec00520805e8b00183080142af178004807f9a80018b2d2780042d2fa0c00dc080066501c5548012183fd8003808046010157888024080038f00d910800a080085d96522c806c08000470379bc80501d23dc00e842c65401b86a58fc029808034af000d4483c6080f06b005598802c080037728bcb0801e04486c00b804c764000c0801e49004e3c80381cc654002a080018d014b88803408024af0006608072a51c14003e1a8240004608009ad0099848068080b8b70001e48004080392504839c805c2a0a1c00180800ab50967dc80240800b230099ac8070080022315680480060800b9b0027c08078,
  0x80048b05b99c801009cedc007a035e78026823218801581e26d80244d8921001a00800a6f74f0b0801e3cd9f400640812d73002f4c801e080f0f7001e9080b027be7000ae0413ec001e0a80280004d37c70003c08002871a8248802010f028004608012af01ab7480140800d1f015d0c801e224ff80022021edc005049a7ec006008306fd0008ec80c40802d6500f3fc8002084d5910002d8803495a630001419a108003a080052f0092dc802608017ff10a888807606558c0038080624b0154fc842010313c022608066b9005820828e0c4e8400306f1b240024080016702f55c802c306d5400480ad1dc00460e9928001e081a0e70000cc801a080116f0020088052080074fd4412c802002986c005408038e3003be48006ca10600004304c6800428bd244006208000bf3379908030080004f78acd08066,
  0x800515047c9c804c080005305801480620800265237050801c0322f8004e09015c001808020e712ffb4800c16e15c008c080403f0296ec802890816c008c08001e700c0f4803a080015d00c2408042533184008c08009a9aa8f9c80660809a5700d77880760800593003b348014080023901b41c80060801639002d38803a082358b000084806001e084001e386fb8002a0806d9900038481160c56d804f609435c011a080491f01c548803202330c00340e7894006c0801777006c8481c2080006514dc00804425aee800426e526400640802ccb00d6448012031db8005008019b5000d58802e080132d012c9c805c0800f31006964801c080010f00e7e4803208017e9000f58800c2a1a20000c081a5800b470d4a000100801e17001200801e0c990c000e0818eb7000098805205072400e010898c00529cbb20000e080155f01ec14801c084f9010000548020,
  0x80006b08000e3032731008c0802353000c08824c3b20a002820806d250115e4803c65471c001648c4c8007e01e0240006427b900026082a7f7000964811808023f3055d0480d80a8f27f00000c80020801669027880805e08000a3080044901995d000e4daa88000c01cd90000a082e97500065480080800653009694800a082b6db0001f880c0080003d0de37881560800071046cd481a6080e7610002e0800a08001cd0095f4813408818c00d04c48d400689009bc00fa0801af3000900802c03bcd8000a0800f07006f3c80a42fe5c4010008419e300005481500800061041a54802c734b9400429472f0004609311400061731a80030080025147cf588032089dc7300009480a2080102b0505f08012080024b00ab1c852245de8800280802669026f8880ec080e33b002860802408a0ccf00005880280800fd3006918805408004a30064208090080004f2291408026080068359707c8034433e0c00b0,
  0x8021730462cc802a080262700d8488050033778001c0826f8100024082ae0d209400a613a298018c1d1f0001ec0800c25027af880f20807e730003c480d20456e0004008000df7883a08002036d1c0070081447700027c80260893f0003c0800d1f029018808a24b44c0004acc974006c7f41e400b6080003508001f312e309012408052ab0007b080fe0801b4100ae0480280802a010153fc803c080014b080025f013dad0122080d6ed0006888052080055d506d2480aa2a08f0003c36e188003a5def64004868dbac008c08026d500175c81cc08012b91cde8c834a0803d2d0175d0802808003a1c6414080145531a8003a08000f10617c4802c2131ac001814afec000653d8f0022e0235cc004cbe33bc000e08001af00878080120802ec100d214804658da90009e0800f0d019a44801e0800557247f58800a0a2e640072080002f251be08042080587b001f748066,
  0x16bc98001e080109302443480b80800cf70049bc8060bc4ad400b01058840148b5923c01a60822dcf0005c081840908e8001202bee4007a0801d9f0c362080a202af7c013c080065b4adfe482000c340c01f2080059384418080041abdb8003c08000670f5700801a2b703c000c0f90bc003a08001fd708b40804808002ef0156908002080562f000484808208003593c44b8805a1e1ecc007405083400f0080406d016684837808001b70094b4801e080059f21680080040996c3f000018801e080161b009384802a08a8a9700001880300809095007f6880380538a80082138ce4001e10000432c07a88042084817b00020481c808005990117248062082ebe300008081860800b2300e2b4809a08003b90438c080aa1d2594004e0800641013d30803a080157d003fe48042be9f980060081b5570018d8803c01b120006e080152502380c80540c18073000004802e0800c2f518c40802a,
  0x8002d7900b2085d0080819d006640800a08000ef023bec803c0207b4001e08044ab002298803005485800480800ec31ed758802a0874a40054080526d000d748038082dcf70000c4805a0c0db8003002af680076d88f4c005c3b2ce4001e0803ee10060e880100803071012d088032080c25d00289c8070034d640066019e18000c08000711aa4e08024080115f32a16880506dc1f8000a08003a10dc62c80625c87e00004080033500c0d8802ac1bb34002609de41d000008801283269c001c08ab04000c080043f8830ec80140800f170050b4800c0c03ac021a3804f002d2080166f09a9cc83cc0800fe90023bc800a080c02f00a740803213e9dc013208002bd080045d0058e900580fc4f8002c01bb50000608035ef00063480483c7a4400520333300014db1d78008e08000bf080020901be650042080990d000348803c03dd1000183df440002c,
  0x800b47030dd4802a0800151018450809c08049730045d8809029bc080036038f340006088c80001227d734000208263d700009880e40aea30001c080060d07ea6880c0097c437000018803c0800175020460850a07ded401e6b45880000608029e90059dc804e3bb2180044552e90003c0819d170000c8800c080521b002140805201de74001a250d78009608ed527000014804e9a8ce0004808021e5000730800c516ce8001e0802f6f012724801208030a3008188805a02086400a808198af0004dc80600800269217b7480240812a8500026c800a0806475004b78800205cc2c001c08002bd08002d700a105004408018770029e480344bb694017a080329f01ba98804808006230e5998805c0266f00096080184901ef7c8012080006b1bb0c0802aaa8fe400305b1044004808001190800283038e55000c08011d701055c8006027628001e22a5240078083b45500008c8126,
  0x12fdc8002c084700003417d3d80018080169f002b0880320800fbb000ebc805a080597500089080cc0a8aa8003616d2540046037d40007a01f264001e1eead0001012cff0002a08004b12204948002080876b0005d8806c0800e753e804080840801541006ff8804208469e50001548048c63a3c0006080016103b9d8800a17480400981be1bc004e031288001608000832f844c803602fd6000360827e8d0004bc807a16abc001fe08a0f630000dc82ac6555ec023a08362ff0000588004cf7cb0002c0803ae5000728808806e748000e40619c0048023f74002e0b4000004e080162500429c803608009f5006d0881821755940018399cc4000a08000ef08006ad01359100060814009002c948038061ccc0088090aec006c0360e4000608007b507a7c080080800dd5001d908016312f0c000e03d7d80022,
  0x38ea540040081de55000864800c0808da7000d5c8026082097500042880043675f00008080142f0127a080040b4dc8001a0805c89003a84801808008710041548006080009d080033b02fdc900a805a8a800ac0801a3504704080f20800d6904b01c800608004190036d080400fd470003e05e86408442b643400bc2131b4003c080d2c70001dc800a0805a7f02a8b88024082ede9000300801a09ca7c00181527f4001c03540c0066080575f007a28802c080049d015ac080220801df901b72c8030080010d0800251095ed5002c0b473c006008a7ed50000dc80522150a0002608136fd00193c8064080010f021ffc805c67da94000a084a77d00030080240800a570f3f1880c008000e90163c8803c0998400002080078b03812c80d245c458020808002cf06838885dc0382b0009c02b66800020b6a9400120604100006080009d0d0eac800a464c1000380804e8500b7208004,
  0x80006b061698803608004e109573c80900d6c8c005408166a3000fe4801e0286f800500802a8900f5a880dc191160045847c5d00042b11ad400d0073dc4003808016f7002aec804e0819b6b000880801e0814cfb0004cc801c01ad9c0020289abc00821b0c18000617f6dc004a08039fb01530880dc099d5002c6b5ddec004808009710020d480100800a8b03d4dc801803bb5c0032571ba0001c08039eb03673880200a914800425e0394004e40a6a8005e0809fe5000a2c805a080177b08d5e880140800f1700ba1080060803e63001354801e080392f0020688024080013303da20800a08129b50005f4807e080017b009e708012080413b0066b4805a08000ad080020b11b8790018049938008a0801e4f001be480440800c111a20b485b0226d6400f6166b6003d20804d9b016ca4801482f504002220a8700060080e6b700015080140e9d080006,
  0x40da6000387f2e30007e0800e71020a1c82fa024380010c0800a670017e88062080004308005c904a48d001081609c002c080187d0020fc80100200f400184fb90c002a020328003643fc5c001209d89f30000188254d8b750002e080013d08f694809c08011f53a9cec800eb3b36000240809f910051b8807808003fd0059d8806c08005ad00cef0814e0f621c0020080694f0183a48036214e38002805b5d8005a06210c007e0800b2304dd4880420802a7300396c800e080042d007b2880d8080a3d500a7a8802a0805fe7000e848082be71600014bdc77805fa0ae5fc0084080fe8f0001fc8004080112702b1f4800c2f333400de080098f0baba0801e0800059039474802008a5c4d00007c804208000471621a080f00800d8d0c3140806608026dd000d9c8016089ef830000a8809c03cc3000260806e89000aac802208009f7cd17008024080010f08006b9010fc9003e0800f95013574800a,
  0x9d70080054080083301e4c0800608021dd00844c803608004fd008ab8808408014e3001b40809a5ab04c039c063264006c08018350a05b4806208009f77cbf0880360288c400060800eed187dc0800a3789cc0014080016f357e8c803c08016090274e4800a080a9430010f8802c08002c56476e080a8080648d0085708028080292301e780834a98d044000605656000220805135008ed4805c08274c9000b8c8042b7cbe000168b602c00301bcdbc002cb2188400360800c95003530806408004630089888024080136d00630080080772f00006149ef40048080640301070c80f0681f8c03c0080509f02024c802208001bb401b50800e1f22d40004080114502d5f4802a0807d8f000a98804a296d2c002a031330000a1e747c005004ccfc008208002510061f8808a1016c40038312bec001c0802f11000684802a4b53580036029cf4001e,
  0x8f923c006003549400720800c7706e7e8801008005950153d8806c24ac5000841c1ad803600217680168143ad8002c0f11000034494328004a17d50c000aca0590001e08072950011c480560801871002878804608000976aea8c8062081ba15001ca8807008009590599e8808408003fb0041d08062d2489400d608005ad1aa42080f6080391d00102c807807856400d401c9f40012080affd000668803615b54c0018774c1c00ae08061090004c080300800b2300212080e808079ab0080d08042975e940020bc29c400a808032a7026dac802a0804e3700237882c808010513f02b88222080139102823c800208005e73f38b0805a0817c1700017c807808005ad324d948016080adf5002880805c3538b80018077848000420037000d2080c2110052ec8024082fac70000548038080048b010e44807208012bf010a50800c081889f000118804608000352d2cc48062,
  0x1a92c8004202d024000608115190029b8802c0800595005c5080601a3e7000280869bb70001e080720800cf1002844801a0802f410043a88040028c9800247ff08000200800f290fa4c0801e0801b7f00202c805a1e1370005828c260000c01d388002408eec0004a1225ac0048a8053c001c082ccc900008480aa02c7d003fc043268005808000b30205f883c808002ab0911d88006080c88d00013c806c08010930f88b480a8081048900170c8016080015b08003b90140e900b60800a810c40fc8004aee2bc0018080017f05d0b48062080109103d630801c0800ae703cbe880421916ac00142b885c0010090a54900003c805408004552dfb4c8038080160700f424804008005bf26d78c805408154f100027c8048239cf400020800a990df02880ba08018a700b43483242495ec000c080497300f1ac803008defc002a080011536f430801c17daf80078537318003e,
  0x80042d07955480a278b1d8002a080493d000e0480560800c31002828803c0802f290018b080b851bfa000125d120c004e08000e90c31e080021c4534001e0800287c93f20801c0800443285ca886d4d502c000d806a190000615007c003c0f05140034081854d001d64811032d83c00d2032c2000400802239000ba08084081e19900007880020846d710002248034080012502a98480680800347004b1c802e0800653009b40804e08123230002048002c6cc20001c14fdd8001a080013905a214808e080862f010d88803c08006410050a08050080135d006e00803c02e56800e40b2640002a0464ec00828300b80002217b94029a17c45005ca08007510954ac8004261e7c00121ff4100024081a3b10000a8803608000d302fe7480240801edd0e4e64800c0801fff00b78480549ac494001e080059985ccc88042080057700ce04800e08194570022e88040,
  0xa2f78000eb3a784002805d744001e08010af007b9080740801231157be88112080026b00bab480181b8814003c08005bf019e6c84160a9e50009093f3b0012c028cd8002a04cd54003608003f5040e5880280d3638001e0800d4f0700d480a44e513400d26000002cd5b26c05a037b7400a6bda20000b608004090988dc80340f11c4002022f82c001867ddd4000acfe718008401c7a0000208001f703331480160800f25000f9080cc080004903a6c8800602739c009e733550000c1390b800100800a97002c88800c08003a908acc08122080029504f3b480be0800bcb03a0808128080172301613084d408000ef080033b02bf1901300800d3f0010f8801a02b36400184dc87c008808000c7024ccc8008081dcad000a24807608002ab0052f880e424141000a408196430018c880580814f530016f8802667973c00067a67e0006a,
  0xd37e800660af4ac00021f22d800720e7a6401500ccfd4001c3c18cc0006080534100141080420801607148dc4802c0813e970003148022080d45f002a90803e0800745d8508c803608b6e73000038802208bfa4007e420d680036080006d088d04801a082e96d0000f88004842ac0013e030ffc0062080008907f000800c0802a4f00e6c8801e0800b7b41c31480160cd9800030080019108001cf02c6a10020bfae2000460800af301b66c803c080063d0c10ec804e08001d319b540807a4d23c402220802627005f9885040f920000463c4a1c004e026d180002080b2b700018480169004c80012080040f00a14c8008080050901f14480121f9d900010080ac15001ad080060803dc9002634804e265fc8001a0800eef005cfc802e08028bd015b58808c082a4790000a081ae08010690030fc8002839980000c19820800a608004071d2dc480360803ee1003510803c,
  0x3f92bc000a8611500086142664002a12c25000a6081c69d0017ac813e087108000208125cb000bcc805e073e18009c0800eb1006f90800e803f6c01aa0800bdd5a00a08276081686d00017c816608007e1071a788266086d421000094802e08468470000c0805408019fd003ac880120800035069b0480080d8adc003c08003fd02d13480460825009000060802a080067f1949ac8018054ad4004a23f648004008003d701e378800c9bf97000080bcf60004ccf9408004a0809bb1000bb4801008010f30033fc801a08005d537c1e080720f6c4401085cec4c002a19611800c4080004908001514cfb3140f208002a502257c817a049f4800300c5e5804fc01b7e0006809c550005208002cf00765c8050c08b540082293448008a373be4001801983c001e3d44a800660800aab039bf4807e043bc0002008002dd34cc00801c,
  0x801dc5006c6080020803b7b00a5dc802808000b50227f4805001b3dc002208016f7098d18804a3f9614002407b39400ea8e02b8002e1677fc032626c2d00274080016704d4d880840809ce90005a08048bf9a9000d808002398180a081e208011c5002fe480545d7bbc001e0804a7d000d7880b253aef4004420141c00ac0b53bc00320800b65003310801e0809cd700a72c80460f2a780002080511700086c8012080018508001bb0e626100160800de564731c800801fbdc001c08002dd25b264803208009ad0067e88046080028d03fe1c80260f907002800801d2309d59084b27126cc0040033b6400240800cb3001af4805c0800175171f44802e081ab4f00045080f608006550f1c2c806208015650068008046080009708000b30361bd001e08001150ec5f8805008009a9012ab880240816ef50004908036139f3c00246bff84002402322400766266b80078386a48001a,
  0x3e1f4002a05f8c000c0084159f00004080300807f390035208030080002b08003710c4a01000aa6518c001405095c002eaa1d08000e080059303ad448082188b680054c736e0004208006a1012f24801a0800ae5692b88809605be04004c08002e7a7a24c802608000c5080049d043e990078080055d00f35880d839e7f8040e0800985a97b3481020e03f800220544bc001e087e9470000a880066485ac00bc0802d61002c3c8064080075700f51c801e08026cb0059d080660818f9d00030c80200805c0b000944801008712490000248032080068300ba80800c1e41780016080130d0014c4804e080040f003de0802a33801c002a0f2388001808008ef0075d880360803841029094806208004e103d2e880046568b000ea080394104e27c80020812bed0022d88016080072700876c802a04e648001e0801f4b022b54802c0800e3503c61c80460a3f080018089a77b000018801e080384b002c648006,
  0x49e880036026a74008805de04000601e8a0001208034bb02235c806608000bf1559d08032080156b05a28c8046080d21f000a8080061f4eec00120bd750001ec3bfc4004a182080009c08054490036988048875a2800900244a800100218b8003068e068007a080215b02e964801202750004b61a7f64004008ec14007a08030d7017de0800a0804a81017d54805a0800337090b28802018c98801148f3ff000f6067bdc018c08025b1032c448030975c4c001e0f92300034080b53f003e58800e08aed4002e080017f1806f080840802f4d000978805c0808c7b00809080400801051055ad0800c0800c111090c88084081f7450001b0804808001b10190808018081f4cb001110801e0800cf1001854809c3c773402ee063f0001260d011c0174080020b085f5c80e49b8a1c00ce2172c800280802c17065b3880c2,
  0x80050b005260803a08047ed00b72481d403ed3c0018072cfc006208028ed0022f080064ac6cc002808d31f5000024804a080089f0b3c2080480806faf014710801201c2c4002a8f1688001c0bec20001a0804d9500af84803405b284001208018d703bbe082300805c2f0158808604080008908000fb1665d9008c2f086000164c47e4000c2ae3ac00080800bfb8b4d7c800a0802773001068801e08267d10008ac805c0801b9d001cb4807e027bd80018081b9650000e8806a0801949008f6480a4084276300028c803008074e10057448012080244d00095880ca087fb40012667080002a0dafac0002080276b065458800c0800065072310c01e088291b00002c801c080b213000264803e036ee001449f8458063c0800907072be082340801b6b007538805217037c0036080fa5b000af880302b58e800060801e95069f84803802e7bc001008003e505c814803c080c6350006cc8026,
  0xcb1b4005608432df00005080ee1423bc056608022db023ed880340800269193680c06223b784003aac5318004a080a5e30002548048081497b000f74801203eb00007e04354c001e026b5800280dcae8007e040e6c003c080031d0150fc80ae3089880054555c000012112f74000e69a24000120801307001a5c80100803a4b008154805613451000fa06618c01c802448c00aec9bd3000a4085b25f0000888036080051100370c8012077038008a36028400a00800a3d069174801808012b300a314803808001fd15f6dc8028080d51f0001bc81b02ee0b402ee059718003e080031d02e33c801c0800829005b2c808c518b3c0012080350900bb78800608011a70047b480046f1a7c00740804801001cc4818008001330ba9ac8078080044f401cb4800408432bb0002348014081870d001604800a321c18012e080035f2ba614801e,
  0x8023f9033d0080245620d800c408011f502e9b08018080092f026d00805c1df8a80004080114500204080c6080bd9b00368480201b0424001001cc8c00860824db10002c8804c08002d7192f30800208032b702809c80480801b730066dc80d218bb580064d8a17001ca0801f97000bec801c080103d254784800c08003f10058a48048029b1400ba080276d020148822a08204eb0000ac82ac34fa5401260286d00168080003504a500801208001fd0094ac801c8c9cac003c08001379f2a3c802a0807d1b000348803c0800089080036d03fde1008c08003df0287f8803a080005366d194802009189db000014801e12734800ae0807fb50008b4805e0800d03286bc080020800133080020b0d802d006c08118fd00142c805208004e1006cc08048080013d0219f080300800301005af0803e03688c004e5de468004602522400260800bcb048220803413e6d8002a080e13500333c80b0064bc4002a0800c9d7fe950809a,
  0x80d96d0061e4810c08893f900014480fe02d7f0024cc0947802460805bd5000c4c82820e5958002e97b33c00aa04fc180016395acc001208016f90093a880300800df3004278802407b360004408006f70a09188024cee3900040492ab0000c0849d5d000228803008029f30022f8801e08c8bc00420801a23002928801a0803af3009a1c800a08005930068d0805a08018d1061824826c6f7334021c0802b2709bfd4801c080da7d00135c813408010870031c482100b9aa4019c08001eb195a8c808008013d90030ec80460800841014448805408000c508004c104b421002409208d7000018803e044ad4001808240fd000674801001ec6c00120447a8000632dfcc00060800ddb01d5b08032083210700026c80281fb6fc007a02c7e800581af8380030080217d003558807e09553d700000c81200803581066d5c8380052fdc000a01af580006a78b0c009e,
  0x238f804a493969002dc083b3650004f880384ab8e8000c080018500e23080420ab0c4005a1128680042080121d0017a48006049a48001c08002cf00c270801acfa8ac001c0804a03011a24802408022bd0019a4807806d44c005a0800dff02692880f008100f1000d08800c2fdf0000a414864800120d5bcc004807c57c002410f784001608008db008c708002600cf4002843671c006e01b86000060808d9b001c0c84382137ac052025df0400380800b51079f1c802a039620000c01f9880028a6d238000601dbbc00143e0cfc006a24b1300018080134f09dd40800c0801aab0fcaf880aabc7b54006674bc780034080014b1abb6080060863b5300003c801808068690056648018080035b024384807801fb24003c2ac1d400c805fc7400880802cdb0053c48026081bee70003e0804e,
  0xa9565c00880808f710034148240b57cdc006c0800dcd007ca480380800f6700772c80760800ffb13e0308044081044500011880b208e87e90000248020080025f080026b00b1bd00180b1fac000666b7280018080090514252880c408080ff0101d0806808018ad13aa2080b8068d90003808032d100d180802808005d500e730800807ffa000b48bc1d80006080ea1100011c80a608002410a8d208036c0d9a4009c080003b08001d327da65000e080a3db0009a0863a08a12e5000024817c0571c4002a033760005a175f64001c080009508000ef04b50500063ad178000c082ff4d0002d080140800a9f4047c88036c574dc003029b6b400580c051c00e40804a5d00c144802a02f2b00044080034702360880220805671002b44800228c0c000d220bb5c002e080f769002940801e0802ccf003f8480da08009d90a79b0800a6c63fc001a9822e8002e08003970ffb7c80b6080b2a90019408034,
  0x80003b05925c8014081e67100014c804e08007b59402c8801e050ce4001608df000006095ae9500000c8018080b03f00141c80b0080080535be148262080089b19b4e081fa9d52140060026ffc0244080836900b52c8140080ac61000b2c80a81c402c0006c115b8004c080013d08003f500de3100206690d00024083fca1000038800a08271a90001bc804a080a6d50040c08010020be0002a0800a7538c82c800c291564003008008db0076d48050081bacf00049c80b80808ec70007148042056f4000843bbe48024205b57c04ae0800427023178820c080e1bb0005c0800608000b50804ec80280800463012654808c140614000c0804b77001f548028085b9a3000294802c0965bc004c01b9cc004e0ed1f8002c0800f0b002680800a01cbcc003e080d631003dd080400801085004a70801808024050687c080200801df504a000804c08000d303c8e880c8410b180034080019103795082ae,
  0x1e330c0056834aa000a232444c0118629eec0014070bbc00a8080210d0603ec811208002ab00a6b08018081fd3b0016e080b00804aef024080801c080048b011868800620166c007808002a50060e4807208042730007c8808c80753002c808056f300cb40810a054e0c01980800af3012d4c80ae0828057000260812a081ab430005dc8012080a6b5005b98805a080cf890001ec803ed379a800160c7df4001408331f100020c80be7621c8001e44d0b4005008008590a5aac801c2443d4004887dfec000208003df08d5008010080023b02e860801235481c003801c3340060080024103f28c804003f47400f0540e1c054608013ed002d6080e00380600196080281300348c80d80800fb30358a4804e080008b1ca118800e09907c000c08010f30049dc8018080179f000a9c80d808006550099dc80120539f00030080092300d250803a9636840018,
  0xa37c000be20b884001408005a74c52ec801e080e40b001ee0806a08003fd08009070047dd00020801cb5001978803c080031d772bd08040080a8d70003f080180803ebd002d608086224e84002a082122f001600807e70bbec0282080144533700080460a38b40026080422f0043a88190080004f080025711f23902460417b40014080124700ad9c803407a40c0036080011b0bda8080149cd79800240800a570019d08006176bdc0004080056500500480060837b890000f08032080d04007207bd4800400801c4f002dd8800c245c7002580292200176024b240006080028d064c58809408407bf0000c081c40800eb100188883c4b533b0007e1d8cec001408017ff09f8bc8028080215f0452f480540be224002c5194dc00040ebca4001e08013af016818804409f29000760a41fc300000c800e096c88001e08001eb66b0a4800c0801949002bf4804208002cf0ffaf08022,
  0xae25b8025008003fd340038800656c6ac002a080006108000713fe329002c080cdf7006c1080185fc18000a08a81c001400801cc90104c0833005ace000f0154d80000408011a105a2b88002085a4bb0001cc8052080199702b5f080660800ec30043ec80300da3c4001a0817803000130800602ac04002e080017f01a748801437a6e000a80229f0002201bd2c0012565518002606f8b4007008025f9000744801e0800277c24fc080625c0bdc007c4bd704000c080016f25f2b4802c080733d00d784800c446bb400940267fc00420800a9700261080682cb100005e0829fff00066c840e08003590800449007d2900a26634d403fe080975100b12880240735a0001c0c3558005a07feb40002060ef000120a3aa4002a5d2b1800284864f800080c33c80022080d081007104802ad5aec0001e9b59a40062,
  0x8bb94300001480b2040728000e085b9db0002a480129f2c98007c2c22f0005605adac001c080bab500152481b06e71d403d20800581003b2880320800c9d003f9480060213380090080020908002510162f900a60801ba700c114801ecf4dd0009e080ae6700028c805a0fd820001c081d6bf00070880120b7234001408259e700007480600cac9590000048024253e7400ee0800151074958801408003fd0e8cd0801808a5e00100080349d000660814c090038005a0800347018c2c803a08098fb0007e0800c132e2800200a2898001e0800137080016f0bc99d0028c3ed0c0056080ae61001210809c080c29300069880e47786d001840808ad1001248802a081073f004adc84083b1eac009e0f707800060feb0c004074dd1400060802f7d001e90804a3f506c00420806ae1021938801e08019151470648010080085f13d1e4800e119f0000fa09e8140002,
  0x8000a34dcc18802a080087116cb44806c08123d30000dc805402d7dc003a08853002220280440240080552b002e44803826e3dc003608141c5001070801216520c0028080139f0023c480565c33f0004808002e322c7c080be0999e400140319fc001603771001a6080188f0697fc81860af1080036088b2650000348006d4c0e000040800d0f010218806e05ffec002493053c00220d1670000c2e32180008163fa800e20282fc00861ff948005a091edc0016080983b00070880da0800859031c248202195ae0032c12f478000a08002d701119c801802606400480800d690a4484807808a3e3700003c80e6039f58005e0800eb70034d4813e0800025080003d7f830140029d6ef400a608045310026708030031410001a0801aad09280480220802e3f069798801408000251c77b0803c0e9998005206e3ac0014,
  0x18639800045f4e4000540803347027b888054080093507a190805001f51003009998f0009408005cf00da5880020800e8f156724808408032630011ec804e4800002889bd6c054080099ba904f880d20800053045b8480ba2ca7400120080835100020080de08177b30000dc812002284c006421caec00500e4a240016080289f01c6b080c09a3a700096042d8c004e0848eed000078800255d4a4003a08014d50a3a70802608000d30133dc802e0204780060081dd05000168803008010c1001728801e7414d4002a0fe358008c0801639009ec0803408003590da5c884a408001df0b40f0804a084e90700005c80060941b000169bf22c0156080146f00565882fc0807eb90044e080160800665038acc800e0800e95001708802e08346c90003848044080019900af548082082f2450001b0801808000430510c080c62c8134000e08074a7000908803a0662940008082f1d3000064801e,
  0x80046900b70480600808fc900044c8130a70b440092045308002a02ff84000c08009e3023084802e08009a96a2570805073e5b0000a080042db8923c80080b680c0040080183505a0cc80961a5ec0006c08004cf01984880080817d0d0001888046080027708002dd00f325000c08000f12427b4801428d94400160800bc3002e2080080907bf700005080123f7804000a851e3800a2080002f07c95c801e152e08000c08053ef007380802601985c0160053a9c020602208800fa08001f70800397016ecd0152055610001608001750364d48044019f240106080006786817083ba059e7400b00722cc000a06eb68004a0800c830199ac8004177aec00060800223026880803208003b308003e5006725002e08000c503b4c0800e72d8740022080010d094fe080027ec5d40012394898002a080a37b00105480540801fff0110b4808808006a300fa148020080158305fca48012,
  0x8016af05aad0808a16dc44005e080025f08007ed0085e1006c08003d108b18880200529e80004083f62b000240809c08045d9000c48800608000d304cf2c80c6080038f0052b081380800fad235c80842823e030004e4db10c00060769d800360802441000a6c80e8080015b1533fc802c080cd970003f480406cd23c00080800067100b948102081689d0011e0807028000057c39808206080156706bc8c808408024dd0247348016081eee30000c080062f7c8400600801e13000a44801808046cf00204c802408003a104131c801406cf7c001c0887fc700002480060800cf109ba90802c08040b701b7e880283a2888009201fec40060080010d08001bb02800d000a080061f009cf08090080029513ef90802408075f50012d8801e080020b00dd1c803c08002f9025fec800e25bd7806bea2f8f400123ff9d8001406d610000c080078d0091e88028075df8005ac10374003601edc8002c1f2130002a,
  0x8055f301526483620800f4701c97080060806c3100042480661966b8003c080059f1c9160801e082ab6f00034c802a14081000580805cbd000c60801a0803a63013e2c802a178dd8001208375df0000a480180f5f6c00820803299052ec0803208017bf000afc80120819acf000898803408009050074708006080144d22bb1c801a08015d700761080722f80ac0228083d3cd000064810e13b8c0008408fcd80070043ea8004e08017c906c0e4803008e314003c0800cfb0c29ac801e107fe80066060ef4007e0806ae70019e081be10a8dc03660247b8003a084999f00009c80c60810d2300331880268a860c00720800f4d00144880700199c8001834f818003e08000e9085afc8102056198000c08008273596c08076154e840054080016f01611c806685d520000801f2500082096cdc900000c80a202b4e800ba0800c077d0ab48080793a440072,
  0x74364000e409dc800060801cc900e53c807c080179b0e681480560bbbf8000406eb80001808001c1031350803c08013ed102978809e60b314002a027e380058a9102800aa0561bc001e08002934c9e38800a1daccc00662ff1d800ec080015b01747080a208000ef08001851c6fc5002a08834ad000128805a0493ac00a81b9cac007608010f305a6d8800608016b5006834803c080729b012b94803c1a9124022ab9781800280809d27002b3880a408ed10d00002080dc080055100ef58848603ebd4002a23ab28003c0852937000090803205f52400460800ddb0607e0807a0802ce9009bcc8024082385d0002bc801cd4ca5400aa035a68004608024df01dd54800e08018eb010e7080520ea42c000608002d700bf4080680e995000300806079000950800c562c180042080e1c002a08003470063e08010080040930ba008122080030108e8ec8064,
  0x2d9790001c0937f7500001880140800971037d30808e0801b91101274804401b0ec00165ff0a00054076248000608012cd022bb4801e138b7000021b58840006067ba0002e0809ef5003fb4801eb2e34800380801a1700089883de0803f91006644807c0a7316d00000c801a0277900022080008b36ce048036080003508000f15f2d4100180811b310007b0803c0800851001c38807a080052f005eac801208000e929cf00803a01b684004409d529b00001c80ca0810f190000f081560a7a5403180de41400a40815be1000d6c803c10f814000639722800540277a000460d416c002c03101c0042080759d00627880720806ac900317c81f00ae42c000e152f180190081816700082880123e7f9c009e0801a3502a128800c02d8c0007c08011a50013c8801209d3d6d00000c80241b3714003e0804ee901e6e0808a068fa400f402d9b40408,
  0x5960280050358d38004e90f1f40084080875900026c800a08004cd1f1490800e47315c004e080052f06dbe8803408e6b0001e080079f03bf94801a08008e10a6180807208009a305478480100d875c002abf61a8003c0836467000510804e03cd5c008608001eb0080a88202b967240416084cbbb000088801e5dc5bc00a6c8d570004e2f14a4019a08a8ea50000808172021eac002a597f18002a098fac002027b77c00125c95f0002e04a814000e0800a7f0149a8800a01d55c000808010fd00dcb4801c09ab9c00020814f210002f8807808031d5000578801c0800047080010d09b1f1002a08001f70efa248066082b5490002708008080f7e70051e082c84ca0d000920800f0d017e9c820201bf180224080015b2c01a0801e0802e2500e434800a66a5300048080001d08005fb0ab481004823c3d00026a7769400700577bc001a,
  0x1c718004e080074f4415e48012080102b0030e8801e128a0400220845d610001088074440570043020c85000baadf61c01ce080204d08688080300803b89058320804a0802b4f00b18c801c080540d002ae48002080f1b70008908078663160004e085049100008c805a0802ccb001db0800a0801e4d02ad1480780802fed0007448014080085f0127b4805448ebfc00dc040ee4001e080015b01d298802c0800607093470801ed5c2cc008e08000110800265641ce90068083e25d000058801e08156f10015c480280800ac1001b9c806e0800aed01396080e218db0c027e08003ad0701e0811e08001f72118fc80b408032cb04812c80800806ff10004f4807e0815ac3000100802a080013301339480160811ca5000180801292e8fc00f803ece402ca064bc8000a024d8c002a402ff00018081fde30002408072080aa8d00b57480421483c800563b7e0c003c25ad9400580800e7d00e79c804e,
  0x852a9500009c80560801e8f0108e8810208957fd00004c80128bdf8004740c5af801da1ec3c4001c24af4400420c256800020802d0700157c8012080ab9d000400800a08e162900006c801e3834f000c2026c540012080cce90002a8800a0802d4d025ecc80b40800089091f14807208e6c1b000018808c08000e3080017b019071002818e7c0007247e47c00562000007c45010802e4cd5ec006c0805b3d0008dc800c0803d79011ae4803605794800080800d1f01a5a8815a080124700a1c4800e0800d870013e880a6080af4f0030b4812e080397d000410814208011ef005b4480141ac17c001c083c73700003c80720804eb50183d8800e08000f1969554808208008e1003b58811a0e26bc00da0802cef00206081543342780042082ef7f0004448026080833500cef881480800c410118c880480772c80042080035bbdede480aa105970013c0895b3900001880240800a4932ac30800e9773e4001e,
  0x4ed7c0030084ca710000448202c7da4802f608000290d5b9c80ac62c9dc02285bee7c00240802db5015324800e08015c50010708022268b2400ba080033500964880ce4ea0fc003008047a502a7dc80040873d2d0000248096019728002617c65401180804fdb006b948044081bd2b0017a480242273840088249ce400120807d8d000eb8800623ab9400120800b2302a1f8801a05f3a4003c080029507c5d4800c04a7a400ac0805aa900f2ac8098080570500259c80126daae80256082e01b00012c819a080181300354880ae080015104ecec80b8c6a5cc0018491dfc00241c7c7c00e00800c6100142c80e80f9e7c0132081ec550000f08084080a1750010988050a75ac800160ff2ac000e08000c734178081120aa12400e40886bc00500800089034e04801e08cde80052080295d075b1c801408082b10054f480241a46ac0028,
  0x80380b009fe480120801e89032cd080180800469080067f007141001e08000e527b63480060800065027ee8808608038cf004bec802259bf38003c08012b9003330807e08026590014ac802608008bf03be18802e05b08c00142635b40022080648d001f20807e080029300dfa4800c0812373000294801408001e7080032b03affd0064034c74002c8eb0a40012080010d08006110199a1000a0800d8d024a8c808a01b648001eb40474008a08000a7080022d16909940685b6b2800c008013930011788024029b30000a0801f9700e31c80720378d8001e14e224033860a46c03e40800515028bc4810c0800425d3d94c806e080654d00245080280870903000060803055c800002608036350007c4802a02c060000a04509c0032b668b8003a080274d000c8480200816ec500017c802a080448301c720803a080720701c3a4801e080003b043ad0806e086e0f30000dc800407c04400720800b7b56cad880060800c8900153c8038,
  0x800d2b0076c4801805168c0070080055d0054fc816208000c72de220812c0800edb006f78818008012b309c1c881f208000c5042dec801809528c001296777000021dd9bc009c081092b0002bc804648a96800140800db700136080541b621800181f07f8001e0de71c001e0800b230062f080880800503054900800e146174001e08c684100005880280800ab5001f98801a06c5b4001c080183b0030e4800208003d727a148803c08007d30043908090080016f042df0801808040df0016a0803408137350005588008081d15b001198804e08010c900157c801e01d0b0019e0805c750004b4802e3987a800081495a8057008003770196b8812036531800100800f0b535608804a3c8d1c00be148248002401e5100024080d7a700241880120801241010c4480360814fef002fb88038918e480064098b800006081309900365480069a6488001208017090010d48018,
  0x82b54100024080260800edb001aec807e08025010e5bf8809a07e27c0104080045503fefc80c40800265006d44801a380000208000b5cf325d4012080f82d005c848078080636d004564815602b94000ee08003b301f88480e40801f7b01d22c801447453c007224d9d0002208295b7000114806002abf400324ecc28010c0800107045cf080600800d85121e3080840800c0b2499d881cea4f96401dc95666c0024080234500124c80288b0c740026086bdf10001f0815ac5d72c000c08033d30377948152080cd5b0035e081741800013a01798800a0800fa12f56d4804a080122b00be108198081a2510005608064080064d002fe8802a08211870002f4803628b528000e080f5290057a4801c080b1f1000744800203aa0000fa08284e10001bc80080800815022894807608094630023d0800208016b505ad0c807ca50e7c0314080246b0c52f4800a3df93800480847ca50000a8800e02d0740028098d93d00000c8014,
  0x800d8b2e7c28826060bcc8055215cb9c00ac5f30940140080c83900049480103f13d40018081a7970000cc8042080052f0116b8804808002950430f880120a365c001a073970002e0800ed5001a04803c08132e900030c8030841f8c003602919000480813199001200804408adc45000038800a09559e700000c804203a4a0001a080067f0eb25c80181d479400420ed99801120807bef00c444801e08005db0300d88074068e3000f66ffe8c0046080f2ef001e7880080801ad5007d0880040803b230058e0808a3b3f9400a80b100c011c0800e3503dcf480c435976c01ec02cf4c009e04a34800040801a050017a0800208100f1000a3480642db724002408003d139806480c2080521b00371881fe0489dc028e0800727003b3080101800007080009d4d09d10080094c10008e080041902e2b48018080028100fa5c801ed8dc380018166b48000c,
  0x88750c001601b9d8005608113650008a48070080574700189c801e08dbd0000c0800c5b020718800c0800611135840804e06fd14000c081ecf70012248062572468001c080068501a3108048786000002607e374003401b5c40024080013902b7ac80187dbe84000c0808c0b013224801256e3c8000205a14c002408542f500008c800a083431f0007f880a401e1300004080044301c00884520800f4f03c0ec818a08009c70021f0832c4483d801481dcda800060800b6f0d6ddc8024084789d0000b480020800bfb23edf080309569b000040a50a8002c0800943007ab0801e080091d007b64801644d10800020829a3d000184801c08053f500740480480803379015354807a08020b9002b88807208052a5024ba4803c0809725002fa480520801b4f04ea98800e94d9a4001e08012970062b0801c0804a39002a78800c08012fd34a0a080240591780062b7ca4c0016,
  0x11ee10000a080453100d35c804e0ad16000c008022910061e0800219ef04002805bbcc005478974400e67d6f0800a6080006709ecac80180a2ba2700000c805a01ada8003808096ef000b38801008037c9001f68829c3831e002a0080004308003371fc521011808000350647d0802608026b3000dc480c41d0fac017c08008ef0036448010b05fa4003e0e85e8003c0fe590001e0860f7d00014c802e08000c108001f701342900361ba9440002080add1000358806408001f3462c0080620803b110009dc8136080009d296f70818608001850168cc80245758d40006215790001e08000e504a16c80440800287072784802a08005f323c948815c08000e5033e2082c40bace8001c07c9e0008c5b91c8002201970400120800d03025620801208000e32ed2d4804880102400325935a8005408029ab003c2081d40802c17001178840288b04c00107219bc0038,
  0x80098f01d6b08028080002f276a80806c02e2180008080020b4c367880400802065002388805a080ada1000eac802408076f100ec7c81d059c7f402940ab634012608009d9003518801e2a4f6c00a60800907131b8080180ac0b0009018b010003c0803feb001d5880500805da9012a88801e4d5054003424f18c02c65ecaf800060808951006b6c803c0801d9900314c805e08002d700f4688072080063d043a04800c11f45400780801e6d0440ac8002028798000c094ba4b00002080220800f5b00a0a480cc37902c005a247830000808001611dc900804608003df02dbf480540800829001fbc80721e85680014081012f000d4084ec0839cb900035880d2080186702e44483180803b450062d480820800c110078f08086080052917fadc800a0253b000320802ea30281b4804c080177b06c534800e08005e7004a08800a0801b7f007434802408008db017ebc802c0750f400287984a40062,
  0x800ffd2054d0803c080074f0080888024080240b00fb70801e0804751000a5c805a08007f705664082ca43916401b21ec038004602c97c004e0806415002b20800c08010e711b99880260822b710000dc801204e80800a002a04800aa0800de700133c8168b48d1c0006028648003c08011a12d60508004080073706a998802c01d710010607a1e4006008057b500b784803c14805c0050026674001c24d7ac012e2dedf8000a3939240030080d2bf004a04800c0806409000a8c804808007c9010efc803234de48013e4b850c04c60c3f900098145ba0009a0d6d3400aa08003fb0b4a58818cda3c800010080094315b760808604ac3c000608012fd072a88800abb3f8c0002088d2450000b0805a174764000608004630702d080e8080042d05c3a0800208064390025fc803a080010d0800233105109000233cab4001611bf080014,
  0x9fc8000545eb6f800060804f850002ec8036080041909c92081ae86f46c0020072ba4048c342eb4001e15b27000c40eca48000608001c103f174802ad1fc2800080958bd500002880fc080047f08005e700538100ee0240cc001ea92e28003e08042830004ac808e07c1d0009c0885567000078805c08001bbc7b76081001879e0016e60f15c00501f7dd4004c0810b5f00137480aa08005fb02c30880040805d3d0029d0801e080051501ac7c803c4c26cc003ccb1174001a01fe50000a0800277049ee4838c0800fe9009f7c802a0c89b0007c0e3bf8003807dac800cc0800ce5021cd0812c4f3da800d8080067f039b488016186c24003e08005c91467a0801c092708d000018806c0d7730001402d578005e0800fb50010bc800e08005db006eb0809a08001d308001fd08c8a5002608002690dd3b0826208021f101926c802601c5400028,
  0x800c8900862c802495fdbc0004080403f009e1c810a08062d500cee0817401df0800eebdbe74035602b2b000400433b0000c08154b500070880840fe310007a2fd3bc0030202fdc0006d79b1000460807c67001b24818009741c006c08008f500e7cc809009625f500000c8050080642100c0ac809a23f5f8013808001c9037ed880bc08008f9030470800a080bbf9003324803e0800649029ae08048326fb00100087e70000248d4240084046c7c0024081216d0000d48006083e96b0000d080720358340016080245f000d2080300800f290015c08182080039700a88c83160818ba10019b08114080326b009ee881441648e00044029908002e035c1c00180800c6107e56480ce84c110000c09181fb000028800a0800fa7003e1c805a08003fd02ad50806608000e90244ec80380809f7d0002a4801805eedc00e40800e9b00364c800c1da80c0042,
  0x801ba7000afc80ea0804eb50004f08016086485900003c8026080079f01f1d88034080138b012b1080f0080538f004650804e8ce80c000c08000950369fc80080800c410015ac80b808166db00015c80f6081cb8b000150802c08022b71076f88012052544000408075e500126c8078080adf50072b4805a080150b068d78800e037d1400040800c771943ac80a80801c2d00675c802c04507c0042024158005a02db54005e08001190412c8806008102bf003d68800c906750002008001f70098b085280803daf004ea082ac283f18006008268870006c880301c4138004c080f96d0005d08006080021d08003f5018d8d00cc086dfaf000114801e08123dd0003f0800c2b1cb8004e114a74001808062e9001d7c8020080090702cd04800a08003732f9688803c08006658f2380801a5cb64c0022080009d0bb248801208005d50ef58c80120806f170012c0801e080008908001a3087655000c096b26500000c80240801d2300a134804808086630008348068,
  0x80025f00bb1c802808027530c5274802a096a3c5000018813401ff4000180859f0001208004c712d2dc807e38ab5001aa08012b3222514807c080018d02003481861bb53800aa0225640222080003d08001af059081001c27e928000c08005db4992f080300802bcd000630800208003770076b4803c0330dc002e080006708000e5342df90044561310007008005171466d080440800ad906f128804009bb08d00001880020abbcc017829967c032008003f53dfacc8130d28ab4005608022ed00255880dc03903000621c6a6c010e082b76500025080220b2b0c009208012730021f880823cfe3400b0041e7c00a841d9a4000c03fb3c002208018ad00ac68803608034ff010b54809c081c2790000e4800608011ef0c86888006080008335ba4c80027eb218007e313b9400400a976400840802113004dac806c1d0ba400ba08000a308000fb0ba8b9017c08123eb0006b083c6,
  0x712dc005e080042508004d500532900080800aed014db880123fb27c00be0869e800260800de546502c806629c390001ec6c67c0022080112d1432b082f43e5c38000e08022e100275c803608006fd00a120803c08255a900018880220e8dc4009e080914f00188881ce08035e700421c810c080219500729c801208001330bce5080b05e4990010c2e45080008d4b9a800340800679059ca0806208008e90800985001c0d00160801ae3035f1080382428c0001869eed00172025884002a08b48330000488080218e8800100806341001638800c08001b1045ba08020080037700a9a0804e0781f4001e080028134e7e880f002bb88003a55590c02ae08b425f000098804c1217400078080007108002ef024631006c0773b8012601f5b4014608012b50015a080160801a89007ecc804a080035b023f20801838cc300304080048b18922880180801bd1010008801e080015b36dd7c8038,
  0x8002333a506080480812e390000f080da05848c00ae08003d700530080be161c34031e080006508000b50352c9013e0801ad50568a4800c0827b11000294801e2659080020080044313703880480371f800461653e4000e0800905d09700804810000e9676b50800404066800320ca8ec002403afac01c608000a3055b30818208013f906b33c814e08007db00411080500801d53001ff080420804db3033e3c804e080074f080094f0020b1000c01bff8005208003dfaa301c80b60f8288005a05c3bc02a4080f78100038480f2080ecf30006c8800685237c003408006fd067a34800c080007f16707c8038053ecc00180804bb3014efc80340807edf000b4c80b0080595702f33c80220801f4b1239908008080002f05f980802808003f101557080480802c090017a0800ebf9c9c002820a9fc001a0800823061a0081122c9964049227ebf800480805d190016f88048081e8cb000df8805c21bae00006,
  0x85200700018c809808003d10178cc800a081ad49000168802605b85c05ac080326f008e6c80180800dff2befec805a0801433002330801808000bf2e13e0800c0340a800520ab4be500000c80060897511000048804813738800cc08127b70009f080060800cb9045f24800e080187f043df880d008021dd004698802a0813a810000cc806e464d380076c67ac4004e0801253006f90800e08ebdc007c01ae74004808008152320448036082a4a300036080300809ba1001740802a08fb3270000248018080047f0283748038080098909eaec80960820885000260807e0800c2f00265c8136093eb8019402543001de080abf500153c80082ffd140028080024b02ae7c802608004a907e2d8830c1c08b000d8081534d00076080100648c000540baf48000608002410800335008a8500140eb334000a08035bf00f0f0800c080526102fa18803e01d1bc0012080148d0035c8802808072c700406880aa144c74006a,
  0x53d5dc005a0800ce3003828800608024dd003654801808038dd003984802a03b2c8003808000e30160a880280812a99000e888018084ff370001f8800608001750e6a3c81b80802e5700a514807c05421c004a080f7eb004e5080046bd108001e080160701ee1c801266ca38006c2a6ff0007808002dd06f6608014080276b011ed8805e171174002608001f3117790801e08009ef0033f480220a07100026094e3400de35bd6800040800647002e20803633639c000c3a2414005a08005d1078d388036080dd5f00032480f00800515058d4c843a027bc8003a0802c9f000fcc801408004c10127f48046036a80019e080c29f002f04804e080dbcb0008e8803e01d1c40136080028125eb40803c0800de746bdc880840800cfb8a27c080243f7668000c080cb35007560811606d7a400360800665018958801e080083f53f9fc803c0a60e400360806f3d0004e8800c0800cc77c0330803a,
  0x801b6b03db10801808001673ae1a0807e0800ce3007754801267ca80000a080026900c87c801e080064d0417f0801a01ec1401b0037e7403220dc338010e080017f2a77dc825401c6ac004c080351700255c8032080036d00b2b8801c0364e000e6080472f00743c8076087aa95000168805c08001af053e108016082a5230000548006080cbd5004c68804a0801517002cd4807208003fb04c4c080ae11a59c001603076800120800d81005b4480620804d6b023c30807c089eec90000a8800eab3c14002e08054eb0025e0800602754c003c0801091196284826021c5cc01da089232100005883cc23d65000220800737006d14800c0bfa5400ae1b952800060afbcc00780800683018f24803608022250097b08008064120008e05cd6c00260990b8000a0800ec30392048008080991f00071c80582cffdc001a026290000a0801ca500cc0c80900800ad9002dfc8018,
  0x2fc640006021a80009208003a1d320ac80523ddbf8001a0813b6d0001c48048101bfc005e08589af00028880240f7ad0001808000ad7ad24080500805449001060821cc67af8005e0e430c0006082f20001808002817333b080360262a40114080010d0e319c800e08054b30004c080a20807f61000764817a0848551000368805a080c2a70043cc802e08a2a4b0000a8804808015bb000bb8803208023ef00d73c801648eb980006080e14300062480200490ac0054044614004608049370005e881340827c83000cb0803a08136430006cc803c0ef9ac0018084f57100033c80540a62bbb00000c82a0080050963d5e482dc078f0c00e4385be400a843c914007a642ff8006c080a97f002b10800ab0e3ec008c567fdc005a1ebcf00042085f2510000c4803c0809b6f0004dc800a0be260007214e98c0020080030108004a30114f5001808001cd009ea4801e,
  0x80ba55000cb080de0805d6d00051480040800059031a94802c3942040028082e771000144801860521400124d2bf00050026110008408095e900171880160800f0b019c8c8036080033d0d6d10803e080bab5003b74801e0800fef1527c880547a3750001808016e111528080840855fc90000c8806c1676e001960803653034bb481b602ca7805fc0803b1b0009d0802217193c000cb76f24002012644c000634e578004808081a7007508802220edac00a40800347d79f6c800a0883a470000d880200e7298000a084ac1100030c800208001c902a9a0800a853ddc012c080134301ecfc8012080055d13119080080800aedb399c0805e0800a3d012dd4803e080017f026848808a080058104cc6480d063969c01940802b4b019f0c804008001cd05abac803276bab80028257148005601eee4018ab51cb801b80e400802701a289800120800f6b0029cc801c,
  0x666fc00540ac494002c08098c30002cc801e08017e10024c8804c04de8001aa02b14c0576080328d08a240803e080116f011fbc80180803745003794801801d38c002e4707a8008a080013900dadc8006080016100bcb88024080044f08004a90085e1003c7c73e800140807c6700130080121094840046080ce8f00093081b80807a59010be0800a49dbd400de080944b0018f0801a08523790000dc803008024cd02f03c800c2b5e6c0040096fcc004a080028d672fd080b40800e9b0017a8808e02b5fc004a0802f27003338800a0803c170140948006080f79d002058804a6add8c00f0176ef4020e067098054608004bd00c7ec80300817489000eac801401ba7c004809aa511000014802208003fb0496e0803808018b90039d080342f40a8000208136f9000d7c80640592ec0008080044312ab7c806008026270c8354808403cf8c003c43cd6c0012301ce8003c,
  0x8015bb0d4540836c109f4800d00f2538001208006659394148030615e34001a080563f009e50801004dc10001e5ac42c002c812c4400100a8c3c001e02fd0000440c5fd8005408000ef080049302cc51000a0402b40020a4cbfc00be05d00000120805efd002e5c8012041e3801880372e801d4080690d0037008082080069d01208480a40803f8b05e4cc81540486b4000e080d247005bd0800c47aba800125c7a84001e0a8c2e9000008814e133dac0312106038003c08004ebb8dc4080200d660000d20800551024e14801e080009504556080040942aef000018804e12d134008c02afdc005209c3c0001e47196c00440218d4006408013c3280e3c8080080a4ed00033481600800d5500867c80509cde04004608000ad5dd4b8804402c240004e093c14007e668b28004208005cb0264bc8028,
  0x802fdb001284801433facc00220801145002538804e080025f09543c8006080597500b2b0805c08001b702195880187dff48007e080395b027fec803608000b30249e0801017598000c204b11c00300800da30028fc801208007eb005cf88018080010103a2f8802203018c017408090af00f564807228e88800cc2a8ee000860b9af4003c0907e4003a082a3a9000258806803daf8005a028084013c0c0c9c03680800aab05143481a208000475b11488014080040f0dce10806c080031d0115788040080050b9ebf0880380905080010080025f016db8802c0800b6f200ff0808e0800f4d003264800c084f1d5000054801eb9e5c000380373f00060406ab000040800283010fc88056b3de0c001803628c0028080254f06240c809208002ef00e78880280807fc300cee8832608003e501d4d4803a061bd8007408062a50004c0801e080120d00c11c802808003df0f5c34813a,
  0x803c6b0007088036b742e40042a72d58002a0800097080051501d97d0012022ce0008a0805b0f015f9c80026b94c8001e08179830029cc801c43e954007808004cfaafb8c801e66bb98019e5a04bc0206081a6090000a0800a35eecc000c022a04000250b0100018082f141000080802a08000c7080010f158d950012032a880052085be6100012c82e408000bf08000f102d6a5029e0f88e00048080007108002830b0cd1000c01d928006c080083f01056080080804c99000370801c08148a3000fa881043afe70000495c088001a0800755c8a4cc80065769880024080014b01c700805808074dd001dd08042032784001e767790003208051c100f38c80182f8e1c00240801d6300587c800408000c10ca01481920800aab154398824203e9e4004c0800a85349e6c80f8b686fc004206d288002e2a3f8404a6134710003604a3cc005e08034a50069a88012,
  0x5ce550020402a5d8008e7bd02c00180b060400120252780006083b1fd0003b4800608007cf253c208042080197903d6bc800e080004962f50080280a0650000e08063eb00043c8004085d8f500027c806e513e5001e00380b002b808002e308009eb00508100d20800527002c14808e210fc0003c,
]

theorem S0 : RSFrame.seg 52065415000000 52065415997852 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500014114510514004514510104514511455415145545441451511455451555555451555545555555555551554555455555555555451555555551555555555551555555455555455555555555555555555555555455555555455555555555555551555555555455555455515551555555555555451455555555555455555555555555554555555555555555555555555555555555555555555451555551555555555555555555555515555555551555555555555555555555555555555555451555555555555455555555555555555555555555555555555555555555455555555555555555555555555554551555555555515555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065414991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52065415000000 52065416000000 52065415997852 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500014114510514004514510104514511455415145545441451511455451555555451555545555555555551554555455555555555451555555551555555555551555555455555455555555555555555555555555455555555455555555555555551555555555455555455515551555555555555451455555555555455555555555555554555555555555555555555555555555555555555555451555551555555555555555555555515555555551555555555555555555555555555555555451555555555555455555555555555555555555555555555555555555555455555555555555555555555555554551555555555515555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065415 * 1000000 ≤ n → n < 52065416 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065415000000 52065414991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065415 <= b) (hhi : b < 52065416) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065415 52065416 RSData.cov b hb hlo hhi
