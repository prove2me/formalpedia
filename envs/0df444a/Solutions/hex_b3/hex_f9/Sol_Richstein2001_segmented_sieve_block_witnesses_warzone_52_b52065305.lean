-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065305
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:46.219785+00:00
-- url     : https://prove2.me/submissions/640645d7-34f4-474c-aa86-80104b105f5b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065305. Every even n in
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
  0xb3afc00380080a3db0002c081440623a800e2069594001425eddc000c0800bb7001a5480520800b1103c2708024080473501ef48802008000590f3f988004080030100ea0080260800a49031b7c803a0369c0001202390400320800ac12ed5e880460800fa13bd5dc800608003df080051700a1a100240416b8003e0804c4b00100c801c0804e670013ec805c01bd7c0042033e48037208004b1778594840001f9440054080072703009c802a0804d0f00c648802c08001cf810eb0804c080220f0291a880325143ac0036080b7a9000a18801e0307cc00c408003cb00d3a4802a0804111000e70801e677964004409f844002a03d208000a08007d30166ec8056082803d0001a8801e1e54a4003415cb4c004a08002a10188e08012d3339c0006217c900054080bd4f00014880168bcfec00186219b4009808e0cd5000014802208000b3a1e54880f60371f4150a,
  0x9666a8006808020fb08c22880945eb420000609ee9dd00000c80200a78dc0004a18c74001408008ef3bce1c80881681a4008603c998007c08009adcacd70803ea1f7d4002208689d7000090805402ede8003c08012970216f0800c080008b0313f880020802077016fb480a25426f0001c0800a631ec258824e922bdc02740806e95005d8483a20957900014080509300386880580fe118002c080214901d2a08010322b00000e3116fc0042060560001006d5c0005a0803a6d0014c480623b3e88000a048e1c000808003c700ab2c801c080bc45000a2c80020805d470029188016080047f004d4c802074399c001e092b5e1000040801e08085a9001454807c83f72401fa080150504b598810808574eb000088800c0417d0001c0cb50800980800aab2e2bd8803c08004ff0f90b0803c08070ed000848804604cd4c003c080007108000970231cd002a,
  0x8004630119f4806201acc8000a0800f2500153c80480806a3d001e3c801e4be53802a03bd25804fe073b54000806d094000a0383b8001a0801ea100284c801e0803325005048803016cc88001c0808d37000ff0801886e0e000241ab008005408095b9000c90807808033fd0006c080181244700014080fd7b002de880047fd2200014076c88000c082f43d0000e0800a08261b90004148008a80fbc00240814b870016c480240d00b4005a088d68002808003350fe778808035492800e20803a1f003d5c801a01e130000604fccc001e2de0d8002205223c001e080008b08000ad10cf09010818ff48000e655b64003c7a73ec002a0800233c35290806c0828af3000a5883e408004073c26b0820a0800fbb0011bc80700801115001a4c804408008bd013d6c804608006a1022c688036050544002607393000162cd3fc0006,
  0x800ceb0ae3a88374083f6a7000200804e08059db00342480163c3f780006092585d00003c80489fba9c00060c23100098080fc37000320800c0800aa9007b08801e080195b0008b480760803ec30097e08090080002908000352e0501002c999938001604859400083a3b34000608081bb0132208076080328d00141c8060082b53b0000548006080144d036a9880ce15cbec003477ed1c000808000490a1554803482c344006c08045f50194c4811c0801d7b0011ec813e096eae100002087141241d8001027c4c8000c081a9450018c08006062544005a080007f01e480803222ce5c0022080394d020ec880122fc40c00620800295200450800c100a1800460803f3b01cc8c802c081be8700079c80040802d71000c9c808c02a6a40016a0a4d80048693b580012a7f544001e0592680054da53b00032080b71d00619c8132080f13700039880c01a42d80076,
  0x80ee7b005438803a08000a708007610174fd001e0800a61040e78800e080bcd100221c8016080368f001f20806808007f703cfb0802a09880e3000014801e02120000a808005093dfa30800a098efdb00002480020800805036d58801603d974003208093010009c880280800fa11f00f8801e0b144400ba0800e1d0fb4a8805a081f2df00032484340800745002204800612656000120804627038e04801e0821d8d00008080361d819c003408084e3003c54807405b69400904216e40058082ef7f0000e48030080143b01a964800e0744680006082cce7000104806c1a251c009a080266f00d56080c80800bb900a85081960807a5f0111e4805601a2280024094610007662c184002a08052e5001950800c022f08005647de74000a0802d890005e880029384ec000c0a167400060601f0006a080cdf1001c8c805a08000a312a8788060085ce2500007880bc0801319001390839008eac4d0000508154,
  0x48435c0068203194007608007c900b0b8802a08002952b0104809c0800133026004809003e394023022e3bc03fa0803cf702ce98803c0199b00008083917b00010080b40805dc70012f880060445e4002410000352efe14803a01ec9000789475e000180801a1701d43080c65913840062c9172000f653c04400060800acf05c3c88022085b1870001748006287aa8009e080132d001fc4800c063614002216c080006c27dba80008080038bad9a58807004195800ec01cb200006080082100505c801c06e34c0050093d81f00001c803412cb94005a0801f5101dca080f03d4400002cb87f7803f40802803006cc08018080467b0012308008258080003c08014591db14880760801cb706e2bc804e1918800018083c259000150806c08001d328c2d880020800b231bb9cc80be0ee758031877cc88000e08194db000914802a,
  0x1000049271fb0800c08206e1000ca8800c080002f08003b309504100140800869129f28802e3f59f400420800b7b00283880320802b2709245c80180446fc0016080475d0003488014740590003424ee08000833e0c800a80826045000f68805a0801505002414801008002a500984c804e088662700010880300810e8b0028c880aa072a9c06a20804121010f6080d808045410016f080043693a80024132a20001a080374f038554802208004550a486880781d21e80078080e095000228804208005f30b8344800e08006d91846a88010080d4810025f88068080116f2966f8800a080181d0090548044d551ac000a0259c8004808290230002b8802c19f4e0004001e7e0000c0822f91000918803c18aa700014080d513000458801804d978000408002d700fb10807408100c3004fa88024080158f000b008010080f0e30023a0800c0801b25025068800c797550000e0814669001e94801608004e12045b88012,
  0x8010910088648006087d809000080805e05576400021541c0002808001a502097080326224e4000a0800139d774f88018028d280020080013337c558804607d244005c08001f3103c9480340300b4003208025cd003cb8801808011d12ef808800a080e35f00053480420800df30212d080081d77600042080013d01a23c817e02ec20071a10596c005a080286700c768804818f768001401bf8000124c730c006a080f88d0012d8802c01b23000220801e49004c44802608046c9033220801c08004a9045468801a16b51400300808747000484800608038e3005ea8800408188c500054080480800a1f26e11080320fe6240030373a2c000a08c5d7f0000188066080feb30011ac802c08012470ca93c80360b021a300000880160803f8b00699c802601d0f000060804d65003c048024080ece700325c803c0b8db4005eb42cb802b808f19b700001881ca0802813006fec842a,
  0x800de7003ab8805803f31800021053ac002a0807243002110805808004e113e780809c10d2c8000c09d8f0003608038d500063c80300804fb70002dc80120806a370012c0806809fe30003c08162a9000298804e095e15500001c81560800b1115d750807808012d1063a4080220800b1b4eaecc81be080ba610008008388080321d0142b080560801cb501ed648012080159b000b208034025c6800548d5850007a0806b5f00c5448030027f44002a0806f79005ed880480536c800160800ce3004ddc801e082a497000150803808005cf071c00808e08037f701c884800c08032cb00285c8054080280700863480200804fdb0005b480b2055f80006e0805d05004364809c080143b12c6ec807e08025bd0250d0802208b8ea1000024804a03681800660804b65007d3c805841aaa4003ea258a0001608062d50092dc802408023f3006b6480b408014d501dba48024493e6c00145ec69c004208005510307f080a2,
  0x80010d03ae248032022fa80052080166d00203480241fdcf4005a168168029c08074a7001f10807e08003cb8c22ac801018c4140026228c6800700802861015978803e080a1b70003dc82fa08005d502ffc8801c08009eb5983e0802408b36800420801bd102688c80d208001018d2670801a09ad4400160b16900006080016707e02480660800119045498801208315250001bc8006080121d0029e880320891bcd00005c804c0815f67000384801e597db0003c0800cfb00340880140800313006d108090084e3c10000708018080e6e300466080420801319195f5c80760ce2b0015e06373c051a136e00005614da9c004202297000520802fdd015f848002245188005a153f2c0012081d6990003b080640800fa7227d78802a0801dd7001674801a0800c612c1a00801c080264b0053b8808c05af700082045e94002a08059990009d8805008001bb12db588064105090005c,
  0x3289280048080020b08002410088b90048080038f00e4b880ac08002230f0750809208076f100053c804e0800fd3036d90804c08184490001c88032c80c9c000421caec00201c43b4000402e7f4001e0803413006a9880187b5f280002080167523e5ec80780800bc3003fd481380825e53000824852e05e7d800060800301008734806403351c003208122110000e0803a2e00ec000208001b70465f8800a0800de7004f1480180800a1f04818c802429d4740006176d300012080013d080015b12fb35002a048cd8003608093970007ec80060a42e0001e8c4d440008814d5c00220800a57464c108006080017b0ec67c8078080050b0070a48032081f5b50003108034270ee80018080300d04912880060800f31003da480aa08006c500750880186289e8004c43e450000c08001fd08007c30083e9001e0805c0f0008f4802406a584008448f954006e080014b04367080281294e0002a,
  0x8017951462a4809823341c00480800cbb05edb48012080010d1dcd88803a022494007e1000043070cc8801e080c4f100174c8044417c8c02c808004cd00c1a4809e08af8df0000388060084b0800a00800aa92e3fc880cc08033a3040770806e6ca69400d26636d001b4469cf8002008012fd2c1b1880b2169e840024080c911000144800608415f30000f080120abef400602de52c00ae0802b6d0017d0807a0800b23003b7480180270940022080017f06db1880501402e8002e08092410002048014034ed40006080139100110880360814791000e8c803c052f34000618bc0800f407374000420b474401620485b8029a08006a1128e14814c01e14c007e0801ea1004db080f6093d33900001c816c85f4040138084767500021c8002a494680034855bd000261a7b8c001008060f5027504801e026658004208071050007d4800e,
  0x1cb44033608f0da5000050821612ca24002232016000066062dc002c082cdd3000434801607a85000960800755074bbc809802c38c0034058e9c009e093230000608009070067c4803408043cf017214800c08092830015fc803e36351800a60800c41095484802a080e983000fd88078d0b43800020e732c000a080009da4fb208018080011501a0d08006080070900c57c803201d3c0002e080dea700111c8110a31c1400c00802141003974856a0801c09000d7080300803079000490805a0803b400161afa90001808035d5014580800608003370079a4807a0275800028293c70008411d288001214a15c00120800d690041a0806608078bf01473c8078080b2c7000174802a0b3af0002411ef68000e080cbc30004f4806a0802d07021048802601c51c00ca080402500043880e010913800580800dff03c828800841b2980076,
  0x15102000ce33e30c00ac0801f5100f24c830e08017230791f080b20804115008814801e1ba3b00012bcb59c00483696e4000802cf240076080013708003470423c1004a0cca3c003c0800e87008d34802a3e29a0007c0e8cc8001a0c22b400ee08000c1080028302d649002613831402f24a9a18000607dd8400722d8478006e089e9c004e086bc0006008002ef1a37808028037dd0007a02cc2c003c080157d2018cc8072081f20019602862c00b63ee07801ae0801b650917348048080007108005db06144d001aadc7580016187a9400060c447000d8080109d0180c0801a0802f09064384800c06319c007017148c0042080100f005cd0802c0801c7301bb18811808002ab2717b8803c0806c6500795080386c41200028080fbe900069080840369d800b07bf9c80034ac530000320211c40210,
  0xc08f4002c55bd34005a046240001613c644002c44e7e4000a080b6b10001388012080007108001f704758d002a0801a05051f3080440d38f8004c0800a3d00cb10804202972400a40816d290005d4822208021f508320080d217ce5403de54fd60002408000fb08001330948b9005a08001cd0800509008e95000a080007f080048108d0910036370fec002c2558fc00100c683400f00817bcf00018c80322691b80010080068303a548804401e4c000540803e41005eb880280c0c48005a2668d40006095bdc5000018801815c46800d20800c0b13fa04804e2d0708001e167a9c003c080f2ff0031ec80180805dc70002c480241ad9fc003c0a73dc003008000f16eb344806608041f30017e881b2086467500009480d80b442400360286d800100800a39092298803601d784000e0800ae70025a0801008001d30a308080b008001850f1d60801617a234002a,
  0xa28a0002a080326b00339c80060800617047a008060080015d00bdc0801a0b2a840012021aa80052083daa700003c802a4ac9d00002080033d00590c803693cc80007c08004550c10f882cc0808acb00089080a607eec4002c4e047c001063d974009c080008308000e303e45500e6043148011a082e7a1000134800a08010910721e0801e1a3c9400204ea3b4002423d674004ea4d88000400800071022800802a0800335024aec803c080084100393c803247893001c202aebc029a051bf8029e0396fc002608013af000cb080461724f4003c8fb404001a080008b08001250598b90004080246b000f308006081437d0004d48036080c1970004f880425ab9c400362de14800a472b7a001c0080003b080055d03d861000e080bf5f00a6948018080088377b754800a081d4f10000c0800e086392300005c804e08231d90001188046080098900ea9c801213f5480006,
  0x803fbf032bd480d2080215f0029d0802608010910014b48048080405d0006ac801208006ad006a90801601f9d40062033b80003008012cd3086e0804c6101b8003808831eb000028800a08001190220ec800e0818451000f988078080572300ce48803c082461d000980801e081b40700020c80240610940036080d8f5000ef080d0049ef001500800aed002f10810406a438008808002a1008a78800e2db774003608ee8fd00001082500e17b0003808002590220608064084931f000168800c080022d0150c080c8080003b08005810584f1014808093110005a0810e08047e100648c80080e95b4007e08007b501ed8880040830a7900015080380816a5f0007008090080080fc06760804c08005a7007b78803008000892558b8800208009e300b0148334083a80700066c806e0d54a000e40af888004215f2e400220800d550252f080246686e8001408ae1e700002080dc08129fb00109880480c1cc80002089a4c03fa,
  0x69d1400480800089080016122b1a500ae05739000064fbbf4003c03fb4c0030503a9c00aa080025900f998802a08ca640058077154001e0c4b18004a372cac002a8429b0000605aab4000408000f113b75c8012080bb97002778807eb7593400500921f7b00002c807c08001b710c64480060804eb50377b881100800eed016be880044f1f7000c208040250033ec8052080011b15736880980807a59000b98801e086bed500005c800c087e2ef00001c807c095c5db00000c803e0800a5700389080220807ebb0003cc80060ad8e00072080040f0cffcc80187dbc1402220804ad50076c8810e01e06c001408000fb07879c800686576800121f5394002408001cf177034808a08020b9005678838206cffc025204a43000180801bd11afbe08024888a68005605c06c00220675d8003807ea18001e0391ac000a755058002a,
  0x8ed9df00002c80420274b800060a2e2c003c0800281013484800a134ac0003608001a300d4c4803c08193e100024c803808b84d700008c803c08239590005b480b2080020909147081220836d790002748016081a2db0010e080540802a1d000d688008080044f0706888082078e64008c04696c034609f240020a4f203c000c080092300971480960898f8007408a9800054bd11c80036080017f02d694802e074610002c0800be94230f880240815901000a10801c39d458007408015970382f0800c352a7801600e80380198092fb800320706ac00300ae224002ea244b800241ac160000808008f900bc50802e0cf56400320af8d0004c2984e8004e0baeac004a080144d160f7880c0080735b001c78807808015bb011c6883e40ce3b000ac080279d003708830c065ca0001a4d66fc00066455200022,
  0x36d23000b606428c0010080023b034cec80660e395800dabd994400160285d8005a081bf910009cc858813ce84000c26c1540014bf43d4009a08005cb29d660810808080db006b7080600800083cef85081d40801357002868800808a278000c08004cd00ad80801c08001610171d88002031364001c1972ec00980808077003b148048280934002808016f71e087c807e0800a7f04dd008008020c5000ca0800be9003e9480022d7778001c0803d33005be0802c0806f0d00618880286a7bf80050080ac93002d588006b37f7c005407cffc002e080012507627880140806e89000be082a00800bcf039a6084a86b9eb000900800833007b30800c026fe8002a0800f0b0456cc800208040bd0005808036022a2c0004080045d01beac800c048144002c223f3c00840800295033e14805823604c003801d3d4009c080138706b4048030,
  0x8004ff0286f480a8027dfc002a080064d00cc8880a0231888004408054b300967080400565b0016a0a1ce4010e080006b08b900801c4ae998000c08000e308005db0100b10080125a50010e0811525004d0c8034080890b00fc5480382052c4005a08009ad00e5d8800a080179f012e94800808021a10041ec800ab1c5d000142f88b8006a99d614001a080013d014d2080ca136b84003c080011b080044f03912d001e0801387011748800c0801b25099e40801e31debc001e0827b8003052b2b8005006caa801060800f5901a3dc836631f6b0001808023b10039c08488033710005a08317fb0000f48028150f240002080021dc6fef880182bbbd80012424084004e241a08001c080003b0800061912181001e08011ab12ce94800e0800ef9013c8880640806f3d000420800211a58c002208c261d000018806602b5fc001e083a8d70000f08008080073700f20080b8,
  0x8012d10b7d2080f0080005908000654dc401004408005d5012278803a08225070000fc800e913c48006c11b390003c080038f0214a880463ca88400660804b85000e4080aa62648c000c15c0ec000a0809299000540804a088c12900004c80720802735006f08813201bacc000a080432501e99080204eb830009608584ab00008c8004080058101ae44803608001190223b08024024b280012080055101934480bc0490340162086ac8016c08473e900009083a408001d300bc9880300725f8000a09850410000248042aeecd0003620eddc003868320c002e049278008a08279d70005c4801e0923cd7000018801a0889a7d00012480820966369000030804e1314cc0002076af0001e0e1004001e0848ff1000098806a86fc7c00440800abd3685cc8040080eb39001cec8014080022d00f3ec800c0800905184edc802e080146f000d20802a0df25402a0080092f01ab8c8038,
  0x80a22f00629880f4080015d166470818e3833a4010c0803d2103f804808645efb0001c11c6e8000808001eb03f95880181c2688004065260800963b94fc0006080040fa2d80080cc0dd2080014080341b018a408046434424002a034260018e080acab0076f4811a25bbb001922823a400880804b0d0360cc803223522800220c9b340002080b443009530807204cccc0016022560001208013370027b4803c101cf4000c0f8304000e0824c05000a708010080468d0011d0808a080c81d00026480749639a400f408000e9080062f01fa1d019a08001a5895888809608384970006ec8004172d9400b0d352b400ac08005f3080077900468d00900801bd70089c480f00800a390016ec802408030b905984480180801f9700375c80126d3590007a080230b0e399c800ab6e1e8000ea690f400e808020ed03393c802a08010af00cc1880800804e370006688034,
  0x801b9d1ecda082ec5274a802d6215a3c000608000ad08000c5036331000e0bee44004e081933f002318804c080004907644080320819fc10016548006080021d013730803c4741e80018067e98001e1c45cc003408000ef0350348014080743f0015f480180493ac0010088645900012c80440416fc00180801d630033ac8012083ca4500005080180801d53044900803608ac99d000044809c080384b0019e480be0800239011460804201a964005402affc001a0801b7309c680800a08020ff00201c80120804d2901cff8803e0801381002134802a080079f118858802408f870002805022000480801e71018330805a080377f00198c804403467c001e37b8a8003c0b5960011e080188f00d91480c615337802580832e4900013881c209f39c00260803c53026e588082080096b302d84803215ae50008408281570004b88024aba420001e072824001805308c004e,
  0x8018d7087348800c0825b7700012080f008005cf079080807a041194002e0d89f000180800427037200801a2b8cac00360421a000042c8ba8001e7f94340072080102508adf88042080060d188e8c8036386ce800a208794ed000084810a10e4100034083a11b0000d8809e0d906c007808060230002bc8070b7cad400f008943690000248032080a65d00087880c00802c93002cf880d60f795c0056080103d028ee080042b288800740800851b58a90802203b064005608005d1220e80801007116003ae053ba4001467f7e4009c0e6b4c0010080010103435c8026090cf8006008119ed0005d8800608034af014af48136080008b19d40080ae0801fb5054e0481a408003010800355004eb500020800751531448801205f8dc000c0808663001cfc807208003ad1a5e38800a0804d59034764802c0800af10024dc802208002bd4b3888806e0524bc003a0800eb904de68808c,
  0x6abc640034080018d01181480a808004a9004aac80181df21400440816eaf001fcc81920800c3102dfe082400800a31005c6080100814ca70027c080780801bd9006ff0802408015bb0b2818801808001192345b88044080c3cb00229080280db48001100841a001141afd38014808001752ecb488114080010708006c501548100c8080305900ae70804c08000b508004450688f9000208150c002e207018009c08008dd02424080603a110000b68ea174005a0807bb30003e0807e3d55bc00820805fbd008b20800208006cd01a57c80640b27dc0014080121f00184c804858180c006417952c032c826754015008000b30182a48012080058100abc880960809d5b001474802e080008308002f90317d1001e0802f0b003dd480060803bf50006188020081ec31000388803a08000d3032334804e4026780060386da800320b212c00c408028970b00048044080011b080015d01dc9d02f408020470f7f0480b20800199080045d0154390030,
  0xbb2a800a408001df0800337023601004608002870990e480c608002391dfbc88018046d580056091e4c005e080e419001a1080900803ba500141082580ee38002e808006a100baf080081c5b60000a08001850122dc80260803067000bc0800a05fdcc00980803d0d00436c801e080189d0689c0800c0800d8b005ee880060806fcb000a0c801e10b560001e28b1ac001608182cf000348801e100002b07fc7480482e1244004408095f900463c800a0823099000ff0802a11a5dc000208149e10001888006b7a55c001826770400d2179408003610000130800067d8ea0500520800a570614b88020080754d00198880780a4c529000008821a088dce500003c800e08030b9002b78821c0804e3501e650819808015c1009b60824008059750048a08004080015102c86880080ce1f800640800815013b008014080268f025d7880a0081f64f0001688054080166f0036f0804a0800ab561cdb4800408011f5005bd4802a545a000086,
  0x8025bd004fe880400812785001fc8805008031ed0024c88100080074b007f38821808082b5000268807c084f1d500006080680801dc50cad30806c083534d0005788028080259301849881b87a0918005408030290777d081720364a4004e1e03f0002a080577d00d0ec808008000c7953bdc8006144d90000c659578001808059db002528806007b9f80034080083303678080f80820267000b90800a080b46700585c800c091494004e08002872e8ee8806802687800ee080337300b3f4811040e1fc00b2219ca800a809d0f803a4080094f019d00806008f140006a08003770493d480680802e7900064c801e0803139000620802a6524e400d20802ba50184488004080018d05466080320801ae3002e9c807c06cce4003e080ae4f003b3880580a2b28005401a61000260800cb310d11480183bcd94004606856800720800053056cf4809c080033d44d17481221cee980040,
  0x8005510662ec804808000b308000b51cb23d006408036d10018848030080295d01ffa480661b72c000200866e15000200804c080006708000b3624469004e0800f0d0016d480b006710c0064080060700bebc804e080083f4f234880840800d8b004500800e082ecbd0006c4808215c12001400803ad5000da083ea0800c774c43d481800837aad00007c82160800679703ea0805e0812a5b00069c800c08015d700492c8006963480004a087be4005a0801849001438803a083b6cb000174801e0b4e58001208e9a4005a474ff0002601b20c004c1e77ac004e042f3000020800a3100ddec80182182cc002ac686a800340800a13003b40c024080e980014081101d0008b08060071510000a36d2e4000e812260000a5e53cc009004911c0056c1030002206b31c0002a13b2f400b40800b510029c4801219a8e00024080009d080029307f3f900960802b310027e48122,
  0x100004309adb881fe083e77300033c859c0e71cc002e045a38002008005cf003f38800c3ae5c0003080e960002a087e4fd00004480a00ce31c0024d3fdc40030423414004837f2e4005a8da4a000320802b27000794801e08000d3585ac0803c080958f00039880160af7ac004402dadc002a080cfb5000f40802a03188c01149cf16c002802c4fc006cc097bc000208000a7324e98c09a080311902c2ec801a080024b0480d0807001ba5000608d96f0012e038dc4031e142d3801e64a263400580802ab9000534804212aa88000c080727f014820801808003050d19d0801e1c368c00065557080072080111542d404803825a74c00220800d1f165390804a08a02f10000ec8004080ddcf0001148012069e10001e0369fc003c080263505f49c803c0800ddb00a01480080808c89006c64802a0803d9d059b00801e,
  0x834baf00026880d00249a800201b49e8001e0806b890003dc8064080875b00020480c20980b000ca080244d00614480140800a570b88448292028650001a080366b000b0c800491b4d4005608298070004188058080107b00604880020465f40010378804002c64d74c003a4ad8b800b608355e70008248270080195b004d8480780800905015afc813208224a500006880600979e3d000028805867d9880036142e9c0078093fc0300000c803c069c84007e0800841052db8805c02a8f0014a0d816c00b80833bd70005f4804a022f480006080013708001c117c14d000a08043b500040880060812fcd0002948018b4114c003c0804c15010f1480307729ec00780800043080055d05c16d00480804a5d00875480320804b0b0009a0800a08007451e99cc80060800751003c00811c080253d02cd28810e0a234c009008032a7001394800c080114506b0bc80280801c2b01b4a480cc080120d0029dc8072,
  0x800d3f20056c80520302100044249c58001c46deb0000c08004fd00dcc880a8097820d000018802a080006102a15c802a080052f03744080a80802f45052e9082fc080083f3ef038819e18df0c005e080020b00ea00803808048ef002570801608007e149230c8062080b21f000e2080160800e272f754c80300803457006b64803e8bd1e8001c0802abb002d60807e080580f0275f4802648c6f800280803d73025ab880260800137014adc8052701118001a79224400460801e0703cd6880c8ab3fe80028080035f55afb880021bd4240096080035901ec5880160cfd5c007e01aa6000b6080531d00a3ac836a0802f75071760821c08002a5029118815804a288001680e0bc0050080137b00418c8016080a543000e40807863b9d0001a34de5400240803e11003554800698ebf800180807e2f000ba8801c0813e9b000120801208024a1000bf48018ae8dcc001a08006fd19ca088090,
  0x3afbb4001a0801aab004168804c22f290021208429c014e08000fb080044f0270f10042095b140066080051704320080aab1328c001e159e3000240543b8004208029ed000b5c80120c1280008205d41400f608050d501557082a021e670003e287f0c0070080374906dfa4814088d29c001e01c1980018081acfb000188800a21768c003c080abd300843c803e080008358660080e40805e69002888820a2000007533b1c808e08001cf08002cf0203590096082415100060c8008080d25900017c80be080001f0800061c25651002a2191ec0006075db000680a82e00028080621d0009f080b008036bb000e50801601e384004e08089cf00079880de33282c000c08008dd0a8e6480ec080010108001df1a80dd0258080e3290003f480520808cab000708804acc460c001e377a88001c056be00060080014b00afe0800e08001bb0fbd7c8106081e29f000c1881280808e150024b8805a,
  0x804025007bc8802408dbc0007e081c3af0002d4829a882250000c1bf118003c0801337032c008052080060d04a7fc802c36dc8400340800b5100209480181f7c7c005a0800a1f1b469880060805c0501ebf4808c04f63c002209f0300068ccf58001060503ac016a33f92001548d7c6800de0808ab300647480862a43f0001801970000460801f0d04164c801a08001eb03a4c0800c080028347178880ac07e510004e01f73400c03568d401e6100007131b6d8805479d1c0002ac7631400082ac404006a41bcf8003e037c9400840b96d4001e080052717c608802ad0671400a03d283401a00800e75011a44803608155e30006f880c603590c0052080049300aa58801ac5e57c0048080775f001dcc800a028b00005608238c30000ec818c3c4424003c02499400a0080305b0a1ab48054,
  0x8016f915887c802e084ab5b000168805c080221b05b84080341110a8008c20b94000729032cc0066080247f001e50830a0808ed3000ad48006080086901b4b08038200000576b100800c080047f1e7a78c02438c7200048080002b0a28f08018081ed0f0001a0801c0c3a0800020800565167fd4805a08001750779f081080651a0008208016c3002d6c803636c690001424a168001c1f5090002a5aed3c0030463c1401bc57ef9402e80d7304004a08007ed108f808006080283d0080cc83340315fc007a5adef800461e099c004a0861cc3000098802801e678000e080640100b95c8036081b713000620805a06e00c000a025f38004408000c7080071f019911006c272198005e20f9dc002a096a411000018801814116800020801b0503da54807c1a94cc001208000b50e6dd8800c46cc80008c0870f79000068800608d86f7000064802a,
  0x365d0009c01b8280036b3412c008c199724001c6f6fcc003e080013d0417a080460801d7100093c801e080072700acc88038080084106380880540803b1b0094008348081002d00419081ae0800e710023c481220918885000010810c0924129000018806202222c0058d840d4008c080792b0002548046350a60004a0800d01002f2c801c0800dd3001dc4801408062410014b4809a08000b5080022d018739003818d738006613f70c0012081dfc300039880127115a4000a080047f014220800608352570000e4801202cc7000b4081f3850000a8802a080c8f90055a4806208000d30f0610802a6eb78c021a03caf8024c080085324ccf080180802dd3050520803206bc5c0004123654003891367c03e20800685016a40810e05a2ac002c08005171e0aac802a01fc580018080135d045cc880180282680028c43578001208214e5000b7c80303a98fc0038,
  0x1b615c00e0038264007608000c708000f15680b1001e01f11c00020b9710003a08007eb05b554804e080051100f36080240896580008080002f08000a704f419001c0800d810020d0802a080057700342c8006088369b000030802a080010701451480901824840080db4e2c001608019b1005f108008080a6c9008a4082440f2f88003c08362990002408030033720001e12e274000e0ab08800060b818c0004080151f2e1124801a0800ae705dac0807208000c1080017501bc2d00280801c2d001b548054293fdc000208001fd0a2b2080461c90440018081058f000edc80240800bcf006c8481040b6d14038e0f9c18003011b00800420d335c00d80fcd14005408003df319374801408000f10227b4812008004550747bc80c408084f1000c9c80a4bd944c004e7ad028003c080013305389080120253ac00520800b9311f238804a01aa4c001c080594b0031bc8066,
  0x80221b0c491480c0080009702cdfc80480800c4159ca3c801208152650002e8809e076d54004e2c76e00004080663b01b6788006021ccc0014080c5090004948036080580d0002d8800c65faa0003a1a78c40020080274d04111c8006080008352562080340800a9f0356e88008351808007691cb9c012e080510b00046080300860800138504d30013808034af0009a080ee08003e50056f482a60800fef0044288122aa64f400180803c8500493c80584f56b40008084de7500005c802e08115b1000f18805a093e74500000c8038080052711d424801c08018d91189a4802408003fd0a73348036080083f1735c8800e0837b1f0001e481780800b5702c0f4800641bec0007806bf70003208001a3008dec80f608000c1080020b01ce8100640e08f8006e0801ebb007bac80040800e5d016d9480740804d5901b81480a83bf74c025e08001c1660520814a0800ab500163c801e5eefb0004e08245510000c4804c,
  0x3f18c00060800eb93618a880085f4b68006a17efec000c101274001e08000fb478dd0800811eba0000a0e88cc005a080008308000df02a58900204360480016033dd4002a027558004a0803cdf00057480060808bff00b1b8809ca58fc0015c0cdad80168afd8a8002e11427c00065e3170002c08024670b7b188010080005308000d3bd68e9004e060fb40042080a89700ba7881c2082641300033c83000805261001c2c808408015c50857f48080080188502c20c8084121c9400401001ac0096077658000e357404000a080211303fb58805c3c457000940812e0500268880120276b40032856a60003c448d380018081007300162880060ea04c001c04836c005c08003010cb714801e83900000123de9940048a0a99c0028080110b03a6ec80e01fe10c019e2812000460062040020a,
  0x80035f441cc0802a065a540096080c919001a40805a10af04003cd8d25400680806a3d00029c8012080555b001160803c596d080058086538000c166e600006080043f005724801802a054001a09ff3bb000010807e080254f0129dc824a1a2b60020610dfe4011a080bac10006e081e40c4008008c5e7840006014b400001e4491ac001602b998002a0bdb7c001432214400305705540010745f7400607696bc0012080015128e64880f008406a90002888006080909500051c805a08078d900022880f60800251044fc48006080022301fc20801e0801445022ac4802c08481330000d480220800c6d002478800212433c007621eef8001408721270000b08016080707500a79480320807d9f0015e080a8080016f092dd082142e55b8005a291bac0032080051b052fd0848a1000191083a3c81a0080020900741480427255580022,
  0x5322c8003008522802dc0800f67002950801608009c70051b480184ee7fc002c0801e4f0439848028099a86d000024801e0800be9002f10801e0f5f34000208070a5005db0800a26e34400241a12c4002a35cca0003008000ad94f980800208b7f7700001c806405c21401a608001a501b12882860806a7b0087b480180a2bdc003c080063d08007c900243d00f6080119b0072d8802a2491140050080285d0758e4806c08000df027b3c800a7f5fa800369e1dd4002c0802683004d0c803c06cff4005e01bff000480800c9d0151e0804e081241300033c809256a1a0008408035e70005c880181751c8004c0800e59062430803e08010a300130480645ac6b401be0821e2d0007f083ee01a754012226245000306af990001e091634002a080010f00e9008028243ff000560803bb7006824801c028d7c00200356240156080141b0080e08010,
  0x8002e3357fc8805877ed88003e3a1d44008e0815d2b000c90804e54504c005a0800089186d20809608000d34958f480720810051000810807808b6e0002cb09cd8001e0801813002f5c807c099802b0000248002080d94f007e708028083693b000180807e0800133078564801e08001c901a74880660a9bf5700000c80420891de10000a880aa7a76bc00ac2f907c0354080118300497480380840a400360ac123300000880420802d1f046d6c80aedbab68006abe389c000c0800071090dbc8062055858000a0802c5900075c805a0806ddb00021080e619c53402b81fa62c000608162c50011a880a2a700d4000c080bdd10002fc8022080068300b20880020800883024f0480280800869017bec801890a1f400b40660fc0060080394103b04c80a80e8f74000e038410002e0800ceb001fd480187cb48c002a07c050007208000530800287164c05005a08001b100b8988068,
  0x51184800080802dd306dad8805426c9300088080002b2a0e4080084b21b0003408004630035e8805c01ed100082080444b001f8c837208020510cfac880bc02b99000a2080b11100ae2c813c1c8d74003204b910000a082aaed0006548032891188001204dad4000a0800067080024b1fb361002a08042dd02097c808c08006cd064924819c0eace4013e6a0a40008c0802ddf0010b8800c08009f50046108012081171d000c948066133a60002851a47000440800013179af8804608001fd01dd6c802c080116900a09c81306325ec026604f778003c1459c000120805815000334803a0800a21001f38803c094a100018c9df80000808016eb00b59080823126e400b6030a0004b6080276d0078f4800a080275500e580800c08026c3001068800c500f1000560804f2501922c800c042d9c000c0803ec30015d4802e08004ff44da38808408014cb17bfb0808c,
  0xdc7cc000402c49c0024080199912c4bc8018085d34003217b270000a08000c108000e90853d5000608004a9082890800c1688e8005a080d171000ce480260750e8004c080010f300ba08012082cec006e0800a6f0237e08028080006d1a0af08078080e92d0003608098068d70007c9be9680042080d6e100069c802c0800d2104da2c80720803a31044998801c0800f29117600802020a140007e1582dc004c0424440044080153d0c78ec8016dbb568000e01aa94001005eb84003c09930c012c08000651d3ba4808a080918500073880aa080015100ab94801c084268900029480120de5e80038085d637000158804e080028107e364800608021950c58d08112096624010a080052f03738880722c2bc4012a699ba000cc3b914801d07ad568005e05fed4005608091bd002680801808020ff0123b08010244e9000241381380030,
  0x81a0a100017880a20802eeb00517c80221a703000d2080550700033c80782b953c000608000c70197d0806c08039e50008b88018bb7ce800f2027d04011402a29c000401b03c0012509f70008c085247d0000e8802e22a5d4000e080035f0aa980820808011a7084e10818227d4e4017805601c008619e5f0004805dca00084964048004c1df7c0000c0335b8001e080062b6acfd4803c0802335011634806c03d674000c3e529c00a2d3d7c0006e043dec0016080962f00772880066d7a54003c02ecd400660800b990023888042081070b001e9c801a0800137067670803a08009431537ec80064b885000dea039bc001e04459800020800f3100827c81ce08000bf0228c880222639f4002a080001f0dea80800808dd6b300007080066e960c005e095f62300001880c808123803ae0812be90001f481d4,
  0x1d0840002e08072e3001d7c802c1aef2401743080cc0156080085f00989880de707384000a25e16800060814765000924803c097b6c00a808028970cd8b4800e081a0ff000928802a0bce6dd000004801c5af264006c08016e501449c801208004c7253650801e080024b163af4807e5052780044080f941002ab0807802348000ca0800c3102c6348236030980001c080063d25ef7880200803ee702c76880180a38f800b8080010103832881c208005d5095dcc81b0075e7c00780800337011a6c80aa278bc000040938d97000018800e119e24004205274800640800e6b003ff0806c08014b1052c988230083ac010000b8805a030314000c3c99f40036076d60005e082a040002080b8a500026080460658bc00922237b001560808c5d00034c80060ea568004802c8a8005a0801ff3004cf4804608000e508002c501f42900c80801bf70ebe888030,
  0x81bbd50001408004080021d00c43880440808d41001af081b4080118100202880fc080c119006f908368b00c00000a01aed4009e0801aab00839080280817f9f00096080200801aad1345a0800a080026b0800347014c4d001a08016e104ed88801005ba58003808008050809a8805408000e30103a080100800d2d071e80800e5c7adc00641e969c00f807081c003a0800e57403f088198154db8027608017e108f184803808dbdbb00002c807e08750c7000050800a020ae4000e084b0b500008081c002b800013e0e9bec0012035ee00060179d60003808006df0059b0801808006f1004400803c4aaa2800821199f4001408001d312b75c803008069e50054ac800a0a0c68001a3c6254004c0878c4002c08002a1018f2c802408015f72c8c7c803034aaac00240828ac5000d1c82fa0800b930105e0811a3fcc6400581c4f94000e08030ef011f20805a1f0eac0036,
  0x800f31003d00801e091c2400a60453d80054083783b000210843408f4980166082162300054c8012061008003c08046e5000f00807808002dd12e670800c02f688006208008510589948012080005903d0f0804201d3540012080026b38892880ac080172708e0b0802c08053410042e880ca0490d4001e08000250d4418805034e51800584a5d28000e08006534bd664804208030d102f9c880ba56dd2400100801da700972c801208000d308724080320805beb00040c80040903e650000248044080229d0010548360081ae9d0000f4826a08002f51fd66880340800a6f006b7080240800445063ee8801432dca0002aacd7a400a00801b4100f93c802a163158002c080d0ab0005e08016132fcc0048080e279000f6c80ba0398700050080083302c53081240801b7f0bf1a880de6f1494005a08002230193c8800c0a2c0000a40e2d1800181a834800300800233080024b035ae900b4,
  0x970d88037208001390197348312080595700048080de0794dc0162080063d0d650080a40802b6d000a4880180a30bcf000008801e172de40016bdc5a000ba080cd5700030c802a08028ed0032e88020051b78001e03ade4003c19cacc00240803cc70003d480340813c870000cc8014192fdc001e080c9eb004390800a08003a902f3048044080177b043684805a080c27d005000817208000830413ac824c08036ad07707c80240802f27062f4c800808ea3c000c0240dc003c080004f04d8348076098e50005c0904c450000388042080232900175c804e08000e508003010299d9001e026bfc005e0800cc700fae0802408018c7009708802002e478005a0d37fc00181a672c003cb143b4003608083dd0003b0800c0800b99249668803c080c731000500800c080308500132880fa080071f0101c480ba0808f4b00a980802a0f62ac006844926c0076080021d18ab308014042bc80024,
  0x8004250272588054027000000c08019b101c81880127437b40002488140001202900c001e08111fb00086080cc08177e9000308800641e94c013659d6f001e2026a340054019c4c00040807fcd000e0480020801bef0098f880520804d2f00048c803008186e5000a8c802c0823f630000ac804c0800a8100909c807a7d3770000a080006702afcc806e827500031e080149909408483600ef39c007e0800959406208805e08002590488348030502efc002407347c00067d9b68003c080035b08004090137a1006c080153706c4c880a8281ce8000c53a8a0004e0817849000744802608001e713a31880348f3e50000808004259d178080346dce78000c0800ffb0aa10080e69c3b7400480800e09081afc800604026800463f4224001e080134f0a1310805008001610800251017cf10004083a2a70000a8806e0801f9707f1a4807c0243fc00420800065080008b15a7110024,
  0x803c2901faac80120803b7b00bc70806e08023dd013dbc800c0802cc0066082d6f70001f0806a0800cf10676ec80ea1491a8005008266a70001d8809a2e2c540038051e540108081bcb30009bc8034080441700783c80120287b8000683cc7c00380a3da400220802501001398818c044f7001940835ed90006c8809608001012fa77c81f008002f50578dc80f223e52800e4080417700a4b08198080164f07dc60801608015b5006c84800c0804d83001254801408013ff0ab6048046155ad8005a63048c00200295b400049340d400184da54c001a0800c95129f68805a05fe0c00161000013643ae880080bbd0800b81a3f58008a080065bb1876c80842f6f64002408072ef00330c80560805639000b9883e8035d48035008002e7080040900c359006c08387b5000050800a080e6d500021c801208022b712e5c8803e1456040028080009d0256d4805a0805111001ba88018,
  0x80a5970029b8801401a770001808072a3001fc080a005fe8000180f6ff00056080013704116480120802f81022780808a08801bb0000648022b023c80092080264b01f16c801802d0d403820a7970005092f71002a0080004703bed0803a080109d06d58480620800a4906830880040802ae300dd70803808561e5000140801c1ed7b8002a080c179001a7c81340805aa3000b8c80c03c64dc00460804121007440804e1631c400060801aff001b4880140800abd6f637080880c0c60000c08000ef029688803c0827adb000810801a039a24001e08003c7032f60800a080243d0037a480606c0d8c00ea49972806380806601004c18801e17933c0036d8cd60000a0803b0303d7dc8006298380000c08024670009188012030c3c00086336bc00223bf8b00024080700f0013088014080c64100088080240804e91001148804c0ca26001164d38640040,
  0x80016703db808012083353500016c802208001370736f8803c08b631b0000608026080003d080007104054d00220800c0700231080c2083b43b000074811a08000a35b3718806640756c05ca087e0c500003881d4082063b0003d080301b2510002230f5dc00089e7464001059217c000c08e5e40030051774000c0801ec10520448018081d50d0001448006080089f030930803e04e71c00ca02c820003c08003fd007458803208001e7080052f00fe85006408001df08004d501da6d004e084ee33000120803008012b91536008002082d32b00005c80760807c37008bb0802a0800a750025a48006080486d0022508018080022302a18080080808077000550805a0aa12c00040800e1d0aeb34805602ea1800ee080a1a500060c851e1a90b00142042c840086080549d000f20802808001fd080024108e9b1004e01ee64006608006f10552488026081d6ed00013c805a081a23100038880e208002658466b480061f8cd800360707ac002a,
  0x7ebcc004e0800377521b60805801fdd00056080b477003904801208d9bcb000020801c0804d33015d38808a0804f7500194480c01792ec00020aced000120801ef705c8dc804886f134004808000ef08001073c5465003008007b509f67c80480800e5905bc2480060dceb000282790c0004e177e7c01dc1f09940078177c140120080136d0479448058059664008c080025703244c80f0b5bb5c000a07c380001208007132a14f4801a08034e100087880400d7ef800a21fece400120805dd30156c080c06bcc4000f275e3b400340801669020b74811c251894020a080017f009c6880dc8f9c1002d20802cdb027c4480160802e2d02682080380813b1d0007d080660620b400345cd78c000660315000480800757005a6080060c456c001a08069e3002a20807e56c3a400580802ba5000594804a08020c50323e0800a02ed1c0026,
  0x801b830037d080728b3b1c008e080007f01d1f080a41d8ca8003c066d7000c6080197915a334830a090150000e1ed31c00041876ec003c08000a301f68c815608009770353b88398080135d2901588030046d6800460808ba9000234800208000710bbc88801c0806ccb009990800c080149f240888802c0800ad938222080100810f5b002d00802a080963500faec800c0800be10151a4801808466e10002c480240800761001fbc8032028fb8009c088b80010c080e34d005c28814668b964004e08019cf001dc0815622613c001808000f108001d31b18ed0088080061134cb9c80360800c0b004b18801408054d10002c080100816a9500012080240c00a80066028a3400560804b0d0024208028b717d00132080d7a1000f6c80a40800bf5001c6c837608002ab07192880560800abd3b5934801802d52c001c03e0c401863e65f801ce08009897344e48038080085d0b8c048046080074b0119408002,
  0x8034190302088036075dac021c080033b00e88483fc0814d710030a4804602367000180807baf0004e08012080025100765c803c0802b55001554808a0801543348810800289074c003008037f100860c802e505ef000061800005b14074800c05fff40026080137b1e58c0805e19c0ec003003d26c0134080dd5f002cec80160800f0d00b2508008080003d0800049066d01002a080085345be0c802ea71c9000060836f77000234801408596d500023c808a01e72800100800d871f4dd8805608005ab002b4c801008792400321173f80046672c6c03544598c4012c032f04011a08010f3001218837a607eac003c08921e5000094803608021fb0090e08010080422303ba008042080037177219480180a07f40026080055d00470080120d16140034027e4c00200ab2e4002e023e38003c06ac2000080800d2b5b02d08036080a11b00037c800608002c5009b088024,
  0x800b9920609c80100808e75002a54805408012cd191c4c801a080017501ba00804008003df004f8080246dda48006e52d3ec003a080007f048798c04808012fd02a228801e080052f00a16480185a55ec00480727a400081136ec005e1499d0001a2951a40052080009d01678880123449040042b4dcb000ec5ef268002208004550f17948384319b3c010a080035f040588825c5392e00012067a7c000c08005bf6a4874801408002390071ec807c0815bfb00054c80140202f4002a0801e95089b488058072e28002a98c04c00687e697400040c9c5400740271f400222aaa4000209c4f00003a02ab64002c06b0b400ac0771cc000e080066500bfc080241cb45800063587fc0034082824d000d748012086c6050001e0806216b2bc01da0a953f300000881060727bc00128990880020,
  0x724df40032ba52e8002208009590202bc805a08026b3002a608074081032b000c0880de859aec003a55d6880030ca2438000c221cd0002c0800e210902c880227daf84003e0800ed50066f8804e08007c900fe6c8036080049d08deb080160fcc540018135ef400180833d4500018c80120800035104dc0800290fa3403340801a8700bba480b65791e800b808002e3021bb8809803897800f40800269d1e5608122080008b07eca480b4122bdc004c79f464003602ead00006080649f000f3c803608000f101b88880320433f4004008207a90011048104080577d01ed9c805e080a8370082b080321367d4004e0801525010810800c0802ccb006088804813395800100801f0d001068806c0800b29b24f10821e06dd6c01ce0800269007538820e08401e3000054809cd13ba400180800371155c04800603343800600826fe900016880080802a25000548801e,
  0x8002b35e57e880720d06dc0060b7878c01f61736580156080083303837c8030053a0c000834a5340006068620004c0201480098083392f00005880460806e9500870c8558049aac002c792adc00a81158bc00340813d51002c94800e02045000040802dd3011598807e0800dff009a8c801a6750f800460801ba70055bc806012e9f4009e45587000180817cb7000ac0800a7e3834001408005e75d76b4802e080279d001098800e08011d1005464801c0752c4000208217b7001010808a08f67400cc0800e8700124c83783227e40408108bcc004008000fb08002bd01599d003c0ca3ec00060eaae00042080006da35a5c80080808eff0024ac800433a97400e4080015d3122ac803053dec4003608033c10009908008180920004608017bf00b16c801204b270004a080283f0108d4802808052090009548080050f140028,
  0x695684005e08025bd016410800e0804541000f448048080db55002344804e0805053000cc8812cd5bb70012c080026b015868801c080011b023280808cc0e4280018084b6bb000428800a0800e8f0018fc80120800c254161008006845fac001a08009f7934840801c0af458004e08000c512ef94801e08022870013b0800c08099290001988062276e7401ce08117f7000158823208005512404a4807e080020baa4df880900800851022c9880c208030d70010c48192080127d00b630803c08015b50037288016081212500017480320824ecb0003c8803408168110002a0801235067c009c080438b001584801a092c3a3000010804c08002090c1bd8804e095e53100002480681cde0400c4082dfc70002dc8032080f8050003e0808e0803275040c2c82d80265cc0246080220f0dbc68801c044010000208befb7000014800a3f8658005401f5300030074b500032800644004608015f70805808066080011b10f584800e,
  0x4566bc00120800d8b0a1a70802a01d374001c0800617006a74800c08000f10548dc8056081640f000c808004081574f000108806cbd2b20002a0800b110048fc80620801d6300125882460edcac00180223cc003601ea60007808129d9000250812008084cd0005f08004080832d0003188042080006108000a308c06500840f6a1400da080062f02ffa8800a080143307af94808a08008530ad940800208006a38e3154801c081bbef00018c820a08004810348f08068041b6000ee080227f0459e480ba08020890061b0821c0801d690ab6d880c84b878800fa080330701ecb480060802b330102d88060a3a2c800da080079f028e14803444c15400082c6abc0054080592100644c80d20849c93000070800c0801a23003b688012080e94b0013f480601ca11c002a08002e77fd50080281c5ed0001402be0800361bf784001008010a301caac807a0ce91800b40800eb700812080d008017d5050a00804a,
  0x8012af2627308046080010f20b41c800e5a0278017805818800320816d170026fc807835eef401d4080033704997c805a085928011837b73800921056dc006a080003508003ad0ff00103fe082aacf00005c802e1af62800726d2984009c0806e330005c4801a1f5f58001c0cafe0000c08002c50151688042080085131a6dc807202f160006e30ad3c0024080092f07ed4c80228fd288015208147e300013480dc080122b03e19c80e60a1530008a19a6540072057fe800780c0478003a081141f0006b48024267abc012e0801391001c70810222280c02d0882964001608002833096c08030080063d6f012080980800e2f49e170806c021f58002808051a700079880241700400036087d0fb000024803242f830003408001a3009a3880184b1218003c08000c123b1a08012080092b185a6c8080081bad300148c81fc0805a0100948c8128,
  0x190908004e080b0fb00024c80e408035e700b004802a0801b47006690803808018ad11ede0801e08001c112943c8034080068504383c80660805e49008670803c080050b31732880320c25a7f00000482c808001f700f0cc827e0432e800060ba6f4001826cd04001208006490030e8801c01b9f00036b60214007e08392930000a880e008003e5080042d0047f901ea03947400961fe768008008036e90652488048080007f116ac8800a08008530ca1f4806208066730003208022a51efc001e080009d5fe6e0803808009f500b450800a118a64006e19a50000362688bc0054c6a2d40070420b9401b208011ef003a58812a0f261c00d21b93f000e6080de5b0050e480600801e891105b480dc0800e2f00231c810806975c006608002cf045630804a03cd0400040c741c00c0080028d0e54dc803c0808441003dbc8008273acc00060805d0b0157a080d81409f00060,
  0x84e8ab0000f0805a3b18ac0002080038b01109880061e556c00c4080549100c80480060800dab001248804e81a32c0006082652b000450802c09f368002409c1f0003c0816087002cc88042137b6c0028083c5db00003c800e0e66380004840240000e080c88d005614808202ade00056080a4c00060af7680054080022d689a40804c16b828006808345e30000588040080066531f9088044081199b003a708058d33aa0001a03329c01ae06e2b000140814d73002318806a02394c001e063fd8004a0800935066fd480060802b69001dd8804005b0c80038080854f0010b883b40817ae9000f20801e09b42c011801ba74003e08881ff000028800402a93000600801ca3070e90801408610750000c8806c08003df07a41081142d4958022c894270001422eea8001629a3840012081ccb10007088012084a0b70000fc8006,
  0x80675b000330801a080869900422c802a08000df0168b88064287e8000200253c000064e47740022396c900006080009708006c502cf4d000e82df68006a0803437020f94804e080074b1620a880f21b25c400a218c470010608015170018e480ba0816f130000f080a83fde600524080486d00284880186b55280016080082700da348018080060d02e3a4802c2013ec001e0802635073838802a0801b6500166c80222674e0007e6da6dc004a080876b00ee30802e12807c000c08083ed001d94800807f8dc000a12bad80020a18898000c021b2000d008001cf00cfc080120806421003b4c80860802cdb003790801003e2b00048083ac4300006080a208011d1004f5c80320803191001cb88040080214912a248804a08003df003e0c801e02fc780060080032b00faa88022080010704c08c8002073d6000060800d8b001cac80b208381d9000150837e29c6ac03d2,
  0xc6be58000c0a8b00001e02bae400120921a000dc080074f015cd8816a4097bc002208010c108ac90815ec2164c00820c1710000e03937c00840832c05000704803608002b33575808040080ba7900120081400802627005a80811a080397900103c805408001910ceaac800a0800d4f0b6070805408006ad0126a88044080a6cd00136080ac1a19d800480533e800683ab188000a0804f6300057c802408005573c53dc801806c86400140f691c000a0de66000ae04cd9400267daed8001c08005ad002a00800c0808285004a88805c080538702123080420802fdb00511c800408006bb021bdc8078080067f00621c81400800bcb66411480fa02334001ec14e6f8006808013af25ad6884ec0802419003c40801020f2e0006e1161f400460ec3e80030032268000264183c00100800f0b002274800c083aba70000cc8024080254f0195548042,
  0x8011c5003a00802808011f5038b5080120cf3840012087854700016880081ed3a8003699cddc0016083862f0000c08006080003b080022d3849250050135574014a0802ff9004d8080cc08002a5008d88800a9393b400cc8c748c0096080020b01ba50803e081fe5b0001f4801208066890012b08016080763300d50c800c0a64ac0012080153d00b0b8803c080026b00bc70805a025a94002c02216c01120806e7b005ca08048080006708bdd080de034a34002a080012504ddc080ec0801e0b03531882ec08001f7051ab0808c080016734418880b80813f490035b8808008006fdb0e34880045353800012080002b8ba634803e08086d700112080060800233007e2c80167d8ed8029a0807f63004c7480380801d0900e78c80120c92e000420803b2d01594c802e17d300002c08005a706cce8800c03ad9000cc031af8006a082e8410000b480b408028490012fc80fc08004c708c70c8192214b600044,
  0x80b83900025883560806e030077cc80c66264a00006052a8c00040801ee30622d480623e7e980004080f5fb001f80804408122ad000338804e0378d4002a540cf800166883a400540801475232f5c80600800d21001e5480c6080005308000e93a4fb9008a080038b080041b00461500120800b9b10f890802a081ef6b0005dc806c0c9fe40020080f86500260c80181e63ac00b8d912ec04d491227c00620254c8015608086a7000d6c802e02be30005a0855b65000294801408006a100337c803c0807b3b010f5480705afd14001a0800c2f873c08800408000d30366c080060c435c0014019f9400240801da702b564804c0807115007314800c1494b4003c0800b65063234804e0800d01012480802a3b9e8c004417a994003a0848709000450800c0690780048081387d00229880ec2bf0d00040030030002659f9d401a208003f5006f60815e03d98404f2,
  0x169570005e20660400485c5a1c00fe5a27e80010d84fc800e006cc880024021160007c08033f100175882c07942e8021c08006c5338ed0800408005510b3ef88006080e8330005f480420247c80018085af850002288002080004f080009754c8ed00646c878400187947cc0054080118100252c806e7ea9e80018835b88004c0365a0008c3863d80220080594d00aea8802a0803215003294803208385eb00017081de080112701155c8134080085100790481b62b67c00006aad35c005e57bc88001e080029500c87c80360807655000570807e4664c40060080671900042c80f84e973c002a02ed30006c979f4800600800bcb0078f8802e08006c50ad4cc800608000133bd210802a089704b0000cc806c06c9e4003e039bd8004e08020a1000eec80a008009e3a94214803008116dd0002dc80aa0800e2f12402882dc08002a50348a08064,
  0x83120402d8134bcc00e8080020978458480a80805b6700045c8006041c8800020801b230051a4802a4fbf2000300800a5718b8c0804608ea91900003c80f20801795026db0803a08053ab003d2c800890ffdc0024080483d044fcc804cd7cae40012080003b0b4978800e080240b021454803008a8540034080023b65862c8078080004708001bb21b34d008004b94c005a0797c000ae080fef30016ac80b208016750cdb0080bc253e88015408013df0a06e0800e959914025e08016e10075f881b60800191032c3c800408045a303d224808a080006b080055d025081002a08078a100b844805a08086e900d3988050442588008e080059f002ed480c208009a9018608809a79670400060822b1f0001c88024083522b0001508042035f340068083ce2700034c806008003c7003b9c801c080062f00d98c825e0800653015558801408007090036808012256abc00066addb0000604184c0012c24da00048,
  0x80127908d810841c081800d0024388052080033702f8ec80060800c076fac98812ebb6f9400600800df3001c24802208008150661f88002287ac40028080cd3f00299480541ef5ac003e3f4d5000040803be10015a8801a080539f0076348016080161b0017288038080762d000928801629bd64002608031450204a08100080011502c2208260114520007847ac500384040d980102260a5c003a1634d000380850a8f0002c0805808004eb025410803c080083f0052c880260f7db4000a0800d2b12c9d88030080160f0043c8805008009353734c8800a080139f2a2334803e0801a6b01d1c8800acb3a540048080016f15429c807445d8ac00341a627400360814a01000198809c0800025063ab0800c08005d138674880240803979002970811408066f5000288806002adc8005a0800f47019dac801808032f30019d4805479ca4c00020821ecf000208804e05489c004c0819397000bac8258,
  0x7abb34006009574c00d8a58cb4021c0800d8d02bd54802a0803b8900c33880520aa82c002c080028dce81248042080009708001f7186909001e02210c003a0d1aa80006628344005a0803775013488800c0396c00080080f2ed000f40800458219800140800293024bf0805808039cd004920800c0780d8000c08009490024f080360800b8d038b5c807e08e247b0000188080081ba87000b08805808017090025088054080214f005850802658bc5c00fa080127d03abf082cc08021410043d883400801bd702a468802a0c0f9c003e08069290029d8800608004a3cbb63c800420fb2c002408006fb093c24804a08012af000db8801c0ae2a00002be99940004080144d188304803808034450093d4807810cf04005a0802507009f808046080097707bd448150080019108007e1009c5500840ef874000808011c50228bc801e080125303890080360819d210000ec80180500ec00c4020fac00f6,
  0xc4150022c257a78002c3388a0001c0308b8003206db64001608002697e6d9880420802c0f0033b4807a085c1830000a0807c02a618006208082b1000734806001ae54009a18f7500218200d800004098a44100001880020fa174001e0809397009488808808009c701eca8803c0802cff019d708030a6197005d82d40a0000a0831aa7000054802608010210577c0802446adc8004606f7bc0002052e680012080913d007484801e026b7800287c0788002a10b8dc001e021f48000e08011050130ac80b88f904c02c6090adf7000010801005403000384170800040080180700450080120800161118cec8012975c48001e0800dcd06999c800e08003370148608012080b5ff00019c8024027184000c08005f300562c80120805615004228802a08479e70000dc807c080010101fb9c80ea02a9480330080055d13fcc8813a,
  0x80150b0862e08008081854d001c10801072e550002408003a1020d78807a08072190098d4801034422c0056c565d8007c02bfb000060802afb0023f4803008015290c030c800815a7fc003a0800095083dc0800c08005ad019de880540800481080062f00360100088352b000160801021000edc80360800683045408805c0813d83000320803605ad9400360daca8007008018fd01cea8809008091c10073988032048934016c406cec039e08004271dd11080300808f9f005cf080160846d3b000054803c0815f91000114801a080959f007198807c449160018608006d900321c817c05e2dc0004614184001e025308004aab930400240803fd301342c809a0800af30165d88096d2d4f4001a8aa748001e088bd7700001c804c08004fd0033e480180f096c000208032c90006e080ea798b54001e369f1000ba080371b00053c80960ff7d001ae0801349411c0c8002,
  0x8008330023dc806608052c90049508020080e12500013081140805a110216388138961ac80210c7eb38006608009850647cc800a8bdf880524080062b0800805003af1000a0d1cac0024080036d76a3dc800608051a3000e88801408000953df400803a088125f00006c8018080247f0b19fc803c097c8c00124068c0000e031b04002e08004250c57d8801429a9a00004080abf100a5d88042080041900e31c80a40e1b6c0004046734006e75ae38000601ad0400240800f315b2d54803603506800280800a995333e880300b7f1800385cc9a80042115c64001c08056ff00408c804208002f902e3c8803c5cc550007204acc40002c0f7b80082080146b0046a480a82d8b5c000220cef000040801b5900ab78800c0800047052710802c029fa800d602a7bc00500805bfd000d64804804af9c010c033e9403a4043814047e,
  0x24ee0004e08006ad0022c48018082af950007fc8004080156700b85c80420804c57012fd8802c08ec279000010803c1bb9d800600869527000098805e08256e10000fc804208105e90001988042080006d02dce4808a02c3a0003608000b308001cd11a62501140807195007d34828a1fc1c8016e0801a69000fbc801c2ffd9c000c0801a7d012d5c80080800be90106b4803a08012fd08d4c8803c080540d0002d0811608003b967bb24803c08723b50000948022080d397005d7880381b612800400802ba9005508805c0800d693274c080104fb5a000200800d0301d8a08282216e6c01c6042e70040201eb34001e4bb55000182162a0003801b5b0004608c812f00006c800e2343c8002abd71e40022819c30001401988800c4be05000002022f3400700812b11002e74804a0803a2701fda880460800281080089b0080c5001e080033d0057c0807a08010fd30cc44801e02b430000a,
  0x8011a517a43880200ba51800540824727000200804c0807b8b000d988002640d44002431a5ac00060803139001f708022080048b00423c803201dab800520800283005d0c80020801a3f051940800c0807885017d288024080022d01e820801c02188800020f687400661d4da8000a0507fc003e0803b450087088060080040fa7e29880040802267001b00806208013570de784802e189f60010a36b90c000608000fb0116c080782fb250008208007eb0b492480186a4e14009608002a100d050807417c0780016984624060e20d1c0000608036e9000a7c80160800a637cc6f88018080f1a50001c8803c08ee6000a8080004908001b7126931000c08033d3004938804a546fbc001608000e52a8898800e0823bc10001e48018a6394c0028150bdc001e8eafa000d204f5e4003e720c40003a8ccd84001e022d70007808002836085e080e0,
  0x24d08007808ffca1000018801401e5600034080025927c2e8809008000c1080018d1991e9003866d5c800dc0806faf0011d080620802f050020cc808208004eb00c948811cb94e90038a08023ef006584826408020c50127b480840800925001de48046080078b0e6400800615e91c0006027fa800240800f4f00b2208018080ec2100165080c20375ac000408217f9000114804e023988001408064c9001220805e0e6f4c00ba0800409009150808c0255f8000a220b3c0012080006d08007cf02f2e1000209ab699000014801608e883d00003080120801d21002724802a022458005c337cc0002e08000e508001fd1a106d002a08009d900bbb0808a080a1fb000a14803c0800b2301be04800817d664000a080b26300b8e080360b682c00b0080e2c900029c802a1df74000b40ad1880054050c9006400800347008f10801e680acc00120824b330001b0802a087897100008481d40802beb001d0480f6,
  0x801a1718123c801a08016ed003178809c08001f3054e2080d608039910005ac802c080043f08005e70073ad00600b3ad4001808035a1001abc800a08005c915d75880360842ceb000054805a947c8801560800a850bf75484d608001b1024b60801001bd8000c0bdba00002a0803c6b000894801a08583f7000038804c039ae000b021b380003a07f5b4002aae7ab8006e01b1ac003a01ee580074039b80002e0800aab00d9bc800e080890b00276880040805ba3005400804a080004908001af04cf250046080243d01ea20800608341470000e4802c081bfef00028c8030080096b001a2c80220637f801b8047818024008016db09a588800a080006b02a5948012026730008636573404ce0802b3d005b88803a080049307092c80023149f000100800bcb021bd0808c08003f139af48800c0800b5775ae408052023b74006048b07c003e0801583000be080340800335004bd8803e01d2640022,
  0x88bc540048080017f013e0c80080cdb3400420e6cd800105f3778003008007130408d8800e081b5c30014cc80063d00d0016208002d70be2ec80ba04001800be08013272142fc82580a443c007a0803b230011f8806c0800a85a89fa080100806791000240806c0daa78003819a788004c8aa32000060cc18c009e08000df07cbe8803c11812000420804f9101c06c808a080052f003c9880b20802e1901d22c81ec0684e4000c1758fc005a575400004408af2800280800251b85e88800208abfc500001c8012896900006c85f68800301ef8680034080024b0a24e08078039990036603627c00b60999c8001e1d10ac008418e5f40028d9233c004e28837800380b6c4fd000008805a08015370032248034813b34013405590c02040800cc705032c80060800db74dda00801c036f78001e,
  0x800d210029f4801e081bd250017e8803024de18004208452390002c48036047b980018080179b014e088012080033d008c64801408005650ef3bc80942315dc001a35cec00010080030500cc608194051b1802381101d8001e78efdc002408010e70073bc810e08004c10f35588020080004908000b306911900300352d800342af8a00026082d3d700007c80100832257000054803c095f5e900000c805603205003e20801bd1005394801408a164001e0800337006628801864c718009c08009a3006ec08012039484003ca049ec007e131dc8001808004cd06e3688010299bc8007e1483ec002c080082118811c802a23a190002821822000a808008cb0e649080c0080005302ffd08048083aa17000480804208134830000e4800208037070088b8800c0805f9900056080ca0807de90001ec80080800ffd004354803c07d494011808002ab08002e700941500240340140078,
  0x14ba6800ac0802a6d018cf080c80801f39000d408012080404300260c805e03ff60004e08022030051b480200800c7314188c80b408015050326e480d203a2b803123f0c14000a477840005008160a9000320800a01c9440086131980002e4bf834004e080621d0003a8806008011c508dfd880240801025043f808086578b9c00d6080003d05da0880480800f290011588072080cd97001bfc80060245b8002a20865c0006408228001802b5a8008a08003d1080044900902502060578f800363dc024002415ceb400ae0823e55000068807e08009e334854480cc1512dc003403d41c00060800be132b68080320eb4240004080021d5d452480c63800003682198811608036af025544826e083b9230004808026160d3c012c08032a701bcc48016a5459000304bb8b0000e02075c01c2ad1d70008a0805689004e7481c808001252147b48034,
  0x80207d000738804a085772500005c800a046e000194083caf90000b880a808002bd014758801c0800557803190805a08293ef000dbc800c10a70c0018148a040054ce8f14003c211cd400201791d4005e04b3180042083ce9f0000b48014bee2a4028c080009d04325481ce023a18000808548ed00005880766fc5ac00840803d7b065b5c8026063308000408000650712808008080acf1001fd080c60801c450405c4800a02e1d00008074fc0001e0323ec00ea322970002a080138106a09c81cc0800da32b8abc81c208636710000c0800e01b94c0016080030102e6f88002081282d0034cc800c0803d790004fc80ae01c18000160800a1f04070480aa08d40000480802c5904a59080300835cd100019080580e076000a2a629e4008c0800925008f0c814e2d1ae8002c08006a300d9f080a0080059f02a810803c08043af02e788801a3086a4007e,
  0xcc5b230000048010080031d036b648036390408003c052140000608026530047f4801e04ef48005a0805281004a4c800e036068007e27fbb40058080385700411c80422d1b180062080201b00239c817208002830167d080380801b4f026ba081000800e590058e084500824acd000540809008001af06b2e0804e080021d04e8048068a12a74001c0874d3b000024805c08062ff00c1dc80400a7c84d00000c80140806b9301f94c804813de7c003008104b300460480701852a4000e586090002205103c00140809167000854803408005c91b13a4803c08003b32a89c480a45ad22c00584ca064000808064f100265c8048080569b00b5ac8028329eec000c01fbcc006c082c70b0002ac80446eba5401da08014b100b1b08198080089b0036a08292086f7cd00003c80140803fe9000d84800a08026690a104080320800f25361dfc80360808af1000ef080060801a2f1382ec803408005e7026154802a,
  0x809c6700f41c806a01acd000020808a4100535c8052b316a80008080079f00390880669ccb4400163d0b0000ba0800455030e948098c9622c01740800d2b0012648532086104300009080080817d19000700801ea72d2c0024080247907e454800a7e87a800420b89bc003c0803d210006b4808a098ea71000018801a080565f001f6c800a0800c0b3c53d0802c0b05a800460862f2700005480120291a8000c080022309b310801a12b4c4004c082106700158480060f6d38002c0800925339040804c08000492a0fa88044c9eae0000a0801645004884801e092250002a0803833002cc480900818b65000b4c8038081306900391c800a0800af327fee880260b90cc00ac0800dbd00ec0480de0800d81006468854203182c01ce080061f033ab88174045f7000d21085d400100800aab003b1c8006049c20000e08037a302d8b48040067ac4000208026cb001880801e,
  0x8142430000c4826404c2dc024008011d701c4bc803c0800d698326c4804e08049df0017a8801008001b707b4988006d8f1bc0002119678001c0976800098080031d085130800a0803307054c248012091de8007a088cf5300001c80ee08006f70065b8803e0800acf022d84806a0800dc70863e88068080016108002c502a21900601311e80022080020b00b5d480780815bdb000324803e080046300e48880047b1530001e03371400560215a800300825f07000a1881a4616ee0009403b53800545b2f90002401f248003e24e7c40030236914013608000bf04164080b62824ac030a2961c0004e09c00c00560800e9b001c588100080008b0524b880f8c7ef08003c0800c070eb4f0802826d6c00006083ce17000084801e4352b800900804973000b88801e24759c00b405349c00740800b890027d4805a08002510074088064be5bd00026,
  0x808509003f1c80ea0806265000520809a081c9c700011480080806d4f000514800c08019cf0048d4801002ed3400240bd51c004a0801aab2214b8816e08098b100066482ca0800b93001eb8800c0812d91002e40804608001cf0d63bc80360801e0b0824e880120800e090242f48006080067f002d1880480234d801a4802140022a050864002806b19c00080ea82c001658d0a00032c7ec2c000a080374f0088088024080062f0727e0807208000830f9e1c8074b158b400040800ad91d0ba4803002331c002401d2ec0042080227f00b2e080181ffe30004a080025f116d94804e2ed9c0000c0805fc500059880520e9d9c00c808001eb00edd482e03d40640032c9d510001c080b0b100358880360800089181b6c80060e3a60003e4c2e6c0064259734000e0401c000421af3ec007c0800943006444801a08003cb02b25080040811dad0032888062,
  0x836d8000ba031e140048092194500001480223bc80800240802a2f02eb30803c08033b9008598802c22efe000580807dbd000450802a08096e500249c80320cd9b80072080dea70014a4800c1ce2ec006c0801fe70076b4802a080022d01d330800a19fd34005c8d8b94013e0800565040ad880220800d0f0fdd64800e080078d0072f8802a083adf50000dc80a8055bdc00a20800b11003700838806ed3000060808687005eec80120808563001d40822a2743340024080138b1f34ec803c080149f007fc48046083bd9d00012080020800089080028303fdcd00a00499bc000210000d313f2f880ac3544800026aa0d64006408000f102c46c8030081041b001a04817617a6e000d2101e4c00ee5fd360001a02e26400ac05a12c00fc0808acd0003b4811476e5dc02ae116eb8002e081e461000564800808027af044464801e0832e910004d0800a0292a40074,
  0x1a2d4000c5c7d5c00481ec5dc00380b92e4005808049e70046d481760ba3e004bc681bd80240080044fb215d880a80800577160bc8804603d47c002a0812175000168801e60aaf4000c97f3a4001a0800a63003cd0800c0cadc8000c08003d722ce80805acea22400280489e4000c08000471224fc80140803ed700177480a6080c5410004b0800c080406d0183d8811404d1300032080303b000b9c80887ffc440006080092f01e0f08018080007f08000bf04f801000e080f4db000cc480480802afb0311b4800a08001b77254c0801e2cb71c00f0080147500f65480440804e0b000664800c10000173a64d4802801d57400300e4744001a0800bb9007ea0809c0371180046080172716ea2c803208d1543000028801e0262dc006c0c15940088081c5d1000144841408004491425248096080097708be00829a080092338abac800608008f903b4c0800206670c001e,
  0x5ecec000e08063f5001ff08088471540003802bf90000408083d70007388002080973300256c803c087d0c002858fb9c00320378e800540801849007cd0803c08010b1457dc880720800cf70169ac801e05c5180024082e82b0000708018088b679000020801603b4fc00628a78d0008408c2621000028801208000e33f5b54801e03c1280018080464300db5880121ad22c003c09f254001808022bd014a7c8024086b833000064804801b464007007278c003c080ae9b0007148114081270d00021c803e08402970001d8806c0823911000460809a08006a30055a484340a6fcc00ae08019a3060728811820d1c8012208009590023548058081c4ab001dac8014080410b0016f4801c100000b30a32c800e030358001ca11c3000125ffeec001408054490003ac803608155030005f880420800bcb1df074805808052eb000aec8032085eff700004080060bb8740010,
  0xc2790002608ea61f00005c80106a968c0014080769f0024748018232cac002a0821e890000c8800c3ded400006083e8390000a48082080014b0f3c30800e0801b4f0050bc80a808005ad00961480820800ac1004ec08036080064d006f8480c601ea38008c080e6e9003e90803008001610800283017891007808007b5768d6080480808329000b50817808000131b68a0828e0524340156242ad800444a7490006c080327700363880126054ac00060805c39001c788024b65940000a088b6c00080800fd90b078c801e08178610008e0801608114bb0001a4805008309a90001f4801e08017410656f8819c08087dd000720815c020058007802faa80014080346d0561d080a8081a97b00010080243ffb180012080634f007c9480100801c8d000d448038052ccc00643ada0c0008088cea900007480247aa9bc005a69b6f001420810cb700495c83180a70f4013e0801591118500808a,
  0x818c9b0000d08058080003508004270a8901004e0800185080035f02f10d000c21150c0032080074b003b788016880adc001a06f2480036461bcc002e080013d0882c08018047af0001406530800be021bac01fa080062f00b6f8801c47424000480829de3000690833e18a6dc016608251090001c88072080a75900063c801e217908004808018df0158b8802c08015430068e0802a2c877400660808095004ac0803a2dd23c00720233b8004abfceac0024cb98ac001e0804b6d0005b080300802221015550800c201a78007c0808d290026a08018021ab0006e0800ed502bb7c80460800a9f00d8a8802408000fb147c00805008005cf00f260801876bc100010028830003c080c047002088807a080020b039e54829e0829ef3000078803e01bd94007002397c00f658386001bc08008e902413880360228b400320802ff9007f78833a080092f49ad6c80ba,
  0x35f9400f60804d65000528812208000fb01e85c806c08003cb5aa984802a0800b7b007328800413b150003008001e7246db084f43eedd800c0080d531001558815008b20b5000058802e277b3c005448d7040068359824002eccee380048080010700f25880200b3071300000880280d46b800020800a216ba2a480180c5e9400ca082b2250008708048080183507be408006450edc0074041d4c007e0800115054d30801c0410b80036080ce4d00078c805a0809b8d002c5880740469d000700802e3900681080180800e3b009c008092598fe400760801d1b001830802a08038dd00198c803e0800eef07cd60803c09ff2800104813f8007808050fb002898809c0806cc70075608078080172306147080f8783680044e080025101623c808c1a6f7400600800b990060f4800408006a1079584804408005653787f480280801837001efc80124bc3780012080f02f00537c801a,
  0xb9f07400c60800095080025906ac4902f8d96db800ea0212ac000e66f29800220813823000f9c80320800dab005890802a01f97c007609f7b0007ec429fc003208008bd01c210800c0801b9d01fb5880400274c800b423e890001a08073850002bc8018080139f0b15b4803c080145900cb548012bf9ed000483b51c0002801e9f0001a080016708002cf07376d0066335a500024130e58000a2e9ca4005a0800d0108fd60802c04280800301e8318015602cc440042080c94100119881961bb34c046e0a6bf001be081855f0000d48012025b50002a08027a70edd0c807208021e50d0388800c08000b3015e008096cac5c4005e0801139003e88800808004450089988076080273700137480d203e5f800300800751006d68800608032ad00912c80500801a2304417c8058080093501efe4800201ef880018080183b0385a88004080036d02e0808066,
  0x29c4700268080011517da8080323b32f4001e08014710784a080100800af1015fc0803008002ef080033d0130e1008ca8f50801ea080881b00b19c80380802d6100064c807008013df0041dc802a08055fd000f9080c807ebc00228080384b000bb08126080397900079c80e80802527000e4c803008092150108fc805008027e300098c800c0809b59001b4480042ef0ec0012090ff8d000030807a037024005802ff4c004e0dc5f0000e0800be16086a480b408022f709bf5c83e40811aef00035c800449d7cc00d2080004307e9a8802c08055b7015800801608003ad5b4e74800ca12164000608011a13b66d0807223736c002608001c9061580807608001d315890480d2080078d005df0802a08003d700ae9c804408000e3080059502e2ed0024040afc001208005ab017b48801008000a3080048b04dec900146ac360003c081afa7001bc88096080a81d0055ac802a14e2b8004e08084cd004a2c808825fe9c0240080003d0ebc44805c,
  0x3fd938016405c3f0000c706f88002808004e10dab9880260c06d4001c080202d0056ac800608056b101d8c8801815589800200800bfb6443a8812408007b5078d80801a0a108c01ce08005d506437080d00800b47b22b70811a08017a50eb1f480360801acf0046b0805410b9d8000e6c7784005a0803437004778804c6d45e00074080d9b5002728801c0993c0000201b9d4003c08001c90800239041ecd0046089a31900001884740804bf1000630803c0bdcd80032080147503831480b838b02c000c0977ac002a060f7800740800e7501c6908006080e3110006dc8018028c54007208015bb1d1830801e080832100275c80300247fc00a0cf8d0c006e042fb8004e1d17dc000a19609800e00d0f88004e08000ef56fe6480d002cf34000e2fb2d00028204b400026080116903535480ca2744a000b40320880014,
  0x8000fb01dfc4801e0800cbb001c20800e242f7400360803085000838806608005950063ec80d20801bd1005168801826fe280078080179b06fd4880060e7ff4008a08003b300afa880ae03cd4c0226077280003878d97000a077af9000d408030d1011198803a18d5240006084566b0003d8802c080022d02e3d0807008001991bb610800cb1f018008a6c09e40030b7bb740398080ad5f0016b480ac0803ec50007bc803c52f224002a080048b156570805008012b90060508012080019108001f30f2ecd00169857a000260806dc30034948012aee9b0003c21c268006408b858900003083a808000670800623041ee1004e7b0c0c00085ed60c008a08057a9002360800636dcac003015ebdc006c0800551031934801e15c160002805b590000c2361d80056050aec004608001f75ec5c08036723e34002a080002f3c90008074c719d80310,
  0x80244d0659e4800a080071300cea0800c080006702aaf8800203ea5c00580274d4004ea3d868004a0804fa50014e4802a01f250011808025bd0643e0816808034e10007b080cc0800191080049300fb2901a4080a4ff00c6f0816e1abb2402e40245440006080016100ab40806c2587d800280800a97004cf880b68280d40046080007f08000c50785a1004e04005c002008000b303677c800c081423700190c801e08e8bf5000010800c08001cf08c498801813cd68001003e808001a0801079036d94803a6067e0001409d13b90000088132080020b009aac801208002a502ae50804c86e008000e01eaac003c0801b2309c1348052081959d0002a0835c4a5958000a33b22c0042045ab0005a01b6840080046354000a08013430020e88060080575f013a58805608000290baf0480940804a5700d65c800601a8c801c808007ed00f34881c408007d30d25b0801e8cc63c001c,
  0x8fed44000a2391a800060741b4001a2563d8007c3179d000ae0801ec1017e74816a0806dcf000ce08682245f040080621134001002f5ec003c080bf33003bdc805406dee40014038e0c00340803e0500e93480620807f4b002768800c094390003408068870045a8800808030710a34f8800a0251ac0008080029306be248010080742d000e64800e0804fcf000328800a080004f0c6b1c800c0c8ab4000e01b5f000040801a2f006258805405b020002a08000970277ec801401f6f40088080037134c2cc806208124450002b08042a205fc006008001512e8434802a080151700233880700584e800e408109930001b0864a080206307108c80100800ab502103c800e08008ad00a880802408027ef00551880105c12b8001e2283840006080010f10833080860801cb706328c80960800827018058800a08008c3493014800e0806073001178803c08005b35f2330801e,
  0x8011ef02465480060803d2106187880a8080121f00dd88801418e1800090097bd1500002080a60797dc0048024414006808005e7054b5480ba080e675000140801608003d7051d4487460b386d5000008800a1712dc00126a11f000080815a5100014080840418b8004233754c000608006c5026be880100800a8b001d88804a3fff8c0028080a837003e7c801201d58000300800407004920806210226c001010afdc00060800a1316977080501f71b00070028fb0006c581bc8000832501800f41b2160006e04cafc015a4701f000740e3d88038a02c704000a3f3cc0005438f778006008000131b7e48803612c78c01460815c79000be08070080030103000080080a9d30004657e5a400626c4ca00006081fa5d000fc48024080183b001f0480660800641021080800c0a367370000088076080535d01041c8050,
  0x80010100e6d480540835f770000d4804008000e90833f480a208008ad00477080080811a23003040801c0a6e7800660801df50bf6dc80440801159218a7c81ec09247401ba080251301a4d88096080099b1c30d48060080004706edfc8044080636d00aa0c805e028c3800120802ee7089f1c811a96c420003204b274020a0808735001af8825e0800a99080ad4800c0aaa7c001c7f8924000e080085f003ec080061b682c00180803b030199b480220803afd00084080e608004a90ad68c8174082e1ff0001f4823453f15c001008022f707a274800e08104ed000248801c21a530001a0801127003a7c8040833fdc003c080001d08000251f92b500480801369005cac8056081e64d000cf880160800ce3723654804e080187f1ed200803607dbd4000e0815ffb0005a880460806e77007be48024080132d008ba4822a0800047080006703bb31000a0a2482100000c800c59a6b400260806d7f017708804c08063d9000cc0800808024b5045d708016,
  0x80295d0068d0808c080020b08003f1007c59009c0832bd90001c081000800b1b0036c08284d78e280046080019906666c806070bc6c004409b9b400640800655030eac8002027368001e0df42c002e0800dbd019500803e19c42400a20813d9b0002c0804c0802e9305a7f8802a08240e90001d4808c51affc002e08bcfc300006080d20801ea10402fc8086080448f001d50808e0813e370005f48008067154003a96b8b00002080f6df000d3c805a0808da70004e88076badd94008c0800101080028d010f55001608017f3015468807408000bf040540818c45647805227f807c002808032ed03293480784998cc002409459c003808025d90e7d9c804008027e300bbec80300802e3f016fec801e2bb2700030062bb000200801ff3004630801e0b848c007e0801bf70acf2880220800f4739e1848174087984000608002692ad8c080480800af303b730801a419d4c0036039dd0002a,
  0x3ada8001c080017f0800565009f31001e0800eb7009ef48048cd0b240080080092f0129c4806c0800d0f018254818a02cd48016408027950072108076084a45300041480c8080049d0b1494807e08052150083a8809c7e3ec001da0801e71000a34815a366168002ab1b5ec0008080f23b001b948078080089b1e1b1c801c3aa94c0068537b0c0028080c7ff000354807a734528009004e3980048080018507bae88004080010d08005d101f501002407fd28002a08005bf1a71a48102080069d3f20a080a88e8810036c045fa8000e02c80400420802fdd0097288028d5fcd8000809054a300005880a0080013d0a1988c2f40801ecb00f27080380808d910003a08004024c78000e08001f3017a4c80160ac9b000140804f850048e880120801e13003ed480340b5a6400c2a685c800280b3778010a0804787001c4c8244042fe4001a080006d092e28801c08034d30062408018,
  0x8013eb02aa4480140800815021494802808006ada902cc8086080993d002320801e0c7eec0576080035f006a4881560801fe70f8b048078028124002e30000036859c0801433d1c800120800b574fae7c8010080062345759c80380c77a4006408001a5010b6c803c08010a5018a7480c60800107014b08805008107ef0002988088276828002408006df00ae60803c080030500c738801408001755e60008016181b24009c089daab00009c803c0a5546700000c80780cd5cc001e080085dd20eb8804a0804807008a1481ce1348a802ce08110d70003248402080008308001e701fcf9001e12009c000208000ef00f1b8802208000ad06f1d48014024c44009c2c482c00667d74e8002421631000460a930bd00000c801a5dfdd00030148030003a080118301a7fc8018080162501c91480361326000066550c44000e0803ae50005388010080259f002148801408004ff0789b0800a022e84004a,
  0x8894e9000140802872bcd0004e1c28dc01be083cda50003288064080059f0a49d0807e391e6c002a180cc000060800151045a2c80180425ac005c8c510c01a2080220f007b18813808001cd03712880620287ec006c0a15dc1000014803c0804717000adc801c0800137080017505f935000c9f53940012134910002a0d677c006e080006b08000711325e100a809715001120800c6102e2248026c7b46000160800853007674803808002f5006254800a08006a3940b90801863c9c0003802e0d0016808000fb018f808048369f70001808028d9002840800408132ad0000d880060804445000714802c084f2e900020c800c030cdc004e1c6be00078080abf5001cd0806a08377090006b4807408092ab00053c803c0801e0b002a1c80182aa64c001209c2c8000a0802aeb0009b480382e7e0c0018080025f019fc4808a0811aa1000320806c0802a8b009878804608015c500f324800c,
  0x481c900010080092509021080141339d801141f6de0013c08090410107e8802c416a10039c2e0da8003c081f4710011e080100800d4f01d7008006080040f2adf1480540312fc004a0800c110be688800408000c7014250807e064ecc005c061a4400520a7c58001e0c732c000c08009f7007644801832b1c400321a9b7000969d93ac01920357a001684315700036029b8400460801edd002fe8800608005bf0800827003085001208085eb0116b88020021f98017e08007b5005c6480840802ae3000dbc80e611da4801a208002f9023a9c80c83d72fc022202270000221a727c001208001850adb38801e08020c500828c803c080bf7100936c80084f187c002a0804e35001180801c0800de5050598800e8eaa64005208198eb000108809e16b6d4008a170cc801d4080008b08000b304a991021c9da72800040800e7566c8108008,
  0x4d088c002a0827e5100064880240319e00018038f100030080090500609080b406bc88001208ff12b000054800208020ab005c808046c7a8bc00863fe138009c08c2273000050806429a4c800d4087a2cf0000408094080320907ea688234080022d034410801a080018d0800449022f9d023208005db00295881146d2ff00074062dc801540800f0b00f120806816d3900016087ebc300003c801e0801fe7032208802a0800125080016f00dcbd001a08715550000208006bea9b4002e0800f31362dd880200801f51000b0880a2038104003c080c4b7002944811802184c001a081490500264880a0080042718ffd882d8080184d067ca88204078160013e08041b704254480469c7b78001e080009704a88c805608156fb0001f0804004a8b0004e080006d080029502592d003001d5bc002a23bfe0000c082705f00058880800813e7d0004d880160800cb300f9e480620800cb5008728801608004fd63a4c4806e,
  0x4b64800020802b3101a39c802208022a30402008054080813b00e748814a33e34c00c208016bd0050c080a081fc00004408004cf02078880049f83700014148aa8007657b424017005808403840ccac40016737208000619e39c00020801b2500fd48802a2c177c0058080d3c9001824800e0800925065c088036081b5650000c48070080008304016480360802f2707596080f008032c9001f80806c08000f109352880022a792403c611c8a8008408ffb4d000010801e08003f506c76c802a0801e17019580803c08004c70091d880040800a9f00150080ae2e5a8c00a20a5360001e0801f9902469c80120800ec304fe0080080800eef054a1080040819780060080009708000ad05f029006c080cef5000990801e027264002c01a54c0034080364d001fec8024432aec00960a4a60002008011fb04da20804c1f4328003e08348e90000dc800a080008b080026902c809001e,
  0x2a2e000420800089024f2c81c60382b00006080013d00d23c809e14fd8800cc080010102c6b0805a089a0750000948010080007f08000b3079e9d00480871e8d0000b48036039ba0006808058150035b080340a61580008080061f04f258801808002e31368b88024330ce00144951368007002f538001432f990003a080160700c3e4801e084bc13000060802608024f501c08481a806f4d400962461c8006001e528001e16aa6c01e014eac4015808001cd00922480e208103cd000ca881d4080757701bb408006080d8f5005a0c800e023018004608033f1000534803e080007f03bab0806c080033520fa2880780807b35000908800a080052722092c80ce0339980012c3ceb4003c080149f000d7c803008001b1012bec802804ade400da0b31fc3000008835808029bf014448803208182830008a4801c083e14900005480023daa9800040819c2d0009c080140805c470015f88028,
  0x8003cb0044d4809408001331b2f1c8018b44b9c0014080947b0046048006408548001e08067bd0015bc801606f90000140808563009da880280800ce31d701880ae01caf400622558f800dc0800f5900f45080240945a80222a83624044a17535000ba58128c003c2e7f640002080095f92a0e0807203da84003046321c004608001070800209073e3100e408000a308004c10530e90020055ce8004e14f014001202d7e8002a04e674001208001c1080032900b171003c683e78008e08e05f900003c80020800097638528800a0802b2702d86480620800f7f012f20801c06fa98007408000c501ab00800a08028db0086f480062e266000625ef12c00240800c9d005e1c806c0800edb01b2d4801c0865b4300003c812608007c91b2dd88012080312100072c80020803e1102e79080f60802441002954808284b160014c0885079000068826e080332f00e3ac807e080028d401af08068,
  0xa2e4fc003808004c7258f8c806c08000470d1954809a08006fd025c68801aaf933c00de0299c800b2085e4ff0000cc823c0800095080033501a235001e0a861000122e34540022085281d000318801a08b91c004c4181dc00180802c93007644800c080022d0d1b14804a2aa7e000d008466ed0000c08120080146b000f00806844c9f000180800503924400802408016070f9c88800408010211f8390800e0802e030006ec80a258d33000880800059766ec08026080d0bd004ae480660802573010e28801c0801bef0170d08050525b5000f6029bdc04060585a8003808083510003988028080753d003c788050080009d01a06880d60f2e44009e0330d00010080c019000510800211c2f400b20fa278001e169794001e2ae43000320804bb500b03c806a06d488009608013f900a9d4803208008db3b835880cc080a2f7002330804602865c005408042dd032d3c8044,
  0x85ad0d000040801e4c4b6c004c08003f517397c801a09243800ae081d8cf000bd4806605e7900022a5bb2c0006080008901a0408014aaca5800360800bcf002dac8090080388f01caa4803c08cf67300003482ca9fad00001e9c5d8c00060bea18001608015491bce348044539d5c005e0a5f18007e0800abd01e51c80740d3454014409d8bc00ca08264f1000ca8806c08020270c22b0801a08165c7000b5c80281cd1cc004e080082316191080b40fdb48031ed27404003608008f51debc0809e08005f300b5fc804e0803e0f043e688136080042500468c80ea08299f30001988008080a88f005c48806a080048b10572c801a03c4f0001e080183b00df64804e025a6800a205d70c015403a074006840975c002e0cbee000184648b000146e4b480066ca3dd40022020c28000608002c517378480f00da64c02ac,
  0x8016db06f0808028080013d029490809205ef2400d008019a30051b48068080032b00db04800657c73000640833aa30000a880d208001af08006a300f1d50020080002b08000e330a28d00640800a8b005f648044031c6c003408005d5013ca4802c080303b00ba5c8046080489b004db8800e0800b116567048046614520001a0804369000efc80a0510a140030bad56c0012085011f000078833e086c7f1000154802208000d30ff19884dc11cff00004023b98003808031db015c0880100805c3300091880321e9e9c005e0803d33001db8803c08003b3049b0080200804a45002bc0802801e69000020288ec004c01bdbc005c07b03400480801c2d02a104801e080722f002d70801e08005bf0648f4804c23d8c40020080eb9d0006a480402ef1040026080093500c6b080580800713258b4081ce052dac00320c61c001cc080083f0033a8811489160000720800e7d00e94c8038080b68300016c8036,
  0xa96f8003c096f300014488be8024c08070c7003fb08034080720700031880240805f4700ec40800208029870521cc803c080292300167c800c0808a190072a48028082d0f700036c80120800871011808803c08002bd0a4340800608032990062dc800e0801a35001d7880165457b40012081e5cb0001f880060810843000114806e170ea000b80800b1102d57080143ba238002e031a0400b40844d9b000054805a080c27d00021080ea12d6ec00de0708c0035c08028070037a880360800e75001f948022025ed800787bba1800c608000e9073cbc800e23fe4000960802a8907f87c80040caf14022a0387380046080189b0090b4801a1542e8003c08017330045808048c726d0003008640d90000d0802e04c1ac004a08062a50003a0800c08006c541e628805e0b3bec00380800b6f001b94803a0ab528001a08c5f2700007c8054080167509638c802803d7c4039e,
  0xf861c003e08011a1008918806408008dd001da08056080017b09b654801c022cbc00141ce4e400161ea1b800080814d790005088022081315d0022a48032b9c9f0003c0806b1100041880a2082169d0011548094080003d080033705253d0096128e20018c07c2a8042001ddd8001a0801d350049fc804808004a900f1fc802a080017b188dd08006080032b0eeb4c802aac5830001c080063d005b68802c937dc000120458d400820800b15084ee88114080030514d2d080660810a83004d1c80020807d1d0156e0803c08044ad000a58808a01aa7c000a255300003c058f980002281ad4000601d5e8001e0c2e64001e25280000180332b0008a081109300017c804008003df13071c805a075a68001e0a07ddb00000c809008b395300008480b609c2c0041401bf68025e080089f0995d4800cb64b0c002808003290099cc80500802135088ec48016,
  0x800059080061702fed5001a08006f10148a0800604298c000cacc0b400460800071080038f0908110078277d40002a0801aad013a7c800e0800b3f005f90803408010bb477e58815e05ad8400660746600034080015d7b3ca8836e32b10c0012343348000a12ab9c007808008413a8f54802009510db00001c805a2a758002c40c1a9800340801297010a108026080008b080067f028fdd00520888d350000608006163f7400060801bd112db4880c20800511007ad481360800a6f0168188042321d140030980ebc001e0801de1032e08808a0811fab0031ec802c36f2b400240a4d94003c084437d0002448070084c7f500006c802606fd600012028c7c0052080036d158da8802c08001bb024800806c0ce8a8068476606000482841100034080038b080e988060082461d000168803008000b31935a8801e05147400f608003f52b28a080e60804b49002da480220800515cb4ff08036,
  0x198978004208034ff01002c808a083186b000090801ac881fc000a0800d3d32f778802c0e023000420803b89000d1c801c08000b504d49c8146080011931773884c814ea4800580800199096d98803c080042d3572d0801808001a5080035b0281a100f61181040008080035900731c800c3ff23c0096080051526ab60807c080009d071748801e04122c001a02aa58002ad5ec3c004e080016f08002d703b129004e01d03c001609060000440801a3f10da08802a01a0cc001c08001fd080027700cb95007e080023b01f110800e3288ec0010a16f04000601f1580008080013d8d6538803408052bb006bd0804a080433701436c8046081e3d700093080f0080006508007c302f37102340833cc700058880c00821bff00016880c208002e750503482f20807fc3012ae0819e080028d00711c80b00800cfb00311c80340806a69004bb4800e066340003ca088c80012093a0c00420809f8f004fa0803608961e10000748010,
  0x8029e9006644802808e1ac0008081370f000a4c802e061410000e02270c00460813b0b002a7880960d317c0018080143b02af54806607e660001208281e10001ec803e0800aa900800080360800bcf0029748424080f3d100501c812e08024cb00389080d05e6350002a06f57c003202b3b8002209430bf00002480601427c4002008020a104a57c80840801127012b448006026840000a70641c00200806b5f004954808a0800259043558800401a1f00060080144d02fc1080320dd2ac0012066b0800660807d39008494807c0789fc0072080534100402080c008055c90041a0804a0801e130013e4802408029ed00cb0c806418908400300800e3b00219c81dc242adc021c0ef2b4004c080147101136480deca44a8008001f4c8002808004810038b8805a317e140002188d1000480800a97091e8080a084ccc0001a0802d3b00058c8022,
  0x2f65dc002808009773094148074058da40162083578036013cc2802700800f0d198d48803a08005d130d5cc802c03a7cc005412ed5c00160845f7d000168804e08003290c93cc80361408b00026100002f6438a48034080187f0033b480d80da184000208033c1001a68800a0c8dfc002a0843c0000c0a2a680006bbc43400320800737007648801c0800101054900809c060eb800920450c4017401ad14004209c59bb000008820808a0b670000188060084a3a7000048803801d128003a89c304001a081ded30000b0805801eae002f64398ec00280804c7300189c80120804d0f01f140803e09ce140130085bb970000e4800808001990a30b480300222f4000a08004b13b6fa08048080279d00129080f0080055d00a1d0802033cc10003c0800a13001688802e080048b18987c80ae07c20002c6601d84000a08006bb013020801a,
  0x80b27b0036b0800a086d8b900003c800e0800a7541978080f608aa84006c080094d0bf3fc8006388870003c0805aa30006e8803a081385f0002ac802a9f99900008276b20003c4151f800100e614800a205dffc006c0803f5f02232c80bab678b800140804dcf012ef0803c080dac9000c68805e05937c00020c90b800180801069000dd8801e0800c6d053704801008002e70f666c80120801f0d0008b88002080189d0302b4805a0dd1d004000cdfb000689a50a0009a05154c0006197ca0001a1e4064004e0a62aed00001080fa4baa7c03540864ff1000054801808116a5001b2480ce02eeb800120803a270044ec800a08003cb026b508006080ee810002dc801a036e30000a0800f1700ae5480060e3c10000c0800cf100ca6880aa082cad7000374802e08003ad01b22880360b57940056082932700017080483b326000549aacd800d2,
  0x829b55000078800c0800b89006780808c080221b008dc880580808ebd000348800c0462600002039f2c002208007db01459880360800a6315fc6c801a082bfd5000598801007f0c8000621dcd4003008019b10aabd480b00800a7b283d74804c081cc0300111c808a2a85e0002a080eeab0001a4802068a34c0096ca6a6000ac0811b6f00010882360800a13006694849c03258c000e6a511800040800dc7002340805051956000a0b2fce00104071068002208985c0030081510f0004748020d3c784001002c784001a080031d061e20801e086a14003a8a9930012c6262f800a85ca28800020423bc003433f02400080dc1b4004803c82400061f199000762a666c04fa2f9a100118080162507f92080240800dd503e5c880380800bfb04ce98801c08001c94eec7080240801ab1007308800e09119c004e,
  0x80b1b30075b480540805873000c9c802a08400070004c880543af680000e080d21100112480babd749001bc07698802ee932134005808000c50225248002062438012408eb6000060b3754000805ce3400660800b3f001b5880907baad80078082022b0015e8804c081070f0000f080680801a5100394080a8186b3000a20807e610019e48022074f580006080dcd30003cc801296d248000804332800540801583018b8080301c1de0000a30f93c009c0816b1f000144800c10000711184c4802a0855f6d0000d8807aa6f18c001008109f70001a4802a02b500003c40d5980042aaa78c0036273228002a05d954006e0815c1f0025288042080a59700bb6c80ae092f98018c080025700a19083fc0843105000118812c08000d3080015b043761001638eb0c001e0e2a280066084c9a30000848104341ec4007208007790391008034,
  0x105088009408000bf0b85608020080692f0075e080ba080025708006d900cf7d00100800b992d3bf48152081665500047880e201983c01580c6d6404420810e8f0029d080845ea4d8003202ce3c0006af1ab8002a082f647000184801c08009ad0119f480a40829fe1000284800602f1e8001c0801d890662a0800c081a0b9000ac8801e1e4434001208015050012a8803804a60800ba0486d4003c06d394004e081715f000c508016986b7400261fe0980046019b8400661deb60006c080955f002da8805c8accd003180800e59415b20827c08110150044d881e41b8b2000300353400018080079f00ab3080ae41958c0014023f5400404fb9e40020b417bc007c0800b110015fc809c17859c00420800e8f047748803c080a69100186080200e0c600006080103f00234480480a9f9c007605104800240801529000bd08036,
  0x840150005601ebd40016239178009e21520400460800c8342efd0808ca36958013c0804541025d4081700800b1500182080280810bf500015080060203f4000e5db518001608043eb00b22c8012039d9800601076b800720800da3049c5c80620859bc70000508030080d14100017080163b2734000c31875c000208049b50186688024080203310a2c0803021d6a000280800f6700a890805408035bd01fea880080cf878001e086014f00015480940816739001c2c80742f923c007e0800655008c5082381a9b20016a0802ba90accc48454054a8c001a081cb9b00053080a6019884001e08208e7001158807208003550046748024080092f02f81480360800083080038f04d611000608437ed00012c802c0801a3f0009dc8042080083f0095d880700af6c800140802b4f0177e0802408006cd424fa880463e4744000e08bed41000070807007a790003857e4a0000c,
  0x80079d005ca08078080010d00d710801e08f134b000024800e0801807001958800c0ff7c00078095a30700001080461a772c006803137c00420802c87000bf080044c97280002080065b3b6dac8004080083311e71c804a3b1cb80066085238100017c802208ec14f000018801a080161b26efe4803c0d6484000a0fba18000c0801c3306db60802a34f89c003c77a78c001e0801127007db8812005f6e800c808027b9092b48808a083fbe100008c805808e55400aa080fb4d000170821c02517800361e17b40016a4aa20003808001eb0c8b90809a080872b001344804e0800095042c60808a080091d036894812c091409100003c8282ab98d0007a08001e701e934806008033d3000b2c809a080010102a58880da0800e4b0023d4806c08077f3007364802a03ed98004c081f6ff000270805006d5d00064080a97f000198805a08007790037bc8164082a8e70003c4814a0801d21000d888094,
  0xd9a2d8000c487070034602916c033c0800347320f4c80de27f8d000080803a1f005e408046082491f0000e48002056630003a0800281008cc480060800bcb003a50805044c5900012080071f01d9148006080035b0192e080040213a80074a4b1f000900873f4f0000b0800a08001150340d4805c01c1a4001eae4858009609196400760815c8b0001b080320804ed701fd54804808072f5002b6c80420a836801264daf6401d40c15f4013c080025f083f9480200800de7015fa48018169bac00100809bf9000ce4804a3c4f18003a080090700438c80423b9c70003608000ef01065c804e7447080032080023b00c45480220800419006f00805a03cc0c00d208004b1003be8802c080c311001730819609d8fc038c503d94006a08003df140e988006080047f18be148092080cee300101880a2084dfcf00005c81c20800949a69240800c080074500baf88004,
  0x800c7355a5f8817a080e0b90053ac818008089b900a644802408000df034cec802a081a69b0000a8801a06478c00520808bbb000960800853d79000521874dc000e082b5b50001308072b1118c00160806c29001680800e01a0fc001208280930007c0800c2ca65800ee30ecdc003e33ddf0002e080076d003f0c808408051df001d1c803c02b7340006081e7510003788002081a2f30010f482aa0803c29004b90842ea2f8e40096569c98001c08007cd006db080c208004450411bc80060742c0003c0800053041a288052080010701dbbc8014065104002e08027b3001260802abf2a340026080142f0cd600800a0800f7f019fec80ae080061f010650800608006df00f3e48032080035508007c90076a10016080107b13e8048026c8a2c80066080332f029c5c80120800fbb001e5880248ad670016e038f2c008208085a900465080780801181001860815202bc94000a08061e1013a288020,
  0x887f3100011080044351c800500801fe70016b8801608000b504da6c805a0c84d800900238f8009cac5030004408012af024c38803625d14c0076080b38700b6d0804408021950046d88046346d34002c08000d30285bc8024080092316f6e480600801541284bc4801c0836ea100006c80ba1befd0002aca4d9c00de2a204001c80800c5b01e030801a269284005e08001af1d58c082963851bc01800c717fd00000481a80805aa3002514807e08000a308000c10508390068780e08000c4168600118a4d5d000260801ea1000e8c8036054238001c080e833003fc0801e08005f30bbf448026456ad8002a080037102f47c80343a856400381b23ec002e0800eef0015f08026086647500013c802408040eb05a59c80102a855c005409d029100000c8002090f4750000508030080079f008630802e03966c005a08044d7003060808cb90248007e8e6f0c0502,
  0x1c3af8007e289984000a5c3118003c27231000120a73c4009608004d5b6040080985c99f000e41df5e8007e15fbb406461800003a62e80801808023b101c350800e05a934005a3a8880000a04ac6400020612380048100178000c1f96c000063f166400400801d7b000f6c8090455364002a18894000080800aa90034908016080d3fd0003fc804ea25118003c062d30000c0f3f4800c8080017f0318088018080d6c70006e8807c0800f95012360801815819000d808000c702b44080740ceea800ba4cc1ec000408138eb00078c801a1ad8a8001c912db0000e02af04005803602400da4a88100048031f6000d608020b103248481dc03d3c403ea08b6b33000068800608098f500079c807c10c77c001a080129700215080040800cfb00ec88803c0801fb50021908020,
  0x8000b31372e08006080467901d84480c0080014b04d60480745a85b400720807dfb0008d8808208030fb01596c804e08007130224e8819404b8800522023444010e080d52300056080100800b470441008042080024108003d1014245000e0804ac5009b208018021a3000700fe010000c0683e80008978f88000a054ccc003c084f83d0000b4802a38cb68001e594b94003810ad14018608362210000d08022025284003c177d8c002608005b33ca3e880160e9dfc001e0801bd10071a08012080136903294c800201f328002a1acccc002e08007bb11c5388018a8a878019409c203500001081140fd9b804aa11e5ac0048c7789c003c08000b502b21480580801c1304de448054080263f001b9c801201eff00012d633ec00483502140036049e90008a8262e400240865299000024802a0803d7b0014a0803e02255c0066,
  0x26c54001c0205140006667f20002a08002b30b8344804808001c907b77480fcba18fc00b00802f45000dac8084080028dbc767486d221dc58011a17eb34003a025f5000060802c5907d5bc807208006070850e08018080e749000210800808f660001e08001f32723ec8004082665f00080480540b57dc00026f1490001c08007b5037ff88006080061100b6348096080004927de00801808008510097b080540802867007548801e04898400380800c0701691c8006080092507bcd0801e0801079019844800a304fe000240800f171ec5588032039bd400dc0800da30350348036b8a730008008c955d0000708274089879b00007882f60803bb70009bc807e080016f010d80801e7aad1c000a0a5bd000320802ce100194c802208002410529f880b408005cf2183a0805c0220d800460804fb70016bc80d45fc90c002a08009230375e0806c397be8001008037490004688024,
  0x80540d000ad080c4092544d00001881ca080101f009c1c805208012370bd9308026c4bfac000a08004c79c35708012080042500927c800208dad6100006880100800db706cbb880481fb738008c08025f7007c608136086929500003c807a0822f4900038080d00801655001fe080445f265802ca599e4c02080b3f9400380806c730025dc80103c9abc0036080080f00b0e8800c085774f0001e0803c562bd8003c34e810000803cee00084100003b06bbe8803a0d356c00c8080871f00899c809a0801d350235e0809e08012fd02e96480d693d2d8001808177a7000dc880740f0b60005e1372a400ec08002ef486f14811e080438d00861080321c102400160803c4f034b00801a0cf5cc004272381800e20801541004c2c81f23aef60029608003f5005294802a452d20004208002410449b480246eb3f4003608095cf00b6c8800412b760001202f544002c,
  0x178818000e080049d00f70c800c03da14007e0963980072028ff4002e080132700700880680807b010004e88018118a1800723baba40030080040f00e89480040c6054001e080303b04db50802c084a1850002d8802e346f74003808027a702fa1c801c06975c003e08000c503fbd880480802e93002a988046092c7c00a20800821006498803808032cb007918800a08013af24bf1c805c0800115080015d1bfff50166177a500186080023b00a08c8392080011500d30080600800e275012c08036683f1400180344bc0036080353b04f2e880340806f3d0026d080240800061080036d025879000e08010a3007e1c804608003d100612080440815e470000f8801cd75aa000201de1e0000c025bf8001818be2800c408003fb0436b0802603e054001c080bb270002948036080276b000f6082368862ec014808a363f000024802c080097100356c804e08000350e2bd0805808279e500018080c8,
  0x2c419c000a0d2b4000540807af50006d88026040b5c008a080042d12e19880301508a800540802a6b002870803008007e10590b0811a16a2f40046080179f000c908042090ce400e6080d04b0005c0802408001a318173884b62feedc01740802b9701f334809c08013d50a309c802822044c000e08009e3007f00806a027054001808003b35bd72480060abe10006608006fd289164801814bd940024080290500189c802a0800fef0259c88056080050b0363dc80160800b5102c880801208000b508004eb018c0d001e2da0e000487c92f000966be73400bc0c1b71d00000480666022a000300802bbd009340801e0d26640010096c3c0078c68b8c0012080833f002d3080320805f11001544802a01e0880072088c335000134802e09c8c0d00001881f8080847700e3e880a2080040903e10c8020079a0c00d0059b8c00c0083569f0000848528080057700f1d48006,
  0xdf494007a4b2de0003ad4b2b4001e080156b0033908012084ff430000cc801a08002bd0dc318805a06025400762d89b8006c0800eb93508e08062031f3c007011fae40104081354d00242c82b608004e10ee42881700800869003e38805a080315d0057a483340800b0337227c804808164a10000cc802621e4500016080063d2121e480261063b8002e080b27b0074ac803209c4c6300000880e20da16c004208005d5020490802c080076d07f9a88010080008908005f3031309000e061ab4009a060858001a643184001021b4fc003c08035d501c23c808c080a1ab004ed4801e7948e800360276ec01020461080600080982f0018e8812c054f40002a04504c0052117c78004e0802ce90039e4804e0bf7f0009c0800e9b0014b88030080a5530002b880060801e4d000eac80140808d370012c480acb8ade4003ccec46c00080a7cfc0048,
  0x80136731d1dc802832ddd400020807a05001480801e978f1c0024080037396df0c807008012bf022d7c801aa8cc380048080106901056880dc0804723006ea08012080016f0495b4803c080580300fbc480020800059675700804608001751f3c2c803ed70248011a089f30100001c81ae065f5800bc0a2e9f70000108042163504004c36102c00322cbb7000101295d0002a0820e790000fc80500ae58c0010080161900426c80540801c2d0b71a48006080c2770040c8807a08003c708004d5003ee500c6080e143006f38841e01e72c00509ee91c00e4312acc01e06a3934012c197a1c000c062a2c001c7c34f4000c0800829bb7ae480a8080098900201c80020e5e1000340201a8002408002c505ad20801e084c90d0000b4805a6dc3b0000c0811fff0002b880060e631c002c080082300223480521d02b0002c0b55c8004c0800a3197c2608006,
  0x10b4cc003c08002f50484f4802843281c0018080365306a43480380923240012080012504d540805e080446f018474806c08000c5bd485480361041c0006e4d93d400121798c00024080489b00042880060771ec006a1ba5a8002c223640004e3792c402d015c0a40094080013d08001a51ae01500328f2f7803f6228f2c016e080637d002b70801c05a948001a080274d0530bc80180800fad00700c802e09faf2100001880080abb68001c0800595851d3080ae080157d0a4a548006080914f005d48801808c3a8d000018803c080009d08000fb1f3b6100260c16953000004803a0802ea5097c20801e08002ab0800419009f9d002a082ead50009f08002080091d12d1848036090cc85000020800a08006f7008a3c8048080eaf50036248018095cc4003008002b3076f1480200a9454005a518e880060a52a08006636ddd40100099d1e900002481cea5f0f003ea0821e890000848014,
  0x67a1000320816a3300034c80300808bdb008354805e0800f4d0038708036080044f004224825a080003b049430805808001196fdfe0801a081808b00040c809ac556c80002080134f02641c80d601a3b8006e12351400ee08008a5067770803808040f70036e08048022c900262081924700189c802c17647c015a0802e19054d80801209333c900000c801a0800eb93df7f8806013c568000408000c50226e0803608034e10589d4801808000491180bc80320804955018f208034080161b0e9bf880741199f00016020fac002a080b52d000210805a6f8d8400080800745080074b002945002a080041b0084b88054080606b002230800ccc64d80046898dac009608001df00e100829c520f7804c008001856c77e8801e1c112400561bd820000c0801d99007d08802401c900004811c65000160800377b278ec80320800b4700cbe0801208049e50015a48022128c2800240800577002c108032,
  0x81a1b900021c80440839feb0004cc80040809c2b0041ac801241bf68007208007790024e480320802239011270800a09c92400246479f4003023ad1400240800a6f001d04800604f56000980800b6f02465080120d195c004008050b70062f480c608008510d3500815008000e57121a08014073658002a0816f0f0001f48078178e6400a808023d500d414803c8e036c00de08023f3022e708118065f400278022310019208021c709b66c804608000a3015d208018081a0cb000330800208003cb01cc3c80160805449005c4080080801d21003f70801c080006d21d48880140801849010570807c0bb5d80024084c10f000090813a2694c40078080275304c75480162c19000054080227f0439f880501151a80042080062b023c148306080c803004048806a43601400180801e2500633c80ae733d2800a807d898004e088995f000084800e08006d3007dc0802408935330000388004,
  0x107314002a08506410000a080ac089b080092251fbc006010bb2c00100a745401020216c0005403f918008a530afc0032080020b00abe080181f9490003c0817deb0005a8804e07d1ec0012080377f00f6b880120479e400880800e1700b28c80260f5c480012a9ff4c001e8ea6980034035670009608020ff00b3ac813e01cbd8042c0341d0027816c600001268afa400360822b71000070800c0804d6b0072e88090903ab800700f93a8000e01cd14006408001fd08005e700ba6d001a0801003538f4080180811fab00053080040726d8007208003e558d6dc803e5688680012c45844002a08000ef080025f01ea7100280800107067fe0804e05007c00260aebc8005e01cca40006081170d001950807a19513c02e611ac3001520366ac026405ec9c004622dcb80006,
  0x80049d1f7b108082080454101e2948062080151f052c4880a2b8219400360800fb30015f8800a09c264001a080431f00c8f0803403c3180134080468d0058c0829e26f73c005c139384001008041cb04c3a480020716d8000a083ca7900003c80c2082c3a5000a70804e08029a70a08a4824c0802ccf018fec80940a0171b00000c80140826a9500028c8042080015b676f788076030e4c00240800b9b03927c803c0808a5b01122c8036082d133000330802a0800065106374801221ac38003ecd4b1c027a0802353011a4880200828d9500020880040f60c0002c0803b2d0078088024085925b0002608054027e68001608018371f2da480c643be40001e413bd400ae08011d10566e88056084cd7b00031c80d609135000c623a0b404260805ebb009a088008413908001e0858be3000064800c08000ad2e7074806c0926ccd000014805802f70c001e08724cd0001b0800ecba1b40060,
  0x1bf2dc006e080031d012eb080480804f85000aa08028080bb6d0004b080260279dc001e08162d900026880b808cd26b0000188044080008b08000953af7f100b40802077025738801c155df000383e80c001000800557038f40809608000ad339654811a08000d307a8e083d403ff88000a818d6c002405072400060804b1f00303080a4550858000608040610025c4802408062d5000e9c805808007c300228c803e2d8b88006c08002dd2375f08004277e48009c1d8f50005c0802f83004d08802808000b3019758802608091ed00a9e48006031cd00220080025702061082be08098c3000a8c801e7f0878000e01d714005a080e7df0011688036083931f0001ac803608050350112f080940fd548014c0800407003fd0808808003017d98e081dc5e8688000a0803ed7000aec803c7163f4006c08168490024b480660804dc9008d4880321da9a400048b9efc002a080010d08002090131290014,
  0x8079a300036480a82fb94c002808006c50254c480020759e800643f9ea000120814d37000bac802608000ef080028d02a2b100b80802b6d00060080da0b8ab7d00000485bc080b46b0023dc804a080033b6dab40805a1be15c004202a5a8000a04b384004a08002c50a6d208040080118304a7608018080013d080092500bcd100500805fd50006b0801c02c538000caaf94000aa386bb4002a783298004e0ad26c002a9b76380046081181f0005f4803008002097e470480082faf9400040d3fd4010e0841a13000138802608000e3012f1480060809c110001f0802208002f901106480c6bee06001f81b64b005c40800101084198800cc072f0002408030fb000768802c0800fe9065b10801c08004eb008d18801408000970f9650804008012b50d3b90803c041a48005408140170006f08014080ddc50074a880049ccd80002008014e700b3c0801e1c7b240030080057702923c804c,
  0x46b90000808030ef00ce80800408024d7000d3881880e7308052c08004cd008370800c1e53e80020090fbbb000038802e3c135c0048080092b0f26ac802620c4800004028b780026080083300805c806c0834c45000724800408001cf08007cd007b9d0080038dc4001610abe00038cc4670000407d3b8006c0800511003930801207aebc00022113a8002804b258005c08006f10d2b2080880800c5f00273081b206def402ec10000291cd3c4802008863570000ec802418334c006a0804297000c18800604356c00a21a81e8000802082800160800c31003b7c805c05effc00600332d403e80804a450312cc803605803800540800d2b002af0809c0801d2300a818800e03bb4c00101b0dec000e04ca800004080195b045d68801441e2d0006ab617a4002a11a558011062453800240800f4d58204080ba,
  0xb03b4024002db2c001e0805e2b0005c880282f9dd800d20614f4008417c75400fc08047a503222c8018080493d000804803229f410002a0800fb304612c8012171f98000c0806983017480808e0fcd74028808033410804e480180731c4001401acbc0022091f3710000488054080028d058d1080741557080064032760005c081a147000898801e080095f39754c80360805a29009e008036080422f0013e483e208023450024f08020080009703dd30801e080e6ad0031cc801e089038000a080045d016e8480c80867865000034805a080bf9300964080f47a98680002b604a4000a0a5b400018021a500014086c839000068805447b640000a08026350a1544802a022f38006802b19800540800251080062f0103a1010808002b301fc30800a096dbc01040800f7f015dfc81ce0a5b1390000088040019788002a05bc5c00306365f4002a,
  0x55380000e0810bf500010c801808009e3041624804e02ea18000402bb9000620fd58c003c080dc31001f4c800a08085d5000fc080300801169481f20804e07a7e400c20845577000040804c08008dd2342288002080058f6a7944804e08003b90b7848802809873cd000018800223cf440058610d9400180800c2f0147cc804408004250b08c4807c1bc92400620801c2b00d21080069f92e402345a7d24036c080330702905c823a0505100022080090504b66c800806683c008e08000ad0c6ba0800808018df22b910801c0802ce9018c78808c4da28000902574e000780803a5b0094d0802814b620000c08025cf002bf8803610fefc000cdb414c005404092c00120297780044080059900c0d08028080110b032460805403b32800140800f5b00bd508004023358007e76fa6400060800a97342600804e08086d700150c81140801885012a8c81f4,
  0x80555b000614808a02e5e0001c3f3b28000e0aae54007808069d3000b2480100800ae7008ab4806e293660001016a70000180800a8b005610800c08001a51afb08801808004eb0043c88012b957dc012c28c584006e0803d750021d082e68ce4c4003056193c003234492002e208000b5080041b06d45d000a080107b010158801808005e73db52880360827d25000204800c01ea14002c0805f7700f3048046080628d00dfb08014065d98000a08003715c4b64818e08066eb000b78803a08000c55ce824815e080009710e398812a12a6d4007808006bb00b5d48014021484004253e4a8002e08019b1028dac80840801543000a5c800208ea5cb0000108094080049d1b7c98802008019fd00c778806a08000490800355188f1d002c0801fb5001e2c800408023ad0b44bc80023892d0000423e008015e69b714001208416a50000f8802859dfd806140802db500529082500800293a33b308018,
  0x190a58001a100060700c17c835408005cf18b8ac8028084a73500003c8002080094903e4888070050658001e0800a310017f480920801ab900d8b880660679b401200ef54c015c08024fb061b7c806601cf4800940801ebb08928080b61eed1c002a0804be900d040802a6849ac0076085d1bb000180802a080056500b46c801815d6a4002a3a4b98000cc77eb0001206992400840802ee7009ce480140801231010364805808d06ff00003c804e0ba4b00018b92ec000966c85ec002a08030bf070ec080c20829de3000094812607a6500228061ea0025e080019174c6ec80ac0e5e5400380ae2d400a6071b5000180536a0004808001a37a4090801e08019cf00d85480081e5854004c080f13d00180c80440805cbd0005cc800a0800557199d7080bc93a328007808010e71458e88046021ad400180816e710006fc80b0089c27100008c800c,
  0x80758b00f810804a088796100002c801808003c70045ac8096080033d080042500d60100780aae900060310eb0000a05cc34005c0801ae300f2bc800a081d131000e108018a45bc000c8081c8530008f0814e080150528cd34800208003df0072b0809608083e7015734805a080283f0052d0818401ab3800a4049ba0003a08003d100ae248020045eec00101431cc001e0868609000030800e080f0e3000d5480343124d4002c02e4a400340805bd5002904803e0802fa500305080340825ec5000318802602d19c0058080479901b33c841436d94401e608001c10082c8800e0801e3d039bec804c0802051003e9480201bf40c000c6499c40036080078bd26440802a08106730030d4808a0801b7f0818788016a6d7cc005008000e9080035b04f8950048833f44000a08017e1017058804e08a3540018080019908001b700b3f5000815e314001008005e70123e4809801b1fc0096080275302b7508034,
  0x800a3d00a18c805e0821b090015488050080083308f738802e0803ab7026f948014621e54001208016e100d0108016267954001e59ba58003c0f8b500026333ba4001c0806f7d00030c80020e0ca800a01878a8014c0805d6d021910809a0807b3b009594812c08004b10870fc834e04f4b8004e08000bf323f4c808c080064d009c8c80c608000f1080026b01f1a90096027484000a080a6d5000ca8804a08001cfaa9fcc80063de578009a080f661000264801a0809d270008c0800c0802029008be8802e0807c4900066c80b602bde00048080112d025a50807e25a81c007e0804285007438803a08049e5009144802008009a900529c8022080c773000660802a0839949000384800c0a5d8c00447903c401120718c80042a0bb1c01765c682800be080314506026481860800df33f6450801808009ad768120805a0aedd400b40b1b6400541eb37c01109e5eec0226,
  0x8001cf04123083d80ff3e001bc7be0780046080038f03a37480245a573c0018081d5eb0008c480140e908c0046084ae2700003080180c27c0002a01b4740006695820001e72351c0018cf6aec003808079d90080d480360800f170104f880040604b00042080715f01d8d480500802443013f0480d8022984004e08000b3080013d0153a10010082c159000600804a12d73c00100f3f6c0006a5384000c0080d82b000e4080060344c4001e01b5b8002a0800a7b15d8e4802008007b500f134807608005cf005028805c080098900374084d808002090118b0812e080684b00a72480cc080038b0095148034026e44006c08016ed1ab3a4803c5a18fc002c196204001c46c47c006e6d6708001c080006108001851095c1001e3bce2c003e08000ef08001d3030fe9002801d35800440801f7504979080340815c73000168802a30fc5400080800aab088e8c8018,
  0x8009253963608032a4f7d40048080bedb00238c80960f4880003c4e99b8006408000b501734080020199b40094080247901773c811046014401e6090bb3b0000388088042fd800240800551029a908072080af8b008eec80184d6934009008024410148bc800c08092e7002f3480060af938003204d65c00764d8a58003e080b4490032148028080175d05d9e4806e100001dcf0080810803d67000ae06c34400540800a3100285483de0809881000b3080e228ee04007e0801d0904f530800e08012970dd06c800a0895c830000c0803e4ed054000a0806d73000c30803008000ef08002930dc351001e6e68a400064b7d5800128b0a6400a8088a9e300012c803608006796b3f8880d8085e44500007880500803a1300507881bca3b520000411944800480800d130047b880140e4f2000340814b790013f8801a4f21340034080035f010824805003dcac0096,
  0x8001070b250c80b40800a85001824802a1c939800240803b5900144080780800b2300c390801803102000c8080cf7d00085083e4081bc710001788174080043f015860805a06124c01547feaa4006c0e1b1c00600800cf7004c748056085f44100014080c0080019108001fd0e3b4100520933ea700000c8054086fd2b000024803c0800af101f1c48014926cd4000a08007e1007740802a0b007c00a208016f925c818800640f83c007a0800d21005ed88030080017f009b08800a093ad4004856bf44001e3d53d8001eb395d4007a080071f005d28810008004fd5c416882300281780088080042d0957a8804208e503100003c808008001af0869b480180800f47003394805a1672a00010403a4000247b98b8003c080c89300090080360801b470f1b9c801e08003b904159880240801d8901d19080e00801f970029f080ac0a165801940801a2115e63082580239e000040800377c284e8803c,
  0x805ae500c1d48008083243b00004c800a08021970078d880320806e3300127c8082080033572558082f408005db0052c8804408003fb009e90800c0800e2f001d188042131b7c005e080014b01efd88050427168001026f778000c0f08a0007408051d300d738800c0800623273ee080167d83140030080005902b05c8032029630005a023564003a08101ab00094880fc08063b3002fd080205a54d0017a0812b81001f0480f00202c400ac0800017105eac801208006a102d3c0805c0307e800a813ec28020a0788ec005208090e9003d8080b008001eb06752080e40c3778007c08000df08000e503fea100145123f8000c0288a000b2085c8fd0001ec801208013371704a8803c0800685003de080361fc59c002401a3c4000c0800b8d0049a4808c080c697001afc802e08006f104176080740801c81051e98800a0801a032286b4801814447400a245b190006e99f41c0028,
  0x2f814002c638764004c0800ef90236f480844fd8440006080036d00b8e080240a8ca8012c4a6ac0013408016070265d880a008000710782e8800c08000b50165008068d703900028080385705b92080480800c9d0773d080080803ec901d6c0800608013912bfa4480240800e590305d4800404497c003808001c90188bc806c080005904b7648046080011502ddb0809c0800565024a38832a080730300039c809608016cf0e17c882160800d1300156c800e091150003a080ca250001a480202fdb2400a808005090157ac801c7a1024002a8b30800050080858700046080280824ed5000e10809e03c64c000c0800b9b0076ac800a080e01700043880c80800a97004da880642020b0001e3072e4000808023290b5bd4801008a1f3f000054813a0800233118630800c0800b4713fbc8800c767bc0002a158b940058039bf403e008099d70054dc80be036180008c038138002e,
  0x5fe1e8000202bbc400224e03f0006c080109d0026b8804208006d300350480500806d27001f84804608117d1001db88018080017b04270880802865b8013e0524fc01240da37c00140a4b3c007201f538013208006c501b5bc8094202a1c0104082b6df0003bc81e40800b930034d4801e1cbb700044080018d16d1b8800a08f77b700003c80180804553013584807e08001a50800377040c69006e08013f32397f4801608435d300042080840a38480018080127d0011b880de08001e7107afc806677f5200038023590001801de000006080015b01cdec80a00800b29034c14816408000c70bddcc80ea080e969006058803604af0c003c0808ad70046fc815008002a5064d2c84da080006b536060802a1ef8540012022628000408000c71ecf60801801983000060809ce300782480065115a80020044078000a69dcec000c14e974001e4446f00006,
  0x81eeb10006d8805a0800f171b1554818c08005150b4fb483b40257ac010e4b9198001e364314008c08578ab00002c806687ce18000c0e42300006a1932400060803347003998803c0800de7005c00806a06bf94001208047390004c8800e08320b300005c80760800827001e00804e080124100b5bc807a080e97b000230800c081254b0001d8803a080d469000834800e0800d01129ec8805a1b703400303e839c003c080028d02f8e480420d2bd801620b077c001608008bd003348806c1b9c3001a008014b7000df08010c858f0006035895004c408370e5000398802203f42c001808000d301de44800e0800463006668809408004a92373f08036207dd40012080669b0012008026aa13c40072c4df9000100800347031dd0803208010254581d48058080004903cd8c80e0080059f00794c8264080155f00284c81c2163a300006028bf40028077d6c004e,
  0x1790f4007e0801541000b4082760800241d774a480020801279001ab08006b6f82400de08001bb00c508807008009551239a8803e080b639001f4c800a080b8f90002888062243a64002e080009d3ea408803c3fa8000014502498004008003470160688038021c88007e086da530001348030080061701661c80660800c950022408030080491902e7e0805208756f10000548108ad4edc00322af598002a01d72c0084781d8c005808299710006cc806e0aae6000c00802da9001f608558b8a83000040398e80054082b1230001808018080056500a8f0805a203454003e080040937aae0805a0805713007fcc800a08001bb035c888060080001708000e534ea69003006ab18005408003cb033510803c088be230000a8801a2d861400726db40000700325e0008ccff2c800f402ee6001463d6c3c0012982390003a08000c7025b84800e08013690157608064,
  0x144ac000d0d81620000e0cb8ac001c09946d500002480263800002acb160c0520a2051300000c802a7c5af800bc080661d0024d0802408067cd0015c8800c07b43000123170fc0010793af40042080008b08000d35005c900e458e0600086080179500133480300566e4008a0800679061660803c0a640800340808c0b0120c0808c080290300fa788022080008b080065b0281ad0060439eb4002a08034bb000d50802408018370058c882ae1916cc002422c1bc048604c25800103be7b800260810079004ea4800a5b7d78001240c914003c08007611b6b4c800ece1d60001ebf18bc000404956c00480800551936cb4803e1c5cb0004c5b42c80024080019100f9f080080ca1e000481638d0003c084cf80096080008b08000fb021a3d00d805567c01840990853000024821605ff88008a08000b51fb7ec80620800c89001ed0815a,
  0x2f5e0c00144c74a4001e080172700d2f8801208004d505143c80520801f0f003720806024a260007225776c005668d650011235f24401ca15146802a635756c0022080b629000138804e2686bc000c0d81140014024bec00421ff7d802400cc148007e01c55c002a08008bf012a288076a45d94002005796400160801b3700fd808036b2095c00420807063019110801e31aa84001a08035dd01c520802208019990be8e4800e02a5c0004208050e30009bc80460674700030080061107b5d0806c08001070447788062ac3ae4002a0812e0b000aa08016082310d00045c8024080485500219c808c0811fff00052c8010080138b0986648092060b3002f808000c50794a080020801b4f0029b480fa2b42c800600805527000738800208011c300526c800c08002930762c482bc359d2401be06009800be094460d00000c800e,
  0x80098584d0dc8034080079d0daed480480805b1f002c948068080f97100607481600803fcd002b5c8572081794d000cb0800408008f572c8288032035dd400b40801ebb001ea4801008010af05793c801e058ec0001208012cd05d09c80d4085077300004c80760809409007cc880240802d4d02f4c0808c08012730207688016080002508001f7086395009608027550d64708002099e0c000c116c5c000608017630d5fe8802a06fe54003420a7d400360b850000500958c7b000020802e0811a730020f480120ec6a000300800095017e80803e080474d00212c8066087caf300006880640808a350007b080184cb84000c80807381000350814406afd801c00841c7500016884aa08149ef001e24801e08032f900673880800843ae700003880060801e17064e3480400800e3b50c8bc801458c894002a027350006a08007270077c480260800b51186f10804008006a10c47d0803808005d5024a0080162c09ac002c023bb40058,
  0x8061cd00048080180806ac9000450800c0bac480002080df090001e480460804c4b00082880440803f9100082084c60800053167a5480302ed6dc000e08073df00df78805808002bd00c528800608006f1002c7c8002080100f0427e8810c07b24000545151d80062080606b0150f4800abec440000c08056f3001ed8803e2bac240028080dac3000954806e04e4000040340380001821bc70000c0800989005a48809608003f1009dd4806e14d3b00012081776100020c8042186ae801a408041f9024ac082ee1f2314016c14fd5400ce3bb99001b408298e5000c1880a40874c0000c0800067080017b0395f90064045ba000360800649304f74800e0800683068398800608004cd0e41e480b208059bd000c78804456ebe0003c0801f0d007a08800a08073e50006548012233970000c940728008a080046903fc0c800208002231301008064094728005c0800e5d58b6808012,
  0x8007bb349df880368c04bc0010080028737bf248080097354001e1c9150003007a3f0005808047a50056a080d408000fb0488c8819e295fdc027a0807a110035288084080b3f90007808108040cb001200809ba1000750807e08001010800191079945000c0800fb506b544800208062a50004b8803c5a482000100c018000320b860ed000004804821da5400480800175013e7c803c3164fc00780cff4c0046114678001409732d500002080520800ab5001b54801aaa39f8000c08001fd074210801e10144c006a0bd36000e0472b20019c0927aab00001881260837c6900015c801a08005ab0108e8801208000670ab9f4800c0808c1d0058cc8072080bbf7001828803610bfdc000c0ccebc005807d97c00b6080036d11f308805a0f6e540090026e3c02be0ea088006408000e3080013902661100da0804f8502bfe4800c08040b100643c801c0800f5b0faf2c8006,
  0x1b1480432080066501f7e480180bb084003c01fc7c008e080074b049a7080480802287000a2081be0598ac011471086400105c6b740080082461d0000948004080179f014ea480420837e41000630801a080735b00499c8096080028d01fab08004080128f008fb88014364b4000220800f95000e3480b408034f10410c4800609a588b0000188024083e31b0000c0804208000b30be3d480a20800e9b0011b8800653184c00240bd444009608001b101f6c8823408024fb000bd0800c08000831017d8805c8d7240004608004810fc03c8008080002b075f4480700801b830162b480601ad6240038081b8bf00011c80a6080004f08000650fd36900fe0afe2c009c3b764401bc0eb66c003a2dad28000606c92400021c7ed800342b76d0006e54008c0030c9e794000408038d700587480c6b2266000140aab58004c04f32000021930fc0072,
  0x1a9b000060800bfb0012bc805832370c0008019b0400c60800bb9130f4880422bcc6402ca0ec50000a201b1340046ad54d000129b51dc003608140db001560815c04cc98002a14a894003208002dd78b3908016080453101c314801e08000c701366880421bf24c0008d484840006024cc800b8c6d578006835da88002a1cecdc002828160400783619bc00c6142ed800da080316d00a3fc8258080570b0047cc830026293400369efcd8000ca55c20000608036b901075c800a08004630954c0805a084926100003c80b6080be75000da0801608001c902fcdc804408032f3000c4c801c0811d8300030c800c43d094003c08025bd0c1884802a08001eb080025900abf1004237b7d4003eba2990003c0800fad2bcb38805203df5c00180800115269e14806879bbec00700301a4004e0b07d80170,
  0x83c51b000064834608005ad1204c8809c08024df006c30800e695054001087630c000805b4cc002e0804f63010cf880780800b0305c178803c0802777006ba080ae0800059080055d056b8d00c023457c027e080074b02b3288088080064d0024a880380821e6f0001288004080010f0597008024083aa0b000048806c0800025080002f06cc610038,
]

theorem S0 : RSFrame.seg 52065305000000 52065305997854 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100005455000100541504450414554400401051450151051410551451514551155555514515555554455455455555515555554155455511455515555555555555454555555511455450555455555555151451551555550555551551555555555455555551555555555555551555455555555555455455555545551555551551455515445555555555551555555515555455455551455511555551554451555455555555551555554555455555555551555055555455551455555555555555555555515555551551554455555551555555555555555555555555555555555555555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065304991808 0x0 D0 8103 = true := by decide +kernel

theorem F : RSFrame.finOK 52065305000000 52065306000000 52065305997854 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100005455000100541504450414554400401051450151051410551451514551155555514515555554455455455555515555554155455511455515555555555555454555555511455450555455555555151451551555550555551551555555555455555551555555555555551555455555555555455455555545551555551551455515445555555555551555555515555455455551455511555551554451555455555555551555554555455555555551555055555455551455555555555555555555515555551551554455555551555555555555555555555555555555555555555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065305 * 1000000 ≤ n → n < 52065306 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065305000000 52065304991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065305 <= b) (hhi : b < 52065306) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065305 52065306 RSData.cov b hb hlo hhi
