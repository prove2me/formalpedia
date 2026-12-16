-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065057
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:29.80786+00:00
-- url     : https://prove2.me/submissions/015ddeb8-335e-4248-be52-01b827d8f368

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065057. Every even n in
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
  0x78decc009c080004382cd7c803c1b3b6400ec08040910076dc80dcca2fe4010e02c8c8001a08000e306618480b4080003bac7a4c809a0969cc700001880120801cb500419480600807a7d00f7148074087d0f900007c803028b724006a0800cf13a40b8806e08013f31353f4802e0806f7900ffc0800608006230ab2ac80082cc02400ac0800065080016703a945403c080049d307e9c814c080309100ef3c82fe02754000900800061080017513d8210026183e2c01201bfd7c01141000ed1002e948024080a6c10003ac819c0312e40050080156500367c802e080035f0769b0801808046a90006c080300804205007da0803c080035b16195880440818bcb0000e0802e04b02401140800397091b54800e0803761006740800a085dee100026480181fd88c001408028bb00359c801e08005990bbdd8804c0803437002b80801a0800b930063c4802208004bd06d0688024080051105c940800204c0fc001c060aa4006e0801fe10332989618,
  0x8017a507322480026f46d80012192824000a080602300051080120800407152dcc8086081e600006557abc00b8217d7c00a40800fbb00a5ec81bc3a5c7c001e08025cf105a2880d0080036d089e6880f2082bd890008a4808204fb6000380800115012ef0811a01cfac001c01983c0078080031d00839480062ceed8004e1e455400b60808c0b000380801004ea2000e0081a93f0013a0824c0810d8900017880ba080265300868c8130081201d0000cc80420800ed10012308002080061108007ed002e7d005808002dd00c5f48098080392f0008d48046073140010808004a3005d308198080007fc84000818801efd0002e156f6c002a08003fb137940800862f5700048080098f0039a080603d94e000420b66bc00240801f8515a1bc8130050c7c003c02b2cc00440968b1500002c8058053a0c0062080005308001911e634101da1de8dc029a6eb9b8009a,
  0x1a7d3800080810c87000968800a02b4dc00081f3754001e6e52f8006c095bcdb00001080520803f0d007e54802005eb1c000c03da0c004208000290999d080a8080038b0d2f808006081b3d900043c804c0800449021c3c800203a8580012082051f00026c800a0801fd30c84608032bf66fc00544acf0c0004080049d0886a4800e0800a759296b0801c092bf800140309d000de080326b00127c80521933b001160a873403ae0357880028082b8830002b880128e90bc004408023450010f4800c1e1aec000c97b074002e08010930875a08014080112d3b71a880400815c0d0000a880c2083332b0000f480460813d57000138803e02209c01f608001330127808012084638d00003c805a9661f8006e0815bd100017c808202bae800de08007550056dc801408fcbc0028109d4c0074200b64044e080102504ad30807201bd2c0030,
  0x8b6de300002c809c0a329400222309e800480814ef7000558806e07ba64004e0804339000ef0804c08009851f7c88801408005cb50525080e8080061105eb00803e03985400520802b6901c620801e0800c5b21a044803c080025100b604804a083a195000178801e501f74006008002c5005fe4806a08401b7000078801ec81b1c008c99686c00120801e89000df08054aeb63800dc0826b370001b0870a019ffc000a050928001a080b0cb0001cc80300802f7d0010ac800408001a324f99c8006080061700282080f68b5cfc00c2080076135b570802206fcb4002408008f50020dc800c0b99c4000cb3c28c00420826a35000330803208d5b400280814dc700132c823c11132c003601ead8004e0803c8500164c800a01fa2800443d81a0002a08020330658fc800c099af400120802bfd000d308058080c7bb0005a081020a8254d00000c821608005fb006a5083cc,
  0x83a2790000a8801e322b54004803f12c003002e26c00620999080004081dec1000150801a0807f7901291c8058080050300354c80600897169000054805405fcac01440800427023d5482640801aab002424800e080019102f5e880240803ebf010a30803008086c3000250801c080006b08000a37a9ce9003e0c328890000048006a70c90001e07333c000c8f6efc003409772cf000024802604f6280040080469d00343880560802d4d003d7c814a080051b50a1b88424080030100ce4080ea05dd14000603516000b608001df00e744804e08046c70229e88004080002b08000e508adb1001e095161300000c80f64ea5480174289a400050080055103fda0802a08001af080040f0313cd00360800e210149e08082080083f003294801e0238e00086b5201c002a081e7ed0001c0801819ddb0002a0800a3d5f1f7c80a008029f30027248012080044300544882340801247012bd0824201b83c01d808012410080048014,
  0x3384740012081048d0031d880188a4768000408006a1012270800c2fc448000c08020a1014f4080620802881003b74802a0882c13000098801609025d1000024806c3ae5f4019a080ce2f001390801e08035d5000cc480a80aa1f4003c0807a27001054825808010a54f7dc482aa43633800241693e0000cb8a17800480a7bf800b40808717005f10808a11b8540012080116f000d68801a0802d9d001eac8046080017f08001c105c5690018ce2e4800060803f9100149480360389d001b23aad1c007e080264b001750801e080560b0003448072081dc41000f70801608006fd0239f4803608051a7001008800c0800107016bc080a8080028d19a07080323cba5c00160801877012a20803e080046903d7bc80dc05b13400620804cf300129880527d325c003c080465d00da64801a1000065205cb8804c08297e50003008060080005908000c50b34c1004e85394400860246b800966072d40442,
  0xed104000408008c3016c4480548b77b40002065168002e7fbcb400121dbbd80188200000771af98861c01bc00007202064c001a039ad8006408000c508000e963c1e1002c080266f0f717880480df2c8001831e1a800100800119410c5880120800f0b0038948098bfc1ec006c72f3dc002e080b9dd000660804a0aa6bc002807965c001e0d9740004223007c014008005cf008c54802808008530cb09480240990fc0020080024b0800445017e9d001c080233510e83480120800d8d0233b8808407f80000082cb810005204383c008c0800fa700107c8066080930b00d0a880ee080062b0052bc80f208125090008a8812cb08a50004c0e5368025204200c01d402583c00263b956002bc15190800f004f1e8002c08003b30d61b0802e0800c6100612c80180800dfd003d8c800c03147c004a6df6880036,
  0x61bb4000e30e3f800161eb0f4004a0802a6b00e5b8800a080048100c87c80060800623013a8880144130c0001205db0c000c080115f048d6480460e0f88002a0f069c00121b1980001808017331aa7b08080080352d038510803a080058100b69480685b6a840010033cfc0036080a793000d808012081e71f0000fc808c080058f1ce32c80ba0253d0003408000df4105c88068080286100a828844a37886c04ce0802923004dc88088090b533000018803c019f20001401cc48000a08553ab0000cc802ccb220400064ae040003c1407c80022080137b050cac806004479c001ebe7718002a080406d001194801208006d300a4d0809006b1f000420b4d2c0006080067fb6a66080d8653d30001e7b0264000e466da8004208005e7326fcc809408002338cc04c805a080013d01f668818c0ffea000260807dcb002e6c800c,
  0x443040002602a10400241b0e8c00240800409072a9c80721bd600001ed00ed4000408463c90004148020094132b000014806608021b303193080c001b3b001d408033c1000448860601e134006414c484005a12ba00006295c534001e67fd00005a350bf400580800137013ac4801e0f01e0000c0801795016398800808007cd006ba8801608006530f6d448044080014b114be4800a07a670002a08ef413000024800c85ef24002408014b704c7ac802a362958000692ac3c001e3d026000240800c3102d288803808000475fa398803408000b308b800812e08003e5004e64819e3ba158002808f534b00004880483f62b8006e03631c005808026b306630c80140616e400040801f9900777c8042032ad800320926c8f00001c804808005fb00c5e4803ac53220005408011ef00a698870a080010708001eb099ecd00280808c1d004b848078,
  0xbe0e800460473dc0030082925d00092481220467a8076c21d7700014095ee8001809e1f8001c08094000621f3b140004080164f1d8014803c08005150c2fdc80ba080006d080008303eaa900723bb98c00360805a2f0002b8802a08008bd00639c803e086defd000148801e03ddd400300805fc5000cbc8066084f83b000380802a0808a79008bac803010d00c00582eb774005c0800355005054801e0d22780012081374d00010480400845f0d0002c4806208042d3001ac080a60806c2901d07c818c0cbea400d8084ef400ae08035a1001f5080e0080f0350001f0813c0a10e8003c08043370019e0832a20b2240054080010d1221fc80149407540078080175d0c9614803c08042c5003e5c806a06f240010208001752dfb4c80b4080368f0275dc800808008f501bc4c80120811c3b0000e08006100cf400220517b0001a0800fd90c03348004080671f00039c802a,
  0x801025002b54801e0802c87038da081320800a995bcf9481a20801c4b05824881fa08000b30154fc8016080dff3000168800e06d924003c3d0dcc004208001a502cb0081b60803bad00091481603b9e440020558104004e08051970007a8802259816400260800377868dd8800a080317301c8fc8030909f0c005008014210255bc801c9f615c0006080025f0efa308018797760000208002830ce1bc800c084585700013c803a08001af014550808a0800a8b0018fc846444ac7401d803081c00aa080098f049bd08030495290003408002dd08003c7005ad90006058ee4002c02809c001c35d0fc0006080003d04b900808c080af75001718806a0800137080015d0852850038b459ec005e16ca5801b208bfff300002c8034ad0fac004e08018d7001f80806e656c8400220809ce9003ba080260801cc901309c80180cc7ac000408001df6ab0cc80060801a7d063bd08014080032900c36880a8,
  0x90249000fe0803199001c1c800c080f0010002cc801e080021d052f60801208010c900118c8034080007f034ee48042171ab0004a0236740004092dcc0042508cb00014193c8800d6081110b00431480201c3c0c0064080129700369c801e08003cb06c5e880140800be930ed50803c0805ffb018f3880fa01df4c00900805c89002a3c804208016070010e0803c06a6080066042e4c00da0800527493e2880dc0ba63003ea0a5f6c02820800d1f0026588008639d280010083c2fb0000d8803e30b09c007808001bb045cf480660801529000dd0802aa5287c002805ce14000e080c4bb001f10800c080817f000398801e392d1c001208003a1006d48807c1155c000c026ae40000608019ed1258a4800c01b92400425040480002080293f030c64808a08000c703b78080540800f1700e7f8802408003f101111081e4031968005010fb980006,
  0x80ff8b003bcc801c080337f0012e4801208a1183000078803c035520000c1ac8c80024080430f013bc0812e22cf5400e478965c00162665b000300800fd12095b080140800313025b58802e088f6ad0000548198080120d06542480800fb89c01360800c5b0b793080b6d3568c00d2484ca000a009ed60012e0801db302912c81ae080010f0174d8802c1531d0000a1b74c400060802eb10410108068080ae6b006160808e080377f011f1c81caafd050009008123190004d080126035ec0030bd488c00480800a6301dd1c80780a02bc00460812fa30003c0804e08d0003000054800eac0ca8005208ac801000024801e080101f00814880060813e6d0009248134080462500052c8298080bc99005f34802408116c3001c44802068fa74000a08006850334c880320800313024acc803c49712c02da08001bb018b2880200810ab70034e880960ccf523000004804608003b38dd0e080d8,
  0x23299000120b245c001608000df310b00802a09ee8c00660813e0d00012080180803865000f90800602118c006208037f10034a0802408032590012b8808208008ad04adcc807801c10400380800c61002f9c801829a1240004081de5500009c80209ace2c00906a48f4002408a0ec00f6023488039c01a21003d00800f17004290803c08001cd083658805408030790164d080360c33540032450820001e44987c007cb5c02c004408057230036ec800a1259d0003615906c002c0c300af000004802e09f570006202738c00a8037424004e03e0000034080480b0003488014049d90005208087c700153c800c04152c0086031058010e83209c02b82a5a6401181ef7a400e41e618c009213d50002700f75a0005a0826d1100005c806c084e4330000648046080039708005ab009df9004a,
  0x8011d704b75080780e382000381774d0006a61605c00120802a730064088048080089b006d3880540800a4916a880801408002690071c8802e080075101881c801439d7e4000a08000c108001cf078b41009e0e9564006a04b8d0004208000c708001851a8d950020085d5a500021480d0130efc0198108d1403c61e2eb000a408017231476b8802a08000e908006df01543d002227495000ce080264b001694804e0a7d0c900000880de08021950193ac80524356d800ec0df3c0005404386800280800d3f00c61880080800101044b8880120796040034063f24003e08002ab03305080a002eb90008a0803b11001284800e0800151080025f0a82c1401808114610045d08016307adc0012080044387d140805c01b1e80046080726700065480260805675004bb083a6080c10900014483de57958800e6a89a9c003a08017f50044e880020800cf70649f4802e283b48001a0993640042,
  0x8000ef08001512c8801000c0384d800480800449008508800e081282d00077c8016080008b05db1080500ee61001263db2a40646080006d0d19e880aa082464100008c80340dab5c00060c13b000ec08010af017488800a0801e3d001f8c800e0a98e17000008807009e59800621ac53c004c057cfc00080800829001f84800a080119b0e6fe88020228538001c08aab5100003080420461c400687ce29c001e080014b00ae2080ac0800871001e188014080001d080004f34b461002404d288000c0801b9d028b8080d008006b90041a080e008000ef08004190237e1007e33aa2c00466bce98009e2b19ec000645463000422242b40666080095906e20080062372b40022087270005c4889d8002208000f114394c804408fa74001c08000a7080026b02d7bd003608000ad08000e50eb24900380fe5d800d0080201d00fdc8802a03618c003208002575d4e408034080044504aec88024,
  0x80110b021a14800808000fb0415c4800a080259d007140800629f634005a08008a515c30080a2080045d013074800e08085a5002660806008016f909fa60803a058d34002408006a30dac34801aa8be700028080002b08005cb056d6100083d0c30001e0800b6f049d44801e080020b040d18800a122a24003e08a921100002880b4080010d080017f0159a1000c0801b55005f38803c08081a70001f0801e0242a4004808f09c003c66194c006c08009051e9514803031a36c00fc0809e9500098c804803c9d4008808158c5000924808401977c010a12ed20015407daa8035c080089b007a0080f4031ae801a6038bac00f40800be10ae7748014d87e4c000626b670001e0d450c00100800f6b07d67c8018330984005629ea780016085a00d0000cc80ba08073c9000798808c0886c0000608018e500d4fc8004083c8bd0000e4805068884400de0800bc3054a108028,
  0x559dac0072042ca8001a0805aef0002fc801e08116b90000e880e81b226802ac18798000689f5d10000c355688001608019b50b256c802075bf6c003a02323800741051f000780802fcf022d60801e080159b00103c802e0803f0d000d08807e0800115086ed480360800b2d0e1de081dc0802f45004bc8830408fa9910000608188080067f1106f0802408006a12cc108806602dca40052080b417000a08804e37b38400300801ff3064014802c0801c3d00142c805a21f8b0014a06838401ea080078d0b99588006080002b0800175860d6d00324ccef8003008008adad5888800408000ad017b508044b99858001c08019ed029610803c05f7d8001e09831f9000024800c0801a3f00774c8036080188f19f338806808075eb003ba8804c08022e50367b0808c0a1fd8001e085156900013480580800e590e949c85102ce83c00060c3a8000620800eed00155c811808049370014948354,
  0x803e2f024124800c080480b001dd480241545640070030e7c00b008d515700007480280c30fc032611462001c0080058f1eeca0814017596000340208380006baa20c00121be028003651996c002ac3f8580056389f14001808012cd000c1480f6030e80009a04289400c20a1a8800a2080146f0067848022080011507f5c08008031ff0001e08003fb008b3c806cd4293400307858540040ce3dfc00a20800c5b0014e8803041611800242aed30001a0800ddb03b104809408037c900041480140b7dad100000481780800a81154e6c80982956e405e608000950800233123ae100124c128c005408002a111370c800202da9000041251a8005c08001510115d08028681f00002a08003d7008ba4801a08018ad00434880221ade4c0044d279f40018080238f088034801802e274002408004cf0b107c8004,
  0x80195b026a688070024ca8001228443c02060412a8003408007d30128a08006096c92b000024809608043ed001668802a08055fd0003fc80206a838c00662732780064080010f021d8080a80801c33003d50820a08af95d00006c804402626c011a080006b080006d183a61006408011690929e8806c1df64000266c553400a0080017b0b3b1480de0df2a8015c08024d907bfc08030082fc4b00006080142e72e80016089732700003c8002080269f04dd988060080017b013c78803408001eb41fbe0823c080388f01463880f03eabc801540473a0000247ea2c001cb0c5bc006201d7e0003008776c50000808186080247d0008cc8250022f74001807a0f4009299c280003649cd540010340c7400800800a9300cbbc804c07cb0c008602bc100016083ed4900003c801208003ad03a500809015a9e000500470c001cc080cff1008e6880e6,
  0x800be9008d1880ae63852c00421e2aa80020080046901499880340806bbf0005708012080197903291c808c0802467000d9c813e05066800d0085d3010000a8800608000a70683048032081be8f001228812a08032b70695f4801a2c73800072080bee500829480100809373000234819e3f834001a008000ef080018514d101011e0800c0b002ebc80600404ac000e081a0230002d881301f840800840800f310043808134498a880048080074f005d98803608018c7002144804008098290004d4801475fd7c000408001bb026664806e1da190007e0805975013864800a0801d891a4a80805a081e76f00011480060caec00014080013d00f9b88022080ac0900180c8092084a7410002f082ca084966700005c802a0935a80028080003d04ef48803008072770008b8800607c11c003c080025101104c8018111fb4007208005f3888000806019554001400800043080005906b0c1021c235478000a1438d4000e,
  0x806b89013cc880180801b3112100880020e0ccc0012080243d004ac08034037fc800660800cf1002f34803208005150044c8c01c080cf790008708062368614005408007bb02bd24801608aa4a9000018803209bb68f00001c8022be0a1001da30450c00022b578800dc021b40007808fc06b000030800802dac004de08002c50377c4802c08018431d87bc801608067bd000a80805615abbc000c080fef3001864807ea03dc000a00801253000d80800c045c18005010cb8801ea083dbf10001a4802ac7c6e00012667254005403f36c000e0802c0900072880420802c87048cf4810c08004a90335dc80ec1afc74001e0805b0100b4f8801608aad4002c080038f57965c803608005c906ab98819610695c034208005931d9ec880920808281001b14805e0802173001c08804a08012bf001364813c0ceebc00920f5c3800ba3348d4000c25543c003a,
  0x8005951d49f8807c025a10003208104390001e4804c23ea4c004801da3c016403a4d4017408003df123e8c816808015910af1a48216892148001c02a7200078080875b0106b0800608002330095dc80380801edd00842c801207597000ac08082c70151c8800608002d709144c803c08024850140dc800c080153700b1fc8030090f9c002a08085d500586880aa3142fc004c080058f36ee5c8050a633dc005e08002e702a5a0802408013930c4218801486d5b000846f5e7800fa08011fb0dd2d4803608004a90800727003eb9004a084f621000194808814bc44018ed0d46803340800745082f2080d412c8c8009c02080000180812271000350800409f4d7300001880180800b89001c08809e272edc0274758c04002c18335c004e08009fd34198080042a9648000e0b29dc002a0a11f8003a0d7c4c003249fe50001006acb0003c,
  0x42ce8001609c313300000c800c080095f028fa480ce06df88005208005cf583e0c80781e49a40048080388f018174801408d22db000034800463c0e4004a8b01e0002ed7f64c0024080351700096c80080800a21001fdc808e080031300ce108026080298f00d89482b01517c4000808213fd0001c480dc0459cc015e082a5b300016080fa323f7c002a8750280036080286101c2fc800e080030500f350802408678800240806b9300578080048ab5c802243671f0012408000ef00ec288008151fe8006408240cd000150801253c6f400500d415c0064080003b0c9c848176080082706c6c8816608006d9002d8480964e6c60004808002410095d080380800115024d60804e057f5c0090030fbc008e89c6b801aa080035511db7c8002020690005a0373540052080017520ea28801e080043f98784c80e00814a950008e4801608000c708001010595b10014,
  0x80728f009d30806408001910223f88084080013302a0c0803e08acec00060642f8000a08001c92a92ac801291fb00002408001610aa6e8807e98196c008c0800ddb0180c4821a211b30009808001b7150f40800c0813c69000ff8802808471dd00040880240801297069b10800650631c001405db84006406b67c019a2406a002523e76a400de08003731ea000800a05b464009608001c100a14081e20805f6500c464808a037ac800307fdff800041912800026080055700f424803408895c001a08080470002188010033a08001e46be3400a80801d9f0f2f4c81f408017e1000d7c803c0814e9d00032c800a09caeb1000018801e0800943007944819a501788001c269a30002a080173321f03c8012081c28900043880541c611000b00805789000af084e00801a35002ef0807e080061703bc84800a08011ab00918080680803b53000e308022080009d67d94c8062,
  0x29c8f8001e1637040074080051103857c803a0801b3b0af8f0801a080580300029c80042d45b4004a01b640000a08000a30280d4806e0809f3700c11080460800ed10023948060209d3c000e394ac8002a06794c001e0804ded00d6b8802808008ef01900881040803c8902128080b81d70f0000c080013d080017512b089003e08003a9931c04802e084af7b0002a08018087eeb7000090803e7131c40154a1cf4c01500800935006b9480c8085decf0001cc804e3c6a0004a802d4b0000e3534d4000a08004272266808042080ba550005dc800c8eef6c00306d94940036486bb8009e0802cb701e50c8034080085f4bb9f4801a08254c9000640800408000b5026478802608ad74900007480105f9d24015e0800da3002d108022080cde700332480380801bd7002f1480a62f38b000920800fb5021c8c804809c40c00fa4646b800f201f03c018086779402fa,
  0x80144d0c0d6c8040058c2c0032056fc0003c1ea1380066052d3c0016406e30009e080018d692d1480b2080b64700015080026f610c0028080009516a10c8054080038f0d779c8162086537100003085420751dc02ce10d0d0001e07d46c002408008cb045474801407bcf4001e0278d800180b52de9000008801e08043f1008984801e080085d3736c0801c080005358bc1880440199000048471a30000a0808119001b6c8020236794005a080524301032880343bc10000180801ad5039f908006a172c400560951f9700002880303b5d6800161fb59400260802267119b408024080059f002a2880100813cdf0028c8802c04168000dc3fdc08005643806402ca0801541002278831281c0a4030008044a1000c648036080939500a6488030080005306c2c8801c0814fad0004e08060027de00006080080500a71c800c08011c33037ec802a,
  0x264cbc013634093800140ec1b000420801f990051bc802a0800083025f58803c0816f7f0000a08108342ef001322dc97c007c1260fc0018080121f001d7c8014123ed401d8080045500c2c482b40c823c00100804283000bdc80a4057be4025e05dc20006007b460001c0e9088006e08001b712148c802408009d9023df4800a080b4e500039080180800fd100774080c80803095000e9080280800a3d00fde0803002b98000120800191966fb481101e80fc005808000e90a7d84809208093b3000da880100809ebf000708800c08012710016b080d40801639006178801009ab78005408001b100a44080364db5cc000c08001d30129e483502f357c022c0801ddb00fe34805a080019101d2b0826608021f50e01d4801008002dd1dd234803005469c0026080c3d1001b5880300f4dc80046080153d000dec8018369abc00020801727001a988006084fbc0054,
  0x9a6dc00286cb4fc003e56a80000e8080060d0096908006080dcb70070bc801e0803925000bb8800201f91c0030235fdc00040801b2301437c800e0800a39007f60807e0802f4500a9b4808a084d6fb000310800608137e1001cb480400800ce3019734801eb041f800020800c8300163c800ad2651000440dcbf800c4145860001a06b21c00060506e0002a080233501858c8066080031373d300801202d66400581f75d4004a09b9c800ee030054002a081458b0000d880305b6128001208001df0ce004854e0807e430104f880061a9ad40076080022d006c90801a08000ef0b149c8016080fd0d0000f0801408010a353e468803a12f8340020283a0c0226080062b0035e880840838baf0000c0802a08016e10013d48012199ba8004808020690b9f5880560800f6b272fa480120800a61a8983880045d9ba000500800065119bc0801c08466670001688002,
  0x80065b44e78880b68355140028080b07d001704804e023820003c080009d080074b02a0a9004a4e852401a2033690003208004810b39ec811a1dc788000408003d7018e108056080404503637c801c0805999013c74800608007c90138c08014376708004008003050193c8805c080a5a70008e0821008000710dd440842c08007f71d02b8803a081423d0019d480360800d6906e508804e094aac003c0800065b3577c80960800a21580db8808008004eb1cdd988046281d540054080037101896c80807fde9c00540804d0f002c3c806a36391800660800bfb02a39c800608004b12ec440800c094818001410000831bd0008054081a147000b08805a08010a500210480400b592c007806ecc4002c283d3c001c27c234000c080206300090c80060813267000180805c040cb80028080003d080004303a4590066c075fc00240b2cec000e0800cf7003ec8811e09476ad00000c85d60819afb00042081ca,
  0x1a14800448a9850029210000470b184c867e080078b008f708014080b6b3000cf880040800fef016b00800881cdd000342a8f88000e208a24001802a764000c080f0e900013480820804be3001020804e080d23b0056c4805641b22800366ac9c4005a0b2cbc7000008801608064f9022c7480360419a0002408000fb8b6c98801e08a45df0000cc80242919540020080654d000374808a08002f938cc00800a08007bb00a0148020080027700731c801208005f38fd6f8800a080058f002db480200800959009d3c801c2893bc0026055bb0001e080eee10030c480362e86080096080089b00212c811e0dcf2000ec0a0ec800ccb5459003120801a3500140c827011f324005209f3a800720801bef001104803008021970009e4804405689c000a0800599b0a4c880185ef0f8001a080028105558c800a3f5f7001340893a800040800dff00f6c080e4,
  0x3c40ec001455d23c003408009f50ca764801408045c700068c804e0a0d20003608011f50047d4806a0800883003de080205aaae00016080047f11019c801e080a0330016988054093a1bb00003080607c8810000608031c7015edc805008000890272cc801e0a8818003a09a5fc005602108800cca3379000640800125017bf8803e080173300c5e4854608100030008208318080247f003850800c0802ecd002bb880a6080006d0210fc8036051de00026024f5c0016126a6800060802351011cc48012080051102ea288048a43508003c080253d0b4c30803c0800e3b01f9c8801e1b6d2c006608048cd018030801a080015b02872c80102c0904004e08049b503510080320800fe9065c548006080022d660550800a0800d3d0032f48050035a2c0112046788007e0981ee5000024802c08128d7000e0c8006080a493000278800caadac000044148880024080001d0b33d0800c,
  0x814083000204805a08032b701dd78800808001d3080041900dbb9002e8a057c00360803023009810800c020bf8000e0801b31001ad48004080009501968c80440806cc70016e4807608017230e1e408068451d300558080f6ad005b4081d801b930000c08174a90005e8804208000d30139d4801e080006b0800191072679005ac43b3c002a10c830009c08007610090a880241ce93000608ebcf0001208006530287c480323bde38008e080bd8b000a14801204309800a208046c70085d480d4080014b08003e5032fbd00240803067001c24800608008159b5cb8804c049e30000815b840006614bcfc000c17dbd4002e0301800056087294900019480a083efec008a996a80001209879c001e080045d05352080aa0800bb90770ec80220803445000a3887ac0800dc9017450800a084b0400480dca6400120800ce30abdc880900800e8700efe88074429e2000100800a990188408006,
  0x29016000380a91f000d60801f9d003f6c801a1e6a900016080281f009a5c8042080b3c50052e080ec2320e8004c0802a5f000c3080bc080298f00111880360681ac056a1921a800280800137010758800c0805c890002d080ae08025cd00e19c806208003f10765b08052d5840c001a23895800660809113002dec801c26b59c0080024c64005e0810c4b000738815e08078850024dc802a685d7800220800ceb002a248066099b880008045a2800180852381000038802a080e417001394800a081191b0005d0805ad6ca1c0054080148d0398c4803c080045d032274801a09bcd800d003c79800320209e402867b6bb8011c06ce0002a005e6c0000a29600400363ce1c0003e080033700814c80340a5e7c00120534a8006e080edf10027ec805e08010f10019208014709cb80004638310007e08000f1080020901b145003c,
  0x80137b007d64800e08000e3016a00804e080335b00923c800a088a9e3000030803c02e4e8019a02c71c00525835000290080003d080075706f4a100182b8bb0001c080f877001a5880b095a838001e398ac4039c080c73900028c80060802b55046468804c0804db3031200801e0800a1303df7480128f9ca0002008001bb523660802208027a700651c806e080307101544080222281a4005a0801d7d0ea5e8801e080024104a67c80a80bf784016a0817fad00083881860814dbf0006ac801c080013745f36c8048b3c304001a0801e0b099d6080100d3d40001252ce9c000c08207e90003b4803608004ff7126f8802a05bbe400b413142400620800281063a7881aa3a72f4007e08001c909323884aa5d3124013c080014b028c4480e60800be1020cb0800465b368001e0ba9fc0036257d00007208a414003285cad8003405e23000080800cbb0021408070,
  0x805071004b3c8062033f80035408001afa57c88800408003016863d0801e08000e9080014b30efad01160800a3d003758801e08518cf000094815c09a2f400a026cd0c00620801565068050800a2a80940018024564001a080025f0800463009e6901120800089055aac805654083800fa0603cc002408cf95500008480140804aef0173bc8006b0a8d800301eb138009a08005a700f024802402a81c002408015c10040bc82041ef0b400080807be9007f4c85be222a00002e596cf400120801cf90019808026127474000411facc00441c472c0012462580002a68195c00520800641008e388044b11900001c08000170a55288078080061703c528803208ea4c90000148018099e24001e080585d0217a880280802ff5007ab8802c080014b0800185022a21001808000df0308b08016201c0c00180800e2f050de480c00af10400540801145001aac80aa03c1d8011e,
  0xf71e8008c159a0001480cc630003c0807bfd00904880a208005b3665cc481560800199c7c3f885520254dc00060933780104081aadf00023080124d41cc0034080013300f4748108082c83d000a448056085de4100011880184d65d8000a12e1cc0044066e0c002a0800d810227a8807e080031d08004490111d50016080bf0b001d408002080a26b001a5c806c14dcec001602bd580032080292300900481c0080236303dddc8186080092f08f268830208c684d00002c81d22a95a000200804973000820800aaa9e5c0002080a855000f388066086a6d30000a4805402410c000c0319fc008408030550078ec8066080ebb1000ab8802e080013d08001d3067a35005438321400080801181003c1c803a01cb60004aab7244001e083488f0003b08028080074502334080540800e75047c28805c08044590033e080d00504c000cc080dd53000108803092a978003e20a2540184,
  0x80c773000e8c800651005002800800c89069510803201c7d400420606f800340809a13004da08048870ab00026081dcc30012ec8030027d9400a208181a90000e0800608000df10628c80340803941020d3c80860805df101b560807e0802ae30012ac8076080067909c0a8802407d1f000060812ef500012c804e080364f0007c880240a788000140803d75036ce8802e0801afb026a84808cc455a40028076674000e1c271804d47992d003420800e2f012e5480128330780046080024b02d57c801e08009a300ab60805608e1e4003406f414000e036c50005808016f7014880805c08002bd0911d88010080007f097f68801802a0180018088968007402cb6000b8080005913bb10803c1bb98800240804207003f30803808001330123408046080472300666c803071ccac004208001cf08003d700b5b1002408044bf0188588026080dbeb003a3c801e06b9800034,
  0x80155f040a9c801e080028100d2288124080055d00a7108060080122b1a661080de083be0d00003c80da0802a6d014380803404aad8000e08079ff006a1c803c0803611001e1c802818e2bc000608003c70043f8809e0802ee7015de4807005d69c003e0800b659fe0b081ba25424402420a4b18003008003a12be3288076090f6c00ea0fe598027e0803c970288ac800a7c7bf8000c0d5090007467a3380006078464005aa2bba8003a06128401a0080010102fe6480700201840050080c2ff00049c808e049878009e08021fb0781f4803a0a618800325e4dc4002e0814add0007c8802408004b15861a0802c0872b77000058805a08007eb134b54804e0b18491000008807e98920400642e9cec003c0800d0f1c380c81dc08037f7001e3483dc572cdc0014b08b940028024d44002603216800040800e3b1a3e808036081fed10000fc808c,
  0x485cc004e08d320007e072b9c0084930c4c010608001d30800853008f11038a0842a1f00017480024c3cb800160800283083ab480120800313678798802a0818c9700009c8012080035b035bb0802a08d27c0002080123701368880120800a75018cac803455e21c0206080004708003cb04f6c102ce09987c006c0a95cc300000c816e0801a69001a10802602b90c0010080345500d7c480020803a1500208080180800059308510806011fb70002a47c4ac00100800061080060706294d000e0808f23001c00800c16bad8000608004d50059ec80ae038d80001008002d703e3a080e4ae4de8003608003d108005770054550146081d65d001120818a11e584005c75e26c00280803c4f00057c809e0850ff900012880c408057d3000e40824002b8c000aa08000c5b6465c80460f5e2000184730d0004a080142100f364804e080005304c90080b20845ead00027c81a008016f700425c80f6022970001e,
  0x800fe93a374c806c3363e4014c0e093c001c08afcd90000248164786bcc00340b6d3c000e1714a8007e0b4b54000a080215908cb68801208001df09d11c825e0808ff9000858801a0800dab04edf480c00803aeb00d7ec81c00802573000e4c80b611909801a208000c508004090369fd00e608055e7000c5880c6084787300005c8022080071f004518805c0d1ae0000a081c6870004448012019998000ca94310000832ad400012081548d00215c80220810c9f001698801401c6f00024024248021c3d469003ae411d9400160446e8001e080010d01004480720669a8000c9ae930001e318abc004a082f4250005e080821b2eec004e08000fb033c00803802dc5001f0748e30006c080ce510033a8803208004c114908c800a0881dcf0001208078080c09b000d5080a82fca60000c0fcdf8012e0807e6100a2c4804207f8280036,
  0x97290d00002880363003c40042080030500a8e8809408001bb035d00807204019400a81e891c002c08005030a7924803a061e00002665e49c0004081a8d900009c84f2080189d055938802c080061f24b270809c080016f205fa880783ecd580058082076b0000a8800c08003f503f48080480800a99c60f30803c0800aab004fc88098080b1dd009158803c0831b3b000130800a17808c002c0787fc00100b7f2400240b7084006e2881600054080664d0038988004080017b0ba5d081580804e0b0356c080b22c714400c209fb14f00000880280803599001878800801e0e8006a080353b000c54800c0f30fc00440800d3d0120dc80900ac35401022964e002e27fb1cc01bc0836a690007048184088101100003c800879916c000408013ed00c54c80020830f9500008080be08063400380801c8d189994801c41b3d4013802169c001408002097aae2c8004,
  0x640578004e080036d009a8c8108083ecef0000e4803c08022bd0c9b34804208097d9005b5080383b96e0003660d174003408139eb00029480440793840024080cb7100099480220800c9500a278801e27e694000c08003cb2c748c804e162b58000c08000e3b3637080aa7750c4011a0c23c801429fb55c03800807e6700166c8028080165500cbac80a8080274d00c114803e03234800340803b530070e0800608023c5002c3481da080e6e3000120820001d6e000720717bc001e080c9af0013008066081e3130002448034080008b02931c80080802b990b1d3c801859c704001c0803c0d01a4848014080161b05c0a4803a08009250e5128800c08001190509a081b87f93f0021a052c74007208eda4b000048801448eb100006080317f0017d480480800be109f1348064080044f00ba0c80060800df35aa380800c08002a1009ee8805c0802c8100d2b0801c917238003e0800709073aec81f2,
  0x80066533edfc8002083b87f000040801e0ba08c000c0829a0100011c8072084d05900008880520801a510222cc800e1cb838005408007eb0084e08004080022d09421880b6260d940004713eec0020080822501142c8036081e27d000218801208000e908001cf064c0500100217a4001aa4bc00006408007b501b5e880389db72800480801ddb001eb881f032a1380036d11f9c002403e2440002080040f009e208012d283e400040800b9b004bcc801e241b780080113e88001608038cf0167dc80020e78f800100800fad0182b880360bee8400560ef3300034327168001e1d475c006608682000140b56b800e408299570004d08088680520005c16f558011208434570002348074027e0c035e6ac1a0005009d4c0003c230068011402f0e001bc080f4250018e88028028f98000c080052f00e6408024,
  0x380cc00220802c3905da80801e9bb9d4001e080ce99000738802c2d427000289139e001800812a990016e08050086dbb300004080dc08e54ef00004880140800dc90018e082100800c2f00fdc081b00804b13042820801608007cd0d2714803c0800517006834801808195e9000bc48024082ed590000548044092165700002c80f63ba9d0002e854f64003c0800f470115ec801a0804fd900480882ac02bcd0009c08011453ae878801c08004fd05430080b029276000063e15fc0004080070900ac74803c7e648c006c8a4eb4015215b0080034080021d08002ef019ad10014080bf5f00014880420a84f400549e9e1c005208009551c41d8803c08100330006c080320dc9f4002e0528000012098730d00000c8158148bbc002a080467900d4d8827409dd70005a08011a528ae14802608003590e731080520803f7d007aac800c080422f000dec8012b086b00164080179b0796888502,
  0x80467b03a574807c080279500158480200804f8500053c80124d62e80042bd35d4009002c3d400721c0600001001abe001b00800c9181df80818e02a1f400ae121a1801ce274aa40190080571f00051c80800802ff900070c80d808002c50313fc800c0318bc005808008f527abcc8006080b0470049c88026861b0c00640a310400067c08180006080015d11f85c8062080179503fb48815a0219b4000208000ad02a6208036a7fc3c0040cdbd44001a0800107330a00818408000c73c841880ec03a120002e43169400080800167115bc4803a04bb4000840808c47001968814c0819a1b0000e084200ae6a0000c4f22d80070080136d0057d8806003964800d27f8a8c0086083f263000178801c04b9c000380801a870059f080ac08007eb007968802c08009a9177160809408e15800120800fd315e6048048c3798c0080,
  0x8000bf761de4801e082492b000ff0801e1905b4008c0800f0b0d3414806608003d1111650800612b15c001e080047f03dbc880840d4f8001de0804bbb000d8c802008000e3014bcc81260814899000278806a6ed87c00500806ef3000f64812608041f9000db880a814dde800581d8d280018080061f007158804e083ec4b000444803c09fd2c001a08004a302cf0080600800eb900fa40803008000e308002d7010de100420677cc001605b3b0006c08000670c3cd8806e10280c0124022fec00621980b000160801e2b0031ec8014080024101561c800a0b9c58008a081bdf7000abc815608002590246a882640801e6d002b80836608223d90009848038145cb400480b1ecc000405ebcc00ce26e990000a08000c50ac0bc802c080018508002e7039015005a08c630000a52c5cc00188ec674003e0801aad020170804608020ff04f074806e1d1028001e080020b0167748054,
  0x1000025501aa480d44633c4003a080475d004a88808c081181f000370803032c3900052080603700b8ec828ab9b3880028080148d0037c8807208900400360804973000498801a1e8c0c0054328fcc000432126400481e893400440801fb502deb4846211a248019e30536c002e066ea0006c059f58001e0800a93ae1ecc80021042b8002e080103d00adac803e080094903f2b08024d073f800340836d3300078080440812f71000658802e08001a501be1c804208004a30a5168800c080002f0800257180c01000608008cb6ec22c800c080015b848eec80b61d80f0006a0fa7ac004216ae38004a0842e950004dc804c0321b4015c084a84300024c801a37990000282b119000060812b6b0009e4800eb774c80048080c9cb007288800c041720001c187c98001eba77dc0078080153d0133bc804808001df0236ac80b4080ddc5004bfc842c,
  0x16d1f4006c2c82940028080004908001075ad83d00b460873c01e008028bd01bbf4808432a56400960628e00020081afdd000da0804c0af5180002098d14001868cc54001e99e9c8003c0800f590048e080120837295000784802a0800c6d003b088004080025f080045d008fa100387d4fd0001c0ef1a80008055988011808029470d0db8817608808cf0000c48358544584000e2a2cc00040082f97500024080140a0b141000008801608007cd034bfc8026335b60004c080011b04c908808c08001c101c0d080764a0ea400b0080bd9b00815c8066152d68001e080164f00161c817a08028bb0048c882080804f490032e8800c09c9000008b9c270000c03d658002208017410037bc808002875400060b85b8006a083061d0003cc80e008009fdab835c81ea08000e9080035f01ae2100600811365000a20801e08003770424a4803206f1400004080094d0021a8802a,
  0x8004194cb05480320800ae501004880841a8d800034043f68000208496d90002b4804e029a58003c0800115017300807e5a2fa400ea0808b13007630806408003d7080047f005bc9001e0809031000f6c803e032a10007808018c7045040830c1a6d9803b203582c007a611f900042080029500640c805a01ab88001008307df000378807807d5680006708b7c009608016152cd5d0802001e790001c1a6b9800a822e4980054080035b0a8120804208000fb65c574809c35421c001e1e898800066147840020a024b400340807bb300c6cc8062adff5000482e06a0007630864c006e080025700a9a88058085bc7300007880080800191074558805208023bf0014dc803008154d300053480560895e4f0000588244080006106aaa0842e067544000a08009070736b0806208003ad72582480100800c910042b480200800665da4364803c20f4040078,
  0x1f1c800580803e23048588801408020ed0007a08070be0380005608000ef080025703733502be08149db0014688588080078d00a768803408002bd0113a08012080b9dd001d1c8036080004f080007f912871000217c7dc002208081b3015d0880425d8de4003002e56c0020080038b3a31b4802816149c00ba0801c99071160800e0802a97004c9c80401c353c000ca54704000e08026ef038e90801e0802d7100124c80120836b810001d080a60f37d40002080060726cd20805208002cf04479c803e02f38000600800959003ac080220800a8b0028748056080201d02f99081a80824313000d8081c8081b54d0000f0804e115e0c051608000fb05179880501d526800720803e4100052c801207a180004e08e7ec00303cde14004c08001f708002f9016e0d0008080143b01c6f4801c33615c003608ad221000048805040cdc8001c01d0a0003e10c6b4001c53c01c00506951ac0010,
  0x804f0902d4a48060080011b080028101e21d01b00800283069d74817c0803f0b0016c4805214ac0000120314c40006080467b00033080740806e4500026880fa15a5fc00126601b0000c08005db012be8800e01e3c400181cdfb4003001ec4400e408000290eabfc80340800745357fb48002080199310109880100803d2d001a8880182a877801280261c802b80389680042086f73700006480a01608b400120800233083e20800c08389a1000528808a1c095c000c0801145001f2c803608022bd05ab7080300800eb9008190802465ff2800320805a8500865c84020510a000ba037bf400520801979061db88078631d28000608005d1004d3480020800e214914988048a8557800460801a0300462c800c082dc9b00039c80061a8c68004e07c6bc00060800eed679f2080ec08004cd068768805e08057d1007524805a0a1b3800420825949000e4c800c0b30dc0002,
  0x73e3c000208031c3009c40804e0804b77002b7c803c080cc230077fc803c01ad3400400b9c640062084d473000050802a98776400060802aeb000d10802481ea080150081fd99000fc88102080d7a700016480f408098dd006114819a62dcb80028530aa80012166854001203e2500018024240004450e1c800b40834af500005084060800a6f05c544800e080240b0037a8801202d034008e0804d65000a3880300802d9d070f68800c082fd2b0000908008080046904a2a080160801ca309d5cc800815799c001e62e3b8007008020a10c4038801a08006a300800c80400f73a4008677a05801a81a1d0801040800139080059500fdd1008a14d8cc010e5b16c000460800a670335f4800c085079b0001ec804808000e56113dc802c595bf4006008023e300c41c803671084800e80800d3f021318813a0800db72b31cc80ae080b3cb005768815a09de3c003c,
  0x8001a3014cac801a080233504034080600810631000b80803c0bbec8006c81a630003c71aff800640813b2f0005d0803826e28000220805ddd004e3c80620814615000208803a1d271c04c40800acf01b3348048080a3a5000c44800c08029d506a97c80ac24d3a4003219fd0800e2080006105256c8030080002905abac80184771a400244a0cdc008c08046df000f4481120801e0b0123c0800603edfc001495cb04001e0807baf004cf0801605d0fc00120801091427080800e33f0bc004e092ab8000408000c70246c0801a042194001e30f890005a080222500cb5c802a0321f8001608023630cb40c800608078d3000e1080200d57700078080341b01756081a202e20c02580805d55027aec833c1f749c001a080968f000c40803a0806f4d001cbc80626f28b8003a083285b0008c4806e0803109007958806649f08400280803a2700b25c806c,
  0x82471500114c803e0856321000178800a0801faf002a54801e0801837002bc880ea0802b8d008b4480200804e9500ca1c801e088afb30000288034080004708e3e08066080130d00171c8030080bd4f0002c4804201a9d000900800c411ce0f08138080062f28ec608050080199702f2c0804e24e0bc00240d5f4c0126044ab002140626b8008611bc9401420d28e800086bf0480018080148d00158880d271201c010008002f900ed3c805001f244000a0800b7b1ad0c08066088092300012c800883f62c002827936c007a0804a5d0114e080300801297039ec0802a0801a6900d37c8070082c78f000084801e04c650001201c41c00300804f19001f8c807a94f4a8027a2b944c02c00815f5300010c80520800595004740803008003ad9ade20812c0dbe8800c008000170b94d880366a617c000802706400060800101861d00816e080130711a67c800613f2680052,
  0xd769400240800be1749a0c801206a818004408010c9018e20809a083dec100059480261d3560003408b488000e03026c001895695c002a0445d800283c15d800600800aa90126d8808a08025f700315c8138080002f50105481100801c8b00087481ce080167509dc188004080022d02f100c05c0800ab53b0c688028132f1800b4080258d01f9508018080a2d70019e0803208023ad000f4480240c57ec00580801e2f0740c4802051a9dc004005adec009006a88400140801a3503db64806608003ad03d6308012080052f53b6cc808408003cb4e12f4800a08070750022b0805008003b306f9508078092fe000404735e000683aadb002a0c717d000a2080013704cd5c80be0e3c7000242cf23800180800949016cf8800c0801a21001f80803c0802fdb00a818805a0800f591f59fc803203da50007e08009a300fc94807c119934004e0800fa3342de0801e,
  0xea9c00050acfb2000a2080c9370011b480ee080040f0087008140080038b258280803a080002f08b82480180802fb30038c4803808006c5008554802e08029ed0362d081140800f0d004b7886d45434c0002470cb8800360b6fcc0036024b60006408390890004c8802408743890001b0804a01baf4002809fd1400302bbeac002004cf6c001202a508006c0807fed0084b08004080386f0005e8800608009fd0e457c8042080336700e778801e03a80c0018db753c000c1105bc0030080077900870c8018022ecc001e0ac0c8002608033410007e4800408013df009e4c81440a52ac001a03f0280028080016f01828880502726d8006c080055d33445080ca03a70401dc0801a1702056c812c73d5ac0112a289b8009c08004c7046230843a1b430c00240800c9d1aafbc801608027950242e880501340480034080d6310010208006,
  0x3950c0070080cd0900378c80300517ec001e080109310e6a8800c26ac0000fc080035b029808801a065a6400100327b400862b48d8019e08026050135dc80a603ada0002a1377fc0002080108002e20550c007a111a480034080119b297870808408007e1002ef8801801ac28003633f9fc00320800b51018e08805a0c9434001e0501f800060800bb700ef3c800c081237f000884802808000c701539c80e408150e9002d0c8174054eac03727975b000560806791000fa481180800d81017274800e079958002a08057b500afc4816806940400060987880016081c637000e94801477345c0132b3129001801c05d0003c0805c0f000dd88030080dfc70015b8801c082cfc3000060800c08010c100a75880540802287027360800e0800af30038fc803405e524005c01fd54006a08000b5080078d014a910036046aac0012,
  0x80031d0b184080182004f0002008032c90085708048485ec001600800281009480808027ce8000a2080036d1b9e548010032d84001202ac480018080118346c218800208001d3083ccc801e0804d83000628800408001610800175014b8100d208013c32d720c803c08ef5c00505a4504003413815c000802137400660808fb7004d80802a080a6e70012a4801c080009708000fb1eaadd064208026dd04023080060800c95002cdc80020800cbb004f60801808000833c09d0805a0801bf700650c80be632d00001e03921c004402ff0c001c78dfd4006e08025930006b880be081a9ed0016bc81b60e244000320801c81001a1480840800e75000f64804ea9646800720fbc6c000c0801ad71c183c80420800edb03fa4880040861bd3000030802608a616900001c8034085526b00008480ce080794b0055a080ee021c24005c0802231000c9484aa082b541000098800a0802e1903bbd480600802c7702dfb48008,
  0x52a294046208030ef05778881da79e52c0108080769f00344c807802c78c002a079a90000a0806bff00030c80121303c80032069f9400160802923079ab880120810a4b000abc809c08109b70019bc8042cd8d6800d401ce20009c080035500c9c880340800029080003b076201004808018d10ab750801e08001b10699b4803008018850864848020d939dc003408018c104110c804208011ef026fe88030067488009008003a9094b4881f408417dd00034081cc0e6748020a02913c008c1cb0dc006c05b8ac00123b8a80001808005170032b08012080008908001257cde0d0034080391d001a1c802608c0bc3000088804c0802e57061ce080720805b0f000c2480de080039723e140803602f91c00380803199000b8c809035d86c0052031ce0018058c0e0001a01b634000c08007bb746054802819eb1c005604b7b8002e0802ab904481480720808f2d000408836c,
  0x23a5d00026c0e68c004608008150f51a88084080040f00a650807e06defc000e094328003a0801051005fac80840805e1b000c84801421669400045daa4c0078080006b17562c80720c50e800260c48ec003a080f52100535887a408b803700003080a81a502000080801efd0010908084094e2800be087b3bf00018c800209b42800060801ec501bd3c805a08045bb001798803002a9580034a0f8c00014080340101083880400804d0f023b0880bc086f107000020801e4c6d54000c08015b50b817480600db93400581bb514003e080015b080045d00c2610034025758001a3271240004080e695000cfc8048080e807000114803c02c214000608002ef020d78802602b49c002e080089b001b00800e080055d002c5c800ccf655c0048065104000c617f0c009ab3979000020801bd900265c807040b7740038080cb0500081480f0,
  0x4bb454004a53bbe8003c0627d00048046780000427f5b8001a08067cd00aa1480280896abb0000b480d20804b0d03f39080620d63840220d4c9f405480e74240036081b8a70002b08016086200900003c80bc06199c00cc51c27400245e813c00160ae7e000300b3340002426c80800c22cf24c000a0800655027ea0802408039bb028278800608006c500b784802a0800443003c48804201d154000e0874eb5000088802a0a7d04001e024c88004608082330015b480c20800199020ca88088525c78002c080017501d570802808006d901044080020817d49000c94803a022818001a080008902df1c803a0c0ae000602ba6a0000e53110400e2084348700030081d608002ab103c348046080215b00df6880389a5598001808017b304926880b406a8400036080402b00397c800a0225c0002008008a5020c008028,
  0x80aa640028080135d009b7c81c207eb28001808042d30062b88050757888006a0802bfd001164801808019810018cc814c0be3dc002807f76400080b272c015406efc40002985c90002881366000260803a27009724801e080c88d0002d8828008c4b610000188050080539f00cef8804e3169c4017242d3f8008638135c000a08116dd00037880140866a810001708060034a30010808006ad08a4608240080015139bf20803a08003d7015e4c800c4d7ccc0036080127d12be388078080063d007368805a36b2ec003c11bcd4005401d52c00ba081c0c3000b108012080015b2b4afc8096080098f03876080620800959bfbc2480662b0c9000240853d7f0000888246080ed9500152c820a0802f410035d8814a0803b5900734c804c92aa74002a0800841126678802008015290e18d8801c0800b0307c650803008059b10005d0805a08658f90001bc8036080f8ef000d50802a,
  0xa4c1400060802303003980802803edf00068080090701f520804e08104530027d480305459fc00287e2afc000e08001f724b7e883780321080094080010d02ec20800c08002e38fbff8803c56b95000560800cf700386c80d221f800005e1ca34c006e08010af001088811a24b41400425270b0002a165cd4003c0801e170013cc801c0de9cc001e098c10004a0d426c007c08089230029c4807e080051704492880360801f011088f480c0080b791002634806208020b900185881b00804513044db8803a60a584006e081a42b001d08815446842002783b4bb002be081e61f0019848034080548f000984800e1a61b0002e06102c001a08004cd009e208052080038f6c6b1c806c3a01c4000e031ac8002e8e4acc001808430b100017480545c0cac002a039e400018080153d0748508168080281f0015c0802608094970004e4809c,
  0x5c4bf4006e080ca070025b880be080187100cbdc81be080259d035b0081180da370006008010510892b08018bc81a0004a2314cc00288243ac001a087d9950000b8811e08002a1080037300936d01b808015491500f482ca1069e8003a261dec00920802b3f002810806a08005fba9461c802c11f91400d80803ec901a9bc80040a81def00000c802408016eb006f24806208001b105fe00803410f668003633c564003c08018430025d4800208054b30354d08076989f4c01a6247a9800e80803745005388802a05e374003225f010001c086b1290000a8800c08008590b7d20802c080015d01883880ba08fb84b00005c804c0808e63000f3c801e11c100001e051b94007a159770004c08f0e110000188018080025123353880e40800161aa424080960b4ec4042c08008bd3f18cc807a0811f510008988094036ae0007405d0c8000a08063c5024bdc806809f52c0024,
  0x8047710285fc803223d1b80054090aa37000040827a081a23d00077480d4364a6c02ca01a530004c9d3a5800240805f9900663080020800c2f0246dc803a73b6a80096080018d030da480804b4ec4009c082209f00009481200fb0ec002a1a2c400006080279b06af04802a284a20002e080033d08003e5014a8500660826f81000618803008030c70604f8802408007575dd23080e611260c028e19dd8800a017a4c800960800a633d4b44800c0387840002080050300ed20801e080229d0013fc803a1a5590003e080100f3204f4800a08123710020a080060800fef1080e480601e16d4003c08004fd004bcc819430200c0234085f1c01781166f4001a02ac580012125d5c0028080015d2c018480020800af30277d08088615120000c08071e1003e888032080749b00091c803a0438f0000c08991af000018800c0a92c0001a0b98fc001c,
  0x80073702d23480141ce034004e0817c6500011880588bc2d800fe84103c000a01a8c8001a080c8f9003074802a0803841060400803c9a80f8003a0f4e54001886f64c00ba0800db70a95f0801408007570bf96880540803491000760801ccba4f8004e7a3cdc002008008f9017da4805a080006708000d30389c9004608018eb008cdc8072080177b0175c8801e5f7624007890c8040044a28b0c02c4080042d0058ac81060800f53058ce081286f4bd0002202facc0002662c380022080a9bb0006b4802c01a90c03c036547400ac0809c2f00789c8006055578003c080c7fd007cb0808a08006df005cac807238d9a800122866bc00266b7cc800060afabc0022113088000c0909c0004a08a2ccd00001c8010080004f032fdc802c3056a400400a59b40284081c8bf000374803a080007108000831a3cb9001408079690065908022,
  0x800a572709588088077a18001808001af0084788036080049301d9c480120800595019398800c0800d1f09e8808008065bd000180808fef00124080043c4338002408006df0b72d0800608003d7044f34806208029f30498a0821408000254f783883980800043ac17c8801c09ce10005c0803d3f003868801c080092f006de0807271148c003008002bd01aff4804807ae4400500806bbd001774807827810401ba01c488006e091934002e7721d00012c65dfc0018080003d080006527363d00080801c2d02b7148004099965700000c803807574c0096057d7800f408576b900006080e0c414a001960863fb900009c800608005ab1bcfd8802c0c36d0003c03a5380040080268003803b10800220802e9d00c7a4869eb1cf58002808003f5014e98802042e5d800240345d0002808016e10279c080080814323001c30800aac962c01040846abd0000bc8004,
  0x8000d308c0d0803003e8500018080046300bb208014025a9800240801003007990800cd81928000c0394c0002e0875fd900003c80085b227400280800665005c4c802403bebc0222080006d0c9d3883a21e120c0276203b68004a08008338ee83c804e08bffad00006880100c98b8004a0205cc00120256c0000c049708006c080007123c710801cb59428001408079ff015eb0803408003710228a8802c4fd890007e080050900512c801e080065508006bb005169001603c6fc003008001910d2ce480300ca584004a1ff9b8003c022f00000a071ed4001a08626ed000038803c02f840002816cb9000201a74d000de08015d700406486000802353004d54810608006f10027d8802c0838dcb0002f0821608022670092e480360dca180012d7035c0004080d957003aa480300800d8b131d24804405c134005a03c37000e4,
  0x816a1b000e98819e84b6cc0150080a28b0012c4809408001c9080052f00dbfd001e08000493a00f8807e080021d08003370150fd002a0800151080077300dbd900b6168f1c000c08131cb001db480100801b4f00747c802a05b380001220259c001408000d30a5a64805824540c006602b63800300801297001ea8801e01f8cc004802d03c00360800c73065ca0801a1016d4003c0800095080037704804500acadaeac015c080017b0800407024fcd008608105d90000f8801008006c502bcc881d6080425501cd2c82ce08031c3007b90805408006a303a5188002080f67f00023c814a0800985003230802808002a100936080b0080001d134c008036080084100d40c802e10e7f8002a080280d000594805a08012231647f080060802f0b05397c8048080387106183c8018080006b03af1480563a464800f00801619004fd88046080019912ae6c800e60875000d202a2bc00180801ab9000b8c80d2ced7a80018080f18d005dc881ae08ae719000024801e,
  0x803ee1023e14801a663a6000c0bc5160000a0bb9a4003c13c2840012080010d08001f30230710020037af000b408002c503801880281cb2b80018080157d023f58803c08000b3053eb0802c0727d8003601c94c001c08016d900dd7c803008065ad0009e4802a030de0006c08006fd001fc8804212eb14006e02dd28012a05da8c00300800529d3a61c838c0807e9100056c825c08004cf034a3482220800e09004e6080320809bb1009824801008043f1002394801a0800397042838805408000613274c0802e082bb7100012c800251152000062dc70c0028080241900186c801e080a9a3002b0880360c390c002418000c0036080021d0823c880b00800283012bc88018081e3800662f8fe4003c08007cd002744803c0b1d6c00287b696c009e080010d01de9082d006485002140817f8001e080da7b00024c800e082883b000070802802622000ec,
  0x56db7000260813447000a3c8016080001f0800071431179008008005bf080062f00372900040803f590063f080360800c250072cc80d4080d5ef00286480780847ae30003d480043c8cac009201a720013808006fd02449081b60973efd000014833c0800dc7003cac805e080279d007d70803c0c54a8005c08007cf00a720805424c7a8004c080887b0006608062080352d0320cc806a024f48002a14661c00260e361800dc08038b7071fd0811008cb029000050812a084752500014480240819ecb0002ac802602f76800161057ec00420239880026066e5c0060080db230053a480dc0801591001014801808036d107dcc4803208bde0005a0b759c00ac0800c8900ea9c80663a1838003808016d300843880427ee4440064082820b0000e480a802c78401d608010f1033bf081f20801b5907d12c82ca64178800f4080074fa6f0b08002082b6610000dc8046080003b045060804445f5f80022,
  0x9b4e0b000018805a08006d90a99748014082cb7f0001fc8006084782d000040809050aca000460802ecd07f20c803c0818a4f00153c8014051d84001e0220180010080112710c338800204c93c00120bb79000280800209016fe08036080069d0899c48104080959f0003a48048080c395000aac80d078332400060800c07959f10800e0801d2313e344802e9f80e8007a0b458c009403ae3c059c0802bf305b5bc8268c027cc000c03740400120215e8004e0852547000054800e08079cd000620808408004eb031d188004085c18f0001b0800601cf74005608002a10096c88078769558002a038ffc00ee034e1800f21defc4000c08001d3080037102ed8d001c08151750000fc800c07e1ec001a081f9510001b8801262d3dc004208064c7001f3080060803599000884800cb96bc4008aa27268007838f2480016100003d9872dc802a0814d53000498806c,
  0x804ec10027b4802008003e5390884806008018d1061d8c800a3885d800bc080010108001070f8ec1003408006533113e8802c08001cd012a0082ee0802831008dd4803a0805615001050801a16228400060685d000b20811cb9000f2480060800d55001200809c089fe9900001880422e5b94003608014cb006d988030080997d001128803c080016736db00802608002f538dca4800408565790001bc804e8fc610004808009fd01c680815c01e8b800500be4c8000653f11c0004082a1130000cc80080800779001edc806430951c0036798ed0009c5f935800ae082a6730003e4817c080151104123c80e208003971cf980800c080fc610005e8803c638610001a0800cb305c08c803c0ee93c000a05bfb000320e1a0400be27459002be483fb4026007af5c017e0800c410a8a9880960800305068934802c03878c001c080004309507c80260800f95041870802a4ad6ec000a,
  0x32d38002e25847400200225a4002a05f6f800a608000c70492b4800208010fd006038800a07faf40056035d880036098da4004616695000fc0919680062311e6403900f584c0096096f3802b827edb800842b67f000280800a490a5de0802a24d40400900800b2d03117c800608008f50475208006080060d1e32dc8012021270005c080006508000bf098829000aa434cc00021b3a60001e03832c002e0800199011a18801e31bef4002408051cb005e2c803c080b053000804800634698000900823c2d0002a0802c0806c77010688801609b6f400120810ad7000dc8803c5046c0001a1dedec005e2a2310000c08083570019c880120703d4005a088584100006080060804faf01d8148068cb1b6c0042080ba2900070080b21ebdfc017c080bc5d0009d480d0306f9c02786dbfa40064,
  0x1e9ae0000602682c0008080012502456c8022167b8000020800a7501030480400753e40054062e8c001e0850ddf0000d88008266d080012080101f0014e4803408292010003fc8008080a3e500055480180800eb147a41c802a0801a4d001f48801e033304006a08006798d33a8806c52d400002a08003a15afd5c8018056de40018142494009c1970f4001a0a1ae003cc080e14f0006f8802804e52801341a81f0001c0e5cc8000c0800a3100b7c08002026a64001208fa015000028806c0800503a439c0807208087bb00106c8052080004f08001bb0701590060080045500bb08801e081d5a90006cc80c008010bb00105c802a0802abb02ec3880b04284e8012a0815aab000d1480960800593004548801a02536c0006080b08d00368880a808006a16d57a880c477bd1002701b213001a6b8be74004008025310012b4801808007510641648050082734f0009dc8006,
  0x815f4300280480061c5ac0000c0812b690002688048081d1770000f8801201bd6c000c080c5510004e4802816ca94006008044290004ec8018080143b000f8480180804c1b010a9480866a05a0009c03363808b225beb400e2080004754600080aa0931dd1000014800a080098f923628801e063dbc000c0985ec000c080025f18fb7c800e0805297032e308010080539f00f210801a37c77400360800ceb00463080240800a9f00c1e8802a08003ad01a7c4802408002e7005374800c080055737157c80940800a21166a4c800601a8e000a8c30930001e08023dd003d5c801e0800b511884d880120809a61006d74800c2091cc0008999c74001c0eb89c000c080092500855c803c08002b300713480540800d790e580c800e069380005e08023b10008f4842e0803c8500ca78808a0801723004aec84860edb0800ac02067000a8080013d0edba0802c9dffe8000a673674002a,
  0x4d2d9c00f40831f610000e481f401ad8c021c269adc007e115ca0000a1b6fb40018080b3c5003f6c801208004bd00fe88803e08007cf0124fc801c080015b0100a48012088b0bd000120800207284400340800c61344c7c800c58b8dc000608007bb2ec4d08036080c92f002d248042019e60006692c70c0042a289d0001a081052f000254807808b7145000094807cbcb50c001e08002e70da62880183cbb38001e09604a700000c80b4080014b0be1648044080bab50009ec80761f20f000022351cc00b21ab848000208015c51b9784801e062098003c0811ba500235080a81cc0c000063a4a34009a0800fb30bf280872808000b5280cd080361e1574018a0800665002370800c08b8789000078805c359360005208014bd01350c8006080161b05631080660dfb84008414961c00261a8d900058080042501d6a080145c61380036,
  0x384b40068080c2e3007154800608196370000a080403937e0000e082e8cb00005c80240198f4003a0800ae505b5d8801a08000830242ec8064038e74018c03590400320800c89051bb0800610bb840012080004908000611b4d21003c0816b3b000818805a080279501f33c80880a7ff400180800065058ac4800c080007145011480128dacf80014071ad0004001d9d0004408011270033b8814208011d100d70481640800e1d288b1481f6046410025a7e9fec0184081e92f000ce4804808005271b50ac80125353e00018080478701959080507100b0002e08001cf0084e4805a41be0000c849d3b0000437bcd80018023718010413b1d0000a082b7930000548006080003b04b330801208011390610a4801408092a10006bc802408190670007b4802e0812bad0031e08038080085375cf10811802aa80005421fbe800bc0aeb60027c07167801c2,
  0x80bd95006a7c80de01aeb800120763f4002208003010260a080142c3b88001e08636c10000ac8010080187d00369c802a0bb6f8001208006d90038f4803e09edf8008808005bf0100388132085048500018c80260209d806402aa428001208000472a29ac8018080195b007fec8032130c10004c082ebdd000ac8801e08004ff04a4fc800e8eedc000100801b47000d2080360801ae3063abc8008080227500477480be080044f0059e8806c08000b5015630813e097164000c18f27c0044080240b000a94802a08003050055a0800a08002832bd00480083213a400060264b0009008a590000c080e1e5001298801e026354001803c19400580802897000e34810eb73e400110097d05300002081860841be100007c842c08009adb0a994801c3bb5b400620801c3d01f64080040800d2146d8388048080b9630003788044384e200006d4609c00400800a1f0244ec806c,
  0xb92d90000a0815adf000144803808b97f500005c80220802fdd001e18800c0800053119a90804a09538a700001c80d80bde5c0118180000d57455480c2080316d005968805a10ceac004c08003fb46ddcc8036080753d0002a0810e08000e31219ec807801ee9401ac138b9c021c100006b0216f4804608016af001458800c080019108002ab0091e10012080009d08002d7018b7d009c08a2340068086a4e3000034822c08165b5000d44808c0800acf0603a4801693d2a8005408000c739c6908018054480003e080673f004b148004134a3c00600800ae71c4a6c803208004b10065688016080240500ba2480f2086e8df00005880d6080008908001990eaf5500e6022570002e0800fe90f0f6c802c0247c4007008000bf08000df017dcd01340364cc03ea2e748000700801525011ca08078c01230008006eff00004084b4190000d8806008001eb088ba880780804eb5000ca8800e09de14001e080022d01aa2080460800029080011b96fad50128,
  0xcb560022208107c3002a94800c080169f000bbc804c4ad654004808011a7012f0c80300800bcf0065dc801eb204400006056f4c001a1e8c00001e0804ecd02d6f4800a0800cf17a4090806cd09578009201f064000408296d100015c802a0801f750047b8806e396c140052080215f03a8a8801a2e027c007c02256c00e60802f6f000860806008058a302b0608024081178b0007d88022ae1e54003805ca7c005e0821b090011e8807e0802dc50026048078100006d2692d4801808003fd003e6480d4080055d1b9cac83fc08007d30e626c82c4080c83f005eac80be080071310c57880241306e0001e08006a100a3bc809c080018d00c42c8018080065b0d75ec801e877980009008008c30458a0808cda9cf8000a06f174005608000bf8bca98800a2ab754001208000831fc5f0804e05ad5c000808006b9021db480161abd28001e0c1b24001805a504000e,
  0x25352403bc3852ec00061302e0004e03bef4000a3015f001381fd100017c61aeb80004080036d2e08008008080153712ca90801608050350072548044034b04001208005038333f8808a04a50c00160801d350892388008091828002217e86c0014084a02300007c801601d67000609190b000085bc7e000720800449174a24802e0800e5d001e60800686c2ec0096096022f000018835c080173306881083062d9bd4016208c227300002080ca09674cd00000c8068083d0430000f4801035ae0400060801e890031b080120803173006894800c0800af3008ebc802604c498004050203800f81aebb8000c0839df30000408076093d8c00300805b2b01e06c800e7a06a8005808016e5001d88802c081753d00011080b25d377400060831427000060804208000710424d4803812c67c03e20813ed3000c78821208154ed0000ac80d2,
  0x80096b001cf0810004eed0024801c64006f0080007106716080340228180048080f0a30032e8803c08003290705f080080801c2b043d60802e0800fb50036cc804208004fd07398080560ba8ec0016ab32e800140811705000b80800c28a788000408205c30007e0803e08012b300f424800a0800b29014910806c12a518001a238ff400120809505000620804c08008f9007908800e08023c50d9a0c808208da38003202f0cc00c00808003006db480760813d8d003cd88050080162500b8a8812a01feb40192290700043aad0a2c015a16177800cc01cbc0003008001610d0aa0804403c5c8005a04987c0082080074b0bfd60803e03a4b400345381dc0014080094f02089c8006080008901c228805408010fd0093a080122007bc000601f5100022d9ea5c003808070ab002f8480f01eccf400425ad6b8004008003b9043278823a,
  0x1195c4000a0800a7f017e50802ad0824c0032080f2230001e881860800d0f35f7ac80b821617400020804a4102217880a008003cb005118800891577800340800a9f0e2c20800e080089b015e5c8018058db400221a05b0006c08002dd56c958800c5093a000840800859003be8809c0800871002b2080967580640098aee224001e080ecb90022b880606cb0c80022188ff400620860cdd000140821a27c27c01dc2b717400ae0800a1f01767882040804f090112f0819e4f477c00c00fc38c009a080139d06c78080064a15640002ca6210003c080074b008698804e08019b101e58c80280800a3900297c8014750fbc000a0800443236c70802a094940b0000248048145074005a11f2c8004a080028d4d37ec804c0aa67b500000c80a808005112b27d48012787ff8000e0b882c00240800107035c3c800a08020650032a08054080018503dc388014,
  0x32130007a0856f4b00002c801c0a322400ba18189000140815a910000f8811e08257b90003248036080146f00ab608086080205f0009448016080008b0b2308803202c2c4001008006470387fc807208001e700ab00804a28844c002e2888100008080045d00bc0080160233040044062e64001608025ab02aba08038080327b040d3080a00809b8d00591083b408007cf1abde8843a08004271d953480400802bf9062d248008c9c1ac001e0800df30916d880124ce58c001e1201d800660802141004dec80dc4f385401044606e4000a080004348eb98801e0803a13066e4c8006080033d01968080060e0a6c0024080420701217480801229fc00e808000e30428c480260b5390005a43a9b40004086229700018c8008080010f03163c80840fdfb400a8a53ebc0052032a1800480802afb015b8880745a5d7005e003b91000a80acd40006e,
  0x2cbddc00140bd41c005e080f30b0003a880600abbb8001405c9b00076080006b02e80c824e0802615000ea8802e0803daf00105c801e0231f0003808520cf0000808030080285d0017608076106ddc001e555e8800685d7cb80036477ff4000a080c509003c18806008069e30002b8810a0800bc30488b480b825c20c03d881f99c00d828dcc40032453a6000060800e8f18c824806c10555c0052080040f0039a8802608025f700301480222d70c8005a08119ad000894824c1c1664010826277c0008080309500646c80066cd330003c1436080024256db0009613d72c009608007ebc19868806005309800520801d87001f14806608023c90648188024080002b0fca8080140811e1b0000c880cc08003a10d1e40808a0854659000094811e08a9900252080b57300117c822408c3cb5000014812a1ad690008c080acaf0068688004,
  0x2f850001e0801f7b00092480860806a7b0010e8802e21fffc003208bd41500002880180818f350018b88006080046900913c805802e704005407646401280805903014a7c802e08001398bc57880120801c090012248042415fe0000c080024b0237a88014080121f005aa08030080006d27b80080de09040b1000014801208086b7000620809a08005cb061a348026080024100d2a0802a3ca0e404ba0eb9c800020826dc100095c806a0800089479a00805a30069c03380800dab004864802808003c701cefc801e082c5e1000210803208018850026ec805420f94400660812bd5000118800c7df0e0001211d51400340807fcd00080480780802653002d84800c093488700000c80140800a9900fca48076080161b01cf38801a080858701586c801008023f30112bc80540800e090c0f24809608013910068708024618a980114080124109eca080da01b85403f6080095958cd80800c106bb8000a022aac003c,
  0x804c2d006b1880be0a1efa500000c80d208ad98004e080046395841c80d2080004fb8b378809e083b70500062c800cb9540c001008034570088ec804201e4500014080353b01b0688022080070909b46c80ba9a0710006c0801d5d00907880980d6298044808077a7005208833602b53c005a01c6080002080207d0b792c804208000c108000d32d3611000a085bdf300003c801228af58001a45dc3400785816cc005808028bd00c6548006080018d080074f00fd69001a63b98c007e0826f8d0005788030072b08003c0800cb300c290801608098bf00029480c208000595a830080ea0802851000b7480100800fef10892480180801cc9010ee480d208007cdbcacd88002080928701043c801c0803a4b000f9c805a03faf8002a08000e5bcbe84806e0f9998002a080461300195480ee36c888005c080092f0026308034080022d080026906dea900bc047b7001c808011f50014c0840c0844fdd0002e880ea08387f10000cc80a2,
  0x31ae000840802ae30aff78801803a41800220800f0d0042b480060800905110d18804e08006170048fc80320b2838002808069c1004ba88006080160f00a8cc800cd58cac004a52771000240802291035cc8812601e4dc000a094ba8000608000650800233053d55001e649ce0000ca4d76800780c5b08005a11f6640044080315d00a49c81f875a91c0004024cb400a20843c090001e0801e5f303400181914240006471a08000c080007f0353d0808a0801a35030a5c805a0800529032028801e08bd08b00003c802a9b25d800243b52f00068087f2950001608016105e7c00061144c800082b0808008e4d8adc001e1d5ec0005408679330000d88036080675b005c64800e080025708003f5012771000a188034001e08001bb3204c080840807f39000468800e01bd340070021c3c00de080001708001c9181b010030080259d004ce0802c,
  0x8020c30b6914804c0881e65000024801a0332a803c0085812d00005880100801b9d001068806608010730016d4800608016bd003f30803e24205c000a080009d146b8080080dea7000180800d557903c080644e4ea800600801669017328800205e9fc00b20201300066080033d006b9480da0806085007b10802808007c3072180829a08020e300090c81440d284c016208003d101a700801408023dd1290288046b74f8c005c14e99c010c53b88402d877428c00045c073c001a08009a3004c90802a7ee054000608005577e4c70801808001d3007f0080120805fa10002e4809a08004430082088044080059341c7a08010802b0000362ba13c000c05dc0c000808023ad0b9c84802a080061700aef8807201c10c002808037f1003204800203b9200076080085f0040d480560807685000388809a08011ef008934804a0806f1f006e80823a9186940480080683f01c3848216,
  0x2c31f00032080085303f524802e08000df07b2708044079378004639e6ac00aa0801471001f58804c08116ab004170800684846c004e08005e70204a880060340d400504bfc14004004236c003e08f605f0000408288080c83900187080940800281053958802008107b7002b18844a0c66ec0028080016702dec4802608000c70220788042bd4a240058080b875007dac801e0242b8000c78c15000a82298c0003c080a81d001de8807e248bbc001808001c9080031300ae3d0066327750001e08001191653548014460ef4001e061cf000040801ad50028f880ce21ee3c00060d2500004e0800649a4488c8004364d1c00bc030994003c06c50c000408008db05fcdc801a01e4100018080028100d00080f008001c110b0a084488b9110003e080033503d424813e0800151016b98801609c74400063c15600036021c9c0050,
  0x8078fb000528803e34d954004e08003df007fd0800a080392f0029f4804e10362000600816c4f000f608030467640002a080031d03ec1c8096080002508001b123754143780f33f0035a0801d211ac214803008006790028d480028a5bd8001e0800ce5778724809007cfcc004e0803e0900164080243eb858003c044c8000700800b470bf9a080260802fa5001ea4807202c7d0001eb83144002420869400160802d610279c080300e32e0004a13b524011801d43c0060087c04300002480660800e7100e01080781537e000180804fbb0008d08014080220f02e138800642c50c004e080b0bf000260800c08002d7015a18802a06d474001e022ca8008acb9e54011214cdc000d808002331790d0837a08004cd0044d483900840b7700012480425eef88002a08008590045c48064080396b00ae24802c08001150290b4800a1544d0008a35d1a40006,
  0xc4991b00000480468a15f002a009459001d40ed9780098668c18002416765000226ed06c00901184f400200808ac70002e480040800059027edc800e0b9fa800067ab1b401680801ecb0015ec813cc519e40032cc8cb00030149d1000043fb5c8015e02e424004208002e30662f8802a087794002208003ad03ff90801a0eac7c00f408010e700bb8c818609986430000188006080008908000c7274c8d0026082fdcb000250800408008db59eff8802402a420005606929c0394579b1c00140bcfd4004e05a8d800363c3f44002e080060d1a2b00802c52fc18002e03decc000c2db96400500803761000c94805208001d300c810815e080b53f00046c805270a31001280800359027c40800c0803d21000868807e080059f00377c80be080004705df90800e0800869031144800c09bedc00240809409000e248046,
  0x81eb39000d9c80480800445005674800443de44006e6fadf8002a080006d059ca4805e08002bd00f73880800800e716b6b18801c080049d7553a080208af46000480809bb7006ad080102c0970005a08011c3359634803009a73400d20800f4d0015d8805a08031a901ceb480a217a840002c080bd9b000148807e5d212c005a0814c590001b8814e09f930300000c84e813b5b400900800be101edf4800608001e738f860804e24ca4c000a020af0000c080793f0002588026026314003c54583400280800a8101d27480ec080051bacb4fc80043eab1c00064d62980030080c2e3007248809c01c440002c08008270030688034073b00001e0803095001614801e3effe80030080259f0252a8807e0989d2b00000c815e185b10004609a5d4b00000c812e05d7780022c619ec001408003b3359194804e07f2800010080947b001260800c0813b6d000bb880b6,
  0x80021d1c94a0805c080883d000a58807e182edc0012c523480046080d0c001a080017502f128803a623a24017c0bf96ef0000048016080135d14c1908036080089b005d6c80b608013070bff1880129a5ae4000a5af8a0000603b8a40032028ab0007208005bfcc88f48006080294700178081bc40994800640800eb1497c4081080800305137a308122080337f001abc8288d7ba2c00e40801993224884800c091157b00001480367c2d300004081ca7d000858800608041f300cf8480188628fc00660800b99062e808030536b2000360805347016fd4806c2e30ec002c0239b400d6bd18d8009c81a0e000b05215c0000c068408001c080042d130dd0811094e6d0002808001df449e8080120802f83057d1480080650ec020e08019ab000db0845e080741b00316c80480283dc00a0080036d0121a48006089c2f300007880260807d7700032c8018,
  0x806ffd00122083000804625004820807e4a821c0058087ffa900017480601c5d74001a393d400096080100f050d44802e4503a800020804dc900ecb4801008009f72ac50480200801e4d000ab4806c07efbc000a08076b5008568803c029070000c08006230ff348802c1d8900001cc77a78006c4e48f00044080ca37004a9880060c7e19900000480600a317400940a0982b00000c802a080040f171ba0802cbe2638001008a408002a081a43d0001ec8012080246b004dd0802a080704f0059ac80240801813029b148042080332f03a710803c082573f000738800676abec001808466c008c114a9c009a5c2b90031840e660003c08003df0093a8824c06bb5000020360ec00b2098d24d00001880d4a990c0005208125db0005c48014084e097000034801015a5e400ae08ae217000018800202eea400ae085820d000128800417ea100078,
  0x80016708f13c801a0801f9d03ff28800451f1b000560340f4006407e9fc0054080455300399c8018081a47f0000fc805a08000a306e130803208027950bb3e480840826605000634802e0821f7100007880140801bbf031a608004080474b000e5880302deef8001e08031f7000d74801e069e40009c08487cf0002288054079ce0003008005110124808120080016fda34c0801e08002930432fc8084081e0790000b4803e69298000280a629000780800679003b40813e18bfdc03de080094f007a5881b250d93400a8082044d000d4c803c3800440024080122300c5a4802e08001b1124ab88018021c18007a0800883003f5c8022064890001a0800757013dbc800c04f564007608000e302b818805008031ed021b38803a0800f5b07ccec80ea0800f6703a590801a08dcaa100003480460809c010083108018281940002608001b108001c90782e500040800fa3234dec809012efac002c08208d90000a4844a,
  0x80abd30023c480383f71a4005a0814ee500109080580cf9c001140800449a475e88698a8cf9800ca0802479029a0c800608000831702c8802005dba8000c08045000060800e7100431c803c061cc400e80801f490054cc80261ab3f000040810d63004a5880080800d8700b21880600807f310009588100080006102eb78806c080045529e9e0801408654710001e8801004a2f8001a43e6c4001808243b30001848040080267b00375c801a516dc00016246f6c002a041040002436ef88008c038c60001608000b301a8ec801e43636804c405b63003a208201a90015a4803a080921500661880060801bef00bcc4808022b9dc00165bff80000602943c002002da1c00349565bc00260800935011c8080160800053c49b3c80183ca7040050080048b00694c800c05f6540018956d74006c08828490000a48024080028305dac48028,
  0xf9c28002403ade00072080191502b51c809c6fda9c003a08006b908008e900255100560b84737000004858008005d1004f1481e208001752911a0802e0800abd01bbac800e08006a33b1a88802208000e3014454808c0828a570009ac801008000df04bdec80b410338c0062591d40001c08004ebd10cb8806e0380540070570aa40060081832500114c804a088f48001eb0f2e400241f5e74000c0800905001c8480220800581007ba8804e08005f3008cf4807403a9ac00360800277095ac8821449fb0005f408036e900442880020803059007544801e0847111000118804680ae1c00120cd78800020810c19001ff480465dd428014c0813c5d000100800c0800709007f88800ac5a89400248ed2bc00140800e1d00a5dc80308bddbc007c084217f000444801a0c4588001608054b30007bc803e176050002a080abf1007b8c801e080098903f46080124dea840034,
  0x800a1f005bf880a2080048b03bfc4805408003f1d05324800685f4d00030cf3b7000720202d40014080075717c14c81fe12ee780012080e29d0001f48046080413b002238801e08000b50227f4805a03a9f800081754d8000a091df400920803e0f000d608012080e4c7001e3480104033d400240813927003dbc805408009a340c9d48038080e9b90001b4809a6f81d8008404b00000bc080ad5d003698806a0803feb000d14807208175a30001508038081721b0000e080d2080087104d834810c01f74c0354083a8eb00005481ee08019cf002660824608007d3040844802805175c0012193c20003e0814dcd00049c8058021414002a0ec9a0002c080de83000fe8803c080ec5d000110807c644d1800962d690c00140800ab5038d2c80100209dc002408003fb349af480120804ac5006e88800c12b6a000360800065a9b7d480320365f00094acc2a80020,
  0x8006f1006108805c080074b2579e080060800d0103f6d4807008005950998f4801409e76400a00800c8900a2e4803c080a1e3001464805c0800b150043b48118080025708735480920f153800246b9200000608045e300c65c80d0080098f0017648006114198000815c21802380805fcf005e3880620cb21bf000004803c14712400280800c250a64c480425ad6f800180e88a8008c080139320ee1084c608012973da25c80900800dff0036cc801a4ba370003c034558001e080bf7100a7bc801c081cb190001ec8042134460001e6d01c400241a6724002610000650598f08054033d58004c0806fbb0027f080c808593d7000080806008000a3246dc0809c01d67800900805e7302a5388252091bbc000c080333500c314803408006231fa4848024039f9c003686e0b003e6080146b22cacc826a0803e2900b3f080163f81e4001208083ff008220801e08393350000cc801e,
  0x800c9d03555c801208000bf03a48880a4080018509e6808030080130d02e9a0815c080080f0057b8803c08016390f5390801608048f700efc4800e080016100fa18803a0848b7d0002f4802a08001391df8e0803605c1b4009c0837b070000fc80fe0805cf90020c080160802e1907f314802008008c3127acc803c082faa900007480dc080127d0119dc8156087e371000108851c0804c7f003240801208014a1010a04801209c2cb9000018805c048bc001a202877c002cb145c4003c19232c00167ae98000686adb10000c08d23490000288036d66d3c006008004bd0173a4805a0791f8000c0801bc50090e08078080008b099010800a08037610052a4800c0235bc001808001c10dd37c804a0800e1d01c240801e28075c004608015052fa228804408e1ed700005080165fc304012026990400ae08010c928468883240800acf007c2083385e7d50000a041a6c003208007d349fa38801c1cf5c000b4,
  0x801f0d011ed480021d804800789da72800100802c87010f6880fc0800edb002ac0805c117898008808002810a0de8800c08029870c32a08014080540d0005a8802e03ae0c0068087a69900005c8024170ce400c407a694005a258a680132080195b00b25c802a1f0170006e08ff2c0012aefa100058080251300a0e0809c081354d0014b880681519e8001e080013719646c8016080073700555080a401b8380162d1841401da080025f0800607008e71012c0800083437758826e0802ac500108c801408607b5000164801c62de4c001e31446000fc08011c500e77880140801127001a80808208024df003d5c803008057af00687c80060aa4f001a6080684500094c80840800f67008c74803084b6ec000c0c940c001c27f5c400080800d2b0015d4801808084050140cc805208018550009788006080553d0013ec803208002dd1211c8819c031080032602d8bc0124,
  0x98d14100000c8008080683900026c802208045c70003d8801e0801bd100159c8006044520001e080051b0048e480980a301c006a08069890189608002080208900b50480581421f400060833b4500036080240808eb100afc8800c08003290e37c080f60800f3100aa7c80860387c802800800925541d8880661ff5fc00300801a2300132c800202f2a800120205fc010057a17c0344b09a04009408099cd00dd1c81e001ff8c009c24303c00200289c400040493d400240808333000a8c8018084881b0000548074080ae61000424801808005cf0aa15c809c053d2c000a798b2800140800049080010f714801001808006bb031930800a081702d0002c4804a1f3418008808017c90113e8814a3273cc015803e834002a159280001272a96c00b47f3ed400420800779070a90806a14cae4016a08073ab008bb8840808983b100005880100849de70003488066,
  0x8035c30124a8805e4aac9c00240801ad705c4548032c547c0001e134c3c00586e4fe4025e080215900088882d6080067f1e4ac4800c0806ffd003bf4802a080003d080004f07c5010074080085fa424c8800a0810da5000a8c80500a19185000014801601e4f80042d5ef3400780802a5501f1f480240461c4001a080002b09b398805a060dc4000cbb873400fc0502dc001808165bf0000f4804208199130001d0805a0801fbb003874809c08077b300f9ec81b618ffc8004c0801d63001020800ea7a85c00be6d90f8000e08018a7000e6c86840ed04400120822147000100804c0800f250b3c88803c080006b08000e30412b100080800223019360800a08011ab0067748024080160901d3c4802ca0befc002802bcd4001a18d76800e2816c0c0006267e88003c024ea00020080d4890002608088034950001e08096fb00ec64802407f194008608028d900ad808022,
  0x2a570000208051f7001d7480461293000054083a69f000408801254d9440026080006d080050304deb900641000025080003b8246a10084080276b000d68802a02700c001229dc60001e0e961c003208007270071008016c4e984004489f75c00300802b4f02a8b4800c08005c93deb0c81364ea8d8007a0800ef900683c803002fd5c00ca0829d0700018080060801b8300936c804e024ee8002408018710b39d081f20808b13000594801e1531b0017a08015f7106b84843808002570a08fc80140800a13013e5c80a03d728c002604e3f8004c0200400014083b9150000888064080aec5001c508008d5e54000240801c330024f88010080a2b30006a8802c08000430800359050c01002208107d1004ee480260226f00022a2771c0012085071f000048803850753800882807b8000605aec4003e152b00001c1997b800020847105000194802a080042d17cab08024,
  0x80008b08e80080a409ed57700000880580804f7501cc3880bc4019b004a808007e115ec40802612271c000a091e60003c029ce8000e0801087004b74802e08000d3024810803e080276d00089c800c0801e17199034800a0fbcb8006208008ef1e809c80062cacc800160800dc70477848054080012508001b10100ed0026b94ab8002a0481c4001c0910bc006c080032b0ff5dc80ae06f82800ae080110b075e94805c1547bc026a219ef0002e25692c002401d31c003c080038b9f8f94801e0740b8006808038210007288040036f180006080133700107480061c5750000e08005b301e2cc801219a930001208010f3005384801c159d44005a086d60003c0800d013e6628804a081e559000874804e080098f2a294883243a9bd001b608027af0035ec80640801343001ecc80240d833c00500800515035b3c801608004250116e8803c08031a90057308030,
  0x408010000c0340d800185a074800100724680060082d94d0003488018081a7370001c8800e03179c003c11f63c006409ec5e300000c805608146c5000890803a6fe934010e08030290013808020080010f01a5c0800a08172b7001884803808004a900f5b48016080175d0158d0805008002390e70708060050c50005a0810e4d00172c800a9d35d800500800a7500230880a007cbd8004a25aeb400be0406f80002378e0c0198041d1c019c373974000e51edb000f610909c026a0f8ad002684e86a000180ef13000a808079ff011760800808071cb00455080400807ebb0047108044083d33f0003e8807c0800b3f003870801e08068b1000264801a0806c31001ea0803a1c1514002c108fbc00b208001df25e9f0802a02022c00267b47b000a8080618700a940808821fbd00042a7277c00de1bed300378,
  0x801bd9002e5c800e11394800e20617dc00680805a1700076480ae1111e800ac080038b01a6a0802c069bd8056a08034c90097ac822e08064a3001df88010080657101e6d8800e080076d00a9648064080007f025ee480243b3fc400848f68bc00020666400094080055d848b688054080f2db000150801808034e1023040800e0a11f4001e0827851000338806408002870085e0805a0800c77047724803004419c001408008a502f6fc803a048630009858c640000c09d9929000008801208005990521fc8018a4b52c0018081857b0001fc808e0800a49007968800c038190002a1cb7d4003c0806629015864805621743800520442bc00964149a8000c030ff000240554880078084cd8003c228c6000c8041e10008215b9f40104080170900184c81e408000e506414c8522083032f000288805c428600000aaf10f4003e,
  0x8012b308444c800a127158001e080540d0007ec8056080064700e540801e080102b02239c805ea2b8f8002422ad0000180801e49153d50801808169490001208150080004f06a80082000c1c0001a2b3a4ec000602cfd0002608063e9004154800a996bd00020062330002e01ca34002ab7f12000080801d3f00df70801808000b52b7060804608009355a606c80300819a3b0001ec800808036af066b5c8004188cf4000e592600004207d36c00b45e64d4018a0800f07045900817605ac1401420803d7300369082105a0570013e0800db71d35bc81b00800cc70672cc813e080011b080075500d0990018080195b00472880120481440002083f8dd000040804e57f64400160804165001458800608001eb11513480080bc9fc0048080582b00053c804e069b30000408026d50fa278809e080032924dcf4800c0801d39004f6480a85f47cc001208002c506ba20802e,
  0x6836e8003e0ecfbc010e121af0017e0800209695904824201f870000a0800d2b002e8c803c05b71c003c080037300e30480140800f4f00352c803a089fd0004a026ccc005e03cd80007e080281f002754800e439e08002a18ec14012c0801faf009ca48168080109d06546480f0db2dc4013e0e4a10002808008270c69c0802a024d7400d25f8368003204de04028e081dcb90006c88054080036d04106080461c422c00720800e090050d080500802c41018af0801008006a38b8f90800675ff3c00300ed63c004808001012cdd5c803c08133cd000144827032e0a4016e202d4001705f1160001008023d5027fc080180801f39005790803c08001c94371a8809818fed80018349df8000a0800b5701502480320808ddf003bc0801e18ba44003c137a44007208054550046e8830033a1a801a831da18000e,
  0xee57800146412d00040080c8cf000150800c0bc4a8000808078950092a8801819635800120800af1002bfc800c0801bf701daac803a0800cf1003c788008080011bd164e8808e055f8c006608035a100c570800808000e5539620800c0c81c800241b5b40008201c9d4009c085c74001a0801391002d50801c080033776f608817c0329e00070080011b1c3a4081e86ced1001aa0813a690005a4850808058ab0035648032253d1800c0080a9fd000178804608008830105fc800e52d80000340800a8100e3588012098a85b00000c800608019a303e6b880143788c00042081f2dd00008c803c283ffc000c41cf140012081937b000d48800a080123700c77480720870a0b000030801a08010730614a48058080d08100455480a218085800aa0806341000d3480180800fa7002564822e080163305d62880880800611436e188024080080f0210f0801208141110001bc801e0800a93009e1080e4,
  0x80abfd008b38806e0806a7b0162ec8012080085f047e588072080193300dbd48058a05b7c002c08094b50060c4801c01cf44001e08002e7080060d004cc9002602f954004e0808af50004a0802208494690002c480064b7a100018080052f007f2080021baa5c004608002dd037dd0801a0e9cb400220a1418006e0805689000304807208007cd3a1b18857008032f901623880a20962d402107feeb4003a0605a0003601c86c001a19cc00007e0c710a9000004804c084dd1d00003c800c08005e724ba54800c08084f100135c802c0800f430024d4800a028e9000240800db700da5880144c6ba0006a080029583d63c805a14fe38006604b2ac000c0801ba718075c80440801337002bb480488c6c9c008802e20c002002d3f4010649c08007b039d6200186060c9c002003f70c0018191f4400725f6e400016125acc001e,
  0x19dbb8000a01b69c002a08010f10389708018080018d08003fd0388e1000c0be848003c100001f08000a70a8571003608003c7041e14801e8d95b8000e06217c01da08023030dd3a880e265c694001e081ba4b000108802408032f307fe30802c1f92c800520800869bbd514801484308c00160800251b433c08020086ed2b00008080300ddd2000580803275011a30801e080391d0012fc8008979f940034180f2401580803c4300465485c808df6c0056080da5d00131081380824ead0001608052c70ecc00300800fd301b45c80380800ed1001f84802a0802f8300ec6880281bcb28002a0800a3d0260c4805a08006d903b340805c08773a10000688024067fc0008231bc6c000c0b4f0c00740802a2500121c803408008ad01395c80020800b9300e030804267fe5c002e08073030005d08036b976b40692123d6000160c032400921e2b1001d807c920003c,
  0x8f1b1300004880020da0bc002e0813a8003208001cf12f05c801204148000460819b400782796fc008c03381400d2764398001e022f1c00400ab0d8900000c8014148c24003087f8fc00160803e4102f1d88030080022d024f18805a08000c108000df057bad0018080615b00ebbc80a80804e17003f6c801a081ca530007f083180ce36002ce0805b79022c148138080c6b300407480080800a31c223048018107bfc00160800751006048808a18c594002608006d900d048801e08004cd019654800436780c00420362400012026d6c0018080013d0540548048317154004408074b9002194802a264b800150080214f02c060803c08001f703aef88040080082701ae98800621da7c00180eaabc013a149f08059a08098f900068c80523542a00008021d10001c08063170045d8803610709400268206a0004e188c9c0066,
  0x13d1a80072080354102109c80200995bc012001fccc00069b681802140803899070440804e0863f350000248036080298001e041004004801f85400180803c97008d0c8002afcaa8003004b7e8000c022c400004a71348003c08008a592424080320730c4002408005cb00b8c4801608075770009488026067ad40036080159b006dd0811408006859c9b188048080028117508881fc08000a308000c103a201014008000d302f08080d6030834005a922fe0009e57ee2400304e50d4012a08dcf0018c0800c95001c3880c23e8894008e08002954b18d8811008021dd06d6b8800a0800199080070900b40d0048080062b0045cc8018055164001830df7400380800ae50e47248024080018d0164bc80300800ad9003814801e026b00004606c4740074080089fbb246c83ba263ed804060a0a41500000c805c08044830023bc804c15eab4002a,
  0x3d0c6c009c03502400b408023c500dcc4800a01a0e8000608010c106cc3c8002080060704bc88801c379380002008b78ff000040809608003cb0342dc82bc0801ebb0019ec82302c0b24022808000bf012f04805e08001eb009f90805018adb0000608005fb63882480061cbc68000408000ad080015b03d4710006085654b00003c805a888510005a0801fd309269480481477a4001408002dd080038f00a1b5000c0803ba70022f480b207e0d80012080215b02c2a48008081047b0033348024042244009a043d5800d408017630066d0818a08000e508001330296ad01400808ce9001da4800608001f308003f10318d1005214907c002a0629e800f006d2d8001a082a8c001c088def900002485180804409000dcc80be08002b30fe7608056080025901a63c801e09e53db00000880341e4650000e08002c50570ac804c03690c00440802c59001094803608092c500044880522be3fc00264a84380010,
  0x8010f1239b5c8038036a1c0034082f2210003fc805c05e154005a08000c1013c5880d0087797b000078800c0800bdd00402080020584ec00780801525230a5c802204db3800320922899000034806658df68000cbbaf200006113314002a08004a31ec800802aca066400240b1b6c00661a6be800303ceb8800dc0dc08000f20a4a7400160811b81002d9081c8080044f192060800e09767c0084080179b000a9480361698d0002e0e19fc003c2089bc004a14433800d20800139242c7481c64ab96800e40800283005cd0823a12a05c0030071d9c003e06fc20003415a75800446c7370002808015910023a0803e08000b5026ca4803c04fb2c00c00841605000074812a01b22800ba080ce4d003d7480d4080021d006a7c80722d03f8001008017092a7a8880500801b65008cc880ca0813db300123c8164,
  0x36f6c001a0806fe300e590800408018d1021828806c033090002001cbd00034080bdef00094882a2076f1c011a068dd0000a0801feb00873c8012080035b01d3e8801e09384a500000c800c080096b00fb0480660763c8003801fd48005a0800e3b00230c8016080028d0800481014d490018080010148f2e88012080189d00d92c80420800e9502a150800c0800d2d0281b8800e0804adb022684802e080125f0049208008139b50002213c8fc001211e608003008002f50800359007ed9002c08034d30306d08052283284005a0800511026d488006086a83b00003c80b60800083408e60809408007f7008a488048080285d001a88804e080001f0ee674811c085aa2100018481900760bc00300388bc004801d7b4000e080391d0003f880c40800119080040701b96100541eb808000e15e9e4008a083387b0003e880a20800c7700130c805a029b7000e808012b900228081f208030010038ac81b60802d9d039990802a,
  0x8001c1042f6c81d6137b28003a0edd8c0002025f40000a08016f71432a48008530a3400540800283041374800a080010d106fe080a40a943800b808001332f18e880200800fef01bc088126080b9830049dc81741b36f4000a35cbe0009802bbd0005a080034712abd48058080e92d0001a4801e126ab0005408020ed05cf888024080074f037320801229493c00507cf88c028e06ff80031e1e5e4c001608002f90c68e8807e08006f1002ba4803608008510097b0800c0801d7d01b9d880301d104800441bd910006c0802c17011ca8800a088d1e500002480140802011000c8c818c080033702df74805e0c7db8001e08b98c0042080121f000c48800e08031c7034b448016080a0b70030c0803008399dd00006080b601b9040162080878f010370823a2acc8c001c0abdd4001e836268002a05ee6c002408ebcdb00003c800808049ab01dbac807c,
  0xcd16000180807d3900ff10802801bd20002c080010105d1e880420801e1704ac9c8034064bcc002604fff000ac08000ef081fd88032080049305cddc81620803daf00049080a608001cf01278c8284084162300040480cc7c657c0072092a80002a523ffc00780beae2100000481b608002b301a4b0802e08028d90012b480360827265000c18800c05d09000180807f5b0006c0800e080389900dc6c82d6080033501ead8800a04c4f4001842a1640056080899b000a18802a08005a70f79f48046042b5800020810079000214801208003718f200080480a67b000dc0800b2903de1880320b3a3400649cc18c001a081209500041881420861f9f00021c812608017e90028f88344080007f01db00807c082714900019880320800da309306480940800fd900af2c808a080121d111d68800c080062f0274508008080005303ebc0803c0801c45007b9880640802da9003c008018357210006e080154302fd1c8148,
  0x36a0bc017c08005ab34726480be0830b8f000408802a0814c5f0000b4802c080033d0dcc0c804608001e71563c0801e1e4f8c00440800a3d13264c801cc04e3c00a8080715d00024c802a080006b3dfc208018238e90001208c2c75000054802606a400006c0c03e8002403082000960f258400b229ac300030185d30001e0c97d4002a0801f99004c2080a804209002a008002cf036e1081d44deba800180842b810001c8800e080223902d9ac80640377f4002c080ace1003b0c8012080025704b0c8802a083765b000044804801abb4004e34bb68003008001f30d892880720eaee400f45fecbc027608001a3026a00804ab829f4003c48ccbc004808002d704fc3c80240a76d4001c5e9b8400069bb2180008080038f0066c8809405c3a0002a08013930383f48008a74784005a08003f5981728802a88dfa4002a,
  0x80020b00b45c802808040b702537480200803f370060dc803a1aeea8007a08073c100644c800608fab2b000028804e080189d0216148004080091d07c1048366080024b012978813408afc270000a0800a0803f0b02556c801808002a1005664807e08008e129bda0802c0801d9913bb988004031980003e0800139080023306cb75001296a760000a0a496400240800b6f0082bc80920816aff001360803a47b14c001e18d9b0007205532c00024f6388006a080015b010cd4806608004437b1908804e08000710dd8ec806c080092f81264c82b4080352d00959c803c08002ab00f6048004080279500255c80260ab880001e08001b705312c8048080bbdb003814802e2294580018080098500c348813238e4c404280801ebb0a9f6c81500800d8503604c800a0801c13001a40808008004d57e6340805e08045af011acc803813bf44001ec89de8006402a75000206ddad0006c02be28000c08002090800515009921003a,
  0x8000df08002b301368500102b5114005c01c91c00540f3fa4007e0801231010a18804e1e3adc007c052eb4002408001eb02478c80e00c64ac04a20cf678002408002235278e0804408535d30000f880120800b47007bac8016d8ce28002008000f1010808802e150b940008223aa4000408072a30024fc80de08001a301ff3883da31bc94002208603cb00012080384f5650002801ad600018080079d00fcf0800e080013700efb48070081bd7b000294800e6519580006db4fac002a080015101b3e8800c081c1db0012e08024029c9800160cd404008a0801655254ce8806808001a508001c907df69019608004c1004b3c81ce0805b0100f240819280d894006e9a96c0003a19b30c0024cd4d2400328be32000520800a5707be94844c08006d9228bd480120b32c000040800d0f626238801a158e24005a08008dd0024d08070104cd0007a,
  0x926a0800363db94c00e2081064300502880c80800bf50041c88040080871d0043988026080be8d0001fc804e0803ebf0070d0805e01a994003c59afcc005a0800281015fa8822a9fe86400c00326a4001803043c000a080055147f67080d208246a7000084813a01b2780160143688000e03545c001c08009850af284800204e0e0009a02bd6400022a942800780805f570025a8814a080244d007e048054043a8c00040800c6137a1248018083f0b900045c80428e344000a2081b81100012c80ea6e812800cc040b90000e075f7c0006041df800c4080016701c9e0829a0800949dbcfcc8180562d340212dc20e8001c100003d7d553080560806dc1000a248028080111501cd948086080139f002638800c37bd70004003531000483532200068080230b005c90801e6c403c001c080078d2672c480200217fc006c,
  0x800061080007107cbe540560baae8015c0800cfb01934082580804a5d00c7f0803a57a314005c20ca8c000a3b1b70005c080366103e85880040217b0002417d94800121103ac00980803c97003a4c803a022f8000d21167fc031401d6b400582042dc00140808441000934802a229c2800b20804f7b01f04480a208078350005a080f808026ef015e30806608003372f3dd4801209af00002e0e334c004a0968b00046028cec00d402cd1c007c019cec003008021c700b6dc8012097c20000e0800e713c089c80649fb34c001a08011690161488054080042d0093e0804c080027708002dd00afc900265c4a9402ca08005030087f8808257e81404c2038d600014296968002a08047c3000f4c802808013c3019284806c083fcb5000474802009a69c006a080220900094880020e85940082349c20000e918af40006,
  0x801a17000d74805a08000c708e6088176080a87d001264803a080064d01b0a880301dc328005c0630b003ba0ac7fc002408276c003c08ce9c0070080230b0016ec802a08106d90001c88008336d580010080051701963880060800eb1009ad4802408092d70004ec80c00800ae769cc0c804e0803b9b000f78805c7a8f10004e6f2e6c00460800a210048a8800c08072170009908024080509300cd08802c0441d0001008001f37f2db0804a08009710192f48096111530038e40a094007a0800b9b939d0080400850e690001808066080065500a44c827e058fa802c81faa18007a02bfb400643515f4006015c324000e09dbb85000010800c280c48003c080135d000e00801c03142800480d5828001a0800101080025f00dc6500220801a51004bc080080803fcd003a30804601d19c0026080079f00de5880302774f8001e23d4b4019608003cb0077d08036,
  0x72b00005e08017ff11883c805408000e922977c8066080015d02c1f0801208013af024bac80180807fed00036c807424085c0046080010f080043f02e399001a0802395009af48022080017f080042502f251002a080ddcf002364806e08000df08005ad021021000c041db800820800265019c5c8044081be8f00033480120b88280036cafa140016080496d0003008036080023901e684806608000b52c1ac8806e0801b8303f3a480b80801e4f120324812608024b501809083d42e1108008e085353f00021c810e4ece1001340297f8007c37d0100168219f60005a0800b9b008d0c8008081fe85000c94806c047f44004202360000242c9bd8003a1afa24005008008150041d4809a08000ad0181b0803e08099d7000a4c808a01b16000100e8ec00104080061f508b68814a080028307c3dc823e080029306b62880440801a230042e0801608026830064d4802450412c00363d6d4000020862e6100002c8040,
  0x366980006080160900f80c80340757d400740806b3900034c80b4080125f09445c80542359b400160800c7307a3d0800ed21024004c0809f05000a44803608001a325aaf080aa0cebc400824221180140083f7430000f88022080364f00147c805a0801633005d00804205289c021c1c2d14033887e41c00fa0802e01022320811408030950024d8802a1ee5ec002c08005e7020a7c80580a5774001e118ce0006e08003ad01a6548046720918002a080035500e97c806022b564000e0812671001b688024080e383004c40801e088c99f0000648052080013708001f301596100140f1778001c0ff00001f4080c83f004768808a09405400540801039010ec48016a36e30005680c03c00220802f0901aac0800608002590f65048018080285d0405fc80a40808143000cac80181ba8f40016020fa0002c19b958032e080150b01c6d484768917400060,
  0x8718c10000f0804e088ac2f0000fc800e034e58006c08000ad0a00008012080e33b0046fc806008077b90001fc80ee460d40001a080b3f900313c825008019a900747c802c18d40c006a0801bd70378c0802601d6fc000a0802363000f60800e0817533001664800a080881b000ab0802a1af46c003c0800a63841d64801a081ddd10002308054381fb8008808022a3001c98813808038c501201882180262a8025c080095507dee0816a0805f090006c4804243e0680036082922b0003748006080023b07ed10803a24f114000e08038ff004ac080ac0800f5b00481881fa623d4c001c0a21dd300000c800e08131b3000920807608321b50007448044080df3300208c80040801e7102f57480060a8588001e08000ad022adc803628dc100030085c58d0000f08014082feb7000938804608006793c76d4805008000950634fc854497d784000e46dba8000603683c000402a09c001201de20002c,
  0x1dbf40082080eadf0006f0802408000530800083034219001e08005ad04b5ac8054c54e1c00a8080110b0029f4802c080103f002e84800a08001fd00d3f8801808002bd0107b880500b814800780800ef90e130880842748e000180801c13000f708120080188f0017b0801005dbd00072ca65e4006c0801e250035ac84383992ac025818603c00200801ca50552ec807e0872c8005a6f75f400360800dd305ae18802a3384a4004c08007d303b3948008080026501c2a4800caea204001c5783f400cca37214007408007c35c8a84804c0804ab10011dc80e008059210017448004080016109a5fc802608005f30f1ea080280800c6d14c670804e24270c009c0802af10012b4800e76fd60000c08006fb0340a8803c080076100edd0803c5f282800040bf7900008025b800016792114004a080015b00a7c080489ff97004b4081bbef0009488092445354000a,
  0x9b460005c08035e706a8c8800c081bc610002908064d37718001e0800e2700101480680803161000cd4802a080275f02064880940818f9d0024c0801e932fdc0002074180005a43b14c00580800427003d5c834a0800a6f118ac883dc0d27b000560634cc0058944784002428efb4000603d1a000080800fa11785b0802e215784002a080249b0619e08002c3e104001cd94e8c002005942c006a0625b0001a08001e7080043f010685001018036c026a250848004251c5dc001a080010708001510803910012080215f0b330c8006d32800001208069a3000fd48012080d9330007a88058108558001a0806539013f3c80ea0800083080025717bd01056e076cbc024e080f9110004a88018080083f184d78802808003f1010cf880080f61a800120800971001aec8016285d980050081019f0019288004080353b002400809c1da3a800360854c1f0000e48044,
  0x80009d03c67c80820f2508009802373801d4020da0040608000590491c48036357d68005a089d8400140810817002174803c694ce4003608050e30062d880280807655000fd880240246f0005008000e3080027701f5d1406c0806241000b78801619a5a4006c02cd9c0014086b0fb00004c800a7b3cd8001e08000a7080011520be550222366a68005a0a7de8f00000c814a0800f0b0142508014080020902cca8801e08098b10004ac8006081a4790003a0805a10072c00100800b471222bc800808075e500022480460801795000c90803808ba93100008080240804f801da0dbb5c049c0800be900674480240f864c001405a424001258979800c408002f9007a70802608010c906385c810c475af400a4483b0c00222e134000500199a000640c2958000208022bd01a3ec80280805c0500ed6c8008051854004608096a90005588038080024b7350e8804c,
  0x6785b8000802295800ba0823a2b000724800602b408004832e7c8001e173114001608205b5000e70801e19476c000e08001390e348880f60b925a30000048006080dfa3000140801e1e0b5400340804a45000444801a080232f0059c8801606b454000e08027190c3560803c080d8fb0001a8813c02d0f0042e0800be11310148136080004f030228804e2282f400424f975800240af500001408024b50202888054080b93b001250805e07598402e4045914005402b07c00a828a88400040800c6d0036cc803608000534083c080320801cb500443c81240800469924f3c802607ade8005e0803dcf0005348014080ab73000934800c05e694005e08003fda870b080560c7f14300000480c6056b88003c09fe60003408000530a111880260c8311b000004806c080a5c005802043c005c07489c004008170bd000aa4801e5a5250001a,
  0x8007cf4ec098805e0950b6500000c803c01fdf400240f5e5c000208000ad08002a103a0e9000a080050b002cc4803608022bd009648800608004634bffb4809e08007d3001e808070080177703d0e0801218b73c001808004bd005904801408c4bf100002c801c0802d49002d3c804a0800eed00b138802e087f36700012c808608008690a5b308240080011b03e170813e01a3bc007e088738009403c9900030088d10004e01dba402ae03371800a80800eb7020e288058080008308000a71c7e390054038af0001e080003d08b3748024040c2c000808045e30103dc807c57be5c00f6080446f0011e88174080422300de30803e1c904c0046093afe100001880145984c0002a080074b00cd548058030fcc00060801517005970800601d904002608030e50025d8800c08138010002c0801c08d16dd000018800804ba2800dc08000f19d0bc0828227552c020414d8ac014a6b48a00084,
  0x8000a76651c0801435ff98001680a30c006005307c03383af5a404a8080016100edcc80087875ec00121fb4b80004cd0e90001e0803f7d00c204804208006cd037b9080de0801db3034af48048d9cc14006e080008b527fa880183e16e8002a08000c55b05f480540800b2900554c806a08014450018d88032082174500017c80640249b4000e036080001c0800ceb00184880144342600058080118117ecb0805c022c58000c234b20001e081077d00082c809408001f3007d9480065425b0003208005cb02497480360d00a0004802041000fa088d640050080023b016384804c08005571546a4800e02eaa800ba29be2c078008007273ad824805a0470e0004e01e04c00340bb224000c08001912bd03480300276b4002a08d9757000030800c0f7e7800600800c733b0cb8809e64e49c00520801df9001e788008,
  0x609b4002a0800f5b0145b080380804b49012500815002cd200042100003d1899448046080160f05d1b0800c0561d80006088577b0000cc800c08003b90b6274801e080ae8b000528806c08036d1002a0080020801ebb0009748078080763300adfc810e0800a390050f0812a08041f901068c801a080332f0006f88118080fb93000c18800e082996f00018480040801b55002ff480141b381400102f762400180801a2101590c800615471000f6080059f01308c8018080028d00f45c8020081d2c1001234862408009d99d72c480101f790400420801115004368801e77ebb40018080273700aefc8038054ddc002e7c5ab0003608000e900f87c80300824655000114807e080060d017ce880920800407080065b0053b5016eb76808004808007730901d88030027a880040080684b004f68803608049730003e4802c08010a300c6bc8064080008327b8a4804428814c001c4a5b840014080207700236c8022080f7bb005a608030,
  0x802519047c0c807620f898003c080016100bdc080320804bad00d58c809a02fda800300803d3300c5588012080b4dd006c5480ec1620d4003a080031d038ad8805c08004a900f7a0811e0800ec30014dc83cc8996dc0102080654b0190c8816864660800d20806409001f2c80200801a2d00518c805a0a62a0004608006a1002e1480240800bcf302e4480182b635c00f203bb580088080002908005990bdb2900020cde1400120229c0003c080016708002f901cd19002a080035fbe3834800681c148008208011a50347f4805c0ef16400960800f0b0d6d80819e08004490127e4801c098be7500002480260800115047a4080649536e8000c080d1e30002a08030080009d03c7808066083eb1f00062481100827e590002cc808a0801fe106548082b808632a10000b081c60804483034584800c08015430080f48018088b919000114803c0803e8700039c802c08405a700034482b808003e5007d5c81561788b0000a08090850001a4803c,
  0x1c598c027a0386a001700800a3d890f80805408004cf025b8880dc143a6000a40824c79000248801820cab8001c035f70000e0e28d400580477e40030080010f08c85c80665e0758022e3f4fbc002c0816949000ff4802408e620f000014807608002ab01ee70801a06a1d400048c4da400140c31fc00240814a0100023c800a080008b168db08014080413500297880940801e3d004980808c0852d8300003880ac080141b02487080800802d1f0a0bb080e8080006b08007ed02e441019408023350241d883186721b8017e07737c004283020800420822a8900006c802c080046901409c8022080a291001e48803008059f300d9f8801e08033410006cc802608116ad0000e0809c04f1f801980c82e8004e08002b3088c848054080362303d67c807c09423390000248020aa0884001845d00400580801271001a94804802715c0032083052100074880220800bdd00822c8020,
  0x732de0000208001370f7f1c808e2a78c000124becf4000e0802197029b00806a08002a1024fcc82520807e730097c88140080afbb001c58801c2873d000020b4cec0102080e2ab0007d8805a0800b5d0062bc8114b0972c012608008bd053ce080765e151400f808005fb07b2d4804608193df000dc8805408004e10114f0801201d13c000c0d77840062100009508000ad021431003c08002836d2928801c08009eb0107a080f209040c0208610a1c0062717ad800cc03d87001d408008a50213b880b801cab8002c4513a0003408066d10016088032080e5cf00134c82aa0800a6187a200808c080857b000338817e0807d8f0039848008052304000609c24430000108004080568f000af880660807e710015fc80c20800ac104695880400800ffd08d34881560800095335a0c802c0800283080036d01e70d000a01d5200002080c839000a3c800c08377a1000044803a080491901d5b080d2081389500111c81ac,
  0x6001e400120806fcd0006288052026fac00fc0802335000c3c8006b7ac20004a42418c02760801915000ee080d05e86c0013a0887cd30000ac819608000e302652080146524f8003c080222100e380807c08002e3293f2882b239503401200800b234afa6c81040eefc40010080d6af0001d4803806182c0022042498001e0807d3b0017f48014109184002e08c6707000018800e08016c30253f4800a0cfd08003608781c000804c8ec0076407d30006e25df840010080e2d90066548032cbdc50005411c4c8004803428802e203e48c005e08004bd21e3e880207a4458015408009ef408db0801a0822765000ba4802208a3373000018805a2cb95c007408005290b055482bc081b6eb0001a480020801471029a20805826ceb0000ccf6678003014ec68003e08033f100b2548012080025f3b21f881480bd10800b4,
  0x9d278003c08010fd08b2f080120e1654005c1af45c009c086299b0000348052080f08f001068801e080045d0047048078931a3400c00800b9900243c8066080bf6b0061e08018697a700014571d48008408000e904a240801e08001b7080032b0276dd001c080c0d700852c801408002a5062cec8022080119b0149a0808a080c7f9000a1480120801511006138800c5aba90000c08011d101d8388042082b0c000201f4f00034b04cd80006080036d019134805c8d895c000a080021d01617080e02dbdd000f6292ad401ea02b110015e03fbec000a0800b8d0108608018080872f002bb080060802a010044ac802c0469f4012ac1f968017c080002f05c000803c08001cf00ef4880640800fad01884081280800e4b1cb2f080dc1ab158021c26e38000240a288800620e99d4001208002b3b93e30805e8c5a1c000e459e68001008006bb0055f88056,
  0x81c6d50018a080e20801ae313cd94801e0805c6f01d76080185e90b000423d371c000808a70ed0000bc804e04da800030080075566f82082768f1db40052080770500f4b0805008019b5073cd0803a14601c002407863c0026080933b0026d880a2084f8770000c480b808bb17d000024821208018f5186fd0802eae7d64008c4815bc00460803929061a7080386d8b2000343a71d8006e080cfb500416c81ce0800e7137cb40804008021e5004140803e0803b8101da4c803008206950000d480160800509b23518800c083097f000120806608004070047348068080051135965480166f99d800660864ef5000204800239f9c800a0091c9800440858a95000040809c0803c1f000ae8875c01f3d0001699c774000608002f9011aa8800c08000b308002b302e3810002158e04000a081ab79000408809c0802a8906ab30806e0be604005e08001191d54b8801a080dc8500051480543a592c003a,
  0x801777003b9c803a3921a80020080d5c70004d8804e019a0c00420e08b80040be5018007e43a85c05421aa56800f4087801100003082060c436c5000004801208026c908de0080780b0bd000460800e71024a2c80200800151080028700c5a500466cf1f8009e080421904531c8028080bd670058d4802a080813b016ea880320806377010d3c807e08001f30096588042084266d0000bc80126f7210001c10bbe8004e0800be92e5e04801e04ecc0009208028210ca324803a080539902197880984b23380154036810032608d116100006480300d2ff4003c0b4ee4006a6e06e8009e08038d7000c8c804c086ba4001e0800eb902ab8880140437200016081fa6b001464805a08001d308001fd01a041001402d3e800e41a113000042292180062bb329400be05692801d6080078d002e04806cdb9344005e099f18002a080565d000624804a,
  0x800095b1dfe080262622bc01ae8d8718006c0829aad000060803c022068003809c094b0000088030080059f0097d8804c0877f6b0000c0807eb88a2c00240c83ac006e0ad7a0001e4fd59400a0080344500dc8c80da08008332ebf5081fe03016c00540802ba3038894804c080010d00d6a48020100001d1fa19480480956840012024f4000de13420c001608101ed0051d8801e099d44008c0802275002d2c807608000e9049a28813208009ad1c87ec809c04256401c808003a101674c80c208d3f0f00008883581898b800124e5ab4002a080fe570003c080a20800f250049a480f2029728002408e33cb000050800a02529c008408d67990000248008946eac009408003970b4684800208118fd0001b8803c61eb80002a5179f400340831c9100008480261e6898001e99710c000c08092bf00019c80120806caf011b0080781d80700012,
  0x8008336883088008019708002a4faf3c003a0197d0000c0800061172338805a0800923890a3c806008009710b7474800e03fff800c42dfa8000ce1c04d400242fffe4004802eef4024c080169f00512c801c080047f01734c80380e0f5c022e046db0037808000b3080028308b88100180931300028320100002408013ff050d48801e511d640018c9feac00260800c83011600802e8168040048080900700ba54804808016d305bbb48020080619300621480a65d44b800a4080118d026510800408100b5000d0880780815115001f3880420a05dcf00000c80b40800d8b067ac480d805c1fc003e080812f00152080e202c28c001a0801543000b38803a1b19d4004e08004190070f880140805d6d0009108072080187f00173c82ee0800b8d00563080e480ee5802560804f2d03bc7c805408000ad05589c801a0505a000ee08000595b056c803e9db5480034,
  0xccc2c100000480300800bb70030d480b40b8f240012080059911200080880800c773119d08060030390001e0800e5d0a3c1483389f187c0046080f23b000288808abe239c007a08016e1003590801c082467900067880120805747018bdc80201e673c0114080371b0057ac80c005d7dc01020816e2b002518800c080027700875081ae0801271006c84807a0800a1f18afc080880801471006930819e5bedbc001a0b1340004c03232800060a36ec0048298ddc0014081451b002af480122000005da164083a0545d00009c0800a931bbe3880184940b8000e0a66b40034080922f011664801201b8d000b0458fb000105ffbb0003c08130990031f880440804729012e50801e084013b00041c80160801619001ea8801434c0a00082085aa670000cc81040800a630022ac83d0080028d05cf1c808c08002e33c70e48012080021d0213c8802ed7a63c004e08001a3008d00803c,
  0x1ac30016263226c008e070fb000d808160b1001e0080300b39a0008688ca6c0010a1b854012604d898012e0800e9b000f9480cc082393b00013481e6134468003a10713c008aa687e000140714f8000a0825e53000a148008080534700f8ec8022080247f00fb70807806ff60005001fdc000780503f000120a0d0c002808c244000c0801bbf0084848006080073706958880542930d0004e1f7ebc011a23484000060800eb1000f0c80180801085046e54801e02e488008a0800a9f0942b4816a0803d33000c2080e20a5b9400a4080240b0008e4817208182c9001cb0806c04ed680174031950024608003b997dbec801803612c000608005090187f880322f31c40010080247d0066e4800e08038410060888058085ddb500004880480800371255ac880aa080acab00a4e4804e08007ed1bf778801e080026b51293c8078,
  0x80f01d00016c801e08021f500fb0880361243ac001208000b508005db017189003a304be4000c0803c1101aa54805a0802851000d98803c5b5cc000360800c2f0e17748068080061f019594805e0802b69000dc880800800eed0f31d8806c042470006408001677f0098805608002ab00b60c80360241f00034080018d0378488404080056500782083e20600b40002b1d228000a01a304001a080060d0106d080160800fa33e7a8c803808008e1001bec807c0800425003c9c8050080da0900262c80d008000a3593904800c6a5ce400380b900a1000004800a0802db300a4a08018101af0000808023c90024e080180749b0006a755cc4015608000fb00fe7081c4082b12100009880100713b800080800e09041368801611bee4005008016eb000f64809a352c380008036c98001e0814ccf0000ac802a084357d0003f880fa0800359036cb4808c080cc4d000b7480100803be3000a8c80a8082b7f9000c0c80e6,
  0x81d203000fb880061e6794000624dcc000300ffa60002806a6500026095ef8d0000148030080244100142480f60800fd35e5a4880460a654d700000c82720c3208037e0800d810046cc823a2ad9a800a608006fb3f5c6480440ac81c000a01c9b0003c08001c1013458802c080124704b5e0802ab914e40030080001f12f20c801008023e3038814800e08001370879d0804c20f778005408005c9054630803008001a56fbfd080480444c000123785340002037fe8001e4a410c003a0800029173478808c08002e302afd0808e08088930009fc80080811ecd000244804604eb88001e027114001892e1c400903ec73c038608065f3014f0082ec081fb5f00067881c80803aeb0077e880060803995012d2c800c08006f100afd48026079d380052085ee5b0001d4801a079850007e080a0db0001648010080172300927c807208000d30227708062081a9810000bc8024,
  0x80669500341080fa0479f40008080e39f00386c802408777c003c01aa44004609174000c0201840011c0801b0500564880c60817daf00189483ca0ff2e8001408000f1012bc080521c8bac007208002c50056e880564bf944006c04e7f40010080062b042f0c803643f488006c080080505d39081f2080a30900017480380960b9100002c804008019cf0014f48002080040f05afc8803c08008e102e18080160250a4005a87bca000bc080045502f698809614143c00360801e9500a430800a080051b0580a4801802b1f40056074020003a08001c91654ec8164250394004c49f20c004a080307100d2688018080047f010358834602b23c02dc0803bcb0008dc80bc947d34003408b80c00e403b1b401380336b4003001a52c001e0800b3f011fd080140803c4f0104788016080013709756c8002100004908e89880060800fad00afb4802a,
  0x80031d008de0818083cf60005e080057718176480c21cd2a0006c6227f80126080077314a5448270080ee6700047c800608086cf005270806c09e36c70000088064080039708003f5013231000c080006108000971172e9002415711000bc0e55580052575b5c000c08002690113c4800c8b7db400420e088000180421b00018049320001e08001b103b49c8038177b5c00a61c83d80078448518002a0958e2b0000248024057eac001e0803325002a60801a0c2e9c00225bd3b8000c1b4590003667f4c401160805abb00b1688088058d58003c080028d0081f0802a8eeb9401ca02c39803040805a4d014dc0805c082ecc9000058802e1a48f4001e0430b00024035ce8000670542c0014080094d337ebc807c3ebb0c00e4084e75b0001d480780800fd3001164802608508f90000c8803c080001f080023325aa8100ae08092c5002dc4814a,
  0x8017950e716480ee129cf0011a178d64001e083c8ff000540801408006554f2ea8805408009ef003230804008000ad3bac3080061eccfc000ccf1ee40026080004f1edb8080f01790e00060026fe0001c92f0e800060800d55080e2c80d20b2668009808001e7007be881da9d162c02d60876b3b00011881bc0454900072081e87d00034c808e080010f8c8110801837f2c0001209267c0026080017f11873080ca08262a9000abc81a008b029900009480ae08005e7013ca0803a02439c0020082855300011c801c155f04002608004cd08238880221255140006080b7d10003788018023f8800660804d0f016d04804e08016a9129600801e089e141000054800202d0400024080029308004ff006569000a0804d81001b6c8020087b4d90000448082036a200084080443f00940880129135b40066080016f0dd5c88030080a00d006918802008032e903c268805e894b340296,
  0x80d59100092483a2070008023c0813d2f00103080b4080982900030880a60801d6300497480020803df302cee880700808f23002c288092083e5bb0000ac8156081ad11001d3880c608004550293d4801e08031190893608010272ac0004a03f3140040083be5b0000548006080f8770016e080420e75c40018020acc0020080005308002dd07e965001608002397b5b80803c3716280012080d2c7001fa4800e08001b70439e88054087b60019e868dfc002e086e539000048823c0800199093cb0817e080ce0b002b748206080033d0322a8803a080188500c7448024082342b0000fc8014080356501eb248004081e72d0000e4802c02827c0010bb6ac4002a2e86f000e6c21794024408000f1d8192c800e0dbb60009008000ad73aec080240213980004080015150949080380ecb00001e08042d300097c802e080467b01132880a208000530426cc807a08000e9032ef080220801cf900a9bc802c2f1a1c0084,
  0x32ea4c0422080122b0010108004083dd3b0000a880300808261007a58800808000613cd9d88066080085f0c3514828e0672b0012c080629b00212880360238940088080156b001ddc8014080068300e04480040803a31054ce48002080010d080025701c4f9001c0801b37002d30800608025d904e36c802408012370f6edc806e08000c50b6da08066143324000a0800d3d40f200800608000bf2c105480f208012d1298f1080a2081c8af00016c801c080016f08003d1021f0d002c01c43c00100807991000384843208162490000a882123cca64006a08057ef0021c08174080e875000738801201d5ec0198044a9c003e080013d04049880840ddb000024181be8002a029a2c001604a9880020080035f0950c8800608263ad000ba480121c1b88000c080189b013b50803003a9100016a41fb4005c0805fcf01a444803c0827023000074800a08023c5001920800229809400100a5c6c0044080038f1c277c8034,
  0x80038f08003d10130e1028208002c52c69c480621fd4b8003408001cd080062f00a5f100cc2718a80096a884fc0026080029502f5a080a20d96640024080006b09b474800408000970800241023ebd006cae371400de08018df06afc8805a061e8400960d60f800443a2d100030080031308004c100497100760801fa5025e248006616488002c08006f10e16a0802a08e9c71000014810208013d53c14a880ca,
]

theorem S0 : RSFrame.seg 52065057000000 52065057997876 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510410004414104500004514104410515515511554105155514114544114544115555554114511114554500451550505554554514045514514514554511114455504114514515515555515555515555544555544114555115555455555555555554555555554555554555515555555514555555555554555555515555555555155545511515555554555515554555555555555155515555555555545555555515555555555555554555555555555555555555555555555555555554555555555515555545155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065056991808 0x0 D0 7666 = true := by decide +kernel

theorem F : RSFrame.finOK 52065057000000 52065058000000 52065057997876 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510410004414104500004514104410515515511554105155514114544114544115555554114511114554500451550505554554514045514514514554511114455504114514515515555515555515555544555544114555115555455555555555554555555554555554555515555555514555555555554555555515555555555155545511515555554555515554555555555555155515555555555545555555515555555555555554555555555555555555555555555555555555554555555555515555545155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065057 * 1000000 ≤ n → n < 52065058 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065057000000 52065056991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065057 <= b) (hhi : b < 52065058) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065057 52065058 RSData.cov b hb hlo hhi
