-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065098
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:27.295867+00:00
-- url     : https://prove2.me/submissions/8b80cd8e-527e-4cab-8bd5-df090d1131b8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065098. Every even n in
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
  0x8006490c195880e40800191232000805a042a0c0028025ac4001808053ef00eab4800208312230000f8801208000710844fc817e08020690007c8803c080025f15f7b08012082a6a10000548002139e88001e92399c00940800ae7b2a15480d202e8000002089b4cd00001c8022032d7800202a3f280046b0069400780800427012174803e2ebc8001140800e2f3d8e08829a0801c330d05dc81f80800869009afc82bc090c939000054800e0eba60002a127cc400469b2ec0004a080024101d17c80a6045c600008091c70001c0805fe7007698803c08000ef029d608002068bac003a0801fa50667388032080013701a2fc808e080ba2b000dc88074ac78c0000c08002e3005e88804608002f50052448012257fe800d808018ad0c5358801e08421c004408ce003000044802819f3a40026080035505a118800c45f4d00016080854b00020480d22b338015c4,
  0x8026ef02bee480022835080046156f8400240801f0d052d4c8072080020b050c7080aa0a4b3401d80800cf10021cc8036a97100006e08079af0004f48004082ee7900063c800208fa880078082b67f000068807893b128010c08001910b4ea0800808000610e5d30805a08000ad5ef2a4800a071fe800fc0800ac10049b0816802cb800402080d199000144801808009d90e10cc8038135b5c008e0800dcd50b2c080620803dc90025f48028080bcab00a02c803e0802b690ccbf0807c117738026a4d2764000205ea2000ba0800b5d0bd934802a0271b8005a0805411006844802e08064ab011e9880c2082b4ab000074800c0862e13000224800a0915a8002402de10009e0d21b40010080016100ca8c804402167c00300800529081484811237fab800a40749600270080013702840081ae0808bff006684801e0800259009d688024080116f062760804208007c900dd9482ea,
  0x8dc53400200809fa30034f4806ab5b66000140460d80220080014b4a3c58801e0f81e4005608015f700e0308024584ae8007e08016a90010548028080158303c21c8002052b58001c08fac0003e08823d300002c80e2080064d09540080b0080114702f32080105fb68000121497e4001407bf940052082d8d70000f081d647cffc017208010513ea3008018083523d0005d080a40197480066080076100788c8022022758002c17ff60001e100d6c002a08008c30cdff0800c0cfda8001c08000970189c080680800115548510802e084ca2100012c8020083d34f0000c4803a080016f00ee20803c376ab8005c080146f0469308198023f00027402b068000608014b1006984808c08012fd000c34808a103b200142080983b00096c806e080092b047780801e029a4c024408000890821ac803208d6301000068801801e87801600806a4b000528801e,
  0x82b45700005480d4081cded000844809a0800d792cb6b08050651a70005208006f7002d3c802a08004cd13777880140424d000940800c91109488812202b994034205cce00210080015d019300822c044e380098080011b00e12881080801069001708801c080443f0008d0805c66bc3800060800e2102948c80340dc284002a08033c1011eb0801e1e57b40018082090f0000cc801e080016114a1988006ba584400082d26bc001c08000bf080081501a9dd002a080096b2452e080600800a632b5c60808c0802e3f001fe880060833c4700007480420801003006dd88052099217b00000c804208030cb0014d0807e0808215002304804401a83c00d001e7bc001e81e9d0006c080013306e9e882040407d004340802d710651f88018080be5d00045880060815f290001048012080d40f006cc8802a0847b870002448028080035912b844816a0877100046554ff400600800b11015744804208017d50ba4808006,
  0x805341018240801e08061b500173480c20800371006500814a058a1402b005627400023bf3c800122a83a4001c08036e90161ac80900800f2521510c809e08000b30800355015f5100340800ceb00ee688006080474b00af148020396bfc0066080064d005150807e0800d130015048048c81e74000c04405401b608002771b484080708d1fe0001808000a707c590800e080305903085c8010080e2f3005d6c802409f57c008c12254c0076080cb05003018816e080042701452c819208001330227b880020800ab5111f1484721901400044080024b00fd88802e058b84000626e8f0005c086f3670001288030090c05b000028801c0800dd3025b0080381dba3000221b7cbc00a40833d910004f480a80855ac004008000a70800175075da5000602b9080036080005308001a502cc65001425fc04001208f6605000010802808001610469e0803008002a50830408078080015d011c1080680800a6108d800812a,
  0x801ecb0089d880be08091bd0026dc8180080010d04d43c80ce0800fe9004d90804c080022301c2788002716fd400a09e1edc00240800f3101ab8c800c08015bb036204800e08020c5000f38802808006f1048d0880620224a400a20510200006080021d009b8c825601ea6800c04bc198001e074bbc00621b64b8000c080047f027f10806601d314031e08004cd08045882e202e3dc001e0803c3501ddb8807c0e13900002b47504001c0800223022014800c495cfc001a0725d800c606b44c003401e5dc003e08025810043b8800a03204c00200993bc004008f97c00480800529080057700396d001e080217305e4e880125435640042267ed000540800c25131ec88002080028d00f424805e01d928001208013bb00654c8044080a373005cbc800a0802bbd020c88807808023f3001ba881ac0800ac100842081d2080753d000c0c804e558d200030,
  0x8000b308929880184b1a28005a0f22440030086de40032034b70000c0800c9501e748800602a02c001808a08af0000ec8052080ffc7000228807802899800780804d33001fc8810a0fb39c010208001df043c00852208030e5000c7c8076065a9000080800065082fc0c00408062ff0069a88030080042500f078800c74c1c000446cfd1800e8028d28003806c668002206234c002a0825eeb000060801e081437b00162c8078080029508006a100caed006208280c7000bf0808e08000ad080037107f9ed000e0801229008df8804608000e5083994803e0800313111110804033537000380f0140000c080006d08004e10307d9002808005d5003eb8802411b650004206e454006208008db5181e880e408004d50bcc0084ba0804f91000384801208011270277f8806807f20800880802159001de8802a0800097080013957c6b50036051fd8001216a2d4001a0801a8713d390800c08015430a21488018,
  0x194d4800124fc38c0006100008b35ff28803e0869239000064810c08161a100078c80b6080ad3f000578800c06c460008a02579c0070100002b80a95480301fa16c00365399a0001808001b1061110800e04d794000a0805c4700c000802a14e7ac003608001190b40c0800e0800a490d0514804801d674003c69c71c00180801acf07503481ba080025912d42885460801f51001eb480c8617ccc001e080026900d160800c08fe880048081eedb0007b880040a0950000e038fec0046572ce8001a08001eb5389fc81fe2af18800220196ec00b40b8a0400c608000b3146220803c080011908001eb0152e900020800b2302078c804608014b10059b8805a08051a700126c802a033f30001204074c00d40807cf70001fc808803771c00e63ce85800ea080055100716c83e40805f5d00d7b4801608001a5080040701fb6100060707f400180b5c140006,
  0x71e820005206e7e4011a1d3688001408b720013c08005e71c6c388002080412103940480640800617007d6480724913e800f80d020800d2080006d06319c801c080b9ad00189c801408570590000dc80341f7f940020704e54005e1888e0000c0800407014b688036159e64000e0800dab001d00802a08e594005483132c003a080003d08001d34887f100960813c150026f4804e080025714098880324644d4002a15d5500394266b6801100800fad001018837c08012b50cabf0807802496000ba03e0ac001e0803e770213f0802003b8d00030081577b000130805e0805d41008ff4801e0804c1b00b328803c08f0c9b000060805c0a13101000008802e08020290677dc807808ca3c0012020ef8000eae1414001208b0107000028805208005170229a4801a784d60002a080074501e51480ae6359f0003008004bd20971081320804b6d0007248682,
  0x800a1301700c800c0282d40024045d4c00342ce5fc00a806b61c009c08005c9039234803601a0d0000c08002cf00b478802c0ac6400036080006108001510327f5001eae9568000c08000a3300e80801e08096a10029a480040805f11000354805a080775f005598801a084c77700026c805808011f5007bb480020425e0006608021fb00322c84ea080011b0f690080300554a0003e5e6d0c008a4c0d300036080010101f3e481f20800e5d065a40823808009ef3d1e5080200807ead002030800a08001eb080024100cd15002c0805e2d002174803612f02800466623f4001a0809c7f005648801c5ad1400002355024005408164c300197c804627cee8009cb5c0b000380800139016c60800a0800053046f8c815802ee440076080099b0144f0800c2013d800240819727000ff080180801a0502a7e0801840d130000208e504b00001480585476ec02cc08039010486748342,
  0x27d2c00f20ceaa002cab54e7c02b2080026903e9088060080024b05ebf8801236207400160800cb55d56b880060800907253e24800c075414000656d5e800062d1f8c00b404035c005408006f1002eec801e0800f5b009f308066080094d01287c8014080782b001234800c08010c9006eec801c08018e500daac804a04df18002e05213400fc038a3c0092223b40011a08004fd0a1aa4801c0808b07010f4480363db588005a080332b01164c806c08018b300a974800c08001b103e1b4808c080a2c500757c801c08062db0017348020080202d033ac4803a01e3c0008c08006ad003458801e0802351016f6c803a09292770000188006215c04002c080035914419480880800577004c14803205f860014a080051b01b5a48316080080f00efa08168080006b0b8530800e1522e40310d337640044042dc4005871a654001e08039e50065a0803612c00c0044,
  0xc89e29000004802a08001bbade2088006080654b00a21c80b4081a0050003d480284d2074002a080100f37a2b0804e14ab7c0018080227f0065ac80800801b730147ec813669a878007e080769f011ab4800c080019100dc14800808004a3008b0c802e6815e8008a3a6ee4000208001a30254208072088cb2b00004c800ca77efc0048760d0c0010980eec0032080010f00f490805219a514044c080e5a50067ac80be0801b3b00868882420801655017c0c801002abf4000e0b18f8004c0800647016200805408008e1646bd880fe04066c001e0390e00052085237900024c803609fc3000202ecd90002a04f264003c08392630003bc800652da88004008002dd0c8298801a080098f0086fc80600800c110088b4807c358434002008020e700134c800a08000df046c08808008023b10239988016b1185400ae1fffb0001808021a1001080812e6de91c0250,
  0x803b590013208006053844001801fa4c000c080496d0029f480540800e3503d05c8024a3d1e40228081443b0000cc8014042ac4000607c918004009d12800500800aed0c036880100801f970016c88018611fb8003e344674010208b9d8b00005887140800329005480807e080d4e1000bcc800c08003f5050234800a525a38001408000e3080029303c49100588c2f80001808000bf01c59080a80800493279000800203b9240046a23c9000060e4d2c003e08093f70073e8802403d0a000400800277244020803208002dd00d2d4802a08001af0aae7880720800d8d0921ac804c153744001208b518001e05753400200804783000934801c0803dab00b5ec80660b35f8004408001eb0211c08034080017b08b2a8803c1f60e0005029f740011e0801e2b019794804e4db24800206027c80022a0532400da378ad003d008003a104f7d0831a,
  0x7f0c8001e01aea40024c4d0940042080422300ed608032aab514065e75420000720a91f4000230bc68005e0800259074a3c8062082425d0000f8801c08002e7022ce0804a145934001c35b80c0116080070900683880640800191080043f028321002a539754010208002770fa758802a1948740006045bb8004a08017cb0a42c4807e080024101a85880041f0fb0000806cd4000180800de57b7fd080061f690400124c7c60008226d0e400020800ce311244880660802a8300fa34811a080072704296881d4124090005a080413b00e764800aa6c518003008000490cd848801408516b90000a0805a377ef4004018c4ec0008a37af40198080102b0b9a8c845a081543f0001f88006080068508006ad0035ad008468add4001aa91a1000060912dc00f6087cf8003c0a870000767197fc002a08022b70074408030,
  0x80da51000758805e0805f99003b7c803c2db124001a0805147000320805a080b63300a7bc804e09a771b00001080181cd660001e6e7be400a8134c8c020a0800e0920860080240800d7900aec8804c07aca00018080158f31755080a2024c840018080c10100483c8032080bf6b0013e88054416170001027d830001a080011967d93c800a080010f04d5f8801e739bb40036092ee0001208004c735d59480660804d1b02cf70801a128504003c08023a70caf94807c0802beb00294c801a0d99b803a00800e7504840880f201bfbc00400959a9700000c8056105748015629104c001008113cf00024c80667104300002bf7e2c007804fd2c000c127e5c01aa0800c11043df0804608000e3013344800ecdb368004c5840d000120bf27400560814863000f40805e080010103039c802c08009fd00659c800a0753a8006c099fc0000c,
  0x8574d90000bc81da080079f44198080900800755062360804808034ff004450804c080a87d000708802a0808ebd000ffc8008080006d08001f703677d000a0801a1107cec0802c082155d0000f8801c08006f1002d30800651e7fc00185029d40012052170001408004cf02dc08805e0800b1b4aa08480fe26e51000f40a0e4801e66acd4c0276080004f0444f0802c08032cf032918800c12b960002e3f1d94002008008234b807480340a9c65300000c812c08005bf01abec80c608023c504ab0882b27b7bfc00020800dff069fb08018504260003c08320b3000098800a08000e90268bc806e0800dd300114880d2100007f22f21c80180f47e4002a142f70003c703c28000414acf0001a0c6d9e30000048018080fcb500019c802208e3aa9000018809c080098f068cd0801a08b35c70000448006c6d270004e0802f2701009c80060eec88000a25365c004a160ea0059808000d308002390a20310014,
  0x802231149ef8839008016db13bca881e008031a9000ac8805c0855dcb000170804c062358002008082f10022d8801c08004eb00624080780800c07001b9080f202f5e4001e01f810004e0801f4b0143a480b4033b5c016e80b810006c080089b1a9b78804c4b31e0007803d0b0000e209c14001e373b68001ca0bea0000208004d500f43c801c081c1450001a4809002c004000804411400a008de94003e0803a5b004ce8836a0801afb0157ec82540800df303a6dc80900801639097d8c8090080894500811c801c080875b0058d480320ae920003c080274d0013d88004041d60004283cafc000e04a3c000be3ee86c018e01de2800e40800959a76020800a0bafcc002a0800d8b004bd880420da424003c08003c700a0d4800c080020b00a26c8012cf4140001a0804c570002ec803a3811380084080249b03153082cc080092539cc688162,
  0x94d9130000308044083068000a952fa400480800b931b327c8030a2510c002608099c7008f788034134f7000142d5708002262b89c003c080003b10ee34800e08001b70f577080520804d650133bc80c67be340000ea39d440028083d5a10005f4801a0800c311581e0802a36c61c002208004cd013638800808003fb01c5f880586872e800020c652400120217a0001808005bf1528f080a808017b900ef2080582130900098090940051c08000bf42b0a88228081a02d0004a8802e10749c0006080a759001890800608000f1053a0c804819f4ac012208028df00545080240aa818000402a2a000bc080003d0582288034104ac0006e0800d1300e444805808043690086c4800c9f974400020b9318002408008bd00a0f080ae080135d01d05c8024434f54003a080cd51000888800c0800905480c60804e07cd3400660800e7d3a225880a8,
  0x2f70c00020827389000170802208045a301b48c803e080026900b270801808000350af9a081000800b7b003a2080540ba1c8004208000a308005d5015d75002c080018501262c80042bc9d4007e0839580086a7041c01860241c0025e08017ff003064808208007db00ae008146080217300076c81fe0800d0f002b4880820800e573d7d54802602ee6800180a297f9000008806a490bb4004209b6a0003608002f50b505c807e082ba830000a8803008004a90346f8803e05f41c008a0800fd3004898807601d8bc0036451dd000620801d9500262c80340cecc40006080018d01f9c880265e507c00400290dc00060244e00066080d32b0080ac826623814800a80801a1701bcb885b624270c00ce08001eb09f3d0800c080485b032d88801008024af0009a8800e0805347001dfc8028081abc300098480560800b6f00aee080160800c9502bd7c801208294c7000150800e08009050523e48082,
  0x612760001608074e700aadc802a08c745900006080780800a9701ff50812c02434801460a289c02da0f8f880090080c197007128800608025bd000aa4800201a2e8001c11edd00002080222b001d2480120573f800060800a1309b4d4835a083428500006880123f73fc001cc29b5c0018b1a43400081e7d140022133db800560ec6e4004e080fd0d001ca080640800dc70014588006576d5c000e314ff000040a16e80078082b751000138811089fe58002402b43000400455d0003608005cf15ed54803c080079d0068ac8006290b20001208010790050ac82b221370800920d378c017e080128f00133883840800443007cb0817c08009857336888096691c3400660253c0002e050f4c00060832c630001c8802471a570000815a1000006080177b0028e480900800abd0bda848034080008918faec800c,
  0x80bd610019f880240806929001aa080120800a3161c50c801411e9e40016a66488003c0800c95001cb08038080030500cd00809401bfd8000c080003d08000890783c10020080443b02258080305b64e00022082c00f000b9480ba08006493a56d8800801db88002402345000fa06f8f4006202e8f800d009445801929377dc036e080ad5f007918802a08247d300031c80520800ed50045c0804404a5b8006c67a020019008000bf16a1c080260801d41046cfc803408c244004401a774000a068fd000660802a83000bf4800e080044900ce9880c6080463d0430ac810e08002c508002cf009be100340815db1002ec880122dca8c002401dc64003e03a430001c08003fb1b98e8800c0800aa9092040808c08002ab248d08807c052290000608000890800133028c450008080089f00d514808e0799c80030080227f00559881e00804a45000558827213d5cc00b45fca5c0036,
  0xa7e48010608a39c007849c9d4021602d6600060080055128bd20802c0343580016453e0400541f500c002408038b700486c803224c908003c08012730561d0820208023dd0131ac80b008032f300a0dc81920800199040388813c085830300003081680855f2b000300800e0800e17001fdc807042597c000808162370014e48010027cfc0038080075700baac80b406320c004203518800e408168e30004d0804c08000c10800359015f79004a080276d0032fc8006080025f01ea488018080ab190007488048636a7800a80aa5d80046080015d0162b4805002d6bc002a080144500827880540805d4f0003408004330e8800140802cdb003af080043884880012080373f0032dc802a0760b000ce32b8a4001008003a90040d4803008000a301671c804218ad10021208046c900863c82f40313ac02e808006478c62c480d608007cf0a6c388026080021d110b84803a,
  0x20e1c803120bb696900000480780812dd300040c805e0814c75001c688056080fe8f001a9c802a0298d80016080cd9f0010ec800c174d74006c080149901a454803c08003e5080040901158d0030080065b07911c80680cd214000a11d720004e0aa196f00000c804e61a1480012080059f0027cc800c04a31c004404aedc02be49b17800702ed7d800620b3bdc001608011d7001698807a0800e75001e44800a0802a250ce7f0802c08003fd36a5f8800a300e64009c093f9c007409379c007c0806efb011244801e081e527000570804eb8332c001e08128dd000d68804411b250008208002ef0321cc802c0801697002b24843208fd700078080002f055cc080403f2340002a076dac00182d5964005a0ac81800a408004a9038440803a32f8d4008c0807f4b0004c4802a0827cf50006a0801e0804067001dbc807656ad3800020811d3100016c8096,
  0x85fa3b000078801283262c00740879640022082e7950000d8803e0800a39978574811a186c38012a080238f0031748018081cc25000894800e01faa8000c8d63a00070080002908000b519f9810078022530000c0800a13414558800608945b500003c804a087103f000098807601c22400020801931004d388046080004f03243c8012076758000c054360001e080015b08001b7014455005408005bf1dc1cc8006058dd0005408134ff0030a886e6081c8df0000bc800608bf1000360801147000dcc806008001370292fc803c0806fd700800c80b40818d8b00139c800a0800151040bf080480800ceb00540080261ff25c001e08007570ce24880700a1a78004e5c862c0102453138002408004b1058d1080a80812649000ae0800c0800d4f00c7c88036141b6400020447c8001808000e9137368801808006b901a1c880a2915a3c0084086da5d0000f480666a802001cc0992580260,
  0x801147012ea080a408001330a2d88805808011fb00c0a8802607aa4c007e08418370000e08060bff72000120a1bcc003c0ba95c0006042a78002286c5ec003274d530002ad3fc340052080d6c70002e880140864aed0001708012080063d0082dc804e085d127000070800608007c3080083f00221d000a080144501b87080440822b89000f88808a082daf900006480a80815c230025c4803657edf8001c080013301e7808030c78ae0001a08039290065d4806403ba6c027e027098003031ac18002808007eb15da88813a08000b30266d4800401faac000e7254a0006a032fac0072198b5800140800097040a0080280803f67007650805663d6c40048080271900724c800a0800067049b60804e0801e2f11468483a40808215003214843c080703300234c80080802c410479e48028080013d080020b01e6e5002005a59c0018871084005407c4240016080082300d6208024,
  0x234ea0002c081a9450003288046080071303bd9c804e0802db50032a08104120ae8032218249c0056099d8801e6080eb0900013c8036080008b08003770251b1000c08ed7800400800e5d0012d8805a5be3e4003208000df1e40008006080e98f0019dc8070080b5df0002dc801408018ad148d24800a03fdc8006008025ab005cb880720834e55000054801a6f01000052087deb100003c801208002958472788048080275f004e48801213c50c03ea883fb000360743940072624de001380809e27008430819e0800fb545da048056080013d0a0d98802a32452c0076240c48017a082eccd0004d4805025898c001008004d501ea5c80140800c9d22070c804e5468f0008a080051b01a3ec8018081b4e70001ac804e01a4b000c40b032800380813139001c7880360801c2b000dcc8010080c4b7001524800816fb2c001c160044026a0801f0f0276908354080010f08001250165a900e4,
  0x80727f00401480de0237900006106f44004a01ceb0019e08823010000c481c60800c95007338818808010a30c9958800408afe1300003080b008122530001108036043244005208033b9029d60803608094690001d481dc024d9c00cc01df5c001c08012372448cc804e08013ff25cfb08108080136d0dc74081aa13905c000c3cd5e4006e0800ed1204a588006bad274007c02213400320800449021eb0801208212ab00148c80461d20e000cc01c3f80050028be80082bf547c00c608018d100df6884b801eb68001c09b85000020800e1d001054801875c2ec005e1aaa800020110e40002815801000300801163071b5080923b14fc0012080032b0079d880760800a13020274806808002230bf14c8024084074d0000dc80461aa2e8002a0efc4c021208007bb00784080e8080078b0cb01080ba01efb4000e08100f10052a08040,
  0x2598a8002401cd40005a09cd7400e6085ef4900014080fc09ee3e100000881900457c8017408036610009c08060063d8000080817deb001e10801601c05c00800806d9300a684801608002dd08005bf00bb09002608539630003448016080004904c0e080080257f00048100000d080001f5fb40100220227dc005a080181d00e598803023b938005c1b743000e4a128880390080013909c54880060805b1f0055b4800a080022d00a848805007acd800040d2e40009606d8b400fe11d3b800cc080078d003f80831e080465d00080c803608001df080037701ceb9004c029f40008a0e2c1400840805bb1001374804ec6e5c80018080777100253880a8080149f000ac88014860ba0001e0804f7b00260c805201cb0000240800e87008508807808e69a7000018803e0fd5340090d6e6dc000415c66c00180824131001164800608000d302d04880240800029080007f217fe1008a,
  0x805fe3011a8080400d2300000607deec0012143eb00072021fcc0042080062b0190f88188bfbe68022603294c01202afaec0212021f88007208076730134e4802e080052700a068800c0806217003b10801e10d22c000c0e094c0056080166d00f67082202833500138080491f02c520801a023fb4002808000f13ce04c80500802beb015f0480720800065080006b034d39001e01f544002e0c6c0000180521d000544f15f80014902b00003c0806073000278802a312ff4005a080006d08000c7876681021001bbe00312080928300190c803005c08c0034731274001a08038c90094c081060697740038080010f02cb9c82a008cbf47000014800408004fd5ac2dc8012102fd800f0080063d095208801a0800755001f1c80460804f8700079880060802a4f02613c8014100006b08000950593cd002e080003504acb8800c0a0bf0007e08051cb00d4648006,
  0x17948c05500801f910f132c800608033fd009738804e382bfc001208016c3007f08804e0811a4001408623f300011c802a080b6000180807759000350802e083981100030c802ab6ab400044080003d041b18801c08003fb460380803808006bb72b6508072082f3a10009ac801604b000000e08b6ac00120262c0003a0800823007b84802a804ee800120da30400868597980010082243f000bb8804a1609dc007608020fb0381788164050ea002ac08455890001a88636082656d000fbc803c032f9c000a0c273000300800449025ad0801842d980001a080234500a2948040d98e6400ae3ca4d0000204e2140004080172301716c800e06d98800400800c5b008f5880060b46b4001e0346800032054034004853087c000419e6fc00180803bb701d4e48050080f45500037c801608052c702302880c672e67c003e,
  0x8014e30196fc811e1cb588003008000ef02c5988072080004f15dadc80020805eaf00074080820803ba5001134801a02a6e8001c08000df018d50805008009fd18f770804267273c0010d1e67400121c237800500801763027e388010076008005618b1f400d0c367a400d409446c02da080035f00a50081200e45400410080018d02cc20800ab1ca44005a590b98003260b6b4002a04c360004e272f0c00280cb6f4002a08098c30005a0802605bb7c00340800679568524802a2bf5d80024021e700078080010f08001cd0463e1000c080c773000528801208000b513b63c8020080b3f9001c0c80160800089080030102a049000208008f9002bdc806008f6235000014801c3aff2c004808000e50177b4806c094e0c300000c800e8bd0c80058080010d0137b881880801aff0060e880520806869004fd4800808324710000a4802e0e9b0800ea08004ff05af6c8218,
  0x1e9aec006c0807beb0146ac8068080236b000c2c80160800aed005bb0817008001d3008d70812a9a0efc010e145e6001f808192b500009082546223e8001608007db001c2c80f808001e704cb1c80343d9e0c0002083d19b0003808030106a600066021004001e059d8800240800083080015106aa9100a8080024b707f80802a0805cbd00026c8034beabd4002080efb4002e44ec3800500800067159c088040080228700685881be06a4b4003a082d1f70001f880d208038dd0014048072ba7770003809103ed000020803619a50400a8130eac00040800a1f6f12e4808a080c1e10041b880080801345005168800a518754000c080f82d000144808008043ed01a93c800c0800679021404811a48f340007602642400920829fff0000b083ba080307d00433c82ee0801445008ce080dc080dd69000b88801208016bd003ffc803c2f6c64005a08dd3800180800e7d00a9c88032,
  0x12f284001e08007b505d338802a843d6c00880800da30041648018081c44700162c8096c8d8e8006008001af10ba088030080010f080019901864900140293800054080170f006898802ecd5c3c001a08f735d000038800a05b0740024080002b080026b125125002608023ef02a9a0805e0802051024354800814ef4c0040373f44008a080357b01d64080740804bbb00a28880520800c83018a74801e08001510b722882b20802f09078ce4823c08ada37000044802e08009f58b0bc0804208002e708004ff012bf5001808000ad05a9848002080fbf3000c0880c6080024123c08480dc0803bf5001b548216080dcb7006d9881146ed210005659cb24001e0800ed5005c18809008013d519a8a88010089b8e50000488012cbd3e4005609bc78002440d6900040081b30d000150800e080aeb900016c802a0800f4300284080420800223122794809608001f7080034702ac1100120a02dc005a0800287158f78808808000bf080046301cb49008008115b100176880b2,
  0x80032b5eed2c800e04ac00005a084bc7d0000ec8040080036d00a674800e080008b08002d7056d71001608023f907178480420800025080006d27f601004808c98d1000030800208038e300040c80d2080028d46f228807201c5a4063608118a9000298811e1e852c000e080ca7300016080240800eed0023f8800408006df01d730800648bc04004208023d5014dc0800c080595d000f1880c809ad98001c0803413003de0802a368f7c000208326470003c8806a08000ad080023916731d00300930cc005014b3b4001601b918004a0811e5d00388c804c024144004e027b40002a08466690001a480141e472c003608012df002f38801e3bca8c00120fbb28004e08005170ee19c804608005ad2dcb70801401a01800460800b6f002a6c8066080bcd5003db0802a08157c005a349548000660ad4c01ee46b6a0042a080103d00387c82786620cc0088080005308000591b492d0050085d8c0054,
  0x43efc8001c09318c9000030808408137e10003a880121b48b4003c0800bcb00363c808006528400280803b2300074480120802fdb00cd68800608004cd0881dc809e08000e91f1a50809408008ef4bebc8808462c4c004d6afd1ec0112123930007460bff8000c0803b810051708016177234000608002e7026ef88044080037100a9d080160800653347a9c801e0804327004f38800c08003f1006f30805a0877adf000084805017686400a20808acd000268802e971814000260df48004204580c010608223cd000078803c080037701491080e401d6e8012e0801d410041148328081b911000114828e69c2a0006e080baa100a1ec801008000e5060ce48038228304000a081a7af0004e08018081727900039080320c97f40066080002b08003a108d041004008049d301b5408062086001f00003480060d88f000f60800cb901370c809c080020b04a7f4807c080276d005db4808c020c0c0010,
  0x8007090c1bd88030080748d00bf28800c080011b080023902bc5100143289a8000a217dac0030080326f000864807249c350009608010a500450c8122080051b1d85a0803a080a4e100468c811008008bd2c0b04861008001cf08003e50155ad003875d42400dc080098f008ebc800e080009502f908801208269bf00014c806c0819fc100008c803456b884005034f3ac0046078498007a08016d31e30f4800a026c10001e080266f0014ac808a0823167000e40807e09b69400740828fb500005c800a080061106f7c880a8080011922a5c8801a9db6dc005e416778012e080050942362c80ae6b4850012408000fb27f588804e3d479c000608005ab0760e0828488c19800840800277007df082343b7fc800c608005cf08fb34807e058d20010802c4500042080b0e100074c806603598000340803347060c7880420807a9f001344800c080215b001dc4801808028490539c48114080429103ff84800e,
  0xaab14005408009e3007c448024c6488400aa82acd80136083802f00005485960800c2f00755080288eb420000208044bd00b66c808e98d54000061975a400720806c7700a5308008b516c000fc08003a908003fb018459004e080005908000c5137e3d00180808245006974801e2c75c0004680dbc4002cd3e82400420815e0b003118803004385800be080c367000e04802a08002bd01f8488042101f94005a080161b2926b0800e3ebef4000630bfd8000a08084af00083480200936ddd000034809c0801f1b0a699c803c27b82403e802ea6401a00816d7b000314803c08007eb049dec80540800df3008dec807206b23000425b6d0c024020aca4000a0cab7800080800b2d001fa8801cad72d0004a080aa570003dc804008001516fa794800e08006bb019b20802a08017e90a799c800a0802e1f000888800619b75c005008002ab01a644800a0802ba500b8388078,
  0xfbda00054046fb80016080009502709c80bc0830b40046080594b01c1e8801408033fd0021a080480800035080017b047631001e38a6940004080088306342c80680809b8d000944819e080015b0290008460081acb70000c08114aef31800960800ffd002dcc8020954ebc00180d821400120224d800129b008c000ab01c600020094fd530000208016c7269c0012020cd0002009d7dbb00001080580802329014ee0808008019ab0019a080281a06d0005a0800665022efc80500804c670012ac814a0458f8008208003e500783c806c08001b700de5481c435bd6c01923901a0012c08000ad2506b881f20807bc700d5ac804e08531cd000038802208335570005c4804e08006830800971002419006608028bd000804810a148ad800ae08000c701613c809408000a701cb9c8018080138b00636c801a3552a0001e03140c003c092d7b9000014801e1ee6f0008208002692ea34c8030,
  0x80139f03ca14846270381801200232f800de03231c000c08001d302c1e4800e08181990000e88042080463300b41c8012244940004e08000670879ec8040094284003608009fd989058803c080006d08003350c384100140234c800461772ac0002080332500b8d8806608158b100018480f65d8510009077dc50001208000df0800209029c85008a210e68000608001b708002f500e7dd00544f62d4004c0801e2f00a7dc8026043a20005a080016f08006fb00a8dd000c08032ad00c0ec80be63886800542d62d001aa080a1ed00048c846808000e3024e7c8020080170f24a0648042020dc8008411cf00000c0877a13000038800a0a07f400380809f9100682480a008001a30cf60c802c93244c001e080462700295080240800011101eb88028058188000ebe8bcc00100807a1b00189c806e0492a000361cf4ec00581a328c00380806e750013cc807e08010910622d8803c,
  0x802ff5070314804a080b50f001030807c0f0b28000e02728c0066659990001029c430000e06bf540018024a240054080003b11d5a480b408011470090dc8016092d759000018809e080028301f97c80100ad3dc01be0800e75022d90801208018370076e4809c4facb400b4a9093c002e3e787000240824731000168816a080006b080015b0378950012080007108000c7453491035a080118315382c812609a8a5300001080780803103004840801608002932242ec8012696570002a08008db4153748006080038b0476d08012084f5400369a4a00004801a07000240eeea800140800ed502cb00802a08002e300b62c801608066f5000a8080bc080be93001ef8806025d6d800fc2657f001cc0800c5f002508800c080033d093d2080421d2d040018155934000610001190d91a0806e0bdf7c000408026ef0006e480561a40d000460801a210019d480740a90b40100,
  0x8004090099488002203b64003a054150000e431204007207ae30000c08079f300917880120807ed30012bc80a008037df00138c80a2080229f02a5d0805a080d5df0068c48192285e2800320800dc90357348060029eac002413a8cc01fc080056501308c809205af7001c80801b830e6380814a24599c01da0803aeb0012c8801008000715ca3a880440903789000010807008020510010b0801a4e43dc00280823d40066022aa0000803b510002a21e36c00660889d110000708082021e7c0024080008303bd6c80540f21b40108081467b0001d4806804e8bc00600892fc900001c80821138c800720800d2d0011f485a008027c5001d7c815601c7b8000e080e8eb0006448048080fdc900222480040801877003bdc803808016e5002d14801284bc80004c0816a510008288014088c5070000408010385c20007a831fac0066080028d0afea0802e,
  0x80095f05db00806c5e13980054080026b00bf80801804cbb000222fe23c00300801357025134805c06e584001e01c6180078080025f00db68804208002330988248022080006b0fba00802a132bdc000801c0cc0016038cd0001808029e30843c080b60386e401180f738c00e60803dcf04f448801c0802b550c0a2081644a8f28002209a6dcb00000c801a11a7a000d02a39c000bc0219f800ca0801f01000894802a8edd60003c080b3110004f8806e080103f04c95480040685140014080cce9000dcc802208c0a8d000048808008002e3011a5883c014ac5800220800fa700144c801e0805c8700e2f880121ee88c008c08079ab00070c800608001e7080051100ca11001e0b75fbb000004801003b724005a25e240012608032b7000f9c839008001391a313c800c141624000c0802905021d8c80067a17c8000808009770063588054075b60001c,
  0x806bef00034880aa08006170800773002c9d0048413b04021a080010d31e0c0810204bc84003c04d52c0042133a40000808003d700cbf080580800e4b203280803ed9c8740030080f0c003a08039a10003f0858801ae20000e4cd7d4002e08010af11f7488026080090703f344801207efb8003408713f50001b08060085cb0000e0812ea500016c800606e3d8002408135590009a08006081244f00382c805a08005ad869f2080640800de5015f1880800869911000148800a0842ad300006c800e08001511ab808804608001153bea4c803e02a1a0001c1db2d80174595d4000080807993005e90801608000ef080052701635d00061b6b880044081816d0002b0800c01a8d8001e08066970008d48184080002b075924816e0916d05000018809c125e80000e08003df00bec4802402d014001650dc90006c0806ac101123884dc116f60002208ac0c000c8680440002,
  0x6ac7580104143d5000d808000fb02ffc0800c085f9ff000028803a08081050038ac809692a3a8020408001f31af28080420825cf90006cc80140826927000974801c0804ce7027924802c08252e90001648024028d54002e0800a1f0077a0800e08002e3013fe480640aaa31f00000c80960800269023310800209c0a2100001480f004eafc000a0dba38002a1b7bfc001408038d5000afc802a32ac6801da0806467009fa480cc268b2c00820ead980098045d2805040806781008bc0800a08bec57000024805a0800eed011a188036c2d66c0012080003d12301880360800fd90036b48072027d380006077ab400180804ccd0011048020049afc000a081a9f90008e8806e1d914c000a69bce80018403ae8000608023a7001824800e08000d3012dc0808202bbfc00805d5dac001e080808d00e68080520801127001224800e9bb0c0000a0800097043884802a,
  0x8d22ab00001c80120800053034580803a080240b00c8c48158080058f008b3c8084c602a40148080322900f45c80061cdbc8019208057130004ec80b60804337001688818c0353b001502a56900270028810002a14a974003002f54c001806f05c003a1a7b88001e02790c001e2720400018b4b1f000782a92a0006c0805323000be8806008051710002e8802c08004a90033d0817a080857b004d44809499eed4003e10000430800089111c29010208007cd00452c806a080017b5d42c08062049844001c082df790000b4809008013810518048030aa2914034a080149900209081900801a6b003990822a080044901cf4c806a081b59f000b2880180801bf7040818802a089b2e10000b480020802ce300286080ba0801843005ac4802a08002e70da04880160801e89130e248012080187f0009d88020080028131a7f8801008003590af248805c055ff000180801915022d008022080021d00690c8162,
  0x80002f08000671456410048021190001248169c010608000b308003e506c00107be05627c005a09557cb000010801803542000240ab0e4300000880a808015bb001078804c073b30000609e22c700000c80060806c730034f88014083d3a900005080b4080157d0063888022176a0c00080808c7b0005cc803a687900003208000e90149ec8012679f2800640824a87000210803c08012310e3dd8807e0d2bc40068080061f0123d4804008072a3008ae480120801e8f087e88803c08000a301df10800eae8414005834b6e400b45a525c003c08093c700bfdc807808d9363000054819203759004fa0801fd306bbf4810602d2d0007a0865d590000d4802803c1bc000678f8400092080121d00115c80940b8d4c00060802a89000948802a088a6f700012c803c080181d0062ac804a080b71d0004788096089d793000044804e01e7c00012080092f25489c800c01f15c001c08011ef0239c480d4,
  0x8000ad0800251022dbd00780822b4f00008c81064d610000e6080279b0006948160c89304034e0370c8000e08fa04004c088d4c003c08003ad233a0c800808689510000c4807e080005907ca20816c0b497801c211502c00422b83c000740aeda8002a9eab540024080ba53001cb480ac13f68c002a14e1d0001401dff800304c9f78005408002570a9460801008000291188c080e60800d690041b480040b9b8c0024082c20d00021c806e2834a8000a1e747c00800800c0b006fac800a080b46b008460829a080025101c1ac801a6923c8006601c814004e064c30007c0804a41022ea8806e080040f2100c48022080326300c2b880560824163000be4807c01d364000c08019790049d4802098d92c00484d393c002e0800cfb00915080020802309005d94801c08002778684f480081713d400780af4b40010080017f00be44801a,
  0x8254690003248086080cb63000218802a539d14008231182000f008004c752ecc080fc080827b00109882400800dcd0140e880902ad99800c6080169703deb4814a034b4800f210d264001e0802b27002ae8804e08040b100143c8022080c1090004f880c20ca5b4f00000480060802bf3005b88801252a05c001008034d300048c801a02450000042c44380056028ffc004c025b0c000e08015410033288108080457d002b78804c025b90000e0803b7b00ee3c80540801381004a3c820e0800823012270815008000e5080048b013d1100241f47a8013e2b356c00aa0832f630006e88024080366b000e90801808111df0035e0801608001f70df05c80c2199630001c08024b5089598803e15817c00180800b1101181c8060045f340036a31ae0007e080e97b00010c8024076e44002a01a468000a21023400300803fbf001cd4800c01d2d40044080017b0800257021dcd003c,
  0x803b8103722c814e0800557004f20843403aa680090080cc9b000d18800c0292c0003a080002f080009704b50500ae0887fc7000030802a2ce83c003008009d900cec4805c8cbcdc00101d5efc002007df9c0024081003f000764804808433010002bc803408008cb003fe4804208000490800089086ca10018080096b00b6108062084e4870003ac813e68ef9000ac08004fda11be8800e15391400240804efb008ffc80160800a1f018e88800827ebd8009a03e574005a032610004e0803c2901d5a48020d975f400d008006ad55d6dc803c0802903000a44806c0800071080014b5e9c8d006e0816b7d0024b882320800481006e94826a080285d00cf30804408014cb0028e88042023a1c007e0800137014b1880e4080022d787ae0801e0803b1b030e2c800404faf4005c7660dc00f00801e8f0275b4802e1a4258000c0800b11001e9081d60800eef0012f4803018d8dc000a0800d1f06e550802c19a188000a,
  0x80013952c25481c2045948017c080003d0800359091781002a3fc79c001c080006d0ce9dc802c86ca14001e0800e8f00796082c20801b2f1899e4801423e574001e080135d213d88805a0821fa900035c8034082b0cd000114803e080371b000d60800408217270003d8801e14313c00720802d1f00f8888044080fdb7000190809409f258000e0c49fc001208001f31d391881180a219802a80faa78023808002a10c8c288060082a8e70002b880600800da30010688026081906100077c8004082b17b0000fc8020080025701801c803619b11800241839b0002e0800823007e54805a8ead00005c10890801182ae3b8005a42ede40024080013702b7f480140802ee700083c807e0ecfa8012a0802ff900233480200800bdd67d38c801008087dd002d3c800c080283d0012b48062ad9198001e7d111c003a0801b470015d8809898b868002801e25801681addf80176,
  0x8f340003208008db003dcc80521ee058000808002f50b736880401332a8001808026dd02d1f8803c080001d080002948a381000e09591d900001c805a19b2f0004207cec4006402e56c001883e65c001201b5d000020811e15001c6c805205bb78005a0801c811bc53482400800c772ad8fc812c0814ac100065483b004da8c01f001c41c01b008008f51178048026d04990001c0bfe080006080003568cdfc8018077ebc000e08010213370608078241ed0000c08a6c800060813429000104801e1d6230001e02b3cc006684b428000a0800329180c9c800608005b307dda8800c0465f000080800ae50061c0800c080033701ab58801c081e13700009080180591c000140800527003998801e1cc994008a08e8280066385cf4007808004ff007b6480421fc828011204242c00c8088ba950000bc81cc157bcc0120,
  0x80e14300782480320af9f0004208010af001874805415685c0028082bded00006c804403e71c008808018770aef0c805ad544e8002c0807a7d0001f080ee0806ae1010a7c80c20800337153610817a080020b011374807608076690098d082b459c278020a7ff424019601c5480084020ac0002409572490000188014081a64b00025080642c5878001a0803eb9000f9480365aeb58001627702c0014072b8c001c0800c41030c24803c10bb04002a0803457030cf0804a0c8234002821dee4000e01e3d000460821a630012e480c80802f4b002aac80dea39a0804ec084e4150000a08040494ca0008023bde0002a08068d70006ac80420809851005ed880940802905012f60803208c032b00005c8250080158f04086c80860801b9d0242f0800a0800d2b0e142c800e215c600036763eec001002ad4400064ce288001e080010701f7048006,
  0x8001cf0426d0801808024b502b5e0803a080013301a1fc802a6b6e68006e081d31100086c8004326eec00020479500028080013701f860800e0802665028114825c1a8554000c08007eb00495c88a2080207d028af080040eaf48000608bbd9500003c800e1939c0006439787800182d3858002c3b76100006056e9c0018080042531bb2480100800bb7015b04801e08005ad0e0748806e08001a501eae4801608009c703bd30801469ac58004603762c00200805071000824801c08000a3080013d0283d5000e04982800408a05280002080033b40d83c81a8087e94001402dafc029e08004cd02e170858a4cef44004204e9b80016171c54004408027b300304c8034080106900477c80020873e05000038801008001e70193c8801a08001df0095148090dbcefc002808008bf14f394801a0800649b6e7e080604985e00064080009708001c9182929003026c7d80042,
  0x28e6800174172e98027a51a88400721000011080008b2e0bc1009e05b694000a08029ab012930802c0806b9f00213880600a4948001e0800167012fac81208b6684019052341c007e080230b019bc0800e080134f00358c80283366b400ae04a2f8004801987802cc08005fbb66cf0800a0807c0700918c8002046fe800480802d6100519882a60800a3100a724819201d1e800180bef88006405f7c00048479eb0001808018eb00ae008044043bf800165ad01400180800eb100fbac802a0430f800140800ddb065ae080220802443024b6481328169d802060800fd101c33481aab87f48004605007c0026065ec0011a0a3c4c000408052c30008c4804808004930800665003ad5004e1bde180050084fe800040801697002610800608012df00ed9c80600b8dc4001a0806c5f001bd0803a081bceb00062480a23f22f80014,
  0x822b4700018c813a3d0e7000240802659000b48800a4e24e40024080c731004284810205161804700804b4900d98880280806179011a78801a0800d5500158c801c052d4c000205c038001804e218002894c6f80006081fe3b000684801a07dd98003a08079ff0005f4801879d45400082fa27400168cad0800260808c3b00079480480803fdd006f1c80100813129000d74801452eb8c000a18ac50003826ea6000f010d6c0003a1848b4006208097eb001748802208010254197e483fc08058c70008f482c0080d2c7000a9c82a401f2b400bc08019790083d4803008030ef05e72c80160800dcd03a080803c10b228001e08032f303b58c802608044db03f980802a0801223005344800608001bb1950e0800c4a58f80018110768009a01f164004a08051a10006d0805808001f7029220805a080010d08002e3050fdd003e28d47000ee080812f00030c816a,
  0x83aa450000948052081500d000690800213736c004e08025d9001090803c08022850300e8800a0800f29029964801409729f3000014801622fef00038099c83b0000208010080025904cec080741058d8000c080091d28cdc08010080c9df002be0806008009eb05fa6080e008021d7000ee080462cdf54002a0675c0002c51f1180010080007f0435a8818001d0b8009220443c001c1d1f9c00c002943c015e080065b02305083ba84319c02082d2f04008a080c8e70001f8803e0815691000c2c8012080cb9f005b588012080398b01ce1c807c046c1400440800469080048100aedd000acee5c000200807e71000680800a14c37c004a080084185bae880640801f9900e8b0805cc0ec98000403a770000e1211a4002e0816207001848802c03ff80005e08165b3001bb48074081458b0000f480280c9a74013808011c51de6ec80a88845a4005408000f195b3448240,
  0x8131710024b8800c0750b0002808023e301eae08006055b84002a080119b005dc08084081737500085880240800c5f01245080242650f8000e01a4c4006408008230099b4805c0801a3f0447dc802a08008c3b379388010081182100037880b00800fd10043d8822c1d5560038404a448009e5dc1fc00820801a6b01216880fe144094003c226ef400529ea900002c0800e1d001b388024ba566001cc01a3e800aa3526240004075f840042080042d017d488038081abe1000118801e096dac000c53de6c001c10c58400300f3b64001a076a680024080079d015c70802a07523c0012055ac8001e083032f0000dc809a0800935034038808a0827bb30002048354a28c7c020c09a7d400ea08000710201808058050550000e08003f50cad5c8006086a3ed0000c880160a0d64007a4f2968010c08000b3080015101e9f101be,
  0x5cb8c003c01df1c000208680d5000100809a01b35400360354600032081843100070c803008077ad00125c8172080003b0800a6303c43900480807853005c28801e0800a9914b26c80f249d3780004356700000c045a38003c0803b110008708044080358d000f88805e4ccca400800806e770125d48208080015d0204cc82ba080015d01c55883ba08000ad066f14801c080051b01af7c8018080059f022f2c8062098348003a080008308002c502ac9d002ad73f400002080083302180c800a08013d500997880420924b4006c11298c005c0800e7d04f0248004aeef7c000e0804601002a70804601a64c0006080229f003198808608002f900bf8480c008006170be74480c608a449100004080100802cff002220801a080696500d444804808000b303083c8184080060d32b284803c1813d40156735b1001882988e001d4d559d8004ecaebe4006608004fd036c1082bcc5dd080008,
  0x80051b00cafc800a0802ce9000678801214055c002608002cf034f58805a0807f6d000a3c804808035d50295fc822871d79401d2053f700048cd09e000420800b8d181e54801404be440040080b91b005f7c805a180780004e7ca7cc004a080069d00a1b0809a08019810024b48032086fc8001006eb3802ac080051b0117c081ec08085b7001d88802a08b8bf7000054802a115ec000aa1b579400100802f4b095a24808c080271701dbb4800cb70c94000a0c39780044080061f01978080e8080fe2f0044d0806c0dd478001208024fb0139a4800e08100c3002b58801c0803659014be080020bfe743000004807e0802b33000b20800c08011d100723880a0082e1bf000078801408089f5000fa080e40366b80070111e5801760804d81000dc48216b6caa00124080103f02488881948addf0003c0bd02800ae293c74004c21ad9400560de418008e,
  0x813f250026dc802c0807ce5003a3c802e0802db302cb20801208013ff01cb0c80480b4edc022e01e6f000e4161ef800bc08004e10308b080cc08046df041608805201e17400ba08009710023a080180800dff00747080084d5060006a25f644003e0c1070006c08087dd002588804c08003711697a0847a080143b01c0d4800215f3c80006081aa3700011c8024084fa3b000034803008007f705c444800a080015b08002690bc2e100020d189c0004944934000e081aa73000548806003cbf8001008002410382f8804a14e504001e13b9e80084080076d00b680805a7afa1c00040805c6f0126548026081068d0000e880161615bc000e0993b2500001080720800cfb1c49bc802e0415b00158082e877000a40841a48640c000a07e5e800020815ad5000bbc803c084aa4f0000ec805e08005d53ab0c080200835cbf000280801c0b3988008408029690012c080480800125017b508002,
  0x80189b03c25481f208000a308003d70946c101c008001af0120c080500cc5600016080184d000bac80629bb130002a0800b3f645374827608674590001d08114080007f0997e8807298e28c00a8080100310ff04807808000fb3a17f4815408004c1231324800c0970ec000815d204002a08004eb0e3c00805808003b92b1d30801e08001b1080058100a2e50048c9dd64000608001f7080075700a069000ec6859400160801c3d04c3508060080024181d350804e08012d1000e048038083c79f0000bc8006043238001c083c481000060805a0310a4000c71b344013e080af75005b9881b0080017b00bec880f809c28b300000881f0080013720ed5880080798c8004c056d00003c1a4cd800780800e5900da2880320840e8f0000f4804044becc00140d246c0228221edc01c6082c0a700009080020801bd7004ccc800a0803d0303793880020677ec003a08000292495a0806808009ef034bd0805a110eac0064,
  0x80563302e22c810608109c9001860800202f71c004c59f4e4000608001990193f8801804e708002a08002570c71dc804401f13c007008020270346d4800808c83db00003480ac03aee4000e0d3588001008004bd00e3588008c0335800040498f00050672130005808015050201c080200800d0302d380828c0800095106de8830c08005090383708356261f14002eb0d37800125d0234004e0d5f4800aa08074150003d4803c707dbc002a0af768005a0a2ba4002a5d3ca000061a3b3c003a46a5e0005a21adc4003e08008db003110801c080c31300556880505a7e88002209bc6400080733fc004e0817e87000538805210d6dc00480add6c005c0800841071164801206fd18003008052a50075f8801c03024000200801a93008c00800c019e08001e08193e7000134803a08024f70f75a8804a,
  0x8027d10e011880380800095080016f022ee9000a027b6401fe080655f001ab8806e0800083080008b9f85e5009a0809deb0004988030469368001405adf000248d6cc8004060d09804620807f4b000c9c824c0824ac1000534807a030178001c08007552ddaa080620800d8b003df4801e08014bd0f31608012080109300e7d4800c6db49c00340b2f44000808009f70f21d4800c0800b9b0328f4800a1134c0000c080425b00595880082c0518000c05ab800006080d8bf0006f48054082149f0000ac805a021ec8001206e2dc005808008bd08daa48078394d4c0026080201100b94880669df774008408de905000074803c08000e339e8cc80ac01c4ac004e17c388008c3a31f0001234a1d406900683bc019e09e79550000108004080177b004638804208007273c2ed4802c04ebb4002208009ad7c25588008080064d00c418801c025740000c0805db9000528809e,
  0xebaa000204d58200016ad3eec0006080077395ef98800c18000079f69908066090fb4002408000530345e4805a15a1580014080019100d52080120ebb5c002e04ef60005a69851400140800593019754805808001eb01095c80302bbc54000208029ed00a5d0812cb33f4800060f7784001e0367f001fe0801505000c14857c2584dc006c080065b05e90c801208eb8590000208024ad43980006057d6400d60446a0001826ad5000780800e2119efc080240801c2b15dc98803cc9f300003c25fc6800360800cc700248480180800611095904807e080155f0e421080480800f67003de0801e61362c001808347630006e4800693ffa8004e287d24006008003c700a2fc8008080095947112480520618a8001e080044900ce348018019ac4000e0229f000e80562800012055fd4002608026b3000cd08004,
  0x8aa7800160869dff0001a4805a0800a9301687880fc080013900cb408006080070914ed6480140801a350431b4807c034a3400260801aab122668803c087dca10000508004185aa800380288e8003008049970003c8805203780c001e080003b0800257443929005c080c3110005e081a40825a63000308823a08006550bd17c81a20800bc300276081520802ba300a45c826205ee18000208049730065548004080532300315c808608009f500166080420fb6740082080010f080036d03f2e9007408006df0043d080280800757300de0802a080803f014bd480240f825c0018026d3c002619e21800221eb13c0054080c5090004bc800c100001f080013d07b445008c080c88100058c815c08975d300001c8084080993b00026c828e0801645004610806a08d406b00003c8066057090014c03fe9803100813bdf000138803204783c008e0801d7104f038808408cc10004e080205100a08c800e08224e9000478803c03ce800010,
  0x809a13000f78802a023cac009808c193d00004c8036080dbad0003b881ec080020b02ec70832e0d6d7c03980808411015b0c80060800f1700809880460803c89012a5c800c3399b4001e080015108001d3026329000608007732d40148098080044f07cfc4801803296c001c27bff400440819b230002e48016c82b0000d41b4b88003a0802f510040148024163c7400140803509002324800c08063ef0027ec800c0800713112ff4804e08039bb0703788004080388f001da080c608055b100036c80da0800067080039705816100d00898d590000c080e00800c250b0300801e080bfa100065c800a08027af0038d08062083fd3f00010480d0080026513a52c850c488ce4008a0842e950001a0801002f1000024080159706b058803008a9c5100004880fe06b80400240ee6e40034da56ec003e0800b151811b0807e3bafdc00522724f000480a7100001a0800a8b003f1c80040a6e8bf00000c80480336fc000e,
  0x607ed800600800257340a88801e2d009c006e0a2b9000ba0803df30064dc83fa08005c90aa418801802092800420890e7b0001148066080b65700025880300800b2305c4488354080004f0c0c60811a0802b8d00069c801a0803dab000658802808043b5005d7880380a60e80094067d10001a08007d3334ea48016083d70f0004b0800e0dce2c004e080036d011d98804c08006dfd37ee0803e080197902c52480460cbc28001401b170006608002b308003d1008555004801c954002816ad8407d6826d3800ca080154100261c8008055dd4005e08016eb0026b8801e80838c0024084864003c0801f390dcc44803c080134f1607c480963fb088001808004430a11d88072080100301ba8c802c08010911d341c800a0801511031698803008003a100b0b880260800607012d8480048430fc001a0866211000070803602566c001e080d48d00026880060800ffb002bc480240802a6b0007c4802e,
  0x800a9700174c80504ba39c002e0801b4101a010809c080019903694883482d54d8004814305800a837e1c805be080623b0004748018046d04001408024af006c4c8018153b2400361671e8002802581800240801f9100db00806e6db16c00840b60bc00120800cb54d2cd8804608000fb017cf4801408001850571648042080099b82b8c08024080d2e3005de880182f4a28002204a4b4000e0800cb900f2d8802e0ffa7400421ee6b80080086dfc70000388046080e14f00771c802606707001a408021f5071c78882e12f2d4000a02b998000e08038d7000a9c803408000c108001850338c500800800ad9009b8480660336f80004084a4cb00012080120802135017874802008011450be6dc80220831c5d0002e8802a16119c002a080f5b7001bf080320801cf3068bf480281489a4001e080007f08001151531e1001a080ef710024c48010080215b098f7c806c01cc740006,
  0x3a66c00478080097100a1708012a4dfe400146019f4000a08044ad004290800ec2f5f4000a080048b08009050033c10026b87bdc00a0089c9400080800e7107fae480d649138800380f78c8004013fc380158080afab0091b8816cda040000e67a73ac002e01e3a8001808005ad0056588008081d66f000208804608151c30008ac805401c26c001a08006d91d8d508064080013d08003ad049ea9006e04e034001832c254002e080017f05460080c00808785002280816408003290389f880c41386300116093549f00003480ac121cec01d606eb0000d602645400600d9dc40038080149f002b848012080010d012a0082caa656ac00f6080283f051980804608002d7007914802008b220700001480340806fd3000c24803e080d77b000110800608069010016e4805229d720003204c42c001608004b10e8d70802401e7f80032086164001c,
  0x7062c00aa0a328df000010807c023328001808005810ce898800208005c939fb9c81c016f11c00068cd0a80014062c30004608673df00018c8078029304003834a9b400ee08021590027a880426ace3c000e14f0d80042080029500c07c804608007c91ffe488038035258004c08df9000020802da104b40c80fa080340f008b08812008025430008e88020080a9fd001e588262097ebf10000248146080487901676882bc0a5210004aa3c1bc0042415cd800d867bde80006080033706357480307f9f6c00180756bc001c08000e30277a48014ac817c000c1f7abc004c8739fc004891e63c006e08001a5080028300efb1000a0866640012b03ec800b60800f670010cc8016080058f007a40806208221b1000794803611c7d000780766a000d603daac000e0806b7501be088028b458380012087548700003c8152,
  0x800be90ccd18801c080003d080016f196e010012080046301ab7480d8080368f002c3480123dc9980026cba67400700697ec00081452bc004008001c10e984480080d3fb4004e0800be13b0ba08030023d40002401db580054080c7310057108054083f4550001888208080240b000a38826c0800067080013782e041000c1a8bb800400808df5000228832008011fb02df38806607fa4400b21d45b8004a1d1644002a0804b3b002c9080240801169004a3880400800f670040c8800e0239fc000c023d5c003a0800469d62d2080060c666c01c8080017f00fb7c803c08001cdb4a6a4806609108001b858cf3000300325f000045b70b8004e0826ecd00051c809c080011b013d6480fe08021a100c7b8837806e2a800a8080024b78e3788042462fa400400942f79000024801408095ad00064480349fd4f4003e15f8c800101cf518000687a3bc003c,
  0x8019450008e08006086ac6d00006480ea08134350004c0803c080580f004eb8816238cd1403ae08002c500a208800c080017f010d90803408005b3195888804e05eeb4002010c6ac001208150650032f8803a080033706f48c80aa97f9a0004036c7e0003803d4f002700800a8500b6b080040810ad7002a4880180b7be800420800e8f044c7c801a08040eb012fa08046080e3390000fc80ea3606c0012608031ff00893480488ec224002c0806c5900605c803608000c702b12080c408004930044b88002080389905d5848004113b44008c0ae0f4001c0800a3d15d5e4807e2c5440018201be9c00f0027424003a08076b50006a88056080136700319481427e3fd800ae080099b00f1ec80800800ed52d8ca480e213cae8000e0800cc73a156c80306ee1b4000a247f9800268647340024089d97f00002c80400800fa7056afc86782334cc0014080e45500218c8012,
  0x80759d00b340808c08010214196f8800402ef20001e0800e210fe8ec801208000436e58c080c21c5a0400420817153000848817208259d30000b48062080774b0003d0807e065c5400d6048348008608053f30072bc819608072170057f080480855c9f0001e0802001be6000a806b0300118c30d2002ac173cb800a8080247d013ff8801a08006d30033d4802a3877f0004e080696b0006ec8246ce3c1800e808ebb1f000018800635f01c0006080d5fb00732080260800427003a2480ac0812f310032c480680829995000bd4801609c180000e0805e0700989c805a80a3500064080043f0df578805608d0f81000014815c085f91100010c829e08027b9000648829408001eb00b3a0802cc384c80028166398004e08a69c002a08038dd001a5881ec08003b3298b3080300538b00008080891b002bc0800a08155e30014dc802c0b930d30000048024080564b00b0cc80180802ec1001684801e,
  0x7279bc01aa100006b6b0058813e082357500108c801a0800e750245d88078067738005413f8b0014405e91801b40891b05000060800e04898c00128fd22000160801c4f01aed4803eca59280060080ca8d0002a880300f6728004026eb7800c008031610076c880541bcb1000687ac1e00070080146f00678083aa2ee0a4003016759c0048057e3c008e0801145293fa080c608025bd00534c800208024bb000c7080d002bd1001740489d800ba020f94001e08030ef034788800c041c4000020e9884001c1dabac005c66b024005a1d4a58007e080210d08fc8c80340801f490040a480140800083038fd4813c036f0c0002081272100019080a2b3f56402763cc3e0028c104778000893c0c800160804a450003cc800e597f100006082f8cf0000a4803a0830c3100015080bc2c9e58001c,
  0xa0a4c001407f5d40094191bbc001808007c9069abc80440ae71c001c08001b700a17c80ae08188ef000120800805c450001c627ca800aa08339c00d002e77c009c080134f003e3481460803f8b02b6608034c18198000608079010016148054080f4030027fc807e0209e80056080148d323e648012316d3800160800d8d005034808c601a54012c33352c0370080201d000b6480620f3f08000a0801949001ecc801401cce4003a080074500aed880da0808447000bb4812c080317f00187c80540d37a40084080055701574c8010080452b0004ec80aa08007c936be88801c0803805000a20801e01dc3400241ae6bc004e080001f0c600080600785400006080017f08001cf00a74d0012080046921a0b0806c01e1680048035e3800fc0533d0001a026aac00580800b1512957c80363bbc20001e0804e7900140481be080f06b000448811e,
  0x8031090172bc80861758380004080052f3a3aa0804e0808065003ad4805034ce34017e08001c101252880300800c6d00c91880683b40f8001c0801c130010808002abd75c0006968c50005a0800bcb0054ec802a0804a87000998811804e8280012a333ec002608001cf080036d01bf69001608004cd0a43948084028d9402cc47663c000a08616550000a88060080017b206028803c0651f0023a0b031c02368bea700076325fbc0066080024b080037700868900fe4e2f74001c1d3dcc00780802b6d028c5c80920804717007d308024208c4800061953ac00280801d391bfc9c804a0acc6c90000088028080094903ba4880ec08000831800b0802a0cc6a4006046276c00100811f8d000444802604a690008e5351640074080035506ea6480a2080b5ed000178800a08096fb001a3480141b1cac001c0800be103cfb4811a080009d08000d3052b01038008019a3000e008202,
  0x80044f00ad7080d20800a930a8b4c802c080129702596480300893f410000348046080d957004c38802608002f90076ac8046083a90002008032b30143b0801042819000600b8e300072081d843000084805a614c88002c08240cd000380801c08009e31d28d8802c080010d08002a101c5d1003a0d8a8c006004e3e401820c521803ca0b84dc011602f168021a0800eb73758ac800829225c001608000c10145c8800c08043e103015080b412c108000c08002b301f410801407fe98001c14c91000063d42ec000c08aa28100003c800808000e9080038f0763b5005203199801e808087f7000268805a01bf5c002a080063d005960803008169cf000880802804c2f0003c0800f4f2719c880028a4bd4001e0803775004178817a08022b700972480fab4f810019a0806caf00041c802a0800dc70033b88094c5802000b626ea6c01da080b28100a0c0801c13f278002a,
  0x80067f0e1bac806e08002810df640802e08292f9000ce480120864a330000c0803e080aba700017c80300801499078ac480e84ff16401c4228cf4001e0807267000e9080280800137112980801a08001cf06263c802a08000470800779034fa90192087fca9000094800ad27ec0002ac78bf4000e0810e8f00089081080f34c0015c0800acf00d688841a3eaf1c002808015f70b52fc802c068c3c0036aab6c00004080349708c328800c08003a12e3aa08042c8c2ec0008080970d000b8c800a080064d00ec88807808008f5007ba880960801145000f54800c1fe474001869ad9400501e6634003c08001eb00f5fc8072b7e678009c172ae0007c08006075c29f8801808054df00f19880300803191001ba880960811f33000ec4813844fd0c005a0b2338008008017a5001018857a08014e30561cc814007891c00fc08070e5002adc803608004690600508054080e2430001488012100000d080005996b235000a,
  0x29e840030b6d404001032f82c001a128980008808003e50bb35080900800d6914097080120803d1b001c44802408006fd006954800c2de9ac00022562f8008a8a30f4001e080038f1c33d880c010000ef0ecdc880480800595007628803c0805f570003b080b87def800038080024101429080100d845000e00279d00040080125f069e70836848742000540463d8000a4d6a6c005008037f7000f7c804c08d640500003c819208296800b07dcdb8002808029690529988014b249b000224db89c00ec0825a450002848088080064728e474801e08007bb010f38806e08022bd0043348054083d823000574805e08008271303c8801417cf6001660d418400c80827dff00026c80ee2f518803680800c5f248f3880220801d6904587c800802a75400703cf2ac00140811ec9003de4801c080068508afe48024080101f002d9c8084080b7cb000fb480cc,
  0xcc5e180012082f1170007cc80fc021f1c000607bd90001c08033350365b8802a081d1cb00021c816808027a700335480aa080457d0008c08046080166d001f2c80180a0690b00000c80e694e3680054096a5cd0000108016083f040050080346907ebbc80c008011a102e274867e08031a9033ae88024080049d23ed808052d66cec002a3c2b08004ebb8aa400aa08003e500b7f8800a0801993000e7c8074269d34000c0834e490000648028062afc001802eca400620801ff309c74080160809e8f002cf480060800c0701ccc880500800209015f68801e0801639051784805e0800043080069d068191008c0800b5d00d23880a00803f790013988018080096b078648802a03d11c008c238a0c03880800a1f119094857e088dfdd00005080780800fd102a580800a080565d007a948008080079f1f2164807059a9fc001e0800371033540800e0802af100074c8042080013953af20801c08033fd002838800202ae540018,
  0x2805c02ea080e6ab00070080280d1370000608001df0139ec8036080013900cbb880383d0e8800120802b4f023b94803008079cf00035c800c409bf40012080035f793b288048052ee800160800655027474805a0805d0b0009488062519b8401d208017a50250b0810808004b10b5e6081dc08013f300b21882d03dc6e8006661c5ec000a29bc38003001ab98000c08137c30013b0804a03634c009608000c71ce4d08046402ce400141532840024082e61900008c80d6045828001408002b30075e08094080059502413880060301a40050080075707a05480061c4200002e01a0040036080024102ac78817a081490f00039c814c52813c00e409e06c008813659c00cc08036ad000aec85420859969000088805246161c000209421ef000010804c04b1c8002408028c109ef10806c4decc800020830bc50002ec801805a98c0006,
  0xc0f02801e67bd21400c4032244006601ca58002a080010d048f9c805a072a5003140844e8d000038804c0e3b5005600971900010080074b037410800e080195b00131c801e082197300018880361cb56c000c5c55bc0030596bfc000c031de4000a175ae8000825386800609cf0f80028ae376800a8080015b044f28808457621000060801f510021fc800e08004ff003ba8806008008ad00ba688022080289707a30480620800481011c00803a068cf40048230d6c00600a7dd0300000c80aa080be800340803565000780801e080267b0067d4800c4ac5bc004208f17800a24d0094003c080340f021714801224ffa8005401c620005608001fd080029500ac65000a08000b304f86080f0991c80003808002cf00e69080d8084f4cb0000a0829808003d7004230801208005c905d1d480ec08000ef099a6c8118080d3b1005f7c8018,
  0x330680001e03c3d4002208001b103d800805a0817df1000ef48042080429d000f78805a05f7e4001e159f7800484088b80140c2f0f800fa051954002030674c007e080044300561880461a8e84018608340000f20800641017e34803a0800a8509382880544edb00003008000d32192a080a2080023900dc448086080158f00a5d0806608051e300042480c6d607480022a693bc00320508100066028dcc004e0805c3300f08882ec08000a7018c9082de0812db50005d4804624ef88006c080ac9d007a708032082e19f0005ec802807bc84005c0419bc00ae0811449000f5880420e49d40010023334008c080e275001c34809403993c00320816087001c60800a094014001a0b1a80900000880305398d80094023eb0000c08001d3048ac880563d940c00282fbbcc0018080e1770037bc801402005c0006,
  0x8002831ef728804601e9cc000846e22c005a08143d70000c8800c254210008803ef40011c082eccd00005885ac080038f11321082c4b31338002808015b500b8988014080026507c0308046080c707000e64800805a26c003c080722500049c80360804e05004130803c85e1280006084691900017c8016036180001e0ed27c008a0cdf500036080326f0004bc804e080cb3b005ec8804205a1bc002409b4e40042080001d080035b1e8869005a080040f3397bc80180800b3f2a6e34804a138fe000346ecb98007808010c1177ca88158242b78005e031f14000208001b70800565013ad9047408da90000c0803ea10005a8801208007c9002fbc800a08006830023a080020835c530001e4804c1b318c000638d9d800600804c21000348802c11db200004080078d335ef88114080669b000450801e333da4002c082df1d00020c806a3fc1980218088ae9b0000c8812c,
  0xce61000120ffd5c004408025810597ec8084082461d000064801608b1875000090802035c6f000d67aacfc004234e4e000a8243ff002582434e0009e9697cc00de0805003008488821c0804aef003df081ea022584001208014210016f880727a4834009608012412fb1e880320c7dec00880800dfd00b00480320800a1f1937f0801808186e5000860804008005bf4cdfa0806e0805179003c04801e1ecd4800040802b990bac0080300800529402720802c53c96800780e26d8008865bc38002a0a845c006e0800287047458810603381c01580e105c0126080bd4f00043080dc080016708002cf018fa903080205d8016c0885447000030814a080649f00473480ec24d94c002808010bb004314800e080016f0800599011fd900300802c39041348801c08008592dcf00800c08009f5003e58800c0b1ab0000201cc2400100802a5f004a4c80365054400044,
  0x80289f048a84801e080ad05008648809c080016f03bbf080580809aeb00972080022c950c0034080788500f354807e07bc18003c28c140001a07e19c0010080150500614480b43826ec05d2142b20001208003e5376e34800a4e46f8000201a64400540f34f4002e0a8660001e080023902ae7c800c10bccc002008064f9000304802208053b901e49880ae2fd78c006e9940f000e8021b4000e626bb7c014a08c1200058088e90003c266b98001e08035e70009e48014080886700192480240802849000b748036090156d000020807e053ddc00100805c0501248c803808007b50281cc834008005db0048b48012378930007845ab000084080dd800da3a7a64011a08000ef20185081860818a750006c4806608001850bbdd880c697634c003a01b64800300800b57007938800613dcac003c1bd05c0012,
  0x786a80198081565b0000a880ce0652cc009ca916840058080060713332c809e199b28003c080008308000c742e78100041e3888002c08029210495a0808e08a619b0000b480500803aa5001acc80220a2ae0003c08001eb291978808c38b8d0004608009ef0a76f4806802170c000a2b8a2002fc0802e6f02025880280800aab066ee8808c0806751000440811ecb82540326046e08003a1c0eb40012080b6ef0005a0802c0753b8006008006d3007fa8800408001190800455015a81002c080a4ed0085b88028af77a80020aecdd800280219a8006604f8540026040e70000c080cb99000268807010cc680206080715100d52c8096ad810002e2ca86f40040080014b38f19c801e08001b71e5e808036025eb4002a080004f0989408090173520005a1c2b1c00ced78d9001660812b57001014802a080035901b7b0808005ecf000f6,
  0x7424800660803379000af480de0fe7a0013e02dfbc039095b97c0010080025908002690167c5004808136430000cc8008020b840076082f0690002e8800c0800065092f40802c080122b0010288010261c18003c04ba500008080f47f0007408028080bd9b00033080360d9674001452e3dc00ca093f175000018801208008e9035874814a58adf003086aeb800088187b900012251b440042080094f009d68803e4a3f4400180946dc003c0800aed002ec4802208000f120856080060ce94c002401fcd4014a08066f500a1b8800c0800773008fa082c67304540048a9d2b400a0080081522803c803208002dd00b6e080580d4910004224d0140042083cd2700031880ce05620c022e080025f00cf50819204a11400ca0802e33000d38802a0801d5d00ac74809e08164f50015c8803046bab800be080135d03e814804e0eb6500024,
  0x8003b915ad60803c33434800a802dab800c408029ed01c8f081c2080045d010e84800684dc80002601bb14000412b9c4003e08096a7001b508166080aa83002e148120080006708004bd065965012008009770392dc81680acc6f500000c80c208301a9000070801208c811f000014804e0523d0008408026d5001a188018063148003608000e908005290342d5006a0808e01005ad880740284b0002a0801c8d000d9c800a0494280030977c2800480814d37001998814c42670002100803167000760806a0792e4026c2fb7bc00240803ffd000a7c807e2bb650008208003974010dc80aa020eb8000a80037c00980800137047834801608000ad080010f144e5900a808000e5579af880142f863000464955c40008a4d9040022630db000900843cfd0003908018080000b176580800608000a3080026b02f55d002c8a4624002a3458480162080061f0b512c820808c6f8f00009c81a6,
  0x8025f70f3930803c080358105ce68802a080c86b00357c8044594c140012068618000a39398400480802467000b7c801208022a30a1eb0835c86280800420ba40400be08003d70eb0f88044156d10001256bc4c00d0144a8c000e029cf0003408180a30003d880127fd2ec00120804451010c208036306bc4006e08c18850000388294257a50022c0803cb5000d988072080094d04c254804208005e708859080020801c5501342c8028085737700011480020806d3f0015c880220813b29000a5c80d802ba04001e08002dd221e68804408007131e7ea08024b28db80064080063d3300f0804208018550103d480360793e000420812ea5002fac80bc0829f2f00007c82c80f5e8c00900ee164001e5a817800200814bf3000208801e20392401120800e5700d878800e030bfc000408005cb004d048050055dec00520805a11000ed0802682f5bc0102,
  0x84f2cb00021c801808004ff0127a48038199934003a0c798000247aabb8004e0803aeb0622ec8008080006b031a2480de080ad5300059081180d3e60050c0915efd00003880041ad180000e0809d9f0001e4807802f5c40012080e449000190802810002694ec000801808013193071108006080bf87006c0c802a080035f0045308008081f6750000a080fc1e21f8003c02fe10005208028070024e48006080025908a0c0801e086c46100012c8012080002f10000430deba1003c6fec88000c01ea5000680800ae5162f80801e48310c01900801f0f0051b480922a3a00007c144708002c028ab0000c0802659003778801e080038b09f434813008003e50071648038080083f003b74801c080bbf70018cc81760800b03004a6883f4b6b680001a032b0400040f051c00a8080061f1ff6a48038038474000a0d6d70002008001d3080029301c9d10028497460002c01ea18004c,
  0x800b3f027e6c800a08038d5001548805608066b50006f4803a052f9800b6080029504e4e4803008051cb00082480229722b8001e0808d7100024c800c4676dc004e0800bf508f298803e02ce94004e2b5280005808082f9004fb085d208112b700017c808e0803d37001cb0803eb748d4007205869000249ef5b80040080074b0741d880ea047c4c002603342800660b58d4007e028c00009c08011e7001d4880100804aed000348801292d7440042080037110e600805a05b17c00060801003402540803e080c3ad000374800603af28000a081a93f000da4805a080095f2895f0801e02c46c00f0080013701812c806e39b3f805a008006c5009e688024080078d00d4508004be50d8003c918f3000c026ceb0000e08004b10bfaec80187dc674008408e5b9d00001480e408004a9013f94801673822800663f680400ce0911c250000408016,
  0x8013eb000bcc8070025b9c0062080002f0822d0803a28b0fc00d20f6378006001c8a8001eb5bc84002605b3d0004c080b15b00037880023d5af4007008005150f2c648030080051b1accdc817002aa640028080e3230019bc810a08006bb02de30807e9e9c9c0046192dc8003e439ebc00701d46cc00500826f33000e8c803012b85400820e0ef80062080156500dda4803c08004257d3944803a08e520b00001882000a322800dc080003b0fea6081020a66f0900000c802cd7ea840136183078006233e21c006408d7d1700003c83ea34de0800022d5c3c005a041f80000432df18005c080023b00c440804e08198650003c4807008754f30000b481440278f4000e08004b1003aa08004080013d08002dd01b439001408059ed009f70800ad8ad94006e0806241001e8081b4080277f04786882f00805aef004e988012080092f01bc948024,
  0x8003a1692430801801db20001401bc28006008000470800623059c490166316e3c00020643a80064a9e1e000120804fff0168cc804ec6ab60002a0837d030002f4801408005d132626c80121a3600005e02c2bc00140846940010068b14000c0800dc733bd54801a08000fba648d0804c6fe538006c0801d5d0ba240815e0800827010154820e62c7d800c203e6a4058812781c002e0800617870b58801e0800293193be4801a080349d009128800a080249b09423c801208015b50b19308074023ab80042971774001201bac0000699a10c007853a20c00b20803ffd011820801e02ca6c00060859a7300004880c00800dc90016f8804801d47800b40fc2a000260728bc0082080006508001e72f4bd1005006fe50002a929be400843b3be400d20421f00010080004f11e9508048cac68000c82448b0040e,
  0x8002930800577009b3100100eadb00044339e48000c08026150193f08024080025f00f7a880180800053047a0880060803857027e5c800a8b1208002a47e86c008014378c001e08005c919c9b8802803e5f8005408005111176308078a4e380041a08001e7027744801a0804be3003f988004087cae300015080060412bc0032080094d0064a080820843f4b00038480621ead08000c0e0ec0009608fb4c00169ccbe8002608002811261b4801207a7b8002408011a704e730801e12e14c006008002e703ba4c8084080778100058480dc544ca4004204101000200821a79000190803608018c7003d24801008001b70466a4802c25b13c00a84869ac003002713c00be08294110001e080e6083922d0000648078b1df640048042fbc061e08585730000b8800a08003b900564c8036217e18001e03fb7c0006a90170000c059da80054,
  0x80050b14655c804a08003050ce9f880661af97401fe080169f01df3085c4080004908001df077b790040093258001208000fb2de094801208002e70146408008080042d05c41080780808335001940805e080a279003f9c804e0801c33013b78802ac2169c00121000007af1c70c0a808003b30118e0800609dc2c00065223a80084080257300378080b008b54bf00002080220886ec004e080434f0003c08002081a7fd0010848028035e140020080806500ff048042080136900570880040800977025020803601f65c003e0364e8013808008f9020318804650c55c0020080026b31055c806c08a8840070a7abf4001e08008dd060c7880b4080a9fd0011a08024032c5803b008008bd006148805802740800420800e2f2276dc800208181430017c080124843fc000c49b5ec00ac08d99c000c0212340054081bf401920806b5f001f6882ac080074b13bb1081b608000d3055944801a,
  0xa7a020001003b100000201f10c006a08006b95f49a880840800107080025f09fba1004ea3c674006606862800200805cbf011588801e59ec940076080010d915870800808212950002c0800425fd58007e0211bc00380bcf4401c0c439ec00c80800bf506d964800c0815af300097c805409869c00461744b0007402f4c80112028d7c048e08004fd0af738810e053314003608000c5080043f0398c1000a0a3934700000c80660800089526b60802a08220ed00009c804808040eb0010d480360801f85001890801808080f50037e0802a0311f400080805d5b00a844800a08016af002c2880600800be9061fc8804208014e30036b4800e03ff68002a0bf98c012a01faa0001e15296400240432fc001e7a016000140a0625d00000880420492dc002208007bb003510806808009ad00496080400804285009ea08038080252702cb1080520809c970039e48030,
  0x18269000760750e4000c1e225c0062044638014208088d3003d44802a086e117000090801a08c1a4001808079690124b48004080051501b02480200943cad0000148018c2279c001c08005ab1ad4a4819a01c9b8007878d20803300a52d801606584e800a4081f4ef0005b0809a2794d40290202184004c225204003208004d519334080400801a6907a040800608000d318d7c4802a08033eb01c920805c3ba18800220800f0b00540c800208027ef075da0800c1ef1a800e404f10000129e494400160800013080008318fe71026a08161a5000504830e08007cd075940808a01cf640040080028d08002a500f00d00120801c810090d8803208006f7237724800c08004a300383c803a0827adf00007880080939580036080a6cd001454801c080220911c13c803e1c78d8006c04f97000825c77a4004a080b74700068880c408002bd150090803e08042d3005f6c802a,
  0x6dc1400200808699009e848066080047f02de908030790db0006cb1e5e800107e4098001e0a09b1f00000c803806d9fc001c02be24007e0800805010d2881340806f11000bb083a0030750003c06ce5800b603d64c000608000e308001c90126210060134aa000a05e02600038080092f005d7080160a1d54008415737400120800d2109d0c8800c0800101023940801a08023a7006734801808043af0005e4809a071e98003c33bb50014c052e680004080425504d9108014080cf9b00012880424a7f7c00720800df31ca800801008024b5009ba0809008001af03b1c0801804ccb00066258a8c00140843bf500017c820a082f97500005885a607bbfc00520245b80008080260b00fe488036487874002a794c480064080022d080060d00cc0100309bce20005a0804c1b008ed4805a080006d080008b1157b900f0081851b000108806c1dbc800098,
  0x80416b036d30800c081c8d9000178808408003b9015530827601ad94009c0800cb93a924c81560310a00012081228f0005148052080027700c2e8802a080602f00d44c80060800059080007f05e12900685b9858000418d6e0007408609c70001588006ccd0e400160800b11001980804e081741d000ec4803e020b8800160800fa10093fc8030082838700051c802a7828380006080529d01485c80aa0800595007738803c08008bd0bea50804608169ff00029480de1b2b08009630e2d40462080097101a4a8825e086a32500003c805c02345c00a808c35d5000064802208010c903f9f0800661722c002c0d856c004e0674b0000601fab4002e0a9b48002c080045d1fda70803640129c0174080055702392c8012b24608003a0848d3f0000b480200c70287000004800c08470ab0000948028080100f00789c803606c5d00014c93958000603f88c003003314c0010,
  0x29df0001a0801d690055f480120808ce9001768800a45012c0002080023b1840008072080af330007c4807e080003506ea2080300800fa1005bc082b208c57fd00007c812073eefc01d4088c240330080774b00047c807e1f9a78001c08003df0249608006080d19900117c803c0a2b1c0006080c989001d10801e08000b370cb3c800c08002ab06f90c811a080026b10f0c880140221e00058080319102fd30801403a168000a08019c7001df48002025c70001e1cf96400049553ec00060dd0a0004208008f5034134800c080204d02abc48012bbb2a0003e080143b230cec814a08000a704d23080d01547d002840803605005c48802408006d9003ca0802a08bda2d00007c801c0828bd700029480540833c9b0007a480060ae42000decbe7940006080079d34e498803208014b7000d9c80d608009a901f9f88042c45a1402a806463c01320800503009e5080580801b250e94608008,
  0x206cb401740262c400340879ea1000054803c085b0f300018c804406aaec006401afac0048053b8c004408000e50ccb6c8048d79ffc004c0801273076ee4802a080dd390003908024092faf100001880420800d3f067c2c80241d4ffc004e08004cd9265e08006835e5400620394f000300800e3b02b390805408007eb007b0881000800f7f001248825208676c00f00800eb14363d4800e084a183000038800a02ac54014c080286700cc4c81060802e1f00ae3082f4b581f8002008001e70cfc3880160833aed000444803e01a3e00022080040701dae480060800de50e7d5080186a9c20004a08006d30a4bac800608014bd005d808018080a561001510804e0815bab00094c804808009770025cc8010a2aa34005001d014002a08034d303043080360803d190269b48004c8829c000e05a380001008679cd000060800c01cbd8000808011d7003718802405d2300040,
  0x80531d000db080bc0803b03000898801608002e303954c8012080028d1e02588014d98c800016080b443001ca4800208259e70007f080640800047080058f064879001e03600c002408083cb00558c8020080a5d9002824801c080089b01539c803ea19890002e95c97c009c04434c00b40800509018a8c85f0080146b1b1c0c8040080029300f024802a08011c3008160805a06d8e400020800209016258806a080003b08001d3696c9d00181e168c003008104ed000384808c06c2b400fa0808c47000348807a04dc84001601c5d80008c19438006a080059f38bb5480060806fcd0003d8800e01de1c0054be816c002e082ff800aa1d77dc0048080c365000244800401ee94006c16764c0146022b98001e080e71700115c86b4080430f004e8c801c2534040008816b54001808002e3071194803c09b627700001c80100e26bc0012080422f026ee0805a0800fd33fa44c8098,
  0xadb0b9000008803c08002d70106f08060080052f00cad08036d1080400100aeaec000e1c6c78004c080bc8f0078f08008080047f363c408010167760001e20c03400561f4d9800a008c8123000078804a080064900269c802e02bea800080802ea50a7128800c080134f11ba208004080037301e108805608004d509b6cc802a32f5b8001008001eb00b2688086080485b03ccd48024080015100e8b48018071b0c00704c3e6c008a9507c000200804541001780829a0802d1d00c88c85b217cc68001808051c1004c4880340802ea30006f08044080c6b90065a8800c924b3000040803ea10029e88024099120007e50d87c00121000017080007f701641008c0838dd70005d88010080298f002358807808013af01009880060800445012d2c80301ecdbc003cb1069c000c0805d0b003cb4802c08000a301d5e4808a0dab90002807c020002408000fb014268804a08111b3004a14800a,
  0x8026cb00baa48030846f8c00101057bc005a052a7000b001a270015c126158002226e80c029608085a9000b98804608005cf1fe4bc80686b1c9400c003050c002811fd3c005a080014b73eb28802a06f4d401b008018fd049b54817c08031390014fc81020882b800160ebe540014087c3f100018480780b332c0036080d6ed00027882a086346800400907059000048803801ca98000c3ab580002e117aa40056c6327801000800b890027d8806802eb38006008001eb165aa88004080001f080028d2b0e61403053ec80001408016f90016d8817808039b3000648801e0801a69000e7c800c0801ad500d9bc80780800e1d201444800208005930036a0800ad8528c000208011fb0e7598802401ff40014208001eb2e29fc8384080025903ebec82760824c1f000558808c5943d0007e080405d01447c808e1461a8005a08021e9003ad4800e,
  0x814a970003fc8018081752b0001448024080038f94122c803208003fd01a978801809e0c800a001c1b8002623606c001608086870009f08008080a8d70010a080340546a80012215cc4000208002e38538d0801c080118100c8e88012083c71b00003c80180e7804001a08060d9023f508036084467b0000bc800608001bb0184e8806414c670000e0805c2f000c2c80281cf1ac00603e7f24000c08001f7058a7c80260800eb7023140803aba4c7401460b00c000942503f8000608002770e988c800c01d04c00300848dab0001bc80ce72c84801c0080025f019998804e080c1e7000384803c08000df0128f4c0200608140010025104003808165f700029c809a18a4a0005a0800647051bc4828a0b10b0b00000881cc0804c15007b00802c03b0a8008408232e70003e0804c377b98000c08000f1080015d088171003008076210069f0800c3269e8009c4da240003e,
  0x79f20001200800101029f40802a080f67900018c802608000430800305040421000c0e5058001e08b3dc00dc6cea5400300d1b8c005c097dcc00460377700020080f38f000a1081081b992002bcb2954800201e0848000412a860004e03b1fc00060804c73000a98805408005db02b350803810396001562ccc0c000c08183a1000fd4824c0800829016684825208038a7006a60802e763194003001deec001e080021d08007c900bc59000c8d72f0007808001f30171608018081d500056080147100193c801c2c546400140855c9700005c801e08cfd80052080037301ec6c80300808735012b04801a7680b00006080101f002c9c80ca08011d10267308038098a8e300002080240806fe9007e288054065d700040076b3000381ed100037e100008302cd7480460800d850030d8865c035d400018a242b0001c0a38a80012,
  0xe074c0064080203300ccb4800e08006552365d08052021e94001e080035b15ba308014080003d07be08801e08001bb00ae74801c08003e5007674801a08019b1182300807227357400ba02d72800b4080236b001b40800a080a3490006fc88dc01a42400240800617178dac801a080032bc32858800a926ab400120802a970036c080320807bfd0017cc803a02d528000c085f4df00009080121d5d1c006c08b848d000024802a180001d246a80c0141662c80070080480b01345880060804d810003cc803808021af088fac8006088de8f0000508012031bd4001808011ef0022348012091109b00002880160802dc70006e480501155340016116880009207286c0012080753d0002d880520810d110005dc8030026bbc005602e6180004791880002c080038b01d9f88006b26564002408077e100bbfc82d60801aff109c58815408000c1058980804a2842e4000a0811b81000888806c,
  0xbc669c00a608004cd063a08802637c63c01922eb368006a0800aa90304bc8020916444000c080578901bacc805e080363b00e7f08054080b3ed000588820401c44001aa0805ba300068482ea161188004002cfe800300c571800080801d6900ca58810c4f0ef0011a080032904662c804e08010a307b3c08078080649f0010b08050080059900ed708024a013480078411d48001804e848000a02334c005c01c5d4003008bb849000034803c080597b0089b48036080fc73001ac88028080bc1d000198803208024df08bebc801c08010bb00102c803e0800bcf0016f0801c0802c87064cf8803c080028124f72080e042ef2001d22d16bc04ee85e0a0000c1f72580280080652f0048d8800608000c108000d3481ee5003008024b500060c8020275bb4001e74b8a00040080057701986080360800cf70048fc802008054eb01b3dc80120815d1b001c9080060801a0300884c8078,
  0x8006fd00cf44802280ee00002608354250003c4803a080038f035340802604ef64003c04f0f4000c03217c003c08003df0ae2a480cc571fdc0072080127902081080ac138648005008594bf0000c88760050448000c0802363002ee08048080142f014c10800212c8ec00b2080c99d00019881a6080009d08413c802e0803fcd028500804852e4b0002a49701c0006829dd0003e039a54001e08002f589724880300805d13000668802208046d5003f3c805008022730177ec80300800b9302e5c4803009f23c100001480120f9950006a08016cf03072c80a426949401babbcce0031a0c7d2c012a08181b10000a88236032704002e0a503000265cbc6c004e08050450007a8801c024ff0001808001b104770080240804f6302ecf880681dd8180012084a36f0002bc801208001c1010f608070080049d038f4080da7b0a9c0022080002b070a88801a,
  0x8024dd02993c803a080049d02d91880180801445001f38808018369800f0082c039000578800c08000b303df1082041006480654032020010e08100a300016480c00800d210012ac8022080004308000e5112d410008765f10000c08002d700da68804608002951bed0c803038b7f4006c0b994c0032080025700acd0800a0833aa30005dc804e08005ab08cf40802a05d08400360fe4000012080016108001d308499d006608000a30225308024164478000c08005cb00de90800808001071e87a0800404d26800920800977001964807808000a308000c70457cd0048059a7c003a100000b328980832a08005d1006054800c0224f400500801afb0015d4806a1342e0068a08004c11c3614806e080a7ed00179080780895fe9000040800c0801df5007ee8801c08007d314c8b0801a08003552d01e48010080116900375c80120265c8001a0801fbb02c954800c0f161c00160bad80004e08004cd00cf6c803e1102480012,
  0x800af100193c802208056ff000330801ac1d39c016c454d6405007372f4001c2423640008080009708001af02478500281d5d94001418e494000a0800139041370801808002650800373010d4100265e7a1400340801b65001bcc800808ec54047e080018d036a8080020801583003004801280f5d8000c0b4bc0006008034bb00118080760807ca3001134800c0801ab1001cd480780800a6100317480660267c000380801145067970808206153c0042080280d009b5880240801b9d0ee9808020080077329d4408060068a80004008018df04b60080623f424c01020501f8033a3227ac05e231830000083fe77000426e9ee4000a9de2280018685e18004a080050300578c8012069910001c0800c5b0014888054076fb0002a9c738c0072083d499000138800c079a40002008001cd13fd008048266b10002e04fd1c0014,
  0x80035f0213b8803a081005d000c9c801ec61518001a684f4c00640807aa50014ac80562174b000520bd39c00d208019810ef928803e01c33c0190080e22b00039c80300800527003bf480140e831c003a427890000e0802e0301e194800608453bb0004d8804e024c8c00b4080038b08772484c62ba1d800020809e27000c8c8010b8af1c0006025308000608804d900003c80a423605c00f00821a6700013c80c6076118021c127bb000280800a81327fc08030080028301e9608054080ec2100010880aa2c335401026657a0001c0803b390004388018606708001408260d7000250804050ad50003235719c0018c41e9400a008e5dcf000024800c0802e7f002d9c80304d336401be0804dfb00bea881aa0e41ac001008024d901a4b4805a083a7950001e0802a080a94300084c800616dd000066940584000e142c780042,
  0x49cfc4001c0800b7b001af480504ab92400640800e7137e18c80080861f7f00003482b80804e8b0012c48324019994001010275c00187e5334007424850c0022080006508000718476810024028a580018112968005a08000ef059e74800c03744c001e080083f0564008012085209d000174803e080020b14d020819c141fd800c092b3380038080a3f1000c088004080039708009230046b1002c080655300b6c8803c0378e0003408013d5031e48806e080406700b0cc80526db1f800329acaec006608053ef00d1c880ee088c3b9000054801a0344a8004c98c9a000ce08024b505003c80d65065380158589a980220949368037a96f70c000c080f4030064c480040872dc900008480a201d1f0000208001cd0250ac800c08002ab0080bc800a08075f50033608072080185507557c803c08834bb0000cc801e0801391005a48808608002e700980c801208037f30004888078,
  0x8042b50230f0800a06794400a405b65400365870d8001809fd78001c08251e70005a0800208042cb0006dc802e086b8450000c080480801b2300c990823c08001a5016b38826224204c004e083486500007881080f049800787bf8880038080307102df28801e080394d00f3ac80160801a1101098081100a796000a01754a000860800cfb1acdc4802e131238002c0809a4f000560805e08003a1080040f00aced001408240010000bc803417a6cc0026030a78003c35f7b0002a0804bb30017e4801093687c026602a8b003f0080de5b0001d0809408418090002588030084636d0002e8800202a10c00480848a9d000164806006bf9c002208060ad0021f0801e42fd2c003e0200c8003a080018502fff4800c2c4b1c000e0805f33014ef0800a080008b080019901968d00068c42d0004411568800060881c71000044804008011fb0167dc803008030a30008ac805c,
  0x80178d04608c806208002c503bbb881420800dcd002274813e18abd804200810b1300058882d603c654000c32934c00380801ae300494c80060801c270009b8802408731110001908058239d600002081699700088480de2a8fe0003c0800d4f0033c88016953f34003808001eb0800469015b45000c446c8c0052080078d0bc55080120800377d26bf480d8080cca700014480c219a318009608068b10009f4800c0800df30a1ef4802808007cd001f1480864575c8012c08168530013c0805a0815cd70007dc802a0800ad9002468805e03f8c4007208000df01b70880740f847000880800ab525aee0801202d3cc05a2bb37f8001e08001b101159480403c9c0c0006163d70002a080013363aa94807a0638c80004080475d001320802408007bb03b6e88042347f4c008c0359bc003408001396cb1cc807408161450000bc800a169a8800b63a14ac0028085a35300029480e6,
  0x5e602000142098b80010166578003c077be000500809953002c00803c040cd800420f53fc0018080034705edb4805e0761b80014083ce5d0000b08010080116f10a2b08026080006b08001c1197fcd004e08030df0012e88012029adc005aa920100034039558008c080260b001630800c080020b10eef8805208004d506047480320800b1b031630857c0550e8018c0800683086260810e0823a8b0007848030024d5400162640d80008080145900b188802e08001850139bc8042043158004408001996790c08016081c73500183c8024081112b003f84804802991c001208001fd01e6188026036e2c001008012af000e6480780800c11002b8c8018081eae500027c808408000c5080013916595500300485ac004805105400a8244e540014083262100005c80cc17a964001608191b900073880300800e8f001788802608024cd001b948004080144d000dbc801208001a500fd808012,
  0x533e800aa2b34bc00245271940004080b8cd00540c803e849ad8000a080cfef00015c80540806ac1017d3c8014080061f378d1c80100ec7cc00cc08064150019448068085616b0000a4804c082dd670001bc8038430b1400360800f0d000f38807208ce84001203f110004e0800827d878dc802e5aeb38039e080b7910020e48046080010f021ed085820853d8900003c800c42954c0006172cc80050080451104f4d8805a2dd9ac002208000bf08003c7077611005ac6f15c00080b28f4000408077e900414c801e073f680018410178005aaec8040032080146b0014c0800c02bb380018080023b008338802e080694300111c802c04ec2c002808016f7029184802608013f9004468800a0b1b04001a0800b5d0fbf208028080485501eb70803e080067900466480a2157f10042a70418403840801cf30282fc80f008000a70204b48018080148d038f1c8042,
  0x1e36a000600589a000360804b4302944c80a816d474016c07db1401226cbe2800f429e3e001da0800b51003a14801e146070001a0800f6b027c74801e08010af019e4080404ff2c00056080011b07c65480900e401400420ad69000b808026690372008354844398001a0816a2d001aa4804608000890a50788032206b24002acb2d60004ec84cf400823e2740000e8c24ec003a28c6b0003808037f701abc080240813a69000538803c080016102d0808040083af6d0006008084081067500025882122fadb400280b88e400080800e2f0012948004080010f13493480240820a1900018c808408004eb06ffcc809606aef004a40442980038080040f02a898809c08000df040100800c0809b9f0007e8814a080550d00091c801610810800140802fdb000800801208037f100892c80420808dd90008c8803c0806f17002f6080e20800ab5001b9c8102,
  0x8005570052cc83c60801aff020590805e08000e5080013701a40d003c080083f011004800208014e71063588058080396b049668801201a1e40012080ce650002a0805a29f2ec00064d2620000808143450001d080880801357004e008048081205b000ff0804422cd98001008086c5000fd8800805fd68000c06e7a0004c088e7800120804339006084800c080035b0800425004a4d0048080044901cf2c803008006bb00bbbc801e08055b7000d2080480e463000240951d0b00001880900808f1d000b288026749bcc00f408010c1006b6480aab5532000100b3100005a08099cd005d0c800c08509d70001bc804201a7900054080b91d001728803c21d7100092064e140154640a34036c08000fb5e5edcc1fe0801ebb02f370806c08007f70035b88024031e300074080a4d50001888010080015b031f38801e7f0c74000e032bf0003a864dd4003e0261800024080014b00e1c8800c,
  0x8001c90800295025069010425eec001060d30ec005a081aef300030083140803eef004fe8802a080089b001dbc80061fe7a800725b373c0046080224b003678808c08007eb209410803c08001eb0800347030539004c081fc990001e0807a08047e100e464800a08395e3000048806e082ef0300016c801c082750f000b7c80f0080037701e5dc81943014bc002e02d5a0005c0800955001c888214dabf800090080220f029ee0802019fbe0001ccc80b801220809fc7005c0c8078217fac02342475f4003a0804bf70041288012080375d002694802408a4023000054801406b6a4002201c800005608719ff0000c480ba138da0030408001a5041868800c080035f0158408038283930002808000b3087f00800c0bca18004202675400480800bdd05841c805c3677cc0028ac5744000608004c700e6408002032d5c003a08000831df5988038362668030016a078001e,
  0x80127100bc7c833008092d5001a1c81200801d2301f88480388f4b6c0022030678003c08000591ea3808048080a00d000630801e01edec0006348528002053bf78001e6da33c0042080463901dbb8800c08000d350fb908030080033b0bc4b08024080432501973880220800b5d0dbcb4805424053400200834c2b000074804c0806553006054802c08051e3000524808ac4413800ac080ace70004e0823a04ad3c015c08130e1003f9c8008080296f0012d4813e3bd27800b408008e902674081da08002e300c33481b608039a701dce0803c08016e501100880184397c80004078750002c38c03800702b8f48006208006fb00d514801c080023300aadc8078080067f00920480720800c5f0200b880b4100000b100000d781801406e283f64001c24ea9c004e0800133324e7080da1201640022080da05003e28809e04a0ec00040804603003a148036080becf00082881d608011c31d74cc809a,
  0x51f9e400380802527067994855e22cbb001da08009f502260c803c081e83f00007c80541f492c001c080022d0882848002080036d19826080120e0e840016262a70001e080177b0010d4802403e9c400140806c5b0022f480401977840006080004308000a32855e900a209810c00360833233000378800e08004cd03577480100802605005f7c8042080ada10041288090080da0b000c788042080025f40e264803c0800fa75d0f848116099f051000020802e080637100066c80541803cc03120807a93002ef88240080011b01204883600d2d08000e0800de700925c80040800065298ddc805a32e4a000320275b400120803a2b000988801c080011908002410232e1002a08034d303000c808c08007db027de4802a0dc2e0003008012cd15cac080120a4b940004b54634003008003057e18b4800804eb4400d80802b4f002fec8012055a300030080142f007b708148021ea0044621869c00c4,
  0x8003590a370880480821f71000ec8802408000b50c32308046037f14005a02cd30001e81dd64009808013910c1004801c0806bdb001eb4808c049444003608004cd008f188010358428002c0816d530024708028d2e160001a13b3ac001e4ca090012008047cb00043083580800b3f1c91408006080089f00ce04804408005cb00a54c804016dfac003c01eef4001e04633800500dc3d8000649590400160801543257a608072080d415000174804228d868022a08000c1564fbc818008029110c109c80360800e59194ed88102081b99b000244816c08051a701a2ec8012150a380024022b30001a188434009a0800cb97dd468800602e944009c0800071022d94804e08018df006ee8800201b224001e062458000c0800d790040d0802408c1c80042037f6c0022041580001a08021f50bd26c80e4080177700b8848208362124000c,
  0x833b930003e48060080283d0007ec80380807ba9007864800c08105e900352481a4b30624002a08053ab009d8880c40800a7b1906e0800e0c4e951000004809404fbe400a8080630d00ec0481620b20c800ce0801d3f006a7c80a00800337006c84800c08004ff004bcc8006080071303565880b016c0a80010076ea8002c080011b09a370801808002f500b600803c09de033000008832e080690d0034a4800608cd8b900006080480f6810000e561cdc007e080003d0546c880820800de504a754802617dad8000610073c00280c756c003608001619388e084b008000a309a200800c9771d800140fcbc0003c080166d1e8638814e0800bcb6a2c54809c01c7dc0044080265301471480060800fd901cc6080421f1abc00286041f4000808010690057ec80a604dbb002180800043080004956e281009609795e50000148058080038b00b22c809003fd5c00020803347001280800a52d04c0062,
  0x8011e71218f880043c6d20005a080a26b0001bc804203f408002616b11c000c1b62140082060cc0004a0818fc10001fc806c08003ad0160f483540899ef9000034836608007c32785a083300800d69001b80801808328b500077080041738c80024065d00002c08016af0013e8803408000f1102fc0804e0804de10166ec80060803d1901ed088014080052702e5d0802e1a9e74000c21bbd4001e08000710800083826bc10078447330003c0801d53002448800206b4bc0028080062f143b2c802c0800151080045d0257fd000c080010f03ee0480220833aff00057080063f249c005008008210087648046080015b381198811a08002bd00660c845e080101f070828804008078790002e88042033e640072080df1300084080420805bc901e744800e08074b701ada080ba1b484c01200b1994000403f5f400205002cc005e1206a800600801f49011838801a0800dc700436c80540800f290278a48040,
  0x504e400ec22135c0028080062b0a7b5c80e4080e3570001d48018065724000c080121f0010bc801a08009d9003d90801612f84c00ec04f88c00240801da500d86480580800161097c14817010f5f40034096ce7100002480986002a4001c080694f0002f4800c918d14000808012cd05ad5480460868b0002414e5180128407d28030c080012500ce2080f60800e1d002f6c80160857b7b0000a8801e05a48c005608023290225e08016080004f08002a51c4455001e01a74800142c3530000a080227f00c774806c080029528136480e60801ab10352e8824408048790047d080780884635000060805c0802add018038801609a3f7700000c80260800035046cd080480802f7d002c20804e080028dd94fa4807c031cec001245aae8023008010e736c848800a044b2c005a1e174000420800269028e6c800e0e13a0006ac346ec007e19fef0004208013d924129c8032,
  0x2e71c00006080258d032cac800608019b11e6258803808049630003e8800c0801b411236e08048095b700010081222f000e1081b8080009d069a0080120800fd1001a2480c0080127110886c800a08062db001338803e081021700010c8024281adc0334082b501000054802a08016970630d88012085a97d000264800208029870143208036055edc00780b4afc000450ea7c000ca71174004821696c01920805bfd000510802c08073e50004288018c0a718007e0800a6f6429dc815419c10401da080086902583080c8080044f004a0080a84bb590000a3a4ea40036080060d0064b08018080103f04e000801a08001f306524c8064080009d0194ac800e01fd6800b408007cd335780800a0802a1d02e9d4802005740400300801357001b2c8358084630d00017480aa0802947038ff8804202c18c007803a1ec019803781400840bdc2c0036080293f03451080040a12680006,
  0x87f00100005c80781035ac00400800aa900c99c805c080049d53159c8052080007f08004a9021d99001e45183c0020082e7350009648022080c2b3000858800239180400280802d7100be8c82ca0331200006083874008a0801f9d1428c08014036d1800fa04fdc40092031c0000f408008c30019f880a4065fb001d20800c310405e4807408002ef00a66480240802d61001cfc801c08793c004208002f53f21c0802c080015b049748801e0800e270015c4802a1854e8003a0802b69005fac80b60801b59003ef8805208024fb001014801208026c906a950803204a2cc00281a6db4003e085bad7000080806008000a303154080c416d53801a0cf1d180064249a50005a0cabfc019252d958000208059f3006f4480b40817b91000134803c02c0a4008a2f0ba0001e0804fa900079c806414d75c00f85d19340322032dd800a24b71c40012,
  0x8016f703d6788034080020b028230804a080b0cb0003a480060855559000050800c0fb85800580804e7901510880d44e7480002411dc88000608094b500099480541adc3400ba08075890105b080d808023b10121608018080a141002930802e0801a2d00e9ac801e08006830353b8800e091f5bb000044807c080574d00033c805608443150003c88046064c7402240817b85000d9c805a0801c4f02761081480806a9101dc40814c0801421000b9880f0080c0b50037d8813c1f2c9001a0323fb0000a080afbb0064ec80420c7c68003008006b90514688024080588d0010b0803625715400720800d87022e00809e081851b00265c803608005770085a8803c0a7860001c0800ac151fe58802608006ad0119a480301489840066089cb0000a080db9100030c803c01f554003007a424031a0800a81362a5080ee08001cf01631480aa102f20002a08008ad009afc81d8080055101c77c80f60801e4f01a6d0800e,
  0x8037c906ad8880aa060ff400dc089904000208003fb1a4038802e083188900072c8002080444b03a3b8800a0801997022074802a081de81000510801a0802467080434800a13a478000e1032d4001608001af3cb700801408008cb0044d8802208024cb0ae6fc804a0800fd302f2008034080040f7efbb88044080390100077081960800cf100318c814460764400080804dfb011f6c804674d2400050490ca0007001e54004a40f17e8007a08187c900055c8034617784002c0c43e6f00000481120808ba300dce0808403901800900f0978001e0bb554001a262c180096080038f080062f006c1d00245849a4001c0f870c006e080071303f100805a080164f218e7c807204f8b8000c080d6430004908082080105100101480e00838edf0004b4806608026dd008fc08124052308010e08002dd13bc9c80960abf3004ce1a6e4400600816ec10001ec80603f840c000e,
  0x1fa770005808023030b44e081f80827157000150802018d690009c0815eb70000c8800a01a34c002605ad880004543450001a08008e900326c8052976a5800ae080406100e3c482a63bd690040e087d0cf00012c800801a4ac0022044d60001a7f88ec002a03ec3800640804d6b038a9080440808b0900062880429edaac002e0c0cd80014080884300f8c080587317f00020090b500058722820006e01a044003608080c90022188024080040f748cf081181ddba0003e4566a40076503fb800200801d7b021d1880660800d4f40d5f4806c18c7fc001208006fd00a0308004080477d02086880020f9ee4001804185400fa08003b300d44080200800b2306d600810808041f9002ff0801012b010000c0299880006c096240086383120008e0804d8300059482a20808f8300094083188d0e500154,
  0x82368d0006ac802e9fe5b000540d43b8003e04773400d207f648006c08084f7006fb0800a0483e4002a38245800484cefd80042080013313a3dc80fc0e4264000e01b7400004080393d0484988050080735b0173a8803c3f18a00034216a3800c00800bcb04b108800866a468004eb2b29c0028080038f0bd95480c01bc45c004e08000e508003a105bb61003808005fb0047508018080089f001e8080480812b9900019080305aa07000240801ab9001a48803a08001b7171534801a08006230135e081180805a1f007590802c01aeb8001e30d3ac00700c8874000e0583a004aa0828d8d00012482a408109330018e480322755a0004808000b309c4f080167ca874009c02f49c000e951c7000280803413026b808002080913d00095c8060a4ae0c000a08005c95f75588018103668000619547400120807b71006768805c,
  0x7147e40162043ad800485260e800165de4fc00060801e9500a92080060804a410062dc80420ccab0005a080224f02db04801872a494007e0800cf101a31080fe0af7d403346913a400060802e930038408086138974007e2f2cb8001608001a500a74c80606746c4000ea832b0001e080049301bdcc80160e0658006203cc7400644280ac024e0803383009ee0819c03f19800b00800293015608805401d6e0001e5f932c00040a33d8f00000c800e080156732f08080120800223135b3c808203b0880030080146b0033a88156080028322257c800c08026dd000ad480068b09f80174080006508000b303ffc100ae08023e3094d4c81be080017f041938800a0ab57c008008018df0016cc8018080d6e1000cd4807e26f4680160080008b026c28806c0802add001cb083ce0800af1002bf480300800d796d315c804008001a501a36480620801d09004b108042,
  0x807bc700b1e480542862b4001408115550000d483ac08621400080fa73c00dc8a72cc00080803a31000ab4802a0811b630016b880160ab95400d22bb2e8006208098c900031c800c09d7a40046080f23b0005d081160802c090005cc805804338c002a080149f0534008006080c575001d94800e0228b80034136770000e08994e70000bc805a043ca0004c1115280030080061729284880620373fc00e406a12c018a0812275000648807434cae001fe080a00d00074c808409e1ec007808000c70800119041295001c080097701c8e4801e08000c1014628811c09d880016e01fe9401fe08e27c300005880161895340012044a18002a08005ad011814803c08009430053ac805408025b1001b3c80363cb0580038c36c380024080088301b9408004080010f0f72a8803c08023c500c2408030080889300252080140cfe080048024c3801fe,
  0x2ce05800342c8f80002a03183c001a41928800340801b830487b0804403a9780114080611b011560833a08054c500290481ce039ff002cc1b8648004808084ef009088803a08003b3004104800c080269b007ddc805c47a5ec00241b3e6c002a0903e1900002880040802185018840801e0802f6f0150e48078080f781001bfc8074080002b08004630c5fe5000a0801867002b98803e2bc6fc00c60805db90122f0800c0800727032ea880480809f230092c880040800d8d0787e080320800c0700551c822608a00f1000030801e08049ab0032f48132080433900dfb080ce28661c01ba189a80026005a8c00166080b659001b24804a080e35f0001a0806636e57c00040800565002bbc809208003370138e8805a08019810011b480280805b970169ec800e0436a8000601b2a40046080368f009db08008064ca000640955d8500001880381aa4e8016008000ad01ed98827098e1b80006,
  0x802ea5025ef4800c080058f025d9c802a080060d03a4c080120802947000c4c805a2de108002a16a324006c582f4400120804b430060b88064233430000c01f2d8000801eed80016080806501704c8008119374000a03559800c8985aa80004134940000802461000460aacf7f00000c801410be6c0042343b38000437adf00014080891b010708802e08060bf0034148050277b8c033406f204038615b3c8001237a7a4000408041cb01382480080f60a40018087880b00016c804c34416c00200b8e64008e0800745076ff8801a24f43c01d808036d106623480f25087b0001c1990680012080026517efbc803e08011f503065880ba99b9bc000a0d18b000660800a619563ac806c03390c002a08035090181c8800e2fff3c004e7b7b20000602f4dc005204ba500044,
  0x800e9b069fd080d001d6d0002a0d155c00560370f000220d161c010208017f501d74880080868a130000288198086bdd30000b881da0807ebb001034825608016c30301388194080103f000f20809608005575bdc9c804608006f10089288012c1d93400322a5c20001203b5c40028917f1c005a55ac5800120564e4001e2f1a680006080c173000204802608000c7014740801e0b1a6400de0800ffb120308819808036bb077798808a0a95c400280800bfb0274d480688e1edc016c08004d508616c800618eb80000608127a300021c800256d0d00028133fe0002a2e27ec01c20805f7700e7d8806c08702b30001508038080badd001c00804808761cb000050801e021584000c0811197002ccc80420a2b5ad00000880160800b15a78884806602cbe004620ccb4c0132a194d800aa08001f70bcc148016caafe8001408aeb00012,
  0x27779001c808000c10402a08054118a1800780222980010080040740ae08804e089626b000054807a0800c890eb9e880061572dc0028019bcc0012020598000c01e000001208022310fe87480201c2adc00a80cdc25d000004806615ce80000a0802b3d00a17c8050180344003405e1f4002a08001a30800257022771029a08002596a2534804a709d48000408000293bba40800208167cf00049c80768d59700072080011b0601ec80420801877003708818008002a524c97884e008007131119a8800808309a90002c8807c0804f9101f32080125a6edc002c080f8b70027a48012080aa7100298080061832b40016080142f0615a88020928fa800122000007487574808a08015bb00779080062c30740202080023b080037300a2c1012207b514004c0803c6b02a5f4800819621c001207c8d0001c08002e3007c088002080114706aff4800c081c48d0003648046c330300020,
  0x81c4150008dc8038080266904162c800a70177800680b7e7800043faa1000140448e8004c080378d001cb0804e08055b70005ac80020be810001e0805c1d000a948046085a27500004881f42b9880003c22b4a800ea08143c900056c80b408002832ca8ec80040800c2f013d4c80060801a4d05e818802a020364006c091f0ab00002480ec0800e7d003d94807608019451579c88174080177b002ca08038d059d0005a0869cc70001cc841827ee8c000c080005310edd48008044c540024149584006a02e068002008000c70581788034103da0006008002c502fb20810206bc3400561f2bf00096027494005404af14000408006d33e7a8c8056431ee8005e176ab401506d2a7400a40224ec006408059ff00564c80024790d800180815a5b001078807e0fd50403160559e0004e471e4c002008001e7da224c82ca,
  0x9c42c00383a25fc00788d3c8c003404a574019a080089f0de350805a0804b650009c480400801d7506d9bc8026080b3090003108066b899cc001e08076df0046d8828e0ba55c001609ee80002c080112d001318802e080504503a3a4804a080179b00470880220800139022f448002080010d23e15080580802ea501224080501538e0000ca2a468000408da8000b40800493003bb8828a665c8c005837f77c02ea08001e700ce80807e0cc74c0006080017f009a888022080042d011334801a0800011bd1000801628cf140024034e9c003c080827b0001d480740827ba700019480dc5471f4001208013d900153080240ca15800060801ddb00e4cc80060801567094c50800e52039c003a0800259010e6080f8b7949002ce127ddc000c080033708003f1008125003e083e44900044080101232a000201208e001f2100001399db64806a080092b003b28801e,
  0x1d2cdc00723b491000a8cfa58003cc14c438005ac00434004c0801471215ae4804808000e9171ccc803c08016cf02e64480c80800c89015a0480225e17c000c20802b7b01ccc482b83329a4004e08002d7007bd0801c08000e50151f8800c057960007ecc99cc002c7be944002e60bc70005409b8c8013e33fb1c001e0803bd7001770800c0807c070001f8802a08000b31081448030087621d00006c8042022f80000e04e5a40042096760002a0800241013bdc804e0456b000c0082e795000910807c080025f03e38882d60aff14028826e4940020080013d022de4801c0800779368bec803e080326b02a6988052084d519000144800608054530012a8801a0808d0d00334c803657ca58007e38e78400724deb98008808009f506d968800808011590024588024042550001e0976e8d00001c804808e48f3000014825008000e50535ec803c,
  0x85462b0001d4801e083350b000060804e080ea890004ec802c68c8cc009603f40000d8080085300a370806408009fd0026e8804e090894100005480720af698003c080297506d53081b00801741001bf080d805c580022a5cf83400e20802a6b000bb8800e30b4f4019e080475100643080102bcd10001e0800bdd032f7c806e080cf6500518880240824ae7000550802a088f35100004c806a04d838001e080413f0004a4803e080033d21ad90801e097504005a0800fa310edc081fe0432c400a014f604001e021228002a1eca5c0008080214f000c94805a08032a7000b90801629bb6c00620800209131b4080640a66080206c178b400fa0803d9d00718881f81b655800b43886200008080103d44a250801808001b102d1a0807e0800c3123dc148046080096b017b388012108b4c0018080092f010e5480020800293174b00804008b980008c08026ad04ea28805a,
  0x80f0a30004688086039d840042081d07b000088802e53a81c003655e9f00068080003b23a080808e0800ffb020124813204650001f208001cf00a43482f419b96c005614ef88004608048790005648020a208e4006606e630001e0b94f670000048028080032b9b7a8c81bc0808b2100071480480d4454001e15fea0002a08007db02856c80620802fab002648800c04a5d0008a53e5bc00300815c8b001c3c802403ce5c00880800c5b0097a480360924d4d0000188032035dbc002e89a0a800080806c670059f88054923fc0003c0816f9f000b98801c10059000a4460a980024080017b08001c9028a0100364603c40078085f3d100004c80909f93ac012c0d015c0186080823100766081da0800edb0c9d7c801c081a42b000a148018080008902979c803079ba8c000c11049c00ce08000fb043df0801e0800d550061e4803608085b7000b488076,
  0x2351b0002239f714007e0c6c9001bc08008bf01537880c25094ec001e1dfdc800341f3e9000320cd81c005a08021dd00ace8802402e6300130030c3000ec0199880436080050b14028c807a0809d15001928801e0805a6700080c8018080235103b00c803a542418007a30e5840010032a3c008612b878004c080002f394680801e05b5cc004a0806b2d01235081269573dc00240801f0d0db28c80a8035f54002e0800b6f17973080180800cbb0087c080060801afb2044bc80fc04b30c00f002790c0230080289f0369ac8388080312d037f74800e0a4870002e08024170674348014080060d015fd4804203dfb80034076920001e38dabc004808210c700008481021db71000d4c4e818001209a874001c041b2c000c0800959302e44804408001cd00d91c801e08002e3006950812a084d3f3000084805a,
  0x80003b080044903c835000e032138012a08001cd3a01f4801e3a8e58001e1bef94003e0618100064080d8d700436880e0909bc8001637c5e400bc695054015403dfbc004202e4b8018c080170f006ea0800c080013d02254880620ccb3c001208d2bb1000020805201ee4c0044080028309205c80220805e7301fcb080bc07c94801260809497000b7480f60806a0700adc080de08004fd72d08480c60800bf5001d3880820aff8c003e080042503296880ba0804ded02384c80ca085965d0000f0800c0cbcb80042aa4f84002a2bea80008a08fbe3d000024802401b654004a0805e9f0067f080180801da703b3e0814808030bf05a0f080a2080100f025014812808016db001244802a0876b80070082204f0000a882a00800065080036d0f8ec900740800c611a46e0802205a39c003805088400400801a231d3bec806e19f2b000040801eef0358c8808489d3c00068,
  0x80006508001191a853d0020047aa400c03d2064023a080062b00400082ec0802231001c9880660800b7b004fd4c02a3fb2c8003c0800223080038b00c6910012ae1d7c00300801c45007b8480440800107080025f0c4d85002408033c10009dc803c08062210038b4802402b96c0046087532b0000f0811a07c65c03120800a210e383880b411025000542c0148003e1d012c00423b4368000a080032b00b7fc803c08002dd014d0c8002083a7c500008880160805bf1000e3480260817d2f000580802a2634940004058d340038a5ab14010010979400e00292c4004221f9d0031e29279c01142a6574003c060fdc0010023e7400480801025008cc480500800905009094800a0849e4700009080142653a8003001ecf80036224aa4011251793802c613bf94004c1328f400080819dd70003ec800a08244f30005d08012023f64003c,
  0x800ad900501080061a1f540006250d28008c0800a6306e6e0810e0988f63000014800c1134dc0058187fa4013e080080f005e8081fa45d054002e4661d0001889e200001a0801a7b0a9f9c8064080287503b31c80d40ba2a400e803aefc00ba108a38004e24326400140801ce1016b1c802402302c0018080005909c8bc804c08000e50198cc801a48ebd0001c02dee80222080007f052c2c817c080170f002f9c80068574b0002808018eb028140802a05f19c004408001eb00cbfc8046080b387003138806208008510ef86480662069a80192157ec401de0800305008e0880442442e0011e0800b57131bd480320802c3900b0c0808a08003d740cd8c8046082ae11000120801208013ed31374c800e0eb3a0004208638ff0001cc828c08009c700711c809e30de28001638ec2c0030490aac0054ca1ae4000e2dafa80082,
  0x5317c00641e3dec002430678c005a0dd44800140752900040080129700b7308080935b7000fa4ae05c02dc050de4000208015f72e93408036080108700998c800c0ba73400122667f80036a0703c00de080321d0005b080a8082960b0000e0800a0197f40006080004f080010104680100720800c9d00150c80b0bcf654001e080ea71000380800608005db01f79c802e28c968005c0890ad900002083ee080046902a48c80360800337afb7f880262d78640076bd0ae0006e080105141703480420800b03003580805e08024af00093c80240800b9b1d62ec80060800923001950817a080022302fe8c827270f26800428b2f7c0052080187f005070809e0803f7d04f31c801808363370003dc80940817131000bdc804427a894007c5a8b14000e08000350628c0800c0801ec100c7d8801e0e1c1c002803fb4c005c712bd40046080201b0076388024,
  0x8018d700495480103e7e64002c0800b8d05acac805e080036d27ed30801e04d7fc02ba06af4001241ec31800500c9188000c9f1cc0005e0891d9f0000fc80489278f4003203eb7000ca08005290cfdec838a0806f9d000d08800c0197d0006630813c006c08404170004748026080115f0036a080041be808005a0801f1b01dc9480261088f8000c08001b749aec0801e0841af100010c804608006a102c6888030108498009829be88001e0804087003ddc8042080035906cec880220803bd10047ac8074081e31d00061c82e808b8c5d0000748160080048ba6cb3c804a080032b0c96e88028030df8003c080059f1c2c90803c0807f63005928802c080d94300034080060f1634006a08035710332a0801408216490009c880100806629002f58806e0c5cec00520315a8005c08010bb007fa08040031020009802ebd00094024138030c0800c61629010804a,
  0x76640002a08005cf81c9348010080e7fb0021848002080ede3006188801c0fa7d0000e2dc5ec0082040ef00014080e1350019a880180801b0500a5e8806a74ebb4003208000497d76a08028088d541000030801e080008904926c803c01c20c014a0742f8000608026270a071c800e080155f0075e0807802969000220263640032b9be6800ca08017090c3b7c8062075f50076e113a1400120d4bd0004c081dc1b0001388024215610001808001bb016020804e080079f00a434804208000d308000e90183010006179cac0032094550005808139db0003608002cdb3bc002460ad240016081d923000738804246f4f400749004040036080092b002ef080100a83f0007408047b1008728801606774c001ab13c68002208004490a74fc800c261c24005a080b69b001e1880d80805d170255a88032021214001c0800f31006a148014,
  0x8377090001a0803008001fd00f9808016081823500213c8006299028001245ac5c000e0808f590007d8801e08025cd009c1c804c42818400c02aa56c007a083b359000040801c080794b002508808008091f10040488018120fb8008808004c100454882f0d0d1580154080305500a8c0804a08000e96624648082867be8022422d5a00276080036d00d48c803c869f44001e0800f4f003a40800608010250033c4801608001854f09988030b0491800560807e05002e6480b2047898002a080634100033c80780801f9d00d0ec8006080006b0800151033c49000c073170002aa080cc005408005b346461c801408054df004f648006080908b0008008012803584005205bc08001a081a28100067c814816863c00b0b9c024003a080246701db20806636c1ec01aa08002ef02508081020800b510048fc85b80800cf70e2d34802608016cf001cc0803c0c13b8004e0809a13001dd48036,
  0x6aac000010080b4c7002220800c01aec8002a1337f4001a636040000a08018df00bdcc8038084a240028080341b0228cc801877df3c00380803cf7001d6c80600802c9301a46480120801efd14f878800a082cf9300009c801e08031f7008bc8806e49d434004808000bf34b85480b80800b030018cc802408a0a5100003c82c40aa2d402160803fbf003e40807a080314b00a36c83460801bd11452c08038080010f080033b014dd1017e08005db014b2c801e08029ab000bb8801208005032b0b54800208002d70200308030080460901399080364504040052707700001408198830007288076273dbc0008c465bc004008003c703c504801408093d7000d9c80060807b2b00f898800c0c2ed000c008157a9000e30804c0801b4700679884c40800277016030818a0859ff90002dc80ea08058970096d8806e0805827000e0c806a045e2801040800a610600b08036080319100052c802a72f79000120223dc0006,
  0x872ea100012c80de06c288003803dc88000408058ff001bc08008186af00022030d5c0006080001708000df21d0e100081fc730000a0276fc000e0806929003560808a1438f4007c04341c02400ccdbc003c081c343001a7c844c0f59740058049314002a10000075ffa0080140807b350110088036081af9b0003bc805e04a670001a08b0b40072478c28009a08003350800443008f6500a8080030103d374800e0806caf00e5e88012031804005a08001c92130208034185fb800120800e09003bdc802618855800340251a0009c5643d80014217180004208011590c3fbc800a02bfc8001a4b7774003008001cd1267848028080129700852c80380eee4c00647917e400b0080001f09fca482d008031db00ace480be04137002520801931179fdc844004d6a4004809d7d400240d3a54001c080014bd919ac800e,
  0x803af3000f1c803a080031316c03880301ac9b8002010001cd07faa880900800cfb03ad48801e0b7a7c001c203d240024080101f08f964804808000c5080023903e5bd002a267b28001e0803b3902c3c480660810b550008a080080817843000130801608017b900123c8044083307d00038c800c08065a50008b4806038f5540004080808d01734c801a0803f6701ae788028080009d29911880800801bef0d1d388070a79dd8007aa5469c001c080006108002f503bde500f00805921000ec4807a159cc8001c080010112d860804e0801ddb00ab84807849026c003608006f70032b8824e0815f6b0000a48006819380039c080518f00063880420800c2500dc9c807203c22002f408007db01ab488048048b48000a080102b31124480482cdc84001a01d110001008011a500d950803c2440f80042,
]

theorem S0 : RSFrame.seg 52065098000000 52065098998562 0x410400000110501155000114541441454410455410555555454551155555450055554450514444514554555554514555451555515555515555555555515555451551555515555555555515555555555555555555455555555555555555455555555555555555555555555455555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065097991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52065098000000 52065099000000 52065098998562 0x410400000110501155000114541441454410455410555555454551155555450055554450514444514554555554514555451555515555515555555555515555451551555515555555555515555555555555555555455555555555555555455555555555555555555555555455555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065098 * 1000000 ≤ n → n < 52065099 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065098000000 52065097991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065098 <= b) (hhi : b < 52065099) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065098 52065099 RSData.cov b hb hlo hhi
