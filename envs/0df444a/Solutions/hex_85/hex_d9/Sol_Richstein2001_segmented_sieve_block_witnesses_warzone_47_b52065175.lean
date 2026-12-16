-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065175
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:14.373231+00:00
-- url     : https://prove2.me/submissions/56578bb8-4239-4044-9425-3255866315eb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065175. Every even n in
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
  0xd9b57000020357a400b4727b1400660800a99003d48807e080ce7d00044c80120800cfb1d007880601deb98003009f058000a0fc21c000c080082702ace4803608005fb00fa20802409d331b000018806c08009e301bcc0824c0800b99011c88827e080fd850006ac822c080043f00c12c8014080035901260481120f2a1800501c26e8002a0800551011f6c80ee0c1de8000e080dd3500284c80e8080036d08006fd005e2d002608001c9035f80802408088fd007df8800c0800943a37d20800c08003cb004b08800c03ec500054080572300d088801008233ab000f18805608063c500feec8040080134f0751148012050ec800bc080005308000a796a1e10016080877f0019448014080045d04b2b48052031f0800440804903000c2080700800dcd00480080446d95280060080569b0034d8808e1000007cb594480488e0d7c000808072430005b4805408972c00060b9e880016080010d029c4c8024ce19fc162e,
  0x8184fd000348804801b22800120804541002634802a0484b0000c080daf5001f08805408068570014d08084275718000e0220fc000a264d9800428aa5fc02c65e4278004e080ac4f0010ac824a18f4380122080e4c70004b4833c086971f00022c800a08067cd0065e8801e83e50c0038089521b00001c8046053eb00006080169f00b2a48030080044f00c30c801e0821fb30000a880501079d800308333a8000a0bd81c0014080759d008c14804608005c900ee20801808145d90001508036080015d01806c800208000e91aba80805a09d8f9f0000148018080031d0800335020bb500ee055bc001c20fe37c02d808012b300292c800a0807e55014b68800e0800eb100293c80062facb0005808003a9005e2080064dfc7c001808004490070a4801e53c44801ec080006117df9083c8868b40004206f91c001cd0c0bc0038080107b00499c80102de3ac0042,
  0xcc1a4003e087636f000040815c08771670001a8808808004c7045168802a08176890000b4802008182530014fc800a08065e301f4d08012b6c39400021f8bd8004c08004ff3afdd08024097e45f0000188012ada54c009c141f0c04becab370006c0594980034086b4a700003080381779400040bef2c001400805b1f02aec0820a06fbec00b8080624101d7b480c0bc16b400c00803bf502ada480380803d6f02f8c4801034818c001a080e8bd000c58800a74b1340008300fec004c0803c8501c20c803208001b104523880124d2cdc00100813bc1000534811c1264c4001603303000080803f79003b208046083ec4500015c810ab50f00007e0894b8b00002c80e404754c036c08005e76633bc82d473fe0c00384caee40006118340001e06b9e4001e130928003a9f300c0026261d58008ab944cc008e,
  0x803599002c8c8034d161e4005404f2fc002408002770e3de4803c080f2b9000f54801e2f3e68002408162ef001fe08030080018d1e0900802a08001370289ec800c4ff884000804f5c40034340cd4008a080017b00a398802a0802b97015bf48008080089b04243c8022b78760003608046790063fc8002040510001213747400700471e4001e08006b9d449f080da080bd4f00296c80e2026ec8001808005990f9738802404284000321394a4003003740c004670bff000441bacd80016080025133803480bc0638bc0016171168007e08001e739753c80200800557003dcc8400030c2403560801c4f0135708024080386f033f9880040811a230002a08002080477d004c548048080098512713c800a080048b03700880ce0bdee09000004800406ab3c00261ae43800040800e9b03a1408030080052900c420801408034bb003808802a08008dd3cf0bc8094,
  0x1ada4021c6eca7c002a2d2600000a08013c30088d4800620d5a00012080031372543c80d2080022d0068e8803c7cb7e0002a0800c5b0bcc648050081d6f90000dc803a0948ae1000018806603780c00120808d5f0003a880500800eb100a318800a0812c6b000b6480ba235560001e03765c001a08005152e7ed08012094183b00002c8016080028d588ae0800e08002593379648054060e2c00340802e0d02619c84380800bb903e9f481520805777001960820a080004f693c8c805e08022e500b91080140844531000128800a2d087c000e0801bf7074368800c041e6001fe080cd15001054807608005c9208308802a08009070083f4806208003fd0076a0802e04731c008a0800185031f508006040e9c002408000950800871018235003c08667c0018080060d00bdfc800604b6a800080817041000508804808879250001488064082e771000300806e1795ac00960804577001bb8808a1030840618,
  0x800859074f2c800a0800107844b30804a8f91c4001005c4cc005c27d52c0016080007f08002bd0edc49001e1c2174000e01d900000431cbd8003e08081890001e4822e127120003c596db8012c08027a70311b08120795d10000a08178df0003fc8054382b0c00560801997076b388004729ae000a8bb7bb00042080028397e84c80360801069205b608024028c38001408012b3000df0806408049e501e468816e02eb2401be0800509003c50824c08002330c5e48810808065a5001c88806602a1dc0042085e0800a008cced500007880320218cc006408001e7031c2c80300801c2d00c6cc8048080040f2203bc806208016f7000f088022256a7c008402c88c000e089e1001c60999fb7000024803c63a4c400144900540034080181d001f4480120806647000f488026c382dc00360814c5f0000e080d80802947001450836a08070f90048b481e8,
  0x3312c00140821e4500016480240b1a6c001c080025f017c9480540e0eec002a0479e8004ad014a4006a049bc001ee080041900816480487bdd240018080019135f08c801c0897ae9000024807e08000430ba9308024080098925b82880260800833086b9c8070080095f0933248026051c5000240c15f80004080018d08d2a08006080050302a2948002083000500005080a008196f700195080300853483000030803c08005cb01ef4880960f042c003c08001b1080088300ae0d02f010057c012a08010f100306080f282a4ec001e28a8c00058080050b257cd08054cd8b2800d23ec97c003c0800755003fcc8014136e94004805042c0072080eab3003df0812408246a700034880f80803a27000478809c080045500c6408004432888005408010930234f08066104a5400180957f6900000c804808012bf02de4c807208592af00012080140cbc4800ae080064d41138c83cc,
  0x8000e90417f08014080a17d006148803c151c30000c01d6c800220805c6f0002ac803002a504006c06c9e400200805803002cb48034081f42f000234806803bd640204041eac00d61800900164080262900f80882040801a0312584082ce106e3c001a77f5900028221e20007406e438001c08030c7024c00800c0806b8701597880aa06557c005815a53c0068080071f02a2e4801c08014e73551c4803c08cc940066081000700028880a8080048b14dd68807809a12800988403e8001008009eb047f8880b66e80840070081f7c9000234801208013f309c4c8804a0823dcb00007480a816981c01a4080457d008594812a080cd3d000438801e06f05400620800dbd0942088022080041b024d5c806c0801709000ec4802601ef70006a25319406441ead540028088972300009c802a22a790002c0807db70003088030080bd9d005ff88016,
  0x80445900206480b030b84c00340800cbb468bc4803208033410039d0803402905800960805035003b7c8008080625100067c8034094d58700000c800c080040f007be4806c0431f4003e08002ab01913880420218a400ccc7a3d403ca02f3580042029f7c015e03aef80292050cc40122061a6000061dec7c0064080348b0010bc802c39b74c00280818c400060800f4f01f728801a0dd2340084082e1bf000b5c8042080393d02b64880360802b3f000f94800a05fda800385793e8007008012b310993880121c5b04007e16eac8001408f140002e08001af02bfd480ea0800f5b032bb08164080063d119e28841e0800dbd0df02c826007f8f4000608e217d0000408088080a8c7000bd0818c081836d000708803e1ff92400460800f252c5950803204781c00247868cc0070080002bac2f248030080058105403c8036089c280024,
  0x32f8c003a080c1c3004050821210c75c00040807027000f8480aa0807de9000c508046080025708002e30118ed002a9bc1f0003608003d73d8bc4809008007db200694802608033fd000b1880a208024a1001754802408022e100302c8156080025f0641e0856e08634a90001a48068211d2c0054080199300095c804201f53800880417a8003c0800097064500802c080614b0066e880461073ac003608043f1000450806008050ef0003f0803c02674800500809c670002688058055ea800060802dd301991480021c8bf8001652a7e4003208021c1000d5880d2076874002a0800ce5097750801c080993b000888805631cfdc001e11d770009c09da4df00000880dc0800251024d808038080f769003430814e08003a12507dc824e8fece803ee08016eb15381c806208101bd004b0880280c4b7800023299d4000a080163d00159080208e10f00012080043f134f0c80c608007e1005ba08022,
  0x831fbd0007c880660804eb301bfe480540801a2d1e9564801a080092b5adc008036080b875003c5c80040804879004f14803c08005c90aac64802a0801e2f14dfc0805008e760000a0796bc005a0260e8000c08000e308001f3014041006c085eaff000258803c911e50002cb53738002e44361c008a0800e4b091b7880140810639002600801609c7d40002020bd0001c169068013a0258040058278934001a08004ff003640802ea9148400a431c33c009c080059f68de9c82ce01cba800420bd99c000c080002f08004d50fdc8d003c2d04740078080008308001c90438b500c603fdc801400807e9100506880ae0800df300179c80300937d890000148034080a37b0009b48062080004f08000ad3c34d1008a0504940070162f9c027ea6bc20003608237190001c4802429680400880816fd900024c809c5b31dc00322465800004080005908000c578aba90006049e6c0014,
  0x802e9701cc40804c04e138004a80ce04003a0806b050003608032080065b4c0d54802408012bf04097c808404b76c017e01b4b000080808077003160802a086f35900004c800608005a700328080042df5e8007e0814539001fd480143bde840022080984100a770800c0806c670003d880743207d00126080010101c4ec8132080c88d00032080b82a2df001fa080065500321483880ce36400ba08007d3023118801e1a4a8c0008080157f0200b480106c63240006080005308000b32f0d0100080a6c9000100811d25000150800608037f307155c8012080001d08bda08014067dc80072082e3c100046480fad5d9200128080a3fd0020f080100800fb305f7f0804a08106c9001924802a0cd52800300782d8003408093e5002580804e084749d00045c80060b30e800740c87d0000a0801c3300eb14806608005d136465080b01d66b0001808002e3044c80856a16da2c0082,
  0x8382db0006f080380802ed3000f808016026cdc00a2031d10018e15e10400406713ac006806a8bc00c0081cc31001c8480120800c070187008066080066500b0a4808a080377f00692081120800be10016748062080194916a698800c0885d69000020800a188604000c08119ed0045548006342a38005a08038c902eeb48096080bbcf0038b882101b4cc800cc093b161000030805c0d277800a80c0b3800700803119000b88816e08536b700003c800e08015491faf5080249118d8002808016f9005d488032080a0b5000244830002266c00a00bf3f4001808217c100096c80500397e4001e055d78006a0800ce300906c80d4080025900701c8046080281b017ca0800e08004a3004ea480a80800685004a44809608004e125913880100800cf10368b880389a7678007c293400014a0805083007d7c814408629f50000cc821c79260c00140800dc700122c80420800cb901c6008060,
  0x800d79063c6080780803ee7000390801e080bc33000624802a0801fa5011fa0801408000b5022cd880d808000d3098af8829403c460010808023090006b081c28fac5c000408004a9006ad4801e080017f4ee9e88024787d40012003cc00002a01fd04030802f7c400845c248c000c08000e308005570387650040083aa0300006c800604197000120953ec300000c8006027e40000c080015103577880200806aa300a7c8802e0e4894002a3ff4f8000c081962b000660800c4be05800b4bcb32000060230dc0030094856500000c801441ec84002808002570197348002064208003a0809ca300114c8002080009701964080340805fc50020e880600e31a8000618960c0012080113900e838802a0801f0d014544803808d64401180f549c021e080139322e0f8821c36fd00003408086a500559880ce4e6f7400585115cc000608150f70000c080a8,
  0x1222e80036080195b0025dc83044b3d2c01b03558b40092080017f0929208082a653e40068080004708006bb05bab500c6080004f080062303f701018a41b92c026a0241c8009808003130afee88064080013304f9e0801408092d500563880100800d6943a7d8803249eb5c00300800dd500a1e48006080085f0297b8801c0800265008e508042084992500039c800208036110330b880b2080c2b300048c800608325810003a8806808114dd0007b8803c0520f0004608001b105f2d480d20e72a0002c0ba96801b0920f9801840800377012ae08032082e8070006d48016080015b080022303747101580507e000dc035e98016a080046900cbfc82140800407088b9c80aa080178d0009b8804e0800fe905debc800a080036d0090d88032080243d00071c80646fdb3c000e08001e732a8e0807243ae640042067c1800280806ac9008b98801e0800097060c6c801a080002b0ef4e8801c080132d0012008032b58acc005e,
  0x3a0b0001a08001f708002b30289cd00488a68bc000c05956c002e0807a4b007638802a0802f830068c4807ad5823000a00811d3b000570800c1593180042080042500fb0480a8084f80b00005480023e0c6000d218da6c01ae08000df08000e9037e61001229ba04000e450b600042151a9c000c1c9ef400d2080009502c420813e123e4400280803143005b14800208001bb2147b0802802fd00003605988c004e08cdd800e6a24eac05e602ad20007e08005ad29d50480500801d531577e4805495138c001608000ef7d8d70801403f218001e1c6a54001e2cb9d0005408001378476d88046118e5400727480680012080012508001cd0615e5005c08038d5031364803008005cf02fc74800a080013308004c100c0a900aa305084000a10000131cea8080ea0205a40032d56f68001808b54b3000038804202527c001024e49c000e,
  0xbd9e6700000480760aefd8003e0b7cd4001e0803413020770806409097090000188038745148001820c9680010075948006803735800240812ddf003970800c082bc75000898808a037024001807e2a4001e0381e8001e080e33b000efc802a08077e101017880043693c0002a080021d019104800801979c001e0bbbe00070080205f00ec4080c80a75d00046431034011608001cf01d57883b8080e1290029b881e830d088000a080504500072c801e080da7d0004f8803e0816b8300125c806c08011ef0025f4800408022910008c4800699ae00002a08025bd0c46448032037168001c08003fb00d2308164080314500062880f41b70e000ce0315a4001c062394003009755400080f5f84005208129fb0018d880aa11240c000c02005400100bd8ac00020801c811cb718805e08007790086648026080042d34022085c8,
  0x8016f900141c806c0800373d9c53c801229be18002044e168004c08050290041d0802c06525800a05f6d7800b00808e15001288805e031d040026080705700a37080e44faea8002a36976400640b8ca4002c080b069001fdc80f6d72e6801240803463034a4082880800e4b007cb08018036300007e080017f0800427024c0d001e086e9f3000078803208059ff004f24801608018d7002e98801a0423dc00de080013701218882b61188b4015e08030bf01d120800abcefec001408085ff0084648028080082931a6ac800e080232700fec8800602818c0010080cf07006a2c80020818a910008f880060800cf102adf48118100001f8f6f9480500803e630010c48114075f64001e01af980004527d00002c0832b0d0000f8800c01ba100028080002f080010f06e1c1004e0800dff036cfc801e081fba10000d8818c0eb95003ea891da402b208001c943de3880c0377bc80032,
  0x80177b0050b0802808005a700a440800e049754006a08001d300c090807408065e30005c880180800a63001868803004a888005a0800ac116ae3c80580804165047acc81b808001a508005ad01480d068a0800cf70da3b0801c08018b3008fb8803807c04800c0080009d080018d077b79001608003b3014c4c801a11c3c800401b3a38005a34d9ac00aa173f60006c082153500011880700727980002285664001008003c7006c848018080029308003ad013df5002c12bb34001e080745d01b7c080461fcb8400240809053000c3c802c0800101024b3c8034080137b00279c80140800251021d7c80040807d03000354804a080017f3b50b8808e07ba5c00480e47a4000608007550133b080d2d2bcc4003c33863402ea08017330040c082da16941c021813cf040012080025702f4e8806608003b9003dcc801e0804f49000550802808016cf005be0801808020a1046ad08042080035f33624c802a045a68002a,
  0x808a770035bc800c0800373025514800602cb00003c0800dbd00692880e80800a39099eb8807a1168b40064080a60d004d7c80c60800b150076b082e23e1e9400fc29397c01d4080077300378c831804479c00260fc8f0005a148cb40096935f300028080050301f0e0809e080658f00e39c8018022bec001e08008ad035ee8804808006fd008df8801290aeec004208001d312da80800a2c024400240800e17364f4480060800c2f4a29c88032cffcc4001e08008e9005528804008034c9000dc8804a1536c40042d89b600046088c35100005480e6362ff8000a556e2401ee080285b005f0881ae080450500ba8481a4515b7404a60b66d8005208037f100819c8026249908000432b350001214da5c001e09c630001808008a579236080180800907022590800208004ff540efc8012080156b04c118801806adf800660800f4d2f7b84801e,
  0x1991000541f59b801a8da3bc8014c01ea00005e0201cc003003e6f4005c294f44004c08b4ac000e206a280130080279d06d4b8800244d07c00b86c3d5c006e0800b7b0024f88180073ee8000409d7400012080061701467c804a08009ef2d2cc8806c08010bb00f3b081325879d400d224c3e8004c03927000ae02edf4000601c2a800c2080048b005144800c08006d3005d5c801636db600168020a90022408188c50002088052185cdc001e58591800600d2eb80168107dd80068081fde3000148804e0853a190001cc803a01f36800360800b5d1b657c800c0f3654000602023800c2080183500b114802237722003183a5ed0000e08000fb016acc805a0b4220002408008c3059588803c08001250231e080b80328b000060807115016bfc8014080955d0004c4800c,
  0x809c6500018882ce0323ac000208017f30319188016080824f001fd4806c4fb60c00bc0eafec001608009850938408012080830b0022748026080019101c1f080420801c4503ef2480120801a05001c188010089bf8003c080013d087ab08018080298f0008a08002080011b0460fc8012080205f01026880480800977046ee8807c08002e7008130805a3ac6ec007208005277c7bc88002080e963003c44807c0800bc300513c80600800425003ce4802655bf10002a080738d0007f48012039f9800eed1de04000e066920001e08008e9160b0480f601cb880798330f28002408058c1009b008022080084100a32cc0060800397044610801408002f90963e88064032640001808099ad0003f0805a0802bcd005e1480680bc9289000004800c0276640034069edc008408124ab001f7480320459a000220802c5900054c803608013450046b08020029890009a080035f3c5f04800e0807a570077e080a8,
  0x91a88003802c27800483a30b8001e08003051628bc8036163c6000640713e8000608040b1006b94804e080005908001a50ed271003808024f502e280807608017d504620c8030507594005a08000a76de480800e01ab3c0042080b0cb0099208028080025714faf080200803eef000950815c0800fef00494882c806a81801e80fa118000a04a2a4002a4ad1b000300800d850031b080620814cc007808005cb143abc80be0800bcf1620c08036080025f0a632c81280813b6b00190c8028080e915004e9c800c819c3c003e08021c705f3e080820cf63c00bc080a897001c34802a0956b8d000010802e7e0bdc003c95ea1c005008026b30301348036080064101b430803417965800fe08045f500c58c80e22fdb880062080241905bd3c80520800139080021d02a66100ae6999b4004805fba4001808075b5003744800816ee84004c080550d0011c480b60800b23422a708354,
  0x80022d0079b8813008083330021d881f2080001d0800161d2078d007a0805aa100aca08040080071f2cc820807a0b0be4001e0801541338330802a080149f000b2482b80c15c400467bc420002a080aac500021c800c5b974c003c1cc41c002608201ad000eb080040c8868001a2115ec006408046e502b94480540844c3f0002f4805008031ff04c9348010080048b065acc808c0800b990032148028080a6cd008304803c080387d009204807a08007f70422b082c40800b510c8708800c08011c509e770802e0ce40c00ae2f8368002a08037a303ec3480ae080438b00559880e6378bcc004808085090001f4801c02bcbc0006145ff800360801d5d05a5f4800c080040920f90480200b146400760803995003a9880665f6f3400023f701800420ea31c021620cd2801306a92d8018c0205200006080344502d5dc80201bcb54001201b35000280800f5b0d0020800c,
  0x8007cf1c146080120aef840030080022dd3e2948036080568f000f30807808000430800397051f0100062560d40096080059900895880e6080d3750004c480780800cb507ecac801608001372d20a0806c081c0d5000438805007244800581d2c6800c803a178018c1d3290006a08001bb028974801e080002b08002810d890100480782100038080013303580080180199d0004e08003c70046dc802a0c9260058c08003cb008e988006a8f7ec006e08003a90375e080280800185080023b0810910014080392902cc988054080031d0397c080245ea1080018022ca8006414d18000060727d40014081267d0017b480900800a390c31e4800a0829ca1000a38803007d3e800aa080024b0207748022080016118b520805a3b3de400360803df300540080fe1d6434013202e8a0003c0800125012ff8807060853800302b186800780c8d7800186d3cc800263336dc00d2,
  0x54185400380800f4733d01c8004081164100024c80c8080f6df0003c4802a08000591ce7888016129fb400620846edf0002088004097ce000080800761194cb080586527a00068081c1d10002508040a79d900092427ea4006c0f95cc00e208010c9004a7085ac08006a303586880020800e09023cec802e10000f10b2008805c0800f293d18a0803404bf1800262600d40030065bb400241237b400900d475c00480800c7700f4c481f80e218c0010080025902952c802a174ff0000c6cfac8002cc48dc000180805d410028108042c61f3c00180729bc001208010390751e8802208378d100033c803cab962400e40807ded00600c818202767000c40800c5b030af88090080195b0247f880ae080109d2227148206080d45f0037a08018b4de70009449ccc8001a080463d0076b4813209047a1000010835a08003d108005030043b5001208024cb010c48807c,
  0x3dc38002412ba60009008001371567808008151b10011e0803b1b0004a480320de3d0001e0859cfb00016480ac080ba61000924820c08023ad0d765c80dc08023f300147c805403822c005c07f274000c10ed94001c40dd3c019e08004cd110e8082ae08022e103b6b480ae0801021002998808802fc8800c6080281f0a6efc80420800101061188800e2477e4000c06985c006c01ab4c005208007c900d3688048dae398005aab726c00025cfb100042179f440058080045d006564803e08002a103e80080c008049550005808060080246700214080ae01f17401d808634c00e4080009d11409c80da04d738003408005d5023c10801e08003731415c4805c080042710a76480780800e1d0968548168127abc02b00800f2503e4b4805c08044ab00a46c800408002bd00b2bc802c080070957691480161599480036082e1db0002c480366422a000f6,
  0x8001150e6a6c8006159348000808974350000388028080141b2c04d8805a082e8f700089480244796ac0008092da4000a080010f10d3e8801e08001a309c44480a20801459018708804e057e6400260800a851833a080521691f400140284d4005208021af002f70801a0800fa3095dbc800c080176314c3bc80e403e65c014e080090729574080184f0770003e08dbde100001481661a1f7801080b6b08006c08003775bffe080ea080003d40682480440a951c008208036b900318081ac081e76f0004d88058494808014621a24c002e0809463000c3080261338d400060801597000e0880f008000c508007f701901900040800a930021f0807a08024d701ff54800a3401e8001e0f3ffc00440802f09054b6c8366080febd00012881b008100b500020880341eea9000080fb4a0001c3d22e8002a080179500ea9c801208083b9001530800e028f9c00100800eb918b8a48006,
  0x86dd0005a089ed7f0000dc808e035c40001e0f6a5c00124996200068052ab0001c080194910db9880240804df900417081800803b9b006750800808006d335c0008028080011b011850862a08d3bf700006c804802187c001208000e50502388032b62e74003c1d336c000c0da0840096213ec8004e10000891c358c8126080033d0825e080281b40b0003808178af0016a080900800119136e4080340800ffd0c6a68800808352750000988006080673f00041c800c08282b300094c804608003b90065b8801e08000ad3a857c80186f2a54001a0801181012db8803c0800059080008964028101360800f7f24cda4803208001eb014f5080180802881000680807c08045f7000378800c08002659c74d0800e23c27c001008009d900981c80800748b405a04befa401da0d324000ba128884000a02bb78002a08019a3005c948032695f0000960862c11000064803c047c5c0004,
  0x4b7b18005c01f360003c100000d080006d6a9e89007009127800120805a77002184806e080061f9a139880527479b4018e08197270020f8801c025f5000600800a750039f0802603f364000c06e27c004c08011c3008d548072080219700c510803602ada400420800595003f008012080029308003f500906d00268097b0000a084edb500003c80780804a5d005154821e08000bf08002b30265d1005a080351d0010ac802805070c004408052b100085c80400802eb7002934800e080e2fd000da8800a2b23e4003603451800ce047a5c003c14bf0c001e0ffd880348080025700d8388264080010d05a5008040182280003c0ae70800b40804c670008a0801e26df0c001414b67c0028080800f0002c4800608011c5010c208054060d9800180925c800548f6220003202068c00480800481075d2480040800ad918eb44811c0848c3b00007c803c08006f702c69c8012,
  0x80bd8f0002d8802e174b4c000e0c06a000282ab8500066653e5c00508f7f14000408004a351d0d480ae08000c708000e5043e01000c55ed08001e08030df09edcc804a08008f50ba808801c0205e000f808003fd4ee350839ca6aeb800940800b29045030800c049038004e05b4f400480d0fec00720819b67000858803608024dd028fec80fc0800e95001404802c0837f8500005c809a080085902392882886983b800a408006f10036a0806408077e90143b880060802dc7002d3c8008d9aeb4000c0800b6f003c64802a04a7d0001c080127d1d4408802008000250ae278803c07b820004c1fcd880060080005308001c121139900260c4d0bf000004805808000e389f274802c1cf004009403048c003208a7e8009c24eb7000e825fda00018056d9000f0080101f03201080c20853f050000f481bc0800233051d0c82d004429c00100800133065934801e,
  0x47eb40016081b551001bd8801e44be24009208adf7d000058804808062dd0003988180cfe558001008002930800305005899003c0800cc70dbab08032019f64001e08025bd000af0801e04cc34002810000111cb114806208019ab0010a0801008005cb49b9008018080092b045630801e0cf45c004208069e5003b708018083b1ad000120806001bde0001808004cd008490802a37bc84000c2d25ec00060cc8e80002080135d00105480340800e6b0167dc80660800e4b0183c080b008003b30452e0800408008cb003c48805a080085f1299848042080cd93000960800808003d17b07308018080022d02b12082ee0803f41056a5c844a0c3550004808002dd080030500aea1003a188d3c005408001af008f64808a080037710e57080304af5b0002ccc48f8002e08004cf409fd4801e991ce0006e21bca4012619b4b800420349f4000a738660000c08e9c8001e080143b000e04801a,
  0x802fdb0095c08090972620005a0800dab002374804c080422f000c0c802608009eb082da880606ce04800061139a40022081c5a3000198801e08084e300db3c8054100006b2df81c84b808001a30627648004dbcc2400083ebd9c000608126f7000200804c0803e290159188056c713d4001c08030b9000594804808007e103f2dc80120262b0003e4faac4004e0805789010bb8805403e63000d01049100014ca0dc8040e080032903e97480482563f4000408018d1003d448024080100316c614802006b4ac003a080314500a938800203347c001608015372ada888054080080f00984080de01bf6c011c04585c00040801813002334801a092129d000010800a08010e735598c8026080fe9f0002b080120805cc300238c800a0800095035958801808006a303a5a8803205fc3c00040801f0f00365480420800c11001c38806208042c5006a34867e3dc32801805b4978002a,
  0x1f60c800125a63240020081684300013c81420800d87025890809c0800b8961c6c880a8115728019416b880010c0800ac10c988882b2080e66f00029480267dfc18000608003550693dc8018033cbc00d6a2d89000084040c0002208042b500402c801e080019101d1c0804e0801af30755dc809e7e18c800dc0815aeb00069080fe0800f43075af480fa0357c000504f246000a8080051100911080120813f2b001324800c080189d0b7b8480280804bcb00ddc48026080e1bf0002f8809008003b9038878816c0800047080006107fe01003c08000ad122ec8800e08001a3080039702c0b5012c0f0efc040c081bce3000b34800c0a17840048055ecc00080800065080008947b955406c29c5040006080a9fd0018a08024099c28001208ecabb00001c800408012d107485c804e0817e15001770800c080184313321880385687c800b80861c0700013881102678780316080058f01313480d80802965000564800e,
  0x83e1010001d480507dabfc001e0800a1f3ac76080040d78080002081018900247480400312840014af478c017202b3f8005a08076b500255c8174230e740138043a340020082e7c3000094800a080013da38a088042087624300012c800c080970d0005f4802608006551d074080de08071f5002564800a080055d7cbe70801a0f4154002a0802af10c1e58800403cea0002c0837df50000e8800c086bd61000050802a23c49400280800d3d0f4cd48026080088300aa0080540800469003e38807e0813caf00058c8120080072700d84c804869033400820800761002e68802c08142c9000fd082e8080004708000d3069621009c0801c550059a88198d958a800840806421008db080240210e80022080197900a674801808a93a50000cc80240835d890000548006080b1a9005460806609902a900000c802008010a3015de48004083929b00036c80360800d692638e0802401a5c8002408006df04de508092080024104b2e480ca,
  0x2417000280800a61170d00800c08000f10f880880541fb240000605be84002608014e300209880300804cf3013b28807007dfb8004208068c5001ca4802a0be5f00008081f093000d40818032bfc00364080142105557880323071cc00120803e4101a9b08022080074f053d3c8006080002f277e608002080052f0b39d48058d9fee40014080329f00d234804008027c501c8fc821027e4e400c80ed224001c080078b00363c807e080a7590004208036080325d00a4348222081b60100051080360804c1502d96c800208003d1c09f40800408021dd0b35f88012080ca0900051c80b6086506f0000f88024711920000c0b1369f000008803c08033fd01a1508006083381100014c800c097dbef000014802a08042e30446a88048080b92f0005d8806008006a10258c880164f8fcc003e0801b7f000c2080063f38ec007208003a902baf0806008032f300113080660c9409500000480300800cfb299e4c806431923c04e0,
  0x2c0588003408009ad087d80804808005b30106b08024123e2800901bbd48002c8cef70002e0d838400260bd1e8002e0451ec000e080025900ec5080d80800737033aa08024080f0cb001fe88018264b380018038f9800520855243000354803c08000350800059053db5008cb0690c00220aca4001be083ddb10000a4809618abf800040800af3461850800e0863a3f00007c8034d778c4000e1fe890002a08000b302248480dc82b93c028a0800d2b23f4b0821c20b6880190080491f00f7f88054725c70000808006170c8e408024080309502a33880f408001fd08006a100f6f1008a03c92400660e1030005602f1a400c083386c00e4080d44b0003048100080075108a8c4800803824c000a080015b08001670158e90024202e30000c08009eb05ee48806c18e3a00014080c2bd001258807807fbf8007208001f704254480fc0800925003bd4840e,
  0x1db2000200209e000226afbb4002c0810a33000584800415720c000c080107b0165fc800e0805f4700b94880040801d75179640805a16ebf4001208011451fc63880500800101080023b03a59900480804555017398820e084b51d00006c800608014a1374c10804e09f715500000c80847cbf840036080003b080003d1008010050054d6000545749d803b40808eaf001f9081f207a2ac021c081209500016480520801505000e10803c0570a8004e080149f036fb4801808008ad1a4a7480120800137011d78801401db00004e046b4400900800fe902a11c800c090904000a1792080132080d82f00012c80264a24180024853e2000420800623006af4802206c6a8001e08012b90335648006080080508d63080c62e92fc00240801b910042248090c25b6c001408018fd000a0480342e011c00ae02caf0024c0f763801aabfda5c012c08010a300180c8002,
  0x84d0890000508004086defb0000a880d2971124004489cbcc0070080118d001ecc8014465fc4007221e0f0005e0800185017f4c80080c8014003406774c003e0800b6f010ac080542a0e48004811834800180800eed001058801c080ff71000120805c034b6800b249c92c003017979c0014619b1c007c291204022a08a73000fa0859665000084838408003b316f08c80140800c2f00a71480a002dc9c00143285c4004009704770000248008030f34003c08006fd00fbcc801e0c21a0000c0823383000fb8800c0a0c10001c08009590d8078803c057180001e0c887400a2bf0d000006062cdc006c0800f0d0935ac815e08068590004a083a855c3100132c57d6c00047aff640078066084019a0800d1f05908081c0044400006e3ef77c008e6f38b800182f7648003c,
  0x6858440072080015d012118803a080136901a97c80f608010bb112068800607980c0024082d7310001a4800208001e70699408078081e313000c50800a08003e50189b4802a08008e94e5448800e0800527003844800c0800097080017b0c063501264137b8014e0804dd7007c1480a2080108502f7d880aa08521f500006482820274d0032808006f1009f60800c08001d3403d88801e081541f0013bc801a0c2018004c080ec4d0027c080540805a9500a2d8805a14b95c0032080009513a480801e055ff4002208005d1060f00800808002a100677080d002ee300024050bf80006080112d0a6a7c8002099b180082080035f0e8cbc80200870a8100003480540806aa300055480520225d8003008004cf003a0880140800c9d016720800a0749c400ae08002f93168f0800620b1ac005c05bf540016081839700018080385aca7003c00a6ecb70000108340080011900e1f0801e080032915c87c805a08001af0140a080c8,
  0x288d00042080094d00a76c8018d143dc0054081673f0013fc802408005ab08006bb002cbd0006080064701144080e4080043f0a08288004080010f0825908002080d5f5000784807208548bf0001e880429e2774030051013403bea85598003e1047d4002e30e010001e1acab4002a082942f000960800ec0fab4003a1c6710000808002a50a9600803c13517800d649df64004e0804729000540811008007d34153a080a8043570001c08001155417588066082413d00006c801e0819b970002108012080335f07623c80ea0800f530248e8802c080035b0112c0800c08003f1017f48803c0800761002710805e0bfc7c003c0800c5b1b2e7487880804645001814801208012472d2cd8801c08005110f2d90800c08006830144d880023290e40012080032b0bf630800c0809037000538800c0802cb300bc60801060d380000c08001eb014298809803746800a8220ac8001297a89c00b4,
  0x2504ec00245d8ec4000478294c004208028bd002c40809c08011fb0cb7a8800e08000713f3bd4800a08089fb004ff8823a01fefc00320800347300b0080ca758c9400080bc254005e08019c705d720803203bbf4007842ee1c008432e4cc040e080a52b0043b882dc25a9f000180800c3100434080282b2e70002a08006f71b5a6c8008a668bc002285c09800600800a7f0181f880240800b29028bc08012028f44006608013eb0012f08026102adc00280994d4001202eb30001e080059f12f96c80ae080438d011e98808c189d60007e01a6e401060801b6b0e16d88300080015b0800449023c590002c52774006a08003b900fc0080380981d0003a08020ef00af2c807405ef8400220ebe30024c080220f03e5f8812026c5f8005a08042f102d1148132080015d0270008014b527880064066690001a080024b10faa48036,
  0x80052705a75c80600800295068ed4802a0816009000ee8801a08001af0190cc803408006bb00cd8c806c0f7df4008c0f212c00be0800e8f0012f0801e0dcfd4001a0803b4500f92080f4139e7802b808003770925f8866e080013701005480040828c790005ac80621d3e60001e080458f005e34800608c368002a080402b01174c800a08000b5032730803ccdad48001408004a300e830804008000f1446cd08006080035f0e05ec80540801139060f3c80920800be1266d58802a02f194001c0800b5d0a74cc80c6080235904e8a080021ec5e400f40800b03002bec80120800043080016f1acd31000808029a7003ac080220801afb00354c802c2687cc000a0801ee3096db0800209262930000148052a26768001401dbc0006008006cd8aad8080221a490c007e0800ad90057c0803e0805cdd0002e481540800d0101dde483540503040156080298f000858800e084d24900020c8048153344007206b7280012,
  0x8000add9bcf480ba0e9200003a08001eb0d2edc8014087a8f100002c80422e5620001c076d58004202762400d20800281006a8082e40800463116eb8804c080002f080004906aaa100060e7c0c001438737c00a808441770002fc80340800029155f7c80503afe440292080023903d05082400800101010890804408000df017578800a0af1ac0024080094f1a59ec8018080ea4300299480d406ef74005a81ba80004c081948004a09c714100001c8088080a021005ab4801e08221b1000ac8803250d73c0034025f74002001a23c006008004cd0098bc801e037000000408071fb0014b8863e0800287050aac81503ce1ac00a20eae48006c4af440005208000a31e099c80a811346c002a080002f0b7f48802c080259d0260e08028080011900fab08050080467903127080100737d000120807f87003e4c800e092870000c080017f05ffd8802e08000970499bc8018,
  0x801ac902673c8012082cf350001b080140c11f8001608005990806c480a2020cb8006e1895b400be08000e306dd40807808fb8cd00003080a2029454001808000892ec46480b6080007f0cadf08258059240053212456c00020279880034081de81001410803208002951aa184802808994810000cc808012dabc002a08015d7006028801c058170006009348bb000030801808006bb00ccc0803808006a1016c7080425e17d4001e49d4b0004c039cd8008016d0f801240197d000a40800167080032b016539003008009ad0083a8800608005b302b1cc802e7c0320008a06702c00060812adb00030080362305a400b00803b71002bf4809a080031d015600804e304b8402120800013207ec0814805b5f00056154dec00a008010510068dc803287836000e2080040f43f6d480f20720b80028080ecd7000cd8804e08000df08001071ce9cd000e0859f6b000250801e,
  0xad07c003c080013708002e304dbbd008a11b800006c0241f8001e01a43c001208078d9004278800c0801163013470800c081c171000a688030080030505aac880f0080130727f0d88170100010f022e28807002bbd80270c0dd5802760804ed70011ac804e0dd0d0002011abb00130089526900003080d8089d60003016f980003c080004f05a468806282846c0022080001d08000a322800100120801c3d00129c800203b6d8004e08010fd378cac804e5c1020003632cedc00300801279003e0c801e08039410559b88012080021d00a58c801208000b508000c5175df1003608016690013fc806a1450b0002a03cc6c022a080079f054a488114019dc000e40800581130bb88090080380502c6d8840e0c2eac00760800e4b001710807851f4e0000e080055d0043dc80600800bf5370a2c8064080092f001cbc806e03f920001e0802b6900195480c429de94000808124cf000134801c,
  0x80037700aca4803808001bb01c69c80040827601000144805008009432574f480720800da300575080060c1094011e08007730ff7f881ac75f5f0005a06c0bc06600801b05000b2c801e196ae0001c70ddd80048d41d6800200800abd0018f8800a08068590002f48002080017b080024102fb41002e08000fb01be04801808000a30e49cc802408000bf02cb1480c602a42000480289b0002c0855bf700005880242a3eb00048225c20001037a880001e022b540036082d8650001f8800601c56c00b010cdd4000a0802d4d0083888006088d41b0000b480263be0000004080049301a9b8806608001b12e6ca480240ad304000e078458000406ef40007a08028db002a1c80460800269008340800c08009772a14e8800c10000351db8f0803c080006702e788801e088502d000024808c0808fab0015448004056a6c00540f52d4005c0804807007a2c8004cb616c0024,
  0x286c0001c0800e1d038298805c08075bb0007f0859208136e500345c800682a160001208014e70551948008082523b00094c806c7b69a40018080c9af00227c800a080170f000ab0806e08014d500f97c800a0879e0b000060801e08046b10124d480320800fa702534080161068fc001452e7cc000402f00400060800301021618800e57bfa4004613eff000180801085078a80804808009a901f410809c1a7f48000c080148d0557a080d26d5c9c0014033764004c62e34403d43db7cc017e100001fc0523883540218d0007e0800371392b5c8018082eebb0007a480080800a7b07b12480fa080013d719940806204df0c00101e6f84000e01eec000280800e5900aad0800e0266a40034080092b01d8ec805a08000c702b9388036080035b93003c802c08039bb000a0c802a024be0000608086b700d8a4801e038978004e0347fc002e096de0005a,
  0xa6618f000008800a13d3ac0078080070900354c80240844e7f0002f48042022f98000608018eb050fdc805c04b904004208066cd000a90800a4fa9c4002008019a30027c4803408266f900006c80020800b7b566750805e08001eb02451c8060080049d0e0ab4803803daa40022524340004e0d0ecc0372941ac0002402dca8052a04564c002408004b1009e3c80b401bbec00a6080427d0009a8801a01e974000c086f3c006a080127d167ef8801a03b3d400220c2cd000a2080285108505c802cae6fac002e080059f6cf7c8801e0805f2700030c8012080d829002748800e08021e90129ec8010112adc0084287094003e0b8a0800120804b07039314801808003ad12a0f48036080007f08000d3212e490006080493d001334802e080000d3763b08078027ba0023099d90001d402d128004808027ef00156880360859339000034802e08000290800287120c010020,
  0x603b70001802f700000e06961c001e080599902b2988006087134002e34494000680266300024b3ba38002e0c80dc0072072048002c0803871000d108132080a7ed00056c81e4080055145264c801e02d85800680a9a98001668a234000e0338900064042d080050373e88004c080028316b990803c0897a801460836ae100015481ce0e4dd0006608009eb05065c8046080230b00f4c88114052530020c0800065646898801c03e8e0003c0800833006e588014909b00004c0800c9d0461588014080046902da4080f64cddac00a6080065b919038815e08195bb0009ec81243529a400060808747008ce88060089d321000018803216f24401d208010f300465080021c9b64000c0818775000e3c80040812143000fe4809608001d3020e2080860805d0500270480245bed1c038a0800b990bcd9881080800f3100c0688090,
  0x808b0d0002088036da48e400608863dc0016080281b00ff308050039130000c08049690181a880064cda4c0054256334001c1d256c00a808001e7080051101bb35004a0801343007f288078030c0800d001c788010a5b415c00a60815e3b0000a8850408045f5000f308090080c4370003f080503b4190004c08008bd1bf048800e08033eb0072d480780800f2528576480a0080122b013cd480120800373086628800e082c57300013c800a05e278006008061b500034880d408007c9150d3080420803cd100343c8016674760000e4f943c0058083142900014480380bdb5c00780395ec000610ceb8001208083cb00104c801e024da8001c03dd1000960800581201cb4803c0800137080061700efc502960800b9b00200081ae080bd410039fc827219b740007c13a2f8000201e2b4004008003970a674c82b20800dd300bca0803208015d710e7ac806008144e900034c8046,
  0x97108400100ded140018064a4c006c08004cf002ed480080800259c3805c800c29af4400300801f51000b2c80b20800df3002808800c08000c70800335029f41004e0817ae500123c8038101b7c007c080014b0f2664807a1bb09800300398a800040ccde0002608000df02bc64830c0804e9100634c82e6158d90005c0a4bd800100800a7f3bfda880662a978c004e080003b09dad0802c0802501017d08807208015c5000b44800a08414250000608018080430f006d508050112090001609e959f00000c800840a4a400340801bd905f96480120800d0f003dc880500800d55001bc882bc0fb430001a080b14d0004f4802208006231d1d38802a0eb134004e071658001408902000160a7c77300000c80cc080288102c3f4810a01dc9801080804255007358833a08761cb0000248018080034700935481080bcfdc005a0db210000c0e4dc8001e0802c3504ac34801a,
  0x80051700bb3080dc080ba07006d3880de080009d08000c5c355450056512b30005e7c5c3c0002080cf3b00395080065c146c001c0800de500366c8090080052714f46c803203de680198080079f06a3d885ac08996000a805cf30000408064670029888018080467b000d38803602909400de0800bcb021450802408008db00a938800c0fd9500038c7fca000780ce69000e2080067f006e9480c808b062300002c8010ce868c002a5f3e98003208002415e3cf480120818b650000a0802a029b0400460800679012e40804e080008bca7c7c80080a98ec000a055380000c0800a67005f28803c08248e1000e10806e057904001c0803aeb0473ac826c082b90f0000d4821c305b64048c044f74012a0488a00054080314b0022988036080065306bd0c800208000c502a878801608135310005948026098530001601c95c00260800ae508f7c8801c0809b35001ce0801a,
  0x45778005208004a91e81248162034a100248106f600004769bd80080719f08001e2f605c005a080e6110015b880acb95650004e01f734002c0cfd6c00120bdf58007e0800a39007dfc82be080023b01234080d008024fb000f6081b210385c0010a7193c001884b2740014d16b0c001c0800a97584ea4800e0819507000130800a0800f2916fdc48062080317f053f38801c3d1ee0001806cab0006008055d9004dd0802c080371b012c98801e08222c003c080006508000830c4afd001c08012730010ec8026080045d5565e0825c0f61c800da0802a97024c1480460848cd900031882301bd5f800c06db2d8017802578801ca080493700f0f48096080316d00051880541a95700034042eb8006008277d9000078801e08019fd00102c80b4080038b080049d00e04d00024c60a0003008000530730008016080071f7293b480600801445000e648002,
  0x1c630000a08088fd007d0480d2068238000c08001af035ac0801e08003d1017124803e7f48b80046864ce4006208006df1448a8808208107510007bc80325158100022080085d1d46cc80120811a1d0026b880aa089df1900009480ac281a24000608000ef444210808c20ece803062164e4036008002690800295021635000408269b100006c80b40800a8b006b4c802009f4cc012c0c937c000408004c777a42c802008017410011bc801e3992c0002238f9c4005a08015c10031c8805a080041b54cdd4804208427330004b0800c08018e503df088030080151f000ca8802a01f254006c0340bc002008313190007f4804e080096b00d1b0801c0801ab10131b8801405cc3000462198c4002417040c00541cae14002a2dd020023c5ceda8016608003370069b480a202ffb800240cf690003e0801f97000d0c8030085ec9d0001e48088642a5c0086,
  0x3922e8003c175990001008000a3016530800e08640d900019c801008a08d100003c806c08001c908001df04020d0002081004900575884e6022064010e87ed7000a00801b4f00d2908012cd58c4002a8ebe28005608010f30a4f2481d40801e9500f1e480fa30c750000c081790f0009d880261c22a4004010140c002a39b6e8003008083e70004088026080bfb9000ba4804e08058bd005ef0804608013ff000ccc80660800a31047dd8805008000a3260bd880480803fdd000538815a0eeb54001e08006790040f880749966d0002408000fb080022d0dcf2900640800167080033b00c4e1000c0800161394f98805a40116c00086ca3cc00042b7cc400861f9270002ab7d05400b86456e4025203b7d80308048628004c08003b3008520803615c5dc006e1fda280006021ee400a062e404008c080007f039db4803c080031d00652c812608009554871308090,
  0x8008ef0268f4801e082b50d0001188064080003b08000ad24888100440801ff30192b8803408022f70035708080081dd230000d080cc076eb803300804609003ff880720850dc700002c8076080247d0280c8803208ebac001e080122905afc8803496a740004e0d8c0c000c01dff4005c5c0ee4000a0841b850000c08024080123702d52880180800ed5000ee8800e22693c00661f4aa0003a0801a930221f48024b624c4006c01e96c00bc08001f704310c808a0802a4f003c4080a0080026b67b78080021a7e6c00522722c80120080022303cd98827653f55c0002080e4c7000688803c0220d000dc03e47801d4080027718c6308230100630000a28f1f4003002c99400b008007610e736480180bfbb45000004803c085337b00016c804602d3d8000e223f9c0052080033d0f1938801216089c00620800139080d408082068c7c00080817b4f0001348042,
  0x19135c002a28c0c00072061694000c24a8740096080035b0106a88112089ce3f00002480740802e5700d2dc8058081180d00098480980800b6f18a18c817a06041800ba080092502ff2c8064083c07900009c8080671e0400a80800d8b00c27480343fc81c006004ec54001404d16401f6886e90022401dd280018081710d0000f8800c080006712c4a0800a3d374c007e0800fd9016e90806c0800577571de880240800a13dbcc3080621a830c00100803899049d34826c080050902bd448006223498002802e81800900821fa10000a88060080166d0091f881080803139026bf880023d697c005a080020b1e9a10808e08004e108a65483c20800c7305b1b0801c08001a500adb880080800a3d04c2e88064b3934000141add58000a08000890a1b44800e4036d80010080bff3000168802a3851640012d7ae100050084605d000050800a082c44008c,
  0x91333801642ad0d0008e08009a300326481ce0801c33014838803e08011470035a48478081331f0000fc801e442590000208000d3353d4c801e08010510016d080304a62f00016171f240014047f54004e1e70a00004080490302926880023768ac00b8a71d44001e1922b800360800905165054801a0a8c98003c080963100035080f608120df00398c804e0ac06950000088006085c6a5000094801e08004cf0046c0802401b248001c44c9400038080038f06d6d080182573e0001c96a84800da19c32400062718280004080065b598560801aac6f540018398e3c0082083fca10000488156100009d08e83c809005b1dc01460b96e00052080050904e18c809e1b7100003603b9cc006011858c003a15b6a00068686fb00064080034703034880e4080001308003370db601002c080a5a3004d188072080e10100073c8018,
  0x80a2b300552c801a080d1990006a080240b7958000a0800f0d063aec802a080819d000510806008022850050d080180b9b80000c0808b1300eef880121349ac002aa23ed00060066210020a0800ec317e4c484441036a40008080eb810006d4803c01dc84004897604c0018080af1300334c805208004930b56f880a880e72800240801bd10048f0801a0807f3d0015f4800c08053830008148046080665b011688804469f730005a0800bfb0065a4800a08032e9002b98801e1412ac006e0865e6300005080d00a257000920e173c01fc1e1adc00080803d7901c46c8022082452d0006c080862216fc00b8059eec030008116e700012c805c19613c00ee0287d0003208f920300001480460c60c0020608009eb013fcc80160423d8002c08001a507d6f08046621c8400320c494000240803c71013678805e8d4254000e08007ed0029208004,
  0x8116f3000228804208011810699cc8008080204d05310486ac08002a5006aa4800208003350952a8802808002f9039b58800206aafc000a08004d50058808024080002908000c56d3a5900860cf37c00424c173800700803b5f055f0880120f704400360801e0b08c0b8801e0801e17036c6c800e0802b7b08e220800c080c2cf0001b880161113fc006c08000ef08003470286a50044080002f080032b0c670d00663417500048065ba0004c126bb8003e08002d768c9b4807208024cb00ab58842c049310000a9f9d5c0024080094d36206480660dedc8008a08142c9000da480c20801ac907ca9083a8080092542cf8080640802a89015b288006080df850011ac8038085b79f000064807008917ff00002480321f1f18001c080227f001a40803c2e0608005a0800a13002634801e08075770007f8800c08005991e1140802009e6000076083d9030003e4800808005ab1afb94801830f1b4000a396cc0003008a5a5d0000608006,
  0x44dd6800b608005cb02b10c80e402e8dc00645b7724009e0801567004f6080ee11a8c4007e02c778002608001af0137bc805a2f43080088087ba310000a880b608080950010f480b8080127d003b0481144087ec03481488cc0002080005908001cd053121002a5ee44c005478be2400545da24c006612a2d00010080136d14aa50803608013270028ec8026044eb80030086b79d000028802874cfe8039024fc18006081e6b8002c08003f10dad70802e050d9c0002080125304ae70800408098a70002e8801e07f2fc000e01c2b0004208041bd006c648018a6d7ac001e044900001e0804e5f00307480040800283080062b0084b500aa08021d70075888042046a0c015a545cd0001a01fa2c003002d89c005403f4dc00f6047b78002a08087350011bc80722590300024a9a5d8000a09181a100003c804e,
  0x80261503f4f8803e080009d08000b50574e5021c080541301306c80e80808cad004a1c80c80802335008edc8090082b44100013480063729e800463fb7b40030080069d67080c80060800907091980800c0800c5f582078807a08008dd53d5848244080078d00504c8272080230302d6088126080040f46063c803007fd8c000ada10d8000c0800dd501a550807e0800b4727c36c803808001f703982c801008002b3031e0c800e0800347006cf8800a0c85ec004a02c02002bc434b98000c08006070ab0908002080321d060f1c800a08f54c700001880060805e0700c474800614f22000c80805e5701f5d0803c08116c3001e5880403a516800747d1d3000c6080611b00c394834e02aa28000408001013ee08080420711cc001e08009f775fcc080545b9c9800b401c2900164365a9800e208103630000e480260800a99380738801c25602000140802e3300c8c8802203d4040012080201b00e4f0803c,
  0x96a507000018800e342afc030a08036530323e8835c0800e4b001310801c080118310b3a8800c74d240005c11759800160807e7300d7c48054080004905886c82280800cf7009e34805a40eb10000e02f4940022024c30001e13620c00020811cb90002308018094a70700002080420352b400180814879001afc800408035c3003ce48050040ae400b80b61b402be0a045800920800d810229848030080b73500a324801604198800140b6440007208008f57c6d6c801807e9ec002a08388bb0001b8803607cd140054d4a91400d608003e503e538818817696801360bb074015c08013f90011c4807a0808cab00a4f0803009d4ac9000010804208259e7000434802808023c507d52c803808fb6bf00001c8022080c433001cf8800c0211b000300803bb90075f0806803fdc0006028fd0000840800281149678800c0801ec70021e0801c080004308a4088078,
  0x1cdff0002e0800b93001a3480b6398488001e080017b01e6f480b81060d4002408001e70d45bc802601a038002208006850e4d14806e080055d023818803a08002e700a71c800c632574003e0800f7f00f9a080180802db30049d080880f58e000900800557020ac0804805f550001e185b8c002608029470019e88034082162f0003c0803c77c2980008080035b0bde18819c01ef000032594b2400ca0800065080059f06d879050c081a7850006d080d60800257013674805439fe1c013801a3ac002c08018d10045d4803407f7c4000808003a905e3fc8016080017b1a469080b4049db800140235a0003a037fec00140800ad921407c8084d99324002832add4001e080015b5b4cd080549aefd80014083454f000220804e0acf7c00600f916c00e808027ef0039e48020088c2510000c48012080214f0237d0800a0805d050049d4802c08ba2c00d6,
  0x8006fd02bcb0800c08000951b3ca8802008016cf000e68800c04c5a0003c46f478004e080085d00812c80300e446c000c08008ef7fc85c801c08111fd000564805408af9c1000024800e2de518002a160d3c001e093a5800180cb708003644d274003602e4c0029a0c5c42700000481f00800cc701ebac80e608005d1007fa0813008000e5080041b02e98100420801ec713a25c8074080a1050002bc8126254308002e08013ff008c64800c08288af00006c8002080d3c9003970801808165e500196080960800047080062f041e3500060801dd70ae6e8802808027e30059e880ae08043f900069c8038040774004608001cf00b1c08132080789700443480c603c030003e1cf37c001c0803835028704804a083e18003a0801e4f004e8480d408071830008bc80be0802c0909f630803c080096b78751884f208051970005ac80ce0801ddb0c0478801817672800b4234520007e0802b3303481c8064080337f0006848026,
  0x801f970036608030080badd0004808042080345700564c802c0803d7b001b348048af2f44006c080883d00040c807e022e40005e059f64008411e11c000202387800164c28640086510ac0000c0aa0c8003008543b9000278800607774c000a5ea898004e05e6bc006c0a4a9c02a208002570ebdb084200804c0100037081f208004fd15f5d480d813f9f4002208018b305ecf8803601dc1c001208008150d9788806e080c43700024480169f954000d4080153700f218803606bc5c00160805bd502a300801e08001b70c6a5c800c09b532700000c801e0800bfb0080d0806208013f901039c80940800eed17841c8006081732d0000d8802601c57c00240803c650075ec80d60801ab901ab38803c080013d00e040822808023450a8ff0816e01e12c029408001b160cda481ec4f2bac0168080490d000624803e31c718001c0802a2f015e10803e08017410130dc8022,
  0x80002508000e51cb8d1001e02b8cc006c4fcf8c000c0c600c000e1451a80030080033777fb48801608d8a5100005480500dd594000408111e50000fc80660801ea10161e882120982297000014803668306804fe0803d210068bc80fc080060700ba64800a2febf00030080049d00d590804e01f4640050081834d0000dc80463a6b78000e0803bff024b84800608012310182e080d206f0a4004e080005315d220802208008cb072294805c08187570008e4806c080671f0059d480880801db700669c80360800595003090801208574cf00012c80180805a3b0082ec80ae1a2e6000600809f770019e0804e0801fa5001f8c807e0804601001818808401f68000680803cc7000670809411026802042a2e8002cc080e995000b48825c080524b021f90802a0800065098cc480787617cc0020080044f00536c804283b658000c08002657cdcb08030259a3000408bd07000a20a7d840006,
  0x9a7180016080022d03d6d4800608000e3053b80803649b51c002603e1e80066080017b080035501addd010e09226000ee08002390b1a44810425673c00fa024888009012b9880012480d2c00061c2d38007e0800175080052901824d0032bb2cc801c008033ad06dde880f6080266502f1b481a60801543069aa0805808029e9000810807408169f100023880187454180004080841101281080060805c87002424801a080694f01d3b0805e129a740074080160f1176ec80460a6da000742acd58000c08002cf08006d3008c21002a0800f9500140c817a08025270261e8813e0805071000d0c8022080349d00a00880680cdc18007008000f108001b703dc9900180800b29003708803801ae2805d60439c4001008012b51325f480480800abd2d390c8032191f0801540802c0f0015608006082ffe70000cc802445d35c00141aaac4000405f61c000208b5a0b000028800c08000430800269034f010058,
  0x80177b0281cc80340874c050000e4803c0800a21059334806e080004f08005110a8ab900523ab6e4003001ff44001a01b380003c0800d4f0024c880c00802b97006bf880c008004450150f8833c0800d8d147710832426a11801081f4a08001604a934003e048050008808098dd001f8080c808043270012108010084d863000090801a02713c00340801a93098b8c80068fb668000c083fdc90004b080140800a491899088040080626500e89880600801ce10b3808806e080102101db3c802808000e90122dc802a0800a39004b18802a7356b4004a0800e75003440802e08000970d79ac806c06252c001e08000ad08001a3025e310084023e980078080c811006528819ed0c47c004a080a74d00cbd88028080038f0387a880c6030ffc005008037df002bac811a082eb13000188832a08cc73f00003481ce0804eaf00ac8880060802fab001d74805a089e23d000028801624681c000c08001eb09876c80124259400044,
  0x80005308001b705f7590030109808002eae6d2c00260800fb500db70806008005d1003b9080960803fdd00e14c845c0800de500b4448018080022304cf94801008007c3005c34805a08009a9003798800608000c5031ca48030081a86300066c80362750700062026aac006601c64000c4d84bd800780800b9b14dbe8803e3c66940028081d449000a8c801808c5cff000054801e674970001a3c800c003c08093e500067c80ae080e16d0006888058080069d004f68808c080028700e8c081ae08004433258b4830201d3200010080275f000e40800c0800d030014288032271fdc000a0802c9f00069080300e8050000c08000b344e698802c08006850162e0800608004a3034d1480c6080028d039688803608a8f950000d484720317b800c0021378000208027770012ec8018081314d0001e4808e6360780012080a4c300b6f4800e08469570000b8807008001df0800595018f19000e0816493001774808802c10c0074,
  0x13831000780685c000602c21000004067cf800b60800611b479dc803009127c90000348012080070900f7a88102081916b001354802e39a3f8001208045c700129c80060805713001cc8801e080d0c1005b74801e08048470156008050080010d0336e08052080006d04b5dc8054080042500680480146a31bc016608001c100cf60811a08155030034a4853c08014bd0016f4802487698c001608012b300fc008042081351d0001bc807aac19a800547ad0e0002e18db84001e08003a108006110054d9007214cfc4009e79d788004608240f70003b4803008012730012fc807808654ef00012c8014154eec002208000c7080016f0350a100260757cc00604014a400240803aeb0004fc8006024680000408cf8800720816d590005c4800c0814d730001a48002081d23f000598806c08014710721a080300626c000ae1a7c2c02ce0800eb70e440880fc08000ef190e30808008006470118f0803c,
  0x65f7c000846c1ec001e0804e0b000b7880700801a6900610880720801471007974802402abac00320679a8019c08000c7080043f01cf81000218b314008808083290083f4800e1592b00010253d7000aa0333c4000461d454000695eae80096327c9c006c177c540096080024b43f0c883200d7eb80046028614001404057c000c080023b00adfc8040080810d00068480060e6a000008d3675000400230d00038080042d02410080e808005e79fe25080200800841069f10801e0807d4d0077e480581cc44c014a4521300180080c3bf0001b0804e34a9640032080087108009a9001bb1000608003fb1cb83c8064098aeef00002482f09740140328081e3b900048c8014239da4001e08038c90009c880180807057004f288028080064721ec28801e080128f001a34802001f2940058080125f2022e48078bf23bc015204efe8000c,
  0x801a2d0014f48018055a4c00420830bb300028880d20800409263a248008080e8070006dc80060809535000ae880220671040042080076d002370802c0800a8108e778800c081a593000620802e08000590283d4815808081af001b2c82880802717033d048070dbb55c006008496310001a4802a080018d00ddd08038080194504d2a0813608027c50402fc80ce1a8dc800100803f9100106880e6080235900715c8022c4a41800d208d81c00c208182e10005c080b80dd4900002055d6c00820804b1f00a99880066c00840008080422900947c804c080078d002784800e08002a100bed8808e080c64003e14ba6004900800089201fc080860876aad000074805e081f8910008888020080a1110017488076bbe06c0072080275301bf1881041bb1200100023a600014b08b3802620821a0f0011dc8002cc3ad00028081d84b0001e080203b58a0002a080259f01789480180802e33002ec48034,
  0x80022317887881100800d3f054178808408005ad010580801c080033500ecb8803c0806dc300f69080860808e790004b4805808048310005c480ec0802e5b001eec815a061068000e300fa400466ed360001a0800923032d44827622b1c000ee080028100a4348002081280b0002608010080022d01554080201c708000de08084f100a22c806a734970042e08006656686cc800c0801e3d0347e48046029430005008041350026b080304d215000340b7558001e083d2fb000054801208070790019c88008029fd800280ca60800e0080059303ab6880166f54cc00360804243000ed08002153d1c01f8081b775000464803a07ba0805124afe34001607063800743d98d00052827bd40012080096b005aa8802005a118000408001b7b3dcc0801208006c5453e4c8020080632f004d0c8094821d84001e096fa8008c0814f5d0000e080a602055c0024,
  0x8004c1006e7880ac0803a4b008310801e080136700af2c81680802821002964823c120c1c002209b3823000018800e082320900022480309e320c003a0800371018fa880180800c830080588066080035b00636c800e0254c0001008031c705e3e08038160b700034080152b350ce88060080010d00d57880f208004430d5ee4807242c2c004840803dcf00f0788018068c580050558358002408007610339a08084080085dae2b1881745c8d50010c08004436f2e98801a080b98d00352c8174080025f0a7e7c80780802e0300634c8004082e3f900015c80360801933000b288006203cdc002408000df371f048036080ce8f00268880060800b89002bd480fc16bb04002407d82c01041caf24003c02ccfc00b8080467f0217bc819a080010d01035881a2080038f010b6c801218e2800006080139d00d17c8170080169300af1c812c0804d590017a4802a08a98f1000058807c12b130019e085ad0d00006c8006,
  0x121a4c003c080022d0086c4800e0801999001550804c842da80008080add500059880f408002b3009d20820076c66001e00800a99078920803c198bf801aa08047510028b4828e84b39800400800a571d7ca880cc080025f007fe08006080009d08000e906eb7500200e2fcc002a20e6c0005a8727140016080fd7b0002a08060064aa0006608001f7080021d01388500240800b235872d48042082c5630000d8805a0ac9bc001e01f4b800440809ef5004bd0801c49e918002a0801b91002d548242082144500028081b610b7cc000c081d0770002448016c9723000120800fd900137480364bb1c000808d0c40000a232b24001208000df2360b880b408000ad12336080260800449110cfc82da08000fb0b08e0825a080013d01c7b4806408000c533f7d48002854560000c080741b0078888054133d6000360896d3f0000bc803a080f0e900348080360800d2d001a1c8012080003d03cf908044,
  0x1290c8009a16062c048e080763d000b388010094bd8000ebe34a4000ac2efc8005008000a708002510739590006080250100431c8064080002f0800269342205000c08062fb0057cc805c51e06c0076080015101e22880080800e5d1e8db880480918d150000388012267ab4019208000ad08371081ce080037112f434801804913c003406da4c003e08000a38f8f6080e8023fd0003008004fd0dc0b080060805a2f0004d48056040dd8002808000e31bb3e88024086fb510001e080303432c0009c0800e3b02ce3883bc0800b47005d7080ac196c0800022430ac006a0800443031ce08026cff06401720800049049830820403d4e8000e08064c10010b480060b3180002804233000ae173844000e084eb2f000308808201b66c00f0035724004e0d55e80008080080f005e48806601f43c004e084047d00004080660820c4b00152c80400802a55001d1c80d8,
  0x80004f0db7b880de08047a5005b3480d20800409007748802e08ede5f00002480de1449c0008408075890178c8803c080074f032340804408000b5146e2881d46e7d30035408027af00bb5880168d6b94003c080011508002d7014a6d003808005ad6d4144800c65822c002807298401521472480066080197900116c803a5b39c8000e41bce4003091dd7c00040813ad70010bc80420800067048a80801e08045f700288c804408001d3080023b007c6501a808000ef02c70c8102080079d0a9e488020187138004c14a9300194080011901017881a208011d10510cc8014c44d5c00c00800e7100406c810e5419a000a208005e701439c81000800f5b0066e4804e051480005c0800fb50194d8800c19c370003a0c1944000241576800161122b40036475260000e080acf9002d3480ca9bfa9000420806e450004ec8012028cc800b0080014b0132f88046089407300011480aa,
  0x2e2e7c006e022d48000c51b710001c023268008c080017500b1a081cc01c0c800020e68ac003624f5f8015c0d8b200142083cc3d00006c826c2e4a74007603e0880030080034700b0b880300800fa7068508800e0fca3c00c6025d50009a08002c50669248026089f7930000b08010080217d061a70802c0ba6880088096c780002b7db1c000a0b1990008c100038b00b6a880300800c8357f08880400656e800e4080110b065130800808000670430008216080008908b5d480060800ddb0cae288004081534d0011408050081de15000160802e0802c81044814814a08036590184b080d827f48003200801529006d4082440801c5500568881fa5f961400185a5b6c003603d9e80004781f20000cc2e068000808003b300650880240a13dcf00001080400800b230684f080123dd574001805471400560800d814baeb0803c,
  0x8245ff00007080041dd888001408a992b000080800408000c104f728c012081091b0044ac802a0800053071100806002b44000ec0800427476b5880100827c4100007880188b633800060800287035a84808602ff00004e08006a1012d3c814a4d77700364067278001e08006f102f3dc801236301800501b0538000408251d1000c00800608033ad02136c800e08024410807f880580800035080026b0a69c90026081bcb300142c8004086c8710000248042080363700c1508006080fe57000894801a0800e2f011ad08058b5c92000380806b8900d910800416b588003c08000250b3670802c1665c8000a08014d50ca0d48056081b385000188837008b13950000188146080187d004d84800403a164000c0807de9000564808408008598729348026078b68016c081c67f0004208014080e1830012c8814a080abd300095c80a60800d8d0039a880b40964b000202c95d000067a822c006408001c1059994803c,
  0x84c4510000a0803008001c900808080fa0850dfb000054809046956c00240566ac00480800ae502745c80e00804fcf02dee4806008011a106d2f482ac1f7e540064088d1070000248012156870001e615174000620383800d47bd220001208005f308008a50033350034085026f00003c800e0800ad9003b18831c08004a901fe0081049ed298005ac4dac400544bc22c004e6bc2000148470a9000480800a9f0016e0804e10c41c00080da7f4004224e930000aa2a08c0036bc8e900018030900013e28143c00320803bff01f5e0809a08002f500b3f4808a08003a10058f8814c124540005803ddd00026c5275400402906c401a00800ab54a6c4480de085185700026881680800ce317f108818c08018b90a3220800a0a7226f00000c804a0802443006238801c0800035080003d3ffc01001208b309b00006c801e08066eb00342080f208004a304cb448306,
  0x24ae00026ad6134003c0800265012a948090ad7e140078080127101fabc8076080015b2734e0804e0800dc9006e94803e0832ae90000c88076080016708002a50551c502a808194c300049484ec080478701f4a4803c09751400343cdd7c008c0804a87017ee4800a314778001866499800b4ab447000681a5c40004008006d9005ac08020527f0000220800bb700a37480600800e4b038634805412b43c002a08000ad015900809808000ef36521080700357300038080008304268080181f6610004608434f300011480440800da3113554801009d4bd700000c803c080030117b76480420339600060081069300096080d488a3180016c5ebfc008a289db800a8080089b036d08805a080440b02772c805c081834100048482c8080146f05036481700801aff00545c804c08005d1184a04802c080b7d1000b44800a24a3f8004e1e594c0026080003d08000ad7ed821001e0801ad7000b3c80a2,
  0x9ca44300000c801a080ba0d003638804808111ad000328800608025cf00061c800c08bc3dd00001480040800a2101071c80260f6350005805f4600030080007101ff80804a025ebc0286080014b03f4e083802ca0a00046080b31d009684801a080a6930028a0801e080042700832c80be06dc68000e0814155000c64815c080092530c8a4802e0612a800200822f910006688036080048b02807c80420de8c800ac022b90018c0801d8900d5188014097cf00024d3ac78001c0f2250006c080dd5300700880360857c400380800509005fb4800c379cac00165a9618018632013c035cd76c2c007e0807d09010b58804e07f66401ae08003e5080049300ad41012808014cb336730808a0807771000e8c80460e2290006c1024f8005408024af00b1f0805408019a30b11c8803e080090726bdbc80041e57fc0008406714001c080cb6500189c80125dcc48000c,
  0x629f0008a0ffbec001e0813f550001608016080004308002b307e8dd009c0804efb00371480440800337078acc800608008bf0092788004080b7910044a08048080004fd21d1080488a5dc0040208aa1a700002481be1bd040022c0804e67001e788144080d20d00516080b4061f9800085d80c8003c0800e87001930800a0800295005a6c803008236c3000294801e01f2c00012080c6b3000dbc80e008017b9006ddc803a08013490106f8802601e1b40048196c0c005ec19410001a023cbc000408043e10009b4804a080266900d10080060801459000ed480720809cc10003108010080085d3cc69080b00849a21000050803008246b50007f08078080006d02aec08130080267b031e6084580e3d100166080228512d95c814008014b103085c806c09796400040752dc00420a7580006c080006b0800161097039000608015bb037914801e0c02a000e667e76c00240807a4b0117c4802208091f90004f8801e,
  0x16caa001640800a3d04974882028e00a400ce070c480022155bec00b00800805003cf480460800083080051701ca89005c1074d0001e0e7a7c0040081b82f0008dc806e2922f8029a08027c500d534800a08004eb013bf0801808002230180c0801a0802c570005b480041457ac01220800095080018501ad41002e7f038c000217bc60000c0800445014008801008115b100124880480f9a0800e6052504003a08001df0133f8804e0802c3900287480060800241042c9080b02d93d00348081f7450001408016080041b00e2148516547c080014080061f008b40802408011d1087b18800a0800a3d003f8480200800a1f02c8248066080a4b90025b8802208089570012548014062f2c002407138400ee0803191000a68804e08002ab01368c800c08034d304fd4c800208057130069b0801c080391d075618802434cef00048041a00000e060bfc003a085dff50000308012a0233c000e,
  0x3035400020816889000770801e080465d00c16c8028080314b00d59c803e080158f000c9880220633b4003e106a08002208012df01251c809e05a6280030041ac8000c0a619000640807fb5002ad8801408000f10c4ba08052080031330c48c801e98cf400038082800d000190803a08003cb00cfb480840802b970097a4803208000670ba59081a408001d3966ba880e408002ab014560809c08143230013588040026ad800ec0659b003a81be90000ae080771b003374802e08008414372688012131fac002a1229100018080189b000f6080540810ab90042a88038080076d34a16880060cd7bc005208007518c49a88006085ad6300027c8048080efc500369c80260337d0002e11e7640042080002b08000496e41510036081756d00123c807e8772d800fc080059908008e9002e51015c04af88011c08000df03f8c0803c0b570670000088024180000508000c7c98001001e0804d510157fc8022080055161ea808030,
  0x80079f021e1080560800bfb0f2c9c800c080023300644c801c0806a4b01fe3c803002b83c001835cc7c000c13c2b4002609839a1000020801c08027a70073c8801e0800fd102ad14804e0d36b0002a0800641003d2c8030d50c84002008004c713e5d4801e12d22000220801b2300c984804e0827b830000c080140b80580030c678e800be0800ec30317f4806c3e4ccc003c0802173000804805c080bbcf0007e4805a0800c2f81a8808058080131910bff08048080003b08003471ee4c10120024000000224bbac00e40800c4101e634856e1919b8002a080062b00c8dc82b21ea3200020bd2060003c08011f510c8c8803424228000360223d4001a0f2060003a10040400b4c92274000208012730022008024081b0dd0001b8801c080102b0028808036af455c008408086b300d3bc80320801253041fa880060800565018d1c80046bfed4001e0800e2700dd888042,
  0x800551130908800869c148004e08005fb11783c80f40a87440014080cfd100097c8006029150000608004634d5cac8010032604007208003fb02ba408090bb15e0005408000b3080026912e7a902a80800f6b07772881fe082106d0003a48010080030502625c802408002f5032acc80421e03c00012100006d040c8c806009ada6700000c80720802b330974e8803609d4c5900000c81380800167044904815e03b1200024080010f039418803a0803bf504f2b480360801db702770880b61f225400420801a3f003778801608020a1001b3c8020080062b217174801c0800df31caf948026d014e800120824a430006dc8018080f5c900055c8052082fd2f000360801e0266940014052c3c00b24645f80048080154109edd8807e0800abd00899480b6080009d02e0a0853a023744019808487400064710b0005e080088300249c801e08522c1000288803e550b04001c080169f02fbbc80ae04fb48000c,
  0x8001c1029adc811e080e4710001388044044170004e0800d8b0b83e4800c08d2a4003a029b0800780800d81001518805c0800dff475460824a03423c0098082946d000334800a0800065080011b03bf89006e0810a030009c480dc0803fd302711480ae0288a8019a0801c45000acc800a0827013000090801860a3200042080025700c66c808004265c01a20dcc080014080026500efb080a0081066d0000f080780800047034bc0800c09a4851000018805c0806983002830801846e140003408010790039a8802030b9d8006632851c005e0233d000424c526400960800679116b2080a8080078d01689080020803191018ee4801801bbcc004801fedc008aa605f804800801f510755f8834c08000b5080020b025561000614a744004803c57c01709f3f44002a08001012e03708010080017f00e4f0801828a580004808206990007b0801eda8a6400320df910001c,
  0x800827108e00802a084db6f0001cc800a080038b005b688062080b11d000c14809a1b4b6000f008016190b2ec0801a3a777c000c65901400de0800f2900281880d8081390d0006088340bbf2d8003222d1ac000cb22b14006a080089b0660488014080027702a11080240ac3180006028154000a08000c703b8f8804a0c3119100000480580cc4bc0032080002f080018d67780100521260cc005a1000011405bb8809608005d11158848062021dd801b60800d3f0eba1482800a599c01563b7a20003c0369a800800800c95007e688078080314302d2a880d008002d70800407005a49018847ebb8007602ed0400d820ff64000e05885000102952f000082c64e0003a0805d4f00d6ec80201a0f74006a0802a4f0007c8802a08b4b5f00003c8020080235901529c802e0800013143a18c0320814435002f5c8006026338008808012b500115882580800335ae26588062,
  0x80022d02b1e8801208002e700ac44802aa87e00001a96c87400040805fbd00b274806008024af0169ec800c08cab400300d1c1c0042041bf80012087f5c500008480445a260c003408001190800265016bcd031e0801c4500caf882661cb6d4000a08064a3009a6880086618e8008801981800e6080631700566c807208032e902fc68817a08000fb00eca4814e080065b00415880ba08000ad01890c809608002a116cb7880266ff31400060285800022080d9ff00027c802008008691fcc3c80221432680062048b2c002a0800fa30012a080040ad2f80066083808f0004ec800c0cbd6c009e32e1c800400800fa11c33f8818c080001f08003590dff210002081966100031c8636080378d02ef10808e08001cd06006c80c808013df0aa6848046bb0038001e01eaa40014080543500db9480240884b950000648016083827300066080380a67c91000010804808001392db720802204746c000e,
  0x8170e90029d8805808010fd12baa88084080d45f00243080cc3a9ea80014080f69b0031d0812cd837e80016077394001e270ab000d2082943b0001a480120824073000978805408005ad0068a08024080138b00c1c880140801fe1053d50805a08016252da03480b8527acc00a8067854003203fcc800120b0a64003c0806e330198f48010082dc4d000234801e0964e000600800cc736f7e0801e0a2d8c000e06bd38001e02ec1c000a08005c9005958804224df74001208003fb17f3d0805413f548007808014b1000cd8806c080003d68b6e08104042ec802b02d27a80344080ea19002e7080603124f000180800ffd1b29008058080b07b00711080143e51d8001c08004495e3170812e04c7b4012068b21c01080c7c951000004803c9e1be4001c080147102df9c804e08001fd0a3db8803c08003a95f118080262aeccc0046081832f0000a88018,
  0x267e4003c0800bb700798c800c091f74008c0892f69000094800408049e501c35c80360804357000fd8811a08005cb0ab4ec81e805605c000c03e4d4001e118bb000461c6bfc001461792c0010080060d05085c808a0f7d58002c08d6b0053a3b55c4000a2a0af8004808025d900bf288038080091d5d34b8801e18361400160801c8d000d20801e080003b0800139051145000c0800c91009d2c801ab16f5800a6a107b4000e0845d310004308064022098006e080582d00593c803c0be43c00f00806d9300121c80460803335000b58800e08081a7003eec809623bca000580800e71043170800828f4e0005408065210002788048a462880030564b4800a0088c7a9000048807a0802cb30037fc800a023580004a4ccf9400e80806949011bd4803c6f4adc001808000133bd5dc8006080118d1d1f78801408052db001040803c0831f870001b88540,
  0x80006b668f00801e080028d00af64805208002c5424f20809e08033670334dc805816eb6400420800f25001e30804a01a96c00460800e1d00471082e808011e70674408062304b5c004e08007b5182420802808037ab00045080866328ac007e36f0e800ac0801d871383f0807208001b103ca74801a2984980078080fbf30011a882d408007e1005400812c093a3800249a93e0001e08000670f88a4800e0801fb5002848806c139510002442d4d80042c5cdec003a13dcd0004e6ada9c000c08009ad00bf94807a0802bbd00243883240811c7100110080ba061aec006401eda400084f85cc004c4d12c400b619f91000fc0b5a98008a01b314003408028d900114c81fa043948016c0800233009ed0808a16f4040044436e04002a0801777015b808004080065500cc188090301818002a03233400327a9fe0008e,
  0x8004bd0b3a60811008000f101de00807eb70e8400a009829b3000024802a080003d0c0b70807803408002a81d29f001020800239103b7483ae479a50000a98c484002a0809185006648800c08882a10000908006080101f151ecc8008061994000c031e5c0054080122917e52c800a0804be90004e08108080364d0012f080020827440016080065310dd60807a828b84013008018b300147c83f208f1ff100003880043b9d60001a1795cc002e09100ed000030801208010b10b4c9c80060822b8f001320802a080441702f2ec803c0823d400443bf9ec0052081890100016881260803aa5000bdc804438f7f400121a0450002a0c9c27700000480244279f4002a08055a90017c08064794a7800302d5658006e08025190211f481f608000b308002a504cd11004e094d02900000c80420ad6d000740801e070430a8806c080a3730001708016080092b00f7bc803c080008b4ecbf480e6,
  0x800773008624807608259cd0003a880e011c75800c408006850048f080980800a990071c0801e0800269080074f00835500ac0800107194a84807e037a700086085a72d0002148088057dd4003e08003df1221b8811803991800800383a801ba086814f00003c8194080253d000fec80062c86c000040c499800060801337051dec804e08028df0016b080500800ed5002b30800a09d6ec002c7bd754001c080004f142e54805a0800f9500322880fc08014a1003120829a081f15900024c803e04e6b000940800dfd0bd5e8802c08003550132508024081f7ad0012b880d20800c0b0e0a1c80d608009c705aee8806e01a834017e08022db00420083260809cbb00940c807233eef0001e0815ac300119c800424357c00240d7a0c006008084e3001914803204be60003402d918003c08280fd0000c080065adc5c002008004cf011cec80460c5e6800260800ddb039d048114199e64006a,
  0x1a6918002808017b9000e888026080c06d00262c80220811fed002c58801208000ad08001eb04dcc50014080258102155c804808109570002ec80be1cd0100186748b0c0062080035b902ea080f0080b051002a808076491724002c2d0574004e08008bf0415a080641ff7e804c4080008908002570bf59100520800a61166c5c8002080046900e3d8804c033db000620801159000ddc802a1014b80016afe2dc002408006bb00a92c805c08012b50015a4800cb82aac00340e2434006212e4c8001e080157d001304801e0801307326cb080280804f8700084080242fc5f800180dfc98009e198a3401bc0805dad0026a481cc08027a702cc34806c71ad14006e060ef800589b1f180012047334000c0807d3b002a6c800c08469c000203284000d00836e1d00012080320750740016081485d0001b08008153a00003c19df78004676620c01ac,
  0x5b55ac005c08003010562dc814a283220000a0800821002574808c0800bc300524c8010080138700972c800e080083303e1f8804e080510b012544804829e09c0010080176300c42c804e080011b080069d00e9d100201ac570008208010850133bc8080382ea4023e0802405001fb0801a06280c00a60817b93000510803c0802287001e48808a0800ceb0060e483900544a400180800b5100315c805408161fb00225c80200816af900160c800608001991bc4c0802a14554c001008000a3039474800c0807c810016bc80360800c954f939880b008010fd119ba882800ca698003601ccd400b009ae21d000014800c0d3894000c0835f7700052c80120a82d3f0000088030021cc800a20814033000fac8006080044508ade88040080042706301880960800833001b248026080034701d7e08066083797300070c80a29609d0008205202c000e068270000c1a75480016080f54700027c805c07a5b40006,
  0x3108c05d055143c01d099168400186a590400280378e4001a296000002e0800a8b0199ec806c7c04c4002a0720d8000c1ad660001e080008302568c80b60805fbd003968809c080003508001756cc28100661783f4003008230a70008848054080cc590004548004080045d0748148002241ee0003a0803dc005008016af002d2c8054c7f6ac002a06127000424d96bc007074cc04004851684c004408016ed111dc480f60408e8025c08006a10a6dd08098080004705b9c0819e1230ac0046022188025802b4b8000202b124000c0bbd1af00000480581d7c840012029b98000c080017b10a040808c0800fef00f02881122cf6ac004208007cd2d0000802a46b2f400060800c6d037da0802a08321fb00021c80140800cb3001a5481b08de59402e20824dcf000a0080460804d4100210c802c0a02c40058,
  0x9c6981000008802e08027d104dbd4805a0800175b28e28801208032cf020124802008011a72dd2dc80a802adc4003c0fbfe4002e08000ad08001b103edc100b40802263052998801209b0c400060817627000108801a08663b300004c80400812961001e0c800c0800463185ed4802c09c3140078048b8c007c622b8400720800a13002088801e7f88c4000208040b701c328801e0b6ac4005e0800943040f80801e080cb3b0006fc83ec33792401aa080ca3700017882ac0800a670137c08088080022307be70800c08106070008e8804ec2eadc001e08007790678c0801408008710035f88072ae17cc0048051b14005e0806511003be8802c01de30003c07ce880064080980b000210800808006d91769c0805257aee400600588fc0006086b22d00009080080804b3b003740803a08003050800337018aed000c03b91c005c02c08c001e086e45f00004080d008004eb066d20805a08008f50a40f4803c,
  0x80008b080051503e03100ea4ade3c0010040d1c000e0982a0001808003770c9c50802a08009554c2d04802a08002cf005ba8802808003f102c118803803122800160805aef000294818e080062b5ae4808370251e2001ec0808e910046c8802a086ea3d0000248020020fcc000a1dbfe000383e43100048080078d2a53208006458af4002408001bb0417ec8036080163d001be0800608cdf4300005c801c0800515023cdc800808057b500049c8036080c173000260804e024f8c002a790a300010080009d08002ab029e51002608014b704bb6c800a080850d001bf080380800dab5aa84080306be06000dc080004747df48800c08033fd07821080300801ee3000db08044080c385003db8801c8fd5d0004a02537c0042080312d07f1c8800a08052430077dc8086081610300032883b40ff73002b201bb5c0028080718300021c80ea08005ad0215888150080158f00ef88800e0460c40036080017f0137608024,
  0x80ac8b0094b48010080009d08000a3340b3d002c0801b3100212c8016080000d08004a339c00100600801fe101fa40815c080130d30634880e6097774001e080577d012380804c84a39800088ad048004619f2cc00021e5048003c081ba510001d08280080013708fa9080260c84003000004803a01ea50005a05786402fa01d3280026150a5400521d7558002431239000326be7bc007e0800773655fd081200909aef00001081fc01eca8012c0800223006cc080481d2650002608025cf0ae7cc801e0459e800340809931000240801208020ed001fa48032080e63900183880be083d0c900003c800e07522000a804ab70002808011a70954008024080017505ce9883b0a62ab8013608005278ac414805c2a1fdc003a08011fb224f40800c092c4a9000018808c04b6700148080011b2a5100808473e25802880800ce300b088809ca6fe3000020802813008764801e,
  0x38d098005e03c7a400140a8fec0016080035b00f768801a2e63b400520801d210156f0805604a864000c0800065036524800a0800305dc2558803208be5c001c13fc7400380802fb301b334800a08201350014e880060801367030e1c802a08001bb0ac368803841448800161d883c00aea2b8800012080556f00311482d817230c02f2216c48006008332a10002588002ad48cc001e08010e7003398804c092f13f000030803604e92400020800b7b2d2b40801204855400280805aa1001a94802a08007b5003a6880420800359093c9c804e118db8000c080044f00bf4080728248d4000e08015bb00bbc08042034c0c00c408001bb02d6cc813836e484000c0800be901293c8182081961b001108800a0800313080033d00aa65002008036cd000ca4812a0801537009d80802c058ca8014a084c4400220800089053f1082fc08056e7000298800604373c0054,
  0x800ce3001ecc80f209765800580800f590010c8803e01e6a4008e416820000208192c02fe6d79a0033e08049ab0008fc802208000d302df608030859a40006c08055f30144d8802003a858007e36baac001094e57c0008080045d0ed6ec800a080a129001f0880141343c000e808005d5027a50800ea9492c001e5988880072081ffab000214800a080059f3d6320805a08001b113edbc803c08012790033b4810ecef9e800800800b47bcacc88022080025f44f3c4804e08001a3590a488078d25ec8003e2556dc006a0d108806a40800f0737bb3080040838c9f00076881400892be5000038800a55b7ec0018443ae4002408005ab032e148038081fb7f0002bc804608013c3042720802a08021f109ad0480500801885094eac806c479adc00f40803fad031adc803c5f8464001e08000a73f682880082f3098006641723c000a08004430082388068,
  0x810c19000f3c80080568e40004080011b0bf124803048482400260434f0000c0800a3d03eaf8800c0a5160000605405c00420801e4f005c50843808081c7014360832e08132f100036c809c23585400302201f400303c1dc40054030b94001a08001c100c350801e416be400160803659011d48800c08000e931aa90802418d69801c208000c504662c803e0800f0b04d518806601f5d400120805117000908802e080557902886c802005df5c003c0801aa7007cc4802a0803c01002f90807e0eb64c005a08013df072260807e0801bc503135482520801b3b02bb80802808000131930508066082e5650003fc81200d82940092080010f08001e701fa010040049f80005c0801bbf000848808208001d308005c9018025004a21565000fa080357b00a284801e107d00008008027ef00680080c002c18000be0802d9d006ce4806808056f30004fc80ca0398a0003e08020b910f094804c,
  0x80ac6300c288801201a27400140801b25000b84806686e8e000160804f1900414c806e08228bb00041882fa0861fbd00025c81c0080240b0b6cac80480819ab70010ec8038080a723000d8480780808acb0083cc8028b0a8c4003015b19c0032080c24d000ce0804c080b3e30005b8809202d334002208004d500a3e0803802d910002a082177f00030480884f9c44002008001190a8c14801e08045f70203f0801e04ce14009408042c5002d9c80920ca678009408000835688608042095af1b00000c807809fd42b00000c807e080e9330057908038080750700050080e808116c3002730818c0800f7f006e5881e01819c801f87e75d8003808045f50004e8802a95077c0004080040f0432fc802608144ad000130804285e8bc001608000fb080013d051721000e52b1b400240800a49007ef480f40866659000024800e27e75800660802069006bbc80520800a212360888014176ea0033436f5b80012,
  0x4f377c005607684000161b4f8c0012061170001e084054f00012c80300cda7c007a080055d00b7208052b9861400020800397005a688364080c2110003908132080954b000324802a654ca8012e14b6dc0006080319900dfd0809608001250a8b4480ac080166f24fb9482e8136efc001a1ffec8008a680b94002a08005fb080b60801c03c8280024080095f0d1160802c08058a9000ec8801e0370cc002208007090079f880b6035a0400060801eef00523080824361c400b608d6a0004e080b4b5000c1c80300b84e1d000004805e228a68000812b2b8008408001f33b9dd0802847a30002f601d434007001c0a4001e17119800140334100016218dfc00723216c000980c6610001c08040450248b8800e0800f6b014b848096080443b0003d0804801af8001780800c11005730813410c14801d8,
  0x9d0735000010802408003fd03aaa8802a08854d100008c802814d9e4000803373c00cc239f5c0028173d0c02240c09a40058080052f00e43c80ea08006110b520081b00800ef90a54e0812c0803b89004758827c081d9ab0002d08048080007f080015d4902c14002080e76100086c80421aa928000aa741bc000863697c001818cb140016091a0bf000018808002fa8800060524bc001ea3e13000060804ed701019c803c0cceb4004008193bd000354801a0d5338005e188c7c008c954194014e5c539800200b657802109b0f6805980801951000b2880a80c68e8008c8f2c70003a08006b9964ac4803208c75cd000028801e24910400220318d8002c025e2000160800c6d132e64805a0cef40003c1fdda8001405ea60000a563cf4000208003f178bbd8805a276784002415d60c0010,
  0x37fe04008e01e55800c20800191080059300b4d50010396054001a0800db75e6b40807608004d5885f0c801e080c103004c38879408006530039b0808802bfe00012202a34002415d4f4005617d6b8001e08016f90a946c80426fdfd8007008013af01813880260803afd011fe480460877f230000f080680800b930025008012031bd40082101568003e0874bf70000ac800a04eee800060805b2500038480320800a7b00c8c8802a068b9400520801ad500a1a080149516e800c408001bb00fe108048787fe000480800943524190804e080064d008cc480260800fd34d4158803c0806f4d00023080542dc71804e0130b6802dc0a1ea5b00001081c82a1c000048082825b000b508010080051b0079b0800ebfa3ac0034042ffc001e01c4700012082542900113480300801ac90010a4802a1e0f180030075be8000c0800a310018c080c008036ad0200408008,
  0x8010870efcc4801e08053ff02fe2080427ff8e40038bd2644004e080f97700383080ae01c3c400a2080048b1b899083e288b0fc016207f2a800f00800d7928e8e88060807e5800381173c80046080314b000ef480060800e17010a408008bc0d700006080158300317c801208040f7051b008024080059500b558802a08013f3006f04801802e67c00107492bc001e08068c50165a8808c08002590b1bc080fa0801543051aa4800c163b3c001e92b8d800740849801000250809a080b63900addc80ec08002a50307cc81f8036aac02dc081ef8b00037c8294019a7400360335f8005e04ebac003e080137b0010f0801c08044c90004f8800c080195b00144080180812a630018f0800608293a50005ac802608003a90158a880102c93580068043f78000a095a2cb00002480de091fce3000018801a0813aad000bcc80280803d6f002c4c800c08002e70066548012080112701f1588002,
  0x9d9b180024080016f401c40801e08001f304e7bc8006028488009e082634b0003a481545b2744001814430c003208181a900058080dc0c7de8018e1527dc002817064c002608003a900af7080b408001cf09fe78800408011450a85a0801e084a03500006c806c08005277d1aa480fc080004908000d306f8ad021e0d2f980114080f9cd000d7080580825cb7000180801e0d8ec40024080585500192c809008a5df10000248104082091b00020c809c0e30b400766e3cd0002408002a502ee48803e080ace70035fc80820804c210026e8806c13aa90004a08006bb476464801c08010690985bc81d60e21f800f4080069d007bf081700800107080047f02eff1030a08101ff0001a480020abd05f000008806408199a5000090811a08143fb000684803008078a1006a14801a1cbc9800460800db7002e14803e0803d2100596080340825e370003a8802008002ab00d19880720800a131176a48046083ab590004c8808608032f9000bbc8010,
  0x8149ef0005a080480801d1b05acf0800c3d087801340828bc10000b0801008004c1004590807e6b148c0062137bf00048087a4b90000208024080a91b0031888040080ce15004ed88522080a4630003b4809608244d5000a688054080034700aa40802a0801ca501497c802c9b245c004608003a108005f300b86900020daaac000a0294f000021ceb44001e095603700001080700800277010230804420b2e8000cbc9410009008005ad0d1cb0804008000fb02adb080264bb7d40046416dd8000e084a88100010c806c08122d1000a6c8048080715d00eedc80f008627e900002c801c0804e9500dd4c8020080050900d72c809004b10c0066240950016808000c53084a080700843c0000c08006fb00496880320808dc500093482ee0360b8001204a89c010608003d1c940388062a9c24c027c0802dc504a6cc800c486c8c000a0800f5915eaf080020805e8b002d5c8064080136d0112d4807e,
  0xf2eb000240235c800aa0800751005654803a0adbe00050087c00f0000408070080051b19bea080a8080022d01b87082dc08008ad0072d880660abc92500000c805a08053db0092e88006080db9100336c80020801ab103ef08803608001f70544f480ee08142190004808012080be2500021c801488cebc0064554b1400de0807d45000750835a08028c0008097b140042022568003c34e55000220821b5d000414800e0800a6304ea90806c26a368008a0800eed002be480a225c7e0005a4cfacc00180bebd40004370a7c006806e8cc020408002c508005a7009b6d013808005d5009b1480180801633009afc803a1a6b68000c08000490dd3d08090080b53f0001b0804208012790019ec80060adac000360800107056d84801e080e6e30002288044483110002a7e8c44016c3c91bc004201bba0001e0801c5512176480261992c80006080085100958c8016,
  0x800d7900ed58800c019d80001060e3a0003e08017bf000b5480280804879017ebc8008080003d1410d481b4080036d007efc805004736c00d63f18f000ae08097cd008e7480a208003df0965d08014080083f93f6088018080af4f001fd8801e08024d90018a480be08023b101242081c808001b708a45081028a51e400d21c228800246c27600428086b39f0000d0802408008db09dd08805e028b6c000804228400300800c9d81985c8016080baa3000c3080a40e82980060080112d04c0b8800410000470e74e0805608004a308d52c8018080107900331480220454800006080065b025944806208085cd0002f08006080698900d814805498b07c001008013af001d6480b6082c9fb00073080580cce40000e08044bd003d34841208009e3014e80800e08027370344ec807008020e7026d54800e7af228001ed8e25400400807fcd00306c8056080028122900081f81a6d100006080115f00bd94800a,
  0x8057c500446c800a3704580006084d16700008480720804ded00244880868e810c001e08034f10646c08064080002f0dad788002b7388c004c0801ad50408e4801e13f1a000680c461000c41c9b48000c085119300009082b808004d50318c080200a9d80003a773e8c010408201a10012448028081183d0003b4834e309678008002e048000a1ce74400260802dd307cf8880b8080028d00f0d880360803d7b02a3e480b635d1300048081d4710000e080066fa1cc002a21a4800034080306701ba68808c0801741001d00800c0849f49000038801e08009a3039a64807e5e3fd001d8027000017c79e8d8000a08003352ce914807e221d1800743e79b0002e08006530d5e1c80083a1384006a080f0f7000330806e01db9c00420805b67000af08354080107b00c298808e02ad740068034c94004c0800df30011f480540801aab0089648002,
  0x2e4040014080891b0096bc80340abd4400080fc16c003408006d9051b4c802c080052f0be89481420800043918c0081580801c330107f080960803e2f01b2d484f00809e33004d048096083b7d7000558801e22f71c000c0802f51030cb4802a023010004e08084f10050dc8020080067903713c8012052850001c081320b0003d881dc080103f0d8e8080300800c0b0e60208024025c2800c4204150005608591010001cc8034080bfb900018c80788462f4001219edf8002612745400400f2e5c000c7c4a3c000866da74005808010a5001f2c806c6ae0540018082315f0006fc801a36e008004c0802cef033690813a060574020408051a3021a3c82d6347d5800700800b7b01540880661fb3fc001a0807ca30005788034298bc003800a16c000220800611003c848002080092f002fd8800a08008dd07e78c801801f5fc0006080830b0004c8800e,
  0x44709c0098abfdac0402225f88003a08001c14a0bec802a37b900001408004cd0089088022080031d53004c8096080033d0662b88012081c7d100162c801a05fbf0000c0802b4f007b98800c08052270030a081b67d2f1c006c0d0edc00b40801b470238cc80f6632a08001008023dd10de98801808002e701426880380e9e5800160800aed003b0480080ae2a40052080acf7000f4880ba080bd5f001f5c80ea08008f9006f6084020805d170167dc820a08114a700016880545df9600062080094906f58c8102080071305ec18800a0803127006324801e06b4180014026a2000040800d6903895880a415887000a20805ffb00385480181ffab40004080038b00414c800e08062fb001f48808835c9b8001408001c1016240801004dd6000080807c070091308030080049d05753080406e5fb000c208024b5001a74813808014d50024a48036166a50003c08019fd167708803a,
  0xa5e95800260e66cc003008005d507e5fc800608509000600800dbd70ea908028080011b113a00800e08006df94bd7c802208016a9053a60802408024cb012018806c03df8000a818cbd002c4080a10b00064880ce6bce7c001008015f7000f3c8066081c427001da080382cb25000428138fc006c08003c701b374802a169f0000600ba04000ca08019a9000b64845c08031190067a4803e160c88002a060a94002a3fb1b000060804c73009074800a08007bb106cb080320808f230002bc80123d424800066a1b54000609709000120812c1f00097c802441c8cc0046870be80042080164f0c78e4806808000ad0da56c804e0809bb70006088082080013311a5f48012080017512c00080b608605e700005c800a0a3680007a5c2ae4000603d180002a6e5d44006623f9e0001c0802cb3000d6880260651bc003c080023905e7cc8034,
  0x8005d12669e8800e080032912d364800a216a680024081b2950003c0802c496e28004e0800aab899314800a08014cb001b188020081df5f000188801c0800a7526d2408006080008308001b112156d002a052260000ec3536c0006495a4800a8082139d0011c8802a3e2ed4002808005b3260cdc80322ff12001de24a584000e58ee78002e104db40074080a1530004b483780cad2c0204080102b020e94802408046c90031e48010057e04006e08029d5006b0880400800e8f1b41b880680808351010378802a0b7a84002208003b90b0ca0808a1516740012080002f08000476f7bd9001208fef93000024809008000830a7c64801e08021f5003c18804e08019791f8894806203f4e80180087c561000178825808070c7010028801008b14990000488066036eac00201b025402fe080013704b9f0810e1b57540024044eec00600801e95035cdc804802ffdc00480197c40012,
  0x803ae5005fd0801805ad80000801b530005a0361dc001ca1892c002408002414fd214800e08050fb0003e08064087198001408003f50320b0809a518c34005a080326f02ff88801e0815e470010ec800608000dfcc4b00802a08002931c06ec8002c93238000608016e11ab174802e0802a8900174080320803cf702c2dc806c0802e8503d454808a0800a8bc6485081e4197e38010444f36003e204a2d4004a081758d00164880101373e8012608002ef02724c81dc7862bc0006586598001e089ada100001c80540807dad0002148022032250005a0800d5500167480020800773010d48801208653f300002c80060800b57009278801008005c9258c488036080262900651c801408024f5003e5480700801b5900300c800c03c3b40014353794017a08006cd0033408442378f0c01bc080413b04a96481fa0801f0d021e3081900800e756dc590800ebb55cc001c080275300de0c8012,
  0x80037100f06481b0d9b4cc00880848e69000234802c080a10f000e148120080b82d00314c801608000a75696288012080018d203c94803604ee8800120800bb715b51480120807a6900087080680375200040b63760003c080a18d000b288084100006d037320806c0802363021fa8805608091db001b3482fe0803857000d2080c8080086900a4b0801629bb9c001a0e7cd0002a0c24ac009402b47c043e080158f04597880681774b80010080085f01843880140800167029de0809008017ff0c8840800c08005db058868801c080267b005a90806e11c21c000c802064002207c068002608019330993d480280802ed30028ec805a08012471feb28809808050830002d880040808ad7001350805408064150064988084082dabd000180806808019790fb150803c08024df00dcd882040800515006e9085a0080a82b00193081620804945000cd4804008027ef001b3c8006080074f002e20801841ca90004e080481902baac8012,
  0x601edc004608003d70056a08030080011b08003550471c1003c036f78005a10be64001e080e07b001f0880082e182800ca16e2f4001408000e3430ed4808e08f3c71000030820c081222f0012688022a0d7cc01100802a6d082b34802e1eb388005c08002e712c9e08012245f2c004e062c2000642d59b800f00804bdf0006a8855201b8dc00182dbbec00507a1a6c002208215590000c0807a080d939003a84801c5a59dc000c0dfdf4000e1f47e0001e0904bd300001c80361844d8002e07f4c4004408011590070fc8012080028d0306b0800c1682980070056d78007802f718003c080017501b27082d001a4900026821f3c0016081bb3b0004688006421b840008cc43c4001e080181d000b20802a0802c6900062c81fc082932700009c808651d6d8002a0811545000cdc801808003e560b8c4824608025010a5c58801e,
  0x800dd50edc1080220800cfb0f924c80060684c000781ef870001408020650646188028080ec0b003d68800e0bbc4f100000480184482ec005208007d308ed28802c080421f000bf080607b48500022080011508007ed013c7500086aee8c004839fff400420812fd7002d2880280800cf1171c18800e08012312d1fdc80183620bc014208047230004388008523358002a10007c30053d48022083021b00006080561fcd2c002a08025d90041e0801008002cf136680800698afb400d808000430b886c804e080d4e10031f8800c08009e3004bf0805a08002a5080094f0065f5008c080327b00f49c82d008094e700175c8192080139d01d98081d4080554f00a5c880dc080076d0041a080360802353048a14808608032f906299880400803cb502c958807e124a040054080048100f714803c08000ef03ecdc8006084996f000300802007f6c000581fb9300048080005308001010a938100620804a57002aec80880a067400da08003c700de388066,
  0x27d23800120802267000914800419a394001a0857dab00006880ac082122f0004b08044408388004839d9d8001c0802c57027a8080a201c9bc00308c30f4000c03b22c001e080033b02b548806608000494a67b4803e03524001e40808eab0043c885c00f6b0800aea9816400540311440006080848b000ae88006148034001c08017e1000aec800c0c97d4005a11032800180838b4300010880240800d870079e0808c08000d301416880ac9718b00050080569b009730800660821c00108fbadc001a08013df354ad080040c2d180024080001134c1a0c03c0dc938003e4cc0940010080085910907480380890d40046554af0024e081794b00104c8082080025f6d725080ea6f092403a8080469d02846482f687c220000602345c000c081057300382c80185b20ec0006080077341d9808046080051700585c8032,
  0x8035ef01875c80ec20083c021a0542e803680820539000118802a4afb6c002e080023b026f588018082dc550000a8800c080001d08006b910164101c808039cd0011d080300823419001230801429987800360803f5f000484802a505bc80012080c14900472480e80800119133794802c08003f50048048018bb10e40010080184d010f5c801801a04c018e025d00012406b6b8001408010a30038b0803001a270003a029484001e77028000246760f800066994d4001224dba800380b3648d000008808a0efd14021c59019400e469673400a80802e3f05393c8078351d3c00f608603410001e882e208006cd0048f48010189c2400180557c40038080094f00da74804c080076d04299c801e08002870192008018035010006008001b104995080140733b801da08015cd00efe4804c093a55700000c80720805ffb003888804814f4d80050,
  0x19c58003c0812247001cc080fa1c668c000c0801b2301d19c803c08029470032ac80080c28e4000408000b308000f101ec9d001a080d493000230803008016af01853080180801a7d004ae080588d90f0002aa758cc00500800ffd01210c802405c69c00340802275000a8c803e080892d0002f080060c9d7c001e0802d490070d880d208004b10097ac804608096c100754880a20b043c021e081de7900054884f2080008308003cb04a53500407f767c00f670df88002a08001b1b78a548018080007f0334a4801a0dec10003c080bf930001b880461e2904006c0801e0700447c801a08000a72a90808040080a6f7001b00800c0800d0f021f48803608024f5000e1c805608001d3080022303ba11001ea9699c001602df180008080352d003ea8804e35074c000a0803e0900058880c844705800180800827016f788030c68e7800280800841006c48801204fa340084027a7400cc080baa10003e480f0,
  0x890581000034801c9ddc94003c080161b03a23c800e0800647086b58800401a4c0001403fda800220802849000c848012081fac90002d08018080089b005d0080900800f4d2f5f20802a052314000c080268f00c1bc804e0800d8b5edd7880020800241008f2c8076019848005408001397232408018080028107e7b0805c0810dcb0005c880343b9a3002064d03b400a009e82c00e0080161503277481000800035080006d8057dd020613c508003c124d60005e0800223009924810e42e088002a0800b2d014cc4804e1bbaa801cec10d34000608016cf000a50805c080064123ad78801c041a0000262576bc003c08003d1030e5c801e081112b002f008024080139f003d588012099b8ff00001c8084080467900375480a0045d5c00aa08008bf0a173880060800017977b4c80760800a3d153c008086080100f01de6480d0081b16700102c8174082274100090c83780800773003d2c8102080049d0331388020,
  0x80221b0074f4801e080012501ed98c0480801609039c78802602cfec001e080075702a440803a0808fb900089481460800a81001fc080b20801319009f0c80f20803071000bf880429da56c0004245274003c0800c5b1253dc800e13fa98000c080a3510053c080160800e5711f5148030045204004805df24018e080aee500093881660800b3f0014ac82a20abc6800580df6380168080969d000618809e080bc3b0007f4800a08029050021a8802a0800df3471c9c8032080095f00d7508004105f7800380800e2107f37880300b2a151000008806010730800064049e40046021fc00072059c1c00360d0590004810176000540802b8d03cee8801a080042500a604808206c480002c08009894a1c98803c11f9500058080107b021f008092028f5400f008007d3011bb4827608085d3011cf082ac01cc48029a080359b005e9481bc081d311000a84800a08173a70005b88032,
  0x4d9a44002e0977b8003c08060bb0084c08006080191b002f7c804e08311cb0004f8820608039230038a48298080068500417c819402845402320800029080250816808020e30ae600804a0800611021484801e9a969000540802807003aa8804c0fe4f000140809af3000458806c08014a1000f70801208503bf00006480040560dc005049468c002408012412a0b848016084ca7b0000308042080083308d1d4800e03973000100800d2d00321080180978c000b4080085f001de88032080c133003254808408479950000a4802e2373f0003c08680800bc86b4200168082f7050000b081a8088c80000219faa400280a95f2b00000c804214f2f800140829957000280803a1950cc00ae08005bf05d630802455dfb8037e0804219001974805c0b9bdc0060061d14004e0808d9b003a18808e080022d08003e500ede50116082ec030003d080cc080269b0e4cb88034080017b025a10807e,
  0x81d63f0007b48072abe318023408007731332d0808a08b5ec01a40801d390086ec80a208058d5000c1081fc180000595c568818809309cd0000388046080163900e214800c0800ae700c99c804a6cac90001008c998b0000308006045dbc00500800949033d4c803408009e30025d4800c080017b6ef57480ec08004cf172a14801e02297000364899bc003601b9f8001608041330006cc807a140a58000a080357b00b8a4807e080092347c9288264080005908001850f4b0104c8080dfc7002eb0805a06522c02d6080004906ecd0800e08008dd002ffc804e43e2c800246521300006080b7290004ac805a36e030001e91e9f40006082de3b0001b8803c08079d9000f508036227d04000408023f30045b4800e080050b30a4008028272250001444e978002a12f80c005aae5f8000409e3a00005c0518d800180c10d80040024348002a08002ab02ac9c8098,
  0x2181a0000c0f5fc8005835bf68006e30eaac00100e91fc004404193c0462121f30002808008150207c080141458f800460805045003c9c8006485d00001e04985400fc039084002608000bf080050301888100400801d21006000801e02c8ec001a0801a23002350807c0800bc302f1d882424c036c0042080741b0006d080100800493004c5080420c7a4c00120959b8005c04c4500078080010f080011901b761000408109330000d880062f8cbc0002080018d0b68d88028b33ce8006c08556df0001e0801401f018000a2d2cc400440802c09096d64807c0374ac02dc04de8c015c080063d02886c803c08253d500009c812002d744002c0c1de2300000480100a9e8400140515540016842af0002008044fb003290806a03512400021457c8001004849800200800419011468806c0214a00042,
  0x800c1100303c809208007c30101a88040564a080042c06e94000803bb04005a08010c917cb10811e08001eb4a35a48032082d1910000b0801008002bd4254f0802008020ef02de30800c080259d00c4a8816c085620001a163c7c015408007c900d37482ea18ba5002560847cd70004a4801a0800aed001f1080182cd92000168c6cac00c008001af0800209016c8d00068ead18008c0d2fd0002208043af0019a480320e0f78002a33afb400221958d000900800a9f00fe708042080011903603c80140806f65000874800617a1b8001c216900008c0800757017248826a082fdd3000064801c080003d08000c50fa915001a080136d000c98801c08009fd2fadb080b0167ef0001e0809947001484807e9e2088009a080035926912480ec6b5bbc000a497e0800ba0800199bca624800208003c70d4d4082f8375ed001d408002dd0054d88026087db2500011c8010527d24000e,
  0x294c9c000e1e4fa8000c08e6cf50000408082077f34001a476648007c22c1100006081177100012c80e40800ac1249e7c808c080832100100c8202082f0a500006080081a67b00046081f73300029480a4022e74000a0347e80060080614b00034880300800257342eb8803e080cbdd00058c82ce213d50037468fde80010539ef800363decfc0026080002508001670bbfd1005a08004c703e56c802208412af000198804a0dd894001e080f9e90001d8803475b700033e0800a8b0f2a1c800c08004b100653c801e080b11d0001d0807862aa4000127002ec001c0812a37001fec801887a7dc002a1f2360006e0800e57002074806a08054490004b08014080163d1270288066289bc403040807eeb0001ec811c0883d9d0000348022080483d042fd8800846dae800940800f4f2bf800802a3800003d4de748084080018500dfa480b00800851051034800401c01400c0,
  0x80055d006314803c08004e101187c802408068e10041d480280834e9b0000cc800e02b040002a1ccbd400902e036c00ba2841e80018080c9b5007798803c080289f003550802a080100f0959d48034be6134008a11742000ae0800b2937c3d4802c08077a7008b7c802208003294476d88026080079f3b65dc801e019820000408009a3011298800608009fd005e74809e0852871000110805457ff28003c117910005234472400a8080863f005394801e0801e2508b14080442fda7800780ac28800040801c270237c080085d54100024028e58000605092c03e23275b8002c080099b0052c0854c0808a0b0005d880100982be700001880b00806db1001838801608007e100377480660800eb70011708032412c9400583d907400240821bcf000864803e08000e908001190f5e89003c2391a000040813339001398801e080e81b003a2c8024055e2400180803d9d0043d48018,
  0x7debd0009443a9e80074cbb7600010080035516f200800608119e7001284801e6de7c8003008641cf000048808408007eb1d9430802c14ec7800463d733400068619600018242e5000424364940066080003b054d2080140837f8008a0802fdb01de3481028c1920050e0e1bc40128080041b0048d48024021c7c003a08005a74d36e880200c38a800420433b4000408005cb00b6f4801408007e1022e14805e080a9df00a158803e036efc007c08009712ac05480f608000c70291a88072aa156400740800dbd0e895480b20a3e18000608422770001148024080c3830006cc802a0800f0d003a5080380802b8d0042a080400836b830002a0805a0804d0f04017c8032111968073607598400063917700092080131909a1148012080048b0800565003de900060861ab300002c800610b6700016080346d02070c8014080102b022d9c805a0816a810005f8801e,
  0x1c2b3c00480800aa904cbbc800457101400aa08036f7043d68803c08002d71cfc6080b80800191019110805c050a28000c21eae0001c080020b249348803208001510d1344803008070790004ac807808005170599bc813c03f84c000808066c500047c8082080394100b6b881aa7da75c049e05a9d8016808009590155b8802a080214108478c804e077bc800620801acf008bcc80fa08011fb0f08a08018082e83b000150801e0800049080009d1ae76500260f4498001674820c00140800ad9025174800c0bd83230000048012080dcb5000508803c13c3a0004208a77d900001c80a608001cd087d5080141b7568000608016cf00274c804e08690df0000808048100002928b1d0808a08003350044ec825c10238400f20806c9700c2c08252154a9c02e806f51400de0800757053050804e032b4c003c53e64c00100806ca900234c80181735bc00120800c1103dd88801206f5ac001a,
  0x85286b00009c8032080219505e34080d20804bb5038204801823d4f40018082190500025c80a0080071f00537c80a8080289f013344800801e3dc004684e190003c0802cef0069a880685a155802c45cddc0034c080041b007248806c1fb090006c08024b500223880121c9434001e0802d9d0401888038045278022603275400f6080535d00be50806e084ca4d000064801e08006b9058a98802a080aec5000bec80a80800d0329255c8004080040700f93c8032367d1800062a3514002a196a38000a081600f0010148006080263501a1488078080004308005b3075d69002001c6d8008e040464000621969000f2080016f08002690a279d00a25904f80042befd9c00ac0800a61044c6484bc0810e4d00195c82640e63dc0026080062b004be08016080055700cb94805408006cd0024e4805a081a7f1000d0880060800f310973d4805608027550073a0801808b430000a8f3cdc002c,
  0x112bcc012001e42c018c0800047080019903a4c5003207df38000a04ec84017605634802040800a8104f45081d808002dd042cc0804a0804417006d7c8058080007108000958b64dd00020809ac30007d8811427961000280800a933fc780800e0b99a400060800259034648804008001a578c888802608019cf02bf248138029fe400420579b800406b3c88001a461c84001e08091c10021988052080035908004a9004d4d00380c76101000004803601d5a8001c080963500069080480801e01001920801e08033fd000f0c805a0856a1f000090806209f2a4000408431b700039c8042080010701da6080660808ddf0094a485ee0824ecb000bb8818008abc0b0000188014080159b05fdd08060314930000c080403f00b4e8801e36a78c0060489f74000611ae5000180801e07001e40804608005cb54f1ec80b408001af0330b4805447e6d400120800b119d968080320805347026df480580800ed50060b48024,
  0xfa8e800dc0801a7b097ef080fed6d63c000a08099fb008ee080ba08009710842c480d208018c1017fe8802a0804919047d6c8014080b8210037348114089ecd100003480108e3df4005a08009a9005c1080720800b9b0025d4806808015bb02d9f480060801d990739d0802208000e503471c802a0c5e38001a0800b6f6c549480fa08005c900645080684932800078924470003a08000fb103e5482ba4f20b801b6081af9b0006ec80661e3f70003c2f6cc80004175fb0004407833800101a1d38005008ca980016087052f0000b48030096b06700000c80ae0801e71010ec0800c080bd710005e880a8080092315af38806e585a94006a080102506094880240f44a000420c5184004808006470ba87c803008010af000fb480020802573000ec88046048d440044080091d019334803aafde2000a2080008b02a5948026d3c21000342cb7580158080184d1adaa88082,
  0x801ec500193880140800b5d0a49f0806608116fb00490c801c08066b90002ac804a04caa80042080234005e080057700d8d880740800a8b4ef23080240a2e6b300000880120f5a2c005a2a9d90002a08261f700009480ee235bc0002a080312700e8d480540800089080055d02a5ad00140800bdd6b467c80100800139080042500cbc5006208009a306e6d88076080110b02f54480960800209080064700d3e101940800293009fe8822202d154037e08030a90016288010080109d002418812c0b9dc00156a609ec004e0805dd30007f880200803d210051588012080006d4f66cc800a08000e50f1e00802a0800e3506f834800802920c000c1ca7bc001e4f3ad8000a4e222c0026082d3d300048880ac8d30f0006008002330133508020513470000a08035c30023dc8084061e8400b60800b3f0dcd1880300800ab574a8c8811808f60730000188102351c5402a224a6700028080263b00102081400477a0009c,
  0x8293d10004b4802208006d3340a408032090184005408057e501111c8058393654001e0800a97004a888086055f9c00422fc58800220802e93047d54800ebabf780004080c02f0066f080661ce324006817995c00100806fd7001b84802c053684029a0801b230008f880c4b829000072c5463c0008c527240006080044f21a000806a0801d0900a29c806c10ff7400bc0800e59038dc480ac080a351001f74843a08047390016708030060250005a1480dc015a44e8a8000c080015b04ecf0800c0655f8005a1fe48c00440800b1b002b3480120850e9f000088801e1f3bd4002e08004ff005b20832608001f3053fd480180800abd0020b4800a081285d000c908008a19380004c080754d0007c8802408212330004e08092023d3402500805b010029ac80f80800a851e8e6c80400814107001c2c808a085812d0002e8804276a40c02e4080025f14603c800a,
  0xd80ec400b408003a13ec1fcc1280800c2f001bec801808239a500023c8136080001108007f715f6c10060080016103d200800608302990003fc80320800a491a92d0802808003e5008ac0803e0800f4700abbc807809a694001c1d1a8c00f8080354100056c80600800f4300bb8480a805a86c00c6080033b005690832408003d1280c488030080177b0012f880060816b7d0006c4804c08002e301de2c806e07b5c80072126c34000438e25400785f6d3c0012080011b0800175064cf9004408f8b9100002080040800133013248801417f0300078082a5a10005c0801c0803e870324d8800c0a3b90004e0805747012e94802a0802e3304b90080a208032ed000bdc802471bf7403ae32ef98003e052264003a0803d7902a31880300804729001428805a01c23c00540930cc0030080dbcb00015c8002080127d0057c8850804b0d8004408000d30136f0801207c96c0018083853f00014c800a080da590002888002,
  0xc8214004e0311d0001e08035a102d90c8078080b54b00078c806c2395ec00a20802fd105ea5881520414c4005e033318001808037450022f880720678b4006c84fb34027879e7f40024080e50700343c802e15e8c8003c08c8500026080377503e9e480a808005576f21c480220800427ae5a90801a08019b1008084801803e7bc00963144a000222dfffc032a0927d4700001880fe81557c0010291aa4004203712800180802987002b6880320802d610af40c80ea34ff0000ca0aa6e6b00000c818240c7980226080025907b8f4801e0800c07005fa0804414baa8005a0800c310035cc807e080f24100086880040800f7f004da080b00800a630df1c0800a19fa1c00124f8f780044650180001e0802f4d005ec4801e044368001c127c500132080047f075f9c802c02198c003c08004a30056fc8130086a6c0114,
  0x80aba70004e080ae7b9e3400324bdb200016080025f03744c8018080443b0520ec800e080189d00182880eab2c01c02b80800fa104034c80480ad50c001601af880092080227f04fd14800a466dd00036080725500c66c805a26e83000060bc54400780807859000e7c801808005290066b4800c080a72900138c803c08001cf0800305022d65039c08000df080010d025ee500c208007db131b78812a08006a301377c800e064868005e0800e27746bec8014025d0c000408024af03189c802008037a903fa64801c08006414e3684801203dc20008060a060010608011590024cc814008012730f6acc800a080003508000890ac801003003d7a00074065f78008201c53c00a4084344b00007c80cc08000f101aaac81427fe1b000680800d3f0399808006080e171001294801208020110024b0802a080052fb46854807c367a4c003808014a10a036c818a2c2080011c03864801740805117016420800a,
  0x263290018c2807d8001608001a5080035501c14d003c01aa5400d402f4bc00340801df51207bc8036086a3730000d880202c9a9800b8088c5e50000d8801a080cc9b0042f484fe0800815021ec8804c676fe000060808d8500119480180807ded00b76c801211be00002408081af0001c8805608528ef000284802e08000e3080024b05a4b1000e2ad664001c2abcc400b6080006b08000fb413a5100300802bfd08c750805834a760010e08010fd00317481400215d4000c08006f7048b6c804608006df0085e0800608120d300294c800608006830b5e488036123954000e03e00000f011fde000fc080bab500111882ee080cbff00011c82880c54dc001008001df26e9ec807208001fd1b0588808c036be0000a1d1a2c007a0800c0701a308807e4f1e24007c1661ac008c2b2634003a218c28003808089f5000248800ccb273000164a292c00600806d0f0076448042,
  0x5909c000304c95e0021408006490063d88012080181308a15c804a3800002a6afbac0280800833378690817a32c1840194080077311910480180abd84004008007570023c48006c2dfd8001867eb88002a070584002c0597ac03480cc719d000004829827057c00240814140032080a6df000c10804c080094d07f1588006acaf94005a08007793b1ca8800c08131530002a080740803aa50043b8802408145ed0038f08004d6e07800480801c2d016b488002080f4030000f4800a08000e300fe4080083fbdd00076085756b00006c80240802d07009f54803002e74c00620814ee5000668804805099800f614b9fc032e0800013080005919980100120800347005c1c801806f36c00ae0ffe7000b0035f30003c0800a310f92a8805e0800ae715fa5c800c080062b03ba24800e08001cd10c748802201d964004808867f700003c8014080095500d994817a7418f80144,
  0x80034701eda080b808436b700027080188ece0000200805fe300bbc081e0080064916fa00838e080a1c3000da48024080004352289480360800d81009cf0802c0a7038004c07dc4000381b7ab000781afea000344d75e8009603183c003e099e72d00001080d00800f3102013080c00814233001fb0803808011fb0035c0809408024d70019f8800c080004708000a71ce301000c08000fb08003ad00fdf9002a0e0d3c00260800137363818802e02c5bc002029200c00542675fc00ae0295780016081dd5b000c6c80083ad05c0172317c8802700e5968033c0eff10011a10dcdc001e080169f01a340801a6a9324001e07cbd0001e27ba2c00360829767000248817a0802fe7051cd4800a9e106000500800b7b84bc00802a0802af1010e5c801e080016f1d3d108010080025908007e1007a11003c08090c5000c48803608027190053dc807a080160f003d48807c01e1800020,
  0x803f0b00f0b88016080137b0248dc801e9d992000240800d5503022880184d0e9800380848ff10000c8801202a23c0004080274d00150c800205e028001e080005908000ad0980d5000a080df730001c8800e02890400222bb918007a8e544c002e0800bf5498e28801e092a22b00003c80480805e850081e4800c080bce1008e74804208000e5017ca080300741000024040458003008136f1002688804e08002a501fe3c8050080201d014884800a0800f59343de8800c08060ad00225080065d75240072080009d0cc000803208087c50096f480ee0803001069b4083b4092252b0000188318080625302005880c0082bc790000d880440800e2f5d48a08072083a0d500004c802408002d700dc64807008015c500270c8038090c96300001c802e0212b8005024756800040724e000560803c010014fc802408008f90033f480041d92ec012808000c5080011b37fdfd001203e1500024555d88006c08002690088f08138,
  0x984e1001ac050bb805320801367078e4c80020e0110001003ba9000320c1c0c005a057b3800220412ec005608007b5002668800446c020000c0802345001c38801a728044001c145c5c00b408047890267548002080cb2900163081026f87140018080ef2f000fa481481e67d400140803cf7000e74807208000290bfe60803a080001d3326dc8074081ebc900007480160801d350037c8800c08000e901038080301e14a0000e08016db003a048042080010d0800185088b81009a9b0904070e08006f765f31080440801cb70008a8800608013bb14c3e4800a080075179c3388030093e99b000018803801a188006008cfe510000688022082bded00006c801e0436f80032080432700131c8042080dc6f006550808a08b8f0900001c801c08000fb0c9e6480140ad94400520807091006a9880060807aed009f8480e083a4fc001608005fb00b880801a0800e3500781484ce080007f08006790360110534,
  0x810d1b000cc880fc080003d13bc80801cb6deb800060806e77008d84806e0800989002d2080041ae4b800060805d6500ab8480120ca518004808008150083888014080ecbf000110802802b9200018080050b36c690801e0800fbb020034800608fe761000048807e142f4400323ddc68003a089a2bb000024802c0811e6f0002a4800a080332501ab38800c0800d03007b90804a08017630015dc801e08004c101258080160800fa700812480545f2b5401b86cf97c004c080187700fc6c805a635f10029c0db6f80124080280303cc30823408000a302e398806e12878c0046080044509a8608072a94724000c0808f1501197c81a4080f82d00038480020814c1d0003b8806608008db026aa480420800233067b38807297702c001e0800e570a64488006081716100152c801e0b7020000c8a42b8000a62013c0006037638001e08019970019ec801a180928001ecbdd0c0076,
  0x8afd17000054803861f5d4002296f0300006080215f00107480140800f0b228d84802208000350800053053e69001e30b34c0032c695680060083d2fb00008880ea024164002e08094a50003d880a4080042d9c1cc0825c080786d01300884ca08b451500002c81e60217d8000403d020002c02d148002403b3000006068c8c000404920c00b0080e7f1003a7c80108c5bcc001e02be30001e08003f1065964802a04bae0000c08006cdd5157880aa12c7dc00b80800cf100ef7c800c050244002a02443800020decf40010080029311af6c807a0729400028023310005a0a670400240809b170002f4803c080017f08003d10117850036085c089000030803802e6600088080368f0011708006744384003e02e9e8003a334adc005a080041b06162080f008001af015900818e47422c018c0817fb30001ac82e20297c801c8,
  0x31e48003e1e3434001008003b300b76c80fe080021d0d310083462168940018ce112c004e221418000263334c000a2cb590019804656000840801f7b00a728800808563210000f880060800851037afc800a08b2841000048801a08125a100079c80ea0801843082de0803c0804c4b009ef880540801ad7105800803a06f1bc013403e7ac00ca1ddf30003e0800cc70be7cc802a08019a307b64080640b7c4800ae08000657376f4800c0800dc700477c80200800db7246f2c803c0e912c00600d7e94001e08102130043908070080005308000d3088ef102761b4554011a6fc990003e0800b2902c5b4801e152488006c08b3ac1000040810228ecf402c80800e1d002124810e024a500006085d51700018c800e086172d0000b88118080f2930002b88020075f9800300272a800121b23bc00040212940030080027741f28c80140816e0500014c8010,
  0x268584000c08032d1001ee4802409a2cc00840800a3d00d0148096bddba80020081f5cd0000e88018251f08000401b450005608034f1000fd4802404e4f4000608167930027b0804e0800a7500fdcc8018080ba7f003cc4803c02a52c0028272f4c005a08002830800313029d49021e08006ad0dafb481780800b4701557c8026852df0000408033eb015d08800812897800300800f59003ce880066df2dc00420802629000a28801608006f1002d9c806608005cf01dd90805002a07000f4235ff8019a08009eb004f6c81bc96001c00be08068090007e0801a08003cb007cfc80284dea4c004a080ebb7000428806404fc8000ec08000df135c38809a5334e400140f656c00240805cbf00047c801002fc94003c03048c00140800d8102b30c81661d7ee8027e0804bad0003d4801e04b640000c08059210092c8803016c94800f40804b490271e08024,
  0x1160e8000880a058000410a94000120806817011634801296df0800500816ed900212880820d41b4007208035b7000d50800c0761280054081e5bd000810800e080178d00098c8468080036d076304817a0932500258080210d001ba080103ccf00001e080c76300921c804e0823f1500049880300b1fa8001208001bb033f3c809003e91c000208000e3080058f0314810024059b2800404d6a78002608001c1746524801c0800f0b00882c808a026be0000208005ab1e8764801e080009712016080584333b0003808000610b924080f608005e703c4248052080003b1f9ef081980800083080026507cb01003c0800e75300f4884e6081a8690001ec80062e4eb000300800607050610804808000c514ab4080483e6910003c08069290024d880080803cc705c69880cc0803347006410805a14ed5c007208004430045c880040805873011010800c08000ad08005810176e90056080035904bcbc801e05b4f000ca,
  0x800b11004c90805a080163300a8ac80220800b9304cff88006080004f0b4a148018867a8c00b402d02400083033a4000a0801369002250800c0800a5740b468801e0c12240024047f7c00842e2b34004e24711000f8ac92e001fe080e243002054804855123400d20a6630011a0802c0f04427c83720800f2508f018820408001b1080033704b551006405467800180895b5d00004880060b30c4000208000a7131378801610611c00566006d0001c0c0018001a0802e0100197c801c08004cf0106d4801239280800960802669036dbc803004494c000caeb06400622aae8000640806d3f002388800608004c10af1ac8038029c0c004e0802d3b00a2e08016080063d004d1c80f01318d4000c08011d100ca74800cca74cc0006,
]

theorem S0 : RSFrame.seg 52065175000000 52065175997804 0x410400000110500114000114510000455455015551555515451411550404551455145551554455450515551555551455515555555555555411451551555551555555550455455555551455555555555551554451555555551455555455455555555555451455555555555455555551555555455555555554455555555451555551555555555555455551555555455555555555555555555455555551551555555511555555555455455555555455555555551555555555551555555555555555551555555555551551555555555554555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065174991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065175000000 52065176000000 52065175997804 0x410400000110500114000114510000455455015551555515451411550404551455145551554455450515551555551455515555555555555411451551555551555555550455455555551455555555555551554451555555551455555455455555555555451455555555555455555551555555455555555554455555555451555551555555555555455551555555455555555555555555555455555551551555555511555555555455455555555455555555551555555555551555555555555555551555555555551551555555555554555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065175 * 1000000 ≤ n → n < 52065176 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065175000000 52065174991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065175 <= b) (hhi : b < 52065176) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065175 52065176 RSData.cov b hb hlo hhi
