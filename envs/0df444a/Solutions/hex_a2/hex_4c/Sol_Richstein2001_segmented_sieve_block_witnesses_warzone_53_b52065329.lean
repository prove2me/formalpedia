-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065329
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:19.544504+00:00
-- url     : https://prove2.me/submissions/cd19745b-8420-410f-9142-d9469a862c41

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065329. Every even n in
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
  0x124674000602c38800203c0f2800b2be1d54000e08137290000f8803a080014b043b84802a0ac7d00002697dfc00300cd454004c0815c650000e4805a0438c000c818575000100974d000181345e00036080842500a2cc80200802a2f05818480280802e93001b9c87b602ad38013208008830e8bb4803c0800e170e5df48006080008905e0b0800e03850c007808044f90476a4807e0800a491ed598801202d23c0010081f47700009c8032080011500cbe080280a75b00032080007f5067ec8030028204001c48a9a400120835521000270802a080095f50687480020805345002618801034be28001811812800420a1544001e110b680038085f9bd000268803a0801bbf0fc75c80080800e2f00346c80302cb73c000a8e6da000060800623080074f0032ad000608004430201488002082a4d30004e480c6080037306f158803c0800c5f001b809604,
  0x1722a0003c036dd800540804087007540806601a5cc00300805873000e14813c07242c01bc080020b07b7a4802a0800a7b00be50803c07c9980014059a100018120800002408001751bf238800c0d2c20007e568a8c00d6080081502d6a881be08029a106a04c812405051401ac2e23dc01065eddf000800806401000710800a080214100231c80540800e270014048080080136d003584801e2be8c8000c08789c7000040800a08004b109686480440800b030055b480a008002dd00f6cc8044080373f00055c800c0805fc009a0fbd30002c08a8d85000038802e0800ab515696c80624b2848006c08000df0350c08022083097f00011481160991d0000a0802665047a24819208037ab0152888668340c5800100800a6102104880020802a65072a6c80346a8fe400bc0801139135b8480060812779000ae8805e08002d704d61c80060846b7900009080144fa9180022,
  0x80014b0a1d0c802608019a9022370804e08016b5033a04813e55a1c8003608064c100032c802e021510000c03c528002a0801039016b24804208d8400078082b2010000908020080151f2dfeb08004330e880012080085d03a284805008039cd021224804c2aad7c0066080006108000a717c461005c01eb08000a0800c610c6c848002231550000a07c584003009fea8b00000c801e408d20008402d198000608006fb004ac4807208017bf003e28825219ef540392080e791002560800a8f9ba4001209e3b8001e02da8c0018058f14003008006fd00c74480444b10cc005e080006b02740880740216b00022080019933996c816e082ca530000f0804808002ddbdf6c0800c01fd28002c08010fd0027d0801e0382cc00d64500a800261087f4006c080673f001894802a080e9ef000eb0804808314fb0000e08042046a5c006a08000bf05eae88014,
  0xb17f000160800f250355bc801407e23c00540906f40084080127903c24480360803b890448a0801208015f70b8ae480520800047080007f7bd4e9001a08000e508001c90a67fd000a080017f95d3f08008080031300d180803c0b0498002a080fd67000244803a080028d4512c0814603661c00c6082bc9d0006e8831e08009a9012f5c84541a448c000e2018a800a8080045d0800683006609003408038c501aaf080246f2ec80018913668004e3ea51c00141bce0c000a18e160000c08000fb00fa088012031ca40062087b0130000208048032c30002a08018c7096b148042080003b066e7881080800af100176880760800d8d02493c80da080091d00902880480806f79001a18805e0815dfd0009b4802c0809e2d0004b48046089da8004a0818f250002ec80280e6d54007405812c061886c344000404f7ac0038d82a7c002e021d08004e0278f4002a0802c17000888801e,
  0x2b7298003e08146f50015a4800403909c06a20800ad98e941082900805a2f005290809c1701e8002e08011d1000ce480260801615001990801608000b3043fbc805a08009f5007e90804e02298c00383b00cc006008d2859000014803c0823e430000dc804608210490005a080480802441004f508014239fc800060833f650000ac801e0800fe90b98a08006080032b00b4d4804e40e2f8008e080041b0051848012c512b8002a08135d700018c8014080d1d7004f6c803608004190098b0805e05846406783d1574005a08024d90060f08006080194925785c805607e658000c0813af3002ea0802a01de64000602bfc00018080066529f0b080a0080016f08005d1013171001a08003cb5a7634801c0801d1b00222c801a080112720b87080780803ad5004f408040080a141003b408038090b30001e07609c0004080011b03570c8054082b4c3000114802608132d90000c880541be870002408136b1000118800c,
  0x800083bb39e080c22b625c003085528c00963f697004440800f4702f2e88222260f3c002e08000c509d7288212080010d777fc4801827e83c001608002a562d9788020132b68000a72f2ac002a080026b7eb100806e04deac004208005c9004a60803c086bad30001b880340ab9c000202b2080001e608e5400283089040054080835300512480540805363001c14804809add0f00000c80120801279167910806c08002a10053e88026080340f04a7d480160802359005460802cafb5f802e0080a7150008e881ac080ee49001f10812c0c4b88001652272c000c29cb8c0006285a98011408001671df3a080260800b2d04c10c80a208042230187f0801c08004193caae880626b51d4002a0800751124880804207d59c0042062768001c055440001e0800e2f007074800808121210000dc805402a584004c080166f145b54802a080028100f6608024,
  0xbbb724001c080267b001c5c806816cc1c068a0a011d9000010802e03e58c00080cf5d4002860be5c001e6fbad8000601ce9c00b608059bd0006e080040800115031ff8809c0801b370893a0802a06162c00320800f5b014198806a16c374001801f26c01980804c33001d4c80480441e4001408227dd00020c804e082190b0000a080a808012fd0015b0800a462a8c00020f9f380058b7802800382aeac8005a0800773683dac81ea08007370093f084e008016db012c9080d23209ac0048065304000808387c70000f4806608001af235e808022611b8c001a01bbc80028080d5130001c8800823f3a800060803d85000574804876882400940801541000dbc801e0d07b80036081e0c500075c80380a86940064080eea30045e4800ea019a800060804d290006d4802a0af2580052085f61100006c803810396c000a,
  0xa50f3900000c800e0801c8b001f588006081a5a5000614803c08088eb00032c802216c710008608005ad016a2480101c6dc400184bcccc006e0800a63cd6ac8847405de50001208f66cd00001480520802089129b28800c08a210003208b56f900002c80062d80c00034390b5800620803745000f64803a0b8e6000720b83ec003837e3ec001008005290800989002b75001a080078b0043a8801c0800191066840800c05db88008030fc5801ce0802ce3001aa4845008004810dcc0c805e59d93000481609e0001e080013301bc9c81220800e3b0028a0800ac62e74003c080007f09e4e4803c080013700bff480140800397a663b48054631e2c005e44c7f0003c01cb1800428b2bc4004a080a6ab00040080280854f59000030804808001d30800829007da1000c08bde8001aa6e29c009a15c420008c08001cf08001f70aa4c90048a64ba8006c080025145eda0805a,
  0x80099b31261c8066142970004c10a80800b00804111001f88803c080006b04dd8080060216ec003a0800f4d297900800207a6fc001c0806377001ca48032049e200028045d50005408070ff00031881fa08007d30544b4804c01f014001a10af680036089217f000074802e0801edd01d6a0800e0818d150000a4802208003c7061980806044c7c0003c0ea7c80038080359b01ed48801c0804e9b002220803c021f7801b808001af059918813c01bcc0008008008151fc24080a8080195b0016308028023be0008a1c87ec0002080215f002788810215c544009c55486400300804efb0004fc809c5596ac02f8021d5c00b0071134000a1ec6f000302e53f0004e080013d08003f5012c3d000c0865339000114801e08001a33a680080c60802653007b84808c08039790029548064aea0ec00b40800503006c8480b40800025151404836e036d48006a,
  0x5ef04007008011c3003e9482ca080009708001e70ab661027c0802fc300205880480801093002cb8803808039af00b6d8800656105c000a08646730000488026851884008a08002f501493880a07a3c58007a0802a6d000ac482e055ef54000e18f838002a0406f400460800dff003c48801ed31d6c001a43c17800180801f0d006b98806a081695b0001a48014098eeaf000014801608018eb0052b0803808002bd039dc08022083d00700060c803e08003fd0800493005301002801adf0004e842184023a0800d8701abe080bc08009ef0057f880d008017630012188048019b180026080041979f21c803c08023c50046e48024080a5d300605c80540805293009c4c8060080022331e93482260801d890031988060080002536cb5880ae0808f8300036c80cc12a7340002080062b002f80802808381790006908030085df3b000090800608019ab00615c80142169dc005a0419f8019606140404221c54b800de,
  0x8028c10022ec804a0384400082080112700141c80060800b6f49d8b080020211dc0034086d177000054806c08003df01a19c804208068bd007158801a1d575c00220803d79032430802c3b2a3800a00379c800d20a7354700000c8032196510001c1e6e2800f00a1ce8008a080026b009b7c800c60e67c001205e75804f80800bcf08af48826008002d708003cb00dad9001008184eb000a0880140800649002330802e080c06500012c800e0802f27000c6880120800eef6a0d54812a08001af01fe0080080800c830baeb08034080002907447880a40de4c00054080038b07d918804808018d1008638801e0800223008c8c80040808b5d003b1c8036080115900ce58802408007db0a2c9080260804a6b002ee480840806fcd0015bc80304f36c4007e0261200046080015ba7deac8272090050005a08009f5068e1c805881590400262d604000940802077048e28802a08021c1000ec4809001af4c0068,
  0x801faf0ebd2c803c080425500200c8036b84918002e08453f70000cc806008000e3080040701c9bd000e01d6c0002203dd3403f608021d7009090805c0459280060113de8000cb82f80001608785d5000084801e0847845000048805608074ab009e0c803008001610195ec8016080003b463020802a2b5ccc0006080043f0382808032080b8190005cc804608065930042f0803e1c62f4000a0805fa101c20080500812dcf0006e08004099e16d00001881c81d0ad800268af63400345d62f400268e2428007e0800cb314318c825207b808007e080b7c1000e0c85aa080cb630002b8808ab282dc003c0836e7b000054801e595cb000080804d0f00190080180810655000530801c07fdb8005008109b700540880480802225141688802408000e90800119052c61008e08052190106d4802008edec0046030dc80030cbfd780012080617900bcac800208042cb0145d08048081b6d100026080a6,
  0x1ed924006008011d70060f4801610f80000260369ac001833d7bc016e08009890017988214080074f01bd8081647021a80268080fd8500028880ba080c1790001a480540801ac91e06fc8038048904000408024af02046c800608004090a0578802c080092f006cd0800403ce580066080090702333480182fa474001e0805c09024990808c08083b900b278806c0800f59001340802a08185690009f4805ec07e9000382749c000a0462000001e97f7c40018080044509c7ec800c0800e2113f86c802c28f7a400100800be901f914804e084c913000198807e08013451d0ff480b0527bb4011ab9fee8005808003a100d9f880080f6448000c069500007205e4cc01ae08005511a30408026087d1ad0000ec805aa3b1c000b218969c011a0800581acb82880b40984c0042e08050e301799c8010a6c07400060803eff004938804a0688c40024,
  0x80009d8abba4808c0579c400dc1d21dc00ea157800000e21b21c014a081f66d0003d082c402820800fc0800f4d001ff08048031840000a0800e7d0034a48032610a4800280800fbb1abbd880f608000e902781c801404ca2c01301000287023bec80260335a80046080005908001c10385d500240803bcb000804804217ec20013e3d2c9c003e0800371033b38801808003a1056a58802a080ded70001cc8076a7d1c8000c0808ddf0001e080121d0b5c003288b608018a019a0402b8080849100033c803c07b9fc01ce080001f9f63c08032101a940022666978002c085d58f0002c0807c08536710000488038b699980036080085922709c800608071150004a08018081d4010000b0803a080042d00594c80b608007eb08d7d080a60800fef00282c816a0801bd1000f508004080a10f003f18800608024d9000924804a613e68005e08000ef016764800e0df63000a2,
  0x3707d8007e0807ca300ef44802ac2c5b8000a080430704a934801208a3c0002c080ed8b0001d88046080043f70f4348038599b6c004608010f10665a0802c0800e57120e68800a65f9ac0020b59594001808002a51357e4801608066950019c8800211daf4002465d0d4004c08012b3132804809e0b1f337000008808e1017b400240806e3b000f3c823408e2439000024834201d748008408008cb1b7920806c080020b05bf088020080b4c70002f8805e7863b4007e080416b016cb080140567e8002a081034f00028c803008017d5032834801cd0e144001a080007f7221e8806a08009c75461a4828a434ea0003ca723a800306f7738000c08000df0361f080540809161001e58806a284fc400260812bed003758811a0800e6b1157ec8064816dd4000821ce2c007c02e8b4001e09172b9000018806e080169300325480160807beb00d320800e080006d19c0048010,
  0x8862f0000808047dd007a808046080009d080017b090aed00180a21b5500000c801e358ff8002408021f10012c080360802e01000d2c80424000003539850800208002ab0800329005315001003495c004234a6b8006eb84fe400304c1f54006a080012508002f905cc590066026cdc00e404cd1c0192080025f01a5e08200436d6000660800025525b74800a028e0001020802197026c4c83d220d34800120465e4005405daa4000c02f76c00324e03b0000408350f90000a880744a1160005a08004ff003064801204d498001e0735340042080013314c76880360816ec50004e480060850fb1000170803408008f985c57880320801543242d7c80460892a2f00007882d20865fc044e17686800141e1cf000a8080013706d700802401c898001886ec88008a0800a130551a4808aa57060003478a938000c08013eb00bee0807a5c75a40012,
  0x41533c002801c01400142a73840018057aac001608001b7068bc880302012880092216fbc01c608001df132768802408c92ad0000608060565c20005408012cd1a746880ba084791d00012c81ac0800ef900691c815410002810065dc80860800c830d0948801c0802221014a0080f00f6ea00036080080f02550c80080801ea1000a34805a0801675038870802807c260003c038118025812e898000808006d9c1b718806c0eb070000c08001c12158b880c60801f49183874801e081018900443081d8080000d080010f4ffb0100680386b0006c03804800100801a2d000918801e0809319000bdc80600801edd17525480081a276c0052db0fa801ca18287c028245a070000a086007300024c808c0802b6d0007548036d591780040080af2b0007c8805c07a720000a08005a700d464803c080020b015e1c809e085b4b1000068800c01dd40004e4e5104000a,
  0x82a88d0001b880466e8aac00200807fcd00614c80102e637400240802f6f05288480240587dc00121e36480036185c3400b608044170005e0805e0800f95015114800e0813a41000788800c080332f0004f0805408005db00e7f880642339400104080a7d7003c3880c4080010119a0708212052aa40190d6196400c8080036d00c68c804e029d4001f05d7f2001823bfaa4007e08003050d53e0806408016db1df358806e090524001c080031d00cbf4800208000970e2900802808000c50649b0802c080ef63000538800640fccc000ac7c2480002352364001008388b700006c803630000038d6948c04e0803401001d4c8078080124100dee48032211858001c024a80004a0405f4045c080038f0800503005435021619d57800340819729000360800608016f9022614800c080082302bddc8002023878003c08016c3066b008024080062f007738800414eb300032,
  0x800e271faf88803c0633c0000608055e700200480424ae7d00080896a1002b209e864003a0800e3b0204188062307c84000462466c00bc080754d00193c801c081735f0003b4801a5725a8003a082060f00066c804408010790024a4800c080110b1614ac8132080043f245990803c19983802beb88ecc0016680610008407ed08006204185400523e6fa00006080041b009f9c80120800083064cb081ee1e7d5401de115d28003c020ee000121bc3fc004208136c90003a88036118bfc0002080a4d10013d8800cd02610001c0895ba9000078806819af98006a08008c300281480bc080064d00aad481ba08009718ae50880a408183f5001b20815408002e716360881ac0804e05026360801c53b1280032080017501d8948016043638006035c7d80014080014b0196d0805418000130c08d880782d46b8011e080023303d5b48002,
  0x3ab9000325100ec0058080100f3332f480de08000b51adea0802008075b500c5e08060076660001e080010d0d564c807c1ef33c0038080002b08002e306cdcd0048081542b0018f4803c03fcac012c0381f404c20802e0104850880160827bbd00006c8098cbf1dc00940801ecb0204fc801e1a8f68003cc0f060000c03c9a800240801655043bc0803215e9ec009a0258d8001808001af00d2a880b65c5d3c001c0801c8b014874807e02b1b800140817b910003b0807c253158007a4c753400220867c2b00018080ce08db02b000014807007719c0002030100001e9b5c34005803d62c00c60878fa70000788062080011b08a24480cc0756c403548d7654021cc92ef4003c93e94400420802419007f30805808002771db2608020080128f00d160808206d52400c614c3700060271e30003c2040480030,
  0x804831000ae880540800d4f107320801608513eb0000548014101ee400781eb944007608157d300045080e6080ada100c8e480fc2639d4007802c68401143549f4022e0578a8002e16f0ec00ae0801bbf008a00801e0808cdd005acc801a0367d000224137cc005c0800ab5001c8480644f99bc00480803be300059480b62de890005497244802021ef17400060f59e80032044eac00840a2e2c0094080018d080022303e5ed002086fb64001c080141b01b36c803628c0e0002a23f88c000667a34000d2080006b04d79c800846435400100801f85010d648006080276d0058208068be48f005fe576b04000c043404001831592400264d6e00002408006d305fd5880243830300082081684d00045c80320ab3fc100000880640802e3906384080ae06f1a4003806514c0172027a500030,
  0x622df801e60800b11a57e4c8004b92aac00240a653c007e1cd1f00024080222b001c988008080051513ae7880483024380118080004705c418c00c080374f0012608030080013d03570080a45471980024100002bdb4610804e0880c1100002c804608019b5003ca88114058c20011410002f9007a5883b40800397052d10803e08019330184ac829e3894d8003208000e31f4b0480720816bd3000c108030228af000b40801af30033888030080abdd0010b8800c08003fd9e8610802e080c1ff003d74801a0800233080026b05a2c10036097eea700001c805a5d4a6000040801d2100208880200800ffb0398488022458034001a082a4cf000260806403f8e800c808030fb001918803008004a90109e88028036978005003a0880010083def10001388006225dec008c080041b0036d4806008012b900b20c8040b6c63400800bbc1c004e080169f0011088052019d64002a08005b3012c60802c,
  0x97fca400c6419a60004ac101140024080035b0e778480342000c40020124f4c003002bab4004808040db0008ec80e20801949029568803604f65c001a024658000c08458f500007080280801039058860825402204804b40800dd300cc30800802cd8000340228780002330b14004e06c518000c081df1d0009e0801808002ef08003010051d1002a08268eb00008c8076076ad0003c0808eff004728802a6157ec0014080503501115c80040823e2100008480246ed35400d40250540232083ee0002445454800a22141c40012080145902c3d080020c6f6690000048046080514700de60800208614e90001348010040e0c00446fb5f4006407c644012e080016706d8d0808208000c508005c902538d003c69d23c000c080089b01abec801a021dd8002ac7d8b4000a080035f16116080144148f80034093057f0000308014,
  0x8028070b6de4801208009890283e0801a0812d7300011c806004e0bc007c08024a1016a6480fc082d5bd0000b48014083339d0000648018080279502f76480b4080019109ebb4801208062270002c8809c088c58b000020804297d32c00045625cc000213e110002a0800199230ecc80dc7a80d402ba08129d3000230800a07e414004e7ad8a000b4045eb800b408005fb04b39080980804dcf0006e080460800c6d1c61dc800e0811da700033882bc080065b08904081da02cab400140480dc007009450c00201c5e5c00060b4603f000008801e099a72300001c8036080006508002a5079f1100062419e4001e0801393052b88802e17f07c00127786f8007a0b89003000004804c082a9790006cc80440805da901793c8250080b5e70023dc803e4795b800ee0802d4900f924810430ec7402560800071080009508b5490038080110b004d38803c08002f5210b208036ae841c0196271d88004e,
  0x2a918003c08002a500843080500806bff00037080305932300016080015b939e6480200f9334004802653c0018382cf4007008027d1017e44802c0e449c003a08038990096a880ec080337f00a6008024478d3800900800a6133c568800c0e3f80011a080770500496482e6a18f80047c75d1080046077f340002091ad800466ba5340050d48bac005833b49c003c77877c0020085be950000448046080033500ac68802447a9f000500798b0000c0811b370026088048080003dbdbe18804c08058ab0011d080304e20d0002408cc067000048804a7b06bc002a379060003408e39830000188012080080503e544802c0960bc00101800007c4721480fe0796a0008208001b1077ff481ee080013305a1c08190080045d032ca0801802d09000440804d6b000b1881e4080044f5e3860823a08124bd00011480b008002a504793c8004,
  0xd24b402e20835dfb000088824c0804cfd000370808e021abc000ca570ec009c0806e1700b0f4805ad50570005a08001c103528c80da20e70800a0080247f003a08801e0800125131f048032080061f101ea88060081e26f00008880280800139cf763880121ec4bc00060850f8002407446000065756ac001408005170eb0b4815c0905d400540bb56f7000004803a0c505800320800859c0790c801c08cbc8f000084801e0800679053580805a1ea58400ba45f1f800e40804919001e30801e080060d9f9a2c801a59fde000840804bcb01da38800a080a84001e081c5e9000168802c707f90019067db50000e080020b080029300fe85008208379003de02d81c01a40ad10c003808009f7bba9fc800614bbd0012c1068c80022195b640014357b14000a0805aef000a388006080013724c8f4801e0800d2d0ba9f0803c080017b1fb3788078,
  0x823cfb00007080e22e6fbc018808176d50003ec804e0800b150037a080940800b570018a8805608078ad0001e481ea048e88005a0802287001134802c080018d00aabc802209297030000188032bc3e840102080010704f60080040800b47001758809099cd08008c03154000f005a9a001c29b074c0084099b2400340662dc001a0767d800421835840022080107300e9d080541544b800240b910000200801c130503c0801608001c10096e4823c0805ddd013a2c818c0800623006bbc80fa080e9b9001b30808a0802f75013b0c801e080fc01002640803227b2540016080028d0062708036031ee4003208016d9003460800a218e2c00f60800577003de0821e08a85c0070cf94bc0068080521f00050c80824d8cb000de0825d350001a480aa080869900082080540800bcf1ff22880580800a750146e88014080026b080038b030be1007008000d308002f9018c01001a198c8c0090,
  0x6af0c000a01225800050080284906b2a0803c0616d8008e1f391401d006187c0066025120007008000e508006fd01290100c60809f890007bc81b605fa1800200800509005758801c3c2eb0005016cfd0000c0801517251908804608039a700120c80440800b510027a48046080017b0b854880f0086425b0000a880d8081aef100010880501ba0e80072c1a90c001e160868003c0807ebb00233080100800089028cb080f60250bc00900982e3d00002480080cc5b4006c0800071026ee480360800ef928ff90811808004d50057c082845accf8011e01ef0c00a808dbdc00ec08021e9002bc4808208016690043b0800e361f04002e08000e303295880b0080187d0c2e1880d83fb21800043ad640006c08005f308bed880200936c8001e0879e43000094801c100003dca476c80d444be6400c6081557d00130081ea0ac50c006c08007517b9bac80c2,
  0x69868000430b37000480802513002ee0800208009ad005d44803405b86c005001b91400220802f090005d080420802e5b001c74800814299c002a0800be9027bf8804ebb70e4000a08011c52c8bd88020080637100b0f880300343880082080de41002484835c4485d4007e0800de5527660805e08004631ad96c80020651e000f00800f4d2c8840800a181c14005a38c9b8005409b3d000c2063d6402d616b2e0000c08014990673b8801cbc9f700054081aa41001938800c1551f000121444a400260800bc322e02080040800dd556d7c880c809ffc85000008805e0851a39000054810e08001f70800517010e3100060800c9518f9cc80080800e870019048016d309f80030080169f0060d880482bdc28008c0808cad0001a0849c490128000e08074b900d6e4800a080116302bb78800e715db4002410817c001e1bcd880016080082706093c80b6,
  0x80319102fee081040800b5d00d9a882f80240180026080ec6900274480ca0800f25364db8806c08010bb021c30800c081d9b3000348803606deb400080802f4b000d5480121358f8011208012df0262748284748dfc00780800b1573375c80541aa65c0024083c1400169324c00048080507100f630803c08a004f00001880240ca5f0006808192890012a0804e0eafc400a008002dd07e8c48030080295d0191648056068548006c1696a0008e080f7510005348008080080506add4800c085512900004c80180801d7500b5e4847a0856a170000e880220800e27036a8c800c08000e308002e301451500020f94880010080028300b2f881140811557000cf08072a877f4000c08004453165b4803c5ef614000e080013700c2c0802242b874004a0a7cdc1000008800a097458300000c803c2b533c00240b5bb40072080a2230007b0803e5bd134016e08e198003408004e1004e30805c,
  0x8000f100ffa880740d4390003c08131710002488184925c500032080534b0007fc808e08057a100855080260800b1b001bf4800cda374c002402795c011a087dd0000a080300d010d94801a081dab3000188802a08016d3002044800a08004250ecb80801208008690150fc8108065274000c080365300999c8054145644021e1efeb00640080083300d4d080202e5c1000280bb1400002027dc40004081ed6d0001748018080030506b9ac80120e3760001e0844d8900030c8014080338305648c803c0800607007bd480180801d5d00162480040803a8702787c802c080038b02fa64807e0802ec300b5e88046080215b02b9a48036b6cb800038082b7090000b08024080021d4725688064a63e0000e001eec0002e02ed9400420802c87010fe08030080003b0800827056101001a0800c41017be4806c01f274005a08519fb00004080b408083ff00170880dc08011ab007fe080d8080614b0053108048,
  0x7648b0001843e8400020080141b00230080280801db7004290803e0ca70c00300c18a40070080048b332acc8024080079d0619148050084191d0002848082080628d009348814011603800fc0800517057530800a082fb730000b4804404172c005e080100f05e338802a0864d8d00009c8120a9ae2c010a083c5000340807bfd00421880269a4b34003408001b1034ddc804a080cec90014e08088033f900054096867900001880080cadf8012c080ea350004c080a8049ed0016c082465f00100880363179f400180a5a0db00000c807a18a388004c07f35001b80804e910005008070596a60009c082cc6500010880c81505a8003c0804609044860804601fcec00420801bd100c81080e008011a735ac1081560800d3f012c14829e080004908001af21d339000c0b1ff000ba080187f000d44800e1ebc800064080004308b518801e080069d4d331c803c06d20c0006,
  0x21beb000181e51c000020802fdb00160c801008000bf22a574803c081b1c900038480121332000006ba60b4004214f910000c080370300073880ba082c3bf00014484d0090b647000014803a081fcff00027080060800107621234803281d0a000960802b6f00054480420800199012a70802808000430800209056d6100d40862fbd000248802e080f2a7003e6480320a9b109000008802211f0f4000c8dc1a40060081494b00021c82ba1197080054057340002e080037700bdfc80180803dab0268d48008082277d0001f4800c01c0cc003a080020b0800241017869002c041240003c0816d390001d880ea0415cc004c082d21b00009c80922d3cc803c40800b290099f0801e08006b900c93c800808c0f3b00002c801e059d68002a0401d402c2080180706a77081ce08030fd001ee4800c17bcd4001a073078000c0801a6b00149080100800971c9d6b0802a080150b03708c8020085364100022c8016,
  0x50c88001e0800821083b5c80f008010fd4a45f48044207cdc008806b7b4003e0800067080010d1dfa39008a0801ff3001d14807839776c00a01d1f6c014c080d9810013248616080d56500192080e00318e0000608002570111ec801675faf80068080015b90a4c8800408003d70464d08060080517100051080380860600022080009d08003c702dc3d001e080217d0026a0801a08011d12ac2a4802201b8b800720800f25062d6c800e080fa0d000c9880480fc7a8007e97250c007008000f13599dc801e080037302d900808a0bb22402480800b51001a3c80300801127059354841a05f0d8001c0806d39006450801803bd60006802c2f0029a05fecc0022084b17900013880980836a800283bb0c800260801855000a1c802e080160f01179080540939d8001815ee0800062dca8c004a0803b89000878800a0262bc000c6211d400380801993001acc8076,
  0x1bdb4003a08000d308001f30f8aa9005c08097b1000640816603635401880a7bfc00360803ae1004978802e0f650400b408039dd00524480720809fdf00885082840d91a80070085805d000258815e2ce3040036080007108000fb38fd4100227a8df400560800529006cb080280243000018afa01000501d1c500090020230001cd907880116022f64000a08000ef023ce8808c0801d390dc480802e0803079002b4480240804f07020724802c080035553f2c4801e0804561000ba880ba0800bcfa2c6dc821408019ed04d34c80620935fef00002880ae080122b0056e480c40664a4012c080085f02376c8468080098525b50480240801d7502c03480b03c2abc001c4d6e5c003c485d24003207c460001e534974002a0800185021c50800c333788003c0801d3f000800800a01f13400741e575c005e080606500226880480a5d380050080dc39003ba880a0,
  0x8043e7007b9081320800083080022d02a1d50390411b64008404371c00380803161002a9480160279a800120804bf700e04c80260806439004118800a52cdc4000e0800b51002668804e41251c0066080002508002a51379c1005a0b6c3c00120800241071cc883a20804067019d84805208007ed087300803e0801a170041cc801c080016f602ea48020080138700988c8064082707d00018c8044080d1e3004d5c80c444a0e400b060ced4002869c83401d008003a10186f4802a424c3001841790e800fe08087b30010ac802408011e70329bc800a0b7f90007e15495c0006080eac50007f8804e062ea40084080006113ccd48116adba68017e081426300396c80c80825a2f000e7480a0437c04002608004692584c080c408b76df0000188006080013d0ac7c4804a094088006009af8800720356a4004601c4b80072080083f02d45c80e01709fc005208007bb016b60801a,
  0x8085a90110cc800a080358d0021a8802410001010178b0809208fef3b000014810e082ef75000190813608074fb019cbc809e5d7418025806b9c8000c0323c0001c02c5f8005c082901100019080403a17f00014047488002e08027550cce34808c01bd3c004e080886700159880400826af100019880302080c8002c0b25a0000414212802fc08183b9000a6080700800a39057d8080540800133246c48804208020a10069fc800e084c4510000388010026388001814d8e8000c0800ae50bbcb0803c080017f08001a501c819002c0801c2703da00812a02a18c0042038898001e088aa8b000024806009c7bc007e2a7dd000aa586a7403960456b00070080015b069ff0802c08006d90113d880300271880016085faa7000054806e1d76b0000608048010296e48016080010f03ded880080802f05004498800c04571000105a39f0002a0800059166f5c8126,
  0x22ae7000360f514400120801087015ec0808a03b68c034643a4600158080279d000e50800606c5a400100800607014e8c80780800511008cf48006080ed59000708800208070f90007ac823a080c203001cd081f62000007a7d57c801a080017f01c9d080220800c3100720c80420800133132978804408035b7003a608040080521501ba2080200368200004080014b06154880a4da3d50000628d8ac00a60802f750989e8806019ae380062daa13c00be0803ff1007548801a25d3ec0118080a0fd0070ec8006025a5800540857619000120804208009ef0f210c802610c8500048258a0000c6a5796402ac04db0400dec39860007cda6e6800420809d970030548072036900000c14e5d8004a081cbf700013481b4080069d1994348200465a0c002a080072700de68801002a82800020801a350bdf3480640802d3b0006248048080096b00dfa48068,
  0xe55cc002408006235ce1f480540802881000bac805a08000fb05f220801a0801445003dfc8004050bbc0062081ddfb0000a0800a080e819000a1480c608043bd0171c0800c17f3b803aa0e0cfc002a0844ad1000280802834869001c20800049096c6c828808005c904c8fc801a02a9e8003608000ef02b8bc801e02f740001e084b44002a0801541067ed080ac08067790009a88026085a04d0001f4805804bdec0018080cb65003c5480c808231bf000254804e08002c5067480805e0aa274001a082a94d000b9080cac0e51400020801ef7006aa88006080986b00035c801608054df002640817012412000ac080016708001b703196902780807d4d004f7880b220d1140014081d9330001ac8048061114001c080f1e70035c4800608004075773388036651b4c00480804d2f00069c80b4080b59900041480080800a3104f444802423665c0054a5f1840010b4582c00c008000bf0a1bbc8032,
  0x84f66f000038802a080007f13a8ac800a0803f0d00066080320800bcf40e1b4804c0932b8300003c8014080042d021b24801684645000d2080065b013fbc803208002bd00a498805a08002d7007144801c080285d0015cc82d86207d4004c035eec02661485b801cc0d4c70004a56bcb400e2153cd800609f80e8005009b138003c0804799017080802e080144d001284802a080b609000630805a0bed640038080221b017614804c10a7cc006c08145c900039c80200809e530009a480640800bdd2a92c4801a0800529d18300819234c06c0088087b90100002480240ea8dc001e9762a80042090eac009e711878001608010870328d4803e1012a001d4080060d005398809aa00f5c045e02a338001003e9e800b007c8380012082660500016480fc56a77c001e08012af0102d08010080009703def0802c08387d3000418802e0887ef900003c800c,
  0x802e85058804808208013c32e3fb0802c08000b5361a38803008001b70090088024089185b0000d0805a086b84005a0800313046d7880340809d2d0085208072080157d045c9c804a0b21f80046080a5dd00027c804802718c01bc05f52c002c114de4007c0805ba30008c4807e08298b700013880c8080e4eb000868800408001016674d0821e2dc7cc010e08069b5005bd880d20ab4f4000401e15c003c08027e3008424802c03280400420800c833a1138802802cfe800140f41600054a382f80046d5dd0400a208002330d9d5880262dec24004254c0c8002e0800ed56bef5c802408049b5000564812e69768804de34bf24000208000a308a4a8801e080102500319c801e0801387060220801c480c48002403d9e000ba08005113685bc8144082523b00006c823608d01b9000028800a080079f02565c804a021ad000060202c400d008001f708005810141e5000e,
  0x800515004620805016a000000416798800481dba58007208002b300f11480c08ac3fc0036380a48003608002cf0c468c806e052cf0030c080089b082288855c180000d9d87808030088efff000060800c0800dd50a2af880300803307029e6880181bde780024080023311c7308038080320900f2c0807608000c104569c800220da100018083960001ec2e964006028fda4000a081d6db0007b08068619dc0007e080263b007b64800403ad1c00d2761838000e039b9c000a08010910052c8809c080080515999080560804fbb00246480420809e2d000280805243773c0002069bd8003a08cbe8d00005480140bfccb5000004802a0a8f89500000881501b8e880094023ee0028408024d700153880100801e2b0012a880ba0805d3d01503c809208002410a38e08190082707f0003c0802008001d301f000804c0afb48000c08012790013b0804808002590089408026,
  0xa906c400288ad38c003e372430005a0800b11443d348162ca3b0801ce08005d100885480ee3a0800001808002ef66645080060801025005afc800c080364f007b84805c07427c002a080586d0042a080460805a3b00bcdc8018080203300149483841de9a400c00581c40096084392d0004b0800c0915180080080092b3520788036080801d017a1c80282428d40008080107b001ccc803c080ce5100245c801208003ad023690800c0800a7503c218808401efd0000a4191e4009c080009708000c7070405013e0929580296095a4c0036080035f48b6508010080038f008610806c9f511800560804aed00040c800a08001b1012ee880380800757003ef8803008000df07af488010080b467007fc883380ad7abf000008819e080013302e49c80120827f2b0007a880580260b80002080135d0c2d94805a080026b06c110801e172f3c001c9070bc000646509000140256880004,
  0x807e410136b0804e0801a170554dc806050078400660801e4f00241880120801b910383ac801808007d300e16c80380a6cdc0034080232f059b14803208003e511b95880160806e8900072c803c74c4fc010a080d1690004a0800ace460c00908f874c0048080268102535c813e4ee220006230cb2c00040cc0e400b0080058f01624c805406c2fc00e43ddcfc01000814801000624805a08045ad01a7308014080e69500095880400800e4b001bd8802a08379130000e4825e03040800aa031024011212ca20001a0f6a0400346257ac003e08493a5000058800601e76c00c61835b0004c08267530000d88218079a6800520800cf10136bc803e0241e8001842081800ba0ac18c005e0807c19005478803208005c907922c809c085237f00004c81cc7020e400080801931000b14805aa73ad0001c01eca8003c0800e6b1188c08002,
  0x801915002510805201fc5c00020808365000478804c0801345022770805c0508e8005a08026c900170c81200802cb7001e44800c08038b7048d3c804820d95c000a042fa800601007b800aa2e6e1c00960801459000ec880040802629028da080660800fd902525482a2081e0c500017080d614f6ac0150410c340024081cfdf0000cc80089b020c00165f9e800204204888000c9d626000080853a1900005080341df29800241a7c6000b608021b5055f6480a0093b34007808018370025bc806208001150595c0802a087b72700008c800a08004450c95b8800214a31c003c7e4ebc02b045ff9c003202e4c800125d5614003694aa58002a205d4400d612f558005c393b9000de0261d4025e05d56801e60800b57152794801e0bf75000060805b49008d04801c0803e0f013e6c800608008bf00d6808078,
  0x9538c00289e715c002009314d9000014804e083a3d30000408034080cde5003b888138812d78000879bd78004008017cb002b68802c08055a900a100802a352d5c000a100006b036ee8802c086ba6b000040803c0800a9734dd0880280802d61017028801e0833dc0032080003d62a268812008092c300ebe882d644fa9400c00806e33003f5c838409266c0052080079f006e40803c080235302380880b02c35b8002408e76a1000020800a0ba6b4004e08000df0d929080a808086870001e080120801b2303de9c800629f1f0003015def0003250e7e4018608017770021e0801c082ce0100061880680801ec505d8388010080392500070880ae3040d4002cd7c3fc000a0800af30086d0802c03a4c8019cbb7be000140d9978041808006a1b2ec4882d87d5bb800220801e0b09558c8026080050b0c78988016841efc002c020b3c005208012af001c208008,
  0x80022301611c8060085baab00003c8008080137b0164ec802a027dd000120801d9f000b14803c171244000a029a000042023fc405ee1352a001e813bcd00012080654006a080004709c258801e083c19700009c80c20ae2a800101549f8001a0800fe9092414801c08001c906e454802a1164a80002b1350c006c04e64c00360580d0003a43026c000208000e903c868808a59aba4001008083ed00728480740800b1b00a22c80423da1580058043ea8005c0800fbb002210800c1acb7800480800b3f00258880d602d44401c20802e03026c5885ac080b98d004ec0805408035b700b868801837b70800e008012df011ba880300802ce1000988800c08008bd009d10804c080157d000c18803e0807133002c9c805a0805a1f002af8801808af12f000038805808010c90de31880020800287790da4803c081c7030007ac80224356a8000e081fae900011c8060,
  0x8000ad0180c0805c080051b04cce880b402ada0004608049df0042cc806c44868c00c207f7980300041348000a19cb0c0012039f0000e00809133000d40811808009a3242b5082f60809b63004ed481020800773080078d001f61001008009350cc900804e080094300d44c8012082429b0003c0801e68388c002025c0e40010140e14002408001bb01905c8008636e84003c0d3d84001655ab08001418b08000605385400066bb203400ba080004321d880813008000c72788e081be338b2400100831d6f0002ac80ba080a3c70031b0804e080033dcbf6f4802a046aa0003213036c00e8080927d00150c81d65c6a40001008028ed0430e080380824be1000c70804e1ec52c008808859c00840a8b4c00e00ac3240030350a2c005a630928006c080dbcb002d5080781342a000643397f8011c05db200046,
  0x20a2300270080220f000d1082040803e0f003308803a5331fc0006080047f00a428804208007ed0bdc24802c246fec007827e4ec00040801d5d18596480200cceeb90000048046096eb8007e08836b900003c8096037c80004808030df022cb080c608006852917ec81e2295ba0000a0800a61006bdc8014080158f01daac801e7612a8001206a1e4003053122400460804d6b0012a8801e0a068c000e08062fb000a40801e08001c90dd5e48034080019108001a50bcf1d015008941690000b481c43a845403cc080824300304c80240818b930002bc805808041ef0036fc800608001a308001cd086b6900321fa52400240800fb53993c480300431b4002a03d6a8001e0801e3d09e5348034080078d002fdc80f60801ef70031688086080163300569c804ed8e3c000641000007d5e2388084080302300129080440916b80018082068f000d588010080b141001518802a080010700f6e4801a1210d00028,
  0x81c39100101c801e14927800c40805bc9007080803208031090054c4802a08006ad04d6c8808808078a1001f08803c080021d09e7c0818c08005f307eee88042080013d8b6bcc80de6cdcc806de08006fd0a1784807a080035511d508800c1b4760000a0847ef10002348068453fac0024080034712c034800608ad27500002880121ce46c00660801b9d05a11880120800277634414805a062e60002a0801bbf01241c80346974940074081acad00088c803408006ad002ae4808a9b5e000060082706d00024080080de230000608007f7028fac8082082b663000120801873cbf00020080074501e1d0801e077264001e08001370105f8803c284a40004e057b3c004e089581f000028801e080086970a77480540528ec000608f3a81000028805a63437c001e02a2d802020800c2f1957ec81fa151c1000040802a8900c8b8800e08000f10800449019db5007008032b709054c804408571d30000c480ba,
  0x800c7300e3b884c80cb71800300800089080038f081fd900a80800269024348802c08016f7041fb0803407c24800e40a3bc0000c08007b501e9a8801415e200001e080037109d82c801c6830dc0062147e18006608000e90262ac806605b9300090080074b0d8d308046ac9c2c00140801a6b0991cc801e094cf27000020802408185e1000d78804e3b648c000a081d3ab001788806202cd1c004608297a3000168809e082d8650001dc80a00805219017a3c80c202513800dc01b660002a08102590002f482120800e8f006ea8853a3877e4008a0802d89000820807203554c002208003ad004b48802a0396fc0062092c7b1000020801e08e87b700001c80040324b40026080206300fb90802808014e72a4e00800c7b4548004208001070800125201145001a08e831300001080a60804f7b019c44803c1167b4001408f2b400be0949080036a1cf0400300841ef70003b4805c,
  0x2f6fc00280800e1d01629c80485ab82c008a0800aed2628c080ea080076d7072bc802610fa60000a0800305019ac4801a09bdfd900000880480935dcd000028805408028670009e08030ab9440000c0a67a80090cac13800d80803f6501cdd880600802635015bf8800c080042504e280807e132c44002a1071b000362477440172089e1c1000060801208001e7007af480120801c09009a388102080136d03be8c847a120f6000f8080046306541080340802db3001ea8806c080006b0427b080b61a4ebc00363e6938000a0800f7f00357c80020800313297980800c4536f8000608001c109fcbc803c0eb48c00160800469057af8801408002770175708034080236b018c78803833b248000408003773a72508020080402b0011f0806c4245b800a2c4079c01da08013690050608046062484001a0807c810025a080220a9d040032057448003ca4d74000dc,
  0x803d3700aab88306080007123499c84941571e4000a08000431516808008037270001c0807219002aa8801e081e63700012c80a8080b70d002cac80ba0816d7b000c18800608219a100030c8014080c4bb0003ac805a8fdd10003a233cc400a208012cd016d28801802d558001a0803167001cfc800a0800eb90cdaa08008080036d081ef0805a2099fc00060800a3901b11080360372c400ae085b85f00005881fe03ee6c03a20801e2f004d4882a008001f708002dd008199007c08af30005c0802e370296f88040080305b000588800808042e302cb4880060bc06c00280a3c53d00000c800c0801273005d848036356988003c0569d0005605ab54003401d97c000601a3d000380c826000820adc1c004e08003c7a00a4081e80c1430001206bcb40006934240014e080071300884480420802ea3000ba084c2080a651002f7c805a08064ab00bc8880c608037450025bc8014,
  0x26240000661666c0004080fb170002ac803e08148e70000b080549100e800220567e4000208003b308008710041c1005408089d1007298801808033fd002d8881ba5ac7a401980800dc909d5cc8012080021d18bfa0800808049df000d3080d808045e3049d20802808007cd00723080440a65e25000008802e08000e90e432481922e18c80072080041b120bac8050071114003c05fb240028080f0f70058bc8068080e9830014d4819c0483b4008c08081a700076c801e03e8a000d220920c032208031910060a880380385880028087a2a50000a8807e0830989000054815e042100009641572400940410f400b00800af11fdb34802a081d5e5000488800408015370495f0803666417c002c2cbed40052035088001e088ac4007408027e300062c8016080652f00e118802a08006490071dc80c6c58a580074087110006004433000b863b340003c,
  0x482e2c001a21b1c8006c0c97100028080082138fe208066a04b8c004a9e2840005e08021b50b9484801a02d170000631121c006c081f21300039480460f97200036644c1c01400802519001ed4810c0be9ec00361ef27000120826a970002dc80021d0f4800181d91680028208278001402a02000180800fad2fbe70806630bb4c00421244e000e4081c34300029884d824d00800c2080686900068c80160829d8b000a088032b41ad400be03ba7801b811ced8004c08006a101d79080b43fe8c8001230c2f4000608004e1036468800802dc6800a00d2d0800200800a1f0022a8803a08079f701848c80440800f5300489480a20ab138d000008802e082ee1d000054806608005d10e80808086085f4a300004480720800335004e50802a080139d38c87c80eacb60a800a85fd00800c4080315d024b108428,
  0x27cf9400be08001f30807308008257620001c062d18005a124ddc000e0ac8ab9000008803a0883a400301229c400680813d2f001b1480e408000ad01c594810008164fb0008f4800c0883ed900003c810e04b708021c090600006683694c00320800223012fb08046399564000212ab40003602e36c007e07fb0800549c6b90000c3d38f8001c0800a39004620804a0818883000674802a08051a3020408849004867802640800d1f0014d0806c08008ad00d608800c08000890c61e0801808005270056108014100003505a298800c5265700012080016f0800371013065002a0808747010108800a08000df08004c10122dd000808029bf0007dc804808000c50c5d148018032ecc008a080d523007c40803c084753300035881907f996800aa080166d1c25848060080213500079c808201e750002405281801520813919001abc803a080001d08000256ba3f101380803c1f0107408462,
  0x4737001be06691c0010084737500003c800c44b104000809f65e5000014800c08edfc003a0800061048a80800eb513d40004080f445000bc4806e083677f00038080ac0800083cd1658808a266364001a08005b3250360803a23f99401ce08000e305f8508032d78c9c009c0f599c00fcb4787403220800137010308801e0800e0900489c80a8133464003e0800bf50704b0807e0802d1f00a51481301d6c7c00240824c790001a4801408016eb016a6c8030080071f3f7c3c807c0cecc4005c08005ad00519480d82f1b9c010608a8145000018814602bea400161004a000080a150ad0000108010081f4bd0011108018081d7910011408032610bdc0024620d1401fc0c87fc00800c94b402e2023ea8001009304800a4080601100b390800c08015b5019e3880045fa21000060800b510061bc802a0531f001be086ccfb0000448204,
  0x56ff80024081dbfd000a10800408002f90b27b8803e0830eab0003ac8018080031d9c7f24800a08001010d84f8802c0804a57000970800c07433800040a395000360800b9300f87c81400803cc7000a7c8186080138103b608810ed2306400be0aa5e0029681af9c01920800f5300c29080ac080bb2d002d18804e111e04003e100022308bfa0804208004c700bc0c800c0376dc003c03f0c40012040ad8005a0800e350169f4800a6a716000182f3310007e08039b301e474801e08004a30080e8806e088e5eb0000dc805e080000d140d60805402a8b8009c08002817f3080803808000351ef9b08046080ad5f0001a4801808001e7075b94801e080016108006d9013399006e2aff74012c0c6c340118034554001ad69480008408080e10141e880fa0a91cb300000c81642d0ddc0004080011b1894748012080016704d0d0814002ac10028c619938008c0817e15001a208088,
  0x51783400e4080735b0003ec8028899f1c002a0800d557fcab880063e0364002a08b31130000188006519e34005a0806f3d00067880240801c4b01b5a08060080032b019e60802a1aba7c00b6082809300026081260804a0f01568c851006640c007e0801147000cf8800a03ea6c011a0e7e100008d6e020004ed722dc004c331dc4001208075d100ac98801206525c006e24b2d80040058ff80008ba8a0800a602bb6c000208002230e927880220a46bad00000c80180801a4d00d74c806008012d13a698c803208016f911045080820d9f2c0008080097705f47c80ba08b62f30000388046174e4c005406aa940210080303706804c841c0800c910a9c4c828c080037746149c81a40800151080050901032d0006080015d0827d0803008001615c1a50803857b440009408c067d000018801208256e1000a1480024541f0006c0805c75006388801c0800355c73e608014,
  0x828f5b00021880780800737002cc8801016f93800a8515b980006084822300009c803e4e9760001c155cb801d00801e950a3058818697be2400c40804ffd009d14804808013af00459c803e080112d05b95880584c0c980050080207d04b6b8800c082df250002c08094087a5b500007880ea081da67000a2c804a09fd70023a08002c51f47748178082013500093c80320777980004082de7d000720805a0b82fc0090080467901923c800629a600004808000c708002dd0ebd7100020807f3100f254800c0800b51001474801e080011908003730334e9003c08e887700002080040800fa7090618809008007c90f1f3880f214f374037e44eb68014a58a9cc0022171b40004408006a10397d8819808005272172388072080020900d9f4803008006b902b73c8066080a2130052e8803404aa300012080446501ef2480122eafb8003019ff9800660e874c009608023bf0011d08002080dc400fc,
  0x40d94004e080183708514082de0591ac01c8080051bb992c4818a080051501092080120248c4009808005b301099c80d20800bcb2ed408800cd58a10002208013bb0d02548036081e03b0019208030a1d9c0002a423ec400386738a4005e08005ab03e340801201d1b4001e2c9160000e080048100a4b4803c01f54c003a080095f9f7ae8804e0aad0c006e0807381006860803a08092cb00df44809838352401bc5d3ae400c421f2dc013808096cb003d148038579d64001608058d500357081740800a61020f888380622af80010025b1800740800115011e40805a0806a070009c4800a08062ad006888808c080481d03a6608022080aac50005c480561e1630001c08008cb07ec7881100808333006068802209d6f6500000c80121b83d0009e08065710057bc803008010c903658c802a08028df05dac08004080963d0096a8804401b89000b208035e70006548062,
  0xca24c005eb83ab8002c2d0fe0000a1a271c000c080052f492ce4803008002f500705c80320239500084080109101b788830008016eb0571a8819204c5a4001c0805d5b01c824802c70b19400243959d4003c082a02500070c80169a396800a20805633004584801e043a28006e08007e1053dc48010826a64004804de2c002a080504701d77880260800313c1a05c803c1165ac0018080b4dd00180480460801df51750388044020f6000e20801aff0022a484760b0bd000184093c0007e08024bb05af648040080018d08001a3075d5d000e0808413000478804c0599d00026885a9400e20f18000054081a8d90000a8801e08013690028a4800c08589010000548026080245f010d788012080c88100094c81260304d801ea7c23e4006e08016f7000fb88010080004308003b309eef9002a0800ed51fe0cc802a4a073000140a45e8009001b2f80016,
  0x6dd3401fa0800acf002b188060097c057000028809a08000e524cb1c8014106d9c003a080585d002d18808c08001cf54bcb081188bc5c0000c0208f8002c08231cd000530803c505798002a3a181c014a08007ed002d5082da08005b300fce4803c0802ea300102c804a0744b000120832c7d0003f4809c0801bc507c1d4807c127ca4000c0803821000d2c803c08005cfa020b48060080007f0e3c4c800834657c00160800f5b012930802657ee9c000c0801271013ed480d63c3cc00006080023301ae8c8072080044900e2b080720802da90015fc81c405d4e4013649225800263da72c001e33d4b000180823da10001c0802808001e702649081f238700c006608096e50066c08002080149900118c80909d2a04004008039fb00366c810a0801ae3002188800604bb9c0024081300f0009ec8012a0525000540800bf50320d882920803565016a948098082640b00007c8030,
  0xc1de1c0028032814001a08063b30006e080041e5bf8000608138c700288c8050121de400181d0e4c000608000a7015e5080e88f4360003008004d500744080360bf4cc00c808ce9390000348024147f44000a039eb8005408002650800611007ec10012043d1c001e29226000b0691a80005e0a1a2400501d7404001e96734800a208003cb12e92480a62930880012080253d00078c806e0807eeb00611881364fd694032c08127fd0002bc800c08004c100dce4805237dec8000608000fb0800209017cdd003c03ee2c03aa0801bef031f0080c440d56800380850e8007c08006ad0f98108044080658f007ca880282c4a0800440800827005f508040126c300018080006505ca00801a5170f40060080022d037e74801e08005d1002990800a0e031c003e0800191b59e408010084e821000120801808020c300c39080500810dff002d7080e2,
  0x80f42b0044e8805a0e02a4008c080405d00aba480220801885002b3880140825055000ef0806c080267b0047f880ca0800b8d004e9c800636fc18001e0800bb70104dc8012080031300ac68800208c9d4b000014802808017bf1c299c804e0c6018006605c4540002bdd9e8002a0816e9b00025c806a0801a4d002670800e0801b6b01183480b8d36e84009c034d34047a741648012c383c4000cc08009ad005c888014080bf93000200803008000f102f7a0802a052f4c006a624738023402f070002c080486d01e0f880044800003b0a410801a3cc9c4001e01e7c00028080002b080006d13edb10050163d90000408045f5038f888026207e0c001803895c007e0801b2500bdb0800c080769f0070488028080003b0800347049ed900620c8294001e0943dfb00002880300380d8005a02389c0096081f3a90005f8811eae8c1c015e0829fff0002b08040162ed006e6,
  0x13357c003608004930a9f90805a0203fc00304c7b24008278e08802d2133fac01560a72580054080d5df001fc080180801bd1001330802812b940005a12135c001a08005ad01f538802210000b50a8ce4802a08001151c80c08032083bd7300023c809a041ce800240319e000e6080044303a56480d208085db000250817801e000002a10727400620800da339c4488012080009d08000df0b4f1d0042084433900004081660808d5f000c848012080004308000471374f100c00801cb703b310810208000df08000e9019f8d000e2b019001a8080352d03e4608032200000757f754801e0803c8901d0c080240ab9a6b000008809c076fc0004808006532cdf7080120a26937000014803a04de08003c080026b0061e080420814e8b0007d4818208366490007a8803a06690c00a20800f25260ca08062080085300947c80fc6f985c041a023d7001200211f00006a7855c001c2b8c540012,
  0x8033c100227480302b3ee4001a08010fd002ab080300facf000166d7bd4003608007eb48b56880aa02f98c0018080006d08000ad8974e5000a0801697006600803c74fd480012080380b00056480300803b8100399c800608012313dd20880cc08000ad04e1e0800635592c00365d35e800ce08388250005d4806a048be800bc0c5b000114854218020e080151101019482b202fe680104084f6610000508022038e5c001808036bb04bb1c803602253000c8080011502d0e080160914bc3000024803c08025e101896c801e080007f01e600803808224e90005508004080121f00b35880120801b2511ce74803e31e6e8003c0807e9100bcb080ee080201d02964c801a7af5a000fc08ae8390000c88030080d21f00024880640800089080013901df41002c08005a7026b4880640800083354420802a40fcbc016801c29c03a20735d8003008450cb000228805c0480e000405ca2a00032,
  0x80a14100016480540dfa440010081195f0021cc800e080004f1e481080a008604a9000090800c1fd118008651bac400460800107034e00801e08000e3040d348014085326f00010c802a029018023e0dfbe4026002057c03822ed268002a0815e450006e480020805e45009fd080be63855c000608000470dcb188098080b6ed0002688028080750700a78880125f60f4001208000c508001cd072de10020080268f0da3e0800a08012d105a4ec8020081774f001a6c802e0329d0005a7c8fcc00180800e9b00f45c8044080026b0334dc8030080c50900155c807e28d7f8003c01b9100040085077700009080d408085fd000488860c08021e90544d08018080027732c3c0802403a208001608093550005dc800c052dac00240802ba30098dc800608134c30004e0802c0a45e75000008802801d5f80074080024b0d373080100816a750000f080480800ae55a2fa08006a1685c0104080580d0032d48034,
  0x2b76c00066b6cb0006c080035f5e296881ce0801307012ba4807208041e7000968802a127e4c001c02a63c002a080008302a0a8802c0210e000360b1e0c002e08bf35d00001880a8080059f0107b88128083489d00006883762a9bc4029c4072c4002a08005d100b800801c080139f00310880420808d0b005d3c8036080008908004490721090006080012503558c802402ce44001e08008cba201f8808a3c5f0401c20800161080024b02d39100320806073000614801202aff8002a080de4d004184802a01a780004207033c001808073610007348040080247f003d5c8006080085d05c640800e03555400529de18000c6080044303057c815608016070a4bc8800c18765000da0836ab10002e4807610d070027008af30d00003081a00367f000ac4aa85800d484b9b001060eb32c001a4ad8500018080014b080065500b20101960801127040f74803e01a7880042,
  0x8053ab013c08802a1810bc00420800067b62290807a08054b300322c81547e7524003008c064002008028df006fbc820892996400320800b1b009940801c08006a1006a68803c180000572cbd080080800ef90eed00808e01c0d4003e0863719000058801c0808335008bb080081b56e00052080099bab70d4804ea7b1a0002a0801ebb0050dc804a14fd58001008000490ddbf88002026ca4001608001f30800337035b0900140803a6303fb80803c03c3f80382671364004e080008b08000e50a5529003e081f2950005fc801c08002cf54d29c803001dfdc00b008019db0013f4806408005a701cdac80060800dff01446080320807243001cfc808a0221a8000402a1e001980800c41195ff082e20806a7b000d7480f06bc3ac008608016d912bfc0801608042cb0013a480061a83f8000e0874b73000044804e04c1500094080022d16fe18801408000b3080011b0354810018177670001203bbf400d8,
  0x80976f000d78805a08005cb002c2c818408228650008ac806e0809ac3000d70842635b8dc001c08002510568ec80182e9fbc0024437484008c080071303cadc80400800469006564807e049d40003ec178c401b6080031d0ac058801c0802047035d6080181eb010001a1e7b740048080091d058bec82a60800b29009260800408044230003a88056047c14007e08000df078cb0803a086ed85000024804e08001cf00df2080667679dc00300803bcb003174805a0804ed70003c0802008003b9004400801c0800b1501d178806c02a6f0002a7bff0c0078080621d0260348014d4bc3c007084eea40012080006b080007fb94d810054080685d0016c8803631632c000c6437dc01f2c599700278080038f006b80802208020ef0010ec801e080058f0b0a00805408c6280018080009508000e90f11e90024193860002c080132d003d58803008000fb020198802808008c30026e88044080e3230005b08004,
  0x80b867000d2c8020adc7bc002a098a20003a08020ff000a14800c030954001a0800a63037720806408012d10208688036080296900b13c80320512c8008a088e6400de080020b26bb88833643e0c401da0a0f4801301eae7802ba029504002a0c1b7000880374a0000e080017b080041b03680d005a08001cd0995b08016080026900858c80120f7740000608003ad01a724801408002a1006e84805208006853c5b688002049de4001c080038f09432c8018080f9310000e48024598ddc0050129ea4010c76608c030e0800d4f001d6080be080028d080038b00891d00ae08021970c09d880a4093ac00006301ffc0006081ca0b0000c880400e5608004208001b100920482e4ab287c0036d0a690005a051eec00b40800e7d0527d48058403bcc00420801fe7001ce0800208018670a79a480700812f3100015c802a0801ce114f958803c0803f410033f08044,
  0x33b78000a08005930065c4801e256608001a08000df0253b4804e080095901bdd880fa0811bc700036c802a315150002c8d9f0800300859ccf000088803a08002330ac5e4806823c794006a1b396000c808006a30faa5080d0080add50004508264080004714a52880fc0677d0009215b6cc002473202c00360800805003848805a11264c02ac037e5c02a64adbc000045c3178000e080b639008d74800a08002ab00db18800e0c1ba650000048028080c4990011dc800208c123b000058805806c79800200819fc9002258800a1d3afc000881436c0034100028d266a3c80721368d8000c080010d0268e080c00584a0000228457c00e208006530d09088140024a180340074f28034a07219c00227fec00003608016e5028d64803e056eb80036080127d0017148010036dec001831ebf40066155e50004e,
  0x1ad610000c0802e2d001bf8803c0810c4b004240805408044fb00a29880cc07f280011ac9304c0048294eb4070e08007d305e3a080220807151001314801256d588004808293b7000198802408079b70087608066c2f394001e08000c502fb988086202b0400540da8b4002215e160004e0803263000f3c800c080004708652c8014612f04001608003475a71b880180801db7013ba8803e0800af1038e3c8070097a36500000c806253dd8800b4035f20000c0aedd37000008806c080006b08001d31de9d10012063e3c0052080003d08005030530e9000e0346cc02d408003a900ab6c821662b42800aa0846e5f0000c481b40bd4bc002011353c00b40b651c00c6082132b0013a880a204487c00220802f09000d8080060800a31011904802002ae9c001e0800c914393588016c6c42c007208026f5000738805011b468001002eed800740800097098bc08054,
  0x6e818002808022e100913880f608b9e8b00002480200801ca503ad2c819c08132af00050482ea0800059091f70800663e11400040825441000aec80360802ce30019b08102080b0cb001464814c080c91f004a8c80ca0446400080080c6f10001c081920931cab00002c801081b94c001e7bc3c0006e0feb3c00160801ad700c1c8801a080387d031a6c8018080ec510011d48058080169300549c805a4cdb50003008001d300e8b080c808028970e7880802a01c7b4000405db7c00503fc344021a02787001ec0841be10000a8860047fa180014080008b080042d01c251005808003012c9e20801814c010000238cd1c00180801915000b0c800a08001fd028bd88038080d7fb0001a8801208588c50000c4802a08014cb0254c0804c08003e501aa18800e0426dc000608015c1113c80800c026698009608000350800053129735000a0800c73391a2880800a0988000a081b36b0001a48030a4484c0032,
  0x8710e0008caf8ea8006608001b1009644802a0801bf7001348805e080387106d584806606e82000b40631c805780808ecf0004888048080661d01f3188058081053d000258804a08048970012ec8028791bec003008015c100188480d203fea000ce080048b042d9480721fe02000a608003130fd0bc8092081af7b000530802e080b8f700164480301433ac001aac600000125822d4000a087d3330000a8802608b6dbb000014813e0801fbb0083008028080127901cad0800c08000a7017778800e081139500302c8010080006b06273c80080702ac02080fc6e4019467993401360906a80140d0127801ce080029535937480c43208d4000c08b5cc009602b2c00014337ad801b00802875009ed8800408014b10ccd50804838df60000808031f70024d080484a65000004c51258001e0ff5c4004e08011ef06d0e0800808029690023f0800c,
  0x80187103c08c800a08003fb059e2080187cc6b0003c0808771000eb88036080068300a1c480c832d1f40006020b30036016c8b0041e19a9ac004e08008cb0098588018080a0210060788014491c0000180f4b10007286a5b4004608010bb0037e0804208012370062c48002af6a68006401f770000c0c7278003c080006d095580800808006230036b0807205f8c40024081994b00051480be0800a7b01f248803629ca6c006e080e6bd001880805e080728f000324805c084db5100017c82820c954803460802c9303e724801408031db033f0480460c0378000c8aafb00006080039701623c805a9563d000182fafc0024009354000fe080329f000dc480600800a3115e78c800c080f5d100024480160800c610243c0802a08005770bb644801a08fae800b40801a0500a0f0801270eca4002a139318007c0810975001f2080360801949031374802a,
  0x800065050994801e08000491c4400803805edf0004645a134000614ec9800260556ac0070080226700c63c801a08008290ab74880160d770c000801a66c044a4a331800648730000096039c84002a0800af100438080021f25cc00820d7688000802d4d800403fbce800422a64bc0080371b54005e0afe180060145f68039801b56800160d841400120800e1701e768800e32b6cc00700800d2d23c3f480c60f9d2000207788e0001e0cd63c0006045e48004006b92801700809da9000ef881981818e800340800089080008b9a3aa1003c08002230103c88002b6944400c406c00c003c03942c00300867dab0000cc80d204bea000fe0c13adf000004804c2d6024005054b714003440ea5c002c08059450008748042080055d013c188022d364940038,
  0x3dcec0001801be1000187e0de00062480634000a336828000809b1080042649ea4004e7c0388006608010b1009f5c800a0623e80104083685700011080f68133140244078ec40108064cd40080080013921499c81aa080025f080033d008a59012cae0a4000528f85cc002cd309cc001c06ae24001223cf58004405d6a0001608002f503a7dc803e0fb9d8010c134160008a080098500c62480860808243004a80806608054530041d4800408019810e47ec8042672888001808055270005b8801e0c3174003808207410008a4807e08004cd012bb08606033614002e0800617133f68800c02bc50000e0800a6f01a6b4800a080022d00ba608042080138700a3d480320803f5f0068d8801808029d700168882a65226ac00c40314f40066225df80104080006704b46080340e31a8000208001c101f264801c,
  0x1da08400384da9c4000c08325990002e4800a08000a7146130803c08006d303676880140800b1b007a3085980a7d60031401ecf8005e0800b2301df64801a08003f1081c68802816d118003c0675c0001e080024b010554802c060c4400a6123ae00072056c7c000608525af0002d08012080004308001370533dd00980800355033bbc803c080312d00bc0c800409da6400146e22a4001e080021d08006c5006e0900288163a8004e1221b400120800043080008b09e599001e08016150028148008080029302005c8036080179f004c308006080275500466c80660800949002648812a369a4400c2080664700f04080d01cf7a0007a080e1010073248016953280000808002950be670803a08023f91283c4830208000ef0369e884e4080790100cff0803c080062f0030d8800221a54c0006514d48001e10992400520810ae9001c08803e0252a4001c0800d0100360c8008080028d0185248022,
  0x800c890027508190080fb3f0003f0802a0803037072b34801e081e6e300012080803d1aa005e80868fa7000170800608012730057bc805e0835b0d0003d8803c08000e501eb1080061340ac0008226fc400060807b77005158804231f22c0022161460001807f3b0002c6d95c800fa080028d008f64800608004fd08006f7002e09007a3bd38c001c064e84000c0800fd3316adc804433795400160800c11007260805c8c13e8003a0800bb9003354804e080012508001391a4a690156080050b2e181482a8020b34000a08000ad02fd78807a0800cb9018be48052080006708000c1cd7911001e034d1c00561767680238080203303e3e8811c087422d000020801008018550013808086083057d000094800c0807d8d0003f480dc0831ddb0004a4800608017e1010248804408000b304b79080828771f400ea08430090004088008369cc8002a29383c000a080259310e0c0801a01b2b4002a08003e50079188016,
  0x800d0f00299c80cc23baec000674094800060801ba70615bc83220800ad90037f88024038fd00020080035b004c90802808002931771e0803230b344000a08005270153d88098091e3b100003880280eca78000601af1c002c080393d00072480664ffb68003a0803fdd00606c80482ef8cc0062781330000a08018c7202914807e08001910a0920801e082c70b000114803c0f62dc0132081181f003fa88366090d1b3000024806205d4d8000a080103d23af6c80b61b0308003612dfc400d811ff24013c078c6c00f2023e000066082d593000a1c806c02c38c000a080022d0136f880aa080d015003ba48082a40070004408000c1a6e2f8801837c9e800060bc8540034d82f7c00088e957c00a00805c6f00201c800808bc26100004480848c8d5400e828824c002408440d50000548006cb1be8005a080440900333c80da,
  0x8002330265d482d808003fb007474804cba8694001e080080f15831080f63c2cc4000c08004c72c2584806012297c0312080136700157881c208000e301adb480421f2a20002007e8e0002818dd70002608001cd00d91c8018c10c7c00f0044a14003a08003a1039c00803c080c7190006d8804408000c7665300807808ba26f0000508012080f47f00139480421ffbe8016208018fd081e74807c0622d4006e61a6f000241c10f801ea0f375c00840800209066594805c06172c0030080254f00170c81a808003df008c1c81be203c0800220800ffd00612c80f80801e0b00628c811e1c64b8003c292e6000ae06209400328d96a0001c21cf78000808005a739270880e21e25a4001408023ef00cb748012080900d00cde880282fa708010e08008330028448030080004f1927ec808408019ab001d7c807a0800ed1002e008058080059f00291080f2,
  0xb565c00068d7080001a1a011c000a080048b01ab088014606490003a080673f0058a4800e080058f05d08080640843771000318803c08008690027c080141c4d580028c5908800c014d3480006080549100495c80aa08002c5201a48805209939c700000c802a3cbaf0007408000ef19f7a88102557d94001608025d9017d188012035fdc0086080be07002ab8804e24a16c064808011d10f850480d21cc50800900820e19000428803c080844f0019c0800a0800655008d6c803c87feac006204c130000a0e3544006c185c4c002401b654006e062960002e0842c310003fc802a081b6cb000090800603f6fc0024080220f00e19c805a082df8b0005b88078080ab89003eb88008471218002e055cec000cd794840018080011903a3ec80360800463041f88805423ed1000024461440006d602e0002a080033b0191b4801c,
  0x1000013194b00c19c0803631000b88801208024dd007c748230080a3ff0092a480160800b3f011e38800840913800306cd23800220803029000f248002026320000408045d902c058807e10266c006e08005a7016880801c4259b8004401ff4001a20ab20400c81f514c007008164ad0001a4803e0800b9934a0908052080247d002ab480140c5adc005a080187d008f308054089ccc100009883e2080065b0c396c8002083acfd0001a080d008091db004e0080e4083ce69000438802a021f24019a07e6b00016081c68700009c802c97b5540004095450d00002481102fb34c00401fdff4004a3df910003a3b2464017090a5140034080011913ef84809e08006a1090c888024065e90005e0ff9e40068088034003408002570afdc48152080efb300654880a0096b8c9000018812208028970022fc83360831e4100006881080b3b4f700000880161e44340030,
  0x2faa800b40804e37008e80800e08051070021f4801e0804531002248804c0791d00140c99910003c631a7800120807efb011374800a0800c0b022b60801a080e80f00014c806ac8d8b8001e0801181432b64803e08000c108001191b6821010688ee64004a071600003408003470dcfc8812008038c901951880ae0762e40044089310900008c802a0802c8700ac60805a53dca4001c08001c902e5cc823001ef8c00c0080a6c9000cf48196083d543000648800231eee4003a218af0004a08018a7004c6c810c80046c00b6081bfef000098801c3afb6000868c255c001808190970013ac804808184510014b48096080092b1d1de8805230bf34017a035f700068080009d0b3300801c08001fd08deb880ce022f3c002808066610016ec805408a0e130000e4803cc08cdc0062082ecd30002088004034290004247edac00080801a89001484809a25d3580314,
  0x8068ed017fc0805811a1b00018080c491000c6080f8b1c65000de0802ec100825480c6876fb8011808018d7002f58809e1af9fc00ba08013eb005d68805a080245f0b0074800aa4340000429155dc004e080066574c9a0800e4049740082080a8c7005f40805608055f300299c803c2b0fe400f0080042d0859348064080035b02145c808c146684013c0b616c04b00b55b400060594480026080a27d0003bc800474907c01e6614598003c08061930004e08038778f7000184048c000480473b0000a02801400aa08001bb041fc880de0807d39000b5c801c0fe04c0032080164f0032f08046084bac003e08051d3000368802459cde00060080461300a2a082d40800935011d488032082736b0006bc801608014bd0ead08807206ae0c004407b1f400b208255430005288008081638040628740c00240800bcf13a88c8006,
  0x80022d0e8858804615b4e4001208007c349a3b8800c0835a710002a0803c0801a3502986880320efcec006a0dcb300042288dec00ea0800517004578802c080d74d0001c080060f4f540178033ccc003009a0a4000602e938035608d4f4004e080010f1111108048080763f00100080702d1da0004419ae5800060505f40004b405c400de10002bd036fa8800e080425300742480c0b4328c001c08025f90021cc80205626c4004e2c276801e0d58468018a4dadec002a08018c700399080420802a8b01ac3480300800e710086f48006080030502be00804a7e33ec007e080098f28ce1080580803a790327c082820807321004ddc829a0232f8000e0295840006080004f290c20807c327768004ad04c1400063ddc0800d0b2e4f800800800dcd050e88801c08000650cac5080560802c39001c54801e2168180024,
  0x801d1b1b1600803c08a3957000058801e037bac007631b42002c608018d703de2c8006081fa33001628800a08000e5031824801e083598001a14a25c0036080136700b63880721ddc64002aa958e0004008037a300072080aa17cd1400660800059667600800418d818004a05b124013008024290057cc808c080035f08003c70053bd0402080043f0655e8802208013bb18e49c802a01b6f00080027e90001004c29000b4081aed3000228801e081070f00162c800e082fce10002f080280d2ea000300800c9d061bc0802670b9dc000a0800e872fa2a0806008002c5021f60803608001b101dfac8032080f3050001d080160800061080015b028e9d002a080b33f00015080421dd69c011c14f024017a18e660004608062a50025bc805a080aabf0001e080301000083a94400800e8884e4001e4fd1380028a4bd280038071ff80078080038f008ff880ba080605300421c840e,
  0x2a705c004476d36c01e608044510082d0803c0800d4f009fb8800c08000d308001012c7681003403d4b8001a5b7b3400a0080886700050480200800125015a048022080a26b007ce0802485bdf8003204548400360aa12801aa0853f4003a08010a50015c0800ccfeb0800141ad10000460800959001d4c80620800049080083f042df1004c0909d80018025668001e1301c4000635c3a000da08c63c0030080881f0001f4835a080497300a468807201c184002ea88c2800360801445006bf48048586f44004e08003ad1011008030323ca0006e1ccfb4003408009ad0a34c480f61f0d7001040c37d800040b3ca0014a08001b123d144803e080de9d0001308036080d2bf000524814e0295f801022146d40018086c76f0000fc80ea08002dd008940804a050f54001c04b9240066080042d04ae08809208037f7001a6c8042,
  0x8026d506b804812401dcdc00b408002bd06e4b4801a08002dd0800377007ee1000404c5d8002406f090003e0474f400e208084230012f081380216600012085936b0000fc803e0801093032b408018100004783efd080940801183049e1883326929a4001e08000531cc34880180fd92800360800347004954800c0800815009e8480f009257c022805f7d40016080010d819f1880300800c6d130428805c08064f7003da0806ad685940044080121f30cc3480e8080078d0021fc800c0a8ba9300000c80023860c8003c083a4ed0005e0801020db400048042e10002408006a30133c88056083b3cf00028c802e080f6050005a080c2b8ae4c007c10704c003204e08000820800d85003abc86e4080a6ff0021248026059df8001803e52800ee0698940006cbcf1000606acb3000140801a5100f788801008272e3000f788008105d180010c0dba8005a,
  0x8007cd00732c801a080257302990880040381600002080027700757c805e38e0e000ba04631400260800083080016702a9a1000c0522c8000408006cd0ae0008096080a757001c1480140757f4007804042400ba08016e107fe2885080925c3f0000188096080139f055374801a116ca8002a080b48b000154800401c5240090073224028e01c8c0007e0c58d400a41000b4001208000f10800251029c49003c0804c1b021520807c0800e9b08c7188018080115f016518800c08010510131a0805c0a293800340800455588300801a08006cd0272a48048080654b000c5c80120808405007aa8804009026f5000018804a0afc7c000c08000ad08007e1017c1500180a6f9400180803bd7059b0c80880800a9300437483060801b0500219080385ce700003608799c700007c8016025788000e0818da500230c80360922bd90000208072080a9070006dc811a01e09800580806371006dc8801a102dc40090,
  0x5a0e400740801fd300115c800406438c000e024538002a0542140010080031347d20480f2080099b4eb6b0822e08e817700001482740228b400742457a400240800c25161b9c8036043010007e033f2c00306cf3140010080045d017d2480060b2188000831028800c4085350001227f80400300800fa72a966c80260589c001ea08026c3003744818208024df003c888054031b4000405f8140000c5879b8002c0820885000070805e080019908001b700e67d002a6018c0003c080a98b0055f88050c8939800044b606001a045bf6003fa03a1f4001a5109680040060a0800240bb6b00020136af000040800059431568808c722cf0001803ffa0004637e4bc00203b4b9c005e0802ee7001fc880780801d9500b2f8804ece35a4017c0801f4b0096d482561511e80066,
  0x1589880192081436300029480f204e13000e406ede800700800097080028101fc39008408018d9001aa08042085b3390000b4803c080005308f304804808c784000608000df016548805abde58c00b608004a3185998831ed57964001608001fd019140804a0e525c00460800137080074b010e61001208010a5002dcc80060802329003ff08048080008b052620800e45515c003601dbe8004c0800abd9515408242080010f02747c807e08004c100acc0800a0801e49057d2c800c08006231dc7fc800e051e18001c08003b9baa44080420252b4002a0b920800c808006ad002cd88022972a8c002408000436932dc83d206aa8800b0028808009408006df003c6080b62c2b14005e0808e8d00bb98804808002dd911a18803eac15940016080017f24e040803c0801a110313c8803803a8b8001e26e2ec0036080290502195080181cc100023e08037c900aecc81ac0800b65006f7c801c,
  0x80276b061a50807c08001a56a36f8803e0801ead00643c801e7ee140000a0fac4400085f800400a00526ec00c808004a300e46480540804c4b023f2c83340815e0b0011648012080f1e70002588030953dd8005411fc700012080045d031bb4800e0640d000dc027978005a02b734017c08b7a3d0000a4806c080549d022aa48042080006b3c0e90800a5308bc0042788fb80024879150005c0558280042153b2c00c40800233024e4c80420d76b8012c95b7d001340833953000098804608019790049bc8032047b78002e080006d08001af09c15d00140216640076080157f2219e881ac086bea3000190812604238c00b447ae6c01fe8b99c0001c083bc4d000198804e2e76c40002081b4970000988082022c44000808022a301fd9c8016080269b0157688044080089b0d08e080a804675000a00714f0002408003970a51c88018,
  0x490f0800424ce6cc0002080f7ff000250808a23378c003c01d81c000a10002f500b4f0802046bdd0001c08091c100c64880080800517006548800a0800fb3019be480d2d35ab0008c494168040c0804337010aa08006080015108002cf063d45008a080463d000fc0800e0801bf70008a4804c03552c003e08003d70b1490800c08098b9000e08803c08002330e4d00802a080e8a500365c809608009e303848084140284c800400c1cf8001408031730688f08034043b78009c080006d3fefd080480800b47004f8080840805fe3016cf880e00c8ae80082080049d0040a480e00811d0d0001dc8028080074b7898ac80147169cc00b2488f28001e04e8040048673f8c0050083a2d300013480ca081bf7900172880e00b64591000008805e08449bf00006c814c01d15c004c08000c7044d5480b4087d8c300012c81882d5ca400280cdf5c023615212800180800cf7018568800c,
  0x9ab38001c080002b0800101084151003c038f2800260807219000794805803da4c00200de56c00d6088f92f00009080420800dd300da3480d408009ad04cf94812a0800095080010d0e9f7100265d66ac00480961f400700ff804003e08006118b2e68801e18a0f40082080496d013cc8815e553ab401e606ae50039609fd64002e089bc8001408007c3010c60805e080014b3ce07c805c01c1ec00a0940df40030036ce4005401b4d4005c081917100050c801e220a90002e05d3cc000c02657400120c3258003e08001af080033701d0d50016030c300024080006d425478803e080092501297c80160800fa302e98080ae26edc400ce417e3803420800251083e84806632dd18002a45af6400280a26b4001e08836800060801433001f44805a0a1808012c085478d00024082b802307000ba08006ad027dbc8072,
  0x39f6800040f1f50003208001af02c69c800a081ac0f000198802408023c9005310800807a900007608016db045e34806e0800449003d18800403303000260ebf94002808005cf08b64480bc0873ac057008004550bfa4c81780723b40024d96cec0024080004708000673921b5006e0800eed017a2080160805cbd000ef4801a0800065080018d03f281001065eb60003604da3c00561285a8001008001d3446bc8805c0801f010058d080840804e4f019b9880944cd7c00056085de8100005c81141d5e7c003c1b28ac0088080019108002b3058fd5002a082088d0005d08074a877d800d6080decd004be4801272c9780026080045d008d5c80224c261800ba0800c9d051b64824802398c01c805516c0246081d699000118803a0939f3700000c803c08388fd0003b4801808037030715ec80201726e4002804f20c0024d42344003608016f70013f880240800ad9266880802c,
  0x8051c100f030809008042190014d0807e0a36140114080325906159c81b2080019901ebf880a60839f40006035430003608003d7110dfc845208006bb24d6a08046098c4c004a08040db000d40804c08000c508a7c8803c0801d7b00b6d080360b4d140018080089b003b1c800208003b39c08b080944d94d8000e024eec005a0809d3d00023880103aed38007e080b9ad00174c8014341554009a0d05600068080060d0a6a30808a0817e330020e48324082619b00016480780800779016cb480400800b51131bbc805020177c000c0ee084003a06c3d800b41f92f0000e08159ad002b4c80661a2b98004608000d38e95e48024088492b0000b4805a08000b5080036d02d001000c080b07d002808800646b3fc002408008bd150b7c801a080006508001330f64a1000406940803d21432ec030012e454012c0813f19000ce4800808132f700073c805ac57848004251b87c001e,
  0x21778000c08026690097308016081189d000414836c08a7dc700003c803eb04f1000a0080006102505080246e9a480216102024002618d210009a080587300050480860801d63001970801608004c103e5bc80140800ffd0098bc80c00842f5f00021480301df36c005e0801b7304fa4080380801df904d1708012080463301d99c802a080949f00507880120c2bad7000004807e0803f3d005fd8806c0800f950050e0825e0801387016e74805a0357b000104d775000062571b4005c084d9e300009480b2080d09f0009d880b408000c11d22c08002080155f097f84801e0803bc3009800800a08022a307c98c805c252e44034208200e7000070809602be34000405a4bc00f808fb1d9000014800a0806c8f0002588018080014b01abc88024080078d002d0080203a2ac0001e081f49f0014bc80829c168000060800de501140c802c08204e90005cc80c408f154000e080139f004c588076cf4734004e,
  0x8001bb9570888042080440b0008bc807008052ff005ba480080802b4b05923c80460801231005388805c2800005adb5e0807c0813bb30000d8807802f08801580bed0802502217a8004a02f2ac003608036050026a880100801c450178f8800808405e9000188804c02d660007a982de400660867d39000220802e0a67ef300000c80ae080296502fef8814a7a29a4007a0720200042080921500134c82da1d73d800300801e4f0ca578802c27f9d00046027dec000c0811dad00018c80180373bc002410e8f4004405dcc4000608003a903580080cc69b858001e08003710419e480420800a810724a88270080107b004f18806c080004f02e9f0813808000bf080033703ba810024080119b0065f8806adbcf3c001808022db05bac4801808027b900360c803e09c3c80046080047f64aebc815c08082850004d48012039c60003608125cb000174801404c78c0024080130d005d5c801e,
  0x81745f0000fc803e080017502ef90800a0800a4907155c80a208018c100cf488026cb7104002a080015b00bed8800608008f505a5848036080014b0f79c0802467c5580046082c0f900027c81a0b218dc049040719c007808009eb04de8c8006a6773000de080004f268554805a0803a150005a08032056dec001e03d180004e08010bb00b7dc800c0800b3f356bdc800c080152b03ae2c8024080013d0254ec803408049d30004ec8002071f0000281f281000421fbfb40014235784001008004692b27ec801a3abd30000c0a36b8005a08013f3024f44804c2ea304000208100b70001188036083e5130001fc803c080037701fef4810008074b7000654828a08009490048d08532081ee53000bf480c802e16c00c6037070000a059994000e080008b08003d1026fe1007008000e903b640805a2c41140014b14cdc002e12b8f800620c77fc0028080038b084b4c800e,
  0x21788014208009ad0fd76481026456000654082bb1d000828804a08f2fc013e08027d102ca88800a341304000209929000704d6fd0000805b0c0003067f8e000ae5a40cc002408002690a364c801608cc700008080030502d5008030080b3c5006560801e03e104000c080496d012d7c800c489df4000a08005515bc620800c2e5648005a0801a050a095c802408007f70042cc80320952b800cc06a8d0001808007bb0ae860800c080014b00f3e8806c0884b00024378608000a080058f0f015c80b408322f10000848086084ca8d0002208024080029500b7f880600801021086ee880ac0ad640000808014bd004b508424024f18044c04b550003405431800560381ac00240800133067744800608299650002a8804608001cf05132480120d3c08005419d0d0007805af6000063cfedc007208ad4bf0000308042,
  0x82ea3f00025880080a80693000008808417e4e0004608000e5080049d04ecb5002a08002f9006fc080c608225fd00083480f85097dc0018139c9c0016080510d000c78803808009557effb88532080002b1913c4806c08291470004d4800248bf980036028e1c015a080051b043968806c08010730053408020080079d1cd18080660800a750d8d0480c01054c4001808494830001fc806a59aff000180801655001800804234e204002c2ee55c00641cb0e400240417b40434080065b08df7c802a0355b8003a0256d4000c08007611033ec80080e1f140046080028300ba90807a08298402768064500174080732b001868802e080124100e40c800c03c39c00442d2b84004e04c49000700801e6d097d1080320800aab00454c801202d518000a08011830066cc803c081a639001044801e080a17d000c60802406a0c800060801b372043248030080d6850001448032,
  0x37feb804ec01e02000400800fe90016e08056080b82d00061480302a4c940030080a247001b9480344ad32400080801f49000dac801c02c85c005408001e701f26c801208004cf0c5c8880180802bbd000f188030080095f012078802408007cd0a09e08066029b44000208062ff0006508034070068001214be2400062a1218002c0800d2100ed2080c407765800901248a8004e13338c01040800f5b01552c8124080045502ab1c803008001eb0402548014bf1bd400122cb7e001e408000df01699880200fa3d80612080276b00088c800c06b59400280800107032f648018080103f0025ec800608027ef020df0804408023450ce9f88018083b4550003588006807f0400360806b27009e6080760800eb902c40c80185f6dfc0024771654001e0801999004380801e0bed3400202428dc00300ba194003c080fc790002bc80d608046e5012a808024,
  0x19f14002a0803df304566080020b8bbc007808082cf0167b4803a0843b7d0003a8806008012af260c5881a0081213f0001e880ba080c07d0001cc805a0803533061df08052146ab400480802a9701227c813e02b620002008018c10058a080600800065080007f0b662100fc06fa8800d011bae800f0080004908001b7340699003e080300d0025b4802808010a30050c4802403ed84006808054d1008114801c037c44000808002f902710480240802c9f00110c804e08004fd003ad8817234a8a400e608023a70068a882e6080011b080017f08a36d016e08005117cca4080ea22b81c001e08010a54fb210803253c224001c22ae8c00989173a4005413e08c002a2f6ae8000c0e6db00024080548f00f0988022c08e14014a1f5ed000200bc0b0008a081aa11000a6c80a008030cb004b9c80267e44b0001c084c480006080083300d56c804208005a706637881f40804c21014d208234,
  0x30f65005e8081d63f0000a080703fdf8000122000005080009d60f6554030081f6a50004a48042041ce8005615fd4c00161efba000062a333c007201c350004408035090004d880342244c000066ef00400380835333000254800a08002092d2910802c0b3d68006a25521c0012080188f02f220809806a1f0000a081e09700015c802c081e7af001364808408039a105ba54801e080006b2c1500800c085ba4d000058818604369c018408001072300dc812e08041f901f7a880280815bef0010c8807e081579700168c80b6380cc0043008079ab001aa080de080022d08002e3018535000e08030670042e8804003c7c8007e47a54c001a08006f1008d98806408019b5036750808a9dfd1c001a08040610004288018577028005a03a3e4000c08016a9002f5c80640a8008b00000c82e402ce7c00280605640056d2c9400012041c5c0018080473500b3b4801c,
  0x8001c107bf84808c06eb5400180800c832627fc806c0b03b40006080026504d0b080280800ae507e4e0804a0802bcd005bfc80665f9200011e052134055208005c90f792080603290a0008642224c001223ad700084082124d0004788012080043f03afac800cc6fa94000634a660002408001bb00e438800a080067f00473480180875c4002a71f700009e0800a3901b28c80640800a3d09a1c480d2024ac8001a08010c90d6edc805a0a10dcd000010807c0808f6900019880140801aad00ff7080542b48d80012d43a64008e0472080002676c24004608024b5000fa88056a579cc0040024c540006080244109c720805c08b4e890000388030089390b000028800a1369ec004a0800cb95e57a08006080258d0079cc80040804b59000414800801ad5c003c080211300086c801208002837499608030052ac000185fcb90003c5577e802f4,
  0x8016f908d600803c080224b0bce98806008000650ac398803c35ffd001a48554c801e6080062b18171c83c815677c002808009a345cd5c801e7714e000201de1600018080017b08001cd0dc211002e080475d00585c801832b71c006e080224f00a3d8802806a8a800d8080266f07c8a881220dcb2c00186d0c3c004ec01bb800064cfe34001808036cd00b86c802808984df0000cc8006080011508002230115e1003208012bf2aaed4804802a79c00e4031f0c00180800a5702b5a48556080145934873880ba080003d0471cc802c11f804000a0801aa7029808805608011fb00e93c80240571340066080019908007cf00e829000c0800f4f601910805a08e0f40006082b8af000190802801c5c0002c080944f000cb88060079ce800220802063002c348078080ea1100026480260802861000998801c0825bd30004b0805a08003d1024b94803208010a5002c38805870405800500805b490039e88016,
  0xb6b20006805b190004c08001e74fb7f880440800283688f90802e087bca9000024800808035dd00b074802e08005dbbbf908804804af880096080004f066a44802a0801e1701a8988014056930008208005810873cc802a08013571b7968805408027b902caf080420606fc042e01af500072043ff405160e52400028085a26f0002d0800c0800e21258af88006836d84000c0800b510191f480180800e3b0a554c80080800761048dac8028080ef1b00144c808a083c5bd000690800c08306730002888038169b880054080571f00ade0801e08619730000c48012203500002a5a66ec009408000532c34cc8008049744002e080058f011c588014085670005802a9c000124a66f4002c0815f9b000304805a02a550010816150000102272e0006008008050023a0801e01f98c001808001757db2e4804a37efe0002808027d1000b1080863c3c1c00e2,
  0x3cba34004208001a5009c80802201bd5c001e126000004808426370000f0803c080027715ec58805a6ba9cc005ad2f8700032041bcc00161f9b0000740800d030119d880100801bd7003df8831428e73000420800f47014c248022020988001a0800f1701b86c806a080136d01d40080740801837001b5880f4c773d00042085302700003c836e0800a9700175080407a7b70004e046dac003e0804b650066c880120303f4000408001390d11e4803608003ad0b96a0807207422c001e08000710e1d8080c8579470004e08046d30333c48012080144504cd308096080033718e83c802e08009250922f8806801eda802e808001a300ff8882da7aa2ac011608874bb000028803c033950000a079be400489f5e140050043f640016080138114a0c0800e2554e4002a25f0300028080003d043f808050080035906ee6080660800fad003c4c803a,
  0x33ce8000c37c27000643df0c8000205b214005408010873c04e4849cbe6dac0048080055100a08c81708514a40016cc1578004e096d83d00000c80140526e4001808094450012ec802e080006d45a2d8802a0809b510011948050080001f080016115e08d003608873e90000888024080068300d7f0804e08054df00032c800c4f964c0028080020b10f824801e0285f001b60a57b5700000c80029b32000048082ab8d00047080fa038d0c004427417400280804c01000834801e0800ae70d80188008081e991000e68807e0802831008704809c25a7ec001637756800120800d3d00c8dc803e76c828000c08009a900b0c08028b334f0002c79b53800340800fa700fe1080bc08070190020c8810008024dd00220882900f9268008e327534000c02151c0050083577900067480540803eef00a1fc81da5880c800f609eb1c0004098edfd00000c8038,
  0x8011050757d4802008068870005e4800a064db8009c0801f9702c970800206398c00fc08030bf00bccc81e617bbc800360804c5503ac7c801c0800653005d3c806008017f50062f4801e080317f02590880247796a000247a023800720800d8d5b391481be0817851000118831e02f6bc000c08002a101061c804008027b3001d7c8086080080f04f8e88004080b6330045f081047ed0180010080a39f0020288036086d840030080147500198c803e181060000a04f3140012a0c87800d2080002905a65480180802303000aa480303e55fc0008080030102452c80120cbb00002456666800ee0800e75021024817a0ebc08000c08021f10048f0801e080009d01812c801e0803d73000648803e08068ed0044448030080619d002e1c804c08009a90e8cbc800208078ad00082080520a39a400aa0801d4b001a48803cb0819000100bc5b0005608085f90050e480940857c402ba,
  0xc9acc001c0801253426d7480f60808f230017588144220140040203702c00080803d7b009ff4800a081c283001998803e1418a4005808008f50487d48008080091d01363c800a081b3a1001068803c7d93d0002a0c4f8c00080812f010003ac800c086d49900002c804272ae5000360802231057df4806c080044901976c80340275640366080011501f1888002406b7400961849d8000608014a1001dec802a1c74b800ba08246770003ec805e63ad28004408025b108f6b0803c0a9588001c040f2000500800b1103f1c0809a08007bb00429c80300800751014c9480a4b6af4c010e080e8eb000e68810039b2c8003207790c00a20608200010033300017c0804505005f38805208004bd00d05c803c08006cd4de3ec806e060b30000a081c71b00012c80149daef40096519988001221688400be1fd2c8005c02b7f001ba,
  0x1126240046023c2800721690ec003e08024d9010ce8801e22fb64045408008ad154dc480ba08025010673b08014080205100171881620341540004bf714400026287a800240801b41000f50804808000c1182620801c083c1c1000078802c01b550000a01dcc40050038314001c0801d1b0ae48c8012080003508001e7052081003008000b308000d308bda100660c37bc002094adbc00a84805e4002a080097732ac5080828cf13c011408064c100024c806604210800aaa31e84006c04a8b4040c080079d00815482160801ecb033a088036080050b9a8f3c801e08021c10007208044080265300219880180800acf00170880360800209011d1c80460800d0f023010812e0910b4002a08001cd33580080be08027ef0164dc8002213c80000a03f0240080080215b005e34801e0872b9f00007081c01ac9d0002aaef21c0002bf8fb800b21123ec0044,
  0x3178400524b39a8000e08f9a4004c01db8c002a52a0a000200bf1e0001e285cf4001205a3400028129b10000c080298f001b48803805999800460c44dc002c3db2bc04b00e0764004207526000ca038b74003c26ed34002608000470ba1a88022080035b006ec4809608b41e70000a8800e5172ec001e08001850ad600805273044c0258032ab401da187cf80008037fe8001c0800359014cd080680800503004220802211a62400a40653e40024080038b00685480060809373000200801e08018f5016474809c08001e701642c8004080008908000ad0229ed03923fba2000040801a7d0f86e880300800bfb00e3588078080024b244938809e151f2400420800aed1c1458805e08003f500474c80200800cb5038d74803a522ca8005402433000aac8115400b2312e28009e080166f003b548204,
  0x803e330025c4806408084af00048c807805f61c014008011fb001c3c8040080102b002f7c8006a63068003208429a9000464826827198c02c60809a0f0009f880100819303000ac8800c08008ad521b80801a05ad7c0028d9f41c001a08053fb004318804c081d5d50011d0804402ec58002a080366b012b248072080518f00373080829d5a2c004a08003a1003f28829a0800337013094800a96ad1000420b294400660800e8f6828c0808c020408008a0804fbb007e04801608005813606a880080801b83020be8801c0800049080010770e7e100ba08013690037d480a8047db4002602ee50001c08000830a6f98801410d1d0015408004d5072f1880ba08003b30fca2c813408007eb043ce4801c0800e5d092bbc80a40801f99000b74805e0800e210046b0814c080881b00278880ee55181400cc080b62900240c800206cee0005408005cb031648802a19989400a202d6a0037c0908b8000e,
  0x813a590002c4801403e3e4000a0bf4300048080b4c10005408092080c3650028b4804e080023b035600804c0803d8504e34880360f4584004808017ff001194806c11f91c01820a5290003c01a908005401ae10004231c83400100854b990000b480b4b4146400960800511018c1880260834de90000bc83a65b4160004e61f74c00149bc9cc005a74c4080052b765dc013e05ed58011051f3b800060b9804000608002abc4a210801810ae6000060808717000f2c8010bdcf54001405ad3400a00800cc702d29480c60802ce3002e8080d29e24ac0272188a28000a0ae6e4003008e7403000024800207c1800024080142f001b5880845f29d0001208008dd00364c803402687400080312f4023208005bf1da5d080de08002bd14b23c805608004b11515f8803a19a01c006803d04c0024,
  0x8000e5014ac0804208012cd3901d4803017f934005c081f5890000dc80340800d550b14bc80a249d358000608004eb902f04805c08005fb008ef4800a022da00012081663f0008348288082040d00081c81080197f4016807f41c00240994ec003284032000480e1910000a0e3cc404263567f000381b5c00003c0802e03001378801e0de13c00240800a8b0219ac807808000c5080014b0a39b500640a4ab4004a0fa688006a0800eb900501c802608000a702ac0880062e951c002408b9d5f00001c80040800ed1059ab4800c0812a370017348086062d0801b60800df30a124c823a0a370800060a7e9c000a08007e10136f8803808014a134aed880be038154000608017b90050a0801e08037f3005d848072080023303c90080a408016db1895188084080006708005d1051c71016c0807861000798806e080151f03903480960d0cd0006408000c10fd1b8806e0800e350030a480d0,
  0x8000a701e8ec80e21c8b58002a08004fdd9a3f4801a497ec000d808097510002b080a80806779015440800a086bccb0000fc8056083800006408008c3003588800603f3fc000608038050005a0801ecb721c000c080cdbb00015c801235b6c800121ea37400422fe20000b0409de000583b0850021220f264033608001911aa5e0801c02cec8024008001fd03a1e880500801aab01cbf8800a080ca070007d480780800fd9006d4480363df758000c08006c5016080800e080868700128c803c08004691aed2480960802681002d40809c080022311a698806608010fd10667c800c0804bd901b1e48004033a1400840800083020ae480020836ec90001f0801cd2a398003c080015b037aa0803608069bb00bb5c806008022b7009024804e0800c835461388018087f3c1000138808c080024b08002e701b611002a08052e501c45c816e08040df005aa0801602c78400800800dab3906d480481df1940052,
  0x82be59000474806e080028108008270070a90028056ec8000c080210d0403e08042080085f027054807a080283108d60883969479fc002e0db5a000440a2028005808004813321d880180800c2f0015d88060080049d539c88800e04303c000a0800c1100bf588030080068506c3a880e60802f5100b89480f00800821006d6c80ee08032ed00096081400ae92002a0100ee0000a4abf44000208115cf0000e8808201e1bc001807323c013245ab90003084f1b0027201f5ac0090080240b001cf4800608000350800139075e0100483112d0000a7b8874001808009f50074c48054081159d000e7c80360800d0f01bb88800c0806901000c0080240800329005d488062b4394c01380800d03448b94801c5bf74c000c447744000c38b2fc004208000c1045e88800c0803db5000780803e0800af10022b482860819331001c68823c08043eb000c808318083e96b000130808408003a92b3a98801e,
  0x82b89d000254800614c2a8012c697b100004080007106f70880200808f4b0039e880a867f078000c6a988000280a5750000e0425ec004638f14800ae080139d010524838a059928002ca577c0008e0a48f8f00000c806c08001f3080046300cbf501a615e980004c0d1ad800080803307002188819c0800d212021a080200802719026720801e08033a300079c8034087e893000024802408004c7005ab480540805c0900591c80380802bfd075f1c80dc720a7400e0080478700034c800a080130703c0308038d9ed6000b43e1c2800d6035964029c0219c40048080d4f90009dc81480800d2d003b0480560807f1300194880540802b69000f208052080300d001704803608000ad08000e90bd571006e82082c002e4e6918006c919080004408001a3078b6881560279ec0064037e6c00121ef96000782b51b00104080bf6b0034588022080150b00351c8060,
  0xb67d2c00f001de14012208006a30559f082c40800419005fc88052080058105b3bc8024080159b011e44800208003010155688112140c4c000608056ad0017e8803e081a1b90005a4802a31232800c4089c9a10000f0801408004ff079ec8803c080038b0059b0805e08064ab00162c848608000611d5db880380800a6100500880040693900048080008b08000f11192e1000ea4134c0022080be15000180801a0820753000c8c8082080332f08f53880320801a0316f694811e08002816ba5b882ea0823e6700116c8076080083f33c168809602b8e40002080ed11000578803c2920c0002a129e9c0010080293f0ae1a4803c08023c50432b4803e084aab9000208800a080060d0358a4800e080181d10c238813c0a81b00194c30ec802c219ebdc002a2ab5b00050230a70000608002872d778c80040814495000354803805fd6400360800259c27020804c08001d3008e9880920801763159c2c80221bdda00086,
  0x806011002554802856f2440024080015d147594805a0801c81020c8880e41dc340004208057d1029e7480540800f7f061eb4819e0841e370000488246108b0400d208010f3001f388024080455504a2e0802c82d6c8001809be73d000008803c080013d071960802e52629c004403683c0048080095900d0c48006080009517e3a080a206bb640076080f9b90000f081580808a0b00058080ea080116919273c80c00800de500f5b4802a0800455080a6880be08000890402fc80300b9a3c00260804f9100fa908046080fdf300561c800637c128004401fb50011808011a5394320812e08000fb00f8ec806a08001670197d081f202db340078080059f0d1874800c08be0c000833ab2c0054129524007e040e5000a00802d71030d5080386592a0001042c0c0001e080045500a1f4800e551f08000408045130006608018080c8e700507080560828b9700012482941e69f400f4,
  0x800bcb0022248034081db79001b248038c1a31400520800049080006d0a78c90054ade020006008026d501e1e0810e08007d312c924823a08007090388b08048080003b080026b054fc1007437efb8000c1255c00004090978004a08161a10001c4801008002c5007e9c802c083a13500032c80ae080015b01943080a803688002b2c34de4000417cafc00ba080017f431520805c0fb76800ca0802c8700615c800e28065800064da89c000408001f304296c8006256848000e84bf8c00520800aab0720d88054080005908001c1038371401e080167500879c800808003b3004dfc802a08001190662f080f03c9350007808150b50034c080b208017e9147c84804e0800f6b001a4080180800d2d0749d080080800043080009736e501000608bef6d00002c806608010f131d698803c0aab90000a75042c017a08000d303697880fc08002f5047c70803617372400e4080109d0072e480129bd04800bc269b600006,
  0xb8ae0004208015430085e4800a0801c4b003a08800e07568c0016882c0000140802029040fd8802808001cf080031304f039000e0a6cf4003a080035b004c38802a04848c000825bd340042b15d70008e080a2af00576c813a0800a1f018280832424fe4800b803f5b80014aea3a000e232304c00d202c598006008005510039d881dc06dc40001e081580500229c802a0800ed53ed2b0802837d0a0009201c3b4019c0ccbdc0048083be2b00060c80140303ac001c080f4990014dc800e9c3c28004008416e30004c88024081ebc9000090800e0858a350000348132082328d000130804cacbb88000806d688007055543800140808fef00028080cc021928020e08003fd080041b00873d02ba08021af0072f880400868fed000108806604e5c4005a158c8800268f82940066166c400006080134500a654803a324e40003e,
  0x108f5c00ac11865c001208005931783988008a1f6f800ac08002f50061e0807a08464bd00016c807201d018001008001bb00abd880081400a80016080546b000aa4801a080d03d001bf8801e0a12fc004008004930800647003ead001e08000250a4f40802c0800de506ae9880a2080018dcd2bfc841408000a3018aac813c49e2c40030082cb3100009c804a867eb0002e03a38c000c083d3a30000b4808008040670067cc805e042f60000238bc9402b6080003d04f590810e0c88a4011008000a3034954803a081bd5d000cc0802c08019c7004b588034080063d28590080120451ec001a08000a70800151236c790040301488000c1bdb3000680803d0d021a40802a08006f73a861c803402f28c008c081e143000ebc80d201f178012002154802a658b184023e4fe5400020b99c80004608013431133f480241a3fc4003049d9ac00360330600380,
  0x136d70000e0813a2d000d64807c5b05e40306080160903f27080c002499002caa9e2c4004a081231900317880160800101155454804211d9d80008080b7a90003f880160812be900030c80320972e8000c052840014a95c5dc0064843ef4000608118c9003d988138030b880002063f94009c9ed8a4009608000657c7080800608001af00991c804e054ec80034080019101d6d0801a08006a30024f480dc080e99500120c823c0806c9b00367c80d0080029301145480da08024df008828803408001a300b13080ea08067cd0002ac800639b2500050080051700e330801608cd4ed00002480a84a17bc0020087622b0000a48066071d8800720817c750002cc800a2cacf0001e8ea40c000233a270002a1b91040078567ac40150080079d0058c480be080033d06aa7082ac0810d230028f880e4138d50023c14163801366db42c0014,
  0x1ac62800380801d7d0037d8804648da3401320802f11013038800e04e3bc001208020e308dae8807e0800bcf00be34802208000fb080038b03709900b60800fe9005fbc8126a2dc40022819bb3000280804e1d002b20808608014e30019cc800a084900004227a43400080b756c0042083c8b9000188801816f768004008267250000d88098895fd8032a8304d4001c080038f0a338c8044080128f0035848082829dd000660844ec70000e480840802a65005dcc80d208006f1007758804e10830c0030048e04003c01c6ec0050080147501c7b4801c0b80d40084be5564007202214000144dcdb800121b853400100800d0101104c80069b1738001808002f53bbff8805ad1f94c002a080002908001f7129d51001404b0c8009a080551b02d54c80260bff08001c0807ef10013b081980801d9f078d80800e02e6b4002a1c2d900010,
  0x8006850e7ed0801e05bbcc002a0800cf7516e4080488d6e700024c763c800920cca1c0012080024b0140e0804c0686b800185a3af8018e08002813afebc80280807c93010d4c80480801525025fa480620311c80036081b4cd0004e4803c025fdc005e0858b6700004884b6080591702b17c82e8178a640014040594001e0801afb075748801e09c8d4000c080003b08000a337175d005404bbfc002e75a80000360817cdd0028d4802c08000e92b759c803408000bf11178c803c080013341c1fc802608018130058d080600c5890000608013930021ac800c089a9af0000a480163b730000080a9270003a08018b90130ec805008117a900035c801e080f0cb000320800a0587dc003c01bf6c00bc0812efb00091c808e080004f5e7b808188b36630013608019cf0c1bcc818e08007130095388028647e680078080321d0028c88084081f7ad000660800c0817e33001cf88018,
  0x8001cf29651c801e080013d016580800a90dd64000e773dd0002808001854d700080181ec4b000720819117001b9c8024197b8c00060804bad00178880080394480106080554f003a2c81046694cc0022be0350002c08022db077b488024086a56b00011080ae0abbb4015a08000bf08002bd0d158102c0bb0000012c0813561003478803c080c36700031080280802e970675608048080074f00fd508014080bd35002038801804d0680010083c30b000048802408005ab051090801e080130d10ece48036080033702fa488032091bbc007e08273b90000c880180801d3f0f4b08801c080033d337320801246242c0066a42c50002a02064c0050091e9402a614369001fc08000f105e1288170317a58021c0801efd002e6080c0186e60001c0233280018206208003e1bd174001c08013d900bba480600807e05000414800608146cf000108800e30b65c0046,
  0x180001321ee9080d613476c00aa83e8100108082035d0001008046080051588236c802c08016f7037c8480160802e57002370808c065d08053205703c008005497c005208004ff0d23f0800e083659b0004b480fa0ecac0004a0229cc003a087078004808005950278b88008080bb6d007dc8807278e0d400041f62fc0024080040f00b574802601a998001c0800481031920802608017230029fc804201a6b00036080475d01276c8022259320003c080055d0ba7c8803c08004192fbf50801a85fb34002e0eeaa0000e573c2c0024080bb2d00299c8082080015b024a08802c08001c9007ba0802a08030ef0017fc807002327400980803e4100a624810c08004cf43cd4c85061d60d802080802089002a7880b6080c1db004de4804834541c001c0f5ab4001408000a70800565022a7500480802e5b000ac4800603713000060800fb3003db4800a08000d31036b0801a,
  0x8008290c4dc4803e08001190800449047a71010608100790029ac801208004c1141de0803008000a706090080bc08051a30003f880340382200020b27c20002a02285c00120802bbd0007288028046db80062099c937000014806c055ebc007e08000b5080041b027281005a080010d080026b03185d407e0800f0708d6d0803c0835a490000c88016080011500d35c80ce0804561001d50810609bdfc00500800c5f1389a4802a081b92b000130802a69fefc01b6080040705b390803008002e3080061f00c49100b208015d701bc3c801e0800097168db0801e08001c1080064d009505007208009c7033e7080620803ed701eb2c832a084acad0000c8815c4af5a000469d1754004824a824000e72bb78007e08d374b000014801c38bcd4003c0e925c0038080092302464c80224a69580036081846f0003cc80ba01a4a80108080050b11bd58803008086ef002f5880363cb2740008080340100765480b2137928008463d2300080,
  0x38a538000c1c44b000060bf14400220800e7d1fdf4080060b4a8c0054080136d00cda4800608000a3166980804a0800f0b41e0dc809a0802a6d03d128801a72b134019808065c50069c480340812d9d0000cc80d80803865040ca4808633e81000060815133001fcc801e08001390448188016087909d0000cc802414f40c0036080582b002ce880d25bdd2404882b265c02103e05e4000c13340c00160801a6909c1508018080090500ccc0801808001af08001f30a6b910008d26680003a08003730072e480200320b4004635dcc0004e182a84004817c154000c08e46400c008000a708001cf041d9d01fa0800493886238801208000a308004c10562f5001601d53800200801da70026a8801e157a6c00060800dcd0d62708046080025100f6b480d80b5e0c00da0801aad05b9c08078080074b37ed7080424c84540016080ae4900492080120801edd0dc11c832a097db801ce,
  0x800233283c808014080e8a9000bd880b408015bb00179080520810edd002bd48098080069d00349c802e0801273009cc080aa7903840022080219703bfe88056081e69100075480900800eb9172a24800a08003b3006708800c08000614ef2108038080050944da4080040814395000198803c08004cf022d40803808006f70023f081a2026c0401500802afb09cd8c83c6a0bea0006e01c91c00120b7460000c30c7a8004006c468004433d04000700800029080061f0a7e210026081f16300121c802e08059030071b8801402b37000240862a800e21e7bfc010802262c00066a5d3800080b2c8800044b5f10000203b3fc001c08185b70009e4803c08000b30a15148032084e19d000038803c08000e30697c0c078142bb002d61348b403c00801b9d05839c82023da82000620844f4000a080286106f978802a08740bf000144804808003b300a9bc80920e27c0000c,
  0x801709002b14802008445c900008c8012066dd80034080245f0020d0805a08038cf002ea480200803c3500301c80b204b25800080416480028080aae9000a3880200801880034081c23100027080da0c85dc02140550d400420800bc3229fb080427418c4027636486003aa55de0c005808005950116ac804e07a880004a08001c10087f4801e0f3530001e080108700d84c802a095ee0300002080300b05c00024080096b004ce88006177e2c004c091b75700003c802c02277400420801025004718803c02a08000ca0a5847b00000c8042080157f003eb88024080000d117120c1f45a8b18003a0804243000bac805c0801b65005edc80361bf0e000520800359013d94804802250c008a08006d90061f88134d4041001060800029066b34811040af6c026251fc000098080159b002ff08030080019902d770803a080e17700047480980b2b3400a6,
  0x80684b0013e08024026808000c01ef00004a25d96c00100818c070000b480120337c800320804ccd000914805a08059750094908046080152900bb148092080062f00bb608004218808006008003e5005b38809008247c10001388386065fa4000a080210d003408835c0800139b49560806608003970c2b84802a178880000408037030012d8807e08007cd00327c8042080008908000fb0354a900cc0250e00014b9c138000a080df8500714c8030083ffa30000848002080327700a040801c080010702bc98803e080329904800480220800241026f288036085637d00009c80240801b4003e02f738001c873360005402ae880060080cea7001308802a6f9834003e08000e331de2880760800053080009d03bd6d4078080045d2be6fc8008d14f94009c083224f000704807e0c01e8049608019b101f1c480180aaacc0066080022d06d1a0804a4c98bc0096036da0005a0801c27099fdc81a8,
  0x8007b5004d5880080801a3f0157a88084027a10003c08014a1043eb88040be19b800180800053407028802a080009d2b12a48014080058100c2ec8012080b5010005688016066fe400020824ac300032880061c23a4001e019c900028080206903dbc0805a8377ec0084c9372c018e263f38005408003b3008cc081c207ad7c038e080038b53d4e0801e40845c00921c9ac00070212fa0001208004692bb06c801e0800373008d00801e0803dc9000534801a02f690000a42c7a400065a0c3000ea080411101ac1c800e080013302a68080360802867004b5c800a0f2400004808a5d000120801993007434804e5bfd1000080802c810014e08016080013db8e534809e15f4a8029e0800b7b012504802a126b2800140d1d80007c5b29d80056080098900dbec81264809b001da0803c8900118c81bc082b60d0008a4807036615c0012,
  0x48224c002408402e300019480180e6da4002a080413301fae080e4083d975000158802208be1ed00009c802037fae40042212b9000160802d0704b6b480bc08002950fd4bc817a08016e502e958859215323400060818a2b000168804a0305a4002210cb300078288f00000e08068d70010c480ac08328a90002f480e008007d30020b4803408003fb7587e4801e08014b726e5a88054083e129000180803608003c7005ebc80182464d400501a054c00121e33e000120bc9b400962c9c3001320808bdb013bbc80600a254e1000014803408000ad530d3c80661948c800240c4950003c08001612bdfb880200802dc5000a18800a08004e127ae6c805001c004007e08001e7156448802a01fe8c0070080139f000bdc803036f36c00364e3c1802d81fed28003408003370843308050051cb001c00800293ac41f082d808004e1003b6082aa8436e40012,
  0x801a2d0034c8801a59a5d400ee028ba800481585f8009c24e550002a11a03c004808002b30066cc802409b58c043a08285e50002b080dc041bf800d808f0eb100001881404b7498000c0801ea10660d080e408024bb001858806636a09c0012187d98002252ddb4006c0801f0d08d054801227ac38002a057d1400085a71b400060af64800120fa5ec00c00801337002b54802207686000680801faf07a890804e043bac00b8d24a7c00808180a4003a09cdb0007a080041bbe23ec81844482fc04820803d2d0044f080ea08008330044bc8004199b84000220ef3000a8039aa0012406fa98001a080010d01f9dc803404ae8c004208ca8fd00001880840800035384e10805a085643d0000b4813e0800e712f8980803c48b178002a36027c00080405f400222e9920001a,
  0x8002cf0773fc800403881400360804a03020da88074080b70500691080065bd71400040347ac001e0800119409680802c080be27000da8801c5e4d9000362e788c003642c16800b608000fb0a855c806402b23c0002080f47f0052a080480808923004ed0806a0ba504002a0802b310a5a9880120a3494001808074ab001c8c806c095094002408005d1120ccc802a080007f080014b034261002c08001b108c4f88036080823300061c80060800cc7011c90805a0257540040d6980c01bc31f11c00f21b9d0000ae0800e2701271c80ac080033d016e5485360916600006052db4000a080035bd884c080620800f6b002ec4805a0825e8000c0835071000050800a76e06c001e08002e72059e0801493113800300ddd28000c2c59c0001c329b9800b0080236b02e0a88088a10ce8001208269d1000bdc8050080017b503b6c810008000df346b0c8036,
  0x13b3dc001e080018d45e860810618a2cc019808691cf000024813297e900002c0800065080017b1fe7b9002a2a49b4007808268cd0002e4801208019fd001e40801e0803afd0020a4806a0800119080028d035791004e1d46b4000608022db01c4b88098080074509e9a8806c2d8a8000460807603000ad4801413032400ba31ddf800180e53e8006608005ab02388481d40800989049f6483a604bb880002097a42700001c800a601a1000c80243400010081059d0010e081ce080539f0003e4805608001eb08005f3008f0900f6080134306b8f4813c08151e500074480304dd7a4002402dbc400324b26d800180804d2f00227880040800a7b51d4d0804208005cb0b58848020080179f00215c80288ecbb40072080006b046ea880260800e5d00f0c48012080046908005a7003c29004608001a300f7bc803e0805dd30136c080e40eabc800400814e09001a8880da1daddc06a2080abfb0005008082495bc40068,
  0x3b320002a08008a560983c80240800b2d548b34800cc65d9400960829101000080806a11f1b401f80811b8100123c8434080611b000904800c1ec97c000a0acff8004e080035b07d5bc800e2024b0000a0802fe7014dcc801a080ff5b002c68804c20421000ae07314c001a080016708c20082fe080d5c700029480260801ad70018988010dbe298001a080d55f004a9c801c083f2630000e48032081092b000c888018082450b0000f8800a1156740026080077303338880280800a85628c98808c080050b00505080180daaa0004008027ef0273608020080011b080064701eaa1004601c41c0014066a6c002a0800a615966d8801e0809e95001a44804e080085d23aa00805208025f700153c8078399bac002a03efb80072088f8c00de040d5802e8080b54b000dc88038100004321450880662d5054001e0800fb3204c1080780801f850300408102082dbfb00033480042c7cb4002c,
  0x19b78007e113eec001e0801fb504c590801202954400140800cc705e5dc801e080876b003b488054ac0c00003a0801ead0152ac80cc080e917000f24821c08017bf0026dc842008001fd7f6b2480c6020310003e0803be3067354800c080021d016e7480120804855014578801c2e7100008408002d77b3888807808013270628688026080035f017954801e080089ba829808006bbea1c003005227c001657223800084ba8b8009620c0cc005a282cb800940811c9b0013b080ae08079c900546c800806f91c0006057f680024336bf000a04e1b90006208050ed0057c480060287000054087913b0001788084080077931e35080960800c312d29448004081656b0012cc801e17df600068026f90007808011451644e08046081b9c10007a4805c7f0514001c0801169000d74800c0226d4001a6b0738000a02b32c003e08021e50718e880b4,
  0x9844d7000010803408000d301b258800e7ea87c008208002cf080035f017ce90032080446f00c0f4801009822c000e0800a2106e798803414da200012080422f000f9c813a0258f8001c0801d4b0084308044082af2f000158800a080016f3dbda480980c5c74010212a780002206dc44003c0801e95005f94800608024850006a8806e27253c002e032880006008007e131d940801e1f99ec000208002590c5780806002a8c001b40a29d802ba08282610005cc812a08003f507959080500801f4b01c070800a0f66e400a88639c400962b6c20006e0809cd700e8ac82b80806a6701c1a480828133900014081d159001b88804e0801fe70fa01c804e2dc2b00064080060d00ef88801203291c00020508c00040080112d2e92c080180800d01026d3080f6080038f0240fc81160878a80042478c4c002408015410428d4802408012b50010f480840805d3d00070481ba,
  0x87d5fd0000688054080442300368080f608095b700037c80544f08c400c01772bc0012082b59100006880340800f4302c2e080e05958e00042080051507489c86cc04bc1c0016080fc010004988014080293f001a308078108940002e0b5f8c00061eeaa800260819cb50000ac806c0a04ec000c08003b9007c94801c08004c1abb88c801e0800067080006d0503e9005c080014b00fbf080667bc52c003008ec16b00002c802e07b738000e02dfac001e0c4cd00082020a540062080df5b0004d88004083c5b70000c0807e08001c900936c800871d04c00223868b0007808001391d5e00805008067ab0212e0800a0ab444003002727c0048080d0690006e4802a8bb4f8007e2a0f6c0018c03bc4006c080137b00a044802a08000c706c2d080300800101486bd082d8080006d08003e5020da102f2080001d48de0c819a05cca800040e5c80004216395c0026,
  0x89f2650000688030081a82b000238801c0801aa703eee0805c0837909000148800c0573700006080009708002830a254500404fc7c400560801dc5000898803a1aafe4000c03530400368269200270152c4004bc087fa4d00007880080801093004748800c08009350618a080540800347052a78804e036364004e080091d03e6c08016d9a0ac0048080013309fdd480b05873fc00044212840062cfeae8002808010c1003ca8804405aa00000a07560c000e8fbdf000be0350dc0012546330003e01990400185042b400780800fb30044cc803c036a640006028cf0001e080316700e2b480041ef5040066080169f008700803e0d12dc007e06a528002e08e52400320800a9351ab88801e080199700392c8006ac8c80000c0a734800126771f400d25ae1a000180548f0010808000e905a4a0809c,
  0x80050307d2208036a26aa40006825f18004237e36c00020800047944660803a08028130446c4806e77b4b0000a0801b6b0ec87480200a83d4001c1965cc00300800ae509125480840919740008081c5ad00011c801608f8e0001e0c7f74006608009ad014058801a08027c1000dcc800a080011b6a0530800e08002410f0afc802a0800cb30a89a0800a08004eb1b225c802438df24001e020aa8000c080138b183cf080020254bc00220913f800240800bc314f7608012097cfcb000024804e08017410d8ae0801e080040f0173f4808656f7b800a00e5db8005a13023c000e0805bb1003b6880b82cb5a8061408039af06413080be080148d0090cc80780805c5100683480180696e4007419b4ac001067545c006802465c00520800035080040909ea49001e083e81f000294800e08002d7013300809c080002f0c4888801c080004707803080980362e00054,
  0x8fe891000024813806f72c006008001fd2c96c4800c08083e90007d480240a3130700000c802001d7f4001c4019dc001464d50400060885e6500006880220800a7f01d544806808021970074bc8024082d08f0000d480542b1bf40168088fce300001c81000801e2b13362c83025af070000c04bed8003a08038350010d480f6647b6800e008000616b642881e40805f990013508114055e18000c08002653b1690806808002f9004a208036038d2c002a0801ec10186a0807808005990045108046bb13f4002a080cbd10051f0804822c8000030080028152f4a0800808001df092b308028080051579a7c080020970f4700001c808408002cf0132c4800415b1e40066080001f08000534dfb2100140800c110015b880181f91c8002ebaaeb400680800cf704e4f480240801da500ca6c832408294a9000a1c804c0808f3f0086c4855a17020000120631f4009640ec1000640285480024,
  0x80f5fb00162c809208000c708000e95574e100540219b800ee08047b10004d480de08002dd01ab2080aa080254b000b6c800654f380002208005b3003fe48056742d90000a08000130cf6fc80540800fef0444fc80440800b9b00fe6c817206730801a6057eec024a93640800cc0e9af0004481f69800062f45d400360802e0d02f4708006081ada30007f48016083748003c0801f99000b40801408017090066088084d74b300160080094904aeb08042080254303d6bc801246e6d800180800fa31237f88030851448004e822234001a93c5a800e212b4fc0212080e70d0006e08040080047f0196208026080074f00cac4808a08192b50011808028080018d03d590801e16b80400980936a40016082d0fb00010880b00801a2d0295b88130080028700730880ba080090501fe3c800203f920004e09ffe2f0000148012080059505d92081ce02722c0154080276b058584800c,
  0x20b5cc00260855e770001b880160805d5b01b4bc80841c7c7c0422080a0b700c4708046341e8c02ba01adb0003a080224b066264807a08ceb4b000028802a080003b148c54802a18a480001e0807fc30009ac80ba9fe3900046080199706e604802c0868bf300002c80300800c83120d24803a08000a7024798801208006c5005124801e0876d410001088036080017f0aeef4802a03ae780008082cd9d0005a8801c080082382a37080480802501005b2080920808e8d00022480360801ca50ec990806a0deb4c003836f644003002e2ec06460811563003060830e02059400220800047035a0080082a38f0002e08003b9218a0c803c09c774005408019b50c66b4801a08005a70de74080040802e5b002c2880380800d8500759880160803e65014334804a06cd4800540b97a000341c4328003e019cfc0052080038b217cc8800e081fdb9000fec8016080115f005730811008004c700a5b08016,
  0x80009d188f30805808138cd0018c0801808009a9897e10806648192c001a0800293080033500bbd1000a02a24c002ad19f88003c08005a7a74ff0804470136801420ba35402d84eeb84004050c69400060a0cf80054ce42400044a0df6800e20ba7bc004201a85000060800ec3003da4800c7c7f4c001a0800dd3001a08802808005f34ea308803e18000111b281c8030080050b130dfc800a08003fb009ac88036085aa850002c4809c080d8ad001524805035804c0010080040f7a9b2c80240800f53498c0c80020809b3500d46880b44a4c40026a081f30300008c80d09cf5ac014608002834f4e4082160800d79190934826e07f00801a403c690004e08014bd00ecdc801a0861afb000160803a096cc0d00000c80080801a6b02b8f480040800aa90c0474805408001d308002b3013b0d000201db780016091518d0000248056080729b0004d08042080334700a10c80180ca8cb70000048004,
  0x8006fb0382d48054094cc9500000c80da0804531000688805808000ef080040f01d539001408003b30800469004d810018085028b0000b08058878fa0001a0824d6d0009d48046069660001e082a11900011480f208435d900014080a21856bc02b808002c5014b8481440807219009f1480d061e7d4001e080a0fd0025f8800c080148d1910d0809cc3e7d8000c0802029004ec0805008322c30000a080760e88840024080031d03425480060fe6a00036080026900ab9c803003ebec00607f0fa4000608201790002b880185ecb18002044676800040822f0001203707400260c63e000460fbf04002a0800f2500e7008026080011508001c100cddd001e61c1780004076230003608001eb314184809808007db001ff48016028608005c082d5c5000070800a20b8240054c1dcc4005c420d4c008406bd040030083e9330002448082080011b018e708044707938000c,
  0x801e01000ab48046710f70000e08051a7014f548078207a3400040810aff00135c801a0800f6746af18802819090800080800175080017f037d69007ebf03e400640803749031fd48018153d1401f408001bb02de0c80700807b71000f24820c04fff400e284447001f808001d33521a082a00803fcd001860804e0817843000ccc80201499d40034025c140002430cb8005e05d86400480800c111bef7c8014053354000a01fef00008021040001e08190fd00059c804c08023bf000b64801408a5b41000034803c08000ef080014b060b55001c0812fe900381c8002227870003c080bb910009f8801816f688006003b28801aa081dd3d00017c802a080019115ed80804c27217800c2080015b0c224c8006080be750006e8863c13e5e0000a08033ad06fccc80c60800125315cc0800c08012c10080b8804a1018fc002eab199800120bbefc00120803fd3014eb0801e,
  0x623f8008a04639c000a08018a7006ff080140805c510013488024080074b717d0080540801003074de880cadb9e4c01e6067458001e351bdc00140801613137be4810809fe6c022c3a5d2c03b6080425500d0c0801e080872f00132480120824e000340800049080061703d5190030080410902b0f88090081e2650001c88006082f21b0000cc8042a829b800540804a23005340800c08006cd0111488002080266501621c804808002ef4c9214801e03e33800041108b0005a10002e7008bbc804a0369c800100805ed900373880d408008cb01cac080d03d1460002c21c32800ac0800653d46190822a63cadc054c0807e9d0018a480360805beb024ae880280448f8005408162df0020a0809e08002e700f5b4800c037804003a06a8d8003c08016f900b9a0801208107d1000534802a0800067027ee88014712640000408004192b627880300801c4b0e9838807e0364440020,
  0x2263540004020844013e08000470363308050080321700e0b0801e080138106692c8022057450003077f910026c080143b0015c883000801faf14cfa881c00800b470429188146ce3734004e080080f00eff0802e08004272b950c80722d0030000808000e3080013d04cf41000408018df2524388008080ca800841f68e000100803cdd003c00801e0c824400360804945032f888060080019900ac088098031c78003c080025708002e30062910076080b7cb00210c804a1e8b7000640815f3d00010880120a911c00200800709249ca4804c080156b068ed4802c66634400be08125050014b8807e080012502c0c482a65a6c3000ae1d13b4005c0800dd3016ce4809c080afb700148c811808001cd023424819ad43960011815e190003208731ed000064804008020c5003744800608216f70003c0802c08083dd000748801c0800e9b0530d0806e080368b00185c80342e20e4006e9564d0003c,
  0xddd780006128994008a08069d300a698806601ed2c002c,
]

theorem S0 : RSFrame.seg 52065329000000 52065329997616 0x410410000114514114500114504000414510414510504114500114114514110414514514514514504144554445510555554514515514505514455555514510554505114515555514555515514511554514514515514554515554515515515554555555514555554515555555555555555555555554554555555515555150555555505515555554515515555555515554555555555554555555514554555515555155514555555555555555555555555555554105555515555515555555555554554555515555555555555555515555554515555555555555555554555555555515555515555555555555515555555545555555555514555555555554555555555555515554555554555555554555555555555555555515555555555555555515515555555555555555154555515514554555555555555555554554555555514554554555555555554555555555555554555555515555554555555555555554555555555555555555555555515554555555555545555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065328991808 0x0 D0 7649 = true := by decide +kernel

theorem F : RSFrame.finOK 52065329000000 52065330000000 52065329997616 0x410410000114514114500114504000414510414510504114500114114514110414514514514514504144554445510555554514515514505514455555514510554505114515555514555515514511554514514515514554515554515515515554555555514555554515555555555555555555555554554555555515555150555555505515555554515515555555515554555555555554555555514554555515555155514555555555555555555555555555554105555515555515555555555554554555515555555555555555515555554515555555555555555554555555555515555515555555555555515555555545555555555514555555555554555555555555515554555554555555554555555555555555555515555555555555555515515555555555555555154555515514554555555555555555554554555555514554554555555555554555555555555554555555515555554555555555555554555555555555555555555555515554555555555545555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065329 * 1000000 ≤ n → n < 52065330 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065329000000 52065328991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065329 <= b) (hhi : b < 52065330) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065329 52065330 RSData.cov b hb hlo hhi
