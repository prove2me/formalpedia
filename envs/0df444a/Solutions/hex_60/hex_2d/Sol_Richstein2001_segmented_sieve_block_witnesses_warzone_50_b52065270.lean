-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065270
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:17.810045+00:00
-- url     : https://prove2.me/submissions/dfb8984f-9ae2-4391-9a4d-6de45628bee3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065270. Every even n in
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
  0x3edec00060801d410f3a40801808062db002410800aae3e6400480801795297e648054080244300863480540fbdb4006014133c00a20801139130c688026045dc40096080159b00dee0801008003e500dc80804231a484003e08588000340800407013758804408001af0cea108010083b5000060805fcf0046bc8008080006b034474803a080817d000d2080021fa294000a0800d0f003b28805c0801525002dd080300fd01000480216a000f438d198063c080039700b34080321e2adc0060331ef4009a023fb8001408024670886c0804e03511c004803b57c00060800a573f9b98800a08000c103ddc48008080631d0041cc8070062ebc000208003057cc000800c0389980004ca12e0000e08713e90000c480460800f170108788012081436300012c80361c5708001802e758000c08032e9003660802041fda0002a0800c9100127c956a,
  0x198000050080002508000530f26e1002e16b3b402065a7f88001c08004a9008ac080c608005950042fc807a080087101874080120809d9700226480280bd15c002a0800b9385f63880080821071000098801608011f506d524803e08002f9043dc0809c03d04800100a90f80008020e2800840800329020bd08028080008308005f3044401010e3d191c00ce080a74d0014c8835a2b3b7c00340800a990060cc82c6080009d3b2ae0811214b2cc003008009c715b3ac800663eaf0001e08147830004148056080008b45ebe88046cd890c00ae0800c770150c080145910080024080741b00c950804e7240c4001c0803e1d02b23c8026080024b1db130801808001fd01e080800c0864d6300008880400971e8002401e2a000d80800c2f137a90800c0467b8011a5c0424016e08029d5020aa8813a080134f02e87c80101f02fc050008146c50010548028c1bd4400d43d8b2c0078,
  0x80035500e5448008080727100194c8024080085d0621dc80103054540074080183709b29480969ca748004027bc2800140800119028120800a0839040078080184d065724809e0803d75000b20816e080091d001ed4818002fa8c05706e2414001008009a94a829c800c08007e10116dc802401f86c00420800a9f32e3e08012106aac001e08010a3002700801a42f24400220803b450017b8801e08004ff01c56c806008029d7002f34804a6ffbd800100d003800201f09780016080152910221c802608014990618a0803c080002f08001eb6970a9003a08006d900633c80de080110b04b438813acc1754009a080269f001e90800e41f78c01020f5a5000280803c65001c20805408017410078d880f87d09a801026cba7400529763e0034e08002ef013c7480c008002e709888c803208016db001d60804e01a41c00060802e7f0028588018724348004803a318001c,
  0x801fb514f0288054081b40004e0556ec00060800c25996d688014080c0d3000350801008527ff0000908030085152f000030802a0800985806bbc80780823d91000354803811fd64002801ad9c000c08000bf07a34c82180df2ec0046080006d0408188036080b5ff000204802008030290034dc8004218fdc002c080081500ea44801608007510dae208068080071f004f70808e080629f00920483b40805d670002dc83681f48fc0012080566b002618805a08008210021bc80060806571007868801c0a6f20008a0806539001554803e30049000a60d8774000603efe8003c08012732b89c08092019fb400040806cfd00528c808c0821c2b000224806404a3f40032a84090000a080038b1553dc801a080135739668880ee629afc04aa083c3fd000588800618f6240006080468d0015c0803c08004d50206b8800e08bb4b900003480229d62480012080486b0170ac80021ddc400016,
  0x721718013208007ed187a8c801008008e903806480145a441400100521ac00660800527042750801e086406f00006c830008018d9017cdc802c0af544003a078e58000c0803cc7009e10808c127d68000a08efc2f00005480921505e0000a0805341000654808608171b9000440810c04a2f801e00801b7302d1f880a20dc8b4002c0809395003f94802a08025cf006338803a080001346cb54800e0898d8002e080228500698480140801e25000e0c80480815d2b00017c8070165aa4007402d83c000ac810d8003e08002332fe5f48096080009d080021d0338b1000408048e5002bc88014a442e00012184fc400ac080085d5bd634805406492c01be020900020408002a50faac8800a049584002a09430e10000308056976264016e4eadd802e20800a930027bc804804af0c001e0806221001e6880040800ed1005e50805c08017bf003728801ec6c1cc000a,
  0x801549000e4c806e08010790183f8800c08007e171014080101774e0002a08003df01b51c806608003f1080044500c48100120801d8918351c802c102974001c1c8aec001408596cf0002b4807601afb800c856a658003c0800ceb02b61086483f42e0005e0c84fc000804e3f400b20396f000540800fbb02aa988038da4188001808009c70ad67880ee0644c4005a0857a69000078801e59df6c0018080bf8d004d6480720800581d793b8808c3b20d000b80800371052d408038080110b0b31b08004080006106ae1880207e92c8002e85b2f400181089cc000e0800c2f0019608060081c1750001608010080000708000bf49d4010048080275f00063080121a08ec0050095c5ef00001480280894cc000cd8b0f40014082dd1500005c809403611400f008000b5080045d0149c5001e19ad48002a0800a3d005754804e3e1228006608003a100fef4810a080229d000a488090,
  0x4ef6c00d2080d70b00139880c81203980234080a7ab002360801641ad4400089dfbf4001610af2800065a8ebc02a608001eb25ad6083240802f81037968801408001c90257f08012098e7c000a0800a817aaaf880440803e23011bf0802a0801a51009ac4802265ec6800c201f2940024080156717c3bc80047c9f2c0018c70554001408018b900118480062ecb20001880c810000c0d67a8005408019fd00089080c4080b92f0006a88032080c2e3000c8c801e0800dcd00d38880640e91c0000808005030532d0803c0864c8001c08004e134b480806e08002b3859e2c8052080020b080025f054901007810e3f002c408011e743e2e882000a4252100000881ae080253d002754806e0800133013fd0804208091f3001514802a619568012606f0dc00465ba8200014080c365000238802856de58004208016bd00c86480120800409135180804a08068d1004324801c,
  0x80024b00b364801a2151800028085518f00003080fe05f29c02820800ae7258cd08076d122b4004808007451d22fc8102081d02300105080060800dff1831bc800602a91800200804aef00a918801c080340f07d82080802098a0000a083dbd100017480061c3b0000b00316a0002a5a6fc402149a470c0212080074f035300800608023dd01192c800c64d774001c08003e53d2bc4806808008dd00296c80041f032c004202fec8004208018f502aabc8050080a2d70015a480580431c4006037e48c009e0800281080071f00ad190186080bb9700097c82080800aab00da64802608016e52392908058083da75000120800e0839a2d00043c801608070bb000558801e0803fbf000984806c08062530033b48276088cbaf00010881700800647263108803c08787390001408036086794500004480100804627003e1c80500802b27013b8c8082080047f08004a3006811002c966488003c8344400010080002f3476a08012,
  0x80147501b3d8807a336e5400f07c8ea4044e08014bd00fa688012081f9790001a4800208030bf0021d0811408001df00b13880280800577315168801408052e501ea30806a0801421310b848054080521903657c801e08008f960bb6880840800469011670803201be540016081744f000240803e0800c77001b8c804e52a22800060ac32400460800607002910802a080003508002f50eac55003e080035fd42fc082a0030400028e08087cb005d14805408000bf052bc4829403d474001c08f256f00003c803c187464001208005ab00954080480c8730002a081f46300089480060805ae50021f080064a7804001208124690022208002080015b080044300d905005e08000c5015ba080d80e7b7000c21abe340024073a2c002e080009d0a02a880300844dc50000d88042080004f0800061aca55d00320800293273340802208046250005ac801e082975f000240800c2a7f38005c0803ba7006d7080e408006d316d1b880047092600036,
  0x89f22d00006c808c080cb0500023c8316a2b0880044187040007c032e08003013501800083a473800ee1eac74002c60afe400460800827010db88014080078dcd7230805273f7dc004208003350a72388050c94ac800dc8fddb00158b92340005a080977f001bec81aea14150006e05f06c00720800e5d402df0801002d21000180803085091da080500801835011980805a0803b9f00130c80400847dad0003b4802a08000f108003ad0351a9004a7cfd5400b4080139d1d54bc80c4081dda7000c848006080009704f998809607c2cc00b4c87abc01b07869cc008c0a376c005a0813b8f00143880349bf040001a0801d950018c48126080076119db40811208001cf1c986c800c080006508000fb06129d404a0801ec100781081200816e7100031080280803c5b01dd6080ba0e6acc002a0800139079e78805478ddd000380802ce9001b8080163a605c0006,
  0x80c7e10078f0803c0801fa500796880440800d2108d170801e0a5d1c009c2427f40120080008903b80c80306f8f9c00660d3fd0002418b678003687a934001608a94090000908038c4e32000ea08004fd01058c804048654c000608011d70215408024080148d00205880780800959001f68804820860800ec0b9de0028c6b140801a45d804001d008180a90009a0807c3ffcd8012613e0b40014080033d020d2c800a1951200006488a0c000c08008e101d0c4802a081e0b3000468800808014e300179880a2166724002403397400721248380010b2b468000208e2a510000648016b71368002a4d406c005608010e702bb388090081609700090880600800d8705e718800c7af96000e80afe9001d0020bf0006a0807ebb00d28480620a2f28000a242934018208001070386c0805a08003052b687c8040,
  0x8001df1755d480166b22d800069faddc000217aea800540b995000f0080653900623084b6108e5c012c081192f000e24803a081727f00031880d8ab24480006080b131001284809e080160f008a40804c095cd7f000018803c9b05b0003815dc40001e26d3ec00580800eb100360c80c827f6ac000a08007091ac4f080322fee5c0010bb629c0006ab68a0005c0805e27006788800650d89c001e03dca0000605b4fc002e41d8b8005008008bf3ac7a8802808003c70a2918802a8a638400a2654630001a08001f304d6d48034080d4c5002ebc801a080228700caa0806a080161304265480380800b1b0573dc800a0800f530251e8800c0803c11000510805a9e9f4c00b00819b0b001924806a0800db720a768806c0794d0001e08003f502f96480d80efe8c00aa0c8bf00082086a8402760801ae3064b0082e8080090503b4308030,
  0x3c74800240800bb75debf080362c269c0006080cdfd000e4880a60801079008ebc80020198f800820875ef500017480ba0a9a7000a408005f3003bf88028097668009c08008dd151e00801408016332c2d0880060809e6f00b624802208012730013688024080323502f640801e085394700009c800603667800d40801afb0061908060460f900060084816700025080720806d2500bb6480ba3a9138023808123df000cd88012b3c52c001e0405d8000274547405be080264b0005d8800a254ebc001a9c4c6000221be484002a08082c7000978800e080d4e1000b2480400ea1bc001201fd88001e85ed8c003e72415000840a7904f0000088088084de970000788054032d3000060808bd900198c801e080055d0412f88096080022d0071ac803c068a240086040fb8004c0800925025080803e53a40c00700a175c500000c8030080127d17ba048008,
  0x80181d006e788030080072700aa98806056e3180010032f28005c080260b000620802a08001998d5594806015f9dc001c2127fc00380800e270050e48012080062f02ba80806a080022301586480ce436810005402e208004c0800bfb4549b0800622e174006e0804e170003e880d60801b910033b48678080259f06023480aab0d8f8002208000c56c590480321377d000040865ef30000d8802a64ed4400020800617019090802471fcd80024087e71f000020805e563334004208053e90077a08030080085f0423c0800611d264003808007db00d6ac801208019490023e0800a121ecc00e6083efe30004c080246aed580042080a349000c6480220800a9f13a610808608128890004fc80280801ac9006bdc8050049e04007e0a26880048248768003aca95fc00500470140156673a68052c6f4d1000d804b1e000180841ecd000090802c,
  0x804e4f0068b4800623d61000784886e0006c08031d5088d788046080ba2500039c8074835544007c383d54003608000530346b0805a0802e3f04ebdc807416210c001e08006fb1a43088132080a715004c24804202071000280804e8b020b20803e0802b31002264852e09d029900000880160bf70c00140800481056cfc800408001a30af89c80120819b970000a8808a06de0c00c26aa5100022080cf3b003b34802a4203d800267765ac002acae65801f215157c0022047fd000325a92fc000a097149f00001880a208e35c000e2ec568004c119a60009601b45c003208006f1050dd0801c0e9c88003c0800d010146a0844008001391513a0800a3c51cc00860802b4f002200827a4b597c011415e484004a0800463037970801013e4b000360800cb903075c800c5aef4c0020087675700004c804e0800f4300e6f0803c,
  0x8004c7008ab48066416430000808017bf1367e0803a85fb2400120801b47001b48802a94fb2400aa08001b1a4db20802808002dd051090802a0800617002c1c80a208018670164288006080036d02dc6c80c00367140020080782b003de480060204e0011812c69000328e10fc017a080915100a868827c28e3e000880a7670002009d5531000010838a0800199008dbc800401e42c001a0800d4f10aa80802808011ef021210802a080215900adac800c34bce4002a1820d00032167234005e080008908000a724f5d100203098f000640805597025698800c0803ea10236708006080716900036c80f008121b1001a1c8020080b1f10042a4803cc94f64007c3524f40008778f040028917b740006080294704fe78800c0802b4b046f5080aa08086ef00da5c81cc01a5a400e401f5e4031819f26c00369eb4400012081b4150000fc8006080006108000bf0814b1001a,
  0x800527006560801003ec40006e0802d1d04da4c817a081456f0002f08192cccfc40006030d400048080d7a1001e7080526aaf34014405bf5c002a0801df9000a5080cc08038ff005b38804a081a8cf001664809c199edc001c0800bfb089934802a08000fb052ec082060834e49000274803003203c003c086214f0000648106080020b080049d00b1f1002008045bb0028d0801c27a068001e0800dc0078080128f00309c8008190ec4005aa0665800705f5608007e080509f00057c80740801c2b00203c8064080003504a10c80140fd504045406d5b400202996b40088080cf1900021c800203a178001235cbcc006c0801ebb17a71c803408010870596dc8066679ba8000c36c5d0000e084c421000034807c0800e2706036c800608002cf03d1708050083f5bd000130813603f2f400c240f6c0010208007c3016d3c804608006fb0cc150811608002f909b9148004,
  0x4476800760800e4b483dec8008d30694002261bf18004a0804f2d002e24804602026800740600b00078033a00002e0801ae30039e4802c49facc000a0fc6d8006002bae8006c08007730576608054080178d0d24c8807408025f700da5081180808e750002a0809008287c50000c080069934bc00480806661000384802c871ae4001e09adb000188d89e0013201e4e4009c685d44001e77a8a8000408031910004808042080019908001c10128f5007a01f418008270a7e4006c086389300003c828e08000b309d65081f80802149003960805cc2be3800a00803be1003c7882640801dc5000a20807e0914c17000024801a08001b72eb5508006080015101c3f4802a08023b10609108058080011b1e906080a4054c38001804f43800540800853006a0080427f8efc00220803aa501c7b8802a08023ef0be584806ebe6948001e0805c1d00c6c48036,
  0x800049057178804007fc98001a2195b4005a07633000100809c350087f08032085d6b9000064805408018b909ebfc802e0213180066080ac090038c4803c18d2840080080443b00baa480c0082ea9300009480822be2a00050033ac0028c0800259014e98804a080047f0031fc802208020ff001ad08008080002fd1c2c080fc0800f0d52fda880580800a9f00877881d60df44401fc08005176d8d4480860c6ab8002a080477d00056c80b8021834001e0803263005dd8803e4065140028080048120286c808008002bd0479a48066080048b02a2b08016080cad9004bfc8050080955d0001dc803a080c6eb0002d080201581b0001c080047f0161e88014080019903511080160800a7f06e3f48042080009d080017f04cd41007e53aedc0032045020018c307438032270f59c003001f2fc001808010390128c48008099a98f00001c8012080560f02bac080300802f2700f860810664b7d4000e,
  0x8051a101b898805802a648002a0599f4001a08242b900007081b432f23800f6056c3401b60a743001080855c450000c080240cd8d800500b1ef800242cd890005a0801e25001ab4800408002cf35649c80e00e09e403280abaa40002323e4000a20800e1d01805c801008002dd0ce9dc801808021af00e85c800e0803a030029b0803c08006a30d6b0880700805723005898803008098a70014e8800eb5b764003c487dd40010065bec0014080074b4aa8ec8028067af400ba0c2838000e58cbac00400801981000d748020020e2400240801afb01fd9c801eaaf438001e082eafb0006a480b8080b9d1003f24810a08134270000c8809a0800935adb2b4835614bf4803c408021410422d0805cbb96e8001e083c4310000748010080004308001e707220500180865fed0000cc800608337df0001e08020080690d0012e0801208cc9fb00001480660819fd30011f0800c,
  0x80bb4f0016448020080e18900022c822608073f30004988048064a8800080805035000698803c080020958948080660837f0700005c804207da50001e9602e400540837bd7000074800a057ca800082dd7a80076080062308006850030fd0002042de8002a0aefac008a0c1c7000580e3b200012081c9c9000dbc80d21bf13801086447a8000602adec0740058f5400ae08066730012a0801607fe54000201a650002e08039bb00045c802c08009710017cc8012080014b08001b103329900161a60dc003e080157d0a19b08012085b52f0000ac80120801c3d0313a880120800dfd03b6248052067f2000440800125223e88801604a04c0116080518f000740801008003010698a08018081ac150009308002c09464000a084d51f0001688020161e28001638252400bc080a561000394804208093dd000b50802808005090052e0801807e5d000120800065080037102ab350002,
  0x8001cf0109ec8030080179b219c3c8006081d857000120801a7975e400960800745227a8080420cff4400401e5f9400f0059d3c03b6038cb0001803eb00000a529254005a080ddab0008b8801a7d2174003a890310003c08030fd043218806e08000c108004eb03c1850042962a38007e0800a81048284805808062d5019b248074447bbc009a0cd3b000d206906c002a080042d1697b880b01970a800cc080112d00130080c408055c90092b880c095b338001a5b135c00962d2ba80048cdb51800460801c2b0d203c80982048e4002e024ab00050080cb630018d080066a3afc000a154ef0001a067714004e0973ee50000208024080078d0df49880720800043080015b078ebd00420807e43001ed0805401e248007008034f1000ca880122c6a8400fe08041ef0539d8802442ed40009a0800397b62adc8350171d940064,
  0x22941c00a2d60758007808025e104d1d8830e0a2dcc0112bc938800602851080012080017b189b04800c0803dcf01194c80320800a3924c128805462227000245c3a580004550f2000060883a0500009c80380805deb00058c80e445ae4c00c0103b14003007d5cc003608001d32eaad0807ed58b7c001e449f680024084696900029080f408005ab008748805408004497278c0806c0612d8002c662870000a083332500036c804e2915a0000c17a378006e080079d17ef4c840c0c69e4000c0800c836cc354803842c3d400f60802a130938208108b7e81001600800827002a30800c08195d10002e8800c0984600024099c780048083d2410003d8800808016a9000cf880160800f4d40ef24801e080038b0072f0807801caa0000803c7d000541b3f980072081aaf7000d1c819e098cf801480800b470128b88036,
  0x8002515f4690801a2234140042080712100081880b808021590022f8803c0fd77000ae0800be10a014c801a3d4800049c0808e25003fa881381ca688000c080a83b004d40800c080092b099af8800e080363500086c803650d82000308c1f40010c08109990001388014080084101a50080a648b33400300cf39c000c0804db10190a4801e029d00004a167e1c01ba0800e2f00ef88806ed39924001240cfe8003408001150b289080140803680048081131d000218802808004a3131f58802408013bb001140805c080509f01d6c8815c08033eb01499080f608144e90011fc80720800b93009a00807e0808e6300cc3480a005bf14000e084ad8005408001bb019900808a2dd0ac01d8123f8400300800d3d31ecb480a8357f84000615e880001a0809c5f00184c8046100009501fa40800e42071c0004b17dc40036080089f0198f0801e080006108001511e359500e4,
  0xbb1a4005208000e90e09e8801e0800dc720817c8002080f319005128808a57f904003a0d22a00018093adf10000308038080044f0800469003c81045a0a010c700000c81fe0fe310018c19f1e80084040dd0003e0801fe101a9848006876b68002a05c33c0022044970009c0802e9d002f58803c0837f930005a08044081c987000a4880340fd890003c080008b4f7b08802608064f10005d4801608002654eb10080328c7bd40036080031302645080d808057a1000c80807008c2e7b000060801e08001850610a4800208003f12d60a0804c019cf8000204ffcc012a081c9750002d0822a02294c0040080f63700233480321e09b8037203ff3400b808335b900015c802c0f9b44007c56a7440078080083f04b84c80320802bf90010c080300800e5d2a2ba080ee2a650400427f66800036037c74001402c0cc00240800f5b00694c80060463e80034,
  0x33764001e0a4fa8001c0800515098fd083ba0802d4900ff24804e08013490016e08582228dbc001a0806ef3003ba880a60800cf1032d24800e08008f5004840800c082a997000118800408004c1466aa08038b6d370002808002b3080055d00c8a1003c08056390052f8800e03ae04001208003b9080059f00b859003c0aeeb0003a080335b00099c800e0800161080017501fee100282e32f0000e080bbdb000b4480640805441000c9c800c080da590001a480680811e4b0018dc8036186b08004242d99400040453fc0014036d64005a08168ef0009d0802a08024bb0209cc804808011fb0a0bc4802a23d988005e08364ab0000fc8074019d2c02580613e4052e080b1e50027888036058244003a080bd170063a88012080445100d58480020b23c000420e8e140162912818001c08001cd08002bd00dd410018080a12f0033308030d860f00038663c40001608000bf08000d30d8415003002bfa40014,
  0x6f0bc001003ee2c0002080015100d3c08084080095fa4cc1880cc08286510000e0800a08004552675acc014050f44001e1947c800180802803000968806c08000350a1fe0802a08022210717d4804834f43c007e01e8c0000c09d3a80034040140002408485b100034880120800b2d19f494800c0822003000d5c800e08087f700b4e08004081141f0000d880380800b890447f8804e01a5dc007608006df00d020800c158238007e08316990003e48360080517900338482960802d4d000c2080d008c580002a0806929000354801e080048100585080f802d100001e08000ad09bf24801e058af8002a08002a5ca07a48022080159128197080180ba240002a080010f010b0c806208006a30066688052080451100d9d48026080e2870023a8809633f394004807e91c003c080186700538c8024080819b00062c8004041274001208017cb023e508008080005308000b30dbb0100f408000ef32ee7880da,
  0x8009eb0d048880624ef5fc003c0800277023924802a086632b000098804208001c9007d5c8004439104000c3f747c00e6080610f00dbb88040080085d5a0828811079ac98000c70c120001e080161b050d44806021869c002a0898f000220cc5ac003c078f9c0054020ab4002008016f700c7c4801e08000e5018a1080120800d21002284804208063c5000e088028099a12b00001880420800f0d007b0c80440800d3d00d33c80365dc7c0006c08053e9002828803c0605900118026340002a080476f003594812e08fd50006c080376100042880b2081136b00326480da104ba000060815eef00013c8042206e3000040801843000b8880ae08024d70059f4801a08076f10005088004080c911003b70801a0801525009794800a642bb8004e0801ec10028d4804e080675100fff0810e08003e508007cf004ca505a803b4040018123724008808030d1001494802a6702f00086,
  0x8490fd00008c800c080109d00c2b480240acb8c0040397194000208004cd0049d8801e080015b056e6c80300803cbf0018dc80120800fa7000e38802a0805d6d01def4801208096fb000190804e52453400280807f6300032480d808002932af5f4804a3acc6001aa080279500729480400801931025e6c81140658a400900800dab0455ac800c1282d400140801607003d54807208000e508002ab020b61013c0802c390431e8812291ede400726005000178080002f1844d081160801b0500190c802e0802a6d081be8815c08000490d1f70808a0db54c00842894040014117bcc0076062ca000320806ac1000424801e080148d199100801c078f480054080080f0080a080140804e8b0003c8803c08034a501c5808006080094f71ff2c801608374030005288032816dac000a08013ff006270804408005110034d8806608f68c3000014803a08150910021a880420848cd9000054800e080020925bc38809a188a9c04ce,
  0x80008308005fb039475005001edcc00061b3c88004008005110038288012019f14005a0800a2108a480800e186d04001c08025810172bc80260801a3500316080400f0720009c300000308000594ebe99001408082250014008018072df0004c080147504981880ae0a46a5100000c833008001a30da28c804e03cf6000060800c7300228c800e9432680078203fa802142a6a2000864c5ca400ea0803eff022e4080600801b31178a00804e03c4b4000c22492c00a60803d1b052800801e057954004e080343700196880020579a4001808080e1002ffc806c040454000a080197901fbd8804839142800080800241007598810c310a10004410433800400802a7300c768800c0803139026e5080380599c00220424080009c08027ef020238833c2b89300230b363b0000a1ceb64001801c25400060809da5000a2080240bb3080056,
  0x80f3770021d480cc4b208c004e0882879000070804608000d3080034703c505002a08006b90b1ed080420801693013c2c802c0800e35026f448064080006d36861c80c60800d2b157c80808c0813d57000ba8803a2f91e4002c08036b900f09485ec22662c021c080035f0bdaec800e08048590440b080600859d0000c515fc8001c08004a3bafae0801e080155f000ce480120804bdf000600801a089e6a700002c80240802ea301e154801e02055800520835ebb00006c800816bfd400a22ca230000a080003506f6248002080813b004468803a66938400440883771000064806408012d112dfa480022a0d700028080025f48b0a080020dbf2c0036083abdf000070803c08064430019a8809a021564001a08058df00c9d08048080276d002440801608100330004d4804e08069d3000ca881ac080187f0144a0830c01ecb80144597980030008008bd050c80802a08001915f21e4804c13acac003c0800dbd09a64480cc,
  0x334e0000e8b33fc007608003ad004d5880546e7a50004e08713650001d4807480b67c004c0800af1b7a3d4801a275ba0002a63bc9c006608009ef00778080300800397015be0801623f88c000808746400066dbec80048027268009077772800223b9094007407666c00a608000c108001a301ce31004408001010ae59880a60801505004a7c80620d52f80198208b68008a03a3fc003608023510097488028072ca8001e0307440006042990001a071fcc0058510114002001c6cc003a2d6a38007e080051731d3c4803e083c82d000140823a5d2e240474088a10f0000648004a1abdc00780c3444000615b3a000180a2c3000a408182a50016288072267e3c001602ce3800060ed51c00180306b400540f126c007e0276a80018042c780002,
  0x51a534006a087316f000030801e456b64005a097f80005a0d5f9c000c080363500c42c807208003a90aedb080180801241001260801a0bd2a4b000004802e080045d045ab0800c057138002a39cd74017c01bc14000a080134300b808804e08013f90011ac8014080068301a974801e0800af11824588042871c64000a080db11003900802001f540003a08004430167648048080011b06af2c813e0802291002c40804201a13c011c0800a7f00252483ca06a65001c408004fd0d66288018085333300003880423ebc64005408008210e86cc801001e99c0002588d48003008040a3010d38800cb55c10000c45183800360800a810999c4800c080553d0039bc80467956a8001e748e0c000c080474d000abc8006080a9370007688036afa55c0012056dd8006c0800db7021180809608000a30c2ab4817c08008bd04456c82aa2996b8010ec8823c02a6,
  0x8002a1080087100724d00665e7368000a082feb700044480140d67d400340815295000aa4801e103b1800d2833f1c00600801f1b023424803c0ccb64002a08348dd0000d8806c2f7600002c091b8800180800199355d9880dc26a9c0056a3d3c740008080076124c704801608aff0005a01f68c0026c055900010080bacb0083708036086e219000054806203aca00012080a1c300728c80220800065080044905a3a900501228d8006c0a6b8000184811f000305804f0000ca25a68003603a3c40036124700003c05a3c8000c0800cbb16b0b080540710d800a6146ed4003810000e500fdac8030d53f8c019208000a71506588034081b77500012080200825c4b0000e08012080913300091c80280805c2f0003cc8020080e42b0007cc80b20b97d800d41e93e0053a045acc004602b92000080346700066,
  0x3171c004258c668002c26ca80001212044c004208e3b8004cb78340032603fdcc00a00804b8501782c80a4171cdc006408052c30176ac809008014b102ace480cc0adae4002608006650161208012097829100001c800a080305b003df8801411d7c000243508780072185cfc014201f770013a73b344008868121c006291ad28001009343ad00001880960802209003f9c80541cce54006ec4d16801c2132e2401440800065080018d02324d01d4034d1400cab7351000441a06f8003008004a9003f888046080785900a14c80240745bc00240801a0305e1648014211dbc003a08027550007b0801e08005cb16097480c0067fd400320801835089b70803a0405e4003c080e00500041480d82e02e400320804c1b004f7080060444bc010c0801517001f5c80540805cc90004bc807e0805a9d000fd8807a,
  0x3fa7cc0046142020027e03182c00420800c610011e0800608259cd0005fc803a080017b0764a081020800c73003e1c80125624e8017608e99e700004c820e08000fb21d7d080f2049d2c0040080179f002694801208fd319000018801ea6b21c00304f734c0102082cad70002b880662486dc00300c1b540020080064108f26480180425bc001e0ac91000420800b89002d14803a0806737019d58800208055fd01a374811a48934003e408023830640a880221f8abc001e08220ed000a68801e0801c81000e1c802a08006a32479c88006133f44000801e31c027c08128d500020c82ec35b0bc0020080ea85000af4802ea56ea000140800869004268802208006fd07da8480060800a57001ba8801208ab1c00022f83c0004607c8e400487f589400c6085bbe3000258801280d3fc001408016b5085aa4813610000136850e0803e08031c30196048004,
  0x800971468af08024080ba65000308801858b4d8005403a690000a08005cb0b94fc83f2080ee21000268801c0801aff0c9cc0801808005db027990805442ca08002011e388008e030d14001e09052030000308008080003d0b98c0805408014bd001f2880240801ce108efd0800a0813e400080abae4009002c19400de085ffdd00011080901305500054080191b0fc38880941a022001f208225d700017482646ce7240044084ac110000a4801008007d3236b1480922b7848001801e69800244050b000660800e7114730480121a4500007808029d5005d7083400800f31005f10807a0c7624005a084894900008880220800713021b7c80380809deb00043c8006081653d000988808e99cb3400240800905379914802c132fbc000a08eae80032080637d008b0c803404c3bc00600800065080033d0435e501166930a00078079f3000280feee0001a,
  0x3530c000840803e230037e8804c042ae0011c01c5c8003a0806dcf0060fc812808062950005bc805e08006a104d0b8802405b9e000383d9b50009469c13801e606ba5400d253f8c8022834e6a8016808061cd00025880321726f4009008009f7003af4805a01e7c000126d4f9c008e08000296dc50080061508c4002c08080210090ac801208024dd0006e880a8088782d000028801208e514000c0800d8b5f7544801204bc28000c08003010266b0801e097ace9000014800408010e7002bec80082a30ac00300809f230002e480300800f6b15d15c801008b093b000054827608020c301d73082f48522580018249b5800bc08c300002a51d03c0078080045518233c80060809d3d0022108016095975100000c8056080026508007d3006b9900520800683a7b85480201dcad4002a5327e0005e080841301086c80205f3e6c00120809ef50014808078,
  0x81af8d000cbc80a03e6afc011a026ee0007806ae9000081abee0019205cf7400ee08003057baf20801208053b9003e04800c08003d729c64c800803c9f400060ea87800060365740016080763f00b4908066080031308008bf00615d001e1d848800ea9c8454012608001eb16549882b44acd40023808002954ce630802608000e9902e648004080017b0243cc804a393e98003408000610627008044061018006601c2dc0072037058006c93f3b000ca06a52400060805a7f0004b0801e8172fc001e083b8390000788008080181d04eb6880d2157c8400160800013109de8800808018fd258698801614f49c027008054c500059481520801e49000e4880640800c830017d080de080114500e4cc80361000011c567d88050082b72f0001e880e82d35e8000243759400787291040010080093501899c804a1eb6f00060080aa5d0009d08018,
  0x20ea3c004e081bc430000d0801c08015d70075a883425670e4013a0800fbb15c440801e04697c0064d3f074009016d27400080b7ee4004608001a308004270340810032a2047c005e23d4200132080151f000ec4808a0801d230015d880320cc67c005e08015250045488008080003d3568a8801c0815835002280804a5ba85400420814c6f000778819e08016070026448064080096b004ee4804408164e70006a480180800407003d2484fc080059f0057e4801808000bf02c24480b4081a4e3000714800e0800e8f00670080040804d81005358801e0803e09000804800208292f9000ae8807e0804c5700053c80c0115964001c08001cf00bcac80d208000ad01b1208084b36ad8001a12922c00702bc014001408009ef0022c48018048ed4006c5a10b400a6557028008c0800b110d35708060080a3e100059082a603937c00100800a7b006384800ea7efa800780271d80012,
  0x1444f801642a3b900034081cfb50008b8800804c1f80004080007f087450804424a77800660809f5300749c80f608d0b89000050802202997c001a0800c730f2e1880760815bdb0007d480ba4cc0f8026c08004cd0358a0806014f5a000e408012b50133188034080064d002670801206db54005c13011400221a1090001805c220002a081cd6f0000b480aa08003a901a2e8801208276f70000f4800c08000e908001250b2c65000c0807361001634806c0801fe100175c814208001a30371e880e4080006d080009d1be401017050d2600072080028300956c8262080c4d30011b8802a080175d09176480e00800fd90e00fc80fa0807bef00027081100806553001310808e2718e4000608028030ea1f8800619604400b00800347046a3c801e08008e9295b8080040800dfd00e0b8801a0809cf10015a4803a08251e7000210800e04396c006005419c005488f79c01cc08317fb0002f48042080039708003a90068710092,
  0x80018d026df0804a4e08d400940800761026fac802a01a640003809ddf61000010806a08002ef3dd6f480f0453a5c009c08032290005648050095b64002208001150d6c8080080921d57000010804e08b93d5000014800a080007112ad408090080148d075360842e080025708002a1016f0d00242ff74c0118b48ebc00180929aa500000c801a0803ae105ab688012068c5c00540805147002324800a09f198003e080efe10011b480360803023000e208040081d7cb00012080da080128f004d4480760813157001c808002120c8c00a80800607007d74810818e35c001e057fe0008844d570005a02b9a40066a5cd500018080019900d920801a08005c90533a482ac20b06c004664bb2800360800b1b0225cc801806d6d40006547320002a080139105490c80620802897000c88818a01b174000206aaf0002802cca0003c078c1800d82b4e680090,
  0x800fd1039f3c80b69ff8a8009a080177718e184809c08001bb921d8c800e080d70b0040f0807808007db00ac4080be080044901848c82c02a865c000608010913f1568801ca8b70000480818569000f30808608004e10b738c802a08032cf01789082a609ec0c01bc0801f9d00fa948030080260b02d06480540835a730002b4802e0805e45002328802a08066b9000624800696b688000208211b700044c8036080059f0045b8803a0803ee700398480241b825c00360c2cd0005a0930840042080c83f0007c88002054de402ec11ba7c008c08026c3007f6480841f598c00a0b359d4002a0825829000138800c12d050006ca26438008c0800d4f0aefe08358080af9f0001508006080132d002784801a3412f0000c076f28013e01ef14004e19c60000220814629000144800208020e700c128803a080a9d90001748012157f20006e080fcfb00139c80300801f970d5a9c800a,
  0x802141001ee480240977f2f00000c801843b024004208026270006a8805a0800b9b015f3c801a0802c0f0019f0801657ac2c008c0883e40016080033b566e80801a080485b00049c80d2080247d01b32880900815c790001d8807c0800d2b0118b080b60803c17004394804803726400be01eb8802d0080ddf500193883c6080023300dbfc805008196f70000f480a608132d9003f008060080003b080018d0666c100020800b930b6d04801e0802f6f01c600803408020110562f8802c52ed4000340803121001428803c080092f07bde0802c080157f07dab880182c5f280064080059f01ad308074080048b02ff488010c097980014080079d0416e0820808000a301905080180aae2000b008001a50088408028c0d05000980800251230fc0803008001f3053de08094cadda800740802a97008f9080c404a808023c3d11d0000c1de79800a860791800a60f5574002463bafc0006062d180012,
  0x8009d900b7348034088e6ab00002480120806c55019398808ad81a6400d20638a000fe0ae44c00340f5b140096176550001808002575eabe080420317ac0006080008b0f5910804408225bb0000f8803406fae000bc0823f0b0009f880c4ae996000e60258bc01c66652c800ec080ab4d006dd08018cb468000840800355055348804e8bf4cc0112080089f9dd8c880b61aaa4c007206c15800160800013080002b263d9d406e0226a0012c331058004608414d900012c808c38b684003a080049d0086d0800e08009593899bc802e0812599000ee8802c08065a5004ea08016093a74003805d034001601c2d80096228a8c024e02fff002f42564d8001608024f50022ec80905c9d0c005403b6c4000608696f7000108806008011c3312798802c08123bf001b50801e614abc00220800c41624b10801403ae68000a,
  0x801517026510804212ad8c00460800025080011b1fb9c1000c080fc9700070880140800043080028308c781000cbe5e980010aceaf8002408007d3004500809e080ff49003ac4800a08004c714d630800c0761e80006cfef7c00a80dea1402180b44f40436080184d0effa080c80800305022450803a080564d001824803008092d70039cc8002080098f005938801208279a10001e4802e089bde50000a8802620cd7400120825619000118801ca76130002c4c3888003401f5f0006e0c72ac003a08004e10156008048120ab0007e08015c1331f448044081317b000344808e03831000b4080387103b71881ee080254f00140c803a080102b01ad488008037c58003a080d43b0002f4807422e5e401020461c802e208078e5001c3481da0ab430003a9e955c00741a285c001e0801a17001c28807c019da000481d8b30000608cc70300003c801808059bd01731c8038,
  0x21c21800a0082fff50005b882c654b2cc011e250fb0005a0a056c006c08013ed01956c841021de7400061880c8003c080015b0363e080280801733058b90802c365bb800240832b7f0005b08004d22c580096080071301baa48026080042743eef0801605c46c001e080014b08006490123d90012080079d025b0c80145087b4008adbd7c80004280f20004e080025119bfcc802a080474b0021f0801e0ead5c00200808af1003b8c8036080a8c1000f38802a14cef402be08043af00290881200801d95003fe8802239a7dc0042081a80d00069080660800d2d07caf480261ba14800340fbdf0001208003fb021534807208012b940e978810e08005ad1731b4824802b754002e08007450035a080140a484cb0000088010080007f6159188044c25e50004008231bf000cf0807eda0fc4003c73d754000e2ae1400006714ab400460806cf50028f8802c,
  0x8006f1d610b881140805245012b7080f204efac0076bf6c4000f21ff9b4000a085f431000078800258c9640096b877f80006080201b004ae4803c89161c011401ee84004e71bc10000c1555a8004c04db2000540812e27001de880ae08004ff1211f4805c12b7a400524fc740012208016250072a4803a08000c704d508804808080c90001c880b6080a0c90002b480a60804d2900b7c0802655528c03660f512800521096a4006c90dd940060080008308001513e6065001a08349390000c880640197d00050080028d8d68f082ec67e6a80006126d2c002c0802329043edc8004080154300500480d40fb614005808075890024848032074a10004e08f071b000014802803b1b4004a6b2cf000ba08029ed00f49c80160800dfd4adc90801e0802eeb0154448042087e5f3000090805008e82530000108016081ea630001a4800c080012506f5ac801a,
  0x800b51004fc082227efadc0258080172700238482141e083400200bb4565000004801608025130026b88050073718003c0803f7d0010a0801e029eac00104fc644005a3842d0003e08145c70001948010080096b066804801e0807af9000e5880180800be92856788008755918010c08017f50016e0802a20d474004851ee14004455783c014455f0e400d0080051100597c803c080135d0425ac802a0808d0b003a80808a080017b1754dc808a08337e1000078819a0800175020c9c83540800d8d0029e4819215b3180030079618007e7063b4000a086962b0000d8801e4d166c001801d81400060800cf10063f0806601c584003e0838f83000148802e080003b08001339570e5002a18b5c8001e16254c00080800bdd1f9e34800c08f494001c0282540090080035500804c8030d97d6c00de0816d59000420802608016d300215c81ae08003fdb8d8c882a0,
  0x3d778005a089524002a080002f080008912b7e10040080258d012c60802608011ef235cc4800a5034000030080cb530001e0807a080034702260c80340800c070028ec8030077514013405e3e401c008007f71c599c81dc0801cb700433c8012080b5a300022080240802975000ab8804c465840007e0800aa900db248008038d0404440458e4001c0800301026d24804208000bf0427508018080ace10006c080064cc884000e042358000c23ca800046080136910e8ac802a08007ed0235e080a20800cfb03ff54800e08002933aa3c0801603c12c001e08002e72bd298802c080ba5300ae808004cb4e5800206dae48004e46af2400b80804a0f03704480e608000f108005a701436100be255fb4002a0c4830004a082234f00007c800a35b8d800060802c87001764804408005b3006014805a0800233060920801685a1cc001eba6ac8003808004690e10c8800413f8c00080,
  0x8722c30000d4800a0808cb1001698805402ea70002618e8cc0018561d04004c080766f00774c800c2c234400260804a45000b688030080163912258880184ea74800280865fc500019880ba0809b9f005bd48072034c20017c77fd6800b40800f5b04e680801c0800a7500d45880d46d8fa00082224f0402d208000a7080051501b659018a080015b1c6aac803208004bd031a8081240800b5d064fc880080ba0e8000c08000fb0e2db0805e0838be100005480140807bef0002ec802833885c006008008dd2eece4803c0805f2701f0a480541c91c4004a0413680054080006b025040801e0a9d8c001214596000820801b370194c4802a08012cd1c00c8808c08008ef6a8a908052082ae8f000084803208005510527c8820808001d30df93880c6022c74022e7c82100002081824d001024806610d12001e6080484701b5bc80a201bd3000580e6820004a65018c0072,
  0xba4c240046194ee0001e57b9c4005008069b500944c802a09f953b000010800a09020f500002480440984bc0066aff76800421ef9740048080aee3009d84801e506d6800ca080041b0038ac8014080135d15b4d4800608007c9699bf0801c080145908d19880540801d9f08f2b0802608003a1037334810c0876dfb000084810a0290a803a00803577003e28807a080bfa1000194800408000c501c22480503b0654001e0546400370194820003c126318008cbcaf5000280807d6300fa80800203ee5400400800a3d18075c80061f5090000c08019810041888048507f780008031658001208030a301f84c8030be0ff4001008005293b27c480568b58a80030300f68005e0a3b0e100000c802614e880000408000bf0162a880b00800089022da880dc08003fb00ae60819a0800c4103e24c81620800647004018805e08008ef00225c820a05db880026,
  0x3b934000248ef2000100e5d400006080480b006ccc80320812e6b000170807e08001bb00a94c80720806ae1009c5080040806371018e8880025ef66400300492d400520802dc500636080122f8b6c00b40800b4700243c81880801a6900786481900f16bc01b02efd0402c407704c000c080063d2586b480440800167176a4c80180803c3503a2ec801e16a59000d6437d0c00b0a1e30400180803d6f0007dc801840427c008208009eb007ec080060813e31000414803208006d3165190802e03a65c002404ae5c0026080195b01102080060805873007dbc804e01ebf8007ea77304000c0a51cc0064081f4cb000834801e08002bd00a32080260c872b500000480e20804a2301b27080d80801c7319a0a0866cd288c800380800a57003ea8801682b2f40024080008b04c4f48002088d60006c0eed480004953dc000800815c65000140802a,
  0x803c01048a94804e0801069069ec882e616220400b6080d7a7000560806c08000833d538880ea0800943005da48006680a8803ea0baf44002a080071f00304080220802965005634801a081589f001058806c16f010002808074e70013e0802a080128f04a27480500853bbb00022c800a1f8af80012080392f02028c801a01fc4000100526e000182b1670002a09423c001e3584a0006e0800959007e04805e79eb2803ce24b1c400cc0841c4700013480340800b2300d014805a4ab1880008083b23300008880c408067df01cce0807408006d9004a98803a08025730059f48042045c0000540804d6b000a3880e408007450b847081ce0800cbb007ac480960800c9d2ddd28800202ea44001e074738001243955c000c0824d75000164805e0800e3502a9308050080065b0852d080180a7cc000d80aa11002c208ed2ed000024806e08000530d11d08010080005927d8f08096,
  0x800071080013903e3a1002a5629ec00b60800e4b09e2608012020884002808700d3000114803c8b5fcc000c02316c00120800097080011902cec900300814f15000ac88012080ded100039c802014c56c0028080092f758eec805c11144c00f00cbbfc0186956740005a0802507004144800a0800b291b457880121108140012080035f01143080180800943ae0480801e080166d00192c8024084af9f00006c82cc01b13c00100825fbd0008ac80080809a1b00091c8004080028708002b3006c9d003e080009507d990806a080a603004d1c80480b408400740f0ebc037008007b503401481b0080048b3dd8448066050e68002602abfc002804185c003e1cabc0001c1978c800120bf9c400fe72c938000c0809e17000350803a08020ed00516c8008056edc0028080015d0f7a94801802ae1c0014080268107a78c803008070ff0021bc80060800c4100d7a8809608533710000c4800c,
  0x80581500491c81ce043a3802ec0357900030a1d330008ca62778001801b3f8009a4313c400480807e7d00128480b6080a06100540880ac080013d012000806808024dd0273b08048083833b00046080582471d0002408002830058f88030096fe5b0000188014084245b000160800a2efee4004e080059954501080125230ec006e08049df005ab082bc08016cf0024a88072080be6f00015c823c1a335402b80801d8900259480220804a5d003ac8801804e768007408006fd93c130800a04035c001e0802a25027a80801a439694000a08002510403f8807a0612d4001625621800d80805f99013f388018083fa730004f88018080e6b7000198802c2d9110003c080143b00b45880be0810187000774804e041fa000200562a00048080c179000bb0801e08262d30005cc808201bbd00008080e70d000100801009ea60002c0819c390000f8807008002770727388024,
  0x7744800020803a6300c86c80101dc49c00360434580060080144d002a48805408018c700402080ce03134c00641209b400360b6370003001f3b0000208644c0082080a5e9002b08802408000df7284608024080b21f000d38800608064a3002a6c8002082906500005880c4080341302820080140806241009898801e0e66b4002208004c1098118805c04eb20001252c8ec001c08009850d4db4802a0843e190001b080267568cc005809291490000248006ad812800961fa49c0008084863700016c81560811d4d002b008262080d5350008dc808a08198bf0005b88020082c35900017880cc08017b303031080183d0ca000880803161003ab080ba080bb4b00600c803002fdcc004e08006cd02e0e0805a2ea25c00120c05b8000e93a31c002e0801051187a10801a0800a49001e0480220809ac3000198807a080016704b604808aa44df000160800e9501dcf48200,
  0xe1f4800260cc8e3500000480940823eeb0005dc8098679ffc004e2b42880046436c8c0032080018d20b7c8c01606d32c002401c17c00c808007bb001cb4802a080017506c34080120800a630ab314806408001bb9a1304801a08015f7004fa0809a9d58f400aa041738000a08166bd000864806e308b28009c0801597003530808a52915c01926b0978000403c7b0003c05bc08002a6a11fc0018080041991a82c806804c19c01680800acf032134827a436c2000024965640054082a3a9000a7c80100268140006080d9b5000528801e080c70700189c80543ebcbc000608004631cdb0880083fb6a8004c019cb0006c03a6f80042082e8cd00011480921832f0000a0807bfd00c3e4805408349c9000444800c08001e768fa9c80c20800cb5048b7880ba2e8e0c00e4080546d007084853402301401800800241012e3c802e,
  0xd8c0c001e56ed70007a0af70c00160a1eb00182c3bdec00220800a8b02035881080cb448001a084f29b00036480100804b3b0289ec80500811c0f00058c80cc080599f002d4c81a86f21fc0090080018505202c801407cc3c008a06e3c0002208fc9400a8080058f09f174800208003fb005be8809c0801b9d01117080460800a9f002f9480a8600cb4008c12d984023402d14c00460808ba90010088008080375d0053488046081880b000294802a093978001a79f19c002e08049e1000b2880f8083eb3f0000b8803a03e814002a591d5000f24c4d1400f662f48002bc200000308000659a43b9005a100001fb4adac80f209715000600817d7300035080a6080092b1aa114824cd3044c00a80813379002814802c0837db900022c80405c97e4002c080309101e434800a08777170000d88074080115904de708028202e00005c01d8a80040,
  0x80016108008a500cd150020081165d00302c8366089cd9900004080be5d07a40062080510b00e38080360800be900f2748054080027704a2ac80100bdd74009c0800851079f2c801208008cb0025b0805c647e18001c080036dba6000800e08002d708372c80640f9f3c00d20813a570019f8800c08016071657e080a41b930800a008006cd07bb5880a4080224f0ac6d081c008022251419f080f20800b2900199c80106f747c008408015650100a480200a705c02640485ec00a80c3454001c0804903007b848054080091dda5b8480060814aa9002940802c058aa8000a0a1d3c005439686400420cda58004e08e50c000808002f90d3b44802808002d7016b8480140938ff100001480b4080071f8c31c48076080492b00081080c2080458f008fbc804e0800a99012d9080d003b8b000680803925033a60807e02bc34013608001850367f88212cfd004000409010dd000024802468d30c000c,
  0x1244640026437228006c1f847000168a47dc0044baaacc0028d48e9c002c1075b4002808028d50119dc802c0c3d6c00480e2f7c000a0ce838001204fb2400a208132a1000960800808023950523d0814a0804f19034ffc82ca082f89d000508800a29f6dc00320839d5b000130800614d2e40016038478000c17a4e0002a08141f5000fcc8060080001d083f7c81884c92f4003499635403060227e8003c082202100099080aa136004000618b93000061a0eb40070080181d000bc4802a080300d031ef080360a4c44500000c80980cdba4001e01cfe8002a0babb40058190bcc00140803fcd00ad848016084441f0000c0800c5cdb880108041a4801140374d00240080004f20d690800208000c730a6f4801205b0b8008a8df7b400060800fa7045db880060823da10009ec8028,
  0x801d4111ff348186125ad8009036f348017a0800883565dc48032c82ee0000408013ed0338e88054080285b00a6b0801a1cc8dc00064aa650000c0800c77005108800c526a00000a08009430022d48026080021d01486080a8080045d01135080220aecfc027e24c010001c87b4780050080b82b0006688018080158306ce68800632887c00300802359000d6480900805e49012574802e34c3e002b848393000bc08117ef0016288042998bb400be1c49280092427b34001e637828004608001c910b2948006080008306f54080260800e75030dac80780830d5100016c803c0ce79400220840d59000198803c080223903afb0803892dfa0007e0817299000e8c809a1fadf000de080022d02cfc4800e0800b2d003c58809021341800820805cbd02c094819a066700006a05109c0024088a7c01400800bc32927148304080021d3559a48084,
  0x80229d002c588036105e040014080159700140c8028083a4f50000fc802008003d716f784801809bef400a6c84f4800120809e2d00149480326687700094080038b006798805a08049b500300c800e08023e3000bc8806a092e8c0030041f04007408011a70443748072045118006a851064009e0800dff00df58802808bbbd3000018819a10e5a4061002765400261952c8001602b79400063a6740001e08cbfcb00003c80480800209029fac803c082ebf100006c806208008e9008b8880720808f5300205c80040803be1017a6c8024126fcc0014080010719c93480303bad3c009c0804771000bfc805477a734002415da0c001e08009d900b398802204a82c007a1344e0000409ef0c1000018803c08036f70071a0807202883c00562f42300070080249b0020d0809608017e9004c2c820c0ab37c00d00581f402780800751009a34807c,
  0x80376100acf881380811705000738809203d00c00a00801ee301350c81aa07c350008c08002390177e8826aaa0eb40006081fc630003c88016080067934e1bc800e0803775000650807808034e100070080220808c4700690c803608169990001b08048160d400014c02dc8009403cf9000264069c40046080004f1c0bd8800c0cac800048277dd001280c4360004608023f900191480fc01b90c03f00800419350f3480480802b330761348032c1e308002e120aa40014081b27b0011a480ae4a723800ac0800049080069d05445100d20d2f54002408589310001a4803e2818a8004e033eb40012a5b9a800648386200078028ef0003e501d9c003408c5b1f000024801a162b08003c1e2f60008e12762c003208000ef080017b011c6100481af2d000d0080a649003b1083b002f77004242e7178000881cf980010,
  0x50fb3800b008030370109b8804c080085d002490809e02792c00fc080618b0002bc80821dca1800f00801d87031e48802008323590000888114b10fb0047803cae00096080290500b5ec802408004c16984fc805a4e9d98000e1f8c74000c080dd690032748058080c93d0017f4803008010fd002364803e59dfb800100801867044358803c021d200050080351d000700801e08da30500007480400806ee9004cd480240811a730010d48036a778700038284de000ba047e9c003004ff8400acb9016c006060057c001408002770800335007b3502700803d1902c74482560fc180007a08006d3002f8c8022080044f0288a8803c085650002a0800ad901728c800c0800af10097ec811a08000d30189f080da08001a300db2c8016276570000803ac4000100800049736320800e0801da5003c44802e8ec608009c0af89000621ab93400240887f130000c48106,
  0x801db3001fe080080824ac300017080823f3984007408007570056748028080193115546c803008002230a21148050085ec8700005c803402139c0266100000db16560820408026dd03d0e882b2ccfa340018080085d05027c804808b73b900008c802808001c1043a9480120800059422400800c08002091243c88020080184d0121a8806c97711000040804e17002dd8801808717830000a8804a080a52b000acc806a3b7e10006001c1d000420829ec00124bf5b80066080004905bfa48054080ea89000a2c801a0bf860010e080698900033480f00807e6100484481424502a004d01eee0000b860e49000a204e71400260801ce1006d0080426e3e340024019dfc005e08fb2c9000048800608005b30c2664801e080043f24f2708008080009d0189a0801606c78c000e0292880004065bb0002008004810036b0803c08d5bef00002880520284f400b6558cb80040,
  0x8007bb3f3448805a080037702ab3c81fe08370f90004588402080aba7001844804608002a500fd3880600803aa90316c8801e269f94007208040b70359e8803252ecf4001e17f588006c08048cd016070801611060400060800ed5001428804e080297500f8c4801a080391d0133e8814405f540000a08000a707f2b48006065820000e08000b30a0594800a11fa90002aa28064004e07a70000060b1bf400264a7058002a3f14bc004e0801d7510325880161e5e4400ec07c18c00840800bfb452d44803a08010e7008958808a0fd65c011a264b7000fc7fad4800500801b9104d398833a04fa3401e0431334000c080067f292d7c805ca202a400161703880044283f600024130568002e24771c00327197c80040596ec8000e080011b1bef6c802408009070122ec800c0800dbd001bbc80b22086c8000c,
  0x8e8ec00300815e5100017c801c08025d903b55c800e1d66f00006035e4c0066088ec8001c0800593094ce080d25bac7c002a0d5e58001e2207040098b1802c001c08000fb935454801408004d5034184800c31e83c00480800af100259c801c080078b03b25c808a08003fd0074b8803e0800a63012cf48088249414030e022880019208014a12ed05482820809d31001eb881320804e9b02df6480221b4830003819ec40004e0839653000314803415c08400300803ec900081c802c0802e3300b29c803a067890003608143470006e48096476808007202058c000cb97594002608027c101e3b080220800b11b739fc803e798770005e080002567590c80720807f8d0046b0803808000650b0c60800402ad380026080011b00eb64805e080033d03d8f0805a3a27d4006e02cd400010080037119dca081920804be5028224809e0530c0006c,
  0x80433300aae880780fdba8002413f6200014080d280010051f180026573364001608001f308002c502ce2100960215ac00f208ae7150000b082260800151023de4843a04d9f0003a0800de70027e4809608a5949000030801a05ed5c003623d79000160801369008cf4801408279e500034c80220804255018eb8801a08283d50003c4806c080134f00173c808208b848002a0ccb340032192430006a0800139235f8c8032080038b05a208802a0801fff00e83c807808000c1112e2c80420800a39001c10803611304400460801d2300328880ba0816235000234800c08004c7004fec80f0080008b0dcb54806ebb85f0000c0d655800340849a8f000030857226a10c017808449a50001bc804e080018d0165c080d80800de5005610802c08042190054f8801e9bed740024083eb79000284801e080045d34263880180a46c0d000008803c01e7f000121d5a74004e0801e0b01db908036,
  0x8002dd00f2a081400800347011a20828013f02001700800049402e00807802e27001ba080064902eaac81a60c4930001e8c49bc002e08051110018d880260645c40028023a9c001a8484c80028144eb80054039b1000140801b31001358803c080a4d50007f081060daa0c004a0825361000610805e0800b6f0058a4816ab4ffa0005e0807ea7005c7c8114078a14000e080003509a12080541f57280034080023b4b20d0804808006cd5dc480809808313b5000890811402bfe800703dc488024e080fe1d004504828808015252ec37c8016622ef0007408075bb00cf68800c080f017000af0800c080be15004978801604a49c001246d298004e88dfc4000c081732100066c80240803bf50006b48126080006d08002a10356410024065c58003e1caa5c005408020a101013c80e408461750001348066080022304bc40806a23de1c004e080aa95000210803c,
  0x802a4f00152c80460801da7198de08054080c12b000a0882d80375880088a399080086019c040058080010752d154824801c0c40046056760002c045a58006408000bf0c228080680809a750001f0806684121c001813b25c00101f934400380800eef0d1704808e0801d710087d8808a0ca7c4003e02601800100813b290000d880180800ce500be98803208050fb00338c802a08001c9009c10801202626c010c0801b7f0be4c480440800a9f68eed480600803ab70004ac810c0800a7f00a31482ba080138b0704e08120090f91f000020827c035668004c080015b5c319080440800f950072c8801008027af0013c880300c58680084345780000843c2b00024057578001608019811442f480080c71ded000004805a080e537003da8806a0801a6905e6d4801a08feb5b0000508028521160001e440304000e023df8006408008e1274bc0800608038210706d4802a,
  0x800a9949ad7c800aa0e5880048081830b00010880022fc10400100800ac1389f64802008135af001a9c80d808022f702341c821408130ff001e3c8050080147504586c811808003b30057e4800808bf47100002c8036080013308003b901eac10030d661e0001619c3d4004808038dd02304c804ec74ad80092c0043c019e4231e800120802ce30016e4800a080016108002a1039031000e08001cd5c433480224c7af000ea07df9400083e0a94006608144130009a0806611adac034608c5743000018812eb2b4dc0042026728000a1341240018080082300879c801e0800a7532041880060db63c004e10db80001808007e19a6e908020021d30009a026694005a177b5800540e0580012cb8384802b40806e15001fc0800a08011830016a480260801efd000e20801237a6a4000c35882c006008db84008e080a6df00acf88014080001f563ba0805a,
  0x800581003ec880880803d73003b8880080808e7300312880161f548c004808011630d5abc804208190a30004f8803c08022730207c08066563e5c005a164f4000e60a1075b0000148046866e38001802b2180032080092b0086e4804c0c033c00120800b5d02a16880180801fbb002c28805a07a3ac004808295030001d4803208018c7004b408022085301700035486fe080e95100010080520800829a3f5848048080095f001a34807e0805b4b00ef708038080033d016a608018165a100052080065b00300c80080beb34002a1d3d280070210af8007aa1a334001e080006b0599c8804206ca84000a10000e9053e80803008001bb08001df025321004a1adb84003c03c01c003a03372000360c0da400560810c79005168801c89caf0012e1637e40070323f640060080262700321c804809260f700003c84e608281d50001f880aa03a5ec0012038080008a,
  0xbd5e20001208000ad7a250c800e049360005808021b3003ed0805a0800b9300263480362195700026019e0400280818e59000684802a01e4e000b4084c6070000d8812841c378043609e9ac001e0800065080024b24120100360804483012ccc806001da6c00660800335043698806808009eb535cb8801c083e0ff000300802a0800959088ddc805608001c191be00802208168df000b34804a01d1e800ac080025906d83080027f1c24000a04c03800140802e85000dd0805a0658b4003a08038ff0025f8805c2651f000940801ca5090fd8803009f7c800b408282e500024080321f218400600865e8b0001c4848619b7d0030004fd30000a080024b00819c801808001eb01995c80420800a7f25c218804a0801afb03e5cc80062bdf18000a0802fdb0530ac8002153950006c08fc64f000028800408035510471f080181a340000180801b73002af0803c1b1b480020,
  0x82cf7d000160801608001b12e91c480924f01f000281575c004320801aad03128483240800115080026b05793d00145f83b40072080460901c34880060a169c004008029ed081624803869ee5400361c9a20001e0608440010035a6c00720800709012c6080022b2d9c008a1e96e8003a080243d0065f4807a595760004e08001f30800259008f5d003c818b0c00183c44a4003a08198eb0000d88008080015100cf08800c08610cf00008080d0080064900bd608036086870b000054801e01f128004a0800ef901e05c80220d42e000320802653000d24807e0800049097f0080ae07d2b402dc1729cc028e08002a5612df0807eda0efc007e035db800280800cb90717788012d86f8400a4430dec00ac08005cb79b5c48030080019902ed7c80385a667400160800805154a28802a0390840012080504700249080140802eb700138880460a39bc001e,
  0x226f5c00320ae6e000060d8bfc005a08016e50337a08016521124000e0831603000248801c18b9a0000c1a8ff80012c48564000c0804f07006b04800e080026bb863d08006080316d0006d4801e2182780010080061f03d51880800b95b8001e087574007e0483d000060800ae500a424811a080c8b7006730800c084157b000128803c080da050050808022080303b01acf480d20ec3280228350fe800200812db5001a9880421872a400ca080b5fd0011d083c80e91e000901b1c40001e063aac003a93e310003608009851401fc808a08002ab067b908020082051300007080060d57b4001608007cd0ec5f880b60801b7f1570548046080560f0037208044080031d004f48801e30a1d4000a08923e1000048800220e064003604c9d800728425fc00163a2e5800740815d85000320809008000e30127c0800a0800e8700726c8026,
  0x80112d001c4c8006080608500f9e0802208012290026948042865a58003c0835963000060817608009f7002ffc803c50f36c001608188830000f0806c0290e8001a08018e50c4894801008008e102b5fc80b6081cbd90003b880280803b39012e2880567a258c000a085854f000198805a3f894c000e0803071038d08804805de7801aa080358f001964807008005c903d9bc809c08028d9003fb48056082548d00007084fe0802159019f9c804608032e902c77880c608002410e6a3c804a066dd8004e080210d000c348006053560001097b900003c044238008c0800b0300175080041233a8004246d364004405f84c00120801319005708803a05aef4000c080176305b2fc8026080b33f00452080700800fb3010680800cb350c8002a116244001a0800af31fd560805808012790180908018081844900090080140801253003118829e41ca54051681c21001700604300046,
  0x433080006533ed400c0d8dd1c00121d3b6800360803703011f64805c05d6f400760b7fd800240800fa728fa10804808002ab00db60803c080013701a56880360c34bc009e3c53000024d64b58006608007730038cc8046756de000783592b0000e100834028e18186801aa09579400900800bdd4ad62c822208048a1018580804208027a70b4794801623f3d00006080cb050018b4800c0800859c5b14c80504d47fc01ce0800293036250800a080138704a9c480028f0768007e0800f5b025f6c80220801a3501d8c88030055db800420800cb90bd8f48084073e9c004e0801357001830800c0800397272298805a5a3e1c00540800c6d0019d4804e08005db6b838080242a016800b0083cd800600475b800964dbb74017208013f923a43880440802fdb043780804059dc000488080aabf00919080160805e49000d44802c,
  0x807c310002ac806208009591731b880820800f7f002f34800208000f101f120809c080040911ae6880280801ec70026e88144080046900a59080380800ed50092e080e413dca800a008002ef00f88883843af5f0001a0271c4009601b0b0025c080049d3269e8800c08174bb000d2080020802bf903afc4800a0850ef70000488032be83ec006c0260fc00340800a1f0131c48020082d953000184801208009c70dbe8080880803c8502cf70800e051d3c00160d3de8011408000ef07530080660b79cc0152080132d0307f0807c2c5b4800500800815065be880300800c410038f8803a1d51dc00260804c7f0009988066b91c5c00de06065000be083e9f30003e4808a08087dd0003c080b6027404030c02b24400120811e99003638801608003730081cc80203f319c00100803cd100369c804e080061708b530800c01e6180026140efc012c080401b00623c801e36d4f80220,
  0x4db94003a08004bd0078308038023f800054142298003008004a3535d68801634107c000808005570742ac804e0803109006560800a08005fb0dbb1c80fc0e98a4000c49f3d4001e0852c0007e0800115080017b22f41d048c0800e5d00441c827c02a36c023a0802aeb0017408042bff334003c0801105332b2c8024180000b2592fc80180800c6100273c80260800745010700800c0f75880036086c52900004c800c090f4c000c9c1c64000c0288f4001e08011a10014a8805408009355356908048080049300fdc080a054a38000500ecfe0008e0800bcb3564cc82360803d1904c6b8808205df2401b20803f59001f1080580800f5929b440800826a310030408000e9cc1de880fe157c9c003c080079d26153c80220800a3d813b108098948f400004081199b000738800e1ed8c400640801e710b1fb48032080a55b00025080880804e0b00b2e0801205ca540048,
  0x8015670c7f94800621d34800100801b9d0450d880183cbb98001208003df10eabc806608029690010f881e608124690005dc82066e900000160802717009f248002080010d4a8cf080160800a7f006d14804e01d058006c2000005c3d0508044080027727f9f880720802735001a24804209c8c00010428fa0001a080021d0800239039a1d003439bd3c00420800151080033701a10100b6080bd9b007184807086e884023c090cab300001c807608051a7000570800808000252a3640800c098bb800700800e6b003108804414434000961ee89c001208fa66900005080580816d290005408146082388b00039484e0080023b00e21c80160b89c80006081c91f00012c805a080092500a2a8801ea5cfe400180f77340050086013100004480242c42b40028a34ea4007208009e37f5000800e1265cc004603a1e800141902100046080ece90002dc814608041bf0007b88040b19fa8001a,
  0x80006b5809208002080975100269c80121ba168000a0801357220764807a61339000181be380000a080047f0120cc802a04d32800261b7bf4000608019ed008ec08028080224f001ad0809608000c70139ec80060804717001248801e08020470029f4803c12d824002a08008f505331080324984f4003a08000c10800161019759404a0ca2bc008209fcc0006808572b70000b0800408002cf09a2a883ae0678b401a008012fd0132a4809a02b2a8006227d29400c608004fd05f8e881ec080009d08000a3019131002e08137f5003aa4805c080018500bdec80043da46c001208002f5007dd08020080f8e7000130800408275170004988050c5f90800160806fa3002f1c800c1474d4001a08005570e8810803c080042704e0c880be01d07c00660800061080010124c75100085f218000c0083a3c1000500802a073aec00880889e5b0000e4803c080040902ef5c80b0065a140382080c3e900114080ce,
  0x8084a9002ea480200800a9300198480580807f3100198c8008b4b71400101c1d24001808ff94000c08025cf01818c803608000e30119e88038086aadd000028800c022d20001c074748007208002f90593f4807808003770a5e0480cc03be740006080006d36e91082ca08090c1000d4481aa0800427007db880440b684001b408052eb00e41882b21a970c002a080032971cfa0808a0801fe10a06ec800608001b70800419011e81000608074e7017c64800208007c9582950800c3e03f8005a080121d007b64801e02b89800304c1b28000c1f32b0000a08004c702e944800608016752193f0806e542dec003a080103f00558080560800bb90156ac801803292c00a20bafe00070022f8000060800af3001c1480480800aed07b0fc80087f5d0c00240800a130025f4801208000ad12fc38804864d978043e146734010e56b1c0030a81f99c00f2081739b0002088034,
  0x80bbb1000234804a08019cf00170880340803cbf00258080780801445035bb08014080244d027ad8800c045e30006a0801dc5001df48054098bf6500000c80d80825d2f000504800268bbe00066080e90f00386c80120819def000f5080120803c010005bc801018cc54006005dcb4020008001b101b42480caa94298002c0805e0d000440800608005cb008a2c805ac1c480004002fa0000781d5d10014c09c8d8030607285400220510a800660302640044083a7400060fc2a800220804f81000a7480600810b2f001b84801e0eca48007802a07800260803367001a1480600800065080067f04399d007c01e0fc0060723cb40024555f9c0122652928010e04b2740018107a440022028e78003003be98003e068dc4003a203898001208001bb08002510162e5001808216af0000cc802a08088f3008940803234147c0010,
  0xecfec000a0800d3f002d30802a0f5db4001808003cb05031c802a0800067721a28800eab7b9400460800c95137b50801a04ca54001e266ce00028080246702eb3080a80800925003600800643ab44000e294328001edafb54000c098cee700001480a83fb65c01e02f788c059a0855f6d000040807008529cf0000608014026ee800f6080b7350001548036080ef270014e0800a080166f000a2c80180800dff015bc480060800593005310806299f914001608002f508006a300522100508d38000006029fcc007008059f300033c80440802d1d0025e480160800c9d3b3520807e02472c001808004a905853c805a081e5750001808078929070000c02e30800302a5ad8002408001b7080025f022ef1002a01bd8c005c02c60c000c29ab2c006008029f300d44480d03d806c06e40802c0f06de6c800208b4d6d000080801c080024b08005950078a900020b276c0064,
  0x12eccc008808014b102244c800c0800df300db248014147c74000c086df750000bc8042065f2000220800859710c7c8008080629f00107c801e080002b0800053259f910030174a9000460dd19c0006080101f137da8800809fa12500000880340848eab000060803253cc84001c0800419003f3c816e08002950099d882a0081d55d000ac880860801e950150ac8006080038f1602b0804836cdc000301081a0003c0803167011cd880be1b9aa401080594cc022e2e0f800002080103900d2f480900801357004e8c802a0804bbf007e688018080008b021cb8803608020a1038444801e22b950007206974c003a0800af3005988803c080022d0100e0800208001f34be8dc8048104a5c001e0c6170004008021410044108056080b7cb0004dc80580801591022b6c838c082b2d10003d48054080bac1000134801005d5ac0002080078d1f2fd080300800a130aa5f080400803e630115508018080219512b940800e,
  0xa1a318000608006fd3160a480060804d1b000ff080480800e2f003d208008c08f500066084949f000394800a0800eef4246b080aa080025705d79c803421098400067ba728004e022ddc016e080232f02cdf082c608007cf057eec82e008030df04ff7480020801df9020ce0800a080419300269480c6080010104f3808014080c7c10002f8801808012fd0049288040080f25f0022c8801e08b68c10000248096080013908001910c4141006008323bf00018080121abfa4000c0800b4702c0dc8032c9a42000b4080167503fcb8806c37f660000645d36c001808768070000ec801c080057715192c80540801e4d006d8c803608019c700ea488014099ae37000010800c02c3f8005e0d7e2c003c08013ed009c6c80380551a400a2080016704009080100cb310005008002410800337018311000a080091d004224800e043400001c08033a108a5e881ca080554f000cc48118094411300000c83488b29fc03560afb433000008801e,
  0x30d53c0030080064737001480120800b290094c880140801b25006020801008000610800065101c4100060d5264009632de5801620806b9f0020f483d43b7f34004c337d7c00de0652f8018e091c791000014804e6833b00048080048100a780804e08070570072ac80ba080530002e0be80c004408002ef0bd92c800a0809bf900b2f8800c0ce5e000a20922b75000024801e08057b500a1a0802009674ad00002080220807091000624800c0802d710149c48014080632f0002e4802808019510022ec802608002a5015380802a08314400220dd3e800120818f370011ac803002b23c00d4085782f000034859e0313800044982be8023408048190091d08078283ea0004e046154003408038410008dc800c129a740036080c179006d088092326984000a0bef20003210ecec0022074508000c080006d290d608026080007108001a50321dd0004080db1100126c8042,
  0x12fb74010e080006d0606f8805808007d3007b78806e080259d0930348016afaaf0002005f350002408030ef01d8288004080003508000bf2a690100121a697c002a0800c0700de18801eae5ea4006c69daac000e2969a80028a700b80030082011d000af88024ba13e0000208053fb003b74804e08001fd145940809a0847fe7000144807427647c00060801b550196e88004145a700006083799f00054c807e8487a8000c08000b3080023906f7b100840fa6c8004208002090e856c830208000b5080010d03a661023a0b0aa40028d089b40008080049d282fa48028ba0ad400b408b60c90000548014080023b0373cc80be1a025000d4080041b0041c88306020624001208008ad79e51880060518cc001011db9400060815c95001860803008677a7000240804a342a7c0042032548007c0800017378510801a035d74006002b22c001215f6880046,
  0x8248ff0002a480700413ac002c080d0e700016c80ae417458000c08007db661160807008037f3005f40803e082e0670001b4800408145cf00044480360819cc900135080440802bf9019f2880040b6c40007406abf8001875e7c80004022b6000248b75c8047454def002f4080008907f3c880320d15c4000cbfed6c004e0800ae500ac308016080102500129c80f64b61c800200800a491129e880300810f75000f68800a1ff344000e1e2618004c0bf1f0000208251e7000154802835325c000e02e70000061f5b6c000a067f20006e0825d7b00053c800a080007f0e3a30804420d0e8005a0800779004fdc8006086f8ff00006880226e3e2c000208008c38ab560801c0801ce1007338805608131710007ac809003a1a400340801c8b000a148014179a440054048ca400300839a4011a05f1d0035a085cc09000034833c,
  0x80103900a5b4803e05c69000060407fc004008001a5569184801208001cf0081608102040f440020629f6c002a0814a4f0018e8801215db64001e0800821067ef88064072060009808e74a900001080640800071080010d5b8b5901ec166e90026c081127f00482882c401d81000d20dcdcc000aaa7a6800320817cdd0028f480060818253000e08800a08000fb01251c8014080152500dff48004080f8710011dc800c039b04000e09a850007069b1300048839b2000080885517000050801e1080ec001609610800600813d81001728803608003590259d480d4060184001c08009230462b4807804d5d4001a0802b3100d6b880d2080141b0019cc809608059e900bbd883340801537002a00823a233b8c0086080134935c180800a579b04001a2cc858001e91689400a0038394003226bc28009aaa9d0c00422ef02000aa,
  0x800b7b045da480c6b1b460007425dcd80192235244021a0802fcf000a208006080393d0108fc800608014e70062e8804e080684d00c54c801434b02c000641d5c8000415039000d8080017b02340080e6a6f2a401860e68b802ac7e59b0002a08002e708008590061e5001c94c47c0048080008b04f7f4801e084b845000078802a0802a0100f684801e081c50d0017b8803c08001cd01eb108020031af000280800185044d60805682616c0058044c4c0014397504005a03c4b8002a0828e050001f480280817ab9001554801208cea2f000060805408098fb002cb8801ea7bc740030085e10b00003c8032080a75700d5e88084096ccb500001080520896d9f00002480960801da50064e0867a76024c007802521c00583254c4002ac7b97800660802b4b000ad48068047614000c07ddd40022c78180000626d5040008084e0d300005c80ac,
  0x80503f0004848016080074b370b78803c5179b0008a0a60d4001eb2920001b0c4a3a0012604e32400ae08004a3029d7880ce092b98f000034800c08000e9080013708fb9d00120803afd00052080840801dd7005398803a01b8c4001431ab54004c25bf3c002608003df02d128805a1a899400640800e21001d34800608009a300b4308068020cc0000c0b5bc8005a0800e5713ddc480720e167000104a0430011c08000e3029b7880220800d87010f448060080019100d10482045f7fcc01ac084a6403845154a400fc08003cb011714801c0785ac00b00807a5f01036c802407a944001e08069a3005278800a0800f6700d194803210000677cb4408010080062f32b0e080a20810c330043ec8006071550000c05dc7800140800ffb18155080460492b400140ec464002889583c000cc5b8b4003e197e780042080013905b16c8004,
  0x8029ab000cfc800c0800bb730a7dc80325d8e00002a080a82b00649c80524195980054080094f34abe0801e08161450017c482460800a7b1f92a88168081f3fd000078806e082e56500008c8046080109d092d6080307a0700005008007090372a080600800eb1001b2080300809c000700829e8b000660801a0800bcb071ad480222db32800260804d1b00e99c806a0800047633ac8801a0801c8d0027bc800601e57800a80800f7f2e2388800c0824b390000a08004080f769000288800e0800cbb0f745c80babd6fb8006a08007f7003a5c801408014bd00b6bc805a0801e95000758808a0800d0100c8ec805a13ec7001143adff8008a03c494001c05391c00140800071080007f242b9d00300fd42c0066080098f0a5fc8805eab31a4005a080016103763880ea1f04f400380800fef003bd485740478740002c47c9800160a9494000608002b3080060700d6b1002008001e7014ef0801c03d8d80002,
  0x8029110bf5bc80060800259228600805a080018d043f74805a145518000e09fd9c007008004b100a53c80088884f4008e0800dbd00a41080c065f01003720814227000144819a08004ffba81088064031c500062080030505c5cc80120824e710000c881920805cf90017cc806a080019101f53080320800d7914b97c808802447400600a56cc001e080006503cb40807a541de4006403570c001408003a919000c80840269ec00aed2c3e800480f84f8003a80592c00140802ce305dbfc8064080247f00621c802a08001c108009770089d1001eb9c904003c08008210e8b0c800e607120004008006532602e0848806e11000e8080101f1ba80082600803a6d069d40804c9467e8005a04fdf400060d8a68000e01a24c001e0801fb50012508040153a50001e083371500039c800e312db80010121848005487909000326c6c1c0088,
  0x607ec00b008016330c5254817204f71002b412c0c8001c080103d06f6f08056080013900c14c80300905e4700002c801e041a08005808000a31b1ae8803c0ad34000900800f530511e083440804c0f0003988078d8d718004608005f300c33c800c080158f000e64800808e69e1000014800408664eb000024801408003fd0111a4808205ebc000120801de1013f2c803c2c1d1400200801bbf15009480547debac002808004e12ec044800e0806449001d3080ac0806b23002ec880380232580022084036100011480b0710a340504069664003a064ab800020e46a4000a0800301428430804e17a33c006c085655b0000b48026865bb000340818daf002328803608b29f700002480540a1994001e0de67800ec0817ae50001008046080815300627c801808079b700d3d4812e0269f8001202d68c0022080332b002e80805c08001a508b6b8801808006470030c88046,
  0x8078ad00030480060804ea100517080226f37ec001a033808007209193c003a02ca60001e089b7f500003c807a0804f4900035080243ea98800d6969084001e080ad0500534080960800d79010164821c220a3400660d9830019e0800115011964800c034224000e0802141008320801e06ff14000620e0b8003453e590000c08003a90e97d8808c14354000180800071046930809003cb50010c636bb8025a081948100025c8096713a380078497098000a098d4c9000024806c019cbc002c130724007204cee000540ca4c801fc08009ad010a40804e0802d4303336c800208668570000a082140800e95002c5880240802e9701ca108072021cfc001a608a98001e080d4b100037c80100808d9b0002ac801a904a98000a0800fb302b764808608005f3002f988036084beed0000448016080064705019080200dc51000be,
  0x822ca50001388018080137b038508800e08000c547f96c800a7882980038020c78006a080e69500687c8182035b1000d0059af00236080442302cd748024083204700044c8172080071f0452b88270312d68005056433800120800683014164803a08000f10c99008002684194005a0801087018698801c08154f10002d08014081538001e083dac900060480280800199008d548008080796700097c810e0800e71001a5080100808aa30029d08012080008978f2c4803c08046450264cc8114739bcc007205527800505c1218038e080e1ad001b3c801a228658003c080275f007f00801808000e5456f108048080beb70040c0808a05779400241019140004a2807c000629ae700018596a60003008070570012c08062080026b00a15c8024087086b00004c83ac080a72d00174c801808006c54954a4809608001370c8880803e080003d1b2e0c80400810b830018e4803204dd200012,
  0x8000ef08003e500ecdd005c0801d09000a7c807206193000360c905b900000480060713c8015008036b9030338801c08002dd00d44082f6080009d0800137316155016c0800ce306cb0480d25d7e48006e02ab8c003608011ab0344f0809a083932f0000fc80a808029c30056f480440801d9f00a39480f008a5c250000c4804608005ad3c5388803c0833643000420800e7749ac00ca0809aff00297080c80802c410844a0810208adcd10000748138080d82b00010c80120847869000038801008021f1048d68801826f088002a08020470014f480325d874002d014c3e000060f62fc00340800611006174801208000830c1188800c080183500d83080c8080341901136083340800e5d022008805008015cd0867c88006282584001008000a7080077901a6dd00cc04bb94005408062270002ac800c17691c000e0808f53005788806a0a8144008008004253e020c800c0804723004e7c80d00800c77042a44801a0f2b7800340800c5f1b0f3080cc,
  0x801e3d006030800c06055800d202387400ba080006d115440809e080017fbce81c80c4080044f4eedcc80360802a97047010807804cda000384f987001b41d5218022408002770085008022080189d00444c8074095c44300002c800a0803bd70027c0803808044bf000fd08004080139f13a6b88024025b0000ae20d96c001808004c700876c80061579c8005403f24000fc0800175038d488038af020800a208099af004bec8250088adc006c081143d001b24801208002876d4c288032098b77d000014805a0804325000e6080be02e11c006808058a9001fc4802eb718a8002a0807d3f000ccc8002094a011000020801e080263f0c973c80060374380144b3ff30001c08007cf030d3881ac08025cf009b0080ca080015d2b78bc8060080092b0024b4809c30f66c0012080103f03acb080127fcb3c002a0626b8002609bf169000014802a080205f04c738800cc52360003a,
  0x1c692c0038080092b3f58f4800a08007d30110d0804802cca0000608491990001bc802408000bf080025f02fc3500300bff1c00200806f83001ccc80401014240036080b8000260800dbd008f8480706e2bb40006080007148e6e8800e083cbad0001e48078125fec000c2d0a940010085494003c080a1ad00c24c812e1bbe70010207916c0454080009d025344803608000e365eea880621e420400180800a81001ba4803a08006836a9ad08062080010711e874807003e1e40012080083f0035e8804428fc60000c1731f80034084dfcf00036080300a3980002008006d3008ec0815c02a788001608008236b640c80022284d8001c02d72000960800a6f05385c8002d142b0004616e87c0032080ca0100250080400801ecb092580803673a34c001a081f9bd000160800408000531310888048081707b0013688012173424001408078fb001a448046,
  0x80012571bb9080060803cb500137480cc023094002408002390119048036080058f052b7880560801223002cec809436b13c001e08273290000a880687fe7b8002e11712c00542008bc008c08025970b44b480a808005db003124805eca3950012c03ad8800729cd46401920804111013dd0802c080016716fc488060d78e580034b85630009e03898c003a080011b0124e080605d9de00032081c93d00194c801c080161b005e8c8026080009d091438800c08037c900c560806408020ff00c5888056056a14052edad53000c6026e3c00520800da30372608006080049300486c806c080004704cb84809605289000902f4930000c0802d650005588038082665d000b6880040801b7300d8608008090b90003a0800029080005335613d000c56aef400422b26c0004a775ef4006c01d434006c08021fb01f274804008754cd000024802a084a3bf000108805a,
  0x80370700123c800c080047f00cd148002080074f36e270801208107ab000bcc8016054fc000120800f7f0d9fbc806ec619c0000c08017d5053e78803008c6f2300002880180804b3b00092880545a1690002e0801a7b0eb9448254080220300eefc821a080276d01c158807a15a70c00340808eeb0020dc800608038ff021990805008ccb000d60a1ebc005c0810d1b000a6c8150218f54003008000c108a094811e10bf90011408029f301eca88030080cd81005a18801e0800065036f0c803e0dca50003408006070c92b8804402f4e0000a0819d27000f3c802a080023b007f68802008008691de3a8801830a648006a08008ad01b654800e6751a80064048a500212080a8d700252481f808883c1000034806a0800cc70071b8805c085a26f000190804e08019ed0051448022082f9e90001b0809e08030c700175c80480800407011fcc809c01e27400f007eafc01bc12d82c003a080003d08000891a40010018,
  0x23f7280006080a7d1002bfc8004290eec00420800eed09ccc08156080af99006ef4817a0800ef90c53a082c6100002974adc48004080146b021b7c806080622c000c0800161577cd4803e0e412800ae0803cdf00052c803c08020c5005864800c08072770030ac801209f8c7d0000088024080008b08001330f476100040396d800ba04619400d8080e1310021fc802c5e64fc001e08003f10290608060080080f00302080b80801529003450805409f8880054080538f0077a0803c0239280006080f47500018c8048403bfc00140387ac001808057ef01e5fc801806639401320e78e003840834ce10002d8818a094607100000c800208003c70110808046080002b080008305d17500a2adf970001e082bcfd000594800209f1300042063b14005822b24c000c08000e3021bc4806ec5f198007008062a5020ec88048088f3800129668ac00bc08001b10a10a4804e0800265019b2080fa,
  0x806751002424805011dc04002e0802bf903d7888072b4017402b830bafc011420b3a4000261946800780813f0300155880420802291131354805e080016f05fec8800204b614003a43b870007a4190bc007208000f135f9c8801008002810107b8806c99bd60003216a8f4009408000c508008830128f500f021159c019a080217d002e40805a790324008a080348b06c2488022080210d004554804e3e07d8001e0d500c00020802717004e888006720a640024080068300b06c8042080017f018380801e0805fb30035d4801c64a1e4009214dde800f40803d2d04fe0080f039dc2000e608020ff000d1c82be01f92800ca1b6a14001a0800b6500aed08016180001d0b6544802a02e89000021ba9fc0096080040f0036a080400800ec30481e080e00804d810053e080820801df505c58c8146109b1000220800223097f4480140801d750015148066,
  0x806557006fb4801835f5bc003c0823a0b00066c80060cc09000aa7781540016080085f05b1d0810e0802dd30a30d4803008012d100258c804a974c6000280811a55001410800802bac0001c15cbe80054140220008c056e88012426c70003ba080021d00bae48128100002f0cb984803c0d9fac00304341dc00a801a55400300646240042080a387000a908024245f680030080657100027880780805567004198807c09cd20001408033d30188488058080943f000348807a080016f00c93480420802225000dd0804c08003fb080042d00835900ae035004000c72fd44002a0804e17021bd08044080472901cc78808a080007127bb0c80280a05e1900000c802a076e30025a080289f0007ac8192080029300e8e880ea08000530b15d480160800841537ca8805a080026900a71c80027da4a00010080259d00300080180818ebf001290805058529000120801ab10011e4801c,
  0x802851000628807008032b7059f58822a395af4013608002f93e764880686c3088008206923400a8080316701cdf4804404993400960800e5900dc4080340800b230c25388018080010107c638806008004ff00a0c880bc08003df0ba19081f60edf6c0176b98348001208009e30016cc80788cd7fc0012080e8310029e0809404a988001857e44800140800551b50760801c64bc48009e1313a40054214e140034068e140008080c8e700016480ba0801297001d7880d8429aa8000408158e1000360802408006ad0bb6688036c2346c0006080549d0004e080560a3e1c0018080b25b000d248046bf6778000e080240b002e9c802e0cc900004408177e9000098834e08002333fc11c807e08049b50003e0826208005bf043c8c804e038280015208002836d9dcc8036080121d046bb080d60852e2300009c805603807800600803ad502c0d8800c080050b0f7840802e,
  0x5daa70000c0800d810078188084080395b068a3080441fee48001e185294004608016ed2d11a0801a19363c002808000bf62a8dc800e0800d3f019c4080ac0f3108003c500130009011bbf0003c20f8f80092080fc59000184814a09af6ed00002080c6943fc400b2080f01f0000f0800c0d4958000608010872a92c4800e080787900025082c20800e950026dc8002087fd530001188034029d0000260bcd0400522c6610003008006d9132bd080320800679a54ccc801c314a3c027601db68009808004fd003818800a083e81300003c80360800175010e188014080fe41000170804208e24c000c1e1f3400a891fd8400701b83f4013e019c0800320803e2900cbfc803408000fb0280a48024080421900fa4480560441b8008a05a0f40070b1d824006e08016af1d2e08808208077210001ec804a0802267000c20802e08b91d70000548026,
  0x39288000500800bf50074e080180a50a9b0000108006250904003a032250003e080045500d30480287eabe400f2080003b2ac080800a0f398400a2050e680030323328001e057f2400b6080063d0bcaa081b40800607250788806e03fb24009450dec400983f7e4c008e08003d12e15388098024b380006062b4c00580fe5bc000c08000ef8ffd548072080052f33f78080124f1cc400064736d000063a281c0072080045500eca080360800185121d7c8044080d2bf007c2480220edf4800360b982c003808059750085dc80221f2018012225cd840180450c6403180840abd000074800467aa24006608002690468c08140082636900064082080726f0001408001c9233f488004035a00001814829000240800779048108803c080626502601080500809805000770800408001eb080044f0160c900020803df300076c800a,
  0x803bf501e12480040800125011334800c8a530400124e4db8003816ad08003c0802051006280802e080074f00ea9c801ebb5738000e080050b005e04820e082e8770000f08054086516d0000d8803808002a101cf48800a6ec10c006c08013af000edc80740806b57009c44810808065fb00385c8070080bab50007bc802c66fab4020e2232600278078b50002e9badec003cce42c4002a08175f300016880bc082b123000650803c080abb9002758800608003472f2acc8022772e4800b60804c61000d0c804e4d180000040804c2102a4c880da0802e8500107c801e083d697000668804808006f7013b388136213744001a08043ed00c908803408023f901fd1080180802d3b003e408060082a277000780804ea019040140080040901ede48022080020b01dd6080420801511001efc80fe08216ef0000e082be97674401143688dc003c0809f370017fc800a0802ee700e790805a080092b001c5c801e,
  0x802f0b078b408008081ee1d0009508010047fd000320800265138e6c809a08003f100d698803c029280002c12e0480052175734004e080179b058d8880624ee74c001c0801c9901437c808c4f9a54007c0800199080033d016ac5008001e67c001601da9000b6080c205000f44804008018e503d8b4800c0803f6500102c804a08015411119b8811401eaf002ec080dfb70003a880960802ce108aa7481b80813d57001ea4800408004c100888c800208034ff02beb0803608002e301c52c80102295e4007e58fea800a80800593009528813208190250001ec80a408034bb006c44808401e71c0030093360900002c80340800277d09224804a088f32f0000e88076238b6c0066084c98b000150807408020270012e880ae9ba20c00760ebb60006c0804b0b0008e881a6080f69b0022ac82b8081d5b7000b84813c81939c01440af1ac001408011831da314802e0802bf30ac728804e0800bcb6df1ac8020,
  0x8052190003308050215d500004079e48007e083ba400380804e79002fd4811e0804e670036608306080010d03c5048014080f26500064480040802dc70318cc803c080085902340c81504254cc002c3ae7b4000c112d6c00280c123c0062102c38004608013f30021b4802c01d7bc001c05607c00660365a000442940c8003c0703a0003008009ef04b10080100774600012081f38500087c8008067c3c001208004190177e880600800dd53316d8801e49c0ac006008017950deae4801824166c00120803b8903abf8800c01e020003c13dcf8007c2835f000720fdcd4001a1c1b58070e0805f950009bc804c0802a97001464801208018d90beb00800e0e2dcc01060800b3f052c98800eb935e4002e080014b023d60806c01f66800300820cd700007880140800397834500804008002dd440280805408001af042a08800c,
  0x808e91000660805c08015f703492881200800cb301208881561ef36400a60800a3106ecd08018054a8000a408030290263a8808201e9e4003c258bac00060d779000060440ac0044082dfad000134802a08003c701056881023304e403ee22f8180008a41dd800307ce0e800a00804e3700fd98801201d8d40018045f84014c02062c00b40803be300130c80422000007b3006080f408091d90009188008080003508004fd10a969002e02601c00180800fef3a7f4c8006080056502a2d08042080aa9500849c8044080077906b3fc803a96b31000aa080051b014a1480480609ac0120352a1402ac0c8434003a080334100a02080120819637000a1480080eda640066080130d003f20800c781ad8003a080016105c5bc80cc08000c508c1fc809e08005cb847400803a77577c001242d81800200ecb58004e65d9a4001003c8c4037e,
  0x8001990b20d4802608f72410000108034202d58000e08000f108005e7014dbd002208e908002c080a4c50021508012080e83300332c80481e31f4004e0e4e80000a0361140002080139300a418801c11c1f0006c160db80074030ef0017808000ad227b8080d4058918001e080083f001afc81c8080addb00108480604e2b0c02400671ec02640805077001c24805a7ed210000c057758001c056a000066027b040054080074f0e25248006082672b000180802622e7e4001624b0e8001a0800e270029a4801c0808105001fec8036080064143a7f0804810b660001e0800a99056664800610b73800440801a1122de1081780800bc30227a0817a08012df16b72c807a176eb8002e0800a3d0a4394819e08005930058e0806c0801f8500b68881b80800b9b00f1a880a801a6f800a8084b05300023880ae080217d0115ac80106cc17400840800f470ebadc802a,
  0x335f4046e0816ba90001f8800e0804adb00ca3c8018080ac3900065c803a080013708002a506e119000208038e3000754802a6eb5b0007201ff0c0034080215f00dc1480140800239007bd4801c0813b950000e480980801517236914801e6811b800dc08001a56ee560800c30ffa8006209a4d40030502f2400e27a2b6000b4041d7801764abb1c002208039af015d0880ba080366d0044f4804a055340031c08006079fa068803605f9f4007a17138800d0080107301ff08806e0cb204000ad2ad2800080815f910004d8801c0804807002a90806e03c4040010083249d00009c819a40712000060b372c000a080009d08000a7470b8100080800059080009728f3f1002e37ce9c00420348f0004408002c506f5a8804208004d5017d64803a0d2030004408000ad08000d3793f89001e0a34bc0144080c49d001184856208000b508000e506000101fe080007103fc8480d272a3200012,
  0x1399280004094560004808000b508001df016e91000c080052f01189880a208007c30994d480800ba134004e08001bb0c9ba8805201d964008a0805897018f60801808078e50009f08024dab3f8002a080031d01896c8044080398b02c1dc808a18cd78003402eef0010e08001fd10395c826a63cf60009c084a37d0001f8800e0804c570120a48048080074f0076fc800c08036e9002b6c811808002e700f324811a0802c59014700819a4a401400cc4ed714001808011e7000e3c804e081185100084880340816f3900150080c63e7f2400e00801c9900192480a802c3a4000a0802ac504c830805a08001b11dcd84801e01e12000202ff3e00022b5c8e40002100003b2912d8801e4b9574001608000bf054690803807540000dc08003a1ba7428816802a138000e080136d0134b4804c08000651079dc809c0800b470f87e4805601dba000281925d0011a14b4c4015c,
  0x8000e908000f101a629000c047f40002a0802afb01ccd4802614bae00036081b21700077c807e144f38002808058d5002d7880142e57c0007c07f06800420800f6b0034bc81ec080018d650cc480620588b8005402aa0000b432d00801b60821c010000c482b80829ad30001fc80ae17726000120942d3f000014801c0814225000204800c0800595a37154800208333c1000418806608053ff00070c804c081002d00558c800c0800139051e3481280800841d29374802808006a301230c8050a18154000451e784005a08001991a3c70804210677c00240804c5502f0348032080211300a0c08030366160003006d8800058c5d930018208000250981ec81b60e4ce003a80f0e9000b80802b3d000ea0802429062802000800cbb00138880ae68c77c002808093e5003dec807e08230990011d0804e0818edb000eac801808000611331048030080ec4d0002948008089935500001c8006,
  0x679ac01005eab1400082002e4004208000c18807b0811e047a54004e08113802586048d8036808303c5000668801e08003f50044d4802a080098564c988802808a7d1d0000d8802a080244d0017dc8024607764002c06f71c0064894c6c0102081af80008080035b0a62e880048f3be00056080232900625c802a080711501852080467831d4001a08004cd0039a08010120e400074080028d0099e8801602e08c00320848e9b0001e8800659308c001808011270f49c48030080a5df0006a4804e0801e2b00b2f0800c08003ad01b14881560806db1011f2c83be084fbc50000f08080080220f00cbf080640b35c8000c08002836531f0806606933c008c10daa400a208259d30002988298500808000c08019ed23af00800c080a6cd0053b880088e84d800220800581080060d003aed0056080275f014d98807608094c30003248068080a88f0013dc803a1ad3a80030,
  0x133470003c031248004a08013450040348042072c20004223a064002a08014b100513880a608031d50135548078080079d498804800608091c9000e4081769066ac01cc0801c4502a7a4812608066010005d0806208044ab004d448066080157f04fea0804208017f50011a4809a356d18001404f58000d208011150036448246ae6b5000900812515000c70800a08001070960fc802409b734b00000c80380ab43c000a0800287341bb0800c086a78000c0800d016601e0806e08021970017cc806a036330000c08002f9004f98805601d6d4004c080016f02774480d208067130024f080f8032680029e08028670023f480f00830685000144809236e44000ba51158c006008002952491f4800a0800f59046fc8807808086a7000708808406960000380803745036730806408034d3000558800eb80d3c00101ebf640038082b925000524804208055d90184e8801e2c895400cc,
  0x80bf2400460800a7b006540801e0802d3b09ea0c806e080074502ad7880ae194a7c016e0811e570004108084c791c800160800371004f44802408f3f4000e08011c5011d08800a0800fef001a1c8014080064d044d8c803a25903800960803fad00044480c01c86840206080245f0ef870807e1f0b5c006607d708002211dfe400780801d2301f3148050082b8970000ec81b68a4888001c08017b901aa90800c08012d101bb88805c080037302d9a08024316708000a0c0d8c00c0077ebc008a13ad30000c080119b329298805c08000e90437e080c60831d450005fc80521f605000c80812efb0000e080285c5b3000680809319004e40814e0618cc0096081ede10002b8810a080037700805481180802225002e14809208343bb000610804208004550cdeec800a01b82800a202f6640168026b2c0020080092b00b00c828608061390008e8804a9642c4000a,
  0x399f48000e080334700911c8036081c7c900086081ce03c91c003a0cfe700042080123714550c800e0885d0002a08f8c400040743ac00060802f510004c8801e08028070006848072148e78009c08031b101f7d0804e0bff64004821105c004a080a2230003d0807c1514580048080e5750003a88032080076d9b27fc80040800745080077900246d001e08023bf03bd0080320378dc008408005571967d480183f0c34007c0f1cbc015019d8ec0056082ef5b0000a080ae14ff9c0040082e11d0005ac805608022db00b0f88006025c9c00a00acb84002a08059e900079880ba08a18c000202a580000c110428015408000e304b840841008011a70018a080100814be7001380801e0802ee702355c802a0800503035bb0805408028030f0798804a080018d08007090095d5003670be980024080025900a40080100982200012031a9400c608007eb0f44708032,
  0x7e05400a41bf16c00186d387c001608000ad0237a880120f351c0006554688005423aea000ae781a1c000201e0400018080b0e100c1d0801e0852aff0000ac800c08090250003d481360818f11000e108086080007f03e45c860408004cf03a1ac803c04b72c0006040218003e080eee100052c80060800713058090801e02e6040024c3d5740010029b4400361dee6000681032500034955038000e1f9214003a1423f8007e08129d30001ec80060808cb1001170801e082fd83000084802c08011453269ec809c0806cc70005a48010080f22700012c809608001071f56a880120834a2300072c80060832e190001c8800e08004a97d2fb480160800a9700c6c0801eb650bc0050080078d002fe480b8399b4c0068084c6f90000948244080050b00e64c80e007929400601aff1401b011c2f400a008009713fbe5c82ba0802ed30328d88010,
  0x385e20007e080316706904c80240827feb00017c80661c6930002808003fb68b680803008000a308000d301cf21004a03031c061806f0340010201e1c009602481000aa5e91ec009a0801fe701b498804e080a0610063b48024b1d1940072080033d4c26c0802408017ff0053588018080010d0138d8800608006d913b77480020800a21008cc880187b28a80022080766300420c80e60800ae70254a88066080291101bea480e808003d100780c802408013f905b3bc802464002c00082ada9c001608014b1006510806c2cabb8008c52a920010c08003f1025e18803c2a7dd000021263c40060084b9a7000074800c08004cf0ebab483b801cc5c009607e1c800ba0800c0701b9fc803c02d32402840803bb700b96c8042080982f0068208022081db1f0000cc8044084ccff000154800a0802615004ec0808008005b3006dc080346f7bd8000e08000bf08000c536a0e5000408001df098ebc800c,
  0x33024c005a08049ab02595080080c0b20001642b64c0062080004f080005906d791003008051b901f73080ac276d98000c08008e11c356080380801d210086508090024010000a08001d303095480440800683006cac800c0a75fc003c08fe92d00001c819c021e4c016802f69400a808006bb05d57c8402080097100253880320805d050015c4802218c960003e0804e9501285c8006080041900f938802a080317f00061c800c01eecc000a143658001408ff10100001080240b33a800ee0812e270001d481ce05cc100080326d50002ab405b4006c080972b0029d4802a0c85f000180801609006e808040080009508000b307f501005408001f7007428809c0ce760001a09557b300001c800a080038b016cf8800e0d40fc000608034bb000fb0809006e53000060801b5502e88c8024082dddf0001048016080033752c8f0802a06dfbc0068081df5f00048481780285fc000e,
  0x80c29f0002788018370918003462ba10002a151824005c0867e4d00014c80040800a85003bac805415ec7c00303ac17c0144080035f0dd604808c504fa4001c0801c2d00261c804808001c108001df02bcbd011c1394d400b808e3f4b00002480b002365c01560805323000c5881f60800653035e1480200805803009f5c80420804d4100c3288022080095f1c07ac80cc080189d0054e480380804d6b004304804c080006b08000c705652d00fe603148001c080e383000810801408000c104a2a880120801999000dac80ae0805bc9001078800608b1739000014805a0858283000028800a02ac2400480879c490000248114c11244035422da6c00d4037f84016e328cd001ea080189b0500ac801a08022670008688004085c80000202b8a4001808007c903a54c802208005f304105880380825f1f0001e880fa08044650073bc808003da9c002a080091d01193080300802d3b0012508028080085db8eea0801e,
  0x83164000a0800859010e60807e9415ec00120801d09104e80800608121930001d480620801279005930800638b4bc00181fce14003085253c00184d55340006d64228003408007b5019a7080204ff9d000540808d79000e08801608000490e040c806ed8b080000c0802309000c88801c08000fb01185080d4087dc4d00009880700800b110019f881280800623391e5881620801d6900110c82e20b0110001c080457f0093a880481026a800500801565003ed8802a2ea5b40178026c64002a080628d00441080c048b0d0001a13996c00160800e9b01c350805a08002a118123c802ab13d6800180801b370015a8801a0a589c00220537c0001825c53000662798940056081ffab0006b880660800ae71de1fc804602244000ba02c3c4024ea9f93001440800ad90028b880c66442cc023a084a8c7000398800c1ba2d00084,
  0x8001a3033b80829e71c3ac00a4080c03b001024800608044fb002e908034046ff80006164b74000e080280302af208034059238001801b2b8002a08023a70c37448012080025702ac30802071bb5000160800e3b01c524801a09725000221fa4fc008a07a7d800fe5f278c021c08596770001ac8148082801f0002ac82240d300400224597f80044c79280016808005db7c4ef080fc1b5068004c59af60002c0800bf50032f8807208013ff00329c801e08a86bb0000b8804c2214f00008080103f002b0080100979200078080013d1384b0800608052e500f78c805a83f5b00006080017504e8048030151c2c00380375ac005e11d0a8003e258c44005802658c001e1d4db000062d12b400e6024728007c080156720b86080b40822a1b000108864e159c3c00603d527c001a035b18005a,
  0x2554801380803d9d000708803268d5e400180802bf3000a2480240800259014d5c80280802ab9013434801e080006d080051502b6b10008081c13500182080288316f000f23019fc001e053b10000c080028d0071f8802807fcc801742587e00120035fa0001a08016070034b480046ea24c0024080215b0077648020023a640028080011508001f701f6bd004a847258004eb7c43c0006082d2ed0001f0801806abe002a6030584025283533000047e48d80050218e48005e7611fc0012080035f2760788072086f2ab00014480bc08002517b2fd481aa02b4d8005407a1d0005808105bb0041a080720800137080017b0de205006c080041901214480485dfb1c0054401004005a5dc288002a08040f901a7fc802613b838002a08006cd0064dc8046036fd800181375f800067ed4340030073a1c00ba8654280074,
  0x914bcf000028801e1a51e400040800c25007614801e14038800680802fe700666880165e3e54005008003df01237c801c08025f7000ad480180800a630054b4800208025cd0696d0801c045e88000c371fa00030060fc0003c0801a2100b118801208029030024cc802c04403c0006080060dcb14c0803603561400280800449389a54801208e62ab000060804201c47c006608000bf158b5084dc1169c8001e0808f8d0006bc803a080055137f96880a208038650100ec80060801efd001338803008626d70000d8800e0804b31001334809408000c7034134804a0288e0003a080002f24611480380800d6900bffc80100567b4006ea82cc0009a08014590118d48032337588001801a9180024080224f00425080a2080397900cdb4804619a4600096156c9c00302a93b4006e684b08004c0800971004aa08062845414004218f9b801da080a0c9003f7c83ee,
  0x806191019284800e08004d50371f0804004089000261e5564009a08001f3465f908030080044900747080080808131000aa080168f481c00144bde5c000c0c91fc00ae08001150800751016fe904e617a104021c08415db0000bc805208096fb000d508096082e0cd0002c480cc080319100b03480060838200012087054004e081a30f0001e0801e3f870c002a2b8030007e730f44000602b938006008273c5000d988012066b9400360804ac50060d8800808007bb0935a88012086f7cd000044801806d73c00580802975015c0c80140800e3b0335a480128399680022156a8c000874e21c0012083ee970001a080220b64e40012051e28002a082464002408000a308001eb1ee03500361c9410018e47750c02e208007090130f0834e081066100181c802808005290a72d480380800d870072c481980339f40022080002508001c92e500100060803463020754803e,
  0x80042d43ff40808408009776f33c882880800a6f01fd9881c206e5fc00e808005170782048042022bf0002a01dd0c00b4080101f11e79480e4057a4400264bef0000880808249000ab080742a2c680028573618011616495c000a1553b800183ad9b80020a48e280018147c08007e0804d51001dcc804004b7ec003c08011c500323480181a81ac00020803b5900499080281ae7a0002c293bd800060806241002c4483e4080013d06d984841e080036d01732880540800359005bb080060805083002604802c01c574000c6eca1c0082059b50004a0800949ad0a04801c08008830045fc80145b88b4001c0800649003084804408001cf34606480720bd4580096080d685000484805a080043f079f888030b944e800180cb76800581a9ce800120800ceb00468c803611bb7800a821ee3800140800fa30073d08052,
  0x1cb74400020ac52800101e9ee80050275fd8006609c197b00001c802a080029502189880360802231009f1c80406a52c401d408018d10017ac820c0876ec008838c64c002c085b1c010813befc008809786c000608005273f3b58807a29da04002409979c0040080052964bef4800c080078d001dac806ed019780064080016108001a3073201009e0804d6501f2948064116ba4001e08a295b0000c08404085b1db000028808abe5ebc001622369800480801003259638801a07b38c0028080658f00075c80720800167015d80801a0e3984009a080276b053988805c0804e17000da082080ba3f0002c0800b8d003988800a0801f9100375c805a028a1000500802b4b00911080601242d0006a249f3c00180e5764003608010f11d44e08006080007f19437c8092a08d900058080005308000bf050b81009607446c000608217210002e88044,
  0x29418c0030080015d69c1d480320364c000a28b6a0c0042080016f1f910880a005c628013808077cf00025882600807621000c2881aa093254001e2628c8004c08014e304ae20800235035c002a0e615800a001a958001804813800c208509950001dc80e4be6d7400220801ae3001758803c0440100030242010007e0808aa30003cc802a082baf300096081f20802c57009c8480aacdc708005e01ddcc005a08b6d17000018802a1209fc002601d4c800300801f4b00ed0880360819ee5000acc801c1044b4002408009d902e3bc804a1447a80088080088393b2f880366cef3403a2080fb8f0003d8804208001c927c9cc807408002ab0393c4801c1a369400080801e95001d9c8012a9e92000040801ec508f3e8805606264400420800be10fb258801e08214550006ec804e2253700028080380b007ec080bc0530980016,
  0x80194901183c801e0802e5b002dc8803c08014b70011308048c726a000de0800a8b00aa6c825e42a108001c0804b77005010801a06929c004c0804fcf0006548072100000bc0e88080440809e170065a8801e0802b4f00172c80124620f80012758b94001008116590002dc802cac8e3c0022045a08006c0804061006ae08026080a0bd000344806a291b40005008009550018e083340805c510083e88140080160f023bd8803608073c901b03480340500dc004454251c0016080a4ef005370804808000ef08001010f8e2100ec0249e8024a0801c4504dbbc809c0800b2d0963fc80540a77e3b00000c804a293e40004608023ad0025ec802a0800b8d2176e0800e080dae700061480543008d400040d473c00080800cb900b3ec807c0861cd50001448072c0e7780054080062303330080620510a4000c09d78c000604f1f8005a080005904a08480720800e3b09548080601cc7c0005e,
  0x8001df00a5f0805a08002770c7fec8014ad5f0c00340800dfd13d664806c66e52c00780809527009dbc808c902cfc0036b8eaa00018076a900040080bd590008108012599ebc005c36143c0064027aa400660800dab25b9c0810e08fd2403e6080160902f8b8804208029a107453c81080800469004b1c80160800a6f059a78803632af84005008000ad080057702d73d0066080023901dec0800a5bfbe4006c08001f3063f6c802a0800065061f80803067b5a00066081e4eb0009248020080142f04f61c80100801c19001314803690db78005c9f2cf001c80808d5b0010408102059e04006001db34003a080ca01001c6880060fa9d400027a1598002266d43400188bcb9c0090052014001e158e38000608037c905432480aed2f54000d8d217d00390081984f000870802a080a279000e04800c0809ff500876c80800da4ec0030,
  0x828bc1000b44800c080ab0700bfec805408003555f7d7c802a086265d000050804008041bf0004508036080028331c7f4801808001c901f07480420330f0005408000ef080023304cd5901fe08400a90000e4829c7aa79c00d008004ffb9b92c804a1292c00096060154003008000fb0d5b74801209096b7000010800a7fba2c001e080089f031bc08002185d44002208004bd005628801e08019a908cd3c813e03684002280c1350006215965c00600800a7b0329b480102f81640026349a800016239bd4003804d9cc000a080017ba0eab0801208006df04a85c801a08014a1021a18802819fd28002607bacc00126a4bb8005409c6a4d000010837e080092300da6c807e09cdb800a0080031308006a30088f9001a0d8694014408032ed00142c800a0c196800420803d3f018ccc801e02659800181b8568002c01ad40006a080007f08a23480066f25200078,
  0x82e0390000548168bb578c00301c78bc021e080023909ccb080ba080074b008b24800418933c000e9b7ce8006a08068ef01bf3c80a8080c94100063c82600a213401c6080800b00118880aa08002e312a504802201fad0000c10eac800145c459000940946980006b5293c000693657000080cd3400054023308003c02de20000c08009710074c880220800043042ef4801a01ca50006c08001e70094a8801c08001370601808090080215b00bca0804203096c019808004a3006d4480fe020b3001600f54f000ce039a94008a25a0c0005a1a35f4008e1a9af0003008e1d000381c64e000120800dc914c63c8046090b7000440807d59000c08803601b4340094080610900081c8156023808009208082b5001c848036080a8b50043d8801e0801de100f7c4805a082bd6b0007488004c85f20000e,
  0x22d6e8003208000c7015acc80a808117d10031cc82ca0800e7500466080120980c9d000014804608000e3aa86b080320800be90bbea4801608001250a3ce0801a0800d2b00179c802e0800a1f051c9080680a4f8000041f7658002a02ac0c00d808111bf0030fc802c01c7a40010080009708003f104833d00840198b400480800b23015e1c8026acfad8004c28ae8000487fedb0002a08086a500089480fcab2db4007208054df01f740802ab6c394002608b971100002080420e7d1c0030087121b00007c824a0802da9004ae880d20808b5d011a0c81e003792c019e0808b09000dc8802608031ff070b5c807019398c008c0805a290013648066080078b0563a8807e08007eb792c64801201f3780096229c9400060561a00076087e43f000024810ea24c3800560806ef9004594801e533e7000180e168000160800c914a6ae480302d3b9400080803ee10008fc8004,
  0xc416c0018255cac001e080028708262880540b26d000164325c4003208006c5005320804808009ad037c70801008009fd00711084d0080a7d70081b0805e03cc3c003801f9dc000c0800a1f1cab0c8076080006508001fd2300a1005408004430036a8809c080002b08ac00808617b19c01a408002f50107ec801e080316d0038b0803a08006172e75a4804e0800119196fe08032661da40004022e540008080d5b50083848010080266f00f0fc8068083226d0002b4800c059d04000a080066580eae8811408002a1704d6080cc0802bfd0382c8800808013df00707880101eb1180078080029508002e3028909001a08021dd003e24800408246a9000e34803208011c506b2b8804208195a300050c807c09fd5c0158080856f00020c836608001911d0ed080fa080236b00b724801a0809241000cc8800a0802f45000aa4800c25c524006c080098900318c80022e81a0002a21d63c00700800623053a9c802408005fb05b2fc801e,
  0x80385f000bf8800c0800065080038f097901001c095036100001880980800125011b48806c0800175027040806608012310019b480040c3a2c009c0802897054024800c08282d9000d8c802a3c514802d60800a7f00632483960812175000f30801408006cd08f94880105c5cf8002618dbc400120802527002a5880ca77769c00320856d5f000040801e03d88c001c081821500012c807829f874003e7b0220002408fc12b000038806608013eb01471c802a080048b28b4b8802a0b8fec1000004800608003cb02ef1880160860f2b000084801e0801f91001cb080442f6318005201df3400aa13d410000c0804e5f00479880e2359c4c01524c2d1000c0bb495002340801af311b64881c8080103902fa58803a08003d7054f54801810000292337cc804e080cedd00043880362d0f5400300800de744e2b480800c3eec00700ddafc01380b964c009e080061fbc6fe0804ca423c80002,
  0x80ffdc003802428c0088023e74003c080152904effc800e08000fb08001cf0293490010082033500016880441f87a00040102ea0003c08000b5080059501d3e90062080003b080019108f85500586054fc037e080012500f678800808376790000c880223b844c00120768c0007a2f04bc00122c6318003401aac000240eb0c800f20800233122b6480844553cc020e080fc79004830806e63f22c00ae2e6d38001cc02580000c08003b9005328800e298d5400520800347090948808401c860008c0d5a78003c4d9c5000e808003b360ccc0842ec3b68400ee0802c0f09bdd880421f2b94003c23e20c002c0846957000274801008069c100bab4805008043270012f48018b1143c004c078ad4000211a87801060835f9f00080480b608133e7000890800408053e9030858801a08022bd01335480a0860c1c0006521e080008,
  0x85a5ef00011080549c34b80010080010f06304880aa085d215000034839602a3b8001c08202930013b080c008008213e505080060800d0f630a44802c03ff7c0010656ab400420800641005ec8801a0803ebd010a54806c08006f1b6252c80b80d00ec00aa0bff0800d808302030000888204080007f046b8080f00801c13001ee0805435361800240f71b000580381000008157b10007c080bc770035b8800e080094d13231480d608002e703123080060800c2529da5c807e080038b08005d1008d7901940800e4b017e008096411454008215b4f00018020520003c03ad8800a203144c001e0cb5080018081402f003978802c6f97a000460810cff00018c8006081df990006d880d80282d800a869b1480078075bb8006c025bc00072080566b0010d4800e4358c000180801d7506a850839008000a701a470814e08005515623d480020830a63000230803a,
  0x800e9b007eb8803608037df01447c801c0802e0103945c803e01eab80036048664002a08000890ba47880820efed4001808000a7080025f045565001208002ab206d6080420ff0e4003e0254e00034088a2800de08004d500b4cc8134067f7c01b40800e350071f480320b30480070089a5130000788014080021d019640800a096654004e08c8c9f000030804209ba9df00000c80ba90454800bc081b6a3000fe081740802653081bc882e621480c008a080106900a2a88054080c6dd00021080081ca5a0000c086eb80012094938900001c800644f75800f44eaad0005a07c74c01e808015370497148018834074004e155c60005202ccdc0008075c04003c0bf25010000048024632c24001008011ab00321c80541b10740036afb6d800480801609004188805a0801bef0e9e7480d20815d130024f0808a64b8ac00aa865328000c,
  0x28040001c08008cb01eca8804808006796124c880080802e6f00a52880ee0800ae50043ec802c13b56c000a087360003001eb400018080001f08000470795310042080283d007fbc80a2050928001a0852ab10000a4814407e05c004e56f3b000f00677f0002a256544001c08050b700396c80720647a0009e0800107113d4480940807489000ec4809008004eb350d24810a080002508005cf0f6f6900f46bc0a00090278a000036c91a4c000c0acfec01b20800b5706338880d8080012535a298804e02bbf4002e137cd0004a0fecd40010050de400180802d3b0131c4808a0444a800840809af3000d5080380832cb1000400804608000ef028f5c801801d49c0024080e339004cbc8032080b705002d08829802ef08002602275400521a81b800780801d53001d5880da08002412fc09c81b67ceff8000a09e330d00000c802a080002908000e50816010014,
  0x8001b108002a1046de9003e08000ef08001cf02f8e5008808037a9002514803e0a00f000dc08000531074a880260803d37009b448016080026516c1a0800c080013d0343f8801e080981500d9d480069f9d80008408015c500f70880320800199080024b03c67d00b408009f511191c8040044c1c000e01bbf0004008052ff0005d0811008029e9097b5081bc0800d2d0134a881c6ae1b2400967be4c00116080179b003854822ed897880004084e70006008003ad1720b0800c080cd1f00025880127635b4002c17707c001c0805a4d000294803e927118003408023950015c0807808691970001508036080443f0011ac8024057d74003c80142c000608013af01cbd8806c08014cb003cc0801a0802029001ffc8096080565f007ca080240800be11de2c880b8088aa2100004880741381c00148036a50062c083dae1000538801801f5c80030080d93900476880520800049080026908c70d0020080c88d0006ac80100c54cc0002,
  0x86de1300015c801208007b501b4f88042080156512c69c8072080819b014ca08042080055d6b577c805a8a1ae800060800035080025904cf8d003c080a8c100033c80420398a0002008051230008e0801c1867f8001848286800240805a6702805080182e038000565d389c002212eb50007808008530743a08006586164001e08003710136c8800c0808281000840803e080e22d00025c800408007514e1b6c8078080b4430006e480680800eb7483cdc802a0857de7000098801c0803af3002190801206336c00200801b3101ae9c806604fb4000100800815003de080120800647005094800e080002b71bb208064096e2800661df61c0036080094d0046e0801805e590001245702c0080080605f00049480240dc61c01c20808e730004c081c20803ae1016474805e080955700138080c008000890915008242080a8c700385c80ea0800503044c9880286178680104080092b0ac9708010146910000c,
  0x839e6b000258801402e6d0005809cd80008c0800833158f48805a0833c9b00043c81a413ec2c005a08001511f8e6881ba0b924401a4080e005002724800e13b520004608009f5491a3c8030078b94000c0800fd1005814805a08009a30560e8800e0b7caab000004802e080bd8f004ef080140920d8001201d21c006a1247d000200df43000040563e8008c08000b34057d0800ac535a40062810a1800fa08000b31c8a8c835c08006531937d4805208010fd07318880122a0ce400081230a4000a08074a70099c0802012f680004808b570004e04147c028808003c7090d1c81c2037b400028134d900002bc6644000c0814ecf0001dc802e0801b23002d78800c09b7600002080007f0291ec80100800a490cdf8c803e051740007e0a5e14002806297c031ab339c002880a0550001618156c000c,
  0x3f1960000a08009ad197c7c8002d93438002a080e42b001fc4804c30272400060842143000450809e02611c00ca335c4001e608003f1042fcc813e02a7f80002080035b020a44801208001a54b4090801608008833aa64c802c20b72c005408006075c2a0c802e10005570e695881da0a72e3100000c82782574340036b58968009c0800f0d001b8080180801b7304081080220800083135e7c802008027af00948480180801a030034f4804e08003b9032c0080488ccb9000280819c370002a0801a084f84d0000dc80280800599002db480200801aa713256c8042126f980042029cec015c08005ad00a28c81180801349041db4800634cb60008617ad3400dc06438c00b459576401be082dbe10001e8807e9bd90400100800e090e838c801e0800329d89d20803cb5c54802a20804c150044a4801c051e0400501b9b24000a62e998002a08003d7358bb48006,
  0x80013700d020808402ed28003c131b20003808074b90047f080162ec14c0054a1ea4c00080628840010403e3c0014ae5a340022c135c00002281b04008acd6cd8000c08016d9003310805e06f24c000c08024bb000ce48012080013d00e11880200801e25083e28804e0800641007afc804801976c00820800a930227b8802a088f9a700006c80260800e4b0149388018080ba8013e08006fd003f74804e081e0cb0008c0834c0803533012498801408016e10fc500809c0801ec100138880540239e001320800f4300b0cc813002ffdc01ac3e5a1400100800b5700f6e48072080003d080024b152401001a0c9405700000480420b331c100000880100802479043e18802a08000c508000df048c85003053a35400300800053080017f2a1bcd00326e9b300082080029506cb948096080033b05cb80806809bde8b00001083220950dc01e602b3e0000808006530023b0806608010f30134d48012,
  0x8003b3064f3c814a01ee60002a083d24900055c802a06be28002e0801ab1000d5c8018080358d03b15480140800aa9005a1c80760800c0700abd88098080074508008ad002bb900c42b962000023eec9c013c080015d030e04807a08000e335d4f08082080066500b07c807a0801efd00290880160801a050127bc8062081b8db001d0880820433440048081230b00051c808a0e97600320093accf0000208292080348102cb8c80180801ec7004404800e08f53c300001080600321700024080374903ad68805a52f10c001c08192130001ec80242174dc00240800be1036f24806e08000fb012430804055ac700018080007f08e920801a08001cd00b63c80a00323040056081939700028080ac08877ab000048802a041e14001208005e701e99080620e5a74001c8ce5cc00e001cc94006c0800e27012944800a094db80014080864100f32080b40808cc500f11880120806673007e8c80e208001c908003730083110678,
  0xe8ba0004208010793341a4801626d9300074080017508003cb0136d900460801357001e84805a0800b8d3de5e88006094d3eb00000c805a0800edb55f338805a2b5c9c0090393bc4003859972c001c0800a99015984806c08000ef1dc0f48026080020901a7c88060019fb8003008038cf0083d881c245751c01c0044afc00361379b8003008839800b608225eb00074c80dc5f5c140240080001d17037c804a0bb88000220802419066a5c803c080044304aab4801e080ab07000d38805624d00c001e080228703f5e080240800977002cd880720801273001abc805e1d0b6801ce080392500198c80081647bc002a072d5800180801d710d9b68801001cdb8002c0805aa30141508042099f02700001480b875ec1c00180803a130217d4800e0800e5900491080c001baf00012080460300667c80b405ee64008e08075a7011c2880c27bf2d402d0c07c340048,
  0x82d667000380801e08030e500d0f4808808006f70023f4801e0800d8d008fb880260901cc0016023880001a0800cf70450c48028080068501bfe4800c1025c400600c66e400b0061f0c017201f3e0056408000f10368b880182d33a8004a4841fc00be08001b70d8c18802408030a9008670803e0803a1500247c801208005ad00d0908028083e8750002a0804a075afc0006080aee500760080460800c310027848054021b34004201bf18005008064f101e478809a01af1c009801b33400100800a31143124800e024fc800429c6364003c08004fd006824801c09d794003608000830800101244699001408250d90002c08012b52ebc0192039da8001202211401804918c403f008007cd23e8d4808a080015d070ee0800421ac68002c0a6d8000a008001b100bac0803c3006780024080059f16c6808024080026501c458800c080570b00c0608020,
  0x5bbfd4000408103cd0007748024080002f0f42fc800634a670005a0800c0b0017ac8032101a0800360813b11002d94833c09b1c403ea063dc0001c080092b00202880ec08002bd080063d00835100a008001fd0459f0802a3e0904000e98db80006a11be6c000e54cbb000120caf0c0024156ed40034080083f008214805a08003058f87e8800212c83c0064d4c334000c02856c006808f24c007c0900d530000248078081ad89001d94801208000f102131880120802fcf07a52c803208b3c000700fa320008a080035fbf354480140801b5915e344804c49c5fc005003982402fe08000df080020b114f910188715ba0052008270bb000060801a08171bb000d0c804601ad6000120803e650019ec80141c80c4002224303000780800c610158a0801403a73800240835e630000d080060803ec3000b9c803a08000530f3630801e08577c001a,
  0x45c3c8000c284f6000180800bcf025690800609cf2c000c034834007e0715300016020904004e0900a800540434a0032a0829a710009b481aa4c5af800320b529400ac08046c006c080021d03defc80240ac9bc0032035198005a0785bc000608009ad00ea38801ed1d094000c0802afb00a25c803a0800241122af0807808030a30012c0828204e3fc00380808dcb007c3c802808008e113cb0c802c08001d312f74c801606520800240800097080061f029a91000c0d7418001a020cd4001808024d900079c80060801a2d000a88809a09905400020807f8d0004308018080151100b74080040800f0700ca3880500800dd5287ca8800c0fbc80005a08020c5009544816682ec00012805e390002a0800b11086a74806c0429bc0006081467b000308803a121884004e077268000e02102c007608001c1080023b02cee1007a,
  0x80004f08000f134b841000cbfa4f80002957a24006a084c1ff0002d08078037aa000545acee800500800e3b0c5bd8805e4e882c0032080f87b0032a8800448e850003e082f4290002b4801c05ba940080080448300085c802a08007f7349b3881ec0800ac1021790811208c364001a08015b500d2e8804c080520900456080440800d3f004148804008260990000d8802609a88d90000148108035f8c02700800d81002ad4802202ad08000c49c680001808020a1003f308098080826100122080040cae78003807910800a80920af300003880903ac1d8006a08134350005ac805608035170189f880d655aa9c02fa080040988b648803c0754e0002a101b8c005a75175800da0800e95014bf480040806079001b9c800e4ed84000420bc9fc00fa095eb0d000018801408003d1009320801808000c5bfee50802a11397400b20807fcd0066d882b209fb1c006e,
  0x955c350000188020049a48005e080003b0aec3c803001e1bc00060d28a000840811519000168803c08340930001e080e04f36600054914fc8010e032bfc01c80bab6d90000048030068d34000a100002b7354c8800c05814000ec0462f80034042c00001e07683c0044689584002808009ef00a014803008293a500096c803213ee18008e080081500846c81acbe449400b408003b3568b4c8034085dc010001a4835c080017f080033d02074d0076080618b0015c0804a278e3401600819bbf0000cc80684729dc0048c7270c001e37c5d0001840a12000042802180072082b53b00071480ba0720c000060a872c00240801d5d18261c804aae2b7800c66258c4008208e0671000018804808070190002e880723fbb2c000c080013904b6cc80680e3494003c0800db7589d24809c4315fc045008009f5039014802e,
  0x813b2b0014c480320800de50144808042c92bc400a0080023b22dc4c800808135230001dc802808bf44002a273288009002cdd8004a06d0cc005a6ab6a000160cafbc000808295430000c4812c8fa7fc00e81d16cc000c0492e400920800d136c1d00805276ae4402162e6d1001a008000b5c15890812c04413800340851625000210804808018c71336e0802c0800c310510e8800c08000c7706bb0802a2351e40076068b50000808003c7003a608016080127100f5dc802a249ba000660818b290006b48012512d300020081104100035080640c733800e623c6ec0088080004908001190df05d00624e1bb8002a038a2c00f008ffaf900001480eaae7dc0008208054f7000f24808c0b9579d00000480ee08174d1001c0881b054ee38035cb94bb00012027c1c00a808039cd00d354801608a48c700003080060800e3b10b8c4801e,
  0xcb44580010035ef8006608135d70001ec807a03f0380010b90c58007808008a50724988018169bd8002408002573cc120802a01c86c007a080069d11beb8801833c298002a6cbbdc00163435d80060080fb8002a710cdc00aa08001cd0800455008c0101440852979000098826805de580306081415500081c8030c07b24001e0800af3002a00805607841c000408002650451448038080132721193c804608022a303c1b0803c29a678007a02eb44014a08005a7005e10806cd120d8002a07790c0058080004f0fd014801e024af800380800dfd005b7880720831a3900034c804c080616f001c148014080328d000c04803a0802bbd000cf0803808031ed05b4c0800c0804f2d000a7880400804561001788807408019310008c0805e490a7c0080080144d0011cc84e4070a4c005008052b1022fe4808a06f448002e08008f501c9a4800c08001a3015d748018,
  0x2e6f40005a0807ded006e6c81261fae400024080aa17005918804c080163902f460800808072f500029080580800dff0054608012080e2870000fc803c0a23fc00aa080fe5700403080a608015f701b18c82ae768248003a8bde440092080153d05e3f0803008007d365cab080240823b8d0001488040027228003202e3b400a00f4ddc018c8ffd6c005608020270009e080e402bcd802bc08013d50797a080262853ac0028080018d08001cd040d1d001e0826dd9000078803053faa800140867763000040806603fbec00ae06b948000a0800eb944df8480968620380006026b740080080f7810001ac802a21a4f803240801813011bd0804e2b0a6c008804cca4002a08005515fb770806205330c0016443f4000725e13f400ae08001a3049b0080b60844c1500049c80400801e01040cec8152bb397002d608312ad00020c80780800f4d13f3348006,
  0x8037a300166c803c0804ee900ba04817a1fd168000a1f73340048041c94004411ffa4000408008a50035dc8002a5fe300076080156b03afec8024178e0c012e0800125338b00824408004810153d8800c0803e41032160800c08312c50000d880322c1f34009c09f96a300001480540cc9471000004833a0645f00002cb58ec0052659448001408001eb019c4080063765a4011208000890207f080320800b2d01237480b8080011503369c802c3994f4002401b554000a7deea8002a08148af0033cc8014080ab710023b48028080047f471864807a0800301026438809408003f5886da0811c082f32f00027880d23969f4004c14d87c003e01d4d0001609c134b00000c80420f8e800090082a749000c60806c60c94800f801b5f8007c150d200300081174f0025e080600800b5d002fa08014856478002a0698fc00040c5b2c000e,
  0x19ca400240800071080013303438d00500804b85005adc800a082354f0011d080020b4f7c003c080ddfb000acc804e0801b73003d18805808297290005588038080098f12ee28808a040714003c1e4304000a0da148004808003cb1f0e48802603b7d400c402805c00540800c5b001a3480060800097080015102574100b00808911001ee0810c0800af10122b880e40800e71473100806e087ee890001548118080071f007a1c82dc085704007408002e705b67c8066bb9748001e0315c4001801bed40022082de1b0001388072080281300075c818208010f30098b08006ae583c00460801ca50007c8801a08137530013c480160800265062088801a08133bb00397c804c080152b084dbc8072080033d8597b8800e080038f025acc80422507f8000c26fb10007843c7e000460818f2500012c8104082387b000a64800c08016b5006e84844808003711650cc80249cbb2c005038e9b40006080035b3c39d0801e,
  0x8001b7080033b020ad100360ba9cd5000004803c8ca92c001c080189d040f8c800c0800b5d003c0c80180234fc00ba08a7f590000a880a406ac9000ba02c8cc02e86049cc020e3b04f0002c080e1cb0001a880100800067371628803c2d03000042080b4b50004ec806e080037303d220823208000c5080049d04368d008a852e88001402a800008a21c754002a03d47800587e13f80014584ec000360827b3300014c80060802d89020728800c04b9b000520d4d0c002a080b4bf00136880064143e4004470b17c000c080007135094484ba08000ef11389880122562cc000e081884100062880be08000b50a230c802a0800b1b1d338880080802333001a38800c9c2d20000408083e70001f8803e543f940082082c875000078800e0237ec000a090264d000048804e08e4a3f00005480bc16a7ec001806634c009ca731f4000c069b9c0034,
  0x8000a785da60801808003770185708024081d15b0004988074080009d08000ef0168410036081123900016480040dd51400d2071d7800d2080cef5000b348458084b2bf00010c804e039e48000c0802635002de0800a08001d30f930c809e0801e8f004db08028080011908005990178810048080a4ed00081080081c87600010080136d002f40803c0800bdd05d1f8806e080060700307c80a2080030501e39880b808010af006678803253cc2c00223c10b00020081008d001a90803c080023908002a100f029001c023ca0016a095704007c0800b650114e482ac0e50d4005a033078009808019510168288046039c24006c0800c9179ec3c80024dce70003c080127d0087c8801208001c9036b4480ba0bf920004204bcbc007808002f5c1af0c8094080883d000a5c80140badf400160800eb95376908002080076d03553c80660803ebf017c20804e0f6274002e09a29c700001881c808004ff6d456880567ae4b4001e,
  0xc2c5801d608013bb0fd57c80c0087763b00008c802808003130c8e74804808003ad0100448006b89cb00060349dd0000608014d5067854801e42e7a80078080143b000ca880180800dd300de1880080800a212fb83880460a98b0100000c80243421ec0098080251900418c80d608fef03000048809004480800560cab7c016e080003d03c6e08022080249b1038848030086ce0f0001bc80b0080ea2f004bd4806a080020b053b68801408220af000c20801c04b0a800140801039001fc0801008021af00372080060809c4d002484805401bad400e008018ad26623c825e083a8530001f081aa8e0e1400e4080247d004d24815c0801e01003a34804e0800755271480801622b1a40030080759d0028ec8024047c7c0042080115f002c88802042d2c8009407e540005a063dbc001408016130067fc815408004bd859f44801e0366000030,
]

theorem S0 : RSFrame.seg 52065270000000 52065270998056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400054140145014055150410105504415104541141514104044155554045055455545515515505155514555555514554555555514515555554555515514155554515515555514555555554555555555554555555554554554515555555555555554515555555555555555555555554555555555554555555555515555555555555555555555514555555514555555515555555514555555555554515555555555555555555555555555555555515555555555555555555555555555555515555555515555515515555555555554555555555555555555555555555555554555554555555555555555515555554555555555555555555555555555555555515555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065269991808 0x0 D0 8033 = true := by decide +kernel

theorem F : RSFrame.finOK 52065270000000 52065271000000 52065270998056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410504104400054140145014055150410105504415104541141514104044155554045055455545515515505155514555555514554555555514515555554555515514155554515515555514555555554555555555554555555554554554515555555555555554515555555555555555555555554555555555554555555555515555555555555555555555514555555514555555515555555514555555555554515555555555555555555555555555555555515555555555555555555555555555555515555555515555515515555555555554555555555555555555555555555555554555554555555555555555515555554555555555555555555555555555555555515555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065270 * 1000000 ≤ n → n < 52065271 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065270000000 52065269991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065270 <= b) (hhi : b < 52065271) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065270 52065271 RSData.cov b hb hlo hhi
