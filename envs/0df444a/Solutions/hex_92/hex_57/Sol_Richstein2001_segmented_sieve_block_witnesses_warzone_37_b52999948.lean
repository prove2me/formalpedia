-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999948
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:37.576477+00:00
-- url     : https://prove2.me/submissions/cc381997-8914-4501-be31-238d79e8ee3f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999948. Every even n in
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
  0x80031d017514805608010bb00aa808028762bd00038080e53f002bc0801813b1f0000608003d1017e94807204a4a0008a09580cb000034812408052eb0006e480300800239009f6c8008080692901ab1c8018080028d080038f00c91d004692c4d8000808002ef0e42a8801c0801931002c108008032bc000100800f95049fe0807254cf3c001a06f69804480821d15000078841c4bbe40002a8ef3f400cc0809031000d04802253e89000320804eb3000fa4800a4e3c7800060807f15000414800208e9b8002a3dfb7400102120c4000c08000c51c7d848008302c9c001e23e3f000ca08008337daf3c80200803437007b048016089f100038080021d00794080220664440056080044f00b270801e48d154007608012df005328807e0807ba901362c809e1936f0000a0819955000204810e08018350093c08032085bd3f00002c80a801b63400160801a890973e09634,
  0x1a4ac001e0803611000970803601a7f40016080391d000bb8804e18fe94002a08000a7080021d08f4a900144e7fa0001208013190111a48060579f640064083a7b70000cc802408608b300003c802a080d4e10002e8803c08001a530636082bec36e4c064408198af00052c800a02c9280060082bd3f0004c8800e0810ba900031c80347d34e4008a5685f0000c0801591017a48801e033edc000e080094900368080ba08022b7137be4801802ab8c008ad71278002a080110b0566a480180808a79002b3c8028080074b0230348018d0527c0020229684005a0800dd30027708022096e65900000c805604aaa0008a060a8400be0800cf1007ef08030aa9f10015c9bd76802dc0805b6700078084740803be30181c880300d9b18006e181de4000c08016bd004cf4804025cddc00084d476c000c080139d0090948006506b300040080a1b700b5508072,
  0x93930c000608005db008028802c4d17c000a60801093002f6480aa08eea0001c0801b59002c2880240800d1303d620800c0803571007878802c08002f500f770802202dbac002402e65c0012133b0000209ff2c00006080025700878c803a08000a71a10c080ba10977c0008080020900c22c86e808002810655a4806c046ca4004804a57400b4080273500495c800e02ec000004080539f001a8880b06669e800242e0a900070080665b00057080143206f8003408009fd017a60802649955c001205893000400800aab03f3f0803c09e3995000018805a03264c00120d572000020650b4007e08010e752b7a0805e080031d59334c806207b5e001a2083f67100003c85de027c20004802fcf0003c0a8c5800060615940036080755f0003e0807601e27c003c0f8dfc000604629000840833b23000168800e,
  0x8065a5000d9880442750c000460804e9b022c14829421723c00fc205cec003008040250023f4806805fbc400b208002570dbd80808a0800a8b01d07c84d408200f50001ec800808004490418548024692fb4002408087850061cc801c08002950800829006535000208003d10d1af88006b1b87c001602ddb000740808f9f0009b8800c08030fb0081b0800c0c9f9800661e6f940018080480100365c80de082bc570000a080be08058550034bc808a08002c5098f10802a08013ff022d9480260800e6b003170801e0802513000734800a0a7e200002085662900008c800a427638000e0801231006b74801e08567850002f080900b49d0006a0803419017b148090a27f5c00a4ab7ab400303d7674003c1ada2400a80803afd0023d482f4c7915402040801bbf05198c81ae080090702d1e08018080e61d0007b080140800f4d0195f8801c08001a308e3b080440800a6f0021e880489d6d48006a,
  0xb64ac00480802a01026bc480d6080010d0226e0835c5e172800d002d28801640801e2b03d640810008000b50273c080063737dc00a80853cc50002dc803c1db404002008128d70001548022080e3d1002e3880b02828c8004e08021c70007dc80884c7d840038080025f15962c80ac20aad400141397a4002a0814aa90026c88024283bb0001e080028100b98c80e8080fca70000fc80200e4874015adb19b002d803c52000600804f6d003260804008002dd080033500ebe1007a080cd4900026c808e01c950000808004b127c2c0800c17d088012008004eb0076e882201189f8005008017d5003788805a033de4004006cedc0048080010106462c801441335400160800761163710800c08016970105a8801a08005ad008e9480d2080682d000a008046462f6c001415c37c003a08005cb007d88800208002a50086ec8018080232900b224801044f3f4001e,
  0x8001f30800359030ebd0054025cdc00180619b400105cda5c00bc08b0c7d00002c80160274080030100008b14aa38800c08021f10050d0802c0233f8005a0ca63c001e048028002808008c30380288078035bf800500824d3f0000e8800c08001b1080020b05cd510034080011bb0ed888012080039705742c80a40780ac004205bdd80028226de8001404c7c000ae0810b610042ac80640800f2900723c80ce0253000058080900d0076b08192100007f33e0dc86c0080336b0007d480063305a0004a036a640018322cb400940c8ba4002a31ffe000660a51d4000e114938002e08041210017f4800e436000002e08006a3035b148024080017b010a7c80627d7a88000c08001f700cf808030080223900106080ba10919c0022091b90f00004880061d4054003227bab800242de15000125a040c00720801e4901eb488006,
  0x9a2d80038080188f0019288058080477d0030a88018528948013e08101bf002ae480663f98400038d224500010135bd0001e08002ab08002bd03f5dd013a0808dcb000580801699825c006c02b9ec00142784140006a5f778002e9ad54400b4080003b080015107bf850014080087125b91c80780801085003854801c080c20300039c803c0832bc002409c1b9300000c80080802197003d3480a20800293085ee08810080089f131c0080360c44e4006c082e0d900008c807c09db24001208bdc65000060801e0800859002f04801408b87c004c0216e400a4080684d0010fc802e0800175023100802008024dd015a4080407e9840001208041cb00f8948044028154001208ea04d000010800c08f45d9000028803408003fd738e70802609dfd97000014801e0802d9d0011a8802808002bdd84de88012057cb4005601a548004609a82403f808000df2f786c84604981440014,
  0x56c7440018094b8e900002c8006080017508004090161d90024083eb03000190801c02f538002008006fd05ed0880040803e090051308024081fa8700025880a8083b37700004881b00803b890007088032083298900044c807808bd8410000148052063a2000507fec40001c08003b301f8d8805a031704000c270294007a080cfb50046d8802408009a3004600803c0801b37008c78805a0867a40094601d4c007821e6c4020a080006d04567882a27a21bc006a6eb590001208002f500e82c8020080026507914480120e0de80048b949e8007c2c4d80000808042730007f080dc53758800260803c5b0007e48022083ed7700013880249e84a0003c01dbc80002084537f00019c800c93151c005e080051508005ad007dd100501133b002f4080017b03051882b846061800ac0d65c0002a08002a525143c803208115d90008f8800a049a94008698de680088,
  0x8080bd007efc802a32e29000140834f870002f8800408973850000c08012cc093c00980812e47000c148030933724004208010bb0034488018116dc8006c08001390172008066033cdc003c0209d4003c080082702ff2c8046668f88016817ecc80080111db8000a08d364300003c809e0800199227ed8802a080ce51000884800c0894b7d00001c80581cf9bc0054521e2c0036062f28001a09757400f408001df09cfb4821c0480b402de916468001270dcbc009003ca0c002e54df08000c08141af00012080200b1a60002817a09000aa3cff2c0006080035b1c2b90805a080564b00427c8084bfa1fc00e2080ec7b0052508078080039701b0c08192083bb0100012c8020080a42300079c800c0341ec008808496690001a4809007ec5400080982e40028afe96c028a08222830001a083ac02c7a8007a,
  0x2eb5400600a10c4003808193df00238c800a01dad8001808ce8eb00001880307a5f380014084075f00016080d80ad8300034081ef670000788078080006b3341b880540800af30529b0800608042cb01442480620456e0000a12165c00ba0806ddb00ee688006d92a74002a0804ded0140588062080399b00062c8198080f8a100032c817208a3600158080b663003950805808010250f4380807a08035990169b480fc08d2ea500001c802e080006729e2a880081423d8005208004271ef21c80e0080138103eee4806ad651500078080008311c100801208005c91fa544800c080061f080124800c081c9870003b4802a08003b95d9b88800601f554004e081ed3f00021080b41dd7c8003208006415ca8bc808808013d5002d9c80420577b00008038e4000700800ec30010e080080cab10001016a55000360ef7fc012e080017f013ee880340800049080006b083a010272081886b00103483ac,
  0x809b9f007f348064080289f002964803c08005274fc44c80b4081631f002304806c040c8c0044358004007208000e3018b488036da5f9400a6080389903a62080065f88540018080028708002c500dca5003c08688d90000e480320801c8b05885881200801279068ba8800c123a70003a080a8e500a584803e081a11d00034080c60801dd715a5bc8286080e639000b288114081b6a1000c00810277a9e40098091c9ff00001c80a010a7cc00620244d8004ebd74b4001e0743b0000407d8f8001205844c005608009a9003418818a020964029004c37c0016080286104a8f8803208009350c718c800408029750076a4800608020b900a140800e080291100091c80400433a40002080001709b1e0802a2c555c0028080c6910055bc813448ce5c022e0801e4f0bc4c8814a08009a3001f34804208038530014e080fa08bb11500009c80bc0809ded0064e4801222f970000a1a39ac0030,
  0x522258005a0800f950142ec800208010510016f080060834a8d00010480300801a210928dc80280801d7d000e34800cce7174002608099bf000710804601a8bc0074080f75500091480105b971c001e8e81e000a8080025908004cf0066f100f008015910d7250800e0800aab046dec80dc9de5c4006e0d72400076080000b16065c8122045470003c08004a9026db88106080455303c0e4800c080095500767480380802ea50490ac85b20800755011e608004335e680038080021da4bb28805e04ea8c00264c2ca0004e03def4003410ee4c00120649f800ec08000e5118b20810224fde4004808164e7000614802808017f52a8b14804e7a5e6000300801877007440804a3ac7b400040808acd0011f4800c141c84001e6461d0008c08055070355e883fc74af4002aa022a1c002a0801ebb009bb8805a1a441400180800f59001c8c802a08004cd01cb60800e,
  0x800239dc10b88008d53e18004208467470000c480b42f05f4000608030a3018a10801808001d3bb9be0806c0a7338003001bc3800be080496d001284808667e8200022081673f000114803c08004a3005994805609110801f8156ce803429e3cbc004c0801ca500f57c803c0804ab1002b44800c080615b001dc4805c08008a5060b9c80a0080d9f1003dec817c0801c090008ec801c0805c330128048044033c44002807d57400ba035c88004a08448250002a480f40803fbf005fc4807a279a580010080d15700241880180800329005f58801275504c003e0804c4b033bd88042080b3e300431c805804f32c003602f2980042480aec00b63536a80048080015b00e31880e408007ed005aa0803c0802a9d006068841e08c33370000548042a55c58002a05637c00a84a775c01b80808a19000f648078ccc89c001c08017c90192b48068028124000a,
  0x8021c1000ce4807808001cf09b5148078086f4390000b4802c080232f0e928480041599540014080565f02205480240805b010024ec80100800905d8efdc800808009eb01d8ac807e0814b8700065080d2080582d006a0c8300080c181001124800a080189b00a368803c03c7e000b008018d719070080e204e5c400060800de5002a308120080002f080016708799102a0bb28d00110083f06d000350800a53dccc0008c9d6b40004786a5c0038080023b0099ac802a07ba60000c0804ce1000698809c19f3700034049578007a08022750b698c8046c0cd6800a4435e200016081d78500012c80d40814c8d00232483f00fd73c001c080607300669c800208000ad04a830801e0252c4001c08000fb08002e7029cf5006e75d760006008a31ed000020806a0d4f1c0108080004f03722481c808001b1080024102e4dd00a2081dc6b00010880f20800c890020d48076199ae80056080309100049480460800425705d208084,
  0x801ec505be8080c408002d701498880480517c802ba080456103c1cc802208a3a0300003080140817cdd001078801808005030af04880100613f8003c080010d00f5408060080031d159000802a080a28b003564806c08002ef0db9fc80083bcbc4000c0861140076a179c0005668f9a4003609a9b8001846973800522c1594014aaf8cc000b007d96003fc080376100c00880b2080963500429c802a080011b032730804808015bb004fe081be090791100001c80182c0c440048785bc4000408002390bf4cc8072080a40f0079f8801a0808ba900056c802447b84c001008002812355b4805c080033702e53480160800107031818806e08035ef00439c801c08002d7287d0c801a0804505001a30823408029bf001e6881240b5b000102126bf4001a64fe28000408003ad03f24080300f8520005409b040100001884e60805c4b02406c8014080048108219c8090438a0c001c,
  0x802eb709f62880120800b2d0083e480040801b410023c48006424ce00018080737f0006f081c49fa978002e0803f790015cc814c08016af004c9480d042ce1c044c08000b30146cc80360803d430031d0819e08003d7007c7c80ca0801039004b00802c605258001008046df0016f880722b773c0038bde05c00043c0f6c0012080217d002fb88002134d34000608105cd0002a8801856a818004608002f5080067f0090b501f8080129701c7c480f0082b9510002048086639e60017249b51c0012080013956a108805008000613e5508800c06866000060800ceb09530c807e08008830804c8810235054c00a2080015d014930804261ae7c00360801357013be080822ba70c001e08109f70004208012033e4c000808f0ee300001480a008019cf0012fc809653d180049208001f7089ea480900803be305cd84809208024b5002288803001d9180024080103f001010800a02142c006e,
  0x1171340042077f0000820a721402120b27d9d00000880700806f6500070880c208068d1003f048088082542900047481044e3b4403720800b650273b880820802ccf0240b4807eac930800060800fe906504c8044080064d09eb948030080062b65bb5c800408016b500f17480181dccf40042080098500325880c6080159101b2f4804e08003010358e080320821d330001cc80340803a63035cc4800c0dcd94002629c05000482fb36000120e486c002a087b48009c09655000b8080010108001fd054cc104320801ac9001f748302080ed37001b28804208005a7002b7c80ee09d9f77000018808c081b60002a081568b0008248024080058f00ac9480340822f8b0011c4801a4dc27800fa080099b094e24801a08558d7000080805a08053b901108480040a76f4002a080015b16c290801835334000085efa9000420800ab5c24cac8006d5fb20001054b280000c065e680008,
  0x11be98002e080028d05c2d480c801bc340054abd69c002e046ae8002a07d154001e07d6b8003c0800dff048a80804e1b279c00208b27fc001e084c2eb0002f8807c080078d165930822e0800c1100cffc800206659001ae06b57402b2080001708003370ebad100a4084b2bf0000f88022080ef6b004fa4804256a2400054032b980020081c70300083880be3dde2c005608003c70055f0802807e360000808004b1004f90802a0614cc000c3a6864001001f4f4000e2996f800280812a5b0002288038170308005eace53401b00806a690011f48014080015103fb14804e080033b03ef1880c00801387046f4880240800dab003d4080ee08001011c59cc80f208001eb019f00805a080068501061c804608009c700474080200800a3901df80801008003d708003fb007aa1001813a91000a801fc20000201e194006c078d8400840809053001544803c,
  0x8004930090b0830a080562303027c80ec0ef3ec001e080903b001a38804208007733069d4805e08021fb049ed880240591000008082bbc7000790801e0806217004ce480d6097f3a7000018803808fac8000632b8f4000427a29c002ad06290003e0800e4b00145c804e080061712dce8802a167cbc002a07e4d000120800853004124803a08011d119af2880302e48c8001408016b5002a108036025a84000c082b7750001dc804c08033d3000654802a080097106b520808c1e1fe80264022a0002fe080a141001dc480bc5809c401aa0800d3d001e9881d4092a06d000010803a080d6bd003084800c08003e500b1b48026147ff8003a08005a703cb94801e080079d54c258802a0805a5b000384801ed6ec78000c055560001a0392b4000408190cf001614800c09e677300000c801a1b2498003a95fc4c00d224ccc000240fec28001848bf580068,
  0x4b94400c601b328005a04b334010c081371100126c802a08017bf1b4ab88036313be40038d38b3c0046080089b8cf2808002031ff4004208ccd0f0000888028080025118e388802c08000950d46b0802e040c5c0038080018d009c44802208002ef0800a3d004bc101584a90f00244096790900001883800800a63018788802a4ce51400ac0802c77000954804e75ef400012080068501c08c80660abf900044080085d29714880d226cc5c00542d1f1c0016042390005408001c9080031d00a819003c08005ab157f508098080163d017980800c0801c81020c18808808024af01c5d88060042c1800140807c310013d0816607f37400301c4454003c080042713b1a4800c0815b77000114807e082b05d00085880680800fef004a0880282707080032080059967ffc4804208007cd00c3b080400802195006cf0804228d094001e08002d7302c7082e8080052f8a65a08026043a6c00d2,
  0x80e66f0001f080c4080092b522b2880660807c73000774804e08001d30e40c0800c0802e7f0a2a68800c08084e3000210804a08557e300016c8054080143b0e732c805a08025bd00c92080461e27b4033602d79800120800be11d54f480200802681003b5c8006088d3e90000c8801619656c0026891ac0009401cff800141f20b000cc08008e1037318800a08d11400a80bca8400c80824ed500008c847208370000e60cb175d000004800a04f6e0003896caf0002e080061100963c8090080020b080042d006fe500920807759000550805a0804e3703b1dc804e01b2c00004072f1800143e6ff0007e089b1470000ac80528daef0003e035f44004c0800b51019e84800e4cf8400016d076dc001a083f16d0000a081360747fc0410080332b00841c807023ee6c006c0b8ca40026080247f0bbe70801e079094012c080022301bca4802e080b32d0085e08026,
  0x4e8328008a0bbf4400448dffec005a022cd8001008040a300d78880129ba5c40030154794001808012b3162b4c804a028790000c0800af30114b880123f9cd400f604226800280945d8001e01bf9c0012a51de800080817fa5000d48812601af8400dc080009d080015105a5c501d408002b32ae22c8012080006d08d1088032813cc4007001e81c01e63a480801aa17f7240036080011502f118810a0801b2f00586c8006022d08000c08040670004d0804c0540480068034478005a576cbc000c085167300004c8054035e9c0036080043f003838801c08000f17426b080029918dc001c195a8c0008080480b03f014801802f554001208002bd0b4af080780703a0006c06392800425e61740006080e76100629882da08006f10052448018045aa4019418b98402140801fa510d31c804a,
  0x318fc000060801391005b2c803608001cd07c368803c08004c7236190812608000f1080012502d96d01aa7717b000440800a6f4b0bf880300ea30800188ed248000a096af6b000024801a0aac30001eb4643c002a9a684000340828603000a988090704a78005c45d30000460800bf5028dac8018023304021201f2e001f03000c0013808033cb06b8b0801a0e3b7c007215eb28004856a1d8010e080fbb70002ec80a05aeb74000e08038d50041b080100801fd300ce1080260c5cd7b000004804e0808c81002d28801801aeb8001808004c10039988024060d0000300845d1b0002e0800641173c00be0829087000af880f035f26800060c87b4000602166000260822b1f000344819e35d2d8002e080491f00123c83740801c4f0044bc8042037c70000c08008bf0f5348800c085ea0004e082757d00006483ea3b7eb00064,
  0x8054350059c4808008726df00007c80420800a130088f0801259cf44010c05ce2c00863a1438017ac93874000a080b3ed001f20803e4f021c0082933f600042080138b02a42c806c0810e2b000174805c08637d500006480520899aeb000018800c718c50006c0801387015528801208019c70012fc80200805083000d2480940921e401ca0aa56cb000008821c08214cd0001608024080006108001612f60f900f4080006d33ac50802c2aebe801023ef92c0004080325900138c802c1a5e7c001816e7b4007008023bf0cc51c80720669c000489e54d00030080080f05abd0803cae640800b6080031301a374800a128a180090080001311635880062bc6a40014b469dc008e085f3dd0000a881f40803f5f00100081900807dfb0035a08278083297b000110806c08002950109888034191490001a12bd94000408011e717427c8012036f30001a0800fef003d64802e,
  0x800e3b2d751c8016080006b08001f7262f81001e080205f0a851c8002085154b00004081260cece400f608039eb0158988060080863f0001b8801c08010f33babd0803c4d8458002a04815c001e08009ad0064c88096080095500e22c808408028bb000894805608027c5016d688220070e7801f2086e5c00120801c19003f6080020800c07046744801e05ea6000300808f5900ecc0808414ddb8004808003b912cd18806ccb33b00094080066508af78817408002a1029f4082c6080026500c79c81301338240014082a3ef0009d4803608000ef0406c0805408011270106b8802808087a90119e8801a2fe474001e0801777001c5880100802d3b0571388014080394d00cfb08004080c09b004188800e01c7240082080017f00cac881100b38b8005e0800e3500bd8480a21218a8008c0365b00144d725e800e4080016f03c8e0825608004810cb28c8030080ae9d000eac804228c11000bc08001c108001e702336900b2,
  0xb493000ba714ad4014c03d8c4003c0847fed0000dc802a08016f7010058800a080013753b14c806e088ca31000088801609bdb3700000c8068080009707ed0c802a08170d50001b8802a01c97c001c71721c003e0235d0001c02aeb8002ab94744003e082dc8001e080064d15614c805a4ce6f800f60935a6700001482da0800f4f0381a8802a074f6400d20405c0010208031c700218480f0080078b22518c8426bcf1f000120b25fc002605a22000060608a4005a0922cc50000208022306aa400380811ef30007f4801c0809faf000774803808009fd18febc802a0804f9100ec90802a1547cc001608c51530000908056080abdd00134c8016136968004227c864004a0b774000420808225000afc800408008ad037cec818e36a67800cc431a8000d2080037700974c806c0cd7240282080074b49f000817208006b900447c8038,
  0x9d57bc054209520003ae2819b4005e0803167021d38801a080109d011b0c802208116590015f0801e080061707b024800e08020ef00c578801006a848000e08016af191044800ac39048005008625330001588034080028757ef40800c0312d80020080289f0179688024080bab5001360802808001f700c9908012080071f0dd37c80020800eef0013d880a2040a8c00948af804001e080009718d80080508e59e0000c06b5d8000a0aa70d500000c8038315424006608017d5004fd8817e06bb2c03a23d9a88008c080443f000da08082080003d0a473c8020080e9ef000734803a0800eb10016388006097e0c001e08008c304d46080380853c57000070802e0c34ec00aa080448f003e8080ae080c18b004124805a40e710003015cb3002860809b17004224802008000e5253fb48046079068006208005d519b0c480187124d4008e088537f0000a88222080135712dc5c82fa,
  0xf66e4011a08156a9002e50806e35a25c006a01dfa0000205c06c009a03b14800802361c8004c0232b000140ef19800543d5c80003a15f66c00e008001d308001e70acab5003608756fd00002080040cc6a80024080089b0027f080200952900066080787900065c80301b998c005e0801c09000fa880261001b400e8080526d01deec8072256a28002a073014002c08002e777755c80360800125028e70802808001d308220080023e1b9c0258081ca0b001c84848c0801a7d0024d48022411870001808000f123de40805608010910015dc8010083401b00009c81400800115029654805e023778002c04a36000840801169079f58809401a7f0005a080259d002334804202a1c800240840f0009e2991dc001c2c192400840d3b8400320805ae500d1908034080149f1c024880540844d890000c08032a3c3b4016c,
  0x8022630010f8800c082345f0010e080cc08085cd008f88804a077134011408022a30ab6348058080066509f53480063b9c10001a08007ed021d34801c162d2c002a0eedd000e0080008908000e506b811402a6141bc006408102bf002724805407044c002608003e5080044900b5c1001208023bf001aa48004080028d171b34803c95799c009c080025f08009c7005f65001e08723d7000078805a080016f01889481983f486c03203057040162059fc001fe0e93b40084186b5c001202e3b80076080102500a8848036080001d2007c080305a4fe0002408005d5007b78800607dd6c004208002d708003f5005b6900a20800af19814748116bc8d38000a240c84000289ea00004608138b300060c801a09a5400018080125300d0d0803a07a4cc000e0a1c800046085fbc010a02d460008e32c6040042080975b0002408056939574029e14fe6801aa,
  0x80188f001858800602f504008e04317000840800581003b58806c094e3000260803d3f01c5c48024080560f0049f4806a080156b058db88086080172720ee1c800408020b104a7fc802008007c90745048030080292300063480060800257007ef8861603fbac003201d9a8008e0800a93014c7c80060802429000e10803e1646fc007e7a283800180804b6d034658808808000e50fb6e8801ad780dc001c08000492017ec801427330400e408063c10010048046080031d00a0508174193c680008080002f1c95f8803647cbf4003004a39c003a0e8d280014080203302fad08058353fa000200804f750003208016080336b00a194800c27237c006c914d54003e097a48018a080039703c3b4802a0268e00026d3731400724e9d900150080023900cd1083ac08000490939d880ce080040f008924800a04d98800740a8f20006c080031d0278988028,
  0x42fc0007e080085f2b8b4c801e044dd8000e08013d51bb204802e02bd1000080821049000100803c0813b290025e880660803e3305b64c804e080003d08001252380a1002a09b968300001c802808013491d8ca4809c08002e7008b7481ca048a9000a003dfb0004a0bfaec003005968c008e1ea0e00132099e67f00000c80aa0800d3d02d36880dc0d1af002360a333c000a9b35b0003c29b3980024080055d017250802008004a3003a3080840806cf50006e881301d4df800608934780050916e3800243b16e0000a080193100d3a48020080e819000b9c804e0801b23002710801e02b82c0004080177b01c65c801e028830001a08064ab00148c800c080f92500074c804e0389c801bc096097500001082800759f0004a08083650003a480de4ec14000340913c800c00801f6709214882c402d810001e0807685005574805001a9bc001e,
  0x7a255400208a854c007e08000bf04d918801c08013670275d0802a080149f01b06c80440800119080028d0194550042130450007cc5b4b8005001bc5800249d2e3001026aaec40006080f445002b60801e081681d0016348006c97d3800282cb3f800a808015b503d0c8818e0c63a405200801369021324823c08040db00102480a6080083f2b82e880264d05c4005429166400240903a890000448004186e04000695380800207ff55800163a3bb400560a1ba1d000010809008f79d5000010805a85099c000c5bc30c0030721634002801de14002a0800463083e808090080044f07c3e080244f2a9800080824ddf000088804c0802aeb01869081443e5608000608003fb004a64818608009550017d080681e7400006c086306b000028802a01f60c0028080028d12297c8044073334001e08000ef0175c0857a0800cbb0fcf248006,
  0xa03fbd000014800a13a628003c0800655009f60800c080ae2b001f38805c105fd0000608004430d906c8066083de67000098804259ec24000a0801003230a60801e08007c3352314801e080130701315880d408006530e3f80800c08009d906b7b8816808001b7060a88802a080017f23b4bc800608016e5089af8806408003558969d0805c03ea88002e083758300018c803608004ff272730800c080017b020088806c08029110006008062081c76300152c80d608082bd001b908014080015b060038800a08008efdc638c801a08000e95f0960800a06e7e4002a080026b00b688805a0802f0b0759fc801e047da800600812e470012d881620d58dc01d408008e10183e485166ec8b0005a0cc24c00080800a7f02272c8016080510d0091808012080563f000dd480180802c35001974801a67518800547902d000720805e57000af4807008089ff000ce480ae0940f29000030801e08001f31009d4809208001011661b08004778fc80012,
  0x26927400fe08911dd000068800a0812eb30002ac80622b5a90003c041eb8002a0802653007ab480360757e80036350f4400280800dc904724480260f9f10003a0c6abc004a4361780064080222b01836082f07fb0400622081f06700051c801a198728003c085341900005080280800517d7eb00801e0b40b4003e091678004208003a902197c807e08003f5533bd8801c0818b290021f080c0080f8050006f0801a080296f071944802a0851625000268801208027350e0434801635e12800080801fa51015a88004072d200056435b0c0070080f86f0041ac8024039b7c005a0800de50bbf68808c0800a13003580808e08003fb0e9afc800208003b90122208046080093511d93c800c0800bcb04ce2480ba0a97b800360fccb400320803bd100dbc8801e02cf6c0010054984003c08df3fd00003c827e46a2d8047a459c74001c08005bf08006230064450008,
  0x80079d08008a50027b9010c561ea000560800e2f19c004803c0669340022366858006e03d3e4006c080018500c40480f4298a94000e08001f7398080802e080c8e70016ec829a080003d08000fb1088d103f201eb54001e08008e92f6890801808000a7015620801c2872f8002608c1d7b000014809a08037f3002ec8808608717a10001948040223974006005aaec000608156a70001b0800e08147c7000d6c80649c720c002437638c004a080138b0030b0809014fbd0002a30c4ac02a60bc7700010080013308007c90105310018080049d026dc0801e080a29b002334800c080588d000534805a6c2dd8002408090e9000870804a092856900001c83280ec66400200800923020aec805447276c002208465f7000060800c07b61800360236dc00729900180006082149700156c800615cd2000121088ac006c02e464006c0a373400660800925007440801e,
  0x613b8c0004338a840050096122500002c834253427800c408092750008a081e206d40c00d2062db8000c02c3e0003008000673e170080a20817e3900016c801c0802f05025a1c8036076398005a08006ad2e8bc480301f4a0c00064c28e8000e080d3430001ac806408006d300ad1c80609dcecc0024441b4c0006023a0000c8118190007852c88000a008003a900a140808c08010a344c9388016081f99f000d748030080259f000a8c8066034ef000480d404000360801a6906765c80e008002a101c38480240802e7907eeec803608a322b00002080f606332c02a40845d4300039c823608012370440c080cc2d0d2800100801fe7000708804a031744001c144564000c0806ca10015e480540c5de4001a08171bb000bd8802808002a508003130185290126080085f0ccb0480de0831a2d0000f080687fbc2000420686b4002a0803071000d588048,
  0x807705003ab080380800607148ee081780276f000e40800167029238802a0277a400361e577800560801af3007d3c803628ceb000b808017b3018c60803e375dac00a2047420005a9af5bc00c4ddb074006808014d509b2dc801e0801ec100bb7880600a6d521000008819004759801bc08059bd008f4080b604b1ac003c080d7400044cc83c001408c3f6500003481180800305012144800208019ab001ec88052080094f04e30c80d4487214003053c9cc021c0800989004aa48016145e480146089eca10000dc81600816ec100018c805a08003cb0cb6e8805a08042550057548020031b1c00060800407015158805808000c713b798806e080353b007ccc80220800611008e988012ad3acc004e3bbdb8002405a150001408094b500975880060801ddb001a2c81ce0801e0b055fc0810c238f98002a08034a500087c801a080207d00f86080040806073000c788002,
  0x801c3d005c68828008657370000a8834a0816ed900135480183b938c00241ab1bc001c1db7f4004e0800aab6e10188068080061f0045b88028080092300b6e880140804627000da0801c08012230346f880ba08794ad00005480f208001b1023b90801608089b900c1a4800c06254400420eca18004a100001778a54c803c0802195000d3c804208001f7016aa880f408001af0470d0807e08004c72e19f4802008411c100048480840804e0b00988c801008002652278ec8002086558004208094130040e481080c695c002a01d0c000120f766400b42939a4042008001b7429664801e0261e8000640aa44004e080230b0130d0807008001150a0e908054583a88008408006ad690780800208000e908001a314216d0214042d5c022e080150b1bb8988078391ab8003c0800a7b0017d0807e35e3a4001e08070ed000b5880021d74dc001c0804f8700636c807a87737800180262d800f4,
  0x80489b0005948042080539500dc208006082386d0000e4801808a2c4004a080401b019f70800a0ad0040024081941b000114802408360430000548056036ec000160396e4001ec13ae800f608149a700045c802a7b16c8002606adfc004603fe40009c4e8fe800360e8a7c00500ab97c002208b354f0000188038b518e800542d77e00016082261b0002dc8072397d100084080015b080029303e7d9010e02ba34002c161be4013631b94806a808008db0077b8802a08000ef08003b903663d002611d15800420514f4001e023ae8005a0b2e4c001e02ca08004008177df0019388036080346d00b994801e1876e00020047f60009c081c9e70001b88046080041b0537b480020848eb9000038800a0800551004e54805008000d30843bc800a0809b1d0001b0801e1d6d54002408165b50002c4819ad0877801ce080036d16b0ac811a,
  0x80151f02357081c608011d70052d48002080007f08001df24928100040803c1f009378800604fbb4001e083a11b0000f0804a080025108003a100b23d003a02b518001e080e01700228c8014081dfe10008cc805856df9c00200800751257b6c800c080e2af000cec8064037d4c02060801cc909da18810e0cb5f4003c08012370481cc800a0800277db1a40803c0803cbf01c968800c7b6450003008003132c40f0803809b2a0000a100002f2947ec80de295ef0003c046398004a08386c500031c84f2081ab4f0000a081266d64cc001e6f942800120800d85005edc80160801727013db8804e080191b01ad5480a8093d15300003c801206cb280066080083300ac4480f0080016f023dfc8018392a3c0030081b257000ef480260800c9125e5908064080c577001518801208009437951748032081afe70010a0800a080521f0010448006080195b002dc0809008000ef0368a0806009b760003689325c006e08001fd0085a8809a,
  0x38574000808006a313487c802a0857bbd00008080581b18900026080db91001094800a080017508001b7064171003808000ad04a50080360817fdd00028c80e85a60540044928c0c005408005d121557c800a6b7480005008045ad000920809c57f448000a0d224c007408013870595fc806030659c003a104778000208001bb05b9b4808a40126001923f7b7c02aa2e84c8039e080033d086a64802e0804729040410801e0800065069f2480440800ed500aebc80ac08029e300591c80620595f0000602ee7c00240747bc00043d668c007208025e1000750806ed3e7cc003a08350210001e0801228af4c004803627c00360800abd0204c080508157a0001004830000020248840064060d5c0002468c10005e0801b65005d54803c0d977c000c08e32c300003c801e768798005a080671900927c817c080dd7d00060483f6,
  0x8001cd0c914c802e05fe50000608092ad00030c8026080019100a648804208005652f90bc805a2b6de000be0802a1d003474804e99ad5800c80800c110078088268095162100001880180807dd5016b1881b00800e1d026d4880a40f9e50016c0806a0701f758800c080060d0d956083260c94dc0022081c4bd000390800e080c767001454800408042cb0008c480a208002413e64d880080801e2501f828800c07cd000010080007f146220800e08026b3000f5c801c0802507013cd480600804db30018cc80429270a8000809f757b000008800c19c5e000407a3b20003808077b9004310801038c7f00066080279500152483e008001330116148004878634000e080016108003370128210058093f3004aa080664d000444809c1d3814001208066b9000600802a08002c501665c80a4080ee4f00048480822389e00008417d70004c08009a90d82b8803e1a5e64001e0800119080029304a60100761d628c0018,
  0x1f7d20001027d440006808021f5001af0810c0808867000d68823c08001eb044260804c920fb80102087279d000114821e081a91b0005c881485e7f28015634dd0c00a408799c700011c804c1d5164006e6d6eb00018080ffc7003620800a01eccc003208040f903a3e88006080017b08001cf00e45d002a83d058000c080119b03797080d6080af75009174803e080051b004bc880ca08007eb02580c80f80d0e9400cc104354001226f0d8005a0441ac003462ca6c00f01dafb400380800d8101165c800a08069290017e88050b77e3803f00804bf7030c68816c0800493003810804e0800013080011b153ead005a291c60003e080059f9d2e24815c08238e1000064805e06903000069532ec002008006df08981c806a08019c7042d5080202a6890010e26726c00b4080ab89000d0c802808002cf928f7480125e7e980096066264000eaff4900042,
  0x80038b00c7e0803201a1a4002293e3e8001a029bcc019008185ff0005f480aa0800883109f30812609859c004c0802d610169bc8056396500002e081c54003e0817761001e98800a0fc96c006e083597d0003688034080a379001b90805a0800745003c9c806225f658005a20f6a4000608006df019a688042a3213c001c355644009208e2f800242447b000821fe774006c3e60dc008a080004357cd80806808054e90002b0845008000f108001c9016271019e081b8930007f48016080064d0f71b8804e274fbc002008013453590fc802805f184004208006230d1da880300800125389c8880c01bf648000c08010bb10830080080802e25010810800a051edc0014080b3cb00024481d45d30ec002e0800e5d0014d08036080006d030c9c80140a45e4004608000a706741080b608004cd013d4480c00802d0701d03c8016d3987800180ed3d80074,
  0x82263f0000708048cfbb40002804ae50007eb51db4005a062340001403630803ba0800f5900a23480100801e8900d41c800e10cdf8000408002330800419008e2100660807895001cd4805a0b9fa000362a0834022e228258002008037030753388012080038f01a9fc80960812503001858806a080637d00219c8002829510003066bdd0006424f40801b20801f010042c4805208001df00990081ca08001150322b4812a08211b7000708807804e6d8001446be00003010046000180270d000b2080080f006b1c812208005fb037bb88012c7b21400360319d80010114fd8000208112610053d48072080556f006830804c080402b00ac08800c080008317da80805a0807a0500d3ec802057f34c003c01bf5c006a08003473b754083982d0eb0018a0800bb700500481da08011a54f2af8801408004a304ab608018081ee170015d0801008003c7114c308078,
  0xb2f0cc003a08061ff00b958806e083d86d0000f480240af7cc002a08013eb2321c080c01aac4000a008008050c4080801a22241c003408013f900495c8264455cac00de08007c300a02081d408579230001088014812230002a67ccac0046275310002c829fa8007c612ea000fc0803325016668831208164c30004ec803e3b064800600803a1f0052d880068d4cb40078121b2c0036080c92f0002e08036081ab33000de48012081c27f0005508022131274002c080ac61000344808e5d3f1800f80804783011c088018080ac09001b68807608001eb06f9b480300815eef001e548084080263f0008ac80480800bf501e9b4804403a2640072046fa80268075dc80090080046900634880365b16dc00142ac32c006a080006d0403b0815208ec48f00002c8034081bbb70002c48080080240b000914815002a7fc011427037c018408006c5d99b248032,
  0x800b570087cc80fc5243c4008a080152b07f308814c3e35f0000a08e31400543feafc0038080056504586c807c344b5c000608000df164400802008006f1006ac080700859ced0002a08056727e1400286b1534050427843c0074755bac0034281db4008c436a3c0024069d2400060800edb0013a0800408005032a3138800e08090fd00659c80060814f47000610801815b740001e14f074008a04c31000040bc928004a4ad37c001e08003a926406880d65b4e4403120809efb00790880560800ce3017f2c80060800f6b158290801608007bb276c84808403a6a4004a080130d001448806a685a9400c8021bfc02bc7e993c0062238a78000608017b301990c80220418c8001a027e8c00220800bc35c2fe08048081a86300021081aa082100d0003848018081ffa50003e4801a08322690003e8801e08003d1902b948018,
  0x82f2db0004e88012080bdeb0003a4801e481fa800a8081317b0000c880961cd98c001c080023b01004480562313b800a608017bf001554803009734a100000c80860bd1c000100800529abf120800c13990800c6511aac0002243178005408003356b96f081b40800fb5003318807a7436e4000cd0b214008208010e7000e58818218ac5402da080016f6c20a0811a18c954001e08000c54722308024080e705001f98802c0800a97028b70800a0802773000684804e0776a000aa0811d310000dc812c08000e510fbbc80120811791000590803608031210024dc802a0800c112a1d5080820837793000114800e08f4c3900001080e803732001ac0801ecb0063b88172080283d01bf848182080050b015a608018080a29b002c50800a08011f5023cf4803608009a30337b08030040bf0000208004a30476cc801608000f14a6d60808a0f4c5c0020080c3d3000de480e4080fe0900505c80de0804c8d0023d8809a,
  0x7622c00541767ec003475d3d400080803c6b0037548070399b1c000c080110500165c80448f9abc006401c8cc000c3770dc001e49c770008a0bf7fc00320216380058080247f002958803e82f47400041a1cfc0074081c26500008c807008005db8fe2fc80de0810d530007208030080006b0249c0801a1567f400823ca308008458b60001f208161fb00114c8038025474001208029a1020498803a08003a90286a480362b34580114081663f000780803c080089f0b3bc8809e0802aeb00112c819c08fe11f00003c803620ba8800c2203a4c0024080138b0fe4c481de040320006007d520003e08fb2400120802e33012bc0807e283d8400060801241170c788048080085301c7a8829e0803f5f05da74818c27c72c002008009ef007f94800408054d100042c802608002830994408024080831b0006588006090205f00002c805a,
  0x809257000f788050088f771000028805408001cd7164e08006080772d0019dc80220409b0002c080098500779884c6081b623000e4c800208077ef0161d8806a08058ff0002c4801e080033700e11880180801693000a0880f80809f8007608009ef1c887c8002371e780058080016fc3dd8880427ae25400600803d9d006b9480300805d4f004df480384e9994009608008db08bf5880285a1f08002c0801c1301c850802202c54400260eb5a0000a0f486c00c628374000f208037010005148036080263b00e05080040a7a480020202948003401efc0004208047dd02e32c822a080a553003b78802418a8e000420801aa700197c80280801583039f248078080024108005cb008cf5001a0800da31fd85880c608083330003748052a95fd8001808000c1080011901d29900361624bc00b612c9b0003a53883c0002080020b080032901650900701bc34802cc08000df080011901e98104505a8920002a,
  0xcd35f7000004807202b8100028082ec130001208068080010f70b71081c008000df01c2f08152080166d000ed48024b5d53c00d205e48000d82e9e10000a0802c810005dc819e08004433235808122080254f006c9481020800cc702dda8815608009252485048040073ecc00020e74280058696ca80006080098500957c8074080080f0772f480520801885036b408032080909500023c801c0804043002724806608056e7012f78810e0800d87226d1c80c622227000020848cbb00037c804e08002e709119081f20815c8f00022c829a0800f3108b77880a6080472f0004748002080047f0371c8804c08068110166b08006c6945c001a029db000760293f4004a0800107722e70805802a8a0005a714864000c4209fc000c36095400620802c39011348816e024e8402b803b20c004656b6e000060801df50025448012080c635004890802a082a0250006cc800e08007f7005480822c,
  0x3081c000208225850013f0800a08006110045b480f8082b67f000574802e137850002008014592d7b708082080038f03cdd480ae0801a51002e50802c080406701ca78808808006850a2768807e0b598c00d411f72c015cb3502400ca237a6800f84f8d28001c3a75b0000e032c14002a085a0000426bde9c01c00d1544006e08082810098e0801612bfc4002c08011050160648040080510d025ac4800e0800c890310008058c666f0000e081580500034c80280800fb500d2cc80aa08009070800943001f31002408058df0058e8825c0bcc1003120800a3d0564b4811a1ea3f8006c080083f0e8260800208005a77d450c801e0801c8b030be0801e3e153c00122803c0006c0803af303bdb88046d84764000c08158930003fc805c080733d00110c8028080023b0385148008081d395000b2c803608071f501e2c08058084db0001408059e30273c880060804c0f0011a48024,
  0x80aec500026c800408008db2ada7c800e080205f0083a8802e09cb3400906ecde4005c08039dd00088480ac080353b00248480080802507058e4480b2080122900cb5884fa08018ad00357480fc01c07c003044125c005205d528002403246000140800d2b001888809a080267b00f15c8012220320002a188b44007e08008cb60ab3080446b3b58001008015b5006d98802c080f0e30001d0808e0800097080013d02592d015c04d85c001a5a846800460801c27000d74808008003c702f914801c08001cf06282c801e08037a30042188008084b75700008880841946f0001e080043f08007db0037dd044ab664e000041239d80066080055d00ba3c80363d1820002a41c1fc0102080059f16eb28826c080026509013080102d72f00018080305b006c6080c8085bde90000d0800c082258b0014c8802a080eec9003704803c08089f5005b848096080406d0040c0808a08145130005b4816c1674240030,
  0xa2ee000a00736e00066c42c24001208003730ec1308086080a2f7000fa4803002977404f83f7b4c000608141110026988004080035b00d7408012d2e004006c0801871011544800c051e7c000608005e72e9da0804208002dd08003f5021295019a08014990017f8816c08000291badd080360d22c400f2080585b0007c0800a08043bd03425480748cb34c004e080187716bf58800408aba0002609a63c001c08000610aa46c8048084ca7100003c805016e5cc0030083a29d0005bc8042080ba17000428815a1163f404bc080004307b12c80060769b0009c0b4798002c0807b1d0016c08106080146f005ab4801299f270002a0800dd5020b5c800207b48801860ec5dc0070080373f029d0c809c0800a49dc18ec80aa0804735011bc0804e6e07dc000c081231f001694804e0a2ef0001e05e214005a638e00005a080023902648c8018080167500c41c8030,
  0x811f8900402880840801433027f10801609a6a4003277d1000046ae546c00600e0ebc009808109b700247c800403db2400126d3068002608006172550bc80340ba9840012080001f08001f766cd81003c080a9d90025f880502ec5e80036d367fc0030080ddbf0001e4801c0800da300b25c801e08015110191b88048081057f001458800c08015f70955808012a73ae400429c6f48009005d828000c08005510c7aa0801208009eb001ca480380801c2b013ce4801e7ba8b0003408075b500070880800800167015b3880ca080b6a500030c801428ef4c00d208014cb02dc588040080032b007758804ea061040320080b74700127480e8080312709e18480180801bc50f2f6480d40811d4d0000dc8288080328d05ae2c8078080d3750060ec80340800199093c9c805c0843def0004b4800617e4a8000a07c5fc006e08006fd0657c880100805b97006198803c092df00036080521500168c8002,
  0x8204cb0007b880221f619400560813927001648800a080025900ac74801805a84c004a080aa59007de0802471f6a8001e09b1ec0066080009739cf10800a49a4e400127be71800180976eb5000018800608004550df5cc806e0803fd3000580807c079db801be0449fc0510080066502450c80e40e2d14007e08167cf002ab8805e0800773015954800c080110b00bfac805a080929900b760804e0728f400c60801e8f1512d8801408000bf080017f04ae71004e080e53f0005e480040800935001a4c8026cb5de0000a08002cf005e74802a08008db007db880480790f8004208003ad0f6cfc8012094440007a886e2c001e0889d710000508004b106d8001a0800649004c54802a09dc000028082ce870003308032080094dc4807c801c080030508e7c480a208029d70046b0800808002c5080085d0053c100225959a4001e080084105f4c080068f49540048097e6c006c019f8c049a,
  0x8009a91c1874805a1fc428001e08002590079148030088605d00003c800c189a440030080b791000a8c807a080009703b2f08052080033509998480421892280068561478013e08836890000ec80fc0215ec048c49c2c402be083e879000050804008005b3006510803021de900014058bf800280800b8d00343880140800337080062b005b11006c15cc28001c4e32a0007808004eb011e5080500bae30004008006ad0160b08006034fec00241c3ac40030080221b059e748002213c58004c01c98000e0764cc000040800f4d0015a880542a333000120813f8700012c810208186d9000288800e080251300b294802e0800f6b0011108014080074b1e55a8809a18b84401ca08001010800313013881042c38cfa8007c35d7b0004808005990158a080a40805d47002e88804004a1180002102f2c002413decc00dc0a0c4400c6256cf800b0,
  0x25d0c01183f7b3c00d81e61ec00180800cc7310f5c82cc084da230002848136080080f28cf9882c666347c016202b0a8003408001670918c0805a191e140032024158008206129c003627a8d80026081908b00030480120802881000c08801e0800233009754801e9ab190003a080397d019d64806602dc300104913e580018023ea8001e04186c00240800e8f00148c80161ac4180006058164003e080005305c620801638b254002a0800be102a96080683b2a30004616701c01a60801b25078a288660080060706d4c8803a04c64400ae2159e8004408171df0009e080966a18c4000a3c0720002a2a9e1c0006080006d0800409021fc1004e08009fd04272c8056068b48001e080027700cf7c805808fcc4000808002f5049c64803a07f458000c0813e370000f08008080017502c6e0802e5364e4006c,
  0x1f59340412236e500014081da4d0001b88052080364f001efc80440df80400a80800ce308165c81b0052d8c002a0e3068002810c7e800240800bcb1ba4a080ea084b049000054800c3d074c00060802d1f000e88803e08004ff0831d480100287ac006008119530001d4803004acc4006608018f5000f608158026bf000720802ab900965c802810ffec001429b4d40066084077b0005688004d0710000420e3bec002401f89c008003e744049e02460801f226476c00820817bcf000810803806d460004223416400040630cc003208012fd1b1370804608005f3899e5c801408000e308000e92279ed0088080bec001801c4640008080110b04b82480340801181005b14801215f060001e830e2c001e445ed8001408005a7004480800a080109300867c802a01cba800180816f1b00082880020801ab10030ac806c,
  0x801bd7008760804234d49c01da864ee800e408000fb1a3460821c080427300148882c408008c311d5a082ee080305904b5dc802c0801d690ae224809001f534000c080b93b006e8c801808006551b41cc801809f7dc0066ac8028000c0800e71003a1080100800f470e32508002cc034400d6081e4c100012080120800329021ef480200ef20c0006083df2d000190802208044090024fc802c054214000c0803d4301e94c804e088872d00002081060801e3d00092480a208001330508b080660800bdd78690c8056aa5e38009a08152bf000b6480fe09e72a7000008814e08001e708912482be0b6f700198c1c7a0004402f1e8006408010bb0033908020689530001608000a31071fc800e314428007e0814a2900011c801c0807b01005a6c804408008270adee4801808b4cc0024081a9c000c8bfe4400a206d14800e2100001d0ce9dc800c08008cb53948480c62fe950018e,
  0x80079f00a3f0801808003adc568c080482293f000280801139007e60800e03afe4001608013870064c8802a080011508001b7040825001a13cb70009a475d7c001a0804ed101f168801808083d500146880100800f6700853880749d77d0003a40b1440030080503f000b04801e0804d8d000d208054080008908002091b99d9005a03b6c401043cf5bc00580879dc5000084805a08059890009a880a80801931115c3882f6080078dde201481800802acd047d14807e0512e00232080024b080074b00639d007a080049301f1d8802a08000e905509c801e068a5800720801a870367e4802e08005171c0668804a0802ce100a88c800c78fb5400164feea000120800649007ddc805008004070916cc800a0c6048005c8e78900016080175d0a4634801a5e05b0001cdb67380050198d88000c080023318dd00805a0801b2f02dcbc802a025ee800100800185039318801e9ec754005c08016e500652c8022,
  0x556d400600801afb01968c80682b048405d00f8aac03cc080e131006df4800a08004b132a288801e6e02a400020801a23003f88802e0803bd702bc148014bd1a14000408375e50002048012080a5fb002ce880120345e4001e080048136d7888048080aac5006d98801208002bd047bbc800e0806dc3000238804008085d3001398800e43bd2400ac08058f900033c80900801b5900a89c8032080814300f110800a0ae24c002001f57c002808001c93ec574803220a968012ab506ec00020832a9500005080161e552c00069b5a88005a0800337b0d87c8036abec28002a0801c090868a4803206cfa0006c0803fdd00974880c40831c1f0000c08042080e43b002ed480c80caac9d00000482ee19de7002f2080b71d004764800c0800dfd002cc480a8871d04002a08169870002d08008024fa000423f724c001c06645c006208014b10438a081080801d5d010f108090,
  0x816849000730805a1a174c001806ea040046080c77f003c608006032064001808024050060e4801808007e120c5a480840800c83341e44802a0800955d040e88006a64bbc005cc9babc002a08004a908004cd009581004e03a55c00462b126800e40802605021bd08038059ea0002804e0300006377f1c013a7fd6f003a0c7b810017c0800e3b14f498801c08065110005a080260800e5907112c802e01ea9800187fab38000ca7c1f0023c0306c8006c08001c900e06080d20805111001bbc801c082914008402268c0066068370003208000c55521948042080051b08005c9006989001608006bb0277a4802c0800d8d002e3c806006e17c003a08002ab08003a100dcb100020800f170083a4801c05cdfc0014056c24001008005d10048b4801a08007c313fee8803ad28e74000627b6580024025170002a27c5c4001e0207c0001e,
  0x8207550001d480980800503027a4c805e08023c903216080261f0d3c008a08000c7080025f050f0100d00804e370061e0802a080703900b004801e10fef0000208319e100005c80b20800175080033d05a16900bc0e801003ba7d6d9403d27344e800460800b5707c9d480781b0abc000208002f5c4c2e8800a0801a6b0411e4800608006d31538b8806e08006c50087bc809608002dd052570800ab23fec00060804e1700081080720661140020080048100a21c802208002a1087a98802c0807f31009490807c1ec3d8012c12e400004408434c9000118802208210f1000dbc81325a9c90000c035748001a7a9ddc00a05c159400420800f0d004140801a08199a50002bc80b40800acf02425c803a08dd50017c080b28b0086c8806aa2641400a44e6f1c0046080011b0623d08024080f773000738801e037dc400960804d650052e080320456ac03421ec80800ea0d585c026a,
  0x80093502bd90805e08016d90014c480a438937400460804531000de0805a095166900000c80363e61c000080801aff0089308046028a64002a0853f050003308024043bd800860803eef038a94808a08001af09783884140813915000740816c23c86800060563ac0006081eee30000f0806e08008db0185ec8064b81b2c000c080026b052ca4804208000df430a10800e08007cf0f5aac804c080059501706480c0080cf9d003084800202ae3800dc04f32001e008007737c4ee08056065adc00360806f7900fae8801e080269f000e5c80c008001e700bf5c802e0804d95031830814a080008915ea3c803e0b3720020a08001011de65480ee055170020002e910003010ce500030080020b0163f080580890f2b0000c0806e0207a4000c07f6fc00225cefc8001808005571d06b880480800d0f05c2388002713a1400f6093f680016083c08900029480180956eed00000c8018,
  0x8078bf001f1080221d778c008a0804ab1025968807808002ab0542b8806208064f90013fc8004832d1c003c7a676c0062080327708282081c6081590700072c802c080017500ced480ca0801a2f0b8038806c083490d0005d0812208025310006c4806408066b500024c827808290230000648016563f28007a0811d3b00031c8004a52c34000e667250001c01a1a8001208288c10000fc8048961be4003241078001ba2b197c015608018df1f67a0806810015000520822fb7000834803c2bc17c009605c7d800d4080096b001de0806008006d907a1e080100800e4b178440802408004437c8cd8800e080017b01dc9c8072295688004c1ad960000813eb300204080689900572880ea080a0db00ab44808a083ec1d0000a0802209f2c400f6080101f56f4f0821e08024d900716c800a0801607002460803c0820bab0005e8803e107614001c080a2910048b480420803925028dd08020,
  0x11c8ec03fe15f25000284cec60043e080214100fdd4800c20f7fc006608000431e00c08006362acc0050092edc001e036da8009608006ad01421c802808001070c0684800c080c3a7003e4c8024724974006e130b20004808085d50014f0808e85c4040032080328d000a10804808001b76bf90080100801efd0018608030080018d01818080380801147012a3080042ed65800180803e0f032ad8806608007e12b4e5c807e0d197000261df3cc002e02e4e800ec080595d0093d081a208006076095c4825a030818005a8665dc000408003010107dc80500800d1351f2b480180800db71de38480d60800b5795d06081160261c4008a0800125011f60800401ef18002474dd500006080032b66804c8018080178d0e69048020080314300600480d208000fb06ed7081448e23e8000a08003fd93a70480a408047510026bc8042080bac100173880360b58140096,
  0x53accc000e546928001ec084d400122591a800120b37dc006043f69400780800de5002b948004274f7400147cb2d4004608005154cd29882160351cc003e08084cd000220802e063f9c000c0ca4dc00320800cfb01e4e88028831c4800380802f7d09e9c8807c84aef000ec080017f00948880880603a801ca08f47400b208051a300f0f080120801ba7001aac801a14a8380030db6cc801ec080032b005c6081b4080b21f00034882880802fd101b52880d40800779190a008016080116f002d9c803842f9f4004814a49c00040801d990157bc8024080102515381c802a0802b8d004ad080aa8a67c4000c1a0314004c080195119ca1c802608000c54e5ce0801e1ef464000c16f90400160801525129a20806c0801e2f0071e88098080353300d6a8802809271d5000018800218a0e4005e080079fa6b498805608155e30002248058,
  0x41040002634c54c005408038330009dc80941e8d8402401333ec002493dcec00560816235000730800c0559e8004e04072c001e74fa400012080877f0003f4808e0800e750afc80801208003b9065b74800e110b4000a6080076d9a9cbc8050a37ecc0018267a2400120a190000340802af100298880140800397004df0803a02c9ac02b47169cc012a080095904e0c081b80e155000e808000ad08003010b97010024080021d05bf0880021689ec00d2080062b01027080e808006b903c0c0807a1640d400240800329019c1c80160800e3500874880c60804325005d84808a2ac07800200801c3303c2088004080263500081080420aff8c000217fc980060026c4800cc438a9000060463b4000a03f51000020800f2901e51480460801cb7024ea0800e0937c5300001c806001edac0190205f4403ea080009508001fd0c98d1025e,
  0x80fa9700066c801e13f350006008010b10016b0802c080127d03ae38802a4ee3440058080239500e97c810ac11cc0000a0802c8700ca2c802005e22c005e087733900003080242c27e8006c08108b30010b082c608e2c8700002c80cc0804e170024dc81c2083ba130000988064800220001e080222508d18c800824a25c002803d28400620f4cc00342259d1400d20224c800884614d8000c080001712b010801e08028d50013748018088b75d00006c801a1a0450003408012793666d8800802708800220a7398300000c804e08001a30e28788038b787c8000a080119b00cbf480020810b610025d0801c026808002a08c16b100003c8078183f6c000c0957e400b60802441002ef0813c67135803740801169289fd0800a083b2df0000e4803c0800ab52b0194805408090e900039c8074837f2c00fa03588000a8080aef5000510806005f6700018,
  0x8006f1002f1c803608000c707d0408036304d0400b6084ad9d0000c880520807883000b94804e693048002c3243b0006c080f7550000f881ec556120012c05850800cc072b9000360839f59000184808e080348107d29880242a3d20003008007f719e3008018080160f02b6508050993610000a08001070370448026080045d94417080121ce6bc0016080015d1f608080c8d63fd004502cea90009a08034bb05bc8c802a08001070c4e78801808005cb037cc880060800e3b015aa4800e0805c0b0197b0803608004d518d39c802a08053ff0091f080160806df701061480140814db5000d9c80123b86e8001c08005cf2d9000808447e1b800320808f71000794822008013ff00e37c800608a5e8004e08038dd00366c800e624dd000c4100001f610ea8802c8452d0002e02f49c0126100008372cca8820001c3e800460800e210d1a3c801a08068ef005258806c083e4cd0004908022,
  0x807b9b003fb080160800cb31ae374800608020270a1ec8808408010f103105080621652ec000a759978003009da66b0000188038091fd8006a48fd14002c055b8c01dadbc878000a080392f0569c4803808013df000dc480220800ae702eb608042080fd0d000624804401d42c012a0800335080033d00d201002ab3193c001e08032f300057080600800ad9053eb0801406228800180800fad00b738801608001c108002cf0367ed007e1819b000fc1ef018024e08cdf4500002c8006080411102d9d08024032d08001cb20d700006d764840050080a1ed00052480460800641222b2883c603f39c00620808eb1002098805a0bf4e7d00000480a8299c44005a03f2f0004e080161900a2148006080b58003608088cf00c484808e080084107c1a0803608027e3001adc800e08002d70683c8819c08001510ca620801809b6d0000e0445540046080011b00e98882782b37480136,
  0x1922f401f866258c003808a7a910000ac801808dbb4001c0800a8544ca3c805a08004690f3ed0803e71830c0024080034702fb7c80780801837002644803654ffd00010080047f146070803e0805a9500d46c809008019a3000cdc80280802be702bbe48044080aabf00a4bc80be0939c000120801e2508a714808c085209f0000dc8136080892700e71881980800c2589aa98848e27d23400b808002516178a4804a9109580078080029508002bd00927900b2082ce0f000834801208a7cff0000308018080281302fbe0808036e2a00018080011b08005d500e411001e02a8a400b208010e7017a9080120800371192abc801408149cf00033480221fbcc0000e080055dadc69c802a08454d50003708028080644300f0008020bbd840003008046df000fa080ac048588001e08232510001d48012080e0d7000ca88680092ba730000388060074b58006682787c0010080a8290025ec800e080dbcd000860802a534fac004e,
  0x33a868001c038250000808788b30000a0803c043468006432e1a0000802f150007c084ae27000378802008005bf004b0880281756c8001408024d9002ea080188932f0002a0801541003854810805449c0090760a14001008091bb010d04804208076db00106882a0080074f0054a881d40801b6b0010e082a002376000fc080066500427880627d0404004e080049d782558803006a268000c2481500016083de850000cc801a19d9500072302374001e6b8630004808000431c02408028080163302ead080060802f11003b4c80440769b4002297fa88003205858c003408033eb075924801a0801d1b025f588052080555101d8ec80ba08001df0126008114d1f6e8003208000c109ed948006b3e1d8002a080e453000b14801c080164501b15c80083458d400c00802f8100060480460800b8d0b9640831423919802d404daf00042,
  0x802cdb0ada3c8002d84328003a0e13e4000608000bf08001850a85890092055a740028086ae950000548222080003d08001f34ef481002a08004277a61b480203f9bbc007ea0e8300052099a14002410d70c00d208018ad05f22085400800dc701956080380800d55005a708004037bd8006e28abfc007872175400a809dbf8b000014801816e04c0036080051b08007790044b10006080067904a0848030081806b00082c801e080006d0620a880421c397c0004080003d3cef648026112b500030086b26700013080340e1bb80014080006704b140801e08000c50800101025545000a041910004a0bc5f4004e08027e301a24081720b8a64000c0813391003654801e0d813800240468c0005a02ef2c00ea03caf80510d1116800080940b8001808cd17500003880461bdfbc0006080e14f003e408036091ddc000c13f4c4000e0800a7b00ee60809c,
  0x806157026e08800c18fd200092080139103a9fc81c8080d8f5001a2483a025ca7c00e60808cb1006ee0801e0ca1a40010085462b00005480420800125041c408054080032907234880480817387000708805a080654b0007bc800e102c88004cc4e5a0003c08001af2ac58880440990ca5000020801e06e41c000a065670001e080316d00339c801e080195b076938802c08018d902e880803a0800557005dfc80080800dc700826c80fc0eb0b400ee08056890003a880cc086341300021080440ac5f80016080681100213c800202cb880172080038b06441c804a0ead60001021f3c00012080187701f0d4807a06fb98017a080015b9164d4853e0801567245e68818c8e116000aa224ee4003c0803437015824800c24d1e4001e956180005808003e502b2f080720810c87000cfc8012080046908005fb0099a900d408335470007a08054439f780022080222b04992c80263bc7980016,
  0x42bd9000300800fa3543210800c0827d3900082880420995b8700000c8036434b980006080004f37cfa4809054da34004806cd1400360800dd50c16e0802c0821497000958804805405800ccbc8c60005231b12c0030184ecc001e086be00006080031d79d5a4805a0810843000120800e08010b10299a48034080028d4d781c800208035410006c880b208004eb086a9c801808099f100996c801805e1040126c1dbc80032682a74003c08bbc8700001c801e0805e3900101080160705840014441a3400b208023f30030d8827c080060d67b3c0811a159924009002d90c01c2080ff2f004cf880600800d8d06ac9881c40c2a20009c2809a8011408009f70019408006080007f03172c8022080346d002bb08056617c2c00160804409000eb8802008154510011688022080013356e2cc80320a0e4bf00001080660805c050002bc80d283d4c0000a08959bd00003c805a,
  0x80074b353cac80120800137080038b01cf8100aa1e5dec003408032f9009d44800e5ac028006422dbe00050345ec0025c164718000e0810f570001ac8010080189d00e03480240802f45054b4c800e080046908e43880541fef4000a82d6770011801eb40000e24cb84001c183654001a0e8bb8005e8863bc006c3ed8ac005008068ff00c4cc8544080010d03549c804a0ad133100000880604af52800100800641012f18807e0801855002094809008036af013f2c81220818595000098803c08008590030508004a68d38000c08000350e4390803e081058300012480346c58bc00446dac1400468b02a80030080c739000258800219e8a4004c081545d0031bc8060083b8db00006c8012080028d0377e88012992424008c08005e70089e4813e08001250800283018b81015605b50401e04e497c028e083555d0000e88324080969d00407080044e5a18003c,
  0xd78c9802b40856a000123c31b4004e080015b03e1208034a9bfd8009c080330701b480801a03aab400647988dc002408004d504455c804a0819dc90001488004cc7e600054407808008c0805f57000b60803a88020c002a080446f04d988807e08022b7026f94801e028b60001a42a9fc00b80800cb900894c81820b21523000008800608153d1000104804008afa350000248056080005918100080300528e0000619651400be0801645005568804e01f1c400600d74e4029a0a36c80140080d0810036b88022080189b004d4c80421512c000ba08001010800139010c5d00bc082904d00064c80a6454338006206b77c00060803fbf01df78805e0ad67c004e080099b0385e080320318bc001c4f1a2400b0080142100a8f4802402ed74000c02ce5400960800d2b001a788042080c76300065c83600801cf307064c80e4080649f0003348154,
  0x34b70003a080c905008394809208000830239f8808a084680500005c801c080271702c75480842f5b24003c266064003c08002bd06f63c802410f71c0024068b7400540806ae1001efc80420806ff1006cd8815c08000494c83c0823c08693a9000068801e0e4dc400a0080138b09611480680800aa934bc04802812822c002416cf44000e516c28000a92936400fc08002e707e6e48002082665f0000b8800a02e01400a8080089f054dbc8008593f1403a832437c016e3809c8021c0800ed51799e080d0083439f0000c0800e0801c09191f0c80c40801db3034ac4802a08001990453a8804439424000467e7c740048080010f080017b0e19250078080279502cb8c805c080c707007bec805a0559b8000c0834ed700089080227be64c002c2491fc00242a661c00160804ccd01ffe0802a082027500024c80d20aae98002a080092f00dcd481ee89dae80298,
  0x80232f000c04800c080096b013d44800a081193f000168804439f22000900805c09006200804c85b8e80270083e1490000a8832c0800ae515b830801208132ad000d6481140800b7b0a171c801820612c001008001f3080024103a40500240826c0b0000e480080800ec3001e4c802808032cf05b92c801e08000112fc49080e4184458000808046030040e8804c082856d0002408038c889d0004e2952f40024084dad100029c804e08008211e863080302c15f0013e0822cff000d1c81620364f000d00800de7444f308048080101f119280815c0315d800500800ce3065a68803408000173a6bc0801408007bb1126a8801c08158ed0023a08002118e5c007e0881b63000020800a080170f008634801855811400f004308c001a080028109d9d8811a080051138c8f481b00871c0b000044805803dd4c007a083082d0006b080a80a34800040080026b184e0080b06db0a001740a429ff00000880de08059f3001a7480f6,
  0x800ffd0021048036080184d0e32e88012080469d01b36480401711ec00c209eaf0d00001083ea03d9dc00a02c874c00b60802821003530801c080011904daa880780803dc100340880901c31b800da08009c702ed5c8300038eb4003a086d6bb000120807a130eac000465099400360801da503a7b8806078ffa8000e08091c90006ac806008051b90002ec805a083d9e70000e88018cdc4f8000408010fd0026d080480208e001b208003c705daf481aa080906d001528801008000950b3718808408000f11ff500801a0807ac00221b034800d208007b5025c8c80240800dff011acc813a032678021a6a99ec019e080f6cb000cd88042088ac850000b4803608014cb2895a8802c7ac7b0007808002e70800755008f81008408010af04db488034080122327c330800205078c000a0b8338001a1bc95c00363b1148003c08005ad2e1e608076181aac02820800059080012502bd71000e,
  0x345b401100800cf700482c821c08003a11749ec81a40800119cab9ac806008f704300001480820800137565ba8800c2eeab000a80800199009d8080e6080064d197d1480fa080c1cd0003c080f8080016f40c5b08088aa21400026080052f066f2c80520800cbb4b9ed080960800a49081a14808c080051b74c794800406090c00420802b4f00150080565603740016080a18d007f9880060a2d5c007e14dea000380b419000482a1120002808001af00e0d08056083e3bf0000d4801ecf0e780036082172700010c804e08328a50000a080721212ac01a208067310012788458022d38025605781c006c08052e5024a2c809e081a0cb0006588010115ba8002c08114eb0046d0800605cad40004081572d000c2480902336ac002608001670c4310805208000e905901c8006080103f02646080fc575f580032126fc400160802beb000c48800c07590000084511300006,
  0x4ae54800303ee938000e61b064002e080139f0024c080060803c71004224804208009a306b49081e808224a5000b60807c17d8e800080800397004538801802bbf800782ac9680022098bbc00720802c4100edf080b4080010708002650332b9001e080049d14604c80240c3aec000c0809409002ea480140801aab0272a4803a033210001429dba8008e080504501bef48162081c5490010f8810413fa2004780818ee90008d080327810ac000a26d348000208003f50f9a24804608035c30007f880e6080015b04fa9c811a02a2780082080062b17d7ec802a2c469000f8cf4ee000a20806607000284801029f964000c25d934008c23ce9c004608000a3259c80804808183cd001230801a49a584002808002650b5af480620801b41002188804c0dfa1000c65efbe400120805f990005a0809e18343400ba01bc50009a0803ca70249cc8018,
  0x80088323ce2c802c08005d100e05c829208015111294b0842606ec340234095dcdf00000c80541cd184002608000a709ecc8800a1476fc00201b733c00b20800dff020fd0802c08011830337788010080096b4440a88020080204d03ddc8808a5840e400160800907254808804e08325c90009248032a21d180066d6c864001e080094f01ff10800c0800755c2e9b8801e35221400100800a7b00201c8032080e4af000118806c028d600024080119b21fcb880360801cb500ba3480160800acf001e0080081a7f50005208000c508001b7022b3d009808015f7002744809608000d308002390d4c9100481371a00022307a9400504d2e44000430138c000207bbf0000a01fa34007e20c6a0000e27a96c015008018f5002f4480de0804d9b01be08811e05ba94012221156803ba0ca823b000004800c0802dc7062fec80580778d4000c08011ef002e14801a01f2200064,
  0xabfd000820812f2b001bb4809608029f305520080080801073001030800a08003590375fc80c608203a10000f080bc080753b0017a8803608003fb0045948034080112d0d62b4805a02f430017605fb2401544f784400560800e6b4fa8f0802408004cf2ff558800c1eaf70005208031670006b48026a7734000a8085a383000190800a0800ac000c0800859039c54800c27519c01340807ca30005ec865e061c6800065b6fec005a0802077007998800c08006116e68b080aa080787900b66c80fc0800ef900103c802a21835000540805189013c78800c08128bf000230800a0800d81198e9481a608000bf084370801c0b49d8000e02dcf4002e0800551030fc0800813b3d0001e2b65f4002408d74b900007480be08003590081f08036027864003c081ab6f0007ec800208002e300d8b8800a088e3c00fc5ff12400063c12f000364497e4004208003cb00ccc0802a,
  0x80cc8b000c0081f2027c54006e08010fd026fc080de24c40c000a08005d532c370807a080971500d3948028108c0c020c0ef6bc00c00810a6f0021ac80700809ba7004cec8024d6a4cc003e0800125102a70804e40999c00520301b0002a1af67c001a08016ed03ef9880f60bfce8100000481f20b16c8002e0800dc900f444802a04eb8800023aaf2c0048080035f080051700a66502563b1eb8011408031ed05dcc0800e0cd75a700000480064883d800540800ce305bb70801c036b28000c43fce0005c0800a3d0016d8800609af240174022d3c00460802635000af8803c0ed510001208021d70439a4808c97efdc013635fd18001208001af0087e4803c04296c0060080080505c34c8032080022d080033500816900041b360000200800cf737d0c0801268ca1c008e0801db300078080140800fbb392858826208042d30175d481945e7984001e,
  0x572b24000609a64800224885d40024080e94b0002048050080067f0080bc802e08379870000f0800c6434b800620a3304002a0803037014f8081d20806227001f1482d20800061a78b68805407b590001808008db0548e08018020b300006080079d065fec80820800f2500ff60802c2141d8001c0803235016ad0803208933c000c0800c072be1c48012080042d1b55d080b2080015d16ffa4809229a32802e20811fdd002b0480820baba0008c9d04a800340832a6700042080440800ed10d001880160ac7ac000613cfe0001e14d71400321b56c0000a0802c5706ce1c805c1a90a4026406730c01905f636400180802e5b000c9c800208018d911514880040b97f0001a01bdb4001c08001f70d9d048048978f9c01a608003ad07ee08806c0aa7d000ac0800ae70bb338808408c2bf1000090803808019cf0c68e08064029dd8000c,
  0x800e1703882080e0c212e000fc2dc15800dc087570007e0800161024b94833c08002bd012ef480b408000d308001cf034f2d000e2b3b88001eb7b80c002854deb4000c04a0dc0038080611b00701c805e08dd9ef00004880320803d4300906480245d382400520802f0b009f4880f0080f5210018a880560f42c400881994c4035c080016f010ec4800a0800c07021510806808005cf015a608072a887ec003c03c04400e408012df209c0c823e19b240006808022250111b080042a32e80012080013308004270463d5007208328c100006082247a3b4800940802a01044f70803608000ef0c3ccc80300d8a44001a08001e7070070800c0846b070000c880160802cef0020ac806608002bd090a208014081d07100045880c4080a1050002d0805004d99000121557440066080074500442083880800161088410813e1efccc000638a1c8008c04cb70001e0801087310dec8078,
  0x3135940346080094d007c08800e05455c002eaf31a00038092f2ab00001080224e34d4002c02aa3c0064134364009e08000df0183d080760800e8f2f3cf4801849c89c0030080056512779481d00800511043a0c82b0084b4630001bc812807249c00100800c310321248038cdb7fc002208217df000090805614c42c007c0800bcb009c9c804e0800029080071f0a5e71005018979000422424dc01fe08000bf08ffb0810808005651aecc080120802897000e74804608013d507fcb080300800c83002f70805404f0f800060a5cfc001e080032b2efd40806651bdb4000e0f6b380046057bf40030db5a6c0012047658004e3e6dfc00680800af1142d54806601f73002b2b1887c00420802159002378801608024cb00b67c800608017b9082dd080247e9df8009c0828b8f0004b080140808c53000cf88016035484005a0800119080028d04b4c90024,
  0x803ff1000618801e10001eb232044802ab68998002a3586d4006e084f4bf0001e8807205899c008208000670d5bd0812e084aa4d000154825c080008308006d3034c45000e01bac0005e08017f50044dc8114080024b00840c814003b74401180806f8500051c802408006850031bc806208065b90002e0800c080049d0049d8801c080013d042e70809201c6cc022c14f66400ae7b5478001a0800c11a6ea04801c08076b7000234801a0236c8034c0ec1c0009208001b700ac3c804645a35000060810ec500015c80180804d9b02b47c80020800d03008110801e057044004008af26500006c812609194e300001880c066b77800080665c800182006d800120800bfb002b348036080095f09fa78805a081090d00012481b40bd9fc002a08166bd00010880a806cc7801ee08020e709e1a480ae06460000c412c5880038087ddeb00002880780384c800580800923893b088002,
  0x8000830800469087bf100a67b35940020081bacd00008c80480808143001ffc800c080271709ad3c8148080152501500c80de080279b0058b08104436568040c080007104f0b08044080026b006da880f4a6d7c0000805b450001e0800053080006720b73d004e09a148001874f578001c023eb0003c02cda800cc08001390503a080380800f5300253080585c4b40006e0802755060794801008005774ebd548062026f800064080016708002c5024ee9009e35654c0070080c4d30002ac8170038c5c02168a053000580822ecd000120801ac8d8bc00400800ce301422c8120080028306d614810408002b3013a74805208000c1080021d1088410048080029500a1708030080fb1b004b3080120885d1500003c8030026f4c0038080095941cb3c822c080187d010fa480d414cc0c006cd61384001e08b60950000288036041c3c001008527cf00012c800208053f3007498804601d82c00060812503001e608084,
  0x8180a90009f8812408002c5017d3080424461b400200861bc004208002cf00951881000811fcf003978819a08005d52b5fa4800426883c00380c604c001c01e954001a084b4670000d0802e080ac7f000d8c8092084dbdf000050801c08002dd0068e884140804b65010d70803c080274d01a058825e08000e508009eb0112a500980873d4001e08011e732b6d0801c4d2f08001ac4bbec00240809f610012ac802a258388000c050d10006c08074e70006c8801c934c20001e08206f3000fb481ce08002770218e880385bd338001808006cd024628802a2634bc006009c861d00001480125d9970004608060df0088d4800ea60e58002aba2a4c006c1a22bc00060802635052f70802a01f1e400b2479808001a0ba48270000048004080a6b5003b64805a03ca38000e0803c1f020fd480b2081497b0001688032a3537c005e08001b7430248808c0318b00030,
  0x6a938004abeebec0036080010f07ff4881d40800d850032f0800ca24e38006a1942bc0002080006108228080d61e852c05ae926768009c0800a7b004ac080729c75dc00660811ef3001a908004080162500367880260803bcb001304804c6f7e540018081bf8b00126c804e08086d70078788054045030004e080001340c47c801e9700f80062442ce400280809deb00cd1480900800e2f0012e480301acc0400300be53c002023d4c4000a080089b3e03d0800808004b106310080a0061440004e0b5f5c0020080535d00071c802a01a8d0000c0800ffd010208824a0800a6193132c806c0429fc00240800cf702b89c80920800209082d20800a08004930034bc835409bebc00e609c69790000088042271dbc00245eccf4009a08003a9006f78805a08023f900f6fc80780801549002f64802408c2d400560803029001b8080300800d69001a608054,
  0x8022b70112d480120700e000380800b5d002290811a0807a2700b7ac837c080049d011064808c08504bb0001848010080446f010434803621cae0001e3858b4003012cb7c001408007b5017a5c8022083e3dd000288804206ccb4007a080183b0022a0808220f66400620800257016a0880362080cc00b8080010f54285c806805507c00760800b3f05dc00803c080045d00421880080829b31000338801016f7e800ba080266f00990c801e080055d0145c8801402a580003c0214a8012c08021b5002cb082380800b9b041f4084b6080157d2bc29c808099f3c4002a073e80000a02109c002c085eab300007c800c08001bb02e2d480c60a135dd000010801e08007cf00ad8c80100801bc50aab8c800608000490ed648806e03ed1400160a5c00000c0802d7101f578800e08114d30021ec802a080571f0002a8807208002c500f38c809608003ad00726880040800265011ca0801a0802047001094800a,
  0x1fecbc00c00926a2b00002c80883dd6ac0048080d9390040ec805c080d09f001594803a080005308004bd03b449021e0db5cc007e08026cb0101c080340800a9902a378806e080264b0ec46480fc080059f54f6ec801c0859d0700003c8030080277f0014f4800608324b9000060800e0439b400160801d6301bbe880180400c80014080159701a9c0805801a3d00002ce00d4007608008590737a0809214b62401c8080ed3d000cdc84740801bef00098c82da08019cf02e110803608332870000cc805c40252c001e080009d08007d302639100280800883038d608014080049d14cd28800cccd5e0007608000650ab2ac803ccdc1ac0066080092b15db30800204a314001ebbbdf0000608000fb02402c801c01d0040048026994001e080189d1cdd6080662dfbdc003008dd8d900003c804e080076d2c4c48801e26d6cc00fc0801cf9037d34803c0801ec70341348018adeb5400124a75e8002a,
  0x802db5001770803e08040bd018a048178568c5c003e080881b00d6d8803c170cf000a00805a7700c3f08008283a80005405add8001625ac94003c081d2430018e482720801b7f000f5081ae080061f05d87c806808004eb01377480120aed00000a093bc40008182c0c001e080f88d0019a08004cfa608001e0800b0325871480067896f00008084e30d00004081cc021be800b0cd0688004209e235d00001480520807b350008a0817aa82f6401a408012cd05841c806208d13c500002080360800c5f3627148066066218002e0800de500998480260e2240000609d874003a0771c000c017454000e6859d54016e0800ae50168c8807c080315d000de081da08000ada7e0d480180a3641300000c80020800239275558803c0902b3f00004080b808156610001b0805c5b41b8000c0800283013f00800a059db4001210baf80020080082707a0c882e2,
  0x1cfd40008a6c32400041eb1fc00060803d1f003150803c0801387006708802c07c5e00154417d9800ec08001bb009b60811e0800cbb0218c480c809611c018489e1c40006226b00001a02f2cc001208001fd5cd47881b008002510066688024882700001203044c00b46b6e54001602f23800180804d8d0024d8801e08021e500c7a48008082cb3100056c807e080026b01b610837008000c5080035f01c1710066247f5c0168080028300650480300c5c6400360af6c8001ace3dac0078081a4dd0001c4802a0800455816050800a01c494011a1e19f803480802669021ee88084081098b0001b0800e0801b4701966c800601e328001c080036d0a1eb080201391300030443fb0003008020270180b0802a6b75a400a67ecc90002c08002ab58c018824002d2d800b4080648d017e70804cce176800ae02f1cc0066,
  0xc7858f0000048144080010d08001f71297350010080005908000e9058c75001808c7811000084802602e888005a3907c4005a080033b08003d7004b5100ee8183c4001861c5b4008a08020c3004470801442b3c800fa039a4400c608008cb0d8258800c8da3b0001e0d2e4c00266a4c4800060ddbfc01f2081f499000428808a1780f40118080006b0800095225aed02940d668c03560801cf3095bc08006080003d03e40480700800f591bafa4800c080007f5b5774801eadc40000080800b47a898b081360800c2500b0c4801e08013f901b5888002086bc8700007480220cab00003c080834d0081a8800c0800133019050803c0800b510017e880081ebb2800061573e400062efe5000a20800f95030cbc80e2080259f0011888014022ca0002208031ed003bf480b008005511c86f480720800a570060088454029e500018082d0c50000c0801e080033724f18c80967f0fc800260965bc001c,
  0x805aef01ef2480e6048b7804e60830dc30000c48096039d300024197d080042bf3bb4005208003a10166e0807e0800209068afc805608000431adbf8801c080010f208680808408003ad1a6ec8803c0802737000900803c080e449000c788044080025f20ba00804c517698007262f2d40012080f2b1003a20801e9304a4003040530c00d808006a300884480c85854f4009c065be401f6081314d0012608140052ae0006a07ec9c029002d724009402445c00122c3b2000a40cec68003609c2a4005e080322900e9d08006031bfc00320800c890149c0800c098878004608023d500378c8036080142f005f10809c0797e8008068237800de080038b9e5bc480700810c0300383481dc15ca54004229b060000a1412dc00ccc268140284490edc004e080113900983080120807133000e4480401527e40038,
  0x800d2d068490802657bf840016080629f0160c8802a08095e900230480720806b0f000cc08002080035f0800709005b55001802d6dc000a08004e1006ca8800e031e64004008229c003ea219a00088080115908fbb08012dd163c019e08135e900015080201203d00042649b14005a0802e8508d518801c775bc0002a0800445883fec806e124c10008e11aedc001a080101f126140800a0800097c3b9ac80061aa8a0004a08013bb08202480220a6368005c494ab001540805afd004e1883140801ae30038c08034080059f01645881080979629000018801a19ce740012080152500f490801e0800fb3001b34808e019f38005408019ed011610805048e05000362db08c000608001eb05bfe880cc0944c001c8b288f000beb65374000c08000e9080035501944d00080525c400040bda5c003232eea0007622b29400300802597063ffc8060,
  0x33de8c005211e80000267ef76c00843e95e4001c080a9850018b480080800a930d7f3c801c0804ecd0076ec808604d2a00058a2c510002a08032f900eea4802408000650800119068515012e060298037e08018c100614c805a01be3800e20b124c013a08123dd003910801808052c3010760805e08000e908001a50b5d1d001e5318880030464f88001808133cd003288804208002f514b734802a0800815059d00802a094af4001809af14100000c8018083e2eb000084801e0875fa70000308026c5bfac000408002f90250148042080358f01dbc88050080895700ae888034081f55f0006f0802a0e08d40062080092f01df98801c08031190054608030080156b023580806004a1c000ae080103f00129c804ad86eb0007603735c0206082993b000088808e0801499032244809e088a8000a60351cc002c0be5ec004608001152aa0b085180a076000e80808b00030,
  0x80340f024dec8134080080500592c804c03752400300800bcf258b4c805c08002d713cb4c801c11f9c40020042d04004208009c71fad8880940f882000986dc130013011be9000500269900004080120d001c3880720223d40044025e7c0004080152b02b86c802c03d24c00181c7ee40028218814001a0805197000cb880d608054f7002a9c802608024b507553081e0086a35d0001908256115014006804318c010219069000c60800623013fac801001c5cc006238134000a0034b00007802f7f0001ea793ac004e08002ef1b5c888018080076d1c5948803008017e9007ed8801e718074000201e78800580801763005a18802a080efe9000a44801409119c003a331cf8005a082742d0009cc801208000a30c0f30803008002a10a14308018083e67d000060803008006bb04650080547341480030049ff800aa,
  0x205318007008006650054a8805605eb140018952c1c00100a49340050080c83900625c80400800d79047a8480080800eed00163c801e080276b00157080584f68c000540803b3901ed38802606fadc003a284ad80012080108500663c8006080348b0057d880d2673044044c080132d0031b4809642a340018c08000bf01bb9881d40800067080016f03b20100cc1af21800162a492c00120f235800d813d9e8001e070e6c0014080144d001844802a08024fb0084d080640800449040e488018080388f003d9880901112e800360587ac002a0802507107f58802c0807f13000880801608005ad003ffc8026080059903b1888022080006b080031d12656500023319c0000a080046907e83480c20803d3f0078e880040801a2f004320801a654854000c1483f400120800139080015108f8f1002e315e040018094d76d00000c80660800e750068888030080038b156d38801e083dfdf0000548570,
  0x1b1bb400600a2294003c74b374002a0276000020080089f00994080105cfd600060083339d00036080261e4b740382082559d000e10814414d4c8000e080016101d0cc801640fec0006e08007d3080094f00231500ac315b1c00501d5a5c006601e22001f0029f4001380800fd900de90800209afac00787302ac002412b2cc00700803d03000a2c8038080032900628c8042080259f001240801008006839a5420805401a088008c080244d04bd6080be19cbcc01f207038000e4038388000e4604bc004e5000002db2a38c08e2c8e9c002c0c31c89000004800c08006a30047a4801c08003b92bb2c4800208004c70da9a880de03f7c4010c43fe54046203dce0006e08016e50017a4800c0800eb900186480a808000e3080050b0368b5000c4c33fc00240815fd30001f4803008003ad6e66cc802891db44001e085c8f3000210802c,
  0x8107990000fc8036080010708003d1019b31001a080085305860481120803acd020448847408002d71c8c90845608004811660bc800604a0e8002a476bd4003608008151918688008080351d03a058801008002690069a880200801e89003db88018080432503c9b88004024cf0000e080130d00736c808e01ae68001a746e0400460841077000168800808190250003c8807e09dd74002eca01700002080074f0421848006405260000a0801b65002034806808002f918a30c804e080035900c620824c085c2d900015880421000151037f2480121a8c60042c08046f900089882be6e64ec0048ba77bc00220800199058f38800610b204008c6e7964006a2b9f80000c08010c1004278800602339400740832abb0000c480100ed594001e08036050081d8801e08030b900909c80a288f6c80030187ba8000c08223af000720800208041090015648022090655b000018803212506c00f4,
  0x803c65000c30826c080033b037d988058054438003e081082300049c801208002c55138d8800c100450003c08001df01155880c07d484802c4080005908006f1035cf1003c08005bfd6cbf8800408283000c202079400520800829046ed880f8080e94b0005d88060080028101991880060802f09028c1c800a020148006c3e0520001808018710cb79080020805437000b0c80040800a81023a6c802408000a702559c800eb03a8000040866119000138801a0c09340046031188017c02e9c006b40a80d2300000880120800b8901926480842b022c000a08055e700358880a408025cd000c70802812e280003c08020510111a88006088ddc0008058c04001e33b59001000801f750029d080503d5f7000460800e170775d48002080092f457180800a08016c307cfec800c080cf5f000f84802001de6c00240800469005d5c800a01f6f8000c08287c5000ba080080801e490028f0803a,
  0x4a6b80014080a62500752080ac11bdb800441d6a4000b80802a5f0005d0810a53a0a4000a080043f010cc8800e0b8004004c0801db7003894800c65dd440072080f5c9002d18804e5c244c00ec0d0024003c08413c000c080253d04f8bc80040801b0503a89c80182b5a74002c08226b7000e5480340802cad0759fc803c080289f01ebdc806e082b3930000e88022a4214c007a0715700046d3d04c008a0ef130002c1b29d8019cbe1940025e0bddbc03ae0800dc70ae9a880fc0800409042b108038080013711abc080660800ffb00baac800c0814be700146c80400802d430039cc803201a318005e082e92b0000fc8092ab02d800228e4ba400320802f8105783080ac08001d365c5f880140ce69000280801afb03e2e080440a3e1f3000008801c08002410686a0804a274864001e4a339000360800edb0038448018080064d003acc81a2,
  0x29c2a4002c14942c003a0800059080007104b691001e080260f01c7648036647b380014080020b20af2080cc0c84c80084334b400046080079f00ed6c808614db480042083fd3900008c809a080129702a150801808001c9022440832601ecc40358080138112375c80e608002930851d88058080529d004ab880c0080092b002b9880320fd9e4000a5d7410000c0387a800060800f95007c8c8054086c793000024801a9e3b10000c080963b010658807ca101c0004a080037307d984802a035d680016a20cb40038555b8c0046080008301d0d080380806d730041c0802420ffa8003c0803929024400802a0806c8f00c07480660803d9100206080a66556bc00c8055b2c01307f980c0044080013d08002bd02a7cd0030080275f00a0b480360800503160450808208000c5080028d05559d001408006bb007a74804c08a825900003c80fea08f1004ba082353d00009c8092d83c680058,
  0x3aef0003c4b41880014adb2b0002e0310a4003808000e923e54c80180800e950132c4809a082d493000300801a08400a90000448028098340f000024802c0800d3d02dc2c80643000003a32cecc05a080127101c488800e080249b002bb480585015f401f808019c7042da4801e08012b9009a5080260801fff00b5e482d60803899001198822608b2e40038143b34000409fe9b900000c80d2426ff000380823e8100022080283d62300018080708700d4a0801a1361b40036378ec00078096f5cd000010809a5bd25c007e08001b101f7a0817608014cb005764800a6184e0006c080062f19a898804408071150004c080162510ac005a08043e100ae60802c07f4f800be080109101cbb4808008003d7080059f0059fd00a2080448300a1f8823a0802ba9019d248130080114708a38480aa08002094317e0811e3fbc940006080002b08000c70f9c1901163c5cd4004615ba6000c20821f0d0007cc8010,
  0x8004d50036e48012081f9e50002e8802a23e2e40086256cb80096043dfc005a080014b071128800406cea005d2192f04001206fce8000408008530054f080c61e2cf4001e29020800300ecfb80054039cc0008c0732e8008808002bd0e5998805008038e30032c88004020a90001208006f1100d7c800c01a75400600800925001b6c80660812565000108803e28b434006008000a708002ef025635000a0800c6d0015188008276968002a0cd3fc0106080883d011e3880da05376401260412e8005ec4abd400380800af106128c802e08008db089ee08008047ed0001603a854003213a74000040b61a8001e080067916c5e480ba04d5f8005a080481d0193d4872801be5c001c89169c003c08000a7828c3c80620536900006b3bdcc000632331800180830b050000888040083de5b000318803c,
  0x1bf0c00240801d5300675c803cdb2c34006c9854ac001e08060cd00055880500801247003f2880beb65c8c000c08093970014dc8030080071f03f564804a0c41c0003a0817e8b00012c801e0c9bd00102080968f00c0fc80cc08001f709813c82d60aadd801ec022bf0003236f75400040801565004cbc801a0800043049b10806603205c00420b2f00002879fe30000e33a33c000c428b54001e073ac00024080cfef001888804e77e24c004608001cd01bcf080660800be103177c80024000002d1d728c0125515f400580808a790029ac80181a56d40062086762d00002882d408074e7001890810408000df0256b8844a7838e400a29ec7b00004666d080018022e7800600806d270003a8802a10e8ac00481d2f1400260802ff50012e8802a08043f903704c8010db4a4c000639a4e8001a0801c2700c0bc8004,
  0x819171000164811803e6c40026534e9001da0445dc001008004bd424bcc805008069170008d4814420d9f4050a08004190800647003861002e0808df7008124800c01d8a4001a0802027002438800a0805b8700045c805c080042d020ddc80760801e0b0e694080668ddefc007a08000c5080013d055401003c021bc800100805761015a98801a0804297000644807c0800a974fc04480180803299000b64800608000b312ba00801e08279d100018c82d003bc64006608002412c9e08800e08032cb022aa48012d2608800280808a6d00ef28800208025970186ec801008022db0429b4809809a8ec007816144c010c0277a4013a0807b1d0001d883f07646080006030e74000c0870dc00dc0800cf750b914803008003010280448074053e9c0024081a02d0000dc809a0396d800300d99c8004408133c3000230807c9db978002c08189010001c080900874ff500002081b0d210c00082,
  0x803ee70207b4800e0802ac5040000800c0802351035978801007d9880030046248001e0801ea11095fc80480804601022f74801e0800d2d0010e0802c080020b247f1880060800c730012d4804805f0d4006a0800e21004548800c08017e9018d8080440728c80010081981f0000d880085397e800100802029003a68803e031aec004608a660000e08007133d83748114080009d04d60c81b0116bfc00843bf65406d07732a4000e09ab98006003ea3800226cad1c003216ecd0001626000400120808f5300c18080060812c470012e4801808184df000f24800c05e7c400120822a5d0000a8803e1436e40022080055101c8d8802a039594003e06e0a800300357c800649051f0000c13a56800fc8b1c4000420327e40014099decf0000148016089455f0000188074064a800066080008b1039848018bbed84006c,
  0x80373f0048bc8052080022309dfb0802008005bf9391f080ba08016e5000f8c801c08013c30015b4800e02052800161126a4004401e944003a0800011863940c02001d480003a080433300c8dc80140805705001aa480660841fbd000178803a080098f0b64cc828a0809b6f00aa5080e40803f65006e08804c080cd63000330828a025ec40312070dc8014408040450011b0806411cc28001a0802d4300858480361e8cf8000608c3b8d00006480345e8f2400120b3b50001208003b3003d8c801e0800c5b007b308006080396b0007d480064849c8005a02574c000208000c703bcc08016080033b080041900ef7d0012080094f1636508048070020002608001cf0800371018e3d00961dc458000a0802da1034a34806c110f1c011c0802d3b009f7c80a8080293f03a10c86a6081a70d00184882180804783000b688034080011543abb0806603444c000608004cd1bcb28800203475c00280babac0024,
  0x64f40001c08015430423d8802084bdf8004e080037108004ff00878d0016dd808000204f9f40005a080283f006c74804017fa9c01620800071080025915e8f902108edd48008009dc0bf00000881ba1f1db400200806e03001e04800a21ff60001a08e282300002c8028ccb7b4001a08000d30f7fe88028d0e0d800900ec02800c2197e4c004204a270002e08038cf00063c80685e4aa402d4bfb6740038080041b015f1c800c082f99300060480360800443023a98801245cfac006008000bf183f5c8064086af0d0001bc8002026b88004e080259304f34c80240803ec500155c809408005bf056124803e135d9002520801cc9037f4c80460801aa71b930080243d396800ae0c3fcc001ebd9060000c08031d506e3e880200800a13018478806c08001071427b0807c085b957000048813e08001f302145c8384080771d00a164810e08000c703769880560816cdf00038c800c,
  0x9f55800603fb0e803c608002b3015cb483f613440001500805a0d000ba080741d8c88000c06a8e00042125aa400280a77ef100000c8002bf8c18001208026ef0007ac801e0b5fe800a204004c003c080aa3b00c29c8046c03960007808257b90000f0804808000b3095ca08002067db400180801b7f000f5c80365bc6c000100dc7a00084100004708c898803e379f0c003a1c5318001e08010e724b724802008005e71def4c804808131e300028c80ee0800595a01dc0809e0bf414005460c26c01aa09167d3000028802804102800140509b000ccd1e748061c08006410069c08048080006d0bc9d0802a05a15c000c0e871c000897bcac00160e77f800860802d61001cf48018830d8c003451b604005a08029e90007b08030080298f000ab0801e09a62a900000c80120800125010770802a0b94cc006e,
  0x4d9fe4000a080006105994080380800d7900dcf080343ecb68000634ad0c00720800281007fc880ce08247a300040c804caec744007ed2df98000e01a8540004081245b003684804a200000d1806d0808282037400323b1c380076090b6400aa0609c80034080004308004b10b460101fa187b640108469f1c0402081742f00227880160801fbb01cd04800e080aac9002450803a155f640078ad043c00660807441013080803008005cb0a7a60806623208c00721cdcd000066250bc001470aac4002408000ef0c94b4800a0800059080007f4529a100300800b8d38e680800662dbc4000608009ad0018d88030019f38001e08029bf04772480560804bf100062080300814507000d40804608028070e781c802a08a489f000060805408001e7080026900f67900fc1f6440001406c278001e0803f79000c9480040a89a6300000c80180801da5004494801821156c001e,
  0x5f74b000300a419000a808006d30043808090048ea0002c08323c30000b88028439b78001a08008510fab1c805408009490080bc819c06c87c0008095f5c01607c635c0018b267c400440801f010a8a6c804e08080cb00b680812408010210074588224080016f325730809a084e077000084817c086571d00020c80760801b4f0757988002083b7610004b480b402319400540801e4f000944802e08008e9006678800808bce800640802fc30463b0804849fe00006008007270e93408116083f4cd0003f4821601e6c800283d5c1800062d708c000c081b4330004ec8012094770002c0801241231088801c08000252fdb40809629bfbc00025fff3000164dcc640356085a9c500017881ce02ec0c000c0829543000e14815a08001df044310805c066328007006409800120800ffd029b44806c080059500771c8042acb8e800120803cb5029fac8020,
  0x8004bd075dbc8030d9ce0c005a080033b014550801e0800337008ebc805008003ad43eb6c801e080024b349f18801ec25f9c012608016ed070150807e080108700c79c802208002c5be689080300475b0001208083e70005dc806c080217d00a56c803c90c984001e127380001833d17000304281f000123d7b4400725a685802ae16f92401b00801c0900c6ac8270a1f86c001c080016f02c79c800c08002952f2c7480360842a250003f080420800a7f008874803008023f3001c14801a091d65b000038801854cf38015008016330023f880220800283029a3c8020039fdc008853d414000211c570000c0821e750005d8808808005b31b9c48802a2397240006080283f003378802408000970a5840807208007e1005e2c803604d250000c767bf8004e0802b8d08e1dc8084044ba4017c0803d6f004d84823408004273903f481b0b9927c000a080095f0079e08018,
  0x8001150800265018ee9008c0803ad500d1b0800408001df08003b300f0a9001801d5680014087310006a08003cb2dcbc480140802cb300083c807e056f180048140978000c080045d047470802840f5c0000802add0000a0551640048084d6530002648044088154002a0800347004f30800641df5c00660976d8000ab40a5c00b0080002f080009d05c9b5003c3a5c04000c08004a300490c802a02d200001008053db0199e080022c2a2c00300800ffd0c485c80ba0812c25001208813e0802a6501e98c802a08009adb0e94880643955b000b40812f130002b884d606d24c039a0c22380032083e41100016480060835f050003e880820802303034b84800808286eb0000c480101fa9c40012044d60007413d668009033cb18000a04398c0002b46d40003a0516fc00ec36ba1c005a080337903014080185b6a50002a08005f30c202c801c,
  0x39eb74001a0801a3f0150e080043c3c1800360800683002f64800e1a56f000240b70f8003c639e500054607d78003089465800284f0038000c082fa7d000420806e080096b137d5c81a404ab24007e02c140063057e5a000b208001c90925a48054080a4f3004d64805a08030a301e8a08014080006109c5f8805e08432bb000084805c0800047080006504a45d002208001b73f15c0803815c2500016080155f00381c802a08001fd137a3080b40f3618000e080d84d00464c802409a2ac004208010af08098080342adf98000202c7ec0058035c4c000c01d79c00080800c0b01127c802e0846a0b0002a08014080083f002d08802e30621c00724ad6d8001e080143308f69480060b12d00014bafbc80046080025101fdf480120a297800660efb440786080004f06c480808a0801ab900b4e480860801849003e60800c10d0780010,
  0x80051b35097c800c24c6540006081ab2d000b4080260800293008474804808019b500367481bc0809fa300064c80641af424007e0272b80080063ff8021c0821e4d00101083882260200030080002b0800049430801005408004433cf7688038613e8800c00800905002608801c0800565005370803218a54c000c044f74008e01a89800901814e8001a086744b00011c801002ba34006c0800c5f01a64c800208001190e760880703ef538001a0800d5541b82c800a01ab20002a01f73400680800083025c1c80e2080050900e53882c41e7c50011a01c9bc01b608017bf077e50832a047fc40042bb43e8000e08065fb005554802a08015bb0193e88004080098f007ec080da3f9ed40042086258003c08121af0004908004080011b03dcf880140a8da00012749a8c001e080263f00208080166fb784002602e658001e08006c5006734807c,
  0x808153001c70804608000c10afdac812608000670c5d188074850f700022080123700f5ac804a5d3e3800f4470070012008003d7095b5082120800ac10437ec800c0b9b9400d8080413f04142c800a0809287002550804a01bd04012a080148d0206e880c8036628002208015bb009da481fa0391c0002a08001a30ecadc80460305a000840800da30bd108803204e86c004e0807057000238802e08014e3195edc80420f6918009c08001df08004270155410012094cf2700000c80aa080783d009c98821c185f3003700ebdd000380800f470189408010080570100c4e0800e0f21bc001036eb74004a085510002804338000b402e2d8009008000ad18dbd88042041004010856dd5c02c00800f250021dc8028080b71300054c8008081c0010010cc80640b04b4004a080240b006398801808029e90007d8802eabd2b4010a31f808000a080c46100021c8048,
  0x20940001207479c002a08004090436988018603c78009008330fb000108803c080362302160080240800577251c888018728ad8003e01bbfc001e0514f0001c098bd6d000018809c0413a0001208082810023ac802a080063d05f2388014076b400028062af00036080102b0011dc800208006fd030200805208051f5001b9c801a7860080088089cfcd000018803c0806187000a20804242a2fc00e0081989100065c810208030df0027f8802e08001eb01856481880b7c6400182bcdec0244052d04004208000e50f267080f201d33c002808004c10036e483b602863000060803f6701648c800c0812dd3002abc8036361b800040080006b2b74008014031568002803c018000608001f70118ec803c080055704b81c80920800fad0370a0801e08014bd01a7ac81806913b400100803bd1000654804ebb55b800380800283005af8800a03c36c001a,
  0x803c01016b3080240875e510000a88044605ec0003a080268301746c8072589a88004403ef20003005aa00001608000e503c5048014106cf400060804a8700d360807e624254006a080d4830002d0804ed795a4006611a0a800de093881700000c80740e739402340825f3300106482566768300384b7b9e800540801b650009008042497ba40026090b30000c086998001c080015d0d71608002029464001e08ce6000ae04a1ac009a0800e592a60f0804209b849b00000c805001ff6400280882b250000548056284bf0002a12654400468a657000480801079009180802c082252b000248807c080a60d00021080480800b110055e080140514d8010208088a500dc4c80d803de1c00e20800dff0084008008081d3930001d0808a49b40c000c05f16401140821f1900052c859a0800053080018505f8b90070bd22380024,
  0x8002cf8d6b5080060279ec0006080228700ce18803cd28980000408001c9009e88804e08024bb001a1c80420800061080071302e3990038088cba5000038809c0800bdd047450800c08005ab00a448804808084e3004f48801c0801a89002190802a08000ad1518cc80440fa844013e05976805209ce628006203e8dc00fa0800265c1bd8080e01d03c0000685f4bc00180812ec000a084bef30001b080500802db5008dd080040800d1f041a1880e00800aab5cb2b8800a08078ad0007d480560802273023ea880369902fc001e08000e3140a20803a080010108001a501a005007808002770d3c5c8002080033500adc8801608001eb016074802408007550e282480a8084129300005480f208f95f500005080fc0801871000d28836c0802a8b000ac0829a04cb040030080141b00d6948010080026900e6ac802aab1ff800720809b5900018c80540807321006e7c802408007eb0054b480060800115093be880780800b030035e88066081cc250010148006,
  0x80c39d000a80801a080060700dcb486940fbafc0024100017f067f5c800e55eac000585d3150004283ea3400060804c7f002880800e081654700098c8070021f840078057a44002c18f8b4000608000470800985037ff1001608016550d11cc8110973004003a0803347002d90808c082fbd300068880160800061042ffc8054168eac00920805b9700dae0802408038b7010568808a080127d01bfec804c0801edd05b50c80300800551009714802608001eb0800449007e41002a0800cc729fabc800c560c54002808005150800517005725002c2434b4006a080030103e2c8814a08021f1000b4c8432109920005438cf58002017baf8004e024fd4004208024430117f8811e08158b100336c822e0a3bc0000258d2dc00040800a9f008ea48024080a10500063c803608442930001808074080103900260880600b48980012097c6400061b4e58001e08059b100645480304f5f34007e,
  0x620738004226dcec0004080006702dcb48002290c38003c08004bd02339080044e77b800140805aa3001240806484067800320e55bc00fc19e484003a029628003e08008dd008354804e08005a7148a5080180fbd20002e0800685005c34800c0800e6b00210c80724a4588033208018e500fea483b4080b6870003ac804e08001f3058960804c0801feb11dc48801808001d30114a8801a08138b3000c648018080169f000a0c8016058cc8006c08010733c0b10802401c3380018080a3a5000b28804821aea8000c08000c707c710804208006d902b4dc80189571a4000c08071e100077480180801c13003b64802a27c900000c08ad339000018800c08003d1a7f3d08032080101f002cfc808864e45c003c080030138958c8068080155f0214f4814a080080501178080cc0801e2500e4c88066080177b2c86fc800a080a46300025880660802e2500177c800806791c001c0800bc30b5b2480ba,
  0x8001c901a82882160800815071af4833008015d7005eac8222213fb8003409d890002a61a5d4001a0669b8007c08011d10268b08008080cb710063808016080026b038d3c8044111cf4003a08002b300d548805a0809ba100a884805cad8d54007008003b9010974801a42c2c8009408010c10109b0804a0810b55004ba48034049ddc0018392cdc002a080007f080015d45c631002a51fb7c001e09f8a0004408006bb007aa8800c08000830ff1008012423934003a08006a1107ec8802a0800463004e0c800c01b5dc00620802173002eb8801c02430000480839a4b0000f0803c080002f0c9b588066080107909642c80668f69a0003070c800004260ca740162080261500409882d848ccb800301a7038000c0806c9700181080040805f7b000408806c442c50002a569c640204080017b0623f4823404c53c027604e000002c050a580018,
  0x87b63700015c80a208000430802c880f00813dcf002058814c3fe980020408005cf010b68846602ea640044080024bcaf28c8012039d0000340827d250000a880124b666c00369cecb8002c11285000060806e95005c14801008001a511d834801e0279480014ce78e0000a7844ac0036080043f090de0800e62047c002815423c001a08156bb001000802e0f5fdc002c057d9c005e0b9df0001a022cfc000a081b36b0000d88222021c3c01f408013f3001c8482c88442e4006c0802fc304868480aa02a9e0007c080c8f9000288806c0800eb750f79080c00800e17027bd08018080011945ba60803808123e90001f080302d7310001edd80840012080e383000410803a0806f61016ac480141532e4007e08046a9003ed8800a080034708003cb0126fd0018080944f0001bc80560800ceb0433d8801e08012790c535c80820800d694ba30880389238580018,
  0x30b1c00360800c890015c080ce0806ff701226c800c437bb401420808663000b588228288e28023a0d87740008080732b00bd8c808a0b5220016c08032ad0377288216080032b006564806608540950000f0801e08fac3900003c802a08271e7000cc0804e0800061906834808c080003d0bf93c800a082b1d7000078802608004e10eb72c8006210320003008170ff000bc080641344d80012026a0c00080841b9100004c800c76942c0082040a88003068d9a8002c080022d05b930801e1466d400c619a5280126039ff400ea430df800fc084d089000230801c08007570054a8810a07a8540102c5834004a4b59ac8005e034074001e08001fd017100801208002a502b7ac8024080208904107c80500806c3500c154804002a56400067acbf8001e0353c4001a08023f90014088010080f8770008e880080800f1700722880220545f40024,
  0x80496300aca4803e08661ff0000888036367abc0046080b5d50002a080aaba1474009c08004c1023e6c83000800dfd168ebc8060080b50d00158c827c09c7e4007c08004cf0452dc800c080327b03ca14801808004b100ebd480ae080c51d000180801808018b32344b0802a02133c001e079ec0002621b264004c066b6400842f0b5c0126080015b14551880621ca47c006a083c5db0002708048080179f001fe080185c35b00018030f00001a08069a300a4e4801c08002dd2ac77480d808025bd014e8c81f408bdd070000a4820a08004cf004cb88144080142f0018a080240801faf0ef3a8801e080170f004f4c807008d127900005480420803f3d03166880204ed298001808430190000588024113b40000c1c19d8003a080092f14dffc800c09802ab00002480421ccb780092080005308003291db395004c52fb84003c080016fa8c5dc806e0db038002202c34c0018080808f00174c80b4,
  0x8006ad080094300262d01c008000a3015d748012049e60000608003e503aa4c800608003df007698800e422adc002e0d377000b608005cb00908c83e80800cb9075fcc804806da7c01a012794c005a0803607000550800a080305b02ff9480ae08045c700b2e0806e02a99400580edfb40066080c7cf00298880240814aef0003c0800e081fa6b0016848024080348b001f7c8016a7f370001a0829b3d00005c8028022194000c14b4dc0036083d09d0000d8802408008ef008ca08026080095f008d1c80700806bbd00765c802c877c9400b408249e900009481b46e094c037874ebfc00e608010f3003530825c1eb5980188126d880010cbf598001418f4c0004e080bb1f002ffc80280804d3300033c80680800773013f54800a08004810d2ed080122fb23c00123ad988001e08000a3064614800e08529ff0000b080480f3a4000300808acd000c208012080031d00f9ec8034,
  0x800581003ec08022080033b3bfcdc80260b6ad00078080004faa974080f40803fcd0488b8807e15a98c00b6081087300017080fa64586400069291300074069968007e106bd4005e080035b00f2708056098cd03000014808a12733000960801a2d00130c818c6ea1dc002418f1b400220800ae721e04080684e0a3000100800377354ab080d80f97e0008408006c500f1f880ec080224f04034080220a6e24032a080a14100b7d88048081b7c1000108802499039000e40801051024ac8803e38145400164fe5a000060814f15000f24801e08004fd00e2f8801e08001994812cc80d80807bb301401c801a08053e900ae38800c67dd2000240801ac90009f88070080025f75ae1880300800ceb00a0f8803c4a6520003e08ea2210000148030081313b0031ac80880800061314f4c8006179aa8000e484d44005e0804799001050811c05ff38002e20f2a4011c,
  0x802e070013448044080006b0652dc801e0809c9700db40806608003d105824c80d642a4580002080a81d0003ac815c023d2c00d608002dd03ae60801a039e3c0024081da3b00011c801808090c500506c80047aba7c004e08000650ebd70806e13469c02f20804dd7000b1080e0080e8db00169080b80804c15001f20805c65d058001c0826867000ab080501979f000ee0e004c011c3214c400220969fd30000188074084d9e30002b0802e08009490030fc8084065eec01e808021b5007fe4802a0895eff0000b880060275bc006a03f6a8009c08007550b865080680800101056320808a10caa401c2309e4801ce083932900009480760800aab004d40802611141c0028032eec001808070750038c480a86252cc0020036464004008001850811ec801a09a9f0006a08003050dfdf4806e080007f080028301f401001c080127d2b408880ea080019108003fd025df5025a04c2400180,
  0x80139d000e38802a07f244001208003f19c21b0800c08000c5080016704c689000a081c4150001448048084a38d0000fc80180800503042a8c807802dda4012e04071800b86efef800ba05a99c00084e35bc000c08017ff0009ec80040800565008a248044516f5c001e0810111002d80802a0802e190017148022569058003e081333d001b94805850e5e4001a08052c9027788802e1eb69400c603e0a00042130734006c08624a9000114810402ae84006c080006704b5b4835a0804d8100079083b20802263000ad48012b332f800560a0dbc00161725f0005a618a14000e36988000300815aa50001a08066093be4004208003d7229ed0807c4ab9680012080d4b100078c801ea05a08002a8114dc000808000f10800557010ffd000a1df700014c0803637001a4880041d7d2000840851e4500007881ce080b80f00090c82be3e7cc0001e,
  0x3f5400012082634700015c806007094400389e36140012710a280094021a2000c80800f47002e9080cc080bd9d000748804c0286e00048081b52f00105080e60fd3fc02da2f56500026d884ac000a0800c8300bc70800e100003b202184805a08002b3cd20a0804c0805189013f38802a01a904001e0802e97004b18835c175dc0004e02600c00e802ef14001e08003b903c678802a0800ae50015848086080015d03b5e8800a080016f03abcc80ba946cb0000e0f50d4004802deec00483edff400120930d0003a08e2fc0050082642f0000ec800c122a1403000804f6d00ddd4802e029d480018151188006604fca4004807314c000208002f50140a8802e08027af001a7c802a080111500625886d8030fd80062080142f09560c80120801021001130802a1588c4000a08086090010f88024080073708bbc0805c,
  0x95864001008028df0070bc800c338694003e08004cf05d5e080f0080064d0058408024080006b0800269024bf901920831b2b00013c81600875cc50000248006080011b08004fd0219a9003e0822b1300007c800a08001eb02c9b8806008013c321aa2880960f6ffc022a08228b900026880de0800c83002a04809a2a63a80024619b00007e16137c010e08d7b7b000078814408005b31a3ee0800e1cc9e400280801cc90107c48074127b74001202f3380030080642b0006b8801c03c8d0005608097a500635c803ad7d45000807b6010001808018f50095008064080006b8147588042d9a2ec00081a739403160554b801581e47f8008a08009c707e07c800a78e2e0000c06c25800a208004bd0198e4808c0ba1abb000004803a080202d0082f8810a0807ba90034ac81f064281c009e08002810800301007709000c6e2630008208006856f7b0c800804426c007802f9bc0016,
  0xb1eded000008803a048534003c080427301884c800814ec04000a0dd4780002053ccc0034770dfc0008080de3d00203c804c080123100222c800c1c7424002608000495701408028080112d000cf0800c04d2380036028374001e0931b0002c0800161080018d010679003417f7f0003608001bb0b67e480380275ec001621baa80120080068507ba98801208006f700fe1c8018035ea4000211a310001c01b8b80060080161b108048802c01f30001607d6ac0001e254fac0042080014b013380801277346c00d208b4c23000018803808092030022b8802408e300007c02d5b80072080113927663c80c2081131d0002e0807002e74000b012f8e0001c080727f00079884aa0825ef7000a74803c03e1e400e60803b030040f0800c0801b7304191880460800dd3159dbc80380828aab00053c801840093c0004080078d8f991c8038,
  0xacabe8005203515400080817beb000154803ca2650c00ae0805419001580806408d96a300001881ac08003e5034ca08100294a2000f008003ad03e280801a08010bb0252f4802408006410a28148016080049300544880388c54f8000608030a302c2b480040d88ac002c080074f00fa4c80b407cb1c000c02bc3400ee37176001e8aa203001029a792401a823612401140802cb7014c04800c080f6cb001f2c80c804360c002a0cf68801a20800133aac2ec81ac331c84008e3e6ca000cc0806fe3001578801a0801093003e44800a1818c0001408034c9056e788012080089f06ebe4801615673800021d5bd400169f958800900800b4720a67880420802b8d001b3c808c0431bc00120801bd90106d8806a080ce51000114801a08227650002b0809419d4780042091aac01be08004bd0063c883fc080071f00ee90850408003f5b223f88060,
  0xb9b15800141328b0002a084be230000f480601106ec01d808001510ad214805008001150800233058e1d01ea080187104c24880080804541034ec8801e080e14300082c803408007cf00ffb4805c0853d1100004c8016080105138eb60806e08152ef00030481ea08415c90000908254080142f03c0c8801808005171cfd0880d60ea5dc00200801229000e7480400a5fd2f00000c8024025b8400a8dd26a400b4080060d017ea48020080770501758480ee0800067462ed0802cbd20a8004e0800d5504a43480460801f9d000ff082841096e8006a084c10500003c80781b9b1c003008012b90581ac800208006b9036a60800a08005270e79b4801e0dd4f0000208008bf024c4c800629780000d2041504004608421c700009080325f56dc00a6080ef7100012080860800949005dc4801008004095645c4815008040f90004ec83cc2ab7fc00200803923003914803c43b80c00360279f80010080119b0319688038,
  0x68f3c003408082d50001d4809c080150b0182f4805407f98c00c608002e716d29880c650d804002a0802f83016f68805c08011fb009200806c0802b6d003c08801c01e4b0019e2b1f1c000e048728000c0801499020a80801608010fd007a3480440801a170018c4806c08002e3080044501111d0006080028100c808801201b8ec00820858c000120800551dbcaa48390098e7402d0071cac00020220e800180aae5b500000880240801e25005ce0809a17a2ac003202ca9800224e6a4400263a1c1800180800251007808801208050a102386c8012074540001640fdf4000828fb0400540847be500007481e40c129c01c20800b570099f080f602c49c0038ddf73400220814e7b000630801a3a4ddc001202d868005a1c471400be08b273f000048801e144a2c007e08024af000b1080da08c32c001003929400a2,
  0x23b18050807f278014408003370047a08006bb03a4002a080017f07bfc0806296118400eac50e28006c49d270001808b69a500002080180815b290000b0801e03dce400780888b2300003480240801d23003fa4800a08003f1005e98804a0a5454004046cb54002a080015d012600805a0d8bc4005014a8e400a608001250800295042721002024a660008442b6d800900802fd10210b8802a3d348400121c0d80000608016b50d50a4801008015cd07c4ac805407806c00f608000ad03a5c080300801df5007320801e080020b018624801a080035500a270809c08016250faf28805e082647f0001748398080035f44f51c80240800ce500215c80123190a0000c08147830001b880280806901009a38804417f0b000060a1794021c37c91c0022080739f0002e8801861b10800740806e9f001e7080a004869000323314e40358080177b0010ec8008,
  0x8019fd20628480b4084aad100007482bc0800167017814801e080e35f001f80800e0800655cf502480420806e75000d60801e03fb6c001008031c70004ec800e080005308000c720fb8900060804297001004802808017b300f8ac8018266e2c003606b970002c02ea9800c661fd1400be0b3010003c12301800b408000c7080010d012cf100982312000010d9e120000270b14c00120683380034376590000e080121d02cb34818c2daf64028e08000b592a500812c050648002408001a3174b20803408552f70000d8803c0800ad91ff38080063930cc00b40801a110979748072080224b003eb880660800841143664800608001370143708002080007f04dcbc80344af46c00ae731238007816ab3800680add3e7000008800a08010030011f4803c0881dc0024080894d004fbc813811ad8c00800800c6106d7448018054ee4000c08006df00659c8022080010d01f7888020,
  0x8000b5080062f02abed000a08029ab004710803e087060900004480400850fdb00023480660815a4b000348801408009f50154a08018080016100a150801c082060b0011888024088fd83000030801e0802b2701c224802a14ffa0007842045000c0068d9000440f89f8000a022efc0012052ef0003c03733800248bfd1000300801253001290800808006bb00244080480800bcb00fc708034094f380018080085f117cd880180d33c8007e03d0ec017c08597b90000d4800614a448000a0800a39026784807820af8400ce1c6e9801426e58540024081af7b001104800604b9300024080076d55b108803e081780d00059c802e0800aab1e33f080540806ee900da888048080de3b000678808a0828b4300078c8042752a0001e0080003d06174082d604f3ec000e147e38003c080010d022c00802808001a50122108006080576d02ac6c80b0080c14500071c801e03f6880036,
  0x800f0700cbc480120805c77002328806e8765a40052085c0ef0000a8802001c8980010086e1fd000078800e0818757000544802408279e500071c806c080217d000814802a60a478017252f1ac0152039ca005400800655006b6081f608001c900f804801ec5bc38000e111be40024ccf7c4000608005cb0030e8804608000df03645c80300800bfb07fca48018533844003c54b7240014039c2c0082086610300022880260801feb15ac84800a08005810710e880a8080cbff00289880840804c4b005730800c0801afb000c48805c039b80004c022e4800200800bb70088d88016029a6c001401efd4006a080047f01d88080140800647160738802a4547a4005a08003fd012170801c0800e59732fa8800c08001392dc00080300a3b6000121afdb4000c0807939016cec80aa0802ff901b2b0802a081005100065c84bc06239c03b40801b73005f84803a09ac680002,
  0xfbadc00460872a990000a8800c08d0c0001e0809e0b006e9480260330880048080c1ff004ac880cc0805093007c30805ad4591c008e0800a7b004ec0802008004fd16f0008064972e2801c808020b109c3a8817642a0dc0120296cec010c08000e9017964801802a1ec00f8080067f9ccb7480304835a40046080b49d00a5a88038b7e0d8000a0804333005ed480421a3d3000081999400016045204000208987d10000708006041af400240801da700c41c80ea08000530524f88022080009701a8bc80d408332fb000734808808004a93c6a2c801402d79403d20802e7f02c7a0818a08009d9b2908c808c080f8ff0030dc803432370c001e08cc5b3000030800659d33c00720801f0f000a208006080179b002cc4801e79051801b001e2e802f414b8f00014020b1800060802e5b0045dc80360a9730002e08000ef1342748050080556f0007fc801c,
  0x40d940018080193300c48c800e0800481011aa0802e4ca154004208005d5043440802c067e8800240c27e000221141740038766984000a0801ad7027ee88036080b46700143480561250c000b801c77000a8834a80005a08015410359ac81e0094971f00000c817408018f500dfa48008a82114002808081b300fc2481380800c3103798c82767318f8007205c64c006ea8b0f80018080560b0015f880a0317f2800087fdbb8000a04f3bc000e0800407010bb8806c100033d025520801618422400081b3ee4004205f360005408125a10011488030087bddf000028806c08016c3007e8081420803235001af480863b4130003a42c294005a1c96f8027e0800a21b7f2b481a80802507000f54808608022e1010e70812c0807edf0121288088080f0d3001d588006023ba4011ab963e80014061de0000c08015970c5c188012,
  0x124db000180a2400001e3b9a940060080259f0517f480220801fa500d8c08018080002b08001750832b1007e08002a10a0254804a54fd00010c08015f70412088008080da5d00026880b40811d25002b9082d030b35003bad7bb5c01007d1bac001808007db00bb2c806004830c001e080013308001e700ea91001a1e9bcc002817edac00440b556400e4080112d27d094807c5d5c7c00420800bcb14ece0800e080058100e8fc804c086329900003c8030708e04002c08f80c900004c802a0801b4f001760804c08003b332647880540d7ee0001e020f64002607a22800666dde24000417295c01c40803637039404804608002ab02553086ba5bf6a400060809d2700033080420e070c006e0800265290390800a08003adcf2a0c801e08000ad08002590ae6c1008678b13400ba08007db1198c08004032fb800146d3bd0003c035918001008032e90007988006,
  0xbd4dec008a6c9d60006c0dbad802340818643000ce081fc080370700c7f880982ec448000a78893400120800107778ec08030204360005c08003470155988046080120d01be64808c0848ce500018480ee08009fd026e08819855126800e659bbc400160800ec3004b00814cc17c18001002665800aa0804273000704800a05f160000c08019db008d1880aa08447c006c080454900f07c800608008f901a7508006085256d000154801c01e39c004a9f4f88008a3d00f403ac0800b1b00362480360800665010ce08060080124701446080500a61800016088bb2f0000fc804209355cf000030805c1065f802b6080022d009e64808006898c0030080380b020bfc8040044454001a08105a10002a880040802b6d0006f0806e08057ef02fbc480040800655dc9af4805031349c0004064ddc004239f480001e84d8cc006003f6e400aa,
  0x81bbd700008480240800b29006984803c085db2f0000cc80680805beb00088c807008472e70004bc873a0543500064081e5830000d88036909ccc0002080f3590005c880760810e65000174801a080018d080029500c15900400800595003ca88014080417b0038b080180800977085d008028bd159000260806fd70030ac804808396530003bc80a20803ae10231b081001c953000c00807e910019b08008080009d08003d101db01002a03822400240803bad00c76c802e07b9d8006c08002e3027cf080d21f1d9c002a06ebc8051008002f90362b88020080076109c4d8803008001cd07c858805208051350093fc81b69dc218005a09c234002008c8aef00001c800c080005905c49480240e351c005808024af0068dc8042693ea000081a5ff0009c0806f0d0059188018027d28005a2aeabc006c080029501237c80a8787e44000a08013f30093d8809c2bb540008601dffc000408003b9008cf4805c,
  0x800029080022326c0d5000a08021e90f46988054080015d0185d0800608009fd53cae48078080a5290006e480b60800fd9003c28804608046c01a62bbbb0003cb6b26801a24268dc00a2107b5001aa09b252700000c82fa6ca908002c0800be1002ab0803618d984002a081e0070005f0801c080058f1981988006080046360cc9c800e0314900060080a76500643080220d1cac0032c5baf8001006b0b80026076e340066080009508004fd022491006408f6a1900001885420cf454005e42b628018cce3d30005a0802db50052bc8086379a500036085f94001e0641c80018080006776a158800a0816087000324801a080332500d9f0803c393f98001e7db2a40054238ce40010066f0c000e080051103e2b88052aef8dc011c0b3e94006008006790c87d4804c083412700030c800802dbfc000c0962023000014800a0800125113e38802a,
  0x808cf300033c81140800b4700735c80e0071aa4012c7d830c004c1487ac002c0828fdb0004ac809403a1c40032076e0800280807321000258806e0800be9004664805e200000d55aca080261c43cc0010080427d000b4c80920801bd9120a10805a2fec04009c4ed1bc00d21dba00030c08001d3046e388004082dcf1000ae0803619f3bc001819248c0032055060003001f180001608042c5018a4485e408000b3080036d0504c5000411f43c007e0811eed00061880181000335046308801ea57ac400324adda800100802c5900106880120a94afd00000c800e08020ef000788801c0800139052620800c080010701414880500800ad9003178800c11c890002e080020957ff6c803e08005a71482988034077190006e0f138400280989cc500000c80060800d0109b7a8800210990c00283dbf9c004e1a85d800c608007cd004b24808408003d16bff948044,
  0xcd038300000480ba08036f700fd2880120802cb703901480d8088a07100002c80ea08004cd5aa4c0800a08016ed007eb4802a0800095023838800608008714dc754801e08010f300fc3080182b4e20003c080201b0037f880c2081621700163c80a601c12801f205009401680837e310007a483ea0825dcb00015080260800bc3013da4802a564070009626ff44005a080b6390024d0801e0811351002204801808130990000d480180223cc006a3068a00020bf4320005a081a0290008848162080684b00f5a8804c0fb31000260bfd5c002808012730165fc80aa08044ad00c0a0800a0805bb1027564800c0801b550538a4801e04b168002c08002d7d02da0801c01b9a8000c08002bd0053108006080008b03f9e480680516ac005e08017c9007d888192080116301280481529b4df002200800df3016770802608518210000648028080025f5a1a7c800829fe3400d80831b1d0002a4802208237f70012f08126,
  0x80b8130001e4813608114bb000888840808030ef004728802c08083530091c080540806c7d005df88058080501b001248806c08000890c53108078751da000f608005930034d480440802a4f0250dc801e0802e570116b0806001d930000c0801de1018c68804e0801ebb00c9c4802808044bd0268bc8056054e80003019022000160498e40038025454008a1ecb90014e080dc310004448020b264b400ee08028f7000cd880600801843005d7883fe0801b25003d5482940a29469000014804018efc40038080e5a50026fc80760800f175b14a8800609ae2c500000c8014d89d1c002e42d6c8006608005090d4cac801237417800020800191beb7c4802e01d1180086afdecc00d8,
]

theorem S0 : RSFrame.seg 52999948000000 52999948997582 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510441400454010550404101051050451540514410010100540014054110410005510410104511540411005014140440010410004441545510411010140404414050150541144011415154411400411450110010401500000154411005415440104150400015054004500404410445054450001000445140500545015415055551440451450454414555504551055554555054555414550545555115050555411551454554551455555541551555554555454544545551555451451411555414550555555555451555555550455515415455555555551450555555415555455451551555555455555515555554555555555555555555555555555455555555555555555555555515554555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999947991808 0x0 D0 7633 = true := by decide +kernel

theorem F : RSFrame.finOK 52999948000000 52999949000000 52999948997582 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510441400454010550404101051050451540514410010100540014054110410005510410104511540411005014140440010410004441545510411010140404414050150541144011415154411400411450110010401500000154411005415440104150400015054004500404410445054450001000445140500545015415055551440451450454414555504551055554555054555414550545555115050555411551454554551455555541551555554555454544545551555451451411555414550555555555451555555550455515415455555555551450555555415555455451551555555455555515555554555555555555555555555555555455555555555555555555555515554555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999948 * 1000000 ≤ n → n < 52999949 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999948000000 52999947991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999948 <= b) (hhi : b < 52999949) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999948 52999949 RSData.cov b hb hlo hhi
