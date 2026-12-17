-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065401
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:34.868748+00:00
-- url     : https://prove2.me/submissions/7be24713-1e3b-4ad4-8492-079a133075a0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065401. Every even n in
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
  0x56d18003201b6dc0012080042d00a4f0800c08023ef0c3448804608053db00105c80123f0618000c0800a7f23f1f0809e0828057000dcc80c0a5bf0c00a0080044511271c80420818445000e10814c080c27700062880460803cc7001494800c080036d007644804e08284e10004f88212080032b4500bc847a0803a1305fec080280855c8100003080600801a050a0e90800608a565f00003c802a08a2a3d000030803c08026350b1b288098080019108002d7021a19007e0801d9f02a40480ea080605f0040188022080a8b5003654804a0f0e0000060802ddf0033ec80b8087ad4002408008bf00273c805c082fd5b0000648016171eb80050081da0d000098801008003130099a8801e08002ef0350dc8074080089f56d584807608008e116921880200801855008ed881cc0800a7b006570801e080003b2c096480500813a17000164805e0289f8001a08006b90080e4804608001cd018af8804208000294fbb0480487d9784000802218c00d2080037300d070958c,
  0x8000c708001610504c5001e0221c8003c08000c5cb4f80804e04c9e4003c1f2974001602454000ae2a05ac00180a8dbc0006227f58008606050c000c080241700be3c80840800a9f00295c8016275a3000a411e2c8002a0807a5f001504804e1253f8007c0806d39007860808408010a50018a881140782d001680807ca30001e08350080028d00b480800a21de0c001e0802abb01c29080024c76ec002208003c7277908802408009fd012a208044b62228000c181000001eb7139400ac0802c9f07da5481e00800355029064802018a85c003620b6000084082697d0005c8806c080002907826080ea0b587c001601c860008a08002a505a984802008cfbc015c2bf0b402c40f71d4003a0800c8901a35880669fd5e4000e083e4650004f080d8080071300a280805a0353a400460817d470003c0804808c78e3000030800c,
  0x8003fb9ab4c8805c08002f9019910801c08015430026b8801a0800a8b005a1c8090bef84c007824b704003c442b1c000608003b94ff030800a0234e400128d5cb8001408084af0002b0800c0819afb0000f880300801bc5021388800c08014cb109ac0802e0800b1b0170ac805a0a14f000bc080215f06d7d8805e3db45c003c0cbd6c0042080107b56700080aa35d1dc004808015d7002e548214297b7c0296080972b007ca88022080028d08002a503adc500560313b800d2031d3c0018599c5400783d8c1400420817a0b001ab080540891d0f000038802a0286f40004030c6c000608020c5000780805ca2a3b8001c080015b011850806c0d2b2800427682dc01f4032dc4014e080020901a85081d0080d709000fd08058080172728d8e0800201fab4003a56a888000c080616f00ecd0804e0803457000a1481b008051b900071481f42da354015c,
  0x2203c00160811b550021d8803c0800f4f0af0e0806e080111510b46c801025ba5c01760800d21006f88802e0804e1700189c80020893d4500009880a675a254002008da4bb0000648022080886700b9e8801208054110008dc8056d84a18002808020e30015a8810e425e74043ea6d9d00170069b5001061e63b400140800cb501083480060f127000d2080098f00fd84801e06c07000280c6c00005a1fc1c40026188900002a08356050001cc809a0800bb9419dd8809c080000b0800095ba1bc100300802f6f000de0800c0803b8901d35880260800653004ea4803c02f12c00167d07a800140804e1d002d50804876b8e0005a080a1ed003f748028092f7fd00000c800808b0bf7000014808e186930005c080137b0f3f28809c08012fd003200802808002f504209085fc05ba98006c0800f53001ae0801c093048010e08001370df074800c04914c00ae08011c50015488018,
  0x8000651201508002080338300b45c8028081a593000fcc80300f6d8c005a08024df000a98806608053ab00285c806881c074011202215800c8108c98001cbf8740011a08058d30007ec800c0800191012a8c800e082af8000605776c009c08000490a3fac80040840e9b000264809608001a300a920830808000fb0ceef082a6561a540042080298f000e808040d6c200007e05a2c400e408b0c2100002480422d7e7800023b1334000a08024cb0b5860804e0800295080031d01c0a5002a01bf30009e08175a30018a4801802f6a40034080268301032c801edc1ca0001804c89000720a6a2e700000c808c0772b4003c3c2ce4002808071cb000e0480260c986000520811b1500081c810e08001332bc7a0820008008a50de6e082b8080384b0007d082200800833014a9080080878e05000160804602b5240066082641f0006a880180800101023fb88014c825100036,
  0x80033702f0d080cc080bf33000c1880e40c4ad004ec0633d8000ca44f0000600800161080040900b041001402cf38004608004c700a4c4804427344c0036560788000608058150013b4802a082c6dd0003e8800412849000380a2940006615f164007e08013c30084c8802a73855c00ca0868ce1000030802a0800089042c5480380dad04003c0834d6f0000dc80a2212590000c052ad80010080189b0a49e8801e048594053c1ba81400480801c550055ac806a080416b03c540802a0da994005c01eb74007e087fba900006880180198c800120803c53047644800a4375b0002615a9fc00280805a7f028b6c81a628160802dc08043f100b3508010080b70d000270802c2f9ca8003408cb16b00009080780834cfd00006080500803bd1000ec0805e0800f5b01f7f4801e9b4dc8001a3f4f0c001008013f303195c802c02dc140076,
  0x474854002818de2400087410940022080395b00105080240800ddb29c68880da0adedc00220331500048248b8000540392280018080f2f9001368803c08016690074d0800c642ca800560294140076080e705002280806608052ff0038f481620800c77020e5080500800313ae26f08030081497b0000b0801c933168000e08018a7000aac80942be09c0008080ac1b0013c4805e080010703d27880620800cb90065d480a0084396f000084802408005c900429c80b48eb1a4041c08010e700166c82a60844beb0003508034089dc9d00007880080804091013c788004098550002a0804121001164805408102fd000ccc807409339400a8080064d0af7ec81902aa524000c0cd0d4004a54fb90000c08008db02c5888066026fcc00520804e9100dfc8800608003ad117b64805008000df04784c8028080009d08001f70e147500180800a1f092814805a08000c70294a880600842f43000348803c,
  0x80041b0173d88018080094901383880240261d0001c0801b5902db8881e20824b6f0001b480249ae854003a08174550003a880200668c800b40800071135650803a08000a708000fb024ccd0048a7f364002608009fd007540800a08003f1b0487c800608001b1019f20803201a32c007808064010006ec80180800e0900119c800a0805d650002b8802405ff400024080015d7950188048080092b08b548801202e64400961c98780122080121d01695480a008000f13803c4800c0800af3089ab4802021712400fa085578d00004883440825f9100014081ea471c240152080344505c1b880480808617012e0880483ad5880064080044f01bea08030080006b100006d04dd01004e0800745013cd4803c296e740018085e56100008480e608115b100215080100800095039ff080020a34440036080a2950033a080460855e770000548170c838b400a21de330024ca8b078033c46a1e000d20807f390002bc8084,
  0x800649080100803e080ef4d000d0c800c08517990000a4800c085754004c08028df0193d48008595bac0004080114501fe5480080800ed116c024807c01a73c00187c5edc0078231b0400600d29fc00060818d00008171820000c08002bd9baa28801c0ad4f000c8b6284002d0054fe0019c08069e301d088805a042324026a0738600084194da801fe07acc4000e08021f5005fc080100212a0000e5f88ec002208005270033c0806e52d84c0070080131900201c802c081f8410006dc803c1c9f3c003a289140000214dc7c002808004d51afeec8054a1b89c002c3a7d6400600804ffd0367e48054c910f4006a23eef0003e3fc974000c08024cd00145c800c796b2c00360809ea100452880522de5ec002033ac2400521444b000e008001379424d08144080008b3233c88570,
  0x82c8070000d4802401c2f400465a13f8002c0334900028080016f0564c080980808d8500323080100803f0b0013b0801808498bf0000c0801408034c9003c58804008d78af000048804803e508001e08002bd02ccf4803623d36000080801655000c50804208007b57b589c809a01b8e8072e938f14001615d89000800800cb900b4508016086148900026480ba08033a1054bd0800667bb4c003c08040450009fc80120800d1f0383b8805a9ad85c00c80f2bc40058160d64003e080933d001268802e080247d0a812c803808004a30052b48018080622700084480220800af1002628804408000130d68d0c00408002d7014238802c7102d0002a01c87c0082080157f180c18804a0ee814005e080c2d500019880380813a5900036887cc080005908001af048301005008007cd0a0d20803c080f7cf004da8805a4880b40004080452b0011f4800e032830002408006470d4c188190cd19580054,
  0x819b3d001d58800c01e0f0004e080235305645480720808ed3012150802035017000100803469003cf0803208002c500ad0c8018a47e6c004029427c00185d06cc00420801915257418801e09d6b4b00000c8014089023500002c80721c1bc000062d53a4000c354044000a08059570070f8803c080015d76773080a408000c76d7de8824c04b430012a102ffc00da085d67300012882a0054cb801d85c68380006080217d028fa4803c08008231ab80c801e08058970022f8807a080049303eecc801c0b43e40072490e48014c0801ca501483080c609fbfc0034081ddd10004d4801e02c1600036080759d01160480a4080039755fcdc801c08000a3080015b09a1650032080489b001c7080361cf694014ac88f1001720801709120594804a1aa12800a207248402c4c4bf04019c0472d400d20800e9b001590801208cde7700005480500a0dcc0018,
  0x302b140032080004904e0d08040543150005c0837d69000478803c1542e00036cfe94400460801951001ed880060802221006bac807446af3c0012080402b0300b0807006969000180801e250050408072080f64001e08265cd0002a0803608024f706a59c806003ce6400201a42bc001803f26c0676080080500538880b60526ac0022086a5610000d880060ea114002c08003010079ac80d808004a317eae48016080119b045e8880120806ccb002f1c80a408005cf00b0448004081b63500051c800c0204cc002c0820ad30000ac80641afb1400608c1edc001e08000e9025f80807808001df0e8cb0803252e1e4004608016db02076080140389c8006608016b500c55c80100e952c003608309410003608020080e90b001ba080b4cda85801da370d3c067c03bd5400e60800aa9002500800408013df001728802a080049d0800617007615004a08004630201508064,
  0x8007db001e3c80121289d000321f159c001808a37ab00001c81ea080009d07ac28804455258000580f6b100020a7b7f000caa11aa400024782f8000aa0101c002c080214f007f8480c40800e2100dca4801208108c100012080c008001a5040fe0801212c7ec00484260cc000e08043ed00853080d808078a1001f608130080076d08e3808158089e771000070818408005574a80f883f20804253000424800c080299b006a9c80300529f4000a080005308000c7435199000e0800b470276ac8022333138000c080581502bb60804e080b8f700032480ae080580f002a188020080033708a7d880b40604400028394b90002606e0fc00102dc65400360800c77004098803e0826a3500016480640801c4504f4f4807e03d06800360fae5400502935fc0018024124003408806d50000b480267e0f9802e8463c1804cc08005ad04b78080bc084ee4d000128800a,
  0x85545000180800cf1120c608176080af43008cec8148080055100d0d4806e0800e211aa9288034118560032c029f38001008003351b7e48808c14a730001208010b1008b54800a462e28003e447b54001c0d6e54004a8f45b0001208210df0002bc801808002cf7a2ae4805e0800067080013918ae01037e62accc009608001cd033cd8802011f45801c64d79e4000207d5780004028e00004e080021d0ccfb480320801d3f000d00804e0800b2903d61c80040804f850302348062085aa8b0000988042080a5fb0018dc801008030c7001c8c801a08c140018a0800371008c1c815e0800119080021d0576b100960cd1b03000004801008007ed00cc9c80080a0d9c00840801d23016094801e080025fa397b0802a0f475c010202799801fe0803e11033cac802208023bf023ad8809608002e709d26c8072088aa4b00004880248067600038080025908003ad014ff100300800737014f3080340839cb3000258814a,
  0x35c3d000121dbfd40014019ffc002e07dd1800020800089042554803601f80800641898d0001a0805d6500805c80040c2b44004e0807db7010f0880b6094596d00001c800608019cf003200801c0808c53012918802a08005b303c5dc8008081c1d1000134802e024348013a4f402c0390c856540412083b50007a0804d29001b04800a0896e2f0000d8801808002b300cf18805a232764007408145430005ec805eb244c0003608016d902b29c80740800e570d45f48036c7820000be0800fb34e458480260818bcb0024b880040502b00012081000f0057b480120804e050016f880200800c5f00dbc88034126540001e0800b8d02643c806291ad4000120800c9d0015a4808408003550097ac802e0cacc8001a15938c004c082dbed00012c80840801a89028d7c829463ad4c001a0800a13002cc8805408012c102b5a08028080035b00a3b0805a080486d0016ec8066,
  0x927c0006809f803b00001080b8080000d08004c7408481004a08061ff001774804e09ecf0002208127bb000894803608326a5000120801e0a4059300000c807208012791174808038040270007008001bb0843f0800c0801d231b79c880260800e9b0eee1c80820802a1d000ac8802a0efe2c002408110c300023480b60877f4d000140801604eb940024080ac610041f480180819b2500017480120800053852258801e18fc5400a408527c00240e4b74003402811c008c2c9e04003a42c22800bc158440032e0800125835d948006dc1cb8007819f9f8040a01e634004e023b18004603d3ec00fc2d83dc002a08004fd01b7208024080024b244cf8802c9872c0001c465eb8008c032ab0002a080010d00ed0480060800eb7041410803634739c004208313b500046080040804de10170b8803808000a303b588803401a940000608259610000e48042,
  0x8001b1011544800c08011a72e22f4801a05762800340801d750c24c0804a2c050c00ae0801a051305508016080020b1b6354801438fc840012087fe010001288016080a64b00a8fc811c0805dc700361c80ae0803701005d888070080018d0281b8813a0404cc00600817fb3000604808a08035bd06a330801608000110f2cc480200801ef7000f5c8010081fc9900036c80c2b3daa0002a2bde54001840df5400280abf28300000c804808003c70d9ddc808408036370012cc803e08002590f126880d22513fc021608000e5080022309bff902a408000df8d5760802c0800a1f04d72880de0800dcd1a462c8058020ff40038081db1500016c8010ca17b4003c0f120c00120800b930cc3908006038ab4001a080155f112f10824c8bbbf8018a080636d00036c801e0800e1d02a858805c03ca30002e080295d005b2c803c951ec400900800bb70105fc81f404f3ac02b809ce3c001c082855b0001d48066,
  0xe2ee0001008000470648c0803208087a9003a84803006c17c00160805f2700be5080e60805c0f02060c8034080063d0040bc805608018eb0031d08040081199b00123080382ee200002e080166f019c5c801a4f26d0025807814005ee0818c1700029c80220800acf002820800208001a501661c8030c48ea400240958fc004c01ae5c000e087a2db000040804c084e8dd0002e8801205e85400120800043066120801e08002a5010be4800e07ec58001c01f470000614621400360806c830002b88024080348b076d1080780443a000140df108005408018d70054d0800608aed3700007c800a0804ee900051080242d98b8005408001bb0900c0804a080efad00187c81ce0822e7d00097080ee0e98bc00440824f5f00006480582acb04029a080071f0194e882f40823513000d2081ec058e78001228698c00080815edb0013cc8028080c1db00171c8024c0edfc0024,
  0x25bf2000d608044a5004f2c807e3bcdd8079201bc6c0048080018d00ea9c803c0885cc00140802543024a5480640403bc00324a14d80040083fca10001f880140806900024080194902d988800459a480000818c7f000580803ebd0495c0800e0807e2f00df24801e83456800060db22c006c01ecdc000608cd2f700008880060809e510036c4802a019828002a085def500002c804c6d149c004e1436d00006307554001408046df000784801808021b30016fc8052080217d03004880080b9d38000a03a77c00563dc0a800180807a0f0117e8802408005cf0028c0804208000c706e4ec80280815233001be4846e08143c900387082d81d1560019601e9e400500808441002234802a218a40005a272dc4005eafee10000e0fe32c0154a6389c00020801d99002c38801c0800e3b14ce50802a080134926ceec800e,
  0x8000352a3e60806c0801549057f3880100d04b800380800ce502dc0880160800301b730b480061def80002a08010fd00738c80260800f25359f2080480800a63150310801c080148d0225488002080095512eb84801c63417c00a20721c8004e080554f00072c807e019e00007e0800455a66c7480783d377c00440801a350027f4804608002a111bb00800e58003c007e6f818802521956ac028608000a701c1b882b40801bbf00b81080e46a5b9800480800a6f004e9880340801c45050670806283cad4008e080b21f00093080420596940018080007f080013d051d450044133364000a0800089683b208018180001111bf5080260800e8f0023a4801c080055700cfe4803e0803e570141d0801c08049450019c8803008001fd095838801a04aa640054080349700a874801665fa90007808002cf0122a0803e080141b29c1ac8042091060005208372dd0000b480483f09fc001a08007b51416e8800c,
  0x8036bb012ed08020b3a2f0008a8e001c008a042868002e08000c10e58b4802c0805413002d44814a023740002206636c000c0eb29c0030021ef400f20800e2f2bfbe080303d97c000100800283007860801e0a7022d00000c802428fd1c009e1dbf600184080015d21cca8803c08025b100852080aa111dcc017412ae340300020d1400fa080a32b0008708246080246b018084802a2ea19000060800d790ae81c80020804273006940800608021d7003644801009b7a9500000c800e0801fbb01212880401e3498003c081fcff00048080320836240066080a3e1003df0805827d6e000080811ec900023080580580e00054080378d051d98810408043eb0048b0806a01dd84003808010af0016548022329d48038643a0e40096080222508edf08162066164031c0d3284002a30c7e0001a0bda640018080033d28529c804e,
  0x8032770013388008080083f0027288004080014b080032b0205b100d40c7418014a080e73d0008a4800a0804ed701b48080241e8c28000c0800db701c920802a08d6c3900002480ec0419740028080005902dce480080808939004ae4804008043bd00f1d48074c03a4c04300c27cc00020800e8705acb8803c0f66b00034080037791c458803010ce180008085a48003608a96430000d480460819e7d0001808074082139d0002f8800a03fcb4006e08a778b000028803a0c15540186099a6ff00001880140801b4f002e00800c0800595cd430880700800b572b9f68813408004bd00302080de080b0e90033d480101bf17400060aed38009017fe68007a1e4cf400ae080534500059880108ee0180080bcc318002802a34800eab41a94002a7670d00030085017f00009080c0080177b0036f0816416c1c8017a0858867000194818a08003590800409004501027e081591100071c800a,
  0x738a98001208001cf059d84808c080024b028534806499b244015e080035f0e273880fc080010d023780803a02bfec001e082d28900009080a2043fbc002608025ab0e954080be38745c02f4080328d00195c804e16d7c001106ace20004c228cd8009008b3b930000a8803805e678001e08020b1005cbc80040bd30c00300cbe5c00622fe9f0002a080116900229480ee08029690032a080b608006ad01d58480be09b628012008003fd0ad4a8801802eea8000e080051b02203480648fa63c00ec79505c025e0801e710c3eb08208080021d7555808036099bf4000e08003b921b1f880667956bc001e08021c70039d0813e0a7c54006496fc84001e9a0110000c080570b00322880de080fb470002ac80980814a1d000e8c81320d35b800280800a8b3710b880260213d40028080103f0d98e4808609a4b00052080467f01b3cc8042,
  0x8a521500006484e608027ef00071080c60800fb51679e4801c17e5e4001207cdb800326e2b7400e2080044f63c7e08056126e840052080730301125080660804e2b00360c8026072f0800342009700018080007102952080060800305600c2480600806401015c84802a080969d00018080125cc75400660801da50014108006080036d4b6e1c8006080d29d000288800808044bd007dd8802e0acf1400de1675b0002a08070a5004c8c8012080058f017c28801808009a30043c8801a0507bc001808001e70486448006097838021c080040f024e0084bc08011c304c1c88052080007f03a6bc8024166a340018023784004e08026ef007d10802008020e700077080180809ac70013a080840812e4700174880160831e4700051c802a0802e3300f498803c01c0e0000e0801d1b19dec48046083ef81000498801e02fd0c003c08000a30800137154ecd00182ae9c40008080030107196c803c0800455078244800a,
  0x806f790039488014097baf5000010804e513d0400b208000a33f723080120826245000f54803e0800b1b4231f08046080024100846c802c4957c402b688d22002ac0fbfe8000694e96c003208153c50003c880880800971105f7880620803aeb01405c803a020490007214fd24000e0824fd3000df080600800bcb0091908036080033d0619c483ee088638001e043734000608002d7120fc08030a0c920005c2c4cc8007805a938002a0800f07013c6c806608007ed0556d8809c080004f3a11a080182de870001235836c00ca070938003210b23c029a1523e00022053d3c00066d4bb0006608329a50001ec800809a114003c0800df3057314801e213400004008001b71b4f808014a9b9e80010080bab50002588078643bd8001208035b700072c801801f44c00120803bd1000a50803c08007b507b048800c0800dab15e3408062,
  0x13bfe4003c0d3404000c0802c57000534801e0802209000888806c08092c5000b10804e0800f170f396c8014651cc400840805f63002f54801014499c001408006410875d480100804adb0007ec802c569414000a051ff000023e7efc0066472880000a080bd9b006dbc8032082ee1d000838806034719800181d50a8002e04af04000c08001370606e4804e08014bd005bc8804a1ca8c4003a03de000036cdcac4008008023d5004c348028080079d0297cc80f2110de000c4080022dcf5b988014021250001e086c9cd0001f48082080146f10d5b080124558740042019d8800800366f800be08001f301cd64816e05025001fa1b4c64032e0801b2f02712080d408033cb0006b8800a08006d30e3274803c08072d70005dc804a084ecd30000b8803c02bea000461272b4000e0802f05001378800c09542000f00457400004,
  0x800de707c7b8806e082e10500026c808e08000e50135c08092080099b001744800c08006f7007774801808084050009bc801e081e701000958801caa35e000de1244c40042080a0d9000960804a0800c9d023d04804c0daa0c004a01c72000a80804f9102c6b080165bc1ac000808f1f3300002c801c06d59c003e6d2be0003408002399b8218857808437f30000388042080112d029374802a080dcf9000d1080be080015d1721c480326db31000ba080034700943c807c02042401be0a0be800ba150b9c004601ae3800081cc01800124cc96c009a0803d750005408012200b2c001408211f700010c80640803f3d00126c801e16c4d0001a08006bb003424802208000c7070cc8800608047bf000b4c80a20815e99000bb88008080127d056948802445e5300004b4af38005a0806a9100cd2c8098084c3f700008c8280192ef402c00a561c02d63a0fe80052,
  0x99ec7c002a080492b0359a0810a080059316790c806c080259f003e3c806608014d5115af8807083a25800027e529c000a080d6af0001b0800e08008e9257a1c8028082c1dd0008dc801a085353f0001d0801209346c010008031610020ac818c084f4bf00009c809c0801459074bbc80fe0811a3b0000e080d80800509016c10809a08015bb28cc1481f211317800fc0812e690002a0804408006cd0e95588048939b18009008071050013a88046035bbc00a2088e53100007880de4c554c003e6e58e0003c144e680024080065b6fda6080ae0325cc0088024aa4004a05156000060804d9500035c8016319f680014080227f00200080120801b2f0022c4806c0b7344005208001b108005d1014be1007218074402ac0b925c02fc08005b341c26480fac7f098001a3295e40054080b50d000b44806404de4400321c2a9001ba112c7400360804b85017490800c,
  0x112890003c321d08000c080005308001250659a1000c039f1800c8080149900416883120806a3d00ad8c857c080645d000824804e080026549250080a0083c78b0003c080320806a8d00373c801c0829d400060cf108000801b548002e08393790000e48032080098f006ae881086a0c5800120803fbf000c94800a0800f7f23a000801e0788ac00300a1945100000c8050104cfc00220800fd1072780801a53a76c002808000710800161096355002a0800c830f1f68800c080049305c730801e08004fd390804807abd22a0018a080006b074184807e0800065053eb0c02c2029d8002e36080400084c21dc00820eb8a8000c0804aef0039908008080004305eb20800a03ab54007e0801357003c90803806e4200076080099b01358480d802bf8c03560800e7d28fb9883e403055000040802a8307570880200535b80010081c891000bb880722882f400360216180072,
  0x66cfc006202ebf8005a0801ca30081c481060805ced008b9881380399d8004e0d9df400b6082b0850000808078339a3005aa080c0d90003b4804e08066290002a0801a080012521c524804c080445901cfbc803008077ad00d4c48048080046902ee8480686b61f4001e08c970d000058801608006df02e3ec8026080033729a0208034135588004447dd10004617acfc000e02e0a800304dc8a80012080157d1856fc800a11367000aa24a8a400240dabdc010e08000fb0800199026f190334080065b002af082de38612c00ea0800a810627808028038cd00156122f34000e084d6a1000338804205381c0024080003d080007f03a46d0028a913ac0012056f58000e4f50bc001e0800a391c41b080a807288000aec2bc0c00040bde1c001808049630025d4801208000f10109c8800c08002ef08d9908006080007f1b41ac8006083235d0002288054,
  0x217ec000c08022730062c4803c08016251817f480cc0ac9a5300000c802a080cc910002588606080464500660c81b60803a87007260800e08073df004d14801880df1c003408001c105123480200803b9f011ee4808e0800b298aeeb08018d534200060080004308005ab080e2100061150bc009006f1d4001a0818ffd000140801c1828c800924485bc00069689080078070a08003c0800a8b02dcd0800408372bf0000d8800e0800d8b1f835c8024080037308006170054050054088397b0000a480ba0804aed000dd882da0801a5100bbd484ca08007b5003160800c0801d1b006e38803a04581c003e0800257019c7880e801dce8002c34cf30001808011ab0011c0801e080777100061c8064081276d0038c4801a0805d410014a88004080e53f002100804403d748002a080028daccdb48052080006d0c8880800608004cdcc77ac80143884840034c58ac400420800119a3e720801e08019990042fc804801d574000c,
  0x817cdd00077480c0024dbc024808082f100025480520602e800c00803c4f04702881e20240c402b6080dbb90004f881e00802db301e4f880380232d8003641c11400060ba0a0007c082c7f5000108804a24e78c004e9604d8000a0801ecb0035ac808c01b8140016d1256000020b5fdc00060800fa70253f0803007b190007208802010000ec801c080565f0008ac803209ae700018094940008202d57c000608011e71e13b0800c080e219000a68805a08001a500980480960809c67007d8880da08002cf02e61c82ac2dd364034e811ff001860802063006a5480e4219fd4007008138730006548050048c74007256fb48000a16aa3c00060896689000078803ca0b540002c0805f47004958801005d4f80012061c14000c08001990a05b4800c036e64000c2210340014080ced7001fdc806c08020c500127c8064,
  0x150014001808016d900200c81b00894a6900005c8022080038f0aafb8805c0805bf1007120803008000430e3180800a080003d0985a4804201dd48002408002571e41a080a86bd9f003f201a7f4036c9c1fb4002208833450000908084080050b06be68802001feb800340800407004fe0804ed920e4001408004fd005eac80d0034f4400020cf958000c08017c906ec608010080074b028500804e0803fad006cb4802a0800355007530803e92555c0024dac6b4000a08086390063a8801e5c6154000c3a0ee40018084c9fd00033c803c079854006e08052ab003aa0800408000e5138048805a1e9b94004888bc9c002a0800269d8a440801e10b7bc000c030ec400440bd11c009c49b2d40052080011b6674e8800e0800a9f22938480400804bdd0004bc80180801517012654809c1c173c00180800ce301d3dc80320835555000170804c08585e90000488036,
  0x800047080006d14fdad000a0812371002760800e289d14002e039468008a08001c904c35c8488080015d3a71bc81d808f5d400a408008db0d23048018080016718f3ac8010080017b1393bc805a0801a030009488042080e8370002948020163664000a0fd0500006080161500d224800608012df004d88801463ed70003c0800665010028801c033d8000bc0801de100197880340801f7b002e20804213f7ac001e08001fd00ba6080aa080178d08f504807e08035090053f081360801fff000bac8266080082300dd4884c6080015b00b07c80c00836dbb0002c48050121784001e080050322a8f0801e795c64002eb0ec3800b601a84c0028080ac4f00047480329cccc8007c080064908f0408012079c14005008002570cccec8066080872f00031080100801b31077b5080020800419009f2c800650000029db4c0c004022e780014037670003c08033fd009ae88048028f580012080f6eb00013c809c,
  0x902a0f000024804808005cf66753c8054080017f07389c81da123378001a084006d00011c807e080283f00ac18801c28e4b000e40800d1f680808802a706404002008ada95000044804e029168001e0858b0700007480281e162c0042394a8800ce20b484003a06e5380066080032900f00c833c29efbc000801d59c005a0802a6500073080960800dc90048bc8172080156b0025808014080080f005fc8803c08012af0029e080701a9d0002040800151092b6880661981740014080023901ccdc801876880c004608008e1009018800e0817aa300043c805a072c9800060d37cc0036080c491000400801e397834000c31f75400040803a5b004ddc800e01bda80022080b70500033c80920679a000a20447140094058e3c0006080044f004c988062064d8c004c0808e6300150c800e081bd790004f0810c029bf8020c08093010010008006,
  0x8086a70015fc803c3606e4005093a18c00361ba6d000100832fed000150812805f1e0036608006bb0ea77c860c6ddd340054080015b00d454802e080615b0006a8802c088bc2d000020802409ae0800240800265018cb0800418370800240514800080080010106848080160800a3100843c80300802a2f00c54c800c22fbcc00363b9b500018081f8b9001440805a0800e750722dc801e08001cd08001fd00d59100383624200004a17a68001406ab100034053dd80140204e1800220800f4304434c800c080094903bc7c81b808008230e9e948004176ab4003209185d9000010825c01ea6800ae08012d10122ac802402e41c01b008004ffac4784810281e2b0025a081631500017c802a0801877000bf8801e0812565000a9480064766800036127204003a142da000da0645ec00100800b9900135c801a0867f6f0000288030332ac8009a,
  0x800059740360803c066328007207233400d008004e18a3b4c800c08002f90091ec8056039b20013808208e50001d0804e08214ff000dfc804e13a798000475a47000080800727037460801635fab400080549340004144bac0012080cdd30001f88014080016705e0f08030080136901ff90800c02df9800820804a4500ce6480c605b9c8008645f94401660311d0057e02890c000a080004903a6208006055a1c0008089c00100002c8012080289f004e2080a0047d6000f09eb74001ca0820a25000e8c801e087da4d000110806604ec64000408010fd034c148012080038ba77eb880481cb3780024080023b187860802a080001f07710c805c080158f004784801e9f7208004608011a105c484803c080017505820c8014080156b0189c48060080fabb000c94800a0802eeb0063d8802c16970000a008dfc0000608002cf01cee48054456774003c,
  0x84328f0000cc80aa080458f000880804208558ef00028480040f0dec009c050d3c005c0b46f4003408004bd1a603480141ad4f403b20801ebb00291080560c3e119000004827a0800a850efcd0804808009d901a5e080140800313037bb8801e01fcfc006408010a54de5cc802c082d0cb0003448028080026900d59c809ea71370001c0801675000e88802a08011ef00e34c801a0319d0007c019b78032c0801b410f5fc080040909fd9000018802a17ad2c006803509c000608112210016588016080386500e994802a10c2d801b608011ab0075cc804407c894002208037f7000570801466d7d8001e08055b1005d44801e080006506197080100817645001d10800808000e9080013d01660100040800355004e18803c390780000808006c505203080040800c3100d4888044081c0510000e0801008001cd00e7c0805653b01c00a07a70fc0152080a28b00d730862808003a9264ea0800c081d1c5000d988014,
  0x8004bd006a9880320809af700c7b480240813b7900238c801e080055d0bdfb0801e88defc05b2c3c2f00316080481901446c80903abedc0032080025f030dc0802e021dbc002c020b4c005208003130159d880420803e8100aadc803e0578f8001602f964000e0285e000100809f73005b8080060805a17005e74803e543b68001c08001df06f540808c0800fb30011a880160f939c000c0a4996700000c8026292f580012045394000a082396b0005a08120195c6000b603a304000c08014e3058dbc8016039f90010208007cd0198e4829a0904d37000018800e1e334c05143dc7c400420800e272af33080361874c4001a25adb00024080110535231880183ea908002a286b9400121792a0002e03821400420835e1b000780803c0800529032a78804a01c1bc004e0843ef50000988030080083f0049e8804803f838000a,
  0x47c958001e08ce74000808001a514c2e4802808000e90800557019ac50006080463d01e42081220289e4004c080b0050021fc800c0377f4001a088f941000038801e16780c000403965400a8031434002008176a7000d4c802a0800dcd005f90800a024abc001a0bf8d8007c083af9f000510804a35ab4400220803161001008803c080005303af80807a0800c910069bc803c15d054003a080201b0062a0810a02feac01600808909000a8c81380a6296100000c82c408032590004748432028c50000681b9c4000e0804bdf022658801862c108000c4000002080008b80ae63400c08490fd0001d8800608001cf61249c80a0494604003208020e700186880100b5368003003d72800020e09bc003a08000ad04d7c08080d49a400036084db69000274805e6255a80024080d8bf0003308044a1252800060e6f0c002406157c0088080013308001f702538d0036,
  0x839e7b0004608198cffbf000f60800af300b07480061a682800180800709053f388064080008901b3c08014080c3d100015880460c3ffc001208b78e10000188020068078003008003df028a98807006cb2800ba0805a4d000dd480861d9c9800b20aded4003c081bf230005f48008068f240082080005341cd7880660800329004ecc830e080386f002e30823e0800cbb6110048156080015d08003550236b900d487f04000460801c3300a3a4807404126400460800c5f010740800c080006b07a05880680b7c580042c1c424001e08050e300a028806c0800dd5048140800408210f100079880300809c7f00052880ae086647b00009c80b00800e8f002b8480f0080124100196480cc04ee5400302910c40078087c40f0000bc858e080006102691880580802f7507ada88024080033702ff4080361c2b64002408000e501fd34801806f60c0056666970007c08023d50e734880de08015b500456c80ba,
  0x802225000b7082c60642ac008801e834000e0455f800300802d430039c88012047464005e080413300e6e8801a080017f018a4c80128383400010080007f0d2a2080240810187000348800e2843d40088081f5550016bc85041f308c00540814da300027c8006095cd0004e84b6f4001408126a70004048006097e483000020805e49d6f400840800409c6b3ac80080801337159434809c0495040018080f91d00154480fc29919400120800abd3514a8801e069ebc002a0800137017398801020a198000e0b9554001808a0a3f0000ec800a0230b800aa081f90700032c814e0f12d8001e14136c000c022c8c001a08002950080c0806c080e2c1000128804295f8c400f013e394009a05829001b04245f000080800083210d6080a2080156500d4e482d40800acf32e97480120800d1f121c50805c0811a4f0040488024080c4730057d08078,
  0x8d060003022b000002c080042d007ce8800608018f50020e4801611edd0007a080058139f0a4802408052b100067c808a080f4c30002208016171e34003208007eb0153b08046d2ee5c00140802ea3013f4c8082080048b011d78803c157f2000186316b0039c080085953aa0880ce1e989c014830225c017a0800805005d488168082e5b500007880120801951001a34801e60af080002080de7d00062c80160800a2144a07880bc08030df00050080181a06f0001815406000900807e01000980808e7d8cec001a080002f10be90808a3fce2c001808024050c6bbc80340800503040b6c80681b7dfc0006019af800a808075a700038880240d4ff0002408495cb00017880f4084a4eb00012081d00833b4d0001c0821a1bd3d400680800c3104b13c803a080003d163a588096093b4b70000248168080487900084c8020080023300cc64800408000c512720c804ad553500070,
  0x2494c013c08007270ae84c81d01e872c0088da99c40240086b6e700003c801e080154103552080260b07440006083a06900071880c60cb73400fa67a5080132125b14009035b9ec0026057058004608000ad20862c80500888bf50000dc807208009430c44488006080bd5f002774806408000f103933c808a080475d045300801440d218004811c1c80144cdbdc0009c0c2d5801201043f8017408006ad04ff60800a203dfc00b4062ebc016a0800869004390800622c22c002e02a8e8001a10a93c002842a464000208017b90bbea0804c0864a1d0000488014080011501d8a081120d17fc008c080615b0011b483040889d7100006c801e080014bd10be0802c0800b290055a8804626b5fc001a093c4b7000038801c3bf85000a848b34000260800cb90012f483583c7674004a08f872f000010810e0476cc009a,
  0x80065308ac608068588c50002e080006108000b306c775001a1066c0012015d280028c4cafb8011c0800a9f00a45080102da9b000140802417051838801c080060d0025b0803e08050fb01d2f4801c8a231c00480801ab10176c481b02a6f24006043c02c012634b0000060080006d08003cb04bcc1000e080004f072eec80880800593029e2c80b60808369008908806636868c0084508e0400ba98bca00012080035b0046fc804808007db01659480544f6bdc03ac0ab63c0008080a04f0001848024082ce6f00013c80060b0ff8001009a03800980800737006b1880100ad74800540802351015930800c02cf28004a082b77500010c81c21d3200016c0800e4b17bf088006080c12b0001bc808423ace400e4bc53ec008c03f844002a08002514340e0803408005150516d880081585d8014808089c30115c8802c0801505007480800c0e0c480072,
  0x73d2800036cd2b4c007457467c00a04ba02c00ae069270000c2be648000c0602a0035a8ab48400120858c0d000048809208a35130000d48012080098501b2c0806008000830b6380803630bb94006639332800181b0c980028080295d002bc8803e0828f3100017c81e00801f91000d8480b40867361000104825608014b729b0988072080108725fbb4800cc5379c0018d5f84c00200386e4000c09d90c001e0800971001d18802e0509ac016a080210d001108814208005db092a9c81520e632000a00fd02000020803a2702a3c4805a08014590059f880160805e2b0293648032b9cc18001c08031990040e0803851f3d00028029e20000e03c34c00760808fef00124880f0b9c508024e080055d02d8fc82a6c05e70004627a6a4005045db740046082cd8b000678800e08000b50f1c1c80881f72440006,
  0x8000470735b4c00e080197907cbe0804254833c003004064c000c080010d13081c8030066764007010ec6c000e080042701905880060755e4001c17c43c008408004430800829003c3d0002034298004608045ad0214148030080187d00164480128e45f8002c08008150a1bf0801e08021410073f480306a039c0048b84164013250d8c00126080849100a31c85a0080125f00374c81660e75b800fe6f27a4000a12d848000e9a75ac000c0819111000dac8022080d60007808002dd080063d00c0f1001e096d2c006008002953bcff48066080181d028248800c3816300008af6000000a082433700032480060817879001f208020258fa0006408021f500151880262f34f4004608000590800335046e0100022be364008e08001f300936080420801a6900318c803c08000890255cc805003d924005e9b1a38000608030df01005c80662f98b00018,
  0x3389700030376110007e046bfc00260800f4700c35881b006f02800e20800dbd004d1c80e608003fd0810888142073c7400420802029011bb080ba51be8c0006080071f3cc03080140201e8003687b624003608001018e30708018080009d0f7ac081361d9244008008006d92779b482d43dd36402a8080472f000c0480e26d82880008081cbcd0005088096231d1c000a08000a70800167017929004a27d0b400665b76c800280800617003888806012dd88003e082996f0000bc8024080cea50004f4803c0811227000134807c0197f4002408016d900f4d4803c5df56400065d097800e0b941e8000c0800013150e0080300802ae3000b20807808076db00c7f0804c0804091000a3880080804e67013f2880a60802c35047a3c80f0126ad40678080f529000eac819808030ef000774800c059dfc004208000293ace60802c297b68009a0800be900129c800c,
  0x3387540086080b5ff000148804c08000a310d970802a0801d4101a9ac80d20800d0122f818804e084c9b7000384800e080010d011ce0805401d0c8018042734800780827dff0006e881ba080079f00d98c800608008c35e5d08803208002e7048f948054080013909b66c804676ee1000ce08404d700010480121d3e10004c0800c890ffb288054080720700987082b806d5c0005408001c9182cb88146080bc830002ec802e7defb0008402b12800a208039eb01f6d480320803bb902d58080060eceb4003c0801837040c5481423e43a800600801e3d00c1c8802c08017d5038b60801e70f334004e08f516700002882a0109d780042a8a3240006084c97f00014880220802681000bdc800e854048015014841800dcd2bd00020cb0d69801ae0800305049a1c80240800b030059f4802a20de10002a08003adcfdee48062080130700b068802209c0d5d00000c800ec065d80034,
  0x4635e8001e6242ec00c00b04ac000608019c707360080e80800e59006f9080660800101080035f0581ad00a2080061f1d95e081aa0806839016cec808c08029110114a4817208130cf003930818e08024fb00136481c81060cc01ae0854e80012095e92100000c803222ef40001603fa14002408001d30d302c800c0800551108804805a10001b103bd008024080243d000a388002083cd2d00058c800c072d04007803f194000c0811dad003a94800aa0c980003808001b70140508012084a9e70000bc80160801a6b004740820c0802cff00bf38824c3dfe70051a19392c002a080002506baa8805a9bfc94003e6498e800169f866400120216780012026a84002c080038b00ef3c801c080748d01569c803208000e302a7f0800a0e57dc001a08005fb0d9708808408000e9769760800406487800440321d000060255dc00481be0540016029e08008a,
  0x1b00ec0094ab92dc003208004ff0d7ef080060812ab7000124802290ee20001a0efc5c00e8080009508001cd0569dd06e0080014b08348c8022080035f11ac188050832058009cad3e0000a00bc340008608378cb000494801c08043ed03f81c80380801b3b00664c80f6039820001c86650800240803d6f000c60801801fc50001e080022db7155480500800f95117bbc80286cb3ac000807a594007c0b6b2c001815ba0c001e080006d080064d021db1000e9c118c002e1ba668000c86c7c0000808031ed018310805408009e3002168802802f1a8002608041770015a4808a08010e7174118808e16ce0c01560800049080007f06a3510120080399b000e1081f808458b900012082d8081e9670001308168520d2000160804f6700c024809008112b100044480965f92c8003208033eb00cf8c80480800fa700105480160804bdd0015a880500804a8100b8e880240802309000860800c,
  0x801d87005bbc802608005f3190988802808000ef062e08800e1df2c4016e0805d3100f410802a080285d00124c802e080007f022080803e08001b14a8c9c80040809fc1008ab4800608006fb0365108008089e09f0000208004091951f00001880500676e8002808075070012a88008053db8004608000bf03d2848086080079f3ced4080ae53ed2c007803317c0016098c88001e0576fc0012bef6c8004a01b994004608003c7005178804809c1980072550e0c002c0252f400ba14574800d627519c005c08160c90001ac80420294a000180839feb000110802e080002b0549848210081f7ff00008482400803c35001cbc838408000c730c3e480aa0800f0d03a628803a06eb74002608004457efec880120802a89019b4c80601def3c00a008000c513a2bc8012080512300261080120801a17000a14809608003b9060cc0802c080ddab000448804208003e504108c800c80a4ac0048,
  0x38530006c0800fad00ff88803c08000bf071900802a080089b67a47c804c15471c005c0803a31000b9c8028080c51d0004d4800208015970029088054129860002a08019a3019c9481720836e990001688030080224b1360388006082ee7100045c800e05a520002a029eb4001c0809feb00048c800e0800cfb00549880c48ec710004a16e27400660800cb3153370807629120400aa248bd0025e0801115001c9483660469280034dbcae00090746040004e424a9400a201e660019ab245ac00780802b4b001a3c801e01e380002e099da4005a01e69000200287b000880800b512975a0802408003a1010e18807408029ed018790801c5c9c58001408066b50029308018095e77f00002080109998400060245580004e08015050ff0fc801208041bd01be408072086ae5900015c80080804d83000434801013a18405c4080004305ce8c8030,
  0x110ea0003c08fc98042405a2a00032080266500d054806c023b7c00760ae8880014882b30002e08019cf038fc4801e021798003008006b9015f48801208000fb08001d306534d0044080799300a48c804c4a109c0054cc0804007e8d6bd00024022998003631557c0074026624006c0c620970000048040324fcc014a082951b00031880980281f803b40800ffb1007b0810205a5b4022e0801727014e90808808006233cb820801a01acfc001ca0f58400320803c71002890804608018b3008fc4804814c1fc00720800aab002d908038bb68e0000c9f0838001031c1b8001a08011a7105ac480640808a5f006ec4804e080065b0858f080141eed28001201d3bc0016128028002a01e894005a0800a75012ff0806080877004c2080e7c500611482d60a6920008a080664d00804c803802b6340006,
  0xc7c16000d0080002b08004eb078c01001408011390012f880a208005ab0032a48030080006b1394ec819008000656b2104804210be1000140a5b87500000880d26d86ec0174083b14900015481fe080028108aca08004332b98001405f1b0003c48d1d800280800049068b68800608007f752b714800c8a43bc00bc08005ad006d24803cb2721c00820800cfb19df7081b2b0774c0112084ef7100022880860805b6700031480282737140024080004908001c139c75d00d202190000600801a3f0084c081b60800d2b07e83482f6083d45300066881c208008230d6d6c802a080004f928d90800a02ff7c0006080049306a4d08018623c4000120254f40026409d50000a080134f3ab0b4800608001e72e881080260899bb700001c804208017ff0da0e0802e02deac00360d82b8003808000a7080065b01ef39001e11661400121be9380142077544000e084de9d000368825c0802b69001fb080c8,
  0x80cce9000920804617fcac025a0801c2d0020e08196080071f00d94480180804735000b34804e060ee80066082a983000c24806e08039e500394081c80803dbb016f308102081ac1d001dd48060080f8270003dc809c080545500c1fc800c433c4c000a0814b39000f4880061a943c003c54861c00200771640004b7f06c001808007d30029dc80840bc82c021208002ef1b36e082885af430011aaf684c002808003fd080e44800c081bf91000684804e0800a97002b98806c080092b016ec0803c080026b0070688036080094f05cdcc800602f19000860824a2d00084480340800b230dfe24805a08eff7d00004880f60801bd102e0a4803017f60400200800b6500643c80900800b6f54262c80f4044d6c012208002ab15e1708054360fe8001c08000610f1b30802a080037706f6548032054cf8008407c610002e08186290000b481620866d000182bab2001040813f19000ab8809c,
  0xe2acc02dc0749d4003a08028c1026d18804e08021c7005bd4806608039bf0096f080362a6894002c08160a9000c5c80061000053064940801c09a48800060804133043dac800c023ba4001e082bbc7000078802c5f7b9000181ba2a00016395f1c000c1715ac004e080184d067d40801203c504001e9e4420000c08006f71308a8807208024c50815ac803208018c7249e008310b62fe002fc08001bb080043f0097d9000a080df370015fc8014517b340016080013308002d705c88100121a286c001a080008b08000ef03f329002e7865340078086d421000054801409b70400a008038a70308c4804e080467901dc28804e08029e30a80fc823ab652d8003e3aa744010c080a72900099c804807554c002002398c00066aec08000c027440000c080277f03f92880060a7bfc00722a4ac800580e5a280146081e74002208032a704f9f8808c,
  0x80015b080028300d75100640800049080004f315df9005a246d8c00080800a85061ed480340c6354002aaec13800c811e7a800700801f39004ba8801408003470270d080040e122800140800a39004d20801608000e9080017f030b4d004a030aa0001008000a3792c00801415c3b800160947b3b00002480b00801fbb139d1481246bfb5c00bc081a147001aec80420e44e8014808022090006d8864808003590440e8802c0800b990074b080180803e110003e0800a04e204002c2592c4004604d8f8006008536f50001c8800e05066c008a04ac6800040845cf100015080960338f4003c48e8bc001e080062f1d5d1080560801d95009a24803604b298003c080048111200080122204a40082080275307fd8880440fe0b000223fa71c00180800edb213024801405a73c00ea08017770924e0804e097ce0d00001483ae080139f009488807e0801241039394801801ddd4024c,
  0x455300048087bf950000a081180800e7505c0d0804808007130a7e2080622a5ef4001603fbd0009e0800665007db4800c080069d0c4a0c8082059838000c080020b00ed0080c6080306700483c80500bff3c00c408003b98569ec83920f36b8006c083472f000050806401ed98002a080b66f00797480248939dc001a043d180006436bc4000c2ec564003a6064e000081cb3b00046085d62f000114803e08001cd057c88804e080f18d001afc82b2080a6bb0004288006080151707f75c81d454913c004c08002d70a04dc804808009eb006cfc8026b39420006a0800a930912b4806c08336a70002ac80660803661015e888008cf7f2800be08006f700ac748014081093300386c801e08001750241d88100028428027292533c006cda93740070080121f003ccc8072080edd70043c8809c0645c001d631804c002203ab3002ea080a855003d848006,
  0x49fbc0014080009d08001cf06b505001e53edd8002e080038b05bc448030080abbb0008f480a8b8239c00140801003100414813002e9bc01523aaf50035a08004190080d481bc080fa13002194822c2bbeac00860b0800001e08027e302fa5c80460851e8004eacc98c00120806f2f00b388800c01ede0001206ad4c0014388f240036080585b00b918800a01adcc001a100001d0d8fe08028089c69d0000f08044045938004c08c9a010000308036358d940014080037700862c801e13ac600022cb1f5400b0081567700188c86642503a4008008007eb00b3e480281a208c00060e22780072315d5c001a080102b0014c0802801cf5000060cfe640014062e34001e0210800196080006d080036d0b7085002c0b350c003a38062800060800373006dd4800617b3500056cfe1940028080049d004ac48062,
  0x8004c700c96080381bdd9000f405c028007a1f0f54006608005cb00bc0880163c5dcc006c0800eef005cdc80960802975004c98800208058550006ec8004185e8c004808007090bd9fc801e08078ad0007808086080023b0064f480e208001754c2cf08158080664d0004008256650f340006081215d00259880e00adf08002a265e4c0024077ca4014208170ef0000d880e6080541300356c802a08002e30187a88004080051517c0408024050658001e0800b1b09cb7c8036080025100f390804850fdc0015805ad100006080303b047dec8090080085100a26480b208003551393808038080da1d006070800404672800aa080586d009cac8010081b5e7001b2481041b764c007008111170001a481ca0800ed5304e08805408025cf00e7b08238099c0000bc4f4e2800340800955001fe080261a75e40034bc820c005c087203b00002c8046080c9790003d88062b495ec001c,
  0x1ec0b8006c0d1ab000a80807fb50006a0800a82bf24001e0800841053c1080b408005030ccbe88066081223500030c80360800af38038508042080050b04c11c80bc5b4fa401140800edb05027c80b408023270301348184d08804027e080001d0800133abc52102440800a31110b9880080800d2b00f308800608009f700196c80365bec10007808080e7005ce0802e2b5b1c00180800d55008cac806e0801aad0010488010ccc258001e08012b5073d94809019cb9c00065aa890000e38a6ac002e0817077000738804208002ddac7664803239c1f0004608012d1054aec808a09218190000308002052cc4002808003a1872c4c808008415cf00056c803602597000160366fc01020800c95023f408026080010dbb05bc804074b014003c081b60b00008480f808084250029fc81f20800abd016a088252138b3c005408051a102f714815a2c1d0800fe080006b5342bc803608007374ad3408010,
  0x804d41002744800a0832207000390801e111f9c0002080109107c0108028080017f230a0080320802e3300058c8018081bfc007c08006cd0079bc847a08672e3000180835a080dac30002648020082f8150002d48054080064d0026ec8042cb43e0006a03eb5c003e0805d4f0007f080647595e8007a080aee30008a480b4b8550c00588a81b40008022de4004608000131847a080181c30b0006808000e9030c20804022bc6000260790f400ac83c60400a8080012533f57c80080d8f74001801b3bc007008037c90056dc812c704db4001a08000250b8d8080128a5c84002808053b9010c2c80480811381001b6c81e80f2854020a04a3a802f271af54000e2228680042081eac70005cc807203d07000241ccad80040058cf80002080724300193c805e5d028800181baf38000c041fa0004a1dcd040102,
  0x3e2780034085b235000060802408007c9a0822880120825ef50001748084080094f03ef9480120800779002c2880a20800f4d1d658c81b8080e81b003ebc81d8058d640294080072700306c801e0801871233c40801a080264b0ceb0c82e60801c730b25c0801e02f094000872fdf4000a080187d0016e0802a08008cb028cbc805008000e33a492c804e08008c306e63080368e7b040066080954b00035880242d5e10003a080d16b0080948020081005d00116c80160800115024c908012080098f00920480a808009f5d2cdbc800e952ba00114022dd801060a46dc00ea08001a50288a8829c02c32003ac86cf88003c08ca21900009080f8042fe0005a0511940004a507d40024080215f03d644801808025cf0e3dcc80560800f070037008028080c917000690804a04ff0c001808001f300be348036080071f01ac80801e01e824002e086664900004880c20800f6717d7cc805208001e70800239087841000e,
  0x8002333be3f880060803ff1005a6c80c808001b127bbdc8042080be8b00294881000802fcf00a4888018080035522465881d61c54fc032e08383f300006080de023604002608022bd000a58801008002c50c7ab880860801ead018d54801608002dd080035f01a401001208064f10015e480020b3768002a04321c0012080090507f76080460801613110c4c80c62b30c8005608088370002848012080222b001918800a08009a900e4b480f202908000460a5eac00240846e7d00003c80de18d050000808000df0c3e60811208031c7010b3c833808054df000afc83ba080201b0a72b88030083c8410000c8801c302ac000240800bf500b628805a058614005a02a750009e095d26700001c800c0800a1300443c801e08000e9018800804c080397d00acf8803e83ebec00663b9920003a081bcef000204801408003f10d93ac804e0800b894c1dc88034080005908001f309108100740800a1f0042588010092060d0000488090082a99b0000d88068,
  0x54a5c0005c080010d0a37d88024080792b0008c080c60cdcdc0018023854005208019c7007aa0801401a0a8001808005bf02e348801e020c3c01c203b1e80004643bc000060801c45005f1c800e080010102a3f8801208d5cf1000014809a080033d00f9c080aa43327c00600802e8501133c800c11cce4002a0803feb013940807c0800a390ad38880060801039019be4810a3f2de8006408029f30aa46081b69a0f5c011a0849e830003c080720805ae50262a4801a0815d2b000c58801cadc2b0001a03489400100577ec000e08004b1182480807208202c70000c4800c080a0df00017c848a3b4f300012082e37b0002948020024074001cc0cc5400da08007c903e66080100800e2f00270080380870e53000050803628d74400763551280008357ed8002a36d744002a052e80001e291b54009c816c4402622b19e80048,
  0x180000d4efad4801402632c003a08000fb059ce8819208005e71f22dc801815c744005a0802fdd009db08024080078d2eb648804e0800d850098dc803208001612c0a98802a08000ef0c51d4801808001c92b15348006080386f001d388016129ad4005004e824000a080024100dc38800c31ab80007208003fd00f63c801e080035500b6a08084080094d008e08800e080c65500263c800408000172a56f48014082d707000b8c800a08005f3675dc8809c0815a5b0000c0801e0800161aa1e4c80420800e7d088e00804808013ed07ad30808a30350400080fa80400640945b5b00000c8024108834002608002f52d881081d266504c00de0801a7d04f0b0819263f0e4003c0805e27001e2484c2080002b08000d30ab6310036080f0d90003cc803c0802681001b0c80060801dc5013380802001b4c00024080fa97000e088054c59c30004e9ca2d400961b05f8002a0800a8100609480ba021ec00018080335f0008508028,
  0x81c39d000984800e0800ab50069e0801851b750004e080492b01b544809a0800067024f608134081183d000568803005cd28000a0ad73c005c0800cfb001da480101d171402a0086c35b00003c8044080477d010eec800a08f6c6d0000308014081400b000218800c0802029017ed0805805bce00002080011901a2fc8030080401b018d348036436c3000160801e07002a2480680c03ac005a033da0003408027ef01b8288156080120d26aa2c843801abec015602c670001a0800aab031aec806608002830184f08010085ae3500009080aa080ede500397c8022083b26700058880420865dd700002481d607bc58003638c90c003a08013910878e8802608005270f4a2c80060800ed5236c908012078614008a0c6778000c080263f097840800c0800ae7395348807c659fd0002c069d58010c0801e4f000b4080480801115003e70808008001eb41d4d083cc080078b00314881c8080089b0060c880ca,
  0x80390101cc9080282a48c0002408001df007d288020027478007e080042501b28c804202625800300801afb003b188012080152b0064b4805808001e7080025907589500385fde7400060800607006248800c080098f3660d08012351ca40036057f20003c08036350073e880ae297f4c002208151cd0000d88026080026b02515c8018d3df8400a008008a503c8dc80ea25d1d8037a08000c108002410322f5007c5a8b440032082e3a90003c8808408005fb009320804c0252d800a44e2080019e78cfdc00ea08098cf0015d0810008024a10f4890801e01de44001808032b70012cc80740806553001a0c802e01cec000080801a2d215ab0801c0800e8f0037c8806e083edc003a402a9800744d0d40003a0801b7f00417c8060086fb4b0001ec81140801fe100752480c8023a7401084bf56c01f60802ce102b458815c080015108002a501692100cc361728017009882cd00002880d6,
  0x41cc2400489c51a400a622834803f20800305547cf482c8095b14024208021a10058d0803c0802fd1003808804602601c0002088d7f3000028803c080071f002cb08004592a5800120616bc001e0800d2b0495a88008024068001c18066000740802e37002a8880962ac8ec002212679800681994a80012036d1c00dc7f757400da3c19a800ca02c40c01e205b7900088080501b03bb80803e08002f90c76648040080040900f084808a0d2f9001dc08335e30005d88060082857f000538806c0803e2f01ef20819605b49400ea19a3a001ce0800fbb017b8c80120298e0002608011c3018574800a08008f9539d008020069ec0004e060af40022cf76e000381c0f700066080576d0023448030d1333c000c052fdc0016080052902be0080960ef97c020426d41402dc0800ddb0159248002,
  0x800d0f005eb0831a0800a7f4e1594822608004d50060f080c8040d00007608350e1000144801e048498005628bcf400b40876bbb000184816c318fb4012ec1e550008a070aec003c0801ac90193b4803c01d644000a15b8680014028f70000c09cfced00000880be08000a30e124c801e0800c256f07808014310e58000408021f1000ed08006080070900ebd4804e08026c3004a58818e0836e6500053c801c20535c012e08019a9111548846e08dfbd90000448120ac7bcc001c0d01c40072085aad90000c080ba080328d00bd24803e822f50001c080019900df98805008012b90013d88016080b38700a4948008639d54000a8c2ff8003207385c006c043504000419cc14000c082524009c080069d0201fc802a6c3e40003208006c50d173480d801971400420800269080032b0125c90004080139d043920800605565c00240800f5b07713c8014,
  0x7350000683dd950003c300ab8006c08000610904a0802403654800160232bc0020131a34003408049df004fbc82b80801d39006c0c833c07895400380824b6b000694803c080029501ac24801e0807aed00f27880a808001d308d6e880240806d7f0027a080242d0f08002810c84800243249c000200800d8b015800808e19c68c002c3105bc00fc05b7d4026208005271ef0f0800c08001b70d6ae88044088b679000050800428c068003c0812ec5001a10802634c0dc00100801e8f0013bc8498bd61ec00387269ec0004069abc0044022c24006a35db40002c080055d08005fb004b09000c080510d0003b0803a08264a10000fc804808001852e7004805002b2c4004008008f90a4cdc806e080076d5200108010080035b011d30803c0cd8d800141517500018025e20002a082a3dd0006a4802a08014b701b218806408007cf007a108030,
  0x801dc500944481dc03e51c034c028764000e080067f013a90804c08315410002e8818e3cdd6c0078038e04006a7d1858007a0800e17032ce480d608001eb0834a8804258b18c00480250d401026545a000869591dc004e0804b1f026378800a084800b00036c801e0818ac70003a8801a089955f000034806a082337d000de08012080649f005e2c801e08003058810408008080391d001130801208000df0d4b6c800630c08000b2080098f0424ec803c4b8934007e080051b557c58841608003f5003fdc80360801273042a30801008001cd0236708018080026b02b440803608078dd003bf4802a261900008c056768001c080010f01c290801408038d70025b880601740680004080139f0501c08026080654b0002bc819833db440036062498000a08000bf08003fd027475000801bcc400ca02aea0001e0b556c0060110964012c222fb400360800821b9baa08030,
  0x2576640032080aee5003688817208194810005648030082e27300081c803824a4cc026a0800b5d0ef3e08094080009701baf8801207194c012c51bc7c005a049ed8007405be2000180804339018530801e2c749c00220509d00012080004704fac4806cc5b11c0146067978002e0a170c001e102570006c1e706801a00831b6b00009880300802e01097078800c0802b27027d40806008000a309fb00803a10ffd40002080166900f75883a20bf41401d8080195b001f8c807407471c002a080056508006530043a900040a18500044080077901338880e80800665009e5881160800cb300e05c80a20807895003388801c1d9a90001e080044f00545480b4080038b0086ac802a0800fe90013f8803607c494017c0846d09000044801e0804e950032f880520aeb64007808017b313ddb4816abb6a50002818ea00002008011830176c0805a05f0e40028,
  0x800c07001d888014080b21f000e6080dc08dced7000078806e0802519009cf481d40dcdec002e080002512190884e83744e8001c189d80006e0803079064c9c800a08063b3015690802c0627e8005208000c7091614807408016930e31348046080009d4063208026080019102603c800c080041b0039bc8022080772100148880da2012ec0178025e84002a0800089029b80803e628a14003a08007790467d0801808002230292e0802c0806caf006f38801e021044002440f0fc002e3052c8000c080dc7b000e70800607979400660800125080075101768900fc05bec0003208052c300289c80de422320003a080368f00996c80080801993000c1c80d608006539b82308056080067f0fd4bc804e035ba801b4095f4002ae070f6c002a084e169000070800628c054007008000f181a344800e26de08002e0f0b04002c3a8d04001ecaa068002218048c0084,
  0x80006b080071303064d005a08c1fb70000a080724c960c003c080a51100070c859e08035bd00e5c8807ecaeef40002080159109bed8800a0237e400322a337000220a3a2d100000c8006850980005c080277700074880ba0824055000b4480600801d3f009884816208003ad0ac25081c2080010d080049d00e3b50010080341904c47c8036080049302ed40807809b310001e0805fd500e7fc801808009230b5f8c803e09fc85b000008802808005090c35b8805a08004c708006bb005a55002408000c1318864805a8c1f18010408f02000d01950c00294080002b08000ef064c69014408000c73afd70800805488000660802485000674801c01b954000e05216000100800c730990c0802c061c2800d8134b8800900800137080023902d0590028266058004e081140b0044dc80302f65d4006ebfab30006608007bb08203480306eca1c0028081805500029480183c831c001e115908000e08019b10012148052,
  0x2d54c001e081d8390001c880240818ad9000ae080080800709003bf080481be740006c72cd58030a080007104a7cc829c4de3cc002808009d90362948002080092f09acb8802ab63f74002e083ecef000108803c080325d00066080660eed04003e08072b3001738802408663fd000070802a28a44c003a348558002a04fe84006c080014b0800313019e850002086a5bf0001188022186c24000e01b838000c021f2000160ad48400e40a7d3c00c60a93e00086080146b026b54804c081cab700020480060808ec7003f90816219feb40126083409d0007e080069d08cc003e0384c8003c20062000b41675d8001e4734340082080009d0174a88090080014b00aea8804a0292c40048080f0f100107c800c08000c50322b4802e0804e9b012300801a08014b7033e8480120970d80060135cc80006b34c4c002208053ff0008588002,
  0x3f4a74016c0812ac10002dc80720acb60014c08083b100413883308006d8022ea8eca4005e08003f502ead0806e2ead6400120866f0000a08001390a5dd48002080001d08001e707d4690010066858009c080172300156080440a16180058096438003e0809feb00bfb480c6080a907001ea081020800185011c6c80280802b330102cc800c05ff64001e049ea801748e0950003c91ff08007408032770020b080d60802e3f0025ec839e61ef8801ec080a6c10002308084080101f00284880a8089bd19000028801c080958f0016e0800c01b2880008287a3800223a716c00261000065064f78801c080019905acf0801e22bf0c00a2082e1390000f0805008009350063b0801c08005930048188138080068301ace88072031f14001212c8a00032080025101b37480780805e130251bc80302099b400a80802da1017aa48250080015d08001b7079eb5000208001330633c8806a,
  0x89e63b0000bc83ea01d378000608002d70351ec80940805189004a7c800c8142b4007801a69400321b663800040800257ad853080061e201c00140a378c0070085702300015c805c080970d00aaec829402a85400f608003df097f9080400816a2300165080140800a97020f18808811c9e80008064768000a085a04d00027c804a5a562000940800151046de88032039a1c001c0800107089c948060080025f011c94801e0802a8b0b436080749c5d38005208010f11a59ec80660800d3f002088801a0800a130d8ff4801e84d3e80396091a2400400800a3100309c805a0813bc10001c8809c080017b165540805408004ff0388f882fa06c02400140ec9ec000610000c53766d08030100004317f330805e019a0400300800edb02aef4802001c2a4000c37ef4400040801543000edc806e0800ceb3b69988034080006705f370805a080726700198c80721673e8006e,
  0x12a448001c03bb50001208000b32ec0ec801a08a72df0000388096080143319ac2480c4080233500d0d4800e03c7e8004e08252df0000f48024084c385000044801602a288004a4f6e8c004002b914000e0ab7d80048080b8bd004258803c0800989029b40801808277ed0003d080280800a9900c54082461fcc1400140803b5f000b2c81c60800e5d02a1808560080004f0580c080540800b5d1f2d88801e2964ec00120e9968000c1cdc600006780c1c0012218f300004080067900feb88050092c2f9000038800a0800c25008e8c8008080035f00abf4804040ed8c001208016f702790080260800a2102f24c80820658b0007a02715400584439dc01342654ec007c0815b2900039c81162c308000460800b7b0286a4802a08057d301f6e0806e6251a4001e0a1048003c081d9c3000a30802a08006111fd084804e08330850006a0801601da0c0224,
  0x82fd970001348208080032b03dd94816e080ac7f000270805062d19000045714b8002a0c849c00021c19300034144618002408027a7000780802c080625f00ee7880067501ac00189c41d4001e3daf50000a046aac00560802665001c70803637421c00c60803979005518816e081167d0000d480520810e07002418840e080c4b70090fc810e08000e53cc2408038232550018608001cf00e97480f40e909400060801393017010801a080006508000ad05b16d002208004eb006a98809e058c34002a080043f00cc58800408012970024c0800e081468d002434803a08006bb00fe10806201dbc4006a08032b70725b8803c08000e308004b10142e100ea0800b653da3ac80141bdb7400180800053080010f3116fd003012e06c002a3806c0000c080e33900701881360801aab00d77c822a7beb7800ca20457c02beb65db80032222c94003408145f300072c80c6081e2ef000900808c,
  0x2f229c008c081ec7f00009480040801655002dfc802ad6a010005c0d9dd8001c1000061a37a00803c0800c5b8f9148803c043710002602a32c002e080095f03ac08801809f4380054081e697000150808408062ad002e08806e0801e2b13f7fc802208006ad08007db00238901c408001cf3a282083ae5fe234000a1c6b30003006dfb000ae52d8140036ca7a180024ae1800000e08007eb001d0c8006119188004e131a74017805a0e401400805b97003d248010080144d002424809cc2982c003e05cc0800100806251004e78800e591a04000608007370ca1f0802408003fd00b13880b871cce800fe08ae7b500007480d2085314900012880be28043400140585140028ac743c001a9bbf700174082a23b0000c8827a080055d01bd74803c0802db5000a2c80300800067022d648062027268000408010731ddbd080420574a40008,
  0x9cdf990000148090440bcc00b20800e212a858081ec080550d001ae88288081a0830004f8806c156e400002081d0f90014bc800c080044f00c6f4801002e464004e080191b000fd88014258f40000c5606a8000c299ab00048081ef6b000700805e0808ebd003984826c0814d0b0000c48048084c1830001cc8078033734000a0a9c6801e80810c690014f880180596d8003408001192ec170802408059b100070880cc0805e49007a708074085daeb00002882ac080f425001030805a0e8834002e080d82b0003c0804e080499700144c800601bb88002401f1d0007a080683900032c8042080033702943880340801807059f1080180216c000260b447c001089f3c4001a042f2000100805671009d80804a06d4ec00460812a510034e080c2466de404380803fad00c694816c0277d400784aeca4001a1000053bb5d10815608002651da9ac811206b6a0001e,
  0x7464900036099aa4002608051df00cb78803a08264070000b4818808ecac017464d41406e8022ee400240813427000114801e08009ef019ab8803c025e000002080016708e10c801c08004190d9ac4801e0b776800200801b25002378801e3ca5dc0004020e440030059ff4002008001c901bb2c802e0800283104e38804e08004451ec90c803608001330800137030f0100020510ec001008079ff00a53c8032080009514c91880040885e6b00009080060ff0b40030ab08dc004a71ed3000a608005e705b3bc80f011246400980855e6b00026c800c083899f0000bc80100813195002a84801a08000c120ed088060080035f1eefd880b808003f5029b3882d88825c80034080009708fee0801a08001190b75d4801e080011b03359080300802395000c70801808001cd0e5a2080d00279c0001e08001bb1a41a4803c080035500873c800e086ad050000d0801004c59000cc3124f8001a,
  0x838baf00006c823001af8c003437709400aa025df0003c0801bbf0008488160111c18013e0800fe9001fa4802608006fd0551508004a65408001e08031190007748026081e36d0008c080120800161121edc80060800d8b0492d0801e20c2e400a80800647062794807608001af031a888174080763d0043b0842281b014005e021450004408025f7003f38802e094bc6d00002480480800185021e1c804a0659d8004213935400461504c8003c08002bd048c60803e0801c3302ded4801cc24a5c004a08011a10196d8808a08018b30011ec800c0805f5d00031480540800e2101018c801e8619e8002a0808771009a4c800c0801ff30100348066082c4fd000970805a1bbe64007ea7d0a000ca0953e6900000c8026080001d0800223129801002208086a5012474803c04a46c0038080014b33f3c48066199528001e0835ca70005d4804e080b263008cf08054c49b080040080045583ea88800c,
  0x2193480014091411f000010801e0ef9ec003008007ed00eb2480e80498fc0036040338006845a52801781bba78000c08001fd0090608002ca1434007e05c860000c08044a10039f880761978ec0032080386501836881440800b2d00463083c0464ff0008273434c002a08055e700eb988042088b20500003c80546622d4000e26f810002e2801c4001a194380000c080738500027880460800b8d0044f480f88fcb0401020282b8020808034690022c880ba2a8e4400f010a1b40032080015d08001c10c88a1001c0800c61013ba8803005f2f800620899e4d00005c8004081302b0005ac8056080007f08001390235710046080de410010d48056080007108000c5064e99007c080f44b000120830e0809319000424803a0800a21001a1080b00803ec3019330807695f6c400b603d168004e13e31c0016d7d450001a080551b02c8e4804623d9300012,
  0x80007f08004fd027ffd00120352c8011a062f6400a8080218500972c8068080310308dc2c8054022cb40042021c08002e08000df08a80481f40808df700283c800c0bd88c00940802dd300549c8152022580005e0802e6f026d9c8056084583b0000f8814e080ae4d0087cc81a007f60400220a3ba8004e0800ce350e7f48036080033b01bbd080080800ad904aa20804c0a4f58001a0e51fc030a080bf890003008026081631b0008d480220801c330099308072080011b00ff9c80380807d59000364803c04c3040096180000d7cabd88136080393d000cfc81ac048c5c003006ed5c009a456c6000aa08135cd00063482e008000710f1a7c800c09573c00080800029080010d06d4d50018a2b59c002e21487800300800f67090e28803c03918000960801139083c4c8002082c3dd000370805a13dabc004806460c00d23db20800fc0e51b001000801b9d0dbc9081bc,
  0x800e950a3038802a8ab6dc005a080025f00ad70805a05c9f400780e723401761b0e8000060811ecd00085c803c9374d4001e542cc00022080aee5007b6c80320800d1f027418807c0800517007ce0811008030910073008028089670006e0803cd1000424805808112eb002874813204f14001aa0802e79031f74842608006d3002e2080d8080038b00b5b0802a08516b900012c814a522d08000e088364000a080018550ae28801202ed64000208004250114d0800607ab34000c0d430c006c08bd9cb000064801208034ff00049080ca79cfd4000208002f520ced8805a02ad340114b4a714005401cbbc0102080010d1aa3b08022080a7450065dc81d408f1e400020c5200005a575804002413381400789d4cd4020208000290a4fd081e808012410951408060404680004603a7c40002080010f08c230802801a9a0002a,
  0x800a8b082b0c805008a08d1000034800a0800373008970808c0fe31800be08000a7015c9c812e06ac00003c2e6b38000a08005e70062c4809087defc001407d8f4003c6ab67c00040808321000ef480500800a9901229c80340825c7b000084801208036e9000a80801a0805639009be4806a0a2ee8001226151c0080a8f55c04c60801885017c88823c4f1630000608875c006c0801aab00211c80161d8bc0003008000a7024120801e0802a8b05cb148050c9fc0400ae04f5c800600b651800100805e27000ee8800609630c002c0b24d4000a0800665037e308006062e4400661bbe3800920368d4001e080040703818880886ef8f80080080127912bf18811a036e2c025c2ce95c03026ce0680064082cc57000330800e08146030009348174097b3400100800fef44352c802a080079d9092888014037ab0004c,
  0x61b47c001808242ef00050c8010099c8a700000c801ea914c0000808007cd9204708006154b8c00543c8a640016080076d89c4308014080514900c5988036083888b00005c804808000c502452c8016080110b0015008014d5dfa8000c3730400006080359904cc3480043a20240012276468001e086b317000114801a1985380006085182f00004c807e57e630004812038001200800083080008b139ac100ea08e0cc019e08029a10007f084e60fe66c000a080112d02fa90802a08001b100aee4801e0803833000e40803c03a99800420582b4002c215024004c03008400680223540040083d3e50000848068080071301e454802433e23c00e8080015100ce04803208001b104dbe880160800397c7944c801415ca9c002e235998002a0800133080055100eb8d00860834b2b00021880640801565019f20842e0a31a4026203f9c00024514ed8002a,
  0x801b2f008174804809cdbab00001c800c0dcf0c00100806ddb00506480020800907028f88800a0801307007b9c801e088de1d0000a880505e1908001c0800251212eb080d20806e1501b0e4810420a6ac03ba730a9003d204ba9c00300b4adc004ea6f61000180801bd9003800804810000353414b08058488ac000420800cf72404ec80020802ec3004538803404a910001e142554002408001d3080071300912d001e0802ddf0086d0808c1e5f38001004ca8800aea39e3c0086080022d05e09080101000b00024081545d000b88801803aab8004208006c5a4fdb48024080048b1615d487505cebfc01c80801999000c2480ea082019700058880140f75e0002403db98000a08022e5041d24801467630400100723fc000e08010e7001420801033ab00006e0800d850089b480120819cc9002200806c0803383000e38802a08004e100499c8012080166d2014d08072,
  0x824724000623698800180814057001ed880144f8820000c429aa8000603073c00180800e270029b480be1152f0002c10d2e8008e55aeec00180be0bc00183ed54c03c21b95180090049478041e080204d00e4b4800e0812f9b00188080703a40a0001e0e895c000e087ed210000888070080059545c4c8801e43830c006ea86d300012080035b00e95480061baa20001214e2740010d16664003e08002f50ed26080127c72dc002832352c000c080010f08002c50300fd012c080a141000654851204ded80028080181d003558801e08001f711019c8014032e64002401c0b4002e6cde0001da0800359358974813e0800dff4955d0801e0801f75007bcc803008023e303c5648068083525b00004c8012080094986864081240809a91004458802c08005fb100520803c08057af008248805e080010f080031d04203d003808023090031fc800c,
  0x80dfc00f89739ac001e0811b550034a8800a0800dd53e286c801801d79c0024c2edf40098085024f0000d481c2083284b00024884362d792c0084390aa400380805597000634805a07ff7000180814c390001a0801008002950993c0805a0800e1d068f1c8006080007f0800641046201003202d16c006a0800b7b03c7f8809808017cb002fc8802a18d654001c080315d0061d4803808113dd000d9c802202bd5801103fd80801ae0800355080040f00dbb500ea3337f8007408031c300112080940800883001ae880380803661003218807c0800a750b0fd080920800905082e04800c0800a8b7ad35c806c49f0640024b0641c0006080018d039788802a8a880c004c02e3d4016e08000e5015660830808011a5029d10803604c45c005e0801ef7001de880060804e4f007eb4807e080003bca4d6080120847a400560312b000ae0805633000acc803c08000d308003770135a500660801f391125b08016,
  0x22089c00240806fb50025a4801e080004f08000ad153811006e080e423001a6c8042057790037e01c1cc002a02792000840803aeb000c68801c08000471ac520803608004070084b4800808021c7028cf4804608016e104a4d88080080fc290001b88058080000b159fd8801a0801183005b1c8028083463d0005ac801205b800006608448b700023480140800c2f003a248010080038f1a9a3c801e0800dfd0046508096086632b00012c803c080004308000bf040efd00483392f4005c08314db00016483ee08671800021c9da40016080319f0075d8806e310c3400b2080135d02b308811a0852937000114808a02b650005054dd900156085667d0000ec81180815db1000174806003b93400020800edb2928b0801e081205f00154c806a080c91900042080140800a811174a88040045108006e0514c4006a0399a8001a7f3264001808036e90058f480e20801e8f01092080a4029f3800cc080aabf000f808136,
  0x58eecc037209f0a0001c080240b0017e88018080021d0094f8800e01ab54000681c3700012148b64004e038ef000280378c00002080d65500011c804c0b4ffc001e08ea45b000048803c088e300098081b18d0008c0805808d175f000030800208041e704bc1c804608002c5100e0080081b0d3000340801931081498802071de6800340800ab5438de080e6026c2401d23f59d0033808007eb002b0082d40803ebf00b86880e008022390adba8801e0801acf01b394804208060f500224880d6080061f0b220c80080800d79001bbc80049719ac00260e76b80006080085f009adc8016080006109f330805a0e29140032c7e818003a080060d4bfcfc803c01d2d4006608007d34ceb40800808aec97000070801008000ef080010f00f9f10012080025900ffe4804208075e500235880982781e8005216521c00387feae400d20b8f0000f008000df71d0a083a6,
  0x8000b5287b54c06a081354d00016880aa9a165400041268ac001808de37700002480060802d9d01ad008086164ca4002208003c70065708008080017f02486080a01cfb60002c2dec08002e080089b016314812640d220043e4ecf3c000c080169f0027fc807a08158b1001d4881cc081212b0036c0810e080013921ab84800e353a980018080d5770002788030080c595000208803c08000ad0800133025d010030088a18500002080b4bae94800427b36d4007e043e68003c0800b5d01874080189fe710000618b3d4000c8de5040006041660000a77f1cc00b602d320003c0bdf38000a08038050353048078081605b00012c80c208001cf008620801c080358001a0c78d2d0000048004080006d8e22648030080001336d5e4804a08018f5000db8834c0800233080026b0326a1019408018b90029a8806a0800581062a248054080017f0adc9480080809787005a8c805e3f04500056,
  0x16c54c001608005090637b0802408ab25f00001880a2086c6e300003c80a40879f9100005c801208052270246b8808208000bf03318c804e08020e3084198808a098911900000c803c0800f95294e94852205e57800080800bcb41106880a00804165001428800c921f60001a0800f4f017d64802a08002ab022cb8803608018e500302c807c080007f66fa5c8050358364000a08004a326574080422f29740008080046902c674807808098f50050d48028309f9c001a376bc8003c887e400084080af9900020880b2081666d00108c8032141b50005a0306ac00fa0355c800740801633000a60806459f958000e0808c3b00163c82580800ae5001844844408039af0015f4804008008530964a480380da624004032fd9c00060b77c800b436bfa00012064c14000c4a26bc000802c22400060800be900510880900802531001f5880040800119080011b04bc61001208068d1000a148068,
  0x863b5d00008480181f26cc000c08111b3001b0c80d84971cc022a168e6801e60fe77c0136080df85002b208062a7338c0004080e07b000774803e08000e38cc2b88022081ac9900009c801e0800d01010ff88006080631d00054c802408004bd08004cd0074f5000801ac6c00420936891000010800a82467c007e0810c3d0005a0803c9a0998002c04bb30024408004fd6a10b880fe5cd1dc0016080002f04dee080180810f79003e108008080006d08e7e08060080189d006da0802808074dd000930801408003372e04d8800a1330d400982800005bcce0480ac80c9940062080295d002b488046080146f000fb4823c0801fb5000ff483d206aea000040c5c58006e01a8fc001002a0e400480800e170148ec802a228e88004e081466900078c80300800b3f3efea4800805a64400340429b400860802ff9000598802408000e5021430802a05dae402d00804a1d0014cc8030,
  0x800b5700542481ec09156c005a08000c129d5408026080055708006bb0038a500663895a8004e080148d3375ac80d60800c73002d608104cc9e98005408163990003b0801006fcf0003604e2ac02be08001c101c188814c080ab0000619bb5c0046080016f024fd880500264c8000c08005094692408012080132d001ef4802e08003a93501c0800e06a3ac0046353628002a0802467119e8c806c08000ef08002d7064d65003e08034bb000b9083a609520b700000c806c081b3430003b48092080023917a088800c08001e7080025105b091000a088374002c0800b99003f8c80e4080e1bf00061c81320802ed30006e8800408000e502bfb0806e080022d024e2c800c080772d000454800a293b68001a080882100026c804009d584f00000c80060811365005118800e0c86b4019e080023b00661080400800b7b17f3d080a2368a3c006e051dd0001c08095050003788002266fd4006008ddc400ae043a78009a,
  0x80011b13eccc804408000590800065075f4500fa08001a5272220819a08287ff00006483720ce1e8002e08006a1009f6c8038aeff9400be3da580001e0849b4000e080141b0064488034080201b0a4c40801225e5c4000e1df780002e0800371005934801a08105cd0003b0802208e194f000024802008009ad09833c801c0e22e400141d49f4007c9a7dfc008a01c200006c0b26f8002002505800ac0947d00138030ae000320804d410004ac80100800f25001914806e08008e1001f40827408000a72037488408088bc37000078803e080047f008384800607d2c000100346e0001208024f7004fa480027c0978000a1430f4001a58cff000520800edb1fb50480120800a1f021d6880262c8664007e091ea0004e0801e49015aac81180800a813a1b748008064924002a085b5430000b0802406e49800660989f4900001480ae5b6a00015a,
  0x18000075f5698803c08047dd027810804412e558021416fe600104c17e18008e0f38dc0078080230b00465c800e0756d001560800761ce363c80581bf654001a080293f000b60805a080a805003d4c80400803d21001164801e080042708006650053d10066080035f9642cc804e0800eb90ab288802cad9b9000be198edc00560825380366065314003408063430231cc800808006499cc5ec807c0800dd30019a4801a0892633000038800a0254c401500805827027bc480f80804e1900c70480dc08029ab00921c80080800107015f2c8054080056502a554803c1e8dbc005e02f8b00006083fb9500026480081105ac00161cff68008c080031d069a7080e2080061100bd2481ee080032903df1080121c6414001209067c5000028803a7399a4002408001cd0879e4801408003cb00a6e480040807aa50001d480060800a7f002bb08050141e90003c0952e800820801273006744806c,
  0x6054b0012c080c18d006db881b408007f7027c9080260ba2bc002a086bad100005080040800259080034700a8a900060807f1500b7fc802008110c30004e4802e080142f02370080021bf2ec001e0800071098e40800c0499d8009426fe8000aa0800eb10063ec8040d0aff4004e9335d0003e08001cd048b1482700ce384015a080c2d5006f00804e08152e100054c800c082a34001a08032770107988034080011b080019901041101700802a830d1dd080d608009a900447c81dc0968caf00001480ea3cddc8006c539840004e30e134000a0296d00012080ed650002c4805c107854002214199000bc0ac8039000008804e785294000a0aa028002001bbf8000a3eeb540012c39c900032080030102b55c8052029358004e0800233a12fd4803008030bf00087c80544879ec0008be724c0028080095900387c807219ec60005a0801b4f01a2148012,
  0x373980032080023309f1b48076145a8801da080033b0b0994839e080263b0ea4a88112035814003e080103d069a888006091dd400720801327021128801849f7f800060802e79001894800a0800cb3059d78806e08b6f890000ac801208052c9006b68801e0951ac00880811d4d001b84804840fd9400f888878400100e4fb4002c0815d1b0009bc802e283d58001a0801367000dfc808a08043c704b400800608086170095a4800a08042d3000ea08050080062b0065c0809c0820a5500057880c01502180048080e4c7000158807c17010000720804897000b64817c08425400460802e030054a880020847fc006a08000f10800101112ec100900808fb90017a080c8022450000a0802665001164804a69bd68001e1ce8440016080021d57c600801802be9000720809ef5000eac813207db9800180794b8005010382800240800649003d1080580246c00458,
  0x80e177000b6c806a080007f02b6b08008bf99e0002a3c5f3c00c002cb4c0012080b27b004718801e273724007c3f3a140042091230007201c974000e081c39d0014308064b33ef80072274b84005011467403a83ba16c004006c1bc04980800617008d9c800e083464f00005880960806e3b00171480120c6638000c080b599002360801608002f530bcac800e2c5d68000a0818b1d00108c802a0fd6b0010401bd28001808076db006418803a24ed54000c080060d0dac7c80541832f4001e0803a31047778802408010a3002e808008080017540b350807608008153e6e44804a08000e908002650125b1000a08003a900939c801a086246d000028805408000610349008006957d4c00e80803833009b7c80d402b7d4002e08001c15843a0800208025730e4bd4801608001af22287080260801e3d0020d48082080118d0043e0806208b90c00be080235302d1e0812c,
  0x2235800400802ea308b00880146b8d00001c32c448010a0dea4c0040ca7f7c00d4080191b08992481da08001f72c2d988072080f3d700671c801c08018e51bd10480980801db30074ec80ca12be6803260dda7c032a149b7800405bc9c800144287d0002224b6dc002414b86c0032233b40002239b36400207765dc00345277fc00240800f475c85cc800c080a691001dc4800e080569b024e4880dc1ed5600026080b5ed00059c822608004cf00352880200803f41018478804e773374003c08086c3002dac8024259774003408000b501cc14810267590000740d07180024080ee4f000370800413ea68003008014b7008d7880a80208c8005a12f8f400660808f1500f3d8817420a450034e08012cd014ba4800c06da7c0020220d24004222058800a00800dc70018d88014080024b04b0508126,
  0x801d89001c8c803c08055e7006a44807e0801cb50120f08008080122b003460804808007cf003e9080540bfdb800b40ef98000660d89140216072de805106a0a18004813eb48001c08000073ece20801808029f3002430801408004a9013528802e08006d301cb9c80780271140020081e8590002248006080405d000650802208bb29100006c80120801fe7004d5880540802d890008a0804404a2780046084bca700011480608443bc004824b36400080b69fc001e2511d0007c345bb800141665100166093760900003c8198ad034c00027ea630000c987ec800c03b5b58009608000ef049dfc805e08372250006f08108080db67006e40831211192401ce31f3800080026780004c08019330c97c8808608178a30015648006084f2df0000d0804602130c000e0806a7b000628800403c360000c14e248005608343b700008c805a,
  0x3f484002a0800d8d004d08800a08024b5009aec801208006550c3240800e02691400120804243002300804827a030010c080a4ad00ac08805a08aac4d00003c806608000e30140e8826a080010f03f174826ca3c7bc027406c90c00de0800095080059f023989008a080091d2abc04801408644a5000034801808000e301773480160419d0000e0479fc008408688c3000064805e1e49b000142da508000a05ff4c002c08b00dd00007c80ea0804c93014fa880160805597000534801a0808ad70016a88022083801b00009c80260b3ccc5000008802e2e3a04004841175c006608243f700060080aa25b0440160234da4016808131e3000abc845c0810e710024cc81400809275000244802a193d500046080762d0096fc8002080062f038f00800608095b7005a8c808a5b86e000160818af70000b4803c9a5a74007a0800f43002ee8802408000ad0178008052080042d00d2b48066080055100c6f080f6,
  0x80040f1eb7fc8014080e9630003ac807008010fd0023ac8120080142100ae2480a808066d100f0e4806ec26818006a085071100006c803857ad14008ad3f0f000e22fcc4c009226b76800d20803fe90126ec809008022f700075480b808002930201e48158082171b000ae480e4100003d70fef4806404b12c000c08002770069fc817a080775f0172c8811607432c003608006cd00b870810e05527c00b20889a650000f08018080ba17000a208006080c6f10037148078080004708005570608c500cc080006702726480140800607008344800602f37800ac080060d04908080202606c00006080007f07f01c80520803c5b00051080420dd06401a003942402ac08a966300001c80a608006ad0eec38822a07f30c01a8449b740002080b76d007b80803601c22c00880494f40012080010d421920801e049b0c000c227b5c006208bd68002a01a7ec00120800989029cf08042,
  0x800e2706c6d08006083ea050000dc80ea3a09100004525fd8000608001af080032900dbfd005a036cd80042080e1ef005244802ad33a70003e59c21c00060803565030cc880c601a2c40028027dd402ea03fab801cc08015f707d2208008080f3d100029080420829729000ddc8064080648500072c802a0366f00072080c1db0002c48006080002908000c52a3001001208008c30361d480780802dd300204c80480800337005604807208002ab061158801a080004908000b509c91500fa31f83000fc0818f95000978803e084150300022481ae139680008005908000120801e2f002bac800a0801cf3001068802c0801b3b000df080128f4fac002a08001f7009f28804008007c900a8a880fe50e79c001e0880c0001e02981c0006080089f002cf8804c0800407057960831a5ac3f40144056fb4001c08000d308001011ebf0500aa0809715001568803a052b240024081aed3000ad4803c08005d1003f9c8024,
  0x800dab14530080061bcd7c002e080077300b0e8800e07db1c00540801eef02e15c802808009eb0030b4805c08024050014ec803a49c24800960802e3700dfa480300801f0f006cfc8054030bac000e0364b8007e05c2ac0028a8468c00125918b800800801cc9001e28852201a36c038a080076104e34080040800b293aeb88805408013d500129080020b52340016080035f2e90208038a214f00006080b3cb00020c806027865c000a080069d0f6810806e39e5040004095f8a5000024801208004495b3a288092080065500d39c802ed38c78002408015cd19adc080268bc2c4001613300800480361f8001e08006470a5024805c0800f070a1c2c807e8add3800760801cb70019d48366080097102c85081da080281f04c4c481521afe2800780884a09000118801808100fd0017f8810e080175d05364480c608101590008f080580800097080010d1287c10036d8de3c0032,
  0x8eaedc01aa300ff80168080280d001868801e080138100866c801806730c0046029d90008408080a500aea88150080094d006b58801808001613683e880241bd410000e0ac154000a082a1c9000060804e3549b40026080050904b84880340800641007ef0801208af07500003c800e0a0ed000400800b2365de108006080b015000bdc8008080017f0120a4800c08882950000d4802e080001d08004a90ff3c1002c080103901ea88801c080637f00a830802608007730096648076050f880018b261b8001a08010a507cf7c807c075d2c003c01e954006e1c352800ac093e1000080cb32000d80800071080075101fab1024a0800d2b01167c80b0cc59fc02f8080010d04151482f60801091010160811806e5b0000210000fb021d54801c0801f9102bf14803221e65000101fd7f0003807b9800030081b9f70003e080221a919c001e08498110002a0802a080010101e15c8026,
  0xbfb800026080187d0229cc80c408028d900f69c8122057d5801624582b40036080844100a888800a6d3e6c002a0801aab0cc0308134c599480102031a74004602c538000c080047f093840805a0800065080018d031c1500028d1118014e093b1c00e6021fe00096080051110a29c8024083935b0001ac802e080028d074a9080140809b1700c9b8816c03681003381f6f6000060801ddb0456ac801c05022c000608021b307437080248f5de800420805d6701c50c806226888001080391f0000a2d6d8c004e08302270003c0803608004bd0800665002f05021839fd3c000a01a4f0002c5a1b28001008018f501c908804e080085901d0f480660800c5b03bf10805c080334700198880280800e2719d14880d4677180005a08024bb00aedc8010081108100065480541014e400440801f1b0040b4808408518630000d48532025d70002c0300380036,
  0x8196f30007288018080111507d15880280800649009558802408001c108002b300c84100d2023ed4009e15332000124399dc000a97a928006c08148af0001b0803e06d9fc002a08116fb0008808058080002514cdf0806e3f0f340144080017f0109c4809a7d8d5802d2070fe400c608a49bf00006880480200f8004608198eb0001a48020081b0310007dc801c0800dbd04d1848032080074b0072b0801c080026b873fd88006080335b04533c80540800ffb05dc54800c0808c890005dc80d208000a7b8d7d881760ca45c0196080654b001d10818e0800fe9203764803636c938002808001a3066408808a0806a8d00030c801e08002dd253c0880200d674802680831f370002b880c00801a4d006c48802a08000b547a92480441351b4001c0fe55c00900804eaf00743480240800b9316eaec800e080316d04c000808202a2f4002608fb31d000050801c08016f71a27e880729a25640014080de3b000bd48076,
  0x80242901bb5c803a181ab8020a08092bf00317480022ddd60006611a794003c08e1d9700001c8028080445100e3348036080068500432080020804f8500242c804002796c01020806f110002b8806008b164700004880ae05b0ec007a08000e904592880f60800acf00c094801808023290193f4813e1756d000e80800a1f6569a0832601f2340072051af0001c7d2ae800261128440036057680019e080dc99005bac80c4080033b5650bc800e04a960008e0800329014ab480140813b490008fc800c04970c001008030fd01125c807833d56c001801dae4009c08085cd008e5c800e1a4130003401f4b8001a080260b0034e48052a34cd0001402b118000a080031d28857c80200805921002d7c8724020d0c003005e2cc000e4c4a10007c08013af093348802c6c7f6000e20804f87017ed4800c02f72400fc080139307782c8002,
  0x800f0d001450818a080078d4204a4806e0806f53007220804608605930001bc809c039e7c00c608003f105679080500800f4f0071b0800457c8b80038080363700326880362e1e1c0094080028106e244801e077f88006c08004555dd230802a0800017080007f51525d001e0800b9328f500800278bb4c011805054400065ca9c0002008008710953808054891848000608026810e566480a2080521b00240880a0103b4801523ea83c045a080a6d500aa108036080177700363c803c08001a50c4bb4807a08003b301268880220835a65000114801e0804fff0114788068080009d0800133027cf9001e080ecf300046c805208038c5013f38818e080c3a700061c819e08005b30a7050800a08016070867e4800c56abdc0014080b2c30008cc803c76a9ec00460801b73008e68801494f15000400821a8d000150800208001e7020ef4806408001752509a4805a08009f709cf90801e080139f03b4fc8278d8319c0058084953b00003c8104,
  0x89810000408000e9517c0880144c7aa0008213251c000608053950006f0800c0801159000e88802a0a5204f00000c800208286a5000d608010959ac0003e1e034c0088080118300917482f00811d7700035c80ac08013eb03549c804e08006490fdf20807808008a500fa50806c08001c9031968803cae94200002325ba4001885c66c001267800800a205031402da08a57310000308222081eeff00099c800808004c7117364806424f30c006008e9ec00080cecbc001608d3999000018806008000a701a4788062ce0e9c019601e49802b20aa664005608013810c5cd8800c01bf20000c27d078001c080110527ced080600803995047bb0803e0953b03000014801801cfb4006001ad74003a082b307000330803c180fa8001e0800503070614800c1536b4002c4646bc004e080029305737080300812667000550813e05ab140462,
  0x1bac98000c080016f534d50801e080800300021c8030080da7b00048c802a028c80005408d528002408000e5080062301bd510072a0a82c001e03fdb0004a081a1e30005fc800a27c048008c5cdfd00072034a2400300db52401020803c5b00339880040800edb377e208026081073f0000dc800a08000d308000df030c010078085529b0002d082dec2ecc4011808013190154d480e623aa180042082525300071c80222b7f7000300963f81000030801208000f1080012501854d003c08019ab0010a4800c08002cf09483c806c853464007a166090003a0803a5b04589484560878700008107380007208029e90189bc80100800dcd003abc800e806020001008003ad003e40806e0836c5f0001dc802a33b8f00012254c14004666e460001e146cc40014080dd230030f4809c080a6df00016c8022778c80012c17e30801a608006d302c77c82a00800aed00ee548006,
  0x368600002208007550044f480362e22700030080067f0d485080180810133000840801801a070010424db3800849378800090b6a92004500800cb901b4c08022080296f01641c8032022fa8005208008cb012ec480180a1b28d00000c806606c318001e0c8c1c000206a8580078c834e8001c080007f1f257080b44a0da8000c04869000420773f402dc08098c900ecf4802a08022db0108008020080001f08000bf22bf41007e0803929000a64800a08002770906f08002082babd00005c80820861f150000488060080478904084880020805afb0034948034080518900093c80b6080015d0262d080300801d2100dcd081980800b2d0b3d80820a311eb401920a368ff00000880ae6686e4004032e494000c0ed474001e08cce35000018803c082f19b00012080180803c4f017130802008007eb012f708306080371b00047c809008069e30003bc80280800dfd296cdc807e08001c108003d10125290018,
  0x800fd300262c803a08a1c8001e7a4654000c08de04006c03203400780819f7b00057c8020080307d0985fc808208130e10005e8805006fd480040c7ea3800c20c78283000004824c2849d400700cd6bc0066080028d00a620810a08003b3028dfc854008001a5080038f03ca5500040b8e9c000208005d113fd8080400800aa90a5900806c08002f9725ce8802a0800449004824804e36e7a8004e080194500b16c802608000e910d6b080340801db70035e8801208b720300005480020bc840001808031270245308028930b4000147a0f3800460737c4004e08022310b46f08024081581d000138808ca4897002140800f4d0074b8806c0965d0000c01a568003c080c7ff002d0080b626bd3c001623a978007e0800a13007a94801e09f150000c785058000275d37c001e0325a800226ccc8400b02f5244038a0803bd10029e08090,
  0x573ec004e080386f001a48802407280001bc05f6d8001c083ed5b0000f080180802c35001b60805408139150021a8801e2b0434003c036174000608008bd03ab78803c0cfb40003008018eb00246080327fa7d40028080076d00417c80a809018c042c05406c0330113b7400360289c8003205aacc001008009e3003eac8038083966d0002bc80120802c87000760801601d9ac003e45c958000c080184900aee0801208193df000ac480162ccdf0002607a474001208001374518208070080044906bf408062080068506799480348efc14003c081d7eb0002f480a82b08cc014004f63c05ca0803b030005d881ba40ee0400140800e35371cb480044885a400c0080363701d0c4802a0837ead0000c0800211078c0006084e379000050802808000ad148b60800208012b90015bc802a04ec880006080179b0038a480189a4bb40078,
  0x54a41004e83996800166062484000608001c9080023901ff0900384a6f78001e080e8e500017c801c08016d3000aa48020080350901b9f4801801b964004cb9e7f4001e08000350ccd80806808043a50030d082a6080136703089c805a04e17000dc52f9f80032051ab4002e5615b8000e34a8c4001e5be7600012080157d0080d4805470986400120aa990000a080074514f3948048080158f00467480060809ac700dd4080b406385800cc08002bd2721c0802408c0e050000788188080103f02d358809408001d3051cc0802aa2b22c002001f0fc005e05ba700078080103d11808084162d6134019e685f480064081529500303080900463b000380801d950043c0801e01d3fc000a2f9d30000c08356800120804ac301b74480366c25380012026ebc003e082f9e3000068803c0800fa7009df080581a8b00000e,
  0x14fdd0007229906c0028038a9c0038080003d080032903df0d001008400c00120810d530004c8800c11e170001808000c108000ef01e84100604ef000004406f7d8007e573bbc001808015430081bc801608013bb1030e08056081095b00033480041fe5340044085334100014c802a081fedf0001d0804c4dcf8806601d91a80318080ca69000a3880540d1b20000e081956b000194802e080023300d2d8801a08029ed074264805a192b00004208000df03f28c800a0d58b8003e08091ed01148c8042415aa80010080109d0016988038134048005860d2a8002a0828d6500099c803e4929e800060305a4002a0892c3b0000c8802808000e907ac88802027fc980066080241700245c80062becb0002a075124002e148560001408142b10001a8805a03431c007e18ddf8002208018c118b994801e142128001a080eb6100011c8082,
  0x921b0001608069c5002f1c8008080006d080010d051b25002a0800065031c40805e04c0d4002c080230b0e4ecc802809928c500000c802a6d32d8005c084178b0000d08094080080f58d838833808003ad003c0884683ade48001c08018b900af50801e080037101e4748096082aaa900007880324e29ec000a08135f500177080bc080191b0063b880722749cc001c08000a702187c807255d5680018611d780006135bc4001a080005308001375f2379005209a7c40038028f0c000a0815a4b0009c0804a08043af0007fc803c0802b55002414800605328800460abf7a700000c81bc08075e50005c480920630800006080015d08001e700e625000a0803c350007e0804a080bd7100020c806a081c91f000a688060c8d4f8027601c1c4000e080d259000250805408004d553f578802e080017f10520480440801835002b4c81ced867a802760ad97401a80e86ec000e0800b47041ad080160801c3d000c54804a,
  0x8003df00d500804e4c04f4001401a63c001c0800b3fa4e494803c4e63e4001e657750012208073ab0002bc813008012af03291c84be0a8c7000345faf78002c080022d668cb0803a081c9330011f480140808d5f006764800c080127100d84c80300800f5b003784800a08053e900ad28800c0291f0009c6f871801a40816af900177080140974c800b80871380032080136901229c80581d3034006e0803a15008ab8802a3a00f40028d1271c001e10d928009e0364240012043f5800840803455014fe08016080385f0074948012032f10005013a530004e182fa4001e100e2800168ea21401e81caf0c030a0801c8d002dd8801a080535d0005ec806009d6ac0016073f6800561820d400060802b4f0006d0816c0800337024ac8805a5382e400180299f4001a080eabb0019c0800c08015252ecef8806c,
  0xd26900066080008b08001330d4ff5005a08004eb0092708008075ee00064080dd7d000618800813a318000a021d74002a08010f3172e6080120372fc002a08028610065b88050d955a8003c080003b0800071148cf1000a08003b30f030c802a1afaa80074080051504ff40820823607000c0080047f6ba7b08048b5b5a000260802e79000a3c801e08046c901f1f8801c0b5da000020804eaf004f4c800c0800db73bda7c8048080061f04e43c8028a92f24011c20b594006608001a30c27e080cc080226700e5e880060801d211620ec8016080040f6d25d080421ddb94001802cb7400242a5c3400ec080139113c15c84540b43e400481b3774002c18f2e40042086058d0000388058051ac801dc03e14000dc08004cd305d78803615bfc40008080fc010001048058080a061001a6480ce08005cb59a2c080124c727c0006080230300e2d0806616fd140022,
  0x80a53b00717c822e081792d000f78800e8e2acc00540a226c001e08008dd0397b8802403ac10002207734c001808005b300d25480447c4c3c005410c01c003613f5a000f0c44e0000220833bd700060c8002180000b7634f88024080014b080021d0f1db100040800515053aa8817a0c342c00624882d000301000049300170800a0833fa100006c803c080260b0030b4800208004431e2bc0805a19a9ec00540803cc700bc44805a09c95cd0000108042080096b0079cc803003364c007003069c000238d7e8001e1158d40070a54824001a1a3a880004342870008001e790004e080136d001cfc80280805ed9005ab480e60800c31018128807009051c300004880020808e7f0027a481a4a7de14014a08001cd241a688058182c8800320bae5c044a080227f009dd0806c04029800fa08004bd0208d480a24561e00008080316102af508070,
  0x1922e0005208025730041dc801421a03400343e453401040805507007bec80ca06afb001d40800b2301483880320266b40066090b98001c081da1900024080060802ba900588c802008021e5017da48016092b6800200de6b8008a0c69c1f0000048082080002908000b506be510032080e99500040c803a6e87280090080095f0124388026064cc404020800f53002618808408080f50071208022437dfc006c0805c3900063c808432ae94001808018fd163c14803202282800340af500005c08561c7000038807008000653f2568802cc1b670017808009ef00a02080540803f7d001998805408000250b72d080200a3f987000010802208004b100e88c81440803d7b001e5480620800bfb014500803a081387f00381c8038080078b010274803a0805f33001398801e0801df902d2f480020802659000ba88006080ca8d001c3480b401e67c001c06c1d400ea08003df004608825e080298f007f7480cc,
  0x804429000cd8801e08002e334196480360805219012810805c08004fd092f688064080296f0c8370805a05373c004e08000470800049057ea100560800fb50011d482e20d3c90002a63f2ec00b80800edb03a7f480480800709007e548020384d4c00460880b0034aafad1c00d080be9c000c1ea19400180800d8d00de3c800e08007e10166a8802e080151f01fbcc801a0800335040fb8801008002ef035c288036073ee4000608009f501617080ae082ecc00907039bc0038056e34005408076850004e48054080577d0003f4802417a92c002497aef400b20800295006ba081404154e0019cc89478025845d8a800420834e4900012c80440484e40042146278001c14de70006e080335f003d34804c5d47dc0086bea33000d0080031301671080500805700064080006705791881e808002d70b44288072080092f15874c80a804fbdc0102,
  0x80d8a1000f788012080041b008ba480ce2535f800227d798400187bc954005a0801f7502f10080144d565800664f5d0c00a80808a850005a4802a0210580088b1a698008670f76c0112064f0800e00800c070299a880d2080232703b774801008032f301947c8032100052f0446c08010398760002408002953022f8804a08058a3003a2480c403a67400ea01a08800065f2ddc002a342558001a6f068c01680800be130623c83220198c0005a0b6e2c00800800da302857c80423c5af800042a48000002080833f004a9c801610000110d55d0805008030bf055bd080e40b74580300043b280010080118d00f37880566332ec0004060e4c004e75fa980050183c58003c084b7130000e0807002f400004a02f53c000c2850dc001c0806b9500fd2c8098080069d05026c81860806600004,
  0x804d33002e20801409d5b800ca080066505696480300814ddd00018c800e0324e8002e6abbf4000e08009350295f0806608000ef0173148018720884007208005cb1e3f1080120801d530144c480a2084e75b0001888048080052706b318807c08008290c6ae0814626b72401c20ce51001200809a7f00769080f0080025134a69080940820cdb00043880120800a8b009e7c800e0a6f28003008225c5000898801c2b5e10003ea92acc006408000470a358482d80800c6d0016348084080160f003584800408000b30992ac803002b2fc00f8080a111000e7480480bc25400460680400006080124100324c80140801fff138c7c802808001b700ffcc8002080023b055e8880f0080040f01f1a8800408006d9003ff080781897e0002c089fd800a61ef18c005408005a7002dcc81da0206a002360802e3304d614802e0863a07000048801a08001f308002510243c50040080013d02831480080585940076,
  0x51d818000601f554000e0801e890bdc708030080d4e100155080600735b00034431868004a0805b25004a8c8030ab109c00d20800761002ef0800a08012cd0de6e480240803a03048b948078082f195000054802c03333400600e62fc01560803c0d0161c081ce01b49402228b12a0010e084fe79000034802e0801949002fe88036b4b1cc001e08001990510c0823c30c20800040806283001140801a0894a8700008c80dc1be43c0020080550d00c6f480520800c0b088f5080540811b67002718802408215ad0004808038034b7000181c8620001c169368001208000b3014c94802027952c006a0b56b0001a080d9a900027480d03b457c02dc57e0ac0026081d479000508803c251ce0004208002ef02f1ec800c08000bf1b619c803a080032b033990804a0800c8302bf948010044c0401260876ab700003083ae0802597001584805a0800985130e008090,
  0x85ceb0002a082c34700038c80e21f9068026c080006d080028309dea100640806b5701e28880421401e4006208021590006b0802e096e14b00000c802408feda1000054806e08032c9003ad0801c7bc4c8001208254e90000b4800e080763f000718809008f4e80118094f42b000018819202574c001e084ba61000078800207435c0046a17fd8001a0803ea10008248028080653f0070ec82300806c310074fc80b807161c01ca447cd00004080026904d38880060801b91005e748014080159b07a15c80340a2865b00000c8002080076d013dd8807c080860f000c9080b608095b1001f0480640b2b9c00f26edf880006080032b005edc807eafdf3001f819228000880800d2d002310806e08224b90003f4804008058f10030cc802a6e67c0000e45f4c40012080028700958080340801d1b000af8803608b829d00006c810e0804159000bd0816219d22c017a08027af008fe8822e080078b0116f48132,
  0x61cb0001801a940002c08032170196d88034080648500e880801e080000b08003d171fdcd401206a3e0002c1697d800de03d1240028414c8400c844a5ec00c4057d8c01260807b8b001038802608042c500095c800c0930b0700001c803a08026d50010808020080b5bb0069408042080088304f934807c084c0ed000054802c0803be30026748048080022306384480220581e80032080427d00082c801cbd828c0006080179b000ed08020a846700070080d99f00015080c8080cef5000d408006081799f000c2c80840436ac00fa08003ad0a4ad880544d0af0008001b05000e805cf4002ee080016101b27c806809472400780806817011e1c800a080035f0677108018080015b25d9a08008080048b3e77908018d62560001203d15c001e3ade40000a3e9c0400028197b800c6081f499000d2480d211784801a2080ad3f0034bc8014080009d08000e9018d1d001e,
  0x85706100009080120800a6f10047c80320802969003118807608e449700003c80a20800e6b1a3b3880240801c8100189080060dbf0c0042080015d0547e080300860cfd000240805c080524300264880b408011d10019a0812a0be68c05780273c4000404bf5400263058180004039600001a025abc002ad53a78003001e2a80022080044308c1e480780800e955b83fc800e3a22c8004c13275000b45f13a8005603d66c01a208066b50050b8800c0804ec1017ac0803e6cca94002a092a1000b2d47c3c0026080016f783d4080820813c43000b7c80268d66d0007e08019ab02a20c800408002692f54ac80560457c0001808002814a69f0809a027fe40006027c3000020a58fc005208001bb08002ef02b0090098a1a18800720801931008ce4818a080f26500390080c00800067145680840a0800a8523b7a480701989e4009608000b308002870529e10078,
  0x807907000474802a0800a49027780809886eb5000d80800515002c60800c0804831030758805201a19c00260a5fb170000088058182388002c08007c303a01080e2080c3070008ac803208002691d4e08801808030a3007e08806a08005a70043bc80148ed4ec009a083f67100055881822e5a04009a8fec5000141a64e800b80803d3f001188801a08085b7000634804208005ab4d008080300576a0003c08006d3014648837c08001cd0ec6d082e4a11698002a3fcf5c003c020344004c036f54005a08ca9000240803463053b08800808000c7d63168802822bfd8001e080d46900116480b4d2060c00088e94b40004080362300977480420c7038007a0802e1907433c803c03a724003012460c0072080009d29e978818023f5b80004049d10002419b708001e4da21c001885c7c4002a080006d0df1b88018080038f0708d88024,
  0x6c4080014097b80004e08031670824d4802e075528006c08004d5035a90802608320b300017c800a81e070003607260c00388463f40004080142f002eec8036033000006008003290cd740802408001a508003a90174a9002606661c00365b00c003d2080319901228c805a08054e900bc988396080368b01d44c80a20800f6b0151a8801808002d70af5e88018080ba2b0004e88040043548000c02fb80004e68c2ec001208019fd032dc0803c17a048001e08e74c0018038b2c00600803215000b7c80a80800a75002514802a07096800120807e730005c480066b58480078080008b080009501bf7940c6da9e14003869991c00240801bef0067948046080042d556ae8800e0804b07002cbc80a6080091d1619a0809008026f500c60080ec1783580022080025106ab0c801808025cd00b244814008084a90001dc804c03aa0400780801583022a348180d503e4006c,
  0x158560009008c17d100004081a208c87400bc0800ceb002a94801608003979f19f880e6080079f34f12c833c084791b0002e4800413f38c001a08021130c5a08804608001f70084e4800e2908d00030080035f0e05f080d84e0e200144086e729000038802e05ff3400ea2a7188008a08446b900012c803c080002b08000ad5a15cd00788f8d4c001e081b1b50000f0802a210b1c00020802485010e98823a3c340c012a083ee190003f0800209d4b4002e08000c7080028d0f13b1000c08affed0000188102080152b004bb4803c080016f8c0fdc80c609e970002405c3b80050080010db830288094080970f00150080481f45b0002cb89948001e1be8ac002a087554b0000c8800c080094d0056b084a808003c709d92080f822a71001900800137057a50800809d30000960800c4132f384803c080035f029324804608009357af2b0812c4ba75800d4080094300611080780800b8923a7a0801c,
  0x80269b06c4bc800e0800905883ce884c80f0a5800b808014cb184428803e0e1004005e37dfa0008408004bd7cbd98804a080048103ab5c80960800dcd13cc188004a37c7000180289e00060053e20000208028c100076c80340803853005dcc80420801c5509ad70800e08004d500d1d4802a080026500b2008094080215b095778801a7bfd840010080c2ff000504807408000b590e2dc802a6058a800880800b230062588084082bbe50002d081ec307278009c039ba0030608008e1001f1481b603400801fec1974c008c080046300c094802802edc4007a101890004e080adcb00454c803074d6bc0006080198104e358803608005d104790c80040829a89000894806e035eb800120603c4005e65b7b80008080c301000f9880421a9e8400060804eb30312e8803a080095909b97c800c0468e4008007ef340028019ac4006208044db0076e8803c,
  0x80007f0fecf4802c080cc2b0003bc809a0801b9d001890800e0800fb30013f4803c06f21400b46bb3b4004e080011b0f0b68815c093100000a080018d008e2c8006080024108002a502cfa100e60789f4006cd5d064002a08055b1001d18801c080220901a55080840800d8b45ae78804e08029bf00584480e40841dd300003c8122080041b81560083ba16a0ec00100800c11004524800c1fa19c00620800c6d002f30804e08062a500041c80348bfe840078080011b080013307cfed00a80800c9d36e694803c30fd14005c08028df03a624803a026ec800ea1d14bc00080233fc00162647080012878d54004e08195a3000b58800e30952c005a081cedd000868812a2546940030080049d096f2481b27ae87001560802c3500370c80b208099910002a0801e0281ac000c08039bb000d7480260800eef001ac080162b008c000e825478007208447bb000074802408d078100001c80ac,
  0x1262d0021e08015c5018d9480521fad900062081522100042480281d4f8400660225f0001a080035b03a8c4806405de7c032408258650001d4801403e57c00780801d09001064800a18906000380807075006c50800a033abc000208001d30339c8800a21645c0002388fc000763f017403500d83d400240e38e4001808082330079fc80280802681015b7c805a0802a8b0149e8800e0c76840052080332500568880360b0a9c002c0286b400701cfa1c024e0a10980114083fb5f00005080b2080011bc7cfec812806875c005a0284f8003070f6b8001e08148af00032c809c0309dc0004080683b00603c804e08000a7405e70807208020a1014694813e02e170021c606f4800ba7e31bc00aa04c03002200853c0b000090813e1c247400320800ac17d8cf0800c08a23e5000058802408008690765b081ba,
  0x7b2d000240800b2d0088c8800c080175d004a1080200caa5000a808005770053208022096c82300000c807808024dd00ba0c80741daa4c009a08006230c8b50801a0800f4f0409ac80280800aed1362e4800e088ed2100007080544f2f58002208004250070ec803e0807e050040b88006080277f037654804608005030f6090806c0800053080418805609479c0058080561500c6cc804e0596a0000c3d4f58033e08002f5128c2483900800265005d1c82ee08088610003508028080002f3c7c80803c08001cf06f70880122057f4005608055e7010c8880344e68d0002a0808f8d0008c480440800617114004800c08018d10043ac801c080be1500056480d2046500005409688d1000018801e0977dc001a08000d3080010d025199000408030d1000c6080560800af103fb9c804e8123a8003c08002bd431d2080041a8f980012330414003c0809fa300dd7c800c06506400ba8aa6500086082abdd00070c806a,
  0x1aa0b000c4080004906c7c880480807c31003cd880de14a32400c81ff42c018a080909d000288800c08294ef0003c0805c08079b1001c78801e08001b70276c4822608011ab0ee800803008000470952e0801e080052900c4a480c80ef34400040800509004ddc8006080023b006540804e22065c000e0806421000698818c604a300082048bdc005669ebc0005408026b301a5a88388ba5448014ca46ed0004c081764b000d98800c089dc0007e81909c002a7657500032081df770001f48046843f000098096f5e3000010800c0800683002c6880281829e8000805a7880052082f059000114806e08098cf00464880b80803fcd00526880600801693012eb8802408089390001e0820a0800151080029301115500140852c9f000034800c0802e9d000cc4801e01fe700028179b80000e08932170000ec80181024f40226074ad8001a080314500093480cc08082d50001b48406,
  0xdb6e6000285afa50005408006d35193d88014533e40002208004a901a97c800c08005bf01ae8c805402d5c4001402cd4c00040800a990050c4805c0df28c002808002a503339c808c0c62b4001208001af00c83883520800bcb01df7c816a080127300b95080ac0801d75007ab8817a080150b0025bc82c60ae2680090080d7a100026880721313a400040804bd9000edc804248d8d8000e07ab5400240c73e1500000480100812b810001148024083104b00029480260805cdd002590804001cd7000200456d00004080384700da28806808002f9056dc8807008003a90e809880500804255000f9881c80b259801ec0907afb000010835808616000060802a010b567480128d681000440800167080024b00b2e900ca01b87c008c080266900981480300800335041474800a02d8e80054080a1110052208006599c64002c69c41c005459bb4400840800c830ec98c819e,
  0x2b292400a239c4e000c6133fbc00300811bc02b408001c9030a0c808208005d5011d78823c24f9b00006083db3b0000a4809c0805f4701162c8058080953900522c8030080550d0006cc8008080368f0034f4802208cb473000018804408103490015e082e808015f7011b9080d608180bb0001bc800c0e6ba4002608003131c2f40804208416390000a4805403c40c004601f128007808001cd015cd8803608002f97cb81c8080044e1c000a08006410c6b88803c8ae7600050080100f00e38080d00801c091b2ca0803c080004f18163880721f853400080800aab00628480a0033234005c3d8284000c14595400f0019a2c001c08001bb1af214801208000590a0c0880b6080e2d900043c8082080a83b00310882e41295b0019c0814543003078801e024774004a08060800fa70293c01b0d3aff4005c02ec9400608c87d400d808095e900203c8006,
  0x426e04004440ee740042080215f002060807e080083f03b074842408002ef24f48c805a3c5a7800720d8f6c002402736c0080080178d005d14807e080031d053e40828806f3d000520823a430002ac8054807414025490c1f4003a0800b89004ba8800c09590650000308018c1bf0000201ec44000303aaae0002467df48000a0800c0b00138c802408001d3052224800e080089b00b6e08006080302300dda4802804ce3c00723f1b60004a08172030004cc801608016ed0032a08048268bf0005a03198c0062080817d00174881e408000df08001e70d75b1033815ff200006035894002e2456580002132fdc005201eed000540805b01001458807a2aba5c00f0128284003a08002a100ca20805a080076100faec8038080fca70004ac803008024430008248078080095901982c80120802029004f8880660801393002a8c80d20801f4b00f928803a,
  0x23708c000c0391e400360f6010008208009fd008f64802c0802a550c6404806a13aca0000e080e3d100043c804208061c700a6c0803408015bb1eacf8800205ab0c006408005650063b480240800e7d13bad480140604e4000c0800241080042501fded001615b89800440b3a10004e05a89c001808000ad15373c804208345f700008080226c36fc00620278a8006413371001ca0804a400ae08084f700e6c081b63bbbf40298162954004a08196430016f081380801e25002120800a0800dbd0021fc80c2080310301d5588010bc2848000c242190005ad7b1c4009602211001e808017ff0762a08016b60ed40002080045504cc10802e089c66d0000b4802a080adf9004bc080240800a7f07f818800c0800133ceeaa0806c0802af100dc38805a0801127325944805c08054df007bd48030080d7b30011cc8004080827b00045c807a08231350005c0806408003b3006ee88006,
  0x8001190800133334e19001808004d500d15880200800d3d005a88802808150fd0009788012938f04002608955db0000288028080110b00106880720800af10117b4808a080758b000540800c0806b110005888012080236b00d7ac801208000836a9aa0809e8bc9ac03227fb660002c080312d000908806a1d3184013a0464c0001e28e0dc007c0801ebb0e7ef480180246b4000c1e5454001213b7e000140442d8002408001a51a431081a8084125500006081401850200198080011b453fd08112080028d03987c800e086fea10001d0800408012d10aaf58807a080b37700031c8004094374002cd44c4400163166f8004ab1c8ec001e0890cb900006880240802c59004cd08046057c3c008a641730021c080b885006918809c580ec000f608068d100039c8384080134900132c81760800e751634e0800a0301a40056080385f0015a0801230243400661670f0004e,
  0x82345f0001d88012029f54000a080e56d00159080361734e4001e1549c8001a076d2c000c0cab10b000004806c24ed5c0040529314001801ad54001a080033d01f6408060080119b09bc8080cc0800989004a08804008333890000a8803e08001756435ac80a003f96c00360832fcb00024080c80806863001ff0806c0800827011f488078081a3cb0000f880960d9984010e16126002940801d63001168820408007eb04d390812408053830021488086080399500de34800402efbc0006080052f0cc9d8804e8ef80c0006a7a06000d80b02500014034b68005e6032c4009c08009a907833c804e2b8468003c08bc80008c15f4580030080095f006478801630ecdc001a08011e70040e882405cd7d8018a08003ad0041ac805c0297340102081b3830000888192082bac900076c83660804cf1007b98800c0c5bf0001c0801cb500a2a88030,
  0x801cb5004f8481f6080025f07d100821c0800fe9003cd8801808017ff06e298804808001df0800257036ee9000e0800e8700b4a4814e0800281010890806608000bf073cbc803208010730fcee08096080402b02379480ee080490d000fd883f2028544005208000250748b0804a08018490c70e48006042d10000a0b421c000e08003df7487c0807e081c71b000334801608ae280020080008b592f2880ee08011f5082fbc80500803d970090a4805a080079d012518803a0806ff1000a1480486b151c00262b5868008ac357ac0100080582d000f84806039a74c004a082e59b0002f080545c6fa8004004f878007a08244f700007c80220ab2d0002a08096a9001d4c802a68a9a801c808006a3002cb8862608006cd01dc44801e098f90001e08009230290d4804c08008db019404800208004b102e478800a0c1584003c080023901c9bc806e080623b0004108078080034701d920805808002ab04a31080780da580002c,
  0x800a7f160c20809e0800a67001f9c81960802ec30388f8806e27afdc018a02d7c8010a080069d8edee4817e0803551000ac88122080b0e1000a64801e2a1fe800120805e9f00131c8022643b90005608071330006ac800c15ea14009a0449b800540802011085d10805a080035503e6f4809c081416700132c808c080007f080038b08531d000a0828dab000228804a0884749000034800c08008270c0b5c80ee090c30002cb897a8001608005d15ed844801814a60c03ea143fe8029c080010d011bf0819204f11400540800463005e0c808202eec0001a080010702f4a4803602072000220800b6f172e84803c080504500c834804208003f5011a60808c1ea4c80036080038fd74c94800a09f0a8005479dd600030080c509005dc08026080751f01204c80100657e4001e08013eb009bb88012080004f0d3c4480780822ce70000fc8026080079f0087c880340804bbb000cf080140808735009578801e,
  0x12a5f00210289b300222044de4002009c41cb00001480400800397080078d0072e5009208008dd0098f8807203d73c00248a94cc0012a6ea58004808000fb08004c70157e9001e038144000a08000b308001a5016789004a0a25a4004058632c0036072b5801aa080669700114c811004c70c000408011a70e759480500802e33001cb48018055354005e08000ad5d4830806e23683c007e080730300bcc8825e03678402040b83e4001201ec5000529b43e4001e0801565020df0802a1557cc0042ac17d800020800c890051a4804008034af0010d48008038cec012a0806989001d1083a21205ac00aa0487d8003a08002330b5074800e08000ef04bcc8802a080051108006470071450024080421f009ac4803a08000670f6438801808c03a100001880320c77eb900000480700fd914000e0828bc10000b8802eac6b8400060800cb9003fc080a4080c461009e0881cc,
  0x8005771da1ac80b408006ad00433480ba14066800ee08169d30000fc80180814c7500066c80a80801e49006edc80660805da9020e50843a080063d2c7b74803008116f500065c80160801f9901c7d0801e08011d10105b4800eae771800360cf9dc002a76e2f800060491740004080076d008c1c8036080420501306880c2080f13d0017cc803403b10c0012ab706800260800ab502dd0c80ae04d900002e8fb34402d8be8134004090da3404ee0940880024080069d2daaf0802a08026810a02a4800603e950000c6a4348001608042730249cc80060f29a000241ee4d800182f16a8001e0b3f7c00740814add000a0c80fa19089000e6080917b005ad4802e01dbc800205a28a8001c08007559aba50806e080035912217c80480d77ec005208176d7000420801a0800133076c6480a008017cb01719c80201ea6dc00940d81bc01da,
  0x3cdcec002c02796400840800a61015a7c80d2080035b176ba0808a0803029031034818a0800955003858836808006171abca88030625fb8003a0800bdd00632480a4028ed401aa080187d005bb880520b4c0c0006b188f8004808011f513c9c880480800265218ef8802002aad800100c37f8008a080089f0298bc805c01af54002a080203301fcb8804c20991000243f826800440862533000080800a072a2c0074080029308004fd0109250004028a0400121bcb28000208005e75b8304802e26fa18005c3785c002620804bdf03654c80d4080008902de3c8030080044f3fa1748016080007f86971880600800fa75b2d9881940808ab3002f60812c08054d1000ad8801618cfb400060800013080063d175891001e08000ef01ec6c802c08a7fc000406405c004807e32402344493f40158080a76b0001ac803cdbee340022080045d0af2f0801a080144d0091c48024,
  0xb9320800240801247103fb080020c3a34005808001fd008214804e0800e170011a080f00acec0006608000432bb81c823c1d195c02c87782b400f80fe75c003a080128f03fa9881c227548400500520940016084561f000198800608021d7004adc807a08080770043a88046a2ff6c006c0800b2d00171c801a080564d0025a08028080144d0015f0801a0c2efc004e080a44d00dd0081180800c6d010170806801c40000060803191002254800c02164c005a08638c300002880580806bef00e778802c8c12e0003a08137350001a48020080f96d00050c834008077ef0002dc805608000d3080025101694101360b877c01260800b1100b32880ce080114549366c8058080626500024c80a4080bee70043dc81aa26daa0000a01a31c001408025d9046d2480520800bb9007440800c080038b0340c8803e080c8030004f480180804f8101c474807c2d61ec00d818b8a400a411a76c0034,
  0x4e39d800201bc57800223e26a40018019c2c000808129af00035c80222fb410002c08002ef075748800a0314940096080048b017a1880200801cf30010188040,
]

theorem S0 : RSFrame.seg 52065401000000 52065401997712 0x410400004114500115515115554515555554554555114555555451555515555515555555555154555545555555545514555115545515555555555555554555555554555555555555555555554555555555555555555555555554555555554555555555555555115515515554155555555515555555555555555554555555555555555555555555554555554554515555515555555555555555555555555555555545555555555555555555555555555555555515555555555555554555555555555555554555555555555515555555555555555555554555555555554554555515555555555555515555515555555545555555554555555555554555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555515155555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065400991808 0x0 D0 7557 = true := by decide +kernel

theorem F : RSFrame.finOK 52065401000000 52065402000000 52065401997712 0x410400004114500115515115554515555554554555114555555451555515555515555555555154555545555555545514555115545515555555555555554555555554555555555555555555554555555555555555555555555554555555554555555555555555115515515554155555555515555555555555555554555555555555555555555555554555554554515555515555555555555555555555555555555545555555555555555555555555555555555515555555555555554555555555555555554555555555555515555555555555555555554555555555554554555515555555555555515555515555555545555555554555555555554555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555515155555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065401 * 1000000 ≤ n → n < 52065402 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065401000000 52065400991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065401 <= b) (hhi : b < 52065402) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065401 52065402 RSData.cov b hb hlo hhi
