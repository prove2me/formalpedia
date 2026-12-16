-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065144
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:19.477789+00:00
-- url     : https://prove2.me/submissions/f6ffdea8-3b59-4241-bcf8-64aac648b908

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065144. Every even n in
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
  0x8d701b00003480ca08000df014a00824602a204057e08000b507c918802830eb08000e776bfc001e04561000100805afd01cf50802c08052970320f8801ed46fb400340804b8501785c800608001eb009ee880321c369400040800883b6ccc48014088eaa5000034807e080c06d0001b880180708980004080602f0275a0803c085ff8004208c874100008480082fc4c4000608579fb000098802e08029d504907480188ec47c00860a56e3b00001080f08f7cb000ca08053ab006bc486fe080005306b74080220800ec3034284804a3733a80042028c64005210000d3b35740803c449e68003020a9d800180cfbb8003001b558000c8bdf40006c084f4cb0000788062080465d0436f480424071200046080828100090c801a0fcee0002208004cf003f6c8008080010d024b3c808a080013d0364e880728177cc000a57ae0000e00d1bc01624,
  0x1ceb0069008276010000d0801e811ea4003617f96800fc068b9000420881a7f00008c802802583c003cb92f440036082be650000a8800e08008e109742480220809b63006b88805c0d75c0003c02db380030ab0b18006c080009708000a30b171100160805e2700f3cc800608ea181000048800c30c3c000cc08175330013f8800608a8040018023364006001a0f40002080021d06d408805808004433063a8804e8221440060081011100062487e208001eb080051101af4901540800e87193bf0800c13b738003c08003d10110a0801494a158001808431170001588004080094304b9c0803e069f2c00be072528007205bcec0032080027708003c701be8100220a4899f00000c8008128324005a080022d008c788004047c1000188efa40001408000650323c8800a021e64000eaf11b8003008cb09f0000288016087b965000054805a0801867224ad8810a,
  0x8007db03ce10802a0c282c018c080c7c1006f84803810669c00d6081870d000ee8807808005b3013ba8800206e7bc006601ceb800a0080161900ce8880e40809fc70005a0800c0813d510004988012d2e5ec002c080093518019c803608b032700002080480865029000050803608019fd000964801c4203b40050256694001c0802173035034800e3c9c2800420806dcd00bbe48144a39aec04b40807e0500033c80980800c5f017cb4820a0b45c000480806e77005f908010080035900e1f080360294540012080326f008400801a01e3bc003607072000a60800427295cec800c080111500198c801e973ec000120b706c002c62b06400760800c9500412880545865f0002c08047cb009b18806608062ff0054ec807c0800f0b00ec1c80781ed16400180800d8b006834803e0805855005de8803a080025f135714802c1f94bc00121308f800a00806193001ab880bc,
  0xe77a0002801c41000020803cbf016e9480280fd02c002408005f3005ab480482370fc0048285444007804271400f60841a79000078805c080002b0800515078d4100460801afb000aa48032080006d026f30804c0802a890044b8803c033240005420b0380024139770005a08048070033b481ce080008b02058080d4080286703ddc8813c84d4a0000e2fb9cc00700800fe900b79c802c1ae934003c083997d00058480420441d000b4080154900a23880b8079f0800ba0800cf705ccf480c20216400024064478005e230afc007a0763b8003404932000243d825800063d4a5400120800065080011b2dad59006e10768c00dc08cb44f0000848056212378004808002b3005ac880c6020e3c029a0801ec5000c288010174198000208892a500001c80a60801625090c4880540800685a28ac080202ca080002e08012fd0b241c805a,
  0x66550001e08010fd0c6f1c800a08006070109208006080edf5000564803c08381b50000b4804e971280002c08017f50019d88046516edc003e0bde6000c6080273501a87c818c50d7cc03f6069c70026a8e015c004608005fb0103b0806e080551b01435c801c05e4f4014a080771b00b118800e0800c07001d0c803008000d311b3cc800a59ddc8004a08004931da3c480043ad1fc003608007090077d0804e080025f00774c80140800517004844801608018b9008d00800c080013d118788807808075f50003a880a81a60e800200200c8003c08001012c40b0804008001a5216c30801a088c24003a08001eb07a8388006039ffc00f25181c8004e08008bd05767c85ac605be4003c08aeecb00006484860809b5900b8a08046080c6cb00207c801e08000970a4478800c08004cd2ef6808012051a74001a149bd80090020ca8003c08001d3080030105269100107291500008,
  0x7303e8004008003ad061ed88044b36450001c0833233000618802c08127390005608010080007102418080e41b0d980048080b98d002148805a74681400480811713003d5c80420801f0d000c6080960810b8300054c810e0803c6501690880c808a340f000038825e0807d630022cc808a0428980028080012500fa08802a0810a0f00078c803608082fd001278802c0800b15015af0802a080311900facc80300bb154015c0822bc010808ac5c003c4beb4c000a024be8001a08000a304694c80540994c0b00001c807c103a040006080027703d8a8803808000c1080078d0141b900341f0dd0003c080073723e3388030080067f002e68847c08037d500184083340619f8021e2f4c5c001808095e900c9148018510c44000a08019a30014b8801a08003e500982480040818ce3001674800201aa68004608018490013ec80180800a3100789c804e080010107ce9080800d1330005808854d10001208038,
  0x800185080026908d0a501c0080017500b85c816e08091db004d7080063530f4004a01b3100012a1220400341376dc006c08019fd0435b4801a0804ec1000518801808054a90006588012080a9a30094fc80ae8ced68006408048a100c660807208006a10100ec805a03d4b8052256af0c004e0805fd5001338803e763774001c0800581061314802c0814d730000ac8024080546d013ed48054080644f00866c801851ad2c00e80808413004a4c801e080359900177080082297e00046080007f08003d70252e5000c0800dd301f734802c08117670001dc8004080443f007b9c802a08006df1ddeb880020a2d04000c08005271407dc804e095e3e7000010804e0807c1b00526c83000828bd7000614800a08032cf0007e0806604ade40050714a6c003c1aa2d401ae52cce0008021bae000900806f83005d80805208df8400183d161c00e00f2ce403300803a790006dc80280949740002,
  0x80170900126c807a033db8000608014a1000f8c800c0806c6700028c802429e57400c408001c9081da481521cf5e001cc0804d810003188008089e771000028801c08008bd562b0080a208005e7a084bc8134080010708002b301051500660803ed700c008800c0829d00016020a9c00a801f5e4004e08003132bac28800208055b102f8c4800a08f0400020080a283000200804e57982c000c080cd5100034c80f6d512e0021c080134f2799f880c0037df800dc2b8a500006080562300075c803608002bd014ce8801e0864739000084801208091130006188018080025900d3988008080396b0014d88066080bd0d000c4c85c4080093500346c800408025ab002424801208028610bbc08801208000bf10179c802a5abca000600801003001620803808014b1002a108022038ebc000e1c7bf0001c34c8a800082029b8006408000111a64c0805014a760006a401e5c0042246a08006e,
  0xc78e8000b801aeb0003e030d9c0018080095f4988a4804c080026b26b7348008081374b001864802a08131c50002d8806c77abb00084080dee30009f8805409896230000208096081d06b000094808e0801e95084af8801804b1080062c7774c00b2030840005c08000a301e808803403df2000266842fc00587cceb4003008007d302d51c802a0c675002ba080e2af0002848108080d82300613481aa080e423001ee8800a0b790c00920804751001660809a0805ad300af7482b4084268b00010480480805071000d3c801c0812c1d0001a48018080df090002dc800e080023901b07080a00804cfd000b1080b44a0a7800fc08000251bd0508012202aac00020804d83004d0880224ac424003c0a76af300000c8032080061f1c7ae8802e080094f027114800c08205ab00131480920310d0008e080161900182482c0ad516c006408064f9002f34800609dbc00018080a597002b508012,
  0x804325000614800482409400381cfc94002408007270038fc8030083114d0000ac807032cf6400b008021130019b480540801fa50113bc80b2080480b027ae0801408361b50001788066047dbc0036080079d01ac80805a1ebfe4002208000831d092880800816f1f0000c8806422ca4000de08c590f000024804201ae8001b8cb25d000280802263085140803808005810457108102080483100a1b480461ba2c000e4080006110c728800205f39c0066080df3d000358810e080008b08000e315263d001e9bfcf000784cc9a00120080884300e6208154bd6fd800061534bc008c0800edb016b2c800a0801795185f4080f20267dc0012080267b051718800c0b086000403b18a000ea24c75c016e0800b3f2bf71080180800493a34340809c04b408005408001cf016f2080aa08b94c00dc19d16c03a8092ec3500000c8008080a229000484804e0753c8006c,
  0x8073ab0007a4809002ee6c003808004ebbe26c4802e0823a470005a0802c08008c300ab98807601f044001e0802f4b00fea08012080019906050480480531fc006e0be090007e0ae31404d808005e710aba4803e08012fd029978805e080030501544480440800c2f0262ac80580800ae509278480320800517003890803c08006a10114b8801e696284005208beee50000a880380be378000c0808a350039d080361eaa240022080001d080031d24b401002408011810191e88014113350000a019c5c003608005d5091e3080c008002330744f08044080010d010d18802844bf6800560c820c005a08029e9008a6880421a9384005208000970209d081d40218b802d80e88f802e0080038b9a54f880b408452390002108018080116f1039808074165de8000a056dcc00320800df3018760805408024df077de8800c08018ad00ef60801e19bd240022865020003608008e900dac48014,
  0x10c3e0017c02af08047e082bc45000924804e938df0006008ea9ad00003082180808927000460803618c2440010146964001e080011901c0988002080574d009d0c8010085a823000144800e08009ad006268804c35604000024eb25401b6080353b00833080100801c09001f5080e008082090015b080184bd040001008002a5140d6080240800f7f009e5880360eb5cc00a404bc14001c1c4e2c000c088578300008481be07ddb8045c335d20037e080aed1001b5c800a07e390004a13189c001e0865d49000040803a01c674001209bf239000018807222c3a4000c084fe230000848024074a54004e08068990012a88024226980004401cfa8004e080177b074f548046080013d01c2f0801809fae0003208000b31cca8480400800d790d0a64800c080016100fdd4801e02c9e8005c055610003a08025270bdccc800c4cbeac000c,
  0xc8bf44017a08009c7194b3880020c554b3000004806c080023300ea44802e080026502727080181a75a000325295ac00340801c27001044801a1d83a0000408002bd012348803201df44002408008bd007a448012261328009a0816d2f00027c80022e0c900072361a0c00485a2ef4019809f0440018080abdd007b7c8010080d16b00165c8054080467f000d44809e080144d065518800a08003a9a80b4c802c0809feb00ad8c80a6080834d0003c080d2080050b2d909c850408083650009e481d4409ecc002408094e70012e4802c240cf4000c049514003c1e529c0058d168a400065ee180003e080005308000e94f892d005e080778100bef8805408062410002a080140bdfc8008208d6a9b000024800208008f50373708016080090710fe54803e0238d80006080015d02902c801c08003fb00978c80b608003cb004628801c04dbe0001a08015b5000df4804e0477100058,
  0x829d350006c0803e023e9c00180e2ebc00d61f5e580006302ea400121606c8000808000951e40d880aca9a850000c0807a65017208806211569400960806217004bb880280803cb501f488804e0802d8900210c804e0819b8f000840800e12c70c00b40aa234004c081e4a300011482e401c054017ec09360020608028bd001d448132080040f0293308208670da000380807853000b90801e0811f330020bc80280b133c005a1376d00014080588d000668800c2b975000420800ffd003d848010087f1b900015c80320675380006c1cd84003c085319d00024480040800b2300186c8024080990d0001a4802a3ad640003c0802d3b001638800c08052e5000f9080080f6e60002406b6c8001626d75c0032081fd3b0000c88082080015d17fbec8216116478003c080061fd973a0801a080002910cd2c80ea1be6480100080fd550009d8846e,
  0x3552f4003a080642b014730801408000efc8c558802808009550034088032080690d000a3c803450befc002402096400023ea080003a08004a902fe8c800e08001911025b08084a04fc8003c082899f0004d08046080092500621c80a408005150268348016080010f00da7080b614375c05dc0fd054007e0800acf40063080f608164c300013480c608003f10144288010027b88004208055d9000d748042080a82b000870809008017bf003330801803bbe000240687a8001468c350005808000b33821408014080d2fd000a88805a1f4dec00c4080006132da8c801e01c0e0001808136270007b08092085d07700005c800a1a647800240800089080082901aaf100420806c7d00cbac8018080030100651c8054064d7c002a052440001e080b5af0001a480260a8f051000008802a09ff52900001480460802bfd000f7880aa080632f027524831010000655d533481947e6a9c008e0803dbb001fe08030,
  0x7cce401500801d69072fec81928aff80001014a420002a08000e90800107077de500360371a000240800b110208c8803024ca380024a712d0004e08009e300b76c802601bf080064080002f080008905190102ba0820fa50013ac804203fb1800d6095265f00000c810a78e75801d2089814003e069aa800f624f9a4000a080c46f002e08809c0812157000810804e0803a7903e46c8014080eab900029c801c0800fb5002a6c800e080a60d0004e880100800a99006c48800e09a2140022080404500037880200843d810003e8805e49710c001a033ec8001c02c910001808001510a65c08014081227b003928806a6c239400923ed1600012028dec009608036cd000ef0869c5fa51800600549e8016616c20c019e08033cb001410800807fe400040080042d003b40803008005cb009720800c080a40f000678801208009ef01e54c8026098c38002a,
  0x8000df01a8ec801847946c007808009f5001e5480960800251012f308044100f88004e0810b250009c4802208004250a45f8804e03704400081cca3c0048080038b00be1c808e0800be9572130803008011ab003ff080260d514c010819611400300852f73000304801208000fb10e0508046080634100d05c802a08116e70042f0800208036b900059c813c08000b305f2bc80682449ac005808023b10216b480060803c1f0013c8801e080657d0230c4807e0514b0020605011c000c03e534046e3bb3d00004080026902bf6880c0080229f0033a8804408001d308c98080940803d210184988032080438d001054801e2c0b78002211501400180803145001b54801a019750008808000d3250800802a08008592be2348030080442300d8cc804e08016e5002730800608002bd04d99480a8080312d0129cc801208003b308005270098d100622edf3c000a080089f02d6a8805c08009eb00bae0802a04a02c0084,
  0x8005d10a69a0803608001cf01cbac800a0818eab0003608024080005308446880a808005e70055f880c0ac8bb8011a094224002a08000e5080080f01488100320800683081dc480240b575c000c19dadc003a0f9fd80012080073700432c809c65cc4c00860800b11011aa0802e0800d1300afd483b4d9f35c026a0807ead0053e88096080002f0553d48002651658008a080019926942c802a094450002a4ae1540028081ad4f000084805a08009ef032b0880120ce63400600cab54000215f95000542064c8000a08001190491dc8074094bcf900001480de052f900024672568005208017e1000e4c800224406000840856d710001d8802499bdd000b408089090022d8803a08008230633848002080004308000ef13a511002808075e5016620808c0de9680030038d080048088d51700002880b20805a3b000b3480aa0a4f2005040235e8003a08009fd5e2a2c80b4,
  0x2cc188004c3affe000e60801d9f0e45448168059e1c0022080007f03a740800627f1ec001a08008ef0e110080400319800182350384007e08001df0e4e8082089fb55000c80801633000aa080040800c9101f7588012092e7d700000c803e4c5aa8002e6d3c7400f0c73b0c010e080242900c8a0803008b680000c0c8208000e084cbc005e0eead001bc0800a7f04b558801a08001b73ca84c801817af2c00660afce8007e08001eb06b7ec8004bdacbc00c620d108000c04794000aa2243ec001270f498003c7fa1d0007e0809a610009bc836a08002a12c2080813e0800fa1019cbc801801ef9c000e080299b0016b88006081572d00038c804c01fb6c007a08005bf013960830c0800fef0028b880281ee478000c0801505001f208062039884003008007f702146c826a0801aa700ddd880245560a00060,
  0x8ddc8000608bd14300002480200d343c0036051c10004e080402b000bbc80241e5b3400060b2f400022080017b08001b70228fd0032080071f1aa5f8805e0c269402e20804289002c8880980800f5b343718801208036d102a7c480f413a274001a18cce8000cb1961000240800d2b0017f88072080044f1ae98480248d94fc006a3fb9b8001a0656e4001e080132d300b38800401c05000420813b2b000b7c80620800b8d005128800c89db9000ae0800b5715ec1480d00801039009a4482220e5d70004204d70c009c019bcc00260800611016988805a01c4a400280800107056eec806e080026901c8c88100080033d01f5d88288185658002008003e50163a880b20800b6f023b1480b608017e1004e388022080238301ef6c8014080332f0056ec800c080b5ab00026c803a08001e700ba3082280836bb10001e0802c080c7c1000bd8802408065a5000dc0807008002510bb9208014,
  0x50460009611b85400200dfc84008a0800043080009511bde1008e080006556631c800699160800380280580006080529300ac6c803608ad915000070802e0801c2d005424801e2ac9480140261bc80018025028006c048130000a0e7264004e080007f03138080f84af4b00114032db803d808db6802a008012cd3156c880486cfb18001e08503b90000c4805209f558000608370f300030c802a0801fe7002a78805ab39bbc0042080052f00bcd0803c08037a3000678809c080496900f8408036080068509111c80840800b2d446b8c80c8686b540070080b69b00095480b008015c10068e481242fe0a40048082e46b00063c801e01abc8006c08001b17028d080200802db50006d0801608009850024b48050080f38b00074c80fa08780850000308072081262b0003e480180800e9b01c92c807a04c53801a808001d300ab78829a080819d0034a4801438e4a4003a,
  0xcbcdf4001e628330000467c3f8002a06d20c003c566754000e0800283009f2082da036b4c017408001c945e034802022dcfc002a080c3130001d0800a08005570052a4800e08060bb01a3c080220801c2b0078fc8056087de4f000070807e04735c00c4ab705c004a62e8b804aeb2971c0002d4c9c8001805fae800960235f40006566590001c09ed39d000018800202d9a4001c080009502fed480420801d3901c3088066080009d9ad0948020031d5c002a080157f000b78800a086fdcf0000fc8060ae4aac0062085c621000080804803c050014401fc1800ee27c3b40152080052f32bce880767113240054072b04001255983000182fdc0000920800469146324827408021fb096b64805a125dc000663960fc006628f24800021637b4007c0211440050105e9c0016,
  0x80002f08005a7079681000c08001eb010818800808001070800233083c49003c0dbe20001c08133bb0004f880320804b25000c64803608077ad005e188028085dfad0000a8800c08002ab006c908006080909b002bd480960801349012408801804c18800e61c86ec0058080403f001c2c802a312138003c080006d0f3e40815e03349c002e0801d89002418824208b33c00c008015b515b06c83403f83f401340aaf3c001808759a10000448054080177b0077a48034080003d077c7c808cce95640076080010d08001cf024259000639c1bc000e0804f85007510801e0801af3000cdc802e06d518008a056f94001a0801343002bf080164193940078080052711664c8014080110b00a0b48036369ec000947f7748000608007eb1d6c6480840932c402c0cd531c007201f5a00018090070010c7dd408008c08220c10008c0800a080881900a80c805a31ce7800fc080011b08007d300f301001a,
  0x82461d0000708004080c3cb0076f880140cc220021608008bf097fc480ca32376000a8080384702f730846a080008b01d74c801c226884006807b904005a83ed0000b408275230000e88046d9f1dc002c08003df004004802208457b1000330801a08000a70411bc800a97ba38000c06531000a80800053080006731b54100180801e9504d73081160443cc03901f753c008a0802b550023f0802a08006d3b70914802443e494006419dc94002a080042702bae8803008002bd1bb8f882fc0801993096fe0815a0da3ac000208008ef0052a8803a08009050d49ac800608000610c9d0880ae03989400060811a95000480801a080013701f144803c7f50440028080327500a53c801e1fa47800200800a9f003b98803a08000df0cd53c801e08026ad0116e8800c02ff4000f60820ab50002c481b20edf70012408003b953938880180805b79000498803835b048009a0800f074c95cc802a,
  0x8027a702c314803047a1340058a3b204003208019b102990080760a749c000608e57dd00004880120800257063e7c80020801181011060806c054ea8001e0b4b14000c0311a400301372e400580800d2102c844800209a00e90000208030026fc0000a0a6a0400260813f550003e080340805d3100052880cc08166370002a0801a1caf8400ae08001a5012f10800608033d301b38c804ead7148000ab77b6c000e08017ff03689880ba08001e7041c9c80343381b4001e0cc06002b204ad6c00a20454680062080758900071c801208017c9000df08084080020902aaa8803004d728000a08005a700ebd4805408007e11dd1ec802a6d56d80044080a65d005cb0803002c330004e1db9dc0072080036d1f7530802a35b154007208029d50231f880d235bbc40160da622c000c0808db5011d24801e066c00007a839164001e,
  0xfbe7000a8081e63d00064080160807f63000c84804e080002b061b48800e0800cb504373c81261800013419170801882106001aa04d254026e02c790001e08a534002c089802f0000d4803a3fb748008a081ead3000384804e0800f2900ea78804a080891b000c5c8088d1e4f4012e0e8558001c63b7c0003e08016b5001d2480180800fb5000ea4803c0a192c001e03fce0001012c3c0037806aa7004100800509005030803c08029d7001688809605d2bc00221a9658001a0865fc0034083d18d0000b4802c0800fd135620c802e0800ec3128a18801e0ecd9c00363ce8b0000808a623b000040801c0801c4b0d243881760bb7e65000004805a08056e70085b8803a1d56740020080059f00386c805a332f800018081fc150003508100081b419000090804e4fc1dc00aa080148d13342080b2098a6c01080808bf7005cdc805a0c49f804e2,
  0xd8090009e894b5400060803e77005318804c080013955b810801245576c00720c6eb8003e08004451c447485be03f1d000cc08002870730b8816808bf5a3000038800408129470004e0801e08000c50a6314801401f834006a0801ddb00457880b6a4bdd400a208009d90034488052739adc00060802c0f002328807a0284fc002e08027b3012a08805008001850b5e08803408000b50fe970805c0807c930001d8808808055fd012be8803c0603f0007208020ff01779c806c0381e4053a98a000018c07225800060cfc9c000e0803c1f06134080120800283006754801e12436000249c7cd80052080043f148854805008096a7009ac480340806e1701005c8038174adc011208052eb0330d880320199340082080364f0223b0803c080149f080658802a140364003602524800e615e5f40054080064105a0d480240821c4f000ebc80220801d5d001d288014,
  0x80038b00f11480141f35dc008208000e51245c0806c080fe9f000438803009103800983bbbb800ae27689c020e0801475295fe083860318c4000a0802da9001740800808afc27000050801e08215ad0000dc803c089dea7000064800413701c00420801c4f002fd08018802a400006024d7400ea080022320c820801e45657c00361c24f80048b245f801080800dff206658802c080016f0955c080520800e21012264802c122374002e0801efd018b2880a208006c50045e480143966640006100002b4a29d0800c08026b30013d8804808034ff0018588030188e1800526b589c0024080078b001fbc81aa0419e803b60815d69002bdc80ee080769f00372081ec08f5f80038080f11b0001b8803a09b31c002c083290900010c80d802a4c4006001b764008208030ef002e988030080e045005e98804434c8d000300806427002570804808005ab05f5008028,
  0x3a27800983b0018000c0a0e40000408003cb003eb88054263bb0006e318ba4001202977002a60801edd00111480ac3c2cc4021277670803ca0802b3300c51c803003bd840024051bf400420800833540b2880260c38ba7000004801808675290000bc805204d2c800240801e01002b2080540475c8002c080052f01466080040800425373488802a08014cb001e9c803808000df0caef480ea0800047080014b03608100180802ddf0015508004195af8013e0a6fa4001813c14c00bc0802afb0111dc805a08e1f8b00001081180806fe90002408032081424b0004cc811e0467a0028a03cf7c03ae1669d000f0281f90000403ffa800540800be9001b60801a6e993c00061db460005808311f30003f08006080014bbca3b4801208007ed00fd80800602bc5c0066080a98b001158800e3d4614009008024b5002564801608362b10003c0802a,
  0x8001f3009370800643c37c0016080025f0079688030273588001a0800f4701d03c800a2ac630002c0802c3900abc880720667b400fa0287a003720808e1f00d974803c618a5c000808026f501afb4808e0801bd10071b880f8080187700c1b8804808004d500b2b880460f6c540074080947b0042a4801c0806593000a44828a0804c1b01455880a0080024b04ccc8802008000df143638803c01df60005407e75800044969b00048088c2000500800bfb0f67c080046eab880008369848002e080077324054c808c0803d9d05bad4805a3a8200001813463000b21000029be38cc808c042f04036a6dab8002a828c930003a16f5b4001e0b508000504cec200084082738b0002c881780832953000078801808021fb000eb88008080068508f168802a160b7c000401e72c0002080015bb2cd9880162aec4c0084080430700090c8006,
  0x7265c008a08467890000a0803418f0180014926450003002a1700028211ce000180801e89000ed08132058c8c006c086d3c029608001a301e2f8824c3fd490021c0800b9b001348818608045f701705480280802f6f03095480a435e67c00460820ec30001988062225de4003408024df03549c801408132af00048480280d803c00201008f4003a09e8b0001e683664003008055b700099c800209dc5b100001080ca025adc00060784b00012080008308000c511c76d0014080326f011fcc800608006bb0021b8805a0804e9100068c809a4f43d001da08016e1006ffc809811a23c00c4080002b080061105bfa5018608006d3091de8844c722fe000525a6864002608000e308001072589b1000a081c92d000384802cc5cf44001e019b08001208116ab000224803063165400341d06ac013e0800be1020ee0803c0e152800142c4e800048,
  0x80009502252480aa08b657900005080400803bcb000990802c08004c103f578806008021730486c8802e080077906a98c817a080051103250883de09d95c000e04a69000107a23b000480805b2500e10080027c314400063b93f0001eb919ac00525faa5001a4085412b00016880f0080025701132880080983180018080080f1f109880160801da5004c4481aa0800a1f6de138802c080b7a9001b50806c08497ef000038803008005d109f268801808001b1013a788024080226305fd208058123750005a11a5c4003e080076102e0408022080642100036c80083608cc000c022b4401980ba97b900000485520800053080017504f90100040d5eb8003c08000e5071280800e16511c000a084663d000090801a16ab040048080c28900085c809408051a7001944803c0440dc002a2fdd98008c08003fd133a80812608007cd1d1ae480a047e6ec00060814dbf001338804808043f90388988032,
  0x801fe7000c8c802e0820b3d0000a8800c080097100a8c0801e0800107080038b0156e5001e0801733010608803c086e5b10000f0803cac726800a8080448f012468817634468c001208987800220239ac00320961d0003a08021f500234c800c0b691c001808005cb00d5e4802aa56cc00078080017b08005d500b1310014080f8cb000a28803001e368005a06a8dc007e08053830011c88088080078b067908805a080024129db64803c0802777001af480120805363000b28806e0219a400ca08006bb0039a8805c635ad0040c04ced8001e0803b2d011fc4804a044968000c0a38d0001008024050bd51081980ed0c0003e08058270007948036081bbef000fb8804c080152b0198c0806273bcbc0036b39090012c0808ab300030881d209e4c7f00000c803e080038f32d90880701000013080003b1c5529006603e34c002408005bf01395c803c0800035080021d2d4f75002c5869c4006c0807dfb00c6a4801c,
  0x49ff8000e24e89c000608004630045d08060287b10013008027c100141080fe041a74000c080017f3740cc801c080049d00447c801208002ef264c6080447d501801a8118c3800f0375828056c0d89500022080023906d79480080800c73058d9c80160a3fb000680a6c00000622a444003c6f9fd4002e0801877058b6080782a5fd0000e0803e570022ac800436609c0048080d74500102c80320800b290ca468801206dfe400c4083f4f900009c81140f5c9400c808003d703302c80c6080834d000928804c0802e07000b10806e20fc5c000a08001996d596080449865880016080035f889d048090080314b01b7bc807202bb4800140805cbd01dbc0809c119b28000c61715000723ea25c00b408009a301009c8150056cfc00345ee3e400440801feb005bcc80520495f000b42de38801c40801ee3011b0082a6,
  0x8865430000a8807208010793620c4801a2ac710001e0800d0304fe948166986bc8003808c0f803ea080015d5d40e481ae0902b8001201c374000c0cf24c000c0802db30010bc801e0800773005ef88246080006b0818ac804a0a9ca8001879e428003c1ec7d0001c22abc8003e08196430000bc8012081fef7000b18801c25032000740800e7500dc48802e22fe0c0036080064949599081140807e9100025880140d71e0001608000df012dec802a0802db500f120800e080016700fa7c8006065818000608002e7304f1c80f033c32c000c08281b7000944804e055bb8008409bdab100001080960814065000a9486e29c01200036081846700015c80660800eb113be88804a0cbdb9b0000048006080009704c9788004080292100d800800e080081500dc7c800c08391400dc024cfc00540803379004f1480a4022f7c000a080386f0183908038089feff0000208004,
  0x81603300038c82944f831c00be08985a5000060809606b3ac001e08047e100e05881160d334c032e080a3f100099080260808a4f00a1fc803a08005aba1f6d08054432888001206b49c00ba05dbd00018080013d00cc00802464ba08002c0800a932ee4a0800c1c7ea80004080119b2b0a40801e08031ff00480c8098080392503a91c805408005a70047b4805e25aaf0000602ecbc0038119644003c08008e1002134805a0800de500d5e8821008031450016e880b808005571ade2880120800829609bf480860800125054d4880a6078ce403a2467c8801bc866400006808041350006b080182a0700002e050ebc00140804adb000544803c33371c002e08007eb003fd88030077ec8005a0802c2f0009cc810a08001eb9b2780802808027b9005d30810a06415c0102080377f00a62880469aaea4001407e494001e0c2908005808006f100bce88018,
  0x128640002c08013df006508807c0801c8b001830818223d8fc011a08051a1027ad8829e0c1b9c009808008e916724c8070087156d000024801e080283d000ed081080800679008760802a0641f400c61e18c00186a3bedc000208004695f4dd0805a048454003c080144d21dc84802a0800dfd0019d0801e080cc190010fc805808000c53a113c80140b06bc003c08002511724ec80160805315000c4880140977b0001e033a240010702594000608556e700013880320800397006b9c809050e14400a008075a7001c44802a0805441001590826a0800fd95c90c481760801933097670815c080571f0002a8800c080127102bb40809c04c1d800480800025080002b156239020a132ee400520801ecb0108c0803603297c001408008bf004444806a08009ad0262f8801e080580d014454805098584c0076080014b1d3cd0801e081561f00033c8006080048b080065b0041b9000c04ddf000320800683205f6c8084,
  0x8006231b923c806aabd788004e5bb3e4006c0611ac003602ddf8001404c2a000600801349004f60803a08129e30000cc809208004b101b8a8802e02bfd4006c080109100d62c80ce4963b8004c0385e0008c02d20800bea7b41c0246080033703a680808a03b04c00320800713028708804e52654c0160c8535c01f808003c70070d480aa030e680054151cc0000608014a12837d4801208003130a8770800c026af8002808000a3080013307b19900720807f3d005a0c805a04f1d0000c0800bdd0106f8800e0812d6f00020c80540802681000c64800c08000e348c664802a22154800a682056c000c08000ef08002ef01be0500d406499400840508dc01c8078104019e080ecd70025e8800a08000a701dab480440800f4701c83480300977e990000148076080006d08004b1060481001e02cba4000c090c12100003c800208012bf129c2880280801c1903f798800c,
  0x800449380cfc802a6f0938001e65998400780817c2f00022c804e080002f08001af325001000a0801c73023a3c805c3cdf4c00a208026f5006a1080f693c9d404260d5068001c038b80002a03579c0006080028d0d27208042080024b326c9480061a33d0002005125000340807bf100c10880140a78c00196049d7c00a20800a6f8f3d30827e08002950fbbe4800a080a9d9003fc0804e0800407080061700540d001e96ae78001e08051170008dc801e0d203000020197bc0054083ba6d0001e4805e74014800ce08006bb02a334813c124c74003008008f50e3c1c8068891cc400341dfe440008085d361000094800606fd40002a6c4e2c01ea7279c800d403b87001360523a4006c0806d61000564806208010bb4d1418800c08000a3036f108018271720013208005030162c482168baad00028081a099000cc080320805083002f3c8090,
  0x802ec1000b4081620800f4d06189c806c0800c8315519c801a080017f202b7080600801d9f06e2f0805e89dd8c001a955b4000b280fc940210080105103096c809e048b000070b46ea000501ad880001c08014d5001cc880021825cc0052516ae000560802f7500217480420800287007150803a5db76c01a079c0cc0126098ed00060028d90008e080db1700012c8032080059f0081b0801c08042190057d880b00794f8011408356890000508046080013308003d7017cdd0032045880003a0801f9103abfc80a2080041b028668803c0fc990000c08199a50010f881f20813e97000fb4807a080011b08005030170e100340800fad0553c88024080268f0294f0803e0b57e4003408001a5371afc80f60556e000360801af308e0a4802c1b1b5c011e080030126dde081440804faf00bc5880ea080058f006bc4806c09da940062bf4d2800240800cb3193a60801e025bf40024,
  0x54db3c005605dab800d02ebd38007a0800a7b002f1480040800059080009d16b39d002a88e9d8003c080043fb985c0804e0fd4ac00d80514ec004a2ad420019c198c78004a08023f9057ab482a60809e6f0004b88244081c60f0002408120080011508001c900e1010068057b500042057cec00721223f8014403fbc0004008179e10000c080200857ce9000080801063ff60000e08064f70003148022080187f15ff0080740258e8000a083e42f00017480a8029dcc002a08015430011a080900809da50024c0802c3a22d8001c0801279000c3080a20806cf5001044805c0803b03015fc480d2080d0850002b08088080006d0800119090601023c057ce8016e0d1bf4003c4df834000c087783900017c835a080316703f1e8802804ba980018099ee8000c080026523bc50804404ec58002a0cc1987000004800a080025f124f2080780481b000ae0801231011424802a,
  0x86d24d000120802c08002e7037a1880520800bcb3102248060080139d001644806c08029e30023f480980800af100404c803a034f68001a0800a1f011eb48076036f78001e0803bad00048c802408175510005f480360803a150015d880060bf3940024080020b37fb3c805a15e430001e89b74c000817d434017e264e28015206f17c002e08008e90a9908816a085e7b100008c8034091f2c0138157bb4004217941801880fa4c801720807d390001d48002080110505ca20804c080049d11f8c8803c0800f95126e70800e04cc6400b42dc2cc002802e2e4000e080144d02ae6080ea026dbc0066080161900368080100811a4f0005a081040200a800ea03814c002e08002bd00d9f8837a0812a4f000c94801208021f100095080460809e530089dc800602011800c6080085f00c00c803c0801607000f0c80320c2f50009c16845800100455b80072,
  0x8271fd000a04814e063c00000c06aa28010867f0c801ec080032b1c3e00800e3bd014003a8a8bb0002a0ad79c000e41ed00004c645a98006030acc8006e0da1c40058080046312cedc80201e75940004080044f011c7c8014080033b6b2924800621ce600082080148d003264803201b32800160803ed7006b7c801425858400760de648000e1445d4008a080115f002b88815c08b8d7500005080b481a62800480fad3801320400b4051608050470020a8805808006b91c909880060802203005de480243ea51c000c083328d00075c803c0800dfd00dd1c8042080006508003b9096ab1002a08e5aed00003c802c080a1c50020ec801208001af012620800a08047cb003f54802a080156500e658803008007c900b14880260be0dc00482bd36c003a08019490047b88018042c18002c01ed0000e2080136d003b04804e535aa00060,
  0x8016750b81388006080705101b56c803613567000043e9508006062c5380060080006502e338802027b27800f0082d7730005f8817e24afd4015e0adfb000be0cd23c00302d35c4003808165050001ac80069df988001e061d440004080013d08001d30bc815001819f5840014080b6630002b4800a08636f70001388078080259f000a088096080094f001f4481a00800f59008b54844e080020b00c210808c080c8930040d88022080068303e22c8072431eb0011c06776801aa8429cc002e0803dbb000a688012080020900f174805c080531500079c800601b94000220cf9e400500804091000434802450035c0040082b8ad000054800e9127b8004608009431236fc802a053e080012081cbfd000114800c0f5b2c004e12fb400078a31670005003a6f0009a23595c00480800d210c294c801208003d1520ed8804e0815faf000b7c83c8,
  0x8105fc004805f53c00ee0805d950089288018080245f0016c88066082af0100024c803c0687e4002c08004bd00da9c81d8080fe7b0012848044087bef900013480b40800049080009d3a39cd006407c37405a608053ef0002e880080284080012080010d39c31c800c080083f001e4c811a6262e800580fde18002408000972cd9c0803c0800b7b0044b8809c0949b0000808001a5102c80801c08000432b1ad8804a081754900137c800a090de000120344ac00620800407006248803a0800551123c6c828250ba4000020260bc000c08013450367848024080050b056edc80580817b4f00009c8020080a0990001cc801c08000df08002570322d500c835e20401720800259032ac081d0080be2500016080606cd460031008001750d1dc0800270321400b20800a9386f6e880260800c0b05986c8058791f7c00020800d7900bb58800a080035b08954480140806efb013f4c8048a2852400ee01a4f00284,
  0x8000612a5400803c0800ddb05e87880360800b6f129b94801a08003c7a1bda880700800c6d001d88821208007ed1dd01c85caa75e5000d88cf62000366ced4400120815d930028f0801c124038000c081631b000b40804a08151bd0000ac80460262e0003044de400012a7d0b4004a6cf05800120801367005b9c801c08005bf01dc7c801208000bf0800329069889000c08006f76d0fb0801e020b5c00800cb52630000048028080a6ab0082ec80680cb0595000004802808ad9e7000024802a0831735000270804e8627c40024081a25d000fcc802408f495d000054805a178cb0002408007bb02c178806e08013ff0023b48030082c40500014c816022086c007a1333d80136062f94018608004bd0443a081a60801a110030bc830c02729c004c8d1ecc00300f63fc003e291f0800780800c9d0c50f8803c6ad92000b8081c8a700009080060800493004254803c4b03840044,
  0x8085d300738080b4042af800020801f39003ee480042a9b4c0056d863a0004e06f6ec002208013eb00af80804e080000d4690ec80120800fb30015c081a4269ce8055408f18370000108012044df4001e1290d000040800be115b9e8803608152f300054c801a08039a700c308806a093dae500003c802a0af4a000020801e2f0582f4801e915ce000464bf6fc001a08051d3000820800408e8a0b000018801a371cd4009080fdac003a0800a3d00693080960847d400d217730000320c56a7900000483780800ac100233c838856981401dc4379d400b808000c70eca0c8032080d1710038308036080129717971c80460806fd3001ff8800ebc2b340006081593b0003b080461ff434001e08006a102e458803e13b6f4002208001f3080029301e8b9001808f3c610000488036664f8c006c0800e8709d314801e01e618000e0209b401262e8af00028,
  0x3d07b8007e01c77c00320939d15000038805e080715f000d1481b208005d1056668801c0801ab90022b08138080010108bc8081e61c2dec00420c9ab00032080f5510001348030153f940028d4e71c0024041484004a031ac000a808001eb0b761080460800d8501827c817409cb5b100000c808471d56402a2058b5000d80800773006e8080541bd598008801cd28000e080058101ae04802a301948000c08015f7000f408282643dd40144080914f000a1c8006675f08003a28e654009208de5630000108034080006d1c98788014081087d001b8080529d085400b44d4864007808006f7021edc803c08002ab01949480120800a8b40abc8801808176f500073880ec080b9a1004f608040d84260000e02785c00820cf24000061c84ec001a080004fce2c0081300800db7083a608038080023b0c1930800410b228001a0800595906bcc803a,
  0x18cf880064080005906efd0804408046790003e8801c27bc1000904edbf001c2080033701116c833657cb4000c60801697001d1c8060053874014039e5dc00de9c4988006610e7dc000a08001af080035500cbb9005653290c001e03dfd0004204837c00b80917c400540200c400120800511008070805c01c028003ac2ec14000207118000480801d3f0011b080124b275c005a08b920100008880100f3438002c0802a6d00a9a080120803ee10039bc80660800065094bd0825e1bbf2403f6083185900068881d40800ddb01a0e080281238100008305e00005e177b9400060801613000d688020082c3590002a88004100002f80a690800608010210078b4802604467800280801a690140e880ba023a6c003608d9f4b0000188054546240006208002e70098bc810808018a700d6b4801808002ab6ba59c8004328cec0006,
  0x80040f00666880a60800ceb0163a4804a08108cd000ae8801208005030036748046080001f101148801408129d9000910802a086b28100007c806a01efa8004808005d10046c8805c0801979003580801211c27c00700804c5500066c800607e990004a0803dc9048b2c807e080c119000520807019e60000ae01da5400440800c83224dc487ae080a7e3000240812208214d30004dc809c08004a90e2c4c801808001d3096ae480160800e5d04daa8800e0805ced00335c8006080002f080003d3c2e41004e02593400160800ae50dfae880082aab3800340802ce1000780800e0804d650023cc80040801cf901f7c4801808495230001ec8096073e0000780801b41069ab08006082b3510001d48002749f0000700810e1d005160802a0800a7b822f548044081b7610008cc803a03d1d0002601a5b400100995d4900000c80380800e350041b4801c0800c737bcdbc800608006a30391b0802408000d3038748803c08000e964401080de080179b029724806e,
  0x87cd1d00009c8066190b180002080028d038d6480960800347005ba88106080708701238482ee06e43000322ca694036a08024a100100880b01e9c28003a08013270110ac8020daad6c005a080007104ab90806c0cf6f8006a0800dff02822480c80845a850000748034cdc38c0014081233700062c806c039c2c003c12ccdc000a0844a1d0000c080320cc73400660809feb00023080180378a0000402533800140f2570002208021730010ec803008004cf008dcc801808007130add848014d84a0c001208002dd275590801c080358d00115880080337a8003408001cf045ba0866217c3b402fe08007370f45608018081cf0006c0817e330023e880121ebd24000e0802b4b001ef8801208029c300244c8012296cb0006c39f7a8002a080d2c70046b4802208006cd0025e0803c11fc280018081cab70000d880021de1240054080007f0277dc8012,
  0x63ae4000b2080036d03d98c80b6d4089001c80805d19001960807244c33c00460f255000d4040d3800d2438a9c001c0800c0b0063fc806c12f9e4008401efe4001222963800ae26043c000e0804273003d30801608001af09a3448030132c9c000c0801223148a3480262809000024080602300dfa8804e08000f1080085d00f1e5004e080a5a300488081cc0805c5100b38884ce08079d90007bc8036080376100b520800e090ab4004208c740006a02df3c010811c82c001a0825501000578801e0800265321f7c801e08d83e9000050804e080195b00415c804c0b805c001a08007730073288018040b98005408aabb70000d0805408093e5002818801e20d5cc0066271c40006408031450010c8801408040eb0012108040339810003e0d1c540012201af000240800209010f5880640800d852a9f608008185230000a3af29c0114,
  0x851689000048803008000e504d32880540762c000500808ca7001f6080300199c0007e05398400c40a6774b00000c8008080152902b00480120802c3500ba6881cc0800ce33c9330800e080266500ad24801809100c001e07ce08001e059bfc002208036230201a880060d9d1c009c8bc65c0050080187102041c801008001cf011f94803208000591112008004148ba8024008030cb0017e883a217c244019271a630002608006b901a2fc80a819b7540024028c7c000605b5e000ca080058f2c046c80029466480036020da400520800133080064d00c199001408059bd02ebd08018080a9b10003a08028080011b080017f05f13100260801b31037e7c80a03bb7f40012080013d6424e080f80807b4f002150803c08bc31b000058805e72bc64000c0884bbf000054800e08686150001888048080262905acf88004034830007808005093f4ec0815e0800f4d00269c827a3c5a900068,
  0x80069d1d04f0802a4cbbac05408a660c007e081060002006a0a000420800d79001fe4800608009050430108024080db3b000898800408026c9007e0080180800f4f0299d0802cd74058002a11cb7c003a0800f250264f0801208016ed002d3c800e01b2f0001e7de5bc01301cb174029a080475d007560801408055fd0024988024080134f3f0a708066033a1c0012080e73d000140800c08002a1007678802aaab9c400d208000470659b0801e080336700802c80642f74ec0044046ae400c6080554f0048f88162080bde30043c4800a08008053009c08018080142f00381080b603f49400fa080002f055b90808a0f726c000c082b84900021c8032040ba00016080a349002c04800c0a1e4a100000c8008080091d1b5d1c804802bdec002e08173170001e0808c0593a80004080277f0488408060586b0000140818daf000b68832a0801df901408c827a08045ad0109b080e4,
  0x8000b37865c4801208000df131af0801e0873f3900003c804a0800191294b0081540801733001848810208b55fd00002480500800bb7233f74804e0801ad50030e8803a080020908002b300a89d012e080061f4d1a4880041562400096081809500042c8024080380b03ea6c8044081afcf0003c480220800a63018c00810a085ebd900007c81744cb224005a08000c505b09080ca91509c018808031ed007f5480b2080017b02527880c008000b3122718802c0ce110004201fa140028c4a97c006e08416e30003408004080035b00631880020803b7b00157c82e60801c550748f880ce07b6bc005a42369800525e96ec001e025a5800a256c6dc01c20802a5504773080740809d9f00d79880160800edb03852c801e0c26a0000e04e7840010563fc4004a08034a500e2d08012080e70d00030481fc08008712147c48116080027700b9f8809a04838400b0019994002a463520001808006b901e1f08040,
  0x1a868000c4bd320018068b56001fe098ce4d00000c80480800d1f004bb4803e01e8c8004c080006b08000ef0af5c1004a0863ce3000034807e1d8190005a08227fb0000748016781b300050721370001e1dfca400be08009e301777880d20cf9cc00f0080006507bf848044021cbc00f01e9794001006213c00429914e8005a080121f05445c807808003b3006b1c80909e685c015ebaa2f801200817a0b001c88801c081982b0000f08018080022d015e408032801e9c003a08b3e67000018807e08a7a400662df5a0008a080254f0239ac817619d7e001984db930028e5b4eb40030087b8c00240801fa500c5d4802e0825fd9000ab0807e01fc5c001208007f7012630803208005c9065ffc80280828ec700014480360801c2b00855080320806dcd001534807608000e5106bc080300800623899fa08018077550000604641c0018,
  0x805d41013214806a0804c7f0004688006888b1c004a0ce94800340801777011b208048080041b05c190805c080079d1b80f880460d8f8400b008e974d0000648058080066521d5b4803c08038cf035ea4806802e3cc002a08004c1003c2080ea0d8304013c050e5c014401f52403d8680cc400a290c2580012080027701559480620bda10005a080352d00053c800a01ed98000808004eb1802c880ba0800805243454807e043558000c0803e770020f0801e08005db294c148070082344009e08005c9002fc88136312534002608000df01b0808276080e55700017c803401c6bc000208008a501748880107f6908000808dbb09000058804c080f359000120803c0809c01008ec880f8080095500330880c0081ba070004e8808244709c001a362cc0000a0800cb300aadc8090080009508001c101d97d00d20e9d4800c80800f250211a881c00800a8531bc48801a08051070021ec80d6,
  0x8012470032c88030a53e980118080321707ca28803e598bac00ae0649d0001c080af27003be880080800b6f17a458801616269c0006080399b011e50803259a96400160801f9703a020846a4c0aa400fa8022a802c6080667d01106c817e08000e50f21308038a0246000040800d8500ec58801a0907240004034fec001a7e1bb8001008000b508001cd172339005001d5e8001c053790001e678bdc008414af0c0096080094d11a3c0800e8308cc0066080010105af2880480800779002578802e030234001e080b11f0008d0805c02a1e80028a667880014080bfcf000a0080e808e110001e08dccc0080a950c4001808029a700709c8046080170905cb0881a0080034705dbd881da037da402861e55c8009854da78004207bab4001008052b1003954804a080a3d5001b7080900801a050021d0804c0929989000018800e,
  0x6ffe500070081d059000270807809a8c0004808002ef055bf08018080002b080038b075f010150315ae0000608002dd0600cc80440806a070007dc809c0804cf300aaa4816c081823300018c814cc148b401180802231000ec480fe080019100f188812695056c003601da400066065014001c080204704bcfc801e08056f300d50080200802f27006640803008009070090a080e40802cad025c88802adb42ac00586f831c001208059f300ed908014c73708002e080de29003b1c80248b17e401e2100004f264460800ada3f1c00c00802e6f0017dc81ee07bf100082084711100033c803e082e7c3000050801e080079f07727c80160802659002e3880380281c8029a2154dc01aa0211100016081052300348c801a0802e1f000e50802a0247340022080009d8f4b2880180800e9b1eb988802412d620006c0252a8001204e3cc00300b04cc006008035650014348056,
  0x8001eb00f308801008140650008e880fe08043af002bb4804208003fb0ee3b880ae0807d8d001514802e95010000140801025088f18803c329920000408054d100c888800e06979c005ad09ad8005e080440b00d1648012bf65f800b6080281301f6848012025eb80012080034701022c8054080cdbb008d8c815601b46000a80999b0d00001080de1017d4057608007ed029e188048b12d280064080075100a110800e10000f1149d8c805208001b70089d08018280920009208052e5000d3480366420b0002e0803ebf028d3480360b3f2800242ee3c0001e765b4c001208004a39710a080420203040006080e0530004b0800c0800503517b1880260faa8c003030ac0c002208053830020e88024194b80004808000d308001cf013831006608c694000622c30800569a5ab400a01690d4003c080008b08000e5036f0d001808005d5007464807208333350000608008,
  0x4a96800e4535300001c4828f8025220d7ec00900801840024084e94001a08001393b61b88004b58180002408000ef040b78808008004551e86f8827070289801740800053080006158391100d8079040009a01cddc00c201ef9800f60541cc00040800c2500d3ec802408016d300b274806804787c001e0800071060440805218879c001e083c0790001e08050080055d13b8c0801c4fe018003608014bd02046c801408036f7015adc801608000d3c938e8802c02b2d0015a0801b2500204c804abe940800c408001f300a020801408004b158a768801c080099b0027c080302657a0004e0800fb503524486f008037a3041db480240801795009f9c800c019b3c008ca0c94c0030084180300049c80a20801a8902150880482f9c68000401eab00002712b0400940917f40014087eb7d00002c801608000970e23b08014449d280018,
  0x800527013cd080dc08036bb0006d88086c4343c00885c5c2c003809d2d45000014801c0811a3b001d648036042408030e16cbac00b413535c0036474268000c0800251971080804008049e1000c008018080a11b001b90804802f1c0000e081e1370002a4806408007cf001cec8072080359b000468800604119c000e08006ad03b0f0803c080833f0005a88016080ab5b0008ac8480a4e254002a0824ed50000a880bc08cc99b00002080760801c4f06bea4800e08452e900008880460988c2f00000c81280800b1510ba94808a978398002a0800c410374ec806408004c104af4c8084080c211000cfc80d20217e0007a080099b00473c808808039a1000474804a02e058002808000b50773b8801e01b93c0056083e49d0001908016080052f003b1c8008080004f08001b11438cd0078080070908008230033f50012080013d7e8000801e089194002408004c70201bc801c08003c7047cc4801a080031307e2508004080d177004ae88020,
  0x2ebcc003c08008290c7c1480e6024df00024080392f00944881983406a800221e15e400800d898c00b808016a903c4a48012080181307b7e0806c08013c3007f088002080147100a2148024080041b015a848028080307100117c809608002f903c9c080ec2bf55803ee1aa93c0176053ce0004c0800c95009c18801408028210b59a080940803c430006a880cc2f6fa000024cc1fc0072036578003c02bcc000a60b139c001a0f5b400016521784002a0809bcf0090c0804a073ffc02bc08001c102dc0c805a081443b002100802008001b700eec0801608029e3009444807e080135d0077e8800e0801ff3000b6c804608002b310719080621169bc0046051ae002ac13d928006e7a0adc003c2c0b0c002202961000020800c8306a39c808427fa6c003a5b5bd00008080009d08000e9095ae1003cc105f8002408000b32a34a08078,
  0x29974000608000d30f79608076086df7500009c801e1764a8000c0800b29008be0801a080033d7009f4801c080028708006a3006c9d0036080640300775880122dda3400260803bf5001a38803c080044f0b7560802408001a3008f18805e080042d003a2c800eb4a4000016bf9f0400143196fc00288e1604005a080e52100058880420807d3f0052bc806e080014b00f66880461005cc01201aa83403560eb43000e814ee0001080800565002bb0800c0809a4f000f788002342764001c080138b00198c802c164e6c002208000713b0700801aa54fe400460813fdb0000c0800808006fb005030803008001df01883080ae080baaf00037480100805567006fcc80141d3e7c00820820c4500034880bc08069e500d6f0838808000430800125887d610030038040000e0571dc002412189400ac08002bd04529481ca037a50014206e64c006e08004ff2690b0807008c490001e,
  0x8045050004d880540800d4f375e308094082745d0006a880a84d7d08002005508800ac08008e1005b20803608014d506e73c801a0ac1000036080250700a57c800c0800d2d00ccec80542c72ec00301c23bc010608009ef088f3884f202a6fc003208001071ae1e08052080d217002d0c804408069bb002314801c080c64100134480840801efd00198c80860800c0b01494880120506240042dc21000034080207d0035e880500809fe50001b8804608000b508000c5c44d850018b2fa4c00140bed20f000004800608015430032c8801e08002570f814c80280e06640078080019915ea3c80f8080a4930006ac8042115d18000609714400722309980024023320002208018c7001a4c80060800d85055d708026080082910cc24803c1094fc001e09052ff0000108006a4893400240807faf012bec8004080252703afbc80240e2cd4003e0fd3d0047e0801da700903c84ca47f7e0005a,
  0x8002590499088008080135700e57880340800581016cb0801e033324000c08004c192274c802a4593d8003c0800d2d029c1080420399cc002c0806c550010dc82c408004c7041c2480c408038c5000aa48006b15ef8004a795f44001e0800b47009ed88016080012508001b700ee5d000e080551b0003e0804c12d068001408092f3002620804801f690042a3e27c4003e1a1800002808000f108002c50235510030190ef00056083763700010c801c08008e91b7c7480240356dc0006120b28000eb27594002e08baa0001e08000a708003730a92fd0060081fc1500012c80d40800233008d5c801e66ac40006c08221c90003e8807c01ccb00038080135d007a80805e092e20900000c8056175a980012080121d02b75c801008014e7009ad487ce08edb8002608000a30311b4804601a5e0002016cd20007008002e70800427012b4100260800bc306e15c800a08000d324daa08042082e7a10000e48002,
  0x8583b4001208011ef442b18806208055a9003be4806a84af50010a0845ef500010484e0793804000408002cf0700d4800608d0937000018800c066210001e08001b100b3c4800c0800515d4e14c801e7946a00050080028d1004c0804602d51c00600ac945900000c80020e76d00016719ba40006080194900d39880360800b2900ab0c806608000d3080051b02f4010038080024b79abd080a81150c0000a0e8d4c0024080ae59000dec800808058ab0059bc8006826ca8001001ada800683cbe580064080179f280950804a0831dc90004fc80be0800c0b00660080660803605002574803caeb9f40018080028d40fa64800c486ffc003c0806a8700021c800e08010a30b0c6082040378e801da08000b308001c101594d04fe10a768001609631ff00002480120800511338b68807408006bb0ad2d080ac08000590cfdc880960e1834003e080011b013130801680e80c00781751940006,
  0x8006ad3bc14083fc1528e80208080fb93002e3883d409ee58b000010801c030b88002008000fb142958800c03c58000100802db30032a08008987cd00004219d08000601fbcc0024081321f00072c80060800737003d6880480806e810072a8801a0226f4001814987c001208040df011d50800a08000495cb2b481400802987016d3c80dc124224036eb47b68001008002ab011bf8804a26dfbc00160812943000528800e080116302140c8010024054002a0da2f8012eb0d3ec01840800095080024102cacd027806e20c0018080026b1f5344806436a464001e08002e3b0dbd0803609a1f400480808ad70001bc80060800035080022d046399002c08012af006f50800608084650003348076080690b0045188020159b18000c0801247024700804c033228005604670c003601c1300360080056504e8f080b4046e68006a14d984005008000df080019107ca2d0004,
  0x8000351fe4688050364df8007e08036b9000c7480160827d0005a08000a76353948026a24910004277e574006408a66c000e7104c8001608007db1b1f5c804e0805aa90151e0805c080010d05f168803a080dc310001bc80023d15d0001e0c4d24000aaeeca000a266576c00243b41a40042080004703eeb0806008006a19123f081621261d40024149c7c012e933f98031c041f1004381a28c000fe08042c500b3a4806608001f301df788006852adc000c7487ec000a080017f089f408092c23984000a0802beb0006d8805a20d5c40036ae53b80002080c99d000124801e080089f007cb8802408039cd06c02080124cdabc004c4053240024043ecc006e26110000468bdf940080020f0c00de0fefd800280800ffd374e9880180800761022b1880240d4c1000260896f1100001c8072,
  0x8b705b00003c804e08001df03c4e081dc23957801c69393cc02760804d9b00033082fa0422ac00020800bfb090c38804e07f06c00b40d96340018080055d087434801208020e30025608094081e8ff000078805a046974000c0800a9fc6d53c802608003fb31c22080844421a8002808000f18e97288020080042500d378801c0825001000270801a080681700098c80220800f0700a3c8801e08277c0012080033506b5f8800808002930d8958802a60bc740030080023918f89c80a208024410052308102c31a4400040535a400c801f294004208000c10330b0802a08003050805fc805208003ad08004eb007db9006e084cb2f0000a4817a0801e6d053278800c080033d010c3085d0062890000a08004450349a4804808bbb71000024804ec57c90007808032f304ae20805a0800049080006104dbd50012080327b0005e8800e3339bc005212c04800360b2c5c002a080051b743bc8803209711390000148106,
  0x86e8df000038802a08055970039a480d20800ed50027d080d0080020b028fb0836c080f0e3000288802a0801697000ce480e401fd3402000e74dc000c08029ed000c4c803a08311cb0000f0806e0800bdd0c99dc80040806d250005ac80060918c0000202792c0006080f04f0004708024083bbbb00065881b63ae78401fe9be58000100b86e000020ac3b4007c080037108005d500c1a500080800d21017dac805821df2c00489397bc005c08034c900415480fa0800a1f68d85881ca02eaec0006063548005e08051a70004d48146302d8001ba080031318836480e617624000b20802627000a5c801a0802e0702cf78807c0801c33006ed0810a08007eb24c2fc80242bd1bc004012eacc000e0800d79008c388018081a0ad000ec8801e02e6b4001603d9200042080006508000a31b5d3d0008080003d080033d143b6d00160804d830018608018398a300036080187f071754801e080069d00e7a88066,
  0x1d7fd8006c080001f080002b780691000808002772d3920805a0800bb7006fd4806a1425780018081bce30001c88092080082100a454802e0804e95032988804a60376c0082085150f00015083c6080044f01b9548068c91a2c00060802cb7000a28802212147c002c12761c000608002b300b000801c0805197000468801a046aec0082080023b055110814608d123d00007c803a0803c6b0024f080142f67b800640847b310002a080561d3744006a08023030025208056280000592d2bc80720806421004bb080580803a6d0279608026026854003649bd2800c4080397d023820803e0fb2f4013e22e90801de1661dc01d064708c003003023c008e085dbf300009080080821923000140803c080103f041a288072d3d5e400220800529593fa08042055a940006080020909c9f0803e97ed3c0006374b5800a602859c025eb4f000005a080475100e8448002,
  0x3a06c4007001a3ac006e08006d9004f70803a080fc4f0004ec80260ad5f0000a09ffe6500000c8200069fdc00c0080134300208c813e026980002291082401dc0806b9f0018c480be08001a306d038803608434c300009c8032043e28001e08002390a61b480060800329147850800a0813f25000fb4800204b3f8008408009770131b080220802a6d075ad48056578920002217247c00180804807000774804e07deb0032a08002830062ac826008045550004e4813004127400023189e8000a080148d0095dc801a02b1b0001c0238080006080011908001bb0114e5001e086970900003080620da98c00160800ffb0011a080443469d8003c1683a00048080020b010eb08040080b8cd006390802008000c1080011b035751002a0818629000364807e080134f35830080180805a170117d080428c1dcc0082095d019000018800625610400181464fc00aa084c8e30002688478,
  0x22533800040804e6700d74080603e1a80001205af54004e080067926bec0804a080061f01547c8018080017f01d17c80160f3cf0004e080229f0102248462081f3e500069081c24c593c00e414216400060801a4d062a78803255c0640078092650900001c835a080ddcf0004308016086a98d000024800e0808285000a58803c0803127022f30802a080048b022a24806c051674007c51e274005c08000950208e4800a0800be9163da08006528e4c00365cc9b8004e958adc001a07a7e8004c08058ab003d8080c2031d3c004c0628ec00f83243740150166bd401b40801181046c2c80fe080df87000d10804008030fd07d970801408006c50283a880120cc2540016081cc750003a8800c08001513151208114080378d00070880720801ecb0495b480e00809c350005cc80f402204401f40800c4106068c80120806c19000fa08084080597b0002c8804c0805399000300807a,
  0x41f4bc00a208024190028788228045d7802eecb1f6400580a09ec00180809ce3007c5c803008045af00447c8006211680003ed1266c00180835b0700040c80c420207400180e4bdc0038b1bbc4001208011c330dda8807e0800175c1b4c48148080079d03252c808c19153c003006958c007c1190c4014608010b108e30080ee15db8400180800d3f0014948006080293f0de2b8800eba5594004e77d8f0002208ea3400a8744f54006c0801d3f0010a4805a080150b12903080180800371064920806e2e52bc00600555dc00304a6b24001e0803653000f68864c9afbf00008080110549640080062dcb3c004007a2a4009c0adf1c01dc01d95c00a20803ffd001ac080160eb56c00380809995006fa4802234a16000184afa3000201c68d000180800a310fc7c08024080023b019e888018,
  0x82715d0000f080148e2218001608055b100609c80320c4588008a0807a9b000a3c80520800065080010d614ee100f69b29bc0020080013308001a308f1c500d6a22ce8006008019810bca488008081c23b0001a880100800fbb00d7b880ae0800e9b0c612c8092213de8015a0800115078b7c803c080042d27a4ac80020800b110c28488052080017f0489248092080be07000aa0800a61d58c003605fee0000e40a05c007006057c06201ac44c004208028db00c8e08004038b380014080042505773080042d42a80014080045500a700801208042f1020ddc8016080a86d0006f08042080037108008230040450018973e3c00c60800cb500159080da0806cf5003e84809a08077c500a2488006080035f012c0c8006080452b00bc10804e04080c01340584bc001e08097250005f08028080c5a70005a0800801dcf0004c080030103c37880720821b5f000144803e450448001e081a1970002bc800cc8d3ec0024,
  0x8005771aaae08048080430703b55080620930855000014801808005bf00ced480124bac78001008061c90012d8803e08000f108001c100f5b5005a6023180094080390101188083cc152ef800a418fb60023419dbe801360800175b26404806809070c003a08000fb2828288026080096b00a2d4803c12877c000c08066d10003ac810e084f80b000370800403b2c8000608034f1002db4802a080280d015858803c18aad0008c0801f85006448805808005ab00a2a8804e11dd14001a08111b3000da880a60241bc00c808003710634ac803008003b934fb2c802e0801307002280804a30172403d60800c738459408066becfec01100804bb5002534832408004ff0d5344809ca5fc04005e081a5790017b8803c08000c7080015d04782100905b908000088f3630001c0800815002718800c0800c6d01a220802605eb04004c080022302388c804e0800cb90f2d60802a26241c003c08001750eddbc8042,
  0x927f6300002c801e08196b7000ab8802a0836ca700016c801e0b1538020208000531e32c480de620ef8001e0803263000e4c80080278d4006001e9dc004608000f1080010119bb110008080050908006070034c10060219380019c08001255fa9d88450080616f000738809e08000a708006f101d5e5000a029cb8004846e8e8003609213c00c008007c90035ac80124903f80002080289709716c8018089054000408021af00cc54800e0800dc70018a0800c080e663000ce88180079358000c080129700a2d080780e0740000c325be8003ac03f3c001208008f9d1adb08002080d15900611c809641212000647b2c58006e1b0224004805b93405d440353c00fe08054c50215d880405c6f580062080944f00742c802803276c002a01a2e00024b788080006085fc9b00018c801a8a162800ac26c4c00020045280007668007c017a,
  0x474f1c0054082df590000d480122377880078080c71b00462880ac0a7040024cbf4618008a08112cf003f24805a08046c7006d20806e0800503100724814e08000891a974880d4080130d0074c0801e0808dad0004fc806a080026b010590803e08000ef080025101519d001e2983b8004c0802b6900a1a082520800259010b848006080035b14e530800e0a30f4001208003130059b0801290481c005aafc8f800dc0801247000f6080de080bb2d007c7480140800eef00d55c80180579440018080a80b00020c80540c381400240800fb3000ebc801637578000b670da4c004c03792c020a08001010344b882d8137fa8009008005ab0346a8802410e2b0007c084b9230001c880260802395002e04802a08237f7000b08807804a0f80052080019100e5a4800607d20800aa088d6cd000104800c04a374000a080224b092cb8803c1a29e00044b24698017e15d80c0014,
  0x80c64100404080162a5b2c00240801ab900891c800c083bb3100036c800c0ac6e7f00000c80ba080279b0e2ba88086265d8c006c08530c011a261a7002165a30f4010608004e1d0db0880181ea908000e0c7ed810000048348174844028c080535d0004ec80de08003d1cb776880060dc254003e0806403014e6080220800b8900965480185a49bc000e0b9e70004e08005f3d2b82480900d8e840022036030001808001f700c5a080440800335973588805a0a0d1af000014809ab6721000f021051000cc081b72d000648803808030a90557c8801e080020b07063c80100800bcf320d8481a608f2add00002080463ce79c04080812671000ccc805072a42c002e08072e3001d88801408005d501a360804601b77400ea08004930ac8c0800e01eb8c000c08010851199b4801817ec1c0024081503d00017c80460e32380062d3280c001e081276d002938805a,
  0x36570000608044f9015aa4802a0807243000270805a0822cfd0001bc806c024cfc00020aba0000460807c8b00d5b4802a15d7a0001e02b73400060803c35001f6880260801cc90068a48004081e3350001d4802a1bea30002c08030fd0004e883ea4f78c40070626dfc00320800071088640800a77e8e4005c08085f9012d3c800a087060010e02ae4c00a8082723500006c809c030eac000e0803d0d0013a0802408001010800551033959009c08947d5000020810808007f70204b082148356f8002c0800257025c90804e1a803c003a0ff000000e01b73c0046080184900bb9880560804f3f026ee4801808008ad1f87248018080b2c70010648016080017567002080d4080012505f5e8837208000ad080083f01f9950040067284003e084a2430000c8806622e4ac002a4ac948000a08007cf005cac806c0800b930a85648056080399101fc608018058510002e029fac004a,
  0x800eef000f1080be27285c00120249f00008080047f005f8080240802beb068728801e061de4003c0806401004a6c8058080022d02f25c803c5378f40014416444007603a548000e0dea0c00d623c280009008012c11583a08120100860018e080074509a1bc802e24c888012c080003b08000ef28ee11031e61b63c00a208000e508005ad01b511001a08006fb0aa104804e080118d0017008132080eee100064c8024080b34500431c80161828f80066049d3400626cb6d800fc07bbe0001e8f0f1400280800b9903dcbc80ae0801d3f17503880c008000950800137097d89006e398c6c01560f0fd00010033510000c0800985018858800c04512000fc0800cb5105cd8805606cc1400b432a3ac01020809c5f006b50829a080026500a004824c073c0c001c0801c9900362480484db1dc0012080007f23f98880120800d1f060d44801e080417b0107588024,
  0x5c9b18004c080007f080008901df41001808d510007408012fd06e5d88102081fa4003c080017504bf4c840616f56002240800a573cef38803608006530133ac8010080b82700021c80c821ca3c000a071598006c41829000840800047080071305f029005403f420000690ae8400020800119063d10806a08062db001ecc8122505dc800fa1dba34002052a15c000a08106c90020d08018044280009c022f38002c08e1d2100007080284d6b20001e0fd014001208028510075c08014dbcb98011a0807ef1001154803602c1f8002e100dd150002f4806e799c4003dc355038036815936800400e74f800020801a6b07fc2480220801ee30312f080062a24fc000201d020000a025b24008c0f8dd4002e0813e7d0002b880240800851158730805a083608f00027c801894056c002a08001a507c8a8805008001510643488084,
  0x2d91800054080c99d0005e880363f141c0020080af7f00101c80b808044ad00057c81a608001d3021e3081b6027c5c021c0835a4f000044804c08026ef02bd4c8012080733d002b5080145e6868006a08088eb006d44802a0801639001a40801809508ed00003080320801c550b47ac800a159648003008284ef000138806e080103d0794cc80480800a930093ac808a0800e2f018ab8806a3ca4f40084301bb4000842f5fc032e2d5670023a40ca9401c441443c009604c2c8009a052f5c000608086d70080588012087c02100009c80240802683000d74802c1526a4006a08020b100bf10802c1cb5180024081093d00089080402a5550006203767c003a080016f104dd8805c39a8a0001c08003cb020bf8805a0781ec004208077d50191d080b008001c108002870527b100180800af302a8e0804062b3e0004a09486fd00001c801c08000b31fef3c80800802ddf041704801e,
  0x8003f1013020800e08004a900d364802a0342b0003c082d6b500039881a20800b8901bb4c827238a4d00024080017f060928803a08008bf069f24803608022ed0d92a8806008016bd0f9b88803802097800425080ac009a02394000080800f6b25957080120831b8f00033480040ecb8c0042080001d080009d0e7901002c10ff4802a60805dfd000934800a0c34680062080020917e6fc803a0802755023bb08048019c80005c081de190004188078080018d0136b881d8081dae90014e8837ecc00b401e2060b0800120800c9d1240ac80540c0964001e0800fd3005ae0801c0bdee8000c080015108007eb00d231001208000f108001070150550020082313d00010c8048080480b001ec4802420b30400220802e0d023fd080cc08263cf00088880364bf90c003e0808f99005e70805e08229c01be0bd0b800c6541714024c0801d210caa6c802802d21c001e0fc0a8003c124ad00018,
  0x3847480064aa4cc000080b15b0001208005d503a304803cc60c6400360ab788007821ec480060894838004e14d4f4001e080024b080029500a66100340804eb5000438827096184802700dd988001819bc1800440839a4b000140846059ad80000c0801e4f111fa88048080145900c708801a081e8400480807f1300025480486fb434005e10001330a7a48809c230c100008030b8000120802af10044fc803004570c002a08000a7080035b03bee900162d40bc0032080151f002908801e080011b013e7c807e08001a5075b60802a0b910400120c04a80066080024b03370c800408006c51099d48036a614d800200800f4f00ef38807c232110005a080f107000354804a08ea38003c4620b0000a05b524007e06396000142e269800120803865003c04801e77502803e8084f4ad000048810208002cf0086c48072,
  0xc202e0020c2f916800ee0806c5f005de480660801d9f000f60800ed2c7fc00160800071cd6c98802a1800007a4dedcc02a0800d0f14bfb080381000017080010f236901000a08034c9016b0c80a413b10c000402f2bc00b61803d001ba0804a450013a482c608019a9007bd082fa0833ffb0000d4804245e9a8006c59de20002e7587cc001a080035f0711108028080078b04a1008014036998000c08044a1000d408042576004003608011ef00383080a00800db70014108002080013301bca4807e0800bfb291490805e080092300207c80120800c2546e990800c0801ebb0029888054dbfd50003c08024cd0ff5e881e603b964008a08487430000a88020087e48001001c90800bc08000df016840802808000a306ca50823408000c1027be883660800e7d0050f4815c0809caf0001a4807206d0e000080d36700058080015b0ed120800e080811900086c801208097eb010160800635fce40006,
  0x3d3a4002a0805fb3011d4880180809c970001f8800c08162550001e0800c0806983000c488042087fca900006c80366fd6f8003e5246b4001ec16d6000220800161019be4800c08007b500d32c802a0801fa5000ab0802a2c9ea4000e5bb2c00064638d18000215bddc0030080217305b2dc8072080794b00c7f0801c0800805007968803e322e8c003408007550021b4802c4d452400460807dad0015f0801a6ddadc00641cc194016e450a38000e08018d900b31481da06d89801ce07b50c00be1dd7b00012080074500815480780802bfd0822fc8066080040900fff0828e040a6401c808007db01a1e4802a0800b8d184710803808124b10045a0801e086b55700004c80040ed30c00780805e690055d48044315754004e0805395001b388006026a8c00284b225c001208012532c0a48803008000530352c8802c08004d507feb080e405d7180094,
  0xa2be2d000014803a0b6fb80014080050b00377080100386700008057d400034083057d0002b88042080023b09d56c800c1e00cc0084c3adf4001e0800133080044f0349c90036024804003208f5d800060802263000cec8004080d4c500044480d2080166d012f308050195b50000651a1d4005e3fcc7800b4081d7fd001320818c08010730048d8852202c88c028208016b50e13c0804a0808ac700021480580800409007164800c0833b6300048c801227abc000200809f91000d00805408000d301bed88018080019908006a300f969002e02520c00060dbcc0000821e830001208570e300008c800c0786bc001e0801a6b00fbc8800c2055e0005a01a794001e080526101f430801808008bf519400809a086f11f00006c8074b43cec006a7fd9d000180671a0007a080019100d4e48018357d7c029a080014b014bb886542d60e0000a3d002c0048,
  0x81be1500060c80060800a31001890800e333eb4000a298fe001500802d610009c08068105790004c08108a70001c88152080a7fb000d54830a5d8220004a080bb61000a24809c0803c4f00ee8480a81da644006408000a708000c703f2f5002a304f08000c08007e11992f0807e080c10300114c8056773218000608009d90019dc80160806053019ad0806203028c0250080790101224c81a4476b14002624eb18005e0a047c00382fcb6400480800665011fd4802e08000c10800251021421002a0790a4004408027ef028144803c08016d3130aa4801003750c00680802ce9003ff48022080fc9700055880de080150b09774c806e020b40023a0cb2fc00220803b590004c8860e0801f49000b5c801608006cda09740800c0805ddd016ba880384ead9800a0080026b03d1e880063dd5d40024099e1c0032a18c40000a0800bc33fc924800c0bda5c003c0836f5f0000848008,
  0x8062fb0276d4807e5a7ef805fa01bf4c000c0800869003a3480943d82ac002002218c0052080178d04233080300800d2d7a7330802a08005cb004794800c085664b0002c48018080682d0002f4800cafc6d40068a4be7c002808002777fe7bc806008008e9b4524480021483a80010080046924fd6880240800089080016f0e47b1000e28d56c007e1eb31800be0801525050ea4806e379d60022e0800cb303921483ae080089bd21778802808010510792a8806008000df1d8878803606b07c000601fc2000360806fb50095948014081123f00127480762318a0000804d210000408005950260588018080041b00427880020816c7b00017c806402a24c00140800e7100ef24801c0807a0f001fbc807e080094f00297080440a5ea8005208004e163ac8c803c09377c700000c80780842dc10000fc80380379c400b21317d801c408000a703c280808408007270026d88006080472f0004dc8028,
  0xc77ac012c0991a4900000c81ce08043c7001d4080080801517000cb0802e019b0c002c036a94009408000a701edd4804a08075e5011b4080187e2c300004080540d008208808008ee44500002880a86087380006080e2ab00023c802422d65c000c0803341001114803a08013270074b8802a08011d700513c804402966c0046080001d080002f07daf1001408020ef005c088012080127d0032a481aa39a730040692b0ec00620801e3d000e00842cb26d08010603b15400480a077c003802641c00040801c1300afbc8012025d70001e08001c905c64c808001a144000a08002ab0637e0806c0800239009288800e0800eb10020a480d2083136d000178801c080083f015f90804a0800137080016f15518d00180802a5500198481180a6b3c000c08033fd08136c80260250280054088790002808024bb000600801408023a7000928803a54cfcc000e44d5c8004201a75c02a0,
  0x8002dd0174e4807a080031d03c548803a3484ec000e0801183396a7880fa0800115276c54803c02973c009e0c2de0023a085bc5d00027483d00c647400844764cc004413ff040016080010d080015d0444310030c73a10002c0800ed1005288800c083a80007c0390d8000c08008cb0d7af0802a17db04001e08050fb00372080fc0801b2500b718806e045a04003c0acafc0144080019928813482020801807049f38802608005fb00418c801e0800281202880801c08ecfa1000018801a02ce64006a0800ddb05c940801408001a504f2b880160c773400145055a4002a6246b0004c11ff58000c08003c70063c0809e043684003602d1e8000a0805957002244805426309400d408c280f00008c8018080038f035a4c804cbf1774005408008f9022bfc81261b6a6803a4649010006c08002e3007c28804c04584000b00edda00016,
  0x66b16400a00802cff02eb5483980723ec003c1b6484007c0802e19020c048012080037104ce008264a1512800c00801b8300aa8881ac08000a70420a081ba0801afb0138fc80140801877000a6c803608004ff0050d8801e084b2b30000bc80187ce26c001c080114500396c800e08042cb0063f8800408012bf013e30800608056ad0105e480320803ee10015208030079340004c410058005408012b5003a80802608187b70002e48028080649f00030c806608000df035c58810e0802c410056c480265aaff002acd876b8014a3464a4004c03573c017c080163d046fdc8162080059301ee5081f2080c07d0016fc80a2080006d05e408801208007d30e97ac8046257388006603b34c0026083d55f000080801615c12c001e080bd5900058880320800a390d9fdc80a0060624001809a3ec0018c01314000c08010912f4f848030058bb400562a4e100022083eec0030,
  0x8a77a700001880061dcd6c001801dae400200805c7500046c8058083cbdd00051c80120801727002238800e081286b000164802e0800011b1a6208066027324000240c33000a03c5e50001eb931cc00546286a4001a0a0b280010082c4970003488044083e88500059081f00801bc5001d7080260ecaac002806bf4c005aabd6e000240800035080006b759319002c0802ea3059080801c080843b0009d8800208048cd0014ec8066080176300ff6880ea01aadc000a08a3baf000030802c0800c835c304880302cc5b803160806c2b0008ac816a0efe88013608005fb0025748032080008308001af0ba4a9006aaa0f4c001401991c004c0567cc000e0a5c380036027e8c001608001151aa0c08042080013714cf1c800eca2460002e0801583006edc8078369b4c00320800b1b04b7d080460ee944000805638c002e0502c8009646289400a4,
  0x2f4040262080001724bd00815c0800b1b002118801821df9800e40800623056c7084da080ce7b0017948020080141b005a1c8004080031d02fafc800e080059f00b318802808032a70422b8805c080122b0462b0809a376434001a11d4280012047a94001e0801dd716b6f8803c08003fd06c13080060738a400660807d8f000898807c0851bb30002a080060804bdd036984803c2d34bc020c0806d7b00163c82100806be10009a48028081ee8900027c805a080013947b7a0802a130ddc000e141b900004d5b4780044083a32500032080fc2c11e80076080c1bd00981c801e080008308002b30e484100625b42840142080311901b738806e095938f00001480ca0809b7700247882900cef3800060802d9d0041e480220801da5026ce88036471834000605c8e000240925c8000e01d30c00220eeb780060080083f006d988068080d3a500033880a20800049080068303680d00362f6ff80568,
  0x8000e50800295011dc90028080020b06a518801e0801ba7004f74802608002dd0800509004d01001008004c799cde0807408003f102bb8880180323c801b4080036d00db6080e6d4b304006c080202d0f29ec801675477000360801f9d01d6f480060801b91021318803008007cf053dd880323ed7f4004c08001bb6a5d14804e080f4c30059a080140803127000a58801026b18800f604857c00e40800709080092f0022150134aa9bb4011a080521f00adf881322015cc00660806ebd005438800a0804e19010fa4802a080055100c9f0801e1bb0dc0024aba49400180652bc00420800d1f03b748817c1dcfc0027602378c000c0802abb06cb7480160800c91133e30805a08002a1cff4bc80140800c9d0032bc801e082022b0003f8804608024dd00081c8008023a64000a0802ea50035e8801e0800d0f35073c800c0c044400563ae2f800f4086bb210001208006080158f00a56c80ae28678800800807ce5000488805a,
  0x806d9300280c8048080874700047c803a080eb310001b08080080298306bcb0801e08006d306a57c80122ca6700072080624101801c80460adf40003e466aec00c6071c0801c8052978018a756e04002a0315c0001a094da4001e01d0b0009438aee800d208016f90031a481b208f761f00002080120e135c005808018d7010b9c8048081d6bf000a8c803c08002092129c4804ab240900060080de59000910804e1a021c00ba0802eeb010ba080640800137cd0a88801e124a04000608163db0002d0804e0907df100005480c20801e1300139082f41c268800100800c9d2f51b8800e08001d3034dcc80341ff3ec002a02a810003e080028d008344807ebc8658017e080122b058cd4803e449ae0001c0906e9d0000188020aeeed8000a0803497016f74802408004e116dab48054abb6c4007408e5c2b00001481de082ebe50000c0824e0806efb0002848066,
  0x35c89800141ca980002a349624001c080002f08000c512f1750002081d2430002b080600800ed501e830804808004270055a0807c0390780038063d58005e0800137017ae481141d766c00480489b400440800f7f5c4f2c800c0802273001e4c801c08022e5003ffc80140811d3500123480180253ac001e080183714ca2880d2081959d0014bc846606439800960812eed00030c80ea080132d009fa881a00bc45800d01bd128002c0a8c70002408005d500af58808808007c30877c8800e0803413001de480340804d6b01f98c80540807e2f0004d48054080232900f06c805c2c0efc006608002694bfb00802a055d74007217db1800640801021018f0080ae33f30c003206b84002c8087222900003081dca515b8005808217c10001988048080096b01eca88002080a8b5001a3c80820800fbb01c17080140261b80184027d80007208000df01a454803011406c0014,
  0x865c4000520a2bf4005608a3957000070807001c4d0000c241398002408eb7a5000030800c080179b223b488036093136300000c80420839907000168810408002a1018a60800c0808c5d007598800a0802f270066b4800644be18000609ba56b00000c801e08000950446a0800e08001fd2dca7c807c0761340008080084100e95c804e08123e90009a0808808000832086b081f418989801721d4aec009008013ff000cb4803803849400540791d4004608032c90006c080de59d15c02ba080610f000470805208006170047f480660801537001ce0815008005271c2d8080fc0800a63064488800e01f624000a08009851cab98802c08010c1001f00802a07c48400220871fab0000d880680801f9d0026d8803c032ce0000408014d50021d880800485a8001804088800a8080017b01e1288094080052f01fef080aa0530fc02be0800647005f6081963d2b1c001e3587580048,
  0x182b8000b6716cb404302b9494006e0836c5f000058802808005a700d60880800331b800ac3833700176080ea35005404803c080332b00c3bc802839fd5c0036080013d080027703e551003e08006f100d24c80360a2e4cd000008807c7e7770005a0800133117084809e0801c8b0010408058080648d00a170803ca971d80018164628003808000ad080017f0c4dc9001e080df67005f2c804808106730006a480520803c0101bc18802408001e709c3c080180bd2100032b322a40042080e339002588802a0801a05022e34801689f1d800140813f87000800808208133c700063c803c5b9efc00b6080033b3d09a881d4bdb89005a64d7a64004219a3e0002e08061c9016404800e082b0330003b88004080088318c420802a0cd0140036268920007e0801433000d5c8008080582b02f70480ba2de120001c080022d07ac2880841cfc20006c099cf1b000018801e073bb40026,
  0x640484000408966230000248078022284003008eecc009608001af08002b3040b790078692418001e0809a9d001cd480de080157d0024c080489815d000e0083f77f000350810e052e7401c608008ad026b08805a08009850094ec801a0bdfa0002a080015b08003d100c405004608001fd03048080260cc67c001008034f100078c8044067c7c001208001f71b6ea880340495000080080000d080003593620140120b72e8d00000480420805f33020398803a03c39c006608021af00079883260800a21002b34800c0cb51c0016080158f06d18881aa088aadb00003c81040807d030001f4805e084930008a43445400440803bff04649c804671617800980803dab002a28819205b6cc00040808dad00090c809c080445100069c80360801d9f09d45880480800bcb0074b88014556f90000c0804e2b000998802a01b8ec00e4089e2070000948028080161b0dc23c801e06c0f000980800a630ede608010,
  0x5c714001037ed44003608014cb276a8080185ef050001e080d597000edc802c0800c5f00269c800c136004004e025c28001c2df870004408002cf007f2880360c265400522419f8001a038dec004008004c700edb4800608012bf257538809805c438000a412be4000808000ef0458e480040df8b4001408047c3000d5480100e8224003e04aff8012c081bc9100010087e616f8ec0028028d4c003020091c003208007e105a4a080480e6ad0002459a2680064442c80002c08000bf06d3288022080fb750012e480060806593002448800e080644f0003bc8010081000f0023c48018080253d0072548032080020b011248809a0809bb100020480920801f9103a8508004038508001a080467f00421c80220831903000630802a5d1974001e023a600036763df400d408f0c7f0000148066629a4003780817ed90001908012,
  0x801da7000770800624515c0046083d1930000d880360803fcd0003cc8290a50c5c001e0810111000110804098bfb000241f7d4800180800af103550880242d42f0002c62d5d8001e0804de10022ac801808000b508002a50c5c6d007e080179b00493080188c114000944f04e801da0de18c003808a2b4001e080010d0ad6d8804899891800240800be90081a0806a087dabb000024802c0800e350014d4802a0801f0106dba080300802395000b00812410000616bc448828e08036b902472c822e080048b0033c0808008024d9021d40800a0800655030da4800807193c004c246fb4002c097a3c00460801fb50040e08104ca45a800100b18e800300804b6d03f618800c39900000080814011000470801e080802100fc8c801c01a25c0098080397d00165480060936e17000040805a024d3c00540806f1700367c81180ce574017a5bb6c0029c14f378043e,
  0x242ea4001e0801459001008805c5de71000480900355000040801e01a9cc004c08479e7000144800c0509c40044262ff400900801cf300536c80b20ef71800fc0802501007ef0810e221ed40042c50010002a0801c1307b3cc8018026f940032c56708004c67287000680835b990003e0802208029030268bc80b008004eb002dac8040080d42700051c8588080008b03a6d4806e36bd50002408003e50e0a88800408003350324008008080c1330085f0802a08223a50000d4807208003050148d8808413a290013638facc0014087338d000104800aaa78280072a4fbd400064f4a48003e08098f900787c80100803bb904053c809c088310700009c801408038c9000aac80060800745002cb08030d9dbd00084080034700b798803a080d0c0050080133709fcdc80460802c4102c02880fc08008c30f5af080f0080000b080035bb3763100960800dff023154846e04dd48002c,
  0x80491f014aa88090080328d0010c8800c1497000062092115d00001c805834ca4c004408aa6400163531a8001e08957f500003c804e08018e5000c00809001ec6000260800bcb0089bc800a41118000a4883b68001e08000ef011cb4817a9b0728003a088c7f700003c81da0805747006120821216a7f4005a08003df0e138880ae037cdc001e042110003c6e2d08003428b09001f208086990050f4806002eac400081b0214001077151c0006a6d6d00032080290507393480280801997001c2c80240800dd3513b6480145ac29c001e11adf0001e080065b008c3c80ea1346c0007c9a0638002408000c10800175060f0100500803acd0025a0810208000bf155b0c807007563c00740804d510005b4804e12c3c80018080011b75e13882221b9b0c02a0080008312a5ac8156222088003c01f060001c0f32280012,
  0x690f0001e080032b3327b48014134f0c003a0801d890db7c880327f045c00903108d4001008003fb90864c80660801931046b18805c021af0006409928ab000018810a08058bd002114802e0802afb0099a885783327f8018408007455089e080124bcabc0054080a45700bbec803c49191c00546fcaa4001408014bd000fac800c09e60fb0000148064036f9c002c32c674006c04f0940024080044904a95480cc0a1314001001e00c00200800a9f06b0e48030a8abac000601fd9000400844b0900009080140806f9d0190e880420803aa500217c807c04a52c001e13a13000140808c17007a3880780801c3d040ec880040811c17000330803c54d728013408001f7018470812c055ac802c858eee80024130500049809219f3000030800e5a2aac003609b108002ebcf5ec0014080038f004dcc802a088a90001c,
  0x80adf900a3a080044eb9880006040d7c000e088ab000060870a2f0000ac80901f0e1c000a0587d00002761f9c005208006f1004008804209438c00b00800fad08d10480361fd698007e02e2140196d586d000f0080035553a39081da157af40026080b5ff0021b0801008009e3017eb08020019730000a0817c950008ac802001c5f4003c08008270290d481963131b8007a08006df27f22c80040801d09009e4c80084e98ec001c08008590502bc80320c1cf0001e080279d00143c81de08001cd6a288881581c1ab803b4080546d01fea0801c086c82d0001088032035114003c085eb7100002c80165f78a0007208000a701689c80440801169014f2c804608012fd269ad8807407c300000a944514019a4701980072080035b05629c801c080289f001eb480b40808ec700279c803c07fbfc004e0859a230002a0801a37be84002e,
  0x3707400180d59fc00ce062bf001800a3e5e300001080d20839e0f00010c801608034810005a080440806b2d0100888010080c8cf0080588006080574d001cd480020769d8004608cfdc9000024800608c202100003080242ea26800120801f4b00090c805a08000fb011eb0812008f7f0002a08001390594cc802a24b958000811c57800280804e170009788060080023b08003d100f2290042368f7c0012080026b047880808408004630d6ae882b2080040f004c8c80f808149590006bc80c4027a14000601ffb00044045ec80012080092f2ed52480520c38400020084424500040080580328b00032330814006c08987c1000064855002c7cc0020086fd2b00019c800c0a08740004032d5400023fe7b00052057174000c08119e700017480f80804ed7005a948120b7dcac014206eee0011008092b90012808010080041bc521a080a8080acf10038708038,
  0x9dcb50000a0805341000a14801e08381d70001e080482599b000241baed802760836d63000054848e0805da3006bc080760818b2900009c804e1bebf8004408573ad000110801608097c300021c80181454dc00780804f75000ccc81800800959001a64803e0801307202268802a089485300002c80a002c64c00380810cff0002d48018080356f02b474800a080550d0022e080140806f1100bc688016080047f1a1144802603b200002808348710002708002100b74004208008230020088012080619d0173d480160ac0f8005ab5d5ec00ae0802ac506661880602cdeb8003c08011ef2d9ab0826c0800be908c6688070080e1d10001c8808008032f3009ad8862abbbb6c007eab6688001c028ad0009c14b458000c0802c2f00f0008072080009501de2c800836b66c00061bf100002a08085cd000b2c801608005a72a5880806e023f44000a080001f084e1080060801567004e548024,
  0xa1087b00000880820868fc300005480060761b80038080ee4f0006f8817a080118d002edc81b06a810400300eccbc004e05cb480028083cd2d000078804e081799f0029dc803202ab38025c0800e5901ce60804e081d4170001a4806299a18000480a95b0007c08001e76654d88036cc5994002408005db04079480bc080020b9a5d64822e5f29900004307278005408031990207c080021080c4003a0806d270009188002080302903aa0c802289b800005aab0f6c00240801b3b0784ec801e08003fd8a775880500801d9902582880582b1598011c08001250800223064341002a0800d8503158c827c080a04f00ed94813e2ff90800f4089d900084080d34b000198804208000c502c9ac808407b89400500800f470209fc801c1000025188b5c806c1e870c0032080008903e7c880242aa8e000120577dc008453818c00040802abb000d7480180801349002d248026,
  0x80210d0038c080102ed6a000b60800f310334ac812c0802a65000f1c80100800a3100d014801a0802bfd007868800a0806b0f00054c806c02a504010e0800a2118648083020802e5b0057f4802e08bf7c70000608216080080f0cfa1480ec652c9c000a1617a800380db638004c080020b039300800e0840b1100050c80a6080e61100052880120800e1d012aec802010e2bc000a080410b000d20802c0800b89274888806008004a32af7d8806408006d31f55408176097f6c01020803703018d708094080c50900025881040802dc50042e080040801139008c5880e0035c18004c08011c3023f4080ec080026b0142a880ac114ab001e80803a67055640801202f4d4007808035ef0004b4800408034d3002d8480383a2cdc000a08006f101e060805a08000c52f32a480ba93577804460800e7136262c8048080017b02db2c80360aaad0000472ae180038080055102d248801c3f4140001208001c901118480f2,
  0x1cf180060080244d0016b8800c028eb0003c048878000a0800a3d00dc148002080028300d10080780802fc30128b0806a0804a6b0009848018080378d000c8480200a42340030080346901558480303339ac001208eac79000058806008bfe03000038800684533c0022080037703a008802c08001e700b98080c008002b3023500807830fc500036084a56900009480d271c20000a8081a00500079081920805c8900069482520812a4f0000f880100800bcb008d488030090a77300001880440814b01002da0809008022b7001dc0802e0802b3d031ac48048055614001a08239ef0002608360080022d080024b008ce100de9fa93c0022193560001808016e106fcf08020080d2350010d0801e2bbf1c002208007370b2350803c22b8b800480801a35023a78800e0801d7b002b4c809c0800a85011bfc80340462fc0012522768003081ab48000c080092f1655d0803c0800b47002aa8802a0d5a140002,
  0x80219701344480163cf1b000560800335ab962c8018048e5c005a080ba610095c0800a080046301b75c8018080728f00c894803e090b00009a610c2c01a41dffac00740415b4003608003130bd3b0801e08a523900002c805eb31dc8000c0800119016260801e080055d005fdc8050080006d0516bc815c08000c508927c81e4ad3f3401e808007730abf7c805e1ae968009208fb8d500001480dc080004707abd4800e0813b0b00284080585b64d00008083cf07000280802a08001eb0081bc802e0800dcd46b39080c0186a50003689508c002cad65ac00280350040066026250003c0800043048fa8803e033b14004608004bd005b50803e01b4fc00d231717000e201d5ec01580801ec5004afc8028080ba6500035480ea0801afb06efe880f613305c052e080007f23a0f08014080009708000adb7c209003ada20d4010808010e703903c8020080100300101c804e,
  0x19fff8007808048f7000b888006080122b0dc0a48050babbc4000a404ad8001412409000282a1a40006608001850d6bb4800c0805b9700069c800c3b7c9c002c5c584c001e83b9d0006408004a3035658803e08001df601e2c803a08000670d96c8803808007bb0fc6c8803a080023b611a3c804e0ff8e8003c08000e903138080621a9374008223e3c8001e580bb40024080cb5900453c801e04e2b80008118e68006408020b10015608006055b6c0036080026b045918800c08004071ca790801e02d0540008561284009c032a2c010012845400cc111654002a080149f030a20803c08000350df548810e080011501a3c4851651ba60017c414518008863d9f800020800161015374808a08015c504d0c0802457f458002e080153d06d68c803e0800e5701e5e0801c08039cd00b1a88014080c45500974080580d0f50004a,
  0x82575d0004d4806e08002a50131608006347d94002a01cd0000525209ec01086f5c64002a0814093000168801e080017b16a36480360800d850b3cd0803c295728001a0f72c40028386184000e04064800f608002a19afccc800a04d8c80486080a4c5000414821806a274030a2ea088000c0806c91000f90802c01c0a80018080028108005e700a569003008000e908001b7014399001e09540f30000148040080bea9000edc80620d75d800520325d4000603e6e8000c08001b102a2a08002030de4000a0994c800060801763105d74802a077868003e0819d9b0005e4805e025410000e2ca7dc000604329800480d1a8800900804031000b3880a0117eb8000808000bf1efab8800610e9ac007e0803745021f408280123fc0001a0268040654081c80b00094c805a0802027066cb080a0080050b00cd50800e639e9c0076,
  0x81c1ef0004fc80520803865021d2080a429f6c8000c080d3eb002a8080400800445005d00802c026c980006d6c15400940800647010c14804408ac1d70000648064080357700396c85dc0a887c00b408012d1055d34808008c115f00004c80361e30380088080aa81004908800208000e9045fec80360aec7d5000008803c11b1e000ae0829fc004208005090fa5408054080011508003b9023f990018071c68002e426894007a08019811567d88016080019101e4bc8042099c939000018804a147a34002a0800a8b0286008042080031d059164800c080be8b000754801c080035b06534c802607cee0012c37bad80028097398001808006c502863880200802669002798809a02aec4000c0800265dba4ac81160d9a9000d8334a20007c08193df0000a880ec08003731ff49081d4081b1490000b880d808011c5146f38803c050800003414fa780018112d28007e081a8570002948018,
  0x8000970356948042080018d009a3880a809be6800d2081d78500063c800e0800eef0063f88034370dd0004e0a54a400140801ac006c83179c00460800295068178803c08000c1129f30801e16c8e400329f5a100082367b6c00e68ff0c0012a02f42405660844bcd0000a0800c141a88003aa43bd4007808077cf00f924800208017b90abb608048107050003c020b28008808000ad080028301d53900502e344800540801fff01e340807ecf5d14009605f48800a008009f70612d88054094dd000140800095229ee880102b8d3800260a2d240040042e4c004808000c1118b6c80086713cc00520801343057b288024089fd0004e0812f130010d483603cafa400660803ee7012678806e5dc7dc00ae092357100001080160800977790e3c80083046b400600803d1b0030dc818a0805ad3000660800c3904680002,
  0x363a0000408005f3002958803e03aa9c002808020c5003144800e080f01f00053080522b2834006e08001d30c733081545a9678051608000e505d414812c08001df03d49480663f8a7800ec08357530000a0807008002a100f30080b0ae3860003c0804255001e388004035fa0001408138730008a880a805b568000c2e2730000602d3040010050c4c0054074fac00240dece4001462033c00360809043009460800a0c06b400240804b250002f4802c0c672400880647340014087603100014c80640801999000aec8054080309500ebbc803808013872dfdb481b69e208806960800f4d002fa4800a0d0488001e106f8c005034700c006487e4540002080cb290008c08030241be00070342d8000b608000e501aac48006198628002e08001a517ecd4801205be480012080d71500407480480801a510e90948084,
  0x800107013024800c08008dd9821e480120801f0d007aa880400805a29002e98803817b7680046080011508004cf01bc9d006e080006b08000ef033c21006608002a107c67c806c0800ab505684c8040080015b080035b04fc8d0090080535d0086ac801402f20c005204cb30000e101e64001e0305c800040812c8f002010806e080020b0d4e34800608b01801e0080029507d7e8801802e7c8072008006f100e1f8803c0802d61006460802802ab10000c085038001405297000220800d85079aac8048035d540012085319d000288802a3c45240048d9521c0014080063d040034803a08001f3022a888096034c74001e08001f700da708084081ff0d0003a8801a0227e4004008013ff04701c80121ad6f000020805f63002264802801f854003c0804a8f0003b4800201ab40001cb070d8000c1151100014080236300c9f8800405cdc0001e0ef1fc000c98da8c0026,
  0x800f6756dd80802a01fa64008a080139108ef08800c8a30000024a77b580186080b0ed0013d4800c230514005c2936fc0030080236b1055548036aaa4d000040a09f8001e08051890053dc802a059808001408062ff000910804602e98c00a2080baa3002b808032080051b00393480c604a51002d4080017f02584880901b4f3800360a9c8c0192080963d0042a8809608008db01323c803812767c0028080142100650480140804c5700305c805a080e7890019f0801612aecc00200c3a340042080163d148e8080be08002e300729c800e050338004008d1b750000188038037868000408014e7004a70804a03899c00ba0841b210001488114082f6770002c0801c16df58001208000c74c8b64c00e080040f0388b880180801a510cd6888034025cb001d0080ec5d000f10840c2d29b8019208018f501e7ec811a0a5a20005408000c5097c088002,
  0x8417af0001cc800a080002b080020b4850d100025991dc00120815fe9000898806602b93c003a07807800023fc764006408018d7003564805c080115f01e34480760800107080024b04fd290074c7c370000c100001f323a98801608002e304bcb480020804ce700042880640800c2501a280803ca1b75800082d8f18000a0a15bcd00000c81380820cc3000d7480c645ebf801fa0800f7f3e51e48034080031d04b9248210080013715ea84800205999800a008000e902203880de08005ab0042fc80325d183800069c7ccc000402049c003eb734e800126025c4001608067bd01f2788014080238f036e00819817df50019c080079f00a3f88068080114703756880600809bcb007498823a716ecc004c22248c003608001670736b080144e88580018478ef8000a16548c00ae0ab3480056ccbc8c0040080032b01169483c208008530d31388012080900d002ac4803a,
  0x8bb2ac0006081967b000ea0801815e7f00020080037300eab080ee14fc34001412ff74002a080006733f9c8801e05eb64007603c810003204b8b4001e181f7001000802e57005c1080c80802bf90829c080182243f0003c045f98000a080683f000264804a080041b00b0f080880313e0002008194e90000a080162d4cd4010402dbe4073220af38001233a6f40024477f4c000a06487800960825b7700104480180a36dc700000c8084c94fd400ba02e770000c6ce38800489d6f680018080195b0015d880380802e2d016d48801c04221000480407a0001ab548340004080069d293454801a0807bb30092908004027c48004420fba0002e1f47b40038080abf10016f48078080556f017204805403de2c0034080026501ba448314d60f640006063860060423b1b8001a,
  0xbd6bd70000048096081307f0007f0810c08001c1080023b01add901945de6b0002808000c50f8ee0804a11a124000a08007cd001ea880241f8090013a08132cd0003f482626784f8000e1ad3ac008e162cc000060f47f400722282700042087765d00012c8066125580010a0330ec002a0e11b80136080004906273c81520805a2f0006e880f40be4a00014082af430000e8803a080040702a0e48072abfba00050025f00006c9d3048004e101044000c0803a6303ac0c8060985d0c002e08003cb02fad880601205e8003e08031d50130e480300800c5b045e8482140800a81003a8c830e08005cf0143f880225896740032080ec6f0010308052080022302027480300801eef0009b4806e082af410001d080dc08025bd000a088024783990027c08006c503abd8800c01d1600026080078d0ffbcc804e0858f9f00018880060bc7b73000004800a08d8e6f0000188036,
  0x805a9d0007bc8026093d3fb000010804608002810ab53480380804a6b011aac801c0818aa300009c8024033a5c005a08010f303ebe08092080e15900010c82740801e7111bf14800808140e90000dc805408005ad0228dc80060d9210003a8f8254002c366aac00520801f0d000ae080f8080078dae1cf0809c08106c900054882b8081b347000218801c08142bb0001b0802a9be884009c080068301b60c80a8080a47500231c804873adfc00540812547000bac800808027b300173c803a08259f100007883ce8b468c020e08000710276008018c2bfb0000e02131400220805b0f00051080800800c1173d2f0800a08092f30001a4803001ba2c0018080045d36acbc802608000c7018880802a108b0c0028080f79d000114812e08022ed0008808028087570001208128cb0002dc8012080675100d098803208035c305d944811204bea0001e08093b5001c8c802c08196e100025c800a2c3928004a0853c401a4,
  0x80a7650002d480781c3934003a4d5800000e0800a990f2474802e08070ab003048805a2800005ab40a4803608067910005b8803808071d10009388004208a7000960701640030085246500008480ce05cba8006008006f1027d18812c0808ee700fe508178080003b1c9bc080fe08035bf00081481543c9dd40042022218003c080062359466080326fd8bc003c3a703c0118080013301a70c804408004d505c3e480fa08003ad00a8a88258080096b0d204880060804ac50098dc8078080010d080028709ef1d00386afcac000c080c0f1002524801608002b306aa8880060800853c40f2c803c0803aa500083480140802ed3004bdc803c08005e700b20c8066080062f10388880460804d9b00b76c828a080319f0005488114080023901918080160414240086307b98021c027d90004634cc4400b008000c708002950146a5005e3df2a80026080a0d9000484805827fd44004a053d8801cc08002cf069e408132,
  0x800abd03b158804c08540e30001e0805083a680009408000c5080015b0133c9000c05eec0004a3d9e14004608000b50aa160804246bd74002a080585d00b4d8851c52c0b0024e01b5e4029859de4c004408030cb04366480340c810c0008496f0c001e0800c95019fa88028080156b0208688006085c44007a0c62780058280338000e08015f7125c0c800c08007573bb8f4801c080139d000bc480062d3bd0002a0800755105dec80020fbf08000c080417700cc20803c5de398006c7344d000060801e01003b1480485608c4000a080014b1339e080480712b000e419e1c8000e08131dd001ae4802206cb2800cc080043f004110801a24f85c052201b7b80288155f68000a08001f3095ed4809008000fb01074c802408028d5001f2c807a0801d89009a588100080051509e47880ce0802063004e8c802e08000df0596a0800c09dc9bf0000188032,
  0xd4b440026650f200006a13824004675de18005408047cb0020a080260801ec511f29c80900809053009f1c812a08026c901d82081a00266200070b5fa40005c04cee801c00808e510009d881380807d9f014ec8816885db680012080006103573c802c080317300abac801208012b9002ac8801e08011a1014f548016680f40001acbcf14009623276000ea08b7d7b00004c801022f5240002021ba800c40802afb006ba0809808000d308001af07ee51003a0800161014bbc801a08025cf04ab4880e40876bf700004080a2020d34000a080c4a5002fb8806002230800723f401400e00715cc0612080029302432080160df7940060080e25b000ce4803c1cc26c017605045000460802405083ebc80060801f0f04d418802629eed4000a354f780020261f88000408038c900c81080143bd458001c95a0f00056081e9bb0000ac8006,
  0x55ae84008e080062f1625e8801408005cb1b7d0080be0800dc700f5f4807e093918001408020fb003f20815c08030c700e3d880ac08216f50002d080860800977cf5254822625f0680416080946900ad5c80123af2380048080188f0f23c88004cbd39000ba0c6354004a03aee8001c1602300038030e200078114f50009a1d1dec00080813e9b001e8c807c0e385c000e08000430392f880280800aed0016c880420803eef00149480308a65940044086181d0000dc809608b1f0000408064f9004b488078081ab010007c8804a080773501464480360b6f163000008806031fb080042080973300e774805e080042d0a9de880fe0afaa4061e78530001240804db30009d8803c0201c0006820e870006a7b97ec000c1acfdc0002d2538000360800da30075ac80160803b8000e0800119016d54800a03250800ae49a45400d8,
  0x1e79c002a080a693001cc0801e083234008e080534100b9b8801e0801de11552148038019e94000408012fd0013a480920809b8d0008b081fe0802773006c14806a8ad5c0008a061bcc0030140c1c0044045db4000a080085100b0d08024080017504933880183e22d800060806a9100f174801a283f48001c082b0e1000240803208029690afe7c8118d04cac022a0814a130003f8802ea6b80402f0477494003423b80c006e03ec48000c0808dcb000ac0827c0f728802080281b8001216d7cc003803629c001c08005a7037a4c801e0801ec702fe50801442b158006408025930f2ac0801208004c1239754801408213cb0009748016080f937002a4880840393c00042080be27000294802a080121f011ce880029878fc009a08000c106b610801837cb0000141b36c8008a2c3134007c080a4e1003894803023b9740014,
  0x5d146403a8833de402dc08852a300005480625d1358005a04072c00460413e8000e080832100084480060853e310000a0801e15223c00589f2a0c006e89a308000a01dd24013808011ef005e74802a080040f012540802608003ad012a34808408000b5490eec813608000a30800133082081008a10bc2400260803dab00c6a080280806a9301a07080140800fbb0035088028ae3ac8001a080006b8579bc804208067310181a080720802c81074e848162087c1d500009880460806f79010e84821e08001670ac2b0822e9045440004080efb30006e480500881fa700004c81020bcb88006607ce0401060323d0001808000b301a460802a13a8bc003c080013901145480960800f59006798808408075fb017a6080b6db7a14001c080ab89004cbc805c70639c002e080015100dcc8800c080136d004050801295f574007208001258afaf8804408201fd000ec0802aaf372c066c,
  0x725964026a044f7000c008049e103b250807408259550005d8807c01c53000200a0f6f5000010802e0809cbf00c42c800e08003fd257af8802e0b601c01023bd79800501357780004080245f00153080260e09d40052080341b0007e0800208022e1027854801008155d500021c80980333a400ee080007f080015d0c5fd10072080276d0a5c9c80083f46b4008208004430060d8805c080033706704082f432061802a00803a79000ec8809c021560011a080038b00977c80768bdc40001808001e7021990800808021c702da00802a341eac003c96b4d4006437f7dc00200b8322b000004802808001c902175c805a1caaa8000848a2e800344468b0002c0801dc501a6788060080463d02ac0880102588e8000c0800a85018c60801208d843300003c80d20f016800e60800db715726480be6a5270002a6ac6d4001408007c301324480dc04e42c0084,
  0x276ac002a082ef87000820800c90e15800660450a402ca0800c7705ea4881180ad8f802001880a800222bf374001a0409c0001c0800bcf005568800cbb1d9000321c3bbc000a08008ddd138c8803c97e000002008001850f04c0808e08015b502d1bc803c08036d10040d4800e08f49ff000010800c0802b4b0085e8800a01ac34005a0800419090ab0805a080063d011f9480841a562c021008018070a116c800c7d906400a20816f9f0002288044081790f001330822c0855c9f0001f88036080273701c02c80de080147100ff90800608004933d23cc803c08000ad053e44805c080062b018af4800601c7f80024020360001e1d56cc003687cdb80006080763f000d24806a0800133080016f00d549001802ad080104bab060016e08041ef0019648046082c6ed000078809e08002f902709482d03a450c010e0529c0000a08198190001148038c0e42c001c,
  0x81731b00012c80500800b1b018074805a089d41b00002881020801d4100194c8024080628300079c802e0c6cf000fe71048c0058080cb29004044819a2dadb0000602855c000412f92400800835ac70006a48016080552b00f1b080b408003cb0475f880562bb6bc00901c607c001e082e57900068080343c490800540992700006065c9400187851b40048082036b00012c80ae053b98000e5fc4dc002e34911002405d453001622d43a400620b3f179000008806c08003d12f65708028080011b0196e080144a03f80012083d07500052c80345d8d9c01801fd0dc024c08b9bc019a0805f95001ee0800c02a658001808088670003f8802a01994c00220cbdc0005008003df87b9e0801c099cd80006080011b08004cd00cffd002c190de4014205bc8001760817e430010ac805208009ad01833080660357540038,
  0x800f311737c0805a040c2c000e56993000284f76a000a802c9d0000208006f70cbfbc80248a1bdc002214ff4000681f339000100801c2d0042308044082ee85000098802a0cac84000a080e6950002a0803c36c31800860cfafc003c0cfe74001608000f140dd7880a43fcf7001ea08004a9189bdc8210d4f49c006608000470bea7080062329a400d20801a6b08ca00809e08002dd37e46c802a08000650531b0805e08037a9000a5c802c0803929002fcc83c40800a7b0050f480083fceec003606c9e800880800049080008b581e9900180829bff0002b8802c05edc0000c0800c912387c8800a464e5c00145f125c00120800ddb0063c8802e080856f00197480c8080157d13940c801208059e30003b8804204ed9c00460800cf10e7318803204d6bc000c08208c900035c801c08037490005f4806002301c011c55225400de0f514002da,
  0x807075000550801e08014210a33cc8022113f10001409d493d000008806c0823821000a9080820254940020080118d001b74803026dfc400280800115aa826c802408006fb006f84807e091e18003208017e900172c803015442c001008000df0219cc809c0803a31000414804a081143d000158829808009850029e882c408003cb75e6d0807808000b308004b10475e100540809ba700c048816214f124029408009ad01ade480382b56f4000402361c0002080005308f4d080780801549192ee0802208000c5733c7480120801777072bb8800206595c000a0801a93003c60803808001510d56b0800c06a808000c3e3d80005a0828b17000c14803c08001910cd45480067931c80054080480701822080a008134d7001f2082b822119000025fae0c001e080e08f006e9080d0080860f004a10800808015430083008018080609d00d690802a09fd9c0028083177d00009c805408043af008c0482f00819f6d00008c8172,
  0x4cf44c00ce0803ec901ea1880540524f004c618951c009e080032b03a1a8800a080337f06f17480260803b1b0046788012080010d080026900ed75000401c43400480399e4004a614d98005a080510d000a8480161f53d800ea02ed64006e08b91800180c8b78003408046390199b081a608020fb0014cc802e4ee77801d608acd403dec218e000c40ef6b80024080129723cfd0802a080083f00e01c800608006531937d080840809bcf005118800c07281000260802acd001d24802a04ae300028080064900b8e080f80800c8315bf30803013def000468281d4007a035c500094020808007408001cd00914080900801145484520804c0800283121ba88012080d7ad00024c80aa3ebc900028082e735000540801406626800f6080007f02084c847e080864d0001b0804860e0a00048477ab000c808003e500c1008084dac5a80024,
  0x1027a4003e6529c00036062594000c0800e3b00a21c800c08007c90361948046092fe290000188038080028d01b17880b803b6580002b5b824010c37b924003c04e1a4005a5f7090002408001a30800305009079000c37ff50001e0800985407bbc800e02e6e800420801c270a4f7480160800427066b8880e60532ac003c08069010010fc82460801d4b001a08800408005150080d0803808021c101d0c0808808000d308007cf0141910044080c88d0046b880a6082e453000aa481046699d40556080078d1421e8806e0800623018b14801608276fb000060804408057ef000ed8800a0815d2b000e4c80540802383000bc480aa089e0bf000038803608098510002248004db20dc0048086bdbb000024800e08007f7001ee880340805a2f0034808026080007f06c5bc806a1a7ae00026083803900013480e414da3401ec71a3d40016080283f0340c88018080298f00ee088096080009508003df071f1d00c0a40ed4000c,
  0x8f898000808dd2b50000288078089c2c90000288016c7e12c00120820e79000078806808027730038d8804005dbe8001808005cb73bd988038248788001624f234000208043f900dc58803c0803f3d0006508034080139104db6882c008050c901122880ac08023bf0b24d0817c2f87a80022080a24700aa34802c42b5840036080ef00088080016108001eb02c761003809ffd000b408008a501658881621c7df40028080033b19479c805a4968c0001a40033400421cbb7800226d75d40018080035500531c802c080247d01656480880800871076104804201de38000801ba4800a604c26c01a608004c12f1200801615e2ec000c083a2010002c4803008012df0015e480021e150800240e80d0003a1952c400f201e7a800723422e40088037c4401d0080d2790033ac80460226080446080683b01269481960800313ac47608012,
  0xc9dc800020dae6c00162832a80066080075500363c8006080a3a50002d0804e080018d01fc2c800208008510061308058080008908002ef08cf41002a023f64001e080035f078870805c08325b70007b882381aa5b80096080f23300099c802c0807aa100b354801e4d4b78003c05c590001808002a1362da080d608005f3004cec81740801343001a64801e04ae5003f608013df00e61c819e080004f05e75880560800e8f0034fc80240800e5d03797c8004166b3c001e0805aa1004c508002024a54001c7cc8cc002408472db00018c8032080055d00a6d881081c93b800362acdfc003c080393d00109c81e00b1a9c005a2802a001b6076a0c0034023e14005c03b56c003a5bb7e0000c082532b000108800e080085d087bbc800419ad54001a0800115018050800405faa8011a080179b0e37cc809c0803d97004c2c82fa094e78020a083715d000144804e,
  0x8003ad011fd0800c01f3c80006116cf4001808165b90000cc800c080127307a42480120ce10000200801d4100a940801c1702f8000c1000011d8d230800e1fa4ec000c080136d000fdc803408009c702bdc48066081ba7f0000a88134080169f00356080340800e8f01d11880a465b070008408046f9000cf8835408000d3060bc082c408034d3010ce88168080033b0221c88004080d50d0008a080364030a4001804bf24003208044230293e0803426ac18001e25be040024311a3c000c080706300165c803e087648d000020809408030910025988024080076d02f9d08072080099b0158f4812e533650001008004bdcf8eb08012080020b00dac4803808005570050e4800408004fd00ecac80181fb834002408547b7000054807e080015b08001a301ed81000e082157d00016c80040800a3901ed4480260259900070030a500002031e7c002e2467b00054080043f03ba48801801b97800f0,
  0x8016090324c8804c08000e508002570feee100360801327000b94807a30970000d83fc730005a128a7c00fa0800089080045501d71900300755b8048c1aee300056082b6610003dc802408034af036d84801001f6bc00cc0801159000edc80a4ac48f400c408082df011cac82480ad774002808003050af47c802008025e10395bc800c080c2e300745c808237ebb80042043eb40002ca50d000461aebcc00540656ac0042080015d080023300b479000e1796b400121f8e180006411a2400223f9f18001e0800a635d1014807e0804505004cb08092832ab400060431c0002a08047bf0033dc810c080006d02d21c80c20968821000010809002f95001a49222e8049809e256f000008800a0801127008f4c8042247020001e0263f400c02af50400f20800043038a8080b4424468000408010e72e70d0809c080092301bf18801a098a9a9000014800a,
  0x8d0a74016808007ed0177e480cc0abae0100000c82c408007b5006aa48198049404005c08005572ee76c802a0803ec505d770806c080074f0ae8f8803681ace40072080804b0002788016ac00bc00c608346f300057081942398780028080c2bd002f8880560800dd34f9e5c802aca988800360800b65004064802208003ad005778800e0364cc001e08a94950000d0800a086badd000024805c080025102107c80542bcc0c00c416ec54002cb8859c00400804337002e5c8008080063d25a24c818608017bf0b10808040080023308004c700e401008a37af4c02d0c824940008da546c003a826fc80060cab76800b00807a230030e8832e416b2c002c3080bc006a08255790008a08032096194001e05dc80000408227b10008b8803c08002e73ed600800c08271d9000168811c082270b000ad0806c0804ed100cbd8803a0800097080023b053fad000208068bd0075a08078082664b000130803c,
  0x80031300840080180801e2b0007b0808a031614005008027e303d2d480580235a400180800649003dbc802493b2d4001a0bb9c0004c08004430f6798807a2e2f8c008a080963d000aa080e808161f9000750807a788824004e0800cb5001b40805a1b881c02d6a6e3a004c0370ce0003c08001cd08002ab009a0900180800283163548801a10005cf00c604800642dfd8001e080119b00c01c803a08116ad004d2880060a2d13500000c80080afef40006642fa00024036a28002408001a5c1a750801c080746b00217880363ad6c400600a5cb6b00000c80200800b4701093c80180809ab7000634802e080008b01ffe080c20802a01001094808208007136a2df88044080025f0097d0806c4c3da8001e080efc30006a4801c0803bc30098dc8014080007f08001f7067575000a08e098002a0800bcb0fdc8c801eafbf18011c08103ed0001008024080065b014d9880580c4a88013a18e06c004c,
  0x81d37700054480220804dcf000ae08024592b78000601fbfc005046b13400220801ae3000ee8801e0a0ea8300000c813208007ed00aa58803208189a100046c81088e186401e4398784015e031e50021008078e5000230826a02f5fc001608003e51f0770801204e5c4000c0801085003084800ea261180028114468003c080e1bf000150810e080f9770002c4805a0800ec3003e40804208001f70f5dfc8054119124001a0447a000ae7a6b3401c20801025056b008012738814000a0801b25068478800664e564005a08012c10012a8801808020b9001cf8801a01bc1c00b8798f6c00120ff4b0005002f210000a08007f71beff480080811395002674801e17c8f0000c0802d4900183883a61392fc008c080cbd500019c842408000ad022be4801a08006c5008228803a0800653c558fc804207a9a0000e0800f4314d284806608001eb0169b8801c,
  0x13208c018c43e58c0004081b7af0002c48014084dae3000074802a0800a7500c868834857426802c4081551100071080c60800a9916a42c804e08004090124e880ac0801499018150806c5d7248005a09bfac00240800ac10bf664801e36e040001e080094f03774c801e0231a800240f6180003049b2a00066080094900e934811009ebe4002e080d29d001a28805a7795ec00c26061a00024449708000c78adc000520800e2f0145d4801208000171878d8800e08031090044e480063261d000220800a6f00374480120803581054b58806c08000b308000e301db5100260852b3b00010c805a084f6210000b08072087a7c700019c853e426870033204db9c00e408028610048bc80308cb04c000602cba8001c08766000080803095030bb0800a0845bad00030c8036037890006e1631d4000408178df00014480c0080146b002a6c801e0800043804d508026,
  0x80112d053b84804202d280007008000c7011ca0803208053950048c480340801837026bd4809c04a31c0044080201100c764801e1cfc48000a6799ec00060e4f18006c08008230b7ea0800608013eb2e9254800c0800a750024cc80540803b21004b6c801a08002770442a0808e55982400980803d9d00719c81120800ad9001fb08164ac4c680136097bcff00000c800610000293f86d081ca02e21c005a01acd80144080077900e62081360801f0d000eac80ba080073712978081860543240060d1d81c000804891400120d7780002a1d02ac004208011ef3a64688022080230309651c80ba08129d3000b7080680449e00006032e54000c0800af1252cf4801619b3300042081c0030016148098508ffc005a080044901556880400805bf3000288812233aec4017240dc4000180826e9d000090803c080485b030cd8800c080001f080002b08f701000ea902340030,
  0x218680004605a834008c062f5c003ad9f42800501dc85800280800b8d0a2768802a5ddaf4003c08052bb0112ec8026080035b00d12080c008000df01a0e0802a02707c001008001df02ea4c80566bf5c000b8080290508e110802c08016970040a8800c0b6560000a0800b9b0061d48008080a22f00022c803002b3f4001e0dd360005201ab1402a60800b1100a9b08366080006d3978e48084080085124b0ac8002080546d01a58880360e7794004c094b21f00000c80180ae8ac0050288ba400c4648dec0090080694700aee4802008011831c4b0c802a031318008e0d3d1c0032080274d006778801e082676700013c801c2c949c00620802abb053c5080720804c8d0120c48036080b3ed000440801e080361100087480b408003b900808c803c0551140138080a63d00418c834003975c00240802e6f00456c800e0801da501bfb0805a080035b0a20dc800c,
  0x8001851bc49880960805071018f9c803208000d30c19a88084cfbfe0000a0802501000b1c80320800c6d002368802808018d90834188008045da800160802ff50006fc80980800445028b4c804e7d0330042c08488c900020882c41f993000062edb1c000a0801cf3006030806e06576400044a598c0020034d3c0016086723b000180807e0860c550001ec8060080089b0180b4806c084be2d00009c80080802773024acc81ec041aec0016c4d418006c049e00000c0812bad0001c8800601b15c003c08064670004ec807a0801ce10b4290803a080db8f0015cc804a0804b0b001318803a081fa5f00042c8006082f4cd0003d88048c4759800360802e8502e0ec80ae15e3d001be40a4c400769885d80024c82fe00020089620001c080042d009dc8801408001af08002f501ea41020202def403620804337000788805e08008f9059454808a08000499c1b48800209c46f900001c8012,
  0x800e7100270c801a0475c0002e0812cf7000a7480080e4e840010080163d02514c80060800737056c2880e6083377b0003ec80222ea988001e0801795002f4c8056085632d0000b0801c08002571f8b8881e808080bd0033b88030080817d0003f880188e0b580034023430006e01b5d40058080275300a92c81aa0800fd30887d080540803a31000588807a22c76c0166269d18015e080253d0371e48066080045507f8e080641d290800a40803cd10150d080900800a9f002630806c080166d05ca588028b1c3a8001e090afc300003c804a147bd8000408010fd029df0809004f7d0000c0801b910327488036080207d000864802c3b543c002a04aaa00316080032b0646748134081774f001f84801007122c015608001390da70080141000593003ae88018080b56f006548803a02d41400e40800067080010d07649501bc080016705741480c2306d7000600736f0009c1596b800a0,
  0xb0c4b40026080017f1c19f080e2080022300887480200d9a44083e081a93f001770803208008f50bdf74802a09dcb800240800e1d002ed0806408003591ec4c8802a030cb4003609ccd800120800cfb1ad264804401fedc006c1c467400040800e4b0026048080080052f6e62fc80180854b3500032c80220804c79000c188042023004005608008ef032398803002a3f8001608051f700030c80480802abb00f72c805008011ef00221c809649a8700016029e2c004e08000b5080028307d7790152088f92f0000dc812604f6a8037e077a2c00600b790401a4080e09f0008bc80300244fc002408394bb000074807c0801a21074cf4800608007c301270880420f363c00120800511aeaf20804808084830099f080f608009c7002634811608012b50091a88018080daf50080f8802e102504001e08002a5046e3080240801ac90025388024080042d00aaa0803c01e078049a08220db000b5c8040,
  0x800fd3020ba8804c0800a1f0c639080e66a618402c80478d400b608000bf0492f880e40813df90010c0808a728ef401ec0822c75000184803a10cf2000a802e7d0006e080035b03da9c80100818c970000e48024708474001e080812f0002d0803601aa3c0042b311e000e6081b8ed0001cc806608eb625000058800608003e506aed4801623c490002a080c37f000f54803e0a29800004080585b0003788018080058f34b10880300801cc90007f8801e24b9f4001208143950002b8804a1977bc00105a34d40732080a9eb0004b0800e393be4009a08002813291608018090d701000030805c33e94800064be36c007c0baad400380828e770001cc8016084d12b000048803281a00400160801349003528803c0800dd5016a108024080259f0370c8803c0805347002670802c28565800d0be2bb8001208002931de1c480320fccb0008a0a2a040010,
  0x3b4bcc007e0803f79000bb0804c0800bfb005c58801408005cf414d30803c080332f0007a8809a0815b7700212480549534b400740808acb005cb480643919d4010a080ba5f00269881724e620400540800355080064d0089f5006808346e70002548028080013d02e80c802a11d9d80120080019908004c1018af900b60800ad973e4ac801e0803f4100ff50807c0800c6d034ae8803808280150000c8805401c22002e2476e9400be187f2000620819ab700178480120800527002f6880a005e008002c3f1a2000be08bda9d0000848008080122315258480825f7210005a080006d0aa244c02034852400ee08000a36a554082e401c9a8004002494800140800abd00161080060805597001004809608004694345188012a3e074000a7aa060002c043978000a08001fd068f1c807e143208003c08005519078008054080b52d00bbc880c8059dc8011e08004fd4bbe74807e086a8fd0002108014,
  0x8007d301da6c8018080546d000dec804a0802c1708b258804c08045e3019260800c08068ff00589880ea080552b0158f480681f88b40034080f8b700201c80480804681001014800c081da7d0002048006080036d0161e880b408001cf06f3608116080008908002390aeadd001028d484007e0800029308838803c0800065144f608018028a10038408000c10f6b88810e0842fad0000e480260806c830004c0800c751798001008001fd00d818800c01c3b000142761780034080263f0a236080307ec00000145a855800a20800251076eac80aed4fe5800d80ed398006c3e3b1002a60af0dc00e808026f5006eac8032080548f00cef0804601de14000608000df080062b01fc39000c0801d71005280805401b768005002e7f800040800713078f9080020800427c87274803c080059f0378d480ca0803c7100606080d20808e790021b48132081f93d00130883560336640058080385f000a1480021967680006,
  0x802beb01b0f481f6082357b000ca8800c080015d0950d0800c08021350014e88056080038f0090ec80b20807759013008807e0e36f4003208009f54849d8801e04325c003c080f01d0005548006629198000a03242400080c728c000c08002390089bc80346bb404011608004fd0bb4688072081c0fd0001dc834c08276e300062482a8058ed40010082ca670000fc803608009e303afe0800e080134500517480060803cc70008d88010087dc8002608006fb0b2984802822c50c0030157854003e0800a6f00742080ba27bd040016080d2650070808008a2ba1000540800ce502d0388046b222dc01a0234a0c001008265f900045c80180801f51026b448002080080f04f8088046083bf7b0001a480c208022670e45a886b4080089f00947080a20800ae58ed18c806412729c00320803e1d001240804203ccd4000a080008903d0388056096cac00a0,
]

theorem S0 : RSFrame.seg 52065144000000 52065144997166 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104401051141141455455551450454550451555551151551555454514510440454454454554515555411510555455451545555555555455554455551451451555415555554551555555455555555555555555555555555555555555515555555555555555555555555554555555555555555515455555555555555555555555555555555555555555555555555555555555555554454555555555555555554555555555555555515555555555555555555555555555555515555555555555515555555555555555555555555555555555555554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065143991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065144000000 52065145000000 52065144997166 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104401051141141455455551450454550451555551151551555454514510440454454454554515555411510555455451545555555555455554455551451451555415555554551555555455555555555555555555555555555555555515555555555555555555555555554555555555555555515455555555555555555555555555555555555555555555555555555555555555554454555555555555555554555555555555555515555555555555555555555555555555515555555555555515555555555555555555555555555555555555554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065144 * 1000000 ≤ n → n < 52065145 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065144000000 52065143991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065144 <= b) (hhi : b < 52065145) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065144 52065145 RSData.cov b hb hlo hhi
