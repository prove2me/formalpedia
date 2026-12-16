-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065034
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:28.860763+00:00
-- url     : https://prove2.me/submissions/cd6506b4-30a1-40b6-a5d8-239795c50f5b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065034. Every even n in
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
  0x801d95001dd881ec08001af01916080a25877140004086957700002480420800b7b08ea70805a17cf040078080006b29ac5480962e5fc0013423e6d800786c9b68001090b8080014080048b11966080240475280040080619d003918801801e8280026034db400520800305080043f00715900bc51f04003ac036df8028880d1c80002080163905ad348076151bd8003c08003e51aebf080060803d3705895c800e08007cd02643880b408010bb042460807008006d90070808026083aed3000134801e5f08a8000a080009501e7a4800c08004071c1b148002038be800240846a03000080800408010c1007368804e0907a6d00003c800e4ce4400040080010f08002e700f541003e0801f390008fc802a02e5b0002a12c2b4003008005e70040b4800608012af1b85308072080095f07be5c804e086a4e3000050803ac9cb04000e084281b0000e08096080357b03535c802e080160708e7289610,
  0x23b4a4021a11a93000a80800cb504b96081a4080025706e11880c6080250100ee8c81aa0220c800ce080068300b2848066021830006629618c00400d48d4001408d6397000034814220398801980beea8001e0802267000984803801d51c0036023710002a241c24002252a08800e00836d9d000068804008003ad005928805608000b502a16c80540802b6d05a8e48048945d4c0018080102500103480364087480238080016101d808810808013f91ace3881580800107016ac8815412ac2000380802c09097910805401e9c8000628e184001208018a704e428804c08003a9004500801a08001a33a50ec80c608004a9005840800a0800dd501fb0c803815936400227fd808003008011c3000ca8801e02ab3404ee080016f0ac600801e08069970042c4803a0c1110000c65f538000c01c0e000060804b7700ae24806808001c9024e748006,
  0x80f08f0001a081fe1cec4402560745c80020081a9530000f8806425e57000262ca034007e0839eb1000068800c080134f1065d0800c0809463006da880160801147000ffc800601b6c0002a03cc0c007808006bb002a9c8038087d5c700014c804003b34c00841a99340006062688023c2b26800168080059f00d0d080be087c1d5000054811002869402d69f1118028e08047710050d4800a08006233149288018102648002a080fd0f001284803e06deb80046d0f554002a080a987000c48800e086f13700003480540801edd002a5c805208033d3051150801808172630000c0801808003d17df670804e08096a9000a14804e08b5a8002c084ea1f000200802e0e5eb400060858eef000048800e0b072c000408107db00014480740a63fc000a4b14580024080009705acf0801e5679fc00443ce324001008000e518fb4c80600fa0d40014,
  0x802eb7003b7480402ad89c01d47952940132468d50004808007131e14a08264080022d08002f9008a19004e09c4140026080422302ad10802402dff80042036d6c00360801aab05f6f880600800d87008318804817bc2800421045fc022001c5e402002dfa7c001c0803ae501d6948032081cba70013e880120bc714000c0811aaf00081480280800359007d0480061bc810005a08036ad000edc8084191d2402e2020e50011408b37e900004881980923a55000018807801c4e800260542a400180818e7d00014c803038123c002a080103d013ec88024080052f012070800c080dfc300012880e40806b93000230801e0a040d300001480641212cc007a080dc3f0056d880d0080067900dae8810e080110b05490c80726febc800d20800445075e94807e0eb0c8002c4852c00132040bdc002208027a700b2088074080f2ef00023080660802719022e7c80a2,
  0x8000b5032fdc805408035c301fadc808c08105430001b4802e080040700429080500b2930001c08006471a5f0884d00801565032bb8838408024cd0007d0800c974548000c08008db6383c0802e08000df013a4c800e0801cc90215788004bad44000380800d4f0eecd0806a080025707128c8036080143b0047708042216a74006e660ad00034416a48002007ebd8000a08089f500026480d808006a300254480ae08911800145579c0000a206e2c003808043e700490c807602f6d0000c04b8e8001202ec7403020801cf9024b90808204c41c003807ad7c00b408032cf02bf04808a0806427002060800c0802267000698801208b9e8b00002c8048080137b005c548010080007f02349c80861789e800304a0f6800340817b6700036082e208007e1027e9480b00800ac1007c1c80040801393034c2c800208018351836b0801e0813fb7001d6c801223201000480416c00042,
  0x81e86500011c80062951c000240817add0012f8801c08067850203408066080078b005d5483444aca04007c1ca0f4011408003fb01da2483901b7a340002086f0800180801ba7042448800c080092f0042e0800c0802a9d001ef88030080131900372880941c68c0002a08026830b2764804a073678007c12b9a0006803d430001608041770391ec806e084289b0000f88046711d140032af523800180801609001f488006a59b5c00940803fe900039c805a080016756f70080b008004b115e620809a08174bb0002f481a00806e950142f48264080247d03320c841412a96400900801537000e5c80460ba030001a0c323c004608b23000182f7a2000060808a8500077480143129ec001e0a5fd00028080028703eca0803208d7940046995c1000180800053032340800633078c0024081391300290480440814863000434805208001e711a6c0805a,
  0x1614a400100800161080017f03a98d003801dca40066081bd31000928806c0801d71002080800c038288004812e4e8007c367b600002034c9c00305c1ea4003608000a75cc7d0801698b07400080c9a0c01001f92240056ca1de800a615adc40078707e5c00fe08033fd000610822609b8f7100000c82340800dff0010ec800e346ae00012161674008408007090726948010080010f080013d01be6500242c358c00440c1b3400b20809c4d0001e0813803bfd0017a70937400021eb908001008057a901fb4880380801f670053c8802201fb24001a0331f000540802b9700177880162f1e1c00081d98fc00de285910001807d9e00136ab5ed401341001a4002e2f0610000e031954009401bfe40030019bfc001406abdc00061b6e48001c08023ef013f2080aa,
  0x299434011245c9d8009c183c3002403619b0001838e4400056086f9c001808002d7080032b015405001e0db1180060085d9c5000028804e0c8a2b3000004802a08001fd220538800a0808411006dec807a0801f390201508030042c7000126a6a3c00188fa4fc001e0800511065380811e0998c400a21000013080003b0c300102fc0b9b78006a2c757c002080888c00120801db70225108076080163900117c8018080006508002f905b17d00021a7dd00022995604000e0801f7b1078f0804ec4c8f400360717380018026fd800240a4eabb0000108028cff18000380e9390007008008710027908408080632f0007e0806e1bcc94002e08002330688f88212080052900eefc8052a53960000601d1e400380768d400060829f6900020880c6086137f000044800c08063670137548094080c941000ef4802408a99c005ad4d630000e,
  0x810001002cec80120800305016820800a524a6c001848f6e40026045f100028080001f08000c517340100020802231027eec802e1ca2e000b408934790000a88066080013930dfa482fa0802ea300448881ce080ca7300036c807839c75c0032026198001c08034810880b08020098e9ff000010809a01e24c001e03e9a0003208001af13549c80480802221004e348054080f92500040c80646a72ec02e808023030038dc800e910610005a080570b0075ec802a0803d0d0048e880126b6f540030a09fc40066a01cd8003c080052f03448080100805c33001f20801a021b5400422c6168007208039a700436480220804c0f005b80801a08051a30020d4804006726c002a08000172c58a880141b80f0000c08009d9001a088204080009701d5f08208bfc76000060801a93005a54809608034c9037b4880e43adee000060290dc00064a6808005008009890864c8810e,
  0x8007eb003a20818e01b7b401e40806845001d7c80c0080103d14d6fc80ec062c1401240801af300c7bc80e601a050000ca8dcb8008a080994100046c82ec1425e4005a080032b0057a8806c0800329011f40802001db00004808002b300ea508012080c9cb0015f4800c0800aed9a7e5480345fd0240006080125f00654080084a3b300040242010000c2001d8001a0837d4015c080768b00022c80480ef27c009a1f0fc8006e08022250761448040034cd4001a080adf30032688022082795f00006c806608000ef0778f8803c0802335006db081805c3df00182644d9402ca3071080022367d7c007aa74b80000a433f8c0018082aa9d0003cc80c6080033b2430f080740e5e28011401a32000880829a830000f0800201ca6c00460804bb5000600807e0805617000f24800e08004450039c88012097df7f00001481060802e0d00097880da,
  0x8009ef019b1880360800c250dbad480860802b4b07f010803408001fd08002bd042a6941c2084a1bb00012c848c08015cd004014801a906758001e56ec1c004071b14c0012080b2d3000b88804e0c8eec000e08061f1000d608004080010d08001330698890002176f9c00b201c7d000920803001000cc4801c10e57c00141ca89400480800a21009e2480a801aaec002a52236800281c6cc800244309e0005001cfc000840ad0f80060080263b023d68811a092fdd500001482b207b7a0009008000d3020b40800a08006cd0025ec80fe08004bd40b070814e080012516485c81d40800e1701a784803c08001b100981c8014084df2f000064802a080629f003118800608028c1002cfc8006080384b0006a0804005cca0001a44f4ec01300802c0f0076bc801a08025d9001c588004080009701e6f0800c0802fe7014208803e080bf4d00280c800a8b249800665169b4004e0634800030,
  0x800b7b673b60801e9f242400140365e400600fdeec001002565c001420e48c003c08002830b0f2c808e08001bb0107a080127dba04001808007e10048cc8032079228001e0e52bc00220bbc0800a20801e6d0b2d04808a08011631020f080aa13fa540040081249100108c802601ddd0005eaadbdc000e0cdb28000c1018000078100002fb3afb0804602b49400147719c404e002ff74032231639800180407280092077d1c006408310df00021c80320932d8002a080040700cdf4801e0198080012080ae710012ac802a75e030008408007cf03d0e8803a545cdc003c08008e101c074804e0b5a400068068990006a0f29f400360805fe700a29080720a3a85d00000c802408133cd0016d4803008018a7002b74803e020c98003a081003300011481f40800f6b00829480961b4f60001c,
  0x4188e4001802e08c00ec08592670001c480040959040044325424000c045a94000a082942b000090804e08007c307326c8018080ff7f000d2c806836794c000a080004f091d40800202eff400c60801c3d0649708034467328019a08002cf22342c81ba1255e0016403258802e608010f301dcf4804a07a588001c080c7fd00804080246227280066080b70500099c805a0435a8002c0801a1701406080a0080019941a42080364bceac001808007c900426c8002100002b4624c08006081d861000154800c043204000a08000ad0577c880ec3a4b10004c08014bd00181880ae08000bf08006a10229150020248d94006c1488d400cc0dcb74001c0478ec003608079f3000378806e08960e90000c480fa0821bcf000108822ab51d3403f633a41801b408000fb01d490800608054a9000f84813408062e90085f4801201a6a8000a220e0c0012,
  0x6f7368006208064c90003a48004080686300419480020800ffb30ef1880c635bfdc002402729c000c0800d7900256c801c08062d70008048038080f04f002174803608004cd35f70880f60802cb7000f2c814408016b50057c480160800065026c28802a081481300251480b60800bc31e71d8800a1d01fc001e4593a8014008002230104d88382080360700075c800c0557040024080103900ba5480802292c4019e08007ed002db88150084294d0000388072080151f00518c8058080078b00486c8030080007f0800083521e5d0006025ab8001e080a76b0057fc80181b2ae4005008cb3ab00002c809c08024f511a85c80180f478c005e7712e80032dbd5ec004608000df0800161026ec901220802383002c44837c080259f01913480125228b800200801025015f88801c080cb29003c60800c0c5598007208053f300d44c801a04915001862e20bc021603e978002e09ddf4004e08005ab0965408006,
  0x82cd5c008a080f8ab0009f8801008007c3003018806801a918000c01db10000a1178dc008a023808000214aff40004085b54010e090b4000140803ebf000878800a84282c001e0802bfd0240788048b407f8006e08007610066948036080079d004870801808055c9000340800408001b14b4d2880080633580064080268f081ba080620cc6505000004806408004c70186cc80063897d8004e0821d5b00063c801e080c6f1002190801e080bd4f00033c80c6080048b1e3d688030062e680002080089f20a184800406402c0008033de400120801ecb000cf88028080007f2b8a68800c28e360000c08025f709a7e8809e0513440106063e4005b80800cb5008b50823c82bbf800181a6c7800460800a974ed9a4808c080018d0e452c8010080008b08001a30277a500140817cf30003ac8076080011b080013d018391001a026194005402965c00340800bdd21384c805a,
  0x800eb900596880d6080089f4192ec80f20802e97012a5881540360f000e401d6b8002a082197d00011480420807b8b000690800e08000e908001851e61c500180802f4d034804813c08001e70474548128040e3401b008016bd00e83c8084080f6ad00020c803a08000656a0260803c080dd3900172880a804f4e8002c08000ef080015d0c38010010021660005a0815ad50012fc80ae08077d5006690815809d7e0007008005270102c081e808090b9000bb080040803055002028800c01eb10005a0804d2700ad1c80500303dc0010080085d004614800c26afcc0042080008303ec4080480800119cb8d10803201adc4004e088be0b0000708034080114700499880320800c41220a9c807601c1280014a7f3b0000a0821b810000e4803e1a0cc000be06b364003e0802c5709dc188468da1e98001c080052f34d1c082fc4bb4680058082bae9000078805a038c340012087611b0000c0807e01c2cc008c,
  0x5364fc00e403d584021c344934000208001c900d2a08040080028d16d16080180dd1f00014081604b002ed8804c0805cdd01ac10805608021f1000c1c80040806d3900041480423cfca800080801127003f38801e03a3e400665af0a0000c08018fd02eb88803402bce000ba575cc40152082707d000458826408012cd02954082080800f5b3529b0802a08002dd2b0b548008315e0c0078189a0c005408068b101a00c803008000f102306c807e08016390011988006084230500045480a0080856d00bae4810e08b8900116bcbcb4000c1b69a4018a0800fb34426c8801e14fb14003e080063d842560800c080177701eb3880c40808d010023408006080c731000264806808001cd00f55c8004c5deac018c0d796400503b4254007008002f9005d0c803208000651db8208054a8ad7800b8091974900001880de080279b03d6bc8098080080f0f167c80661cfaf00054,
  0x8002833b0b6480281ab224016a08129b5000e0082b04d2ce0008a080006b4614e480501bbdc4001608038b70783c0802c5090c8007e08000430517ac805a045088001e08003c700b3ec80820800833649f388032387c14007204cc10003a72579c003208008db09c03880420800c9d01e93480422ad63000243726e800f45ac6600140080023b58d7e0805808000a7036870800608006a303006c80540806d930135cc809608036cd02acf0802004d0f0001c0801c3d000be8805008218e7000148808202c3640006623b980024224be00030081aa530000c08026082f0110000dc802a062f600030080116301694080cc0801b41000f68812c080122b0530f082c28d79bc00c6080008b020f4080061e375c0068080037304c604802230c12000080803a5b004150800a082905d000e4c806601d61001641380c800c0155b58003c080021d0e66908046,
  0x816c43000118801208dfe2f00002c800a08009c704a7c0800c023208007839799800320805fe3008fd480f408003c7057dec800614c760005c0800251d50aa880300938c8001c08306f700009080560880eb500001c80c6039b1800d0290dd8020c080006708000c745662102ee256c7c015c08098cf0011ec80642b11fc00120302a00036089dfa9000024804e08eae030000188002b71d1401983edff40034563db4004e050520007e080016f00fe7c800e080019100a3b8801008004430e35688054207f000008c8ad7000120ccc4c0040095d6df00000c8038021a6c01b4080154930c0e4800608000170c2bc8805408000714544408050350920015c08098870008f881a408f560004601f3140168080010d08002870314c5001e9006d8001a0805437000bfc804c1a25cc015cb925fc0146080472900111880060806b390081f48010082e5b900021c8014,
  0x73e938001e0801df9026efc8138093a2b100003480ba08035bd00a7a88084080c9bf00056080ac0800f3105a73880268fc1640028080075178015c806e080ac450074b081ec697f180058170f88005008306c100050881c0183cd800120800fd10190bc80e66d181800e808c1d7d00007881d6080078b13fa248028287ae400200800827003a4c80520800137c2b998804a0800337014dbc802a080f911002620801201fa44007c0803cc700b124801402bd74001c03375c005406f444001808098b90011dc803208001c9c307b8811817cbf8016808017ff002988802a1f6fbc005c250444006059d8fc05e208327bb000248806408005b300b85080060800b4700b43c804e080042d080051500d3c9001e47e77c002c01b574006001d6a4004608009fd04e768803c08000a303b91080383ecf200046065a3c00780802c0908cf04801e080058f002d4880120428640026,
  0x19449c00e6127c2800ba083d67f00008c818a08000d30222c08032238c9c0018210b14003c4cc04c001858b0ac00520801345001aa080d2080007f080010101db2d00360801bd9010110801806a9e000060c66b401281ce1f4001201d6e001c00800067075120813a08019cf033e2c80402caa14021e0f9b50002a08005cb1719a480283be9a4006c1c37ac002a13f6e000023edcec00a808b6cc008e10e45001ca08000c541cf5c808a080d825001018803a0859ea50000548056080048b01b4a880602953d80028080003535f598805a080398b0006548084093b36d00000c803810505c00640829dd90005c4805c032b7c034c471ce401582ca90400fa080045d062c108018383ac000740800dc9003038801e3f1b3400160800985058e30800e166fb4000406d944002c4e43f40088031d04000e,
  0x1ea14006217a820005408003b3010a9880760800de524bb5c81340805281018f9480100800773bb5c54805a0800065bd05708036080b7cb00093c800e08000c701e50880700803c71019d5880860197ec00060c93d0000601ef1400cc0cca0c00e2080296901213880509828f800340802db50208e08084028248001808010c902422881fa040c4c050404c12400400802a55000624801202839800a808012df002cb880184fc3f800140801b3b0041e0801c131f28002051b5e800c6169c0c005a75000800406ff22800180532380002080014b07939c803a3bab4000600800053080007f06d501003208001a56fab7c818408229c90001bc808a01e78000fc081aaf10013c8809605f0340092081ca7d000638806603500c00a2139aa803820800dbd0717b4804a5299d0005a4e2d7c002808005e7991644801250cbc8002a,
  0x804ffd0007e080ba0800c950158c4807a283078001008002650ce2c8803608000972b99d4806008001f3036e4c8066080dea10005a0806c080015197699880020b5f04003c081564f0008fc8054065aec00720804903001940808201e804027c0800e71014a9c810e060618001a093d309000014804e517f1800640801da710fc50802c6afaf8019608052bb0051e4802c1c531c006a08001b70097208174080bb27000e88803208b22bf00008c8018080021d0a40848006019e3800780fe49801c00bcdd80006309dec002619379000300d39f0008e051dbc001401e13400160e10c00008020750000c09e58c7000008801e19f7ec00120f4108000c0819f8500016080189e2df0001e084495f00016c803c5e636c0040080a58b00ca1484b8080149f00490c80401efabc005608003c700cb20801c0873dfb000048806072f1f80042,
  0x61984000a0800233051408803c0812bbd000390803008046030072f080200801c4b01b6d0808a080157f10548480300804135002b0c802208b66800f653fe4402100808a0b008e1481260800095d6b24080980803e6300e9f08030d3561000420808771000214801e397190027608001a500d36483ae0802ea30011a8801c080ca930088b0804227e16c003c08003d706a2548012080003509d650803c0800a6f030858803c08012bf0011a08122106934000c0685f400242ab8cc00221259e8001e08035ef00a464810a08016a90b0d888096083df5d00026c805a08051cb000988801c0391b0002c11675800b2611c64001801e444000601e1680008080f8f9000698803408013af01a5e0803c01cf98022a0800f7f639bfc804608040b1003768837a080a8c1000d7c8196324d080020118d78000c2d043000041151b8000e081c14001ca8e27400ea,
  0x621ae000983c39d00232080019902dc3c801a023f68001e080a5f700019c80220800097103ed880440803aa5000b9080120dbb2400522e43e8004812a8480008080100f14cb48808408046df0066a0802e05985c002c0800fb3034a3c805a080836f000628814208045a3000534846a0805df10072a0810008000592bb42080a44de3b8001c080c5d70002a080300d41c0001808004e1004ef08008080083f02db00802e08006490d4d9c80020308e0002a08038400d042426c02945305d400080801f8500157480244fd43400220aac88005c053ed000640800bcb8cfc58804e0800083661b6c8006080035f09da40802608006cd05006c804808bf4350000748022d395600176080024106f2bc846c26b6ec009208013571c8248801601c65c0006081174f001c8080025396fc001e0814e75002bc080a8080059f0058d080280800a8b71aba08038080187100e1d0805a,
  0x802beb004958800c08024c50206b080307455b000160801105034a34800831475c006404632c006c0c1c1400260802275010ad8800a0800257b1348c816a08000df051c2082ce9fa3140096402948002a0800283006aa4802008008f537fc54805201d3a00024082579b00025880260c90ec008802825400080857e7500005c84900a15a4009e5c4f700004080074b08fdd8804212693c003205cce0004c3133f8005a09cf9c0032080158f28e67080180800175c1d440800c03ca2800301cffa8002817e7b8002c0f9aa0002e0e47440048243f24006601a9b8007a08404650000ec8028b38d3400ea08004bd03b55080ba01ef6c0104080386f001a9c80f402325c001801c9ec007a0802e07008dc88018138518003c02fc20007c0800edb015dc88044080033d0055a080d6081827100011480ea,
  0x84d581000078802a08008bf03923480d408316e700043c8042080a81d000398800c080009d08002410399d10052080033d036a14804ea0a4f000126232d4009e59557000d608003fb0287ac802631512800180d811800040801b3100d9e080060caa7c00240801ac900d05c801806704400260808351008f308034d354f801080800251064728857804730800220806571000dbc805008030c70026b480160800151199458803c0800599a3f32080e6080042d057eb480543ff4640040080004708000ef18db55001e08054d100d41080664169f400320824c0500070080587fa910001e0801475002784802408004d537ce3c8092087b3bf00009880421d851c0018089145d00002c8100162d44006e352bb8009a0803a670051b480a806159c009c0800b1b00ca5c8090080283f01956c80f808019c70037b4803c055a3c044e11e9f8003c8f2bc0000c0821ea50003788050d1ad880030,
  0xc4bb08004615db840074087631b00004c846e6a7f18004625fdc400bc02c8e4002a7a4fa000340802851002ec8806c24a62000260961fa50000148082080006503bf1080020bbf3c001608000610800083b260210030319f8000020820a410002cc800a025c98001e0802353001c74801a08016d305025880160809521001fec80624adf58006403354000cc2065680270080006d0834a882d60802f0b00228c802c0861115000134806608003050a0bb8806402fa3000fc089af1b000048812c69072000020813847000bec800619b4f00052080023901a27480021bd358000608004cf02dd8480a80821193000cac80060803e65046cc08096080080f03f60480ae080281b0027e880280d0b48000e0942bc007001cc4400440802e39006e84802e47752800320209d40052538e00009e0b987b900000486ae08007c3003a18805e0802b5503036c8012,
  0x8575bf0002d8800c0800d8b14912080060802735008c1480181b79cc003a080055d0a2c30802008018df0157f0801808023ef000d008082c9927c00c2080023b027988801e0bbebb3000004800c2c492c006c08004a96f9c5c800a0934a85000018800230f3bc003a0800a6700ad408056b0757400420801b5500223080540800db70199188052166584024229b840019c6a2c78025a080a72d002a64800c0803ea100d604800a0803c8503f0a88012091c74000808012470628f4801e080631d0007a8801c10fb00004804191001a4080021d1eb748835a24744c00180801223003f3c80080800ad900beb48012873af0000a0a8ce4005008474bb0003c4802a2e93e8002812c8e8008605c104002801a01c001e66e6a0006e5a065c00d8022754001208004d501033081bc0c9c58020e0381fc00140807d3b002c2c80341335e40002,
  0xcfba6c002a08003e5006930802c080035b077dc88042080846100023c800408112eb003eac802ab81898000c025860005a08003a90114fc802608016eb2b2fa0804847cd10001c08001a5025b4880366954fc0006080a5d30001e0802a13ff8c01be09d688100001080a01ac6700018083489d000060806041d120008602243c01ec049d2403ac0807ba1000a448012080170900a68080a20800b650ff23480a4088f26d00011c8034023d0c0018080167500b40c809c080011908003f1018a75001e08bbc8700007880140802e7f00794080040800125014178801a08b960500008c801c236d0c00140c408c900000480420824a430008e080424e631c0028080526101f02c812608003b95b1280802c0a3bb80078080fc65001b68800a08715010000e4802a55a9100008355cc0002a0802ae3002a44801e082eeef00005082f220ec2c032408000f101d6f481c23cd68000a258c2e40002,
  0x5f940001208066cd00bd3c80980810e710004ac80dc27cfe400a4080548f033ddc80ac080307d01188c82580d0494003207490000dcbc356800980807225000818803c08005ab0187a08006112bc400100800a6f029c4c8056bbcbc80034084f5850003608230080814300020080100294600024255768007408034e1040b5080048d71e8001a06da24010802baec00220804165021ea082cc286d18002208013eb002ab48006080046302c058801a08008dd0047a480040807bfd0018fc80600802027000e4c80b40800cfb049b9c80622c3150000601cdec002408000c5080019904f895003a37213800540802e930025e080488795d00078080586f007ce08092db787401ae01ffe0001e08000d306651c80260800d5503cf0880820227ac00500827a5500061c819e907b9803ea08b557f00001c806008003731a903c803608064f9002548801c08015b512bd00801e,
  0x81442500040c80f00e0c6c01967f464000e04df200003c081546d0029f88042080160900268c80de080307902889880185b4588005a08003fb03c044801076659c000e0806e950070d88006bff39c003a31b4c8000c040290002a080069d04df04802a47275800f608517db00003c837e58bc0000240b7c78003c080174101f2c08048080d70b001350804804c1a000060842c3100003c801e080029309c4c8800e66bbe4009c080002908003b31478b500a80801dd7007c9480a0080061f004af481620599100002080356500160480060809185001360807208005cf01829c803c08040a3005e048006080152b039878800c08003a90068208070080006108000fb08acc10042554d6c000802bc240042437618003608005cb01b6048066080003b08001fd06347100d60818bf30010d4810a08000a308000b3036f11002a04d7340070080109d00f11480680801de10165a4836c194054000468325c0006,
  0xd9a4cc003e072fd0000a212304002008139db000cdc80640801079017e2c8044082aa2d0000a4819610000532078a0815e08227c900040480be0800e7101591881a60800a6102d7e480ac08004b103e40c81640843cc70004fc802402908c00420831d000180cc14000d20a8acc00100761c4003c170cdc009038d8c40054c7926c008c01e16400249653b400120817e31000298805208004eb998cf48024093c0f700003c802a0469c80012080002b068e5c802a080007f08000b502bf8100c615aa040020080b30300029c834623f5c800fe255154018401ba5c00b40800d85001ddc8030080062fad06c4800e3e5040004208009fd7a64bc803608035330005b0806c08011d700d83880106c13c8001e08104bd00579c807a0802581000f28803a08005110e4f6c80240509f4007e01d5b0012c08037d5026e0880fe112f640090080fee900014c8018,
  0x448e88001c0800a8b010fb080804325b0003a023d240048080994100369c80182b9cbc004a1d91e8012c0808425002bd0825e083d7f500007c804003a68c00c808026150570ac802e08005cf02d97880780801f510c8688804e01f44c00bc0800833001b948040080013d01e75c8024047e14005008014bd0058fc803a080aa39003b588084080019933d380800e0d0b2c002208017b303cf60801e08005ad003bac80b409c470700000c8020415ba400340806cb3004e3c8012080007108000971d6731001408001c15fde08801c18da700078024960016a0848e7d000064841a058228009a129b7c0032080141b002740801808005b348dc10806a5c487c004e0b35e000020800313856e1c802e080468d031740801e02a2c40020080332f00499481248c80bc0006068b5001a40347880008080048b00f6f8807e08347030000c4812a2ac558000c080078b0d3dd08042,
  0x9d42e00048080004703a7d08108080040f02f10081a4c7f24802760800bfb04047c8290081babd0016ac80460801459001560802c155488001008005d50bb7b8801a0800713035e9480e4019dec00ac0d44cc003219bef0000c08080db000368804ca7d540005c08edee300002880545e432000722b865c008e0801d09010fe0800c02e0f8002608c063700006480660805b6701bdd080767967c401340806c9b0003dc802202e69800020800a2100190c809602fd08003c06701000060a4344005808005f3aaa9fc800608d692d00004881500800da30045d8811a7b58d40048080064100360c81d608004ff007e388130080e3570021a880fe494bcc00e4a9e034010608000a30766f88182080229f00101c802a089e90f000050803c080037306c098803408001750800517013f510020165fb001680800cb934b32080580802d9d01b4b0807e08007cf1394f480f608000650327788050,
  0x2d9e000be080017b0208bc82b408011c51c1edc816608000650dee10824c08005f30444a8806c08044d7001440802c0539180006080050b007acc800c080029573210c804e080007f2ad5f880be080015bc55c44807a1b3ed8014808000c101c668803e01c3cc00b80824b0f0002f48012080051100cd98805a08012cd0156fc80140a3cac000c08001670800199019115007c81e274002a25591800660803b11001d94801a4090880066080b83900a85c84440804d0f0015dc81de1f5c48000e18f724006a228468004a081495f00191c807208015650660208096080321d047b7c8034089aa9900003c803257e9c80184083af8700006080ce056c74006403d224001a03063800720c3d7c002808016550061a4803208012b5006ad08028080009d9fcd2080300803b45046f8080060807cd5000624803c0817eff000f548032081058001e0805da90114ec802a0c4798001e09c2fc0016,
  0x80172700b3d4815c2221c4001c058854002c06d78400120800089080009731c709003408c8f0b0000608006081b217001b6c800c0800a9951cec48020073fc4005e148440003809706a7000010825608009ef0035dc80fc0803745004944801201d3b8002a0813553000324802c01cab40052b173f8001417471003641294f802e8080240b09c0a880484b7bd8004a9583cc004808009c7010004803c080109d000e24800c5f22340066144278003a08030fd05253c80080854c1f0002bc807c0800db7394704802c3f8b3c002a0e63c0005a22d7ec00a0080006d0543e4812608000d30864008008080107b0070f0808a080206500206c800a080055100a758807a01f5d40058080034701fe3c80440e9a7c0006bbde70005408044a501bf88800a8fcea400384134ec00060800935002e18802a1fddc4000608011ab2bb2d8804009d29ab000018808c,
  0x17359c00160d5198007808ac6db0000188012080134f00932480260801c8d07505880040804847000c60802666d5d4003008004fd66db04807030d134024c080011b077c7c81740a6d0400380800623002ccc800608064c70007288012080283d06f344817a7000002d7fcf8c06cbe95b8001e08024d9009584802a0800e4b003598802202fe14000e080763f001138800405db700020080033b0ec8d0801eac48dc01007dc2ec004a080a4750006a0827c0802c69000848800c0824b6b000cb080100800139080075700c811001e6f8a0c0048b73a2c005a03e0d000300809151003b7081e6080009d06294c8036080b26d0003d88014080031d077a508036080458f0023cc80240807d3f000f5c802a080462700093880ac082516500015080ec0800445080059f0088e900461a4c3c0386074fe0005a0c75c4000a0807a7d000258807a08008c3001de4801602c778004e07e8ac003801add4009c,
  0x12183c0026080206903dba0800a08003a10e72dc8008080254302d104817e08001cf080028700bc41006c6cc9d8001202b4c4001407a41c00824ac358008c082887d00020080428ae1bc00c40801337001644801208018ad00e0d0807808003cb554d60801a08051c10002b4809a01c518003c0525000002b8089402be080160703928082fe0937371000024801a0803b23038f5080180451600064080004f08000a3077d19006608001cf078a14800e08004270196f0801e22492c0024080009508001a50fc31500460800355009f60803c43dd48006206358400041de95c0006458af0005a325d940050080f79d0006ac816e08163c90007a08028bc80b0000e08053f5001c54800656b56800287e6588002408003ad0f483080780802abb02b0208054080858700595880d8030e58003008002e3d1e7e8805a97a90400ea6ae7e0038a110ebc000e0800be900cf50801e,
  0x8000fba5280081eca9ceb800e4080059fc5d82080304e8600002e0278dc006c0802a97041e14801403287c00640805107001674811406fbdc001828f05c006e08092470007b8804e08003df00440c800a080062b3adec880b40813c0f0002d080680e92c000d008c33290000608372081e4130001ec801e080008b8bad00800e0801fd300077c8006031dd8001008005d10d5d6880860800a672b9cb4802e080015133ccf082b402c0a8006008026350557d880fa095a2ef00000c80720801871169830811008002570365f08012080032b08005fb00873500060804f87000400800a39ce64005c08002cf255314807c0f0a2c00300cc14400aa035708004872bf48009c0800e873776c0802804b0f00026442db401aa080006108003a10fc9110028080009529f580801e08013ed008b4480620801c990d37808058080011b01a8b080cc02b1b802120c7cac00720802773000cb0824a7f9e840078,
  0x842827000064800a080002b3633f0c03e10b9140114080019908004cf00b5ad0010097ba2d00002480260224e001420802185000e348090100ca40020080092500646480181a704c0042082f29d0002a88048080810d0047f880100825a630009a880787c2be8003e081e40700049c806c08004a3023c3c8066701d6800461b0c24010808000e908002590ad10d016408002773d6d3c801c2d753c000c0804289000384808a028e0003ae080079f032d84835a08020fb0068d08072087ff8b000024802a085a97d000138801408de1eb0000108018081514f0000e0800a0800dbd009a5c802c08045d90073c4801e1ae7c80006080012501a9fc80546c097400a2080519700c5c0811408001a501cc288058080186700f4c880844e6ba0002008939bb00002080304cedc0008e081adef001e9c800c08003292dffcc80f62b1a600068080039701be50803a0801c8d00489c8042da128801dc080083f060da080d6080151f012c0c807a,
  0x803bcb000c84817c3b1d3c00600804bcb007b9480060801345003458800c0807f1300a6a081900417c00008081482b000410800a0803341003cb48012080170f00415880483966d800620800e2702defc81c82fd58404b0081538f002614800a2705a00042082518100012c804408016cf000f34802208051790074708066080005308003d705b74d00180493d400c00801e01036aec800e84d588003a0800d790056948008080ffc70010cc803008084cd0004fc806a48e880009e08013f30023ec800a08324e3000090803e02fd1c0040080031304d1b4802a1b31e0000cd83138003e0804e35000b5c80640802e9300141c801eaa07d8004208006fb01b24c80a2161580010a0862a970000d4800419c98c001408024fb07b104801c0819f6d0000b4803c080048bdb9cb4801815c984002605c750003c0a78a8011e13cf5c00ae080068571c10083da08057a900061c80100847d1900027c8074,
  0x800a7fc52cd4803608013d50057188056084bdd5000164801802833c0046d10160002a1e7b24003c080047f035bd481760f3cf801800ed668012c0224f0003c08245ff0009588064023f700002085969300004c8360080684500cc7c80de0800f4d0036b0800a0876e110000b4801827759c0036080b269001aa080067d979c00300800125381a1480607168d40092080599f010e70815a08757450000b480f81f5754007e080112d000e90806a08003ada9b7bc803002ff04003608036ad04e7b0805a082431900068480201ef3dc0076b796300006033f8400ae08146990005b8806c080ee490011d080b68de414000ad11b1000629fb564009008088610018dc80360d86a001300800e7500a2c0815272bd5c030a08007517d2398804208015370db96c801808eb2400c00800fb30074f4802c08491f90000c4803a0800b6f001ea880da080006d035a34810c,
  0x11c9e8006e092644001c6073140038080c09b0087f4806c0aa60c0250080de83003234803608009ef558240800208021fb044df48012262678005219d73c00020800985009110806c2d78c801c002eb780014082c0d5000130800a0fb22c001e0800a3d6daee080020a88cc003c08003b907356480300493ac001808468fd0000ac80848c7a3c007688afa000200800b9b07ba6080ae080f8b300059c8084080167500edbc8028098094004e0800c95023fd0800c0801aff0025088026080048169a7a48004080a8d70012e4803c0811c23002dfc80fc080e8e50001d4854c035cdc00327230f8008406391000c6131f8c000a21fb1000f0087c6490000f080021f7c5c001215434800a808009a3002ee8804804670800e808013c32328a88098080028700a478800602fb840048a20d7c001e022430000c08207ef0002488022,
  0x210fa8001208001a300a104803e0804bad0064b8806a5bd1240098296b8400fa873930019a08dff40126081690f002d7082d0192230000a080022d07f88480300e2614000c16044c000e080e1c1003488800608015050654a480404ab7dc003e08003b31a68a08016604cd4005a0800241008b8081b603681c00a20802fb30608d080609e3730010e1c2624004a0880e6d000160805a3526ac005208038e3000588836e08001390f87c4803408005ad0f9e1c8018080fc9b002c1c8002080010d19e1f080b4867e7800460800089021264816208641e7000048801a0c7c7c001c080065303cd8c80b42c3c64006e08009890234f8805a080568300037c803608002810096b8802a059144001e080107b0235a8800a0276e40060ceecbc00300803b9b0029dc80b60c6ea8000c080136923444080067a4b5c00dc49095c001e0bd840000c,
  0x8023e30b1f1c80580802a010327fc80f0392634003808018b9000a04801e080dc31000770802848fae002220802bfd00056481ee0800443008a8080424d9a0400160c6690000c080f2bf0002e8800608003a15deae4801e4472d000020800e1769f7848006080d10300022080543d3bb800ee081250500012c82d8081242d000194817828077c005a5bbb88002c097526b000010804008b775d00009080120803c9700378c809e031af000340362b8001e080b903001c5c800253fc48008a02114c00120d1e9000040804643000cd8803e04c1d400a808000fb817f9c820808006490055a4804202c14800b60b3ccc010e0800c618f9f80802a08005ad003f8c80280800a1300204c800c06090c003c06c0e4001277581800060800067b0a0e480180802ddf05d47480740f287c01260c3bf801aa080015108005cb015cdd0114a97c2c00221984380018,
  0x2a41c400320800095553af081960800f1700b6ac823003404c0046163d580014082f93300013080061258f4001207ce8000b806a4d0016e08176f5000b1c80de080055d28039880fc0800ffb007680829436fd68003807e848000a4596e4004a0800209979940804208009f70628dc800c080059f02b2dc801e08072cb013c188046080016708253c8002632348001004d9e8006e01ac5401380769e40004080049d00465c801208016930024c080200800233009500804e0800a7f00b9ec801e080c7750011488100102be8005c080026904a0b081ce0800125080030100ea5d012c028cac00a20805fcf01602880640a1850001e034be400360853b310001f8800e06538400300801a89017aac800a080006708000b563ea4900b406897000200bea30046008007cd006ed080420800be11260fc8006080001f080067f0cffc10062bc5ba400240801d2108e0b4807e65e1c80006,
  0x803cc7002eec80680800133016f0c802ec4398000a8086256d00003080ba6a7ba400de0f780000147ab9a8002a0803457010cc4800a0827fe3000bd08056222034000c08005cf031ccc80727a964802f80800fbb07d5988050084eec900009885b240042c0024080141b0354ac802408152b70024c48012338360001c0d49b800661b0c6c003c239cdc002a080011b545c7080440b47ca50000088016b261c4006c08003a14f7904804402e3c4001e08000530965008040080386f000a8080ae080769f00849c8020080def100161c804e6faa380028080a6bb00c31880020800c2502911c801c08073610026f4807a08006a10881a880300804c1b002c9880a608026ad0028d4821c081e8b300023480bc080122b04e2a480a6081b419000720819206147c006e08166db000320801694323c003e080150b000e98803008193a50001a8803a02d12c002c080048b060424807804eb3c0004,
  0x3ff5ac003008037a30004bc803608a50a7000018801202c5ec006e080303b01a3d8819e01ad94019808002ef6938fc847487c0c400244f38a400960e1c50000408001bb6d57088030047ce8000e0801bd1000b3c80940241d4000602c1d800c80853c210000688016087345f00003c8018025194000e0621500004087abbd000048806003bfb801080805d410005e8810208061910116ac809e08007e1022b388010080047f00dc38802401b3f0003c08448c3000078802063ac88000a08000b501ffd4800608013570065888032080031dca360c80701d847c00500802a6b007a4480540530a4004002ca54006608000a328afa0805c032878005a0857bbd0000d4815a080005320ef8082b20bb884007802e86c00140800ffd0cdcc48048080029500ab0480460807dcb00025880ae08007550bf6dc808a0801b2f001b48803208ac7b1000034800a0800c11002a00802a,
  0x2f1eb0040c26017801d6b68d3c00c40801d1b0088a4808c08014d500242c8076026760001e0802be70bbd34801a0fecf0004e402d0c005873dcdc003e0886880012080121f146eb4807848f5e4004e078778002220313c0006080ac570003a880ea080026932ddbc804e022a88001e05292c001e08128e30012c081080800af10234f080ba5c24ac003e080013d08005bf013b4100a011e500003205a8bc002408038210008ec812c0800185c5639c832e1d56200116080026b0074cc80e401ab6400dc08ff56300002480de0800e75038478800e0800c6d907d0c801c08293410004d480127326c00014020c38007802f3c800049ea72000429a81d4000208042550237e8804e0800e570704cc80fc0820fcf00018481369d9908006608016c30014c4803c8b130400329eeab00022a1abac0042128ef80042,
  0x80a9850019c880840802f830031808008abc430003a1f461c00ecb09f740010080091dbbfb0c80120803df3001da0801e0807c3100b40c80720800d6901c7408014290de800100800eb72f99e8800604a07c000e080157d0542b0804cdc099800f00800a75002bf8800e157ccc00280a979bf00000c801a0804a8f0007d8802201ecfc006008003730108cc8026080121d00f0f8804c0802051000b1083541bda2800200716c80034039c0000920801dc5022a74805e3b00a0000808020e3003d10811a46a98401de431220006e09a33400160801e950860588038080720701cb8880d608044bd0031bc81ca6d934800827b2bbc0080080db1700080c8030080080f10950480220a2b4000380c9a100016080035505274c805a080065501a6d080260808293000734800a486150018808024fb04ba008078080163300aeb0800a0800f29172f14800c080013700c9e4801a,
  0x8149ef0026f48186019e78003808035e7002e5880060d6e740024080425304ee44818a292dd001b80801e0b0554e080ba087beb30000648426052160000a0f4134004e065a90000c0800529006a38800208049730095cc80180806ccb0037ac805245f9c0002a080561502571c8012131028004e080935500096c80aa29af88009a1a5e240182307de00174080095f08cc08807616d694002a081490f000708803008000fb034b18801e08007d3024a5c804808003770625d4804e4be6d0007e08006c501bd74801e093bfe5000018800608004ff06bea4800eac89d00006065504003a08c92990000908056080029300f4048028084cb400120800dcd004890801208a28110000b4808c084d9210001048156adcd2803c6160e4c01aa0808e79012ba880280922cfb00001880625bee44005203c2100006084863700003c80360bee4800545f61f00084,
  0x801e3d002ebc8008119104002804ef5402ae254330024a0a5aec024c0800bcf13b9848012080154100564082a619c344002c1198840048031214002208169e7000228801a080050b0072ac80240805f7b00f71c8022087dfb70000d8801a080079f01deac802a0806421000400800a0800a1f27e15480560d1e40003c0813a990003c880103bd4f800320801cf90d963c80ba019eb0000a0204cc007a081c1ad000298804e08003050bf7ac802a08084050009e8802a47611c011e08013d9083a18824208198f500190c804252fcc0003c0800dbd001d18804c10000174e4710803e080052700448c84380803dc1045f04800a080103d025b90803e1429e4000a080fee900012080140801f39139148804c9843600014080080f3d1f0880520800449385224808c080150b0041848028080282100077480243a84ec00660800f4305bc98801e8923440078080010108003df01971d00e00803b810080ec801c,
  0x3131340012080007f080015102c569000e02d9dc00a808013370017848022080368f000a08804408002f5026540822e080696b00256c803a081ec4700021080500804fa90005b080ac08e00800a2022a6400140800a990d12dc8016625ce0005659081c0004080c83f0004148006080d0330001e0806608004ff0086dc80e629da780016080015dc484748038080017f01e974803a090f9c10000188060081bb8001e080397d003ec480260801d87008450840e0800283013ed4809a08000f108af608018080080f01023080020800841011fbc8004867dbc00240808dd9000294800836a1240016c8cee000840803b71001b18812010a1a801b6080107b2a2d84821e080269b00cad0801e080b6db00071c8052080713300ce70805c14f9180028080b215001a58804e2a56dc0044ba32cc001609ceae5000018801a109de400420800355078ec0804c01c368006811f4c800121528240034,
  0x87f075000088801011f058004408001d300c280803408001eb409728803008007570029e8805008e0e91000038802808004ff00334880de0800aa940af4c802c440d14002e08001e701e7f880026da60c008e07dfb8006e1932bc001e0ae5e0019008006a1046e0080a87fba5000e40800d2100f34883e0b535c8016ecaaa3400a2d77328001e01cad4002809db0c002a0805c6f02b1288014080429d001a0080b4035c9800be0800751002e14800208079cf001498804c08011c52ff5808032092d4c002208085a9000588803221859c002e08632ff0000788002089640300004480423e35700028246cc0000c081141f0008e8804e080a42700035480d208020650021a8801808016cf0133c8802a0801a2d059a3c800e08000c7080033d01a0490036085c321000034820e080aa4d0033c0803e61bcdc042c080d4a50003048082080127102431880420800cbb004dac8018080ca7500177c800c,
  0x80143b007cd080a00812eed00351080240452580006d5f1ec002c0814927000224807654e7d80024144090000208045bb00484480280800be90180248014080122b00887c80f00805e1b0006a4808a0801f75005980809a023724030208002f90227a88048080267b0024e8803a08007f701bbf4801408002e7080051b0056b50046036bd00008242980001ebc825c0058393d440164080dc3f00136c83e40801f0d02eb948004080f341004e24800e26e0a0002208092c3002e8c80743b3dd4001853e8c40006aacea8008808001c9465e28802408003130230a0804e080e017000ccc801e0efb38000248cb140064135b64043a14b26800667369940058083d6e50001d4800c11b3d4003c08008ad00273c8036080cd5700639080c208003d100653c80c40801fb50df89c8140080746b00032c800408003b9044544805c080f01d00028c80040801c99003c548078081e59500105c8092,
  0xa49c4001e0800eb1019cc8804a08001cd00911c82580b7461d000004813e08000c54b9cb880780805a670002f8803c080002f0999d0801c0802593000d088024171030005408005fb020538800e080add10004dc802808002f9004c5c807a082e57f00008880300802acd05790880105d68e8003c0802da1009b70806608002331906a4800e0744e80012080474d030b6c80100800c73003504800c037b54001808033a3061a3480ae08015f701ec00805c26bad802148b7be002280800a610ff8d083c6147c24007a08026ef0077508042080d0a3000e5c801002e14c0014084e5ad0000ac80120981e00010080025704d7c0800e0596240012027b000058638730003605610c00da01dfb0006412e7d8002c0800f4f007ab081e608006857ba73c80c60d8938002a080153d0059248028080011b55b1448008601714000a080157f01acd08096024f24009c0800209006e9484be,
  0x8002090450208282148a5c00ea08016c3010f788022080156b05ff94805402c7fc002a0807c730004f880c8c681b80024080071f00cdf080360801d99034edc80120801e7102f1a080883f0510007e813e1c0042022290002c23bef8015c080c37f0009408064080648d007c0880200b05003000008809c026c0002e624863400120801aa701d970802005f830007012375000440801a35051a5881b0080cd1f000278800a080a6df00587480d8080006d080041b0281f5001e03031800800859c05000088809001bad800660800ceb48271c811845d1dc004e093630004e03ef1c012e1004480094035bb00048297960001a898f24007e0801d41009610801c3b79a800bc27de40003410000254768f883e0080cd800eebebe94005a39f4980026080166900187480a8088c3590000d4802e1da570009208066290011e4801c,
  0xca5880012576574004289e4c000360804df900077c804e148b3800760802e79017fdc800608000e301a34080261c0ce40030080452b01f48c805e081fc150000a880c230c2b4009c080373f01afec80423ef8280180081556f0004a88094086852d0000308048022e60004e141b7c016801f7f4004408005770119a482d414ce5c0114080013332fd84803e0804eb50161e0809424b50801040800035093cb0802a0804483000de4800a085a580030080634f000618803601a994007e080002905a3c080200801fe111200080480800425006d70803008019a3000e50809c3e28880082095b1cd00002480020adcf0000ab5fbe4015e08000a3073a0080120803a5b031d248006082542900017080365d647c002e08002930425288056128284001c0800581015654807408157a500025c81300858cf700009c806e08005db1244008018a08ef002442e8dc80074,
  0x80254b00718c801e08008c300adb0801846be80007e30db2c001802ac0400427375900010db84900080080ca8d001750803642119c000c0aa594005408324a9000274800c080204d00ae748012055c880048083501d0004d8803408010690616b080380800a61003b208028088713d0001508014037418005208019971af3c48194080574d0013ac819e08004811d85a08004080035b0222a88020055318016c245640010409ddd1b000008807008004d5020d78805a01c0d4002a08021e5003f30801e081b0dd0001bc803e0800757ce9948800408027a7000ab080020be334000c028edc0070157cd4001a08000c12e6ee080580b97f000de081ed1900012c80020801cf9004370804e0803173037ec4803c08011a700862480520802335043cc880060b5cbc01fe3206d0049e9fd5e400087d114c0004ad0e5c00441c50d400308e4b9c0006,
  0x84d4cd0000d880540806449007410801201f464005a04d5f8002a0362ac002a024390004408022ed066e788010077688007a0549ac001802584c00068c73c8000c08054eb000800803c1060b8007008003ad027d6880b0080357d002f0880c008009f505040880ba8344b40240060184001e0a7c25f00000880461b0d5c002c08029bf01f244803420eeb4001208b4b800180853f8004e0800a31053cdc81c410e6c4006c0800aab0129448022d565b802ae08001b70819ac808208002092eebb880840802dc500141080f00800665a6be7080663281f403963c50b800240819d59000390806e093a8ab0000348006080387d0009288004080028d03abc0802c080143304d768806c08005cb04cdb0801210f5bc002405115400040801639197d6c802a0800cb901dbc880bc080170f015c50819c0800ed11b4ab882c40801b230649508090080e1310020108002,
  0x6d63c0000a0801e071330bc80080806521018dac806a18a338002608973090000bc801608003776b7030801808001f3075a20801e01fe24007e0800b5d0014e8804408009c70dc8e0801c259158000c5845b00024080ea19004bd8800608055c900045c80b068806c002808030400480a392c005a08064f90023b8811608043b500251c806601c1500034080887b0003a88014083ab85000040806a033e64006208fb280046bb005c003e0800c25003ca083e268f36400ea04d4a8007e47a6b402d6022560003208004d5080061f00341d006c0801619000bb48018080a04f0060bc80660803cf102e9b88058080006b080028d0c27790008957388000408005c925f0e0800808006b9006670800a080b915006f24800608012790a4d90803c10a3e8003808001cf0df808818603d5dc008804851c003e427e50021479a3e801440800bcf00d50082c608001a303f94c81ae,
  0x802329109c6880380800565006428803a033954001808a04270000548042a852e0014a0253a4000e089bf000480804d330012a080dc080029500f3a880380895ff3000028818a24c57c02ca08006d38e5ab08036080037708e71c803c14379c000801999c00f0080254f042c5c801808508f100019480362ae06000840801c270009888046080071300899480320800301016b98801615a4ac00b60829cf50000b0802408105490004d880300800577014f0881ec08001c108002cf0540b100e8080323500150080d28b3fd4001e08020ed0601e080f6468f3c0042b2dbb0000e08122530006c4800408008ef00aca480022ed6080004db1980002c028d08000c0800e710013d0804e22752400300803d2100358480360800025080092f07af39002201b3e400180830c770005c48026080031d4f643880a2172304001c0800ae7009aec811614c54007863d3b040006081245b0000c880b4,
  0x2c876c0012080010f01a45080480cadc0004803eab0002201b6e4012e1533d003b40800fb50a176881b008004c10d3fb880d60801a1709db24802c47964400040f519c0012c55ff8001408012b3020990803601d08c010c72f864001406703c005203d7a000069b9a24006c6422f4013208001c9838ae8801808032f300751880a4059d20000a0802e39006bdc807e081565b00201080d80800061801ae080aa080107b0398bc807808036bb047944805e0806ef3001f2081380800599abeeb0803608004c10086ac80080806f0d000aac805a080623b0013008138080c1bd000fd081f243edf4007e1269d00016080c0b500012c8048080035f08005b300a74d006e08007e10f18b8800a46086c002a080038f4b66f08284089d439000038808e06a7ac004a08003cb235f48802826497800060803b2d0006cc807a0813199002758801c08000f1608f1081ac1a98280010,
  0x1af8f0016c0800355008aa8805c08000470b1760802804cef00030020190004208044230027b480c6080006109d860801e082c07b00011480600808687000c5481d008b76c001c0806023022efc80a20800347398b088008084d78001826c8180120080035b00fbf8806c0884773000050821c0e5358007c080ee670009c0801e0800119080058f00efdd00aa043ab0004008a5ba700003080428ee72c0006069960003c0812dd50002588050080249b0151a8808403eb0000e208001df020f7c803602ac900038083ad110001608024080cc4d0013b8807604fd34022e04c3b0000808091db008bc080d603d17c0014ab23d400060800b0306e4a0807208005930ab50c814808003371c7eec81b03f021c02240cb87c001608007d3054f188002c8c7dc002e08017e90027d880140805c3901009080de318074003408047bf005f4c8036051a80005a048834002c,
  0x121b3c005a0800683197aa8801e08a641d00003c809805d874004c08013430a46ac807808082d500020480244fe0cc007203f9d8006e02a3a401423d5798003030e4d8023a09ab0c00c00853c650000b480480802a01062964805c08019330059b480123bb198001608023ef01d70c808a080022d097668829a08ca5e3000024800e08000ad08db68800604237c002a0804111000938802a0801cb7000f4c802419c124007202309803480800b5d13c718801e080037700eec4804c02fe740020338d94008e08027c5000a9880200800c950099f88040c5d498004801b738000c08009770047a08008080201b08d6d0801e0805abb01e6f480300f25dc0024080534b0011a48012107f7800884df2c801d6080085d83fb24805e0816505000750804e0807a2d000f3c805001f234007008001eb016d3480140a6c4c0012021cc800727246cc014a,
  0x842c90002a08251dd000094803c080095f004cac8046080092300853880440813c21002030803a09a284006e3f1d00009c08004e11d2ef8801001f068002607f85c00d2987e18000407833000020f4e44000a0818bd50000a88030b86cc800240be650008430aea8003cbfc43000080800989af06a0802a0800d8d36c4b48078080353b0015f48072252e080030303ea8006a08013f308e62c803e08003c7506c4882465f051c022e080335b000be081ec0800985004c58820a4c2314003a080008b0372c0801a2f65cc0186080016f5e6300804608001bb0094bc800e31eb78001c18e520003c080003508005290598090018981dc800380802e5b000668800a5bf0a40030081fd8700018c80320801c99031630804608121af0000cc801408000ad025fb48028cf51b40048080089b001b6c803008034af00117c801e7f5c00001e131d54000c,
  0x6cbd88001c080100f000f608008318df001081ac2c00088080175d000e108008080395b05ec6080460800089030f3c801a303e60003a0c279c00661c1be000420801b8300434480a408001cf00eef480f62b9148004808099cd00288880700801949000a08801208738670001bc804208009eb0e82308042084d4f70003b4803c0800ceb008064865c0812c7100091c80782deeb4003a5cbf98000c08182e1000360800c08001e7049d28801807a928005c080127d08ab60805808003d10c15308066100a7c002c9307b4004608000b5a2ec40801e0a5804000608008f90460c88008089122300006880100803a6d060be8804a08005c908e64c802a2e90a0000408001a5008bc8804a08284db0000bc80340c5cc4003c08003b9d3ee4c824e081363f0006b8812005ec2803f46963600030080057705e5c0801802ae100014023db800e20803ed70151a4807201c2c00008,
  0x8145c7000e34806e08c823100007080b808002c5249060802a19925400b40818f550001a4807a2f27b0001287e7a4003c08001b118031c8030212ccc004022175403ea080006b03a1a0808a5b4ebc024c0800017120534801e3735480020062e880012080512500035c801808043e1000b3c80120801b6507a2008078080b8850027d080c00c8ef0003c1628680028020f88005408009e30031208006080022305078480323e4790001e080052f02c82480720801271125690803629cabc00ca02b1d001a008000712c939080180b45200024080060d009da88018809728005e286944000e6e0930001cba718800ae8b3fec001e0800a6709f000800ea823bc011208084910024c0802a06b70c0272088f9d10000c8847208042e3010f5c80366f859800300801777038388802608002410097b48066a61bc0001e6e986c0036,
  0x854ae100003080380801a3500d0a0804608009eb04ee04801a2800005753c2080660e1efc00a248c530005a0800ef90723dc8040081dcad00039c801a0801b8303c218802e080035b0210fc804408021a1143554818a080013901641080380801ab10290c081e40800eed0067c8823a53d27c002a198690003c080228500c1f8802c09a5a0001e028e2c001853d664033c0868ccb00017c80161013d0005c080170911d7b880300733a801060eb04400360231c0001a080eee1002ee4801c1cfa04000c09906c0024082711f0000b4801408a584009001e46c005a0800bc300335880be08001d3080059500a9a50026080023304eeb08070080002b08002a52d723100e608008e966c16c806c080032b08006b90096ed031c080041b0bc84481a014445400c40800bf50014648120080040706087c811405400c00140368a4003c080065b0ba82c80060ad4f800b81a90b8000e08043e700533c8010,
  0x80112d012e44803c1f20d40028080018d01a5a4806e083ba73000050801c55c9c8041c0801bd7003020801c0806209010878801a04d12c00120800fa304b970803408000fb0800133010969001a2f45a4001201cbd000060801565013624801298066000940305e800360dd724001e0801e2b006990802608000670aa2ac812c080087107b52c80c004cab402fe020490003002ce5000140807c190146c880400803b59018438801408009050d57408012080009d04de54805201d38800de0492e40152080c953002a98802408eaa27000010828203abc401de0622b00024089e69f0000a8800e080458f00047c802e07a97000180800119080013306d6e1000e0802ff9033f94807e083f79900003880460801a6b001a948072080110500784880241448100014235c780024261e60004c08001a32230f8808c0800cb936e4d081920801d35027b5480cac64a88001a08001bb3c0e24803a,
  0x803469001278800c43530000261d42540006865fa800300a0c2df000008801c080002f0800083192f310020080ae8b00097080481244c000061a262400ac0809151000f6c800c03d884000e02f93800220800f6b0e67848096851928007a1b2aac0366080067f00f2d88004080018501587080600801ee30129f080a49cc088007808003f500443880840800d8137433080580800071080011b01fd41000c0cc948000e3e56e4039622bf2000580800133080019905db1100262a3034002a08014b1034c10801c080222510dc58805c0816c6700046080344d1a68001e0800e8f668e14805a080010d0476e880243f6180002a080690100ea24801208001df1168f8803c02a8d0007e0801b370008f4804e0800b2902698881162db89c02080800ad926028c803008017f30046d4811404845c00420898beb0000f080b40807967000e88801808001370588a880501b890800180b39c8002a,
  0x812e870001e080140806065000488801c080178d0b2f80802408007cf012e2880542437b00002666b7400400276cc0006080014b021c008008d5f95000840d6cb8011a080727100040c81062ffcb80090ae51a8002a0800655278904800205bb100042080060d1bf3bc80240808821000cd480a808224a10003f481d444b024001e1800007ad1d30c05a0801f9900f44c800a040038017008006a100a498804c0860a6f000030805a08205ed00015c801422934c0076118098001e4a91840060080159111e0ec800e080cb71007910803c0a9586b000008806a0531e400200a15d79000014836a080f3770008d08038080023b01b440801c03145800060803d85001bcc80080e314c002a0800a8b045398803a0307a401dc0801e3d021be4801608001fd080041b01b6c1002604849c00e24312b000ae080a32b00081c81c202d45000d408000a308000c10439b900a0080040745eef880a8,
  0x8047290224a08018313f5000020801dd7002a34802865420400240804609000a14801e0813a03002e6881260805c330078e48132110d78000c0b02b000625a94ac0028080056500b964800e3e49200030080082901ac808012080041b0bf464805a02b2c800480212f8002a33923c001e0a019800580808ce3000a68810232ab7c033c080496d013dc481ec05d0fc002a0808e79000630809808431b3000400801805351000065b8bbc005a059d1000365183a4001ed7e41800220800859098fc4815e08001c90800565017b59000607af3c00180800f670010ac801c08009f789d47481d6667538000c042e30000c0483e8003a08018b90091d4802a3434d0002408002e7057648801208051e300032480321610800006080042501bbb4801008000d308003fd01a43d01a608000d308000f1299b29004c2a04b001be1086d405920800c3100b6d08078,
  0x15c5c4000819ef74001608c4285000018807408011ef03eb60800a72873c002c0a2f6400120299f0009608117df0006048046025878013a06cd1c025808044f90085b48526081fcd30004c88020082827d00014880cc0800b1b16a29080160833ecb00074480361789680006080080f0aa9c480443e9ccc00189a7b64001208000ad043f30803c08046d5002198801c0802e0d003f60802408010fd15f7c880068fd75c00960800edb06b760802a083082d000444800c081b1c001e08003470111a880060912a7700003c80081736740018816c740058080002f62613c806c0800d1f008de4800e0868f6b000098806a0a317c001ea8aab800501accd800a63052a40026286f0005108f1160005e33aa64002a0eb2f0005008009eb0048b0804639b9dc000611c448000e2feef400400800455007b24802c10b9bc00e2,
  0x800e87040a40806c0801d09003738805c9a68d000dc082136b0001f8806c0803d0d00132081dc02714800100801ff302149881703259580208063078016e0802e33000804805c019dfc0052080065b552a20803e2e65a4004e0234c80012080060d0029a4800a143f7000c8081285d000140801ea78c9401660be3380006041304004e053af0003008000b315a1d0800209299c00429aef28003408001f7007440801e0802f4d001be48044d1614400ae4a8d20003a38000039fb5b4802a080015b14839880080800773458af8800c0a1740300001082c2081c8610000e483fc0864da1000114806ea91b48004c080062302c6408252067c2c00385b276c009008006a3085514803608000bf0800107035361001c0800cc701d538802a9706a4001a0804337000ce0800c080011b08001b1018bc900be08c40d300003c800202201800520340a4001ebfec980012,
  0x11b764013a080c253000298800a08006b900d194801a0804de100037080127fec1400180800281413e3c80420b68be500000880c405f4f000741236580040aa5038000e860ef400a6080029304aac0813208002ab0b66ac82120808eeb0005c880820803979040ca4802c080152b008d948040029274002a0812fe900016880c60805df100303c813a821758000608016d3025154800c0800191049da4817e0800067101b388048080015108002cf017479001808006cd21e68880320800b93004a14800608074fb00a3b880d808006ad991768806c08007370487d0800a080645d0064a48284026d1c01aa21464000480223d0000a08003b9a538f4801809dd7c00720809505001b78800608098f5000cfc804e080374500e8e080081a94b0003608008cb01ed4c807208071ef000800804c08057ef0191e8807802ae2800243844b000140a7a5800223a8a1401ac0368cc000c0813451000124800a,
  0x801505005d3c802c0887f3d00001c800a0801cf30e1480804a08017ff0016348006080619d0026608034080112d0c28f880a20805c7502be54801202be30007a2f2e74010208007cf0747e8805408002a55c3ad0805804ee4000080808d41000af0800c92f5d800fa08021e90480fc827c0800823741ec481da0801fb50e2728809c0800841004bc08098080492b0115d0800cd1d668000c08081190002608136583b84019402950c008466af1c000c1f68ec004811b514001e093820004c45b89800da211624000c0aefec00344611840032c47fb0001cb1cdf80030098da801aa0996409000024831e0811eed0002e8815c0801c1300159080c8861dc000a00800617018600801202cff4002a08133c7000f78802c1deb7000185d0d00002e0818e4b00255c806208073c1013720800601f33c004208004fd003470804c17d0180186,
  0x20032800120806a910003b480360c6e2800025d8c740004080041b01d0948050080188500b7f480961a23d000b8080127900cf6081ca1fbc740120282d0402a0029504028c069864005c0367fc0004040464009c08075250061d4801e08000e902fe808042081518d00021c800e0fff20004e0804e3503aa74807008052eb0006b480140d56dc005408e5ca50000348070080005903bde48008916e4c007e08001510282c8800a03b88c001e0800239050358801e080178d006c3c809c081d9b3001af480120811a1300084080740802cb3019868800a766b9c00560800b29031a388180080070900f8a88030080970f0028b88058027fd8001808003ad0248e880680808f15000458806a08007f70c1e54804a026fe0065a94b53c00109fe6c4003002f0c40084080172302367c80480808a5f00af74810a088dc000280804dcf01d0d08024080393d00b778801e,
  0x8038ff00201c809e08082c7000580800a02c0f4000e0800511863930816e8dd324013808000c501ed34803008002a507407480f00801e71006e8480400b9c640030080010d08001e7024a2d003c09db840054087e04001e086da8900010880440801505006b0080120804789015d4c800408005d108916c808643a1c8005e08001cf97815c80660800e3b0432c0805a834abc008608db6c1000080839c0801e3d01d648800a0802443002a548006082d9190001088014581900002201ce0c007e08006110081c0801a07964c000a080b69f0011e88072080474d0027b4813a8874e000660802bf300c2b48022075570007e05ad2c00240802fc30040ec801e081381f00177080c608001a31c119c80060f553800600803ae10007088044080f5db00047080a217ffd40112080064d028458804e08015c5006654801e4826d00096969c0c005c1bc7c4001022365c00181339d40042,
  0x1f7bc8003c084a8550000308062080e3d1000a0c803c081f2fb000fa48052404a9000064a69c4006e1dfa3800d0080062b50023880200975a2900002882f2080051b02724c82d6080015b02e8d8803c0a7b20004e0801bc500b2a48014081d7bb00174480426d61f8002e084d14012c610c7400840978ed300000c80080caf1c00120c4118004608049df01751481760800e2f0a72f08078080033d004b80800c048a2800b872b838001a0800833001d0c802e08001b17dc238800e0322c40022080582d023238802c4af1b001d808000f10cd80080900800281024420801a0219ac004e08002ef29dc10803008fc617000050800c0800425532318802e437f6400200803055089ecc8070080048b0186e4800201f868004008078590025688002c0b69c04301a91240006c41e38020008015290016a880d20812eed00242c80120f3860001011d5400042,
  0x85781d00017c800c082b189000074821008051a100538480702107d4003222cf700058080004908000c5033cc100324a10dc00160fbf10004e108a74004a08005292498008024086a02d000208800416d850002c0825add000358853811e99800a808005a70038888042080193100e034803e08015d70124a8802a0606c401542256fc0042080068501a598806833df78000c0800283009410805ed97334011a0802d6507e5408030080260f0029a08036086e97d000024808c0804eb30011b4800ac64998006e0800905002384804e080059950a230804618d29c000e1f5db800d0021df8006e141e0c016e080899b00049083ea0804ecd01abe4800401f6ec0072026550000e080058100c9c48030577ed400721b4fd002380800ce302c940806208004c1036754802a6c6ed8000a101c04001e022a58000c0800b9900abc0801e1a6304001e,
  0x8001cd0109d4c01e08002e7006f608050764500005e01a19c005c9c721c0040207864000e082e3cd000070801208bd4af0000148040052e6c003c0801d09024264800e26dd180310080142f00319880e40804b430008708168c7830002fc081470500125881b4080004f0f9060800e08002690355c4803610a6380018032288000c08005a76b339080060401140012081c60f000b60802a08003f13e22f480220800a31106128807e0806511000654805002a88c005230000034c2038802606e30c000a082ebdd000078803e01fc3c00101b3864006e25a570001e09053c000c763e8c003a08055c901717880ce080ed3d0005bc834c08002f506a40480ae170bf8011436603000e008021d70052f0804e01a4dc000a08001c105eb0080260807b5f00c1c48048080010701d2cc8036086622300017880dc08002a5007200804a0803b2d00676c80282f8fbc0098,
  0x80017b027cfc80ba0800515c68d3080560800043080008307aecd000c0807361006c64800a4186980074080011b1fedd0803c08189050000e88048169ce8000a29d024001808001151761e4803201fb2000460800a6300392480061083a80014080726700032080dc10000430aba68803c080b6870069f0800e080f0770015d480d80801c4500305c8078cd35ac01ae11acd8035a094901b00000c81bc2f6a5400200803e05002f0c803608047a5027ac08034081863d00025880440539f000540f1dc8003a08210050008ac8162019fb0008a01d2ec0026027fb0001c08021a100091880680800f95006a58816608182c50028148012080065500ee38806808060110185c88030085324f0000c8803c27b7d0001803eb400024822b98014a08062650002bc81c206e5a0021c33132800820800da300954c8018080972b009804805608005f302fc38801601ad54003803cc2c0028,
  0x80e77f006d60800aa3c35c0018a7282400060683d00012071cac00ea0802615002b08800c08920870000c0800e035b7c00820800bb700ba60806806bff0004664d40c00780803991001c8c83de09090ed00004882be0807b4f001a4c80084682bc0028080003b05406c804e0e6fa0023008011fb163b40801c0806c67001b18806e706a8c00060815f350002e08042084432100017c80360800af36a4ad08022080543700066c800c39c9840020081dc89000694803a0800c6105b4a0800eb8628c000409847a700000c802013225c008e081ed3f00012080261b001c004e08038ff004f28800a16026c000e0804b1f0051c8800c021fd0001808199ff000d40802e08083e9000444817c20b04c027002173400d2080063d0826d8802e0800cbb4a322c806005b644004876db5c001e080011511d480801e089518b00006c816e0800eed04114882700948480042,
  0x269e4000a2e28b80096080038b07407c800c0313a4001e1fd3b80024093270005c24e488014808000c10800107015409006e0804e3d00160c8196080227500fcc0840408000c10443a880160766a4001414272c002e0623b8008c0800607126a1080d00800e6b04e4b0803208003c700f93480c408013d500b4548044080025f0e22c480282ba93400800e03bc002801ff2c001eb56f8000300df6e0002a43fb840080084092700005c801613aa6000a4598928001e247984004c34f38c00542643540032089cb630000e883c02492c801c8080033b040088812c19e97000de149ef4001008005b3003b7c80b408291370005c4803e080006d033a90800408004eb0a54f8800eaa656400d2082f4d70001788082080028701f014803c38277c00660800281080055d008ac1000e4076cc0036080124709491880040804ab100c8108008,
  0x80090520949c80061a5b0000600814bb70003c0800808042dd000dd080520807d03007a1c81342ec39403a67469e8000c01c740010a723d64013e080024100a0908088080010f0275a0806206a73c001e08004551ec460803a08025e10056f4812c0800ef94a98a4822a3218000028616470001a08001c90800409007e2d001c09b45400060803707005478801a080f2b100350c8018082d5c500095c802e08000b50800161205699004410feb000820804b49024e3480240bebb400262c9648000a0803e110287f480620801115002a8082beaa133400760802b7b01a2988008d646a8009a083410500009c8062080bee50090b08064147cd8008a08001c9155e4480b0092406d00002c81f2080047f080083300377100580806a7b0003c0801808007790054f0803008007db00ca50800208000bf095b6c80e401b26c024607d6f80024023b90001672bcc400140800f53002bf480a608011a70034b08002,
  0x86cf7d00012c801806477c00542036c40108082e7710000e4803c150f0c0012080008b0d002081860364d4023a0800af30076208002080094f0059e4802e61b9000014080763d000478802e04b9b4008a0818721000dc8800201bb3c04aa08009d9096f1080220832f2f0000cc80247bc11400420b5b000072080386f00348c8018080974900473480143e3c2c00600ba7d6d000004800a01f6b0002c052c58007e08000df08003df01711500480803fad002a9481720806f5300061880fe057e2401da37037800f60a9a14015a080289f026c2880bc2853a0007008001bb080024b02238100140803161016be880162b37f4006c0800a8100378c817a534360002008017230047e0802823cdf00030029d90008608011590057a480886748a4007a080003d08001a381c861000a029cac000e0804465012b90800424e4a800d208021c70157748024081d86100036c8018,
  0x829201000374800608002411325e080041e2d48005002c6f800040800fd90c2430803605295c001205532000141925f80004080708700d350803c0e4d08004e080013957bc948044080215f1208cc80780802b1300986c800a36ef700048080029507944080600c7800000e02c93c004c1d1804003608043f900102080a8080e557000870822ece7654002c2061d4000a0803c97003d08801208a7b8d0000b4803e08020ed00aaa8801c080052700cd50810408003b306c2c8800a080cb7100189c802a02e9800026238264003c03ad2c002201d868003808cf3d900002882104b2ea8014e85de5c0038080201b002f2480d6091fcdb00003080141323f801b6080018d0327bc822809aebc00122a87f800c00803ba700063880420819ff700014c803406ef64000208055e7002338810208567cd0000dc800408048f700917480180803e2900de0c800c,
  0xf40b401ec080176312668c864e01ea600036083d5fb00016c80343a54bc0014061e2c001208004271ef580805e01ee1c0038cc5944009a0800fa70011a0802a081de870006fc804e08000b501cb90803c080181308fec8802a93decc001a0801e4d026cf080280801565030a20801e08005ab03456c805a01a8b0005a1d766c002a08a863b0000188020080116f019fd8803a08022b711433c80120fa5f000b40c66d800a8486dc8000e0c142c000a081bae50011b8801208041ab04aed480860ac7aa300000880721e0d54003c08032ad02732c80a008004a9cd803c802c1f02f4001e817cb80006661e8c00520660a8044c08006fd010b80801c08107a5002da885249d6000001e080037302902480060800949034238804e5331d4002a6e74b8000408000612d78c0801806d050000e081d285000284801c0800013201354805a9a1b68000e,
  0x80e017005a8c8016082b8d90003f0800212e54c002893fcfc00b408001cf00cb04815203a450003c7d91580030088c7c500002880c608008590e8a2c801e27b8d0000417d498004e08009c7294b048030080f2bd00045c800c057f6c000e08cfd800400800053080028306649900060b70e4009e08e99bd00001081c00800a7f0078f0802a081a93f0018b4848e0d00600268057f9000720806e45003c6c80360800ef92820008024080925700a1e8809636aadc000e08006df016ff080961cf7cc0042080e375000ac0800c19ed58000c080926b000250801e0800ad9001eec800a08013c30024c0812205c414002462f68c000a080f9710007e080500b710000060800565004354804e7c511800160810187002ebc801e08003fb2797b080380803c29004d8080660813b890008bc806a450c600014080326f000ad880480811d4d0002f88058051bb8000c08009ad292b608026,
  0x1b3e0003a6080c96b002304801eb433a800060edd2c0092080146b0083688036086d4950001dc8006080015d375d70804604bd5c00120800b654d0e208020080151100d6608012184f7c00f40807f630031bc81a6b429f802ac0801db3015f70802a0808e75001054800a0800617009c18802a020ed400628b169000042ec1b8000603168c0036081156f0028b08042080016108007b501037501446d39740030081bfa100009c80780803b2d003b94800c20805c00184b1584000c01efb4011a08002f5029dc0808a080429d001914815808004cf11dbb4800608036e3004e70806c49857800280801ec1001bd8805c0815daf000550803c081396f00048880464d010c000e023b1000180825939000f4080a60803be300a9d480f8038e540124079224013208014bd03fd68831a0806c5f002114819e08000a72868e8805e080136d001a4c800608026c300702080ea08000a71e88748008,
  0x80422300063c801808004b100575480321827f8000c080033b0efbf080b20f85bc0002025aa8003402dcc0003008000fb08001cd05082100360800137022644803c0802ce3000d8c802caf2bb400607d2a74003a0800dab04b150805015109000580695a0002a0801855005d3c82060800ae7214e4081cc085024f000078806c0801c5502fd30801808263cb000060802a20d1140032080166d0040b8801e0841ac70000ec802202704800840b63a0011608038c9002bb480ac0801867001644809e080038b00b06082340800a8b00dc48814808003350bd678805a0805efd000d5c806e081394f0000c880480817a350009c880a64fd5140014087b5170000ec8028080124730e1b4801a66cad002046d4098019253435c002e08009e30288a8801e0801645002f7c80061c6d40002c0802b550010488034100000b080002f52e18100aa080346300053c804021f744005a0800b57a4e87880f00805d67000468808c,
  0x62a04004c0802ecd0006cc80184f0674008a08cc03b0000188024090cc0004208027c5000f6c809c081e955000a8c8048080016703501c800c0800b2339c23480240800191d21a7c80143881b4000a09a8a80030084c5290003a8800c0800449104fa0800c08269410007388002087745b000034804e080aa3b00cc588034049bc00026080b69f00511c8088037ac400b60dda68030602684c0478138a74003e0816f7f001400808e41c034007e0eba88003c4376d0002a080028700e04c80e6080181300e33080460800241072b64802c0800b03001bec801808001c905dac480041d913c009890c24400120801a6b000ce080963df0fc000a050ee00006081580500027c800208022a3000cd080ac08066b500d06881a6080110500cc1482ee0802b4b00cfb0801204b5e400160e4540003608003f101a58c8060080c38500039c809208000830d68d084427941540018,
  0x80258d001d6c80d8080492b000634806a049d40000c05416800440800685649a60803a0a32cc00380a621c019839a5dc003c08008e903e71485b2021250003605024c00420373c00004175cf8001e0816d350003248036080397d072870802a080085d2c0fc4804e08015831516e0801eab5034001e01e738001a08204eb0006ac809038489c000a20dfc0002a1b105c002c0808a4f006fdc8096020348001c019c5000920828d8d0000d4802808000fb029e44802a07a5f8002cb15270004c0845811000258801e14132400140800fad03532c812c0800f4300157c8004080024b00636c800e080dc9d0001888042021cc4000a0800239008b8080249e275803380a445c500000885b808c31800060800a990e3344802253c328004214a71400180802615000d44800e088dbc500008880068d84ec00180244f4000c,
  0x8308a700006080620931ac001c1d868c0006080c24d000af8808601f5d400e804df1c00620338f8037613edbc0006081268f0012c0805c080a46900029880660800607003074803008148fd00263c804c053ed4002c034ffc007608081b300ca8080f2112304005808001a3080059f01d04d002c080118d004bc48010067b24001e080062308008e9002c89005008000650c9ec880344769100006082c32f00041480060f0a6800240801d7511d87080080800161aff840809c08005b3047458815008030a300494882da0804e3700030c844c080b3f900080c801cb3c5bc00242f46840030038f1c003c8f5f14001a149950001e3cd6ac002a08001b712ef80800c1b3a58000c08013ff1044d0807e954e6c0046080018d039918805417e5600012083d36700005480060800463039f9080d2080660101401c8068080e753006bcc801c0804f6d00038480120d1760006e,
  0x8029f30398a8855e082de7500014c80400954b4001a080351d036a4880420800f7f00e294800a08004cd82c2f0801815b0a0002a080234503438c803ed241b0001c08005fb019fc8802c0e1ec000902ea060001e08028210023448010080683f00063c801e08013810012a8805008074e7001078801c0fe9d000120d2654003c0804553005424806807a1ec00580800a8b006b7c8032080188502c1d086d208000e3080017501c25d000a0719880018080083f002ef88012080135d0323ac803262b9c000220808be10078fc800e0869ec500022080040242b80050588da8002a01cfcc000403146400500a761400040a8454900000c801452ad4c00460aa40000120800e091856dc800c08000490e628c806625d1d8001a1512c400ac080a5e9000e04818ed8d15002b00815faf0003f0805002a0b000100286b0003c362ad800600800119655248800c,
  0x8033f1001f508080080144d0032f080c00801ba70058d080521786ec001a1bee78007805d778001e087e56f000104800c06ef54009608001cd013b38803008009ad0c4fb880de080020b2216fc805208001071c8e8880420800bf52c5ca4801e08130e1000348803e080221b082bdc805808f19c0054039024001860a9bc000c080060712f4bc803008007c331668c81f80800305024024826c0817b8700052483ca08027e301965080020800c0b05f89c80040800515602ff480180801d53001fec808a055e600008be3c70004c88d1480038080060d0f57588054050120001c153e28003e08051350235ac807608005cf7bdbc0809c03bdd800c233bee4004e273b48003c049f700028080044300a320803c22b4380012080079d025d4c800c05b02c0062080030100981880280800b9b0b410880320a1e34002e08000d3080023303a339004416f6f0016014ad50017c,
  0x8005d533249480780815cb50003ac80780904ff3000014806cae2294018c0801aab00598480060800a7f0058488004080092f02dae0806c13fff801e86c3c98002a08001330b56ac8280080159b02bd6480201cb914002e1e7e18004ab77fe4004009274f300000c800c0801733002d3c80ae08003a900e340801808004e1011c7081ce456e4c00e608089db00c0f8805458000028dcec0c13605ff1c013408000df080040f024f4d002416ea1c000a336270003e080022305be648012047e1001b00807e350019f08094080ecbf00028880141e4b8000be0809b2700027c801408003550379e480e2165d0801080815ba1000558807e0803e7701c6a4801a080add10002f8803408021730010b0804e0b061c000e0805a95018e78804c05bfe0001e085dff50001a4802a1eb49000aa08029c301d02c82100321a40378080123100be7c81120800283080028d020539000808517990001b8801608006fb003d5c801e,
  0x81370f00108c80840411e401ee08003f508009e3003801053e08007d3426e7c8002450e80000a0a467c001e0802ddf0126f08030080089f004650812208001af008714810201e2d800060809d2d0036bc805a08265cd0001288006080021d00cc4c801608008bf0033f0800c0801ab1098598807e98c8bc00021c6dd8004208133bb000bec800408a114001e1652d00008080067f021160805808004c70037b080727af064000c08039a700e094801a5df3400040080f7eb0006c08080031040002e08015c10080048078964bcc04ec2e9ecc020a0323e80072099abc0108275094003e37c378005e21824400500197d400401d2ac4004a080029500ce08802a7b27ec005a659c60001008000613714008050080047f0245e08030063d00001813f630001c0802d9d001ba880122a228c004a080094f001c60801c08028610023288032,
  0x803437010970806608001850903bc800c59113c007608004070486c0802a0800199012dd4809630b1c000083a40300058855000001e10000590689f4807a080b249000190800a080079d004164801e08001cf03e580804808275450002708170183490002aaf836400061a87b0001608249d3000a8c803e092218000626520400220c42a80008201f98001e0812f830009ec8030080024b1da004806608000f10eca408118080577d000ff0806e851b3c04a8082cb0100069c80380d4614000a0fcf60004a2ecf9c0192080a6bb0003c88060093418b0000288198082d6b9000a58801601c50c000c07959c004802994c004a080076d7e81708004080457f009258807e080017f07e1a480180800503011a5480b60810979005150801e080177b000ea4800418b46c0018080307d02ad44807482555400360823053000ab88034088c80001ea962240030,
  0x1843ac0010080c59f0020c4802c6d976c000a08000e50427688020146878004ecd714c000cd54ebc0006080022d00d22880840800e7d01f030808e0801229003054803208004e1002e30807e083c167000064804608000e30e46d88014b71d80010208582c700003480101674cc00262a80b0006085bad000c4080006b03bc2880ea0fd17c04e802fd7c002408009ef08dbe4802a08006bb002728801c04f2900066027474003808069970004dc801608005d50780788014080aa5700ab40800ab12b14001e0800e2707cdd0802c08001013f67288024080009508003b901bad1008e0800cf7060684807aa9ffc000420801025004ed4803c2a78440012080263b0c2da0803408001370800233020d79001211756400600802e03002d6c801a0818a4f0006e08066055394007e0800b9900b7f882500d54f800500893043000118801e080026b700e7c8136028b9002160311ac031a,
  0x8da2f1000054802008007e10deb0c800a031380002c0803fad006d48801808175910009b8807c08018b910020080d8055290000208a8a40022af2e8800960808ce900069c807807f7f40006080006108002b30292210020046e20004808000a301de9080360800f5b00257c80345529540012080033b6164b88090080134900fb58805a0800133080016f024e95030e045818021c1d7d70000408004ff180528802a080d2fd0005dc800c022d7c002608012530104f080160834033000174802a080900d00051080a80803119000de0800208012af06785c800a9032580062086b6c001202c7e000400971a00068048b30000a080021d09750c80c80800f0702212480a009b55c00200818d5b00049c801c26da1400fc080375d042fcc806e08001390136a0805e3b23d4009008047cb010ac4820408468cd000114819e080033700e0408006080181d0754ec8428080b2630001648016080026908003a1026779007a,
  0x8fc9c0076080028394509080aa080042d0fbddc8070080033d011b8c840a08011d11ca43881d20d9c14000ea94e8800343d3b00001e17ea1c00860801003010948804e021a7c005808063eb00029480120588d8001e09d794900000c807a0368a80030022b0800460804db300c5ac8006080152901cc20805408027c5001b78801408006cd2870f080461c2ef40002043940001e0800b2d00c7c4801c080005304362c8036080015108005270296a1005601be8c003608015250f051880c408000950ae6c080140800397055ec880169d3794000c080442900090c810e080085902e1e8808a0800167014514806208005adb33ce08048080012501699080580800557006a20808c043538007804ed58018024c928007e08011a5001e44862201d988000e080649f000b2480066ba9d0001608001cf0800313047695001e0805bc90016f8800e0800277013684807627b7c0000c080109301e22880ea,
  0x8000111a29b0804a089c2b700005c8070080058f4976dc801e0800425007ce080241fe07800365dea840030080051501d214800608b5c0007e041bbc0018302544003260aa50000a08130b70006248090081503d0005948014080e9330018dc804c0800e4b034c2c800c15d34400020817cf30009e0803a0800bb704fac48096080110b001e0081ca080ed4100091c84320806e8100150880a6080139d000d74800c080055d1c884c80900a9d4c900000c80420800137024900800c027c4800c60800043080bec80800d175c001810a1ac001c0b5dc4001808008cb0fcf54803074562c0030080c7ff002d3c80c008001f70bf274800c044d0c00ba043f08008c080258d0028a080343a0c380056080118d0eff2c801852d684004e080011b118f0080640e67a8005402cfd000123dbd5c005a0ffd38002038e108003c080004f042a0080a0100002b0ffe408032,
  0x81213f001df8802e045a44006e2bb46000b40716180028055248002c08033fd0004d08028271980006293358c00be08048f70003c08032080010d0c39c4803a08001d30f22088060080481300d938843831159803d8081f859000108802003315800780b15f8000c034f400066040f3c00120d901000640636d80062080152919eb14801c22599c000e08378670001708058080074b2277c08050080034724b4e08046080707900693c802c08010af1acef4800a08009f50148688014080033d34ae0080d605061c00142f831c00221178e80014088d90b000040803c082fb0f0002d880060803335005504807e08016ed024ec08024080087100b0188022d86744001a04ad8000c00801393001c0081ec4b7da80330080007f4ed1a8822e06bd44007e08008e1017dd0806a0619a4004a0802ff9002ee8801008000473fdba880680801a6910ed888004,
  0x8006d33a1304809208002a1269008809608e6fc001c0866f5f00002484100a17740006080048b2040c880220804f6300536480540800c9500d6a480620803623006748811a2ad6dc01380801d7b0051ac8168041224000a041bb000180f2dc0006612d89c001e0803d970005288086080031300d84c80a0055fec010a02f468000a0a7a6c006c09652e1000024808c030cbc0046080273700d3088024080006508a300801a080040f03ee0480180dbcc40010080048b00c68480180801051005cc4805a050bf800245248b0009e080863f011f8c80ac0800851001fa4847c080f82700023c80340215340048d24a9400260802a830890808012080061100df4c8066329e70007008021dd00e670812e080b8d50074ec80281200cc007407768c006608014590304f0815a08000c70ad54480020800593069398800a0a251c00180811c03002a9c802c080099b5a08148072,
  0x29376c000608000ad01950080201af14000601800013b48e00844e080267b0f387c803c089c9bb00003c801801d784004a0c9d78004008a8c8900001881020700440036056ad8009c08003d103c00080d4d912e80034182850000808b51f50000208048080169f1c6670804608005d10b871c801e08150f10000a880c80838ce9000148800a08061e10186cc80a8080016700b574800208006a10038308018080016f00ede08048023690006408004430278588098080085d5ade8881980349b8000a0800277a93c7480440249f400060810bbf000100802831c710001808057a1017b808368080035505a190801c4369680006080155f01314c806e18a9300256742f8c00920212c0004206381400c6080002f0da690810c08000b501c368800e07703c00580552fc00320800397011038801c7c76d0001e98655c004a08000a70800151077da1006a5e734c0018,
  0x8443ff00026c8048301694029241dc7802d008038e100bec8802c08001cf01c46082580805b3d000f10824c04d108004c080085d005c408036151aac001e080dccf004368805c08040a902e0a0801c0802a5f0a1178804408849290000a08058045a500014080116900797880a008000c70229c8802c3813b0001c5d17b80030080015d7305d8808c080065500ba80807008001511b5ee08018080040f0037b080445dc9c8003a05238c01ce080078b01cde880260a15f4003c0816e170001cc81fc1d7bac021e70756002800800301a498e08008084f043000130802e080033b0249fc809e0905fd9000038801215679c000a080146b35520081c40820047000a188006032d2c005e08022670c97b0802005fb70005401a28800ea08011d10328c480ca0805527026fa08006294e4c00a802241c005401c46401340b49c4005408024d90005fc804e0a2e6d70000108052,
  0x39cde00020080052775f920804c0845b9f00007881c208007b500f474839c08bee8f000054800e02839000900808341007b10801c042888000e4500bc0018080004f3a324c802a080a987002878800c080293f00572080160800aab66cf54810242321000240b50f800180800233039ac8801aab8ec4005409abc7b00001c80060801cb500ce30800c08024af0895a8803a074244009801eadc013004f584019402d92c0054080dca9000944803c08013ff003784806acc33a80264051630012e080cac3004ff48264087f6c9000044802408551dd000334801c1b8364000216fc88005a5ecacc00221fb1b00036080b4f7002e7481bcb69634003c0800925001d7c8032080b81900061080340801cb700cd98800608007e100300c8090080030501722c800e0806fcb005980800c087d39f000118801e08007370089e4803a24cdf8006008003b90ede2880505077480006,
  0x74160001452a018003c080427d003440800409d9080024080003b08000d31cacd100063c40740014080860900044c801c0812b8700420c80240814035000714800810474c008e100002508000a31f17f10024083773b000708802a05fc3400020801421004f7080a0092f99b00003080180805cbf008880800652e594000e0801bd700acd880180816f61001828802e09564c01aa081b38900019884e00c958802f40800133010530803e0800fd9004f248066b53918006ccc4ed0000a08050ef008034801e933d20000c09fc780074b075e000780803029002fb0800a03e2bc002008007092afddc80128f9408000ad9ec24001aa82f90003c0643d80046200000b19845c80565f8c00000a0800313337b24803c03f264001437981c00fc5ceb8c03b860f15c002408001bb04a0c4800e08002dd198b80801007aee0005cc7d6680064,
  0x8868c300006480660d8d580060080618b000c38802a0801d351c31e480180806caf000efc80221c7580000e0805123003d34802e080d5c7005c288048080073701dad8800c0803ed700156080023a64b400300800e5d174e5c806c08000b3052e2c800a23a2d0004e0253ec0014a539dc005a225a78000c08228000e401abe800fc084492f00014080700e80e0008a181014029c0809283002884834e0800d3d05a9c881f07955b800480567180008085bf91000028801c28a4c0008c08002e3016138804c085a12b000030804402a1d80064063fc00038080ae59000d30801e08003590152bc80180805cc300f47c803a08230bf000ff0801e8968a400020800a67685d90801608010790010d480301e3a7400980800a850225d4803a08021c7002280803208b65cd000034805a2e0ef805ca08082c700151c813208007616a60d0825208016b500dcf4804c080006738e10480ea,
  0x80370302459481100fba1c00723f01c0009a04893c00020ba4a8006a0855add00003c80a44c36240018058d24000a033948002ca679500064080021d038598802aa77a140018080146b2cd3fc807e080018d0a2438802408007cd02db40800808008ef2ba8d08048039da0000a05b464008c26f944002a01ffa0003c3b8ac800b21a1ef4069c07347c000607de80002c08000d301d0c8807008001010800139016549001a52bdf4001233aed00028b363a00042100002b4c75a4807401b544004611ef680014080120d0066808016080244100e0ac8042080008b0765f080020800653005a8c802a1193f8001e352e44009c08018f50013e4807802dcec0054a36004009c16e7240018080118d03977c805859838c03d8085759b00008483fc0800f0b0ccce48008039c4400948360940050,
  0x555b400aa080027707c49880fa08009c72937cc8180081a7d30004d4800e080063d04a7288024080565f00aab08096ca2404006a080100f078ff08480cde27000260800757005294801c08163f7002664801408a811b00002c802a14c990002a0803e3300308c804e100000708000c5d84be100660801a210061cc8016080151711a1c880560588f400040896bab0000248060086f33700003c808001de64002ab7bf60000c0551080060084ee81000188800c07c510006608959c00b49457c4002808fea4001a0c3cc800640802d3b0710d0800e02837c00ac01fd6400f0084272b0002ac82a60800eef0047d0818c01a208003e08001b10685c48030081dbfd0000d48066513a10000c0771f800060800e950f5ef48004080018d08005930092dd00380e410c004819b4b4003021e6b4002a16459000fc0cf6c801a20801b6b00b8ec80f8d81bc40040,
  0x81824d001700807801e5b000060805e8500c0f48058080017f0ba264803808002f5007e8c81300802cad000d2c827e080092f00854880c60b77e401da138d8800e20801aa7000abc81be0801319061d08809a0802c0f070bcc802a048a80003e0864aad00007c803431bfcc000e9068800024155ac8001c080001708000df103e010042ae4a94009c0afac4008a078b1000120801da50084e4806e080d7b100127080542810780024080476f0006408190369a20036808002090f3f108048334ac0029e6f971401220e444000960214840024076c3c00460801279007bc08050080b639000460802808011d700d6b080321c8734000a080bfd5000438800c3fa2c0001a9403dc00360811aa10020e0806c0803ee701353880660802ce1058d74801021a08c000c080dcb50067d4806608007c901de68806243ad8c00040f395400aa3c0c88002e,
  0x236ac8006008027c5035638803408028d90028e0803c0800a6300391880480800b89001a28802c080afd5003a00815a08817330000548056cf8320001c0800557030be8811c4157f002aa33dd7c01820800ce3017f98801c9beda00014088194f000128807851f9f8002427c1c000600e6780006408015970d2ca880e0081034f001c18801808000df00fd88808222c1f400240955d40030080268305c07c8006cc0750003c0809ebf00b5c8800c08020ff0a3980804e080059908ccc480600838bc01da087f0db00003080f2086d1c000c08561b30000748060081d0ff0000bc808233fb1000e6020e840070289074023c080dd57000f748142080280d004fc88056080123100cfbc807c0837ab700032480124f38c000020c7b340054081b4870001ac8052080013d0647d080120278dc00780804e9501ca7c8002516b98001e0e9cb400123b8028003c,
  0x253f800540b8d7000380800565c41aa0800a097eb7700000c801e08185b70003f080540801bef00202880300c4248004e8fc814002a08000830309a880120839cb900053480140afc0c00cc080097103e93c82c80801f1b041f1c84680804f190032f4809c79fee400720804c0f00439880300800d0135dd388026080025701ba84812408000a7080016702da15000208025f706ca40800c080009718d2e88004080138706f7e0801a7b6124002419a4c40046080016f86800880aa213a0401180800101092ff48062c2e270011801aca001b80802cdb09e09080060206b4001c03378c002608004a9013e2080300820aa90007c0806008016e1004400801e6233fc00c4080e1d100210c808a60a9680014080020908002ab006d010060066ec0008808008bf011df08048052fe001825f11dc034006d95c002c11783c000408003e5004044800608003a93005d0800809c2e0000c,
  0x14fcdc007e08026b304458080140809a8b0008d8802808022f70193c880689da40800d008000c70800347057289037842319802f00eea98004008018c1001f088062080a07900cc44802e07f308019208011c50f210c803c073f8c00020533d800c408001f380490080029dac9c007086c4fc000275281800280728b8005a667b84000e8264a8001e81e0b4000408136fd0026dc8050049f9c002a08058b50246408006084ed990000dc806c080003d09a8a48054100001d9ae6048288080134f1e49ac8084047a14004e01f18004c81d5eb0011420f2d80058531e88003e0fa4ec000c089862300001c806409b5a4001ab47a68000a08007b50b6f7c805c08002f907984c803408009057dc73c801a08047fb000a60804004f020000c0803bf50004f8801e080022d1aa1148014080e903000634806a0803401047e508026133b440046,
  0x810ff7002494800412687c001a083ad8300011080460cf87c00800265cc00b2080c42d00258080aa64f51404a808080150034748060080049d0c7e54821e0800ed1019fa080043f4ed80008080243d0007d8801203b36c000408011ab001a3480440a30dc000c085939b00004c802e0677a000140402b800820800b5d011ae480026802d0007808032cb00218081540808261003e888002592fac000a08008e106f3c0807e1e8304002c08297a100074c8054081292f0004dc800a0cebb000720d60a400260507800030072860029e080152905b3d4800e0802ec104301880d0d47ee8033e080184d00ad848282080061f002f78800c02dbb0002e08000bf08000e901dfc50036054f180050080afab003128800404f3e00014080018d0353c8805408257000120821a910011bc8016080069d015600802408003135725988002080012552077480a008000490f099c80fc,
  0x12b7e0001c944b3800420800ed100219c80120801741006c00800601bc6c001e08002d7a50f488018083fe59000228806cba17100098a39e800052080098f004b54803806c8a4000ac17f28000c080092505a9c0801408000a308005770267b900f6080107300703c8268080069d0768fc80180800cf7003114803c089c640002663b9000404f91d0000808000c102266080100b1000010407adb8002e15f86400c80726ac027008362c03c60807243007160801c080013900e2c8802016b308002808005fb00c5888014080571f005090800407ef4800720804ac300110480240802db50005c4805a08072cb003018800208029030110e48028029ff4001e021d6800b4080004308000e9062431005408016cf00262880b0080009508000c7041a290058285e2800c80465e800220800a3d0688ec801205d66000ea0801e070017048032084665d0002d88010080181d0066a8800e,
  0x8010f30031088066080035b05459480440867de10001fc80100646d4000e08001510800469020639003a0800b2d04dcc48012025470006e0800eb1001e44805a08028d5040de0800a04943400c2082d1ff0001e8806a190c5c003608080210043c88012145c4403f00809bcb000ad481380800ce301bf6c851625f03800141f01c000660224bc00040a78440002c38098001208007cf006434802e0802291003678802c3516700024b924f8001e08017f5036cac80240802e2d04624480220800e17061380809c08006c52ff32880023d2b44000a02ee9000f2cb05f4006a08000a70d19e8800e080135700236c805408011470272b4804008002f9006e1c81d60857f41000298804e2b9c24003c24ca8400301683a407c2687c5000100226500012080588d001d94801a0e0438002808008a5028818801808022870173e8802c2ddcc00012202754001e,
  0x8001a3d0937880480801d9f092a9883b40800a750032f08472080193301df948014080198100647c800c02397400460c8be0000208011ef0024c4804657777000480800241180e40801e604ddc001a0809cbb000f50800a080e98f00030c8048080071fb88a5c800210644800102abfe8004a08005fb032b1c807c080f8f9001794806e08020c3002a2080f6863894000a0cbb20007e274fd400140801ab9000a3c80041b375c001e08069e30076f880149f1e70000a080090725f1048036a43910002c742028002e07de1400aa5e2f880004073f80000808006fb44a4d080ea80ea84041a080d261000448847a98e6e400840801ad700860c802e080015b014c10800e08362290000c4801e01d488006c03412000280c16b00014080153701e398800c25d33000100800d1f006150807813b840000695430c002c02e5140022,
  0x80031d00cc9c803c080db230017ac80320aa230002208060cd0022bc8024080064702754c80500822951000a3c8028080037303b394800c0a0b3e100000c801a080ffd9000268807008008cb0044e8803c0802be700b4f080180800cf700444080723cf81c000c02af6c0026080271700ea98802a2ffecc00121a8d00002e616524002405418c008406e3dc0150080cb5900062482e8080056512849c831e1f0338028208000b5074cc48032162ac0003c0817aef0007b8801008072d70002888002083e6dd0001cc80120801fe711ae80801807aed000340896485000018802c07f4f00048080002f398500800c08018b902e358800a02db64003c082642300015c801464f88c001208b9700022080072716b924804e0805f33005fd080500b573000160567cc001404369c00180800bf50112e4800c0800b3f0e476481840817861001c8c80ce0800e6b261950800608005cb007c4c801e,
  0x80e1b500083480de0807eb9005ee08032059fd400300802b4b05aa3c80b41ade84002229283000a8080332b011220805c0805083024808802e0802fb3000ec480e0089444700001c807208000df017248816c0800bdd00a710831e3017f400023615d000060611cc005e091fa9d00004880060b19fc00920800047080004f06054902c2080f21d00012c81ec08bd05f000024801a081154300017880720867d4001070e0fc002008007270204f4801619dcb8001a01a804002e08004430382688060080010d04f30880720800a9382a37c800e0e9f08002e08001b195f73c801415e314006c523da400420800125478b68801008395270005888104080b38700128081083744b005e20809815006ca4801c080058f0d5f6c808080ce240078080010d156ecc800444a54c001e0264c0009208b798900001480520800bcf007ae880200804f190017d8803a0800757043ca4805008003b30f1184801c,
  0x874bbb00002c80be17d84001100800d3f0f9fe0802408001cf080033d025c89001c0800259080064100c661004808001b705c670803e080025f0418f4808e2b48f802b87b51d801621d24c402725dc320003a08000b504d6dc803603e400007e10065c000c080004f08002772d783d0014080127301340c8012089b56700002080220802fc3032dcc800203d318004008008215763d8802c029c80004624c59400380814dc700086c801e81cbd80048081f8a9000488801c080013908006fd00f4810110080229f0083e081fe8ac1f402f2057480002608000c5080023302effd001c03f624002a0806a750002e880380c62d80004270d50000608073e7000a5c8038023ac4003c0801f010e260c802e5407e0005a08001cf00c3b480da08002410800829008df900720beb4401ae2620f8016a2fd02c00cc274ff400840267dc00040250ec00060add9000540285a800f6,
  0x8e034b00002482760bc6b80026080009d080018514d46d04b408041cb00c50480060800d8d009fd8804a10a3b4001208008bd07cb80800c08099c700cb0880460802a0105c46c8080410e7c002e0848e7d000180800608204e9000264806008008510a45ec80b408012bf007a1c817a01c15800321ba214002a0be5a0000403a4b8002608097150004e48030b898a4001e080c905000230803a080cee70008f4805c080624b0019dc80041aa60c008a080445300a728801e6a803c005008072d9017b1c803003866c013608003ad069b4081b203c634001c0801951010b9c81040c78c79000004840e08032150785008012080f72d0059fc805e0f44a0003008016bd033540803e0800b57001814801e08025bd003058800c081bfe50000b080940816a810000d8804287a944001801d46c005a0800935488a6080986b73500090042b50002e080c0d70020c4800608005bf4cf8d880a45b88e00012,
  0x7a203800a2672cb400120684c0000e0802d490028c480cc9b7014005408005f31965dc80820614a000120800e8f1d9a84802c2060a400220804be303a0e0806e1af32c002208001bb017d00805008002390603a0800c083fd33000058806a0803ed700056480440801fe100596c800a8e8c7800381ef80800220802beb07ba2c80f6083b7a7000228864e080bf3300162c800e3dbb80000c01ac18004608003ad05892c803808013d500445c802204cc6800e4d333e0001e080095f002d6c803c0800a9f0064ec801e08014e30014d0801408007c908007d300323900ba080fca700047c801e835cb8000a9127a4006801e394000c3b2304001e0812ca30031a080b20e5a04000c1d339400745d2dac003408119e900011480200801b5500e864803a0800bb9002160805c14f1380004096f6000022ba1c4008e43e30000b60ec3540058,
  0x80008b08000b302fee9009c0da330005a144d7c0006745c90002208a27c002005fa6400d608684f100006080d217772c01584bcac400dc21a1ac01460803d330295a8801c0800607007890800c08010c1001bd880265505040016080040f0b5980800608096a10069b4803e08041110011388076080202903663c802a0807beb0035b881f208031450052bc8102080cf8900369081c808008150b55c080260807705004504805a0800b03001e40803c04527800460a163400300800edb0aca1c80444b7eac000c1f106c00780a2b84000a071778005008aa4a9000028800c129980003a08008e91444d480540fe154004e0643c801160801b650008fc825808004c700607c8058086becd00006c804a080038f00a648801e082badd000124802a080ae050018c8805407633000e808001cdacab208078318d500044081a0cb00080882a0079388003a7cce840066,
  0x1f2ac800240800043060e40806e41b7e4011a08065a5002e9082760800223080025701b63502b2aecc20000a080257300209480140484cc0004080028d0da34c8012294138006c080033b78d3e0807a15a924001065139c004208020110e22a8805072bf08000a08011fb00186c82d60216d800800cf1180028064098001e080b50d00a40480560800be90039108076080006b08000fb157d65001208004ff35ade080260456bc007202dd300006070dd400a602a6a800620800d1f001e748232375510016808009d900cf608018080035b259e9080780800f2500bc4080020800dd500268480f401f7c4002c2e5334004c0801acf010a348074669874001e080bff3001540800438ab8800569c1f6c0054080032b9dfc6c802406adec008a08003f500c0c883f4080004908000bf0ed121002c080177b00aee8809c36f5b0001c08001cd00ab78805a0802239003954800e,
  0x1ed9a400b4084603900018c801eb2723800429ddd0c002a0afa70004e3106140008086284007c1c425c0080080044501912c800c080bb3d000304800a0800af3002a608008080422300181080360835ff30001648006080410900197880180814ddd000b98805a08016db0ab72480180812fcd0001e4802a35ac50005e10ed4400320a1145f000010801208013d9001ea480340800883004584801a197710005a0800bcf9d399c80ae444ac0023408021e500347880ac080dc9d001e0085964dbe9400460800a8b0a9128802a08008cb79adfc803206f4d000120800ec3019f6480040800fd305eee4801208079b700024080087bcf50000c09d4d69000008801c08012c11780e080209121600088029cd00020080051503a6108022066ccc00120800b2d002b68800808005cb0034588022080587300b4fc80129adeb000423c504c002004e19c0004080175d008874804e,
  0x800be1005bec805c08006fd14edbc800a0801ddb000ac8800e086d94b00002c80060803577001540800a0800e3509e3f480b4080002f080017f2c49e500140848e690001cc800a0806b75004128806608006bb09999c81e8082fbb700008c805417e65400040800e1700225c806872de5c004c080026b01eabc809653d2280254081256500158080304409e0001e0817455001394801e07d55800640d7d60003808113ad0045d08052422afc00f00801e9506381c80a414f59c02ca027bb00022122394001a03398800ca08012b90361148068080b0e9001ae48028222b7c000695fad8005031fee8001221247c003c054cac000608ed0bb0000108012082d78700029c807690a380004e08002d735f0648074b76ecc000a0801069005d1882ac080035f10f5f0850608113b7000e5c80c4365ed4001e0801393006540803613800c001a0800107080010f0317e100220801ad7000aa48078,
  0x801a7d0bdee88078080035902c17880480802f09001188802a36f3fc00420800da30099c080120800fa3000e64800e0800283119200800c08012b9015d58802850fc2800443069b00006080128f02ca5c80040f243c007808025f7001d3480ba0928f8002c08022db011a4080ca02235c04aa0c6d98007a02632c00c63214b8002e080fdc900014480140c03ec002e481f9800800812eb100027880045a6930001a17dab4002209f64800480802eb10b113880080805e2d005f188058088e78004a1db28c000403d05c012c4650cc001e0205680138080c6b3009d08804a061a14012008faf2b00001c802e080009d1d54b8809808008698698b880180801a6b0040b88028484db8017c080116f06169080060801625104adc80760a603800240823cb10003308014021c6800041842c0008c327b18003c268f30047e,
  0x2cf824008408002330fe1f4801e29f34800180800e4b0217b8800672b63c012c041534002805591400ae134d48013801e9d800a40203c00024080028d02bb38801213c04c0048035b9c0016080010f04d8688272080847700727c847a08016f71030c08006080733d00105480040813ddd00059480061999200020c8f360002e0c1c74004208006bb2f91008056080227509040c800c0dca2c00300827feb000104804656e9b0002a08084830076bc80620801a2107ded8803c127640000a0814ca7001eb4801203a4280122226d2c00b8080afab001224805c0fa2dc004e036580002a1033cc000a082d4390002e8809608021e5000b94801ea81e3000d80a7d00026c080072701c778812003a6e802fa0811cdb0038a4803a08011ef473280802408022a304042880b408051e301539080500e723000125f6da4003a,
  0x8c16000a8080070004e082e0ed000534802a83aae00012096bc40038080127336962c801e0207d00024071d6800360803b71006f4c800408008e179c2e4801e08000892a90788048080001d16c7b8801857b05800960ecf4c001208f44800060b5a9400240803367028ca4803008a24c002408012df00174c80420803b53000a088090080013975f4088002c3b91401cc17799c003008e50c000c0808eeb0003fc80080804df90016648060afedc40030085707f000124800a01d0d0001433c5f800d008468fd000168821e08114d30018ac81ea080097713d11880a206845403020801c8d1ac830801c080065301f00880603d555800360544bc001208009850017e880080800443142e3880364b3b6c001c046cbc0032106c10001c055368006e3fbeb4013212f1a8000a2b09d4003c08001b700f6b48008,
  0x8020c5031bf4806a080038fa323c0800e0813537000e8c80a81157a400349ea93c015e061e50001c9de67800080f95380028861d98006e026624010e1a1da0005e0801a9300174c81b8080201b0582bc805829199c00480808e5100276c80860804db30003288006080179f003ba4802e0812599000b4080da5fd54400240803be10022dc801c08847c00300e004c00a20800c1100568880782247d80002082f38f0001348012cb4bf00076080098905f9c481d01dd67c044a038ed000640802ac50014888024080092f0a0f20801e41c0dc000e0277d80034080019901056080241d6028000c080008301fc80801a0808c390032e4801e080210d020110801e21accc0028080d3fd0070a482e4081259f00111481c80802867074384802e18afb000481aba40000c1f1e38008ac11d0c0024080c1db006bac80240800bcb593fac8012,
  0x3119c011a0800f5b090d18804008006bb00733880140cc020000c080247d00ae3880fa0dbf24003061cb6c00680c958c00c608009eb0d90a8800a980c4c00c6031e78003208009490263fc800c09777f700001480c00803f3700119c80100801a4d01d34c80500548fc003c07fb14000408cea11000024805c088eca500001c82881496fc025808063ef000a948132507f2000c00801a3f001360804640d10c02520ed8d0005608003a103a19c8022026c400006080032908003df01da9d000805cbcc000a18000171a7bd08032c0091c001022e834001e767250004e080efc5004854802497326c008605fde000fa3db12c003021332400c601a880001a080025100bc6c809608004cdd92ca080ea0801cc900184481120652380224080045d0564a0807c77aa08000867e5d80058080450501a568802c08001cf028450801e,
  0x80274d012270808021c650001c080001308000891aa5b9001808026b30103f880060800ce50fe8448020240ca40006080011b00cf508006a7f2840042080022302daa0800a086e46b00003c83ba08008c305e638800e080030108003cb00f34d00703011dc00720805e3100a8a880681e44f80018080021d00b458801213057400348e836c001aa55e780018082bf810009b880480ad191500000880580950067000018801a04dd04006608016d30adc7880e80801d4100f67881fe08164e70000e481140800067080011b04c59d000e5d5f78007e080368f009b6c809a08039eb0294d88092080d8ad002edc80ba087ef830000d08024d5df18001c08bd70001a082a07d000b5c804e0923143000020804608004a9022e6c80ce0b26cb900000880f408007370454b080201198d00040071af00048061440021c0800ad904de68844c08001f303719080220c1a04001a897a880040267f18003c080107b0042008062,
  0x5dd680026047b9c00460efb80000c0802f2900a0c880020806c59003c34800c5cc444001c0803d3f001d3480480af8cc001a4dc8d000180800a630399a0805808020ef02775080800c1930008a0801aad001864803409bdfc008008019b1040064801e4d042800224c454400980b8ad401360800e8f2c20c880360b289c000c08002cf0095c4802c0802ac50b519c816e100001308000a34d5ee100660804a5700338c802e0638b80060080823f001b18805408116a10014d0809c02d918002c1151000010754020007808074b10140d080620803b9f022f34803c0800be906af6c802a0816a6b0018a080940800059129318803c0800305080031d015fc1028a0fd93c003c08a8e9f00002c80c0165394006c080e4010011a48024080fe2700191c8010080103900351c807208002410800409025fb100ae0443c405ba0810873000f4080463d91340002045d3000360809631001de4800a,
  0x23cf4003c080adf500096c806e080020903bbb8802e02d15c0042132588000e08ccb7500001c801e0800655009d7080240cf2980064c55e6000786d9d700026080f24100020c8024240074003c54ef6c0070080232909d9a48108180c3c00e418812401dc0c0d8402680eeac402cc01ccdc00d2080044998feb8808e080074b019ac4804208018b90012a880240d80c000681c2770000c083fb99000578801808f25800584e7878002015c008003a51e40c000808001b701fd248072138af000100800fad47f310800e621e44003a107be00078080149f017370807e080b867001fd4801ac12f80003c08036ad000ef8802e0800cb5085b9c805a828048004a0800c6d026c2480a808a652900004c805208062650081f081dc08236150007a880221695fc0696080014b02c62880020801591048584801e08018e5026ba88058,
  0x80040905d6cc803c080098500215480cc08000ad0944648158080079f0027a4804608008cb04a0288024041c40001a29bbf4009062fb3c004c08017f500177c806008000bf08000c52d111d005a08013ff0023a081561127ac034a1d76a000d03cb100003895b97001080800fa7006580800a06a8cc003801a8cc001e0226c000522c480401f20805a2f0004c880c008243890003488036057144007408039e5040f4c800408020ff0b68bc80127b4ae80024afd31000143873580072080cd9300031c800609b96800180800a6f0315e8804208002330219c4c02208003f106a1a084d40802d1d080bc8803c0800cb902fac0820008045bb0035c0800c225fb800600800445003ad880180dab28002a2087a400642ed37c000e080005308000d30f1a81001608008db001c5c80320801a7b020ad0800406fa980150080253d0046c88048523f08006e080065b2eadf48190,
  0x800ffd017d18800e080257307721c80cc080521300065c80822faba0015e08017a5000b44819640a2080012dbf1a40024157f8c00201a4334006408021970083f4800803cbb400be080018501acb881b8080026557921880060800c5f0627948046239670001a03104c0064080020900d14c803e1a5a38004e03eabc011209c1555000018802c08003b90062e081b0108100005a74b2ec001e080a1c300e6f0800a080013d080030100f6cd004e0800aed01d8e08048080178d1c4df08030080031300ecd0809c0800d55006678806048c768021e0800f4f16f234825e10d98001ec080c0b5000848800c08079910179f0803a0805d95003084800e08007bb00250080280800bcf7434f080e608024050b69248022081967b000ba080180802c770790b0801a08002f908006b90092fd0016080074bd944f080c6021bac000c08cd06f00003c80480804d41001b5480120805c33014e388012080254f0705cc8036336ee8002a,
  0x99ded80048066288002008368ed0000b8812a080025f080028100740500500810fd9000104805e0803bcb00dd88800608001cf08004e101ee4d0048080b1b9001fec800c080538100183c8060c70ac401c4083766100063481fc3abe3400020800cf1001de0802a11507c00241c690c00044ab4dc005a080cea5001e1880425f1234004e797ce80024045660008c10c56800ba08018fd13a3bc844e0808acb00dfc8802a08316a300063c80260aa128000a2559fc002a08000ef08001d31092910008d4b5e001b00800f0d55e500801e41de3c001c325134000c618084000608002bd061b48807a964abc006607ef280006080002b1689c4800a0875eff000078804450f200004005ec80000807c97002142614f804109ddc7800b21636a4000808021c700fb3c800609ccde100000880400800a31079b1880028e0f6c00340800dfd0236dc8012,
  0x83a5310001c4803c26c05400d8085dac30000648108080e4cd00043c80dc161844006e0b3af800be2339f40012022608000802217800be647274006c07293c038411133c005625fcf0002874016000142b5b0800a00fd338002c0800bc34e0ce0801608082430120fc80d20802b3f0a25d080200803ca7032350800abf0a6c005c01a30c00b4081849f0006c4801e080139300e4e0801817225000040820e79000be8809208077f90004cc80cc089c41300002c82c208004cf021c488074084b94f000040800a080002f0886ec8056080003b08000ad05e101000c080927d000298807857eeb801f2081f2af00008c805a03bf60016802431002821b99f4001c01f11c000c0800dc7005bec800808005fb012b9c801608181f7001500800208005c9391b34802e080c99d0005a08012020afc00423e5728004e0800d2d02ed1c801ec8efe00024,
  0x805347002fcc800c08011a7001d248012080111513b628800461884000a222b5f4001a081b3d90004d88046086622d00003c80121b10380020034828001608013ed1ebd6c806c080094d00f9248018080e5570032948036080112d01252880cc01f26000020800ce302209480100800d690416f4801e281040000c0227580078081257d001fc880a20994377000024800e83adb8006475eaf0000608252e9000f24800601993800326f24940058082584000c08567400ae0800257026b508050d3501000600a663000340815605000f4882100802683003f4881e001ab0801800801a7b007db8802c065fb001cc080396b00ec8882c608b8d470000ac800cb8478c0058080005303fccc800c045c54000201f598000c062d10001c0803f3b008c588038081e335000178802419882000225af09c0036080222b062e5080140801ca309eeb8802a,
  0x82a41900021881780d1628005408003770181e08060abf3600014080d6c30001b8800a2ee47400200800607032aac8046080036d8bce4880140802923000fd0801608027a700c4748026089a28004c08105e3000ba08014b21e7800460c8214003608000a7028e00800624597c006e0802b6904ba5880464358ac002a080005308002410f7f09006608008e90045fc80b0080076d00a72481aa566f68030a08013eb017f4c81fa01975001720b099401382c1a8c0078717f3c00085620dc007e508fa0006008009590091a0801208432d900036480040255cc00023800f000462366dc00360803bd10224b880a2080052700a53c8012080071f039c3080500808233001010804808001e7007ee0800c0810b5f000248802a09a654001c0810c5b0003cc8008a14cbc00c0080ddcb003a9c816804c4540078cb28ec010e08002830b0390823a0805c870015d4836c,
  0x80815f00611c80160c883800d8084f74d000048800c29f6d0001808045d9000ea080240804aef003f48802c0804e4f00124080240800be901ca488004b0223000441c5e68009608522c004e080909b00082080a8080121d011930805e02478c0008080179f06b40480760800bcf08641880420806c1900c99c808c02878c001c06d5b40024080015b02cc6486ccd3017c028e2b1e08001208004c102f18480020800c89145ca0801e4ff924004c0e44ec0006080d289001440804a080085d5b7f24802a060838000c106640003002986000280800dc71e9e70803238485c004e09dfc93000010806002a1d0006a0801dc5003534803008165ef001c44802c084755500003480163a71d8001a0805d47003a3480288140d400260b15980024080227f001c0080060801d870031248046080548f0062e8801408001f30f26c0816c0604f804dc052270027c,
  0x60078020065a088002431bc80002a0806511001e74800a19ff08000c08003d701a700801a0813f2700035c801c03f9b4002408031ed0004a48036032d600050080871f007340801008000c708001f719ba21016408133910001b881c60801b8300cf3c83d8080055101905c802a03aae8000e0800611005c0c80543a8b24000a08017b309a9b0800c0800bb70228a88032174cec006c080586d002974804208005170068a880640800035080007f0684f1026009f33c90000108088598980000208451d50000648028020814000c08014590045cc80020802665077bd0800a5dea3c004a08ad38f0000388034180000b5c76008014081469900246880040802ee70ae1b080960662dc001807a1b40014071234002a420c98006c0f96e000182de630004e03e9cc008e321f78009e180002509a18c806608001df007af08010080031db796f0840a080098500febc83300b963c000c,
  0x800b6500197880be216f24001408f6023000014804e080018d041338817e080292300639c82ee08000350493e080f008002bd2be30083ae080726701d73c802aa01370005003f77000060801ec10251848022073620005408009430020b880d40807beb000f50801e6a246c0064090156100003c8036028f20002c1e9a5800060800955052f348046056af000140801565016cb8801e0802e19010534801e0801e4d0104b0800608001391207b4807801fc3400220803fdd008a30800e0802da100257c806406db240092080150b001f888012072884009c0800abd01760c800c0c19e400f00530d4003608007b5012d2880b8080f04f0047288098023a28001c8328300146080050303227c8132080b66f00104084ae0ba5c4000e0800071232d38801c03705000263fc16c013c080392300075c80121ef588000c080d3eb006f30804e27945c003e03b4080058,
  0x8006c5018158804808051d3022bc8800adabca4001e0801039007e18800c0800083044fa08002080097101249c8022c3946800423b328c001a0800b03057da08034080041b01e648805601c2ec001e08005cb0031f0802208133bb0000cc8026080008b0800095801381000a0807bfd00021c80500b86dc004e0827df90000b080040802113041c28805c0912ba3000010804e08a184001208080cb00d390805202634c001a0803ae5005ee880d60801a030061ec83c00408cc010208000290c9b5880b60d6cfc00600800e1d05bccc81300806e81001044812c33e2740042080013900c9c0800e0b875bd0000048012080017f05d700800c0fc118006c080170f1887b0810e08006ad05cddc8054a81e4c000408148fd0029c4808c68591c000c0e7d9c000408001bb009b7c80140806e7b00296c80040803c0d03401480480800a990c150c805013ce1400184432b400104ea94400140801f9900ff14801e,
  0x8032c9028ea88042028e9c00182d270c00140801acf04661c806001e1cc000c04096c000c7917bc0004080006708001371ea32d000e08002570066288088080030135d6d8804a08000a302a8a4800c08003d1080046901330d001004743c00d2b574a8003e10307c0006685160007e7fcacc007608173ed00013882f68d28040030046acc00be0b89500392104824001e09f0369000010801001fbf0000e0801fbb02853480c6bff42800940800067032220802a0802417049944800808050450005e4800c080013304054c8040084284100006c8086468dd8001608030b90006cc8014080fef5000424807c0e745c001894a154000202dde8011a04b3640046080001d08d9a8802013d7e800d008001fd0bb42884c23ecf4c001e084075d000078837a08016e5000fdc80f002b21400360800737260858803a0809fe50012e48024bb15bc0032,
  0x892d8003408e6af7000030801481e6a80016031e3c0012080a5a7002388800803ef08001604a7e4006608001c1017190801208023a701481480440800107020d1480c602cb58002e09ef16100000c80e008003a1003f2c801008010790749048006080018d1b14d0801808073c100540080bc081d6330010a88088080a3b70002b8804812bbc8007a0800c8303f1dc83a8080124704582483c60800e7508d4e8801e08002950156ac801006e244001e0800115080025f06f181005a080024b56430c80e408008ad00510c802c08019a3000fc4800c0804a45033ba480060800065080016107587900760800cb502a14480980800e8f009fec8058046b0c000c08003290b0f04804403c82c00165072100030080ab89000390804808048b901b30080200800e35001240800a700e24002a1ce7f8001a0e0bdc00463dab080216080088300e1fc8038080413301951482082d8214034a08700a500009880de08ab0e30000c48082,
  0x805d4f0010f88044080206501aae0833607f3fc002e0800d8d0010c8801a0810c79000754806417117400f004ea2c00680807aed000e14800408008bf1e1ca4801208010c126cdc080360324cc00120801d75043d10806e0ad1ac006c08000a302650c80765c001000ec0cdec80072080015108002cf0144a500a608042890095b8802617570c000a3e63e8005a7d186402121009100184080019901501882b408021730078e080883b5d1000720805b7900f86480660814dc700012080d20807b17003bf4808a080325d00bad8800c08036b9007230801a019c1c004808005a747058480467bfd80003e2cc4f4002e02848800300218580020081a97b000f28801808013af000c28801e37374400180b01d4027612398000880800a3d1370d0816e080406102f27481585994dc005a080341300385081800800a970c2950838e1276d4000208005030800611007df1003c,
  0x800e5d0031fc80340800029080009d3063e500a208020a1000720804e0287940078a05dd4003c0800b03003354804e08229c9000300807a08043070010f4800a7568b8001e0800035408b3480d40942ec003a2747a000c6080121d02f1cc81560800b9301b73881746c1f80002a43ee34001e080c2ff0037b080440338c80034081027d00150082c61e13cc0018080074f01607c806a129db0005008f50bf00001080301bca90032208adc2f00006c8120080007f110bbc8026080023915482080160800b230064a4803202a1100006080201d00aed4802a0810c190001908022080169f17031c802c080066500f4f4802a080094f004240800c03ddf80066080640300243480720819f15000ec88034080561701b3f0800c08068bd0002b8807e74fa6c0084080017f125afc81ec080160700e88c803212ad08000c08041cb0003a0805a0c1a23900000480dc71a4a4004a0596e000960800557561ac481c6,
  0x8002e3c06f2080ee0db084007e09da88007e082bd4d0000b481040377bc00e40801c2b02dee481440b0ccc014a02a4a0017487a5f80238086e44f000198801a027c1c001e0b6c0fd000008801608000e5146e8c8066056e2000a80800d8b060270803c207768001e03e2ec00440801ecb02084c800611ab78004e084cbd900032c803a080004708000673212e90072135e0400780abd26d00000c820cadaa9c00dc07c56c002a1bc9c0001808003b9018cf08068080013d080062f013dc1000c08000ad098a58801c080202d001650805a08001a38cb44c8066b860500002594e0c001e08003a90c8210801e082227300019c800c09558404ce1a14c0017a446dc4001e08001af008d5080644899d8000c08001f301029080141d7268000409dc80000e08042e3000fec8012080018d08001910215c1003ab8f32c000c196284009e1f2ba80096,
  0x8018eb000f0c80060fbdd8001e08062d700362480180825dcf000204810e080009d0800151045cf100680809bdd000f40800612d0dc006a08256e70001e080200800ad9008c20801e03bd2c002a08007510080b0800639a774021a66fc90000207696c02260803a0300438081d0080ecb90005608036100004f057824800408035330030cc803803ac54003493d5b4004e08e0ecd000018801e8bfd4c00140809e6f0016048018c11dd4000c081740700014c80761c39200120081c3910001e084b87e80f0002433a948001e08004fd081374807c02ff3400180800b651a4084801a058c100054bde258002a08efdc00300804627034744800a080017b00972080380802f05039b50805e080c51d003e34803808268490008b48024080108502548c800413937400f2081692b000b90802208634c002408001a303096c807808032a700065480e02f00a400580813cb5000abc8062,
  0x800503008c3480ec0800161446aec815c0439640034080035f0ec96480c608002e30800641005311000e08b5fff000034806a080386f001320803e080098f0072ec8040,
]

theorem S0 : RSFrame.seg 52065034000000 52065034997710 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145510004544504154111045140000011510540104441050105140054014155514104504451105511541411155504115545154154105455554554551114144155455155145555145515555555145414554555554555545555154515515155554515555555555555555554555555555555555515555555555554515555155555555555515554545555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065033991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065034000000 52065035000000 52065034997710 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145510004544504154111045140000011510540104441050105140054014155514104504451105511541411155504115545154154105455554554551114144155455155145555145515555555145414554555554555545555154515515155554515555555555555555554555555555555555515555555555554515555155555555555515554545555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065034 * 1000000 ≤ n → n < 52065035 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065034000000 52065033991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065034 <= b) (hhi : b < 52065035) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065034 52065035 RSData.cov b hb hlo hhi
