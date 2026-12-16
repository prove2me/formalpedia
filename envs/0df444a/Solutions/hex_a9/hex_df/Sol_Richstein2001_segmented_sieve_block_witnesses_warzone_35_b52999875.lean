-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999875
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:56.716659+00:00
-- url     : https://prove2.me/submissions/ece24e2f-fe3a-4e9d-a9a1-cb54a041a50d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999875. Every even n in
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
  0x8000fb14e7ac801801e15c001e080029508003c701acb9001e0801997005db4803e7800a0003041bd80000c087eb7d000118801c02f550008408023dd004a88800808008c3002db8804c021d8000546f5268010802c11800d408fc48500002080048eada80006c67944005408016f9002304800e0800ad900182881240801a6b007e0084fa080052701306481f6c3852000b602c224006603f1a8001e080064d00397c804e0800065157a3080300800eef169f90801611310c00020801d3f0050808006d50a0c005ebe29d8005448ca50000208037f107b12480400802a4f0011c4802c182e4c0036601898001608014990e292c80b4025b24000808023450068a480100800cf73afa0480060ba49800365d2e8c001408006170a115c80220428a0000201d38c0042107cc8000a080119b01566c801e0b2098002c5a8a50163c,
  0x386e98002a69012c00086183c400e80a5c6c00ae08818630000d8816eb0fd24000c080346300180c8024080057702a48c8066021de0000e08f5f4005a080314b01e8308090090f18100001082a008012311d0e70824c2001380022d42b9c00b6080060700adf880a8503f18000c1ae0c0000408000c104a1d880020ce48c00048e5f0c001a08000fb080037302172900280431e8006c46a1f0005609d5ec001001a004000802be740010080023b0c9e3480780fae54021029c844002a49b630029a08005d503e01c8288276ccc021605298000440801a2d000e388018089d680012b02edc005a02a29000280800065080011b1e4f210008080017f08001e701abd1001e142c24002a080002f0e000080480400d0004e0774640006080049d2b29e88036046ccc003009289ab000014800c08046e500cdac8070,
  0x8e010700001c805404322c008a3fd4c80136947ba40180080631d003e7c804a08412f7000068836c0964a0003613c214001008005ad0800971002b2d000e021338000ca410a0000c08002690077a8800a570dbc0024080195108634c800604bba000a40800649710978806608002e7018254803008002a50cc2d48042412b38008a194644000a080259f01a58080c813819000ee0801ec50d454480860828c8700024880be0a0919100000c80c608001d301260080d8150e10000e120bcc000a0800595400f20802a0800f4f007344802c08a1d3b0000ac805e080179b0238f88128498ae8006408037c900fae084f80801b590109508008b0f9200072080bb3d00371c80120298d80036088dc9b00001c801c08145cf0000fc807a01b10000220977b8700000c800e0805c090020e0806c080098f6a6be8801e080fc9700373c803a08011ab1de6f880180348d800d401da400004,
  0x1f305c000c07c1dc000816e5ec002410dfa400124aef900016080040f02201480ae1d9dd8004a08001c912598480420800223533e7080160830b870002948026080092506587880040807e9d0093f080266cdaa4000c0831c910006648016065ac0002c080045504e3e880f40801d09001200802608028f701219c809a0800e7d19128080083d283000820801dc500f5c4806603222002d60800425011a6c83d808c736900006c819e080049373abf8804a1b275c003a080009d08000c504dd0100cc081a5430000a8806c1a9bb0000808000171d8a80808a0833ff50006d4803c0800f17082d9c800408135fd000c0c809c080c0ef0082a4800e59f2780006a946bc000a080003d0506e8800e080119b00ec5c804208000c5047af8802470aa10000a451d7c006e1def60007819d350006008037d5005230801c0569880056066e3c000608004cd021700803c2099c8008a,
  0x32228004208019b5242e24803404d97c0008084bf470001348042080337f004bf8803a3447cc004409531c9000014801608032090008d0808a080be9300218480360b9790005008002cf02551080b201f44c0014080042500ce5c807608012b90084a8802c080975b001a0080300e2b200024133108004c451d4000140811933001118801c01f620012e0a1c74040c0c8d840282080139100bd78811008c1080046656cf400423a4c88001408075000de0821cc10000a48064c5b74c00260811147002bc0802a0800d7903a514800a08088610004c8800608002a1009c6c80741944f4000402ca3c00b060739c009c1ba9cc0028076b9c001409b40690000148016b05020004808000c708001d312f031003208122f90002848082080023b28d0b8808008024af00a68882f40800cfb0041c0800a0802dc500051c8614080d84d000254801c080014b08004fd01440d0024,
  0xa42e780020045938000c14de0000821bc75c004208002950071e880020805f09000bb4802a2d2960007c0735a800560800a8500aeac8004cf645c000e0633b8019008425f5000138806e0519ac017e0801a3f00126080d80690f00338080624100ebc080ee1fab8c0080080079d006cac802a080020b27ea50800a08005f36493ec8024089773f0000cc803c080023908003c701cbb50054142284001a27412000066d02dc00300800c6d01b074802e081370f000498801e08146150003248086080121f0e9b70802a0801a350770cc800a11b9980038080158f004858804e4c810400043b3cac003e08f6c8009a054e6400d465230400642b4a6c00fed8b6d800be76791c00ba29ecf8053c0803fd3016fd08184126ac800200803be30022d880340800971066f6080786f3ff000740d08e8000c06de70000c,
  0x8297bf0007b88018ddeec800461cf914002408000713625748006398f58000e08218b700115c801004287c001a02f55800b27091c4004a1558900016088f140006902fb800c8246f58004001ee280042140fdc00300803f59007dc481f80510e402ee0924e4900004882c6080136d009c4480160800d0f015fc08038080016f08001d3020ad10028080010dbcca0080b636e3d40006699778004c08114bb0005d0800e1bfac4001e2450f800240817cb30000d080460800503007494801a020b70007c0844f710001c880240800623003930805c19af480094080010f080063d00f871001e08017ff00c68480c20800a9f04cb7080e4db893800120800ed50d59bc8016080009743156880200801915008128803a023a8403a208403970000608206080d45900107c813624844800f814b1d8001671c3ac001e0649b0000808005956d8f408034,
  0x1c1f6c00b20800b990030c0802a1d7f3c00063caf20006e080c88d0033c480040813799002d9c806208000136440d880360e857401b405b5cc009802842c02507ac67c003806430c01a20800397064920800e035504003a0809b510015908086080060d002b5480040801f0f00078c802a096528002a081511900266480021f54d0001c0806791000588800c3219c0005a6bb5240092080ae8f009d58800c094b14d000010807e08854e100003480fc82c06c001e080035992d6a0827608112ed004e5c827070d2dc000a1b0fc0003c08026f5056bc8804261047c0012080076d002be080600641a0004e025674000c081092b002f3480260800b6f002d2080280911dab0000308114080085950f5088110080526d037118819e0801a11000e5480100800119011cc4801e0f4fb00018080001f0c8d0080188f5cb000680ddc00000c08027170023a88180,
  0x1cdf4000c2a8a9c0024ddffac004802081401f40800d1f005dac8388423534003007848c00080808ebd00655480842aceb4009604bd6000286dc65000086d0240007208015910646648076a817d0010413cdf8022c8a4dd0001e25a2a4003e080152501d2188030080259f0077688022080027708499c80200738a400580801a030111248002886c40001e2bf774000409c2a4500000c801e03924000d2080003d08004e103c36d00cc100001d7dca84806c08008533242f48054034efc005008001cf07b33480a08ef35c00142e871c0018080bafd004ff4807e08f41000960800ffd00ea5c8466a903f800440868ea50000708048378340000a08081a7006cfc800c19674c0002081e58d000590804008719a7000030802a08500c900003c8008039b7400d847bdbc0184080654b000e04807a080fb1b000100822e,
  0x1ebf6400e608009590054d080fc02678800400b67a8003cd86840011008033cb00a82081ce0651ac00660800eb9002258801208025cf0070ac801608011a1065718801408028510191c0804c0803e09000618801222b93c0084081b433000b0480de3e2a4000960802fd106998481c4905554005a0801b3100f59881840a0c50009608007eb34e744801e08017330099d88042130e3c00020800095080050b050e61001c080093554eb08800c080138b0262508030208170002a5daaac00b40800067277b6c803033e36400c83653cc008416d5dc0256180f3000a4543158003a0a38cc002a4281c0002a08474f1000054806e0384b000600ee750006c0800c07007078804008002e30ca938801408025b103d990803c0888f51000098807604572c012ea84b500058080009d08000f103d861000c08077d5000a08801a0802cff0054f480220a77300012,
  0x802beb07f05c803609fac8000c080086900843080120c483c0002080177b000a78800a08004eb0bcc64803608005fbc30678801a0e64c40022083a285000630841001a03002a608011f509085480100295d4002a0f5af000260c1f981000004804666d3f800207b68f8001c0802a4f006e40801e051744002008010b1253924801208132410011e08070bc304000122dc5ac001851fa74005a33f37800b4080032907bc90803c2e5678005008024170072688076080d925000294807850e25400f008150c100012c8018af8f3c00320808d5f00ab38801c0802867087bd08014080032b004738800c08315000040802f8300cac88020080018d5a61a880640849efb0001e0808a07c83c00388f05c400220846ec10003188020085acd9000118824409051001b61fd6ac008c18762400720828c8006a080023b08002ef026b5d002a14244000a2,
  0x11f6a0005485ed38001e0ee26c0032d77c980022080ba7f0004bc81e60805395001d2880020801c3d08e814801e0800b1b0014788288dcdf3802be082a7e100067c81de08006df036cc080380805ebb000310803a080122b001ecc800c6de9b40068061afc00420840b4d0005908042d7d5d400660f68e0002a08035c3000484802e08001752058f08078a6ba80003608009850026f48012866f700002080152b03a61c8064080020900ee44803c0f26dc00242e8a74000c080132d00cbdc806208005db00282880040c5e800042080011b02565c802c261724007208003b900454080a0d2ee8000c2042124001056d0540104080d559000dc484c608002650089588012236db4000684286800e6080a24d00046c81c20afc78003c0331700030080189d002c50802a0801b2f004cdc80301204b4004616d67001146a435800ba,
  0xc9580c01da040b20006c0800bf500c328801c4ccd10005066c6b0000408dd839000018803c0336f0001210f73400a2080017f211158803cc58ad0004e08061e100030c820abdba60001a1828e4002a0764080072032fd4005e3c6d080014a97b100034080052f109de8803c065e50001e08009050538a4802c0807a4b001564806c0f0efc001008019490023ac806808012bf008a4c80160800c3100a78880600803d2d061878805408002ab00c0c0801a0801529181ec48096080036d2aefe0807002268000480802a6d01c7d081dc0df4a8015408000e3034cb0827e08020ef055724806a0800265035040801a02da3c00b8080157f00978c82a2061868008208041cb0006b4804a09eb40003c2df33800280896880038080c5950061788034080933b005fa0800c976f68000808003771348b880f00a22d8003c0804c670003208040,
  0x80612d0002bc800a0525a80014046280013008000fb0800935011ca10012083e3b300006c80320804681000718809c08025270543e0809a07a484040e08052090020d080900807621000db0801408004c7003d28800a161c34001a080139f02fa80801e080134f0015048030080019907075c801608000d3080011903b9e9006209b804003601f8c80006080d4f5002fec8022080128f0020e880600800f0b001c3880181245d80074080224f01bf20807e030ecc0046031188000e01afec0204080043f111104831c08011810021fc800e081d8130002e0804c08009d92ea8388032180000dc35474802a028810003c6e01380210057968005808446d50000a8807a41f53c0078269bfc005208076df000e408032080071338929c803c0801537001cc4800a08000c702adb08012080376103a23c804410ad7c002eccd27800120568440006041268007208239110000fc813801e8dc0338,
  0xdd65f80002897604001c080100304086c8036082c99f000060803208011e700115481e4513ffc01040800a9709b94480d6080001f080091d086ac100020460e400be080017f9fc6c0802636f8cc003012dfcc03dc0808e63000624806808002390d937c801208001e700e4e880b40803ea100dc0080400800b3f004c80800601b9cc0030539b8c0066598788002c86633000b2390fb400380832abf0000f4801603a4d0006201bcbc014208002390c5f5881b8100003528269880a821a88800f05ed128000a0801cb7004d4c80180800cc72968ec80080809739009434816c087c6f9000054815e08022f70f18e080b20778d4010a22514800ac059d30001e08001010e022c813e06a2a8000c04d580005c08042910011d880460a2264005a53bd280008b9a39800182b97f800720800d8b0079ac814e0580f80204080096b052ec08002,
  0x803263015a08800808010210038c8801c0800eb1441420801e080099b00af8c804a12f850004e7aeec4002408056170002b4810e4e66d00142025fbc0302854738008208003cb08003d700819d000c080406700093c80146e9fe401a40bc71c01ec1229cc0126193c1800400800119080092300ea49000609f9e3500000c80aeae8130001208002d7006e6480120801ab9075948805c080b639000230801208030bf01e8bc8022080100f032a48803e0809539010214802462d34c00340c3624003c08001a501c6bc803e79e2380004080028702ade08086080157f00f554802a08003f53fc5c08240232e4002c83a12b0002a08001c908003fd013df5001e76c4a000c608003970307bc82e40804db100140c80100233940032bc034800102c4ca800740800a7f0786408030080103d002ce0800a0810b9b00072c807418cebc015ac2b9b000680977fe9000020803acafadc0012,
  0x80020b08003df0171b101384e1a0000300801de1000fa08034080564b001638809e8d0fa401120808eb101162881940cb2d00478100002b0800053260c410066b732f40018080cd31000a44800c32b11c0002084469f0000e880164910ac007808027b90164ac803808010fd41ca1c801e092ae000040478980012080012505d45c80060800a99007308804801c908002cc38cc0000a08061c700033c809c83375400087a189c003c080309500082c80f01519240202080044900bc588002044d640042c03c80001e026ffc005a0800e21003bb0801c0853069000138816a08008a5ab200c818a1179f000540898941000048820a0804e4f01820481261dfa4800e40801faf03e82080146b0c18004c08001a3081ea080aa0683a4002a080135d08423880280800ae5020058801e0800943003ffc8020034c54002408440a100019c803c080d28b0002d48052180ee80090,
  0x80092f0051d8803c080a59d000300800c24b2980026056d6400101039ec005cb5b0bc0166080141b01db98828409dfe850000108024080cfcd000238801008000a70161b88042081da6d000294800e0800d3f1df48880e42219e0015c080136718698881c00803aa5009a6881b808001d351c39880520806253001194802a080043f32ce8080780801147001170804208098fb00f894802a391458002605ff2c0018080013301300c802806e72400500898fa700004c800c89d934007808332c00640806305000ad4800e080042d08007d3003561001e0801ad5000a2480cc04148c007603eb200134042f9801120802fb3004ecc812e9bb8f8001e0395cc006c4844a400f00802a6b0bfddc81a20bec8002120800083061fe480f008006110c0044801e080006743d14080400c63c0006008000351c7a00800e080064700ce3c800aae8bb00030064950000608000bf07cdc4807a,
  0x1fe78001403d450001e080004f05a33480360beb3800580785880026088784013803be7c01c08a57b4015832abb4047ea39a10001413275800061c7fb4001208156250003b8800c291760004e0211e4004c149fac003c051ec40036494c28007e08006adbe4fac801247d6a80042090773d00005480b402964c002c080030508007ed004c3d00760800151080055701c459004e2c880c019ac40cd800960805c1d0011d480ca72661800080826a8001808157c7000c888034080003b08000593b2201008a08019b10a518c8026080790100992081a208e56bb000024804808008e92de48480b60800dc70010a08088080184902835081460801f9d00da6c82d008005e7009a84807604ed980038051f5800040800c310081c0801e01ac9400320ef8a000100802fed02f400801e140ebc000c858324007a17e07800a0,
  0x9bf7f3000018815608006d300b9dc80c60619b0002043bbb00004200b6800329ad8ac0064086c30b00002480600801bf701bc9c8474084a7df00003c8008068dec000c08044c904b334801e0800199018bf08048080c6230023c0803a0804d9502439c80f80454f40018029c6c000603236000a2abe2e40004080038b012114801a08049030006e0802a027adc001c08027af0070bc80fc080051709105c803e04ac6000d2080983b00b29480ee08001d30988208060303c600050d964c0002a0800e7500107c807c0943065000024801e0800c830073f8805a087959b0000e481dad4421002f47f6b1803020801e3d002734801008bbced00003c804e080cc2b000318802c0800cc700e230804c08013492ffce8801a082a80b000074803688be0800720801843000a1c801ebc7fb8000c08000b50528208078049ab0004c08003fb2b46e8806c0800119080028105dd81002a080002f08001cd1bc81d005a,
  0x8000e9019cc883740727c0025e0803cbf02543c803c01a29c00d622dfa0002c01b1d800a20243d400060805d95016dc8801608006490139ec8024085cd4700027c801e0801837006fa8800c26d810001e080007f058c8c803c1c7a3c00180801087213bac801a0808821002af8801e3fefe4002a0802e2d004d1880a6080da9f0078fc802c147e8c00dc0800e9b00c9e4823a0801343076128819a0392bc009408007bb193fd4847408033a10029f480720800f4f4af190800608000c5080026b04c6bd001218a3e0000208015f700eca4803608000530cd61080463ff324004a13a9b0007e123a94001808003a990575c8010080fc43003024800808008f5008fec801208037a3061c10807c0579d8003c08003370188a0802c207c080024080029300bb0080d6086db290001bc81760acf28004e1e3d5400341dbc14007a5cbbd00022081594d001854806e08001f70243508064,
  0x8001df0f405c800608034f1009d98800e0800ce3003104800c421ef4003008001cf00d1cc80180802d4906416c805a623b00000c04a5a8029aaffa3c003a4ab7400624194538003c3ef5800018080043f187bf08008080156b020fc0802401b4e8002856c118008c01e310000a01b0b4000e0255e0003008000c11964008022080227300669c801e08021a101f3808042080cbb300030c803c08016f71c6ca4801408004b10bed5c80580800407332f94809681978000361e2bec0008080ba0d00053c801e7b8ab80054080095500dea08004080a153001398801e0800e95002304805a0d2648000c082b337000a50801208003b903983480200814afb0003ac803c0810e8f000604807012138c003814374c002e08003b3ac1ec8800e080201b09eeb4801e1853500036080032b0060ac8010080103d045a2c803e08020ed024c9880c60806c2b000284810e08009890c4480822c,
  0x8013bb001c5c80262195900060080028300ecb0803a0800acf0230ac808a0800da302659880960800a81001e3c8002030398001208037f305990c80520811d830001508030088590008408002950175088080080f8dd000e38821462ac6001100802921001e40804c08000491bf378800c0279300042024a44029608003011c94e0817e1b24b4025a08008f56ac31080183cbd80002201b30c002a3f5ec800c232707c001884ef8c003a92b440001408001cf0187b88030080069d022c888046726d740002080189d003ef880220228cc0062080023902aa60807008040310405c08258080045d043770810806ba00003e0801343015644801c037ddc003808036af003c9480d01ac88c01820800a81008698802e24963c001e080509f000ea0806c0808819002178811608ce4c00a8a98efc001608001a52c1960802a08033b902cc64800608018a700e040801e,
  0x24ec1400b20805f330010b08012080242900120c8026090638d0000408010080022d11016080620808699000644801218ef98000a42578400142a448c01ae08000c102346080a8544d70006008000bf01c59086f23e74dc00060432a0001e2a84340006080102b3986c881121b95dc0006891df8001a080e8330070e48004080163d034464801a13c8880084031190000a08060ad01b9fc8042080031d105ac8802c6da8c000125dcdac002808001912f9c34800c08223cd00084c802421c18c0078080089b0167f4804808010b1024a2c80b604540000dc08000fb050238800808011ef0ed6e8801630df14007e08093d701125080200800e5d0ccb50801e080052901a32480d22037d000d20801633002abc829813278c02fc058774012608036ad061438801c080090500a6e0801208369050006fc8020080018508001c904a9d5002a0800551531698801c080100f5aed30805a,
  0x8001a33791a8804008002f5022ff880320302fc002e059b080018080903b00367880300519780012080b0e900726c804808000fb080026503d5cd00322984c0003608000b503177480100801fbb099ad4803603e1a80086084a3b100029c800608004eb06b4b08130095370003805b7e003be0801d950aee04814039e4d4008808001851d29d481fa048160004e080969d0002cc80c6080007f15713880305cfa2800a00805461021d9880780846a03000048802408036b904a760802c0802629000658805a08a61e100005c8022080ce7b000390800c081504300067880265daaec00460800223377fa0800ca30f08001808002bd603af8802011a50800ee040e3c009c4be30402c4080194920dd7482580817ee1001fbc81a6080077391e8008006118744001c05c64c00c80b626c0004aab35c001408072b3000224806c1a41cc002a0800d3f0d52b08034080166d041a1880aa,
  0x800335008a10804e08004eb00e7a480540b944ad000004844a9f699802ee08015c5328d9c82a64fc4f0000a0801619031d94804408078bf00316480040800259080031d01f5b5001201ebb800180824a4b0001f880140801b0500277080060804f7b0352dc800429bdc400240801d3f1af784801239753000182dcf00000608006f1545d24800c0800a3900fb04801e1000043acf9e080480801a6b0273f0802608000b503a46c801245eea0000a08008e100bb5c805a1b24a800840819c1f0004b0803c080783d002b9880484bf04800c601aacc0012286308005c3e3aa000540202e80028080026b012c188012080094d0507fc80fc0800fd102105480a40364cc0282080065301c70080dc0800191205f088398065e2801485f7a380060024cd800300bdbe800260802f4100314c809008b155f0000348010083070900012c800201aed8006c080bd67002800800a080005908000df0aa0650062,
  0x800c250068dc83d80800abd02bb6c80504be50400160801597025170800e95970400364df97800fa08040bd034cd4800c08001eb080024100747d003e08001c1053800809605ffd40114080034708003b300ad1500de97eeb00082080011b0800137098455003619428000da08058ab001bdc801cad8fa4001808010af3cf8f4801a0802b3d01c070803c16f9b8000ac939fc0108081235b00161480900800821001f14803612205800380b7e68006003f7180094080da23000570805c088cc65000038810c17952001322cd23402de3c79c002d01ed9a001480800b114704f080720706bc00360800f0d0084c0805c60cef80040a850880024080010d0c33c0805008029050d2fa0801e22db0c00540c7fdc002e03eee0004401e9c8005e0803c01005cac8006047eb00042080251301eaec8038080210d030d04801e0801ea1081e20802808011a700c2108020,
  0x80035b2b2750803c080296901ce788018b0ac180014087419d0000208078080a7b100deb0804c0715c80132080422900053480920801ff300ce90806608008e90020b48102080048100794081ce4b7e3400a60819df30023b881a008160550023a880d20901840028d94d6c009208008bd00b680807c0806b59000ee8808a080033b32be24803008b41c100003c80c808001370800649015735006c072e6c002237ac28001a0323a400789e5c4c016c080005908008cb02baf500d804433401d005215401360802221001650804401f0b800460804b130121ec80aa0800eb1001fb880842e3fc0011e080b269004e9c80b408005d101faac800208219970002088012077924001e8eb058004008010b1072d98802a037fd4000608041cb000438802a08054a900d6a480440801021029c5c809622619000522820cc026c080f44b0008a4803ad62ea0004a080425b0009448006080035b0148c0809a,
  0x208d00022080f961001614802a08433db00007883f2169aa402d00800dd52ff9a482820232f0002a0545bc00040aa026900000c80320a123000520b2d04003608001cf0a6920808c08011a700d83880b204efb4001a085f789000110801021d050007e0800ae532e704803237bd1000124e373c00060b0800003a2aae0c00300803c530006548036083408d0006c0805008001bb66a2e0803a1df0ac00420800f6b0a8378805a034434001e0813e8f0000d880240800d8100f6f08060080006d6902d0819208031d500546c860c02259c00143fdd7400780802a97016cc4801c08483470000fc800c1543d4000242a6b8005a084967b0000a4805a080062f0066e080060800329025924802409811400d6020460006008000350800047105061001a081bc130003ac801e3ba290003a08079cf019a4c800e08000bf2adb208060080179b003aa080d89695f00040,
  0x56c3d0001e349ac4002a01fe00000e0800b1b0237ac804e080d2b300176880340560a0000608000c70a6284802008132050001248058080010d00fb7c802c12317c0010040e84004a08009a3001b2880360eb79c000ca2ae2c005a0801c19001220800c08003d1114a58801e3c3e840034080a81d00033c802408124bd0026ac800e086a0bb00008080044d5f98000e0804973001cc480580800f530085d4800e0a01c79000010805e080052901cefc802a1800007811c80808c0801a6b0014c882bc08007bb3fdb3085a0034710003692516400082787dc000608081af000ec8805a0801741011dac80101e39b4006208cab0003a080015100e31c80302ae244004ab47ef8003a08005b355c8b4805a03840000203c29c0006408009ef50d918803c08038e1026580801a0804f09002da4801e0800a216377f08024070c7800060800c616c8644801c080166d004134801a,
  0x5f9bd403c80811f2d0002cc8226080018d00f018800808014990888388084020e000016080008b0275ac807402920c003a026118001888d9b800b4081045d001ce08002080121d1b9494806402c36400180800c7700564c8060044244000e08019450090f8803cc52b1000b46c45280004085778100006080300459c000080a6f3000700805a7f012ed0800e0804609000e5c8018080087100b8f480b4030efc012408043e1003bc4833e080075100336882f80803a5b00250880c608044a100360c801a0ff03800e210539c004a080033d04a9b0800a0800107beb06c80260558500060059630008825962000120800f2903d56c801a1dd8080022062a5400420800017080004f3b8e0100d44033280078080010f09daf880220abe1c0008080008b0cc90480344b5e5c000e82ae70002a08007550049fc813e0e324001ae21290406ea,
  0x80069d234dd4804474140c017295fc58017a080821500300c8002080dd5300011080107559d000480800ffd3ae6c0800c080044500b718806ec22774006675eb000046a5a22400382eb1fc001e080a9870015b8800c0a14019000010801e080cd1f000484801c08006bb035e448080081195300013c80400800223006f3c80740801e4f00195480a00804c610066fc802c081144900359c80ba08148d300249881ec6e5a500486080f01700028480102054ac001a10d330003aa739ac000e1b6800002a082aa390003048012080065b707828802a082ab8f0002d4807831c9cc001e7cb0980118080043f1c6ae8809680c0f40024080741b00aadc807808024f70d320c8012078bd0002450170800440842c5f000080801601a4240060080044300f3fc800c05c04c0060080008901a40c80b00802d7100234481300802443001e6c8066a5c21000a4080004f02ef2880fa,
  0x800f0d57b14880420800e57459d8c83fc080460300213c807a0800241077b2880284b7f0800021174f4002a08386590000e0800a0800acf0207cc8026082f9e9000100805808136c90000f0801808000532b12208012080337f029b8c80120800035161c2880020804a5d000c4c80f00800529012cbc81ec08000df08006a301dc9d0316204750004a0803b5903008c806008008830e2bdc80b808016d900627c804808001af01494c80081751140072080396b0030c88028c4a718002008004c100c938802e0ebcbc003e10aec001b61d07f401920608f00010c66870004810000a3031b00800c080078da6a628801a080280d0ed82c80220488d000420802353003f5480420ebea8000e0804879001f0c80a00803623001a348066636b400020080032b024b00804e08224330000dc8028080035f004efc803641dbb802de497b9c02c8080660100d0d4803e02b7e00064080785900028880568468bc004c,
  0xbb08a8004a08007eb7a5d6c80240802ac500218c81080806f9b0059bc80420800fd10369b8803408005c91287c0804a5ca50c00280801369061e6c803208297cd0005a882700b02bc1000008808203767400200800761004f4c802a88f000007ead129c00b809e634006c08037a9001b6c8068080085900718c805e15f2d000aa3ffeec0088030a14002408111bf000a8c8020041b9400160800241086508804409cbed1000010810e05b8f4023a080006708002b3081d010010027120000c080013d0800611017d190120083e551000558803c08173ff00165080aa08077b300048480180800c9d04d8ac80280805e9f01572c801208140dd0003488014621830002808886000020826527000254802a868fe8004e0801693000e8c83540434ec01da1e76f00006080885101184c80820eb2c0000608000a319f26c803e97e338001c0801eef125e80802a080109152881c8038080041b01a1dc8022,
  0xc782a000ec08002d700af8880a8080121d020ae88012a02db400de0801a7d10794880e208002b300bed4807a08006492213208094167c5800140484700162b587dc04260800107061ac080b40806887001088801c32df60005c08018b3009908802e192d8c001208003fd0087d8804208150a70003b4804207dbe0005a1fb06c000c0804f8100096c809c61cdac003208016b5035f1880188a9db8004605ec740170086a475000104800c5c64f4002408012af3b50f48010080023903ebbc8054d5a97400600800305005a0c821206d490013c080293f077ad88174080042d08006fd006691000c03cb28003c080004f49b7208054080003d0763f8805a0804627001854800e23e4c80082080401b00725483660983911000018803e080033d01675c80220801d7b000858802c080020b080025f04d9010076080e3390047f4808608006fb0f2668804042bef800500802e33007438800c07b2f0001c,
  0x4b140c00d001acf4007a0e5550010008349c90000f0842208078e50015dc836a08001fd11d85880bc080251911daa0801202a08c003438d4d4004808000e9030774803222f9a0000c0805aa102b1c88028027d98001a08004250090ec804603a098003609598f300000c800608006ad006cc0800c080098504ca5880420800e8f002ed4801e062e38006802de98001608000b334e2c48036080034700cd80805c71eb9800de01b5cc00100bdd14005c0801da500a384821004c36404da37db6001e4080011550b75880441ea970000c080a421000a18801c02de40000608074e100d7f4802a27a920000c0801f510227e880600800af1001fc880060800ce5005f4c800e0800295a186608036b7ef54000c0801ca30098cc804c08013eb00daac8030080ff8b00036c80de0802089003c7880260c1f7a7000004802208062db00031880120ade44007a080552b005f808010,
  0xaf1ea0000408008bd001ff88014aef85000040801ad701b1c88048082d8e90000788018180001128d9b8c05408684470000c08036588804004e08404db00016881b208008cb005aec82d6245e7800cc0800ac10033b080ba081cf6900008c81c20f0cf8000a554574003c0c1ee40036080026937182080900800329008b808158036df0004608163c900069c803261586000120800fad0059ec80044fc0ec0036188fe8000608132eb0005f48014160a3c004e0303e8007606ffcc0096080611b000960801208002e301cca480ba39748803e60801d6300f9ac807608003730105908014076f4803422c785c011829fdcc0038080139f002fbc80940800161011424800c0802419000654802aa53690001a15be6c002209ee0ad000018801408002cf1ea030813208003fd18d39c801e08006798b6cf0801008001eb0074d0804203915c00200816f7f0003648084,
  0xf1068002a1b4b54004e080083f008e08800c080202d06654080d82cde700018080f367000120800602c94c001e1418580098080014b7615d8803c08e299900005081265f609c002808004e1029db4802c0800cf103fb548036087ac9900007080660be1fc00241b2d940084b49794016e65cb5800c4080044500ba30806c081230b00082880de0c0d5c0044081ee890004fc806a172560000e08691f300022c804c080052f004cec80020800139056798802a20bdbc000a08000e308001f7064b0100382ca4f0009647312c00ca080178d00159081c40b45380208415e48000c0800f9502f5e080320805a11004634800408eda63000054808c081001b000b4482820892d5f00002882fa0a1264003408000c125abec8012082f19b0000d8807e0928299000024801a08009fd316bf88060080279d0012988064080b9b70001e0809e05ed3c0090079b2c001008013d90097bc8002,
  0xeb97c000c039164003c262204001c271a4c002a09b621b000018817c02cde0007c08005ab26f74880960d89fc00980800a8102033c82ac13f10c00720800133046f1080a208202c10006f4801601a1600006080015d01323c805a089183500006080cc874ea8018e458a44025208075f5014c7881980a922fd0000088070080016702cb08803c080013d40cd408012025584000c02af0c000e0844e1f0001588040080002f080003b0d510900060801079050f7c804809e37c0018080064127af5c802c145bc4001e080010d23fae8808410bd00002819ec90013e54e7fc005008108c10008cc818c07ccdc003008474e5000374800a10000716244c88026088fa0500006480300f9cbc01e4082832d0002c485a21600f0001c01c7e800021036ac001c2c2c2c00260800823002b70803c080026b007738801c2da92000060800f4f0b577c8006,
  0x8008bf0161d4801c0804b59014bbc803c1fb4440002080006506833080043202980018080010d13ff988050080496d00f508805e080008367bb1c800c4c008c0024084c3f900012c800c0468cc005c725324008813e71400c0dd148c03c08003c403664a9190010402e208004c0807e610127b0800c2b7c5800203172d8001c08008db003480804a0d8d84004608003d7d33f20800818ebd0001c080029300f16880c6080006d08004c702dc0d00020808c8f006fb8801208324370003bc80220800665085c2080441db9880030080022d006848807815cd88001018b77800620cd534024c07033c020808068e10077c480620809023009bf8807c0800071655b0080480800fd91fa37080500800107079eb08136034ca4002c1000511002d2c80fc126a9c0232086bb0002a08019ed0995f4806e0a8380008843107000320804d33001b94800c,
  0x8000fb0191ac803cbf50ec00b608006df00f0a0802808008bd071bb08020084c3190000d0804e02f4a400e4080b69f0020ec80460800a99018720830208035dd003bd484b40805111000594802a08005573c1e60808a080019100aca4805a072be800060800aa9477c24801808000e37c962c80500538c400127158b800180810b1300012880121289540028080b23f000e7c80060896fc50000188006080103906e8bc801e080050900a1a080145b5ef8007211260c014e43b618004808039ef00076880c8080bee5000dd88004080e55700045080061525ec001a080329f019870803408000e5024198803208b652700001c804c16b48c00500806a910016b4800c0e6bf4005e28d118003261aac4003008027e301e93481fe08013f30012b885940801df903629080280801ad517afc0801296681c008608006b901c63080120801147005f14800c1a4efc002e08afcff0000188056106cac0024,
  0x344e8027e1dd464004e0afbe0001e0801a35016634801e0807ce50002f8800c0800269bddcf0803a0835a5300012c808ac61f98000c36e0700014171448007202aed400300c6134001e08b5765000038800a08004c700f1148030080025f0215ac805008000b523fa8c80e4030c7c00360803923001c00801208044530163dc801e08009fd005d2080a00871e000440802a25007e28803408040bd001590800c01c008004e08051a70005dc80f201c1a800520254340072080076d004ef083ec2bab180226083c07900018c812818547c004208010f101edb88004080d08100027080481ebf40007a9cb924003c3e93a4000c3c193400600801837005a8c8166330870003c080162500a218800c0802beb000960801e08037c9003624801e08020e316c128804a28f364008808046430006cc80445a8c9c005a08002dd1ccec8805413e860002e,
  0x8bc3b1000088800c08019fd0962b0801c0800a9300d068803876ed1800c4082d2bd000120802cb630980018080064d00a9188046080a309003774801208002b3006a68806e080162500cc4c80160803299000a2080e608005bf009d3c809418c2ac0086bf0b60021608003f105dadc848008006f100436c80ea08009f50177e08004235ea8004208605350001d480ae3007080020320398010e37fec40016080f2f9000930801208876cb00003c80260871c8d0001c080462e2c0c004a0e0c60001008007c9042780802a232fbc00144dabfc00160801433017118804e2a858c00440805d95025e1480520801c73000e108054224328000605eca40054081c9f70000848012262290005001fd3000601733f00004083030500010880a810b468000c207840005cd3d888006a08132a100012c804e6d79b8027c5f21a002ee0810b8900033c8186,
  0x80430700603c801a7256480022080014b02b7ac8014080401b00881c80a608007d30024f080cc11fdd8029008030e50004b88036080312d001b048052081e24100007880020800a81a7688480288d8ab4001a08030a90051208004080afa3002028807e0801a6b001404805419fa1c021e03638800be055c14000e08006110070a080720816d39000b8c80be08228070005408114080dae900283880f603f3b400180800f5b1b852c800e080ff0d0000e080300836559000280800408050fb01ac288012087806b000054803c08bb9c9000024801437b94c00f60a2276f000008812408003050c0a8081160812ca30007fc800a36c3c0002c1454f801320bd2fa9000004800a20bb900038080099b6d6d0080400800a974bd680807409b128012c020d4003520816a9f000414801a08072ef00368881660807075000714802a080043f30f6d880200801d7b064c18801610dae4000608031b1005730809008000f171f7308044,
  0x1055b401080800a99007fc480b4080127100158c819c0a664402a8024784022820aaf4019c0c48fc017c02ffb4002e0cb0e8000c08004270085508026080f8ab00049c80040803e5700b4848042080033d01123880120a73ac001e02d498000cce5fe0000e080058f0a9a6c80820800989041100804a0897e4700004480100806983012564809e99faf000b21a0a5400120221e800905cab28001209feac0032088b0bd0000a0801c080156b0e24b8805696697c004208001d36069b88054237b3003fc080022327110880421a8b8c00460803d1b062688801e0802ccf001a7c806e080083f43373080ac08025bd072cd881b8080b9d100954881b6081ef7700049c808e051420005615a4d4007285a210007008063b3019e90808a67682400200889240022080c45500022880421d1444007e01a1a800a40a148d9000010809a,
  0x800dc70030a8801808ba61f000018803e45b98c00541a92dc00640800bb72aad9480027d78780012600dac002208012cd07f0508014080016102390880341dcee0000e09c0ec002a12f6100036066e74007208399cb0000e0800c0800305038018802a0840d6b00005c80060804dd701058880645d62a00042080098f0081cc80b00801e4f028ce481c6083acab0001b0815c0800edb07042880420539340078601af4059c058d44006ac6f1380032080059f0bb10c800a080bd9d003c0080180800acf2c72d0800e0802065152dc48052080004f07611080080800067080010f02bf01003c0800df30152088054080669b00a360801e0370f4000a07173000920800337008c5c805e0800c8901cbf080126f73a400320481e8002a08000a32f67ec800a0800a8b1f74c080420803b11012a2c800c165e0400260814cf500050880420801471000c74800a080002b3f4d40806808010b10016108006,
  0x8003a1080064900a62d003c0804f4900b52c80a213d98800d850fc2800240808a0b0005d0803603bdb40128072b2400780f07ac0040080e6f30054e480140816ab90000d4806ab1ceb8000845b3a80012d7878c003a08000e901c56080320801247218d1c804609393000d20800b6510221c85828b1d78010a2b49d4004c080144d000e4c802c08111a30008ec8028350cac001a58ef8000700436e00012080028d018d4480680b26ac001c04aa3c002661b188000408374810004e0802602af740070080071f9c819c800e32754800705e585800a20b68a4008c08ccb9900001c801e0800f4d00e96080120d855400120800445004598801009a7e1d000018804408001f3014770803a12e184018608005ad058c5081380800191033d80801e080357d008184800c086b74009208021410016a882bc0676b0035608022a30019f480d6,
  0x1471d40078968cdc001e081a1c5002058802a2a1974004839b3dc001e08000fb049998801801d89800020c3e24003a01b8d001ee0802c2f000544805a08553cd00004080d203d58c002e080abbb000e4080201a7e800112137b2c0018080028700be74804a08013930132e880c4086984700015080060804e67034e6c8012081930f0003608092b0bdcc02be06fa40002208039a704b084801e08320b30000c080061819ec0008087db190001248046080ca55004098800c01ef000012080010f0308ac800c235dac00140efefc005402059c007c263934012e08000a7080010f11eea1008e833dfc00121b7ce0002a080009d08002590ceae5047c08007550030d480de08030710685b880463cd91400501285fc00062605a0002e7274f40054c584dc003c08060bf006624801e791e98005a23a06c001a027c80002e,
  0x80352d0185188036046b5c00160f9240005c80caf8002e080800b00255c802402fba4006c67d85c0014123e54012a080201b0dfc50801e069744003c089b8c90000b4802a080475d023538802641fd5c000427c72c001a21f9800096102afc002a074f0000d20283c4046201dfc8005a025534000a0800cfb76bed0801e04e7ec00360738a800061bb2a400240800b99207f9c800208033a1003a90800c0ab36800580811a23000558808a0915b4009608009430490988036032994007e0367e0004a0414dc0042080119b0b0158816208006a300912480ee02f4a8006c1d10f0004e08f265d000024800c0800709326f04802a09de78001212582c00260a48d8000c0b84c001ce4f21ac00c414493c00c096eed400f80898047000074801808017bf18e57c801c,
  0x8000710331b0801e07b5f40096084753d0001c88002080b3870095bc800601a6f8001206ced4001608024af10d088800e26ba0c00b4081f3630000748210082c3db00010c80120803a87000fa08018082303b0000b0803c080b2f9000358805809dea8007eb430b4005c0800371117e5c802208bb9002fc079d4803b808003e54e18a880140fab40009a0800e1d7b902480140471a4000408259df000264801808000bf02327480020800d3d005d68801e127ad4000a08077b9014268802cbdb6000036081d84b0007048028081f0d50000cc801e0806c350044588006272d0c0048080222b00e22c800e080045d2e52b0802e0800e8f45df44803c080008901b60c82f0081619f0019f480428e9eb800065cbce4008253a2b800aa08125f5004214801e10f61800220864def000024801a080011908001e700f20100406e17800098080289700401081e40810f3f001e488074080074516fc608324,
  0x9c6c7000520800269134a24806c06033c00061f1088003c08673e100009080022b825c003014a2240040b539a401340803cdf00bb6c806408000a7023fdc81fe01af4000500822ce70000a0800408073bd0010088054080041b0c8c10800e5d7984002808016751475ac8008096d34007608062950025c880e609a35400061684d0007c0666a8001808006fd00460884c20b339400d4111d2400060825b000a62b9d7c001808a59ef000084802a734880000803833000400813ddb0035d0803c0804a810003a88002a121d4007c0820ed300041480020802419004e9880ae09d87c00600812c6b0000dc8076079cb001a00800f5900455080280d1be0000eb2c414003c380b0c00420a1d2800be4648a400380800a63004b8c8274080035501de7481c4026f5c01cc08002770254f480cc14c0dc00c6,
  0x92cb80092080021d08002810074cd005401ea34005e05b44000321d5a840022137cb8002a0809cd9006ef48078080045501d5a48056080e14f0006b88028080015b08002d701ee89007a08044c900abc48006047558002a08e174f00001481d4080245f010394801807285c008402eeec000a08006833ef370802c0a4ab65000008800c08028df0aee2080ee085481b00027c80ce469018003608039830009a4803c0cae5c005e0800e2f00355880480801afb051df8804a1a4a0404fc4ab6740008084c11100020c8046080016100e2b0801a08001cf258a0c8004080030500f5c4806208009d91d7d10805208004190103d48012080387d001608800c0815d0002008053470008b0801807bd0000701fbc6001ce080189b00174c82b208007bb045c60801408013af00e018801208001d308005270154b5005e08047710004c880500803085003e48813e6d9c9401ae0e4720027e02a31400121370800018,
  0x3cf0a80060083dd800141d380004e643c8ac02ec08086b3000bdc80260f55f0003a04bd2c00180465cc00066f04200018086550001a080a2830063dc804c0801ab110410c80360800f595b9f988018080024104d268821835124800161b687c00084489f400047b1734003e08005e700b4888046080e1890003cc804402102c001e08024d70247888060080038b0d65588060080368b003aa8807c08005ab174f90801402e2f80010083d3f3000048801e0e351400321bd01800461e917406fc0821deb00017480300657fc000c0801aa700bdfc803808063b30022ac809019f19c00280827bab000f84804408001c9795194802808013433b58e48080081e7e10002848066082b0190000c8800c080094f005a10801224cfac00040801c331c5b7c800808032ad000ee4801c080179b0b6c4c803e0564e0004e0800943008c14800a08007130420908054,
  0x807edf0013a482647f4e5c02520afce000380829d07000470800403634800146038c000420c086c001e08003e5a6eb8080720814e8700012480280b4dbc001403ccdc002a080153d026a70803c08003a9076688803405eb3000300803b39002a30801e5ef86c0062028630005408011a10347c880b2d8aaf4011a123030000808011a72704c08078080c3ef008e30802a084a9bd00032c801009a626900000c80ce08002dd03e240800608096c100097480180377cc003c0800a130036bc80542c7e7400e81d6a3c022a0361c003600801387015100806427280800420801f1b018c0c801a276280003a08000a31d48ac800608006f100450080680f45d00040080029300aef0807a0bbf22b0000048060080003b163064805a080296f00f398800a0804a230066e4800e08030fb011cf88012081fff700013c8058080018d03bd6c8032080444b005aa080222fdf0c005a,
  0x8812a0016c080023303eb68831232e8540056608c1800280f895800900877fef00010880120832a4900009c80a854f54c00aecc90a8004408008bf003a3080420800d7904c19c802a07596800125d4324002a58d0e0005e4be0dc004a083bf1d000070800c4ab528007808018070580e88046089c06b0000b480080809f9500067480341f647c007a2ef330000c08061f1002228811208000f100f174833e1b2e1800600800815008a08802e080016101550480d457a7d402620597f00066081dbbb00132c80b0080031d00b98c8094083306100027c81aa081d473000828801a08001cd0498f480482e4264004e035f48000a0803c0102a06c802c0246ec004c96120c00680853e87000034805802e1c400080802ac509649c800c15e81c003a08001b118cd388044081040b0001a0804808005cb17c7d0817202b9bc00f20819dd70021f880be,
  0x80043f0d54f0809c08b4fa300005881a20800dc70165548014080b111001f848078080486b0037e48100080fbb100018c801425409c0084020954004603b2e0003c0520f8008a1e22a4003e0802209005c0880a00802653006a6880200805ebb003d48804e0801727003b9c80280800a3d02cf4c804a02e64800183178a800045ae5e000388007d000700800829008f70805008086a700fcd081e0080380b06d790837004b0f001ce01ab8c00ce080aa8d0018f88016089289900003c800c0802947023b5c803c093bf4010a033bc8009605af5c00040803121000714801412ccec000603a7e000280806c91000390801e16f4dc00480801c2d001cd4808cac844c009008212e900023c80120800293006cb8801e0437b4010c084ea9100003c801808bf9db000054801408fab0d000044805e3669c001760802f290b04348076080095900d36880300802f05000c188074,
  0x80020b465940800a0803feb005de4801e0850f1b0000308014021c0803c4550440001e9d8174000208b35c3000080802408023dd05bce880825dc6cc01e833b96c014e0803f91039df880660383ac00140800f0b00b95480062ed0d8007c0800191080048b0178b100620800565060b5480880802eb700294c812608014710018308078243fc000380804c2d0011b0802401c4380024080064703bec08022046c140074150a7c0192029fb0003a08309a90001a48030bbf23c01d6047b9000a632c5ec001a6d079000c0a711d0009408012230830b8801808032f3004908815008003fb00dcc88138080061173a178803e0295dc003608003010bc9608042080041b00667c803668d790007e0803d7300f48480c408003fd2efa7c800c0800b2d00273c80081c460c0028080003b0655a48086081a6ef000308808216a84400e408047890009b482fa0814077001ff8811c,
  0x800241cbbbc080120800d01098094800e05e40000060bb95400043c23c40062080254f000ef88010aa1708000c0801f390116708012080035500699c803e08000891984d08030085b33900017080a004bb10003e080311901228c80de08018b30a547884380805171001198810008105730037f8800c08003b30928b0803608165b9001c7480620800b5d029d4080588f2410001408007370586d8802801c548002607deb4003c26ab8c00223c8a30001203788400b40f53ac011a0803a6700d7d081380800e590872a08096080036d00f36c810e080536302efc8804a08006170a40e4801e081eb5d0005988082546da4001a0355d0001c083755300004880f80800125042838806608036e907007c801c858d7400e638885800fc0803b21001c6081de0801a030017ac80320800199013600802a08012fd261c14802887cda400421a6fe80020080099b027268805e08003df045aa4800e,
  0xb6e440020021afc001c03ed6c0042127bc0002cc7578800360c115c000623959000400591900030080028308003d1014911001e0430bc0012234f900038080047f00c640805a080f3c10004048118088285900008480c2080c34f001bc880a0b6b4b8000e61b794002e1037a0001e0803cbf041a0c802a044d9000f004cb3001b602a9e4003e0d5458010ec9a41403520f5c58002c07fe5000600801a1703b1508040084a55d0001b0804e0824f5f000174802a4ff50000740800dff5d7118805e03498c00320801565004dd88094a53f30002009de0450000108054040868002804b378011a08007db391e6c80f854350c0046080135d0069a8801a0b494400040801499033444800208004e129c188806408315f70001e08098082ef430009708222081c85b0001e482aa631de8015e080098f006f04808e,
  0xca35a800440f83600046080096b001ac480ec0a4fd400962bb730000a080013d56ca3c80180807e05004584801e085dd3d000150803c081961b000fa8801a08400030000a4801602d348003c0801c4504344080481a11b0004407703801bc1f0f10015008023c500a7308058047b20002008083dd013e20838e1f548c006e08004811fd4988016080801500b604803c2bfd94007ec8a948003c01e3300056080314b053cfc801c08001f302c6c4823c01d6540064080285b0026dc801212b1180002b80c6400280809e2d0088448008193564001eb34388000c0f8ef0005e30a35c00d40997eb1000014801c01f524007408032cb001fb4802408005bf002a1c802808201670000b4800c16f4c4003c080019108001bb0343bd0074b68354001608000a334edb0811c23f0f80144079fd005380802e010a07a08068020510000a,
  0x80028700c080801808008ad1675f080b2082c8b50000cc80060599a0002408071f50002b8806e0800a6709839c804008000c508001af05e64500c807ef940052a5ff780044080c27b006080830408003fd1b361883ba080057700da7c80120800cfb006de0801a0bb252f0000048034080d8f5000ec4800c080166d000abc800803b27c000a0b15580002080529d015704804208000c774e1808006478edc00a60800095080024b082849006e08028610018ec803a084f3eb0002b883e407a3700030440850001406fc88001c08001e702c1f080263577f4002a0798b0000c082cfcf000098804808067cd00f2988036080666100106480d8684f0400f68bb50000783ad5900238081725b0007e081ee0802773015664800a565530004817ce200036080354102ae1c800288e05000520319140042374928007e08001670f45e4807e08731ed0000f0800e31235c00ae080c96b0014688178,
  0x55f44000605f0e8007408c18250000a0817407ecc80024080028100ea70807065dab000984a7020008e08110c500282c8150d5438c01e2080271700baa080a2611914028e0800107119c0080fa6d5f6c00540801297039a2c80200805b2b0005ec801c07ec3c001e0806c77000210801e0800bc3003bac80060800dc958a2388048d616b80098032ee800460800b29862f748002110938005a03ccf4000a0b6f10004e08021c10036b48024080298f0045548054080067f43e9fc803808023f3001724813038c6f40002082a1450002b0802848efa000441922a8004808001b119a248838a081bc9b00010483b83e409c00560e20580024082883b0003b080040d69c8000615f984001e0800a990077408044086b94b000098808e02d2c40018046914005608027d10208c08010042ae0002a08086c300b9c48024080c37f00072c8002,
  0x2e8b400056086d5f700008c804805bfc4006cab908c00a001e56400da080010f011ab8823e0983e1500000c80c608001fd1167f0800c08030b909cf48805a07b2040132080003d041d0080783779d000900800359005d30801a0800c3100133c805a080060d058f7880060bf38400301df4f4001c0ead44000e6b7728004e0805f35014a4480ac01e89400ec1c896400466d8d500008080046937ca20803c0803701003c58802e17c12401ee08000c5019010800a08006d9038fdc80680800f430013648060082ebdd00016480d20d499800e80800ce500aed88320bb5c38000c0804fa90011c0804608c16030000848032531e90002e069114001e053508015818132800b271451c0036080970d002bf88006080113900a2e4801225210800f21966e40058080039732c03480148068240006066340000408007bb3be12880d2,
  0x800e59006e88807a080015d061b34811a06ca90024442aae8003008023ad00133880e402b620004235ca9c01a00800e2f39748481f2080085d029828800a08db463000024800e0803ae506eee8803a080089f00ff3c802c0808843014a2c80300800f0b05966c81b001a174007808004c700b35c80240800c0b009e5c804e0811e910020688040080013d0a69088044080049d005aa0809a07fbb40024081819900021c8030080094301b54c803608dbb17000018802609cb4402bc287c4c010208000df08001512cee91000214e4fc002279d1d8003c02415002d80c35e000940804ed7009678802c08b433d00002080280800347011eb080080873cc7000040802e0801bc510c1f4805c1d9a5c001e08000f105401080b8080082900f18080140dbe78002e080029501584c8020b35bbc002e06fd2000060800a7f0037d480da08007616bb060803ac4af040030987b1c019408004b1006cf48232,
  0x800e8f0020cc85a60800265076430800a080006113d5448012080002f062508c0600fe8680006080035b0388748018080af2b0006e480180287ac00aa249658027c080013735aa40803a080009701fb54805a692838000610326c002c29aa6c003402028c003c0801a0500a56c80301ec6cc001208003133aa250800238ba8c00348d52bc005409b04c00ba022a580014080c2cf0021a080043d37e8002008017bf009628814208002398620d4802a08000c102628080440aebc2500000880a20801c9905a89c824c08054b30006dc82264490100084132fa800a8083e60f000048813408006490174d080a808534d300004080fa0812ab700081c81080800da31facdc8012087460b00016880080800fa71f7a88803c6eb91000520f0654011a080015d080044301429900bc6683c0000a080158f1e6dec800e01e89000120800277080037100ab45008808000e344aa14c0ce2cee400004,
  0x2e6da000f808021fb0027d0809c0800151080016f05216902e00dda1800140e0bf00048080019108001a5031a0100100808c1d002460803e193804000413d4b400080804a870013f480700803b71000714807e4e45300012090651d00005480d21738f8000e0800b2304c9fc80100809e5f0009b4804a8d6f28006a080038f080094f0045e5001e080f773000468803c0801613001290805c7811a80070345fd8009223172403240a7af400e208030d10033d8800e2c23dc0006080020904fbe080ac11b9080078030f48002a041acc000808047290470a4805a080011927b5008112a50e94012004c8fc004e0800f1716f80080440513c8021c02e9400084112ad8001603524400504807cc000a08001012f7cd8805c080332f054820809a08001e703a1dc802408003cb02972480ae050508005a081cbc500033c803c0800a6f004cbc800e0803637000f8080a2,
  0x80032945c42c8056051fe0002808003ad0168f0801408004fd03bee88022080003d05b17c801aa9759000900809c01000770805a8fed2400f4080a49b00042c803850e7d4004e0b460800a808001c100b3388370080038b011f5880c0080199702fdd885a81be108000a08593390000b480320c44f00034110d18000c08b22dd0000308014082588f000128800ac518ac00127fd7f000420801d3f046e0c805029635c002808002b300e01c8048080042d00b25c801208013c31921f880140802479001c408006080b50d002da48036b7308800420c23eb9000004803c080017f018aac803605a9e00046080011b080024b04a37d00c20eb7f0004c108a08006e4855b401000810f070021e48006070350000c080092532bb488026bab60c002a08005810914f880a20809b1700104c801e4ba44803dc080023391746080f212fb6c000605cb7000041437480024,
  0x8010fd001318801608004eb12e88c803e080013902fba0802802aa500080080184d00ebf0802a0800cb9042f4c80580800095054eacc00e1b0d70001e734d4c0072095ffdd000010801835f420007008001a3009c0080cc02f298019ea687740486080015b0b05e0800e080d43300476c80060d15d800b20fed3c003873d7ec000a4de2f0000808008e110940080340e36b800da476bdc0006083c8950005d8801608001c10800283033b9500da9c0128002a0806e7b0003348018080085102729c8010080065b002724802c080166d06812c8024080e98f00170c8022081116d0030f0806c08001672479c8805a0432cc00a8079cd408ae2d3b78003a0859c3900021c800e489808007808089db009fb8800401c350000e019fc4001608027190c02288072080079d07e06c80240804f19000804803208011690064d880040807969000510801802d720001401d9a80016,
  0x80033b034fb0803c0804f85004db8807a01a2e4011808219970000848008b9e91c001208008ad068ec0801c087fa80024080102500a74080800760400030080098f00bea08016052b54001e0800f53011b08806227c4dc014a0803703000be0830408002e76afcf8824c0800ed1013380813a0801aa7006c74801801c834000658cd3000220aa059500000c80b4080096b0057cc802a080003d23e47080860801697066fd4817a080082303b4b0800ac7140c002a08032e9054348800e096754b00001c8046080022d0800757008dc1003c037218000e38b3e4000c028c24002408021f10024f4801c081fcd3000114800208013f3023c308012141d64009a0800b1502a3d880962690ac003c97f494018208030c70890f080e801a040002c06120805860824ac10001d4800c08005db0b906480c015f27c00260fca5800820805f2700c684800e0819d17001a08809c0803145006c20806c,
  0x8033070063f080180800d87734b808002080259d07c9ac80120813feb001078800c4c93c00016080022d05385c8008080062f025f1c800408010b10030b4805a034b180062035f3c00460da4d800de07f1640536080163301097080060809da90003448004080156b0010bc800c05cea4000e080d48d00021880ee08000d3012dd48020168d0400460800bc3002fa0800e0844c170000d4800a67ce9000201e8e3000823e9964005c08006470b724480ca5db8e00036aaf1840006031368009caa2ad0019a081f7bf000a3c801e08009710a0f00817408016ed1799d8862808592c1000108801408024bb004ee08070080011b14c940800809e7e6b00001080340801e07001ba8800c080011903bcd0801e2afe64004408010f104174480180802fb3000d54805e05f580002a0801931076c1480365774400050080004303e4a0803a080363103a86c8074036a5400160c8c580084,
  0x80022d17f1e48068085075500010c801cbefd34002026a634002a0af7900010627e10008609ec54002205e440007a08000df031ccc8004080a1e300420c80508ebe84003c13f67c03ba4ea2b8004008003b986d0d880922a885401ba08015bb005be0808a1fbdbc000e06161000100235b000180800161080018d19092100560801d5d035c6c8048080202d083a048072080275f000800806a185d6c004a0230a800ee02f3ac001a089e3f5000058806a0a7f0af00000c80120248d000780edea000028e297401020801a170029a882f40dbad001c808002cf01382080585eac70005a41bd94000c08004810be20c807e082a2800540800059c1440080180602d0000e97123400700800757018b7c81ca080c55f0004c081ae33bd540062081c8bf000320801c04ab98002c9be7b0001e185f0c0052,
  0x8010850c6cdc808220abe8000208169ff0001ac801008016c3001494801408068e100059c808229aca8007e08032cf00617480182d6da401c806a7dc01045738bc0064071d6c039808039a1001afc82861ed200000c0800e9b088a88800808000c73c8048806c08001152d17008052080281b00542480080800971004fdc800a287fe8002a024fcc004408014bd00223c808e08007c96b8140800208114a700079c801e08006b900d60080d208009ef6d6a54800608038b700a150804c08001f34c53788078080476f002c28818c2000003c279f0801e08cd9bd00003c8050080096b022e5c8066a169d801d80800053043cc883380800dff005008823201faf4002c03c5a4005802289c00064a91f0004a0800755109a84805808138470008ac805008056750009c4801e0800167a8bbf080a834630000423ef44c0006334eb0004026d8d0003c08142b5000ee8804e01ebac01c8,
  0x80834101523c80281e7c1400663ae8a001a60bcb0c008208009a35db370838c08002390113c8809608001c15a18748126100000d15700081e64d452c002201e0300018080004308003fb0a7341004a0804c990022cc800a08001eb08001fd063a9900060998cdd00002480067dc7000026086386900010c804c02df84001408017230fb6fc80e20803ae500081080cc109158001408038cf002c50803408179e30008e880440804fdb00968080040803ae10006488042080023327e24480540faf44007a1d56d8002e08031f705e07480140805e7301264c80760e1c18024e0803b530012ec83063053c001b02ae3200286080166f0130ec80021866d0001608384f70000fc805a0805615009f3080080802273047ce0800a080017bb69a6c80120800449031d5880980821c4f00041880245ce3f0001608048a10277a480120301e0001a0808eb100ff9480b80827d610000cc80841d8134006808007c308d7048024,
  0x1387e4005e21ac380006437f34001a2bdc68001c08019450c96c080240803983001d28800c16aee0001808014a100c810800808002a101762080240800d2d001a78801001c518004e8eb14400c6100002908000350c9db1006e08717c005819536c047a08021e501a43080240e143800120845f0500006c803e67b3f8003c0239b0016634cf14029408001d3080064900942d0002d643180180080402b045a4880240800e09002f3080180800a570235408010a752600008080495501f3d0802408001eb008a68804c08003a900cf30803c08018ad061d288126192ffc004284b868002008038e10229a88012080788b0020bc8030086931900005c800604fd780036454c4c005402dd94002808005d1069fe4805a035100008c08000490800257054f29000c03385000400801ec700ff308002080387d00b554803c0800fad015acc800c0806c1900522480280804937012f9c8038,
  0x8927a000663de654003e50eac8001c080038b4d5260868608166550009ec8076080664100c6788038ac563800280e4bb8001408004cd2a5e00801c08003131b0bb8800c08097870023708044049a18001c08000b508000df02ad510090080016708002cf02e651000804a8c0003c0801b2516b9388136293f3400020802bf3011c488036713c740060080021d08002a1009975006008013490d35f4807259c2280022039b9400060801319000d0880564ac98c005e08003f114829080eac6fa140068024e9c001008078dd0030e48014080968f00ca8480360802db300dac8801609e0f4024e91add00360279290028e01f9fc00128259b00058294d80003e080d57700418c8066d91528001208009250148ac801e081a663000848801208032150021a48022080044f024ed0809808010730146c0801c044fb80012070b0c000c029dcc001e9dc05000ce,
  0x119318026e080280d00d01481be64f2d0011a05603c006408001150226ec809c0df74c0036043590006c0224e800260e5f1c00ac080092f038d24815208003a900ddf080246db9b80018080fe9b0056a88010080312701b3a880680298b8001e0802c8701fc9c801603d680003e085584900002c81c204168000e2081e0530004bc80180f453c000608016eb25ba808038081bec3001e1080f608019ab0ff064807c1ec05400a8080158300348c84a60815d45000490800a087c9c100006c8146029750003c01db58004c080353b05b6e0803608001910280a48068026924002a08115d9000130800a0800c41635d0c8068080409100b26c8040228ad4020003251c0010ac5864002a29d4c8002408003a100e4908006080044f021c0c801a08029d5000af0800c0801a3f001cb8806408006233540f0803e2e285c005a8a31a000221d5e24001e,
  0x7e4e8003cd3d590002e6f279c000608015671f5768800e461774004c021a8c00540802b33078c0c8006080cd67000de0801208001a3b4d4dc801a081a3f300036880786e3bb800a608083330006fc806e1ad5f0003608005ab00febc80640386c4000c0c4914003608000e518c8288090287088000c08003d11fc98080120800517015774801a0800427024fc8808a02bbac005a0805c0b00f9208016b689440062080017f00d7b0808214b74c00421cdb68009808003771fbc88810e0801d41001d2480a262d9880048080089f0c7b8880220803e2f000b4c80a208161710003c080de08b2067000024807408007b5202f5480463a3cb0001e080ff850022bc804808009c7024414807808220270008ac808001aca4005a08dd25b00002080160800f25019884800e0847cf300026880540800be9294fb08022080010f06e5bc80120800397004998808408000e5088ec0814008195170001c0812c,
  0x80059f4c086c802a01f2480152080371b00435480100800cb3001ddc80e40800a7f335d6c80f60801ab9006c60802a080138b0292d48002080062b1c4e888012048b5c000c03a6e4004224cb08002e080079d0941ac803c080402500186c80ba0800bf50300c0835008009a978d3a08034080010d038658804a0df39400cc080186724b0548178080201d03af2c828408001f7035e4c816801fd0c003407b084004808025cd0535ec803e0801db30024b080425ca74c0004857c04006c080021d4a17a4800c08074ab006534801e058fc800140800851002c90801c080006b063f7880240c303000200800137104690801808004b10a8680811809fcf000d8a489e001100800b1502ee80808409f8d8001e96e20c00ae0800593004660800aa3d9340018082fc090007ec803e080091d001de080720801931000db480220895a950000d881047c6d3000de08034bb004244845a0802bbd001080802c,
  0x28076400668819e800500801223003dd880120800815040f3c80100803b590150e48054b191ec0030068b8c001e08000df1f0e0080080800827007af080460800f0d4dd6b480c0080269b06633c8162080201b007b6085a008003cb013aa08032027dac00186d2ed4002a080064d104528801608278b10003cc801e034d100002080277301cb7c801807cb5c003c080062302c7ec800a08b3c830000908020083071b000230804804ff00003a08056890007bc808c18ef5c00340803c85000a2c81520800a574e2b188034112e0000800800c7708e30080fc12f488000c2a0890007c08043c700d60880720e9a9c00020804e670019d08018627c2000d808011a1029710802ecc7d4c000e1ab3d801da08028d90db884813c084de55000144828a080125300a0b8806c08012bf0cf6e0803a03ef1c001e7525b0003637d10c002c263804006a04c7880036,
  0x75dd0002a08012cd000dcc801c0960fc000613ea380032032764000a0827d6d000060800c024798008a0824f070006b4802a08069e50010e0800c08015b502c0288080080027702267880343fa92001820755fc007c08bfd3500006c8030080035f08004eb0088a500180800c730016ec80c808001af08002b30204450010080078b002ae480020d0be0008403c2d8002e080a597003bc4803c0800a3d014d0c800c08006498b7b1480a80a431c00144bd91c00d004524c01c4081eac9000d3480040646740006080111506f4c8800e0800dc706a564801c08008dd004af4807a214910004c080f7a5004a88802a042714000208001b723b58085809499800026081ee770000dc8048081c73900019c817a08000bf046e1080a2080d17100046c802e4d1b70001808083cb000420800608017b90034748014080d2b30002b480360803d2d003ec0800a08054df00c21c80300cc9fc01b802ffe40034,
  0x565a800060800a5701802c80480802c5900481c801e4c31f0001208322ab00019c80780c89cc001e0712600022085852900018c8060080e1310002c480501ec9ac004608046450067b0802a08001cf00bff4803c087960100003c813429a58401783a1c64011408000b505715c8518098f21500001c803004547c00060801cf90451888048b80fd8002a9cafdc004c080b9f90061ec8032080307d0341a8800408011e70175e0805a47478c002a84fc78003c5cd42000ea3bde1c0002080033db94da8800c035e90004608005ab057b948012080dfb5004ec080200f430000a20802911021e0c80120801633001508800a0ac68e100000c80480801d3f0023c4804208008a563d5308054082563f00022880b00800061162d58814a080e4530001cc853aaf8da000160800e6b0e1474803c080014b00f4ec802a08043a50076f8803808008db01e698803608418db00004c82bc8af9fc0032,
  0xce9b8c002608005ad873d9080960e3954000a43ca1000de080ba410004bc806e02c8b80154d8f6900242080063dda6a4c8076c02f40037408016cf002368800a0800e7d0241d48006a80ee8003c08008dd1553408020039f80000a0252240104080170f042964800c2a46dc006408006a300ae0c8002281a80000a0814bd30013a480425afe88001425e2c000308211a000223041640026080046300587080580802203075720802c28d3d8006c08000c11ec0d080827395240098484c9401cca12b6c023c0800d8500737c83c00800269012d6c80a80c48ac006a0800955002bf880363a19040002176b48001c37ff2000745fee88004208046f9003af48010080298f073bcc803c08007c900e7cc803e080061f003920805a0707bc006405ca84001a029e7000280506a0001e08043af0025d4800e,
  0x8000e501f41c804a0805147024730826e4ff92c014a08006a1518a008108082d2470001b080929ea2ec000a0c0bb803020800d1f01dfd48028080325d001ca4801e14ab58004a08012bf09a9dc80fa08016190094e0802a080f72d00012c8032c446180012942b24005a084c4c50001d0800a080fbc500069c806008066b500660c8074080163d007a6c801c033a440068c5e334004608002a1008040800219c5ac001c0800853024744803808003a11aacc4804637fff8003e08084e301174c8078080035f4d4bbc800c080b8b700b65c80d81b043c0078081f4ef0002a4817e08003a924fa68811008020c30169488276080177b0694548076080029301545080c80801a7b075ee0803c08699fd000028800a0800d790015cc800c03171c000c08007bb0042e4803809cdf57000014801c050f4c006804c90400640931740008080d2c002a08000e502b180800a242cc4004813ffd40030,
  0x99714002057bb64007e22c448002a08014710033f48004a5dbcc00300441e4008c237b6c000a080269f057360803c0800ec301d20881460a03dc00ba0803e1d0064e880b4568b40001e08093b300df9c8010082635f0003848018084f2790001748036080a14100184880680803d85001c8880dc0835051000840807e08009f7002f7c80246a05b400540800493af3794807a08006f1023320805a62924c0022cf5ef801140675c000ae080adcb0003e4820c0801aad1923ec80b8d5798c0102483438000c08004b1080079d00414100380804799004690800c080230300066881260812e05003cbc807e080686b00055080b87f8a8000f8080507701799081320807cd500bffc80f60863b6f000040804c0825451000438803e080010f0316c4802a0638780094080788b003f90803e1d95cc00545bfa1400b80802ec302361c80120e2158007803e5080002460cdc0100,
  0x3709c000163a328400360800dc700a128800608130b7000474802602e3d0002e8525ac0036080a4cb001fc8800c08002a1006f90800c08193a5001218801e02a63c001a0800f0d089b18804808012d1008ae8810c20064000c0080005908000d304e0c100e60800f2900e7f4807c08011c3003fcc810409f7ac010e080f2ff00042880a80808285010178824436be80007e504c84002414dd8c0072080058f09496880c2ca144c002e853728020c082061d000a60801c21f6d800aa1e8fd4002208a1e7b000030802c08015c1026af8805a081c135000fac8010080008b08001f7040be500a4080ab8900a4a48034510054005a0808411007800806e080006508000f14403550022088c87b00006081f4080a88f001ac8804660d1ac0152080099b0084c8800c083047f000350805836b1000080081a2c9000a008018080dfd5002450801c3aa118003008312dd00007880260809bcb00427485ac0827ed70006f48028,
  0xaae7f40078022d1c011a087895f00015080de0800b7b002a8480563d0a68000a080026979fa7c807a0800d3f0cc4a08024080bb1f0008f8800a080017516f35c810a0800101080023b0419510004080007f08000df450eb9026c080b3ed005b108036181f7c001e080048bc7ca38801c08061790002d08026a0b9ac018c08021dd0a1564828008001fd3b7e94808a6a4b08001221e4cc004e0c8658002007dfc8001c080015b1665008050167b600018080124742e6b0807804ab4001d43b7068001c45186000c8080028104019080407906b0013e08000e50211ec8080080006d07e95c8040080166900242480205039740004080076d3f0774800607ef00001e107ed40078080c25d0013a480da01c460000608007ed00f3bc81da08002650147e08198696d1002c84757a0004208005ad080079d003ead0002080534100fe38800a080bbcf00281481a601ebf801b007c83800cc,
  0x109a8c003a0810321000ab080067e3324007208023ef0bb560807e21ba54015e091628023e4d160c02120806ee30007d880ac0289b0008a0822ccf0004bc800c09f6b40002080139f0031c080120aa4ec0018177ee400240800a49001d24801c080295d0096cc801a08007550ef318800a2c1a7400505bd59400300804e0500545c8088080980500084c80d8070944011407e39c002608250b1000490819c0800da30051188318b34af80042141abc00146c574400063c349000100800251080080f008bb1005408016eb0020e8807408003b300c3a080540801ad500e288801002fb9800e6040a74000c0396ec00b2080af27001d108080030190007e08008e9004edc809a0800161022f208018054cf0003e3a3904001047c64c00620806cfd006e3080dc081c26d0000a883de01c8240066080002908001d36d47f100c80800bdd0041008046,
  0x1cb164001e081e5950000c8802a03ad7400b40269b400dc0f96fc006e0a38bad0000088172080353b01374c800c08267400084dfaac0006080922f0104b0801608003df004ca480a407615c009a0800c2f006c7880e00804a1d0007e885ac0818d8b0000b0805408022090734988088100002b0a29d8801a0f7364000a0310b0000c080f961004158800208001af01f444800a1369800072080124100cd44805c03c85c0084259924003a13a44800180297d80018141b28000c080024b00c990804e0801091002ff480020800d8d4299108028080017f08002b3022b0100180800013104c70802c080002907df68804608001c127f14480200800527004de4800a08001eb00c288814a1d0d6c00320801da7054e208052041f1c001a094e9a3000038804c0c597000740801fd30020a8807008bc9db00001882180f63e800d60803c0d00a77c8030080128f016f44800e9f2a100006,
  0x80047f003f7880140b104000162e2dd40032a171d002380806e29002f40806008003051e5e808140080079f536500816c597be80014080035914fc00803a61362c0054044814001a1ce3500078080ce7b0001408004028a5801140800469289830817c0800185420298800c044f800046080013782f89c804e1024f8002a08056e70236c48206c87788004e07c8dc007208008e1007b28803a54243c00020801471003b0080880c3510004a06e7a400de3e93e0013c844428007a1688cc00120855183000050800a21000c000c080431f0060b48062080191500a820802208003d1027d2c806c0801073007d94810208010f3001e0084f80b40900032080602300169c800a08382730000a88048144738003808013af00d958801c0304e00002087e9c00405fb9440072080175d00199880560809f770002fc80963197e00006,
  0x80392f003e0881180800a8b0036d8803008012b50ab618815808004492ca958804e081092b00026c800a49bb28004817e308001e0811bc30042e480147bbc9c003a3feee00080080074f0c07a080f6021bbc00e20806929012cf080900a8a500074080010f080017b03e919000408069c5000ba0800e0204ec00660800949018448803a0801307099f24804a01f1f0023808004d513fec0807a17746c01e69e350001780800a67002430804e0800233024924801ecfea78009608c04c00740c4fdc00042437ec005c080f0d30005ec80240800a3904072c804602cf1001204ffc5000180800293221b208002080100f001034801e8db660000a0800685851034802c080067901f4a480480492dc008a08025f70339708072080058f008404802a86c968003a08026f5001d94801a0d4c30007e0800aa90f1eac805e08002d700ffa881b8083d86100006880f608019b514dbb4803a,
  0x27388004295f8e4008a080103d0043108006703214002408016e507790c801c4ceb94003e039c88000a08172390000b480a8080745d0015248014b48b3c00060b5370002808000a39662a0802c1ec7180018273c58002a0481cc004c040704006e0ab31000c02a03100084917ee80028080179b0d43e880240800047080008b1b5fd1002c0801c450d1c48824008002691625d883ca080a2f70015cc81e20803631001780800c0800757049df8801c0ebef0009c08014d500292880ba081162900126c803c08aeac004408003291180f4801011fe74001a08009eb0065308018080010d043600801021ae6000082266d0009c0221d800ae3af0cc00160803ca7000810803017c43000620a26421000014803a04dbf8007e080078b0c3b9480540954c7500000c809808011e709be9c80d00801aff01142480b03afe3401fc08001b10a32e482ba,
  0x8000b31c36a880640802ed3000e10803e0c3ae4001c08018d9050064804e080078b029d00802c050d08003a08000ef29c5d48048023964007e196368000e3857cc00fa08001cd007e788002084c13300004482a608031030009f88160080156503f3a88032c941fc006a08033c1000690818ebcda6c002802318400064a07a800720803f0b00071482ae08a3913000098801e0800119080013300e5cd00ea066fe8005e01deec002613cb80000a080060d04716c8002080305b000f88800a080014b030edc800808005b300bdec8040258b94001a0841700072080085300815c802208214e100019880d40ba0400028080016f08001cf04fdd100e00a5490008823bc2000f80800d8704db9080c40c44e801987d79480588462a38002c083690500011080240838f3f000068801e03ebdc001607b660002601d14c00280800ddb0ec79c809208432bb000520803c,
  0x2e44c003208001f30094d88042080011b0800293038055010208003a900ae40820e08000b308001a306482500ba08046d30004b080de0b607c009e1f85d8037c080016f5340c080020807525000e448042080003b1320b88048038d0800646f5fa000b603ea14004e0800223006f88802e6adf7c0032080023359e19880700803bc3000ac880aa0801813205b3480360826891000328800a10032c005a0802185005f70801a10ec1c0078080011900f5b480940800aab12459c803e0806493003548802808000bf0800335096709002a2d4e9c008c3e701c00c02a073c00e2080224b0344b8808408036cd001f2081b808007c30062b0802a0800713006a0c84980800f0700e344800c08002cf039e3c80160800443032b988018ac66c80090080152b167f588006082541700060c808408002e3a7cde4802c01b37c005e10a070004808043e70005a080543c6198001a02df8c00040803aeb00117c80780c39e4001a,
  0x8075f500e9c080180806d7b0002f080d6080043f034584801a1c67b000360802bbd0025c4803613e6c8004e10aaa4001e080269b01cc008036a33cdc00540800097080018d0c8825005e08006170146d080060800cb9014bec80600800623616e5480f0080df09000264810a080060dacf67080ea22713402100bb5640100dc6c44000e080d62d0046608012041014000c0d00dc0052064080006c0258480006080d83700051c80420800e8f002808802622f624008208adeff0000a882ae03274c001006f12c00720806b75001b48811025dfc800b8061cc8024e088288f00001c82f21a73a8003c4bff60005c0800fb5005938803c3b2c70000c0809043001fe880640800097019590801ec149340008080138b00100480162b8c18004e0272f40020080eb9d0055048058080291102ae7c800c3182f400320802141005f90802e080005908003b30306850024,
  0x3153840026099980003c08095f9005f78801c04041000060f438c000809b15c003008e1f3b000014806609c71d9000008825608006bb0ded8c800e0879d59000040801808006cd0120b0800402bf38002608709d9000064804e04462004ba04b864001a258d18004c08001d30085208018117630004e080045d4bdd1c8008080924700a154801e0803e63000848808a096af4004804c48c008e7e0048015008044bd00d1b8800c041190006e60be54000a09c7200008046b10004c096b70d0000188038086ee8004e08002a1008a2c800c0970f6900001480907794f40012080632f0179b0806c06a65800e89254b803900800c733d5858803608000b5c462548002080015b05c558802a7e57040052b1b0a0022e02382c00c6bcd018002a08003e500680480200b5c5400a808002ef0127e48006b058580084,
  0x6ae9802680800265017ad881f4080096b001a0080940801391024048800801b8c8000c080026b00c290802a5fd884000407da24006e08b0fcb000038815a2706240008082c840030080cfb5002fe48064080089b4275fc808608009a914fd8081f20800d2d81eaa48010080134501f97480360860bab00015080502c1f10001660b66400062a988800481beb98004806cd0801ca02758c001c062cdc017c990034026e61312800b620994400060800f5301270080585e4790002c08a44d1000068808808015d700d5d8800c0802fb3000ff080187060e000620276d400060617f00046080061707aa3c806601cbd800020800853029e0480a0082b18900006c8012180000b52ac10806632bf8c0236081490f000638813c08186d10004e080604c2de0000201f1b4006c0800119036ca4807c0806b0501419c815801bba401a8,
  0x188e9000160806e1700024c828a084fefd0001308106082ce010004d480e408004cd19f2248140163c4c000a0b9c28001408029bf014cc08006cda66c0024198b3c00f61d4200035208888fd00003c803c080f5b700189c80669fa8780024b542b0003808009f70110e0807e081387d000b2c801ea1a608000c08009e3002b30801607176c00780800089203a0c8042080092300447080e405bff80036087b24500015c817001e6040082463ae8006e080021d02770480360443f0001e1ede5c012c080031d01a3d480dc160254000e080dc7b0067b8807ea901440018c0d3240064635c3401da5a2100002a0a2c3c018c08005ab2d6fcc807a01b520000c055e6800543ab5e000040803c01002e3880320812c770001c4801017057400560a10c8001c080191504b2708024022cc80038080004f080042705c1290180,
  0x80028704257080682f71c0008eb0adbc0050080076d1098ec809410ed7400420800e172fb038825e080314b008f1c80081943a400120e2b0800520809995001404800c081645d00066c80142b78b40006083a1ff0002a8801c463140003c080031300814880743f71600042087fd1700008c806408007571730048032080022d030c508252087aa9d00002c808a085eb8300003882da7a15f40066080009d049a28805a4ea83c004e0801597043c9880200a1010300000880ba08016cf00d4bc8198919034000a08004250062d080cc0800a7b4e6c78804ec3de6c002664ce700024080127d0086c8804c08000a7091d70802c13eb7800220802e1f00408c8054080232f00204c807e4c4310023c0827fbb0002a880ee080027702f43c8074659d4c0060080aed1000a3c8022086b4af000030803c73ca280044163130002808008ef004200803e084ba09000044801c1ecec4009e,
  0x802b5500173080600800d2b2d42b0804e081ae8d00028c80164942f800602cf08800360802443009ad481c80802eeb00e7cc826606e0c0003a0800c1122d5d4808a082603b000258802c0801021002ce0800a05217c005a2bbf7800143203f0004605dd14001e080015b56ecc880260802c0900073c800608002c500bed080400e87d000060ac51ed00000c809808036af00071c804808003474b8834807008000e90a2b1c805608019970011f8841274d7bc00143c70c4002a02d818002e08001eb52a63480cc08001cf800ab481681de464000e08927f50000f88024080546d008f9082b80801d630071c0800c0a2b08004608005db00701480080805d6701061c80301153ac0022080004908007c303fa69000607f11c00061343d0003610e1bc000e04f798000c0802717000710826208014a1002a9c80423a74d802dc635c1000c8100001f30aae0805a48220c002e,
  0x7fae2c006e3b34e001560804f7b00317c800a17ec200014054ec8001c08003cb70f440803008075a7000360801a0801e890050e4810e05477001ae080d50d000324802408230950013ec800e0857f650001d08010085b8d10002d080540803af3000d688018081c843000c18800cb80ec000183614d0002408000351416a8806c0801475044a9080fe08000e3012b4481b424f78c03900826c8f0000b4804e030a5000680800053147280807605706c00020800c835984b0802a0800cf70105bc80060800443023e10806c081f7cb0011d880100ab7f8000e757c6c00b490682c007e33c2a8009408014bd03f03080c8080002b6eb000804885ff90004608023a70019d48038080166909fe5c802a080205f06b6608016afcbcc00120800089022b3080020800bf500ac8480960800c412e34608024080ae9d00075880fa082172700030c80180803661019344804a080134f005660802a080015d21fb74813e,
  0x7d0d900008b35e4000700976e000c8aa611000061e8674000405367c0036cae5100002080010f03140c80040800c77002d848006381fa8001e097af400302591f400680801cf9026c2c80f008076550064c4803a036588008408000e908008c30115510222098c7f900000c80180800185080026b0300b5049a080a3af00c698800c289c3000be0803df300f6e4800208029830030d0802e080028d04ad6c802a080002529a3008008333f1000e80805815003d20800626e734005c08001a300a0dc803408005959a9ac480060805e27001de880180805d4f01af88800849aa980004052860003008005993789c0802408011a71f2b5880564b1cc400122582680016c6b78401080800373031b6c807803e66400ce2967e000100b52c00036b0f8d4000e0801a2f00bc688004080358d003ff0800808001b10f4ba083ae0bda1b90000048096080074f03a80880ee,
  0x800c770150a080120803469002c2480040544ec00060828013000618804a0fb30c0006347128009608008bf031bdc8078080025900f49c800c2d1c54003a08001390583e080b608004c702a7b48030080005308000c10441c5004e08001e7016ac8807808000950496e8c046a41d74000222602800460a710c00c80d66dc02d408061b500114c8024080009d1275b480261dfb600016080062b0a0adc8030082f7af0002ac802a080052771d900804a44665400240801d71025634802a2d12d0010c0808fd5000e88806c083560300072080720804771001d64808a08273f5000078810808000d3030c4881861a72ac019e080074f014130801a08008a554314c800608007791c68d0800408039950154988006077e5c000c0800bfb00134480020d86e00018081a6a1000e30801e083e9510001c48036059af801ec7341d001fe4d3aa4001e080061f02cd2880f608087a10058ac821c081df990010f48022,
  0x801ee3000db4801e0800cc71ac18080220842bcf00018c80060923d0001e0801633054594802c1a3f2c00545c87cc00c65ae5d800300801b6b00738880ca080300d000d5c806c0804a810011dc805614533000303066100060080093501e5908264080001708001cdc557390372081a11d00047c81500800b2300151c80340dadcc001809db4f500000c801a670d1800286adcb8004e0804f3f0145bc80c0470b4400120803d030005b88042086ee5700006c8074080605f00026c819801a164002210720800980a2c280028080b4f7000738803c0800c0b35a330808c0a54b8002408004fd007490800c08076f100b138801602214c003658cd4003d808056ff00e49080240808491000b288048081d7bf00142880120809c670039fc803e08008f500bb58801624be8c00f20802c35000ec881360802a89002bec817a080a5290004088014133480008a0241e4005408023630043848012,
  0x803d21002acc801a067d68008208014450014dc8030082908300014480181761840006212568005a080786d001b0c8072080006b037ef08206080345700599c8054087db070000ac807608136c7000cf0825e08001d301b44482a070173c00020d45f00070082dd000260b26cc004868a874006c08007d300289c80e2080032923a138807e021c6c00900802e2500096c8032080015d00da6880100802b4b053b68802c2a7180000a02ec140038998e4c001e080999100e540803684ee7c000c080177713667c808e04abe002600213e00106080d1d700135c801e060a98001a080c92f005f4480461dfd78000e93a81c001eb92900003c0813c43001f78806a0800443338f7c82ae080490d0003b8808808000b508000bfa5520900ea8bc2b4012004be64002a08010a30fe760816208006a1005214802a08001330182b8800208010f304c204801219bfe00072,
  0x757340034d2a2e400540800053062a3c806806823400366d64a8001602b2e4004e0264c000381c3b50001608d850300003c8014029edc004e406de00070080fd31002580803008004c1a5f12080780b4930001a0817c6300010c800a085e5c50000a88018076ab800420820dc10001ec801a080159120a8008036080023300f5a480be09c5efb000018800e0ebd14009008000971a23e480880805e3100072c807e0a167004c4028f5802ac08006fd003fb0811e080849500930c8042080316d000c308002097061d00001c80420877880096b81c9c001625dcd000121bf5dc006004dcac00440882a4004c0e6fc4003802b574006a08023ef0031388014264da000041072380038568a38006608001391472cc8082080092f0042d8805a0802419015b04801e080153712d698801e0916bc00420800b3f2c74f88006,
  0x8004fd006c2c8012099c717000020800a080820900024c80020804177003f68803a0838d9d0001bc800c0800c07069a4480367b9b1000425ee63c0012080161b295218801408002f5037180808a08d5cc000c6b1a540012080fd6f0001908004a05a3800140801421215300809403d0c800bc022060001e08132cb0000dc8034080015b01635c802608008330b6f30834008bbcf9000030805603130c05a0081273900039480607cc394001006defc002608008e1003bf8801e3624c400100800683002bbc80cc080546d0002c4802c080629f000944801205d368000a331ecc000c08000c108001f3023f05002408001b1869d2480360800565005d188012080019901f8248104b9a97401680801da502abfc804e0800089080026b05a791002278de9c0026866320004008009f507e2a0808a080009d16cd7c816a0368d8051c14f2400094061a5800260803509007cdc801608000b5017ca08026,
  0x80028d00dae082580806e930014b080240800e090ba7488078052dc80022080012559844c8038080738d00f6f4803ca7e5a4000a0370c8002aa65eac00260b3df800760828e11000174802408011d72a9ce480123ba180003c0807db7008fb8803c0802ba30086d08024193ab8003e080e75300035c80403ca2fc001a08009251638e8803c1923a00076080091d03b64c80180801ad7000f9c8024080065b0036b4809007fc8c00aa0802add00b5d881f2ccc784005808004071ccfec803608196f30013f8801208003c79df56c80260cb878000c073b4000641d79780008082097b0001488028080089f001cf8803e084776d00017c802210000652b1ef880380800edb1cd10880040800295005ee080420800aed5d1ac4800e080033d005840809a0a2e6d700000c800252ebf80136080281f00470482dc055b6c01d612368803dc0b0b80002a084fcc00ba080351d0005b8801a,
  0x39474003e0803d2d001b08803c080014b1243008030045da0022047aa2000300800047080056506180101040801cf901637880046d8150005008001a500b83080b408011c5010b28804c0824ca90000f081f20913ec0060d2ee1400321f22f8009c083b839000550805e080017f034f2c804ac125c0019c032c58001408005ab0799a0807608002dd010b0c802a08017411f9aa081340804553051c088066080184900b3ec81620802e2d00068880d80a4df80106085cb8100027c80427223e80056d97cec007cb9c31c00e001af9c003a0266100050080017b09a150803a0b0484007408012df1cfd5c812c09fa340058c1b03c0060db5afc005a080228700af0880202c1c580082083af690001a4802a080003508000590bbb010060080023905094081b20320cc016e080004911aa0080a6081f2c100066c801a02be800034080565f001098804e080300100083481ee,
  0x8024170017f4803e080a141001690800608003ad2a72a4801e0c3fc8000a080045500684c800e06b0c8001e0804d9b000cac80cc0801223002b24802e080229d00c618801e10107c007808030df00768c804e08063410002a080260801181206d7c82166608d800d8080064903a04880f0080042518a498815608001d351354483900894940022080aba70032e880363aabbc00aa18bd38002e08055b701434c803cb1864c002a08009ef09cae0802c080011900db08803a02ecec004e080004308000831e4129009e091427100002c801044add4001808071e100429c800608010bb0101a080060b56bc008a0800529151ec0803e0800a9f00501480d008006cd011e74801a0a3ab6900001080d6080019904916480c8109cac003c051cbc00ba0802f4b0066288186041aa401a808008510026dc80240800ec3005a848018072f6c002a080413504a2e0800e080da5f00056c805a75505001480803457001d4081e6,
  0xb9db1c009608008510d5a3880cea03a840018127afc0004080417b0007d480540801bd100267c80b0080080f0120dc800658f3d0000a080d15d00084c8026080d4e7002dd0802e08040450474248428080065313976c8016088616d000048801808034af000cd8809608283c007e1da6c00038080dd6f004f1080fa080a6f70032dc838c0804b1300085480ca51315000300800823013b9080020802b55012854801e36b230000408002dd010398805008007e1002098802e084a75500021c8026083d1390001c08022080a9b100c4bc80920800ffd00155880360820e2b000be4805808000350484a48014080a0d90019dc8076080011b080025f00feb900720804ed10012b4803e0802c09001b2882042f47c0019c086bf2d00004881e2022e64007c080023303561c82b208002a51974d880ce08012bf005a7480040801459001f8c805c0803a4b04dddc804e2bc5d0004208220810003148028080d279000ccc80066144f00084080319101e318801e,
  0x28ad8002e0638f4004218f2e8006008003c701add8802a0800061080013984d9d5000215ddf000284d9ca0000e0508c400069bf4280046080093500462c816408021b30bdf74804e0815dfd0001e88036020ffc00520800233b126e88044081345100229080ba8a96a400849548cc000a0802d61004560803001c8000066080312705f67c8008595ae4002e89d1f800600801e0b00c558803c08326bf0000f0803c4c5f18008a0809787005a54800e0800af100414881ec0e15b0004c080345502f058804a0829339000ae481263d77e8004807e928004853eb88004208014450014a481604d252400020802b4b00bff0802e0800dd300615c80ae080047f021b288008080236300f398809008000b5080046905801903e20804973001164802c285664001e2c07b0000a08000ef014484801a134eb800280f50e80006080016109279c809608663e9000060801e,
  0x80199300e070805601e35c00be14e308008c0da8900090042cd00096067acc003a08006f123301080060834ce1000414808c1800017280d8c8036231e60022c063e2800d40800abdae89e083b806fcf000068734d40006080035b01cd8880b4084df510000908054319a88003e08002e793eaa4801e8d7f70002808000b5080013305e38100da09a33c005e040b300062080fe090006a4807602b560010e08047990009e480a208000b3765c008020195040001e052b14001008007c301dd9c8038085240f00003480941f8c8401980802fa5004344800e0845aed0003808012089431b00005c808408317510000a48012080013d3efb3080060869911000044800c0808d5b004c54801827eddc003c08bc24f00007c801e08010030013288028080e72f001c08802602f4c400060808a77001d808022086ab5500009c80243362f407ac080011505fe84802e08002dd1038c0802c,
  0x85896f0000a8801e08025cd019d4c802608007db08d7f080c4046ae800540814f4d0000c0800603fe7c00020800e4b00f5f0809403cfd80222081ae310019ec828a08005db7b7f9081860c98ca300000481f0080103d00ecf480da06b110007c08009a9009dc88044080004708000b5196bd1000c0800a997d4608801e0811339000134802e117de000540bf3e80006080380b000714802a162498009e14bbdc00360801d7b018190803a08120790022748002080422300bd2880580d54f8002608006fd00f68c81000800a751516ec80146a745c0022024b100018034fe000b65f502400e208006d94d02b08516080d2b30084b482c4081449d0000b480120c4038000208031f70020bc802a0f40c0000c13c14800289fe808002c43da8000065d044c00061e6ba80028255558006205c56400240804bbf0022b4805e18aa70005008103390021508100,
  0x20f70014a15fb4c002002d7940082368328000c050ac0033cd91d1800020802c9f0004fc807009cb57700000c8044081ce89001b048082037ae800d4080635f002270801c0818d5b000318802008016bd0043788010020d78003009a6621000018801408016cf00e350801e1bcd3c00900c2b9c000c0d8b14005e08005bf2d95a080142b28f8016c080015b080022d02b6e1045ea383740220080128f0762cc80320833000022080163300a8b4802a080005908000fb19af29008a15360c005c0800c07002abc800a0801d870f6b588020080014b12578880880800c83355fc8801ebc0d6c005003d244005208005770c25388030047ef80032052334007e488ab8006c086380f000220806a086eed900005480140803cf1003b5c800416c73401dc0800b1b02dddc821c05266c008812dbb4003808002d74ea53480525f28d8000683c6040042,
  0x36a440182080004303d0b8800408003a9080050b0041110008d46d2000160813a6b0011c48030080a9850009b48038080d3150002ec801e6be718000a3dc434000e7c0478006a0807b7700f1bc8072080359901e5408078c798f0012808091c900b30080be07d64c003e85aae8001205e5d401920ca940022e2a698c00040edfb400240872973000024805608006499f894880580b98f80032093d2400ac1defa400240803c9700470480720800059028cb08032080021d17d4cc82880a20d401d408328bd000154801c0800f0d005bbc805473db44006c01a61c002a080048b0b0b38800c0257700050213e90001c0800c070025c8803e01fc1c003a08141b90001f8800c080013d0146108008346d20022208004a31eb38c814208be987000078806c08011e70ffc0080180e4ff000920e1e8c0022097b43f0000188008080539f00e8a88094,
  0x2a4408005a050c5400ba0801af3039c808010080574d0079e080140804fbb00b3d8801e08001a36d94bc800cb65f9c003a54dcb0009007b0f000260ba50c00420800a39001a80805e06b3f40002575ec0001e45f2140018204eec001e0803fad03f6c880340359d000cc0804a410010f8801a09f525100001484ae127518010a0357ac0010082973d0000b4800e651488004e4f2974001c080521b000e4c808608001a30181a880361661bc002203f4c8000ca620900060080010f08001b7014eb1001e080028708002f900cbad001e0800dcd00331880aa058cdc015c080223908135c800a0817ad30000a8807a0800fef001b44800a03a890005a080f7eb0015cc80360801c3d0027f0804208017d5002634803c080036d0131dc805a0803e770005a0806e080008b042d248052418ce00030081a8c3000780803e0802a73002b6482322bd82001b808014450d0c9082da,
  0x8431f30001cc81ba0800ce575cff080623a90940142080015b080018504b82900380800b03004e88846c022ec0000e0801807023a4c800428767c00180800949039234801208003a9140b6880da081548d00110c80f60802089039358800a8fdbc400069bd4f8000e08b1f6d000074800a0807939007c988038080a8d7000208802a0806d930033ec802e08912b9000048806e35e934013033585c00260419b00046052a94000814be1c00360f34b801ec1254b000180801a6b01e7608018080014b0484d0806403f5580012087e7ab0000b4804a02cd70005834cbc000120803d1b0004ec80308b754400601000017b4b19c801e0e334000420f88a4004e0867b6b00006081ce048c2402520800199066d20833c1000043bcf0b88026703d5c000404044c0014089254b00007c801e09b7109000010800404a658006e08013913f79f4800a3ad9e800c8,
  0xd27e0048c090f14d000018800c3be890000205d3bc00780802c870021a48012046348008e08241a9000b4c811432e3ec001a031a2000045eb6780014b7be10002408003e534f1188126080299b00086c802e0801087001ec0805601e8fc007006c90c004208006d3adee30800e75082c009408007b500d8cc802a08002f91c3548809c080336b000ba080380801835004af080720c3c6400060800061080017f080b010324080076d0026d882d00825033000e7880ea729e2400280820851000c3c8006080775d01582880380801e01042cb8800a080259f001e848012080181326a5408024c02f58001e0800c5b0058ec8042081eb230010388024096c30000c2e7658002404c9b000a2080015b08001c111af6d00c6080004f060e40801a0800049071bcc8006080010f0800199011081004008000e9025500801a025c240046023640019e0ba9fc003c0ff81c0116080013d3b8660804e,
  0x7e21800036080012508002ab040e2d0016127de8003c08022ed00069080125ce59c0036022320000c08039bf0059e88042329de4001808008ada52c0480361d9178003608003c709ba8480325b6ef8007608003770c5544806c0793d400380804c7f001f84806a09849000c0080732100417080a8080003b08000c55d750102c008002a503e380803cc9914803420804fa9002fa4816cbab8a400b008082cf002d94808206b2980002242764001c3c840c003e080051502f3f0809608f6eab00001480181e8edc007e0800679003ef88034080772d000270801a0803f41000e6c805e080009708001330997e100240802f81001998800c080009d08003b9021481009008004a3048d2081440803a6d00fe2880a407d35000b208009050074f4801e0802bbd050370801ec80c1c00140802a01048134805a02f91800160804d6500a0448024080064901356c802c0800a810057ac806c1c1efc0144050c0c0046,
  0x820d670006a88008081b91f0009e880f609f82c0072081068b000188800a080044f0856a480380803e3300106c80829514e0002a0800cb300362480c808493c100042480400f903c000608015290110d0801408040db002198806401d4c0000c080bf390001988014080009d5543008070084c8e3000060805054de8002f4088e28057a08807400120807885007080801808000fb018870804a01a26c0028054174000e0286d0001e08018d9003a54807e0805903002c7880181e15880006080a0db009c8c802808013eb0051fc800e08001d3050c5080100bed10000608000df02ce74801e080052f09d7588102143694000608001252eef1880021032f4000c0800de70595fc802e1b7680001e0800eed1bdf5c80860800a31001e888186080083300207481980824f2b000adc82c422885400220343b0003203b53c008a84e10803360812b1100016c80061de1c00060,
  0x8002f53f9c68800c080376100767080be0818eb700210c8018268614003c080090749962c80060813751001c2080140800107060608805a08d8240154080006d080010d2e3d1d00c60d78b0010e0801ec10355bc8488080043f2aea1c802207f9200002080035b05db448012040aa8000c43b32000601106200052768cb4002008062410061ac805e08002bd0f48c0800e48316402aa0800101037bf0809e8881cc00060b408800180803e650004b8801ccc5a6000660958c7b00000c807e4c2df80072080397d000c5480980b625400cc080096b036be480f00800d697d452c80a28a69e8005817a9180104086591700011080c008005f3008e30800408006790067c880080333b8003a080019900b964802a0801eef01b510805a3358a40012080321d0133f88158080af8b000308832e080023900e5bc8254696c6400d2170440000408001eb010a2880840844ec30000f08054,
  0x8034ff084c00809209c11c0016026730056c9a0b2803222fb20c00020800abd00ad508012080296500061c805808002cf00c9cc805a080671f00151880120590f4000e08054f7004b3880300d3838001c08003b90ff570805c08002e7b0f7e8802208019790133d480547cf9ec003208026050082b880161705d4000c0800529008874804408013f934664c805e080025f057ea0800e0800a31158ffc8022080006b08001cd1a40c14038081ffcf000490801009fed0000808044a100526080280808095016fb08038279c20007208005cfd7588c80660e7fd001780801093001a40812c080006d08001190407b9008605287c004608004d502c37080140d5f58017a08208850000ec81ae080072708a288845e08003c70110e4801c0808563000444801a0222d000120804e3d00dbac80100800397006b64800e080187f0020908006086685d0001fc804208000ef080010f055cc1002808020ff012e708006080023903ff0c806838600c0036,
  0xdb91b8006c6bd9200078080025763c85081961f9c8c01325e2060000e35df9400520803701000960806611de6400420c6690010a08001f7080063d013715002201e0d8006e081ba5100067480700611ac01880909e6d00001c82087a3c34000cb6b0a40014082ccc003c082426900028c801e0838813000158802420c4200036080b0ed00050c817808012310199ec81d608039230004888012082db57000b0c803c0ce0b6b000004801e0800c41057b00801608009c74eb7cc80140800c77001c0c805a08000ef0320c88072080160f0c796c805e0d6668023405e9500188080051b0188e080460502a4004a0800823003dc0800643fe4c001e0804751022528801c0800f1707dc408006b54ed40048080010101cc8c801407ab0c001e18c7c00096080042d05c4f4801e4c3268002201e714004208001a506a3b080680804787009440804c08010c10016088054,
  0x4e75c0009c199c6800f808011f5001bc88084398f500066acdb94006a2fb290005c081c4bf0002088040341f58000e21a51c002408bff2f00001c8076080092b00289880260800053373bc4824c1120dc001097ad84001413d05c033c0800bcf028cb480c68a9a5800520816471000b94803c0807c49000a44801e080016700ebe0803007260000fe0cda74004608b21f3000018822e0802ea5001d0480480803c6b05dbac80320843c870003c880540800133026f80802802fd90003e08276f70001f4801e19ba1800e4080004f08000f115be71001008027d1000b7080aed397ac003801b07c00940804135005034806c0800097029bbc8048080184d00603c815201bfd00202080008903ef04811c67c8ec0060083823300005c80100804eb503d64480507f0f94003a0802947013b608056081d3ab001c94804c08011690010a480b601a11000dc0b91d80020,
  0x800101018b488052080b659000144818208001eba336d0800a080013d08002a10632f500a8c82194001a08007570441988004038370001e3bb1ac0032080052f0075b0801e080dcb700014c8004080014b023b74804e0800c0b0896708054080006b19beb880d80721c803aa080a231000784802a0805bfd023b9080540809e87001be880040800a49454740801e08002e3012d7480020800eb7414880801c0800fa3002958809803d5680300044de8003403ca5000a808023a70b1ea08230495e00000c08000896753b8800c3e3710001015bc70003813e940004c3dd3580048080139d0056e88020080037388e4288004165ff0001808001fd0b38e0805c081d243000388807e0dad2c003a080035501762880840467d003c003183001d001dff0009a088da49000054806008121c10009fc801a0800dff00bb58803c072290005e0c741c000e1b73780018db98f80034,
  0x89328002608027170964ac808208033fd00130880200803fcd000b688022080043f0d989c8008080c9110075748010081c2790000e481b0080006d0800089b0b13500da080028d12932080281d36d0002c086076300015881663e826c00202002040030d9caec0004080309100336c80120464a000263a271c0022035f100006082a6310000b480140806607019244809a02d0a80008147b080042080160700277c838e08bd280014080841100841080840800b9906263880660801a7b00106c843008001250d1b7480421876f800680bfbd8001c094ad000240801fb5009048805a1c392c000208009230036b08034080108700163880208808c80006082b0c90000dc804611a7b001f40872b21000028805e0ad394000e0870091000110801e01d864002208a2181000030803c0801a510065288038082e92b0003c882be03b02400a010188c000e24e030006c,
  0x21057c000202ddc0001c1579c8001a44693c00300800dab0031f48024080025f049e74804646206000060800043080023b06d285003008001e702f43c8074b336e40034080575f004074801e080759700034880aa31afec06f6d182e80120081af8d00011880121080dc0096080cd800a008006ad066768801808111b3001d588024033ba000380800985019f10801c08cbbc1000048803e0bf3a4004008286430003cc801e14bec0001e07d1e400180800c730065c48032083c8030003b0801c0800017080045d0ec83900480802627032da8802a080636d0002dc8032082c4fb000070800a08006f13a317c801801d544003608007370077408044925748002808000e3036c18800201ed5400d008001370be35c80304fc4ac002a52fe900026080022300ebe481d8080120d002db480a21e62d0007e41502c025a3304a0021a0800685002bec801a8cc2480100,
  0x26ce8001e080023b4efc0c800608003e500d47080189f31e0001e5c6de4000c0800ed1299d548018045c0c0024ccc29400060800d550246a880de02762403140800d0f625bc4805a3d0e500004080006d0e98f880124c17cc00623800002c3deb2c0d2080051706764c823acbf4f80144c92620002e278634003c083178f0005dc8026632140002808002a56911108048080015d62fca080180814e09001c5080320a957c00040809f6d006924806608003ad05098880966de00c0086026cc000360bc6517000004805e3727080024043e30002408011d700ab48819a0800db7039c2c80cc0ceaec02b608001910a36508024080531d0061c8807a0d609c0096078f280022232884003603eb08014a0f7554010a060370013608018d91d43848032080a70f000c4080882d15900072a7946c01020803217080dd88042,
  0x2a10700016095fc3700000c80120800265006180803c080850d00bb0880480ab708001a14af2c0052080030577a420801201d46c00020800fad005f78800c08b8b7900002080ba07226c001635a0c0001e08199af00021c800e0807655000b388012031e44000c080266f036ddc804208006c5009808801808022870059f88040cb6898000c2f99a0004e0a218c00660800e09002418826c08403ff0000a0802232709c007e08009d905082080f227719c02fa0800c11010c58819e0400f400b40800a9f00c784820a080154102afd0801c080b5a30069d880020800ffb21bca480161f48f8003008003d70106088002086b2c30000a4800a0b5b90002a08005b300ae6c8054700464000e01dc08000a0fce94000c07979400500a7204001808e2ba700002c806a165ca800240800407c743408050082b54f0004608052080074501a3f480300364d400a2,
  0x30e70000801d780002e08000b301ae2c802c1c97d4004e0d3bd0001e1f06e40016aebe6800a208003010637148030080061700be74818e08001fd111cc8812a0815d69001b2480ec0a736c0498080060d061094802208024190a9098800e080dae900106c805401fda4001c0887e5f00003c807a080051b0a8838803409e850003608023ef0048fc81287907b400c6088313b000038801e080230b01e1348010080017f410874805008247910000c4800a77caa8003e08002878b6ec480580801085038a84803208bb68001008010930109388032080044f07e724801808002e300536c80280876fc00680801d710007dc800a0807705000cc08030080048b0230a0801e15525c0018300d5c000e08199f90022e880c416851000c6080026bc83e2c803007a3dc000c08001911dd0cc802ad7e8d8003c080062b7a7c00808612ebe400d6029ef800f0082562d000858874c,
  0x80028703edcc8014080500300221c80664ec848009408021dd00150083eccdd2b800460804c7f00941480260801bc5021bb080ac0800bc3280968808c08058ab002b6081d20800a970015fc811c0834e8f000614802808002ab01ffd480265c2bc8001c02b7d000020800e2f00166c801215c6980078827f38001e080e557002b6c800c0800f17062f0c80580291240086080681701226880820802b8d0005948062c088c0000404ffc8000694faac002a0808587001878802ab185d4001208003733b0d6080600804c79000660800edb78a4002808004c10a87bc8038080309506b1bc805a08055670269b08606081d6c019008046c70003fc82b408079af0004cc806a48e2f8001a68111c000402f3ac001412a2ec00040803841030744800206332800061fc78c00340804d8d00453c8012080458f0439e0801e4796f4003c080015b0340bc8096080010708001a502d3c10018,
  0x80075725e4588024080021d00b800802864c6b000aa08025e1002ec4810e08011ab0df6c087a8080017520f1908026718ad400580f558c003c08010790da4e4800c0800b0300d3ec806602b6c800260800d21027b74802e098c7000203fa430000c47ed38001e0800b290015ec80289624fc00061f8900000608208d900017480745bfedc00580800b5d094d64801405548c000a08022db002fa08002080009d0800175058f85002a0286d80046084ddbf00039c80060825a2d000090804a080033d01d4a4803c08003fb00b49480d208001c908998081ea0dce3c0056080157f085f0080400804a5701398080423cb04c018008016db12ff6c81fa0800f07009bf881cc08002652a219080600a97700078081e93b0015c0808a08015cd0037d4802a7a2188003229a514009003fefc000c691aa400524be3280032084e58f00025c80060800f0b47ceb8802a9a3724001c,
  0x803463006f3482440800fa100149483ae084fcd30002d0800e2af794001208023030026908078080004708000c53768a1002a40ef940046080132d00c240816e0800577116a8480320805723005f0080160a091400ec351be400160800d214caa908032036e84004808008e912df4c80341833cc002c61c9b4001e52eee000220d833c00c808205930000ac800c08008e105600c803a249d80004402dde801540803325033090801e08025f90006cc84940c0507d00000480600802e6f00197c80d6080008908000ad0b2f81001a080080525a014803408086ef000384804a0805fbd01f070801e024ca40010108f9c003e0800d8101d7f8801604449c003208000ef15590880046a37a0004208013452635bc803008047fb009abc80120af39800aa073ec4003c08040f70029a480d62d82e0007e11439c008409e462700000c8066080038f0c38d0800e0bb9423000004806a080c4eb000a20802c,
  0x2ca8b800080800eb9001388806c02c050000608167810021148040080669b002fc4801a08005cfa29cb0816e28e6140054081aec90013fc82380800133abe5d481c40800611b9380c83dc02663400200801fff064a5c801008175f90029f4803e0841b7f000040801008068ff01f3e08060080ce0b000ea0801e31a244000850f4dc0024080102b03101c800c0800e7101a2ac80400817b8500036c800e253178000a10000352e18ec805456742c00260803db50653b080400825aa700051080b00800427003f70834c0ad928013e684c840042056a48034e080462702bf8c801a08009073da5b8809a080239509960c801a1346600066080b633008dbc8052a590900026038084002a437230003c080387103395880823ee9d4001e080096b08af78800e080555b000934803408048e50057e4800ccc8c7c00f008004b1010ddc801a060128001e08012cd0031f4801e0811fe3000470801e,
  0x800209a4ca18840ab0e2dc0054080c88100264480840802ec1099d04801e1a6b4800de080146b014534802e0800a8b0ecfd080540801795005dd880123fbde400180801c2d00636c803008034ff0057fc803e053ac8002208022730a559480141b61e400660800371162ec080283b7db0001203d1c4001e08001a5080058100f9910018080489701236080b6179d7c00822b4910001855c8c000ba272094004208084e3000348800e0800ae79d9b048046967f20003c099ac5900001883420812605002b2c84560e593800ba01b0fc018c080044f36a6148012265248000208046e5002134804e0a35080018084c6c70000888094080397d01ec30800c080b939005bc880440800c41005690801208001f300be34800c01ff7c001608c61b10000188050080856d007e58803c996c500024080149f0025d8801e080b10500c91c80040800061080033d1042a5001403a49c003c08152f3000c4c8046,
  0x221a001040813d05000118800c0803e0501558080060804b3b010a24801019caf40030080045d2549c4809e057c88008a080c3170018d4811804166400028752d000b408007ed23408880040805c0500060080240803ec500cdc8805a0831d7700012c806e080062f07bb388018160f2800060a984400760809527000300803c0804f6d000dc880420bccac00300805f33004ddc80f0072234004e08009eb03d15882fc05ea500012024bfc00061c3700001008011690901e08008045730004e0800097a4770c83b40802a7300719c80b808123cb0010d481f42549ec0046080d6bd0001f8805a0220a40006080118d0014e88024053b20000e05b37c00ca02af30000ea5103c002e08074a700025880440800071080010109db110054080058f003de8801c08057470048308044082425d00006880cc080dda10006108070080024b1d193080e0097b89700001081b00802ba5000cd08064,
  0x5751c003044c4cc00020679a800480b24480084080103d0015a0807e0800a93028e4c803c0803dbb0027c480940802eb100966c806e0b0626f000008804208017090cd27c809c080c99d0082b480a804b02c0022080eef10001c880069ca5fc008c255c2c0052024bd000320801597006d9c81c0d14d8c00c0080b26d0001a480500800e6b056f548004100000d1c57d4c014080f107001b7c800608000b30151308036372374019041b53c027e0805d5500047880ca0d5f6c01f20300f0014a0800283022cec8024080011901620c80380819c3d000134806c0fb18c011e080181d017fd0801e088b24000e0800281031558801c0809c1100096080a4bb6108002205c9dc003c082159b00009c8038031b5c001e0ec110005a061ba4005408952750000348052abf4500008080817f0012a0801e0809b9500c0ec8040080429d00c204805c02e06c0466,
  0x16d94c0014080453100607c801ed1c9c8001e098246100001480167d5800002004c4c000760801d9f03f02480660f4698001a1fde0c0054b3bc0402c20a3ea8024e03a3040052028ff8003008003010800407014d490012080421f0006e4800c08000fb00f4ec80122f8368001e19f59c00060222600074080d23b00011880d0080637700628880e608017f502a494813c080115f01686c8044080e90f0005ec801ec7a6b0002818eb8000c820000077c733080d80374c000a603db9c000e08f33800c40801421004e90803003ce70002615746c006c080e1e500112480660802273001900803c0809ac3000938803a080110b001efc802c08019510ac22c802a044ba8002e0829f69000a8c808a30ad28017610329400be031e300174082e5670000a885180c536800100800c83159b588054926f700024d753380006,
  0x2023bc0002080007f0c7238808e0ba1d4001e0804a890027c080080801b5902bab080d0089fde50000f0800c080ba2b006348802a08003df01a5148012069a80001e21cd1400420800611080064d002dc1014013bac001bc08ead800dc280890004860d08000080800cb300329080240e6f18006a080430700116484fa080002f08000df13e3a1002a048d64005a0800977028b688018080568f0012888024080085d0a00a080a01fa9a0001e89ac9c002c0821c6100019c8076844f2000f00800493110ac080060801c4f01394480140894f6d00010c80460800b99117780802a22c194000c3b20d4001208000350534308134085e4710000388220b85d3800d80731280048a695780012049a7c00b608020b10be89880dc08000291b7740809603933c00500803cb505119480cc0807ac010e027a40003001f52001fc0800089080040f03694900f8081a9f90004188016,
  0x8004cd0f119480360801d89002da880240800de715aef0804a081d2400100800dc702367c80548e499400360490c80092dc4224028e08049450164788358080788b000978828e0616ec001a1a070800280b7468008c08000d3095e00809c080010f080028307dc09006408000111be4008030080501b004b6080140802b13000a18800c085a49d0000a0801831f2700006080a09d00229c800408003fb00f45c804408000470800277164c9d001c08005657607648014426f1c001675ae780050023918001008000c101eb28808484d8c00062080154902a0d480360996447000010800a08cab91000024808a30f7c8003e85006c00580812f2b00021c803e01fb400174361f5802d6080138b00689c81da0801ca500b7c880c67f517c007e56b6f00018081f12700134080ba59727400880fd89c008a08051a10007c8801e080107b01ab8c8026080468d0006e0807608000add34004800c,
  0x2bbf0000c05b7e800300801e2f0208f881680c9f78005a02b92c01260800c95002688834a08041ef0004fc808a0806b5700d36080dc08b57c30000a8815e080018d08007db00d60d002816ef6c003e0b55a00006080e74900033480d20800713a301b0801c305d48001e0736d40036066c300048050700005a08007f70024248008080103d049f3c80066fc29000222afd4400083121e400d2065ab8003a0806661022eb4813219242000720299f4005c04c75c007208019db08f4e0809c08002cf3853d884ae0a33d402000824f850003ac819eab4090002e0e0c7c00300263640032130ff0000a04f8cc0014362cec0022085fe130001b080025d5eb4004644a120001a1fab94008a112e280016080240b03d5cc800208419bd00014880dc0800f950044d080120800b93a6e21c807808008c3003cb4803c,
  0x52da400409e32bc009c08009a9002ba4825a1c3720003c1f7f480120035668003c080024108002f5030af1022232750c002e0801b65076e30800c2793a80042185ff400aa0800287080050b00ade1006a08002810b9fac8006080658d005dc08044d3f2f8000a0cf4ec00b00819ab7002554800a080325d01ca10802608012cd2e9a5c8142411120003c0800dff0a1a48813e08009250064a480020cbfc800a6b5ad2401560b4570003c080386f017b68803208024a101111c80460b665800b6080b3cb00158c83fc1c6e8c006a081185100177080440802c2f00ee5880723a69c4003c081a4970005e4800a080794b004ae88026081c93300035c821c0840b01000154800a080028108007eb00924100860801c4b0acc3c8060103934000c47a3a4004e08033830088408076080134500a98c808608011c50176f8803a080b48b00021c806208005cb3bd13080220832fa700036c803c0a371c0042,
  0x2a7240028083bff90003fc80080801505001b8c801e0829321000100802205268c003801a4740052080076d1211288014454e80000c08002230b8568803408005cf0800685003901001808001f700c33080380ac42000be0884ff5000054801e021558000e7cd8f4003c05e1ec001612b35800b606f9c401aa08032cb010b68834e0890b400941338cc000608177a7000d38805608005e726cf84801c080242909aa64807401ada4004c080254f008ba480081b9c4c0148078294001403fdcc003a080002b45ff4880180809203001ae8806052e70800029feb9c007c0800a570076bc81e808003c7004b1c8096080202700485081489a434001200804e7901ec0080241ccba8001a08382400ac0803e2300978c801201c458035034a488005434ffc0000c0806809006f388058080042d0179e8801abd8d34000a0801a930357308032,
  0x905d5700001481200819cb5001c64804c08010af00e7e48014024e9c00763a3638002002d74800221170e4003ed1f038001608000fb01b84c805a08009230052688050080058100f7d88070342f48002c71a590005208017a52785bc807201a7d8012203817c016c0804ac501f6ec800c411fcc0086078aa801da35803c041408a69df0000448082025c68001a06eee400520b04f0002c08039fb00713880120800a75021a7c801c080303b0a6554807a08007b505487880280cdf6800301b4248004e0898cc5000024802a08006df019b1880180800f1703c3a88008080ac390002d8800a081b36b0001ec8080080013d00fd84808208009890dcf50806c0aeeb800600927f9f000018804e081aeab0002dc81e2080413f0057e8809a0801e710013d4830803cbec010c37176c02945c073c001a0903d93000020805a0805c2f00694c801601e0000032,
  0xd57d40038081dff300026c802a080097100e2e8802a18fcbc00240a2184001208f678003c25c360011a08007cf010f54801608002a57360808038092a50001008010250053108054080020b047d788018080028303aab8807e0810e4d0040148024115284000e02ada80060134c18001806af4801d808005d5aa8638842808016af006aa880a0080016f080028100d3c900da0800edb0012dc811403478c000c0800125038f2c8070101b740024080015d03630c80c80802b3302075c806601c1b0001808006df012820803a09e5c5900000c801a7099480034ad27d0000c0803cc7000e288038077c4800400804783005d78801e080708d005e5c801a303db8001008000c706c8e8804e0806ac900024c802a080017b068b68804a1cb23c02ac08002b33b3dec82da0263880042080074f1ec74480421cf4a001fa080457f04315c80b804e864001208056830006a88062,
  0x3747c00260805f11000f28800c040f000006080103f01c77480101b92dc00080806c9b00023c807008008dd003d148014080250108234c80067c6eb00016080038f4841f4806208354000d008000fb20b0e080aa0a9e1c00e8780bf400080800827009f5c8516080009551964081a8092237b00003080ec080b25b0008988028135768001808042830228d880381df858003c35d3100028080701f003de0802c080038b01f6e880e20800c83119a548066038ad8003e0815c310016648046080012508002f503af51000808003d7003ce0802816707000441e0938003a51f81c003207bb9000f408007ed967de880960802a1d0053048066080332f0014d08008080c5750023c08010085c69b0002a080720801f5103006c800c08000490908f480fe080058f01442880c40572a0004208009c7001a04815608060110066f083ea85b8dc001403128c016c41f0c4005c08005b3064dfc8004,
  0xcf988001c02b2f0001408005c906a018801808003590062a880120802bf30022fc80603d576c00245bfe940082cb25d80044080737f002600803008006850308e0843804411000c00800355baa6108058bcbb00006c080144d00cee8802a29976c0002070a500024080044500989880062d2b24004e080a6b5001160806a080179f0973d4806608000d3019140804808888ad0000308032061c84002808002590072fc80425c1fa80036029bd4003885ec14006a08000ef013e18806e10c60400420800115018ad8802a0803217009c14800a08004cf0a6200802608003f109f2a480580800481004ecc80860803703000cb8810c080017b145e60881808078830122b080286313e0004e08000e3080011544f64d0014081814f000cbc80184da4640004080394100944480145e84fc0088080017f20ff7c80920c6188000408003b928c200800e084a72900005c800a08013d50070b08036,
  0x8067bd00cde880ba69b17405081ec114014608013270087e88046201eac00200800eb1001cfc801ed985f0001c08065530002e880246a50f000240802b33064578806c120810000e08025bd0a56c48046080def500088880ec0802911000bf080ba081bf23001e94809a08014e701d98880d42e270000280dcb900018080b7d1002e80800611513400e0080bdeb0001c4808840cfa4017008001f30960bc809a24a4d000aa091fd07000044802a0808f710009b8805e080017b02831480f20861caf00020880340808119009720801a0381340018248dac00640800685023a6c815c0469ec0314080a62500e24c805e0800623006fa880c00801aff01aa48806c079d40000cc249d8002c081e9670001f0807034daf000ea0526a4000e086c3890000808064386628027c0802e0d000e40800e08008f90025cc804208171530001a08012080067903feb4803c05fcfc001e,
  0x802c8700093880841ad730000c0805eb70042588040029988005c080022d2d83e082280803445000c708088085352d0000c080a2080152500b2d4801e08047fb00dd40806e080071331d60c80520f7ec000142f112801903bed8800a2080ecad0025ec804e0802581072648800c080046345e1008014535ac80010573bb800120811ff90005048042080099b02379080ae6b0fc400ae0800557031b48827e989fcc0058044424001e0fb7f000a408000e90385e880481154f800a608007451af2d4806e08001a307d23080120820a29000ff480a6095a0000260801ad704d9d4806c0800d13023c6c801806ea5c00d63003000038239e900028080094302a84080ea947e44009808000f116aecc818a08007b501159880600800b6f0aec18803008004430361688014dad8e000060c136c0064080b8cd00057c801a13521800365347b4004c0800161175d048026,
  0x801cc9004ae880420afa640026b69d280064b46e100014080e3e10032488054080205101b6e080301830800066080c81d00315480840800b9b0ae7c4804608003cb00936081b808000e9080019101d45100540800595b5b548806609fbb630000148046a0a9100020066c50004210b2bc006a026a7800e002220800f60800295007244809a080fe93003c48800c68fa600050080055d003e80804658d2d4004e79ba380014080754d0002f0819c0314e802be08108ad00366c801408001f30f8f6c80120bf770000408be97f00001880cc0800065080008302fa91006e50ed8400104c47b40014118e9400240800be102768c80340a6977700000c81a4080426100153c80620800257063470803009b1261000010800c08004cd03261880040800d1f0087908068c9832003340800b8909ef88801808014d50069a880380800f6b016fb880600806e750032a880ae0810c8100479c803403cce4006e,
  0x80c2b3000248814a080161520b02480583169ec00c80b1d64005208000951c7c7080bc2c0128009408271fd00021082300808405001e7080040914b8001a0deaac00283fd974002c1daf7c00120800b470040d880280801723017778801e1042bc015c080028d1d0d3c8036cda26804b03874c80024037e30003e08bc4d3000014801801ad2c00787e4184008808060df017a84805408009fd274bcc80f60800259080025f03cff1007a5915740012080c92f0012e8806c057640002e080004f66fa5c80da03a8d000d0039210013a58d77c0012080d957006788802a082140f0000bc803c0499cc00460803a0303bb2080080800d8b0062b08078080766f013520800c0a5b487000008805408035a10156e080041142880002080a22f001ba4805e0801f4b0f30d880cc080ace7004680839604950c0288080010d08a8c480680812fb3000fec800a081a3b9000720800c,
  0x3a524003c02acfc00383cf44c000a08115f100160883c808001fd080022d02ad59034c08036f7002310802a17ac6c00aa080142f001508803c08001b72bbb90804c082c875000078805c891a40004c0823c800241470600026080f40d000614800c0efd2c001eb8774000040800b1520af48803c08004812bbe408074080510b005b78804609e9aeb00000c80183457a4009c0419940044080079d00c3ac80ee080018505be008020080099b133fc08286d5f54c010808072670047ac81c803ae9c02588aa404007e080652100373880320366340036085e723000158801609630c004e080245f03f4b080960801df5046d04800c17073c000807082c002e08003b308003f50121e1000e0802fab0034cc8034b7e364000e05008000240835d9d00057880300806d4f001a48800c080247d0cecc0805a027f740054080096b001f4c809c0805ddd0017fc807242eee80300,
  0x80dc3f004df482ea08122710012e0808208022e1036bc4800e0800517134e008006376204000a08001192cbb6080560800c0701c3dc830c0800419028dbc801c0834105000054801408da1c000c3e28ec00240802ccb000514805a0278a8004601bef4001808e651b000054805009e614004608000131800017a2b6410096698964004a080090501de0080780804d0500a3f08010080086900ebb0818c081fa6b00043881103cd618000c44f6e0000403c198003601d274005608052e500d28080720904d9700002c80582ced0400540826fb900017480080806b7500bfec80523394500008036680013c987d68003623126401f408030d7002da4800c3588dc001208004c708005e70050490052,
]

theorem S0 : RSFrame.seg 52999875000000 52999875997822 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010104500504554140055100045454000105514505114555555155455154555145515555555555555555445155110145155544155545545145055155555155514545155555145545545155515554555455155554155455115555555515555555115555545555545155545545114151155555554555155555504145515145154545145555555515555555554555555555555545555555555155555545155555555155555555555555555555555555145555555555555555555555155555555555555155555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999874991808 0x0 D0 7487 = true := by decide +kernel

theorem F : RSFrame.finOK 52999875000000 52999876000000 52999875997822 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010104500504554140055100045454000105514505114555555155455154555145515555555555555555445155110145155544155545545145055155555155514545155555145545545155515554555455155554155455115555555515555555115555545555545155545545114151155555554555155555504145515145154545145555555515555555554555555555555545555555555155555545155555555155555555555555555555555555145555555555555555555555155555555555555155555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999875 * 1000000 ≤ n → n < 52999876 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999875000000 52999874991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999875 <= b) (hhi : b < 52999876) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999875 52999876 RSData.cov b hb hlo hhi
