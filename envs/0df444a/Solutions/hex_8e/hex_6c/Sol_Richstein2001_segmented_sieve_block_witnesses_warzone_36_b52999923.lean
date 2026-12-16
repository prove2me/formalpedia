-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999923
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:45.316868+00:00
-- url     : https://prove2.me/submissions/5a0f41b2-07b0-4e60-a94b-7f64a2635d2c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999923. Every even n in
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
  0x8025ab00daf4803c08005b307f08c8080080357b0008d481c601aac0006008000431db5008020084648f00004080b20800dbd074d2480360831e47000150801a08548db0001cc801e95a380001c080134f003678805a524064003836c5ec00401b18e4002c0800e5d00179c801e080028101b1f080a83b9fc0000a081d25d00189c8054246f9c00260424580016087421f000024803859257c001625d2b00044091e3801bc080458f01447084720820d5900033c818208000b5080035905375900a6081ebe1001254801a080649f018448800c080440b001df080104c48b0000c0800c9d009df880080ac9d9d00000880660834640064080010d2d2ae4800214fcf0001c080005908001b10aad4900140800989003070807c16bd38000606edfc00300ab1b0d00000c80020629a8001c0805da30007b0800e7876c4000a01db20002002dc20001ebdb194005401e7541462,
  0x8005cb49fcc0801c01c63800184e6d38001e1d61e4002c080a98b0007dc800c09cbe400160800067030000806003bac0016473ea78014e0ce0ac02908e65f4003a0803661000b28827c08001df092fd0801808177110004e080b608031f7000854803a08003cb240e4080060b18c4001808085e10006fc805a0807b4f0155108066082dd67000264801a4a6f50001e08000a314f744801208006d30020b08024081a5c30002d8801808000fb0506a88072084dc3b00004c808208008a53f1ef0800216ef64006a080016f0f877880ae0a0a19f00000c802c57e9cc000c075044004603e76000e00313a0016e7afabc000c0806f85000344806a08003df21583880062bf83c001408038dd0029148054086bbc10001b480160846bdf0000f080360801475003fe4801a051130003009efe3f00001084de360b94000e081d8550000e8800c0800d5501c8e0803abdc6cc0054,
  0x80a1c30003708070180001d15c0308008198ca00072061d8400cc07acfc00428ff920003c08225850005f880060809c35005d5c808a15d778003608122b300011c801c0aab2c00860800aed11f39880f60809f6d0054c4801c0801127007c5c802c03d91c0028080d48d0006e4802a08009ad004398803609e914500000c802c16f4d40084054bfc00040808819003c24800e08087710002c8804808012310563c8801c046a40002008000df080015d162e01000a0e82e40044d65fdc0084080002506391c852e0808fef00820082880817daf00049080f00801a690f5590802208037ab06ae6c804808024f702e1048090183024001a0800b89115ef880100801e8f00d098800c08201230003f0800c01c2a80008027928000a080013361d10c80120801763024f90801808007273bffa080740800455037528800408017090136b0801893b100000e7f6064004c243b7c00540212f40032,
  0x800047080010d1603810096174c6c003e080a28300098882aa0555540026080009d4cd3f88022080534b011604803808e8447000014800a0801c8b0dc050802c080010d0f2248807c080f265000120802008004fd008020806608004cf01004c801c08b2cc001808035b700597c808c086610300010c8028076c2c00600807c93000564800e9c18b8001e5a883c005e080031d00b970804808000c70a60e0808a0800d3d00938480d20805045001218817606649c01560686b0004631862400141230ac0096080002b080013d6fa031004c080062302f8c880b4080008311da50815e0800fb50bdb8c8064080121d034134801408032a700161c801c0d3074001a066998002e08001f3080028103258d008407c32c001203fcf0003c080074b002aa8801807b678012c077df0001e5f2974002c08001e7040bec8004080060d0078248024035b2c00de08006ad00e9708372083257500053480743b986c002a,
  0x8004bd0042d48082080a6df00297080e008147910002b0801e033fec005a080a4930028c0802a080018d06719c808a087fdd10000588016080028d012da4804808011d12f8af48008080321504db0c801c080008b758f4c806003ce7c00380806251000d34848005f51c008a160990001c080603700757880487e10f8002a0800ae7002e8c8002080a39f0046d0804cd0c0c800728a8ba400120800a9f01a19080260cdb0400480b2d5c0028976cd400da028730011808001e7080026b024cc100843d6a280038c75c2800240a3f000042725074000c1dc63c003c0800d0101bf14801608000951f35c08024042b58005c080d745002840803a31491c00a8440ff400563f425002940804ad5002e48811e0804e1d0012fc804a080201b063818804008253f3000918803c2101e0000603e9340092af6e50001e16984c0036080191b0046d88004,
  0x795f80088075e88005ab8ded400420800071113a00803e08002c51e2a04805803fb4c005c034b44000a0800047080022d05b2d9007aac21040358057e7c002a0812365000db080440802f4d044548802a0800aed99829c80be08362c30003d880381049780016324bdc025aad6d88002e0ee6d4001ecdc890003e0800a6300346c80480946a7f000034805210ef60009e08018c1000b448012080010d74b6c080f4833aa8004e83e5e4001ac45d580028080b165006af88074092d53700001080780448a001b608004a90a2ac480d005d69c00f2080fa21003fb0801c080ae050080e88050080ed650001188012084392b000044806a87e8e0002c080d289001d1880220810ccd004fd48012080295d00096080125c3ae4015e08000d3013780800c08011ab20294881ba08000ef010884803c08032f306657c802622a2900058082f9ff00018080060949e4900000c8140,
  0x8003fd84b0208372521a4c004602145000021f9f9c002e08010a5004dd0802a080c293007e3c805a044448001208007d301ea8c801408001af01408c8058081e7070008c48006080007fddf100806074cac0004a08003710064e4803a1d6fe8000608000ef02c7fc800202c5d80004080275f0013e0805a08000e5013c74801805c214000c080022d00f7448086bc8a4800040806c73000990800c0800061088608803009754f900001880180802ecd02407880320a97e4005a179950003a0800049036f24805459502c001802d42c004258c680001208040db000444806c08009eb018c548002b71e80004633404400aa0831cf70000e0838a080904f00a1b48018af4444000a0800a93001ea8800c08003f52347508036222384007408009fd0214b481fc27f51c0038083109d00005c800a080019908002950698a1001e080134300f4a4800e08033f100bde8804608003a10201e4801a,
  0x801da500de9480469359400054080044f2d33a880147d1410006008037d505c5d0801808005d10085008054b31f0800b4129130002e140f4c0522d8a8f0016204c61400260d28c0001e55f21c0034284eec007408004190e6bb48024047b24001e08007d39610d0801e0800eb101aa748006083b11f0000c8800a2ca18c004e086ec1b000048803896b4e8005a08004c7262aa48042080580f00e2908004081248b003e288050080080f33c0f88054080391d0007c0803c5a8588003408126490014a08020c2f320003c09c647b000008802e0ce6dc002c084af4b00004c80a608017230058f88018031c3800080801d6300abb88028081e05b000258808c08003cb00a000800408009ef0d9b18803c08046d3000d80803808054f700163082dc1038380030080018d030fe881b00800cb5002db8801ccd55a0002a080325d013f44808a08004c71c7898800c0801475002d608080,
  0xb520a402a6082a523000910804805c2a0001c083da0f000618802abeeaa400020f00d0003663397400040800a7b0c7c74801208d7275000078800c0800089022aa0803008004b1005640801ea6854c006202e24000167e219c0026b16d48002a064834001608040a90130c880a20841dd7000114800e21dd78000c42fb300018a391e0003a0650ac001208007c34ddf78805408001330487208032104b34004c080049d0800827003c3d006c06c4d4021609ac2000ba080507700444c843208008ad004ba8804e0809ac300614480023e759800700801c27000be88038080281f018b78802259c1cc007204fd70006e1086740022081fff3001710805a01f47c001a43c7780048041de8003610000b50aecd4803061c3cc00060801d69068a80804c02233800080800a7f0035f8807808026590029f880242d0d60002a,
  0x3f35c000c080cc61000154801608076b500ba30807830d140006e082bac00300803541002594804e08392a500047880dc7b8850027c5c9d48002c08505f10000e0803458225800503191d80082428e5c00e4bc7534003c0eb9a40068a3feec0042080172723fcc0800c0800e17002968819e08001e7018eec80ba020468004e07d1d40048466edc002a0800ae500cf38801c985bc0000c4de128005c01bf7000420801ad7000fdc805a2062780004080510700033080c6272a9c001e0800b7b0118388440080136d119e28800a08004d5bb083c800808039bb003e74800c08094e700fe74803a0807b17002028807226619c00380abe84001e089ed800340468c000e49dd0e8007e080926b00458480087ad91c001208005ad025eb88058081ce19000108806602e4dc02f008042e30061b4804e0800aed001c70820a,
  0x8060650200048050080aa390007f480ea80718800188377b804980801db70021c880282f7d38001801e4c8002a0801733000c8481144f92b4004407223c00100800107080028304a8a500e40801e8f08da148032080099b007a4880580958f8003608025d905facc809007a4b4001a17a8c8000a85215c002642bd6800420800083020fd48016026598000208062d70061dc80420809aeb002db0804809e980005e8d072c00b008194f5001f7c800c080194905f234803a08012b50598f8802a0806647002484814c0805e45025fcc826808001bb01dd6c80f00245f4035408001b1034074808002d6f4000c08004d509259c8096a625300012087b29f00008c800c080470f0012bc801698ed58003604164c001e9198c0001a08002574349d480180afbec00100800c6100768c801a08015911338c8805208020890079ec80140815c650005a4800c4afa340018,
  0x39512803f408010f1082350803008007ed05dd50800208000890800115062bb500f0080092b009554801e080044f00f79080b8855300004a0bdf4401d80759e400082928340030030b74000a0804c8d000618802c0833fb50002e0800a0800a61ac9854801808002d70768fc8020082b90900008c800a02014800fe26f7bc00a60800419014a00c0660801a0509a3d4800c3fdc74001404952c001808000df02084c802812c72c013a3d660003d20582140174080690101ff6c80300800f0b0019dc8004080065b142f1480180208740072925668005c0574c0006a21b394003c080002b08000d306b79d008608087350027b880187d34c800100806c3100a068808a422e140006cd9908000c1d3ee0004417e9580082080006547a86480360800a3d6eee18801408005d50239c08016080080f05565c80243bd4a4003c08001cf01c0d4803c0804c1b03c12c8090,
  0x857bc001625161000a408000ef1849e880040800e6b3abfc080ce90a33c001c723b94029608008bd1f69c080420823a830001cc800a0800b65002c88800c08048b90057f0801408012d1006c688016080005302cc4c80e4023ff400060565f800200804bf7001fb88030636a5800ac080446f019f5080c80815f5300046080481ce9d000160801e710c13148030080082163c954804408000590d98dc808e080337f0403e0817c02d338000c0804fdb00e41080240ac5f800040802e070005408060080033b8f4a8080cc080003b0527e880324dcbfc001208011fb08492080109735c0003e0819b23000dfc827603513801609c6d08009c0800b03033a20800c0808a5f006c4880143106a0004008054e9014d60800624938400080801615001cc4800a01e9f0008408005d5021138803c1dfd30003001fb9000380201e00012817ed4004e080061fb958208084,
  0x82767f0005fc805a10229800720801d530242b48058070f44029408001eb23e7048026080c911007cc0801e05c2f40034080013906048c80260800301034730808434d708000c219550004c08cfb5d000018809228d794001e99d5c800060800e3519ae4c8036084bdcd000040800a0ee08c01341ba3cc001208357b3000320816605c4b4021c08003c705af9c80241aa8ac009608001f3009ac880064b04ec005c02ffcc003c0f60bc00120800a8500629880520806a8700269480988993bc0010126bdc006e082beeb00011881080804a5d02193881cc080341307a310800e0805ad3018be4802a19546000306218000048080186726b51080ca080d2170023f480740c4ccc00ea046b20002e04719c004208001b708003b900894100800814ab3000ec0802e4e04ec001e080b435002598802401b1e0024e080247f015c94804c23489400f8,
  0x805029001170819ab6efac00781ec2b403ca52b8880020152548003a08005f301350c80660800151014d488002088ff4b000094802a0800c4126a8c0801e8ac2b4005e08005930e6dd88006124e84002609df90900001080525359d40038080356f082244804008000e903216c8006039990000ed0193c00220800e27385170807a08000a7080016101825502bc080637f0005dc8002118700006603a334003a080046908a540804e080089b033fcc8050080179b006194805406643c01d40837bf500037c802e08e3623000018801a0802e6f08029480060801e25000d48804e08048cd00be04808e0466e0003c5c28a8001832ef68003c080062f00cfc080120800059080033d0361ed00ba01fcc8018608033a307454482b8094c63f00000c80240f7134000c58b00c004208003a9020c58803e080d60f000f64802a14cdb8005808001750800481013a89000838e138000c08002512323a08012,
  0x1126c8000c080033b010c508024289ea8000209144b500001480784ff664000a0ffb40004a029044001c09ba54005a03f6c0007408027b3000fe8827002f6f8003a29601c000c080040908005ad006c2500120444a8001201bc84009608000bf034368800c0ddd6000140ee138002208109e700555c80189a0c44013a0800ed51e1910801204856c000402acb4001208060f5003a8080480800b7b033b70807812db00001286c91c002a07daa802480969080130522c48000c08000df025680802c7709380018025df800de19d224007e064dc001180800101080016131a97100fe08005934384f480100808d01000b7c80180858f3d00006c8018080062366936c80382cf944000a081fe59000090801808038a7002d6080d808004a98f4cf08008077da0012aceec4400268a6f8000780800c912b643080a0,
  0xc6387400940a48a400560822e3b0000888058bdbbf800300801733008778804a0800ce500298c80224969e00006080634300fc3c80320a81f00006a6525c00220800b2300b8e0806c30ae48041a9e1dec0326028c88009008004d50063588016081989500018c800e0800ef94f7ba080460803fcd0005f48006080222107ae38805620000052faba4807846bcac00040812dcd00027c806e78ebe8001004fd5800a40803037049720800a0569f4002c08023b10351dc800c055dfc000408018b310164c8014a127bc005e08013c301c950807a08002bd00f064801c080036d01035c8006096828007e080034700b70c824c08011ef049c2c81d02774bc00fa080e8eb00099081046d59f800fc324f7000d808bc66b0000a0804008000ad08003a901b36100366939fc00020800065219850803c0801607007198812608024af0075a48024a8c5b4004608000e3033a688078,
  0x39090800367de86400d80800985005fbc801808002cf00fdc480240cfe140018761554000a09f810005a077ae400800b32cc004e080a43b0010a0839008000c702b0c082ee080047f1624848072080091d008600803c021d880018084ba5d000178802808004a9dd7e88800608011590e139c80780800683003aec8024082a0a7000654800c09d8e40060080011b02b014800c036c5400021ac030000a08002b300a2cc805c145d74009c14729c005e0814287003bd0808c0956a8002e0801a890cdbcc80b408000c508000c701584d00321513f000042812f800180801445000af8801a089d51f000034801c0804e2b027c9c801e0803d1f00d470809816ccc001b408007d3970518827808004815ea64882ec0803d7300087080300890215000030803640526400020806cf5020cc08006081dbbb00107c8094080a1050009548006d0a8800038b164d000481386800012,
  0x80281f0005cc81d20829341000168800e0800fd10507c48006087f62700014080161e9ad40002197590000a5de64c00180800dd500228c802c0318dc008e2d1f98007208010c906012c805008004fd16436c8066942208003698db24012a08005ab051ac8812008004c106100880b408259d30001e0801408022f7033ec8802a080010104055c80240800e09002d4c806006a03c005e080007f120ae0800e080029500f1b4802e10000e5614bc8800e0802e79013f54804c08001a500bed4809c082259100020483609a4ea400ec11423c004e087d8b50000b8802e01d2d400200800ae50592cc802808005fb002cc4809e080009d09c820802e03ad34000e2fa80800360800511d080ac800c2a6824000a23a5700024081d0bd000168809802ce1800300288e8002a2a38ec006c08000ef31e4e480300a3bbc006608004a307a4e080280800301006270800c148cf80038,
  0x804b3b007e5480980801d39000be48046080172300183080021a3644001208bc03f0000588034080065b0afb60803c0800679232c98804e24b2a40062080015d080016f04bfc90070c5f9e8002a080127d34d394802c08025f700df048042080283d004b6880127bee4c000c080580d00d0f4802401defc00d608b662d000018848608007d300dfec8006080003b052290800e0359740012080122911d73080f0080035b004ab08052080411100b94c802401cd3400e60a09b80034120390010803006001b681dca40014082491f0000a48024763a2400180800337104af480340b8f44001a080abd3004ee880340279f0000201d4dc004e08006113d9f70801e080016700e75c800c08007c908c45c80040e89ec000e0800eed029938801e08003d7003c74804e0800761002260806608012410a736c805237251000560802429033b6c803c080d0c1000b2c805408128dd00022480f6081b7130001b88216,
  0x88691d00003c80543f8de40024080ff8b000bf4800e0806f61000a90804608006d3002964804e1839d8002608004ff00373c80180269d4001899e03c00160800cc795e2f08048080ec29000120803c0818d6900097880320c7f5402940bccbc024c080056503cadc815c080413301f6cc803608005d13090a0806a05ebfc0006394980001e080e7050005948006080007f0d11788054412050002670d65c000c0800ffb00442480820c6f1800620a6214006ac47010000203e2c4002270c06800306c3a0800060802e5701c26c802c0368cc00c401e2f40042080016fd6e3a880500802bbd0005688040145248003c080940100822080180801a510309908066065e5c001808097a500fc9c803c0897aab00002480320800779040d4880a65bda5402cc0801139002594810c0820def000084815e08114b90024a080fa2750ac00a222b078001e,
  0x806a3d0006e08084c1a068009c08027ef00aee0806a080b7f5000cb4803608000ad08000c50c6ba100ce0800eb700587c8036081e33b000a1882c20803b03003a748060080e2ab00198c80540804cfd00237c808a080296f010db883360802f6f06bf7c801808001bb037bb480741ddde400400801fbb04a3048002021070000457bbf80026b5ad44007802c354000c028acc006408000d301bd44803603af80000e080008908000e909efed000623f24800360e60ec0052262ae8003008000f109d15880200ccb6800246762e000c639696400c0490714015c08df5b900001c8004080138b0bde64800c080050b00761481ee126e600090203480011e08056d500351c823c08005150a44d480760801bbf0022e0803c2480b8003c0801297001110804a258afc001c0800d0100911480146afd9c001c086a7b300002480240cfb640026080017f03107080280803cb5013b608012,
  0x2b35600012a5d11c01040b626404120802285001470801824ed6000200869cb90000a0801e08003370779d4803a0800a990a0890802c080003d08001010a8c59004e08003cb023dd48016310d7000960a319400300805a9d0004748026080091d003bf8808208529c00cc28000072f6e1480bc08106610001048052080aeb9000c0080080f8cf0000416d778006e08006a390ebe4805a080187f0538d88004080011509f2d0802c089338004605835c02d2080051500f8a8805a08cf540012717a10000c080033b07a0c88010080503f000bb880986ca7980114364ae0031821dc700018079300007608482930002ac800c45e9040006080094dd4e1d08084025188002a0800fad04df4c801e361db8004208019ed08f0ac8026080c1030012b880168ad2fc0014081069f0000dc800a0ec9a000080800c0b186010800a080149f00eafc803e080026b01dd8080f0,
  0x1a71a000781b74b0003602c4c4002a0800377102a7080e8080685d000ea082ba0807c6900ac6c80588a192c00ce3658600022080148d0036fc803873796c00100801c5500783c8044080ebdf000164800a0803481004a70804a0bf3e400b4a2857c011808137510000fc80060800a636fcbe88020471c8800480816c8b0007b8804c0800fa3017d3080b00828ccf000470805a09089e900004c801028404c002608199e50001108010080109100bb50827003c33000720836d010000fc80440800e8700706c80a808017b908b7448016080065b7aed888018034248002c17012000427e855400360800101076150801602d4ec002608170ab0002188036024c1c003010fc0c012608003df26d82081f20800dff2e1fcc80120800557008c78810c3d4ac0002a08000a3080085301728d00320800089080009701bd29000a2d24cc001e1f6788000c641520002008030df00ac6080a0,
  0x8017ff0029b8800808069890004b880220ee0a4008a024720002008002c51c38e080280800419818970801a08060e900142c805a05e198003c080007f028e50805e3c36cc009683497800c608049ab00120c813e049ec0021c081523b00010880cc08007cd002430801e080037300786c8026607f4800120229c40042086d679000040804c0800119083fb8805008003b91029f880e4084554b000040800a0803d7b00165c801a302558010221296c000a0811327000660800c096a080080080064775d088808e08808370000fc801a05ff78036a0362ac002608003a10216688052b2e00c003808005cfd9d8fc800c080491f02a58c8016022680002609eaec000aa31b20001232f49c0014d9ddac00f4080556f01c38c816e6627900066733c74016e081401700046880680a4fd1900000880280801ac9003558801458be6000881ef7500038,
  0x80676f0052f8801208121730016a4801e0800805358c08807408003974f8e00815003caa001128076fc0006080a31f007ad08020080195100d1308066d8abac0012080243d001000800a0800af10d49ac801a58d2780010080038f2ca1f880900491e8002ac23814000214252000060803b450014cc802a0801ec50440c080362c846c009a49e7e001a002ac20009a0814b01001bfc81bc080066509abe4800c08003cb02c70c80148655a4004ecb6078001c080013909e52080a43d9f58002204aba4025a063e20009601b79c00b4085a8400a20801c4f003c88808a9483c400640805c4b0040ec80141543ac000408adc71000054804207618800140a0910002808002ab2b7a00800c537948008a0823d3d000654802c0800b0310a50c80c408db28700003c814aadcbe0008a080aaef0004bc80500800977002c14800c077c2c0046,
  0x82361500036c80b47851e40230047654003009512c000a08102bf0002b8802608001f704310c801e080006579ac20808e080085111474480080800011391ffc801c0802b6d00135c800e082f0470000e08052023bbc00080800bcf0020d480062498e0002a08047cb00cf9480f0080024b1d6d34805a08100a50002a880460808641012804808608003b901cd2080a60e928c003222501000c00802cef000bb0808ac36dc4002a08615e30000388028048c4800485b7118010a07b03400580804c2d03c36c80240800a630590ac80720896d970000a8800208000ad080022d1b61c50072080b9930097308088080028305208080e60807f15008174803c2c836400ae0801c55026360802e09674400080f1eac002e080010f080015d017a19002c0800259043ac0806a0800e2709a7c4833008a07c300003c805008026c3010a548034d99adc000605e698008c080294704a3e0806608001b708001eb019fb50076080d5310013f881b0,
  0x80252700138c802c0f7894002a273e18008e08017770072cc8042498ac8003e0994215000014807008045f7000e7c8006080340f07eed08078080006d058aa0802c09fa58d0000088046080352d00999c8008097b9400960804eb5027380800a0800a970058d480180801b4102a3fc806e080003d16f8e0801e045304004008002cf0fe99481b2098740015008151db00182080c008002bd083ea080ac147ee801220800151080047f012cf5017408006230ef12c81aa01cd68004e02275c00ac080254f0286a4806208028310cab10802a080a463002d8c800a0812fa30009d8801213de8c001e545a48000c0800599004fb080180801a7b02fe80803867a89000b80807597010ce08120080d261002be0801e0800c83001434801e220908002a06a0bc0144525f0c01dc080222b0237ac803a9d902000560800737b71654801808732a700005c801015ffb400de1f9c0801201751580042,
  0x3cd70003a01e624006e0800c6100508080701c5a2000364536cc044a18ada00026080007f02a9f4802a0815b47000700801e19a704002a06e57000180802659061b40800602b5dc003a080016100d44080068f9ff400061ad70800141ca780001e080481d00271480ba3fc730000c037c4800580801d230025f8802603630403c41405d400208b58740042047770000c179498002a080d8a100074c805e0c18a800740800b5734eaa0801008003297fcec080209ef800002e0801c33160df4808c11a16404200840e8f00018480242a335c000c06055c000a083ab6b0000a8800c26ba40001201f494001208002e3011e688036080094f0019d48080134b6400960800283080045501dd21003a14634c0008022cb400520206e8008cac0ee000cc07eae8024a0802c2300792c8018,
  0x1aff8401008e84d400aa5fba38041208013070206348014054d6c000a286338001408003ad041410806661a54c0006080082300a868802e12b76c00300803ed70011dc80660634b0008ac42b34000608001a500e250809606fa1400360cae780080080025707a008800401a6100008082def30000e0800a1f481400081716dc005408001b1d446648040029fc4004a0829bff00008080700806ccb0004e080804b54a0007e082e44032401d05c00d204ce580030538888001ec51994002812ad04001e08072d9000870801e0912e40086087a93f000038802208008ad001b248018426a2c004e091de80012082672b00078c80563a75d800040595200020d9d960000a01f98c004e0814f4500015080ba0801b6b00345c81680820429000c24821608014e701ec008032024e0c0066,
  0x8001cf01ca44801898fe4c002e08145210013e0800e080f0ad00013c80124f7c200046080015b34641c801e101d78002011ce58002a4a5c84003610b1a801080a6d48021c01bef000e8707340000e092ad40016082c8c300007880320635240012080595d0004708022668f1c0012080139d012048800e11a9ec0004161a9c007e080055d0032e8801e7f8f6c000802bde4006c8855cc00460801cf3008e08800ca5e0a00416082800d00069482a0050ec401bcd5ac6c0036024370000a081565b000c24800c08001b1065a54803645f648004e0801237001fbc800cd91fdc0078081aad30000cc803008008dd520a0480020586d0003622168c003c08042d3000a0c80340430bc00a40b67bc001e080b27b0048a080040808d9100058880240938fd700003080860835b430003f48082300300004a,
  0x802ecd000960806c08002a1044b98808c0300d00054080042d00b5d8807e01e7640036080026901f96081421308b40008d93804001202e4c8008a0802ac504dc5c80721c12f0005808000472592c0812e0cf88400524d9c40019808000fbac96b0803e0c11a670000048018aa86ac000c6452e400a00820c7700012c80360442e0006008001011627e0802a0436bc004e080035b345b70804808004a3032e20802432530800060803dbb0045b4803008477350000e480ce080130700dc10801008000711d11b08182b090b400540373c400100800a2152a6ac809e080534700189881545862c0012c0800ae70805f8800e2dd694001608004cd0154e08038081a70d000d708004080044f0746e880aa37b104001e080064701e33880580801ec5002538804e63dc7400c6834fc0036609777a9000024801a0801a690556c0804208004d50075bc801c0801c270025ec808c,
  0x43f00007c0f0d6800060818c6b001884802608008a50322108078080103d2e2640829e080616f000354804e402c480030080f319000198801e756204000c084afb100003c8188080de4d0003dc801c083c97100038480080806a87002ee4800c08046d5008f0c8036032518001c01b1e0004e0800cb32a74348066027d38000c0803ec30220e080240800595004e48803c0801c2d0023a080180801f0f14d2d080d2080271900117c80600809557001e3c813ac7a3d800be08000fb042864802630f970003037faf0005a0800083080013353f62500be080134f1eca80813a0800f5b0220ac80fa149a78007463a8d001b0080024bb2c5b0800c080a45700141880780800d2b3ecf68802208011e70012cc80900801ec700c14480420a4760006605256c0054080cb050025148030080228502fa9c802608007e117da40800a08002e3233a0c800c44894400baaf0b6000a408068c500fe18800a0805d6702cae48012,
  0x800685d0187480381253bc006008001a5079e1481184887e400da083dd001aa08008e10045dc801e0d1ea0001208081c700028c808ec38b20000808839000600800cb300935080280800359211e0080ce08005bf05ba3c806479c044016410000ad119edc80040a2d5c003808000c7014384805e0800035080007f4823a100b4082f8fd0005888080068e880046052be400420807105000a68805408001f30a8180801207a97c004e08009a909e7c081da098c3ef00000c817c01b05c000c0429bc004608018eb041490805a01ac7c00d89608340054080009739603c803808001b1526da4803001a1740040a0569c002408007db00273c80360f47a0002011b76000180805e31001370803608001e728b214801e042118001c080022d0fab90815c4c8d980006080047f008e74801a0806c8f00084880a20e7404031e0b196800ae02ea6c001e,
  0x8050a1000dc881be081005d0039ac802208016c304ddd8807208064f900138c802049b37400221a6e80002008001df01a5408040080032b010bc0803808002b3293ab080fa080006108002f903807d01e2023fa8026a08d2bff00006480cc08000df19a7dc802e0800c9d047310800c124758002002d638001ca0764000201ab400005408024050029a8803c0809c11000ee081da080743f00ea14803c1e7f7c002808001a301842c8006089a53500004880503eaf68002806a45800060818af3000fe480503c841400047c929c00243061bc001e0801597007890803c08002b302afd8811c080582700328081d2080343700488481320800167234498823c0800823015500806c04edb8000a08008330085d4800208020e302dbb0802a080134f01b2e480241a019400d0187a9400060326e8006c0800c5f82b7b080202f03900060080013300f730801cb70cd8000c460aa0004e,
  0x13ba5c01fe08009a3008af081260801733041ea4802c29a84400a20961a8000639209c005a08004250454e880040800685007d4080120806971000fcc802a080c1970021a880140844fe70003a08004378bb8007a08001fd2b6c04803602a45800c4080410b0004b08176080677900085480361a1538001e01bf4c005e0818143000ae080da08000b51d46c4801c15a86c0002080060db111b0803602884c0054080031307d284802a0805d0b00b33880185543c800400800e8f0083e8803c0800f5900b460800c08009070025f8802c08000c5080011b15215100421f69cc012c6eea240444080020940255c80340a9ec3900000c80540821f7100045c8024790dac0014c2df64001c082b1bd000714800c08002e3028614800e0802285132be080060b7ed40060075a1c00d05a5c04004208012372e6410801a0800595007634803c1b191c003043fff40046080005908002870316f90078,
  0x8bd35f0000788036075bc4000608148310004b0809eb0e144003c01dda4002a2dc328018008021e5000f58807606b0f4001e080006108000c10429c1004401cfe80030080669501c7d88052029a540008b1d27400220800223033d2080420830cad000084829005d53c0358080cd09000474806e2567f0014208016f901b48c8084059964001e3faff8002408003ad0050a08008518050007c080177b00b208804802b938006e0800419048ee4803a393378003c12eac000144355c8003c0602e0000c020848001844ca08001008003fb0169f880080ae958000a08092e7000f0c802a08007f70912c0801808054110006f0800e7b6a54001e0800293025298800a080045d07a34c80508b73b400c01b950c038e0d1898010408026530010a0800659e714003010191400280803dc10451bc801804596c0084,
  0x809535007e9c803eb1c3980004080006704b4e08002080037747ae3c80464b00f000de052aac000c6031d400304771bc004208000890257288068040b3800b2080012524d2cc802c37306c000a39bf5800d8080686900a488802a01aa6c00600a16d9f00000c82ac06981c00d20848673000108805019b6e800060801b4100397c80400801e3d0027e4801e127e30003808022f70eba60800a3b0fdc0278080006d08b40c8030080d43b0008248052719c88004e0800be102cf64801407e3a400405654ac00620801a05129df08016081c30f000d148002080010109b4e0806054056000180800265043e50807e18000075be884807001bbf400e492250c0116045b2000342000003bcce3881da08197770004bc817c13b3f400580b72f400381536f4000c0254a4000c08096ef00cb9c806a080098f0447a88086080094901150c803a,
  0x80006553e68080080932b000360800e27056984805e0800257011c28801a0d74f400ae04e17800c44403700132080f63500012c8374b03954001c081805300213c801a01fc5800601a6b180018247978000a0801dc514d894801808004fd044b2c802a089e3890000308036080011b019734809018f0e4003042dd1c00960291a8003c0800d0103462080c63b258400060803821029328801401f420003008007270154c080b40800fa70086f8803c0807c490004a080420816cbb001b04805e080004703a9e080621eed44049e32c36000960801f8502018c804802332c004c08000b5080050302a95500265bfe8000041fcf38007a0c10891000004800a330690001ad30414003a0949f690000188014080033b004c60806a0381fc001a080f70900377880040800eed0c59d0801a2b92740048080094d0089ec801c08001e717d23480b6080067f5d0b788082,
  0x8037f7059cec80ea08003df71c2a084000a3aa001520804f3f000c4480480802fb30567148046088b60002008001618c26a0801c080d55f00013880120263f4003c08000e50808a4806c080003d11baf4802a1cf7a0001e056f7c001e0800751040218801e090ecc500003c8026087724b000020803404a5380048d7e75800f2080e32900043480cc32c3fc002e0802867003510801208014b71f167c807e07d250005401e678000805d95800dcb93ac0003e080be5b003bb4800c0c05ec0046080267b0ba8a080440804eb3025dd8801c083aa170001e0805a34a01c00b60803d730361c083520801a21002ba4802a0800cb50011b88030020dd8000c08008a532f6d08018107a60003c03ac3800241fd460003008076550021008014080092b0b23e88030080a55b00345880b20800d3f03cf2480e00800fa30767e4812a08003b373b900806208d594f000034801e08002414e64008040,
  0x80949f00eb0c80040800b89029c4c801408162ef0000ec803a9e958000300800409ad25608018080de830001508014789fe800300802cff03fae8802a087e6c0046604a88005ac3368400969810180020aee428006c080136d003170831c080003d0a0a58800c0803d9100b040806c26ab580114080010f04a64082703c7c20000e0806a93006f4c804607c968003e90a91c00280800593024f9c8036040680000c0802c170007f880544a6040004e085758700008480080800c9d0060f4804e080398b04c2f880fc08064670002808018023630003c08067cd000718803c0807967000e2081200800c6d0568a080b45f05b8003a30681c0018b17fbc0056a6c31800fc037390006c08000df01902880042a4170002c080079f0031b880d20ab23c0070080018d080020904e265003608006111cdd18803608003d102b35c8020038cd40048109e8c000c,
  0x6157380026025c0c006a02be1801820802cb30010f4827a01c530026023a2900046080109d0037d480204196ec009c080065500d64c801608004cd0076808020100001308000495cda4100e44e8ee8000a0805c47000594807a1a98f0002208003a10bddd4801a08011fb003758803a08004ff004c5c80420297000048080291100cb70808408084e3000e58803003b62800025fa68c000c035aa4000639fb200040080003d08001c92a03610030d164000002080c317002dec80960800a210084b08058080006708000b30f4aa100da08000a3b7058481442c4cec006a08003df037d70827051e2b0013a08218b100037480cc2b466c00840d29ac020e080b9f9000f008036080959f00345c806c0802a8900216c8002a581e8003a08006f196066c800808003fb46b16c801e54f80800160832a310001d480060819b350000c0804a0800f43005c2c808a080a40f000c08815c0801c730561a0801e,
  0x8000950a92f8805406292000544e2318002808003f5150378800808156d70001b8800a08003a901b4a4803661f1b8004208000c701b2c4802c080055d014f2c801e79b400004c0800b57a82c5880d40e3cc0001e0801345075e9c800c0673b4006a080de6100016880867b3dfc00060800161080037703458100780800a930b0810805408001150451588042a5a1a4007045f03c00321790600192b3b9cc0474080021d010834817a02bae0005a0cd293300000480160800241018fc08024081833b001068800216b5bc003a02b980000e18cbfc007e08c1680016080353301a5bc8006080adf9001230804808001a53c9ba0807a0b8cfc000a08000c706589880140696b0003a03f69c0018283b6c0024b89674005a0800a97032910800c0802c0f0005e88096080038f00d4ac800808000c7036d1c800a0835b4b0003488020062c48001c029e5000b4,
  0x637200372080d5fb0021fc80e0acb63400240839eb100015480660d5218000a0801d9900c984803c117b4c000c088042900002480360420a8001808002ab023838800616b0e400e60800e750222d0802408002650336c880ae618d94002a3d10a8000a0801ab9022c2c8276080003d08002ef17a5e901e275d0f4002a0801d39000f80834c7d221800140b4440002a08b66c3000014801606474000381609f000d80800bfb003e60807c082e56500049880200800101018358802206069c0008081c5490000ec80240c725910000048052461ce8008c689c50003a08bd5d7000084800208014210418e8801e0804831011c9c803403a08c001e0800377037e7880aa080909d0035e480b220000059766808378879810032408015171492f880200800a13033d488006080075101947480660800a75688cd0806c05444800400800949a0d3288030081f9a30000d8807a080022d08003c70082fd001e,
  0x8081b300dda08072089a80700009c807499eec4022c082f8c012004314c00140800e7100343c800a1c2e4000de8816ac001416e7fc005e080e2000240800ffb004d588020333508004208008ad00eecc840608008e9007f9880d808009850ae108800608001fd0654b48002082b871000278800a9f1b2400020d8010001808062a5006d00800c08012bf329d08801e091b7c002a6ead1800a6080008b025bb48048080004305319c8086080016700c4d0802e026b740014081485b00229c80b4080021d58a8f4838e657318001e080d537001eb4800c0800c73060294803e023d68001c080006d08001df0d6aa1005a0e29bc000c080013d08001750ce485000e08002c503b1888048080716900e21880160800971001d94803c0801fa5045b9480020805c87000740810c080f4750001f8800208018fd10fbec80a803ee3400b470b4cc025602bd400014248fd800040801247167af08018,
  0x80350900420480180800137027a0c800a78f228000e0f2744001807375c00460802e0303acb08174d054c8035a0778ec002a088582f0000608050080008b01ab0080041ccc68000215f964002a081c80b0001608024081c045000188809c089e2ab00002080c68f4d040232547650001417574800221597a40056ced29800600b6f08001601cf8c001a46dc98002203d68c00080989163000014805a2ff03000121b77ec004023c3ac00142f43bc004c0c6c6c006e08001f300a01080460457bc003e3748a800d0080004314392880920801ef700164c8022180000d449e20c0680800500114d5f8f8009c6bf6900010080045519bdb0801e080061700477c800e08007db005d2880043a63b0006608037c900954c805408002411fbffc800608041e7012570800817daa000100801f9104ddc080f0,
  0x496724001cd37994003c080006b0399cc80121bba30007e03d5fc008a01cfe00030103b0000081c0190000cc60278001e2b9ef4006408b2d1700003c82340800b6f6179c48242718e58001c0805abb000690808408047dd003d98807408000e501034081e0ca970000900227600048a04e9000d20e332c0054083c06700004c80040bfd5400087bb54c00280897240018080064d1e89048024081e859000a14804e080429d007038803c099030005408004bd006a9880f80221c8001823dec8002e0818e290001a4814008044290010cc817e0232b0013e08003f101a70c801e08003ad03ce88801809f9c3d000018802c17d7f0001008001bb08005ab01443100440c99b8007601efb4006208224a500008880dc08002d7011e2083300808fb90006c0800608000f16afc5c8008157ce40046083b9bf0001388068080010d935308804e,
  0x36afc000c08004256754ac80a6080001f1ab53080360800067361d64803208012c1003dc08088a08cf00044080028d060a8880040800cbb00d1a080487761f0001a080562f0023148004080bb4b00126c80064ab2a80066080025900c30c80aa08515330000e884d8091968002a12f03c0006d91b3800260801db31ba90c805e024390005c0800bdd00927880060a0c9400160800059080027707c3e10006080ff49000a74802c138704007e0c8a40004008737690000c0800610d67c0048080529702817c80140823ea3000064804e01f1e0004c0800503005ce88012050904005a08030d1004170807a0809f2300089c803c0861edf00002c8046074898003c0b7780010a01fa2c026408006c50050248330080da9f000d5480060ad938005802aa980002026f14000a080263b050250801e0237cc00246b1b4c00ae0a4eb0000808009f7017080801e,
  0x3fe694004208009a907dc5880660800a391a1e64800808001f303472481423ba8b8003e0801c09002984818a031908001e940e8400060803071001d7080240800277027ee8806203a9fc01ba7d8890005004e61000e4080383501121880063fd22c00120807439000298807040eeb8001808006f7045ca8802497f3e000300819c1f0006c080440800035080023924051900fc10444000300801ff305a0a0815604a98c00e2080092f00c9f0800608001a308001bb03a1dd0018957fb40006b7157800243505200008080060d0053908042a68c64000608007eb01b1c0800a0805a1f00a974816a08256e1000f68801008012fd02be48804a080036d60b74481360804a03011b08811008060230008a8823e081a953000dbc807a15821801860800f4d0030d4803609fbb0000a0d97dc004e1f9800004e08004454f9d7c808410470c006215a0b80066036bec012c,
  0x85f76c00523b2980002662488400580800125080013904cbe5028e18cfd8012c080010125197084d4080006504c608800e3b8c0400060804d330051408082080112d1f37f480080802afb0008a480040800a6f0263dc8026080134f0014c88066082c6350003ec804e08000ef08002810139710030044f300010080008901cd70801a082e2f10000648018080015b08002510157550010085973d00003c80020802c59000748806a3fd0bc000c0800805028794801209835800500801aad000d18800654bca4025e081e9bb0005f0806c02711800b408005511f99d08162178fe4003ac614e8016a080146f39d3b481f0080298f02190c801803d97400120800b8d6d2810800208011c502c564803a0806251000348802a0800a9300df748012080300d00438080145a1ec8003a053d84001a080ef4d001690802e03da0400444ed24c004608004e18939408006cc5a6c00720212d0003608048ef00087c800c,
  0x2cef3c005a0800257046ae0803a2be3fc04ac081c489000194802804d34c000207df00000c082a3b50003688016a9a184000e557ce00052024c0c007a2d897800ba0f2a5c014406efbc01740eeef4000608014b100b608800c0800641d7ea008012080419302ce0c800a19d2c800a2080010728914c801e08001cf0a64b880128aeae4001e065bf80090114438001e08588410002ac8024082e4450000b4808029828c008e080605f01696883d4236180001c080160900898880380f69e80004030ab0001408003df0bf8b8809a0e2dac004e8013a8004a08f679700002c80100c894c008a0800503036870800204f40c002205785800080866d8002401b5500042098c840004080501b002874802a3515100018080ae6b000a208038a63d3000521ee6c40012080010f08de288002,
  0x8355b50000a481c80ce84c014e083c9fd0003a88024080adff0010e0800c08000ef08000f101b6d9000c08014cb04c5f080360d353c0002080065b02bc0080041844280026592e2c003a08000c10182b880aa09dbac0144cce1dc02ca0806929012a88800c0b1e9000160800565080059f00498d004e0800fd1171a388062c11a940022080026b36bca0809202aafc01fecee6c000f40800d87013428804e03c294001e403800001208028130048cc802443cf44001e082b7ad000c48804402f6f0003c080044f0537088028029208001401ade0000c0801a11002d58800a08002e7005a6c8062201c1000164a652c00b00808ebd0002bc80de0a3d2bf000008816012c85800424e708c00020813ab7000220801c0800e8f0318a880cc08007730db0f0800e08005150058dc8016080030514b9c88012080187f2044bc801408c224000a41bf3800ae02d594005c,
  0x3d28e8001e39996c043e080375d003de080f25d2f0c00160800191062df0808c080038b07e5f880120808a850014e480841bc1340022080280d004158802c2892b0003002bed000a208102df000914801e0808b21005db0800a1a9a9c003207001800842c7250004e08099fb00028c807835bb1c00762b37e80030580b48005408000c50157b0801a08b4e40040080275302ca3c80060800d2124fe1080540800dc7009288803c1defb0006217b04c003403f564021e04e3f8006c01d9b001ec084ad1f0000f881da0e494c006aaedbf000b00ea5b00078080042d005500801c09f292900001880741282a0012a0800acf00f96c8008080078b0024a48004430d1c0030038afc0024036f84009608030ef0037208020080031d008660802861a85000480810ad700318080061051ec00660801bd9119298804a,
  0x800f5302b0a4801a1861e8021c08154fd0000b0800a21e5d40030567ec40008080035900800c805a06df8800820800035080006d0cbd550032080030508005f30065910016080076d09639c80421800017457da0809801abd000280818f2f0014a0805408041ab001c0880e408000e90146d0803e0800313012f0480420818b27000370807c080092500646880060811c0f00012c80c8080160f02e75c8096080058f011ad0802a0fa1d400460801e6d000ab0803e029c3c01a209486d900003082dc0f97f800560801bbf000d0c80b20802b3d000948807408019c7051ce0801208106010003a48042081604f0017a88046080ed55000c3c821e0812dd30001908022033e1c004e0801eef04c710806e0800089080013706d10d001c08001a502bb9c8018080177700426c804410508c004208090c5004b4080221c7f94006c08016550426e48008bce754002208134bf0001b0801a9f98ec00480801181030afc802a0b8388002a08211af00082c8046,
  0x8002a1014690830a0805b2500044480680817b3900121480603253b400340838dcb0001a4815e180a88005e0800ddb03df8c8012080006b7d0dd88038080cd8007c0582c00030080204d0857a0807a0800527585a6c801c02bfd40036080062b8b627880b408000bf018ae0801808000a70800119150e110024080028315892880a8080025f007ab8806e2d7264001e080463d006200801e08007517e7d8c80240801d21000964803c0800e87450b54801e0809ff5002ca8801e2f59c400340805125004d1c80800662b401063a7e38001e08000a7080010108b59d00c80801813004984803403243c00ce087e18009a08080210001d480300811e99003f848096080ecbf000438804a0e6bac00e203e2b000ea080013d02c46c8038037bf4014e080017f07aaf08080086265d00007083843506c8000a47d7140014cabb3c002a3e51680096082054002e0800e71008610804a0807f5b00347c8040,
  0x80085f002c9c8040080139f1b16bc82ca08006470342788090080cb030014888038079d78009008002f91f3748803cb4a1c001660800fad0039e4800c080236b00af5c8026080098f006c708090080462500043080f603e74c0022083daa70000c080fe03eee4002445fb4400300b954c002838076c001208002cfbae2f8804a080446f000f44806a0800251010a40804e0d110c0006080562f0006d8808608026270582ec80040890d8d000024802008050ef0020a4807e08218e7000208818451c2400186081f8410002f48108082371900032482ba0ec090004e08001cf08001f7025a15001e0816a9500056880160809d2d003cb4801e5f19f0003c0800cc700caf880b404da30000201e13c0016080184927b6a0801a080acf1000c1c805a08001c904e868803608003b30290d4801c0bbcbc000808006d3011b848016a6bc48000c08061ff027480800e04a7bc009608008bd002638811a08ade6f00008c805a,
  0x46fc5000423c9abc00120810c870003a880621b6dcc004064cc8c001e082acf50000a8806e01e5d400040805fd5000f54805004370c004c808c44000e07b3b0005e1d532c05060803853057d88806a0800e57000f9c800608000d308001cd02f509002c1232f0001c0841b0d0000a88012080028302c22c81b0a473cc0002080042d007c708010082766b0000f0806e08101ed004dbc800c08061cd00167c8016080b07b002e5080d8214080004a98dfbc00600801e2f00454c8076098640005008009070115a0803458702800620393bc00ba0803c0d001d00806a2a40a401e02a5f1c00026f6728010630639c001808129e500057c80ba0802069000e2881da08009c702895c80142430f400060814473001d90803608014b1003e2c8006074bd800362f2994001843cd9c000a0846d800de080010f090e4c8006080059f0081608032,
  0x8000fb0800209057ea1000208010c90622f480040f1fbc000c0803dab00209480482a5c7c000204d06800040281a0002402a168027008009e300ed4880321adcac00ac1a771402420803a63000508800a7075d4002408001f7080057700c0fd00624e8a88001e1be47c00121fcc28001e0800c0b07b55c8070084780f00048c80440800e8f00b8c4800a0802149047f40803e15741400124ae2a0001233e6ec000a0800509245358804a411ecc003c4d71840024080438b0004ac802a4cc0c00040080111500fe40801402d72802b80805dd300336881ae08023d500bc348296080015b27026080d20807b4f00794c809608012b9004d90801605fe44002c0468c4000a05b69800542bb570002a0706ec00860a562fb0000108034049638002a08124690006b48074080458f006b2c80160907e0002c081d4730006e88018088cc870001288064,
  0x588c240008796abc00460800b47027fd8805a0881940282097bf002b808001752f0b8080180801e13012f90800608001f700a2fc803608000c70183d8802003cd180006405c2c00a8732c440088080de3b00114c8026208120005208013df24777c806c080110b000d8c80f80f89e4001208012290011908144080f787000788804607d16c0024042444002005f4ec00161afd4800263382cc0054726a4c01260801a870258e8810009fcb6d00001880ea080044300767480e008006fd2bd4ac805a080c9bf004300802478009800a0080c8ed000828800e08449400342346e400b082d14c00402afa14008008397af0001e480780801159002354810c080011b010f2c81980801ea10140ac805008010fd014ecc800608009773c6d30805aa59a6400781823fc000aa82f880018a437a8002c08019b1064610800608a2ee30000bc8022,
  0xa4fa0007a08002e782544c8030080008b08000e90bf4c5006a0800af3014e08801e235cd400e04bfcc400ac0800cf1021ffc80148ee824025c0a23cc00120800aed01a82080bc0bd448001e080232f007d8c80220a51c800866ba4dc007c080066502d5ac801408190bb00011c80660805d05008bd081540801837000ee880f8b5c388000661d044004608627a300024080542871d801b808001610117e880a60e12c4004210c4b800120803d9d000e34802a0802bbd000ba080780280b0004e0a9736b00000c818e080015b02aaa8815408009d90ae510804401ed8800a0080033703d038801408001d30450208078080694f001370802a0822409000104806cdcfccc00f0cc2d2c029e081fa69000b28800e85f7bc001e0f3a10001c072fd8001202ca0c0036080079f483228811608002930966a4800c4184fc000c081bda9000cdc800408004191a15648090,
  0x116430001e08002a1a6a16c804a08103910034a0806a080008b0229d4802c25dfd40024a5c88c005803e214005408006554e2dcc801e07f8a8002043bc580010080012508001371bb0e90062080069d0265cc807e0308f8006c0801bbf039ce080101aef80005609d65400b203cc9000563ca25c0048025fe400de6077d8006caed3a0008e088c3b90000fc80c00800139154434826c08000a308001910690c500f008002570db3dc809a143478007e100004f4892f480120a216800380958d800340800ffd3c5be08036080248502bddc8030088f43b000084802003cc8c015a08009ad0ec5e080260803749000c4c805e08001cf0aa8f8806206da740004059424002c08148af000cf480220bd8700006625d34001e082218005408003010c54008008085a8cb00005080d63bb614001a14e010001c19b198002c0335800010,
  0x9c8bf0026e04ee0400c812598c0076082ee1d0001688050080078d01d6c88058080892d000e2880382b96b80028080201b0744d8802608008cb049544804c049bb4003c081402f0008c480206c0fac000c08009490030a480700800445007d948056080016703b6788018967fb800400870513000108802ab3c5a400440827c4900023c81008cf99400d208009a316cdb8838a8a6f9c025a0790f0001e92eb14002a080181d0e4400803a05e02c00de08002831c10d080260803a1303863c801e0a67b7b00000880580800557abe6b8800e08de2b3000034806a08051790016f8800e08000e504b79c801e03af10000a080018502d20480aa0e89280004080016108004fd01aca1009608018070119dc8014080b25b00046c8006080315d02a980809405cc28008c035e4001c00800407d767c080a80e0f7003c008049d3004590803e08240f7000154801c1d5f8c004a08000530c3aa8801c,
  0x84469b0000a8804212b0ac004a0801e25001c00802a08006f702a7c48030092b3c002201fea8004801e3a800d80836d39000258820608029ab012f4481e408002391231148006081708002008003d1005c0880340800d2b00a440804e080010d06462c8002036460000cbaf0980028091483900001880542425b002fc08092d70003c881020800b1501b274803608008532911b88030080043f003c3880280806b5f001848802a080026b0db744801841780400380206b4002e08012b32c55d8805a0323ac00b458a82c038c08002697bde7c801608000670b9208c066070914001a0800dd50699b8800c0800e3b0367908018039980004e088ac7700001c803403fe3400320d48b80018079028002208dd4bb00006c800c4981d4001a0857c8001c04896000aa1102f4013c0805c0f000abc8014080de1900586c803a0801475005658803c1a22c00008,
  0x84b815000320810c818f8801b80b00f8007c02aea0004403c4d8004629e35c00360436e000e00800be10a306080b8080109d080790806e049d24006c267d840064083891d00012c80da1bacc002f2080631701d6c480021719280022065bec000608006f7008b0880321db7ec000408031670020ac800e080092b0365008028080c757005d30800c0801727000d0880740967d0001e080163d001fcc803608010a5003d58800a147a14009c50b7ac000e0800de5345520801208047830041e480a00a23d4500000c803842c97c00ba04880800880815247000d9882e220bfbc001a0800337080051500637100a0193710000808010af00200080460802629012bac8026298ee8001c07c9b0004a539a7c00b408000d301783c81b610e48800a20801f0f02c824808e01b9d8001a678734001e3969f800a8080666100b5a88028,
  0x13bf84005008f246700002c802e09b898002c0801b3b01bbb08072080099b659da48034080008308000c1a1241d000201bdc0001c08002870800347008b39004a080048b0849bc80900803b9f007aa48070080033d004ac48008081cdc3000214802e0802e3902bde880240495c0004414a0980358080011908001c1013069009c0801d09010d10805408000df3126488050080008b047fd8803c041ed0003a080001308001851b926500740805e8b015974801802f32c00a80804c0100044c803a0312c0003e0800aab0ce414806408003d105cf948030080264b0008948092080118d084f68802408009eb51be90805e08000a302837480060800d3d014f28806c0803e23000ed0804286c6f4001208085a500022880240800b9348f7e08384087613b0000a880180806449009a988008080019104e278801e0802065000f14800c0cbfeb10000048060080040965aa8480a20801eef0ac3008012080013702e034807207de28001c9987c00008c1e4d000420800fa3003ba48006,
  0x801ad51a3f6880180aabf4b000008805208047dd03bc7c802c080c0b300023c80100800223080058f0146f5008a08221a1000108802008033a1053908804608daa40036033b4000080808f2d008b7080840808eeb001e08800a083541f00024c8012080385f04f770805008d7300064060ee8033e02b9ac017e02583001d0173470000408001af00c7f8806208057a100ddcc81b009b554000a02211000620d960c000ad92ee800ea0800823009da480180800a63001764800c0800125080016f17d66d002c0923e1d00002c80061926980040080038b09fbe8800e0800ae7cc8f2480400803d03014c348026080290302f21080349d9de80032034784003408003fd5f268c802c08059f3027f6480720a6a00001208dc1bf00006480126adf48000a0801a4d002e14841408003df019a1c80f06e028c01f201e8e8002604eab400660800d2d019fa0800c08184c70001e8803a08000890ba84c8018,
  0x80015d15f0c4807c0801feb00eb4481b204554800a808016db112df8805a0800a7b003fac802a02975000242c4e680070080006d408fa880c2623a64002215804000a208028310bd27c8014080991700044c803408020a1017664800c0800bcf6b4984804e0800ed15e9d288020080f4630002488030029ae800280802af100cd6880960841c7500009c800608005cb550dd083e02c687000460820c110004ec80020a6840001c080a7bf005118801e0704f40084047934013e080e0d5006888800806be28002a04838c00520802f09002dc0803c08439ab00004881981efbb801a62557ac007e0212300004043428000602ed7c001a08008273ff308804208000ad07321c807208007db06cce08022081f2f50004a4802a02bf980008080628d00a6a880a608044ab03c4d48006080021d02c2e0804808004c754e130808c08415cf0000b8828602c37c0104080018d080080f0098250006,
  0x8028bb0195fc801a080161b290630800405fb380006080032b0099fc801e03fde00002423cbc00300801c8b031ed480665fbb50002e6a149c0176020db801d2038f34003c0801df50c09e480240831f4f0007a4801a080335b04a4708058080003b10362080720801f390235a481e608002b336903080de2dbacc00f0153a74009e080c34f000638800c02b34000120806e330095fc80060418100042080597b01a9b4800a0800ef92b1da880200800191016388802e080163d05ca3c803e6a766000160802be703a47c802608016bd009d58812608377110003ec8108089800b0000f4814e080356f03603080c608003f10123548036b60fb8000e75017c001e41e220004012222000140a5ba8006a1783a400740c819400280811651001404803c0800f4d009fb482228c4330018e0803f410025ac80700800035047f7c80020c08b0002425ed480042,
  0x800bc3014900801008071510032a080260814f95000a6c80367ce3f8004c0802b690020708104080013700f9b880784dd6880174d7d89000ca087cedf00009c8494a925e400420807207003890808208001c9834834806e0801ba700f910801c57a308000c8d93c0006808141a30006508028080e323001ce080500800115083380800a47808c003c047e2c000808027b900e00c800a04a130001a0802333000fbc807208009a3002db8804608024af014094802a08034c9002178807e080010f022c2c800c4184dc000c154a040074401d5c023408001cd2b6e7481da0818c6b000bf880520d8dec030e6258c8007e0e2cdc00489cf6bc001e1e1ae000340818e7d0004c8808017aa48001808004630d44088010030048002a675c84003c7193c4000c0800f6700231c80120c95a0004206294c003608001e703d890804e0258b40018,
  0x72aac00240802c39004954800408200830000848006080079d64ad308024080102b00886880d2d51704004e08000290d291880020970040052032520001a080085103991480106f8c94005608006df45baa0801203619400900aa9e4006c0367f4009408005fbd1283c806808067df00250c801e09d9dc1000010800c0473c80010044a48000e081930f000afc8090895a7400160800083044070816216299c00d2080021d1054f8834e06c8f40008080041b004cac804207ea28001e080020b08002e700c3c5005a08007572556f8800601aeb40034077ebc0008080032901a02c80660c1f88007e080033706289482a003e404000a080085d02c178803c0800a6f001b308050080004308003ad10c1b1005416dd880012052384001e05cee8004c080040fa1ab70800c0bc688001808001af04c2788018080004308001c906a8a90048083738d000168806c084a4230003f08038,
  0x8001c1035b1480d20800959032b80805a080018d0fd794803864a254002e08000530800151067b01000e02c6d4001e0431180034286a4000e408007cf413448805408009ad1ada508026080300d0040c4803a08000b308001b1018871006001a97000062c80bc005a036ab000308e18b0001808102f5001b008012080048b080049d004b3d002008001d30084f48012080048102ac3880400817c63001a58801401c6300054113ae80046baa3bc0056132970001208001bb02cce480e2864648000c0801b7304c770801201acc4001a0803c53003358804602d68400cc080c34700321c80ba0806f1f00240083d808bb9000cc28c068024c10de20004ac2510c0072080002f080078d050b7900400ff288006260f0a4001e05eb28005e08003291aa11480440847fed00009480060267e8000c080063d1a6bc0801208002950aaddc800c0295040052100005907c860801a,
  0x816c7b0002b083cc0800ed5005648805408049e5002330809c94485800040631b0001403eed800e22f1b7c001e087d1370000a8802c08013810061f080464a454c006e080042500d1c8801e01c93c001608004c701c02080200800e9b00eb6080e2dd5bcc005408002d7055f5c800808004cf006e3c8096224408000a0801a1700a974800c0800b5d007284803802b9b4004c080120d00315c805a08075b500b3708054081047b0001c88024080035b00bb20800652d9c4004a080faab00010080100d566000780808eab006450800c08008e112ef8880240605700024bc9ec800303652f8001e080151715a4f4800608005096cdb60800608006bb01860c802c08050a101193c80469ef55000060818cfb00096c804e080051702968880da138ea400520837e77000090802a0ec31c03200263bc0186b1da90002808053f30051c0802c08275d5000248800408104bf003f60801e,
  0x804859044170805a0843651000184801e08010a53d0e808016404d24001208003d701c7108002070a5400120807d3f004258801e08022bd024e2c801e04cbb000a00846a89000210810208001f702ae7c8030025efc001e0be290000207d8ac003a08003f50d9a8880020803b390029548034031b0c006c0802b330164f4803e0cd62800823a7a84001208000c50a0d7086ae080038b004ca48078080027708523c805c04ae6c003437fe840026080026534db48806c065cc00066a60a0c00120801cc904b37080309de610003408004070039a8800c08510a70000308050080634f0004f080069ad924002e08002ef00955880780800c2f024d988038042e78001808045310200c8804026ae28006003db7800800801ab1127378815a08003fd5ed7cc80720803d19015480800208004c733a78c8006080548f004d3080e408030b901aae88066170b24000a080170f01d448814c,
  0x800d2105563880020800e6b001a148042080038b01cd90807601d7e4004a088cf530000d08046d2e1e40096080044900bb98801a080382100a5a4803402d03c00c00c00cc014608210670011f0803c08012d10063b8808e080cd5700012c8032080004f0683f881423d0314033c2af15c00480800175302634801423362c0058067aac001e080013d08001eb098f59006e0802d490664cc800a080141b044ef8803c0ee4d0000e166cfc001e076a6800fa08012bf00e364804424a75400120a2ff800360843d8300016c81860803ca7000680803a0800ae5174cfc80480801ef704449c802c026884007008000fb0ddd9c801e025008000e08021dd0022dc8022099a38003808062db000248806a767154002a08004d52ba970807408092ad0114c880240811c770030a08358080a5fb00087081d60818f6b000a64819806ed440048080259d091f6480162551c800060a6cbc000e,
  0x1aa500010517110000c0800a670e0c2880fc18b880001a65089c001c080030539a734805409bb1400020805ddd02121880100812805000348806e18022c001e080002b080042d08ac51002808010030beaa0802ac1cefc016a050a8800720ca03400360aa30803cc11261001d217f6c40008081b10f0000c48066046e10001e08003df0180ec800c0381c4003408417af00024c80b4080b4b5008e5c809c199704003cd486a4002c08020b902126c8030080263500079c80280307a4002408007573e00dc800c59b974000c02577c00120800b6510de98804e0804a4501d7fc80202b69fc0070059364002add8ea80116081b973000b448070083417100039c8014083ac67000044803c14ba3c0118080327b01148481d0082413d00018480a21b3028017206401400123beb00000c0800029717f78801408003290628408034,
  0x1d0dfc00c8048e9c00c409ab3c004e0c270005ba149594000a309708017008003290580888052082123f00062480240800df3001c5c805c09a512900001c800aa5a9e00080080a3af000820801208025cd000e14800c0d2c94001e01cb38002a16d4940058198e9400303bbc5c000e08083cb0012588046086dd3b00015c807e08fd8c1000060803e08001cd01d1dc805208033a10023408012109dac003e08135fd001a2080820801093027d74804e0802a89077100808c080ccd1004858800a7329cc00146b3474005a022088001e0384dc00180545b4004e02207000120d053400fabff56800787ebd78002002153800f082dc48009c0804937000310841a080454900197c817232f95800540800ceb0025b0805c8f459800040800dd500b190800c7a67780012080040f0beecc8020080048b03ba748072,
  0x8114eb001364808a01cb1003b89e2c2000300802b3d0b8b0080200848ec5000040802401b7780048080092f181988800a2e485c003e080103d0f5f98807008dbe800300805d050032b8809e080a2d70019b480641ae1040002651730001c079ab80086080076d3f7fe48004d96b3c005c12794c003a080224b0dc8788098234bc80154191f4000480c72f000240800283056c28802c0815f35000f108006080a24d008b0c8052080095f01572083a40a0d9b300000880f00816217000cb880d00977e80008080106900a5f8801e06c344009608033cb00176080100800833003a808008080517900abd0802e1660ec0024029d3c0018220fd4002a413ef800500805c290006b88012512ddc00c41716e4001208007ed04dec88002269c6c00040391bc00200801dc5000c44809408006fd090504c02a01b7b0008c12e5a80022,
  0x2d4d5c00660800cbb68f2888022080514700f6e480a40801c13081adc801608000e30316208030080026b119e808030080017b0772e0801408083b1000938805224fda4006603dc68007e080a649005d0c80501ac00c00820801583093eb88032083c6890003d4803c080028708004eb011c75001608037ab0035a080124d99dc0054080114729ffc4801852ed44004808005d10156e4805436ca5c0018080035f01eeac8042656c2800300802047001578809c03fd200122080049d17ce94826e05eec000c0080011903f3c0809c06e4a8002c0b8a5000640800f07049068802608319c700008c801c01bbf4002008008a504e9bc800c0808a5b0021dc80120803a13000a7880040801d5d004620800e25432c007007623c003c080003b08001f30666fd000e08017b3000a10801e0800d3f006c4c803a0811a3d000ae0800808310bb000050802808001c103ad40807a080fc4300131c81740800a61002194802208055d901e42082de,
  0x2bdea0002a08244150000c4802801d4cc001408018070262ac80100806a9301967480320800301009530813203fca40118302fc4014008015f70028e481ae08184c9000f60801a1ae654005252d4a8000802168800040bb9b0000e2a69c400600903a03000044806a0800059052800806e087909d0000dc801e72bb18001c04d9d0006008008e908ded0800601ebf4001ea7e06801a60d6cac002e0800f25267600807e080049d2b2cb48006081262b000ac8803c0804f8703e58080b6080472300568481500887df900001c818c24cc0400400c903c00240888e40030cfdc74000c1293fc0006080035502535080322173ac003c08005ad014f3c80820753f000bc16ecf800f6b593f4001c08003d71a60348042080227513d8b0802008002ab0068b0807029caf0000c0816997001e1880247985100152080049308009f50031f50144,
  0x97e068000a6fe1fc007846c824002408043b500a98c80a2083bedf000078806808365c3000128802e08f154900003c800c080004915ba0c80020804faf00fdd08004080160f031d88801408018d905b6c0801608000710a51a481040c8654005272ba180198434dd80002610d5c00160815f2b0000d8802606607c00060869559000130808225efe4003c038f1c000e081e1f30001e8803014dea80004030db000a4080165506d19882520802d9d0005ec841808003010a968c80020801931001510801cd128d8000c080fd990008408012085d5f900003c8032080750700b8d8800c0c3b200030678f400046080052930d55480503cc0940004aa054400141d9f44004e034bc80132986f1400160808bfd002c88804e0d70f4002a085eea90000788054081df4d0001208072080358d000714801a0809883002ca880c4080006760450080300b29e00020,
  0x80146f01bf608228082bac9000a508002162964003a166cc8001e4a4714001e08013c3001c208054080033b092988800e080909500996480186102bc0024100004723395480780800b573974ec80c008006b926f674803a06a5c000d408002dd08003d7007cd9000c774a0004c0081767d000a80801408008c3027aa8800c080f70f000640804e33f944000408003f501ff44800806106c001e0876d150000508028548d00008c020c38002a08012bf01e40c804802702c006a080179f015450808603e4bc0012080009708000bf8d4301001c08021af00070880500802b31013c18801c0800043050f70800608009710020ac800e08a5a01000058800a2fb53c005cc5d94c00be0801bf7007f8080140329d8000a20574c006608000a308001cf01cb7900500807a5f00524880e408088cf000eb0803a0f3024006e0fb9c0002e0801b250068ac8030081d305000dbc8026091809f00002880c60411d40432,
  0x802821000fc0802a080047f006024801414c9440024080028300736480723db44800cc051880020e08027c5079c7480180801f0102037c800e08240d70003b880ba080023b080028100791d0042080002511e8208132080236b00d00c80160489f0003c0800d0f020b68800608001f3045e04801e060ed0005c0821e2f00098880168dea8400421c40e800c20802755005374826e080154900427881b20801f9900550c802a064550001614994c00260800a3d38f9c880300802e19006b18807008011a531012880360802f1100d59c80620801eef06d3288058273918001e0802b6901e1a4806c0805c7500311480aa01e7f000107418100006082fcc50005dc801450a06401a4091342500001480ee08023a71358288032543b44001003a044002c7074dc0034080092f012e1c804a0e21000004070d88003608068d70018b483b60801f8501f4e080ac080ca690004c880140800b990171e08040,
  0x854eef00025881b00800293388db880e608003d100c8fc801e025690002408001c1013fa88004080022daa48408026080032b00c1ac801e7c904800040800101080010d121f5100b4080e161004cf88024080007108000950dd40100bc08000a3047af8803608013d5003004800c37de04002482a62c00a0021624004809051bb00005482360802573088a80818c3713680040452c28004215c294001e080045d0060d8802408000590800527089b21003c080002b1f7e08801208002dd41b29c812c03e34c0296048bc000527dc2d40006082802b0008d08014057b68002e08000bf110fac805a88ee28003c080319f012420806206193c0042b788b8002408069890140b08064339198003808ab3910000c8803c0802861006220800cdc48b800160fd71c010e0aca4000b4080a247000888811c30c0e00060042920007e08d7ac000c081dfcb000364800a0984d3f000018803c,
  0x800727002f88800c080388f000e7080180800f43001e608014082894b0000588018080143300891880160971dc00420894445000078810408026830084d080700800043368d3080660d63ec007442d204000c08016970016fc801201ff400036080fb470001648010135d44003e89c438001008000b575abd8803e080220f0cfa948022080017b0af27880240801655000a5080500801c2d00b27080044efa38005a4c41b400328e2110002808068b101bd808344080017fa8ac288184080ce93003690845608044fb001ddc80060e4a38001408000df08003fb01909100360426140004135da40002031598002e08795010000b480080577040022b41c38001201e7bc0012080032b080038b0070e100380813c93002ed0801808007eb007a00801608016251f9974805a0c80a0000e08207cd00023c80720801f670084a080060803d970004848030080103f1a6eac80120856cad000230810803428000c4,
  0x4667400060265680074235420003a08006530078248030080008b01bb3480261913000034035fe800088cd8d8000a940eb4001408f134001608003e50090608054080e52100202882220800b3f00819c83b408014b71676f481dc080363701d38c800608340070000c88054aa8ba00004080035b045d68802004f8f800340c06300012081dba300099c800812d91c001e0800529430540800a1b981c0054030114004e0801b65003a988080083145f00021880060800409007fc4800608053870005f0801206f5d400a0027234003c08002f553f1b4803e080024100a208800c021be001565b583c0028080539500062487021a39a0000c080e7dd0001688014031a60003c08026cb0a8ea880046e2fe00006160224001e080143b18049880c20801aab1abcac800408450df00005480020800293080087100642900340803b11007560802005b760001c,
  0x2354a40042633988003635f38c001e3e5e50002e080222500a4f4806608000dfba9ca8800208038ff000db4802408711c000608005e703569080cc9bccc800c40800e75008190824824208001e4080050b018e2881640276b000544a9ac8000a5ef14c001214d390001e077a24004e080033d01f5d8801a809c840024080017f0800259065edd00460801d7d0008708014608128001e030854003614f72000181767100018080032b01a000800a3ab62400124486f8002c08006832ea1b08006080022d26398c80a208005ab36d6a0806c08001a51696a880b808007d3024ee8804408029690902f080580758a00044082fa31000088872c9f644000108561a00032080076d002d64801c08004253b7fe480181030140032080179b0a2970804c0800557975ca8800248810400161016280014084377b000080806008000c108003fd028ac100d6,
  0x91ad1b0000148076317b680162080463d000f9c803e08028c100b3188006055a140030078254003c2f6e0c0070c0bdcc000e2d6668000606fa04005a080bd0d000de880b4ab0f400012beca9c00340519b4000e08002c5010078805a1d89b40042075760003a0c06cc00ae0801efd005d9080848ed8080038080002b0800049950d090072081c2830000c48054080da7d0002148084ac0f94000410a73c005008252df0004e480300802d4d03e54c803a06d4e80026a432dc001e425480008409f308005a5a4dbc00760800f0d00cc48801808000950ebf9880f020000079511f8838c0800373051ef080540801ec1024fe8802e8b842c001e08002c508003fb016351003e081cc4001c08468df00012c8144383bbc003c0818d570001ec800e08084770005e0802808002ab0287108018053be00066134b4400b41ea20c0008,
  0x80222100476c802a179270007e080041901d1648022080011b14a630801808c7b61000060800e080092301644480100800377080058f008665001e0be008000608055850003b48072080e171000888802a08002f504ac04802008002870cca3c8088080013d1421dc8054991adc003c41c3940044037dd4000403b2ec012c0801ab90c320480300805e7500ba84801e0801fa500135080300800581011670803c080048118f94880360806b0f0005948042083213700070880262ecbd400462987d0005c1aae78005a08005cf06520c80580a2f0c015053ae3400e6080481900992880dc0804b070042308090064650002c08007130505d8816601d664004808015410531e482a6080069d39f7b08018080335b0705c0806e080e2f3000284802e08000610800185037ed9005c0800b11191830801e81dc340058368634000e09d001b0000088054024b600018080009517f8d080840800c95003fb880240efce00096,
  0x80500300034882c008001911794c8802409d7b0001e08001eb0ba2d4801c6db72c00380800b6f0077fc80ba86d4b800161a790c0006080079f00c06080064243ec00920800a750ceb30816602fc64021622b468000c719e20003206d03c002285444800180825667000468809e040d4400aed44b50000a08030fd00200480060803ec9002a3080080800655833cc0801e094474000a08005510075f080d41042a8001e0800f67028064805a080c18b004e9880c009f1a800160800fa1033f84803c0806e33008f64802608001372dc2188006825fa40060081c9d30000c4807e08001cd7a6a20800a0ab7d400900800f5b02ab7c802c3528a400361f03180058080035f00c0a881040801fff0370f0837e0803b2d0009dc805808009e300b22c800608000472784a880784e2868001e0334ec0024086afc001e11eea8003208009fd0d71348120,
  0x801b4100446080402a2820000c0800419004998803c080002937c170808c044d6800300802e9701d4f8801808001395248a8803a08002e75d5214804e4fda48003e080084100233c805e0800a319302a080420800e5d00909c803e080452b002560800c9a9a38000408007ed00d380801a01df5c00fa0806b23000b2880060802beb000b04802001ec7c00a80811179000f14802a080f871000338801e31e1cc00ca08067e5003768813e080e717005e2c856a20be48003e109d5c000a080010105e1288012080003d08001250a01dd000608055b7006618801403e1e0007205c744000610499000121710a4001091ee7c002a324768000eb72e1c00540c8da4005a0832107000520801609bab4000e0259e800426c05d40072021b30001809548000d803d99000880800925008340801e08018f501101c808c08007bb00fbcc80de03b6b0001c,
  0x80366d0057608048080013d011fd081ec126a68002a569844001aa856b00018082e0bb0001c08018080e90f0003b080a0080041b0800593005df10042507e1c003218b3c80018100c28000a08011152f3e4480360808a77002658803c080390100054080600800295009480801e080014b0abeac8002084e23f000140801c08f4e8500001880aa0dc48c00ea0802ba3007460812a08017bf096ce482b4397a2c002a0801f990f2e70802e0801f1b0260ac8026132148000a07d934026c6e782c010008000df080038b04a42500c232a598004001de38003008008330106f880801c1f48000c0571c000120801eef09da2c800c080010d02371c800a0800151012cf0800e0821fa9000074801208057a1000a108006082bf010002cc802a0869d15000050800a080095500c2c4801808413b300009c803608d4f27000060807a13b62c0052178a2800f00806673000948845e080092f08b11481240811c3b000fcc8002,
  0x8051230049d080d00800871013470804805af6000380801a2f0044308010089062b00003080143fb8e8003a3a80fc001408154d3000644806a04c7b8005c098800000a080037100d2b48026d85d2000700aadc0003c081a37100025880c80801d0910b2388282080289700118c829a07ac80008e080044314dc3c80a80800e7d003abc80601c059c00061aa018003e2dae1c001c085eeb90000b4801404309400280a42a4008c0af4ec003a6f4bf00036135324003c051f6c007a080085d0f87588046034ee4003008002b301025480200801cf31a20c480228b18080078080ee19004fc880425028240026220a18008209ee72300000c803c0801db3000a74800242b2580046080ba7d000eac80720800859011598800e0800bcf00f0f4817e0801421011280801a0802f270005b483180804a8701231c808202f358001e0bcb2c007e,
  0xa17c0003208010b10b91a4800a08007f758b858800204240c00fa3a1250003808011690012a0802e084ca8d0001ec8050080973300064c803c08043570018f4804c1f269c0012b76b10000c08001bb0800241008689003c0800c110fae608084052c6804bc08ea679000060801a080684b00cb0c800c7e1a5c005208016750041d0825208011fb0a5aa48014032b34002e0815ffb0020288072d00ddc001a7e8ff000300822f070001d08006487174001608025bd00d908800c08131710000c0800211278c004e02186000583b0b500068080092f00a1608006ba4ce4001845182c006a08011472c00108032080014b15755c800cd469b4000c085dec00420827c410006b8806c0800257051560800c08025f704d2d8803a19f1ac016a84db4001ea0f704403569fd84000b408069800280800239007248803008013c3038238801a0392440072,
  0x6664e00234080010702caa8802c080065b1863e080780800a7f0123b0803c0803d0300b408801c08003970227408050080038b0623e08016080033d11fab48008080018d1b8dac80280801ee3018e34802c81d1cc00729497f800060327c40004c65ed4002c0800c2f006cf4808e0800b5d7e1b9080261b528401f20820b690000a0809a0341dc002608000c5080018516b821001e0b617c001c1f4424003c737c4c006c03231c000e08003f1711a4080ac08d9721000018804e0804ded001404801adc85d800220801aff00adf4807e081467b0000d8800219c6ac00ea080008b07100080780809f53007970834e08002f502fabc804654175800b40c1980002a0800c310012b4810208007c377a768805c082cea50004d0802e084fba100006c802c1b993400882db10c004a0800d01005cd8806a02967c01880802a8b02d8fc801808043370006ec809a0c3f3000420805297022f2c8006,
  0x800119488dfc803e7ebc3000280802cb3020640829608086990003648088080c7e100218480088634ac002205c25000a20786fc000e02c2d0001653217c003002d20400185f06dc00620801a7b0036b0803c2cffd80064080006b8ea0d0803c8608f801ca01ae4c0150bd50fc00420879f250000a08004033528001a080d4f9000424801608978ad00001881160304e4005a2000005870bc88028097f680080334198014283511c00b4080003508002591d2a7d00440e2e1c00400800a7bc67fec8008080089f02998c8012081da7d0005e0813008003d700444081b6073e24006e072128001636d2b4002003553c0064080cb3b001a34801857e0c4005c08da0db000064802a0348f8004c08006d9018d508002037f3c00a0080109314a7448014081520b00196480300800139041b9c8024185f8c00f67fb6b001a8,
  0x8000970425b881200800b2330d5d880cc0b589000029f232c003a08000710800287044c59006c0800029080029306d1a1006c0804a1d000c488048080006b0273a8803e078694013e080008b04c0408076482cac000c081548d00119480360808f65001830800e03425c013c15bebc00921c6df8012603d62400100800e2107b3cc80a4065a4c000408e5d9f00002480b4330cb4001808010a301a6c4806006d17c007a08001a3128770804008005770281d080180801a7d19452080200800067079ae0832453fb58002e0810ed900012c8068ab8bfc001c0805cbd001ca4804e15a33800e403e970003e0422fc000408045d900e49c80080803ebf002bb4808805f37c001e080025f08e230803608057010006e480420804a89004d408002052bd401864f6730010cac3f98013a08005990666048052084600002c93fc98002422a4a00030051700003a,
  0x634d24001c080035900470480140802d1f0006f480042968a4004a2701d800fc31b0a0000c080035f01de7880be080fe9f000234804e2200b000b6080160900b00c809437ccec006205fb78002e04d69401c808009ef0022ec818608000b30695a0802a080060703ab0c80e60800ed50489808048080cbd1008fb0801c08340bd0008b880780cf2580030080037150c7d8800208002f503c82c801208000b50e36c0801c1edd2800380852a8d00027880121279b402fa12238000ae0802345013cc480520803ba701e78080620bc1dc00041553ac003c027414008425284c001e1b6a68000edcf87c000454a7c4005650e6e800e22749ec0038037ce400300800287080033d009b5d0064149c94004a08b89800d80800185035308804008030670004c880020806b27006164801c625794003c047bec0008021b2400be,
  0x83801100009480b208013690c028880a803118800560800d8100cc04817a01ac080066080035f0064fc82ac02baec0052080007f080013d039a8100200801d23001840802808056f3000f30801437fdc800483e7ef80022080ca5b00629480361459980026b2f304001e050f0000f4132618019a080076d0142cc804208006cd09ea2080225d522c0006080136d000e1080320309bc0046080013301e1e0803008392930000c0800e0569d400160801253000d6880080805d5b00eeb8801608004cf58425c80180800f4f00834c801e020970007208032cf03f63c80140b077c004601c8a805c40804d590017d080200801b2f0052d0801c08008511d7288802c080313900a8a08030080b0690002808012080149f008cfc800a6f6b28004a09d234003a7d58c000781df97000c8080003d080044904f4c100964e613c0046083ff8b000078800808030ef00545880342b9ad0003e,
  0x9ee2802dc0802cad0134c0830a0801b830036fc808cacb314007e01bc28000610a5f4000a08010791620d8803008001670ce7a8800c025f800018080867d0002708008080042735ce40800c08c128003a08002b313cfd480e435a804007a0802bf302f278800a202b8400240f135c0054031494007808b23c100006c80140801999000e8480160f9c30001e0800083080063d01fced006e080059f8b4c4881482eedc80524080041b08004a900afc1002a080110500823c801c0266dc002c0800337080049d004a85000c080457f00154c801c08022670248dc804829b61400060803263047a90800e0803b9b0003bc808a081293b0041c080700804417003960802601beb400b402621c000a080014b08002a10449e9009244c5e4002a25ce2000ae080827b000844801e081000f000188805e22df64000208032090058488022080224f002d548018080336b0016a4802c0274540066043bd0008a,
  0x8013f9030308801008015291a6238805c089cb4b000020808e08000ef099dec80ae63f1f800380800647a9edd8800408000652894d08014080201115ac588040080010d08007db012b5900fc081ed03000270807208031d500122480142759bc008427c004006638873000420805449020b04804c98da74003602701800aa11446c000a08038dd01fec080483e85f000a808004430b9e2086e60846ae700009480c6087eaff000178801608001df07fcbc802c369a3c0004080570b00e64c80140800595429b84801e08037d5000958800660793c004608006a3006480800208007d301da4c80520802a8909c6d8801e08049df000eac802407cbfc001801ec0c00060800463004ae8803667d1cc00140b4f74004e3e52880022080094300c9b4801a08038b7002cb0807808bd8000120323bc007e0803979010120801e08085e1000a34802208005cb34a520800230d1e4002808001f308006d300765d01ca,
  0x8023b100bae48044cc3824003a0800b89035160807a61c33c000a09f44a7000018803208188a7000404801c080373f01098c806e0814c450006e0803a080011501a6dc802408002c503b3f4800e2210080088080047f3b79d880123f2cf401020803653005eb0819408000bf0c11f8815a0801c73021f0c800e0341380010080e915001ab88002034e4c000a2f2320004208000a708001d317a5dd0020614b6c000c08001a54a9e4c80fc0801fb500397c802e25887000b408007090286688012218d6c01c298eb60014c021ea8002a080020b187de480d208023d500ddf0800c254ed800360804bb300819480100806d39000a2c80440800be100e30c803a0804db302f2b0808a08001370800269020f350006080009704c7d0803818e3e0008e0802db500186c8012080001108001eb11ce210030308640000e6390ec010eace2a8022808002a11227e88196084b97d0003848008080dcb500296c80060728f0003c,
  0x8d39e800663ee2f4006a737e98003609f222900000c8042287e080060019ea8006c08002770f2520801208003ad139674800e1f6fa0002208013f901017c803c0800b5701452c80380939d1500001c80643f32c400562887000078084da2300005083f60808021006b2c80400abfcd300000c80060256080060080017514d8b8805c0521e0000a034974001a01bf6800240d0e70002808027c101c2c0807801e7b0001e080563f00402c801a0848d3f0000a0805408085eb0031e88022081db09000edc8024081d36b0017dc801a08017bf006bf8802a082237f001064800a080a30001e080009d06ceac807a2825200004098898005a08001510bde948024086c1c003602ccd00090080138b0176d08078456ae000aa080139324f80c826a080001f07b63880fa08011a70855fc809e034c7802b2080887b0002b480040801f970009cc801e01aca000a2,
  0x50910c0024898aac00420805cd1026988800e08000c108001156741dd00100800fd9002c64802c08105050004ac80220817879000300805a78b01c003c03935401a00802e3f00168482ee080134300f3c8807208006df0478fc800c52dfa4006401db5c0008080009d088cdc800a1689f00066c288cc0018080023b91a8a4800c0249b4000e08019db0023e0802e574644005a08018c1010950802a1ad924003e080035f01cb4083d2080014b017e7c8030081b7af000f648004109b9c009c02ad8c00540810f510000e4806e080224b006f28807e0805d65001d2480164a42d0007e080c5470001d48054023394001e08782dd00003080086ba620001808008f5055130802e080184914d5ac804a4237c0000a08002331318bc801a081e6370002a88058082574100013880f0765648008c0800a570369508040166dd0009c081e9670005e8802a08000674fa0c480840801ebb014dcc80da,
  0x8014752544d082ac55fa98006020c318008a0806f9d0118ac80121da56000480ac1f00010080d103000c9080241261f80012026b5c00567ffc18002a42cdf4004e081806700018880ba19ec94001c0a9c140026d31e90005808004c7005040800c01a29800186b7f4800060800871ba237c805a0800295020f58804e5b09740048362acc00141acf8401ce3db17803ea0819b910000a4800608003b308b8f8801208006b900757c80fc08006f10046648070037a7c00421072980048080139313b9d880120c81e40084080043f07821c801208a93e70000a88006080425500faec8006080531d0002d08036bdc30c00083c0d4c00dc088966500005480300868fbd00003c80320800ce3110d288070090e88000cd11300002c080110500ec78800608354fb00019c81660800de7227d3080740e83b8000a02022c0018,
  0x8017f322b2c8808a029fa40090080e8790002cc816e08057a901b058800a080017b00f474806c037284001ec3ac50001a0802b3f092164802e15d7400068080008907579080060ca6ac002808011c500279c8048080363701f0ec802a4d3e50004e97a55c005c0216f400420804e91000f2880040801bd70d3e308036082888b000b64800c1894bc00660808f8300540081fe08000ad09a5b4807404cbec023408107b7000134805a171a0000c4080065313a148810a080618701d30c809001fdfc00100804f8103db0c810a080293f001630801201d00c00168e4040003008005f300ab60801e080250701ff448038083d1c3000094801008002f50474b4800e080128f065b7880dc0800ac1039b40807e0802b6f003804800c164a6c004808107ef000b64804208000a707f3c8800e09427403b208127df0004388012d0503c006608031430016f88014080135d005f00807005c5200098,
  0x803cdd00100c811a315a8800040800dc70027008014080051501e748801e080d1d7005bb4802808014b100296480120836e8f00040880140386000016ab1adc005408b26d500009c803e02c470007c0800cb313c3f8803003eb08001a080465d0342a48022080696500e220800c2ed598002608000670c54ac800a08002570139f884d6080a0df002c9c80a80801a170008cc802e0800ce3002d90801808000b52f11208020084ee000300881d87000040802e0804465002a24806008185d10001a480021aa760008808002090082b0800c08096c10052f880480800359b118a8804808018df00da8880120805b25028cec8026024d880048080268301d108801008015490267a8805a0800ef900720c807436f76c0036035d10001e0801e8f019ff4800c16ab340030084fcd300010c802a28769800343369c00056080b8bd00103c806408120790001d4808c080064772e20c85920821eab000090801208032a701e5048032,
  0x1d6840006c080e68f0005c8840e08000a7080017b10006d00880a1a66300000c8024080007f02cb8c8008b775ac00b804f2e4001a1a6b40000408035b70009a8801e080091d0e12dc800c0803be1014e4480120815c0d002640803225accc000a0914b800240809e6f00858080fe7402cc002401cc240180086622100020c80060803aeb0090708090080075716f4308058080019100f1e0801208dc5c5000024804a3d28980042080037100434c800404a814000c0806a690004bc8030c48c3c00063844680020042838006c040280009a08030a9001584803e1f7e90009a080474b00b85c80360827a99000bd0806e05950404622442700064083621b000048802408008e102b980803e3e2d0c0046081304500085880f008000256a456880420800241080035f016c8d00ce15a8b80012202abc001c593724001e08004072fb3e0802a080110b0017dc80485643b400e0,
  0x800ffd0099e0800a8b4a5400020801df9001d3880360822d1b0006ac801008091ed0005648020983554000a08006f10669a88038080153711e348801604338c001e32a2d0003c147fa8006647efd400620813db30000c880ca11226c003c0864789000024800c0800cbb1b03e4801243f38000480815f850003908006080763301728c80c6d83f48009c0800e6b02a5a08468082b73b0002108048080063d080064d005041000e060b14001e082e0930003b8803c08008273f109080480800fef4815208084110f98002e0801d1b000da480980807c8b001acc800408056b1000b4c80260267580006080061115f81480284d573400540802665053a5480322234f0001208025d9000adc800c080c9410023548046080883d000888801ebee4bc003c080080512e61c80ce0ced5801ce08009350521d48078080136900880480540905bc004c0805ed901b33c802628ebe00046080009d08000b304b505004a,
  0x8b97f700003c800e073b580004041970003c05dfd8006608000fb00ea9c805008042b5000c1c8022030a380012592b3c007e08012d13dc1e8803c102c30054208002771fbd3480d808002e7278b0c802208001cf049ab88042bcc6f4005a147c6000722ea37c009e081027100368080340800b230069a8803608000e30729cc80f00801d2101a45480020801d3f12f63880164fa8ec0002081f4c9000098803c5aa8e0008808051e300a7d0802c3d7a6800120e2e04006c08000df63842c8054080985100274480580804b070050ac8042080006b02ad20804a1e5b9400300a463c0016040440008a1b167406c20813a3f000a28802208023030072b4801a0807b77001810805a081195300170c802a08000fb19f928800a31f7ac0020080061712a60c8036080020b03c9688064080588d003ae080ae08002cf23e7ac8012926760000805d5f000700807d630004b08008,
  0x80007f0e58d08004093a98006e0801ca318845c8018341e84005a0b04b35000008802405c4a0001e26855c000a82f470001808003cbc72de0806637995c001408011d7164e648052080040903b1a8806e0800b036d8f14808e080042702cdf0800e0803167001394804805d0ac001813810400a6081d71f000f788032080f42500062c81183ed4ec0014080032b0f02bc836a08014e734a1d88012080156500dcec804e080036d08003d700fca900c80458f8000c055d90007e0809589008a44805224a1d0005a08006850d12a4803eb32ca0011e080085d00393c8032036340001008000b308000ef080221001e69b3940038080029301133c80340e59ec005635b4e000b4a22078007e08175db000194804608000715137b0801208006a100543c804e9ceeb000900800043080005307ee710062080082101b9c480120801a110025588054080359900ef8080460818c7f000aa480240804b1300f30c803c,
  0x807e7d0002f880a208061570004ac8012b20e80007207492400d00b4abc0326028bd000342fc9e8005c0801c45011870801208000c104a5c4805e02ead000180800071156d808006246aec0050702cc4007e0800529006ba8806602725c00580800bfb07a184800808968c001ed543d00004080263b000768808a080089fd342bc804808000c101dab483180800985020ff48068080044966f0ac804c3fc2040006083f40002609240ff00001c8060c965540094886b6c006e14d9700006083e40100034c804290ef60007803db7000465d2a6c00500806d0d000a24803a080006708002b3023c7103780800907058f20800eb4dd740036080049d29e418800408022db0015f080200bc9f0000639f6d401b0080040f00a57c803a0812ccb0000f0800823d5e0002e0806c7d00024c801a081a34b000b908048080070907214080420803bb7001f0c8066,
  0x117d14004e08004bd0052e080f206e90c0112393fa80522024b6400800800b65003cdc80220801bf701a1f0802c3f48e8004808000e3080013901aba9005e1e8c7c0012080065326785880140800f95019220803c08001994d31c880160818ba7000234804208000a70c1cc8802602bd440018158c6c005a05cd0800240800a8500c340802a08664030001548018082e5650003448010b25da400b43254c4000c1f155c003008002e3d876ec804a0804025009e788118081058f00244881580869815000158809608011810035b48208056f6401a00f1e9400100707c4002008a9bd900005c8034080619d0086dc801408069c100cd6c801208000df0349d880100927a8000c080006d021480801eb9f6f400541cd6f4007403b1640034080166d0260dc807e09d050011c01c1a800b208b866f0000b4805437a3f40006080112700b4008036080010d0277448056,
  0x827c050000c080200d0b8000b24c8534002402283c002008002410083a4800c0c497c00120813339000208800c01b340004c0801567031ae8807808000ad278c288038080cfcd0076b88030080011b23e838802a06574c002e08042e3033e28802c13db60003c0802be7002048807608001eb09fa2c822208b2d800b4045e10003e08b394001e0800f5b003a48800a08090250084e4809805bef402a608016eb007c88807231fe8c022608009430032e8804a7877b400464d1ca8000608001cd080036d00ab3d006206615800280ed768001a0801223005a44800ace6e5000320805c33005af4803608004cd004400801c0bcef8000c080055100df50806e0807195015d0480de080159b0081988078081e71b000278805e0802f4b002cac80d208af09f00004880500734a800060c90153000004805e0800655035a60802a080134f009f24802a03b838005a096cc8700000c8084,
  0x1fc86400dc03ae0c05300801e0b0e8e0481da08319c9000178804c859620000c080050b456be88006080093502ad2c80ba09fd753000018800605562c00720803edb0004f8802692c42c0006566840000ccd50c8001c085896f0000908038a91080006a080bb970057e4803619404000140815d31001d7880360800a630027448070080031d96bd24820c08000df0dca2484c2025f700132080042d0041fc803405a21c00187145ac001e0770e80006026994004e059eb0002008002a103d13080180758e000220830487000084803e0802975003f20804e0bdc85f000004802a0db3d000400800d8b0086d0800e0800a1f0049b480220800599012bd08044d6c8380028080ef2f0009d880c210bde400040800653acc0bc80ce2b765000e20bd2f4008a1da88800f608113810001148036080616f0103208014094b68026e080229f0d814483ae,
  0xb6854001608000590d73588044080161500634080100e09a0003608002f90056ac801a0a6100001e0800e3500386c8004029ab4007e0817e450006c0803c31eeb800740207e0001e02851c001002bc8c001e08012cd00eda8802c5fa8b000540801073005a68804808005770e49f88034024e1000087cfc40001808149cf000670805a08021af00172c80360818b350004908090342490007e1cf784016802ea8400c008466d30000dc824608015250c0758806430f5d000480807859010560800e080f2650016cc808e08023ad01eac880bc2015f00082087b35f000174800e068e1000160df2cc003c08006d30572dc80120801d89002208808c09c9b29000010802425b0b800520817131000744804801d094003008192890000b4801408001370484cc8030b1a06400b8080004708000530f34ed00020c4f48003c080014b080035503fb2100104bd200003e,
  0x3ae10006a08af4b700003c826a5101680084dd3c4000de08017f30037ec83aa08000c73ab290801e6599240046080003d08000ef0d56d940800800977842888802a080059f0fac6c80280814cdd0000b4800c0808ee700035480620808baf0002088034080003b38ac00800c13b108000808012d1002678801e09e06c006405a4440002033910008a0802cb302f02480c6080014b312950800c080035f030068802a0801ca5004e1480402ca324006608000ad054b2880120581ac006806b57c0012ae1820014e03554400bc14fd14000a3e2c0800f004e588006607d73c0062495c8800c008006f7030e9880fa8dae9c001a08000d3012ca080c60800191034624829808004b100914482dc0807c31000b4c800e0803d370065b08004081d4cb000888809698ac0c011a041ec800120bceec001e159738002608000a3087ba480542d27f40030,
  0x80004908002c519c35100500802fab0009b0801808001150800337029c01003c220d7800540b70e0001e083624003c08c73af00002c8052020328006c9f68100002330be4003608012bf01a3c080ee080e1830009cc8164080bfd50069ec827608044bf0006b0800a08032f3038db482fc989bb400300da5340022080006b08002a502880100089a31500016080010d08001750b1c0d009e0802c7700b3f880163ac8e40018089034002a08002f500ade88014080187f004b5080400800a4900e8508026080f7ff00022c80b208001c1055c8080082b00d00046086ec69000054804222d5e000ae222744002c01c244006457177c003e080cf190025288072288184005e08de5800480950ba5000018800608000df080021d01be7d002a0807d8d0003d88042080017b00fef4801e347e3800720800c11178e24800208012b50f1990802e1168a4001208003b30074d080de080378d004b3c809008083530002648032,
  0x805dd3004e6c801e09dc80002402bdb800501093e800580800985008448805c07b430000c2105d8001e7d9d34008e0816f130000c0801208142270006fc83e6180000d54b050805402024800280800a97001878805a08004e100311480da2784d001c0080152b01d01080980802a970014c08042082f5eb0008cc801808026b30fd4a4801c08003d1024c84800e08013930092d88040080048112d00880540de6f000b6db6cf4000a01eb70006c0813b6d0001388024d59510002a0800fd328620c801408009c7006734803a0800dbd626a00805008000c5018aa0807e4fb19c00303a77040042080434f00238080460815e3b0001d485100801d6303324c8120595eb4001a05a76000460800565161e5c802a0801fbb002580805008002d7009e20805a39cd1c001c080441700870c800e5f6df8008408634d30000b08082048a8c00260801c13017a8080241403780034,
  0xd3c6c00120801a230025588016080060d002f0480140803a6700056c803a080759d00078080c60800e2149b4bc8084080586d0112ec81860800a85023be0813e11ce2c0038139dfc00120800dff001870801e03169c0024913f54005a029db800ba0801183001eec808ad1c41003f0503a70007601d7b40086080011b01f7c880100b88d8002c08029210011c0801c082324b000168801402d32000400800125080051100dce10030177180007a06c884005a71c01800ae080045d00bd6480364b22d0003a08001c952542c801807ddb4007e0582f0001e324aec019808017a50454ec8018080018d03f2f4801a08019fd0ba920804c08155d70002b8804e08027190a5084801a08469930000f8836008076b5001a9880f6581c14000608066eb01e08080360808d010003a48018046f34004c0800f7f005fc480420979bcd000018807208002f9c677f48096080004907d778807e,
  0x8001b100b4cc802a080010f012408803c0800239d584f0804e601f2c00060896b8001add271400a2080307100d090803a1b97d4002a244128004820afd80012080099b2fce44808008bc041000014805209eaf0001e0811ba9001f14800818194c007c0812d6f0004d480f008031a9014c648240080706300245481445be9b4016e035b380012086aa87000144805a0800f590158d080320808e73000a2480464024e0003e08225bb0000dc8012083ffef00004080540242f801500806c7d0010a8813808009ef001a68804e084e1bb000034802402350c003c0800455003574800426fe74006822070c001c08331e50000b481080b82b4004e12477000b002da1000400814b3900033080080c0800003a7ce4ec00b4080033b424b9c83c608265b5000c78803008013df01ba9880122b203c003c93ee8c003045f06c00200815d13002c748048,
  0x800cf1055710803c35e8a8002449af700026620f7400661697480064082ffe3000a50800e080045d08005110045d50022080079d012630807243a874003203f26800120804e8b00e54c80640805f2700f4ec803e0800d3d002cc08006080553d0128ec8024036fdc00a60805597001fe0807a080326b016a9c8030080009701c4e48082080018504c42880a402b100007ca78cc8031a080033babaa3c834802e6b400d80570f4007008036e900936c802007fe940028112ddc001a08007c3049130800408008f50149e880080806a87004f888046082cfcf00012c801896b31c001a0ea6c80028080219500dae8800c0800a63015a808030061da00026049f240016081101d0039a880183b8cf800b00828a11000c0880045c01300042022c2c002a02b1b8000c080003b182160801e04d6040006080c07d000438801223c28c0024411cb40018,
  0x8004cd03b55c800c08039a1000b7c804408018d10011b4809c295e74005801f0d4005a34b2700014023d38008250264400d8028524000e0490d800480349880010080215f00151880480220c8006c5a492000c6118c8c001a08006d9101a20801e080179f090be4802e08030d7001ba880960800b65acca4c821e080215901c5a08364086dda7000078802c0802b13078880801c08156f50000a8807a097690b00002c804202e310002808004d5017e80802c080444505196880040800593004e60803e088412100006480b20512400038080ff5b0001f08046080036d0915cc80b0081519700058c801c080006ba2c5ac802a16f3c8003e01e19c001208003cb02b7c8807808002770800409007aa9001e08002bd026f848028c2649c00301b6744005601ded001320803a400e8087601300006c82764f563002e25fc814005a4a3d78000204b4540052,
  0x556e0001808bec4b0000308008048e60001208c5bbd000014801c086435d0000cc802a219990008604f9cc004675c0a80068088e3801aa02432c000a08000e9016fe080b0c6db8000660802e3300616483d6717f1800860826fc3000d3c80460805a1301c23080182751c00020b84500000606386c003c443cfc00342777c4001213b8700078c6b100000c1065d80062087037f0001048036581488006408045f50008d0800808050ef004d60804c0800e1703523881a0100508009408daecf000060801a080189b1ef86c80a008027350007ec80180489fc020a04ba38006808024d900201880400953b80032021d3c007608001cf86cfb8805a0806647004254802a08e980007a093ed4015c96b71401e608011e71573e8800acdce84000c08005290060cc80fe0804aed0003e08090031b40000a,
  0x80124102ced080180800313004ca0801808006a10022f0803c844678001608001913ff4a48006081565b002d00805a04d4cc00183a5d14001a087426f00002880340800ce50b2680800608049970022bc80ec55fdec00180c4d0c000408039dd0011f48104080314b0013848076080357d021cf0800e0808215008bdc805408033ad002f1481ae080044905bdd0810e0803f590003cc8002bc1a10002208002c5d712c480380804c2d010694804e0489a0003cb2bf68002e084f4e700009c803809a7667000014807c07d61c005008040eb00bd1c828e0802e1f0033f8802e0800be919feb4805a08019450c1cf880e6081ca8d00128c81de08001b15ec2f08014080cdfd000b78800c08002cf01c6f0804c0809809005e38811c08000bf01474080ee0800241013df480b40800a7b1f51748074d4b48c00540800aa91173ac806c0819e910000dc808a0800ad902d580801616fc74000c18fd14000c05b86c0012083048d0006008030,
  0x8020770a2524800a08000b30529b0805608015c1106cac806c0800655121f7c801c2b5804003c4825ec002659c1b0002803d560000e9ec894001060c744001e080005308007b502b30900024a6974002808c60400902b4b4400a817d7a401400800f5b06c08c84ae075af80192080023b104f7c80380804c6101de6c804005cf6400060809c97000a38801428f5400016116b740014080496900f1cc8072080023903e85880060800305028ba480040b289c00381a4e74001e080128f0013d88022b3cc9400240844ebb000294801e080001708004c70bb081008a083537b000114800602046000620802975046ae4801e08b56ff00002080240868c9b0000388006083a21d00004480be0803e87029970806808027b302a74083e208003f50235bc800c508f4400622d5ae0006c055a78001e0800c0b010ff4805819fddc00ce0d2ec0024a08670df0001a4800e,
  0x8020ef00f6cc805049f0840004080003b0dd0ac803208006ad002678801e32d08c00188b331c0216ab20e002aa0b8c1402b8699b64004a3178180042240cd40016081746b000d6880602383f80020088ae510000288004465bd0000e5bf76c003c03a7440048081c0400120800481470638812417bec0000c0821b390000d88044048760001ccb551800020800b230028b4800a0801d4b0b6fd080660ca53c0044c232c4003024709c005a1e1498002a08002ef368684802a23a74000120800fe900196480460805c89000a50822a0919689000034840208000950a04d88058111108000c0801e1300d2f0800e0803191002e94802e08335210000788030097d28002a080122309188480541d52fc00600802ccb0033cc80500800d030099d4803c48a4cc00c004868c0028526b3c002608012fd0114b88012,
  0x65514000202a9a000c6080dbad00034c8052053eb0001464cdf8000408005096a1880802c08d0c8003a0800577c5a9cc801402024c04d80800599118dac802a08014a10126a8806e2d18440016037080006e080009d55b56c80180329b4000a0800a670052e0803c06c678006696c9cc000e045d00001e0801de10033c480300800a936906ec8006080dff1005ea88046082e72900069c820c148de4002e42ac68008c081eeff0016c0801e0832f4001e022828000a08010b100429c800c080044302619c800e081a605000b80803a089a0c006c08001fd008214814c0bc3e2700000481f234ee78008a31f00401b0a590c40106083410f0001388096080138727faa4810a0bc1e800520800c91002274800ed8fbd8003a0bdf0c0042033fc0001e08009a90c41dc80062683f800321eaf34001c08006d9a9b36c806c,
  0x1a8de4001c080d4ab00125480423c77a0003c3958980008080062fc9f778804c08029a1024780801a50f02400c40800b5d0186b481ca46c930049808000d3019400804e08007cd00730c80460940beb0000188062080580f01a504802a092239b000040802e0a3a940048081bf370000b4801e08080ff00d548803c0800ac10032a0802a081240700269480060813c7f0000c0807410a038003c08063170003a080401cd0a000140f21c8001801d4c8003c08008a5002470801008001eb080020909267100181353c0008c080041b0088d880280d9ea800200630e8001e08022a302cb04809a0800fef0029e8806e0800d8d740314808e0800593025710805c0801087015f8885bc4d3280003044a4e0000e0ec1a4000abd4050001e0802309075b04800808db7690000148078486e6c000a08000d3080018d073aa1002c393cb80010080121d006018803008047c301d32880660d1b14000c,
  0x80025f0537c080748958c80172080152906f84c80e00800b990d67e480180808dad002ee48024080089b0801dc801c02898c00380800e1700244c804c09552c0008a60604003a066918000808049d3000bd880280802719005b9880541ca3d0000611c784002a05cfd0002a099c13300000c841c080bd8f00065c814a08001bb0ab7d0805808066890018c08024080143b018198800611bdac004e061a700084081f2ef0000d880140234e00042082af7700017c80220800dd5003558802c081f541000080809608006f7787c6c821c08027a70e686c805a080130d365be8800c77c630001c08002511d9718802c01a7400028080970f009ed0802a0801c4500f0848018080042d006abc813808003970064148036058dd00044ce6b2801366a37940182abf7d80028180bb8002a08005110041dc801e1f7598002647dea4001608003a103f0c0800e78e2940024,
  0x8003ad00bb14804e08000f11590f0802a0800eef00419480620860eab00002880ca080605f0009fc807a0800da3239ed0804c065dd800200801159001178804c165ae00296080006504c57c801208001d3183230803c0801115033c68800c03b240001e0802beb05dc1480ca080018509b670820006b29001320800edb00512c80040832f3b0007d480b4048fcc002c0de074001e08772730000b8800caaeb50008e0207e400320800083080041908929100580800cfb0576c08096081106b003a5c801208007610026d0801e080052727bebc801813643400b401a88c004408021dd015cac82b20801ab9008e30815c219e08007e080c641000874801c08003b3003f24807e8998080032035c5400040bcb5c00660392d0004204cd4c001e0801271013dd0800c68983800020800e3b0015ec80100808675001554803c916284001e1f6260001814b3500024080008b080013901a1a90054,
  0x800ed103f1c480180cbd640090080446f0008ec803408145f30007bc80360800b6510d3108068080124703844081008355c000b01efbe003ca087777100003c80a23e64d80012080467b013ac4800e08018350021c8801c08062d500063080240800e27009a68803cc0c750000e05ba9c00580802635015c0c802c83a14c00780802069004ce4800a8a994800864450cc005403f07c0016080c317006a0880b02daac8005a08054d100033481242790cc00aa01fb68000c0800757061c008040087639300018080500f26e0001e05342c0090080224b01580c808208441410004808302080577700142482a00c984f7000004802eb050e0003c08001d30800313047a1900180349f8001e333c3c001a0ad6d8000a08009f70362f4802a292fe0005a08045e30103a480080adc8c00120802a9d05d338805e0800283470b2c80661caa30000e08a6f40004,
  0x80c3d3001110808c207ed800060800be900625c8082871068000803b908000c08111fb00028080900302200028076ef000b408095ad001a28802c1f675000240800cb5169198801008014e70aa028800228064c00700805a4d00ffe481320801cb7000d2082c05528e0006c6dd6c8004208019a300ea34802e08003f10338e8802c0879add00017080720800f170cb15c805276eb28013e08002f5008f04802069064c007e643390023a08006fd0095248030223b1c000a71113800660801159059c04802a088456500013880d20802501006f9c8032748e40005a0869ca700005c8016080007f02dde08036080c13700054c82b20804513003090800c0803b5f000bb880720812d9d002cf4805008001a54ef97c800a0373e000cc0800727003d0880140838a000de366adc000c28f2a4006c1f9d8400480804dfb000364804c084577b00020480783538bc00d4,
  0x80142f02bf5c801422ca2c0090080184911aba4803a2d862801ce5b3404010a08018d7017138800c083cfd3000070804c052038000e080602f002c5c802e0802225000c0080180ac4d0000c09896850000188062080f5db00020c8064080877f000c0c8014080563f00776c80a20803029000ac081e408523df0000a8807a35d694024c0800119080015d011bc5401e1080d0008208002e718cf9c80546378b400660801381044d788014cf14b0002201b93c002c01ab4c004e03b21800220800313114ef48024083d7d50004ec80c086e1ac000808009851f71c4805e0b5c80003808585ad00023082be0885e2f0000ac800a6c8280001408019fd0034888046500a0c004e0800c074edd10800e089c23b0000748022080a099008e5082300802ed3008cb082443665b80018617988002a01a91c0030040cec002a02487000128aede400b40800617007efc802a,
  0x2bf730005a08004cd093bcc801e0806f9d0150a0800a0800fd1019fbc8006080009582410081863a5ad400140802af1001a2c804e0800e351a67508036080280700731c8016317718001e08001010126e4805a0803c4f00fb2880186564a8002a080112700f7bc801408012790be56480220800293010a28800808ba0800247dc020000c080162500296880b40803eff00082081ba080031d27648c80a21a1df80014032600006c080045d535448801c08001f314aff080b4080032b0055c882c079e38800b808034bb083e0881a01818f8001c0800dfd03e820803e555fec004e0840a7d0002688012031d6c000c080659300241c80168b242000180804e0b00369080e0080146f1751f080582b89000032c309c4002a081678900206880a0090255f000018807a080e2870058648006080300103086881c208004fd01b3dc805e080205f0042d880ba080118100989480806e8ec40130082a8b30001d48030,
  0x80050903a5a8802c03cef0004c0800355043218801e0800a67017d6c806e081028f00020080d601bf3c0056a1171800b808012cd00208880925019d4001008044f900bc34805a0d2b40006808022db000a3080820867685000054806203d19804980280b8004602490c002c080317f006e6c802e1a33b8007e1f560c001a091fc530000288046021084000e08117d1000560801e53176c00040800b6f1a69c48024080136d0116c4802475e784002a0800b93004818802a088203900006c803802d4c400161d257800420802e9301ebc48018080da2300015c801404eb4401362e5c00012029bbc0003e10266400341e5f4c002c08000a308003b3017955004008000d3080028d03adc50074080345700056c81ba08008dd092dd8849a0801b5918191c8024080023308003f5022b7d00469fe820000608039cd04842c80300801b6b00213c800c0802a890909fc804a080082901e368803c,
  0x83b4190001e4805206d5900056129184007c4b08c4001208008bf00334880a203a71c00c20801d4b0200008312831c4400d82f1fac001c0259140024062cf4000608022850014a0808608008c39a1d44809a080062f35a1e080020870a6300008c80040807f3300e12480d801b1d400481edc2c00601cc404009608ae0b9000018801808015670a4688800c0802b31089fa08030080017500eb80800c080002b06c79880060820ab500012c804e080015d04eb40800cbb2fd800020801b37005aa4807e08001e70b83788040045d68002a340f5c000e1ac3c80022201b64005a5aa44000200662800030080153d00fb60828840d71000dc039558009008c26c900001880ae08009f702006480cc080076d0081e481460805ba30023a8804803603801180504d8000c08000df08001af06ace1014608044530048d4803603110800160800ffd00d5b4805a,
  0x1a7d8c000809d4e400466a9c38018273dfe4019c0372e4011a08007d30079c88020d5f3c8008834c998017c0800287028e10808290e7b400680800b57073c4c806a0800f250026e8800e0891d8f0000bc8006b3696000a8080064903ef508024023db8005a13e0bc002e155dd8000201d8ac003c9b4034006a08090430022c8805a080033b0114fc803608027e306bad881500bcf8800320800c5f00692c801014f7cc000e036898003c75be100010080c5a7001dd08038080008308000a701d7410046043044030008000290a470c81ec080047f08006d300567d000e08011a52f8f408018507b9000604f3690001cbf01d800442bf930000c24aaf8001eb4dbbc000c08016db0010e480100278940116080048b004468807e44b33c00b208000a3080013d45b749001402eed00010080018500e07080e6080a74d000ae48018,
  0x80004f03e094800e080aee500b2f0805a290f24002e080006b3ae300801e0ba0cc005a08005ad0269d080c208016cf0027a4813c080010d08613c8066082395900088880ec08025d900a310815408000ef080024b00f3a90002234394008499841c005810665c002aa9b318002a0800ef91b7df4801208009770669c0808aa25c4c000e3db9b0005e031f5c002c080229f00200c80288bb23400300801db702e20c80fe1498f002b80e05600036079b34005808025930027e4808a0800083044bb0800e0800edb001eac803a40d52000500804ed700268080e21c3a9402900683a40006080187707f7b0802839b34000620810f3300031c80060821e750000d08012080b8b70004b4803a0803445000708801e080175d00111c804e844b000002573974001809587c00040844569000054804a0800a8b0aaf90807008000e517ff1080aa0563cc002e08099170005a080ae,
  0x8a754000a18969001b80801b4700b08084180e58300098087109b0000e0803008000c5463840800a080075702d0b4801e0800925818df0808a08037a90059648024064b840018124f1400540805bf300fb1c8020080d37b003d9c801c01e4d4001e2f2ea800bc08114bb0019f0809408000a7080010d17d409009c08001cd02091080140802fcf007018806008000c7080013731f85900302541280006991c0c00880800d8b001644802c08008f5005d1482a60905180012105694001c08007370020ac80143b71c400040800f5b0039548024213b4c005a08295610008a0809808001eb00e65080f40fb898024e199b44010208000e50ace3881a2be89e4003608002a10f14b8800e12a0dc0010483c84004e080012504faa0807802a750003e13b644003003685c001c0801ddb000f3c806e08002b3046000800a080067900297c80d2043a58007a0808f710004e48094,
  0x80c5d70002dc800e08081c700efc8800a0802f57006e04800c36225c00680804813026f2480046bc64c006803ee84009c808e9400420800a75052748800a046be4001e0801de1054a088024080015d08003b30469b100547f0d58004237e81c004abfeb10022c042018003c0f7f8000c208005d50079fc802801a3f400f8083ba4300007c803a0800233db6bb88264080017b014b8082001b0b8000be5f6e7400440c7c9c001c46e90c00209e9d5c00280fae0c000608001df0800241011359000208010f321b68c80b4080167500a92480b408024f5001b1c803a08025270f4b6080180817d2b00015080200d5550001c0ccd6802d8080645d00921880361b2624001001bd8c004e037b600020080059901df60800a0800257567b4c80680932e4001c510d2c0042180000d281d00800208008cb07b3f4800409eeff900000c807410000652baad48084,
  0x80002521a500800e08021950055cc8052081bb0900054080140277a80024080dbc7000230808a08006d30271c48006080986f000250801c08072a301030880b60a21c400be08009a3007d1081e80831ff900094083a2080eb6300376c822208186430004b8800a0801fb50008f48006081182100046880260800683009cbc800c080028d0066dc80220b283000500b6a1000703aad9000120800175061be4801a082996b0000b88010084cce500007880800a2d9fb000008804204e814000a0805ae501f1a0802408006cd01bcd8801208011590b130c8024080085d03fce4801a08002650c64a8801205c81c000a56b2c00018080080f01ed50811a0803ba500231c8060080e383005514812e2bf540020408003a901a7c88196080d55900060c8042737238015c08039bb01935080980786e0003a0800f590015248104080052f03991c819208093e5000a0080040803e63000408803650172c006801bc5c001c02457c0018,
  0x80e7d7000838800408000612c8650800c08000c746b1688026b56fb4001c0807d090007bc806808003052dead482da08e752d000030813e08003d10c689480f0080052f00653481983fd3ec00f00800a21003444805c080076d3e932c801e0802d9d000f70806a0291240066080127329a810c0b608003c7318c8c80120808ab5000320803a44852400320804e8b000b98800c08572a700005080040800b570028f8800e080164500d1d48004080db8f000174801a061f10002a0800e5d15dc04804e0ac960003c08030fb002f98809008002950800347008d99007808015cd001ca8804202f99c02460800f7f0097b88412080090701da3c808c01b974003008003d184e5cc803a924fa800241312b000121b453c004e0800f2918867080120801567046c5c806e08002cf02d2b0807c02d978001e080c15b0002c4800c03c9e4001e0802615001b18801e03002400a817a594003e0b15600054080062f009d1880dc,
  0x802e7f00076080280800b3facb3f0803c0327d8008c0a57c002bc1b1fc8002c0803cc7002bf0802e08463c00305553cc002a081f03d000120804401d0a800100802eb7007998800236757c0054080052f051bcc8006080109d0e8580809463e80800420837a890000848018081165900084c808c6018440060080178d041a04800a529128005001d018002208000df10f65c807809843c00560800a8b245918805a02a77c004208008c3004600801c08014330194e8803c054210002a03546c003608003df0203108086070bc40550080024104b9b4819a48d3d000720801b3100f7ac802846e5f4000c080327700a11c80120726c0004e0802513011274807208000839c15c08014080b639000308804e0c7d5c003a08024c50019c88036043d1c005408f92650000548020080cf4d0006f4802208055b1027c308014080019903b2e88010080457f0115088008,
  0x38408026808d511b00007880c801ac98000408001150944a0801204791c00d208005bf4962d8805a08032f30008f48002080025900d7e0801808007db1043b0802a035c3c003608008ef006010801008002392f3eb0801209cf9c00325677a80052080883d000294804a08006ad0098b0809c080045501ba58800408000d38991f080187bace0008c0805eaf00789880ac070e9001800800a1317aa5080560801fe7031ccc80b408006cdbd3fbc8028198c3c03320802a73000d8880be08028750c6abc809201cf28004209ddb9b0000148036081154f000278800a08000b5044fc48026d966a800160801e89006e7c8006080089b005dc080080498500010330390010a080025101994c81203dfbdc00840b3024010c0801a8700636c802a08009fdb2a2c88036080721100306c804e2e2e400066208b8400722da0b0001a61c6ac00060808e1f002d5080043ad7a80014,
  0x800f43009fd0806c0807beb000898801608000ef051c248012667308000e080b0690001dc80220800aa93f12488020501ba8004e080051b081c148048080a70f0026fc801676cbf0009c1d8e780090067f080146081d4170000d480060800bdd009320804008010bb0cdf208020080058f0a10e0802a4314dc00c0c81b2c005e4143f002660433e4004c4453bc00740800827006ecc80280800dfd0025d480c6050598012c08003970051f0811608142e10000dc801c50354400020801639006c98800c03a810002808001cd053a00801a0a7b4c0004227ba40026081a3cb00011880641dac9000c2080316100ead480120e8d38001c022bf0000201ceec006a30c678000e080360500052480a801b83c003059a08c002208004490b75b8802aa249ec009202a0d0001808000c1093c4080760a873b300000c82ae080b0530013a880d8,
  0x801349002c8880180832e070001f8809022f1b80014097f0f30000108006111244020408023330010f480480bf292300000481b608009a901f540c414406b58003a08c22c000c08030ef06756c80180804b0d00195c805002f93c002e0265e0005008000e98792c08006080080f12a0ac803023474c003601e998001c080023304f650807805ba4000140804061000f28802808008db0c51488012bc636400060805281000798801808000c522f068802408004c1102ba0807e08054530260ac80020800617ba29608046083a3ed00009c80202019a4004c10f4dc00201dbcf40042080b54b00146880720801733102ecc817e02f268001808136ab002bf88036081f067000a5c80203fc404006a085bf3900007880c8080b2ff000e3883e202447400120804efb0024f0805c08354af00023880120bf4c09000004808202dbd000263c8d04011a082f179000130807008004070e44508080,
  0xf43200002081d7650003c4805808061c9000c3c80120800b933fbf8880440810777001b40800c389348001e080569b00913c801e080832d000550800c0872c3d0001a8800c080188f000980804e023f9c006c0804ad502c8e480120f4b88000424102000840800b2d03790880bc089477b000020819008002836eea40802608037c9042d9c809a0800287008640802c032368005e08002bd08db04803c0400a400e6080083300369880840c8020000a08051d302e85480540802e5700066c80c808029a10379e4828c1262040122026908007c31ee40001e080017b1638e480f60e71f8000e04b02c00dc080017f03cad4806c035d240092ad8648006602c18c002a080033701c0b880340522c0001a162b3c001c0804f7500252c803802eed400040801727001b3c80d8cfae0c0042080006708fef880082caed8004c0800cc702c280805008009590166a0804c,
  0x103a0400140801b7f068c6c80460465a8003e03e5e400040f6864009e0804531000fe880dc042b10008408007cf059f5880242c808000a808006df04abb0800c821ec8004a02e6dc0064081833b00057c801808cdb5b000054800c08006fb08007ed0026ad0032080205101405080c01c993003840829e790005f881500800f25003238805212125400180800a8bc5103c8014080047f20f41c8004080129701ac948048080135d108e3480140e351c000a08009890209b8803006b7a8005a0808f3f001f748014179e3400420800eb1022778800608002e302b5ac800475354c000806b8e400a005036400240800d3f1bae6c80380d18f4005e41418000060819c130001d4800605b338001208085d500042c82ae080a29b00e338800a08010a5136c5c81da0814035000420831836aa100098080b44900184080b40841255000038808807b8880018387ca8003c,
  0x5507a4018c2ce45c0178ac3f7400600803659042324826a08014a1040488803e0800281524504801c06dc8c00022800002bbc600c03008004a902c9608036081cbfd00025c80109b5ddc00f0080003d08001bb06afd5000e062b28002e080028708004c7012fb5009802b534014e08001b138a870803008005d532d21080440b10f8002808002571d3aa8813408002f94cbcd080189f562000120800745022a9c82c808046a90008dc80202f0dec00d0080044511685c800203ddf800420802ab900652c801e945098002808003cb00ceb8809e0288640046039e10001e08006c500e3048020257a4c00122a0af0002e080443b00066c801e06f8b8000e080051515317c83c60802e1f09acd0812608000e52e45cc804c02a8ac001209bc20f00001880120800ce501f89c803c08006b900b0f480780800223612aec806208007eb3d8208803430efd000020826a130000ac8070047bec0018,
  0x805c6f002c4c8030080229f0015e4800c080602f00657c80360800755a194a883200876d41000068816e087401700006480180782fc00d67ab53000140800469089228802e0800233014784803c08010a307805480140800cf75d292c80100800821177ce4801e6df6500090081a8570000908042080052901b15c800c0808a4900d83c803008005a7069b0480502a3eec0064080106900416480087c53f400640ac344002a0817a35001a40800208005ad0080e4801c083b7af0000b4806edb5c68007c2a1e9000561b542c00de09c35d3000008826e021f5400aa3e66c800fa08023a700069c80720818c9d0000c08036b37b34000c02a1bc007208a71a300001881080800b5d03ae788120080076d425a1880c012598800320800a2100406c804208016eb002ea080061b86bc001c023ebc00260e0470000c08005c9003d488024080493d00fdd0802408005279bdf88801008005570172c8807a,
  0x7f5d800a8165198004408004d51e8f308046080404300093c801e0803ca70003d8800e0bc26c00300800f3100440c8022087978000e0a0a9c00243f2224000608053810091288034b87d90000c051a0800680816ef500123880400802669000be88006d4354400060820c2f00135080080aa360008e0801ad709a8b4806041fc94004808000897e4704800808020e300337c803008007c92b53ac8066088658b000028810808ae76900003880b23ac83c003cd0248c007a0c963801bc08000c5442ca081bc3676880256080021d02a0e48036080023b0238b0805608001f301dd1c80220800095080015b146ee100060800b2910a43c8096080136d036768803208017f300166c800a0658b0001807c9800038082d439000b90807803c6e000720800257212b248010080fe95000924804eaa8c80000c08003050190c8805c0386b0001e0810a2d00028c803c0e6b240058,
  0x800445003e408024080085d0957a8801408002f50490f0811e0800de700d41c80860374c800c6dcf9f4003088534c004e08029bf0031008036040ae4002e08574cf0001088048081b28002a08081c700db0c807a080027702fa20806c4024a8003a08f157d00003c803008004430088ec806002223c014a0800ce55183a081d4b842f800440814c9b000230803a080035f278c94801802f49c0062041de8001c08039ef009390800c05746801e008001cf67e91880b608000d3080014b02117d003a047ce800120801349002f64807a08039fb000640801213f8ac002802fa5400b404a34c003204138001181ee7f00002080012506055480043160bc0018a46bbc003205d7300018080023304ce8080240800959cf85b8802a08594bf000064803c228a6c000c0801543024d7c8058091aee700003c8248080006164c754807e37c7d802a6086ea610000448112,
  0x80161b00c90880180b3be69000008808255cefc005a0802f0b007a40805c064f78000c2e05b0001c0229980002088067d00001c803c0701ec018608002a108004ff00bed1002808006d37d3b2080800804045012f20800a089cc4004a4aac38006a0800151020f1c8072080065501440081860846a5100008480c808004e114e5dc80060800f4d0baab880280354a80068a3b578027c081aac500014080824475dc000c0800133071b2c804238a1e0003e080823f0001f4802808009c7012a5c80021b745000a80800fd102c380810223094400ae3c436000dc046188000c06bd3000120800b3f8942648044080d03300350c800a08008a501c2f080c8080092f3e9e0080220801dc50011ac80f6043ad0002c08000dfbd362880540800e5713a230806a32991c00e00804c2100046c802e7b13e0005409bfb80072080020bc08784827e03a86800cc0226400040,
  0x8c930d00007480220843aff00055880780800bb7161f58801e316d7c002608004e1007b70805e83eac400241a1a44002001db34001e0800175066f10801c357bb80068626e180024080410b0019a0804ea2ff8c000a117210003e139084000c080598900aeac80060803f410006d0804608034af000c54803e088bcab000028800c08121af000bb08118ab8e80045c2ef6c8027218e8840018085bc5b00002c807808016f72a235c8006081091b000278804602e524000805acac00281a9c04000208004d507d908804e080026903be04800a080055d6f7b48802408a8893000090803e08061ff000514800a0800e274fd940804a09d22c0024906b5400220801e6d0029a080680807033000d3080d61a63ac009e08004fda0e088803a0809f8f00d56c8048040b3c005a26b0b00062080486b0067f482500800301029cac835a98c298001e122a6c001a,
  0x2398a4004208003e52afa68806e080560f031b448036035b7003ee080517100785480c843a8f400288cf09400560801d9f003758800651935c0052080dac9000108800808f625f000028803c8fef300070216e100026080122b13dc9c8048031214002a080860f00062080047731d8008408001f3014550801808000970c82e0802402f5f800840819b67000210805c1195a80004080bef900741080143b54f8004001fdb8006e0801727004f0c810e080363105e81080b40267e8000ad473b4009208141070001d0802209165c001a0c23180004080089f030a50801a0801e8908ab2c8022080078b0056e8800819fc580004043b0000f00a62600006080b3e1001d4c803c0800b11077de4800e080128f09418080d008000b5051a2081380800e3500c750843408000bf051f68818a0801aad0abbac801847a0240054050b5c001e0800455914ee0801a,
  0x8024bb0021548122097864300001080220800aab00b85c8092081ba25000f3880e808024f50d3ba88110d4996801960e5974008608009f70086e080c008009fd448de080120caacc015c08024af10efdc809a20fc70003c2be168001a0807f1300053c800a0809355003b1080180807f8d00c7e0805008a280003c0834c6d0000b8805e080007f080038b02b615002a084b5750000788020081bea70014a88010af6c38000c08000a3522d80804a080040f00553481fc02aa14009208d0d00190b79ed00248080038b009760801c080422f00ade880481c6c08008a080217d00083481ee08003294b2fd8803a0801795000c3c8062842bf0000469d788000608013eb00918c800c1cfddc000212aa00006c0ca2f8001202e75c000a082155d0000f08066080b573004af4806c12a41c00020800e590016888028080591b0004f88032a7d0040156080368f000d1881185cc1d8004e,
  0x58c3500026912934001c7f1b7400200802429027d54800608015bb0033208006080052f00de4c807e08011a700548880c60800a3d02fdf48060062dc400601ed5d4009473b9e4008c2a68ec00b4144c1c0004080149f02288480321410e80028c3b628003e1dc33c000608000e3080040f0489e10070081309900024080922354b4000a0701b8000c059b5000780c648002d8087d29f0001108442417f24003808199ff0001c4805808008f500563480621770c8000a081929b000924806e08006c50021e880180672b8001c08c061f00009080300803f5f00fc30802c08001750583a880300804087002158800a08020a100252c8030083693700021c802027bfd400605d31dc00100800b7b06272480120330c00024080033d0154988006d409c4003c08028510011ac808021c55c000c080cf3b0001e4806a021138001e65fbbc006c,
  0x8000c7080055704134100061d232c00ae03df08005ccba1600018570dd0009a0217d40002087e43100002880d0080035bdc67b8800608025930a5e64810e080d235000270805008014e300be7080240828d6300011880340803bad000c6080d4133f78000601d68c001e080629500041080040803c290164e8801e021c5400ae0802f45008fd0857e080e2fd0008ec801842f44c000a080067902ac308078080276b030720802408217df0008b8806e08020630037f4804208b3a80012080063d8e39e4807015c7140026080092f00e8e880700800301080050b00f259001402152000460800b9b00d76480440800eb9003f948016037aa0000208eac9b000044801e72d1e0000a0801ecb02787c800608079250006c080c20af63c006c0801b31001bbc80121a09c00006b8e4f40012080042d01fab0803008002954e8d108004080e6b70004c88014080696b00f580801ea30f4c0100578c1c00ea,
  0x80416b02e2e8802a08007e10023cc800c081241b0026248006080c99d000320802808001a5082d7080200801613054ad0808a1561fc001e79a90000f00802831004ba080a00800139080042d00db610126081f7ab0000e481c20801bd910c290802604c92400300803e290077748004457f8c00ae08030bf004800803c081564f002658801e0bf7cc001427a45400480804423008b4c807857eb6c0034082ca730000cc802a08031670469c880080808735007bf88012080001d08002095fd675402a08000b30800151083f61006c08022bd006ab8806c08007bb020870807e01ba0c000602b4a8001e08098150030ac800c7001e400c40800c61048d74822a08001d3377068823808a048023c045d7000126468740046080016102256080500809d0100e240801608020b900180c802a0b3ac0000608000e9080011b2298cd00120805dc1014310803c0372d8007408086d7011ff0801e1340a400122c5fd0006008014cb1ca1708028,
  0x8000492f2a8080420efbdc00180801d95002a7c801c08044bf00e0648032080055733c190819c17d378000e09f65c007e0c0b6000b20800425046164805a08005c91d020880ce08943b100001c80340800b8d031e0c809e080a49b000188801e0a555c00100802a5f0047ac801a08004270e16b881420800abd0431dc82be06ece8003608022ed000a7480560800821002ce0807e09217fb000014802a08058f102ea30804e08003d7045b8c80122a98f0005208112e50001a4802c32e8dc00460800025065e688044080561700d040801c08000b308003e50699d900480338b8004202e38c0086080f7b10000e88070080079f01972881fe2a666c003601aca0009604887c003805d1ac006a2ca15000126366e4001a08003550072f8809a0800a8b1a05bc8050080266f010774803c0802b6f003db48046080005310000b5045781002006784000ea08000fb01bd9c812a03fac8022808034a50591188038,
  0x803a2b007cb080200802ccf002e308016437ea40062081790f0004c0800c032f180226080024baeb124813a084d69f000128800408001910161a080149f51e80120993ab801fc0801a11007e008216064b9c00440802b6901165c8034081f9db0000cc804e01e34800480801d530d87f88060191e38000203136c004608086a500070880080807fc90045c880060800dff3a2e0c803608006df007de0800c08005d5a2d5c88016ab1e240012cba7c800262908ac004c080349d00563482040b1e7c006e202c90008e082ecd3000054801a08002a50e24e0800608105bb001994809a02a1e0008c0b9dc800368e24c4000a09a3645000018803802abc8000c83b3000004080277700a9f880140bb3300088080134500bf4080080802ab900115080060819c810000bc8012c4598001740801607001228803c0769600130b08d4001320800c73006474806e,
  0x802875001070807c08009d9191598802a080010d080015d0340a5001e02c928001a080d99f000c448004085800d000054807408053ab01bbfc807635e21800ce0ac00400be0800335088aa080300fc48000320484dc000608410ed0000b08042080015108001f7024575002e08009230031b0801808052c300ba0080260836b9500005c802a103c6000220803d97005a248128ba1334004e080478300547084ba08000613d283482d208e0771000038802845b3b80012650de4003836a26400240802cef004124802e08000112cfd3080500813d570014f0801c10b6a8013a08d9a6500007c80280847129000054801e0814e0d0014e880082ac218004008036070074e8801a0800449004ed4804e0802f0900dc18805427af70001608009070041ac802608058a3001a7880122ab714003001e1c400101df964005a214fe0004208006df09117c80ea08009ad001a5880560803e2300b2ac803c35695c00fa,
  0x80128f00ae8480060ad8e0001208011ef0063848072236958001a09afac004008003d1031b6c80120468c000121d37cc002a0800649081fd8806e081650500080c80281bf2c4006208005573f06c8800c0d46c0003a080298f0038c480560801723000da08018326f5000820807c49005364804224df68002408000d3080020b0131a10036080002b08000b53254ad00ce08007370367b8812c080043f07864082c844a9f00204080012503ade88042080031d1b12cc801e0800dab001ae8802c024df0001e08012bf220a5c80ca0e5740002c080009d079058803a080008b027264808a0800511c599a0804a02caa400a8a07edc001e080380b044440806a080af6d0027cc809c1f212c000e03299800360807c9300ee94806602a1600018089b4130000b0801e0801ff3000b44800c1c532c002a0801e07000c8880763341f40096080014b00d890826c08132cd00228880a03c8e080224,
  0xb5b6bc0006623cd800422494e400ba0800ae72e35b082e80702400196a52a6c01680808fb90004ec802c0b2db4003a080cca3000f488014081810d0000b0801c080059f00bfb8805c2923a00010080011b7458c0800e379004002e0800d2d001788800601a37c000e7848e00042042a1c00640800e950043ec8288449e74006c0800053080010d02b5fd0102034ba8021c080184d093150802008006b9c91df080a20810f61004784800c09bd14000a081556f00030080500567e000240800b99185b2880220a9061100000c801e0807f43001188800e084ba250000748006080585b0010108006080591b00049c802a080009d080011b100ed10024444b38002208122d5000b1c800208029e3006980805475c9f80054031f90003a080076100201c80660804ce10023d080bc65e11803900804307001118817441c750009c097018003a0900b400a208000650f078080ea,
  0x808f4b0002c4802408001b1021d1480300800665098ab4804e04c7e8001e04c89c0026aa8810001e080071f0040dc802e080008b069a68801808000b508000e502d679004a15670400600804c2d002b7c809a08002cf0538808060154440001e8c169c002c15e09c014a278de8020420db5000220c492c00c608006a181f9c0813e18b88c00843c2a6c00180810a3300456c8042254ec801200800bcb009528803622d1e4001e0800a8519cce08032066b24012aa7b81800b63b3114000a06115800380806b890152d88066080a00d009c2c800c07d11c0012080a87d00019080be080035b05049c8020232bec008e0800869135c48801209c440d00000c8002468a30001e080e4eb0007fc802808003050088ec805417079c003281d8f80006d71e740022099ff07000018807898d2b8003673d13c002408214c90001448068,
  0x800b151d285c804c08205b100087c801a45c64000180806bdb014c50808208009890a47e480061caa0000360803d03010c8c80140c28fd7000004801e08001370a4b70800416c1b8009608017f502ec44808a85ff98041c02057000ca3b04240056081169f000410806634f69400425fb960003c08006a306caa8804008002bd0800425005e690002057b240042066620005e080a8550006fc800e3a7b88000c025c10000a0800aa919788c80a23058380006c002dc004a0803191012e48804201bde40040026934000203277000187a728000100325e00044080276d039158804823ce48011e08ab4450000b48110076834000c0815b770010b48024080417b02bbec808e201ff000a8080026900ae60805a1a601c00b602830002c4094690300002880540fab10002e0807dbf003264801208028d90274b080380802e8504c8208022,
  0xc1f5400ac083fa6900018c80420c2f88004a05e46c00ee08314a5000678822208ca879000084850608005e7100d78800a08011a100135c802629ff98001c078f0000260832a290000a4805a0800d8525a6008010080a8fd0007e0804208008ad5ef59c805408001253c8f6480900aa46c002a08000430fe4c0801407e92800120807aa5000cdc8022080011501fd70802a16da6c001acda9d80046249ce4003e3bbb20000c0800fa10b6668804e24035c00b4389b94001e080481d000b38801e08009d9a33604807e0807f63002ed0805e08008cb00677481b60802e3900fca8801e08008e12d0744829408015830065f48032508de000a2334b14000628763000ac020e68000c0802047092820809203714400420800bc30023f8803cd3de40001c08008530116b8806206357400cc87264400ea148e6800640823f1500033080b6081da170002e4800c,
  0x800359022e6c804a02683000840800dcd032bb8808e080824f004a7c8030060324001408c33230000148136085188005a0379ec04dc0814afb000cec80420305480030028f4800160800133494f1c801e08030290018608012033c9c000e15a16000460803e090004bc808c0800ef94c7564802a5f22080022d2816c005c0231040126319c6000968b7b34000a76d8200012081e7970002dc807e08004cd004200802005a640000c73d2d80024096958f000020800408078dd017d78800c0804963002f408014197ab80042080c3c01840400440086080014b03e38081d208013af01248c830811c054004603054000240801ea1080d188008081e5b1000f08800a0800d55001404800c18180c003618f630003008029bf075510801a0b6dac001e080787900158080180807741017d5080760cf8dc0050082bd9300008c8048,
  0x801933031f74803041db7c01d0080004f0364c481b41a62d4006e52286000ba0825a4009c094fdef0000148004080467b00273c801202e638006c02fa30011a0805cf90006b481be080016708002ab01364100820801b2f07e63c800c6db12c000e01dd6800060801b8300521c800c095af4000c0864aad0000c4801c118674004208022e100a7108048080011b00e100806e08013270020e480167a31d800ec0802635001a20807c4f564802ba0d369400160347e8003e080636700a054804654a68000245f9cb8003c080046917dcc0808c08003590066f882dc0ed5f00010866fd000c80834adb0005c0802e080035f04487480500802f270679ac8040053bbc0042375fc00050080ea430007a0808234dd24000e23af80001010bd200006ce09dc002c094593f00002c80360800251008c908084080014b010fb88004080002b069a80801e,
  0x81702d00021080860800bcb00c064807e4a195800040800db72cd7e0801a0cc7ac003607658000040803d3f0023b88008081e2c9000398804e0800d2d007b64800a08000e5042588803614e56c006208009e3021f988022080d74d004b0c80a8082590f000534806e9ae068000c080026b01300085b2080e68f0015dc803a08002dd01669880140800a130c4400801c08ede53000018802a0524f4004808000c5080049d01302d000609a06800860800ac100a69480420800265008a68802a08003a9031bdc80642fe3ec003612b040003c292d58001a080227500076c801e080009501aba8803c02e9a0001808002d7006c1080100800da373ccb080d403294800760fcc9c001486798c00182eca14002e08e3c800180800b8d2449f880060cff6c007a0e82980118081a64d000b28807e0801d3f00b8bc800c0aebdc002a08001b101b60080120800ad90bc55c800c080039700993c8030,
  0x80ac93000764804208003df01a41081f8042ce001ba080001d59e1c480300a6598100000c80205a10f40018069f9400300800be92ea8fc801008008591dfa848006080238300def080180800065a7c9a08048257f10000c1ecd9800480fef280008080587b0050f880d85813d802d008bb49b0000588330020018009c2599f0000a0801d1b011094803e08406e5000560804609ff840006080570b00550880180635280012080246b0070bc80121b4fb0003c080c95f0003a8803203133c00160802ce90028c8806601afac002608017e101adb080520ad94c006c01bc9c001e0800053044a48805c08063c5000800801608047cb00780c806c0413c4006c0800581008dcc801401c3cc002805f76c000e0800757264950809a08012b300342c8150080279b00aee483c808006471ac36c801c081f3a90000b4805c062fbc0076034530004a0febf40046,
  0x800d8b15213080240800e5d01b6d8803c0481b0001a08004b1006f8c800638b3f00018080588d007540800a080685900bc7c80080818c97001034805209151e9000018812608010b100d434800e08000652ae17080dc552d98005c08021b5007ea080040814413000858802a080b6b10013ec800208074b901124080660afd9c00d6080399b000df8805a0803be102ac8480aa12f14002140602e800f82e908801a808752090000a880b608027a70007c4801e0800fa30107f0801c0801003454fc880480800059080009d02d3a900cc08003cb013ad0800208001e70362cc80220855f3900013880360d9ac400060756f0006c7cd29800061eb12400320803f7d01cf588006080e789000d7c8030048524009cddb1a4005208000170afc808284790898001c080015b0bf94080c608589d900003c804e080a373001ae880140800a610017f0803608385750000bc803a125610000809df00004638f4e40050,
  0x80c0d300083c80b208000e30b7c00802a14cd24000c06b19c00742035640046080cf370001e0813408021fb02133881bc08008e9ae1840802e085185700033c8060080048b1178ac809003b454001e0800ce5018738801a87b924006c08000e908005db020505001069a61400020807019017638802207c92c00e0080f4a900010c81d8081e4db0000b481a40800e2112995481b2021038006a080134902d03c80bc25e04c00520837ad100007880140800c73009a608054100009d0d104880643af05000802d7a5000ba083b839000634806045d5c400280802ae305cebc801a2eca98000c096381f000020800a0a884e700000c8006c36e40007e085356300027c80687938c4000a080010f080023b11a061000e08f7e4300001c803408011c500ac2c829c1203d402740822895000564801452d26c0018080094f87c644804208000a7080010702f261010609c51c006e03a508024008010510021c88004,
  0x80044300c360800619c404006e080044f0d29888018081756d0005488006082077d00080c80300800e870cedf4809c0800b2384756480280353940014080e84f000494803c0b8124000608007d326a188803c3e8ff00004753af8004408004450122e0804e08005ab02c9fc803c08002a15a30d4805a2eeb18001e08959bd000064800a0800bcf003e588036080026907d634803c11598c00f0039e9400180801b83000a2c80841dbbcc000e080bc450001d080060800f4d3bc89c804810324c01140bf421d000004802428906c004e083e713000058807e080719500167c80ca08282e500007880787d872802e4080283d001b8080dc36670800200824907000b48801028d44800f60836df700006c808c1d36b4006c02390c0012080402b01781880a00800b9b0534a88030af687800560800e5d00244c8004080016727f0548006bd1a8800240800161148d40811c5cbaf80012,
  0x802f45023320800a0800905005e7480320800a9900282880460801d75012cb4802a3010c800500802333001b68804608001eb06d584808478048c02a208002a508a470832a05ecfc00d208007090ae2c880040801c33009d50800c08995050000a8801a0805db900206c8064080014b2f439c801203688800de0ce61c00321c4f08000a03ff0c001208096a100048080020801741000b2c80f0080141b0079f4801e080021d0ed62080584c82d0000c080159b00160880480800269159e588032098578900001c80120804577019780800c080628d000e48806c08003a901e910801c4425d8000c081240004e1d889c02160800b038c2e48800c71d4e003e40f1518003c08001c9080055d008521002c01bc58003027c6e8000608012792ce10c802a080a31f0002a8800a01c2b40084082bc970002dc801e635070019201f56c0018064dc4003c080353b0453b4803c0805df10222fc8006,
  0x8005cf030eb8804428f780009a08098fb00e814800608012791935c0802a08007cf1abaac802a08b4b8d0000188042538824000c05ea04007408008efcd0d8c8060080ac9d0002d4809a08911b70001208014a0811800100819a89001bd88030080004f08002770f5ec9003c08001250800257063901001270d0dc001409df4eb000014805a01d60000ca34b54c009c0800565160fa4807e39fd38066c7694a00006198b04001e080215b001cc880681f83c8000c5b42d0002a135a84007008080f5002f348024974b2c002c08000fb02c39c80061254d00016080130700e1cc800208016b5000b6080e206723c0008080013301ffac802ac87d7800f407a55000267b0ff4004608002ab4a383880060801877004914801a02cc980060080035b4cf388802a08009a90048f48084080044538b3248018084236b00050c800a06dfc80002080095f0229fc803c0521fc001e,
  0x801b6502f0d4803608008e128c7e0800c246ab800183bb8880004036c3000c808002e3080091d004d01004608001c10800251010c15005a084a5750000c080140423e8000c051c80008808005b30028508138ab0000029c07efb8009a04917c00a40e7c4c016208a126300005880f608287c900075480100cf2ac001a080088300e0388004080122b0015c08008024bf0006008268b5000bb0802408002f90b4238804208000e908001014c8485005e080c9d9000fd8801801d11800660b0a5400480801aab001c2c804e43ecc0003c7124880018029058000e092404000a08002e3080033b0314b90042080004f080005308685d0080080300d002434802e08050030003a8807a0c4054006c0801475006614803c033c4c004809d063f00001486240800cf1012694802e0826f0b00009080840800fe94f5fd8801e080753d00297c8062080a0b700a5388018080048b0084c88006080dc9f000c2c80040800419013f8c801e,
  0x2da540360061dec01620808dd3000220828201d8b400b408011270089b480186369f4006a08001670973508024094cc80012080015b0458c48032090b60100002080040800bcb0873a8804204f7c4001e0821713000198800249235c000a3cbb80003013d5e0001e2a5b440036075df8000808018800648e36e00014081b7bb000d48803a30d67400380800be90057f483e2080491f00129080de089f0af00003c805a0800fa30b4d2082760800e9b07416c80320801efd02aad080c0dc0cf0000607585400164ae458001e5ca7ec0048080055100980480d20e08c8006e08006c5008ce48028080b70d0008dc8012080904f0023288026,
]

theorem S0 : RSFrame.seg 52999923000000 52999923996950 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104114410004114004114114504014504004100004510414414414014514404500504514414514514500510504504114414114510114510514104514514510014514514414010110404510514514110410514404514510504114104514514514504514010414114414410504510514514414114510114514514414414504514514510514514514504514504514515555414515555555554555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999922991808 0x0 D0 8711 = true := by decide +kernel

theorem F : RSFrame.finOK 52999923000000 52999924000000 52999923996950 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104114410004114004114114504014504004100004510414414414014514404500504514414514514500510504504114414114510114510514104514514510014514514414010110404510514514110410514404514510504114104514514514504514010414114414410504510514514414114510114514514414414504514514510514514514504514504514515555414515555555554555555555551555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999923 * 1000000 ≤ n → n < 52999924 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999923000000 52999922991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999923 <= b) (hhi : b < 52999924) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999923 52999924 RSData.cov b hb hlo hhi
