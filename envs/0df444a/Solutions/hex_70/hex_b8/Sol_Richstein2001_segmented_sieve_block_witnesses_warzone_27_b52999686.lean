-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999686
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:59.767649+00:00
-- url     : https://prove2.me/submissions/f0840465-051a-496e-a664-a9cbeae049ac

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999686. Every even n in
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
  0x80017f00d8a484140801b3b0475248010339744003652e34800060800b651fe30c80182be1440012081070b000b8880080c08c8003c0800ab54a62308118ba360000187b3330000e087734700004480220800fa1003c90806e08004ff0716a480d208011ab0788f0804c08023c902e1888024180000b37bed0801e16b66c006c08000594961f4803e4a9c800018230770002804a40000ae5988cc008c71d40c011e094ef0017689c93c05e20800971019520801008000490800089033a81000e457cb400661095c8000a0623040062080db6b0007c080040802bcd0781f880300800edb0106f8803608096a9008964800e085268500011080400800ad900e910805c0b58e710000088012020cbc003c048a9c000a080017f08001df0a0d8900c64f941c005408007ed01ed748054080759701725c800c195dd4000e080018d0800335014429003a20237400b408006d95b6f149602,
  0x8040b100190c810c08010c90c581480a20800095080047f024de10164080ae9b003a5880520800d8b011bd481ca45c52000060800259012cf4800a0f6f000024083b9e70001688008032068000c08007090025d0804008000712c1db0803204639c008a0800b2918b878803a080e879000834800c251964001e2ffe5000f20801c4b0148cc812c0bb2add000004810e080048b09024884240862bcd000030804e08051b9016ca48024080082100fd8c805a01b1f80068083101b0005a880700800cb313942880865202ac0010080031d0ed48c823a2b9188009008035ef001ea8800c8f4990002c0a8b7800120800e09002adc801c3d84d40002088629d0001488010859488000c0800e211c8360802a1e699c005693b1a000288ebe100104424748003c1b04d000c02dd75000c021d87000342a35b80024080137b00f5a080a208030ef00a1c481f401d05c01d4,
  0x3ad6380034080222b0198f08012080156500107480780264cc00080b7994000c088f9400665d1fa80078020018016c0819b3d000540831224860403c808003b900733480282b73dc008a0800295115e1880200800815022a6880602d95980054930680002e60a5b4000c080018508001fd0a18ed00261945c00022a2066c002a08016251461788006085b5df00003c80441c79cc001e080102b0059c88070080006d0328988030081f325000cd8801a081ddfb0002fc80d202d4400036080138b021064802a08021b300c08085980800e1702acf0801e080f0c5002bec8012080034702ad50801e10514400080802b31000f4c80160800115018d0881680ab018000208914890000ec804c84291c000201ce580018116348001e27664c0042100013704ab78806c0a3540001008671c3000060801e0801e89000e1c80360800335546eb880f008251050000a8800e,
  0x80640008c1eff68004c08011c303c150801408006cd0415b880240801fe10078e0806a0837973000384803008003a96e2dc4807a0648e8007608aee7b0000248194080e94b0044148172080012529fa0080320461ec0444083b5810002d4800a080007f080016f033301001a080029500913c8012a6ed1800040397e0000601da54002008005c903eabc809017011c002e0e260800140270b000583a1a00009802bd90004608002cf09ecdc804e0800f9502bb788002100000b7650ac802808008bf00d5848014080d0bd000794800c080a3e7000a4c803a080819b016620806e0839c7300035c80e406e77404f80bd31c010c022aac00380353d40078080078d006adc80d0080bedb00026480140800b7b13451c80340804e4f000ad4800608034550008e8807a99af6c003a08008e100f870805007da5000461310dc003c0801633001734803208628df00002880941056c000a4,
  0x3149c00240800b890020748064080229f0565bc806057b99400080800c11007d5c8024080007f080023908245d003609ea33d00000880d20818517000acc84ba0d527000380206800378080c10100017080060c8cec002e304ba8002408001f7867ae0805408545870001f8801208006550162cc80a2081b2db0001b0802c9e0998000a0804c57017f7c805c37ad5c002808074dd0006cc804a15b93800122638f4004c0a9478b00000c802a2b1da8001e0239c4001808011ef01e354800605c940008608000c70146ec800a08008db480420800808007376207b08052083e05f000084806e080013d2bc8508006a14c94002806c69c00b4080002b0601bc8668450434001818ecd400ee06285000060801d21031fbc80de080397d001e788018043a2800aa081d243000ae4801810001cd017f74802818bcac00020344e0000c01dc48004601a4cc001e,
  0x802ce90810b4808c0801ecb000a1c83b20800af30a5a80824c05ecf8001208011e700b16c805c083210700023c806c080401b02b714800403d6d40072080328d023688801a080539f01f7cc80540c2338300000480461c0920007a08000ad02cbdc81020b5d48000a08009ef0a00a48024362dfc0008086823700009480640801051019c2c800802d26c003a080069d0024f0802003377000a813102000400800aab0793e08026dbfb14008292c25003920b58f400ae0800dd52d2cf0804808002ef0337c0800433a0f8000e58974400522ab1d8006e12163c005808014a10037bc80b6400000286d350c04013f08002d802665000a00800425079b9080020817429002c8c80640803517006ec4804210d4c000080802149007b50802208026c9011b8c801e080102b00dad0806064fb30000e0a3f1c00420812bd10000d0800408002f500cb58801a027f14003c,
  0x800527002ee08050080094900cf8080720806a91001d6c803a46a17800384675180220080008b0bc23880aa0d542400163a6cc8000ea5a2a4001e21e3e00072062d74001c4cd8bc000c08000df0262d4805a1b346800140801c33014470801c1180c800780809a0f002328808a0801915005d6c80980838a4700071c8004ce27340006214e900014080384b038d38803c080368f0016d08046080019900eb8c80e6080016f015338843c080013d08003fb01f6e1004208000a308000ef402b95000e0800d85233f00804208015c5002abc80300aeae4001e3631600022baf53400c60bef50003208012b900472c812c0800407108d6c80520800e7d060cf080e6080016fd1b1bc80a8d4fc9c00660d331802100807d1d000488801cb81a30002413ebe8006822ed580016494274003c1f1364004a087b415000020808804d8500054040ae80036,
  0x805e2d016614801e08000df06b8b0805a08704b9000024800808005ad0054c4802204abf8004459c2a00016c7b54c003001cadc00140814b4001208001c1340238800c4d303000460800337129834807844a99c003e47acc8009408003972b5e10806c080010f288e58803c0b70c000120996cc003e080023bb69ea08058029370000c1ce8280228a93428037a4ba8f40006028a08002a08011a103a55c804e7f4dc800101cccc800620cc42400580849e9b00003c80020801979009b80801c0800a6f00d368808c082ed2f00005080120804bdf008234800a080004f0474a8805a0896dc006e08000a308001010589e9002a081279f0003348012041770009a0800257005ff4813808004a90ba87c8320080048b005a9481a80800cfb001c44806e08a3d570000e0804608116e70000fc804808058ab0161ac808a4ec930000e25c4a4001c023fdc001e,
  0x4f83c003c080170907c47c800e0805c2f001c7880160800fa703099c8026239770014a08002b3014d4480ac2d324c0018080041b11832c841a16e3000018080141b39cc30802a1cdebc000e1ceca0019e01b95c01900802597007b24807e0800a630524e880920806a69000724801808011d100ae0480180e7034002a1e923000422b2f8c000a067cc800204c490800840804d1b02dbb0803a3d64dc00bc42cb9c0126103e28003c0800511080060d00562100104f7b800048aa0bb00014081f51f0001e881142666e0005402fb580016080035502a80480ba080006708001cd297d69003036acc8003608024b5019ca4802608000a3080018d02a1c100287d19f00260299cf002b817bdc00312085ff2f00006480040f8e2c0054080353b001d1c805a083357b000048800c7579200020080080f0f7ae0808e77d1bc00120800c6d066ae0805a,
  0xbc53800aa0801e13000dc480420800ae5029cc080de02500c008408062210057ec819e080174108864080ba08052eb01bf7c848c0800b9b003acc816208009f5d370b080160350040042080042d3fad4080a808054d1008730808c0bdc08000a461bec0006599298002c9474a000340800515080052f003e59001e0800773004f74802c668df4003608494830000888028084547b0000a8803eaff8ac00820bb698000e0803ee700106c80580806421004dc4800602c6d0001a9a30cc0028086b5910000248072cbdb2801803b0bf8018e0803b9b00867482dc080044900da54817a08002cf0091a08282064bc400428d9328001014cbf80012080763f017d0c80080803c6b00094c800a080016700ba908018616b0000301ee460001a2cc084008408117f700024480360816949000a488058093ccf100001880300801183083658802008010030012288034088bc00072,
  0xb2a7000a2080080f00519c84220800305068ee8838408000491048c0802206c33c00060803229000a508048080090501f62080240801b590aac28800c5aca800048080008b01b87080566baefc0034021ad4001208059bd0014588050032908001e1a4cf40016080014b012cf080361986b40038080636701cffc80343d7d240050033b54006a993b880006081b22d00011480320202a800282486580050550ad800060801e710045ec802849a28c001e080a457000f00805a0db63c00540d9a04005a080027700f390809c5c3e38033c08865870000c084aa080da1d007d9480080800a7f4ab12c802208047c30186d8807e080006b075ef480320800fa7004678800a0802ec3001f2c800e083f41b0002d8812608022090018d4807208012290027e88028081eaf30000a8801a0802a4f000f7480069f7e6800460ff7d4004e080072700e0a0801e08000832fab4c8066,
  0x29bf58000a0552e40162238ef0040a12ec54000c0842d2100006480220800293011040800e08013c300e7d4801006b004006208005655d1f40802a08007730045948030083d6790001ac808413891400060a5a78016609d17c001408000fb00e75c80540800eb955c6b48016300f3000a408006850f7028802e38d5ac0030194d0c012008002650281f4806e08001152172d0805208004090040a480380f746c0028334df4000e08043a50021d0800c08011ef009cc881029f584c05f80c5f1c01e20806c8f00e840802a081682b0007848012080e2af000508801c04065001b20801bd100e28480280826c3900009c803202b9e800360fb5ac002408002ab0122ec802847763c0012066c9000140801f390045f880062812540048080019104f31c81069a0f8001040822af30004b88030080be210036388004302850003008027170024308030,
  0xc7031c005a034198000a04671c0014081cc0d000334805a082931b000758800c16ff10001208001990bbd14806c1ce62c002e0800607d8faf880ba080bc990006cc801808012371e8ed4805408035dd0021cc800c068d6c001e08055c901e258806602aaa400060800b1b0018c0802021b38002a6080bd4f00041c809a163800000c0800bf51488a88060c8f208006e08010a5002d6481c2080037362bad8813e0804369005d8c81ec2891b4004601f608006608058d5003564803e08000df080048b017fe1004008062fb000420806808000c708001e7014151000a0cdc74006608004810864f08072080586f02cc34802a816528005c08031db01d48080de01c52c002408041b702a724803a2b8d0800140827bbf00092080340800167080019908743902480be97800282b0fc80024070350008a08003772106b480180800b1500363c8056100000b1fd860808e0e3e2c004e0800f0b00b8988110,
  0x464a9000320821a8b00031480a00802b4b00408c805a0a324800600801727005b3880540ac050002a080050b604e5480300802c870051fc80120800907aabe78801808010c90025988014046580003a47ac6c001a0de6b800f635b0b40040046c5c00140801b2f000b74805e64171800260804df9006e14809a167b0803020a211c0394034ddc00aa0800509208e388018612e6800b808107e7000af880cc01e630004e080468d005ba4803c080247d011e2c80148190d4001c080138101328480c889bd9c0022080f74f006048804e0e75f4003608000bf4c5c00803065d1e00032080c2b3009a0c800a16c5780014080006502b100805a8df9ec00644b0b6400500829297000e2c83360807ca3000c98809a03479400660703c8007808000890800119791419000808036110008a883c0080118100c458809a080b735000c84804208055d90081c0807a,
  0x80066525c77c809e08011452660908034080250100241880140800eed005f00800404dda800065ffe74001e08001157caf1080260294f400340afe9c003008041cb002acc802413e1d4002455cbfc00626afaf8000c08bc963000050801e0800e2f004a74801e47894800d6083728b00006c8086080043f026300827c03e13801ae080021d00759c81bc043b6c002c080319f006364803a39ea1802429e470c00e20801ddb0016e080fe080028d560654803c080392903e2b48016080016f027d8080021a504c000a0ed01800665388e4002c0800e170032cc8054d97e9c001cbb07c400020804307009b2080640fa15800380811c0f00077880f408080f50015c0804e0800125224a8480201ff2dc00661b782806cc08004bd0161008010379ce000180920d000080817e15001120804e0800a61546514804625bb88005a08011d126d414802a,
  0x34b3c000ed480c0001e1d093c00a0116ba4007401e8e400540537040460083495d0006b4802487216c008408035330540248032030d4000224d80d4015e08001df00f0408166086806b0000cc806e2069480060080078d37e5f8821635a89c00160800c9500a680801e79d91c00120801529286320801a05fdc40022025a28000608006fd44577c802a08003f50215e8800e0800761004d2c8012080614b003568801208008f9bec60c80280800481067a3480960800137015888805a0801bd1001464804a05f3e00276108f04003a03e6400372080503f001b848060080e5570006cc8066085ddd9000150801a080317f00155c8010080043f44d8948018080071f005364815e1a8a9000100803eef001890802423c508007a1c05a4012412a3ec0090a793dc0048080000d12b8bc80320b1418001208c404002aa9a560000a,
  0x1b2d000300dda30003208052ff0002fc812a038b0800442cd790001e080d81100020c806020269400ae3ed9980004080179b019290807a08051710019e480220ff5e801b001bbe800120803e0900116480ea080150b000cc08002080095f02576c803607993000180800c3112a7e080a2081d6e70000c4801e080146b216d608054071de800160800d5500693c804a1facd80042080e3270065548064080093523c6ac84820f6878004e9ed434001217a9580012080062f055f84805e202a580012083d90d00056480127e0780002008064ab00a640802a0800c1100f40480702ff964006e02167000d00806fbf001350807808029470044a08038a67a50005a10c45c01d2080015d0419588014608db0015008376c300073081300901a9b00003080180f2b80007e0805c2f0062dc803c08026c303750c800e1052b0000408094e10015d88006,
  0x8000950fc7c4800a080b57900195080684e85c00060080009d01c70080a00297c000080801a89000d90801e080125301b2b4806a080004f033d20806c08016cf001fc881560793a400d80e991c00500832f9f00008c8046100001dbe35c080140803e5701c4088016082b72100039c8026136960003a01d814002008001f77948348054080844100155c80b208048f700f060837a08482b100004c835e081e58d0001508012b55e34001a0b0eb8005e08007d3004224800209bd88005a3bb46c00ba2b3810009a2f139c004e0801c4b0052e0800208c146f000094802208009ef0e3bf8800e081a7f50004dc801e08001670800257030c81000a08089c3011cac802a08025970011288090080025f0070388020080076102d1b88022080040904307480560800d1f060ab8804e08004c100313480064f40e0001244f27c00600805197000b448064080081500db3c8072080611b0105f0806c0e7888005408000ef03bcd085a0,
  0x43c4e80030518c8800022f227c00720800a9f25d0808130080001f080018d6b75a103f21e988c004002cea400381c05dc00540d2224001c080050b313fbc80782a114c000c0800be115f15c803808002ab00a31c805208068b1023550815206a69c0202080f8c9001848801213437c00080af93400286a74b400380a636c001291dfb0004c0801e4f002388800c08005770032a0801e03528c003003c894000e0807bd3002578801eaa029c0012900038004e02063c0010080010d00e55c801a0801fff0656a880280802485004998829cb609b004f20800d2d0018a4801001faf4000c0800aab02fbec80061a54b8001e0803979018e4c801808000bf08002cf01b1450026080023b080040f029811001e08001852d4eac815608000a3080042d041fa9015a08069290003cc8018484efc001208016930f7f80803222c61c000a0be0c80014037960001e,
  0x8be1c4005428e8d400240801f9d02de7480520e823001fe0990fb700000c82be048018004208002f50350ac802c0de85400300801d230008ec801007ebac000e0801877030680803c0800281076198802408003e5491cc0803c5c81a8000a080b70d000804803e152a98035408000610ac130806430e688008cbb4170010608002cf81c8ac80ec080fe41000cbc80180802b6f02fb4c801c0800e2f023904800c064a340008a6c5040082080138b003e28801a1d165c003609cfaff00000880a208023e307c1bc8012dd6a70006c03fae801720e32740120468a14002002051c005e50f2c8003c08739af0000c0809e29ad3400e4792d040022084bf85000198830208003351b40dc802203bfd000208367b00012082a9eb0000bc80229697c8001e08001eb08001f7069bc500020800529007c48807e0818f350005148018878414006a,
  0x8003713633d8800608000e99dab74801e054ea000d8085d82f000030804e0800e4b005ea481160879c670000c880160681cc050a23c3e8005c4175900022080df1f00129c80503324d4007e08014e7058fd0809c1725c8006c01f48001a408002efd45fe8801e080648500847c80e20a8df8008a080026b0d13f48042048f60001e0800bdd1ff134800607fdb800360807c93013ddc80240800233cb21348006080020908d798803208b4d4000c3c127c001e6a9b20012a02db04023a0801093002058804a080075708a0c480189db2d400f665b95800ee2891ac00740827517000394815408004cf0079bc803e0801d2101978080fa0803b1b0007bc80cc336bf401c80e35bc002003da9c0042a6dde000460800773155cc4802008186d100017c804e0461c8004208029d700262c8054311a94002a081d1c1000118805208007e103510c8008,
  0x80986f00304480401b71040020023564022e5aea5801c608004810e36dc8254080738d00721481362aca6800420807b01001794803c080009d0236dc800e38a9d000700820333000e10803c08002b3073cf8803e30fea4003008037f7000bcc80b2449208006602ecd400080800dd500486480160801d7d0e21d0806e9350440016170fb8000208033a300aabc80103a857c00449caf3400422e3748040e0800517c9ce3c852808002ef2337d4806c07d9ec001203a7b0001008032f90501308024022218000c08009c7a9eab08012abe67c002a2f1948002008a00ed00008880a01247280006082f363000b048008080204d004a148040084edc004e080010d080036d013741003608007db004c4480140803335037e348040080033b00b06480cc0824c1f0006b4815e03d71800b2080079d003624801e08808a5000078802a01a724001a080acd9000cb08004,
  0x80284904d340802a18cbc4008c0800a7503887c80a80800bf51343fc800ac6a95000120e25cc005c080042d01970c802e0837e3b0000a8802a2ef824008c02ba5c038208130cf002658802c0ca5500048113ce00078053a50002212c144003608003771cca408002082dd0d0002248030080833500c8e480be08508f9000360807ecb991c006608ac5d90000788066080349d0004448192090d19d0000188144080094d001da0816e080bbb1000ccc803008004c10e46e48026080071f015ba8800c48000029b363ec06607c52c0042355430000408000a301f84880681030e800421da49c005a5c39e001e01f132001de0800fd901959c80da086ee27000050803008008bd02d530801e06b7340004047304012208180cb001828800a08001cd055aac8008080015b075404803a08082090036f0800606e934004208023e3085b60801408034af000668812a0836c6b0000e480b0,
  0x4fab4002208011d7006b4082ea08011834408fc83300816cc10000dc801e0801ddb000d70802a08013df0450bc8028126e04004e027ab0007808000590817e08014080052900c238803a02841c001808000610dcfbc802408002094a1abc802c021bb400660800455c1dd98800408425150002a0812808e12ab000010803a0800b2900f87c8116080006bb03150c01c08001c9743bf8807e55e7140008134384037808039dd01471c80ea5fdbc800120800223045b44800c01b33400b8407064002409884f500000c800804f9c40052055d40006c08071210014b8806008002410292f881ec0800b1100375080b60ac06400700804ac300b124801a05c210003c08440a10001188054d2fc70004c082ea03000078803c01c3e000020cb95c006626a710001c1fb7f8014008142370031a882a07e3838007e0800a4911290c80221469580018080f9fd0023588054,
  0x8000710263e8807e082d6b5000084800e080052f4bdc60800a39dbe400500cb65c008e04ad3000300800af1054c308018080577700c78080206d5140003039ece0003a6dddb4003c04043400480800815003c24801e08ad8ff000048809208be1dd00005c80a0080013d06d584803608016d30df8a880120aa8d400200de0dc00ca096f6000e008136850002e081600637e0025a05b87c003408096fb000f6c804a0bc410000aaa412c002c080e2d9000d9c803c0818c89001e1c811808050470010d4807eb7a9e000cc080060d002bf8800c2b4730000e0b23c4003c08199cf00065c8004080110b07ce5480420802c87015b7080cc084642d00019880f20854c410000c480060802f81002b4880d022e0d800427458e4007204e54000780895ee1000030802003b330005425200800dc0800c9118f5d0819a08009e323adcc80185928a40024,
  0x8d0df8004e0882489000174803e0800cf7008f6080243999c803100800ed51a69e880ae175f740060080069d052c1480b0a5240400721ba67800362198a40046080946700192083a8080017508001bb0221d100600800445031a10805008068d1021890804e08146e90000f4804608fc665000018801e08004bd1abf2c800e5d12700028080305900156080561bbe84002a08002ab0429a08028252c90000c08b375b00004880d20a9071300000c8042080570700d950807808003053697e08068473d10002e080035503153c80b00801877012cd4811408000a30346ac80f40800f7f18129c80380806155005014811a08002dd01e9208010390fc00060080013318bb80800e05bb7c005218f240001e080071f23517c803c08546fd00003c819494609401a4c74ecc03428e2db800820803ec904fa1c800e25c2580088754cc80014081de870010c0801608df4b300003c802a0801d990698408024,
  0x1e6008021ca29c50006a035d240014082863d0002b482460800a7b023ac880400b31d8007e08002dd25c434836e01a1b000ac0808d370009d88012a06974002a08002cf013ce0803608001f300f4a4803808b899f0000148036146fd80028080c6a900544880720816f1b0000fc801e1136880054cf1080004430a8b80012058f9c009cbd0a1c000402bcbc00920801af30b9650802403af4800340800283036b40809e087464700006480301d5144002e08117310000d8803008bd56b00001880d20836dbb00015c80bc0848f41000424802802484c00727a1b580080080cb870045288102bd1c9402888b321c01740f1b94030617aa10003a08126ef00035480120812491000258800c1d9be000067240a40014025ccc001e01a570001608011fb004fec807246d82000260804e790088248088080aa5d000aa48006,
  0x3a55640032080050b1e40a08006026da4004e08002e30052e88064057ed0000c08012bf0bfbf8804a170a04004c0800025080028110f5cd00306be26c00020f52a800700811407001e18803808015cd000b088060081ac5f000368806a7d8494002a3488100020114e900004025cc800060800581014c0480900ed0cc00360800eb10157b0800c08204890004f8804a1a2924002e074e680024081280b001fe0801e0800a3d00189c8048d6619400200ca2ad5000004801258b5f000841517c8027a0800bcb00171c8006087c5cd000138863e167f5c0066276d600010080236b0092408044080238f0009c8800a080051b02d0e480064d8ab80032080011902fc6c8006503d680034080ad650015c080480800649011c70801808001a50a5600801a081b8a700163c80460800049080041b039241001a081ca21001aa4800a0802c810334c8803605882400180806c5b01ee7c804a,
  0x8002d76665c08058080378d001bf0802a080058f232fbc800e49f3600150080025f014000803a0b5434000e0f2f900012807dac002885baec003e08026b300088080581c4490000e643544009408006bb0030cc8080080015181ca048004080274d0045cc8018080033b0059f480de247ae8000e0800b570e923480400565d400200830305000a3c80284be5ec01444ad54c00e00801cb500796482a40800115dcaf0483500801843001084801c0c8424003039ab24000e7f3298000c080008b031cd0809c14efd8005a9b567c001208001a3012220806608001010371a480d004c62c0038c91f24029a028cd0009408000f10c4458800c08007cf0219308096080607900120c803c080bd41003714800c08024df05432480420802273009750805403fbb8000c0802f41000ed0804a554b8400280988ef100000c80e013a38405a6d3f120002e,
  0x800125080018d0140510012084877f00012480f602144000be01af4c000e08050c9013a188174057bc001d4082d2a5000718802408143c30017b0807608d4321000024803c2a3aec008a13f4e80012094a64002a08001cf0800653011b2100140891f6300002883061e2bf402ac14031400040ff9e4000c16e744001e0801c4f0fa9c8807e08009252c7f54800208046090009e880300816bcd000208801601bf9c004e084d50000e0900f4004c0801183032ba481020800c2500ee08803e805a5c002808001f3028b5480540f50c400d808b11c90000b48050080c941004dbc80b2080211300efd0807208002e301842c8278080013d163174802e533f40016a080013900b7048106080240b0007e0801206d6a4001a08063ef023e4880640800a136b13c080923a05f40006090b42d000050804008001e7039e7080140801345000e6880e4cc746000ac0801fe1005868833e080076d61343c8006,
  0x28c25400780805cd7003a148014080127300a3e4800c3cf76c001e080064900d750803c07faa800dc0800101080010d0664e1028e031f1401c8081e0a900099c8080045c44000c0ccbb4003a0806845000a0880200805a95001ce880ac0da6d0010a08013bb00294481b027793c00ae092780001008000b59263a080d40806b05001e6880a801a97800542b7840004608016a92962d4801e08022bd0067f880380807b550010b8808e0812487000b4c8078dc803c001e08001f70a07408014048cc8001c0e2fe0002008001670829a0802e08077cf00599480500804e0b008704819e0800097080011501fa99020808845800c01229e80018080044f10be288002080322900143c80460800dc71450c8806c32ed4001aa0802ccb0052d483120800c9102299880145c4220001211c84c000408016d901662c803e027d28001e08000c142fb9c803c0816a590000ac801008006650047f480aa,
  0x3244c0003c080e5a5000a78808ebb7a0c004808002a52141dc8050080a229000c8c806c36c8fc006c08019b501e5b480160845a000620ac864002a08184800ac01dc70018e3d9414009608000a708001eb03cba9002a044ef4006a0800869b6bd40803008008f9003d20800c080074b2b55e8800205228c001c01aa54003608007b5dbf4e0800608059bd00972c81260800949031d8880c208008f50025b4800a6a5690001a08043a90058e480222837b80168080034715a21881c20e1c3c02780809e2d003afc80541946fc004c07263c000e06e3f800180804bbf0015f880220816a510001d482220c3ea00078080eb3f0056108038080114500d280803008006ad0470208078080c3170001d0800a0800ac1003864809834d76400761e9f00006626993400260802197005338800c4620b0001c08820fd00004880382dd73800e8100001308000df1ba2d9004e,
  0x800409094fc4806c0802a2f0753948028040f1401dc08030290012f4811e080011b03a62080e40801cc9070728803c0c73e000200261e000300808231000580801204702c001858aefc0028133944006054987c00020826bb700030881020bfe6400040a77cc00140fe054011e080006757b77881100801d951350e8838211d744003e0801613022f4880be05916c00b00800f4f00269c800a08000f101bdf8805408012730012f080bc08016f90240b8807808003e529835880f0080fd0f005488800c06e350002a9e696c023e0800b9b036840804a14ed14003a0800d5504f8a8805402b05000120387e4003202c8e80028596718000603312c002a0ed198005402c430006e04d21c001010a87403de080003d05e21882a2100eac000a08000973ebfe0804a1551dc000a09c488d000018802401ab500038,
  0x3f5f7400965fccc8003a08031b1026d9c807816c8cc005c09c19c001823c9b40142582d98012208001250baf7c803a0801ef70191a08398035dd0016c0d4c2800260c1fac000c0818de70018bc802a0586a000540a5ec8000a02c85c00380816c4f001bac803608021e500086880540e23a000760805e0d001b6c80720801f7507a6d0829c0800e7501e478808a54b30c000a080145900ad70803e04a44c016608001cd008b38804808005270858a880da27e7dc000a08023510d953080900c01b0038c08c648006ca14280001802671000460642cc006808002bd08003c700f095005208003d700cb70800e0347e4002e0810bbf0034088002080b98d002efc8006382eb800160803457084a44800c0801bf7001f8c8050066dfc00700800c5f003c0c803808041e704890482ce0800151080017509d849000c080028701a220819a31bf8c0018,
  0x60cc00026080020ba48f7c8022080349700fb1080b002ab300010088afb5000030804aa280440004025164002a6eb74000ba08accf300003c804a02ebe804e002108804a4080464304439080180437800022080028157360c803607cc50000c41fce8005408000f10f9bd080020af2bc007668c520004208039e501e2f4800e036f80004201a0ec001c080d6bd001a34800cce81f4003805017c00400801a7b0367bc80860800959032e70800c08011c3008098801c085ae8f0000608006080003b08000650a380d00082c74fc001c026304048008050530002f4802a01f36801440800bdd04893080020efa4c003a154ea8002a04482c01bc080246702afb4801a60f4780058068fe801260802b6d0012548026209950000c0a7412d000008800661d6b4000c2c225c00540406fc001208004810059c8802a,
  0x22790006408000838e97e88036080065b0a21748072083be870000a880ea1726d4000605a288001a0800c6d00c64c80040801733000d8c80a2080064976ced8803615cdec00e4d70bd400600801ce1007104818602a40800140801349042af0801008072b3006d508062056bf4003a0403f8003208006c5173914802267d2500042085649500030c803c71ef440032084eeb100023080280815b570001e080c80b6ad0005801e7e000141b91b80024080114708087080ee080a355002b7484f4080238f001784800c080aced009b24802a03c200001e0804bb5027b24807e080b28b00b8d880840812ab7001b40810608039bb00a02c808601a0a80142080385700bc3480020800dcd0017e0805a08002390318c480060801039001be08022b55e7c004207f2a8001e152cf4002c061acc003a080055d04a1f080360801d630008f48090cf1704003e2ea2e80064,
  0x8001331cccf88138100005944ea28807e16be640054b21cac001e08003d124e1a880660818955001f8c853a20f628003e01c23400120875e9b000038801206cb24001c080061100d9148048c4f6bc01564e4aa00030170ac0000868bb10000cc4dc68009a080551b00fabc8014475ef4001808003fb00452c802a0800b57152d68801c0800f43015780801402af2800240802b330117508030080a3fd0028d0800a0bbfec003e080d37500022080420800f2900b37480a81b160400883f723c001a020d28001c2ae43000381e6160011201bad4025408a348d00004c810e474ba801da08002e708003f5012c7500a6058ab800060800313022d94806c08002dd05e11c802a08002a51af7c0807a453e5c035a255878000a184944002607c5e8000c2ca560003a0affec0024080023bae534c800e0803c97002258800c,
  0x8087bb003b988018082711300036880100807ed30036788056080957500051480340577bc00b670bb980082080205110319484280804e1701757c8052080002b08001cd43440100360801e1700b754803608005cb23cc2880180809e51000a38801a6e603c0018b1fdf4002a041bc00022080a745001a34802a204b58000808003c7181c788036080c1030013b4801201af680040080214102e5a880260800a75002854810e08006531a972083e8054cf0006c08017bf0115f8800c08003290638a0801403f938002a07bd940010080076103843c802c08066cd008a1c800601efa000640a6ba8002acac854003010000713d665c81b838bf94006408000c102e73482f6088f6c30000408040414840000608081c7001bb4809808016d900f01480542c4014003c50588c001e08198af000098804e2a03d400a808005db6530ec804608003370390308044082599100087880600bea680100,
  0x87a5b50000a0809408208d9000108805408007b5038910801201b60c00361000011a0e90080060800c6101683c802c080a075003d9c801227cef800460813df9000114800808000fb01fdec805e08000a3037f208074080188f003b3880d00801d99021a38805c02a76000d608085ff003eac8134563444000c0aa9d4001c0800139027a2c804e0800943003de0805a0800e17001194803295aad800340c6ba0001e01f32c01d6080c51d007f7880a00aff6800620800ab570ad1480520800a13054db0801e13e0cc00780802bbd06395481a60cfc5802040808f65003890802208010b107053c8032080756b00051880303b0b48003a048abc005a08006070088e080680800449022570803a08106c00d8082f4eb0000e480ba52ee8800ce13e124034009d073500000c80b008007eb35abfc801e080393d000e008018081068b0002508048080a91b004e4080061ea564001c20a4ec001a,
  0x27b100005c0804d8101e4e880221f1934000e080208903ea38800a5c3364000608001f302d4f8801e08006f7021fe4803e080025fc99af0806608007093fc50c8136891d380002080f40300401c8024080103d287314801e082e95b00037080de094c5eb00001c8082b265f000b62906b4011208000fb01c500800ecad7f40052477540004230b844003e0694c0002a08015252513b480280805db9007f7480900802eeb0ac7dc83901f28f401c401d26c000cad98f4000a08021b3001c3880180300d8002a0800b290014648026994e380190080006d026ad880020800f1700bd4c801815305c014408000250626e4812c01f69c002e6ab6a8001401a26000041355e800360e37b40008052fe40036080020903f2b0802408000b308001b70e4db900526b0ba400c6bcee1800d20804dfb0007bc82b47d467400f6080008b37f34081b0,
  0x1ef36c018e080a8b5000668801208001af0815b480480800373097bbc80040805da9004c8c80120803c43000b588012080138102a594805a7aa7b0002a08e91400245d9e940014080085f02294c800a0805eaf025b788036080194500d8e480140214ac000a0c67b000b60804679004fe480c608016af0b7cb880e8081666d00013880f60754a400260825cfd0005308018084760b000040801e075ed401960700380168080386f00046883cc71b65000f80807fb50002008070020760004e024c3c000608000c10c23288008050c78004e08001bbb1ba5c80368b2560004c0800f0b1987c8801408001df09ef2080040801c55077e38801a1e34e40066085f3c30000b8803c045b6000963df354006a5d0f6000540800af10098b88038afa6380444080132d002f8080c01a0000002e0800fbb00699c8072d77cc0004e44c06401220627a00070,
  0xd2d2fc0092032938002228d0f4001a0800dbd007df0806c080030500d3288040717e2800200804135030de88024da20f000580800c5f189d2081582f2db00078080d9510038c081500800071080012502bd21061006bd0000661000061230484800c08061390005c480140802dc7004a3c801e080268f0008a8802e08008690141cc804408001190545cc802808048a102b104803608013af00f6d8800603c54c0024080007f2859848008a9462c0060030e3c00100802c77048c0c81320800dff010770819811acc0002c080a5110002788006287dac000c8eff1c0016080023992aaf880029e7754004e281408002e028134000e08124ab000b8080a608080ab000684801815549c006208007270085c0801c080762d00055880b408006cd08df60805c08003c70048f88018081fadd000968801eacd0bc0054080049d09287c85ce0801223005088808603ef54008e0800b654730108066,
  0x8012b5020a34800403adc400080264940004080ef6b00039c802608067c1003c5880100805dc100724880140914f55000010801808042190010a08046049e3c000c080017f080067f011485008a0800773759618801208005b3005064802a203bb0002608018130173a4809630c7a80052cd1d54000c08024b5004cd4807801cd1c00140aaabc0012080006102d040804e01aa04001e0800bf502ac8880e8126bb8008c39c58000b20813a17000dd4804e080041b125580801806d41008000801d7b063650801c08171950000a8801e232074006046311c001a080044300d6d880120801e4907828c803408d8c4000c08097b70053c4800608000ef01f8488048475f6800260882dc003c106294005e035b08002a06ecdc001808007e109c024803208709b1000040800c07fcd8001e08001b1011e7c8030736d54006a08018ad00bb988068051f38002e,
  0x808ff9003ec480120397c80012080040901a43c801208009236788a080660802597002db4803e1131f8001208023bf0017848046080b45b0010688066080009508000c12031e5052408028ed0a35a4828c2086a4002008014b700469c802802e494001e01c3b0005602e19c000a08001f700ddd0804808004ff00a6e0809008005ab020dc080440813edd00105880349041d0001a0528140016081b0590007b08050080dae7007c30806a080a585005094800e08167890020e0805a29a904001e081a6090015d0801e01ef4400066f8db80010a8c978001e233ea4005003700c00a04a46b4001815bff4002c080e81b003284803c055c3c003008325ab0000dc802808079c90003fc805c08000bf07f5ec8034225a1400360954900006080222b002244804e0802ff505b908807409032000b884a89000845dd0380704249fa001ce080479900032c8060,
  0x308f6000940512e8000c0800be9001da0800c080769f0019088012080179b00d82480240ec4fc0014084fbc50001b48022080bc330021308014706e380042080149900186480060356680132024bbc000a0d6ec0002a080036d01341c80560801ad70bb7c080ac4e8a180044077320007e080555b00839c8036080410b01724880821f268400a208017b30d5b10801406d268007c02cbb0006808046c700a54082a0080686b009880804e082899100005c84ec080180704b964802808052bb0003cc803c62447400540e45940038035a2c0004119c64003c7b234c00600919bc005408015110c1bfc8014125eac001e0825a870002e0800c06d1f8004c0801c4b194970803c09e868006c0800a39007fe0808408000bf0182b8801208250c000e08025f9000a88807e080022d080027700d83500060801cf300f2f08010080003d0f9c90800e7715540064,
  0x801b3b009700801c041e380026085929100007c8006080d5770002b080600c0df0003a2d159c00380801391001064800402b98c002c08013ff0828dc8028080277f0017dc803c35a204007a09550fb0000108042080124100b414804e0835d00060cc4c9001665db72401a4038c04016e092820009c0fd128032037eec800300d72280066080032903b8c480d608027550086d08078080025f080051b00de61000621a3140044033944004208000fb00e4888010056808003c080a3870048f0808c0c4a7800423b9fd400225522d000381de160005a02cca400300800a81002c3c80360fb7e000a20800d1f043acc804c0800a670c8e748002080016f080020902024100280804e8b037290811a0825d7b0001bc814a0800959006a9881980207180558080065300cdc8802c0a596d9000010800603a7140072316d00001202695c001e,
  0x6ffd40022082e3a300010880b408023bf002190803208003b300a3c4802a080092b00a3e8801c32f940001a186824000404e05400860801cf9032378801258a80400180802f4101849c801e29ced8049608056e7011dcc8006082354500063080780800dbd076740801e23e4c4004a03437000060d1c7401b401c9bc012208000bf062e58800a08375fd0003fc8026080759700434880c0ae41d8007603afbc00380bc3fc004e0813af3000520804c091195f000018800e080554f003254804e11f530002208415c700008480260804f8703de80804c04c0f80038223ec8004c466fe000020801357013994803412f18c0054080b4c1001bfc82a8024d94062258a65800180936cff000018800208081df0050a4801c0800089080010f05badd00300800833542694803c0815aeb000ec4800e080017f2364688022025c2c00240807bef000f6c8014080251300bb648012,
  0x804d410078d08010080006d08000e5024091005408000fb0181f880120800683080069d002b450050080232f003634802e09cff0f00001880420811ed900015c8042080001f19c62080320800e09005ce480229d312800600800f9525a508800e0817e5b000754801023562c002a080c54700175881200800fd3003f488158080c4370005d88582080025f0214548012080091dcf61f0805a0804c79000a24806c08018b90169f480220800e7d005700801ab8d3b4001c08010fd0042b4800608001af012b58803c08001f708003590076b100300797100006cddd9c000e2a1f18008808015430176b8802008c6bc3000028800c362420008e0a3eb4900000c80247c5eac00720806a87006858801e01f5fc001ebdbb20002c1a0c3802200801e4f01a238804808b2d4d000048807e1395fc01da0800bc3010f9884c8080009d08000fb0bdbe90018cb43a80012021084000e669908002e08001b7008ebc802608003c7898a20802a080036d00995c8018,
  0x8004270eebb080f0081ce73000f50801808150f70011c0809a08bb9c0048080125f000e4c802c47be94005a8001d0008808004096cd0e0800c87feb800120800acf69c2c480020800773918e208042082309f000404806008135530013cc832805cf7c0170082b39300008c814e0806221022950815e0804417005f2c80460800cbb0020b88054c1f0e00132080061103e0dc800e08003591b7fa0803408084af002058807a3612ac0046080207d0006d8803c4788c000120801b6b023a3c8012080235900742880021ce3dc001e058fe800360800ae700306480180853d1f000034800c08020510283348040080027702be3c800e04aff803600800295025e28862a20ce0c00180c4623900000480462f5fc800060800089096ce4800e0802395007c7080400849f0003e080203300f8848052dce9f0002a08009ef0330e480e405b674004808007c3003414804a08011a72dc9708006ad1514005a,
  0x7dfd8002e08002ef013b8480060800d018c2350806c492c4800380801f85008f68806404afa0009c082d92f0007088230040a38005408005db002720805e080262908c9dc80060da028000e0800b2d7dd35c8018089e94500001c80dc3bf10c037a0803d370195e08042123b24004c0801c2d005fc4802408020ab09c93c81d408053470028a48192315ab0000c1204c8002608000c10495ac801808eaf7100004480400823a5b0000fc801408149c5000784802e651408000e08005ab01540480161009500044083ba2500051880780801b9d0308088034021930002011d4f0001c0838f170005288068080e915004b888018200ac8002208006f16cf77480da06770000e804a190019a082c1430002a48250080019108002810823ed01cac869f802560865c3500012c800e0802ccf046d00801c080c02f008e988014088b95d000020800c029488000a08034e10072cc8078140f7c001a,
  0x8365230000a88006080009750532c8008080eb61002354801e080314b00a9a080a808094e7009970801c2ece180036668a54007e080c8cf0003f0803c8f82a800060800a997971fc80e6080247d0021e081f208003371b877482562e3fb0007808002dd09132080301a8140003e0b6d64014808008710064a480320dd390018a86cd3c02129eba98000c0800833005c0080121b98a40046072ed00048b15ac0001808003e505be90801a0206b4005e6727200054034ab8003c08007cf84d680801208000350c17dc802c33aabc001c0804c330040448044080066501dc54800408013812259248018080d43b003b6480388a4054005e08001eb17d5a08038080019908006ad00b39100180807af5000a4080a008016cf00240082fc0800259015c8880062c299400044ed6ec002406b37c015808003e5060c74803a0800751304b4881400800a99003ae88168080011b0800191012ef90030,
  0xbc40c400d00800959056f7c80322990c80082080021d184854808408010730015b48008203f14001e08073f30018b0805404f7c80036abdc6c0004057da4005008041ef05416c80067d51d8002839eb6800320800fd100f34c801e080bb2d000ea8803c087cff7000040800c080de6d001388813e08f761300004c83ea0375c8002a08b26db0000448066037598018c0a5fa0023408024dd00b43880281930080008981148003a08022e5012e1c80b60428980016080e9630072fc8018a7b0bc00ea080125301e9a8801e1347fc0030ae9f0c0020080384101078c801c08018490340bc801e080032900598880087f5c980004080052f0034e0807e0218340066080006b08000890551b900981ac128015c080008b10fc708094081c97f000198800c080033d08004eb00f691003608015c517e68c80260804ded0006388024080602f0085f0802a081484003a080025f006a088078,
  0xccfa380030080475d005598801401fcf0009c1782b8001e08005a756339c80a608003df754ef0817a084240700009c81da0801025009888826c8b06300292080003b165594826a0800fa10012d8800204386400182686040012080283100b740800a0202d40002636b380028b9f3b8006c09ac8000300800b5113f92080440803b7b00f99880520800be1010af4800808901c700012480663d1f08006c1d2fc0007008001df0122a0800e081a17d00013c81da08052970273108046234fe4000c080010d00e5748050c996a400460802e9d070bc08108040e900006080045501aff48008b36bdc00660801a3f009e98803a080492b000414845c646ca40312072a3800183ee548005608090b90046dc801608003fd01d3708024894828001419940000f6a9a33c0012080143b006710800a67e03c005008596c50000d4806608055510003108012,
  0x3faec00a408019fd00092c802e02a94800560800b11009de480525856480074095450005408013c3093268802e0800a1f002d8484466b1f80017e2cb224004e083eec300019880620801cf900224c8040098e92d00000c803208020630037c080580803e65002790809e040f9c00220802665005df0808608015cd0140cc80526b12a0002c080a87d002db8801c0871b000800800943009f10803a1f1574000608009f511e4d080e443db980038080007f0f12f880061f4df40094074b5c001a0831c85000130804008018c70044108008080024b0ccce08096081763b00024485aa080411104092082661eb564001808008a5006d34802208000df05e8608008b9c5d000280801a05031b00803210a0cc0052080022302566880201078280076080018d03150c8092057b68002212297c003808123d900439c802a080141b1113e0803a08137d50001bc801e023d90000c,
  0x8000c508001671713d9003c08000df34c5008018204ab0002408019a303bc288066280f14004e01c1a00024b329380006160404003e082100500025081cc08001990347e8801a0235240004bb98cc00e608001eb009b90805804ec000012068dcc000203f688000a0803ebd00495c805008010f32ee1f4807c08346d5000144803c21c66c0006087075d00007880140800683d01380808e080189d060dbc801456f78c0024c36184002a0800c2527e7a0800408002930a9fc8800613e00c00900bd5940218082499700015481ec123fc401200f968c00302c52dc0096080398b0183e88034080077900a9b08260080080510ce70801e044894005a0680800010080033d006660800642a644005a021de0003c080004904f998809e37b214000a0800ed54ab818800c7d9c400018038fd0000808003c712f58080280800c4195253080a2,
  0x3d42800080842a5d000038802e08005cb0030cc80780804043006b7c80366799800084b3995800320800593025094810e82aa28002801a1a8005a0800a8b00972c8068080538302f8cc8004080109300b814801e08003fd00f060801e080174102fe74802409b48400920801a89023fc882aa080002b080003d0550bd05120801db709b8c080a00809c2f008e80800e0830e5100013c80880807b370051cc803e08030fb001408805a0d45cc002a11d350004e0c71bc00782fd61c000c0802ee7098074803a08dbb630000188012083316f0006cc802a0924c0007a1129c40022210e2800183c5f5800a80815e210009d880120808ba300057c80380807d330004fc80be08071f5000a988060080006b080058102992900140cf0d0009606ebf4002a476150006a72d3ec00320815ffb0004288010429738004208002f9005c1c819a06b8000444080005908000951abdd900fc08025d90a79808004,
  0x8000610464b08040082c5630005d080b40804ecd0005b8801415a880012008010fd004e408012080193100143c8004080166f003b7c800e0826621000e18800a05dc84000608028130433f880b00801b37001b5880a009b02800300806f9d000ee880aa077b7c042a080eccf000570806e02afa4003a9c92a000ec0808f2300050882d40803a030290a0800805d070001808008e1090520800625d2e400280802c41010a048002080027703524080160800841487e6c804404b85400100805ffb0014048054080029300ff9c801e08005db00445880ba0d4fdc00606643a4006e037f48043e080030100bb1c81980861ac300002c80d84a5ebc004e0801e2f062f008064080002f0b6e38800c08011fb00336080300aa940006008001df01ad00810a2032fc0028103c5c00061fc110006613dc34009c04e75c0054080457d001494801a0855b9d0001708010732db00024,
  0x1f01400502a590c00220801727009048803c0802197004f808012080017500bc3480140491ec002a0803b1102b4e080161c5ce400da080008b22cf0080a6b87934006e28ad5800ac044e8000c675126c001e08006cdc90af880a20804ed10016bc814a08000b5016da080ae17fb5c0162046ec0000e040544000c0800c8301051480180858cab0002b4801e08006a100aba0802a080246700bbe4820a08114a70001488174080429700079081bc0803d91015b1881b01d9db800b41b0e900016083ed9d0000848006080082300e388801e0f039c000c08111eb004bb4800e0800cfb01886880a604d6ac0096032af000681115600096080092501416480d00800445007b2480621d8210000a080a31f00344480b4081a5f700012c805a0803199003a20803c08001af00d54880b40814323003c00803c0800565069618800e0801073002ccc80d2132448007c0801fb50159308020,
  0x43fe08003001ca98003427eb200066168a2c001a081c7d10008208064273dc80054080009d080010735709100060802501033dec800803068c003403744c006e080575f00037080160807ba1001a4c81f40800b5111bc1c859e0802f7d013ec0802a1533fc001a0810b5f00569880ac0f3a20001808043a9050a9080c605ecbc0008080b6b10063c48016653aa80006080e4d300011480b013b32c00060800071069eb0802a0802d1f0010dc806c02a8b400820808477000b408008038150002808266a70004e0803e055424009a08009c70095d08032114b54009a08062a5009dc880f252fc9c000a71cbe0007208003fb3c273c83120800ddb08554884281912a800400800fd11f282880840a3d40005cb5bdd80024128740004807f210000a080890b004c2c804e080040f020e80806801f070002a0800b23018ae48036081ff6f000070800a,
  0x8001f7041a54810eb7c6f0001a08077050004cc8096021c7000540855d090000b880540807fcd000260800c08001f3039f88804e08024f500bc8c809c1087ac05aa08022001a6abf374006405e614000e080262700a1f08054080009d080016f06e45900640800565041700800c872328001e08271e7000b04803cabb6ac0002094433d0000108010081ed970003f080980370a0003008000e501858080280801a2d15efd08032026684003418c6e4005c3bf1a40046080011901c0e080a8c576f000020805449008c44806445cbac00c008018c70011648116020ed800820800f4f12cef485e40800595004a74813608000f1900420800e088306f00001c800601dd58005408869ff0000b08018057860006008004bd0cc5e0801ea316ec001208001f3841f00804608074b70002dc80200546ec0010880be4001e644bc8002a08012bf005994805a08017e10030f08014,
  0x8016af001a94803e080144d0e51508022305c1c00304bd884007a08001af0baef8801e0803fcd00478c80100800db7028f8c80480804c5500048c805a2865a8007838a22800264eecec0070080230906e9f4800208e858003a080d63100777c800c08039fb00438c8072a03d58000615eacc001e08002931bd9808006080001dbb199480180694bc00321bc7a000d813c9f00094080285b01156880681701f8000c080120d001b2080540804dd7000658800608038470009d480060800ce50046a080582c9370005416c1e80362081027d000524800a2c7690002a02934c0192081895f000ee8854c0802add0599a0802a0302dc0002081a53f0000988058d8466800860814ee500131c803608003770d4aa080040802303092da88014080081500355080061d033c00345ad14c000e01d7a0004c081c187001ba8800c080a795003bd08008080fef5000aa0803a,
  0x801d3500108480c608026ef0c35a8801c08025b1049e3080181fff2000300801999034c80803008000a708002390bd421005014ca80003402ec0800120800bb706732c80322b5d90001c0800281750a6880200644d8015608007bb1803c4853421057400460810631000fa880601bb688003e08189c00126c93c80028086718001e2bd70c00ea080f7bd0018a880180800443014268808408012b3001680807a080675b013ae4804c080057741ca3c8018080465d0003e4800208000c55ccd40801018f420000c084d4970000488008080046301c2c8801c080026b0a41c08006576d5c009c07928400da0800083080038b03945901327c8be400222c2b6000020800dc9062b4c808a080015b2303f8801008022090013c8801808092c30008b88002080101f008b4c801808003d72092dc804c0800a7500f8ac803c056004003c0805d650008348054239e44007208101bd000270834a08003f502713c8328,
  0x80107909ce60801c0602e8002c36a550001c0812bd50002e8801e02546400440800ad900481c801608442850000d88008080008b08000b30e643900460ab66c001808039bf00708c80120800a13162dc8803008022ed0f26e880500800443005488802808000b50e2d88814c0800bb70051d081de16d3ac042608000a36feb38816e080152b000e04803c0c1b5400420803c29002070805008010a345d930800408012970122888020084e9c70000c8800a0803121042e648066126c48006208ddfa1000014801604c0080014083c3470000d0802a08009c70055c4802405dc1400340800ae721db24803c080332f0265ec8026080394d001018801ea819ac0066081458b002740801642f7bc000e0690680190080078b03ade8800ed4b1cc01980816a1b00058c82b208002a1008368816c080e81b0063908176039f7400be0800be998eb48804a0800bdd0202fc801608041cb009c488038024658001202c24c0060,
  0x8086c3006be8801808005cf132ee8800208004b101ad4c803608047bf031c588010047fb8001208337df000264801a0801ebb0082108088163140000c0851cb9000228802a081172f0001d4801e08177010022f8809c08036ad000d2080f202f26c01ba039b2803ce384ee4000405cfdc01b60802ec10009d8815602bf44001a0afdf8000a0805a1300303c80180806a9300e1cc80061af448002a021e1c002c26b8d4008a0a8f9d9000008805808002ef2701c8803e14fc74000c080f4db0012948018047cb4000c4355bc001608000ef08003f10250b1002031b1d000cc0827e5300017880181fbcc800520458f4007208ae6ef0000c0827640aa540092b6f1b0014a18e68c021008159130022fc82c405f12c0012083ed470005b080d20800cf100197c802809afb2700000c800c0800b1100288cc04a01e0d000461cbedc005a08005cb0047108008,
  0x800b47059cc48026080013d08001a301bd89003c08001370108e08012958ae400fc09af21900001c8006080089b1aa8f8812401d5b00018080002b136680804242039c000e08013f9362d2080180ad270005208001a3100cd48270166fbc022402014c00520801c4500d440801408001df0b8688831203497c00ee0801393000eb880381cb908004e454744000a56f2380006085614000e2633f000480803bb90034c080060626ec0090206914007c08010250312fc80480801dd700396c803e42d87000580801381008ca08068080221b000a30802e38d98400360953b65000018801e08003adc5ffdc8062891dd8001208819d10000648040083898100018c800e080602300dc18804c1009b0028445c08805340806217000a00816202e49c00241cc30c001c03023400382f3584006a080b855002058805c0801e3d026740804c080281b0007c88060,
  0x800b510035ac80440802bcd0244fc80100800727a534a4805402c4e4001e080501b01fa7080240801edd0ac4e882340801c1301e4e081be0e56ac001e0800f53010dc88006080461300e8e4803cd5ff340072059bc0005e048cfc033808002c508004930177d500640c7ecc004e023eb000144bf11800c609055dd00001c807c081c79f0001ec8066147a380012080013353a4d48026080013731896880a208169ff0001b4801208004cf007ee0800a82c9a4003c0800833007134802a08000d31b660080380a0270000c080005902b7c880480e192800281140480014081a2c1000350805a2726a400c420a4d402941d19540368080097100409c80520808f3f000dc8808003185800120841b7b00010c800408059db023ff480240803509000b4c8060392f1c0024080ab0d0051cc81e01e89940090081b98f00008480e0080612d0028f4800a20000079e2b78c00e93baec0034,
  0xc6feac00026061e80018056308004c08000ad43cb00804e09bbbc00389a0cc4004202873001080807ef100e32080d80837b07000190804e06e5940084080107900c9a4804601ab80002006104000129eb024016c66f18c0036081392d002a78801808012df0019388014080044f01258080060522340034080050b2b668c80207cb4cc003008ec52b000014803a0e92f8013a3996a405940802fa506296c80188846e4001c0986dc0008080006d08000a30464ed000a0801d21000e10803008003f515e490801a2a7c94005a08006ad0389a8802e47ea64021e08088eb002dd0815a0800515049d1c801e0800427099300802a080496d003084800c7cb8940012080006b080010d1ccd7100140805fe3000cf8803c068470001209b17400ba08618f10000f8802208038330199bc802008032cb01ac848022080154900f5d0803047acf0002608004550076ac8154,
  0x80f65300290480d21c25a000120e9e2c007e1a6dc00270083b26700006081621753bc00200800611007004805e153a20000c08000491b6a98810e0473c4000e0d567000280800269058500801a34f6ac001e1260b0001c08ba3fd00001882c608019b1022afc80820800595060b88800c0806ae70013b0801e9cca5c0050080037700e95c80a201d450001c20a19800080813969000428809008003d100eac8802a08025cf002d94807608000d30391c8808c0803c3501c5d080c672955c00a2080004f5e670080300d62e001660845fe90000cc822a16bc8000420fd0040018025324002e0328b0001e02dedc006688c368001243f20c000630f918002c080094f0023e08036d1875400582fe374023a0800f0d19659083680808365002380805279f614009024bafc005c6f043c00128de9e0000a,
  0x800c25001d9c801e080033b08005f3006b3101ec0820dc100054880640eacf001ca08026350226b4808a0239480144256640004c059e680018080113902a9a8807e0802c0f000684807408cab8300002c802e0857f61000078800ed23604004c08001253026f4800208006f100808081781527900038172ea000420715ac0082084961900007880cc07aa00009c08043370007f8805c0805d65005ed08156080244100155c82ec03e4fc002a08001510f05b880420800b9b023c94802a08006f705aba0803c0799680038080d42f002158802408000e337f1b0803a0848c05000444801e08005cb41b08080a20804283001a4c80260474b001140c8858002a08007d30388c4803a0800191048000803e080010d08006c50187cd01ce09def801c808004c7190fe880700b1eb80030080690d0005b88032080fde5005d8c800604ad28000a0bf034009067e9e4009011274c005608221e30002988052,
  0x8213c50000d480060802a9701b5f8812603afb400645704d4000808007e12f5fac805211bf5001501c8f900002080eb31000964802a336a88002407f0300004027dc800780801ab903871880e044e6b8025c0800c2f01f800803e08008a51047c48024380914000ccfc4cc001601acb8003ca1718000f8023bf0011e9013ec03660800d8b001308804a081e71b0002d480060308f8002202352c001e6e17080044504ce0007208006d904f8a4808808003050594fc810207a0880018086e1f10000d8804479abd00090080003b080006d27a691000a216c8403301f0f2c005c08b0e4001608023a70017588036071f7c000e10d2d0002468c4f8001e0833ba100032c801808088a5001f948096062ab000122cdddc002208003fd8bfae8800808004eb014a6880120806a0700b1bc806c0238c40048,
  0x800e870178b08114086822d00004881880f33680318080013d02c24880be082ee2b00032480140800dc7013ec480b4080229d01988c802a0800745049588805808053ef00b23880603636d8001402cb1000040652f8002685d3240046ceadb0001408012cd001568809408021c70040e0818811701000821d9d5400c808023ef003d7c810c01a39400b6081d2ff0002f8806c08005a7004ee0808820019002a8086abf50000408196080727700047481260805b790003188014cf7760001c0800b2d003738801a08039a700088c801611c9e8008407e60000025a7e4c001e0802f1100bb40803a080285b00081c805608077d5000520805a080283d00c22c800a18e71800544fd190008a080013d53cc948002145d3800a6080009702d90c808c080c739000b8480c4080536300c63c82f46aa61c000c0803277000774801a03093800485d4558003408001612acf00803e,
  0xa614980024041f8000400803f3700c0008008080065b009bf0805e080bfa1005acc80542ad9bc017c0806673000fac811805df3c000e09f018d000008810664b1d402601560f40016080370001e0b9ff4000e09e3b11000008809c03bb400030080013300d4e080060cb383f0000048034080150b018bdc8020080136d0a16cc80344d7f54004e08004690326e880440801cf31ade208016080085f00fd8c80b408c0ffb00002480260436c0033408003c700dbd88156080327b00537c80264a4020003c08001f70304a8801c081fef700039080e005c29000b208005f3a0bcfc82e28a7518001a0801f51015a4c803c08007375a1564801808440590004fc80040779f4003808008e1a75004805a0800283006bc0800a0a73f4004ac50ea800460800aed0e655c8020080277300278c8196080010d60c66080680ea430002820868000140803901020708802208024170573548072,
  0x1f7bc01b0ce7f1401bc08d71c00280807e05003a4480540801ca300134480a808882d300012c801e0800d851a94d8800c8ae340001e51b16c0042576f000024084e19d0003a881043a3610018008004bd0031d08010202ad000060802027005ab48036080933b00028880120ac02c000c08006f10e5b6c805411b44c00181560cc00140800af34783248030081576d0001f4803a0814d71000f18807ed08ce4011cb8ea64008e080503f000ac88012080035b00adc48078dc6e2400720802b3d00eac0802408021e90cbce8801e0284340018022f2c000c0800bcb002b2c809c0555b4000208157e5000a488084138070007808000c108001bb28dbc1004608006cd1165a480560800053080006102ef19408e08082d50007a4805008708fd00016c8048080125f0018bc80420802b4b0cf0588070070308002009fb480040439fc803745d929000160842557000084809e,
  0x8f5c2900003080088558e000180800acf354550800a027e9400260387b0005a0ca1cc003a08000d3021048836818b8b8004e08073bd0099d4801e09cf40000c08002ef0980988016080ed79000324803c08023f90031a480620eaa400006080065b02f69c800c042004005e08000c5080058102fd6100189121b0005008448f10000d08034080006108001751566490054130980007e01d934002c080810d000b4481e605ea6002b210000490686b4809a0762a8003611c01c007e4c33e0000e02a82c007c080007f03738c8014080280d0506fc80642fb35c0056080024b080037300c79100ae111b8c00e21f3a70000c3199f8005a080affd0006cc802a4392f0004e080025f22d01c802c0af16c0076081c8050001b0804408003d7016418801e080052f00669480a016eaa4003c0930bfd00003c802a04a640001e08021dd0b802c808c080232701853c821c,
  0x80010d0197948036263448000e07df2400482c8094000c082255f00007480460844ad1000378800608008150821ac80d40830e8300006480a20801c13014f3080be04425c027c08018fd0e98ec8068080151f004c0c83ae08170530009d080a809052f30000208318080321d0026b08018080524b000740804608000a70154a4800c080017f0ad5d48018082f429000054800e7c8d7000045fcad8001408001611d5220800608145030029ec80100800f4d0025a4800808000c502764c801c080c697000fb4807808ec2df00003c800c08001af08001b10c5d0d00d80801d99014784800e06924800100834d6f0002b8808477d990008a08009fd00d71c81ce183a80007a01c1b40006080244304388080060801ab10253f4803a4a4900002aad5044003c080156500b64c812605a0d801e6164f34001e083e60b0002a0837e08008db03cffc80de0800aed0019c880080b789800960800d8506152c805a1e87380004,
  0x57f3c00420ecc58001808012b94082b880380800137216988801c024660002409035cd000018809608000c5080020b0281ad014a080016100f7988360080178d025d588498035b98001a081710d0011a480460804c8d0099d88008080dc9d001628803a08001b700882c8018036ad40072031b90003816af20002e0800fef2edd6c8002080136900c0408060161500002a0e3d140012271a9800420671e4004201b080005a0800335034e7c804839a6dc00a2080650b00df5880360800607056224800c03d8c40016089fc070000488008080035b025468800408060d9025bf080540804d95000b58802408532010000c080261a4e0c001c080079d017dcc804e0b7ea001ee6890ec01d80241d4015e411278038a0800b51001c0c80720a62a0002208afc1f000024802a02b09800441c2ec000880b96d00030080c59f007bf0801e0811f8d00089480a8,
  0x5efa40008d5815c005a0800a932ebfb08046bb1244003e08001cf1bdc88800608053f5020ef4800c080298f01379c8052080cbd7000900803205c3e400240800f6b0024a48096bc6ee80012177a7c00542b9ce40066818e30000a0802501008acc803c080820700471c805608b0bcd000028800c096a40001646cac40008080101f06be84804c0202bc001a080067f002cc8804e030134006c06bb340030090fe4300002c806a0800aab026a308006b604540014080003b08000fb07f06d414eb0c64000740800da31c1768815c0803fe9000520811a080044900b0a481d4833bc4000a9b1ff00042080199719af04801e08004cf53835080c608010f300807c817c0814c6300029c80f6072500006a08053e9003594800608008ef8a282080082839100018081386b002ba0800a0801c190019a480b605566000100800b11511bc080488a2f70005609bfe40064,
  0xcdb3e80010080024b39e5c882720b26c4008203b4c0002c080029529b748802408003cb00c9e080300801271001b4080b451ebd800520b601c00a40e813c0136074e80000e1111b4000409a2d3900000c8012329cb8000c080121d001b608048080002f05d15080080800d2d6ff580812a023ab400a2080099b0225a8809e0802653070a4480f00646540064128964014c08012b900145485e2080028301f538800408010a5002220802a08007db0023c480140801bd103b8cc8018080ce6500025480520c2010003c03775800020f2254000a0465c0000c08002d708003d10055f90050081a3b100024880100800377010d88805c4b2330002e0224c400200802ba500977c805a03ade000708e8300013221be44001a3c644800dc24bc70017a086518300006c808a08a8b8041a036f9c01e0080028d22f2548026458df8006a,
  0xc14ec000a03b9d00042117e7c002054829c007c53af6c00362e3728003c08002870183908006197f7c00321416e000221c779c01264c9470017006f590039002c8900186080274d0ae6bc802e0800337079008803808000e9080010f0e3909004c048c60001e0a94ac001e0276780008045ef800f408004bd025e308038080009d159b8080b4081f80d000268802e08009596fd91480420800209061698805a4485540012972060003c08011591fa9588002092e74f0000148058080a6f10037448038080518f000f7c81b6080018503ef38826aced704001e083886d000578805e4e7e6c00725083f8012c0800655011070804852c74001b0083c7510004e0800c083ac9d000198800808032cb003148806601f1fc004c0ac83c00261f9868007c085d169000150816808002ab1440c0827e080103907ab8480c61b10880078,
  0x362c0008e080055d029ff48008080164f0026e480b808015370e763c80a82ac3e401400803c1f00044c80300f1f640028080084191005c80020803b9b0024e080300800d870310c080640eb27800b6046d5c01727deb78002c06b330006a29acfc00b60800a39008b90804603efac011610443800a0080f521002f58812c080026b080028d0288c102be0801fb50ef7b48002080023b080025702fcc10006080092b0056cc8018083f337000274805e080474b029aa8803c083b8db000450800219d2dc00ae34baf0011e08065a5000474802c0391e4003a0800d3d03fc18803208000b5070de4802e08225770004f88068080644f000238800a01c5b400125e4160000876dc30042a080148d191844803283282800221a5ac4002a080004934b84081020850dc700027c800208004250381f880300800151020078803c0432e001560800a9300751c80a2080b11d00b2d08138951400013e,
  0x7ce4bc001e08500ad0000788044386ab000f40805f7700be388008ba7b3800180804c0f00527880060801c2d01a5548028089f1c007208e65f1000018805408139eb000240810a0815af1001ec482ee3bd010008808004cf025440800808006d9029b10800a080427d0043ec8072a44be8001e7f4ed4001a0800aed02dcc88064080642100360080d2081553f00105c80360958333000030800208048b9022abc803a1e694800f80803ae1001888806406b1c000bc0802f410163b88006039afc005e08005d50cd380803c2f3da8007e4fbccc004e080d3c9004410803c0800065024a08802a083eddd00024c802c080029302447c80fc080f42100463c800c33404c012408cbd403c608051a70142f881ac0803be10347f0802808000ef080035f03ec41000608035c300339c800e2c0c08000408003373bf850800233f8e4007c02bbe4000608001f7009ac8801a080316d02605c800a0290400080,
  0x8000b50462d88144087e97900003082a00800e9b008610809808001eb66566081ae048dec021e08001b700b9d880b2080f773000144804e08006850261d8806c8d4770005419c3980014061360006408506650000a880020801ca31077ec801c04a0f4001a2360080052044b7400201efe6c0012080018d080082300afa1003c0536d8009603631c0120082332d00021481c6198d5000b608010bb0525c4815a0249f0001e08ae0f70000b4802c0802d1d02b48c80aec1ef2000540499b8005a5e2f14014a0a477000e204001400aa0800373282de8808804027800a80800241179358802401cb90003234576c005e05af30006c08003a9016968800e080107b00218c8006769a300046080344507fbfc80720288600038080249b03a1b0805407b32800427e16840234081048d0001dc80420800713006dd8824435f9d0001e,
  0x53898c002a3fe3b8010e081828900020480b6b3d340013ebc1fac043642de4800c00808eaf000a988020022f58003c9c9760003a0905340014080561700030480823aff800038080a6f7001a308028080115f3a38c08060080085106f600807206d29c0006080013d0e0730800e08009f503a244800403477c00260800f4726ce6080e47ae28800060f834400040808f53001f14808c08016690f9f34802204ed0800083b8468005e083fce900017480c80800b57006ca481021a97e80228019e28024057488802460802f2702b474813808003770127f480060bf1d0004802f6e00016542de4002408012fd00747c803608004d50f0fc0803c0800acf008f288056118ce4000aa219f800661227cc005c0801e6d01d5b48022080187d2762408006830dfc003c083e4ad00005480368e0fb0008c0802be7005a688010,
  0x3cede0004e02dd1c00f60824faf000598804048cd38000c08016ed1f3e0080180ae270002c08796800343317d000120800b1b001f14807ec842d000b0080090708d67080f005791001fe06fe6c0018080170f01922c8088029f6400420800fb50845d08012080043f3773f4800604b0c0001e08037f7024924801e08014710a4478803c038250001e0806227000e64802404a1b4001819290c0056080001f08002b3077dd100f432ff88004229ce44002a11e4100038080040f080074f0061c100160801bc510944c8036151128017c44a5f002bc570708003608001a301e1bc800e080004f24a91080520889983000024800e08001612a37f0804008c66a70000308050080043f00c47081ce0800ad9002f5c80640800f59294d74817608005db017780800c0801e17002af880944071c000e607ab940018154a24005808006f70193d4802a080006734c2c08012,
  0x85d751000140800a0e298c0078081aa670000b4801e080002f057a8080540bda98001a082c94003c06232c005a084f9010000c8825604d4fc06e6080018d08b7008010080001f2077e0802652ac6c0048671164000a074e50002003a5b0000608079cd004c4c805e0807b3700dc088008080010f014708807cab7320004a07d354002e08074e100057080122b455c003024fb94000c080823101173c806208008e9005e10805208066d1011ff480080800b990472ac80ac07da9c00240fceac002c080489b0016ac801208046d5001040803c0800a9f1d8fa8803c0a1ef000400801669001e90800808011ab0070c08060023f80005e1a0bd4014c5cf1a4025e08001cf0d2230802267cb0c01e80805dd30072a483b20802da107246880205da0e8003c08002e3460b40801808031910065b0802e0e6d84000c0803a670009e4803008011c3003da4800e,
  0x814d730006ac805802592c000208009a3009cc880300801db3002e18805203aa4c03680aa15c01980c476c00121c4cb00004715c680024116340004e0804679023b14805a023d30006017dcf0001a08000fb08002cf0bc6ed001e0800137049ac0803c075238000c08066c5007f10801673e1bc00360802ce100691880186a6ea8005c08cb29d00007080040258a800540801279001200800208278db0000ac8046219ff005222428ec03600823c6b0000fc8026080006b0800083023321005a2df35c008e0800b231e423080064dd44400500802ff5082ffc80be1dc7a80068080157d027cf8805825e2e8000e30aa9c000a080047f00346880140800445005f908030280270000a0801a7b01620c803802156c0018061984001008352ab00018c803608009a903c5d0807a0800101045d0480042e3d64003808010fd0bf0bc801e2aebe80024,
  0x259e74043e68f560004008001d301e0608012082e89500006c806c08000472a29ac801e201408003c080009d08002f9033db101107cef10001008044230081f080185dea00007408011a10017d88042036c740024080501d001054801608005290035a0803e08050e30032cc807c5b176c003c0808ed3000e9480c22e751000848dcba8004608759401440804c3300611480d801dfdc0072080011926a600803808026530497b08012080a1ad002014802a080700f0002488072316edc00d608dc49f000018820019b86800ea080ae8b00378482680c807c0044084768d00004c800c0c1a6b50000048018080c047000194804008024d9001f448078080018d0ee284803002c934007a080e17f003830806a0244bc0050080753b001d8c80ca08001a3016698801e08001f7b55f54803e08002bd038bf0800a55083c001e082d2870000c08050080016f71cb60814808000831f8ab082ba0800e8700140c8018,
  0x279b7400040800a2136486c803c095453b00000c8050080062b00262c80289f71f400b0025364000c59fef40028080016100f2ac8074080e6b700011c800a0812ed7000a98800e578414001208023d500453880340223b000507122b0001c022f38003e146b7c000a0800233c6166880740564e000cc32fcd8010208005d1a49b9c80525f016000d40802d9d075ed8806060f74801862c2dec006408638ff00003c85720800bb9012bc0806a02c0c40008080327b002144801008016db0afc5c801808008a56a7ea4802a0815e39000258804e651dd400aac010880022522ce400140814a470004cc800a080337f00d2a8801e08017e10d87148026080124703f5c08012d700bc00101097ac006040473c005c1f81e400d8080e4f50007cc8028080098534005c802a4c01d00012ae75fc024e0580d000900800841033430811a,
  0x7812940078026164000a0801f1b00298880801808a800341676100012057fe4002c265f6c004619df28010a15fe8c07a20800f170018f080565bf75c0034923bec0006024b70002a08007bb10a3c4800e0714a0005a5c8b740006081cce5001ae0800408000d30800445050359001202c9f40020541a5c001e08000ad01b598809a0429cc001e5487480048084b9e9000258805a06cf8400840a1c7c005a08000970ef5c8800608009eb47a204800205fac8000c3b7620002402b0a8004812c118001c026d30001a42ceb40004055be4001489d37c0004058794006203ff2000342dbf88005c080194902b880805a037784000a5e471801d6077edc01f010a1e4040804692c0098080701f0018dc8042020ff8007c10000ad06f8708092,
  0x801a8700201c806c07857c002c7e5fec009c0804705014c8482ee925780002408043370019b8806a080006704fd94808608c41b3000058805a2d570400948f6094007a08018d7131468802e08026c30015cc8078540ccc004401e484006a080561700072080c8250eb0011e29223c0096080033d0a4628804e08220e500006c80380800e21213704801c08365b30000e480da03da90005e2f3c7c002c03b83c00d608000130cac50808a08016ed020ea4809608019ab00393082be211104001a08eeacb000040802a0800b15014884803a080038b0e43488002080114711060c8018080529d009b5c80300801b91174f04804e0802e9d00093880760800199a6b9e480b634481002560800449132e04809008739b7000084801e0e7ca8003e080293f07d68c8006cc6820001e114b6c000c0800c3101ad1c80340800bc321810c8014115bc4006a1226b8002c08003ad1eca70808a,
  0x805d0501c91c80cc04588400a075a77c028a0c2ea800060800ffb00814c806408001f70ab9b4804408036bb001e7c80fa7e26b8032c023000002a082abe90000c481140e990c002e080064d0083e8804208a21a900003c80120800265d75f8080500800e1d2d36e0805a67240c0046083be4900012080ea2f936400022873d8007c0800191087bd0804a031e94001608031ff091bf0804e0f06b4034a750f20000a08004c7009ad4800e080128f005bd0800408018df0f556880140801dd7005a808028020eb0000608002b301fb24801a080008b06e39080ba0807fcd00d354804008021f10db5dc837e0802665091e00818008047510009008032081e14300025c800a0e7d08005a18579c001424b5fc002a5a08a8003011cfc8005a05bd5c00125f492000040800a7b99ab188074080022306d3d080b80808819003240803c2bcc38000e08009fd0027048034,
  0x800329009cc08018579ab0001a42eb9c006a08003fd080042700cbe900660808119005de480620d6678008272324c000ea31d68000605521c000a0a2af8000e0802f75004f54807c08016b5022cd4800208004b10047e080be916374003c0800347129e04800e0c8ad000040805b67001ff88024a82c40001a0800fd301ff04808e5d2a9000380599800064d40b08018c0283e0006c2d05b80654141060003008000df4248c0809e080f82100010c8052505320002608137510007c4802e8cb3080008080795d0016d8804832f8a80006218d4c006c1eb68400360e55f8002a0801b651a9144807e0804553001298800c08039af001060801008001f3b1fcc080140ef9180006070a84001c0f183c000810ae64008233f540000809a24a7000010809a0abaec00380800b5100221c80dc5a366c0020,
  0x8c13f7000030803608001f70b988c812603bc280026a4293c003408014cb0035f480b60801df9000ec88012d7c9fc000a080c1e1001c80801a08016e107979c802a3c0de800a82802b800160810f61004fec818e082330b0001a08034062a48007a6de13c0006b25f88003603ed44013e0802221008930821c700328036408024dd017c7080241856e800083e26b80024913f90000a04047c0066082050003c08000830334c88054962070012c05cb08001408011e7002050804608034370197f4802c07c3fc002248b0b80008080169f04517880229f79ec009693e3e800d8080120d18a308803c080005327b820802c080944500b73880180aa5d800a0043608002a4dc31c0044089add700007c801608846730000f0802a080143b0a7a9c802008297cd0002a483660800b2903247080241a8c1800d26777bc0022,
  0x326380036080b26d00522480660803b59001f40805a0800e95007f94801c04c50c0180060894018808a1aeb0000ec82da5657100024080356502d618801e038b44005408001af0800313015985008a080422f040e908008513740003c0800241023cf881a4043300019810ca90002819d580001e1862f4001e085ff8000e080fc2900541c801056c94c00240377640012080015d33ea608050080031d222ec080a0080363b007980802408adb0300004880060801a51009bc480320800137080044f0271190030080833f0001d880b412c20000b44ad488005208032a7007b6c80f02eb27c007208041cb007a10803806b840008202a0cc0006befb9000a4220168002413aba000665b77d4043024abb400c608000350a1508803e080aa710012c4804c08001eb05085c802c08000bf01961c80581c1a3c0078080042706fd5c80060800a3904eb708060,
  0x802beb00fa28803c080001f08000ad4b60e10046081d25d0000b4806206ab50001008573970000308006537a8c0084050c340032080102b013508801605f094004a525098001008010e7019278801a094cc9500001480b2080177702d840811008030a309916080361d4fa400d008025bd00599480bc1bb4bc03ea08c540d000038801e088ae400160d87e00092c29e9401bc02690c000408089270021e4803c0d46f40018080064100267c806202c83000de080103d0bb72c811808004e10800551005f7d001208032b7007bc0800e028cc4005a08070e500559080bea9119c001e08140fb000828801a11c5c4001891785400104e8e8c0048080048b009e4c80020806ac9002b6080581b8130009e08032990024a4800a08000c501842080ae0800cbb055bb480a82e4a5401a62d89180036080062b0be454811202770800e4b977b0000208027370007cc802a,
  0x58505c001c080009d0197dc8092080080f0122a880b20805f5701cdc4800cbfd2dc003c0800e590013148018a18c8c0084080249b00c06c807a01bcf8000c0801807001c00802e55ff140068135734003ab555a0005ccac9a80024067160000c080101f03f2f880060800223023a048024082529b00056c801e452dc803d0049728009e222f340022080028d20b7588008111a48003a080136900b55c837a08ec4a3000020828c080ce0b000618804e527424000219ff78000408002650800359009121006e4b745c001216cd60002e08010930013a480020d7500003c39bb880016080030502af54800608087470003308002098df8b000014800c0800fbb031084801608039ef03019880f6080ed370005dc8018054054004208001eb035fe880260af8bc0114080206502857c815c57de2c040208011d7002848812408079ab019f5082640800b99003cd88008,
  0x5ddfc0046080296f022cc880500805b87000278809a080b17300332485f608121f70000f88004023580001a080061138bf4c8030080032900838480288be54c0032029fa8005a0800eed002384803a0fc210000c0800107080015d010909005a03308400740805363027dfc804c08000b508001f7067b3d00120800199098a6080480800511206f10803603a8b4008c08004c7012e24804605310000200800e8f06bbc0816808001014104108070050b50004e08009850068c4802c09514c003c026bdc001c1b249c00c0080010107ceb480242d8214001e481728004a0806bef00550c80420806fcd00b09080360801b6b000e8c800608007cf00d95880120ac19c0042080010f080031d02885100e40800d8d0024288094056040005a15014400cc6c0c2402041836fc002608005cf0aa7e08064059748004808007ed00421880b4080006108003b9033ae1046a0bb2ec001808052ff00052c8024,
  0x4ac1c0032245d400034080050980c9e8800e080931900082480540804b490065e481b406c9b4015833d0dc044a080bcb9007c88829e0d74240002857a38006004e2f800049389a000380806943000490804c2ec9c800f00800047080021d20d1f9001805413800180474a8005c0800071b16e20800a11399400300265a4001208001070895088068090988001e08005811b9bb48022083e38003c38b380007a0896cd90000dc80fa08000a7046668809801db180064080366102892080e663b5cc01000884e930000fc84f20800d210252f080ba08004c101f0a4803c0804c55019884800c082a6d100054c80380814a3500284c8006081912d001d9080180801145094dc080640a7ad8001e083297b000084805cd37944001211056000360800f17001864803c0b1f2c006c057544003a0f7590002408060790002e880240800071091aa08266,
  0x2e70d400400805a0d0070d4804e567600003c08001c108001eb097db90044433f000004080f7f1005418801a0803bd1013bdc800a03c4b0005a08007790028148068d6e1e400220802ce300c0788042080289f024e4c803c652284001829d504005608008e100a3f080780802dc500c520802408091f9002af880369d750c0090087af4001808020770471f4801e6f7120003aa5fe4c0012080b2ff0002e880142d48200046080103f039a7486b408082850051fc81aa080107b000e888018080161b00b178804a08001a5013fe4807c2f0004001a08013ff0084b88048060dd80030081ba87001be8802801fa28002c08000f10123508016080032b0106d4803008011ef08c13c8008080281309b6a480ae05a0b8004e0800977002824804c338a0c00201097440046312018000808019b10079488034081bbf9000d20802608013f902147c804c024bc40012080159b009fa8805a,
  0x8003fd025e5080720800829065b7c81060812bd10002a0803608009ef56c24480d802679c005008004254d3abc808808049ab002bd4805008002d700e54c812c0f9c7c005208046c90481f880ba080092f00ec94839208003772d66e084380994f00046137c64003e01d9a800286c91c800120800bdd004a7c80600800cfb379b9c80240e5af400326c70e8001c033c30001aac859c003c08003971fe7b480c40802f0500612c804a3a03e800460800449028314805009763400042760e4006e176c4800161523ac00322d63f800a6081c8df0000b480a888299c00360800059032ee0803c0841b9100019880b008002c503ad48816c0800ef90543f0801a08005fb00b83c808e0389a00020087c0430000208010080133722f800800c0800761c9cc78806e1f609400cc080673f000ff48244022f4403ec02122c0082d27950001a01d2b40060,
  0x532c0000d208032e900164c815a0806e8900367882a008001612d8a4880960800713003084800208045ef0163a8800608004bd002ffc8006490ea00004816048003c2398e00018084d617000150807a01a1d4003c0800e9500171480640800b5700501c80420800b6f02df7880aa14e3e4003a08059210009f0801a08010af00cc34806c041b24001e048128001c0ee11000080243a00046d0e90c005a080021d90d7a080b022afc0012c020bb80178080007f08000b30433c900aa0801feb0b9dac821652dcd8010c080ae8b000a20801a08005272471cc806409c4bc001e0802821006a3880960800d2101968c81100800871007a4482aa0807d9f0029e88012080032903797480120690c0005080ada0002a029d4c003608002ef0800751006161003004db00001cd504f800122aec940042062220001408001e701b17880040c54300042084a98f0002c4800e,
  0x8ba698002e0802479000edc80060807d750001e08036080009d0803c480600800679016b8480329bce9001da080364d02351c80a0083c4bb0001d480082df3dc001c080134f121e84802c0803c0100195480fa024348005408002770068a0807a10ff7c02642dbd2c028602f26800060f036c002c08037f701cd8c8016080553d000348808a08134bf0000e480320880a5f0000d080400800be947fcd0801e530ff400d436751c01963b6dc000bc080076d0095088024ab7d00004c08022db001c98807a080095f2842248028080e1cb00048c8030100000d0800067693ad5000808010fd00be1c800a0802ba50007e081e60261e4000808d92c006c2b811c003c0801565073ce480300801aad0cda6c82fa080bcab002120800a08f894100003c80f009cfcc008a080388f005c2880060800ddb0e2b3c808015bec4004e10d33000ac080016f278748803e0803cdf00584c80128e5d48003c,
  0x8040a3001a8c8004082cecd00039c805a080044500a4a080121e28140008088aed700005c8052028ed800320b71c4009a027db000540888bf1000138812ec5e61c001608043c7007d40800c0ff378001eb71104002408253b500012c807808210b50001a4802c0800d8b011da48018955dfc00c401afdc0032393bc0004008073030039c080140d72d800424aeb1404c208170db0001f080662804cc002205a30000f0235da0000c084e23f000078802c0297b0004608007e10c43d4802c3d0e5c001e08039a100be3080160807217009e34813a0802753001b7080a0080009708b170809e0800a9f0447d481fc0865ec002608004c70672b0804801c520004e16354c001608001370b49d8800c0802519045cc08050027460006089a560002e969714001e08bbebb00001880ba65f07c00300800af30089dc81be080202901e3088018,
  0x80042d08004eb0070bd0044617b0c000608083e7000250804c080ec5d00304884220b8f5ab00000480ac080001d08002771003ed001827b3c40074080254f001e14801e080038f080044500ec69000a08032b30209048012a7a1b0002408014e713bd38801240db74000c02495400620800097080080f023fa9000c0e1950000a0800a130cd86c80380801d7d00d03480dc080078b01791c800e0816b0d0007b880460262d400560344e0009a099794100000c801e08168c10007b0801a08006f10077ec801c080028d1773e48038060bb4000a4527000050023ae00064547f380006080040f0e363480260800e8704ce40802a08077f9001cfc82cadb365800460802b3f00f084855e0b3070003c0313c8007a32b66c001e08004810031d8800a080017508003c7037105003eb154e8000a081381d000144801a3f3e90005e7f6104002a080010708003b3016c8100241f26d80032470af400f41867a40068,
  0x15070c000a0800ae51cf458804804e73802720821a6300056c80ae08005510b4bf8822c08000a718ba3080020805d0b0009c4800a080d0330001688012d8315c0002174e90005213c83c000c9d30ec00065bebb80062155864000cc9a3c4000c3a678400340802813000624801a6c9f5800d209ea5c000a0802dd3075c60842808002dd01e31080d0080006b080061f055b3102be1da69c000e030b7800a223008c001c0800fa301f314803608010bb001cb0806608002330aa484803608013f300a9f8802c08dc453000020801e01d3b4005a0810d9300013080121f3f2401bc0d090c001c08010fd00114c807808016af001e0c80240712a400381539bc00300805ca7008d5c807e0811c5d00195880285c9d7804be03cbd400240804f7b01e304802e01e82800080fe7f8000c088177f000100801c050e68000c0317700006,
  0x800805003434801009684d500000c800618c1980014080202701e3b080420f2fe40028095f4c00d20804aed006e2880080d037800180802e1904c9a8801e087561300005c808e0826d2f000060801e4a77ec000805a6ec00d208155d70004d080340803afd001548837841419802d608002ab08005f3006d45004204bcd8003238618c00060801525000b188018080ae4d001af8800a08001370130a4801a080006d080011b8edf0100ee08000ad373ddc804a08132b50007f0805205550c006e02393000c4080005308001d3379039014c08017952a8890804e1c366c0084370414001c08020b10067d4806608009fd013ba8802008012bf0c3808801808272e1000ff8800c08005771ce940801e086c54000c882ac400160807c07007140800e080251900070c805a01a6500046080095500312c805cbcc2e4007808045f50157fc805a0803d970049e881ce15df8402c208005c900b0e8802a08000530f84e48014,
  0x28b30000c401ef80006080003d0bd54c8002023a98001e0b7e9d700000480762a846000300802b6d00108080d409462d300002881420800dcd0069cc80c80803071013c4c80f04314d4054c080899500e4f480340800101080017f020d3d005c3309d4000c080c34f007354801e058b0801080a199800c4cdd9400008c37ab0005208005819ccc6c8018a503cc002a08058c10003488018046ae8003c1001a000060803b450003fc8036029988001e287a5400440a081c004ca6787400b60808c270029e080b80800a8102faf0801403b1b80040080062b159dc8812c080017508be30800c0f10680026080399b001dfc803c1659d400e808273ef00021c824619759801fa6adabc02140800ad9010be4800e086e01b0000408036052d9c000a081201d00054080420803ee1000534800e0801e2b002720802208004e1142944800808006cd00f62c8084,
  0x804d810002f480840b141400540bc7fc0020080017b01a234804e085b7c9000098813602517c0032539188020408002e702e2b0802e8238cc0050091e2ef0000148084135694004e0e83f001fe09142d700001480ae12b9f80006046dd40016080a1b700c960809c080650b009d988092080f44500041c812c08002f50243dc801cd6eccc000608000c107b9d8802408129dd0004e08030080013704aac08026082b6f9000064802a0800419006920802e6f4e6c00480804717002f1c801e02faa8003c08013c300e10080320812fe900100480163a13700140080014b0651b0804c0801afb052a28803c0941a001860802b99006c2484280ed2b4014808027c50aab2c80026f8bd0005a0800c9160010c80600850b3d000034809c0b053400ae962ba800100800259185c28804a1a596c000415a88400e4a62084004a0790d00046080019908003f50345b5008a,
  0x9b9fa100002080be02cc4c00143ec48c002e080010f01c560801e0246840036bb62180002282d040010080092b226bcc80200804be902dd3c80280e3b8c000c0802851000a2c809e1a5b50003408006ad0a7b6880ae07af0400ec08890401da0816c39001fa08130082ec8b00048080800800161033680800a081541f00012c807230ccd8003628938c0084080006b08002b3024fcd00440800f95004a0c8096080aa3500022080700800dff42c48080260390640124080058f02a954801e396b1000082bb4a0004608008050337ec80380ced5c008a08008db02a790815408014a100e7d8810e0801e2b10c22481880807e9b000764817802612400546b7774006ed78378005e080386f009e64803e08000a3080013d39dc310034081b57d0004988192080026b7ada5c80720e57a0003e0800295377314801e0802cb700089880120686e4007808011a14d8ea4805a04eaa000d6,
  0x8002c501230882fe041eec00680337f4000a08008db00d7b8802c08021d7012d1080a208000e91217a48016d2882000300800eed4dcc40801e08000c705dd2c802a080b9f9005d30805a080298f00cf9c80060a97100038094d80003a0800305481bfc8314100004f41ed6c804e07b418000608000b51baf3c80a835665c00460802e2d003d20800225408c00d0094f67b00000c806e0898605000020800a08013ff009b1c801e0abb10001a0813d4700064c80a6561db000800801445065050807e48015403c0081abe5000b748034080543b0016bc801e08809570000f080141992b8000a0a8cb4003c15acd40018374694003012050400fc0808861000c54806e0fc3e8004e0802eb70279dc80a8080131901e1f483b8080202d017fc4801408812470000bc801208001b701f090801c08007b50ec358809c3360c00008080052f00385080961e299c0094080032b01a5a4803e,
  0x80017b02c79080020809cfd008dd480d203215800dc08049e500e850807e0712440020080050baa7a6c804608000f10c96a8802605cf9c004c38de7c001202142000020801ead001444807e08035bf07ce2080d22967ec00120851bc3000248800c080013308002f901b581001e095ba6b0000148016080146b018ac88032080287502cecc805204f5f00074080017508001af02bfe900220801bbf008d0c80360804459000558807e08057130005c4808019204c029e08002b3240e408114081a33b00013881be0801d21001ad4803a1d30e80042080052903575480a44cd69c000ca56a6c001c0800b2d005694802a083064f00031880620810df5001f3480dc16e2c400d80ef454016a080032b28895880662ccb34001e08b670003ac04a04000c08004b188446c804806d104004408825310000348064043efc000808296c30001f4803c0806ae700b46480a2046c1800a80807879002a588270,
  0x801ba7000ac080d20907e4046208007eb7994d880360b7f8c0028418ac4004210000efd82688805409b4300008080033d01f8e080fa0800137019374825a032fd800a6080079d006234807208016a9016ba88078020208009608cdec500006c801a131398001c080015d1390808006080151f00fb348006109a28000e08605fb00009480061a93c0003a020c1c002aac933800080801021044ba880360800347009a348006080094f80861080100800125285c90807e080919900c2c480da0802fd1006f208304083462100016881220859d4d00006480f0080178d0cc4ac81b02f20cc00a001e4d401e808059ff0065cc8036080101f28d1e88004082236f000210801a605ac4009a080006105cda8803c02211000180800d3d08a3008032122a340010080020900a584801a2153f8001003be98005403a380007208002390800377017ba5028208002e70798d882a234a2ac00e2,
  0x800443004ddc80064b7c6800860cb44c02aa55e28804c2080006b270354802a08006cd00e250808a01c8e4000608000c15687708018080f9110065a0809e3653bc00940800e350027fc800e0801d75000e208024080040f093f28802408005cf00305080880800e6b710700807230b0f4000e0bc00000280801d95001d70806008009070837f080440800a1f03ab9880480b76f8001204804c006c0847f8900008c8090543e6c008a08411b50000f8817408004070caf40804295d45401e40806bbd00024c824895418403e89dbf9c00023ab01000180803f370302e080d016eb40001e08001012cd4d4800c047b2c00600804e6700837c80140d69fc001808843e500002c80100819e770001a480626458b0005e080f8b30005c4801e08021350a3578805c08007618c1140804619f5fc00265e863800e85987b8000e73ea3c000627ecb00018,
  0x800a39002258800688ae3c00220f06a801fa083b09f00008c80641000067a817048078080ed3d006c8480120800ce3186048801e5fdedc000c2a7efc0012221e20002c24690800300820bab000488803c0801d4b1ad470803c17243800180c0278005e080bde300165c8048148d7c000e52a4a0002e0801b6b0024548050080094f001cfc800408023b10426b48078080026b585b34806205a9e80124080314b01002084220308fc03ea0803f670009e88040031638001a01e2fc005a081a5df00016080940231a8004408003a9012d90800a24b90400123427f8003201cf9c002202a810000808009552ad7808046080078d0033cc807a080abd7000b00806608006bb03031480040800c83014bbc801a082d3dd000058800607e004007001b69c001e474bd0003804fb20000408025270d750880089dbea800be0800503016314800c,
  0x80074f05c5a8812a08001fd58842c8212080fdf3000e50801e0c34639000004802208000470d44f08008080095904e16080180802a890aa99080b4062248003a028ca4002a08001a501ae8080260a2cf4008206dad00002080031d55267c80120804021006398800a79fa1c0062032050005223b14c00965bc1a000ba0b6e8c034e0404d000f6c3d494003604ce180008074ee8007004aa48009e0802cad000964801c5195dc039008001af00ac7480e4c7d2740020099934001c130ca4000e080296902ebb8800408040bd03f4b0802c0c2e28003c08b4c6d000040800c01cce80036081c8bf000494800c0301c40012080a2a9000380800643ccac000a088d60b000060806008000350d476080680807a69001870805a14b36c00b40800cbb09af7c8046080012537837880a8b6e3c80110069e4805260800125239154807a,
  0x1cc854002608009e31df1c8803414f130000c080086910c518806c080b5df0052e080147e2d38004c9611a0005034c7c00004600378027c08000ad08000ef01a4c100500801ecb0841a08078081d4d10008508018080003508001cd186681000ad4b53c000820678c001e0802a8300f460800a081f04b00012c819a0801933015f6883fa081aeab001df4800208012cd03b56080180f4d5000404996b00024ad1d68002408000b30140a0801873f11000446902680070080327500718880a80800089080026b0545e9001a23092c0078080018d00a094805a7969a0001e096b96b00001c800c080013d00d3048090246f04000a2bad480072080e6c5003e048006080121f0052c880da0800b9300254c8034080512500066c801e07f5f000720800a57024b0480368322c000201d318001d208000df0800137361c45025203a968001a6e215c00460841a7f000078807808062dd000ca88050,
  0x80871d00021080b0080025f0ceb90804208031210007648004080010d31929c800c64530c01fe0800397006630826c08010b1145bb8800c080042507c72080d80a15bf300001080640800355093258800e0867ec001609dfe00126080098f003d5c819208285df0000f080725b314c00320cb3f8002208082450016d4802a2acab0000e095504017208655d300003080302ad290001e7656e4005c0804f670130f480423470d8001e080008312f64c8048080a64b00034480420801af3081b388028081e4550001f880c208006fd0322c4814203e4f0014006af7000225c22240002046a78006c296c90001e09b4d40048092af4011201f2000032080a0ab00ce7480d20801327001328800408231bf00009080143660e800480836703000208809608001f3080020b01b4f5006c080274d00154480dc788e140356048790000a02b7c4001e030780001e,
  0x8006bb013880806c08001d30a27e8800c08183f50002308022080155f000abc8006080232900a140803e080136d3bd1e4806c0d4a1c02dc02c56c008e080152b0010c8801a08191ff00017c81ae08003f1b14d88805a080094d033a2c830e1f54b800de080b40d00b80c80542fab2c004008000e50a3d1c800837b964001c052194000c08b61400482bf554003e08099ad00c838801008003df645528804808014cb02ee18805a470cdc00442c036c0022403ae8004e04b9840008081428b00206c8066083f671000040804e537dfc00d261558001ce0800aa95482f484d8081ef89001794814c08334ed00047c80100804043010d4c804a3b18c8004608056f3030b34800ebb93400040080013d08003b301164100060299ac005408019811cc68c801413e344004c083acd500009c8096989be0003e098d6ab000014801207b58000788a1c70003408004bd003138800c,
  0x816f2d000f3c80309576cc0084080c59b00111c80080800d0f0243d4802e08112cf0004e080440810f750029c8801e08002ef02760480c601ff90008e080824300ef1c801a04870000480801a8900091080361c495c00280803dc900eff48344061184003c080577d0057bc807208f4e850000108198d361e001f223c9cc0028090b6400480837ca90000fc80020800641004688806a0a1f0400127343a00072080ceb700249c80c842887c00060800083184360800608347810001ac804ec07e280010b257f8005408032cb001b90800606ea24005a0801d9f00153080a20800649155e8c807a6c5f0802bc080004f0df08081c405984800409dae98008408006ad06f9f0835a0804b85002004803cbe6164000e0810be5001148801c08002b3010d10804480910800100801163079b18806c08001251195b080201a28d0008a056eac003a01d5380014,
  0xaf890003808180e5001b80807c06796800260f563c005203a1b8004ea495a4014a3c53880444080008308000bf328aa102cc091c22d000028801e08004b126292480a808034630075ec8016025710003256ce1c0022bc3988004e082141f00006c801a0802a8b000b0880340ca350003608073ab0002dc806202b780005a080b5a300029c802408024af078f44807c37a004001203e8c8002c080051716bbf080185ea620003c08128d7000128800a080230b004764800e08002d700a568804e07b8540036754610001008007c901c6b0808c0285c8000a041d840002030b2000780804e790125b0801e4db22c01d22d3d50000208004a923691480a803932c0310069d4403c60800a990023d0800c6a8ee80096080098529f1e4800e174e30000a08003550633848074021df4003c1000013080009560aff5004e0395600016,
  0x8001b700953880120800a13004a44809c6a8fac004008004fd0d4964801402165c04a23ffb40045e08010b10449ec804808001b70dc39c800608009050a79688028080004911c268808008000a708000c75588d900340801069019d7080660f15e400b6a1f55800360bc28f700000480240291dc003008016b505f3bc800a0587d00002276a9c000a0802501016758801270b3b400806567c400160800cc7008088802408001071c4e20800208001f70bc084802aade6a8002e08018070cbf7c802a08012df004998803c035520002a08088eb0006e480020b4c1930000088024024400004e01dc84028ecb0f1800d20ae83c04a41a467c0052080261501f7b8803c080244309d2c0800c029c8800063a9e54005a0531d8000e082b02100005c802e08000710800139475771001e06a6bc00021e535000840802e970a4968809008000fb08001f714c369001e08215170004f4802e,
  0x800dbd006e1c8068093587d00002c801e080015b080018504b27900280800137034d88805609878b900001c802e0803577006420801a0800095039db4803a0db348000208125c90003ac8022080276b05763080d254b9340092af1608005a0800cb9001c0c804008f4549000024803608000e905b008800c1367d00020d44df0004c92e1880020080d44b00011880360801d5304fdfc801e0800095080018d0d3731006c08005a7160b38804808041b700aa18800408002dd006d808158080059500499081e604f2ec04d41400e4004cc75ccc001e278e68003e080755f00181c802e08000c7111690819a0810ff70028e4805e08001330800257059941003e01d7340006026228000408000670763b0802408001af009ee8800208bcddf00004c807604ec78001e091ba8f00003c80120800e57006678802408000e5080016101e031005008011051d4c108010656850005c0acf1800662c593c0022080028701bdf88006080277f02877c801a,
  0x930c0f00000c805a0800971b7fe70801a08004450058b4804c0f6c6c004e08066f5000f188062080129700373c800c0802fd100f0ec802e02ee9000020801aab0b0dc480340800a936ade1480205a02a4004608158ed003018804e08007730208a480600411b4001e08000a303b1c0800c563cb80048080c56f0008b8805a08005570496148224080050b1a85c48406047c7000d20387fc0054c69dec0056033ab80078080018da2663880b806ed1800440345100070027930001208004a950183480125a92b80048080de6d000378804408031ff010f908018084da1f0001c08144060268000450fe5000060a315dd00000c800e080928d000c38804c54a110000c08000290a4cb8805c0c1ea000160ad333d00000c8044080cd6300220c803a08001b10ebde880ae1f3a64009e080006508001a50563e1024c0800d8d0bf9c880180803b5900266885380800c2f001248800c0801763000e708006,
  0x806c5900786480ac9ea02400440800101013e5c80be080221b0007f8802c080112d00ab808006080ea85002b84805ad3e6400094080017f2414e88104080095915b4b0825c02968803120803cd1001a4c802a0801c8d125520800208033eb000b84800652fb50008214a3b400c0080015d08008e900a9ed01da08004a9059ce8802408125b90002d08026848c9c001e0399c80072080091d12f7ac8034080010d02519480262d5110004817ca20001cb210580008080127302d9388012086395b0000ac809ab34a80004809eeb0003252219400460800751004e00804a0fccac0054080033d8bb0ac8012080e287004a608046c86e8c008a08074890003008078225ed0009207d29c01d408001c151b46482460807633001fd88384055f9000124755d4001208039790097b8801c08006490058b0800609a5f3f00000c80560800b8916d7f8800aa6181400b40800257141054800c,
  0xc53a9400460800bdd002f108024122e38047c08003cb188c9080fa0800653003a2c801e0350400054a7db88001a45b534001e113278002a08044bf00bbe4806c080093508a01480181c7a74004608004fd0144c0803036d2600168080012508001cf119c7101681d664001200800853014d00802a08004a328c38c8032080107b002e1880220801511002cdc802608009ef00c2088006080074576b71c801804999c001e25084000340808867000888806209ad74003c08009890077cc80100736d4000e080580300a2e0804e2afddc005408050d5002a8c80f0080042dac588480360800ac143f1b0815a0f14f4058a099a880034080002b63c96080061870a4000202fbd0010c0801d530280c8800e08001c115892c800408002e700de3c801e0806a4b000288802003144800185e518800060800c310045c4804e08018b9101600801608000ad9b105480300801231002e748020,
  0x8006f7009a408138080128f0073f0800c08021d7003e3880103616380006080044f018c84801808174230000e4804201e5880012080107b0875ac80440800013080010d28a10501bc080b4650004cc809408005097607f4802a08008e9002598801808640810000a880e6080042501125480d20c9ed8026e01d13c011a080d957005dd880606462d8000603866400300204fc0024080181d0117cc802a0ecf40000c06e1a8001e0800e1d129e94800215323800601cf6d800b40813915000140804e067a4400222b7520003c0903480014080269b0e74c083cc0d6978000615267400ac13dba4001a080025900a0708028080187f01dac0812e0801c1900314c8172080069d0f5280802008006657116408028022050005a19ef8400985f2a5c003a02daf8000201ac8c00280800fb5024114802c16cc6c004002be84004401a89c0054,
  0x98d6d5000014804608002a16c6600801408002bd0069c8801c29fa60000e75f4fc001608000c502f028805009f63db000008801e7ce6a4003004b4640048071b64001e1f981000e45bcd38001e0366d4000a2c0e38002a0801e4d003e4c807208011051efc00800c4ac1a80012080c2050044c48006080013906a488808a03cb4c003c0802fb306959480c8036e8c00be35bfe0047008361a30001c0802e080708d0031bc8008c20dc4002829d00c00301a3cf40050085eacf0001f4801e1852b8001e080166d04ec648036080d34b004de080d89b0050027002411000e408009490b44288016080034706bd24801a080130d01ac98801c0852f0f000030801e0c3324001e08000e9a815a880540800209222e708044021368020a080046905306c801c130bb4002a080028702d04880120369fc0096082d81d0008e8804420dcb00168,
  0x8068bd003758806c025a80001e0801ad700175c80e83a2e340134080413f000d8480040800b5700438c8042080004f0800067095881000e08066070008bc80a0080014b06bd0c80080800e8f2a211c80520800577008e50801a0eaa240046080061f936ed08018080b041001980802c08002d7005c18802208015830051fc8074074ac4006608000c105087085e0080055d2d6cf080da08001c10800335034e75003a022e48011c080161308e570807e03607401f208003a900f490802e080031d008f0480180800119553a048038080415900ab64803a0800ae70159c0801e08238c1000714801a086685d0000b0800412d218006202f5e4001608017c9099078800c0282c0003008000e53d72e0807e0801af300aa948006266d780008bb6a08007808153e30012f8801cc82620003004eb40001a17b06c001c21e874007a08247270001a0803c0800b2d1340d8821608009d900177483d6080081500cd5082d0cc1d700032,
  0x801aad00394880266eabbc00dc080408700e03482463092580008080553d00ab888006080c6a10001948052080003d08001330473890054080010111de4080440abf3800480803d7b006b18814e0b06dc04560801b7f004fe0800205350c00fa0779e800720958d4300000c800e07e638002a0ab644000a3964800008048d9000ea0837a4001c13ebc4001408003df0ddaf4801e150e00000a08049e500657c803e09f67ef000010803c1b7348006a07476c0002b555e0001e6b08b4000a08000a3080011501b7b100685bcd00001c02917800a8080058f0250088014d1da30000c16e008000a0801b7304d46c8050a4f8ac001c08002e71851b4804817a66c005c08bb2c060a9ba870003e0800cf7013714800a0801df50091e08038046f9000160810c4b000834806208013491c31008018084f2670001f0802402a9980018,
  0x285f3000cc080107b16201880202281e8000a08002ef018b64802008002d700523c800614c1c8009c08007b5045b20800408053630047e88036080c99700024c8030055bcc00c830325c000a080007108000ad037399001824b718003c02f100009205fdac0076080018d0817b0839c0835e8700040881023869f4007203b19000f615221401a40802eeb0012fc803e0fb4e0000c77aab8003c080094f00b050804602fd84001a8437d0003610e5d4004e03e2580006d2395c00480804d65005d5c802208011a70cf2288072038484009208008c3008e6080a608005110087b4800e080adf9005008803018041800d218a51c01c8062b94026410165c001c080b25b001d1c80ea080011b0319b080a208004c134a0dc80322d33c8000608035b70169cc80400281dc001817ba94003e1d3e9000122e3afc006a,
  0x597dcc003c08001190b1fec80240805c7d000304802e080062fc42660807a08154f10023bc803a0800283c6fd68802c080022d00bda0800a080fc4f000d14802c02c3fc000608378cb0000e8801c0802fa5024c90800c040a28001eb65254004408107a1000d6481a40805bb10002fc831c05415c000202a350000a08007cf142e54805a21388800362a648c001a0803a5101b0588034548400001e04560c01c4200b7c01080aaa2c01f80804333005b0c801c080099ba3562480360800481769c08805a0a1d54003c08003130334748012080156501072880140810b5b000860800a0801073003f24800229ce880006082b1a7000ba48016db20d0004206a9440090086bc050000e4811008473230000a480ae31a9f005f4087aa80010913ba800540808675000600800841d7f00016143de400424a6c4000906dad60001e4ab434002a,
  0x32e644041c14bfcc00660806da50002e080100b598000780669f0000c080223909a7b8800216658c00286191f401ac032794031e0b7dd000240805eb70006c880100800257008868802608002bd1d876c8022080006d07e678803e091e9c7000034800a080100f00268880140800989010c60800404c1e80042080009d0b41d48006046b18002cde2170002273a22c001a08097a50005d880040739500048080010d122fa0800c4d3c28002a08003e50058ec806e01ea48000458ea500024083abcb0004f8801e0850d4900009c805a20b5d800321df17c00c40800a8b75cdbc800e080285b0b483080fa081dc1b00020482060ef21000101c65900006080026b0503dc8006080138b03c618805408007d30700508032081dabb00019c806c081ce610008a482ec08401590000b4806608000b302199080200800f67001ff0815a08034d3072e34811a09089e90000188056,
  0xdce100160080834d00027080781e2ca000241c6d28003c03c120001a080025796857c80944f953c0006020cb8002008000ef080011549cf7900dea13f44021016c40c014437723c00040801f390193a480b606f220005221a4dc00b007c3c40004080392900057c8128080d49500011c807c08005032a3b4c80201464ac000a3d7388001e08113ef00167480300a3ecc002408052270011048014080035909e984802e080010d0353d0804208016970c8eec806c60126c03bc062414006c080bcd50034fc8034028eb4027e08035a10007c080a2c02dac01861086d0009c08004c7be5ed88022080377f00f5ac803208231d30007f0804c7edd580014080009d0e7d10801e083f31f000064801c15f9e4000c2a3924002a080296500cff0806c080008b0246a88030080274d025128805a088f695000024804a08021490012d0804603bbd40060,
  0x31caf800963347fc003608014bd181100801608006a30134f480543ccb04000c01bef4001e18db48004e06f3b400660800de5004bf0803608020110014ac806208000df01f640815c084d2c1000208804001f6380006080006b2cbf1480720800e6b075438807e092bbc008a080474d0481c88092dc609400cc0434b40294080119b011b9c80ba49267000241d4c28003c08bf7010000508046a5e7cc008a0802f0500a1708018080004f2c47e08042a563cc00320801a511faf78832205625c002c080033b48ce2c800608027b30038908070080540d0005d080244d2548003606141c000208001334c8e3881500801609004628805a08005f39836cc801e08009a90028788058a6813800aa4382fc001614aca8002a080611b00231c80660800935344688806c0801b0505c340803c0f2298007ec7908c0018080476f03f2f4800c08001a30bad14801a,
  0x819a6f0001e0805c0800c5f026ff881ec27de700022080613900a3ec802a08008590090d880ea0800445007764806c0802b55006684803001c05c00481b8cf40006080067900f5d0800624441c001a080955f0037f0801e08004690ee5ac824c1b127404b6080a8fd001e10806a28788c001e08092710003c0800e0b3e4c000408061b500048c8042080059f007fc8800e06c4dc002e08000bf080037101d2210042080d4b1000294808c02149400180801c09000e0c802402ab84002a401f1800880634f8009672ee14007203e6280030080337906079880cc0802d710007e0800e08000f1045b84801001b09c00245bfa7c00840808eff004554804808008bd1c068c801e8cadf80024080083300d200806c0929473000018811049851800b2171aa4002c08007c901619c810608028f7006fc081ee1ae18c00ba08054c50017908210024b9000580800cfb11bf208044,
  0x537d80212173f3c010608028310036788050178a48002e08016bd00506480c2086732d0000b881a401f8a0016e0b6134012a3caa70003810024000405e5cc000545719c80008872a5800040800047bc760080aa08496bd000044803c91f6ac001c2117ac0008029fcc007061644c000601dd00000e020f9c009404304401620800359203088807e0861ff10001a4800e08007ed00b8a080280801727027810804408003c7012aa8815a0a1468500000c81100800265080f84804608302dd0007f8804e0833a7300018c803e148f70009023029000100800083080038b02283100321b72a4031e13537000f605000c000a1bb9700018080045d004c80803e07100c000a080005908000bf06b0d101440803f0d00e2f8802c082fc9b0004f080cc027c8801de20cb140014c7c6e4004e2f4268004608000c50cacd48066,
  0xb1e6800a00807159008ef88026081fc1900009480240800e9b002d1c80900c92335000004805a0800ed50a3d308090080398b0062b0815c082f303000a28830c0808b910038e080c01e9b200034173058004a0c5776300000480ca0800dcd74e05080260e4104007008001f300a2e4802c19870c00060802263046b40803408946f7000018804e9437ac00020808a0b009de8815408043bd0023d0803c0801693021a0880a2233bd4003c271fd4002c1b76040040080065b0134c4806608020e70d5588801e7420ec0030080496d005f94802a53a6480032080184900212c85e20843b3100046080281dd7b000080801d09000a408034080004f08000a3169429001e0801efd01638c804e080f001000300801401bb3800b40802bf300533080420807019001cb4803a69d938000c148560001402fb28004208266b300008c81260800a3d001e688022096984002a179fd0003c09a3f800c0,
  0x81ae270000e4801204cb30001e0ff924006e0803b1b007b98800a080496300fc6c803008403bd00008481920800dd3004380803c2b67b8000808026c90061e8802a0821ab70008fc801208005ab025d80807c08428c50000488006080055100351c8024065244000608036cd01e7088014081180d001400803a8ad404055e0f7a700228080277702838080740b29a8000a08011450080ac800807ae3c001e0ab1e8001e08005092ae5b4800c08002c5328c3c80b2080031d049080800c080d141002e688078452ec8008c02f120000a08d324006801fc94007e083ddb9000280805208003e50055bc805608097eb0006b0801608054350056f4802c11534c0018030e140060c2f78c000630b650006608000fb1d5d9c8030d8cc6400460800595b16f488002080035f3a75e480106a016400900afd7c000807bd54001208015410b258080341000007080014baea5d90050,
  0x25fb8400085a34c402ac080051b00519483fc113cb4001c08003d106758482242db17c00c060fa7c001c080012508001b10c82d5000e09f710004c08004550179e8800c08003f5012fc080027b9ab4003417b3d4009608073bd006dc8801a0816ba10001f4800a573960000e63f98c001c084a5990000e4806c02540400020825f1f000490803408011ab0061c8806c08007611e1b90810e08028610e132480440220c4001e084d02d000230807007e1500030227130005053f1b00004080416b001c0880060803dbb000bf4802a08749800e4080059395970082960b11c4029a0813a00010080d12f000180804e08000a301c2248008087af6f000154800a0800b4713fec08018080a37b003c90801808001cd0502e080d808ccf050000308030080043f08463080080802f810026c080ae3930a4000a05e410001a6cb4ac002a1e446800b40801f7b03ab208046,
  0x97cc9800242ce98000509a74a0002201ba2c000808000fb08003ad06b505001c085888900003c801e080060700697880480800f1704e6188030080016706b6e8802a0800679004c5c8062d6b7d000b20822f030000cc80362e8840000c527bf8003002bde8002a080599f024fe4801a89a940006608008e1002254800c087a3d500007c8010080112d02e824803008000c708006ad01500d000608003fb035a90806c0810e89001848804205c40c002a08004ff028aa08018033390002412cd9800684b2d38000408003a907c59085c40218e80338064e2800420806f2f0037f4800a74c7c00030080090701146080301f9c800036b895b400323866f0004e07e9c4001c082a9470000b4801e0817263000960801401a88800a8119fd8001e086bed5000134800477a83400421499a00002ca9aa40046080179f0177f080200801ba700f4f08076,
  0x809bbd00e8f8802c04adb0006402986800c608046c700698480a85d7e9c004e08002e30671d0800218964c006408947d500003c802a0813129002d908014080010d198898803c080c56b0004d080a808000250c03a083b808020b9138750825e16c6ec00420808ac10003f08036080877f00026480204ece24000c05c084003c080818900c26c80d208000b301c63080a819b040001e080046300959c800c0a72040052609d08003206d2ec00be2bb978002c0577d00034aa98f8000201b844005a08197830004708046080035b30a7c4801404f33c00820f40f800087a20d800180800329037b38800a20ee0c00cc08007ed088cec80060800af1b12f4080440800bcf03eae8801e1d52dc00dc036d74005008029d704a17c806a389310001a080115f00267481da164728070e08000e34121b4801808023ef0021f4805a0804ed10004488010,
  0x800265b33638802ab00434002804659c01163af738012c080c437002360813e07b3a4031608000a70c8b68806808035d5025a788022080019135fb5c802a08005d10bdc9080721eb7cc00500800641004ff4802e0800d7900f870800c081daeb000cd880960ef5bc0048080010706c8c4805a08050ef0102a8813e1421f400f001e9b4001a0817ae9000e18809c3f8660007e30567400300801efd099cbc803448f6fc015808169e1000fa4801e037f1000280800c9d03b3a080120aa61c0044080045d012584801c1a033401580800aed0892ac819008023bf0140c4803209a708003a08009eb00227481f8a75ee400b40800859019d94806203ba280012385e8c00540ec024003c4ec11c006a6d4160000e08010c9251fec824406bff4004401b04c004c08013af00336c803e08056390334a0804e5554ac009c060fac00e2,
  0x8b9d8b000030806c080025705b9c8808403abf0030091f230012e7d5d6c0156032ea802341955c000dc3b4eb8000c08000c7033450800c080011b102648800227c7cc00d6081f7bf0001388002264a6c00040800fad01e8048026190f70005a0817735000224801c087035700003c805a032550002611a0ec0028080025100d65c800e05ce88016e0800ae718d48c81f601b210001207cd34006002f30400504bd63c0030028f94013619fda002c6080097100220480520845c4d000210807ea1eadc01f2080011b0145b080b00800305008d50800a050a5400d808000e904716c8020d1154400300800d8b0167ec80b4271564004e08016750251a8805e0f57540044080e7df00010480220804c0f0055808072967f8c01940801a2f097934800c0803b9f0036d480180803c0d00a3b480480803c170003d4800a08047fb025c388020,
  0xf4e8000420801c45000f1c806a080037701e168808a3a2d74006053052c001e0871227000048803271b30c003a075240002602874400220800359021270801e0802fdd02b47c801e666d0800f802552800e407a080013ea8dae4055e10184800064ac30c009c6b1f4c00464cdc28000e25ef5c00460801ea10008d080840800259076728802a08001c1019644802ab54b2000b008002cf080fc0812a080019902964c804a08004e10089d88058080004309ee0880a4080038f57ae20800a081674100015c80322304c8001c070c500030080abf50022b0800208018350b278480420802e57032378800408012b5023f4080300800251008ca08030028f800036080043f016014800c01d064002c3210ac002e021ee80078080463900ef58806051aba800123588cc00540a6aac0012080023301bdc88002021efc000a,
  0x893d5b00002080a0080046303b0a0801e0800bcf001a948210023c1c04440800053424ac4806203545800761dee84004808959b70000b48018072b340044080062b3358fc807608001a543a14880c2080b0870012a4801e08011f5001e88800608016332b78ac803c080374900094c8036128cf8007808009c7756cf8802408007270945708012045df400180800617002974804c085d2db0001d4803201fe200060831560003c0a2f88b000008801e04be6c0022080120d292c6880c88459f8017e0804a03001dc480b408008330aa94c800e0c87c8000a080327b08feec801e7c47a800300800e9512eb688044080015d0307a080a0083ba490001e0864e081cf0100039c800e0ea6e80060080894d0025788010188508004a09b8f400060ac508004808017bf0014d880640210f0005a0206040026041870001808024430009e08022031adc002c080619d0041cc8042,
  0x801145000f6c800e18f62000480802ec107aff080a6080103f005064803c0801327035bec803082935c012826723c01320806ac90098f880b85ea1d8007e31932c00020dc448002a7535d4000402a36c0014087a3e9000074804c08064a300440480360803fd300b28080060800f5300132c8014042d6400540801ec71978f4806006bfb4047e0808ef70020888198151308016e08007db051f24803808033a3019c24804e11c530001608003f50047ac80720800ce3001740805401fa580020080319f000a18809028b57800040800e710742b0801a08455d500043c803c081264900059c802a2217d0002a0805ebb0011ec803c0c5b9400e4214c240096082d0e900005080f00800047080075703bab1003601efbc003011089c005208172490002a0803c080ee7300082880bc0800097115a50800a08000ad02fa548014080a65d0001948010082a76d0000fc80540548dc00e6,
  0xa5723900000c80560805fcf003250800408043ed0279d880ae080059f79149c80f2091f2803fa082b3e700035481f80806fd7007d7c804878ef34002c0808ebd0001dc802e086a77100006080260806c83002744803c080160f000c2c802408047cb00211c804608002cf24298880022183ec0018080760f0166f4805409ef3c006a086878f00013881d4080071f421b90801e06d6d4001a0f224000340817077000528801405f690009a094411300000c8030080df550028ec8038080a039000fc480340800a1f01e74482dc8fa24c001a080358f001318800c066440001806407000120800ceb014b848012105ec8000a08005cf665094800c080010d0bbadc802031444c009a082d2470006d8801a0401d4000a0b0e2000b0080013900f280805474351800060734ec0030ae229403ae9666d00226081663f0000b480080293440040083e0bd0002ac808a08005bf8844608012,
  0x801b590033fc803e18e3c8005a185b0c001c3870b400c6080001d50eec084fa01f37c036a0972939000018803e05990c00160801d23039390800c0801a2d014058801a0800be101421c800a08059ff000870801ed01b8c000c1b558c002608004ff318530800a626f4c001202a588005a3d8fb400140800f5906e6b4804c01ac6400bc2617ac002e0d8c90006e1b9544019008575390002dc8054080076101ef0c800206758803a208026c900694c81da08012c1357770807008008230112b0800c0d7c28001e08181db001104805a089047300004880807192d800e402ff0000165b42bc001e3b0268004801cff800020800a310cfdf4806a08007370107708032081370f00017c8064080031300e1b480c20800e57056980815a0435e400180819bad001b84806208031ff000e08806c08030c7000a00800a08243890008ac800c0802eb702db64800c,
  0x135e20001602aaa400b401f41c01ac080c4cf00080c81ce0808ee7006a7880d208001cd5fc8f4808a0800295080042700dca100460812a4f00038480327004900078080a2290035c0808408032b3003ab880a00ac5780006080016f00ae8480200808fe100170c800c0403f4000a1d6880002a1b144c009c60cf0c0050084e73d000064800c128d140010080598900107480368f7bd000840764e8001a0257ec00c61b350800160805107034ddc802008011ab00112c806c0800d872139dc82f80800a7b10dc7c82b4315f0400a60800d130066008024514c6800903938b8007808016db000c48800253eef4003a080082989b1d0801e0801d0907367480181921ec006008009ef01260c8020dd09b400d68212680018080010102ee18800e080a04f00334c8060080365300082c80460be68000320449fc0070080033b0a995c80500336940034,
  0x800cb9001dc080105170e00050084fff900020080220822ab700051c8092043a78000408035bd00f030800c0809a250001c88074087230001c08007ed018708806e080058f0028948052511c3800a8080503f03b86880de6be6440002080224b00a538803008055c9000898801632dc0c00480800259010ac48068089c7b500002c80160800067868170803e0800a1f039794801639d9980030080118d008f588210056b08000e3350bc002808097d900063c8050458a0400be080003b085b0082580dc0b0005608001074f0204802a0803a03000c50806c080123107bcc880f0080173300101880d004213801560801655115b0c804a03d148002408042f10009b0802808013930050a08020080771b003da0807eba9814005a080052f0060508016080033771622c805008033eb003aac8040081157f0025ec805608008e903a138802208002c50172d48144080b8b70003cc819a08003b3034118817e03537c006e,
  0x81316f000470802a08240fd000224813e080004908000591249a100101a0100000208080e10007e4801e01e64000160d15a400080d3b1c0054031ef40058506ea4006c097e3c000e0801237031598801c0800355019e00803e080849500028c80900b4a4c00d208096ef0025408028021630014c0809e23000f2880a219d32400940800bfb4a2eb480c803eb34019e6f3860002408000e901ec58843c0800c6d200460800e02da1c007e2fa2f800960803a4b00068c80121aa508004c030420002a02e02c002c0800a8b83bc6c8010080abf10039e4800c02237400300bff7c00180800ed5002b2c8036038d00002a0877dcd00003c804e080366b00a0b080c809b48002dc0a17e8014e080097744d6b4806208006d90587a8809612257c0030052544048a0e34d8008c08007093314f080160800053031674804208001675091008020,
  0x8027950026c0801213d8cc003608ce30001017fd30000c08016b50313f8803208009e30024f480520804e91000b70816808017d5006ba0827608009a301689c806627dba80026080d84d000284800c080970f0005fc8022080bd6b009b408098080160f042e50801e0a632400b81e1a9400da08ac1f3000070801c080041908005fb006c49003c0877800014080076d102458803007152800a608002690a098c80bc574f9c00a20805c0f000cb08514080c979000d3880b0089d5f1000028802aa79104002411ec9c000408125050000cc80027e46c0000426e0c8003c08000b501c8c08066084510900003c80084372e4002a0848f6d000370809408485b90002e880c06af428001e080002f05f94c800ed38b900054082023700173880361da76c00f6204b500190aeb25002fa08023e3015414831e0800cf10018c08002083686b00017c80400821c2b001524801208a9da70000188014,
  0x8002ef30bfcc82ce1ea200027e5912bc01f203a6a0002a01abe4007c5e5e64000e804ea8008e56e26c0200110a3400b205f2f8000e3d244c00100801a93004efc8054b7dca4004408091f300e414800a0800b57a7aa988008080010d11dcf8803a0814345001ee4800c0802c0900a26c80120800119041688804808009590039a88188081741d00021880b20302dc01440801871021024801a08004e19c9b18803c1db640002208003ad03890483b6098c3000ae0802f0500088c802a0806b410047e080040801ec100286880325492e40022080031d216b10819ad720240154034ee400361424e8003011aaf800360824f4000e90de80006623b784007014577c00c835c1c4006c080016f018b8c8030104ca402b60ec460007e0801b4f00243c800e080071f00816880064e6f3400a2071408003c,
  0x58b800040021f00004e081b7ed00021c803e67aed8001e6ae044001081a98c000e080f8ab003fd080de080041904f9e4801202da7000460800d4f26e734800608ba81100001880200800d0f526fe880700800871046188801a039f5c0046067ed8000c028500007a04222400460800737003a808038344a100042080016701874c803c035ddc003603e36800c00830781000118801e218af400be080017b00ab90807a2bec0400dc08012d1013fa4808c1fdd8c01900f8d840062080c34f003278801610860c002608002e3077a10829e080080f0030848276494e68000e08002d75532d480be03f8d000ce08002870ae6dc803a0800bcf00318080063a7124002c03ff4400101ba5fc000e01d260004c37492800120832d0b0009548026a61698008a0be6a0b00000480d80800871050954801c39b0040020,
  0x80002906189080600692700044084df5f000148803a080008b2b18bc8002028010004c27b5980020080068504e2c8802a57bf14001c16a814020a08009a9001998800c0803469000cc0803208036af0021148018085fecf00005c8016080189d1042808032024cac001e028fa00040bc89e00132080ae9b00038480140804c99000424809a08017230170a0803008000b304134081c40916dfd00003882b8080883d000c588144b500c00012080788b00514c8058171ccc001854e70c0056238b10005a08039b30027748094080722501641c80020800599b463b080dc08000b308002cf0aeb29005c0802b6f0b5b4080340ce1780006080bcff00146480140802011029be480220800d7922026080260804b25000a04805208002e70067508018100000d080003d6144c100500a1de000ac2f90b800540586e00054081db7f0000a880ce162cc4003adca05800e40826a8f0001e0803607ef6c06da,
  0x3a6e640078082f1cb0000a480280add0c001e08219f1000a68800608008ad1e9ccc815808015bb1a8904800a13ae0800261136fc00d2082f2450006388024080300d090a90802801d520004242c33c001409ab4c00423dab30001c0b0538000e0c1edc00280815f7f000b1c81b605d660050c0807735001a3880300800305025be8808e021fb4002a080594b017028804425b2b00010,
]

theorem S0 : RSFrame.seg 52999686000000 52999686997790 0x410400000110500114000114100000414410014551544115051154111455455455514451555105451455551445410415514511555514441054510501554455410151555515455150551555515451154551555455555554551555515455555555545511455555555555415555555555555551455555551555555555551555555555555515555555415555555555555555555555555555555555555555555555455554555555555555515555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455551555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999685991808 0x0 D0 7619 = true := by decide +kernel

theorem F : RSFrame.finOK 52999686000000 52999687000000 52999686997790 0x410400000110500114000114100000414410014551544115051154111455455455514451555105451455551445410415514511555514441054510501554455410151555515455150551555515451154551555455555554551555515455555555545511455555555555415555555555555551455555551555555555551555555555555515555555415555555555555555555555555555555555555555555555455554555555555555515555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455551555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999686 * 1000000 ≤ n → n < 52999687 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999686000000 52999685991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999686 <= b) (hhi : b < 52999687) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999686 52999687 RSData.cov b hb hlo hhi
