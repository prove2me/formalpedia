-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999691
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:29.009186+00:00
-- url     : https://prove2.me/submissions/f0622273-bf78-4429-96e9-702367790aea

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999691. Every even n in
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
  0x8008710317d4804208016af0484b8800a08001c903276c80480800f290019ec80562116d8000a3d1064006008004cd0a1844808006bce406b8139974005c26826401905730fc0006080044f02dd208002bf371400060812b570003b0801e4f084c00340a4484007808001e7080028d0182050008081313b001264802a0801a7d023938804e080101f02947c8042080206900b618800a080033d39708c80360431280084080f3af0000f0800e08076db00023c806a38ec80001808022bd002e5080080d4140003c0800065080007f046bf9000a080125f15a50c80200add8c0042080348b003250800acc1e240032097cecf00002880780354f8003a1512b4001a06e560002e084f987000294803243b52000d60ed17400563a3a18006c1db490002a0800a75001b44803a0801f9701c578800c093b70003e02048c001602f178007205d2041606,
  0x80170902465480320a1ba05000010802a080051102d01480040800fad0605dc801e08001e702b42880ea0827c1700006c800e0aa36f5000008808a080235104ef5c8022206790003c08057a1006828801a945c8c01300800a7b21f6fc84040800f4f0c4fe4815408001250857f480566755d800480800f17002f088036081485d00028c80540801b3700607482046f418c00821df98800361b9d440072041808000c08034370006f0800608070ed0051cc804e080351702e368803c08d7d590000308020080006705fb908070080e717000450800808000b5080014b032961000c024118000610a65c00340810da50001a4823c0e2ed401f2033608014a04eebc0004a64ed400360806845001350804808002cf00b22080540935617000018807804fc080024115080000e2770e400360800335020048809a080249b00483c800608071db0007c8802008000f1c89218803a01e71400720823aad000ea08002,
  0x862437000110806c0810c9f0043a8807008001fd030a0880381000065d059e880060801855001fac807808008ef002854804c080006506a73480b6082257700006880e208002f500d83c806ec5b898002808005bf52fd8880d876d7d800560800d7904bcbc805208198fd00028880480269e804a40490e0009e055f3c019e0801aab01002880180804ac30384b880ae0804a7d00046c8010081890d0000e4803808016db01a62c804c0800949002db480080800089080008b27abbd0016209b080086080446f00299c8058080074b0033e48050081cec7001c048016796bf00056a21f0c00289cb2ec008c08095cf0027ec80280421bc011001ff8400167aa900001e080011b20cd0c803805dc140030024724000a6ad160001a08118130001348006088ccd10000a08016080252700aa4c800c0818413000114800e13edc0004c0800329064a5880b08726480064080177b009d8080500957e00076,
  0x8004a30d9568808e083d553000054801409232c001209ed8dd000010805a08560e10002ec802408041bf02b9548024084743b000074803608291f1000c20815003ba4004c00800061049d4081da0e082c000e87563000400804483000390800673f65c0002080006b1730e0805e29df540008080419302763480a202aeb000b809efa0004a2a1d84003470e63c00380825d650003d4801e0801eef007058805e08028ed0a949480ae083daad000060801a6487e4001808017b92b5ae480400804ee900089480264fb9b0003a028254005c08005ad027ed480460676380014080151705537080cc0800e9555c7c8804c080002907512080142d23c805ee0800e6b00174480540804e050017748312110930000a08007d30bc9c48006110a90003c2737c8000608000e5017cdc804822713c006cce7174000208002bd00bc80801611ae1c001e235e180044,
  0x804bad000e78805473052000d008002ab01b30080e40d17d800ce0268e400c60a25769000010824a080e2c00de080006703cb40801211064c00ea9b1d0801ce088062f000054807e5450100014080006b080014b0fb2e900b40803d4304af6080480801795014470802e0725ac001e080d1810037988056c3232c00180c086b90000048006081c85b00089080180210e00022055d9400ce0816903002d8080220e35a4009e52a80000960800617020a1c80ca1659c00444080055d46f3c8802c08025cf002e6080060802cb70649dc80b408130c1004234807e080048100b950800a8d372c002c073bac0108080af9900047c80f00800c8305584c805e9b6a4800d8080180726a708805408021c701d280800c08005990068e880080803a6d02c758801617fa9c001a05c468003a36b82c0002616480001c080002b058c088032a698ec00280507b4000e,
  0x80341b03cde8800a0807baf0004748026080124107c3488048c4eed80070080830b00076880021294e400d208017c90010008058080016f00d5908074dbb378000c04ebb001120809ac300032481a008021b500ca6c8012be3928008802e03800f8084f40b00038880de0553c4024c080460904444c803c0802c4104c91c800608003e51772508004080042701d0e880386e01e800d2132d6c00f60801349070958812604b194001608001910478b080720800617160c148018080184917be6c801e08005c902232080480800e4b03def080180235200018080121f01e9f0800c080120d01ff688264080009d8d195085246b8c18000c6079d0003608688bd0000948010575d3c00683a7c0c00220848487000090802c8179e8000c0801d9501aaa0800a08049e703f15c8012080cf890076088024a2fde0002a08071510003848008080011501a4ec802a0a62980012080a8290003c4801e,
  0x4ad5800222bd9c4000e2106f8000408bb90000c9b00b800da08097b1000b6c80ee091ed802de36b704004641fe200032080f751004bbc806403426c004a080118d002720801e080023b0271cc801602adc8004a081a66b0002d481da0811c5d0000d083a8080006d0493a080300805df1000b8080280801c2d01e1508026080028153706480040823b7b0001d480600826e57000474800201b2f8000a13bad4001e9e1bb8001a2c386c0034101094003c08001bb8293bc80300da42400920400f0005804f08000ba0594b4007808043f10094a4803e0800eef01d1a0800c08001eb04197880a201e73401a80801aa704434c800c02c664006e0818527000a008046058ee404d00800ae70023cc8082398b50006e3eb3fc00580800017687054801e8f2c0800120bbb6c0024057a8c005a1e15a80038,
  0x8045f500150c801e080937300e8c8802c2883d0008201ade4004808000a308000b52c9b7500140804847000ab4803a0800151080085900b281000c0bd94801c40800137080056500f62100420807af50001e4802e0800233051c0080500300e0003a08006650c5acc813408388bb00008c81a279a4c0027020862000bc07bf980004d04160001e1d6094001408055c900358c80900216bc001ece31200024082f10d00008880f64cadec01480800283006c6c802401b5c4001a0800a99005aa0800a08001b713905c80300c2a5400021200e800365327a400e2036df80200080055700447880fa08006c5002a2480380800a6700359c84f202a910000a8aa25400120800107028998804e08007e11550f48020030f6400120800c83006ab880040805fe300bb5080d883d600002a0fab84002408fd3c002a123bd0002602d3a400161843680050,
  0x829e75000088809c08000970ce9f0808e08044170059dc803008061ff01359c800223c8d0001014bbf0009608000fb189954801a080036d0aedf0802e0800dd500189c84400828d0500018480e20803f3d0050708086080109d09b42c81c608002ab110d1880300ff07801d4080195b00783080780803d03036120801e08004c10125648020038f540048089a72f00007c8048080116905122c800617b718000c0800509003e60804e08053810015a480548da55c008208007ed02584880380801d210010b88054080009704c300806a080044501368c803c08004eb1a4b7c84b826b5bc0270081cc9d000fd4801608008270025c880080801bef03f6c88010081a30f00109880cc0816d35002d3080500a69b3d000010802e080004f08000a709510d00200801003231be481540f477c00d20800af3ada5e8802c08008515bf0f0804603df8c0096080102b15e418801a0814021002a1c800410e1d4003001ae4400920800a61003b7880520201840018,
  0x81fb31000944801c08012370964ec811c058574000a0801091022230800e0ed7e40006080396b003718802e080254f0166d4807a080259f000e78800c0889c050000e0801c0800d8d0076c88060421de800020800647b51ecc83acaebc9400b408085eb00120c81b6053e3802cc08039eb01be20801c8b0ab800080809ba1004da88052355f440074718024007c237d7400ba08003d1004860800ec463fc0030353284006608075bb000658800c08003b378a040803608001fd04c62480041e3ec4000c080120d00d68c803c080d9f7003d14807208081bb001b48800231fdbc047802b38c0392080d1b1000340818002384000940802cb3009678800801f44800040801933039900800808005270d5c5080940800e8700c67880aed5936c0002080635f00d8c8800a06d4c4003c0800dcd0010bc800627e610000e036c94006a080728f0027608002850e14002a,
  0x2636400a80687b4001a25dd58000a094610500000c8020081d8bd0012d480521000061260190803e08398cb00009480120803b5f0007f0800a02de340014036a9400a6080d829002e0881280801537053168802203b46c007a08000894e68808004080cdd30014b880182d94c8012808095750021688438090a78019008969cd000018813a08a7240028080425301e09c802409e862700000c80ba0801c4b02794880a808009eb05290880de0803335000474800202c878002a0808bd9001394805e0800821006b28800e08049e500997c801e08006d9003290803a0801b47005a3c801408008db004664809408020470008dc80201fb2740052080f0e30009788008250418001c08008bd01d580802a080c29f0003fc821e08015830badf083f416ff68005a0800f6702de7c81dc0916cc000c0812c250030748076080031d0073c8803c08001750800305012a210032338e34000c05eb040052080011502f4008026,
  0x8bedc0010080044310d01c805c08000b5080028108aa0d00b8080009d0454bc800e0826a9b0004d0812c08077f30166288046096398500000c805a04eeb8005408047870005d0800c0800035069858805408017e10014708002140f8c00300801f49000ecc80286590c400a4057a24005a08030d7023f6081187aff70018608097cd0002ac8024060bdc002018919c005a6bea18019c1c1fd0050a080087101992c80560800755025750804208008c301d9248028080855d0052d4802408002ef1ce15c8014080040f00e72c800acf4f680036065afc00e609198d5000020801eb5d8ac005a0ba7f000365460c40016107598003c5bed20000e08000950687948072146ba0004609288c02003d20ac00660804eaf023ea88034080006708004cf026a61005a080013d08002e7022bcd011608000ad1e8780814807959000440863eef000058849ea42504002238a168001e,
  0x821e45000630809c851328001e0803455026484800e1729c000406717c000060898a4001a7b9c8000300800bb700416080340800905055a888042080d69d004ac481bc080187d00a7648056080026508008530066d101421d0afc001e04131000500217d000840223d800fa080470f0284648392a5c47000f4030f1800a8338da80008532c18009a08a53710000248044086009d000244804001fcbc00140801727007534801e08010210163188012af5b14002a12cfd0005a1f038400184894fc00cc10493c0046309ac8004401aea001080732700028981b40002608027ef0310f480b20802c9f0717f083920800949001ccc800408050b70054fc828208000c1080016113e6610066080b687003984807490963400540362b4001c08005a701e21c805408008ad182ae48038c3044c0036081824d0001e8806a0815fd300288c8020,
  0x801a510aeea0801408025ab0033c882941281b00030080420500a550801c05be4800180509b8000c110970001206db9c000208006c5023c98800408001bb02f04080063cd344004270e090004e08192af00057c80320800313085850802208007ed27840c801201f7e8007a08019310657c48052080b5870038d08024080032900d188802c340510001c53281800120810cff004e0c804e0a0ba800ec08005270bfec080400582c0022208012cd36cfe481805405ac0038080a5110017ec8004a06f14002c02d4cc001c08006bb01e474815808002e7020d2c80e25f55000200059900021015e1e000b40800b290b7d18800408000c50396f0800808007cd00cd60803c0bf558001c80dbd0006e025e7c000a080049d7b3cc0801208003a9021dbc802c064624001e047db8003a08007270546b4806e080410b013d0880ea0800d3f129b9c818a,
  0x802e5b0065f4811c94773401f824e72c0022030c9000447912d8008208013c305ea4c8072080082301098080180801319019650801a08000d325fdec8058080229102408480261de8e0001e08f9c9d000014802a080049d0f92b08094619068048208141b9000374806404de8c0026080248500373080340802b4f000b58801a1ce54400161b92b8000615423c0042c269580006081064300012c818e019f70004c08008bd014f8880440803335008c90803a0800aed2cdd8c83020800f310220d8801e080337301a57c800c0800a210164d48028080044500c4d4804408005ab0aa3fc805408006df1d097480640800f4309c6848012a55dd800440800b51009650801609b6c4001e080030508007c3004cc900200694580072a99d9c00220809fc1001560813444360800ac08001d30962a0807808002e303e4f08006080c18100167480ea7ef0f00006080099b00afec802c081565b0006ec8046,
  0x80808d0020088066080057740553c80700801cf3001ca4807e9c4f5000082f3f80002808000e508001072e8b1100ea080c5a100090c80c808565f100031480460c8040016831d7f003ae6e5ac40224666ecc00347f08cc0012a890c000149dff28004808003a10306e880220203ac001a08005ab124c7080e22d57e4000e0b46d000061dd5bc000a0803bc303a110802008098c90006b0804e228c7400780a2b8400160801fff002b6880f86341d8008208002410800493017a8501ac080204d002dd4804602eec000680a57f0018408056750018d8800c9fb07000300c78300014080038b2e85388082080968f000f3c80480800b11080acc80aa0804b1302eba080120800cf1001f7c801808008a516a0248058081394f00404482dc08004d500d8e48122090e5d1000020801e0808acd003f448024080a5c500017c806608033410047b0803c0825a630003b880b409b0b0012a,
  0x6f70c0007624e5ec002a080151116080080c608031b100faec802008a4dc7000064804827c0dc00780806aa3007ce4800c11f58400a60804d1b025e90800e021b44001e080009d08001cf08c379001c578040003810b470000a0800727044844803845c5ec0018024aac0024c47324000608005f3003958801e0803aeb01a39c801e6cc0500046278f94003c0202ec0002080086905c678801c03471000f20800eb1008054821030a034064208013ed022eb8801c0800c1102c3d0802a3b2bb40038080691700038c80a2090b12700002880463c9bdc00086f320c004608003b927fae0803808001a559a1908046080003b080030120ace50018ceb8e4003c22692c001e3df5c0001808003fb687930801e080061105dbdc807a01ece0001c0280f80006080263f00cad48086080abf100bb908016336e94000603b178004e080238301947c8002,
  0x802b7b00385c804c0c9234009e0802fab0004d0805e08000c137e15c805008198670000bc800606e228008e0800a9332fe7480e0081507f001a248258090968d00004c801c080bc830044c480029b9360009648be34005458621c0034081e4310000b48050080135705fe9c803a08004e1cd317080480800b93797e808084080e8db0003188044092590005470d04803f60800b8d091864801e09cf200022ce26140026095dd000a008002ab1b16b0803603728400cc082557900027c800eba7e70005a34459c003408018710042e4801802e83c00180801c3d1055c4809e165c38001c0b31c0002008000fb0bcc0080b208001d31866b480a2020f58020a21750c005a15dc500030085a70008606e4d4000a08005ad111ff080380801fb50078a080120800373004a8c80fc0801c990286cc80581c1db400d8095ab5900000c82700938c40002,
  0x81855f000f0080182e7f10003c0804adb005b0880064acd24002a03cc48016e0ee29c02d60804813019ef0809c01f428000208017bf004dfc802a0800281080032b0069e10004080860900067880022e4a8c00520807c1b000210800808005810047e08048080229f09bab081f6080123703405c810208d21e1000060814a0808ca7000684802a0800377017f5880082850380034042fc000324a8ed40010080112d010374801208003d1018738808601acb4004852e95c001e024340001e0737fc001896d2bc011a080055d0438a080c60805b2b000dc481ea0347400128b4ce50002218b3dc000205c0f8007611417400786e25cc02fa080064d007d28808c08003ad0058c080180807cdb00a4f0801808001af0800239008561002e0811f510000fc801e349b48006e0efe4c005e5f931001ce0811f2d000b0480ea1d514000080801b731758b08066,
  0x80044901fc9c800609f9a0000608000e530cf94801e084e30d0003c8804c0800035080004704ce01007811b11000780802a25007620802a080556f01c86c800208002330379b8800a0f27fc000e080154100645880163b964c0026093820003c0b069e500000880dea378fc005a0800ceb003e0880d20b2a0c02100c8b3400962b23380016080252700c8dc86867d5cd000220800751016434801a080266f0016a880520800907003d74801e0fb688002453f4f0001a04ed0c000a08d1bd50000188006080166f00486c807821852c003260b2d8005809d1473000018800e08003554a21248024080bf5d0084ec804608514030003a8805408043cf001c80801e02b4ac003c5ba85c00501a5f9c004c0803b1100042c83860ffb6800d606f1d400500bd7240076081d6f90005d080240e9ad8004a02149c00242ce5f40004080024b0237548012,
  0x80082900701c8012261610002208002810065948024080138700159c80480801885014a3c80180889713000084840e10de38012e080b71d001954818c05aa3c00540802cad003554805e080454102bb308002080690100a15480c004088c001e080bf870009d080580553200002080b6e1003284810208088210050c8803c08008f9218360800a0800acf0052bc801203046800ae080060d45885c800c4c776c002408002a50112ec808c0938f6b000014803c080045d2c9534805808001c900ce4c800608003ad008d60804a07c80400041a1b0400a208000ef0b3d0080061692fc003202f710005408b7d0f000038807c0800a930030308014027bf801c6080a53b00036c818c0554ac01680af61405c418363c001808016b500a344805608000e3016570801808000710d43c080100d3020001a0860e890001cc802a911a0800340807a27005c708024084f4ef0003488036080028d552f3c8008,
  0x538690003a0800a611e01a4800e08009f5006dc08012080254f0126a4801262edc80012022d84001608000e308002a102c0890014080033d0f0500800a3b982c006e0587f0014e052bcc01d60270680088b5399800200814321000178800a1ed11c0002080050b1b82a0804e080043f0800617005075015a0800b51003c30806e0800757030394808e26aa9800309ee668002c2d2ea0004c14071801100800c77229fe8801c4f25d000360368040014058a2c013e080024b00cb2080fa090a74021c080009d03b7cc802608062ad01db5880b808014a104321880240bf91000021d5e5c0072455758017a087ecb50000c48030c012dc002a0256a0006a0852a2900024c809009c18c011a082192f0004c8801a0801b65012764800c58642c001c02844c003208d7657000050802a5a7114007609cdb00002046c34006c,
  0x8351d70003948136081eaf700045081e029ee3000502bee50000608024dd00a4e48012178120000c0804cfd000968802804b4f8001240977c00240800bb900758480f2080021d3998d8804819d2a8001c984360002a0800737009bac807e0c63f0021215c61402c80802f4d005c1c802a3239b8015e4932f4008a08004c1016be8803c0e1500000a096bf4003008041e7004e9c8086080074b008380806c08f509f000028800c0800133029330801e0ed5cc004608003130fe1488012087813d00012c80500800359006a0480120a86e000ac0bb3c802107fb9d800a208002810800293010be5003e080571f001fa8805808001331b28f8800208012790025dc801001e3240132080004308002b31a7c91001a0801777000c9480220800b89707208801202e62c00080843a0f00035c801c083ce990001ec803237b1d80036169334006408012fd007494847a08170ef0003008158,
  0x479af80064529050019401ad2800040800061048840801a0800fe90019cc801e1bfdd0002808011470c6f008014080020908ee08802a24ba1c003402948400120e1f78000c08008590057608060080020b01f020800608099e500183c80120a6fb0000808004cf7f86e0809a0c995401e870138403220b896800ae023ae4000c031074004e1b8ad8000221cdac00ca0e6070000c08027b900334880320803a6700a0348018160e4400360807f7900023880f009323e9000038825e080ca09000a34802808010a301ba8c8002080245f02e298803a08002ab2b3d64807475b9cc00400802225026ea48006080397d006000801ea774740044b71f84002e08009ef0031e0802a08001515b890c802c084c78300025c81fc080026b0292bc802a2547a8000808004251ae138808e0a03c4b00000c803225da9800420801aa7174b0c8052047250010a,
  0x34e1a8005e1af9c40012080085f029958804208007db1571948020080102b379c54805208023a700d050800202f32400540997840006080012508001850198c900100819edf000348801207c26c001e1574880096080025f0231b480320800c4154d0d8801001a08800128c991c0038ccc7e400e808001cd35eb0c80fe0800cfb1f145881200a323c100000883a206329c00061fb02804c8080aceb0004588030080082301db788004080018d080020904032100122c5a7c0006177ab0000c08005110f92b8804868ede80048026328000e082662300010c800a080e1ef004248802a080f01d000b7c80261fb5180010080bf8d003708801e0800a9f002eec80060800175750a8080a80800595004e30803c08022db02011880200c4f18003408001f30e7c90807e08011ef01530c8014080d0bd000634800c1bcfc4000408000e9019be4803811e25c0070080022304e81c803eac7f0001a4,
  0x800373740730800c08005fbd354f8807808029d70b9b98803c08001bb226a708006080327508f0348018080025f00a134801e088de800441d57b0002e068e7400f00800ab50077ac82b40b82a4016c080156b016fec803c080078da2612c802c0800373006e2c801808b6239000094800cd907bc025610e570029aabff6c009007c0440026063650000c080f4bd000178807808204670000e8801202dc9400220800eef008a60802cce61c8000a049464000c60ff5400140800e1d001bbc80360292b8001e080ed2f00013c800a080e4e900391880300800053443358800c0804d59040080808a03f18c0026087cc3f0000a0803a0bc67c00e60800925002d2080cc08048470342f881c2080b66f000454801c0800fd921314485e872d1040074080d50b0014fc805a0800c0b002c208070080055147bbc0807202205c000608004b100915080181711e0006007d8200014,
  0x8004bd0a142880641acbb0000e0805e21005d04800a08004c71024e0808615a9ac00ae0802987003e1880d208003e50d37448442078390009220c9ec000401e9cc000c0808f6500332480a8080291107305c802a02aee8000e080b17300471480546729dc00480802c41015994825808009e33429a4824cc437fc000a0803b03023b98801a080552b006424801001ce5400060803437000708801885a298004e08027af0005f48008080309101034c80de08018c72373408010116220002a085a51b00003c80020800827002ae880340881a0001e0800af30155c480a40c383c03ca08067c10040c8814c6ee330000a0241bc0066a1da500050080585d00323080960801c27005404806c0894f400160d21800030080023b06996080180800c6d37db5080e4827808019a0800949014504815c08000e30756ac80360800b03021ad0803c1dc54800240800d030187908070,
  0x801b55008d788080143c7804500801cf300428881e40800f6b0015c0836608013ed02becc802a08042550367e080140800fe90e2f188030561a48001802ca28002408004eb008420801e08001f30214ac803421fe1c002a08023b1000af88048042918000e0800e5d008c54803408038470075e4806803404c006a080c0050004b080260811bf10001ac8052080144d0249008054080a937000468800e0815c1f000254801e187c00004608792d7000024807408004450cc874803c05afac00103ea3b4006e080345700d77882800407b8023008005d5189778800a2128d40008080179b02af348022080187f0503d0816445df1800e8180000d4cadd88314080006b08001df3c56f1001608035bd023334805080c2e4004801d504000a872520001a081982b00013c804c080265300171c8044080018d4cb4dc800a02f448000245aa1400be3d2d3800120803bd10025ec802a0aa0400074,
  0x6723d8000c080c2ff006270809e60b45c00dc58c83c014604a1100424080059f0119888068080044f004988800a0800455004ecc800c0304bc000e086cd970000708100abf810001e03d46400080800c5f6cded480180813f2b00022c8016081b4070001c880386f0068000c08010690b6ae0803408042910171a8806208005d55353c4808208002c50065d080200793300024080bd0d0033688066d3a69c00a6080472900039080720801db700e874804ec75ab0006e021afc055c080095539dc5c8314086137f00008c80280801279064bcc80020805b0f0003808006056efc004208059990067d08024087169b00002880a00809ab7000bb880089c198800180800265016808802e246f840024047b5c00541539cc002c080138b01e0c4806a08041150003f0800c080115f001338800208481670001dc808408673ff000094802208004a9217d588006326844000608009250037508084,
  0x802f4d0013dc80f0080637f001a6c82ca94963002f40411f800a036d8d8004208049b5035dcc802a07f4d0004229862c007e080057700a890806e0800a93008e848144084e87d00007c802e08080ad000c90800608039dd0641f4802c080a22900016c801c01de1400420839b0900033080060802e970a54a4806e08001df2c564880820800cfb065304801a0801bd700c490801601adb400260800b1b0081888058cfde1801a623ea74017208016c30a7b988014080023bc65930803c080032b1bd168802208012291c743c808a05b14001c20814783000204837a0802a5f079d48812408005f30174008008082ff7d0000d080460368f40026ba1c88000c08016d301490080340c6d080038084b3ad0002a88004080028d3915608068080d39700053080180802f75033da0803a112f74004402686400ac0800137080020b00bf05024c089a02b000024803e080746b00345880040800a85053af0801a0802159004574803a,
  0x8009230a834880480798d800cc08000a7083250807821fcc00038bbe8b0000a080002909bc1c809e24c880008e080061f00b25c8168afe5c400660238680042080517100054c811c0890b29000044801c059de4004a080b3a50061c080300800167018260801e06c94c002802b4f4062408022870024b480b40800b290066cc800e1e4f2800400818c6b0002e880020b59fc001201a1a000100802ed3015240805c08001bbc5e1088018105f980018572fc8007c08006ad007590801a11b9b401d808004b128b84c804e10ca1000c8084fe0002212651c004e0801d750fa8c080860f0914003a0504c000320800277016244800c080013d08001c10266a50022080dd17001380802a49bf24000c08085ff00360c8002080006b02dd90804208065e300ae74803a0806dcd002e38804a21d96c00120802c2f020120803a8a144c001e84ae300056,
  0x3ebd0006606b33c00160ec41801b8487ec80394080008b924c6080b0502cc0000a080151734b6fc809202be080022080550d02cb2c8026080496d033b1880300808af5000fc880040801a1123ffd0803003531000a826dae0020a6678fc018c30bdfc000208000ef0119908022080374f00171c803008003b90044c4803e284210002808032ad00a2c080140675c8000402bd700002092012b00001480300d82740016080029300708080cc030df80024080030179752080980800655008450803008001f702bed0804005ceb00056b2e83c01560801e0b1a87988228027458004c0800bb900447080180800481013320807460e70804140d1530009442d458001a0241c400160801cb503b8f8808a313ca4002a08008adcf1020804a08030a9004d8c80181256a40010087a82b00015c803c5433fc00121fc2600024,
  0x8006a195d604803608000b30739188010afd2f8001a083b7530000c480040f0f0c0018036f0c000c01a22c006053cd0c001808003a901155c8050080187d022d2c80106b349c004e080f7f10024488006823ecc001a1e5848007218c974006a037050001208260950010748054040f440042453540002c024bc8000602e15c0022715ba80044080136d0018b08160050c70010a595874004c0854649000324809c82baa4015e80435004780807a2d0006c0806c0800e3b0016c88006be839c002ca990e4002a11be5000dc084351d000108802c2369600034080d991000348800e08005a7029e24803c083c8bf000074803a080035b134eb0808a7275cc0048080011b1a9cac8008080bb970003d48004db39fc0026080d393000ff880ba080540d0094948054965c54010c084411700012c800e0203a80054,
  0x80027702469080cc023b38008c3d9b80000408015910445c880f289fb54005a03de2000100801229101940803e08003fb017e34802e53071800240e8b6000cc0313680084080006d2a3000800c0f85f8000c0353d000360802d9d0025748072b6a480011003ab20006a112e84002c082fe550000ec85b80804b1300b3fc80be08009350292f880560880edb0000d480180e6f2400521d35f8001e06fc84002a08004a3b00688808a60d43400c008003f5068b448026080016100fc58800a0806c6500056480aa0800577005230800a526f5c000254d588001c0801b9d1fb8a0805c0800e9b0802b8801c08002958708708066080b53f00059480601c76c4010a09133090000108012080015b08002590183dd001c08003730358a4804408649db0001dc80c408006bb7177ec80ea846d50003c0800089080025f047539003c0800e1d09dc208032580b7c0540c638d4018c,
  0x80065bcbd648800842b378006c14df50016c093d741000018804e0e856c006c1303740524080bd410001fc804008011a50389f480200806e3b00f42480960217f0001e18d864000c04d08c003a08002cf08006fd00985900800800161041c488036831064012a032b68000e0800c5f0279f4802e045ab000020863bd5000044804807ccdc001c0801471368574805a0800239509fd080080800e3b01cfc0808e0801ca50cf564814c6e59e4010c08000e32ece2480380b012c00225c3f40004222dd84001a1e6758004c57d050007a8ecb0400340812ccb0004bc874008007cd04540c8012080040918b030800ad5813c0084023d8400140844153000064806c0f86cc003435334c00307a24c400246dcbcc00240d8cfc002608024a10e9450800c0b5928001c080058f05ca6080240809343005e6880620803f8b03ee0c8052,
  0x80045501b64880080804ac5001c18804c080044537f980809c0800985bf524881a602769401500643dc024645277000dc3ecbc8003261702400340bd39c0062068ee8001c31c7100072080157d04ac1c801e02f0700048064ce0003608043cf014c7c804808009d900bf7c803608048550003788018080044f0931f880fe0800f7f08d3dc801c080069d00344480324189d00016099e1f100000c809640bc48000c01bf00001408280930000f8804c080122310af4080080812e2f0003d080345b6698003008081c700139880a4152ce000660fa22c04c20800a8b11c1b080b4080351700555880760800115b3b6a4802a080cf190005588120121128005a085b5850000b4803208015c5011210805408083b10008a8803a306e6400240800e2f4409dc80140c190c0034080030102583c804e0803ed7060e408104080179f211108802a769e04000a045510000c,
  0x2fc8c0028a1874c004208003770c7470801208005bf0033848020029edc0016080164f003f608056080062f00369480524795500116080023900cc6480660800175166d188066100684036c39cd34004c0efd5400360613b0014008161270005b0802e3b3f040044081516d000164801608c937d00006080b01d7400001c02278801280802683020728800623ba2c001e08000d3016030c03008015d7003370802201ebc4000c08057a90008c48026080109d1d6ff880940b1300000e6a72e4012a080007f080094d01c591007e080728f00023480140ac34c01ae1bc030008408009710b209882a008019ab009ca8800c0810fb5000db08008021b20002a04299400240846b790001cc807208000a701642082100800b4720240081c20531f4008a2155e8004008029e303e68880060579cc001402a0bc0004080c3e300018c80300803b2d00b9948012,
  0x5e0c6800a80e61a8002a08023c50649ec807a731ab0002839a7400344086641b00005881ba08020c3000b7c8018080002f082c148024080170f000bf4807a15aad8006c080009d0ed80080340800fe900193880240801e4f047730801a0825e490003dc80460802ba300321080080802f270047808066076b9400f408001c901dd8480a46d5304002a0801ab9003130806056a8b0000a08004e1030ffc80b4080004708001df289d1d00ea023ee0000e080001f0eed3c81c61774f80006080f2bf000114800c8136840050080004308005b303ec75003c08043af01a20c801208000970800449050289000612f43c004c0806c5901c3a480e6080020900cd2880940808dad005b80829a1990bc02a8080031d0364548022081000f005148803e03343c00cc20f66c0058080804b00336c80aa080c64f000c2080060696d4002a080008308002871787c1000a0800191783bc4801e044bb0002608089d100316c80460924b9500004882ea,
  0x4820300010079fb000620802573000de480a60802bcd012e4080061046c400c6b02158005c08006ad9b611080280ed720003615c5f4003c0800bcf00935480a4080058fd2c28c817208004cd0039f082dc08004934c5b88813e129edc00d4080033508003a900774501300800a99d5c264802c02009c0024080c7630001c48070088501900003c80660801813020ef8801416c160001c0582780020100768000603d564001802afac009c080027737813c808208018df1ef210805c10bf58001216336400de07c588003a061f8c000e021fb8000c0805689006190801c02c6b800661f86240140b034f4006c081607f0001ac80660804fdb0161d8808a08002dd037c6480100811c3b000eac80ba6236a00008080999500317082827698ac000408092e7006f0c80cc05255400920800b930132f880540800281100e20800a08024af00069c8012,
  0x80a1ab0003f08020022330000a05463c0068081b9d70001e4801cc3c93c001a036f400006080071f00343480c64aea18000c084ae79000170802e08002ef1641e4806c559e9c00f2080020b4035f8800c70ae6000060800d852af0ec8040060b64006630127800f808002e301fd9881a405cc5000940494580090887d4800a408018ad008e4080364de6dc0010082ee670001bc809608007450458e8803c050f10005c0801a89006a18849ec2e5f400120800329080049d0064290016095832900000c804819a45400060801af3003ed080080800593006b20802a08033b9001aa4808a08006d305351881cc082cec3000060809803b330001c9b59680002083468100015480160a5c78003202fdd4004e503e5800167f0aac00a808003c70043bc80c2023228004e081bb5d00160c803a080016726077880020732ac001c0803cdd00d7648026,
  0x1c1fc0084097f87900001482f2086f77b0001f8806e08002d703d4748010080064d295af4809e0ff9400016080062f00c15c802c2950ac001e0803c9700068081e01909c0002808045d90374d0801a0817b9100010480400d0a4c00420800017329538804e8cea640084043ecc02881b0504003e08120f5000398800c0ed9700076080006b0dd43c80320800b1509506080fa08003291de7dc801208408830004f8838008106d90003c880101b9e28002624efcc004608012970030908020036f10001c08008c30400c880840832e07000870805408000d3057c78807e08055e701179c802c0813dcf000bfc809c0800049080011b4d4965002a71d538001e02968400280800eb107866c8030082004d00012c804e90b400001a0801d9502e54c807e065d1000f40fb8680786546a8c0032032708000a08000a7089364800205f0e0004807dd10001c0800e1d0081188024,
  0x800d0f0395588050080132d000c08801e0801ba7001d2481fc0800067028f7483a805466c01ca990b00004608019c701ca6480201104d400a6bef6680018080279b013b188024375a50004e0800abd05afe480022fa490003a08191150006b4800633d1d0002408005ad28af2880cc02ba10002c0800c91003988804201e11c002e0d996800140ed8500018c9eae0003a08003a1007584800808005ab004dbc800c0b844400ba080397d0024508036080349d0025c4850a08003b30249d0825e0b3cfc014e0982f8004808029ab00f6d8802c247db0000644203400242e91cc00820d82e80048954fa8003e0803d190024bc80280800da305d06c808ac3973800840b0940004e1f3b6c00420a3fe0003c08016ed0d89a880360800a1f006c548044129d640004080065512365480141b6bb40004649ddc008c,
  0x84f2002a60b947400ac4f75d4003e0804c21004a80800a0805e130110f4801408181810016cc817208015b50028208012080329f04410c807a080052f0042588030082db39000598803a066abc0284cd142c00b867d424007e0801fbb00390080a825a4f0009606c414000802db54001208003e500e690806601e76c0022080010101a4c0806c39670800a201cdac01b206b14002fa0801615007db48018080484701ec7c80b40804a1d0018d4801c57c6fc0002080024b8a549880100802b7b0038b880303d90680002743ac4005a0816ef1000140805287d6d4005008174d30001b480e208005291c486880e008001df07eb98803008024430ac288805817d7080024076da000b00800061039940809a0800269080031d01623d00320819f5b0000b88004080f93b0001208096c486540018b20404006e05ced80012080e1ef006eb4801c0469d4002a,
  0x8044a5001d90800401abc8003801ddb8007ebaf9640126041350054008001f3013db08004020688001201d484009006e5a400120801607219720801a144f440010081545d001674808a0816223002358803c080150b01e9c080f6081b3ad000e1c80921294d000e4080161900428880700c9e88000613617c000e19ed60009027f4400070080033707a760802a0806989005904800808005db05233c809a082f0470005e8803608007730143948032add00800a00c80b801e2080009702cfec80be0800f59001ab88008080274d085a0880badb0c940076085c725000108806e180000bcb2cf4802e080012502097082ae08211e100084482d62bbc68004003f1680056080026b0b804c803ace3028002c03d750001c08000c703ed7880440826d890000708034103f38002a08004bd27a98c805a080a6e7000a20803c080a76f003948808a08002090800617008215007a,
  0x7caa50003c8abcd80016082b93100006c809e08199070000d080960bb964017208002390426c083c802a0d000a2088ded500001c800a0800b6f0024d8806608010210038c4804408062ad0005548010041d9c00660800c9d1f86788036081548d00057c801a08002c520618881ce080312d0143a480e20808f2d000978803c0800607339420801a044e3400d25f844800c40b8ec00018080015b2cffd080260cdf74f000004802a08b570005408098510072e880ea0832def00005c81663e4798008a08003b303e49c803c0815a990012e4802a080010f93c76883aa0800599002b4c8028080179f1101e4802008002ef0703dc80a030bd6c004856b7ac002a08005ad0057c080540804e950009a880062a438c0026b20e40000c79f3a8006008027e3004768804e0272fc00c008416390002bc8292111b280050081156300032880060802e6f0a98a4804e2acc20002e080c06d00135c801a,
  0x8006fd15c63c80e48046840084507264004808005d50b27ac809e210fb001f0030c9001e20800ef9003e44800c080fe7b000524802a020de0005808008cb007fb0809208009a901055c8042ab6ab80054ada26000d60800bb7661fec81ec0306cc00c8080042d30330480420804a410066f8805410b92000041748e80074080050b1c6a908012081c8af00010c80827e1998008408002f9007c8080068c87dc003c061404002c7da34c000a08343f70003f08092224cb4000a1c1448002a0814083000144808008d24cf00001480f412b5bc028808007eb002afc84a40d0d04006608d6de1000018802a080481d00036c800e080197906b518802a0805293000e74803a2a4d40002a0840f7f00012c80180b712c0068994e4c00543334f400785900e4000c0801b4709b434801208001bb0371a8804e5b5af4001608002a505e2f08050,
  0x8909e500006480ae03a5e0001008009d91cae8080269ecd7c01547bf65401da08002f9c890b880c0057f48006e4098dc00eed63f2001fa035bf4024044d97400ae08e043500001080842e6f580066031a3c002e03fba000240811213000498806208148010009f4803a0800067031920801e0825cd90010a4800c0800c73001e9c800c0801e13001a94805a08000b5080052703c301003808019450009108004080b0fb0004f8802c081ddbb0003b084060801aad02337c82f008118210008d4816c048d5c001208fbc800320801f4b136a54801c080003b080006d201355001e0800e750051908018086f400012682b84002a080245f00076880240802ddf002580803007d8e0001a1b69640010085191300003c8002080504700396880b43c0a6000120800c25001fcc80660a4db2f000010801e1f845400240806f1100560c80c0080006508f6ec8016d43f4000260217dc0034,
  0xbd0780072083519b00006c805a08011a10010508026021304006409c48c00f815fc1400ca081698d0007f881d008263470001d8804e08010690a8de480300803b9f0007e4805808008ef049644803e1ff45000120695fc002204081800800806b27001fb880e408001b703134083cc0801697010dd880040805c770002a0803608039b3033d14809077760c006c2ecfd4001239e44800020800f4d02e234805e119e680102035c940102080003b080004709a651007201d97c001a0e5e9800480807b4f013438803a0809bcf002184802608098b9000b0880720800d8d11300c820a0242f000060802737032f3c8012080081501c1c0853408006470a6108807008001af02dfd880240801f01002310801e08001b7030eac803208002a12cfff0809638806c006a17a210004e11253c0048517e3c00120801609002dc080020804f8502b42480101af61c003c9eaad40014,
  0x8270a700008c80280803e810199ec803e04e938000a08373c10002f48012077880002a11f7e4002608001a501c2a0808a209d2c01f6056d60001e3f861c06020805f7701b5608004039228006c080ecd70012c0807830000038aeb70800c043cf80074080006108000950f9231004c67f06800c6a129740042274ed80014080006b064c0080040866c23000108804402d230005a08002930be9c48054085dac300002c8058c7098c003008024d900099c803205c2600048080392f000e30801c080031302a378806c0801505036f008006080059f681534803608219970000d8804a08af36f00002c8042088847b0000b0806008003590060b081ea080154101de14803608002932eadf080841e412803e008001e708002bd00a799015a391d34000c74db6400080802f0b0005748040080c0b5002ebc803c081c14d0001d4800c09f7d4001e0802a6d0907808008080285b005270804838d220007c,
  0x3c2a1401980817fc001ea3348000d008084830001e0801e0801b4101ded4802a08001750133508120080bee50004b08030682830018008015d700b4308062030b2400400805c290059f4807e104eb000440800a8b00e69881740b4a0001300804e91001aa0804a080386f00a6e4817e080019102625080800800b9b6df55080040909f75000018800c08006f124a050801808003973d2240801a0821cd1000afc804e08f71f500001080a2080006745637c817818414c00aa0800e8f06632880fc0824445000070810612fb0401440805dc10011048048080652f003ffc80c264f41800283b998800121b55ec00b408000a301a37c8098080733d00089c80049a8a5c0042080017b08002c50209d1006808005a7024ee0807808006c5002b30818a08003fb015e3480b60477b000ba0801ab1006784802a0bc978020808004250a0068804e0802b3d09728480802d98d4005a0874b730000e880900800d550105f88012,
  0xdbe8ec053a0801115064b1880123cfc2400320861ad70001a080240802abb0033c8802e0696cc0008083429b000454801e0820a190001d080540e8b28002a08010e702203c8018094484100002c80248405b400d608002590188708050080114703fa30801e41ad6c00241ab034001c01fb840042152130007a0819bfb00107c802224f768000e76bc44002808035a100807c80480801933003264806c080d97900858c800e0800049080013d03fd59003008004e100642881240801a35001e6082407e32a0008c0812dc10001a8849e035d04001e0801607021c508070083e04b000150801a22a6fc0016165b70001208008e1008f04800eaf07b000420804aed0006c4816c480a5c006e080094f02d9c8804c7148400014970fd8001601bef400c64d7360000e08001f70b69b480582ab0ac00360800d87006468803808000a339924880d082c2480056,
  0x35d3c400122ed3f000ae15b6e40006021c9800ae080f7f10002fc8010080c32500519c8006080006d040fe0801a02b28c00300808f3f0047e48016634b6000f208005ab003e74807e08000530800281078f81003c08040df014eb880061fba040004080084100c144801e3c9198003602a444001ac13ad800540807c69000950808a08d4c6b000014803a08002830086b880740800313b78c0082b62c73cc0432217b3000085867e0005807fa70005408005bf01db38801a710a0401b408018c7003ccc8042080ab730009d88044080076d0027e08040110a600006080b27b0001bc800e022dc8004601e63c00561459c00018083537b000790801e045014002e4039f8001a080008308000c5308bf500060ae9e80094080015101ba50801808009071b32a0803cb796a80272385c7c00460826305000288810a0804e85004c948064a928ac0120,
  0x801fe70628848064527c34002c02fa040042152b4000160264e403f6081023d000948809c083dbcd0000f0819a8afa3400160810d210024f0803c080aac5007038801e780954001e0801b250248a08192080075501a3ac804a0664a8007c03d170011408016f90ddc888072081663f00044480149c86ec0006080adc300895080480806965000460808a0dcc3c003c208694000a066900002c3325b8002a085ed770001348072080e4230001f080724676240006021880003c3a23f80054080009d080026b0fd5e10096075b3c002a0ec8a0001e080a6b50022f4803c6ecb5401ea08005cf003888807811a0d8003c0b8530000e0bdf3401a80800a3d0021b482c608024af001e68801008024c5006048806608000e3080018d0515f5008c080787900404c801237f1f000d2081631f001f3c800a9c68e8007408007b500daf0803a081f5890001448044,
  0x80202d098e44803808004630988dc801208000950393108066080194901d34480a2090fa001d20228840032285da8029a0800b890b2ba4813208002410084808028714d5000a405c318001007a6e800360800c5f040f5c8006345d50003624881400320800595003f808004467a48008408002bd05a4b0803c4fb3480068083a31900045880040811617000120805445b718015e04d5c400d80e91a400c408009ef0083348008028d2c00160802e0d0166f880922ff74c0040080395b006e94848e1fb7d8000a080077901a5a4807204f110006c264798001ed175340026120a7000545c54d8003a080a3a900159c808008008cb003ee480ee0800ec30248b8808c08016e1000ee080fa1a24ac0174080123700b7fc80b6529bb8004602849400080ed4f4000c080049d00863c802e083281f0000d8800e0c4e51d0000048024,
  0x8006d30225e0810608001df06c00c805c0803437000cd4804e08212cf0008c080fc03b288001c08002a5025530802c109bf80018089c18003c080993100ae708036825724000a080018533111080120800e9b1579bc804808070ed008a3c803c080232f00887480429698a0001808027d10014708008080319f0062208004080055d0083588096080a30100be2c803c080189b189c9c8078032cdc045c0a80fc05040800829004e24801e0519a8006804c958002a138634001c080c81d0003cc801808f043700005480020b27f800040805b2b00a2f080422ec55400440fa64c001c1b312c001260dde800560809ebf006cbc80600803b2d05990c800c0800d4f1be854803a0814261001d10800880c180001e08f6af700001c801808009e300a054804808000a303dc64801008000c13d773c804a08164a1000ef0813208000e9080026b015a05004e082f3a7000ad080b80802f5100ada0818e92e9c40040,
  0x808c0b01170c804803233400544b96cc003808e2c40030080007108001af1e709d006a05e2a80074081c5dd0013108004080007108008bd02c569003c08010f3001170802c08d69800be0ab18c000e100001f0ee00081de0815a1f00279c802608a69800520822c750000b4800e15cff8007e0801d99000b2c814808001b10a8ef481461c43e0023e2e662c02900811539003ff48042080062301c70080220800be960f624801408030bf0008e48010080d36900189c8066080119b4838b8807e42b6dc000e08004cf007f90802416dc180010618af800060886e4b00012c801201c5d8001e0a5a61700000c802c02b5c4003408022250299ac802c0620b4002808007e15808848066080002b15cd68808a11ee840074082247b00034485f802da4400260801505069f50807c2b38180032080150b084efc8004448cbc0068080285d00065c80120a52f800582536980014,
  0x8187610000b48032080179f0bc9a8803c080458f02e270810c09d4580020242c7800340806ac100027086f013f7100180297d50002a01aa840056080a0610004108012080b477000224805e0805d19000cf080aa03a5f4001e020180004608073c90071c4801a0800295006ac0802e081f07f00072c8008082b1ad00007c8012080045d0151d0801e082e3450008d480760800373087a08804a08149a7000fa48012dd83d0001e0800cc700141480400801aa70092ac8074235dd400521a9cb8000208f9ff7000034801c080101f0035f4803e0832fc50002b080120800455024b7480fa0800851002b08806e09e86c002a0804b8501bc68800a080002b08000c10fdfed0008080da29000d04800a080448f046470803e62392c009a08009c701506080ec04458806cc1d287000880806949000d208098081c50001c084b2150000788008c20af8002e0cdb8400720882a8002408146290004e08036,
  0x804f190030a880140933c81000010804c08000830caff8810e04c2fc02ba08104bf0000f8839c042e30002a03c0ac007c0ef544003820f4ec005e08008331ca478800608000a33aa3c480b008073e50006a48096d2e9c0004608011ef2cbf8c8050084b0c0048094aa1b00001c800a0802867000c90813808000534011008062080055103eaa480281bbf0400665d972000320ce3b40078112294001808005f3007ccc800a063a98001874c98800780809409001c38810edc5e04046808000950608c4820a080013300d57880120800a31378e1c809e058108002a080226301075c802a08000d304a66080780800a7f001f70802a0800c83003f048078a58ccc001c080ff6500168c800208001510fa8d08096095b4c00720804eb300d7e0804c08007f70a44188008080155f015e08807608049e500030c80300ad29f500000c80020805ca70005c880640800035080049d0f3a2100027ed3540058,
  0x1b628000d208109db000284802808024410021b48006080632f00678080020800d2102f60c80220800a97001b488078850cf8001a080017508d34c801c0802b9901416c802a080004f08000e548bef90026081b01100021480ae3f63e0000c0546e800221458b400ae0806557010e48801a08008ad1f35f480d609f25800262e00f400229a47d80006cf13a4000c08069970003548078080d82f001bfc804208000fb4e936082641cf098017c6e91a00126a46c3c017a15bba00078914c50024405299800b6023f44001208123cb00032880b40a95700010c09e70007803a3200048047a9000320dc424004e0800047080010785e071001027429000120808fb300dfa48038080e2ff00244c803c0800abdb197f4809031ba0c001208c5a000b808271fd0005d080080801e89001420802e080062b4fe51c809c043794003c0826c0b0000cc801e,
  0x80362301f1b4800409a9bc000c0800e954a2734816a0260a800a272ac6c003ac0ac80002608004d5012e44801e6f966800340812d730001508006080dfd500057c800c908ae40030024d8c000e08011050013708048080048105e4608010080003b08000957abd41003008b7703000060803c080b68300187880182b9ae8006c0bb9e0004e4ada5c009608000652920088176080041906c08c805807335c035a08000951479d88024080060dcff60080084fecb0001008000b50580508018080018d01aa6080120800dc700fb04801815639c004227be38005a081228d001a04805c08006ad093bcc805808018e5088cd4801e08020fb01bd50801e08382810001a4802c1bd1d4000480453400a408005fb05dfc4803a08150e90019c88014020d50000a0599ac00120802fa5043ba88002080017b075a6c80222b3a100006047a540012080614b0005408048078e100098,
  0x80019908003d70340910006878f14001808081bb002f14800c080293f00094c80040a7583900000c8006121038004a08003290081648010080307d0029f480d2080004708001cd04a1f100320804c21010acc8078099c93300001480180808483008c54808a01b1b80012042c5c0040084dae30001148042080124125c830800c09b6e7700001880e66b98fc00f608003f10093208244080419300064883d8209598007a0811d670002cc804c100001d0e5434807208009a900bb68802c0802b4b0ad4208028080233503315080380801273003e6080f604f7540084080035f59afd4803a080045d41a168803018c438003c0802ac5014160810e2557a400420802263009b408042084ab1b00003c80080a6c040018080b01b002a64802a523da80042cb7cbc00120596800130ab50a003e60809a55000b2c82ca100006b179ec0807866f910001804f520002ab8df6c002a09ef08004c5a89a0001a,
  0x800833523aa0800c1b7188001e0801fa5042b7c811a161c88002619d2c4006408281c30002348038506e24007016074c007208000a710d55080bc08000df0b1cf88262080093500c9e4818e730d4801740963757000010806001d890000c0800565523ac8800c0820d2b0000e0800a080037100df8c8012048648002a080078b05bd04806208003d100f730801c08018370fdc38802a08004550921e480f211f060001e93fde4000a0948603000030800c080258d007ab88132087b7c008a08027c5006c00807e080122b00b39480c608012b30588a8804808113b70001f88006080874700047480120812fe5000d088056d27844002e0800f17001b3080aa0802abb019d5c8106cbdcf001523ad4dc0096080023b9aad808016080026501392c800c0800ab508b0bc803606beb000481278c00026698e84005e1519f801ec5648a004a408081310005888024080018502efb08050,
  0x800b5d014424808a080158f069918801a08005db5af484803a082d2890000c0801201fcd400620802e5b011a28807015a06801627d6484010e073608008a5a8784006e452678002a08003ad2663d4804208009d9179710826e08811df000024820a08003350176a080746461f800fc3453800034b25fa80062080078d001ea48034080325902214c801a01a24800040235b00080080015100ac70800c080017b026f38807c0801733114f608078083b18b00033080140800805610f4880061cb4f400ae04dc200064035dd801381631b8002a1cfca4056608005f30351c88004080236b0cffc0800e082f2ed00022c800c086d34007e08005c975ac108018080e8a50013a0804e29ff0c000c10bac4008a08b3ef900003880d204823c000a080202d0280e08032080d0a3000ac4801e5005c00078b9d710003c417db80016345dbc0006,
  0x805aa300611c8084074fe401202063cc005e080044f1bb17883ec02e7e002500802527001a4080c8631550005e080055152976480622128d00030080058f003c508022080d09f0019bc80300807957009084802608014a11207a0801c0800ae710a118801e080024b1bd674801a77726800040b86b0000e0fa16c001e133748008a5cab5c00e83bae040240080568f00059480fe080f2930001788088080186701a9b8817408000e90aa2808012da31840002073b6800ccbba5c0008208120790001bc823a0808995001de880300800337015378808008001cf0800223009c6900a008003137497a8804e080017b02a78c800e08004b100b4b0806638107c00a0080254f00485480260815607001c28800c08200b300008080180800871002a70804831aec0002a0800cf70144648384080bd19003f4c8006ddd87801246a03b000e408be1210000a880020764e4004e0801feb002d388016,
  0x8006ad14e0f8817a08005930103d484bc0247a4001a02253800483a4218000c0801b591310308078a292600046986e8c006e157168006408c8db90000908030144db0000c080433303bce8801a87d96c001210d360005e33c0b400420800b290e86e080320801cc90015148006034e5000f6082d56b00006480407fac7c00900647c4000e01ab28003408592000060818e59000d5c8062267e500106080007f048e7c83c29a5ac002501d5b600204238ea800320b1ecc003602bc1800421eb324002802e5540048088f3f5000054800c9a839c000e080529702a050803c0806e1501b8d8805e0800779002604807801e44400320802531001618803a05993400aa0801f49022a608016bc2cec0006089b33f000018802c08056330004f0800a08214a90000cc803c080ada500104480380804d41001a84800c,
  0x801acf00bea4804405213c00820821f3b0013c8809601e11400da39104801ae0800e590123cc806e0800397a267a0800a08000b302ac9c80120833ebf0000a880140801543001480803606b4bc000c08048e5000cec8024080988100026c820a0800a7bab686083c608005cb01348c80040803f0d01155c80260bdc40002869fa500066080713300132c80b403fb7c006009ad4c00d20daf58003c193e60001829e77000300803bff0004b08008299ec000160801d4100279c802a08000c1457740803c0800c8900148880a20855b4001408013af01519c802e08039ef00690080200801b410009408172080016f02031c80f0057f9c0006080013d05b890800208de4870000148004080097100450c8062080020903b7a0807e01e364004220b5a000a608087c70003fc800e2a62480076080076d089b14805c0883ecf00003480540804efb0004dc80062b8da0003c1b8e780028,
  0x8005b300790c8016b5242000ae080388f00072c8048048d14004e101a78028206d77c00bc0d766c03422bcd38003a080023327c32480900800e951508ac8032080050301c820806a3767ac0026080009701a0808046bc3cc4003e01bb4800d2599f84000a080078d0d1c4080a8084edb5000030802408053db0053b8800e08007790243ac800a0800ed1002c288014081fd000100800c0b049950806002f6700068080040702ee2080dc0ea528028a08124b500167c80400826f8d0000fc824e082b5d7000bf880be0800c916c6d2c801e029e80000208003050e46c48052080014b0225a8814a0bf22c02ae0801d530de81880060347bc001e0a8ee0002e511fbc0014080bf39001d7480a213190800165114ac00b4080006502e0bc800807cff4001002586c003808009f738cedc80040802a5f001764803e0814d550006e0807008005cb04194080de,
  0x383c88007808000df0842b8800608427e700003c801e08002cf183990803c08000fb2ec9f88026051034004619f3e000fc08002e31c28e881440820a55000f60800e034514004008001851ec3cc801203be20002607072c0004080004f08000a30b1dd5003e08089fb0001d0804e0337b40006080038f11d81880060285ac00d6d31bb0003608000df0409ec811003c2a40036080269b041698800a0830af90000fc8042080412104f6e0806217365c014a6a3ca8045cae3b900052080004312d6bc8012080020b080051100bf89000e080dac900031480288dc8dc004421d75c00580804a870009cc802a0803413000e10801e01b0e400440800685002be4825c0262bc00082042d400640800d550e667c8014026f840004080a7650001ec800e040e5000480804f7b003ca080b4084f2c50003e8803c297e8000044ef94800a4081b9eb001ff0801008036cd001ad08062,
  0x8008f9752490800608074fb0002c480120806421000a80803e77390c00469f9f78003608003f5065244808c81a384000a0800eb701d0a080ce08004a31be3cc80040a96a4001a08006850185088030023c380052080042d00b4e480b067c2bc003a12b430000208012af00238c80825400d8006e08277c100015485aa08022b706bc8880660ebb24006008003d10121a4801e0800821002b5080ec2ac8d8001c2db6a000480664b0004402490800780802e0d0abfe880dc08004c108004ff009d21002a09be2c00860812cdf0002008022088b415000144804407f2ec00120d4e100024080146b0026c880220e96f400b408075b5000abc803604cdd001100800e1700d550804c761088001408015bb000d708034cbb248001208106390026ac801808015f7189bac8026c515a8006c11bbb001b60800e59001a3c80724e48e004f808000b501c6308064,
  0x80007179ab30803cbfba08000408cdfed000030801808001070b6460806e08006b9109894801649e6480012080163d001584801e16f3380024080128f0056d0800653b3bc004a073a90006008002f5017a708034080a7b900af9880b07e75b80052080028101910480f00d2fb403a2bf16c001a61abf0c008208002ef1cc6b0806e12708400480821401000a4c800413fdac000e020aa000422c381c001e080057700b120801e0800509009cec8078080bae30087bc800409417c008a08090c1000438804403d0f000d60e706c01aa0c89d0002c01d108000c08054d1010160802e080015b04e714801408017b30052e480360763f0007c0815faf0003a8802095e5e80078023348046c080933b000b10817c04745800e2218eec0042034f5000443d65e8001008001f70125888048080018d04c7e8809e8bbfc40046,
  0x80f067000a0c80600e0c9c002808006b90b21948042084942900043880020216bc002aaee630000611f404001c28c02c0060080033b00750c80360800fef46ec008098080004903e35080124522dc000c14065400f006ea14003601c8580064080a3f1004080836cd3420800140801c73006680803a080009714ebcc81760800557c14ce08048d6aa7000b235ab94003c08007eda8c7ec80de7a98680114080c4a500393081983014a0002c0f104800160802ac50013bc803c08000fb0a728c804a80da10002a0806fb5001b1c801e080013d025a8080120976b4001e08056ad016be0805a058f1c00480800d1f003d5480660a5762f000010803a08003f100df5c809825d7d40084037114037e7de2e800f003a4d800341991a00066080015d080040702f39500d2142410005008013f917dbb08102cf90f401d40816ab9001114802a,
  0x219f6c0030b7c144011a0802eb7004ec081401912c00234080066506cdd8809608180cb00010c8136b6b440004a08018eb000e3c802a02cf3800ee033aec000608000c1058b90806c09c4da900001880320808939011e3c806c2736ac000408009a9005304803008023c50199bc802408036d10019ec80021d4db800643b4de00032c8e5ec050a0d3b580012080510d0012148010053f4c0006080008909cd38803008d3d27000018814c080c18d006d6080ca67791c0044080092f1dc2ac81420801a05005d008002080444b00043c804e080078d82cd608046178b54006c0811197000a8c800e5d2920005e071fc4002a0800161062250806815530000a608000e308000fb0266c5003cdba524002024bcfc00160804549044c1080ba084e1af0000b483e00800a490a178c811492e55c022602d678001e0d25ac00660358e00036179244002c,
  0x801a2f15ad948006031c98004a0cae7e300000480101a5a4c0002080043f03e1208064031b7800540800db700cf9080500c7e5002700ff9d0014e33dd7c0198da00340012080138b03e88080060f780c003208009233037f0809c6fe0c800300805399000688808e08fd29d00003c80126c706800020850a47000334805403649c00240802195000d3484086d1b0c001c08002237c7c3480ea800298007e080015b02529c800c080006b08001f31939150002211c300028559a40005608128dd0001048036288e68002463ef20018a0802d8900158480b0080bfd50010f4800a08003d700caf88104080166d001130812608020a100253480d20802197000860804204d24c00040800c9100d7f48018080476f001e84809815e8fc00280802a0100387c8012b1f7800092273f04004008027a70a7bbc800c08004e102aabc800ec55a98006408026270345608006,
  0x4852c4005408990050000ac80180809505006b1480280800233057fb480024efc28004864986800a8082ac8001c0801855012180801e0ebd7c000c083672b0007bc8012044808002402a54000726c179401f4bb7d14007c080220f01434c80a208180d7000a688018080038b03a1e880600800fd9001278801a13e05c002a2951c0002a2b0b7c00425e76f800b2080017b6952d480561a86b8051022ac18000403cb10000850fc60003a1259940014a61774001c0801df500a044802408198af0004bc8092100000dc25060c018239c3000580800029080013d0cf001007e3c78fc00064d22780042080d033001fa481080fe94c011408000c71a034c8050198c640018080040f048a4c806c0800151080033d010a6d01a208001cf67e5d0801e08000c508004a904e265000203887000960800c0b23135c80fc081c88300040c8346087803d000060801e,
  0x80026b861d6880b608fa5c00360815fa10006508010080fa210004b080ea2810ac01220801c45070b38827c080018d00cee0816c081434b0004c8803808007f70022d88034064a70001ec0bba400201a8054002401c444016cce514c00300800eb103590480320800209077cb08088586c800096080091d00315c80b001ab5401d408005f3003cd480a6080004908000ad167701002a080042d08004b100e2a5003e01fd3000120844aef0003d4809a080159100d3f8814608000ef023d5c80761a48a0041027814000340800641009d0880663b03dc001a061298002408003c700d150802e08281f50008ac80020801bef1beb90804cc05e38000608305dd0003cc8032084d4250000e880062823640004cc3dbc009c06302400320c2ee8009a08161e70009e4802c04d8e400e808238c3000b04812c080036d58de148474080181d0d956c806c05f37c000e08565690002d88012,
  0x80028d1f4208800c083e31b000150800257ac7c004e080047f097ab080ba1c739c00701a27640072097f38017a0800fa7027b0484100807bfd0006dc80a80801b910280b4803608028d9001168804003382800f608018d90151ec801a080006b04de18802a0803383025c6c80060522c800ba26617c002ecb1948004408004a900601080280801843000fc0804a3cf9dc00460328e000301f02c0001408a93450000c8802a0800f31381e6c8024d8d21c0082bd7d5800c80820c53000ef8825803836800040802e39032610805c080a985004558801e02035400ba9cd628049e08038c5000b84811a08004434a4358807cddb920000c07ea68004808695090000d8800c932820002c0812c770036b8800c080224f09ad3080580800b510a6b00800c08023a70e93b8805408014e7005c4080360801a4d001974801808005c9049a64800c05e23c00141a9b6c005e,
  0x80020908002cf008929001e04478400e4080183b0041ac806645031800240803835003390808a080018501ffd4805c08001b1bb059480e401b874000435cff400aa600880004c080047f004e78802a30db6c001e0800a6f04e2288014030bb0001808003733ec00080720f794c000a07669800f225501c0022398b20001808115ff0001b0806008070f90033f080548b6ae801d60354a4007c089608f000024825408d894900002c835409f0c4001c080064d020f7c80188ecdc40002044978001c08101ff001b90803067665000a201ee7c00140c7244002a0a187000460800493006abc80140803191021cc4801017f994003602181000720c39fc00429c9e2800e6133c1c013e080fa5b000ca080a608112ed0001bc807811d18c008476463400120800727218718801a0800a6727cb2480069a49f80028,
  0xa0a88d000010807008017e901be1080244b403800300800223a97598804208007610f9354801a08001e70160308070080ad65000bd080420800d6900618c802005d584003608003fb1a5b40806a0801807002184801203a66800422dc6b400120800647002e20803808450370001f081900d2750002408008e10eb30881441cc5c0001a249ebc00362753600022254fc4058a0393c8010201cfcc0082080e6810018c080420801499054da48006080302300357080500800a3d001c70800a4c386c00f0080007f01e294804a080aba70001d8801208044fb001744801c030624000c0832a950000cc806e0800c073a4bd8806c02ba2000660c851c000c0745e4002803ac44005408030df014664802a081354d0004b0806840c8a002b8126a10035a080040f020a5c807008ce35700003c800208028210bce18802a03ec54001c08052eb006f6c806208a9cd50000288040,
  0x5980780084208d2000640800251079e7880783d759800aa08082fd0006f4805808059ff00045c802a08000a725aa30802008018b9013c30807803fc20002a24be6c003a08084130002b8803808022db000e18809a1c3974005a08001251bad40829610a804034602e39801e6080775d012c0c800e356fe0005ab46394001e0800b891927f080161bd59c006005166c005c946a840024080025700859480842d5834003608f990002408015c1000c58803408468050000608006080472303182480061b3fa80068c5adb80006028bac0036080006502c14080a00815d63000600802a0800065080006d06cd2d004408001e70b1fc4801808070bb00028480344a1d14000808001d3059ef4802a08097a5004af8805408016eb0fea808018100003b8bfeb0844a08000a3080052901642d03f008021f500187c808204a238004a080056500bce4805282fda0000605baf40002,
  0x1ebf9c00040808edb0046d480a208c6f5b000018802c2ecf900010419550004205f58c0080a69f0c00460b93a0001e01cd64003608010870019988080080bf5f00273882bc716c40021c08014a10152e880a42ab140005a040a2c00460cc78000380a3070000421dd580032101d34009a895e3000420840fa90003548260028d4400300800065080008b02501d008a08afda1000098807808002a50d6e2880042ad740006008000bf0162008002080a4d50002bc800a0802a730107e880120252e4007208053fb003ea0801208008830502bc80660450f0001405a90800960800d8d002d3480a8080023b007274822608001df71f7008120083ac4f0000c08048080006b154f5080080801c190018a080ea22fc94019601bd20040208055fd005034800e0800d8b3b4d008004080142f02392880a2b75394006204b830000c080065356f0988018,
  0x8aa2f7000030805c06d4080028029028004e072ce400babc87b80014080264b00b23080523a6a4c0084334ca4008a0801b37001590847c084d1d10003388018bfd2f8001c08001f708b0b0808c0800445d891188048094be80010080076d0096a8801a080cfc500392c80420228d0005208277c3000084801e0b907000800811905001c70804604536c008c089568100008c803c02ba0c00dc01fe3c006208002dd006b68819c730e6000a80825f930000908038081a8850007a080580800c6119a9708008080006d06a7208018760630000409a638006e0806c050018bc80283ef5d40054081c0c00926a5b50044e0817b99001a7c8020038f8400a60244f8002c0646d0005a5420fc001c514f8c018803b1d400c608000971d4778801c080db7300015080900a6830000208151cd001a7480a66ac9800026,
  0x3a5980036080024100b70480dc77655c002c0800eed047bac802208e8a6900001882ee0814f5700194480660807669001b0082400994800020087af0b000040800a08017f329cd3c8032b0a4a8002808001eb041d18803801dac8001e08025d9000bec8034029f7c000208ece13000020802a5cea7400900801db30195a4801603f8400032080263b00161c80540880663000034810c080922f00bd6c8038024dfc000408065c500036c801208000d3080013306f901001e080083f4be9ac806208000ef080035b012401029e0248640144080a463006864802001bd6c039c080f25f00217480ba06ecb0003c080118d070ce880100802f750769f8800c1e8be000386180b0002877f460003885d6b000280800f531b5a6080260803b5f000694802408023f300182c800a0800907008028805a0804dfb018864801e08000bf044538802a0a808400680800a391f49e480be080f17b0036188212080207701a96c812a,
  0x8016c3072ba080f80806485001ed08066903094000a080125f00f0f0800e08151c30001e480241737d4001e080011b00cad080543f2cc800120a1e240010080061700716481920800815028320816208001b101d64c8062a3d66802922aecac000c080a3af00138c816a080014b08003710116090004080055d614d0080420572dc00383a909400340769740032080378d0073c081f6080064900518480a4083d4cf00029c800c07696c0018128684002869e9c4000605ec680014080077301b440803405cec800600818f2f0001c88002185ccc029e08005f3687f1880c60801421192a2c8092080669b000f58811410000079a600082b008b4a07000060807a0511e4002208004190174d88014080141b0088c0802e080402b043fbc803008009f531f38c805008001b706b5348082080018508001a505d1e10006a4322c005a0801d1b184ce0807e080052907e7d48008216d54003604df680120,
  0x801a7d1ab698801e08cfe9300003c805a051c48003e04d7bc006a08e837900004880660f01a4004e080033d042e70802c0833f65000058801e3f388c000a0800049080006dc716e9000808001996f902880462a98c403a40802e1f00077c810e080f18d0003c88276081c6df00009481660803e57055050801e24e49c0012086b8e7000030805c35b858001208be04300001c81fe08036e303f1288022080e2c9001cbc8012dd01300032080705100a244805a537938001c30d740000251fcac00160e5050001e0817fb30010bc800cabe07c002c08004c7013e6480460800a8500ab48815608221e90007bc8008051b24000a11ad98000602f6dc007e08045e3000f00815c04cd28002008012fd00458880481b4618017285a8bc01c20281d0023c01d9c8002808030e50407e880060801e3d000fb48036080003508001750d87b100380901a0006434ea68003c,
  0x8013ff3b178880060809e2d0005ec800a07ae3800540fb0a0001a0ef60c00045da914002a034170004808005512083808078aa1ed0004e083434900030c801808000350b2d94800e0389d8002e647d0c000e09758250000108010081d9330014d080e601c954000608037f1000758800c0800a8b0018e080343d822800140465d001660a82e2d00000c817c89a034006405d09c00082f3924000a355b60006e093858100001480b81c0adc00260800527009658800c1527d0008236f4ec00240805897016134808c080009d08000f10fca95003605cb6000222e641c00180805315003e3480240800d1f6f069c805c0800a7f09ade4820a08584ab000058843008004810d49e882d8b8ce0800120818e21000e2480040802a130d5c6c808608000e908003a9041d110010151a10004a080672700f964800a7e8e08001a20000075ed6ec8018094ed40016,
  0x8919d00028080acf900b5e080b40806ccb001608801e0801d6312609c800e20f7e0001e35426c001808d5461000034802413ab7c005e08000e360eb508006093c08d00000c809e080025f4eab68816086bea806d2026a84008a0b76300002a4d8b4000c042844001e039688001c08026d506342080020802033002ee4802e8497800042080881b0002c4801a04fe9800c60800be907753c800a080088305662880240814d37003120809204a81c002a080010d02eaf880120ba1e40058458d84005a0800161033420c00c08012b9007878800e91a894001c01a7240020043c3c00224fb8d0000e1ccea40078080033b904e2c808a08004e172ff10800c0a55a80030080c763000208801e0803631000f8c808e080474b007b00801408201790001d880be028b9c00c80890cbb0000a4801202d988023a159604000a16ba20065c,
  0x3ccd30031802294000d6066f5400240800aed0068dc800e080096b088b708048080008925e4a080a2080160701ce8c800a08001af02e5a88006080095913fddc802a080015104b168800808016af001498800a02cc6401380800cf1058764817c2eeab4023e0801f0d0bf2e0800808001cd080036d00941100fc053d58004008002e352ed0880023bef0c006408007bb0044ac801e292e30001262538c003c0800377012edc811007c57400040804511035fdc802c46592c0022302f70007a08007ed00484c804c08013ff223e548014100064100420480b82fcf64004a080028d043ca8806a08037c905f54482f6b002580114ac43f0000408038d5000b28806c0cf5d00012080011b080078b00f5c5000e08030b901eb50812a06947400fc0f408c004e08002a518193880da0803bb701efec8028080038b0047ac81e25c9180004e5bbb8c001608775d9000078800c080006508000670e7c6140f8,
  0x5181c00200800469012af4804c08000e9a69794c0aa982d30001e41af8c002808717830001a4808a0cd650001e0800293bdfb0480d2114330000267d48c001e08004eb4d0d508106080bd8f0082ec8026080338306f248811208000ef02415c801412ed74002e080008908002d701c4d1001eb371bc000c080254b0017f480140801a7b000a5481320803a5b0012b081ce080020904f7a4808408b793100007480160b5bc0013e0803455002afc8542080307d0010c0800a0800239098f34802a0800b47001ab88002080ec2900032c807e32469800ae15154c001c08004cd0083f480080249ec000a0800773008be08014081e1800a2aac92c004608001eb01c27880080800f171ff088803404a3d00012167d8400060800013250500803c71b69800720801cc900c2dc80fe19a1f800520800b230bf6c4808acc7530006e048c8c00120807507000370803a02ee540086,
  0x80258101922482580808cad0028a4800608001b100a35080380816ec500172080160bba64000608000fb080025f010939000e0800119b921e480d80800cf103535c801e080043f01eda08096080006d08001012e3a450064080251300075c800208067df0020f880283d71d80012aee0c4007e0840180008589a68000c0807381012bf0804e363e140058080208900d7dc80023eb64000ee080077924be2c803e12b36806ba22c72c02e2544130001c08001e7d3fc98800c0801c7300c5a080080660d000522e443c000c0802c2301293c807e080b9cb0005288018080358d010188804a081c8bb000304800418e34c002010c784005e08091130026d0802a082174500099c8014369b2400660800ffb00ddd880281e691800440807685014f50806408027730237a88036080064d9f23dc802408023ad00d32c80140e9264000408008e11722b48080b84af404cc08002ef02f79c80121ed0f80036,
  0x8009f541e264809008021e5000e2c80640800ad90994a4827cb1945c007e0813d0b0021f08008080f5030036e0800678643400e80800377206afc84c80805d5500cd74810210269000022d7b74004c49f5fc00443f2be4000608022e1008e408018080118d03cfd0802408004255e3318807e0802af100067c800a212d48003caec540006c08028210802088002090fc5500001480283d4154002c085af830001848010082c22500030c82e413d594008a0809557000bc0800c0833797000118800408041150048608042080009d029874800e16ff00007e82a654000c654d040076080003d138300805a043b84005c08218e70006d480160806be1000a9880120225cc006211be80009005a92001ae08031ff00228c82180800049080024b14f53d019e3bfab8007c080010704b420801a08008dd064684801c0800b9b00216c80560ba118002808013f300ac388042080038f27483c8054,
  0x830df700023c80161d2d58004405afd0002a08010e70525c4808803788400c801d63c001e080122900e4208084982b68000650bda4008808021fb00942c80320803821000728805409419b30000108024bf1128005405a740002e64effc004408008cb404974804e0800fef015f408034100006509d4e880064d0a2400201d0b3c001c04c1dc00204d9c0c00ae07d8b800306e735800de2be694004ed3be80000a08014b704230c808a0856d8500007880020fc5d401380cfeb400ee02332802240800aab057bc08108170410025c0813a1700055881a408013870acfb0800ea36cfc006608002ab0303388028250b7800609077e8001e0802327003624801208116a1003a3880560805d4f00df7c80cc13352c003408246050000b48066083be0002608487e10002e4806617e7f8003a08009493d764c8044,
  0x80029303b790811c30534802ca0eed9c020857a3a400de02b548002c43372000400806ae10095a0809c08016e5180eb881760800cb900dcac800c0800e1d2eb1fc802a127db0002e0807e670016a4800208015830318d0800c02fac80012051d9c000a080011b0de4e0802c08de9110000688046186a440024090f1c300003c81bc080024b080061700e1e5001421aabc000408001b706bd84806608012c10218408110081d12b00056080a814ccb001080800b23004fc08180162040007e0800e3b00135482bc5475b4002c09302f700002c801804e43c007e080040f0345988028067158000202bb740004080d523000414803038b6bc0042028b7800060801073001254800812b84c001c3c2c4c00680802065105b9c804008000e50800355014c4d001817510400441b6e6c00a00805855001b6c87e60854a00006080b39b000e04800c080220300201c805c,
  0x857a9700012c800e19464800826da12400380802f05000c1c80a0b1a31400680802acd00ae2c807e080017f0212c8801e080032b0ae66480760800727031980800608001610307bc83a20802c69005c7081020b8014006006e4fc0474096c9af00000c803e0802069000988801232bf2400960800a9905cb78802201ee940014a74f640006757cc0007008027d10a776080b41800007c85848803e2d54bc000c080baa30001b480180812f970000c480420a475000300802ba3035230801208065f30028b48076080143b010740801a08e540b0000348096080018d1eda60803062c680003a0a7db4009ea6a05000c48604a800f61c1de40048081a0290000fc803801d66c002a080015d079568812605b63c001803a0f40018080115f0081ac80061264f0000cadee68008e6ecff400440800e7d0036748018044a8c00580801ef70021b48012,
  0x80692900287480060800295013ce0803c6e70a8000808006df3733e88004080031d0051f080420817aef000a2c803e0800649006a908004080a0bd0099d881dc080052f015e50808e0800d7900870c80d4d1f41401443fe99c0024520f0c001e08006070056008010d362600230776c80013612b0c4004a080026b157780816cd3e76800380842c8004c08080ab001fe08036044b14007e0800d2b0019c880729eaccc0056110698003c02ea9000485872a0003070fe4000640829ad700034881d4080356f00057080d20b5df400600800f4f00372c802c08098a70104bc80040804bcb00077480d80803a3102c91c802c0801d35091394802403725c04c6028050012ec6d20400a0080114739b4cc8020086764900005c801204261000100801df90007b080140242c8001ec90bb4000c08013af010b44801690f378000608038c5055494800c,
  0x4a8d4000360fd7f4005004fec4004209b73c300001081c808000b308000b54da3a103e80801cf902da50800e0858ca3000224800408006ad033264801e15a230005463943803020800e0916acb480e40f3124000a08001f701c638800223b0dc00282e27a4000c0804a45014d248014035b04001204b890000a2f3304008c273bbc00460dc788004e111c3c004aa1a3680312a8beac002808000670459fc800208005db201850800a0e8854000c0c33240012080687101f800804491976802c408135b3003eb0801803c5c000160812adb00413480241894bc005a08041770008e8801808001df007ed88024b72fa00044022d180046096d6a500000c80ae9c99300038083ddc500004082ca072104000a08169cf0000a8807e08006f70204248036080017b106a108006080079d04359c80420f4f2000b41ea3680186,
  0xef19c0042051198003e08005c9077d448162080194900729881bc036e600010c7d640000814351000760800745003e94801e080006108001334919e90068080812f0055b8804c9f876000540e34a80038138508001c0800419003f90801a37cc5400880814fef0003848036b1726000e0081f07f0009e0804808001014ec410801c08000c7b5a98880140b4b30007e08006a3882c44803a11ac00035001a86002e80800f290460d08100080003b0ee890803608001fd0253d4803608bc380038051a78001008001c112c7f8803008000bf02c0e8801e086bf4100009c80660800251120fc080029c0ed400d208003050090c8801005bed800d80835e1b000138804a0800ef900259c80b408015411be0d4800a080122302b968807a27e78c000a08028d5008bb0800c081890d0000a88044193930000c0800eb91b6c38804c0801073087c608054080472300274880f80829a890001b88004,
  0x8002392605a8801e171c44004201ec68009009ca28009608c6b5300001c80c4ca2d74009008002e321d8e4815e252398001e08d885300004c805a083c69b00017880b8b485c8007a080ef1b00022c8012080061f6c34c080280801da7048ff0801e080478701c3d48062081c049000230801e0802da908f23c803403fdec00441e06a4004606d0380050badc18014201bc84000634c84800c804fbe800900807967000298835e080003b11eb84803008c834500002480442b3bbc00340800293033d2c80b424681c00021029e0006408022090160c8801e08009a3adf394801a08002cf0e8c88803639fb2c003c080057700d97c802436572c00760b3d90005c08d9ba100002880fa03b7cc004e0800b6502a318801e080016f0103a4805a25d1d800fe051fbc035808029470438248036080011503a140800c603f4800060801777053b7480c0,
  0x80226300f39880ea080240b0019fc801e0ed4d800c60efa1c0048082add500019480720340d80034080100f00f69080500803c97000b90803c082d2a10001b880de1063f4005a080102500695880c406d62001580802f4b00d7b0802e0800a7505a9b480183294cc000c363354004e080553d0016b080240800b5d291d988002080033b5351ec80040baf6c00060b211002d2082a75d00023c838e083fbcf000270800808000bf0800137030ac1000a08009eb001824807208016d31cb4c8806e080013d024a4c8040081638100015c801a5a3b080010080096b99c258805008035a10007a8802a08077f3000bec80640cb84400083c82dc00a008067e5001644804e06baf0003c21514800067e12e4004a0801d3f0055a8816008106c90008e8816234f074006e9c83c8002e03db6c024e080a907000280800a0800ae78e128c8008080c365000454801e0800065349ee0801e080763f000e8c801e,
  0x803b71000690808c080065b004088801203caac002208029d5011eb0802a333bc400420800aab00499880de08002cf3f59f48006025b900002080cf0700206c801e08102f5000230800a0800c4101b5948026501d70001608078d301818c802603693800b8080503500220882a80276f8010e08017e913b04c80581606d400b408020ed0645b480a24b522000060ce37c005c0800b5d36223480220800971008c58808a0803dab002de480740801eef07223c80728b2088001608003b30b72948038089f8cf0000dc804608158930004b08026546de4027c3f10ac018a0807735000dc88048080002b08002410711d9004402132000520803e1d00ad34800c080005303defc807a08038330074b0800606421c003c1b27a4003c02641c0016046818001e08003fd008274805c0721fc0024097dc7d000014803a08015050855d880cc03abc0009c756bb80174040920035c,
  0x18253000100800409013290803601d6f4000808008bf8aae2c8064080002908002870fd53d006208004813509a8811808002f51db0c8807a472c4c0010084ac11000114805c2312fc001e21629000040803277002748814408002ef08005ab0065a100363cce64001e05314800660f58ec005a9212b80072080097705a11480420800727025a708212080293f001d0c819e08efc7500001083160800265014de48024084a1d30000e48006070e90004a9feedc0108080013731ae3c803c0434d40018080474d020494804c081f7c9000f84800e080022d0cddb0803408005f36af0088024080235101b6c0807808137c90000f080141b3758006402b0200072080013d028614801a0a4b280030080020b08583880100b023800b020c3f802da06e58c002c0802867001c24803a080a745008f8880b07fee980064080166903edc080420802ee700204c80bc01a6a4038a0845e290000708070,
  0x5954c000a0808f99000348801e0806faf0024cc801202d22800060817bc001a382a98005e0689f400620aefba9000008801c08285c10003c0805a025ddc001e080155f0327308054080080fbc82a880740803d7503e440803a027b0400de08006b9016cb080020a588c0024080201d05a3dc80702de48400020b1e20015c5b2958002806952803d402521001fe08277eb000d34813008001851c293c81940813cbb000db480484aad1c0004085154b00033c8030520c8c00120804fbb000690802640dec400181a7a5400282fe014005008017271217b4803c080223105c624801c08039a700495c80027d2cd000ca033954003c01abd40018080f6eb00023480ae0802da90009a880380801ad7020c78800a080078d1140e480ce270db80078080191b000ef88300081fa03000b3882624ae7040200108ea4002208b5c00038,
  0x2744000220801885000eac818e10ca2000e85c72d0029c09281af0000288058080095f0025c8801a12b1d4006a080e09f0005a0803e8f91ec001608165e5000b58800e02e81c0024080244306437c80a81d87a4014a1d729002be08001e77a5bf4801c0811db50000e4804e0c31e0000e0804409006764801e44bd1800b808001a504e0d88036ca3584006010000350bcde4803287a828000607bdac003c03a15c008ab57050002a0800eef299ac4803c02c65c004008000bf080013942261d007e0800dfd006048803c08003550a5c908018081bbd5000480802a080290300558c8050080809500b55480ca080067f02278880380807aed00cb78804c3502b000380800abd130d80800a08007cd05535c80620801da700081888440801795018d2080800872c49000020803005f14000120674fc007e0803cdd017e60800a04a5bc003808053f5003b24806c0804ecd0031dc800c,
  0x809931000ae0818208004a907120c8088082d46100015c80b0080035b00481c802a0805297000fe880f00803d91001088817a08007f7085bc483de30b498004e0804919002efc809008224a1000fa48010080455300117c80d2084344b000048800c08000b308002690220b1002a080017f04a814800249e098006a08013eb01d4fc80120800137045660803c1fb048000e02e78c0048035c0c00580cf4ec002a080008902cec8804204ecb4003e082a88d000d28802a06595c00460800095c51af8809c080002b0cf8a0802003eae000f0080007f090e00819c08112eb003618804408014a101a4408138cfe11001c63569dc043e080047f0140e880420823269000dd4802623f0f800040801279064cb0805008033790049d0800c051de8001e0c373400540d8934002804986c00501e833c00280800ae7023904802a08001a300c6c080084d7c10003c0f00e800340800cf101c6b08008,
  0x8093b8000e0800a8501132c8016080046359d4e0808c08003df08004a90067490184080913300318082ac084ac530000488300844f68000e062e2401260800371012640800402bf68001a8fa8740018cf8eb40010579ad40038082f9ff0000f4803c0800ae7050054805808001fd080028100af5d0014080733d00160c80240801dd7001894801e0802ce9003dd08064080020902c41880141d5d00005e04b45c00c60c7308004402197000c00808a4f000410811833b58001a63dec7c005a081e031000880804c01cf68006e01f42400481aef640094c12b9402b40800407080071f0046dd0022080007f08002cf054529001420c68002a42e62d8002a2d8fdc010e094338002601a02c00120801633003c68804608059ed0089f480062c54400050416620000691b61c00ee02e188002a080029500846c80800890eef00001c80040b220c001e,
  0x387490023e080127301a49c803828a90c0028c77b1400440f379400120800e59003688804e01d99c0040073fd4027c1507a402ae69f42800100cc3a800543a09500006080648d005f64800801f3cc005a0837a000360ba4add000004802e1bcca800c0080009508000c5037cf9000c038700000c0800b151849c8807408001e72b0c00801805f1500024080111500e998802abbe38c000c080150b10a474809c0805d5b00085c82e60800c9100b20880420827c9b000c0c801a08029f30183a0807c84e688005c0800ffd06301081da080de4d004c1c831008002951315bc8086080b53f002ff080e808002e301470080420800061080008b064dad004809421fb000024807a19f178007201ad8c0040080020908002a500cf850008024194001808016452eb764803c0229f40018312afc00482ad1a40048c24fc4000610001010b1880800a4b702c0042,
  0x130d7c00064ce0c0001e6526bc000c042c84008c084b18500006480dc08181db00201c81160808a23003df0811a03c6f400040809aeb002334801e080035f0162788044042290021c081ba0f0018588276080160f04042480787fca14001208117ef004858803a030b7c0006074d480072080a4c300017480020703f0001c0662b8004808048e5001ba8805408010a30e93a08018c29f10000c08023bf000ca8805a0800059080013d42bd3d0048080050903a9d4804e080059518af3880448a013000108b47300006081087d00263480cc08025d90064748012127c68003c12cd500044023f7800460805999002bd4801e080069d003c0081400806b0f0002808018080058fc34370841a07d3a40022080119b01816880de08044510006548054850f8c0030080ee7b00066c806608001c10097988014080689900a760809408228bb000f188044089fab1000050803c08008cb058d188054,
  0x92871d000038800408000a74169d0808aa4892c009e080f9a30003a0812408324cb0006188398023c08001cbc5e90003c627e28000e080758b0033748064080366d00054c80263158f8000c0806ddb004130801c0800059080016104936900907d0cb8002405e0b0030204ccfc0172080079d002f58800808002b301923880240a9c1000220acaac003c11343c000c05f76c001820049c003809c11c0022083e5eb000558804408039b300cef0800a080427301b87c8020080657d0006ac80c6080048b0288b0808e0c6d5c00323d5e90002e0bad7401b20815d25000170823a37f234027608002e72a2e90809c13b57800222730fc0042080095f004a10800c080006b04ea08802608031d500dc3c8094080048b0481ec80180801c2d0015fc80420a6dd0002a02ddd4005c0800095080042504c08500a20835f2d000400819e080a2290019f4804608017b90039d88036,
  0xda290006453236800541fcaa0008008128a5000460801e08b42db000014808205f820002a03abfc001408025310133dc802e08050b7027828801815028800300801885003228800808008ddd9ecf880d601ebac000c0802c8709e814806828eecc00462855880038233a58000a9c7ca400081f62d4000a08004d532d7e0802421f2b8003c02da2002f40805eb70004c8802601fe0400a608006bb00ebe0800e081b09d000eb48030080083f06a6e48084080049d0689ec811e03cae0019e08007e11319f48188080009d0a352c8004080013d3e90c4801e28f0b0006e05a3a400040812ec500014480800801c8d000dfc8030080326f03ce84804008035bf02348480142266240016080f1930021d880a408118ed0000d0807c1648c8002604beec01d8081cdcb000804801a080e3110019a8802a1cd89c0084080661d00b18c80424fe1580078,
  0xc4cec005005bd3c00540800223080031d00ba4500ac05a99c002c080de4f000b3c801202e6a000340800c950014b8802616fcfc00c608018d9013ba0804e0678dc036a03c5700026080010108001b1049625002a0251b0001c0801ad70016f880149c1990003c084633d0001b8801c0808eeb00270080020800e75010bbc805801f5fc0054626eec02540803ec5007d9c800a0800d851785d881eeab45f4001003752400140755540024084a4970001ac818a533a78000c11805000200813157000350800a08005990054b4803007a4cc0014080006702be44800a0e60a0002a05bfec003025865400e60808d01007120800a0801fe7020ea4800c61c62c00080ce2fc001808077c500046c81140809257000d3480400601a401940801f91000ed485b8036b2c005208017a5006b10800601a69400180802e0d000e64801207bc3000b0,
  0x8000c108002d704baed0012047160002601de34003a0437a000060800d1300b88c80ce080046900cd28802a052124000a0800d7921e7f0801e0801871004e24804e449508002c0800761068120801e060244003a5468d00098080055d03d000801c6eb848005c0a36fc5000010800a08d1bb100002480500800a492343f4811208072950024a8834a3db29c00f40802a250a86848042080127315295880ae0802195002f048006674a30009808058a90032208024082ee2500005880340800c0700b1308044043d0800040800fad0530a0804e0999e4003c08080d700396c80fe95395000100762f0000208115630001c4804e7a93b0001808016ed0051a0806c03f48800dc0810c67000450810e1465ec006c597fcc005408057d30011ac80564f89b800301cf288002a0800dfd04bb2c8054083775f00064c807e0800821061f30825c0800ec301507881f208004431dd024800c,
  0x80138b3e4d94802a145348002857efb80014080160f155900800c02732801500800065029fc8803c0804df90308f0818002525000c4080094d088e48807a0800251021a84804087980400060800b2301e9d881040517c0002a080344501dbac807608000c7313f8080140800455625688801e0800b3f02130480a808bf0400040805f990017c4803820d28c01ba7742a0000e08000a708001014d620504ba10cdd0000602d924002a08003cb004a708006033c3c003630f07800140800bcb3b41f081025adafc003a080064742d3c8808c080001f08001a3251241002e080df69001e9c8236a051b80018080121d005fa880d80800cfb004a38805a095aae9000014801608e279b000018800c3deae0004a452efc00060806085012380803c4f6d18001e0e5ec4001008001510ded14804808e3a40170043fe405d4080658d013df4800c68505c002c9894c40010,
  0x80044324f300802c0808951000fb8801e068b4c004c0801e2f02223c800e08019a90e169887b61e9b9c00a2080541101f2888010080033700b0b8800801b898002a80d07c00a80773a40042080300d01ea30802e3ffe1c002626e438008408008f500d700801c75f858000c080045d00eb50805403fe880030080026b020808801a08002570230fc80640801bef008ba4800c0800241020814802a41e4400020080023b01ee00806a0400ec0012080229f0006d880c24fd2dc0064080a52b00a2fc80b07cacfc0016080010d00e3d0803e2a226c0048040edc004c0800aab00a71c806e0800ceb00659080b2019ee4002a08006830228a882ac0830b4100012080d24c586400720472c8005a01c02c02d62075580038083b68f0000c8802a28f97c0010c9a5fc00020800347485cb08084080bf39000ec8801c0810543005370800e2f509c0054,
  0x6891c4000c04729c002e0aa4c000426908940042080a0df000258803c080001308000a71b3b41000825051000220801c13058efc80062ca120000208001b102a88c80342916b40012080ab11000ff0801e0854f3700021c803210a770001e0b5c84004008007612b773c80a4819f4400ae028030007e08007273232fc820a08003b9125fc08012080993b00dbd48046080058f00d95080d8081540900042080061b1f5c0018086b7f70000548116a2f1b8003a0802113003ffc820c080028d6a564c8022080434f003ac88054080dfd5002e80800637f11c009c04466400ea080157f0045a881da26bb9c00200819c9300009480ea02d02000540550d8002a08025ab00119c801208057a9000580803a1aa39c00180c377400440b942c0006083cc1300009880e8028668000217be44013c08293c500006c802c0804a1d007f4c8028a15d64002a,
  0x1cbc8001c039b70000234ae1c00240800fbb01352c800c08e1377000064809a1f73e8002c592e2000183d2050000a080187f13e3fc80c618a290000ed28be400f46697140380080a3870009ac8054086bf4500012480240801ea10a53ec806c0803121086d8c801c2e665c011a1b72d8017410fdd000543fc4f801a4080d00005c08000a3029c48801c0804c7f016110802c080872b0026f88016080052700c414803c0802c7702fc34801408077b90017e4805a0807807004e38803a648c6c00926799a0002a0803367050b04805408536e1000074806c0f8b6c00587b2d0c00261c58f00052286824003608027770087c080600800049a37a00805a080023300fc6c8002245c380016080889100171c801401e344000601eed800840801ca5002c208138082538b000490832a45ed74065804c17c001e9aa370003e,
  0x1db0a40026c7ce5000520802fed005a848006ce35800078062730020c123b4800160804efb0039cc8012040bd80008022088011208033cb000aa4805034b694000a2af9c0002c08075fb0020688064cc6ea0002a0800335080038b007b0d001e08002d7007170803c08025d910bfa880c8c6a7c8001e72ead400040b8674007e125fe801702c5b38000c12f89000ea0a4c0c008808046df00477c8018610e0c00e608023a70018d080640207180114235c8000a808009e30036908066080215f0008348044408c1c003cbba5fc00720800f43155a808006024034001e080f79d00261880161ffe3c00320800ce50295b880a008003fd04fe48803e080dc7b00043c809c08009a975917c80ca0800269007260808a41afcc01f408010032bfeac817e08002dd03d15880ae080c99d003e34800e046390004c080079d0493c88008,
  0x80e7c50005dc80086240f4003c08d689100004c801e08010934126a080280802e850122d0802092fef0003002321000240a3399b000008802407cf600004032aa80024d4b890011c4c96a801b4afccb0000e08208790004cc802208e6959000030803c08000e51fa028805a041c34007a382430001c080591b011b38840a059aac00a6080020b01636880360815b230000e482220800293017ad8807a08020c50164548012080a6cd0048b0800a2c1f9c0014080c56f0007848022080169702799080500806bbd0051d080280800c5f424ce0812813469000100800fbb005490806e080024b0800449020dc500540287d400060804b770004a080a838dd7000520801ad70088bc80240800f4f530ebc803c26604c005008256ab00010480840c562c0222720a4002d008028130468e0800a080509f01e7a48006020880003ccfeb68001a07349c0058080a5430001ec8054,
  0x8015290089e8800e080800b01645c802a08003371519b8801880eb88000608052e5013de4803c080c911000e74800a08049b500c5d080720800bcf01f07480504dc6e400a808037f3000a4c8046094a53b000030818e365bdc000a0891c000300824ae70011a08054c7732800601056d8000c0800fa746cda0801408000252b9198821a73725c044cc293bc00242a9afc000608013af00bd888094312c300060a0ffb0007e02d3fc0068019e7c00300812271000704802408003011984cc804205c30800125b226c006a15eac0002c080370301fc28803a082452d0000b4801e082659900007880540807a69000b7081aa081511900102c808678b9b0016c0802351005088800e080565d00784480840357ac001c0801e4d012684805010f564007e05aee0002a0cab5c01ae1f9050010e080aa81000384823cced21400101aa99c000c,
  0x80658d008788805208001cf1b48248098440f44003c66805c00b40813b2b000754805a097106d000020807e01b4c400cc0ab49c008e08001c1014b50800e7a1904006a0801ebb0011408014080b9830016b8803a092b825000024805a5fff1000780800f0b06378080c002a00002ac03d758035408002a51eb40081b2528fac004008007db47d4a4805c0be51400162648e8001409d7215000010808207efe4006c0804357033b9480087ab21c00060329f800360802c69015d9480240800ce50031f480060802eeb00a348803416c890003803928001740fc2d8015408032cb000ff0803002d8d0004a0806b87003934800c08029c3005284801c0806ae101ffd480320a50f0f000008806a27774c012c080c28f00258c82fca60a84001008003ad01b48c80420813847000480805602b084004621775800200810975001eb8809608011810b743c82aa,
  0x800581016064810e11302000480355d001c80800dc762e580808a08023dd00b1c48046080c7ff0004e0805a080ad65000e64807a02744800e801ef18001210e1a40008081d64002a080a4c3001220801c080138b004d88801e080001d08a9b480420f4368000e08001c10526e480160801393005fa0813808043f103a7d0812208000d3c0332cc0780801b0500145c808e39b6a0006e0809463000d54809408006550086ac808a080036d050f288288080044500f22884380800223053e68801a1b5a4c0018081d53900014c800a08003df0061b080200800f67009dd080040c4ea800560911aff0000148046072c900026438c34004c550a7c000897f724028c080785300423c80380800cf700498480900809cbf00f95c804c08003e50085d4800e080061700d400803c080004f080018d1fd07940be080007108000a3088c45001e05f430005008079cf0050908012d9a524015403a28400b6080008b0c65388018,
  0x4e2fc00121c8aa80046080e53f00153c8044089091d00008c807608027b3005aa8801808047fb00cf1880567a753c00be2437b001dc08001cd059de881540a347000fe08001bb010f0c802a0258a000640800511073fc8806e0aaf8c002a068258004c069810001471c378004601e4bc018882a03c017a15938800404ec468002008000bf0341a8804282814c01ce08193db0003588034c2c79000300800dff033b70802405a288008410c7a000ae17771400260402280148080008908001371d968900960801025030264806e0800b0337c3a0825c0a48980024404ca00030ba0780001814b710004e0226140008116d14002812f5c400b6db6578001608392170000cc801a1482880010179e98004408075e50005208052080430f05433c81da08000a303e4d8816408066cd0010c08102,
  0x827b6f000b3c801e0d8dd0001e08013451c4c0c800c080b82d00561480220801241235d88800e0800cbb00181c80460801bd1001fb0802008032b30006b0803a0440c400240800ce300761480360803991000468804808000c5018be88396072e7c0102080332b00ccd880260800dbd00218c80340800ae509a9d480020803263000a10801202e52c007801cdcc00226b4d98000e080a9370099ec8036559a30006c2403880016027684000608004cf08005a7004321002008003c7012b60800c0ebbe8002a0802f570006748060020cec0072080300100157080640ccb8801320800b650056f4807a0800e95002bf0806a217df400b008041bd00dae480246cb43402f2063e10001e08000610578f48170dd4d7c001c09b7e403d80802ecd023d3c801404ef7c001c08007eb002a9c802602e5e0001808042dd009250804008003f5006c90806e080b3ed003ab48016080228700d908800e,
  0x80823f001d9c806c080a207000d64800a08a86cb000018809608002d727420c800608000e3177ba080300800d0f0909008020080022d0d67c0809c081bfa90001b88016098fac00c8080063d03d064803c0802c87008194804c038c64009008000a708402480060951573000030800608079b1009dec805a08cbb000b0080159b299d7080840800fad0ba57884b008001c900aad8837810c7c800161014fc00127d0e380002197f7400280a5806700000c80244a41bc00060802bcd06d0e0801a1c82fc003a080c46f0003d8802c2554a0001c08017f300b1a8803008000c791dd78801eaf0bb4001889d714007a06195800600802ce3000cf88076080007f01f9d480140cc4cc000c08006f100bdc4805e08002570cd980809208ed6cd0000148124080151700101481fa3b0960019610b29400d201d55002ac080004708001cd4d176900901247e8016e08000bf04ebdc80380bdc4810000048030,
  0xa55d400120803857027980801202cca40136645a500162080254b00158480cc09312c006822af54002a45dc30001208002f90120a48060080094f00464c802a08006c501920880520800e1d005784803e528a8801d217b1dc012e0bb438003c0803dab0116e080420806f4d0065d4805a1c5388000a082060300015c8002080074f002210803a0a84c0b00000c8066080006b080009502f0d100ea63a98c001834caf4001a0800b5d3b8c788064d89330029c02a5c8004e082cc650002e4826e3aeba000ec08126f70041988126a7c194000608003fd00f2b0804608103490012e4800c05abf4005a03c6180096c10d04023c0801b9d0009148058080024156b92c80505aa8d400226b9b20000e0800f250fbfd4806a08016cf011f708042021e9400260816b770027e0803c0c5db80046080050b0e4b7c82c6080c51b005b308046100002f1256648020,
  0x9c7ba800ce0804e8b00109480127a36a8001208002bd011e04803008034c90008bc80400800dc90ab3848030080464301e99c805a080033d0056408020425200000c08002330796b880280239280014080048b008fb0805e08007eb34d1b4805453c1fc001e08000f102ba10801a033c4c01265fa130003408008270084188018038e68001a749354000606c0e800ac080083313cce0816a0802f2900721c80302ebc2c0094090fbc500003c80e40802da100570c81b046592402d0ab78cc002008011a5005d2c801e082fd97000080801c08001010201488032027de4005a128db0007208028db0081d480960800b2d0279a080420803f3d003fd48034080166d0fc84c805008015f7004f6c800c03637c0018bedefc002808c13c005c01fd74009a08000a702d03081f80801ec10445e0810e0c93cc003cb3fdb4000e090c70004e08000df0187048018,
  0x8242ab00116880dc0800f5b00bb50809e080222b0155a48012080055d0c20f0800c0801b050786b8804008012cd009288803025acb800560802a6d0167bc8282080191521a4f884b408066eb001d4080060827dab0006cc80f001a2d4003e12e1c8001c1ef960004e080076d0800823001df5003c2beeac0066080002f08000710675c100120261e4001a0a3718004008001a3028068808408027370067208032080f8cb004cf4802a0800b03069ad8801c1e22b0003c0423d80048086e3800200805675001528802801d778005608020ed0091648046180420008608032c9017e7c80ae0d63b80022081567f0001d481400808a6d0003a48012080038b07e31080d20803e41017d2c804627a1a0008401c0f80066095287300000c801e0d4bb003b60ea0d402025a0660001408f0de70000688064080095f0736b0800e916274001008011fb2564ac80360815ba1000c7880bc82505001fc,
  0x82ec2b0001d480a20801cb5092fd0800e236e7c000601afd800dc058ad00038236900004608294110001a480620ba670002a06994c00280d2a8c001e15eaf000200800de7003dd080840333c8000a0be86c007e08257d5000258808661ee9c007205e50800ba08406bb0000d481da0803401000da08196424ecc00180800565002e448056080089b00cb78800408061e1001290802a08005950b717480300738cc0048235b54027601b120023408012fd0014b880c612c7140008038054000a10ed98003208000e90f90c4807246c540001c08001c1021c48807a427a3c0018797e240078080229f000ebc803408006bb10262480720270a8001401c400004655a274004e080eea30050e8803208002d70800337005405001c0800925012354800e08009ad50af208024083ab8001833f7d800be08aea190000848062,
  0x5270140030080008303df0480585642c400240802fab02fe4480500a9e640058510c6c001408008bd0398bc80100bf09400060812eed001188800809b6a800060800fa1272b0c801613ea20015208001b700ac648036065030001e4e242c0012080006d08002ab07d2d1008e08094e10002ac803c847eb400d20864d9900004880a2080267b00138c804e08001af04edc88476080635f001bd482ee15377000be06f8ac010a579a40001802a73000460800bdd0f6aec802608004496217488012caac9c0076080151729887880367affdc000614061000140800eef096908802a04ce14003c0b4ab4000404c7dc006e0801c0900c608804c080075700f3c080300820665000120801802e8f0008008044fb01117081420802ba50014048128087e4a9000184802808015cd0ad8ec8518da0c6c00100804cfd0029648002127e880016080026b00e6ac803c,
  0x9f18b400b6132d78003a0803ffd00440480960806fa3000ee880600816ebf0000a8802c01d350001208537430001cc8090080132d000ca4806c080486b00a274805208036bb018d5080560efb640066032d08058808016931947c881600800191ced58880186416e80026b4329c00340294fc0042978600000208013ff001c54813e02b480005e08000717f743c806002f6340002080033b01a600800a10dd0c0078036cb400060802f29001170801808000fb2202c0802a080340f023a0c80300805a1f002214801e039b100038081028f000220800a08017bf01107c80540802b4f00228c800808024dd005e4c805a0800c5b0a8ca0802a6e9c140382080038b0155b883980800acf054f88805a08016eb05396c8016080025faeec88809c08004a90057c0803c1d6748007e0805b010003248078d07dcc001208009f50ff498806e62d2ec000c0800cbb003694801c0802cef00e6048014,
  0x9ac60800aa091bd9900001480400391440012081495d0005d080fc04da7805b4080089f051af08046080139d001a34801a0800223336670803a03a4c4005a083cf950000488014080028d034ae080fa0803f650030cc8048269ea4015609a05000923ad1ac00040800257080041b016fa50026080099b009b78800c5f8760001e02008c001e08000350841b8803a086de7100003c801208004450156f08032563c6c0042080276b04ce088042080007f204b6c801c0801df903a3bc801e0bb6b0002c0800e1d51611880588726e8000e08e0e2d00002c807ea856b0010c0801279001368810a9edb84006ab55db0006c080ca4b00046880f20826540136067098033c080050b00d17081c8080153700c7e080300d75800038080164f00fe50800c975d880016080614b02624480380804b0b000f4c802a08006230057f880120803bb900437c80f40800d1f00b9ac80920801381001f788022,
  0x230d3c024c08015b5015d74843823d444001e08498f70000f0801408001eb022538803c08002cf04dcb0800c0800f0b3c32a8802a228c3400060825a870002088018886dd800120c5b11f00000480100800f4d0061d480140853353000034804c278154001a100002fce6d50800c9c4a08000a080050900306c803e1d1f580012080028107193c801608018b900dfc88026023434007e021770000408006b92a0498849e08613cf0000cc80140800b9b013f548010080013900ea9c8002b3a0e0002a1089740024081fd0300033480540825bcb00007c802408007bb00643c80d20264d000341d0418003e08037030006bc804e0870cd90000708060b89d5000a008000f100f15080ae0801ab100e424802a0800427571740804a08000efd0fea4804c04a094006e03032800303e3fa80012080413f002b34808408cee2100005c8012081da67000a78802208025430065948032080017f00d5e0804c,
  0x7e6b8c0024081151900019c8070080033700899480a22a07f8003808017b30025488004080470f00a1a0806010000534ad7e0802008b1c910000a0805402ac5800067b32fc003c0812d51000c9480342075f400480800f3162ffdc809e075340006c08ca14700002880160800e2100aa04802a05ea5800e004484800c008031b1034198809680ce9c01b02e1a2c010008002ab080a548596080124729cdd08052080085d563a9c80e6080011b844b8080047ea3f8004e080bef90006b4804480cf3c0004080215f0007a480680800a1fb1cc1c8006483ef0001e1e406c00460349380032023b0c0010080040f07b3cc804e086da89000048801808001f7080037700f409003c818160005a08043250035c4803808011a10026248106027ab000de268d1c00780800b93470334801e08002930819a88008533b58007208001fd009304803c0801d751b438480120802eb1001ef88082,
  0x8006f14296a882340800515647a608018033c90000808043eb026b60800c0800a7f128fd8800c216610007617d2640006064548003e081e9cb000104805201e9780038080062f0026d88042021b2c001c0800aab0087fc808c561cd4002e0d00f8002c0803f41002ba08006bbd5fc001008100ab0044c4804a0826d25000d60801802167000460805c6f011124818e07596801120802681004c8c847c083b98d00004c801e032110006408015cd00493880200803bf500704880c40800191019320805a58e594003e0fe8f0006c0800fd102915880580802ecd0005b880aa2a55ac010808017bf000c2c8042080149f005240801808038d500c970807005e890001e081dec001a08d7c00016130d64001e0801ba70261788044084bd8700005080dc08000c70ba6a8800e0399440646080e1ef002a3080020800b5d42472c804c08004071db8b4800e0806f2f007838805a,
  0x190b8800a0080096b03d368804a0801367016e4c800a09ba3000564214fc000608000470993b880940814425000b10803214c86c01960878cc50000c08212080122b02e12c810c03209400c8c7396c0010080468b001d64800208004ff42dd30803c08052270008488028080028300c288800c080009579791080560ea05c006a08001b705e9b0805631fa74009a08046790128108044044968013c0819dd700027082f4080146b00d12880ce02236c007c0806917000c84802c09bc1b100001c81140cae76b000004818a0cf18001b23ca3dc003a3441a8002a132c6c00020801ecb005f308054024698000a09e6a0100000c80600a9a3400c60800de50288d8803808022910014d8800408015250056708032207b54001e0a077f1000010803a080013d08003fb04b5dd000c0319ec000c021c9c000e0801c99001210805a35f234001682a550041008006cd00c2b082d4,
  0x8009f5007b0c8440156e3c006a06856803981375280060c10fe80004c3ba6000b40803c1700781880140801ef7011ab08004054d68002008000350b62d8808401e70000a6144aa4001e2c287800240d437000961dca2400302aea2400260803d0300921880366742cc001e0c1330006408011d110c488800608009ad00486c804e0800f430a11c0801803213000c00c6a50006c080011901c60880320bf2ddf000004806c080dc9300571c80840299a4002a08002dd00512080a86d0090002e04f6ec0018080085f0031a4801e88c788013208037f100d0a4817c3783dc01960802911000a808038080006530e710802a0801f0d0014e4805a193078001608001254655348236148610010e080315d0368e480344b58bc00b4033ffc001410d05c001c01a52c0002080075108007d3002561001208249fb0000dc8072,
  0x3e97fc00360801f010027c0810e9a61c40146080365301baa880cc08013c3148900826a1341f401201da9d4031e03e330004c0800649006d68801a080899b0003d480220801d6902232080128466cc003009a614001208084a90024d8802a023154002a080023315c2d08006080e00500072c804aae6f1000480800e1704f960802808000e30250b08060080563f002df08048d9308000500805c3900b420801c080dd17004128803662876402480801b4f09e63c80a20802c2f05b65881b03f05f803962fc254005e686ee0001209d5fc00440808eaf00850c807c313164008a080364f0055f88096080044f16e6848020737c2c000a08013810262388014027ac0001e0818073000f2c80100800269092d24804e8c5518002a08004490ac5e480300581dc0038080059903581c80460d3278001808018c100f2e8806e0801c8100840480461bd980002a,
  0x803509001f08801236bdcc00240809d27001e9c8018080018506cb64801e037590002a080461300126c80440802ce90187ac800c1ee50c001208007eb012ba88016080401b000684802647d2000030080496d0489e0801c0808a85001128804a08068710035bc800c0d8d7c0030029ee4035a08710870000288076080103f076d4c865a05170800240281400068084062b0000b0803a082180300006c80060808927000570803c2a16c800200800e3b014438805e08069c1002d548018080510d008c7c802a0bc688000c11f16000080809e33001bd08036037de4002e0804bdd000ca8800e7c61440004067824007a07a7b000220be56c0038333a240016082a97900099080146d12e8001c0801e6d000c30803c086e8c7000168802614dbd40006412be000a6080013908001cd013b3d0018da2efc001208001a508001d30a2b41001e060114005023453c001c,
  0x800e59004ba8802a4558d4001a080cb59000230807008156d70003f0802a0800f4d203cac801402eda4002241b0b00048848820010808000b5080011b0d515100080803e23002380802408017bf02f128809a080051b03d95c8122d4ec4005c82f6af00030053d9000020289cc003c080032b080035b00ac5500101b120c00242d2ebc000e080844700f3b0801e0803e8701d914813212463000d00853329000030803e08bda3100002c805ea2bcb8002017829800306884c8001e2df0bc0072090e2a10000388058604848002c5dffb000220802807008ed48092120e78001008002a55792e8801221b154001808020e7000fe4802408064a300732c8020044da4001c08010e7000f24800c0800371080059f009ccd0044080836500307480880802309001884867824f57c026c08006bb006f2c8028033054000e080346d061e5080240826dbf0001b8806c0d199000c4,
  0x337ac003c033784006c022a44007808004eb018454802208008bf00a3c880981c1ed8002808003b999e988801a68b3840090080b50d0012ec808208040001ca08000a304949c80760cbe80022e0805bc901238481282319340060080a52b000514802208004810542d0812c13144800241ede3001980802d7104fe00804a850ce400de08016db00635080460839e57000444801e472968004291e204000808006c506f32c800a177840000c4b5a7800189e1eb800920800a7b32f21c80cc4c305400120800445006778822e1268bc00c6bcff90047a1e0274008a0836a4f000148800a0803f3b001ecc802a0206400012080157d004a04812e36e3c0004cb11bd8001e0495840036080094f03690080140801b6b000d2880eaa8e9d4000c080052f00b8c4803a0802e3f02b0c880843a8db0000205506c000a,
  0x14a79800c0080121d00fa98816407a210001c0800fa70010c8801a1319a400540801ae3000aac80160843eaf0000f0802a04be04001201a748000e4fa71c00600216ec000c0800d1300133480342357dc004202c9e800e05b3b58034805fa6802560e9154005c0887961000044802e0801025001ba88012088f1050000548050080ff070003c4809a0217b0000808006fb056fe0801c08056ad000d688032080103d0013e480ae0ad21802e2727ff400040806f7d00138c801e1481a0006008001c90448e080484e7bf00026080a1c5000c4480040807a1100027c801403cbd4010c08030a900063c802007dd140076080546103621082b8080113948cd2080060802bbd01b29480780813ad7000d4480260814d370003088034080011508001cf02d9f1005a0801bef00a4dc8044b8ac6c002808005a71f0a348150080004f1c461c8072080485500072080020b98640060,
  0x300a0004614573400244b8e4400082730c40024084a4f50002fc8006080017534c1c8804e0849e590000348052080b4e5000258804e0800061a0df0480980afa3c00ac080010101302c809e045218005448d3600024080cd9f0002f8800c080b821003ec080163aed5c00d8080931100198c859055e49c01cc081571900278480242556fc008ada9af0000202c63c001680f0a0001a081458b0008bc8010086801700017480260800c6d00418080480d8a1000240f944800400800dff003018802428c2600054080227f00b9b880440c4910009408001bb01b648809618987c00188d62f4001e057db0004a08033eb04ca148060057d6c00960800293008f3082b6060ffc003c080090506f0b4803803163400e40eb6fc0082084c18300003080381e70a000d2080817f0003f48106080017b00fff08002ccc97c01ea,
  0x2b713c001e08064f701159880a811bf380128156ed8002a0da5ac005e0818b57000768843e08008ef001af4804e080007f294840801a08002bd01eacc80120803c0105f068806c08000490a95b0804802a700002a02d074003a03b148006c051ea000c8080024b2b85908214080013d01ad1880080803029007f58804684a1340134080757700218c80a20804c4b00082080540804c7300aa08804c0805d3d001c20801e08001f3019794808408245e1000f0c81a00820ed3000b0c801008000670dc2cc8012030528001442eef0017e70ba8c00ec08006530d93648084082d57b0005ec801c08005990ec16c80300800dab001974800e080055d049a60806608003a1008b34806a0ba9000012c10b3c004205f4a8002c0800b03003e0080be09222c0078080a0fd004734800e028748001c0808c9f004ec0801208005fb068d84823a08030b9017e9883123019ec002408301a9000564800e,
  0x800b650322d4822e08000e9234738862a08006a3276b04800ec92018004ea12eec003c0800e2104525c804c0d90a4005608031d5002420801c0325980024080033b2f83e0800e083387500031480060800067135d28806401eed000143e2dd801120802d070781d480020816ba1001f60804e08009a900272c8066080015b00f538801808003ad005f68800a474ffc000c08039e504ce3c803e080637d01bfe080300292c000040fa338000803f50800300801c13019d98802a08087a1009d84806001e04c011808016eb0a794c800e0374080132077c140040080251301641c8146034138026e0809ac70103748020057764005a080015d9b9368802408003fd005fe0804c0800905035fb8809c0800e9b08d630815808298130005e082680803fcd055f50800208079b101937c800c080277305b33c803c0d4a2c004624cc3000421163f40008815cb4002e6c0300001e,
  0x8001cf03c044801038ea6400180805fd50053648008041524004801a0e4004e233d08003a085da7b0000b4801208060df0258c0803e5887fc0120080131902fcfc8018082ab3b00037c80be050f8801ec08019fd04350080c20802c9f001c4c802a0d8f6800be0800f7f1c3dc48168080fed7001be480501046cc004e080073710de60807c080154300283880fc54a890005001cf10001e080063d0041848130080061105ced481a6080243d00174880220803f5f046fec800608001c900b1a8805c3c9da000600800a6700a7e0807c08095090005e8811635049400c6075c5000820800e954a5b5481be6142f00184080127d160ea880b40801a9300d1408024080052f0561488002080078b0b32cc800c084b10f00004c8010080041b03b274800608003ad004770800e1350ac0006851048003008005bf0e8ee880ee67776c000ea01f50000a085965700023480a49af3b40088,
  0x80015b0162cc80200817fb300221c80120801ddb00fe18805208018fd117fb480060800655097e78801e080085900e4fc803c466824011a34aeb000a20800e21002b148014085b6a900003480ae080017f080024b012d4900d20800925003acc80060822a09000478801ea55c3c03f6049a9000661a4604001c020d5400660800b116507c080780800cf7001d10803e618fd402c212d470002a2059a4001402e4b4000c0c8b94001c08000472bc71c80800c92e4002408091850055ac8082080019900e7a8810e07ef3c00b4081d1bb000234801208872470000308008080002b080005915ce81003ab03c4c00360803d210007e0800203c38c001208005cb2b9258800a031f14001a56d6b000280605a0001a22238c00b80800b4700330c84520867ea900021880b8080af5d001458803c081cded0001b080421000035080010105a4bd01e608021350dce60809620c0c4005025f1d40018,
  0x48f1802840973b4f00001080fa0b62a4001a080040f167338804c41e29000bc06a1980040120f780146174e440334080145907764c800c05445c009608343f30001e0801ec4683c00127a130000060800b89025be480380920e1d000014801e0806901003b38801c0801d7d0978f08128080095f0cd84080c4055ed8015202109400460800565023e088020577498005e080353b0019bc807e080438b000e1080360816705002a5481165fef78002a5941f4008208193f10001208038080a2290014f0800c0800e0900788880d008049e500133880660804d1b0276248020080007108000b3050955004c08002dd11961c80a208007b500d410802608012792572f480b40334dc010654bf70005a08001df65f49c80c0030d8c009208593c300002880d0080015d025f38833e33f16401000800b1b019ee480260800f5301c51080060801387001a14803c080043f02226480c00800a8501304c8070,
  0x25b9c8001c031da00030080010d5c9b808032043f9400040893f5500009c80e4c9609c004e080011508001eb015bd1012c09328800a40801a6907cb1085400246b00160088502d0000f0819e08055630018848008026e9c0006027a48001050a7980014277990001c0815fa3002ef880120d86e4000e08001910261c8804608032990047c4809e644d50003c08071210014a8813608007cd176a6c808a080075115ed48800c116d600050080ba2b0019c08006080213500113c8046d8b298006008013f3001698804408000ad08001371422a10532042e0400ec05863c001e98f8d8000408006b9040320801e080006bdc3ecc802a08016a9000cf0804e0801d7100174c801401b20c00ba080a0b70022e8802a035944001e08005151e05788004029e80003601ae2c002a080026508005950120c1001e08006cd00864c808001f10c0072dcbda001204abbe00004,
  0x267a4005801cefc0066080021d16c4588038080033b0a08e8800a080139d009bdc805a080034703d4a08036050394001808009ad12ad1c869e080016f1debf8800a080035b0721a4803208099ad006a10803408001370ef298801e0b7c0c0116080003b127c00803a17a8f40050080f7cf0012d4800c01ad94003002263c007204f2b0002408008cb001c48802807df280018080998500022880a8091d989000018804e08045c702e734801223d588009804c47800280804fa90072d8803c0803d0d01a04080180674700042080006d08004cf0219e500320815f9b002af8803033153801a4080028145a00081bc06cd5804da082a33b000094808a08004a310744080ee08015c500120c80262fc918001008090af00dcf880140800e75008c308060080e791000190806408013bb09fd08800819a0a8002206f9e4007e0f06d8002a0806791000bf4806c080004708000495820e500060800c9120a5408014,
  0x801c09001140803008268c1000060800806a09000900806ee3001930806a68390402d80801c1310c4b484c83beedc001c080c57700981c8012080007108000890212410036b1a02c0080080023b080051b01372d00181b8054000a0252f0003808000b3080010105c8a1002a080033701801c811e08054e9028ad0811c08016191d603880160801c99006dd48012080006b080010707f999005a0ce91c00305538cc005c23fc1400120808d370002088054405d7000a0081275b0009f080ec0801da5001928800a080045d0065f484e2026480001c3e15b80006081fef7000abc807e080009708001a5022ec1005408020510056e8801808096d10001c8803208005cb02648c80160a8b880026080662900036480a601fbc0001a1faaf400040801d89010434806e080b2bd0011c880360e27cc00ba080018d206d5880d09daad8008c08575390000b0807002b410001e0800455017904801e056e68001207ee940020,
  0x8bea750000ac804808016071478bc80120809d5b005318802e08009e301e35480480804453002ae48044080047f0209d4803409b33404800802eb702543480d408018c7001ad48010080007103924c803e91586800120800191039a9480460806845003e58804a08008ad00cafc8042080238f066440805810af700056057ab40022080824f005d60800c22b438001401b760026a09132c700002c81441b5f5c005806426c001808016130171e48008020c3c00101ccc5c0018080079f001d64803e08085fd00420880c4081e84b0003c080aa02cf7403fab74cc801f40900a9b0000108022081d44900141c80f6b3496000385ea2f00036cac9c4004001b5f400b60801cb50011d880100800e5d032f28805c08100150001c0807e04903c00180808c8f012be480060801b55126a28806a3d998c0006d40c88018808007ed03060880461d067c001a083ec89000188804c,
  0x80019100a7708038226c600030080ac09002000802a080299b0074bc807c0800bcb003b948024432c84000806866c000608058df00323080cc080279d0a23888156027a1c0654081f541000d5481080c091c003408007eb0077c4801208049df00bd7880240801f850022808036059c64002008018ad015c5c804808037610007b4800a08003f50097b080b408019cf050dd8804e08003ad01cf5c801810c77c00ce08027350ecea0801233b66c002208178e7000648801a080615b00a35480700800d8101f5cc801408000df133abc8004058dc400060bf83801f8028068022a08062410005cc8046081d93f0000a880c008019931f204881ec13c080003c081ac990013f883480801ca31ad7f88062138044000c08acff700001c801e080006708002771c3f61003a08005b30062ac801809eea4006e01a8a000064793fc000a08052e5004ec08062080009709037c8042080107b075c68800608021b301750c8048,
  0x220c0006a2cf664006261b53800040800ffb0173a08012080017b0eaeac80140800d3f024f0480282fc4fc005409ccb40072080b047000198806010000290e5068806e0814b0100089c80360800c6d7ee4d0804208229330008ec801c0812c7100162c802a161220005a4f3b24000e797db0000a035f04000602c91000240c4e78006630cd8c001e08000c5020be0801e080028300dcbc8026080062b04544880280801951011058803031b22800909cbcb800e4080003b0800137a9308100680e34500022080069d0024e4801e0811a7900015081aa08021350c9f6c8132080004f080049308365900c00806785010488835c03e140019008002690451208114052488002a08007132b44cc801403ae1c003a0806cfd015d6880380804d1b0264688024083db0005465cd2800ba100a2c004e08008c3028da8801010ac88001e0a641c001e080118d06c3008018,
  0x927ac004008016eb0235a480e60801c27094240802408046d5000988806608012df002e1c801c0800329af7bd480300804ea100123c800e695c48002a0800d2d00169c801e4b61b800b20dccec003e083963d0005d880dc0800b9b26ba70804a080207d1594e485a002839c0106082982d00069080de249c54003041733c002c8ab324002408003e5075f44800c0bda2e5000004805a080136d0214d8804e08004eb00a3ac800408001fd010254801808047b100f534803c08002ef0392ac80982cc4dc000a08000e30129a8805408092c5000210801e08004450066cc8120080b52d0034748014081fac00be08155290002108026b4ae4c001e0802329000758802a1d7df400340a2e4c001e840bd00038afb5e000160834fe100027c809e0801a3f003598816c0800139965a60801a52ea5401440800a130107b485b208026f5000ec08046080013908a66c80269fb488003a080006508000d3128afd001a,
  0xcc0c0000de12e2ec00264e48e8002e0ca59c002648c3b00042080017503b9448024080042505f9d4803a031e30005008002a5008d10808e0865e5b00005480189deaec00322ec1c0006006a10001b416843801981762c801820805bfd00ba44800a0fb490022a468a9c022c08000c7080023b0df10500b4080f38b000a5c80600801e7100ad3480020411f80024712490000415f04800260ba02c00185e465400280865d91000054800e08030a30476c080420796dc004edc46e0006c0c839800040800821008c40806c860fe8009e08038990010cc8070084a41700032481be0800e5900ca7080600803995006c1081c0080125f003db080c0080035b32fc108342422b5c000e0b6590000608011fb0225948018081e77f00155c802a0809c230001a0805a080985100037c804c0806f85005154805a080023b0800257014fa1003c08034690009d8806e,
  0x58964002208ffce3000018804e08002e71cf944802a080036d01a4a8808408001fd13d730804408005032d74f88010081c90100058880686e42c800582800003adb5d8c01e08019b503528c80180811227003234809c0807f4b000294806e080281b000c088102486f94002e3216480008080028d07f888803a08081af0053348014080107930a7b480b808007c901e4a48072664398002a02fb5c00120800e21042a50802a47016c005c08ecdd900001c8058049e6c003e0879b8004e0801e8f12014c81060815d1b0003f0804808009070022e08018081a251000330802408042730050e8805a0815b1d000234807217d5d0006608002655f4024807a08157c3001f10804c0d23a803c625dbbc024208000659a0708801c0474f000322c8e7c005208009c7027258801e0a5d26f00000c805005822c003c080cf4d00914c804e08159c10001b88036091bbc001e0264b0007277246c0136,
  0x8016970096c880d03881b8001e0801ce1000f84809c08002f9030984807e080010fafe5888002080a10b00084480660815f970000f8801008076f101b91880120d098c00ec080298701379c8004080277f00eeec801808000a707ffd4806c72135c000e1ce73000e40811677001688803a08003590195b48044,
]

theorem S0 : RSFrame.seg 52999691000000 52999691998304 0x410400000110500114000114100000414410014410104104000041150005051054115441515454000455551001451454451551414511441411450510554450411551550455055555455505515554554551551551555555555515551455455551555555555555551515555555551555555551555555555454551455555455551551455555455555555551555555555555555555555555551555555451555551555555555555555555455555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999690991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999691000000 52999692000000 52999691998304 0x410400000110500114000114100000414410014410104104000041150005051054115441515454000455551001451454451551414511441411450510554450411551550455055555455505515554554551551551555555555515551455455551555555555555551515555555551555555551555555555454551455555455551551455555455555555551555555555555555555555555551555555451555551555555555555555555455555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999691 * 1000000 ≤ n → n < 52999692 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999691000000 52999690991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999691 <= b) (hhi : b < 52999692) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999691 52999692 RSData.cov b hb hlo hhi
