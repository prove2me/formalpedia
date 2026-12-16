-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999727
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:37.409866+00:00
-- url     : https://prove2.me/submissions/c26d65a8-08e8-4144-83cf-6da92d9ef46f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999727. Every even n in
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
  0x802a4f0007ac835e080c3250022b0804a67894c0046080187d07be7080060ba324002633ba68004c08002a16fa980801a082d9f70000648136046aa000a4082bd5d0002d8801203fc740034080475100cdbc80a408001370527b4801008058f900435c803608009ef20062880d80800151080022d059599002408027ef01cd4080664ad984000c6e0ff4027e081ed0f0004a081f602c3dc024e1b7e6800040803143002070803229afac00180897dc0028080083314bf8c820a07d7d800561b3d0c001802c23c003672d9100004080038b004ea8800c055e30006201be24001c08027350e7a2c802610dd68004c332490002c5a3c88000ca62b60003a08055f3002a24806801c6f400480808ad70009d4805440114c000457621c001a1399e8000a08110c90007ec810e06fee8001a0804f67013564806a0808e250004b095dc,
  0x8012df007338800608314630009b4806ea5ec20000a2734740048081297d0001a480502c365c0004080224b01356c80120804645000f908056038a4400060812a37000a18801c1a7b40008c304d3800280243a8003c0807db7004c208062080010f02d8fc80180815a5500157480120800107080015d23504901b6080191b012ee4800c5dc79c010608163d90003d881d00800e8f0118a8816e0503b400603c4a74010c18aa3402540801241008924807819cf7c0010027894002609454a5000020803c08004bd027a18802808028f7003588800c08004a305fa008018080a74d0079508008080017b08002a506ba4100820336cc0026d4e630004004daf000060a4d6c008408c540d000084803c0800f6b06c954802a08037f1003c3080364b432c005487228c02d6242010000201b72401d80e9f1c00120800665c94578804a0837c0100004c8072080010f08003df01ee01005a,
  0x303a8001217e9ec0006080136906a8a8802c08045410009a0801c08f59800125d231c000e082ba03000458800c080061f006e9080040800d790d9ae880140602e0002e08019510be7ac801e033fa8003608003cb08004430055ed004a42aa78003c03599000344b07380006080042d04194c800208045af00065880520803b9b00066c800808012c1000ee4800a029d900060080008b39eb508036166fec0012980580002a080146b00921c8048646434001e080031d44ca6080080f7ed000285e3b00006229fb9400040800161058014800826327c0034094074300000c804208000e30128b880120850d8500006c803c0800859003a2c80ae0800a310096c08042d907940006221f10000e11d4dc0034080fd67000834806e080136d0077b0822008024cd000f30851c6247080024080038b0071d08038080011b27c6a080b836df50003608031ed001344801e,
  0x21c8c010e048698016c08015370bcc4080140800d130347488100082b849000438802607721c0040080101f016d9480064af640000e1d806400960800d4f029848800c0349a000100808c3b00294081b60e8644003c080282102dbdc802408000a3080017507e445006808009770aff24807802cb3402f8080902500018c81b80802beb010bf4804c0828115000edc806e0800abd0062008060080051706eb40803008004c70258e0804808042d30084d080700801e6d019110800c642618000608000a3045eac801223c89800740800a4901a84080240800acf00200880160424ec00620802f81000a78800a04dcc4006e08009f505219880283a5228001e7e1ddc00840800e5d01497c8008d226d40034080094dc099e4805c08257bd0004ac80400804c0d033f8480140805f09007f4c80cc069854008a08016e5000a00830c0800b4701dee886c0047a380040084d86300004880b4080057700b880800c,
  0x7f0bc007262a9480038260db8002821e6e8006c6cf7200042083567d0003b4815e166f6003c00898b2b0000e0828e0802573000944803c2a855400483d38bc0016560c100012143ebc000c556674007801bc5400320293c0003a49f14c0048033aec0006cbad50001e199b24002c38101400881adc0c005c08036110017fc801608008ef0057d880320800e6b00299c8016915df800062b8edc002a080074b0133388038083ba4d0000b88070093a080440691c28023e02031c027e080015b545dd0802a08f540700004c8076080094916deb0800809490270000208046a74684001406f45400180815af100043c801e0838f83000380800a02cab40026743f60001c080084101174880060802c0900216c803c098096500000c80120801a03001bc0802008001a501d8008058080b7ef001110818e,
  0x8007b500345c80082c8e7c002a03e7580006099d340016b9f0a0000e080d23b0051ac8042080055d00910080b2089034100006c820a080078d05fe38803c08054df003cf080540814a35000b8880500a7088d000008804c15ba30005a2e6ecc0008024ee4009a58db6800320800e8700c7e48052080010f9bfd90801e3ae7d400260800175010d188012080b3e300035c804e01f138005a08b07c01bc0812c4700020c808a0800d8504841880520802d4d00411c8278080085d002f2481fc08038a7014dcc83801cd7ec000a025db800060800527560bec8006c5fdf0001e2c95d40036028a880024080002b0816008054b0161800240800c313c4470803653d294000e4a5f480036080033b3d10fc80660455f000120800a21007fc480481613ec0012080095f031018809604594c00de08005d12fc5308076082aa6f0002dc801e0801ef700082880c6,
  0x6a62c001e0bd1f800060e0c04003e178ac003300800fb50b99e08042030f7c000608002cf61b1108070080163906489080600801675023970800c05ad9800180800acf00ce588042082089700047480080800355081af48022080045500351080848cc7a8001e08007db074a0c80420802e370080e88012080010d01689c800e0ec82800460804531001a94808c1fd4c4049810000976b5124816ec8b3b8001c0803d030044a08020080044f16c220800408025ab003498802401a4300030080f115000270801208002a50942b4806808029c300226c800adb1e780038080052f37bab880940290d000a2080124703cfb4811a08000c70220c8803e11feb40024090254001c9dfe24015e0cfaa0001603f44400260b0cf8000a0803565000e04803c0824daf00023480ce080040f003ec0804616d4cc00e418305401c404a65402bc08003c736c51c8198,
  0x80289f003b388070080170f017ad880240bc3a000066909b4001e0982c800cc08000255da080813808001c9013bf080d41ad848000c080614b0083f081ae08018a7050de4801210f170031e080049d01fd4c803005d86400c208000a30800269021ef1009c024f280024080c6b900205080180802c09003b008042027c5c0004080152b18ac5c8014080892d007afc80060802507000ac0804008448150000c0800c03892800e008010390068a8801e05d7ac003008000950f2e24800615db40001808054eb00d7308016080002b0c23ac808a1e7770002489d7c8000c080cd81001770802c0800da32e74e881f202f48c00c604e9f8003a08134350001ec80b60800f0d0c9a1880160808baf002ff4806201d58800580802ff900b148800e030e9c01600ddc7c0332c49d68012a08026d5028b54802a723fc0006201f00400280ff654003208000ad05f8e88022,
  0x81646b002d9c808008064010002448052080038b012f30826019d75002f8280000352b20081e2080214f002414803a08000b30241f8802608146b90008a4804801a93c00340895f7b00006c80481275fc002c225fac0010a98f9c0032044378003a080033d016c8c805a9c97500014027098001290ffec00180d2c7c00d23210d000600828c370009b0803469c8e800b6081a69b000acc80302028d400121ddf0800946bc13000ae5a53c4003c072864012008036bb000834803c030a5c00c6080049311b968801a1ec5cc014a6fead0001c0819dab0002e8818806b548020e0d77e4004a08016690063c880040811d250001508050a6d590004030db90030e08027af01060c80100800a1f002ae4800e08003591e92f88006c2c2fc00121d43f8000a08002f9080045d00df8d002c08031db00a46c804e08001cf060e00803c,
  0x80f2b90001a880d21c462c0034081484f0003548008032864000608001b1046f1080360800dd50016cc807808041b700230c80480800409024a9482a404419c00183965c4001a080138101f10880160b80a4001408006df029ce4804e0800a753bf2188004080002fa77000804a0801a350811fc800c080303701bf1c8118080365307227c80680208ac00b2aa74b00462080078b00282c805403ff3c0090080057701b62480380801acf0017a4800c0d2014000c2fdcc40024081278b000af48006080738100277080ba0800cb500337c801801ad64000a08128a10021a88014080115f04741080420801357000c94801208016d90d1348805a772364002a0802ba50190a080b808004d58bfa70803628991400421f3f80003208000950800757023445001820b9c4003c524d0400eaa6ea60012c05ca380010080042708008c30046f90032038d2c00a07a5f7400020800f4f0381808016,
  0x80082707c5d4801e087fc8b000058802808738e900019880b00826af1000838806006b698005e0806d730003b480fe076820030c08577e500009882260dbe7c0056080742d000530800aba4a4c019e03fb40013a080032b007d54800603ecc0011408508f900003880060805efd00044c8052044268000c08000c70c2f70800e15e7ec002a0ba860001e0837aad00010480360802d1d00dbf8803a08044bd0007a48030080eb6100198c800e1873a8003a080302300483c8030080090700210c801e08008230969d8803c379740004a0806d4f01218481ae0725d0019808041f302f8e082240f94e8003a04c584028404528400e808008417719e48050080023b080025f00848d00060800e9b00d2a0801e0801c130412e480ac0823ec300006c800c08006fb1d07fc80b40803f0d00c48c80186ef10c009c7af574006e08001c901f23880040800047207c00807e053db4001a153dd0000c,
  0xc4a4c004a17ea200046081dec1000084809c080b9dd0035dc800208009f7014fc8800c0800f3146b8008030080014b04592080b80801349002790800e087ff0f0000bc80a209c8b000ac08006fb12904880083026680012051e0c002808044bf000444803e080008b08001390cd529002808335b700007880080803b2d001e8880600811563000518800408002f903b250805408011fb003918802684c59c019c038424014c0800aa9061c3c801008002ab1913c480140800f590025e480302a4684010e03fa7804d801c9980096080009d08000ad1bc9b5001406500c0036082f17900023880460800e9b0c10ec803004aed4000e0800133014e9080880e22c000f0036f6000140800515284b78800408000e501d91080300800427021e708026242a3400a00804ed7006edc808c080142128274c80400fe30400080809b1d000394803c039fec0094080a09d006a2c80807c8254002a080151f008bd88012,
  0x8006410106b0801a035a5c005e08294dd0004e08014080f0e3005dc8807e08001850d118c804022a7b400680804db300619c803492fbbc003608000a701d8c8804a02a49c001e01a858000606952c00100807907000924807808001df1354d4808602522000ea080b50100218c800a0800e6b6363a880065a2a0c0006024ae0002a2630dc006e0800cbb112f7082c4083b2c30000c88270080f137000d188006040e34022808009430c0d7c807003d404001e0804a89000330805008007eb031d90802e559b3c00c008082b5000c24807e081e5150000a880180d23d8001ed5057c002087aa8400b808007ed06375c802a0803b3901cae8800e080266f02503c80600806cfd005dac802829e4c400720803b1b042d688024080136901671080f80800d8500e32080040dd98800960a2aa8b00000c80440806bef00b02c8030080018501fa0c852c0801b41006e348048080082900213c8054,
  0x805afd0003988034339b100042080049303d23c804a0a48933000008807008803bf00013880e008002f501bf28800608062dd000b6c8376258b4001ac0800a9906ab88851a1fa85c001e13fcf800180fb6b80056080042d28543c800a05f688003202072c00100b5e3c006e200198000c0801b37056cb0801008014bd000c90805a0d54ec0050408794000608013bb000f70801008000a308002830220b1001e5ae8bc0054a703940086066e00005e0800aab002a8480327af7e0022e080577d00baa48028087232500012c806812a48400400e6394001ebb0038001a0fd88c000408003d10c8ff4801e080083f003a5080541d3ad8005c081d53900011080407f5c30003608002a101c8e4804e080c39d003b8880020e953c002a080041b14d350807c0800455080078d0039790096080036d46d25c85780827b210004ac80240824f9b000134802e1e95880054,
  0xfe60800160809517003d2c8054080e7e900051c802602b0d801180803541007d58801e01d07c005008005bf01f7bc802e080010f0800277022081001a023e54001008140f3000474804e0adf1000d207157401b805154400dc080224f01277484a611be8801260d84ac00121a9398000408002f9300000808a0802a5f001c14801a081a0fb0000b8802e0800e210110c480060800481014cd0800e0809faf00e7ac80060801d35026ae8803a40cf1400365f97480024125100000205a9c4000a0800653016d288104111ca0000a0805f47000834807a086878007e0a30e4008e0800a8b0111c0827608029d700722482967807d801f22c581c00160877da9000048801a080050b00bad480880801ec70026f480300800c3100746480020802135004fd08004080260f000d388020774ef8005e08038d50471cc80500dcef4005e080285d0b3c70800c08052ab0065b88050,
  0x43058000a73aa3c00c83d2c64007062469c00320855bb5000040800a0fd77c001208031910406c8804a080025f0063dc803c020d04025c080005307569c803208035710006208034c42f48005c08003a163814080c6447c1c005eab5b68001808b7389000018800e043e1400280800c9100360c801e080036d1d4ea0801a03b054002a3a1038001208001fd00b3b4807e08000ad018d78801c0806b5f0024c0800c08446d500004880080800a810110988012081bad3000154803a08197b1000180806e08206f9001384806408029a10049bc81ee3800002c73f88c01c081e6d9000078805008020e30057f885b80800b1100a01880949bed1000600807a5f0058b0800604adb4001a08002090f311080640e3328003208014bd011b34806608001fd00b2d8806a0433740002037b4000660806be1000584808a08001e7182ea08052917dfc000808002a50abeb48004d289c4000e,
  0x801c4502b05c8030081f42f0006248006ad48700032080bf7100038c80b85bf35c000c021264003e0804465024fe88064080003508000bf0606c1005008092470027a0800a02aa8c000c08039ef00a824804208009a30e5bf0803009439d1000030806008008590b03d0803808027b307652081364a586c009e09c208001651f234002608000830800455045d41017808015832f3df080d80802d4d04e2a0831408005db007268803408020b114d1b080140806d0f006dd8801e027164002a0803c650003c8803008006f708135880a0080d8f50048a8825a10a924000a0ef6d0001a08010fd001424800a034ab80054080009503e400800896cad0003c081539b0000c8801e08002f903f0d480520800b0323b5d8812e11a934001e080008b34f00080043446b800360800029080017f14967d00123dabf8000c33c7b00026081990700008c800c43eb8400ee08002a50199b08066080098f003b048512052760003c,
  0x2d4a940060121bb4004e080421f006b1080780802d1d007ce0803e08e976d000064800c08013f302ff2c808254c8280026081846f00085c80580703d4001a06af8800120800d69008834801e0802291066098806c080002b0800175198ca10096080513501ebcc80fc675ab4000608f339d000010800a081b917000e9480240800c9d52c0d4810208219e3000090809e0800713006fa481fc081e94005a17aee8005c08000efbb4db082020804e17001a64807e08001fd0ea15081160830a4f0000c4802208000e905a480803e0a05ac001e080425500065880040805a3b000cc08002080721100f9748030061ce402320502f8001408065a10174d080be01e74400300fe06400683fa114001063000c001a08dbf00064052278008c084b30005e08068ed0025a481460808f830006c881e60aede401b60805123001490809c064c4800047469700024080099b0296288006,
  0x1afd4037208023030580e8803408973000600358b0001a08018fd00a2d4804e3e2820001c6f8538004e0818e3300009c80320803be3003148800c03a39000160810b25002de4801e087d97100004880061c1a54001e2af96000de0801ee30e471480140b6abc005e1f8a80001808004d503285080560985240012900c800198b01df001a212387c010e080008b027e10803656379c00420800445054000807408002b306c8c8818608968c300007c806a0cb958005006263800220800e9b192a8c809c01cd040048094acc500000c814a066b2801a640579c00580822477000264800c07b45c0068053cec00660802fdb011378803a082293d00009c8068080028301fda48016435498001a02a544006c07147c000409380ef0000248026088a18002a2b967c010608001150800133035f29036ccb91c000ea,
  0x800061258f2080782f4a700276afca0c01540802a6b0cc054810805762400b6080025f058520835a0414140072d94098004c08205130001b0805a08002d703ceac8018080059305bd04805a0810fb5002b388006ce6e5c008c3756bc000402ecec00082bd6e4000443eda400120803c970086d080440800c115c8f28801608094c006c08009c706e244802a080065502c4f080920e1134001e0800683101390809a080003d0800233081a15004808001d30c942c82420d7b88014808b8af3000078808a0818b1d0001d4805409bd9c0014080221b05782480a69de858007e0811999002e44845c08001512f4b1c8048022a7c001453f2cc003aa20be8000e0888e3d000044803c080204d00550c800405666400200b665c003608831c5000080804e080040f00a43c804808654ad000034800408001bb0507fc801a08a894f000038808a08003770056b4808208000a3080016101a1010182,
  0x80009d02ea6c802e0801ec1010fb0809e23ecdc000a03846000aa031d9c04361bd32003ce08061cd0040fc804608058a30074e880722ea06400020800053080023305b311000c0801979002f68801008062fb00a218802c0801800012080568f008f84803c5d8234001c2c5b9c005a02d94800600805cd7004788805602894c00120b3da75000008801608003137d27c4806e01aea0003a05589c000c2aafbc0066083ad80008438ed8004e033a94003642373000d2080409103ed5c802e080e2fd0075908174080f0f700034883b43b92200360b76d2000420804219005094801a080191b0064d8803c67843000360828fd30000ec801e22de28003408004070196e08050080000d1bee00c012080a10b0001dc802a0800d79272c988052043e3c00081046cc00220800071080007f0b259100f00df0b0000e080077900613c8010092f1c00aa,
  0x80258d00611c801c0863b450000cc800208224ef00011880342a6870005c0225980018080005308001150c9f990006b3a6f4004016c9140006080011b03c6f0801255791c004208007ed0aa71881381eb0b8000808008f5932ae8800602fd1c003a05eba80024022500002408000d308002f904d26900124d60dc000623e008007208019b103837c80242909c40018083285b00018c80961ea200002a08155930017dc802c0803e2f05356480ba04e9a0018604511c05f808000df1c503c8092080136d008140805e154854004e0801c2d03a098800c095fd0005a08317ed0007a4801405ceac002e08007eb306168801e08010c1000eac807402d3440022cf9ab000240829f80042080017f08003770106bd0012badbc0003eb1335c0022080009d0800119115e01001e080019902c634803008001331240148032375700004c898a580020081b0770013d8804e,
  0x51d8fc009e39f118002e021dbc000608007e1002f7080500803491000ef0804268e73c003049342c009a081ad190000d8800237d9ec00040a7e4400380800b7b002734802e080002507d820806e0c4f7c0004082a11300054c8008214c84001608028610060c0802401ace8004408bccfb0000b0803c080035b04515880ea01aa8c02e208010c10028a0802a08ba44034e08122530024d081720821d970003cc800208202670004d88096084dbc70000dc8046080254b005af080180ea8a00036030774003c084846f0000fc803808000e508001672ef46d004cdb090c003608004430800517005ef900145e7560001c0803079001368801e0800b990284ac817431fadc004404c85c002a1132e8000a08305dd0000fc80120800167045ed0800ccb0cb80024080229f0136508110081056b0001308186080408700fd6c85a608321a70004e880421a7f8c000a7f41c00056,
  0x80521b02f99080ac026a1800a2083332500081c80ea080fa250002a0801a0a4e94001e1505b0003c0800481099c38800a083df51000054800e08000c5015c088066080844100f60482d4080008b080a548134080060700499c829e10d730003206529400a008010bb0bac24800cb4b4e400067e0a680050337c2801360800059296814802a080079d00d6988026080c8cf0020e480ac0424d4011008008ad008d7480120803d7502c8a0806a0213840006082538d000480810408020b9030c088030028178001e24251c002e4b1f80007a081314d0030d4803c415a3c001c054e4c0018085578d000084800282b6680082119f34001e01a0e80054080010d323640801a01bcac00b80200f403ec0800d8b02389c802e0344280032027964004c0805d5b01e98480a8240eac00ba08006ad00a06883302dd7b8005608001bb102aac8004,
  0x247a6c000a62f3e8009c3edc3000fe08007450381d4807e8108f800be080052700ed6c831421d5ec018616e1e800d6051204014c01d94400e422e2d401d4080220900085c805a08005ad002c608004080c173005bf880180bc058001e1f142400180295d4003055f01400120832b93000048801e08016f91ce2dc802a020f58006e57eb94004e1474d000c408006d306c468804404e3a0018653dbcc003408008dd009e94808001b97402620807f6d0022f880080847dc10001188004070b3000300f30900066080020b3595ec80500811b81001dcc807859fc24004218000250e42f080640802363000ca881ec074a30012843bb20010e0801bd70016ac8022080d81100108082880838b000bc03fd48001008005b332bbd8803c042660004e43fadc007e0800fa10014e880560800c7700a18c8006,
  0x80059321bb8080c8357d30006a46eec4005a0861b5900004880900800139080075500c1c9005008007730292d8800a16be4c005c039a640082080004323c208823408013bb01ffb083c20800c8905eb648052601ba80032081c14b001534803008024c50115e480846940fc00bedd3400014a09b3c4002a0824d910009188074080108513d3f0801204843401320594b8004c0874cd50000f0806e0800c9d0122b4801c086d5d9000024800c36d6d400020378e0008804e450000c08000ef7d809880500801c19000c5880700c10380020082893f0001488012080079f46525c806c1444fc00fc024e5c0462080450500034081200800c112c030080a00d7ac0003008001a3009f6080083339b0004c01f578001e0625140024080017b1406f48018057834004208000df016080800c0299e8007e0805e070004bc801e080067f00dbf08006080006d0232748014,
  0x8007cd504324807808020c30073d4800c0802f75002acc8012b423d0000204028c00424ccc28002808002875ba0b880a209f624005a04692000060800e2f0268bc802a080010f168b40801e403b84005c08136e50000c480d824f394020a20d3e8010c03519000aa45247c02d008069970194bc80542e9ebc00342c87dc0012080010d08002dd013399003e1871fc002208100b50020e8802a080340f00e6dc800c0800061037d1c804e030480001e08613c0090333804003c080085906a7dc8140080358f0065bc809c8d6b8402e20802e3f0005908174c3a4d80030db1138000a4e89ac005a0800685022020800608004e1556a3480121a901000069051540084080422f01c5fc803605f7f0004e0804bf100a2248042080251300093080200800139080018d017571004049b2d000320805345005774802808008e13b99f481b2030758007c,
  0x1bdcc0018355aec00ca0febe0001a29cfd4000c080157f003bd4801e08036cd00131881780800e17024a0881460c9014013e3417e0018c0803a1501635881ec823390003408001eb067f38800c0a0890001e0800c89003504802608096fd0006f88010080c5d70083e88066080022383070c801e08000ef216240807820d690000c0800bb90058688030080042d00598880a408001e71ef010803008001190302b081a20a862400180e5374000e03712000047db368000c080008302c400801a18752c0066095f0003a81b60b0000a0801ead1088ac800e8a8c8000760800cb900873c800808053b901a9e48072080007f0a02e0800a2d6744005a03637800423fdddc00200816ac30012ac80041eb7cc00120804d2f00076880bc3f40d000be177474001e0800397034a5882c008015b5000b38829a43dd5c001e66eab80016,
  0x74694004808000c50314c4800c0a13dc00420800a8506036080a20806a7b00723c804498c09c00400805fc5001704809208003fb009bf082023a944c020c5a27ac0018080eaad000d94801c080741b00030c80500800419004e5c80520800515026928818801d81801300806631013e1880361bd0d4001e0801f7b172ad0804208017a52074bc8024c39804001e08111eb002298800e40520c002e08000bf0141f080b01b5530012608055a9004e7481981441e40082080574d00039080200994ce9000010801208b7e0900007480340802e6f000bac808615d8c8005a082a3530000a480c408035ef00d19484a499810c001e047aa800f80800241036ad8803c080002908000bf86e7f10040083b5d500015080300556b0003e0802b7b098af4802e149cb8001e6b448c0054080011b75ee44809c0800d4f53eb84813408005093f4ffc80be080af570011b88054080173308187080060318fc0050,
  0x801b7f0cc5fc844802019c006e0201f8000412342000300b43c00078093d50009008049000e40807e410007388074664d800052731964001e08008234781a0801407abe8000a16335c004408086cf00041c802802070c000c02817c005a080183b01644080180ed5700032025d0c001008fbad900003c804829bc14011008dd3d500002c802e080092b0f0000802a165bf400086e1cd4005404f3dc0148080032915159c8026080050b07131881b696666405104887ec0078049654010e080002540f78080280801aa701fe9080060800097080018d01a00500200809e17000cf48076039918002a080178d000d448032202040000615d4ec002e08130b70000d88018049788005c08de949000050803408032e90279d8800808079b7019e8880460800fd900120c801e4ae6b0002a09bea400961835100012,
  0x834ed300024c808c0800955b27e9480346048fc00020803b39001fd8806a03d5840014080156b0ff63480160800d13614a9080300800e1d001d708032083eba300010c802a080032b2990c8803408af36f0000308098863320000a08044a100ccfc809208000e55f3db8802808060850016f880681101f8007e02303c00461fa04000d2080241900729c8008080201b004184800c08005e70057bc807208002ab0e3db080120c7921f0000048184081eb5d0004ec8002082ffbd000160802808005cb199e9080ce020564006a080017f00a92085720800c6d05767c807e01a1400004080021d009918800e080058f007bc480c00801127034d6c80a6080c91f0002d0804806d8c0001e080263b0448ec801e392d780012080040901ec6c80507b7d5c00580803d91002c34803608b65e5000018801e08002c5034bcc801208003df00e358800808023510009c880720800da301d50481aa087533b000040807255811c003a08000d30797e8816a,
  0x800c5f001248809e0823a5b000284802e08004e1002f70813e083b3bd0002f48020b5325c0046080de7d0001388018080f35b0039188006227ba40012080dabd0015788020020cc800180623c8001e079a3c00cc0811f6300419c807e0d274800240805c330014208420350660026496a49801920800d2d024184804c0c54cc000c080026900ebbc800c0801cc900285c800e08011fb0fe450800c0802479008188800408008214514d080d20822c15000f848050a7845c007e080055d007fd08064185da8001839e4a8008c084b83f0001a08082727d1c00620bea0800601a5508001653a78c003c01efb400120806493002b50803c06e658001e805074003c99d5b400240802c9f0008f48006080115f0cb7f08008080605f00034080f404c99800240800d4f7f2c30825a081cd93000e74800a080014b66f64880a40801499003d0085800808ee70012008042,
  0x7b8fb802460803ae50006e480020578d8004e1f96fc01488149bc0096080008308001a31cdc710020080999b00515080bab58af4005a12ba08002408005d101fd8080120208c40006cfa1b0002a08038e300175c803a05f418003808002651d9158801808000c7080022d03cb09003c28e350002a0807c9300097480160802467002730806202524c001c080151f2094fc80480800223019f148048b1e24401860321480152080386f00742c81660f59b8000608039bf0185ac80621271f8001e3f21ac0046054cc001883918b0028619ef2401b8211f9c0022082dddf0001b0803281f14c0036b345e0005ad4ded4000c08002a1463cb48036048f3800d005047800141d5520001c08000e30e2ba88018080b609000af8802c08011150337608048080bfad001f9081cc0c3078003608002f923fc34809002087400a2,
  0x82de530000fc820608006df00e690831c036e5800200803ba5001a68807c080064702ca0081b8080229103391080a008067e500e730800e273c2c002208000fb080010f00ff91000201f55c006008137d50012ac807c08000c108001512f8c5d01220801807003710803a0800025089f4c800608008db02f9d080061b6c24000e0803aeb048358803c080011908001a5015a7100400800f430018908032059cd4006417d8f4010208001150aabe080e60819c9300015483520800ec30847b0808cb2e69800580572b801ec08007792ed9708086053ecc00120213a00042080d5310004b48048245edc00040800fef1df25c8042080058f1c0d408036083671f00005481ee0803ebf001898805205ee840032be62700030080098930d6f080360800595095c14801e0839d4f000298802e4cd3ac00180807f33007554809e089620000c0807e01000388803008009ad0066588022082cec70002c4812608002410315188246301ca4023a,
  0x80010d01383480a22f43b00066080990d0075d4801608023d5007158808c0a4c2000f601f054005a09c040000a08004b100945c806608001af01146080c6178e3c0012071fd0006e2026cc00220c2c1001f2080035906462c803c080041b00fd5c802c08000e50800209086ced00361641b004a2080015d53526c80a82b7d9c0050080076101576c802408007377cc304801e08000a776c498801806a258002a0835b2100020c8054080346900707c804808003730c207480220801ef700493880060808003014dfc8054080c4550048cc80b01cc51400947210bc00500800175038674806408000358e15bc802019b07c0076083594700004880320805da9000f04801808022db07f1bc804e0801139000f28803a0803b2300267c80060801381001e1880d20807e6b008424801a080010d230e6080120f7dcc000c080becf000244802a0800cb9053d7080648ed298009e08015490098e481060800cf701f14080a2,
  0x8006d900d88480422eae38006811b1c8002808001f324298880aa08116fb0000f4813e08033eb00057881ae082e92100047480725091180072080003d08000bf049a4d00420801c730052e0805409614770000188180833868000808031f701812880ca031b2402ae08088eb000f38801008376610005888044080349d002410802810e600002a0800e874fe6fc8026080092300e66080104128c00014080409100b3c880060ffe8c000408858970000548042081a800050080160f0157608018094e5ad000010802e080bd8b007074804a08014d50301408004080063d022008800208003a90043648046080464500475882700801ec1000c48803206e2b403a80d77ac006008038cf01fc0c82f8057c9c0002080528101c1e08030081ae9d000280803c0804d0f01bb98800404fe0000240801a2f123018800e0331cc007608016eb29f790804225e78c0036080033566ce40800601c17c01260816ff9000138801a,
  0x800355005b50800608075b5006f24808a3b85f0012e080dec003a03d560045622e7bc032c0800acf007afc80a80897747000094803a080011b1280b88014090b89f00005080762e26fc002008000adb8fdbc80181b0c6400180cd290d000004802808000c5080047f030c0d005a080204d00642080200810ba900046080040802e07012af8804401c6d000660802d61005b3c80901a1ac4006a0800ce33310b0801a0800da300599c80280800ac1005d84801208000b3028e78803e0802acd00b414807208169330014088030407348001c0800425005730800208425c00580ebdac011a0364f802ae0800fd300520482700d4d44031802a32c0022083bc8d0002b8805a29dc6c00146bfaec00101c3d040012080dda10025388066080049d01e93c80120db408002a0831f450003e480a41d08cc000c080346d000eec805a080a79500212080161dc7e400028b8430003a,
  0x80014b8441a08002080028716176480480809c230010ac80ac0eda5c0072032250001ed4ce4400663051d8002c08001bb089330807629b3a4000208000610800241091e810096052484001808000e504acb4803c0800d2d0601fc80480952cc001604cbf0006608103ed0025a48024084bac00cc06f9cc01860802e93005508812c4150200026092ef7d00002c80301ca41c002a080051b008120809408011a5028c0880081180e8005a5c581c004008307ed00015c801a08bebfd000040807e02733401aa08013ff004330810208005ab12612481380800cb909b03c8078080010f08003a901070d00b802a96c00360a37d000b40800b5d9b44088032035b04003c1000089825efc80220800223028bd88020a811d80004080015b5e78e0801808050d50009f08026080094d85898c800c0803775000e54803427c0fc00380800d01011f6c806408003d700594c80020802327040228804c,
  0x8028970d8c5c8046080127d3f15d88102080015b0e0ebc80023c70d000e82c77e001ac3100d800820801b7f004ca48002080014b01070080060801b7300149c804097364400140800e7d01988c803a080013917dc4880320829501000a6480520800c2f200b5080201a4e5000180800a130043a08010080003d0708c0801e036e04000e08172d50002488034452b80001410bc8800160407ac004847f54400060801393000c30806e0800d4f00501480f404d5d40176080202d009da0806a08048f701b414830808005cb00d4e480160800161080030100db3100d81ebca00014022bf800040800049080011b031351001a080267b09f56c808801abd400ba0800133116b38800258c454002e894a98001a0d333c001e0344a800d0084afcb00022880f80816dbd000118810c0800d2b53934080ceb4e39c007608000f1015d988104c79970001e08005cf45b19482ec080092f03c924813e,
  0x800277007a1c802604edf0005e0800059080006d0394bd0044080031d2ae6e4800c0805a7f009224806406db240014080135d01e47c801c91bcfc00ae419d9000120801085004be4802a080009d2947c8846409977000cc7c370800106c5bc801b20dd25401388b2db4014a0823171001030801cd54de8005008001611eae58801230a4e40046080003d065838806c0800bcf0fab30802a035afc00320807a9b00a7f880b85eaf28004a080917b00137c8004080081505ef8c801208003d1017688801e08021e900182480320813adb0021e88034642d8000120800f4f3763ec812c700fbc008c2f90a400660800649004660801008001b1037b00808408017b90038b8816a154e940034080bdd100015c8080072a540096081357f0000d0801c36a0380072a3d6dc00ba0800e8705a00080d4080055d00e75883ac098700001a08c7340040b537340044,
  0x3229000094080aa8d00016880aa0ea1dc0040080260f0b68a480ec11560c02888c3b3c00de080c3070015e08336216ab4001e0ff2980006080226700202c80700802fb30017ac80bc8c6d340042080021d040c1080040806dc10002e8802a30cdd4009608027170245b880180801d4b007068813208016eb02da1480027afed0006a2f69640024080241700cc3c80420802d0709aa10802a3629940062080003506e66880ca08020e70b3994809208005e70082c080160801ab102261480120801c8100243080660802c590542f480964e9378004a50fa2c007c06590400060800259034f2080500830deb0001c081e008001df021a00846e0800101080019901a5e500102d38640054080187f0011f4804a7844c8002e08b6443000054809208296bd00087880960811fab000ff480b81f0a4c014a4300c8007804cf98001408045ef02a4008040082f273000180800804c270000a,
  0x800a751d61ec800a24b7c000362305a4007a0811fcf000460803c08ae93d000028800a080014b00ac44800e0803145012b7880b20801a511e9264801403095c00be0872cc5000030804208b6a6500006c8020080009502e2ac801c080823f00b09480060805da90018a88026166234003a08012af001d8880ea0723b4004a0804bcb000e0080720802501007c6c84b008011e73a2b8c8354080026923b97c814a0800655018280803a6353ac002a0d51f80006080107b06273c80780801b370052bc800c08085eb005e5c801a0809e2d0010d080160ee4940018080129701c92c803814d91c002208028510d0c2080140ae48800280800fbb3a5a688056a7c6b4003a3a25e8003608083b900cccc802608001510130108036131ee4018a0800a971557f080365b5654008a080031d1cd130801e080025f15354c8066645288001208008f900576c8018084650700009c80a808144c1001584800c0801c1300f1d48026,
  0x8000c77be1b8802e3abeac00022e0118000a080055100447c80080804ad501331c802210c380003c08024790808f8807e04bec400d206a338008a6e406c000c08008e109e46c80c22cdc28027a08b0bc014c2555bc003c0800ddb02f47c805e126dc800e00802a97000ff8829408009eb06173083420800c950d1c24802e08002ab2771108048ca67a0003c080121f014d488036080be5d0010748008d190a400160961800006325bcc002a08030010052e0800c08032b7000ee8801402a6a000180804e79031390804685608c000e28d978002a73b1dc002e080088300ead88020080476f03ee488058041b6800fe0727840076080dbeb00018080420adae402184378ac005e0803a510003f081b20802903000f3480300800295080062b00a99d00d208004d50d0598808404076001ba15837c0230082b92500082c802e080025102fa30800e,
  0x3908800760800fd90058a4804e075300004a08007c3110d44805405e6cc005a15235000a201b1ac00b203eda802a01074a802700800949009d9880260800bfb03083c8006080215b0155f0802e126edc000e7d8bc8004808031d50123b8801615461400501480e4006608039e50018d08042080303b000cbc80901567fc0280080115f0018fc81b6027cc0002408146150001f8800e0892f6900001c80280804c2d03e64c8024081653d002dfc800c080a5cb000c6c80083f620c000c0ad23c0012080cfb3003aa0800426daf800080f1fb800760800edb0099b4803e08001390a40608046080038b045894805c084382f00016483a8398fd400780801999002ee480040807e9b001ddc823c0806c830002a481320f827801441265f000c608000df2016d48100058d640036080cd630006d880320787cc000a683100002a18cbac0032,
  0x80beb70001e4804c0800ed5005874802c07789c005404070c004c080fbf3000f24807a08001bb080029501542900e4144e500190409470008c081eaf30000b8804c0c6120015208061390003f4808a080a4b9009a88819e0800305014bb483300803b1b00a564802a080010d03f808800c038d200006134da4004608018d100df9880300800bfb007e7880020800425003854802266efa000120872c40024b8d1e4005608016250cec18804c0800685003750800c049578009e1132e40058080bd0d000fe48042081c71b00130880e00800581b008e881626e222c0046081e6110004f8802a08001011518fc82a6080092fac77a8835c065600001e0805c0900488c802a28b050003604800400640a34ac00060801f390094b0807805a6c001bc085d25d0000a88048022128000e0808ebd0003dc8078080b62f0025dc801217d058001002c3e80036148b84007a,
  0x48a800120ac2e400092136d1400122fa278001637e9cc009008004eb19cbe4807e08001f31d38b0806c6c2e680498099468014607384c000630737000124f62a40156035d40007c08089570010c880060800061091adc800208014e70040e88006662c6c0034041ba40048080065b01d64c8288d9cac400a43aa5f4000a080005308000671665d900080a4198000a080191b003edc80126c318000501daa6000160c2bbc00a20e82f00026a49b04002a08216af0008508186081fcaf001664830a0800581002c70817a08d05400089261bc005e080061f00687080920dd72c004608046130009c08002080d0a3004b64804e04562000840801b5900ac5880a0080019105d228812c2a0300004a03d8ac002e0298b00068080049d0235c080180802ff90062308010080078d0721b0803c0843267000048800e,
  0xa22a4900000c802a08000c51036b0802c0802e7901a128800608047cb0009a4801c0a992c00200c9befb0000048004232584003c080038f119844800608001e745b748800e026fbc003c390f5c0006beeb68007c0805a7f0083d080a21e38f4000e087e5e30000d0804e0822da70008bc8066080016700e2e88064080092b0a61a0809c087258000c0f0270001a08141ad00313480180800dc700943c806c3419e4030608020a1006718804cdb3b7004ec08000ad3bac18800e080f9cd00098c802e08044ab01752080368f220c00568eccb8000c6f87b00010180e10002a019f8c00b6082b26b000130802808001374a0dc0802a08491890004448012036618005a080008305e20c80260806227022b28803c7265f0001e08006d3002e5480120693d000d208077cf001ffc8072080300d006d5880a00801ac901b1388014080031306710080b20800bc304fca4803e21122000d0,
  0x80b179001000806008016551d56c08012427954008ab847c80046080013d019e9c805a12b538000e66b4a4003a08046430021188008080116f002f08805a0803d3f03ed6480ca133c200048080068301f410861e01c6ec01b62b0008007a0800a8107e20c800cd69f640070023f04006806f5ec000433e10c00b658917800243539f0003608053e900df4c80300828af300064480240800b9903406480401db92c00060800abd003a50800e080016f0d6bbc80b42f0e3400060b7a00001e09907c00060807f8d00032880422b654c0016080142104b828809c08008bd018e10802c080c0290003c8800a1939d4003008059ed0031ec801201ce600068080820700f170802808000ad27edc080620801b6b00373c807c095bed900000c8242080267b00148080dc0521880110080092fb84b7882740805e0701e54083026786ec009402871c0048,
  0x15772800320800e2768d224800408035090085a48012d30db8006608008411b654c8038076354000c1affd4003c080085d2ea72c80427632f8002e20b524011c080127d00214481546030cc000208001af146518800a32d1ec0032080554f001cc08094050d7804260819c870000b48032085efeb0000288046080082110e83480180b03f4000e2231b0001e0803e0f0262548040032afc00020daab00006080575f0008d4800c05d064010c080003d080009706507d019465fb6400100800a9701791c802a7d08f8006201c91c002a01d6600016a6209c000e0800dcd085b28802a08567d100008c8096090d5800a0100000d08001071878d900ea08017e9087da485d008039e5002e5c8038148e7c002a28e920001e29fc0c003a0265b0009208033eb0205c4802408000a3023d348016080bc0300073880660801e4d00768c807e29d8d00008,
  0x66f32400920202c0000c080008b01b0088046080300d023fdc802628045000dc26eb78001a32e834005436274c000c080021d64c2ec801e08001c1028b68801608003e574afb4805608004b100e4d08286237f2403300800fad16902c80c847fedc00a2d469b0006c03ed2800340adc70010e78ce1c013e027588002a1dfa5400a20a88a0000e0802b99000cc4800a0230700014081ad430001d8806008011451a7f58807c0800565013ad0800296ac1c00525c6658009c080817d0006308014080169f0ef1688096085a64700014c802a080059900417880520800ed1009b948008080121f023f8c803c0337ac003c08028db00c274801208003b908007c90047810066021cdc0066081d12b0000e8814208068d700b04c80fe080044f443b8881f608074e70029f48176622ed0006c0808e790001e8805a0800493043a8c80dc08093a700d3d4815c147f6c001e,
  0xf07f400420800049483460800a533004003008025ab0096cc801e08b72e9000090800e2a7c9c00525948d000361776fc001e3132a80072052d34002a080963b0033f082d85dece002b0080010d0e880080a208004eb134fdc809c044e5c00740803703001c94807e08010030073a08018041c9000240800281008c78803a08040250076448020684ebc001c0800c4100417c801eade200008601aef40010032cc400062461f800b071f368001e041b7c0054045aac005e1bbb9800a208686650000b4801408018a70b5acc80b4080033d027ed480220807b8b000990801e0523bc000e08015f7118568800cbd61400048080149901f5b0804808007730300a0836a0813e65001434832601b40001c0060d8000080800e8f18f5b08028034620000c40f8780074071ea0000608e1bc002e0800139030c78802a,
  0x2f79b0007808005db7c2e20806a13725c0018bf2f4400260800a850022d081380800599155f20807208011ab0fadec80060800a49274df0802208000fb04efcc802a080b2a900304880a203f6fc002a0800277005b8080c6086f7c000c0802beb0315fc801e08034e1013c20800649f6ec003268ba5003f00808d9b0003508370281d900066080c395000b7c801206b88000380808a2300f2f080a008004630047d0802608034f100c73c8034232764001ea160a0001ac48e5c001e08004fd2f5f30804653e04400da08002230125508072080009507f27c8010087d23d00009c806008005ab00fcfc8012910ff800300800dff463cc8801e03ca14000c8fcafc007e1362180020080de410001188036080159b000ac48178080103d001eb4815208030b90015e8838808eb2770000188038080150b0032d8817414dbb0005a08080a50001f4813808001f73f53b4816062c61c0014,
  0x471d4000de08324c00040800a31002a0c804808011c50774fc80b402a3b400ea1730100090080004715c6f0805c08006410dd6f8806c1a870000ae1892cc001e080102542b3d88006082a8c90002a4800a227fe80072080c5a7001c14805608100800c4080377f015510804208573970000b48012080092f0051d88098a123180046080058f002bd483f60838a47000060800627ebec00500808eeb0013c4805a0800923002a80814e080014b4758cc824806f0c400060fbcf8001e166424006a15853800140800b659ed4f080ca44e9ec001408123230006c4802408004cd051aac80480429dc008e08edaeb00006080481bcbd0006c08001193f32888002042ebc002e100000b080004f83e1b900124bd3d403de080076d0262688020cb93780012082776700055c806008003730c07fc803a08000c7040260820608010bb04b3ac80e402ef9c00540800f25045ddc802a,
  0x202f0008a08012df0292dc80faac8d0802f4050b20043a080036d01237c804808097930007ac800c080840500086c80060796a80016a0860c00500b85439000004801008030bf00107480324144d8002e0804193000ffc80180800dcd09bcac800e08011590c1f008006206474007e8e21e8007e065f2c00360801e2f00c2f0806a037014001ed1358000308c66a00020b55d60004827a85000940428880008080142104eb98804008000170b404880622cc93c0064080000bd693a4804a3a358800a008c4b5b000048818e391d84008836822c000c0801367182ff48078080037707209c80080801bd102b27c80180807bc7014d048048d5f1fc004c4e816c0356080f72d000e908298d9f8c0013a080429100824c800a081f235000d0880020801bbf000a9c804208008590082f0801608058a9000b34801a0849c5b0003d08040081076300021080c8,
  0x8000a325e9f0821e080015d17818480424ed6f000280805a0100e7c0803e03fc6402989e9e8c013408002ab07fc0c80120b970800a2080c013003fc48058026d54003208000a707ee5080460804b5900a80c800c080038b0468b4804208012b301db6880180e326800de08031c70006e48044080536300280480120800fb30136f0801202a98c00b40803121063e3c80be09f528000c08009eb01437080140808ba9000488800a0800a7560b79c804a325c00010c7876f800500804fa90003b881c00800283558e58802005dce8006a1740fc02a84c4774043008082150004ec800e080c37100065880040365a000060811ff900048c809e08571550000388066080028700bef4803608000c501e0208040084a3d1000060802603f19c001608b3c170000a8800c08017b3036a508062080115f00101c802a0800089370108802e080227f001af48174020e74001e08003551bf588807e08000c708005ad0340150056,
  0x398ac0032080033b015118801e08a44c000a084006d000048800c0801b0516cb00801801d6d000b008003ad06fb30811a0824bc900031c85da0803bff050028806e080203300132480280800c25023334800c02940c0032080009d08001af03e0e1000c139a3800ba93c22c0034180ce400d414a304014835582400302e8eac00d40293b4000a023f880026019f3c000aa383d8000805de980036044a4c00160224d0005a0803a5102b7c480c808000e50800107213225007c15d4f4002a0627000098080042d08007130072510030080138131079084f608001a508002ab017e450018087534000601b6480008710a080022080ac390007a4800c150ad4002c405e7400428cfe00003c17543800546230600004080040f00d128801a043564004cadfbd400120ad358005057b0d801140804a1d0044e080e8,
  0x8ab3d4001e03179800a6081952b0000fc813a08111e9001c1882dc0800b890f4c9080220801127147d7480362a0d20003c10acb8002a06db3c0008024d7c001008535d30002f480924009c000400c9240001aaabbbc001608012710089a080140800fef00c5d882e008006d90021a8801402aa9000ba0c041cd00000480120810159000ef88034081ca1500141080622b1cd400340820d4000608000530800061180d09400c0d3c8000260522740082080048101a4f0806c08009fd00feb88048080033d319db8801e0814bf300021c8008312e5c008408011ef00346c80ac147b4c032608000890fd81080522f72f4002a0800d2b005538815e049144011824006c03aa08005d501a068800c080d2830072808058047c700020276130001c0802ce1000ca88018022698002c08002ef2fc590800c084e391000118801208000ad0684ec80221488300042,
  0x5482b80004080025f00a4a0804a08017a5003e148070080652f01259480240802911002cc480260804c7f002b88808408374e300005081300805f7b000630804208000670466a480ae06ba90017c080631700e398814a72880c001c07548c0062080df1f0007a88004045c00006819fa9002081020600020030ca000040818c890006a8808a0c25d400443e8ba4001c0802e5700d77c80a2080040704614083180806e15001e9080d42cd278000608009c71b63a4803c08001cd059eac8016080003b080004f0738d900780800335240288802408000b502be008014080a41d0069e880180800df3004b08800a0b6c040084c87d4400603e2bb4004856a15c001e203700029c0800185237968804803ab5800420803a6300a43c80640807f8d00338480420812eb30001c88074080003508000713f3b8101180519f0011a085d08f00026480c608006ad01b990800e18940c000607eb080012,
  0x6bb070004061269000188508600002080292107dc44801e080071f07e9a0802802b2f0002a0809a5700072c805a26965800301d46d8005c08068d10003508028080019108001eb090ea100b60800859001b4c823a038140016e08003b903140c805226e2c000020802a55001e4c80046036e4005408001390800337013495009c38a9fc00320800c310c9fd081cc2546b8019e0800b659109d4808c03f3ac00161697880044080055701ccd0801c047ce800200800a310028b88096089f49f0000a4804e0837d4500005080cc68c52800100801693022218800c0800025080010f0b0dc1006c08314b300061880540806b87002ac0805a039d2c00600800409080051100b9650050080c29300017c804e0801a3f007cf081300c423003c602061c003e08020e7020d2880467d02bc000e2b40000024080008908002f5024929003c08009fd104b40806c020a2802160803e63049dd4801608005ad01ff508014,
  0x553fd40012cf4fb0001809276000120dd5a40050080307d028ab48028080001f08001f30995ad00122e0c380006cf12fc00920813c870000c8800c0b16a0004e27b8fc009a9be77000ce49d6bc049c080075700fa1480860c05500108080073708fe60803c023d58007c5d90f0008a0816a5100012c80023102f8001208029d500085c801808017c907b79480100800f6b07e6e4808007d0e40046080051104e07880500829c0f00023880de0804ded00067c80960a75d0005414f978000a083c0170000cc802c060ddc000a02a498000608042230025a4800e0810a41003940801604430400c0081fc490005f48042080095900987080184da420029c080aee9000ed880c604d0fc00ae08e197f00004081f06ec2e001d6080068512349c82d0080107b0295c48010080139d326b74800e081de8000429bc50007e9859740002,
  0xdd589c0062080631d00fdb880cc08086cf004550803a176c7c012608005db002610800608003c700c15c80260801e17002ab8802e08032ad06a59c8060081009700021c8276080385300ab9082160823d710003b48324b542d400060f783000322c1b3c0054086501100002c801608005fb00bec8804a0801ac90c211c807e0801615011648802a08024a10139548006027298002e07554c00a4080af5d0024d4804203aba000760803653003504805a0801073006c00803e01f4240028019fbc0018534ec4000e080139d0047788010081bfd9000378800c08051e3001590801e08021fb00378c8068267214006c0937fb700001c801c0802f29006dec803e080006b08006d30444c90174080015d00f490861802630000060573dc002808041bd0010a4813a0d9ab001440800c5b67a918806408017d5000ae080062d8f4c009e081758d0001e880881127e8000208009430099ac800a16edb0001e,
  0x809ded0007208026080148d0363c4803008009f5001d9c805a435f80003a702cb400aa080011901a588801008055a90002b8802c08113ef002d408016aa4dbc0014b23b94007801a054003a034368004831468800320801d1b0013c480be0629580002d187b40066101608009c0800b110046f082447df5c801580800c91002c98806408001c929ca30815207627c03e40b8c9c900000480420cf5200004080164512271880320807d8d00220c802e32cbf8002c080337904460080160800de701be7c800e043778006a087e32f00003c800c086a0c0026080003d74f6808004080b201000198805a08419f50004bc80264a0e88006a02ee6c00de01b2880030088d875000108800e08bd3f5000074802878b42400120808df70043f88030460878001e080036db27bbc80360801a11001a70800208033c1004184808216f6c8003608002f500ba6c8048,
  0x8000bf01407c801a02db20002409c9080004127650002c080065b0382a8803c260f8000120802d1f0317a48058357c54003e69d39000be08460c004acd11a0000a0800029b91ad4806808075bb01b68c800a080047f410dd880568d8b1c0028080187f00171c84a422629c04ec0810c8700059480061abb0000380802afb004eb08088080004908001cd142f81003c02bf98005c08005810d6f30800c08078dd002d58804c080035f01e1e080140800851003ef8802a02f66c0012080018d080059900af01003c0801aff003d1880220804625018414800e041df800180811de50001e8802a51a2ec00220800377080061f0055e1001416a5b8001e0a64d4000c08f70b5000014801c099f24002a080a24d0028c8803e04a83400a80801f9d003e6c80842ad96401b4341724020c0800a3d0034c4813c080b6ef0011dc819208b3f8004a08007c3008a048054084e0c00a6,
  0x2d8b000586570c0000c02fdd80134081e5270008c0815c0801cb500d618800c08018d1008750800a034a1c003c4ffe840032080009d47e000804e18fc8c001e0803a03039998800a056d0c008408011d1049e6c803c08002bd01d22c80da080023308006d300826103d608a44401ee0807e43003068804c0800de5013740802063f9800060020b40000418e11800480800335009018806e080e8af005ecc801c0805da900527480bc08007db41f104802a087ad250000988006ab233c008e0818d730009608026052924000406f294003008012af043f448084080944f00cb0480c00a55f401da08059f30308708018034500001a0804357002d348088080016f2b689c8012074358001a3b79f40040080049308005650088450224481a84001c0b1b4c001a081e8870004708042080089b00ad0c8034089fb6f000024821c36f17401a05fde1400780804c0d00a8c48004,
  0x80f6070001b08032080010fa369dc80880476c401021150680294641d90018602f73c001208023f90010e080322f2a74003008015051574cc800412f21c0014080276d002444804208d177d00005880ba20925400360800f43001bc8800a08004cfa068b480560809fb30004a880120800c91006c7c80161e37f8009e0800a8b008e8480529a9e78004454cf50004808006790e8280804e08033a10009048076d832b8023c08007e1890d80803401a2c8001a16e89c000c0800ceb0b3d3480120806947000f28805a0807c310008fc805a08008210053c08028023370007a019fac00c60802209000af080a806eda0023a0820a190001ac818a080015d08001c905b009002a0800bfb001e5480303f04a400780dcc2c001e08001a300bda8801ac5ef9c00160252d800ea08018eb00a224806c095244000809c6d29000014803c080b989001b44805808003711dcc9480c2,
  0x2d382c001e080001d08001b70eba010094080f94f0001f8807a080467b02c68c801c08002230072fc801e05b050000e08000470900ac801648bd4802600875c890000f880e408000c108000ef0384a101080487d0002886e8c000248fef08000e080024b0094cc8004080382100093c801808026c3000c548032080dd6f00214080464d8a940006763cc8005c08001750278308052221d24001435af2c007604c0680018091ae800da0800cfb1a4134834808030910039dc801c77fa24000c08001cf116e8c803e0805527003358803a080b23f000264801a0804207000e30802205ea94004201eeb8005c080006b13939080181c6ea00004081f213000498800c7cf380002a0356f4004e08000a7080011b0bdab100180819f5b00042080960801db7001a1c80541f99d4001e0a5210005408803c50000a8800205b3e400180800b9300401c80102d411c0018080411100cccc823a,
  0x80298304f998805023318800480d43a8000a02532c00740802ce3003934801e081c049000f20801e104ccc005a08021b50013d08196080038b00d28480560837c390000c88076221f1c045c0802f2700cf0c8018081d55d001b54800e08006fb01bf28800a0804c5500045c80326ad8f00006083f2cb0001848054081e3d7001154811802c79c010e08046090010b081e215c52c002408477550000dc80180a8004002e080076d04012880020859ac0024306b54000401e9fc001208006232ab520801e080c06500038480c802993c00780800dc709b9ec803417970c03f8080042502b9dc80180b388402aa0e458800080807243005338801e08001910325248052195828000807b128002406d840007032d6600026080035b00772c80180dfc4c0082115e60001a080052900716c80060806c8f0004a08036036e5400e20802507002070801a,
  0x8000fb01a784802c19a224000608e4fdd00002880d6a0af4c001208009c700c858806e0b891c0048440ec400404c8fe4002a18ac68001e02100c002a86dd9800200a1b88003c6d0cc0009a03452400840825b7d00012c808c0a8d7c007c09d11c002c0814021000df480660815079000410826e080502900036c8002080243d082750801e080089b0023cc81a2080184d00b670809e2958ec03b84ff794003008145150006548008091f4c0088159d2c00923990e0001608fd24001a08004e100a6c0805a080f5b7000274801608062fb00f1e080480800fa7005a9080384a28e000048dfb2800060802ecd000aec802001c214010c01cbe401ec08070ed01935c8096080253d094e30801292e6ec003e09a970001208028210111c4802a6b40680012bfb35400a632ab88006c231c3000e4,
  0x8e26ab0000288034083ebc70000c0801e135c6c001e08362d50000d880261f4f14000c200000730146c807608001fd0424c88008085b80d0000388066080dd39003d7c801c08157a5000b1c818208002e306cfa08006080d94500193c804e0eace8008e9d84ec00260803761008e1080840801a51174788805e0800655002b1480320810d21001d0880040803d850008a080aa21af9c003c080026908002a5007cb500527ed0b000a80807edf001260800c080004f06b508805a080055701a52c84fa0dfb20001c0805507000f48805a5a483c0002276950008208005110fc714808c18f034005e65f3e8000e2aaf3c001e08002f51cb980801c08002e30165a880261512a4007820ff8c00880802a8b00732c80e4080397d001314801a080587b00040081b003fb60007008008270900c0855a557444008a0dac78006663395c00063f2de0002eb17c4400120316200012,
  0x8006a3050240800a080b7950018548078158e74004a01b2f800ac327990010e054b6400da080220f09598080100800821006ba08018022ef0008603a484003415c09c01b6091534500003081340809805000a288118080005905f02880320801003000dfc8022080a1350002708038083756d0000a0800c1f2b78016809dc33f0000088288135358007290e84c003a0815d850015f0801208051cb011724805408058ab030b94802c080141b0018a4827c0812f79002524800a080189b041760800e388ef400220807d33000cc0801a0ba8440010074214003009b461900000c80d808136250000cc8018080430702264480200c09d4004601c26000060802e07094ee48008080039702851c80100a05840024080005902da14800c08001996cc86480f20800bfb002aa080d60b69dc0086080049d14f468859219fbfc010e06a548000208000c5348d84800a5628900014,
  0xcc5c5800180659b8000618686400060800971034320809c332b38000804b5d801bc0f4220040e0801d9f001a54800a080305901aa9080542c851800060817ae9000294800e86bde000060800e7552691c802812ca8c004e2587c8003e1c4b0c003a08001a308003f5031879005a080009d025944802a0819dd70002d0808a030b1c00545202cc001206ad100044820598018a06e8a4016808002dd39f0fc801e4455d8008c0800b1b0e4ef080d2085e21700029c80160800cb502ad80806e05b09c0018080186707f2dc800a1370a000a40800269069158815408007c3134f1080e409e778005a0802acd004f748158029c240030080022d1347bc80d80803d970068bc8112081b0e50001b0815c080094900250880a208019cf0061a4801a0800119016fa080161a84ac002608004ff026968800c1eea1000ae0807663004514804608006792b61888014,
  0x800a93017fdc8042080025f2a5940801808669eb000030804211da14005a08023ad0070f8803c0801bef00582080a80844fdd00009080480809787002d0080180800b890018f080ae080939700033c800c10af040078080015113d36480025456d8009c37f6f00144080833500564880880828d5d0000a8811a0345e400360803cf7008e68806008000e501a388800e0801181036104804c080022d0776dc808641573800fa0800071080011919212d0008082060b000194801609976b700001880e408018df008580805078ede0019c09fbd79000018827c051090004a0257b4001c08017ff00194480020800af100836080720801f3901760c80844f1dd4001813fc6400760ac0c8006208005930093448004256ca400740c36a40036080008b08001df16592900600801a3f00291882160801afb003ff4819801f9e4006a080067f0b8338802c0498d0004e08353d50005b4803c02ae54003608ece3f0000108004,
  0x8042f1054598814a0801c4b003004811e01ca28003eb979a4001679f5f000604c04d000501712b0005a15a4bc0016080001308008710dd131001eb396c400120804fdb0009f0815e86dd7c00be33a9680066080009d59400c807a08a89800d2094e5c500001c81140800151080035f01321d015046abdc00b8080110b00bb1480a2080b5fd0005288032657a34005401d014003c080038b0041fc808a080069d0032608064080098f2c4af880080800059080019110ca9900c67fd1640070080417b00f7bc801e08014750010e0802a1842e4002a01a1d8002c08058df0174e080160ab93c00e42d8d0c005c0800fe9002b0c804608005b36ec238802011c248034e0d486c019e080405d00dc1080b41208c8008ab14aa4023414470c001c2c76fc00120801ab101d3d0802a07cf5c002402daec00242fed04006e5fea900046,
  0x8004492c103c811676f2e0019c080166f1811b880e0086bb270000e8806c723dd000a209b56c00d80987a5f000014807808001390800251018ac50016c4a4c000020801db3026bb480280800e2f101cac8024080051751b3dc801e04c7e8001e3dcdf40054029124000e08156a90020488034080004f080006537668100120800923005e44804208003cb01f398801a1ceea403e202c16005180808cc5005fb080280814f45000ae080565d47cc00100800e9b10386c803604705800920810f0300139c807008003fd105d8c807e0801499260fb8802c0801c3d1e0110805803eee0000808000ad3d8cd08040b61b70008008029e9051e50804803c8000010301020000e08f931100004c800a0800101045cf080504b7930002a11f0d40094083bbfd0001ec8050176e040138080139100596c82ec081e04900054c803c080060d0047dc807408001610621948018080017500c1b4800a24fc780050,
  0xc320c006608001af08d26080760263dc005a08002ab46bc0082cc11c398007c0812fb3000810822e08466d300003c8158080421f000394801c081dcab00035480061333e0001e42c1d400ae4498f800440801a7b00140080ea08016bd07444c824c08002e700af6c80060340b8001009b7e0500001880084c8a18000649b794002208003fb003858802408010bb05e8c08060168c0000c6080156b003b94800607fc680048080028703e238800e08001fd0800313044a7502883371fc02d01b87ac0214080179b001a64801e080051101e91880e47783e001b0080049d00c78080301090e00014080455300abe88012bd7c0c001c122bbc000c08006c5498d74803c0805fc500632480e602134000182c429000040c6b28000228d494003608e7caf000068800608039fb02588c80b232a5b8004a03c224006a4449c00180753cc0017a,
  0xd5a9c0100080120d000ce4809e0820a25001570826e080062b00288c812608115010003a88114023be0022e08002dd0ba264810808007ed1ddad481340800529004bdc8036080871f0027208006d71cd400363f32f80012080b50d0012048046094518000c0805c6f007aa08050c1e040002e4c0e3c000e08ec480058d59ac8005c1081600004080068363862880a408083d7004130807ed067ec009c2c8394032e0804223044a0080b4080125f1383d8801a08033f1047b3c80ba0808af5000d70801608001df080029304308d00380800d0f0046cc801608001b717ea5880fc08feb00134bb09b800be080e131003ffc80b6080014b01e920802a510404004208000c701e0c8800408011ef18c6008018394290007a14b1bc001c0e16e400320d4140000c023fc8002a0800dd5001484800c04fd840006164d10001c080224b0271f880180801697023cb8806e,
  0x806a93000660802401ef7800440801183003c708004083ef800960801de1073be480da1e4ee805d0080da1d000308800608007732664bc801c080092f0024848012026ca000361431e400060c4f68003e080a87d002d94801008026c9006384803e08016f901153080664545f400340806367000324803808048590146a4805e021f900036d1be84001819719c013eb40618006223a494002e04c0080018025fc800d80f9c48007209c4f5f00000c80020802f510016d0800ccbab18001e080094d009af4804609e790051c139bd8015c4759e0010e03caec0006080011bd2af98800e0b8c240042080da9f002038804608002596064d480ec0800e5916fabc807208004c104d0b08024080006b1f0298801c09c030001eb5ee04000e0beb3800066487f40024080b44900066480a668887800fcb0c820007a,
  0x80036d02399c800a12eb200068080011508003df010f71015a080037733dd1c8036080022d6bb650807408023590006b88076080023b01a4e4807408230cf0001348154092d5d900000c84460800aab001d008022082f1f100006c809e080d82b002a8080b81ab9b00008650800003c0801885001168807e04343c0010080215b0da4cc810a0802353000c58801c08004276cf8a0800e04999c008808122ab00039c800608131cb0004688008080033b080085f005279009c081f1ab0001a0802a082984f000e24805e08000e301d6108036020ba401ce0805a13027768806c0280b000d236552c00380800f7f00194c801208000e301496880421b0604010e76bef801504fbb38009a0806b9500b1cc8122cd22c000de0d262c002a0804c57000b30804808009fd41b1208040080155f0017a0806008000fb0620a080e0937de00010080091d01e30080260818d75000094821407a8d400120803347035da88002031c840082,
  0x1950a0003601e314000a0800829009c608236092104300001480a201e4d00238100000763f9c082be1b6a2c003208206710002e0803021ca00004e18948400060354b800120804045005d1c8076080078b0b8f38800c0731d00066080032b0276fc802602e6b800a0084618000208026290f65b4807c07d4e4003808273f10000a480dc08000c502222480123d4bb000560c47bc003402538c0062389098004208004fd633d0c80960800cbb001f88821a3656ac00562e08b800360800829001f6c801c03ebd400360800bfb0014b8809c080009706c2a08008c1b6b0006a08013d9004734811c0d04d401c80800e3500fe5480a6080efb300016881e2082daa300088c801628b13800a4080f5350030508004080526d0009a880141b3380001c1dab28004871f808001a0803dab0045d480240818d4500142c8012090c60f0000388012,
  0x70c240018080059f0079fc80406464f400fc0fde6c004e93dad0003e080f1af0012ac8186080253100d8b8814e022ecc035a3a750800140800185149710c30a08001852eb24c8008cde6bc0072080f805003218806003cfb8001602c39400180801e25130c74800e04c5b0000a3885cc002c11767c00300254cc00160800ae7527838807401e5b000341192980050030f98000a5f0a3c00d203f570006e087d840016b3cda80032080413f006efc804e0800b650221c880d20800f1711f8dc8064080307100657c804a0809ce900347880c45aea6000c80800b7b007490803a081e64900048c808c08d891d000074802a08005e7064e10801c090eda3000018800c08001af0cf120805c0803457000f68808a6522dc0064082c93b0003fc800208029bf001238801208054550006f48082b1c060001802b590002c08012b506ea0880fc,
  0x7c92c00500c0d84003005603c0076081152d0004b084c401a6f8038e087d95f00003c8030080006511af0c802a0802b3102d07880681bf6b8000a08009430059948030088c8b50000cc801a080006d0800175026741005a398d7c005a551278002440d2900010080bf0b0008708036080059901aebc805421df8c00147512040066080a18d000ed8805808006412aab18802c07f8e0000c0802209001b6880400801297040e18805608023ef017b5484f0083b1e30002ac80782213c403620800f592330188004080403f000d80803c040f08000e087098700004c8016080055d05a0c080060802803001d4c803e0b1bc8005808000e9223ff8803c08002bd00537080200227b000ac0808293001d2880302951280024837f900032795a3c003608017f3001000806a0a9e240050080004f08001850acab5000c080a1a5003afc803c080023308002d701c305002808013450277a4806608059b10148e08026,
  0x80010708dec4824e0bdce8011453ed90025e08250d900008c808a0800b29008ba08024080023900de98801c555a2000740802011081fe88040080213501f1b880b40805597018d50804e080032b007cec809e4260b800464e14640036080004f0356408084080f38b0003788042080022d07b8f4801eae4ae800de044064001a08003770068a8803c080089b004f908010080009d06f210801a2c91ec002a438f98001008106af0002e880181382b8004202ed040002080133709d3f08180083af3d00029081cc57a63805960843add00013c80400804c3300042c80b4099576f00000c800e0812ab7001048804e25b6ec001608275d1000900803029bda000020e99b4000608005bf028430802e08003e501ac64801e081a7ad000588801a080ca5b0035fc800c0805dc700aa84802a087178008803a368008c885ef000303174100028080464300dc80800c08301090002588036,
  0xb46c000240d0a2800200d6088001c080337f02e98080ba099bffd00000c82d00802f29014004813e08026ad035370810e20f0ac048608067e50002588026080812f01300c8028020ab4000c0806be10041dc8044080286100573480c008003d1475acc80360f93e0001008000436fb580803254f4ac000c080156503f0f4803c021044001e095b1000640d2fd8000c0b52f0001408039eb003b68814808016db2e8bb881e82fe83800b80800337004c08801a080005904a9d480b808001a300a92c800e2135780010080275300208880320860e93000034804e0800c5f08eec88316080222b00213c804403992c00a83520540070080003d08000ad0973750018080158f03272480140806b89002a048010080085f03a8cc801403ea94003001ea040010c33f9c0092080033b0800851005c31001c080bdb300013881e0b55dc800140807aed00029080600801b470cee9080065992b40148,
  0x8057ef02bb24800c080ad0500219c800c01bcfc002c0d85bc001e149ba8001808384a10000e8804815d918001c080023304431080267539c4014e216a68025405dac0014e08037d5000fe4807e08055e70039a880020800ae700a52c80bea4fe38002001dc7800640802c9f0064208086989924002a405c400028080008b08000a72552110014080050902be58801608047390066fc8032020338001c08001c91e78008098052ff00030691270008202d384015654b340026c081c0e10000e88012080188503d7d481060839c9d0000d8805608054a900596c80a24ee0a8030c1fd150013801eac000a20801931013c34801008000e30234248002106a180046081f3630000e480c60800773003fc08018080d9570024f080188d35a00014025388000602a4ac001202df38003401dd60000608015c104a13c800c08023bf0093fc801e,
  0x80b9a10007a480325dea980054080039782034081180800a390016508098088c2e70000208072080c1ff00016c80700801a7b05d00c824c080041ba154c481aa9ac290001a08df75300001480ea080189d002e288180080121d2c8da8800a038f940056184eb800240206200016080011907d304802001fe7c004c085684900003c800cc9f06c0002080634f00088080e2083f1a500012c802a3c2bc80062082950300026c8102080a3fd000da082be080010f6050a4812cc3337c0048080064d08a64480a02ac954003007d1cc001e086e8d50001e080780800dff00f2d0804a08005cf00505c80460803f91001350826009b7f850000108024080228500554880340800a570113a0806c94fff800aa48e21c001608131150007f8800c0803bff0288f0801a0ccbec001814b0e40006150d000040132d80003cab0a0800660800e170014f481e00f87cc01b8550c240100,
  0x801c4f0fd9a08024080bd410001d8809a0808df50001bc812608005db4d8248801a0808ca700031480240869de10000348004080dbad00039c800e08017a500e8888186276874008423308c001c0800869004014811002d73400c428187400020800209443c00803a71cc94003008010210418bc8156080366d002580824e0827aa900094c808a1745b001da080040f04eb5481ba0800a3d0697c880060822d0f00012c800208562800240813ba90013708054211888002e080097701035c80544236e400500257fc001608001332c61a8800608010e70375b4804e040e30009608237ef00033c805c02b034002a0c03380372038ee4000a080002535670080ae0801c2b03558c80b408022ed117d74801e6bac0000062782d40008049e64001608071e1000b28806e08052ab0046ac803a08000b5016ae8813408001cd129800803a81fbf401c801a0dc00080cb81710000048010,
  0x800773032b4c806abf17800098053ed0001e01f9dc003c081108300015480185d419c00420800841152ea8816608025cd00d4ac846a228bd80180080222500daa882740800d1f4d86e08032080285d027de4804ed727e0003c14efb8000a0801da709444c80189e2044000250f060003a0d0b6c00200816fc90001b4801232f3d8001c2a945000182bd8e0000e137e84003438a39c006c01b9e40018080090500e58c801a0464e0001e0800a63017d14826802e074008a0b628003ae54f3cc001e0800aed4cce48804e080005904f0a480481c694403143611ec000a08005fb0800805002e8100060daf4c002c07b104000c080013d01a4ec801c080be1500032480aa08028df0c2cc88058080044306fd38802608005f3037534800608002570188908040080003b080007f1c6051003808091f3006f80803c0348e8004e190c3c0006,
  0x805b49000358801615786c00729404e8004a080285b0031dc813e109898039a01ee7c03023f33a000e408001a3035318800c025b40000a4a80a4002a082672b000228806e06da6c005801b0cc0012086485b000078804e0804adb0426fc80200801181009f74804608013f9006cc080c80878e09000050801608000f1052a04801422a5dc001608308b9000150801a08000c104a9fc806410001c105256c804408119e1003a3c80cc08004bd254b84801608000ef08005a7013ba9000609126c003008e6a4004a08137530000e880be0671dc06c80842c41000374813c0d76c4003008009fd04ce5480a20354c000720803a7900090c801a084261f0000588054087980000608001910092b4809a08000df023f40800245388c00284a219400309b22b4002a080158f0054d8802c041a2000103c12c00044a7a4a8001e081c58b000e2c80400694440014,
  0x8000b504a4ac81c2080095f00c35081d880f4000012080133711324480324b5c080028c88cc800260800c410021f4805204e138003208001a502ec0c82340803bff0027f4803a0813b1d00220880620800515003214803408174b5000594802a040c38001e09b1b0500000c802c074ddc0016080e90f000168805c0caa00007008005db00846080420804b1301ea148008080666101936c8034080228706ba6c8086624b08005a0809af3005a4c84ea1f0d70002608028bd000fdc8036080531d000ef8801c176be0001208019150091148018039384004e080a795006c90800c07dd1803a8c4d9e8004a0e083c002808f1a65000024808c1ac68c001008369400780800137080042701f465009e02ab00002208041350145448008080006d080079d02e055000a01e258000e3ee2940042227a68001e080223106eadc805a08010034701f88016080194903ab548014336a24001e,
  0x80062f1335b0804c08141c50000d8827008006110222d880020802e01001c1c802804ebdc001a08057890007d0801e080224f0015a4808208016a9022830815c15cc18001408005c9002930802827c1e0000c0800b8d04abc8806e252c2c000a42ea780014080beb700041080180802d61000ac0804601dba400442d665c000a3dc39800fc0800257080032b00efa10074080135d02cee8805a08007cf027164803609d98801f008001df739a88839808000e51e23c880a80800abd0379288178080467900280880bc0a04f0002408012cd00afa8801008018551a5bd880260517b4001008005b3132dbc806608009f533c93080800806df7000530807002a7b000140800a7faa9218801c17343000067401240036060e58000c12d0e0002c04a188005401cf6000ac08242e9000168807a080029508002d70061b5008208007571e5d3080120811543001a04800e03979002ec08001372619a88062,
  0x8064c1005814800c08571810001a480aa08000433660c8810c05fca001c206962401620800d3d16fd8880300b2db8008008000fb080015d1895f9002a1f3c0400180811407001634800608003df502aa8800c0801a1703563080760800e17021ad4800e6ef1280018b06cc80040081006f0001f880c8133dd8000a0800eb100492c8014ac7c84003009428c001e08110d70050f0801808075bb008e0080820802e07001164800e2f2160005a0de82400c4302a0c022a08002830075b080ae0801c8b00216480661dcac8012603af4c007060dd1c001e15b94000720800bc30eee54801434343c000a080079f23d720804a0d835c02fa0241a800ac0801273095dc080240214c8000e080003d042dfc805818000173b0e5c801e6018f000360802ac50aee94801852428c003c080025100878480380d2d04009608008ef399640806a5bee4c012e,
  0x80382100102c806e086eb970000508016db7b9c00200ed02c00100800f9502e4648050130c7c000a08011ef01b9908020027ad0002e08008050052a4800e21701800be08036e3043dac801e080006b08000ad1223a1008c080064d184a68803a082e74b0004748012094ef270000308020080028102a670800a8bd2ec00200897cc9000074808475e1ec002803204c00120856f7b0001208062041c6c0034080009d08000e504353d006c088b25300003c804808023ef00108c80128da33800e408000e32deb20833604e69c02ca08001c1080037300a3e101040801acf0011d8803a340434001208000470800161055c81003608009a30e13cc801a0b4aa0007808000d303f4308012d52b640042080469d001cd8806c0800fa3002050806c08007db00af28801c096de000d27fea14002adc6068006e06e12c0012028b38000c0802f4d0290908030317e30006a0b81c4007e080060d233ca084fe,
  0x80029502ed7080d25dd3bc01dc02a47c0064080007f08000b5031435020644cc200054089df8000a080035900512480060809e95003798800e01e83c0010ad5e3c0032dd44a801561143ec0016080003b4b94e0800204f2c4000a48745800809424e8005a06d1ec002408dfe9500001c8034066bac006c08741bf00008480320802983003c988004080092307b720888e0889d35000084801208001bb140be0800c0800f6b001008804408009e30805c0801209018e700001c80908b091c00e217aa080006080098f0037a480240239c4001808016bd000e7c80260800301050c18805a17c284000a080022300d9e0800c6133c800062c1d5c000e0680200030080029538a2008046080007f797de4802008212f90007c4802e080137b3d6ff880440801fbb00649080420263fc002808001393f4a6480c8080a52900124480300808329000ea4874a76c3580106,
  0x846c310000e480080801837242ee4801608009f510624880060f7c8c006002c3640018065d6c00667720e0002c0fe1b800d09d3bd80014032e4000782179d0000a04cca4005008168f100010c800a080079f001fc880664a2aac001207cb4800c008059e3000468801808072fd0003d88038081b2f300170880460804f7b00522c80062803200036069cfc00605b33bc00260800c2f0a20e8808208004cd00acec816208000bf1b70e08152085365d0001048040080da1d003384801a100002b074b588370084268b000168819e0232a40086080266f0a26e08124033a680072250e240008d88774002409faac00280800119080015d131c6500320804b6d013738813008089f5000588802069a40800040803b03003240800e08003ad1040ec80dc08004fd0138fc80260801eef001ae080a8bc91d000d608003719330848044080042500544c80640801d690416f48342,
  0x804c570197848024600b6c00480bca64004c053a3c007e0208f8001e30549c00120e45280050090b007000038800605b45400060801b23008b40806408000df050c2880180bb818000e080467900ef4480060acd200042080650b0003f4802e080009708001af01af41001e2144f402000807fc3000734819c08000c501d55c82720803c4f002cd88034080142107e480808497b67800560803acd00c92c80a809cbb4006471bf5c007408048cd0006c48006080187703e440821c023258010e080753b0002bc803a0686e8001e08003593aeccc800c48d1040008080085306553c801e0803e2f0003c880162ad4c4003c08001bb00a80c8002080028d025c70802408001cd8224788052080008b02f5bc800c0853e1b0000cc800c0801b5902d18c805408000c779da84806e080100f04b170801e0b9abc00886f11f4000e0d9d08066cc28450011a080289f002df4801c,
  0x339458001e64bcc400040800a8b07de44800c08000e90800241015c0d0012081cb49000a68800e085ee5900003480ba0806f9b0035788042081640f000c4c802e08044a50005288012135ef4000608041ab026748803c09c7b000861c2b9c01240410dc032a08006471e5028825a0801f85004ff481480202ec00440806a7b0159ac8078080095f004bec80de02daf00030080017f042d70804008025b100231080020af5bc002238fa48001e08000951d970c807e08156250001b080f8080003d180500801c1a5ab800120802a890007a4800608016191bc9d8803205677400940800445300a74803e3e447000369eb6c40052232f80032a1af2d4002035c764044e0344100036019f74006e975b78000a869c1c001a0800f531b37408060080026b00aa0080180802821009a30801e0800557002e0c802805afcc003808080410024f4809a0800d55002520806e,
  0x2a00c00ae08002ef08006fd006559002a7a91cc000808127a3001594804c0801c4f000abc81ec08045d901b1d4817007e25403520804de1001410803c080a3a50046988086083c1400340808a770015fc80381eb3240012080074f002590806a08001cd080035b00a375004a20b71800360800c5f012f1481b0080a27d00799c816c213834000e3cfd88001ea3375400340bb494001e080037702c9b8801405d080008a27977c000c090292f00001c801079f4dc000208006536ce8d0803408007130201d8801808d678006808019c70d7218800c08180a90004d080a008021e502c070803008087170005708020117310001008003e508004550084310036080701900033c806c080269b005e5c80ba0801e3d025848825a08ba683000014848c0800f4700d2a4823a97f2c8003a080254f01619480ba324e100032080194901e9ac8066080e8e100032080300814ea300034080824cd4cc000c0804ee90003fc800e,
  0x800989004c3c804c9137dc00320250d00090891a10001c109728003808004a9011ed880840804603035c00800403b83800180816d530003a880320c38a400840820e4b000b2c808208010bb022a8880120822b83000684801a0876f8b000100801e04994c00ee9212e8001408003373319c080e20814d0b00023480de080037300f3c0817c1fcb88011246815c005a0841c4d000090801a080163d0017fc8408033cc4000ca4f494005e063a08002c080004908002830afc01006a1695840032084bf89000238802808039cd0085088056080098501763c8046080094d052140802408026cb000618800808cd68010008003d708008050058c900b05d0fe801740234e000100800191dc8a80809c08010e7016cf8804e0b346c002001cf6c004c0bfc34000c2612c4011608d1d000d20805a1f003f348120221c5c004c0e4fe40012083f7cf0002108006,
  0x141ef0001e03f8cc00ae08006d300722880400803ba706c5888072a49f64003e027cf800060652ac003c0800f4f0013c480b809c42c011404464c05d287372800120808e7f001ba4800a0800b3f0a7a6080421341b400082b684c00340eb83c006e091508000608248f50009c4806c080bb9d000254807810d96c005408000bf10c7ec805208004c700a518801e0801181001d3480620802f05068c48804808004697e96f880180809e8f0009f880400807beb001008801a0bb285f000004805a215080006426aa080162082141f0000e480b42487e4017a66d57800ae6abec4001a080636d0004888034080044f232e60808c216568032208004ff6873b4829c06f13c0048038bfc00180801247002ee4803608cc089000020804c125a78000202e694004e76c32800065d27d400ea0800199077188807c08144e90005d08002,
  0x1550dc002408024d9086afc801a08021f10102988016b99a3c0056213af00040081a85d00015080380804df9005860802e08030850060e4804e080007f03a6c8802a55a9dc000e082d6a30000f8801e02a9bc00100742ec002c24d6cc00d208013ed0363a08040458e200032026a04019008106c7000594833c0800a63008dcc848c08014210011c48006080100f001e0080140801c09001a18801680697c00500800943747884801608003c7183ae080625d4acc00308113ac000a0802b6d000ac880500800a1f224188804e08006a3144a3c800611dfe0003008031ff015200801608099cd000aa4803808001390696f48102020fe0000a0805ffb00ce64802c19a94400240807a1100031c8018087a47d0000ac804c081c763000abc800c080130732abf480080f5f24002408000d3023fec80305963bc004830d4ec00060800c89009a888048127928003442cd800038,
  0x19b7b000ae086aba10001ec800e31efc8000c080009708f2c080360db16c000c08006fb00a424801608019b5003bd081f4044cf800460e47a402f40816cc000201e410000c44426800060845a430000ec80840851f7100035c80120823a8300016081420801c810382d480c8080309500100480b4153844002a78c4f001c008000611882b080a80d40400060090a800038033b3000040800eb714b3088086081511900086c809a0800047034c9880b60800c6d00182c802241b93800241b7c5000965ff19c0014463cfc001218638800a208024410274cc805a0802bf3002860800450e8d8005408118cf00027084ac080064102448880600747f80022080014b1454ac8018080e59300035480da6c7ff00018165140000a0800815153744802c99391c0010080025108002bd01b1a5007e6ff10800300802f8307f9c8805408013bb0c95708006,
  0x80055d0529108346080085f0265d4801208055f30007e0800634875c00060d94b8005c3743f0002a0800a1f004cfc8006717f500064080007f0800139211b79000e080050b003694801e8c1af0004e0dec14006402555400de0af110015e1b091c009c0246bc01fe01aa4000ea080030506076480584661dc00020dfce8001c08005b30559808006044ab40014144f340022084e880006080051100a16480c80802ff906d78c805402615c0166080144d157ea8824c080080500ba608248080b4e50001f0801c01e70800cc08000c505070080147e4ad80010282be800724c932c00600800f4d00111c814a0800dd3160f8080120e253c00860822d090000d0815c1f6f58000c080006b4d88808028ddd5d000560320bc0066080048b337318801e04c2d40016302070003e226a24007e080f2bf0002a88004,
  0x818613000d5880180800fb501ed2880ee0a30d4010417659c00b830020401a008019b520d15482d40eb524010a0efb78003a2fa024019401eb440006080017f1aba008034170ef8001e5904fc005005d994003a08fec8002a173e8c002c080316d001184801208085a501068880347877700132a7916c000203569800f6393bbc00220806e030062b8800202efe4008808044fb013ca4802a08000434227308060100006709ac50824e03e05c02320f4bf0000c08082d5000dc880200800fd9010b38804e053bfc01cc080543700810c813408016db00260c80121e0328005a06e114000c4b0eec00946eada400600294cc00140801091002d74800a7c780800600800bf501123880c00800dd500e2c8810a2826ec002a080034704c5e08054102dd80076081d86900057c80a205c71800bc,
  0x80148d0ce694803608001cf09dd10801ac35a8c009690ea7001d82066a002ea080d6c700097c800c08006b90049848070080045519a07c8006445b7800660800d69002904800e08000538d7ae0801e66b6d400643fd34400260800bdd24a5508076080015b2467ec80140803e1105db24801276bfb8002a088ddcd00010480180801499048214808208004bd1d5950808c3298280136080460300a4f4801e08efe1f00003080ec08008bd007918813e080759100cb8c85c80801273022c8c80381b22b4005e415d40002a08006470d6fec80180d4c040008abb4940010509c94005c0e2d2400300d444c002a0800a3d01d560800c087b87b0000f8806a05fb140014080233301d3d480340878fd300003c808408000670471cc800c08047cb00f78c807208222c10001208054081348300064880aa14b894001c08078e50150548018d60c14002403f53400181f974c000e,
  0x8ddec10000288004118a70000808001c901d7a0806008a1369000020806a080beb7007854800e0800e8f039610803406484800507a7c6800582db3e800241e71d00012db099c0012903738001808027c503da58801a9d682c007c2025e4004a080121f2050e8802e08007c304fd04803009d992900000c802409f468300000c8042080032b01737082340802c9f00e208840a8028ec001208046cf03c550800c0b6d019000008808e1e93cc006c8c994c012e080079d63da38803a887c4c0012080033518cdb08080097b7000a205030c005a0863f8001c0801aa7001020807a03f55c003608075b90007c0804c0801f75001c9880360412ec006e080092b07fea0800a026ae4005608004eb0937608022082201b000a7480f85bf19c0010d9e21c002008031ed02083c80b204048803b653d53c00520800239009df8800ec809140010,
  0x4e2f0002080800aa968c4f0818e8819240040261a2c004430802c003a0807ce5008bc8800ec3f28c000608079cf0078b0800cd8e34800842770f0007008092990002108086080306700a2ac80a01d810400200800679c3431c800408005950071f4802408054df008124800c039c3c00020a3ecaf000008863408002a500fb1082821197b4006005015400140800577557e54801c0810dd10003248036026c4000240a3608002cbc0320005808010e70087f080a408003df01d5a880107954c800260801cf3001a148052080015d0145c880080f04e80034a0d520003e0802a2f00e2e4808412fdac001c080004708000651caba5003016fb840044081893d001ec480400800dbd26ee3c8014080033d019bdc801e0814dcd000bc8801008000f1080011b012fa9010a08069290002ec80cc09ae8c0306080295d0580408264080083f44a93881da080139f000f04804630c9780020,
  0x296ee400547f73240006c5d81800821a490c008c0800ad9001544801008b596f00003c80e60252100256080766300020480320a5ec001a40800a6f0046a88294080095f0032b0803c3327980004083dbef0000908048080129705fc40801201fa1c00380800409006f34800a080be25001578803c07f560000c08045a30037c880680815cd7000148805e080a9930028d48074080040f16407480040803775057aec8020080023b0557bc803607c960003c08009f59de21880640800b5d04cda08050080001f16dc00c1b4019fc800fe081ff8d0000a4801e14dda0000408024d70139388018080014b015d98806e0801fa500076481c2061688004e080b40d002a1c803a08001d3080061700f799010a97022c01080800d1f12f6d48022080004f0800089479b51002a080003b080030505edf500060800d4f07bb10800c08c7180066349164017608006110086e0808e2820e4019a08001b704213081541b7c680014,
  0x8000b501ea14800e080b2a9001648805a08005150057a4807e9c2ae8000c56b9600084081eba7000088801c087411d000060801a2742a40070080016f051414805027dd3c01061a05200152080060dcbfad4800c1429ac0016a3e588003008007e1973728804e080a8c1000f3c8014080005320b034806c0779b400d608032350531f0821808014b10183a08028021d50003e0d7834004e0a0960b00000880521b941401e20429d000101e2790000c0e53f8038408001cf011490800e080025915d5048090084b80300043c803c0801c2b081cec80183e06a4001040c0d40002080296f002878808205c54401f20800c070024608216090deb500005480de084a1110001088008080e1cb0001d8800a0801345003d8c8008044084001855affc009a929b20001a0805e6900194c8042081b1c9000118802208000a763d7048008083a8890005248066a61618001e,
  0x83b1d100006c8018080457f00507c805a084fe4f000210807e080bf3300093c800e01f4380066b1715c000402d4a40006080006b0447a880065c74d4001e080036d037410800c0856339000048807e0800059034c2c81580801c55002e9483cc0820bc90003c480ea080813b008420800a097ccf500000c802a2893f8006808001f302741880100802f450008e8801e08001510113dc803208012fd000e3880040874d4300006080c206001c00f04397ec01d803ea6c0020022a0c00fa1d23c8000c08009fd00ad408014080120d00779880040806377000db0801806bfa0002620caec00640802ce900846c804e082ccc900021080207796b0004601d1b40176080048100740882e0080d4b10047b8804e07422c010e0800067241e00803e0800f6b0273bc8018065b840042928ab0001e09416f1000014801835d1dc023e1ac3e800ba0441fc009201b7100046,
  0x80010d080061101a7c1000c0804e53034ae8806c1f79d0003e031a84004e02aa5800ee08073f30003cc825a0ebd480084080026906a7e080121318fc00182111cc001208bc603000068805208aa74003608001fd035928805c3cbae0004e0806fd70165c4800a0ffcf0002a0827f3b0000b4807a0d6a48000608eec8500002c801001a064003ca6149c002c080ce65006ebc8016080002b08000673f0fc1008a2de3c4002c0a813401982c33b40436044fb801d0080cd31000148813202cb1c007c08001fd033d2c802a0b3328001808003730674e8807e7432440086080035b0a7090801005ff70008ac9521400061a943000480b6b200008c69290000608046c70016ac805860c33c006e08e8667000038801c07cb00000c1dc778001e080048b012654801208001cd0800209037489007a21d89400d80850b7300022c82f8,
  0x81e45d001388805808000e92176088006080136d0044648006080098914db10801e0845fe90001a48002059b30003a08019450eef5c805001c78c00960c66b000be6a811400020a7ed0002407ba28005ab22d7c00040645fc00140801e1700076482c8080039701731c80d89563ac00260803833001738807808003b900df2880062f8fc4000409dfd400c80800a750245bc818a01e5d000242ea688001408cc229000020800c0800c31042fb8812010000c515ec68813015b1d80218080a187000c288088080403f0026b880148c5040000a08033070017c4801808155c30011f48002d28f48000a080008308003f1060055004e096b319000018803e0800fb355ca6c805e7942b00024080017b02938880c2080893900079c8006080e1590041c88108099e98005e080089f267f24803608000df08002e309fc0101b60800065038b44802c0801ebb0292f4806c0385ac00840fdb64020e,
  0x800755002b808024a320a80266156034003c9b9734000608151e5000128802e08d98d300002480240800167120804802a0801039025590804e01babc0068083e62300019c80d2025be000dc08001753afba882cc080141b0c2830800c136aa8002808002a528fff8800637155c011a08048070004388086085c940240187e6401741f0f94011a52d240006408003a9019cc88030082537900079880120800a391da4d4801e05890800300e19a80042080013d035b5c80260800623003b78806c0800a8502c4708012439c6400160d69200048be5ed00014081cba7000c688058080046301ee88804408003d7108fd0805e0811a25004b0c80b003abbc011804afdc00140f3574001808005db009cec82640804b6d000afc80b2080e9b900012080ba0993d6f00000c80d2080227f001a28806008000c709f6d881bc0801afb000f3082be08008cb007c748044149264002a,
  0xfdd10000603762c001e080007104d508803008003f10288d88054080052f658320803e080b683005aa480a88ea69c00ee7533480230155428004ede1b1c00420806a690009c880f00806661000c688454080f2690068d08038080b1bf005c0080160800089080010f043fbd00360abca8006e0cba6df000004801001c584000c01f4940048080374f00534c802c503f2400a68a4920001a0e8454000414271c003c093327300000c8026149d200064080013308004c100df090044080064db3597081ae08491cf00003c80860fa28800d0083d57f00022881a008043af004f58802a0800a670050b4803c0801d9900404c81f208000e5026858822c080c1c3000480811c0c7378002a0817ca100058c802208001c922b810801ea1e98c000e037b88005e08012b30162b4800608372eb00009080360d61c40026080085905d958800ca76bc0003c0802e6f001fe88016081091b00027c804e,
  0x800dbd006f2c802852407c0002080ac1b000688802808015370068b88024080059f016ef080d808002e7006600808c0802c9301d878803c0808a6d005170802208067310042e4805608a080006408028670399d880180345d8002a0800cc70040ec802c08000a701d3cc803a0800b1b09325881042908a00024080031d33e608806a080addb000aec80360803c4f000a08802008000171a61e8800a57a7c4003e08014e3116858801602a69c0008080ad810023cc80760807bfd0001e0803e08d387100002c8024080c5fb00518c804c72dd1c0012465ea000b40800829004f9881d6080402b0041ec80ca095bf9f0000188312080024b04caf48018080b0cf00015c8380080010748d58c805427247c001823de0c0010080188f015984806c0827c4100006c806608002cf87f2e8803808003fb08005cb00494900480ee648001c280d70003208006fd2b22e4802a08010870015e880103ed498000e08013370054bc8006d5aa500010,
  0x800c91002a7080dc080107302aca88162082ae8900039c823a093cc000380800abd08fd70802202e4f4012006615c000e5b55f0001c0a951800141edc70010c080085107b318800803fcf8000c080b9390093d080400804ee9000cf080260801f1b00311c80100801807105774800e0800ab5002368801e0b468c004276c28800060800d810020fc8060d25cbc008a6c8398002e03819c00c20800c7700d29883c02aa25801d2576aa4003208023e3000e80802e08000bf056a548020cbed840016080d28b000a9880b00806d6101aa68818008003c7c1d6488198089d9cf000038800c0810a4b0009d0801e8e1f44001c080010d08002bd0a728d0012c3a938002a081213f001794808a6ab5d0002a08003f52e43f48048080008b071c3480ae097e900050091a619000010804c3ee48800120802a5f04d91c806e0800071064e98804608007f7006c9c808040c07c0438,
  0x23bd4006e0848980024035fc0008a0ec2e4004608f5e000e00b94200088028770009808006a1029ea0803c0800595002cd8806c1f24f0028e08079ff01801480940878e5f0001a4809803040c00d001b24c028a0800647d602688040080005908002b307e6790018080075507b528801408040db040af0803c081374b0012388082080364d016794803c084b7af00036c8032182a88001e360fdc003c62d8fc001008002331b41ac803612e65800cc080010125c6208096080033d00c14481ce0814855001308821209bffc00121cbc70008808001df076e0080780d0cb0001a0801efd01710480245b5e8c001e0eb5c80048021008001e09c6dc001e2a097000341d8c080008045b080006082c8450002ec80401050840014121e74001c031d940012690648006808717b30001a881000800dd502998882e4,
  0x9a323d00001883b6257d4c008e0800d133897c082480d1c3001d808005cf8ab880803c0800f470047b8800c08001751d2830801208068d100099c80300bee0c0002080051b008c78801c6592b0002c080118d026528801208008bf019fb4802a0801df90052a0807e0860da9000124804608001a308001f305af190002127fb400463f69480086084794004208000d394e7d8804008002ef16b67880bc0991c0001e08002650152ec807e0800779192fc8804c52ec90036e88289c012a1000025a655408036080c2b300177c801e01bac8000e135f8c00f008000df0f96bc80880303b4004e084b775000030813e02cd6c0008080040906f28c800603da3800b20801b7f12e9dc80f008008a58571b48174080368b00c74480740800269080035901e3ad00120801d7b044aa080280801c73003a508002c8eeac000c0808c7b000b5c80480801b7302e604800608035dd007d78801202f8540060080195b00923c8028,
  0x809e950005008186087e2cb00008c801c0dee6400020802335003fe88028080004f4a46d88018080018d01c30880060bc37c0048080134f0964448014080160700383c8010066354003611d468000208015d700c77c803c0826ddf00007480103ccb340096a8d4a0002c0800a3d0019b8801808016eb2c0f48802a04f2a40052084a1bf000060807e080146f00e64c80b60ecb58000408005b3064d1080308611b00044d7516801a208000610caf5c80b0061a74005e08010a541a37882185c76f8037808052db012e48802a1740ac001e064298001c0805fe701d400800c08cc8ff000018806c02ff7000380809203000860808e08325c000208033470431808016582054013a080135d14f8a08052080061101188c8066080b629009570801a41632c0036080008303ce5081483fcb4000a405117800046961b00024080151f000f18801a0803c89005adc8016,
  0xa249400362d0ab80006080c5090006bc809ca59bcc002e01e6180050396598001204c834000c0811fc9000c9480121bdb58004008002ab179028803c0833131000720805c08f01eb00005880120813ddd0006748066ab05c80030a91a98003408009072bb9308078019ec000600800c2f0acf808008082c5d90001d0810e4984cc01a80800329009c84828201aa0005400800059193380802006cac0000c08016db00a138800a080db17007e9c802a08a92110000c0800608003d7003bc4802c868e94005402304400220800ed5524010809e35203c000c080016f080035500b59d004622c290000603b37c003e08001bb3863c8805a0801ca50d546c801e08014990ff5c8800a080037307d9c4800208117d10016008024081ec59001328801608017950d9a1c8080080037700eb0480780d40b4084c272924004c082753f00023480180f5784006e085c47d0001608030,
  0x5a7b84002a0823eeb00018080142669d802d618799400cc350a4c00ee7ee2080008080e7490000f880044211a0006001b660005608003770094b480240800f5900ca1c803c0802a1300f6a48048082694000a0805a130007b080c80236c000b2080005308008ad02cc0500120800fad0044888024c4101000420804a7d0427d4806c0804ce100033c805408007eb0223d4801a08000bf01be788118080078d0d81c88006100007f0fdfec8176114f500082081b12100069c839808001f703c464801e0804f25000b2080a6080d951005c64809601a41800f008002f901d148807223a2c4000c080062b0056f4804a03bd880006080158300a0b4801e0885b23000050801285732400181eed34005a1e9ef8002a0800a8b02358480300c87183000004801c080020b00de6c802a020898001e080061702328c82a61cb06004c2080a27900096c807208c876d00001880e408072770008708026,
  0x8016af100d7c803c84297c0008c5489c003635c608009408000434b984080240f5568000208004e1308914800c3df46c00066f3a90002a15c4e4001c080064d813c6c803e0800139b1410880b8080048b0742f881989ce4a8013e0800ef9002ae4802608b8a1b000020845007b940021005fd20001c087518d00013880185eb79800560805e85001c4c802a0815907000a7880181857f8003c08004b10273b080f455a958001e2a1bb4003e616390000a080207d00396c802c664a84002e07357800cc2af57000c20803fdd002b94802a08106c700048880e808001b70368b8806e4cc3dc000a080180700f378800c080a5d3006a208024080c685000528800e42ebe40042b8e908005237b20400120800be9001b3080620802e9700106c808805034c026605dbf000a008006c5002730820c023d3800ac1884600006,
  0x80280d016290815c080052900a66880863d8e8c004c025b0c007808014d5001b6c80020810d2d0012e0803c5fa298004208023d500235c804208101bf001ca0801808036e3002db080480809da500046086ca0820eb500009c8056089673300002080240801e4d00656880520e1144001409358c003408001f3080044501a33500440801a87020d2c801008000c5015bdc8074b77a74006a0335400002c6f43c00760801633000c308008080044340fdc08016107f3400180802033001794803201e1000010081b27b0001e080300220800032031184001608007eb6a4af08018ae5ac00026c9c6bc0012479b90001c1909f8006e080281b02ce7c80a075b6f4005c20a92c00340835cd100018c82d80800a7b003c8c843c0806d7f0007ec802608030e5001088803a080decd002c4c81b20824cef000070818038b0900052758d0c000c0e814c000c2aef340030,
  0x3bc3800960b3c74001c155c3400626e7aa000dc620388014491a520016e08848db0000fc80b608005d1096758803408206f300009080200528d00018025fc000062899dc001007e7d400088a51f400360801e6d0032d8806c14b7c004bc08121a50024f8800a080c3110086f4803e08087b301035880120800f6b00278c80460800277135e2880300800b110697f880f00800b5d02311880300801b7f0126188006080009d04e3b4804a66ecc800160800137b33ae4800808004d508005cf007475008465836c004e9789b801da02036c004863f1ac003a08010f1017850800c375048004e044c1c001a64ae580064080bff3002880837ab8f4bc000603ce800090080c289000220813059cd0000121f1a6c004e08067030045c08066080016100d05c80620800b89046bd080f40956a8b0000188044080ca25001040809a0800449010d94804e,
  0x80045d455a308014082496b0006e8805a03d18c01380c47b4005885361400840801c2700822c804a4b16280018080900d00fba880ca90c5ac0042080059994f6b080c8080424301f22081f2a71fa402224ac0c802d6530b4c0064080a8050006548002353980000a4df40c001e0fa65000120e0664002c154a5c001e08014d5033b4881da080320900766c80be080276d00a7b88002080253101942480220f2100003676aeec000e0acfbc900000880340801a170042f0803008027c5004cb0800c0721680006333f24005c8726a4001008000bf08001f303c985005422d73c00ba080595d0002b8805c0800cfb01aae080be3aadcc0170080080f027cc4805e18c04800ba1e0f54017406c3cc007a0801253006f98807008000a757595880da08054a90005cc80281072a40024ce90940090083bfff0003248008296f44002a,
  0x8002bd17cc5880862a37540196080036d20a300807a0800b9306b744808806e034007408003130129d481c0080009508002d7023e8d001a087c1630001608010099e40009e2d092c029a08003b3009b90800c080085f001b08800a0c489c001208011a10493808018080074b059f7080660825baf00009c80620854bfb00004080460800241b2c8cc80c8081f921000364803a0800d2b002850800c080014b951c188026a8b3bc003c2c3c2403a0080060701d814804208002510074d080141c90b80112046134006008007e100f6fc80aa080063d00547080420801c1901e9ec800a028de800840801a3f0017d0806e082360300046c801608003011be628800e08002a5006c4480360800f4f003500824008d28ef000080808e0e865c002008001190246048012080166929b300803a7da4d400500828d2d000c1480be08b6b5b0000308138131a00001e0815fcb002e2c8068080138700339480400804ab1002334800e64ece80064,
  0x80217300b52c802602c2c000420800b5105768c806a08002e71009c880f2080491901172c8024080121f0024c4842608010030023508016087d1bb00006c803811c32c003c080114706079c802e080ce65001b008008080062310ac30801c080a427000168805a08089f5002ae480085716dc002e6ecf28001e0212c4013e08000c508001df12e5e1002a108294009e01b4d00274080127d004c688186081b4a300189c800e0821db70001c0803c9b352800a0119ef80006080612d002d3c80120ae8280032846184005401f544011e080028727ce70820c5f0ff8007001c5a80006085252500003c806c081c5df000444802c118f9c00120881ee1000028803c0802605048440803c026368007c0272d0015804c460025e081068d001364809088c1bc002a0801223016490800a088dd690000b4802a148cf8001408006f10ecba08016080108512d0bc80180413dc0066,
  0xa4b31000d6080201d042aec811c1151b4001c0824ff1000e4c805408034bb01ce3c80060ab1800048563070003e080d2f1006c8c805a08044001086c8330002491992800281e4638001a0652340070083bc3300024c80840817d8900011480ea08001b7080032902d49902a215274c02c8080430f001a1c806e0803db5006cb8801008af9f900007880200800b996b3798802a0854c4100004c800aa32d5000420803bad02f97c803608032750006c0801883e590000c080c979000168803208007cf099674808a080143301510080ac0801bd70b7f4881440800ab5005220807476c118001c080000d080057737b00100060db4440086022aa80070080003b074748802008016e12062b88012080018d0800223016635002208006ad01f9e0801a0803b5f009de4803601e440001e0cbe3c0136086a6b10000d8818208001c102ff44803608000c102e708803a080539500f1d481a013807c000ac96960002a,
  0x37954800ce08009efb3b85c808e057510009808001df0417e0833008005c9046dc080340800745007f6880b46bc61000560802327001f4c80100854d2d0001bc80860803509000a5882980806341004458801407d9c000a802b93000a008126ad003cf0801e08000c50120fc805a080015d01cd408012080001f136a1c809808005e7012e44806431bce4002039172c022c0413c400c8080563902059c8112086e3d5000048800c100006d481140803c080035f00ee38801e2826cc00800800f4d0760c4803a0808351003408800808000df017648800c171290007208084ef000364804211db68008e5b1c34003c08008cb131fac8008a8756400a008013270294b48206050ff800400801933002b0880261d08e400c007e6d403480809739000e2c819806223c001c0db924000c0800e75318e04802c080e29d00030480220800a7baa57a08038184510003c0800d1315edc880b4,
  0x4b3e4002a080005908002f9031a110012080b4dd001c2c802a08069b3004f38804e0213fc0002543058003a9e2764012808021a1020714816c04abbc00d808000b502229c80380800cb57ba73c801e2f242000ae080240504352c803a080062f00f330800c082a84d0004f8801a3e902c005e08004cd03d93880b0bba0a8000a080031308003f101386d000c8f44d400623fccf8005a0813a5900015481380801b5900244482aa080018d00b580802408001cf343b18803c080010105ab40800251166c00062b9f90008408187b70000c882ca080adcb00014c81bc08039fb00293c803608006ad01ae90802408011ef001aa880dc8848b00042025f140006083488f0001e080fc080220f00d518803001d178005a45b49c0032081e92f0009b0803a45929400360334b00008080134f260fc080461c2fb400ae080010d0f178880560800101080017b0118650046080245f0009608044359c780088,
  0x5e260029008001fd0800259008501007208052c3001fc4800c09c629d00001c805e080058f00ad58805a06450c004a080005308004cf08060100586b02b0003c0800e8f03a7288050905f3800467c716c011008036310123ac8210080008b0efd1c8012309e98008808000b50800115033c1940560800161076e948046080010d0800649013b0100180800517014850801415dbb8003a0200c4008a080059f00672080f0ac83c0005c08031f7003fb8802e09ff96300000c821ea0db100012d96664000a0805bc900dd58805402bef00002080074f06b00c80886b699401ca080026500c028843e08035d50203ec806001bf94009008987d1000034803a13b228002608014e704487c800a08052150008e88054081c9d9000090801e08089b300af74803c1423bc00720801faf021018800e081fce700040480a808c2b99000014801c080556700072c800e08018770011d8806403a05000780800283521280802a15bdfc0054,
  0xbe2434004c08006a1029e2c800e0806403001b98819e10eca4002a49e898009ca3b1f0005202de9400b48b8a2c00240803f8b04803c802409c8d4f00000c805a302ca00042080089b012f8480b4c720540002080033b007af0801008072cd010bf0800c10000ef05e218800c080145903f4e0805a03240c007a03c7180022080022d00d464802408000e30ba65480b4032a54004408104b3002b94804e081d1430000a083a699b5bc0128d889d40124b009ac00420803b89013188800e08053fb0002fc803c083089b00028480101a98bc004851471c001408001c13f172c80120284a80028080085122b858802408181a90001b0809e0800e570253ac80120dbb50005a5db54c007808016330229fc8058908fac000e08008f9670d0080162226b400560802a6d014fc8800c19ee9000a208006c506fae4800446023c010a08002c590a1b08148,
  0x828b430000f0800e203c540154187aac002646106000100342c000187c3f50002408024fb00ed78803e080361101eb54802208000dfd39ff88050080a855003f8881a8187278005c08001010510e0800401f218005a08140dd0003cc82b83b6b2c000821752c003c08097b1000754802e8ec23000620800e7513319c807608018070010e084580f1eb0000c08011390023a8804208040eb00e25480668ce7a8001c2fb4d0006e0874a73000064802205b5300018080033d331b0080020fe27c0012d516a8007c0c0d200026080092f1eb9b4803c05e114006c08011591180fc80ac080c31300111c80140800025080024b08d875004608005cb00b6588020048bf8008848abd8004a05711c0006760178007c080046900495080c6080041b0fa104802a73a310014602f71c01560807b1d004a38803608010f3017b34801e080018d01f9308432,
  0x80b393002fdc8050083514300038c8066080292300642883c0088d43d0000288034080357100261080d40803199000fe8809408006114fe300805c01f85800280807a15000ee88050080020908003370074c9001cb7f120004e089c4df00003c808a0800d55205770805008492d3000070800c08a188007c6fdbc000080804b3b002db08042080319f025cf48052081a759000618814002a32801a8119a78001408f9f000280805d5b000cc0801e4310c40024080143b1279ec801808001390d176c80a40f58b4007008000e902a77481da0805eaf000cf083008b2f30002401d0b800ea08bbefd000084801a737d2000546b1a8800781174580006035d4c001808006b908a454801c0b6364002c080031308a24480464d7a5000a40801357120f588006080f8ab002b7c808a0819c5b0000b8813ec6442c010c265fbc02360d7308000408013eb007b00802008000970800115033f410028,
  0x3ca994000a2b29f00062080042705e4d4807cc81534004a0810ca90004008048080154301bad080180839d750001c0803608472a30000348006775b6800240db88000a8081710d0001f0805203b66400180942d2900000c8030baa47c022ece50e0000e0705dc001208000fb2d3e60802a0ca67c003c08002835c58c4807620dcd80008ba47f8009616bfac00120800eed072c08800c084a653000050805e08000fb171da4817c083ec1d00055c813008d98350000248240080c4cf0014f481fa08268910001188036086982300003480060801b470019f0803003c350003c080064d42165880180808d5b0008c8801e0807ebb01015480280687840038081cba900061c8004080072701fcec808a08003e5022830801e2b88c40012088360f0000308048081c3af0001e080a8117c3000ae0219b401b80813d8d00019c80ee5971f800961e30fc004808004630157148024,
  0xcf558001e080038b00657c80020af2f43000008801c08029ed003cf0804808002d70071408060080226700b100802a0800bcb0092f48002520a78003c2d047000160806d9300081c80080800d01191444803a172c800168081abc30000f080fc0d79280042080007102ff64803e0800049081268800c0809215005120803474cc88013a182584001008020c309489c84649f09f40202080b7f5001ae88012085a90500012c8002080303700685080880802fdd03eca0801a081ec550000c4802e0705300068058f40000a89ee24000608007db009420804a080007f9182fc80ba07b2c801184f43b8003c9e9c100032053e6c000a0803445007968803005893800e6080ffc700046c81b408005a739dbe480c612acf80026032bcc011a07ac980100080003d2bdf2883ba08088fd00053480060803fbf05f7d88074050890002e0802f810013ec8096080060d07e6a88002,
  0x800b030126c48030080e5930001248028080003d03f324800e0d9d3000ca08055d9000b4c800824058c0046080307906cba0803e08019ab07643c8030216d34033c08301db00044c805a7f54b8001c08009e30ba960803e0812efb00161c801c080477d00054c8158076984008801fe540024c2cd6c00445dd82c002e08216890000c0806612adf40174080011b01f854820a020748001414ac500004c28f6800a4080033500d30080344b2ec8005407497000500805d050243d080600805189031850805808006230084608030042180002a15f4bc004208004070eb6c880864314a4002a06fb6801e608eedab000014813635025000620800ed10487f4807c07f82401ac080151f09d4cc80220800cf100ba78809203550c02160a0bc8021c08083a7000b30815c087037f000148801c080092fd6ca408018072030000e1a0a940016,
  0x8031a90009f482e208039410017c8803408014b71078b0803c2c5cc8002652ad2c001205e3a8001632582400b63f71f0000a28b63c00421de9f8001408046d5007670803c3c11f8000a415f8c007803ba2401380ec3ac0038080011b080061f012b5d0106080065b182478804e08a1bc000c08043cf0015cc800c080a47500039c800606aa10002a0e1f3c000c080033500509480fc02847c01808654c4005c0939eb30000148054080038f00b3cc8136082be5900006081160800373008abc800a08009c7004c2080740d8c3800720740d400d00803c010008ac80320800101080019902ce7100760815fe9001bfc83ea0c9090007809eca0000c080036d8b843880140801541005de0804206ba740006091fcb3000010802404aa38000408001850fa3808018080025f00b790801a08005cb7908dc818a0800aab00cb5880c0ab2b38007808086990035e8833e,
  0x800fa703cfc8801808038b7068ed8808a112ea4003408003a1417984801256cb98009c0a5420005603f2bc00c408002230111fc801408549dd00010480dc0808c7b01028480080800209008fa4806ad9e6d800540ea780004295deac003808086c500215c8018083b5b10002748018930614000a027d6800600c385800ae08006cd1f418480980800d8d001b4480dc080008b04815c80bc07229c013c08074b100039c854e08001076406a8800a0804efb00678c807404a30c003c085936b0000a480063dbe0800220806593022c5c803608002c5016308807e2eadfc007435179c002408033a100206c801608003df231f0080120803c29000bf480961c4850000808113cf0000e0800608018f5001f9480428ecf1000660f1c64000a02ea7000420800137336ec480e008156f500027480be0e6c70013808001c90d6e0080cc0800a8109637881287eb22802ee,
  0x8019330952e080320249dc008a08006471189b881601c234801fe3cbbbc007a13de280034081d0750006f0800805734000280804ac5002d90801e082a33b0005f4800817b09c005acd77b0000c08de980046080059f02bcec857608000b508001fd092d61003c084491b00007880300939ed7000018802004b89800220801871037224806815749c001e08019ed234328800c4d3320001c0d81980002080017b080026900c56d00580800a61304f14800e08002dd007e58808408001d30245b0803c08006fb12f878800a027054002c11278c001043e90c001a0578c8003c05b5e0008a080de4f007bec80420800a7b096278809a0803cd100152480d437bcd40522071d280286080b26d000744803208296510001b8800a0800133080013d012175002a751290000c08008530059e880060800d85001a048012390768008608014e30a1c14803008013930a10a480120c98980048,
  0x6f1f000400800dd3218610803e3decdc00464a8f6800065484cc00023286a8004808030010102c8811e080118d004c2c803e0800fb50741708048084b94f0001c080e212bde4000e08010fd0036e08012080082300345480164031d001d4081e887000378818ca53f9001a475f8e800140cf0e000661d791404140800ef9001c1c80f0a6a29c002e0800469448950800c08006cd0e70d880260803a6d003ee4801c08025ab003a14800e535d08005a201874000c18e404006aacdc5800088d5b88004c0803413004d10800e0259b4002a0800209351c40801e08042b500143c801c080092bb45b748060080138700a044800608003cb08ca00803208010733a9d1481121ec07801ee17bf040142048918004e0807fed0008f48096340890000c3e44c8002c01a4e0002e0bf7fc002a0801517007fb080a2080d77b0066cc8006,
  0x891259000028801208012470d3da48022080050900363080b408483a3000108812e05aca4001030c384000e080008b080032905629100280c1b00010ad397440372080032b0495888052b7a29c00320800133080046301250100100800359008520800808cbd2b0000708004084be2f000048802408043e700948080785cd450021c08000d308000e90290e90296080143300d3f480a0080006502dce480e6085510f0000a0801e08009f708113c80a8080913d00079c804c2fd90c001e08018b9004140800808003cb159f108058080055d1da600803e0b3f44001e08019cf001088802406cd0000040801709001ff8806c080015d08002230ee3e10048ce409000ec026378003c0802b7b01834080880802ac50794708078108fc000920800fd31307a48316080026508002a5014551007a07b0dc0060080a07900586c81da0682e801b408000431597208024080387103751880300800ac10065e8807808090c1000198808a0619a4003e02c2780024,
  0x21bb8001a061d740024a8a8f400360841c950000808310080043f433da082e4080067f1dda78823424a67000305aa9100078045ce0000c183518001c7ba6b00048080002b59b800806e080648d002f9c810609ba81d000018801208017c900294c80627b9c1000720801693006574803a080214900517880305ac468003003ded80002080083f0040c480300805383010ccc807c08003d708cf04805005174c001c036c54000c0801f0f157f2c804e08033670017708030080232700e250807e080044500746480626ba4f00184080af430037c8801e080016730ba24873a7c4f98000c080ea4d005440806c08013190e855880166703740014051b3c000c0bdf9c9000004802201ae38006632fd840086085c8270000e0801ed7d74c001008004434f5e34800808037f7000df480820800fd1012690800212415c0016080156500774080060809631007ee4803e,
  0xb3d1c8001208002ab080038b008b75002028ffac023a0c010002dc080f95f006038818a5e48ec00ae0803835000d3881700866767000028801217bc0c000c0800133039bd480482b38d4001208008f9011cd880941c46a0006e0800c950b6b6480040803a5b03bb7480084c0b1c0048040b2c000a491e68000c01bb10009c34a9b8003c08002810f9d80807205b0ec00300ca73400200803a6700040c800a138d08004e04b15c02be08003d733429084fe08044ad0217a481ec0a368f300000c80360801bbf003810802c1bcce8002424a5b00016080079f080e44804a047050001808023c500070080480800b23012110801608110c500117c80080801093019a148040339d74004408001a5039e6c8006084b26f0003e0801e08ef26100004c80229ab42000144370a8000c082a6cd000620804209ca8490000148012c63a480004080bcff0015f08024,
  0x8004a9008b408048080c70d0097708022080007178e45480360803f9103d98080060670a4000c08000ad019884803c08003ad0cbd54801e0800e751e0258806223e79c005a0802eeb023710802a032104026a7072d800100fb7d8001a080007f03e1ac80341e2ed400202b3bc4000608005273430008054738338000408087b300ff90802a0dd25c0030cf51cc017608020470013f081fc080010f080015d014e39011c026d8001300805aa30058e080380813d9b001870800a234fb400380800eb10a3d54806408013d9096d5c807218dc80002401f1580110080160701a1c880600229a8028203361c011208001850a4fd0804a2a76f400100802c770024b480140c5f7ab000004802805eecc00601bf2c401085389740030080b659009dec800808054f700349480900802f7d0076cc80ee0802275002898804803745800140818f490000d0800a0c036c0012,
  0x811ea800560bf95f5000004801811462c001e09ca70000a0802bf3035604809c694c1400b0022204003c0801c7300d12480123346880022080022d06cd4481040812dc10001dc82e208000b5071e58807608002ef28ba8c808c08688c70000348018080571f01c67c8048031b7c0006080028101ca98837e28333c006c04f0b40010080325d00971480360e8458003822bfe8002e080332503fa148032080361100131880220251dc00780800d850040bc8006020928005a93279c003c38ec5c00360800fd900a5c0808c08065ff006488806a0523d4003c080049d0721a48006080096b62c91080a8080007f2d5e8080180802eb1049530800c040488003c38de40000e0860bc000a126c30002c036a18000608545ff0000348046391e60012e2274dc016c0807b5500519c8086080771b00512081c808034a5026bf08256a4889c0032,
  0x1ee7c001a1a6cc8002808021130288a8806808000fb013c28800a27a02c0036bbf338000210000c5251c9c802e1d1168003608009ad0126fc802608264970001608102080326f005b048456032a50002201edec0060080c7670014dc80269d92a0004c0800c770075d88014080048b513860802808015cd0704708036270da4002a313170001e0879d4d00003c80720800a670634b082d802f1800084d76ee800960800b993a453c800a0ada1800c206ce3c00040714fc003e08080e1000350803a03bf34003c08001df12858c801a08046b10005b0801e3fa9b400280800d79008c1c800c08cc5cf00003c803cd81044005c08011fb00162480d81a92f404b43e6d2400080801a35001c34801c0800d03002b4480fc03654c035c09a18c005e01da90002408bddbd000078803c220650001802d18000680e22100064,
  0x8017b302ecb8813257cc040102082c96f0002c08088add390001808069d3000480802408020fb001008800608003b339a4f4805c05b8bc02d6c47ee80016020364003e095691f000020801c08016db285078800c0767700008b24e40017e4c9efc0026083334f0000c8802a062a740012080042500460080de0800cb500a6c48064034ee4006c08002cf01584c801e093af800140800139013c4080160800cfb05b3bc8006dde728005004c0e80048080546b00fe3880c008049e500cc0881540800935408c908174098ab3100001880aa080067f050b4c803c08005b30068cc80460a38f0024c08000ef080012507f90901462c6684019c0800053080008309926500200801e8f0010c480885291dc001a082a7a90000b0800402293800200800c25008818804808011d10b67e8808406f0500010791fd000b64b5ef401fe080138b045e1881c828dcd8000a1af2bc003c,
  0x802e190004dc801e3bf930000a7e195c00a808e524001e0804207037470801e5976cc003e282ab8000a19403400505d6c9400580803f790008c48032039010007067bb70003201e8bc00b225f27800200802b3f0040788018d9d158000408005c9005b5080060800c9d083e5c80728f3880001e0802a73082fbc8050080d9390024ec81600804d8300548480fe20bac80130481878029c080009508001672ebc11000a08000c5130f74800c3ffe4c004408038a701d2f480a0080a2070026ac80301578b400200257ec001208020510487a8809613cf9c0028081016b002ed4800c08c424024e0806f650002f880cc10e5b000a8dd528000b2080136d37f35c801e0800107079860801809951000120802c6900cc0c802a080f773001a58800e095f14000a2c1588001425fba000040801ca504051880b06db54803a8,
  0x80004925b80080040809161000498808009be88000c081e7970000e0800608d16ef000034802e083268d0000d880086d75d8002a047e240046087408019e08001bb39a68c803202e178000608322f70001948076080008b92f1f080081ca3e00052080025919428c8024080059907277480ce080024110b458801208055630010b48136c92148058e071c1c00ec080007f080029301eadd00480804d650003648006098458002e0832e0300018c802407f38c003027fabc0018080723b001fec80080726640036d23fc8004c080411500375080da125ec40046094c7a7000030801e0838dad000594808c08015d70242b4800a2ffd1800783d9bd8000c4752c0000e3de52c0040080062328fd7c80a4040a3c019601bbd00386095cc8500001481c008e32c003c0801a93039a74804a2900f800be08008cb28398c80266a06d000185a9b20005a,
  0x800b5d036554800c188024003c03b30c001c243a4400200806745000f5c804608b2c0004a080017f026d5c816c08007ed059d84801a08053fb017aa080540800137089ea8806408190f7000150804222de74007e08037c900d7708032078454001c23ed34001e080076d36406880ba2f0d0c013a01be50008a021df402f20841eeb0003d8800e08058bd00050c80520f7d28008608d10ed00003482e8080067f053e4c80280800c07071d0c80b40809947007e0c802a6c999000ea02b0a400380801dd7056a2c8028080444500693c8012084692b0000a8804a5159ec00460adce800380a9d7f7000008800a3cd7c400385b219400900c95e4005402935400480832a0b00005c804008001cf0334a4801e4cb690003c08070330032b881b008023f90d315881b808038dd001d38808e093175900000c840e080018505ded080d408040310035d8800ab7fb7c001a,
  0x816655000664802e29560800020a5d04006005ca5c008226a960002addf5a40018402f84001808000ad0ae48c807e08029bf0a28d0810e0273b40164080078d003c14817e0f0330039e0800af1002534805a0ce2a0001808003f10191308006283d1400340800419a42fa4802c08191710003a4801cba08ac00600cc5f40024080061798c5a4804208035e70014a08062080164f002a64807e080076159afa080785826b0001e0801475000c8c80a80bddcc002e08000436dd35880140d32e0000c0255f80018080cbb3005e588076190704001e08000472939d0802a080090700fcfc80060800515004dd080200800fe9001fd080960803a15002e3480b4080ea5f0003bc81ba080027711b4e88006080068366caec82768c5050036008189c10001508014080009d180098800425d1600018080545f00fb708008080002b05dca0803c0743d8001608943990000248014,
  0x800125080014b0336c9008e60354c007808181f70004ec800208028030033888016069864002c084dae5000034822802d10405da08217df000e4080060804091000bac800652c5d800624505140052043440000e0b4cdc001208185b1000e8080520449c4008608000d3a46dd08010080195103a1d0809c876a680014723fd00054032e78001c0806c2b0014d0800888996000220fe43c00080822df5000a9c80820b5cf800f08b4358007808001611b95e880140801c731630308016080017b1bd73481ca4a7a300010c70ef005a6094824000808013ed06037c800a080016fc8ae40803008000650d00208068081bf910008b080064ea1740034020a540380237c14000408414d90001ec800808005ad010964800a082dbc9000690803ca67e0800320805903004a248004a9986c003808006b900733c801c2dee44001a02fe100096,
  0x1c7fc0124083311b00006c820c3af574001608004fd317f40808a38cfdc006853624c0256080754d0002d08116120224024608719090000288070080128f00112880082a992800040800151150300802c0455f8000a0801ba7092c64800608211250000d8807e08001e70c6da480661adfc00096574974005c17956400060813ab700019080a06d4f7000e4080015d00b0588072080042702ab1c803e08026270fabe881e0080a5e9000188809c195910002a0802f5700110c80420891931000068808208058ab015abc800c09531c00aa080038f15e84880be0803dc1006a2c83025a8e5800900800607045158801808004fd00eb58801604518c001807832400381e52e400c60802923001300800a0800fa1005184808c4ab5c4000408052270003b4801e05835000260440d400040800d8b5bb54c8086080177b011d70807024e19000ae0801337048c0c800e,
  0x187b740180b859dc006a08001d300a890816401bcc8007607d04c0042d49f58000608039b30027e4803608008c3023400801404572800048b3e3000500824781000290801e11f734001051644400060820c5300010880428fd75c0036080006708000c1085429003c89f160006e01f8ac00be08054fd00067880920ea13c000c,
]

theorem S0 : RSFrame.seg 52999727000000 52999727996486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510004110500114410514105441414510555414554114450404511455154555144410514004100444510050414414515510014110111454415511114544554114514114555551451555500551554515551555455455555451555551455515555555555455555455555555555555555555555555555554515555555551555555551555555555555555555555555555555555555555555555555555555555555554555555555555455555555555555555555555555455555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999726991808 0x0 D0 7518 = true := by decide +kernel

theorem F : RSFrame.finOK 52999727000000 52999728000000 52999727996486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510004110500114410514105441414510555414554114450404511455154555144410514004100444510050414414515510014110111454415511114544554114514114555551451555500551554515551555455455555451555551455515555555555455555455555555555555555555555555555554515555555551555555551555555555555555555555555555555555555555555555555555555555555554555555555555455555555555555555555555555455555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999727 * 1000000 ≤ n → n < 52999728 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999727000000 52999726991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999727 <= b) (hhi : b < 52999728) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999727 52999728 RSData.cov b hb hlo hhi
