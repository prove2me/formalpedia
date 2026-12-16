-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999815
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:03.160901+00:00
-- url     : https://prove2.me/submissions/fe5361b5-ce1c-4cf9-b872-115d3537f455

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999815. Every even n in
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
  0x8778cd000024804e3b1e880030080bef30002888014035240004212b2b4003001e0a4001e08029210013a0806a0400bc013802844c000e08b762300004080360817b3100013c807c0801147004bcc803e08000bf018fa0800626f1ec004e08502970001e8801608001f76c672c800e08000a3080045d03de11001e1226740018080043f00da9c800c2968dc01bc0501d40436082306b0003d882a8a99da8003408003b9012630803c0801d990033d8802c4661000034095cb8008c929c800004113598001208516130000cc804e0804897001d888014080f0e900401080120967fc00846b6f8400e408023e3002c5c8018081b0e50000ec80460800515012720804808174970010b08050035d70001808006b900db808016133ddc0026808c1800220801faf05460c806e081d4f1000b78800648f1f4000608deb5900001080dc08009fd004878807e307a6415d2,
  0x1d6580003c0802e7f003348804a205c040072399790000c08015c50033f8801c08024170036c0802a120bdc00242d3b4c004e08344f30007988002080312d0688e480540802965003a4c811e08006a30079e08050080210d002a8085b8081857b0004f0803a61c4f4009c080089b18ab6c802a08006857d7b708068080595d023440803008002bd17e7e0805801a8b0003c08012fd0cb2c8800c080959b00036080f00800293192840800c4f9de800380818d6d000668801608003a1d272cc806208e36f5000028801259e4b4009a099e70000c029f5800540543f00018254d000012023604000c027414003c0d2dbc00743af04c002a08033f1000730811208002bd3bd5dc8050521d7400ae050e7000c007481004120800e4b00117c81042eec74006a2280f000380818055000800805805697000c60acecc010208000ef0800223131f4100ae,
  0x80d6d9001b3080180801de1006240803618fc6c00060ae258001808103630004f880180800b230042d880980806a370173a8801e61649c03ee0804dfb028320803c0801d6918bf288002080a35500d7e48030080bd17003fac801c38de64001a7eb138001c22bc60000839a670018a056934038c9a30f4001c08081c7003804801808001190d11e4803064ae140012080023b7b0b88808c0800097155fe0c04003d62000140800dff00171880ae080059f01a3d4801608003df013830801208001d30c9fb480020802231005e88801e080049301096480540840bf70000f4819013fb0c00900c072c003222fe800016080071f20e914801808002a50180e48026440e48005a7c4c84012008f689b0000148096080e6bd0049e880280800191031e48804408009d9002ba080540800503011668833a07bef401400801b651a455c804810e80c00660567c80024b955200010,
  0x801b5501029080bc0801e170e8cd880e8080071f4a308884340810a71000520802240dfdc003008027ef00300c800e080201b0007a0811e08001f303b1b4802007480400766f3ee8003208d2fdf0000648076080ba790010f88006b5b72c00d80800c0700210c808c080014b4c9d0c805e020ec8004a0897440006080026b0800445007f29007e09149c100001480b40809527000604815c0905cc0004100004321e46c802408101bf001584803c25dfc4000c08018c105cc4c80202b726400ee0807d3900a320803c79c638002608001fd0197548070080028139caec8048080018500b2ec804801c17c006e08009f701d0008394080008b066a088054c823b0006201ec34000a082ea800620ddf54000462c70c00680800355041d1480540807361007dd481f204a51000960e4fac007015977400840806e7700c624808c0807e61000c2c820408018b3051914801808068870138dc802e,
  0x2fdcc008c693bb400160804f91001aa0802c081e5cb000448801808084cd000838801c02a8a0002c080e6cb0014488006054c2c001208017c9011758807e099b7af00001c814e1035c002360802c57000f2c80421630f0007208026c9000b74814e08000bf04bb70802a080011b09603c802c139f6402880f9ee4004e080009d3a6ad8800403cd50005405cbf8005c1d86700012649e6400409ddcf40032b9d42801983b8af8001605da8c006c081d72f000fb482480236240096080321d004eb88108080062b004a98804c0809881000db0806803c760004c093361900001880600227b801a4080000d08003ad278d010278c004d0000c0806a87017ed8800a0802ba902354480560801931194128807c0800eef51d1408006080265303663c805408c0e1b000024806c0ec4fc00260804cf102fb48802a0708bc003c0800b0302c69c8034080010102fa248012,
  0x80042d43e688803a08020ed02b05c800215368000100800dab004fe0804a193b0400b20801241005b6880360c8d24007e080187f02fd008048d35a500024080022301351883381483a800823145ec00440817a7d0026d480540801e49007a9c82ceaa9a48013e3863dc004a0803ec9012038803013de8800780801105003068806c0800bcb003250800a4b1284003e0802ae30007a08010080036d0ba000803e080098f1392dc80465e32d8000e0803f7d012a6c8018158fe400240e786c013e0a6a9730000088016759e4c001e080610f00198080740a3d68001e7cca540052091f09f000048809208024dd02162c81da01b2e0001c0805a2900bb08800c082c50002a08683a5000024803808003e50fc97c805a08776db00002880fa471c9c015205cd80019c0805b1f001608819a080b58d003a8480d0080005902b0ec807e080022d080092b007279003008002b302aca8805a,
  0x65f000036081fb910003ec801208e76fb0000508018080035f4d12c08058086023300003080480805f47008d0080062fbf5c0048082fc6b00090c80120822a090012c0801e081b67d00030c807866fbac002a57e340000201d5fc004c0800b89027f9c80ae080153d001038805a1f124400600869b5d00003c80500f0dfc0180082aca300010c809c08001cf00d73c8084083186b0008bc837201fd9001a402855800600800f0b0a692880340c79e000240800d2d003528800608028210dfb3c8006080030101a7c080360834d6f0000cc80f0080245f0026f4803c08010c1021e4c800e0a6460003c0801e2b001f58804c08015d7034dd080120e2e9c0012083057d000078801208007e101155c800624c648001a080044901f0048142027360027208004c71181d480180c64b400420a1e2bb000008801615929400500801ad7005bf4801209e0713000008802e01fc44004231acb80020,
  0x666d4003a022938000e08001b70cef8c80ca08003df0a6a88808a080120d2890148030140c94004e178cc8000e080172715a804800c01b494003608010211b2ea880608849a800120801ae300257c80240800943003064807208275d5000098809c71a47001801c451002d6047d04000a081a2bd000930824e08055fd0005fc81900806c67003e7c804a08001072403e0803053278000be045d4400360800b65006bb880360804dcf007c2c800656562000ba080546b01cb9c80840801c330411e4803c0a3c98700000c802608820e50000a080360e0384006c3b872c004e16b2000028080059f09d530800c08085db001db88006080045d006204802c03dcb4037208004a32208b08006083e93300051485640803f65000e9c8052080003d063b88801e0aa574300000c802418f264000c080007108000ef0380f50012d4ab2800020805215001d748004115854007e0530700008,
  0x15af700102080524502f38c831603750000aa080075500238c80b80801b050f01748032080032b08004d5006ad901440200f001cc0800c91071f8880500c8f0800181ee4c800fc021c70004e087e523000044802a79ba00004020dd800054161d4800500733d8001e0804bad0005bc801608037f7001350801208099d7000594803009315c0126b2f50000601179c000a21bb48400020805e39005c18824c080aced00a3a081d40800c07360cb88052080c39500018c80063dc2a8005c08004e1007fd080346c7bd8009857f998016c08003d785752084440801ecb0081d8803004aaa8000282d1ec000a080004f08005770367e1007a05b76c002a5da5f80010080018500e26880441eee900052085e33300003c800e080042d00c3d0804c2ea928008c6ba580011a3c16ac008816f464005401f8fc00020801795004af08042,
  0x8002a102c4c0819a0808ab300715c825808000f13c81ec817a028a6803c40802e97008b20804806e79000080802bfd0473c08064080069d05cb38803202316400060552b80010081c0010000a8803c08013f90a1d308006080179502925c8032080055100fc80800a0818b2700083480020800bb72485a8803425650000b008016a903a520800c080034708006b90062c9000608070c30002fc806405fa2400e00cd5933000004821a080152b0288c080781c0110055e2fa02400380834a6500008c80760800b7b01b0d881620ed0b400500bdf4f300000480300801c2d002594800c08d8d9300004c80060801cf30db9b0803608fd5c001208001850319c0802208036b900066c80900800cf7001b3c802a0cba48003609dca400b40802b5504aa548038080146f219cc4803a0802e5b0b2cb0801e02ef1400141ffbac00600804d410112e48018080167500e9bc803408b491100003c8002622510004e8ed01400a2,
  0x1bffc0030095097700000c803206b000000c03a0a800060801a1703b43480162b8750000808042e302eae080840803c890003f88030025f58001e03ebac003a09bd180020080112d0058488022080565f028eb480544feb64001803fce4000809796401264c6c90001c3514f800440801db7002f30801c080214f00b0e882125fad7c005a0800a9f004c0086a808114dd000490801e080188500127c801c0805551005a3c808c0bfb6c0082080003d03dc20801e080276d017f348012050040002c08f3a8003c080037301b61080160800e9503dfd4804206b1c000140805a170094e88028530d18003e6a1bc4000a08004eb4a01d88024080019105dd5080360801da50119ac801a02dfd0007c08043ed009108806c0800805005280800e08010f3001a1480040801837002cf480b6367db000524d80a400562186e0002a08002dd01bdb48046,
  0x805e21001ae0801808006bb01a0f0803a080043f00e64c802019afec007c080061f06641481260fc7f801c8080008b08000ef02431900060804db302fafc800e3b17c000ae0278d400a016848c02a00807e67005cac83bc407c0c000c31ec4c0006d888180016080038f006edc8032080bb61004c18805a150eb4001c0802969005e448036027ea00032b860540058696dec0002080061f012a888042080028d0192c4807208000670d5560800a08023e300aa9480da11f5a8013e03b50c00220800107080016f0f1c3900502133c8001e275234004c08015d7006444800e0802615004f288010099c871000018808c19e670002808214b5000840802a02a95400aa08000c1080016109d8c900160a0338f00000c80060893a190001208054dbe418005608000df0148e483700451a4002003b254047e08038c90008708144080ea11000e58805a73f0bc006807816c0010,
  0x8009c7036ca8801210dacc00420800133080013707e7b100480801acf00d2008020b26640000608013d503ca34801807684c0066082c2ab000088800608010f101d434807012719400500de824003c163e0400100800acfb72f34800e0904580016196d64002c091e5c500001c800c22b58c002a080250106d2388024080051716a3c0802a03fc8c00a202d05801060830f7d000084803003b94c011a036d98017a0806a870007ec80260800c41014938800c21b110006408038dd0170288098033e38003022958800940808cb10004b0801e080775d002274805a0801c2b000b40819e1bd5e403240800e8f00ad4c80500802629024e4480180800617022edc804e08040b70270b080460807d8d0003fc80261875e800a2087ba5b000104807208042c5001250803aa7bcbc0002182738003c08012b9010f60801208173710001248042a71a78000608024410019848006,
  0x80137b04d4d8804e0a74cc001408411d70002e4808a121db00070080049d102ed0805a323b74006e08001a5019b40815c0876e80186d6c8f400820801ec1013a5880e002510801de080089b1e666c802c08974f300003480240839b590005b480160d6c5000300800a61003390802a0fe544010e0805281010f208024080036d039018807a08008a500f0648018099f6400720851f1100029081ae08040a900621c811c0c3f5c02ee0814cdd000c2080d8808030009c08299090001e8800401d070002407b1f80026038bb4005803c0b4000e08064c700193080640b13d8006208236870000a4800a0800fb54cddf080780224400006082146f000f0c80321f7710000a08039dd01ac1c80ba080060d1b9fd8800e0435dc009c0800a9f00205482c233bfd0055a0c362c00e803e5a4005a080011b0743b8804408087dd000230800c0800f4703e0688070,
  0x82ee070000a080668695b4002e0800e3b0010388054080062b025c508020146150006a31dea40030023094002c080048b26a1f4800646ab78001882f798008a02fa1c024408063d9001eb4817603704001b433736800860805dd3002d7c80425c21c801f60807a0f000354803208002839e50288010080048b03f0a88018779748007e10f71c00cc080023b0085bc80bc0b458c012a8d7338006e20809c001e080061f002a70801e65bebc003c080062303deac80340274d400500800a1300472c803a0800709be2600810e08009a91ed1f48050080049d08dc1c80de08010790015b8817e0353dc021808023b102990c802e6b8e000024034698000201f664003018fb14003c0800a1f028e4c80640803feb05dad4804e080d43b000b58803203bbc40090080080f081184807608089630082c880621000053480aac803601af980028,
  0x1acc80016080098f29ff1c804202c8f80030098ff43000018803c08007f701f5308020096550002a021e2400c004f874008ad1df6802580810d1100092882c408001330181f083e20800e590138fc80120807a23012b2880080818011000938803a0802b970025d480140b9c840004b9cd9c000c1d460c00260804e5f000830801cd74a38002608b6fc000a3ff888002408007610778b0809c071a4800480805c3300742880121b70ec003e347398003008011ef0f50c8804e03a88c002e0d3e30003008002ab0245d0803008019cf15e91080120614340054080011508004a3010c7501ca080015108003a101405102260800359080037100a53d00720b052000240307c80030080191b17ff58802a037884002c082554d0000f483466fccc00120080006b3c96008194080016f01d048800a9c3da4000844d1cc000a0800fb302b4a08078080022300acb08008,
  0x8002ef3ae9008086080063d2e901c8214080218504b1bc803601b1e00002080fa3f001d9c808a08287b9000088802e09d36c900000c801a19ba18007612900c0006080026b02cdc0809e0a9c64004c0912b400c2886f780106084b1c000e080002508002a1432bc1000a89436c00a4080b65f0009dc80781c7714000c08017f50083e480b2080085f10aa4881ce08004b12c504480ea080040f05b3c880c80b8418000408001d3080028303a1d1000208035e70005548018082b23b00084480240804c67005324801c085c48f00018c81e2029cd800880803a6d0007f8803c0802b69052e90817408092870001c88182323b3400242f544400940800a930022bc8050080988100b68480f007ef5c00f6085e2cd0001a881e4028c2000da08071330010f4801e0dea30003a1c7e2c002a0800167048198802c2c3a5000060571ac000c080cb3b0001e480346e27ac00180535a4000e,
  0x474df0001008001f70d8ed0802c2b3eb8000a0804787000b4c801414b3640004080378d001584805009be0400600802ba901d9448084080a65100024480ac145efc002a63d14000120800053080018d03ae0d00140809bcf004354802e0801ef7005bc88024080017b00b1f0807e3b6ba40050080e375000604810e08000df03630881980801faf000bc881d808005d174e398846e080099b3b6c64801866a19400320804b6500224880284bb868001e0802f0b000c848092080061f09e888801251ea2c002a09550e3000020803a45300c002404cfd400020812641000460801e0800b51002ecc801e08007c324290880300bc918000a5c6f04000c0800c4102349c8002083d2af000068804e0406dc000a080020931d418802a08001010198e480920835d9d0002f080360800df32b70448006081c2170000888082ad3f94003e080033b01f9788064080146f38be90823008884cf00005080f0231d100058,
  0x42bb400100801df90a25c480064107a8001408034c901658080160d698c001a0800199133d2080c4080127107e04880300fe9b800c606408c0138080094f002154800c080098501077c8068043da4002408006530294bc801842b2b4007858e9ac000a0802e6f002d488020026188008a08008230060bc80420804c9901940080900806e890006a085e6080201100246c801a08002f5058e208010025bc000140296f80084080c38500043080241e54e8000657177400060800e0902387080280800139010fe080122c35d4002039bda4007608016b502c31080420807b9b0039fc804408d0de100007c803a0800df303615080662f1c84005c0ba410b000004800a6320580032080128f016a2480c40801f6700c33c80360803d2102ffa0806238144c00fc080af8b000454804c081515500263480260972800084080051b00660880040ed690075cbaa0080014,
  0x801c810050f48036752a1800f202c27c000a307aa0019408000131c1228810c779460001a15f2ec00460800aed24eca08018a0b51000c00800727048270802606cbcc006c0801fff0147bc80540808fb3004f34804e01fc78006a08002a506ff3c802a040ce0001808039290416d0802c080060707a8e880160965dc000cacb75c00e60800277006a48804677376c04d0054f9400d80802735049714820201e918001e08001f300f5c4803c08019ed0011dc805408020ff011e5c8006080222b05388080085790100034080215900c438801a08004cf00c814802a18b080002a30b864004c0805411018894800c196bcc00203a426c0022080023b03b02880202fe568009408004c71992f0802c080057700888880d202913400a80804c1b0009ec801c0800f7f0711fc80660800337030fc080c80802653005d7083520977ac0230183404006c,
  0x6f90a8006ed302f4000401a39400f0c13b9c00020800e5700a15080368f1764003603c8a80016599ff400a4080de6d000634804c08c551300009c825e08018c7030b10808c29d2180048080444b0013a8858c08006a3143190800808001df26c3c0804664d03400183cde540014ae227c000a0833f91000288801a713d4c00183df21c0010080025108003b90066e5003208009fd02d0a0802208069b50020f4800e080726700518080de3f997c00b20803ab7060c6080680800a9307f550801041b8f0004a73cd0c000a080fe41003678804201aa9c01b85b7a8c011206147000c6046f8c003e59e5b8000a019e6c00620800ce500253080c6080011502ae4484bc0800cbb36851c801208008bd080878804c03b190001402da580028080004720f08880300801ca30024d8804408001eb0a0a508066573e14001c0807ba10012fc8054,
  0x80085f018028801c080141b008460808a08013bb0a673480124d2b180048082b9ab000bb8802c08000c7ab830083125ad80400a2080913d0034b88010080a6250003d8800c0e4de000620809d9f00bb24809c3c3e2c001226b6c0000a0800c950104f4800c3adb2c00601bbdcc0102a25cd000a2084d82b00021c801204d4a800567ec7ac000a08005d50026b8811608071cb00028c849e03d0c0000a4088c400a4080ac150009d48004080009701a1b4807e138de00074080228500db28801c08000b51671c0804e05a1a4004423de9c004c09c7cbd00000c8008080143b1141dc804c0801d99007ee4801a08002f902eda880120801471003e8c801c08010bb074e8c80cc08008230024e480ec0808aa300240480d208025430006b8812a080009d13118480660824be100115880080388e800780802eeb00a748803408086b300d6b0807299f99c00240801ec1132414801202676000b4,
  0x807a2700033c8006080019108002b300a429001e02b884006e0801f9d002e308040279b70000609876c000e1530680010821ad80018861fd800600e89980080036e08000a080028d01140c817c0800dd30344d48250080090500abfc81fa0f6568005408088910006708028041e200026080115939cd04801c08097eb0001a480480ab1d4f00000c806e08001cd130250801c08012372d0d98802a08008e900a704800c031494002c0803bad003a4c800408565a300033c80021b2de8002e080c3d1000f3c807a25aac80226080850d000bac814c08006a112cf4c802e51457800082c8da80054022960002808000671e1b90801e08043e10210e4804e08286a500007880080812b57002cf8803c0800935027eb080160534e4027e03f71802c808097b7000618801e03429c005aa8aae8007288f80c001a83e37000360800455003f748028080037302cf94806e,
  0x8011470cc7188028ceede80018081bc730001f8806e083507700004c8082c11fb800260804d59001ec48012081a6b3000b18801c080280700ecd0801e148f1400560809fa3000638807e08011ab389bf480220802ce3033af8801e08021b5000ad484c4336b6c012a3dbcf001aa15e37c001402f7140010080c97d007d4c801a0819ff700032080360abebc00720800eb70013d08006095dc4003038891c00160813c15000af88038081b26b0000c88004080002b080028d06fe41001ecbd9cc00242d87b40048626a84006e100003b0800043042b91004232848c01b008002ab15717480520801cb7092a488060225138002a087a8c004408271570001e480520cffa8013808007270026b881e80800377010a1880e40801ac9009200835e0804e1701eec4803208004b100a460801c5b6038003206998c0028080862f0064a48002080052700c8f0802205f01c00b45d42cc0018,
  0x3828a8000608014bd0037bc800c525c9c000c0e1c5400200800107070bf480362dcdc00028080ca9d000150803c0226f80006054174003c1423d40080145aec00d26a7330002a0803551032f84814a04ad2802560802803000c0c801a01de580016247b9c012690b0d0001a04fa7403ca0800989c70a88806cacb9f0008c089169d0000888016080125306fb1c802c2c9074001c11eaac005a08190630001c8808a08000f1047b448020082e92b00055c803c1628b4005a08497ad00041880101aebd800020326a400340839c4002406dee4000e0800c41105cc88010080009739e238802a080022d0070bc803e01e0f8001256da9c009455919400a40cd8db7000004801608000650375488068080fa9d000128808408044bd0004108046034a1c00026675e00064080156b0f2e08806e1a0b9c0102,
  0x4b984400040f7f2c00326222700060089663d000050806408001190ad778800e178bd400541e4f04000c0800a9900413c801c020f04018c08008f9004f14830608009f7013ad080020800199080264808a0806fb5007bf8802808002dd0800377015fa9002c08004c7d9c4b0803408000fb099c48809235a764003c080741b00067c802a43e898001208adf40048080c3c70033d4803c0800d0101d0448012080254b04e3b8803a07859400060831e8b0002b8802c098b3000a6080223900849c800608000e3a131788020080158f00209880060800c5b004bbc80780801e8f06b58480b40837ce500041c80f012cb140160080b413003bc48002035410000c08009e3001c1880ba047e64003403f14400600856d0700024c835608001a51877b082a008010f11a6fb08022080320900330c801808370db00027c808001d36c00dc085b7b90001a4803608020470342a8802c01c7e0005e602754001e,
  0x1bedc8002e79a244000c0802ba300b70c8050708014001e0b7cc800360800665011234804c082522f00012c80bcb3515400ac08024f5014c1c8026080803f001918802a1188d4003602cbb8004c0801d5300fb408050433960003a03908400fe0249b0001629904c00620800bf5005840804e080036d0087dc801608002a10102a8808a0800061036ccc80720765000132080035537e204808002048c00062211100060029450032224fce4001a1911680040080127d0583c88002080bbcf0028cc8012069ad000e80c06600260080035f939be0826e01ec9c009208001cf0aee2080280800e59766830800c083cd910000d8801e325efc0002646e08006008001c908003d701614900587ce94800320803d7b00790c803c6d85fc00460b0460028e082fba500051c813208009710035a0805613fc9c003c418aec0060,
  0x672280018638d8800c408003fd008250803c08e2d8004e02109c003e362540000c0805cf900104880160842a6900036c800e1ba060004c23290800180e9418001e02ca6c001e0801d4b0083a08050080006708001d31ea70100ea0805a950064e4858e01e13000d808237c5000e60801208007510044cc805208003979b5a28800e08093550002b480a6238a70003c3775f8003608002bd03c0cc8036031f200048565b30002c08014a10422188012040db401baaf332000c2080051505fdbc800408240ad00039c806608005fb0669a88006082455d00012c804809d2e400060816d17001aa0808c052a48005e103fa4007e0856e07000150805408000bf0294d880020800eb100160c804e63492800be084a50900015c8150080083f10e41480240800137057a2c806e2e5cc8001e03cfac003c04c54c01e608000c708005d102da79017e08007730a60bc8302,
  0x80afcf00599c802a0805563010138803a0422ac008a0820b970001b080020844f1500017c80300810f3f00131c804006f72c001a0800f4d002038807c077d60000808d19c300005080540800ce3023b58800408069b30007e0801a0836e8f000224802e08001fd080027700e3d100980606a0012c03c428057608004090b3b3c8016080008908004bd02edd100060fe0f4002a0802d3b017d90802c080671f000688801c02574000f60866c6700005482580803a6702202c807208002ef7f6a40801a0802d4904a974800608052bb00040080101f4820000e2ae3bc0018080d4c500059c80341b45cc000e0800047070970806a080043f005c94804a0802b31008668807e74a87400160800f070e2c80808a0800e4b18e7b48152c0c818001e0801a05000e2c806008000b508002230527b5022c080199701ac3480aa0802a73000fa0830a029b5c00c00b2df4000c1dbd0400a80800c9560f57c816a0c4510007008056ad0317d08074,
  0xa8ac34001008011d7014eec80506f1954001c080042512ba3c803c080531d00813c80180bb2cc00260806a9100f028811a0800607014674801c0345e4004a6ff3580040321ac8000222a3440022491cd00018080021d10ce608006080384101cbfc803021daac004810df1c001a7f11b0009427b2380138089441500007880081b3bd8008808014bd11e3f8818e080025703d2dc80d05f21ac04b00635c4012c08000b5029ff480140ef63c001e0804b0d001ea080340801039001cc88014053290000ab391e4000c0801387001d948012ce54400056830804000a01b000003e08009f5065a0480360806209021068806c080041b1271c0802a560d3400cc0b878c00283022ec00960801d1b033b8883060801ae30cf81c80021b819802c2080582702d21c80801dd43c00f018a68401ea27a3500002,
  0x18dc7000040579d8000e4021ac0082069ee800261aac3400161e9ed0058a0802ff9001cfc80b2078108002408029d700c5108006dd7ffc0012081192300054080560395cc001e080370706ae98826808099490034f8806831c3e8001e080092b022c3c80120802eb10120b88028039f48000c08037a30005708038180000b75f800800412100800628732e4001616b3a8000e0807cdb00563c80100800b5704bf5480780801aab1e1d7c800608127130000f08078b1de6001400bebe000724ae93c0126080222b0010d0801803af0000583835b00036081dd2500062480080913459000034803c080975100019c8058b90f64003608002a1080031d00d4410006080009705de1c8018081f849000e3480a816cc7400501dde8c0028362304001208076df0005a080440800977016c1880108b48c8028a0800b9b8e7a1c80e408000e3080019918924501ec,
  0x8013812177dc803e08016eb031ee8801c08000ef1b1050800604c9a4003c0c9924013208021b50054d88036080985100e45487b2d37bb800040803277001890805c08000bf0800347016739000a0801c4f0204cc803c26af0c006e4170d0002a12d4bc0010081395d00090c800e11ca40001008006238cdc60802405cbc8003612eb2c000c0800a21015edc801208007cd3b337080202cbaf00030099aac70000108004667848000c0347700078080078d0b6400801408035c3013fa8803c02c620010808ed04d000070802808045e300390080b67ed81c003a080883d0002a0811003890001840803aa9000cd8815e0813b1100029c808e09a92000ea634e24022e782c7001e88c456000b21e8904002aa43238001208009fd2b5894802c1e437c0048085600f00032c806c6f76b4001e02cf68006008067e50049d880160b96f40086,
  0x57930800ac0800f5b07a2b080bc5bb6c802b604587c00080800185064dfc80d008033a300531c8020080044f16d9ec80040eadec01a00802d0700652c8064080065500a9ec8062081867900017880340800cb9005460803e0405ac008e27bcb8009008c0a1900001880380803ec501463881bc080035f0056c081bc08431ff0000f8800c080157d001030800a05e7dc009c08002d708a7148020484bf4001005ac0c00ea080229d000930833e6b7154011a080065b1b3d0080280806f170005d0802636440c000a1a5d70003e73082c0090259bc4000403cbc4002a080023b0ed0188024080222105b3b08002080134507d3e4801c0318e400140808b57000d34806604a9e0001c080006b065b08805408000c1590a00805404e168001a08006df0023fc800a04d430004e03651c004e080236300d728802a080259f00b82c8012080298f095e20809008188a7000cc080ae,
  0x8000ad089238803e2485e400ca4a3988002408018ad00951080fc0802f6f0049688038080701f000608800a08001cd15f12c800e185a2800300800bcb333bc8810e08016af0df3cc81ae043da0000c8491c8000808002655be668800c0800d2d0f6f20801e0c8dedf000004800c01a084001c1bd9bc003802c8c4004806facc0052051570005008014210036708034080010d0276188224080136d029060821a63e6c4004a0e0dc8015a080109101163480f20808bf7009140807e19c56400280801b2501812c801e0825b130000a8800e08000430563fc801208002a1054ad8802a0e78bc00461300f8000208032b30038e4800ac44580001e080c51b000144808628ef58002203507c004201d49000f208008bf0b29e480ca0800de506d278808409ab9000320804e1901b21480120610780042311cec002e77455800c6d4361c001a,
  0x4bdc8000e08037a3004b3480360803c97001ff08010080910002a05939400320800059038d3880c604e9f4005a74fc18012c08002231dd3e08082080004fb5017c820c74c80c012a0801b31000a50830608005db00cc6c806e5e403800ee08026810f357c80120800d551e4b7880a89b0b380038024808003608016c3140df4801e091d40d000020802a080189d00f5b4801c08004455033ac80500b8ed2d00000480b802ce4400f226ad60000a0801b2f0820a4808a08001cf900cd880060802ac501f4ac809808008a5002abc80cc02046400ba710ed000ca1096bc008440b7d4001a08038c50006e080ee0a31dc00021d1140004e0805f77005bdc80ac080064700dee4804a13eec800121ef4e4010c0f3804045e08665d1000040813c03dcc8002c083054b00007080460800665004bcc804208002812cd7e0802608007e1001ce48046080007f08004eb0484990030,
  0x80aa71007a94800802855c000c093e2c007816b034010c0805f270069cc83680800377080060700b57d004885796c000c0807ce5005554803c088a293000134801e08002f901230880120800d4f020d7c80d0021b4c00b4082dcef00021c80180800e751b7944804e080b49d000de080080814c7500325080540835bf3000188800608003cb12b0ec804e08000710ca3c0807c08031430019388048080063d0094f880441c9cf0000c080019108001cf0be289001c0832b2d00066080a80800e3b0400b08072080c23f00876c833c0802f75000ccc80b40a6a64001a230d08018c080358d011f008004080064d4f9398807e0406bc032a083634d00019880c2417e6c001e081da950009f8801804f4d8001c080048173c080802c0801273250ef8800608001f7012c14804e0210800006d95fc400ae03d8c80006082538b0003dc804e081a26f0000d080480800cc70594e0800602e054000a08001a502ea4080181454d0003c,
  0x9c7db0003c0a567f3000008801608000fb08001a501188d00a808f93402a0250fbc00ea288078001808006bb002208806e4e1c1c00060800cb92b65d0804e080048b1576dc80240f1c9c0022081a1d3000d6880320c9a94004e55bf68001c1ceab0007a084e3e3000154808a026918003608005d1054c34803a08000f16e6568814401dbe00044080587b002b8884180406c800680375e8003608725d70000948054378614000c080033508007370057d5002808127d3001ca4801416c3fc023e0f295800e00817b4f0009f8800a4ae9ec005057219400166158b80042180000782709480f80801c2d006bec803c080424302c38c8052080289f00322880c6080095f0034d4800608bb9000505e4470004e089374004208001f30099d0804c0825c430006a880060868bc005c0801ee3000f5c80cab3af00034e30a50c001208002770303c08066,
  0x73700003409af39300001880260801db3019dcc800608004a3094cc08034080007f033e288002080371b029e1c806470ba7404f80792cc008a0807b37017aa8844a0803bb900ffb4803208062d5000f5080120814a970002d480724ca3f8000a25d2d4004408006d3a39a6c800ca325cc003a08000d301ffe08020080745d000220806c0c1408000a38f52c000808024af03aa2c800610e7b8001e081ad19000994804c08002c51e7d6480140e932c002a0821035000f58806401e18001200800b5d01a040806607e4bc026ac134a00014080035fb59708806c080033b0339208042ac3534018017c8b4000a0c5f88000cc2c8b0001401fa1800361cba0c016e5dcc80006408000df0b2908800208002935995cc805a080017b00b8008082081ffe100008482780800b470d7be480640bb6a4020608002e755e06880580241f80030080028d9a3338808c,
  0x8e80c012208095270001e880767636bc00180800b2d005c34801217e818000c08004fd00baf080080693400010083820002408004690099a8800e081cc5b0000bc8028082258b00042c801a080006706210880586865380564080d0850024c080b61cc5a4005e080607901657880fc08053e90010e0801456c13800520550bc0026355b88007232e25c00040800d3d00b6348066022fb0003608000df3610bc8014468bd4006a8685a8003e088c4ef000044806608006b98c356080904ff280002824bd30007a02644401600804c570217d48092080cbff0005a880de24acac01800800eb913104482d037fcf4009408041e700fc9c8008080032905c65c80460800a85b8a17880bc080042503364080485ba270005248ac4400020800bcf007cb8808208022630006b4807802924400960802149000a98807e080002b3bdef4806608009f57bf4e08050,
  0x81c8680034080026b272ca080620a6c24000608001672ad0d0805e9e360400023e6c9000580862ecf00006080380929d97000010800a4267d4000208f81ef00002880d00800e9b0287b8800c080062f002b20800c02e578004808003470620b883d4104630016c02e2d8000e0800cb9008b0c80485f67c4000408029470009b4801e080235300bc88806608010f100fb7c80a2081e4e5000c48801a2897bc001e476f68002204b0fc0012939ae0002008009d9663620804208076df00036480acbefe2400e612e3c801904ae27801f408002a101dab08070080094301b270805004e9b0002a4be17c01720813c910001c880441f77b000c40801eef001458800e080ceed001634800a08e55af000018803801fc180040080b9f90085f881f42307e001020800e5d1697fc8018080044501d734803c080804b000be4800a25e7e00044080015d0580888136,
  0xb88150001a1fa884001c080136d0022a4806e08014e7005048805808000f1051e28801ea6c3a400185f66f4003210000ad02c27880240801bbf043580801c08007b52b3d5880148f882000040805213002958805a1ecf3c006267142000a00804e3d00e2e0811c0890c4d000088822c080016f05a2d0818e080dd87001a7480f6240778001c3ab3900002080046916d27c80461a2b0000ae0364a400de08005f30bdd0882ac0800a75003c908050019f100022d5ab84005c08094670019dc8012080bfcf008530802a2a1a0c0054919bbc000a0800161895a4080b00800f67007760802208003fb07b12c803083dd8c008a0805047002d78802615e4bc00f008000df011af4810008005b3404e8c80f83111d40066080b005006640806a07a3dc00660800419004da0802408007611b83588138080067912e7d8808c730a50003c08d428030409147870000308104,
  0x3004c01a208008510060d881a004956800166c8e8c00540800f4d003b648050dd50840010051324000c7e669c00500800cf700a9fc800a05ce9800267761a4010215242800e82e18c8020c383390004ec4d99c00e2134310024008012b919f0b080ce080024b030b9c8126080089b00c398806a083c4df00003c804e2b684800480838209000078800208033ad002a048048087ffff00002c807e0801fe704e63880700801541006cd8805001c0b800e208019490129fc81a0080dc8500016c80580803bad028434804208004ff2cdf008006080d4ab00045c8026020318001c080064708d630800808013f3031760801608088ed00846c80361af178008601c3fc004c08006bbb3978481b2026540020e02c5d401d00800097080025103f4850078080013708003d103a605003c11ad5400460807d4d00edf08066080016705015480140804d1b00579483245705540022,
  0x22f4c006407a81400141c1ac4007c62646c001a0804bcb005e10804808039910337408028080008308002510521d1022208009e3047b7481da1291680002095d64001208007e102f2d0801603c3e40056082d20b000118805e0948e4007223cc2800e60d7bb4006a01aef803240801b410015f080d8080269f00c3c080863a2bec0096080c0d30018b880f008005951c34f8800c0c3eb0000a08041ab0426e48014080036d018c2c801e04b578001e0800679007f1c8046b1e3100036089ea550000e48006117c180002080316d00068c812a081c5e9000780800808e19730000108054080026b0236088066080033b05ce4c803c4790cc008a0826a5f000a908226080b3a5000b64803208018670223c0808a0803cd1003494804608005a701ad6080fe08974db00001c8022080eb39002a6080ba592c2c00080807e010007dc805210f57802900801a2300b8d880120806bef000c748024,
  0x80059310641080c8084986100004080100801669047e20801a036394005e0800cb500db308018055e00003e34bf5c001833346c001e08004450800655003839005e08024f50144e4802018a89400042219f400bc08089d10007848006080746b00029080460800a9900548481940805d5b0012ec813e06cca0018005da600198028f10000c1631a8002e0807a6900a08c80080803ab70007fc80225c16480026080281303f76480520804ad5001ae8800c3065a000060553d4009608005cf00c82880300802345009bb8820c0285b0012408082d50005888042080010d0218f4808a08005097d643080548df3a80044080003d049a20800cd3ae4800820f47ac016460f64c00d608031a905859082ae0d03ac002a080ba250087a080f408391c300004880384554e800a0080a0df000708804a4825dc00040810b890000e48006c08ca000140814c650001d88006,
  0x662ac00246e3c64002a1fc8d8005a080033d08f574809608026690007c8801e0babdc001e086a90001208078d90041dc801e0800e7d02b2f08068074a2000100800e4b002d0080e60419ec03f601b90803f008000c5013ef880160801181003c6c803208034ff000bd8802e081e77f000dd480140800a672a5a1c801201b3b0004cd124b80024080004708002b3127d710020dce9d00010080671f00027080060b9b440038080353b002864803a2e14000078080040700a950809228efdc005a01d008001c1107000008ba0590001c14b1b80018082968004eb46d74003c01ea8c005a390e40004e08000c7015f6c806008026150049a480c65197c8033c20fee002c60213f4003a0800a9f03c8a0803c08075b501972881080801a2d013ab880560800265080037100b54d004c36d6bc000e15162800540809f2f0011508100,
  0x998fbf00000c8062326608009608010910ab644804620d3c0008a569484059a5c209802c608b36d500005c802e08006a3002f7080147e73e80082080033503c1d4800e0800d3d00342880121dd5e4002208028d50e9460804a0800025061354800c08446e900008c80040802e2d00054c8036449640002411d13800143b35f000280800d791dfb80801a0804ee9010dec8022080138100109880924919d4001618a908007e52e1d40014080c0650017a480060848e7d000478809608029bf0013ac80360801a03188470801008035510296108032427184005a0800fd9011d58821c083e785000080866c080c7730016d88084037d20000a0998040002d5ac180046080109d000e348044084448900008c801208003010060508028080022d03960080020801ba704b79480ae0801763009be0801008031ff062e80801206d314003c080052f08005d5002ed500840809a6100b52c806805173c0064,
  0x6f78400dc0cafbc000c08071d101cc5c80501ba0cc003c01e38c000c08a88c01982fcb04035208001c10243a8805c0802665020f5083c60800449305a348076336ee80056081b685000ac4807cb4b424004214f670001a0d1d940016081196f000210800606537c002a738b1000cc08005930032b8801a080963d00a3fc8030429d4c0004025ee400ba0686e80072024eac0030080006d08000a702f81500da04d11001446b1f2800061f172c004608027950326d080f607086c0134080067f0394e483a0080074f0070bc8008080364f0004348048080a4c5003b9c80580800a67089c9480b00705040004036fe4009056e23c001a080636d0002508018422ce0001e23e8d400640803d3f00096c801408052810024748064096710700000c80120ce29800447e1c00000c2372380004041a600012,
  0xaf3a4009808000fb0419a4811294b798017c0a0940018c0808c99002f98821c084c5000040801e07039b58803cace6f0003633aa94004e081c4a5001158803ea6169c001608001a3163440801e31713c0006080274d0008e880260800eb149a6d48006080f791000c20802e2a62dc00b6080010100e548800a080444b040bfc8032b9e660009c08004075d51c8816008152f300043881260803095000a5c80305994240008080151102231c81ea080997d00430880c008002870db8e8801a0800989001a44808e0815c130016f8813e0a764c010ecc99f00228081075d0005a080862419dc001e0800293080050b008339001805405800400803833001f38804e080023b059b8c801406697c002a080007f3b2370807608027c10017ac800808016a90049e480062d3038002408002cf01b940805404433800127179bc002eca5678000209680c003a080109316c3208002,
  0x8036d1004ce080140801d75018da8809602722c00522d3708001a0802975024fc48006079238000a04398c009008003297b0a74805608021b3001c788010475e78000cc47f100024277a5800860802af1006c7c80280800e2f00330c802611242000a804a2100064080288100268880d247d14403920874400016080015d065bd483ec55ff6c015424f38400180c1ac4004e0803a79002b9880620801da7002b4c801608591cb00007880320803e65021a0c80121d25d000180a29a000524d58cc0008080277f0017a480829d22e800080547b8000a719e2c0014080051b00341c807c08f7b2b000024804e0802b8d081f1882601f394801e408052c70099008036080025f0b5584805608015412f8268800a08ada0d000054800e0800be90013e88034080026913da3080140801aff005938800a2aecac0014030b74003408010b1043884803c,
  0x800d8b001a008024563d0800fcbd8d400052080980500da1c801216be28003032fa78000208155d7001a24801c08020a1000b7c800c09c03c001a083b6030002908022081217500017480b4053e5c000c4d643c01d638e06000a021e2e0025408001bb1ac9088058034ae80056080edfb0002ec80d8179e5400a02c1654001208005fb128958808c2476f0016c080bc23002bf8817c0808945000920802a08003e50a28fc801e08048ef0008b0804ca437d8006c49d760000cbec3c8000802bda8000608011d703632c806402163c003c0a05fd300000c802c4cbaf4003c02113c00a201dfd800760fd04400240a08bfd00000c8012069a8000122fb41c007208028db000af880bc0362000024080283d00d8288268739158006208002092177a482fa0800e5d248b308076080334700084c801a0800edb00419081d8,
  0x80332b01cc08805a18777c00060804f07000318801e0800bcb3527ac803e0802c77000820801c0800ad90041e8803c085803d000090807a0816fff00026c80d608027af008970800e30305c001e080067f0242188048047b5800dc08025ab01e87081920800d3d01fadc83620883ad3000068822c080335f00501080903af530005401be880002087a7e300007c8096211ac8006a0806c29007fbc80d4027214000c62f86c001eb89c58002208011a7080ab48042d03f20005a080028d8c2f2c80120800649484db8801e080092b54420c801a07e788003c2481e00018082694d0008b0801e084490500012480940800d0f0c858c8012080002b08004270add490074080e80f006580804202204c003a08012b900dc988038080470f00612880540801fbb000b30816208001c101c0b480c015b3cc02b6556bc002040a97e802d8083464b0001e8804cd1d0f0000e08023f3000af48012080065b0666708018,
  0x226d10000e080422f000a6c806a080065b043920801409840800181aa058002809873b700001882d609785d7000024807e0800b1103fcf080260adaec00220808ed300900080bc0801ab1032a2880309360f800b408406310001c0805a300e24007808000fb0800511019f85008208006fb0b0418811a080007167bbdc8158080187d1b064c811476ed640004080015108001f303f83500120a79a00008080103d1e253080a20cb68c0012100004f482128805408012790280c08076118cd4004e11eba8000804aff8002ab6fabc003a08003d10368a080862e60fc013838131c003a0802d890021f0812098c1f0003e80196400b206f0900242030c7c019c090fa1500003c80680800f59010394801c0264fc009c0809469005b5c800c052b840032037ca8009408010e7006e108018080013d00be80802611d9ec003608057a900ffe8804208aebc0016,
  0xa1f04c003c099227b00000c8002c3d1c001260802ff900550481560b0798008a08002a50275d480700813f250000b480e0064da4058012f33c000c4fdafc000e03a9a00016a4def400509a3fe4000495cf64000802c5b4000c0d8e2c0010210f8400720800ed5008e20806e5f0f54001e0800115070598804c08012d1000ff0804a3f43c400a6080092b004830808c08027d10142a881c202c36c00582d9c9c003808023ad0006ec812a272c4000b008003c79803e0801058fec0001808006110431d0800c08099af0003488036039804001a0800c950bb8c882161489cc0196080028d00780080200939ed7000040806008006830d270082340e61f8010c080005309858080120807039001494801e085088b000060800c080026515169880680805a2f00ce08802408708b5000190809008015bb024110821a082578f00015c800c127464005a,
  0xc9828100000480646d359c00420800d3d08d6188072080636d00780c804eba8088001eacfb0c00e60815b41000820806c5cc2d800220800107020e1480080801025081c7c801cb495340006088813b000030800e0a5304000a4692c0003c0801af30008b8800e080408700d294801c0803a2b0003fc80840801ca300252c803208127b70021f880de0808d5f00965c80c408002ef024c0c80c60804ed70010f8805c056680000405356800789a3ed8002c26b09000d626318401d4c1d43c03cc080098901083c80d40924e5300004480a850cf3c007608026150401a0801805fa90002681a49c00120802a13012d408076026cf400201205840048080015d5721c48030a169cc003a08016750051f0802031bb9000b4021278004808eec8001c080024b25ddc080b408000710ed468800201e7c400460c18a800f008001670154088096,
  0x8001b126ac848080512cbc0088080023909c33c802a0a8318005c0807c310015d0814a10339c001c0800827005064806608030d7000d68800808001b10a6ce8808a0826b2b000094803c081807d00190c804202f1f8002e0db54c00d208005bf00b47881620846abd0000e4800e0802e3903a05885e009dc68000804c1a80022024d5c003208005092acf40802406efc8001c0336c0000208083d50083cc809a0800f5b3cd6c880180800443006b88807805275800e6080059900b7c4803c08000a3080035b04567d000a39135000b603aa5c00b8080010d0800185013105001e01dd18002c08023590009e080343411d8001213b3cc00180800fd10020dc8024ac596c005a080055d0046f8801e080002508000430b2d95000e08005ab052630801208034e102923480160800e6b0057c0801a1cb544004c081d84b0004bc804e08032290159a881460801ad5004d5482640802db500503c81fe0803c35008bd8802a,
  0x6d2eac0038bf7bcc000a0801e0102953880381c0388006c8a68c000120446ec000a08017bf1c44188012080011904f5cc80063a1b08001a0801655000a64805403e41400b40714a400602a2d1c01269118b8010e09b36c500001c803602ca80027a080044f02496c844008016e1006cac801c28c62c003208001bb29eab0800c08000e9080010d08f049000a20169c000c0f16a400240800db700942c800c0835099000744800e08019b1001d908010d827f0000e98978c00224ebc70002c067c88001c0800061080015d0320a1008408001d3080020b05035900b40801d7b04887080da08001674ed7fc81de080f2930039c0803608014b7000c0c802a0800233231f00800e034bbc00247de124000a0800c9d0b42b8810804ea08026c0802225017ba0804c45db18002408000a30279c080020c9284b0000048076d91bb000360816f2d00054c8024080650b00111c8018,
  0x63a0800200837e250002a880e80809c670003a880a804cc980116080166d1df6448250080033b01a5a482160810edd0009f0806e23938c00060801087004c18800c08001cd4603d080a2083aeb900022c802e08001bb1e28508020080758b008a50806c08095b1000488800c04f220000c1e3f38001c1dfdf00002080095f070ad48010080aceb005f64802a080238f00e928804e088444b00003c8050080085904b9ec80a02a5724030e4e10c0001008000491114e0801a080013303061c801232f218000a100002ba645a480060bc148002c544cd0001c346548003008530800380800955003b08800a02235c06720a31d0002c0819a3f000ba8800665ceb4009a0903285000018802c08000df0e17a0800c0a4e23300000880040afa40003808017f3003730801e867184000602244800342ae2e00026069424003c3d1d1400661ba6100082,
  0x9b784004a080026909fc2082be05b3dc0472276e400020080008385a800801c081fe4f0000a880060d75bc002401cfa4001a04bdc000120e4794007008008cb0b9d0c80a40800c310136fc80460800c07002628800608008050e6ab4800c05af8400c6080006b267168803008108c7000108805c0810b130024e08022408f9c00080803afd036b44804e0800125080015d01a2710048085721d0000e080b454f2d8017a0817f51001414822803218c04380800a1f34495480820f8a00001e080a97f001134800608000a308000d320f4a901920800aa90f80ac8018082b2010001bc801e0800b11119d78800e0800c6d0f0e2c800c0de2ec00a00f96b4004e0857a5b000048803c08001a30567608014080060d0028a8803c0803469009700803c089b9c300003880060800595005314801208395d700012880940819c1b0022b0806e29cf0c002802b5fc003603133800861a798c006a07df5801f8,
  0x8021490e2b2880460800a1f0518dc80020802c09016f58803003776800660800aab4e5444803408c544010e080062b00b86881f4382360005808019330013b0800c160a88002a01e39c002c0800dff2362c4801e0803d030006d080340812667001518802c0803f5f0012d0804208004a306520c8034a5d17c00140848e5300025c800c1f59ec00060800053065518803608008a5251b1c8042091caa9000028805a01c82c0064023eec008a081a3b9001878808c0745600112080013d0160d480c629c7f0035c0319e802f2400df4001a5a51e0000408073850063788006080b4950006cc803206222800183dc9280036081f18d0002a480ac08009490035ac800e1188b8005e0818bcb0002c4800e6a72c0005801ca700020c4f690005808001e7051ae08030277bc0003602fc3400ec400814001e08002333338c0800c0800685002788803a,
  0x800a391129688108080a6c1001a58800e5285540084080184d04fb7c801c0804f810007a4803c081396700039c801e0800dff607a2880a207875c000e141de80682033084008c09240bb00004480a801b494001e072b20001e0802867003c7c805807ec8400360aff0800b006a47800643d22a0000c8e2f180032080340100c3ec80300800199080022300f605008208004630034808014021778000c0281c000309e43a0009008018490055c0802e08008f5002bd4808a08031f702ff7080180800e75043e608056084da310000c480528227b0000e0c09297000004804e0802ccb000928801c1fde200030060d800020080062f004c40800408008db00382880304372c80038080292100f728806a08009fd004c1480180801877000954809808535e500008c804608000ad0bb3c8801408000a30800137024b8101120800529080059f004dc50042080f941000618810e08028db000b7c81620801a2f0023588338,
  0xc34d300016085b29100006c80780806cc700429c83f2542870039009d5100006082c6810000dc8016080013901765880781416480024224c4001400800c3108b5408042b41114001c080091d1a26148044080008908000bf121c55002a0806f8f012de8805257d9d40018080551b00054c80320efb9000ea297524000a0800e0904711880120217140048082625d00006c800c0c1cbc0074080006b080009d0b95b5001c0ed75c001410288c0052080072705451081e801c40001da01dd34001c2106240408950a6c005a080cee7002070801a08126d7000214803408073e500146480146189ec003c08022e1006a0480340428dc002608001cf08002e7037461001207dfec00fa0805071034608800c0b31f000fe0b410c0012207c5000a808001c1080043f0085c100720813c8700014c80eed27b00004208001b104017c805c0a0d6370000148012b66120004c,
  0x80753d019f6880120800c730041ac807e08001c1016d58802c5a1e200006059c0c00ca08000255b6800817c08007c919958880ac08005c9144b708042084575d0000848276080c5c30009c08032866b3c005a080733d003e388054080e0d500418080427e864400884b6774003c085f1400080803661035ddc801e04f5b800061568fc000a080154102365880060800fb50471b48008080076114f3a4802a0882f800e45760d000dc6d1fe8001a0cb874d000004818a087ed00140234b9003160800df305f40c801a08005b31c10f0800c0811aef0021e880b225ba14001e0804c1b0067c88066080118115165c818608000a3021a20809e05569c00402c2344003c6d694400b6080040700844080240810811002828805e310a34003601e750001a22826c006c0800e3b1f2c0480ba080074b003ad0804208020ff0063f4802e0800ce50011d0803c0809d5b0019c88014,
  0x8018fd0189c0803008b1aa5000060801a34accc0006080010d026a2080040848ba50000a880722c86a40024066fb4017607c48001085305d000fa08019db00108c80b019abb4004c080273501335c80183d8bac00f60474a801088cc17800688b47080016080028d005c64801a080aefd000de88018080035f31f6b880780810573000298805e05103c00f008004a9a3e0cc8200029eb400d00609e40002080f30b000488803a08003ad059cdc802c0801529001e2c80160800d2d0896d08032080003508000df49247d005a0d3b88002e0801ab103f44481340811905001a2481d21912500248080059f4169c0802208026cb00800480260804c55002d50802a037364005808016bd15fb1c80080803509000de48018080e35f0003a480c66b8d2000280801145000e1080123b3e44005a08000e31ca11880c20800107080018504ef9500a80804efb0041b4832e950898004e08001cf046284802a,
  0x8006a3020204810059c5bc02b86e715c00141b15ac002a0800a971cc7688048087728007c07164000561a1424022203fd900004080166f000b588024080002f08006fd067981006808002a5015fd0803a0827b6f000bdc804253746800aa081bc91000164807e08017952a0a28804208009350047a480a008003e500e6648008080b8750007c480460788b8001408cb521000020805a0802ec1000db480460800dc70182a0815808149a50000d0804606c32400d2082748b000cc0800608000c5090b04804a09883270000208052080a60d000444801808001510f717c8138100000546143c803e08d8ffb00002080de0802a1300914c830a0803ae50053d0801a0c55c99000004805e08061cd0099608164080276d007c2880ae7393b4003a0800335a4fbc8804408000c7861580800601c15c0004404d0c00ec08012df0048a4802eb9d228006202f63c021608640e70000588084080152b16604080f40800139019bd8800c,
  0x80352d00bf288030254598002a06eb14000e080023b00bed880060801697001124800a08060bf016bd8803c0895c410000308096080f86f0002ac8024080a4b90004ec809608011590e9d9080300800067080026b13d5b1002016265000040805b2b01ce1880c80800427008df88072080595d004fcc806a0803f9100b580800601bf6c005001bcc4001e08037f300b6a8808405fb30004c0ecad8011004c928014e0800119016af481da08059e301630881a6912314035e08007617d2980804e02b76400020809fc100026080420747f4000c08aeed500008c81ce0800b1500b7f8802e02c4cc000c08032cb004ac48036080047f04a9b88006a9da6c002005d71c008408000fb02985480040804e530105fc80c808000ad0800133016655001e0801a3500eea080ae080179f0021bc803a7642b0000802cbc001629d4204019608a8c95000030800c0800ec3006108800c02f6a0006c080da0f00061881ca,
  0x804625016bc08078080cf550020d081860ecbbc01380800d213bb6bc80020c5330001e0800d8b0872d480940e5374003808256bd0000c4801837c4fc005a080665b0189c8807008002e701324882a208123df0002b4840c0809c4d0035dc807e08047b10054608026080045d0337b4803640bec800100438d80018081916b00226880080801091212c0880406a0cf800241f3b00002016f340013e09b83cb000014807c08131a10006fc80140800ae71d353c804ebe2c980102080a10500beb4804e0804bb500030880a00457f80018080d8bf00283880140816165000130804c08003cb09712880247fc53000120800727003a74801a040d1800280c6af80002080686300c224803614f09800280801e49089f2880cc5c4ed000c009b73000e003479005940808f8d00432881aa020dac0016417be80018030348005a63de24008a058d70000c,
  0x8164ad000b8c801e080ff8b001df88018a42fe80016080025f1629fc8078080004907af94809853b6c4010602a510010a08022870ea77c81d83f711c001ac2a2a8004c01f140044a04a10c000c08019930080c480500800d5500abdc803608008230f5e2880280803daf00d39880360816d7b00024c800c08005570075fc800803e66c002e03ded800740a3ae000540801a2100e1888022aec00c0008080390100b7348012080003b07c1c0805208080c9000a8c800807d1d400ae11605003f431ffc8001a098ef4002a4e2bc000760817f8300111c804802ab1c003808017b3001814802a0802dc5000c80834070ef000164029f380096b4bb040052082283b000ca8806e5882d4001608011a505bf208012136cbc007a0801997002158801608030a301266c802608002bd359330801c0800047080006d123019001208037750009b481040808d0b0114ec8016,
  0x38cf6800fc0b0540016c08001a50163388054080307900fcc0801803bcd0006204f9ac00221964e80014195fe00010080045d00834080660801aab09ea6c80488c42c400e40802c81035904803e082060f0006a080040801d530358088020080149f33b198806608148df0000c4805a07e3f8000c0f8740004e0800ed504c22c80c6261038022e0825bc01260754d00156a4cd7c000a08001f38c7e708042080194501ed5c80680f49f4018408012970028bc821808220af0000748064080120d007884802a08014b1018948804e01d1fc000c081909f0006cc801809015c00420800053080013d046e61008049bee00018080009d047b90803c01ad98002808002693c9888834408000591b68208006862064000a08b2000006d15fec00c204c8d0001008011830086108044080becf00212880c008000b308002650246f901a808dafb900001880240800ce3006630800e,
  0x814413000cf0806008002510141f0821c0800cbb01bb288078034398011a0818ba7001d4c801401fc8400120ce638005469a2e0010c08041b7001f6880aa085c13b00026c816c0800ad983265c829055a12c000a080101f001d88802008017a50176f8808e23f8ec0014a6be5c003a05e41000443a707800be08008e90094d48078043fbc005008020ab00526c802a027728001e0805527001a14802a080102109fec8803c08000e909d880813e4b4abc002a0819085000c10800401ec48001e7991dc000cacf0bc015c080325900246c813a174c08000c06c5900046080013300e82c805a0800443009e10804208004cf0857dc80201a0f6c00ba21a46800340800fa10033908020b674d000e213bbac05363472c00024080003d248918800a08020ed00171c807208016c30e4a80804448bcc80078ba7c780096080042d00ba7c8012,
  0x2574cc003808cfba500001c80460801a890203d0801e14f04c005c048ae400840831d810000ac804803bfd4001808008bf008f2c80360822855000bf880060d9fc40016080006508003050cbbb100988b56200010080006d0276c08066080007fb4567c801279b690003608000e905c0348080c6a354005e080401b001b18852e0800a57180bdc803c07b804002608547ff000128802408175f3000740805a0803c430008ec802e08000f108001010991b101520800bcb037c54c00a080051b5f515881ee03eb240024987914005a0800b150a1120804204639c00a00802a6d000abc803603d170002c0a7f5890000088028080141b00460880c0080128f00145880aa9e8c54002e08001150227b880680802a89025948801c0800011080009dd0521100060801181006e7c805c3b3f4400121c10a800285d9c48001a05935c004c0800af10bf874800208004bd07b388805a080065570469c80b420275c00be,
  0x8788a10001088026080184d00203c804e5fa05000280f456000445c0bd8003c08006d3254ce0802e0800d69012eac8008080ae4f00043c80165efb48007408003d7007b20c01e0800dc700157c801e080011500fa78802808006b927e0e88066107db400780800eef00a434800822ccfc0028174684050444211c02520810bd700279080500ae890029408018350445b8806001c8f8001c080077302b3b080920801ff300368c80060800bb718a5e0801c0818d570006a880380433b8002808000e90257e8803e08005b3055dfc803c08ef5cf00001480121cd87000160388ec0026048bf80046080440904d55c8018082de6b0000848002080d3fd00270880100800bcb01a0b880d208030950004ec800c84474c0008055b7c00120a484a900000880160800f670052bc80848fb20c00c8080238f06d5ac80700800a630280d480d208004c1736080842e0805a95000c148274080146b17481c8168,
  0x80087100950481260dc998004407814001440c2878002808137e7000108801a08025e100085c8018082fd1d00025c802e080006d085ae88032815f9c00303f90c40090059c8401aa080009d08ae5080848c403800645c0b200036080016f08004b1024c3d00ae083069d00091880542a1ef000080465a000e808001eb027db081b82c3f6003e40800c6d0052188028062dd80084080026b1be7c0802c19a4c80010072a3800203b2f58003408082150056a0801a0800fd95aab7c80160803f0b0015c0809817aeb0013c080083f028758802c080366b0437c080040800107080017b1004b90048087396d000078804e08ac6c00380802f0900a4d4800a350988000e0810f33000afc80341f386c005c200000790a70c80460732c0040221396c03b6081942f0000d0805e67404c002a08132a10027c0806e0802f7d000f048024080703300ca94800a08001b7031d588018,
  0x9d887c001405243c008808075a7015c0c807808002dd00819c80140800f2902ab8480ae0804ecd0039e880b80800e59001ae883a824328802947c41c0005aa123d4003c587094009e0813dbf0002d8802e68d984000208043af0099e8808296524400140800f593d86648120913384005a05799800480fda98001c0800047080015b11bd110002080013d01363c8030082f9350001948046080065500fde0800e101cd400068de138000a07760400383c87ec00220f26d000b6080062b004b64800c0c68a150000048024084153100046c80160801e2b001f6880080800517003f38802e080061f3f02c48038bfde0c001e08010f102c1a0817e081732d0006b480140802db30006dc812a08001f728999883c008048590003488054029580004a0802d65021e5480b43371e4000c080051b00664480d038606400380800355007dfc80ae077f000018080004919bc50811e,
  0x801fe7004cec802008095b700076c80be38be18004408000c50b48e0802408014b10e71288078094691b000038826a768944003a080472f0212a0802a0801c3300c7bc800c7196f400c6080353b0004f8806e08174a90027348016080033707cb608038062c5000480545e0007613482c000e0bfd68007c08001eb01e720801e08004c102390481b261e140004608007cd00fe348042080020bd36e308006023b8c00ba0456f000620801307000bbc8366087a60002a0e518c00461a52c0000808152d700301080162954640002080024b306400800ad6de14002408004a93f0fcc8024b1f924001e13eba000181545300084086bcad000078801e0805d1300c7ec803e12989000460a6a19d00000c807408004eb006d6c805e0808621008d008006155f1c00420800125018b1080380800685004600802201b99c006ca003bc0002393b600046,
  0xab9c8002a080018d5b0924800a124b00007a0837f2500028c801e02831002d6058ebc021c88859c00ca080335f003438801e1953cc0066896970000e49cc5400fa0212400038027bb000100800b8908c370800c08008bf00685880202008e80088080085d0116e880f00800925423948805c0800c5b120290804c08000df34d628837208000971e1af4811a4e45000002554594003c02ae8400180802b690b308c8006094a18001e3e50ac004c3297cc0008090f14007c088529d000024801a036568001e110b94000605ba50004208302c00ac35a41400c0270ef402a60800eb100109880665ceca4001408065ad0035cc802408002c524bc74801c097c39f00000c815e08041e7000808817e080408701f11c800e038000000602694400540c45fd5000004809a0801741091428801a02ca640220,
  0x6e8fc0018198eb40028031734008a373c680020de1be8003a05ce8c006001f9a4005a796770000c08005950503e8800208023dd023194801c05139c0032c62d98000a08004070099fc802c0800a7f0027ac81720893cd100004880260b81cc0042070ad800be200000d11ae3481265f29b00116080bb1f00175c80ac48cabc000cdceb34040e08006f10786d88014080037300c4f0801ebdac0c003c08021e5006614801e07e34000c4b5d23800d2020a3c001a0803e8701e5e0801c08010f1040818806c0800611638a308014b278e8000a0807271000a8c800c0803fcd00063c8002055b38003a0800d8503e1cc80ec9f12c400366dab40002a08013eb001394805a08443390000e880dc080a4d5007b0081bc08017f50b2ba88020080094f566e18800cb8d950002a080263f000de480ae080496d00b4808006080d3b10001c48006,
  0x1b4d44004808bcbc700008c80760800f4f00b370802408001c9015498802c173c300282665fe400f00801bc500878c8040097f8c02a21be3a8020408006f10148608004080022327af68802a080202d06813c80843ef25c001408072d9003c5c801e0800de51351b8805a080325901b7b4801c18e82c006c0a4d3c00360800c730026b880020800d0320bd74801013bf3c00360800b23092868804230aee4003e54f0c800346e3190001e24c50400180800577059a54806608019cf0028c88026089361f00004480100806ac1001e8480141c80d4001c0800139080032b066415002608001c112232080484187b000ca029d3c0006080073732e470828408117f70004a880a873fb3806241c457000040802ecd004728802a047d240018082dbf3000084803608015f702aee88042022ecc001e89d048001a386b840004080681100fe94801a080648d001ce8801e,
  0x21a8a400280fdc8c005a082171b0002d081b25bce7c029e1a3f7000ce0e16a4001c1457ac005a08036cd006828808605669c002a080d42f0059088072b55b7400428b0b80002204c08c016e13b42000d821ec10000e1af9bc0028d66d7c00300800eb90beecc80625e876000be0800b5d04b1a481209cb31c005008001993279ac80060808ad70027c880401df1a800362c337c00021a5a78001008003e50083b88198080eb01000678828253424c000e83ae480036080048b00e284803604fe80004e469754004028050c001a080008b07d410804801a4e0009c08239c500006880361ea8dc00580803ae5010c5c8008833bc400540ec254002a0800d3f0c3d4080220801c270f0864819e601a4000300800e71002b20800c080082301f848803208140f3001c2480780802c6900221c8024,
  0x800a93033dc8800c0a6bc000380e263000120800611007054800408028bd00123c800c080008b08002651442350026028c40004cb32938009629901c0050088bc9d0000ac82f857a23c00ba081616900244880143e2db0005808002ab0922e08012081551b0000b4803e05ed00000a08001cd14c2148030740f7c005a08001cf018ee8823c0801b9102f0e080dc080042d012b58822208003e501b57c80c8080bcb7001f248040662c4c00020800dd30023908024c506980040080460100280880140a7b60000a166c2c000e080154100d63080f6049b94001c035334008408084cd000a5c802606cc6800b40806421011a10800a0800d3f011d5480260293b0006c08004491fb7188084080031d080089b0061d100306c7150008206dfbc002c0874017000034815414547c002403798c002c08f1ac004e0800fd100113081d4080021d0092d8801608002ab0800751007ced0014,
  0x4c7c00028211830001227921c001e36cf30005a080127317be6c800e0811e87003ec080640803401027d3881b608000f11aee24812e083f3000941f2c78005a08001f70dae448086080201b003da880429db55c00b8629fc400b00ac634003a3d3c800108080003d08001c91ee0d14348080240b004e608002a988fc007208031910005f880240815349000130800428c6f80060081890100013880080ad1f8000c08409ab000040800608227a7000104803008003d70072448042176b90006a08000bf047a548018022b6c0036038ee0002c0b5328001c0808eeb006630810808004cd587340836e080fb9300020c800607a258002e02607c006e023020000a07ec24003605196000fe080683901567480d8026bf40352080028d0088b080ec0800b510080d880180801d230045688016851de4002c0805e210016fc804e0803bc30420588028,
  0x35e840000c281068000a0800427396a5c80140826887000514807c03c4140026082c3db000188804208032b301231c803421dd4c009e05d38000a00800ed5001d4082f408004191067e880b001af1800340800557270a508104088949d000038800c021d1000240838a1f00048880220800f4f0123e4806e08011fb056df8812001dbe8009408008dd5b1ee08008cf18500042337d6c02100bb4ec005a1fb428019808006fb0050c880160801da501e00c803c0203940006080222109fe8880240800e09111450801a0fc1840004080433900417c800608240f7000168805a080028107263c841c12465402d6920890004cad980800a86b0988003e0a94cc010008469a50000b4800808011591b2834801e0801625017a808028080025922eb7080e608187af000b9c804208045410018a0806023c4e0000408b569d0000188018400f08004208046a900573c8092,
  0x3b22a0005e0807e7d0030248048080a5dd0001a4800208e63000e40800be9002dc8801c0801a3f001410813209dd04023a67f248005608004630b028480ea3b223800b41bee30005e0802abb00276c805a16ede0002a08032b705d0fc8078080049308280c80080801a2f00200c80601033ac0058086467300006c8050089d9c30000ac805a08003b3048518804208006f100b1f480480801c2701147c81380ce86401142abac4000c01a1440090cc3bcc00469b5c9800540809d01000ab0808c0c0158002208206d10003e482000f8be4014e045b88018c08001c90541e080f64b245400120650d000d40800abd0eee0880040801fb50275a0801208035bf02dabc808c0d6b5c03940800d8b3fa2fc803c08099cd000abc803e08116a5000398806c0680900006185fcc000a081f33f000150800608017f51b006c80361ce1c8000ececbb4001e,
  0x362f340008db7edc000c7074a4001c84e70c007208018b30026b88050155ee8002209c2c4001a08001e700c550803a39b934004408021dd01444c80220800af30029d0801844dd200066081c50d001c5c80ae081e00b001008802c0822645000b60801804d0b00184adb4e80396080ba53001fd48020080fe57005794807008009050029648014492b6c00340803215012dbc80260dd5c00046080043fcedd2c800208047390103d08018080bb9d000380802808005cb006b708006061d340014aed84400ee082b1e100006080b602193400ee1343280020080089b2db21880600801f0d003f9880840801e3d07ee30802840f98002ea0802c81000a84802a01ab58000c08ac40007e2f578c0048081f59b000ab4804e1541d8000a0898ec000210e500006408001f729fa18800e080085100cfec801008011d1001a7c80020528f8000c,
  0x41f4b4005608209c30003d0808a0800ed101abac80420694e8002a080048b80249c80302a70640006080087100e938801808632a7000038805e6d8d44008c080623b00199c85c40377fc00465eff800122080892d00578c80e88dfcfc009808001b1080044500a0cd001e08017b3003b0080700c7320006808016090121908004c91218001208193b500021c800e08007790ca11880240dc6400036080576d00082c80040256a4004208013eb111bb88030025ed8003040d05800540800be1004aa080245092680030cbbf9801b808090730006888606080159700b234811a082f15b0007b880340800137080033503f121004e080024108004c10118ed0014029ee400600800b3f13d69c80040800a310058bc8030080023301aa54802001c834002a080abd700062080040805f95000948802408111eb00105080240800a6f17ab8880365ff87400360800265373950813808017d521a5c080180ad7900012,
  0x804e1700b39c801e4a61e0005e0800265058c74801203b34000080801051124c10807008007799c5eb0803801ffa0004808000c104b9b080347ce2b8001490d0c0002e056844005c0808131016864804630a7a0003c0808cc5004e48800230e3a4002a11f5f0001806bea0000c08096a1007dc880220c33b4015c0582fc02be198a5000140806f79017398853208007c343c584803808000970304948030080066500f66480d2061390004c080008307d7488012081e29f000ad480800802ce30007e480120804d8100b6f08022099310f00002480020800a970079d8803a0e7534001e08006b90029e8802a080098f006d2c802408020ed09a95c80204863dc003c08abf8900002c80ba08001cd068ad0801011cc70001a85609c004e080005903ff8080400800e35002400803208104a1000224802a080129700e288800a08255e30001bc802414ffdc00a2080048106dc988006,
  0x8009f509515c8004546e0400cc01e6fc004478dc3c00161f8cf000803782f0000a8af2dc00de1f020000bac5a7a40006081ddbb000180802c03dc2800648843a0008c3891e8007008018df0016f8810e08020650410dc83f20803ab70368a880c00837b9b000068801208010910017fc800c15cbb40046083bf9500036081b007d4c001f2080134f0e747480c8058cac001eb05990000c08007ed0d368880120802d9d06031c803a0800a7f004560804a134774005408017e9140da4800a0837a1d0003308032080247f00086c808e080062b093f30801208005fb9812ac806ed43330000a08019fd098c3480204eb54c00c00242ec0084032e340028b8ec6c00380800c41003674809403c5c4002c29b354012c06088c015a08006fb08008330033a906320802cef002edc80ee08072b3001008801248c114000e083cd80006,
  0x32e8c00aa04a870011408011ab00b6a8800c18fad000280bfee0002a0ff63c004e08005fb04983080300893ce50000f080627a93fc004202ac2800121265d400a0045c3c003c06c0b400420709c8004208016d30057fc800608003d700f528801e1929cc0036085c2c7000030804e0441e4001208001c9011490801e10cee4008629577800120606ac00100562a4016802a2f4002a0313800090083105d000a2080b0080af4f004100846208003b3043cac82be08006d927284080280a93b00092122b7c000a05d6d8000c53aea000200805d4f0003a080221a3154002a080064700d818800e08019b10014fc806c08026ad002f5480ba08006850090e0804c02b15800240803fd3002d00806c08002693b950880ae0801307006aec800c0801f970c918c80120801db7000e70808c08d68f500003880280213a80002,
  0x80013313f830807a08013df07967c804e255b2000a00349e00020b129e000a81ad290000c124a18006a02cae40060080560f00093c813a01a0b00034080002508df18800c0802ec3024930804402fa08000c81bdb0001002edd00002080062b00625c80780804f2d0184fc802a082f563000088803a08002576c224480b47a394c002c02f764014428cf3c000403f1d400de08050e30088c881f482a0c00006080669b00a56480947f842c03de0882fd300003080ce0413cc007e0806871004ad8801c026280002a0801e17033a2c8032080b45b000578808e080787900618c80320393b800460bcd6c0102187c980072084722b00018c800808011694037cc80584830b4002c080029307b7cc801e08002c56ae58080180805e2b008170807212e4640024022a8c006401bf3c006807afb4031e05bc7003a6,
  0x70a02002d44e31c8008408001e708002bd05b71100440992a8000c0bdd7000241ff1080096080102b008b9c80e808001df0a22dc80f608027af01dfa08042080006b08003c709a7c5002601ec5000100f60f0000c08020a10af39880860800a9f2f23dc8006adb10000181c6250006c081321f000128804e04a90c00c68f311001d210143c0072081cf2b0005888038db44d800780800a1f2bcf5884660802897034a94800e080030500d100802849aeb00008da8ca0001cce0fb8002a192e1c00d208009710155d08074080044310f0488006184acc000408a1bc007a3dd38000300800b8d34e260800c0802345017f9880400810a33000a0880800805f2701adc8806a01ff8c000c08002330215ac8158080538f004e4c824407f644015c0801795009fb480300802beb055e2480780803c6504061480080545e400064b1240043c08024f501e378800c,
  0x8053f5000328800c0801ead0aad80801819dab0002aad8b1c00ac11ffdc002a08009a90178b0805a080026902322c800828a59c01020807057001c48809a03642c00e408000ad02ef74801e08000a7028ad08066080065b11384481280806fbf003afc8070c05a54006c16f65c01620811bc7001cf8830898a6e800a00e19d8002c080063d0026b080221426ec0068081764b0020cc803c074714002e03a7b80066080035537ea7480c6021f9000500de1f000be083043900015c800e088ce7f000058806c0803e2301dec0800a10854c00081cf514010808083d700b8348034063da4007204d4c0002c0825a45000068800c0823f150004f08004025d58003604e7740008080244d03da2c80580803c11000804802026d34c00a208017cb000ab88124080089b0066f0804e084147f00011483c2080195b013bb08004080009502b42880600800a9341401880a4,
  0x4fc2b40030080058f05385c8024080615b00d704813a04be3000ba185a2c009008010c10014fc80520818a310001088216081762f000f5481560801ac9112380808008000df0ba280800a0a17a6300000c808c080125308317480480d447c005a58e350000a023604002c0852123000034802e08005cb02c088810814eb1800a408091bb000d90807c08000e9080016102cdd90204273690019e0800515027dec805615d028004221a3ac003c080fe4d001844803c1465c400300803e8701bb2c803c01fea400340826d2900036c80360800d79046968800c08004072dbc70802008017d5014e70801c080035f05d8b880f80800f9504e2a88016080061f00639c8110080048b0032bc8282093ec8006a027984003002768400140803145058234837203455801c208012d10011bc8028080063d20edc480120800161021420803c03ec280032afd114001009033c002408007551b51fc8002,
  0x807dfb0090cc80660805b4b000f60800e08f33c00720e3a20000c0213f800d60809ac30006e4802a080002f0800527052a5901bc0806e810006308056126b3c001c081f7d7000174835608001af08878081324cabb400221fb168007a04092400760801c4f0514388024080061f75333082f408010b1002dd8808608076b7000ea48042282c5800120c13155000004801208dcb85000050802a08922c900002c807e10a7a0000408121af0004988084080113905c910804408012c14311f880c004c46800040800049080010d03468100a22388cc002a0800e8f20a318803c11f4f0000808003fb1f5fe080460397ec00960801163066648803c0800be90aeab080140800dd51001088124080025701d34082ea08013d908c95c8028a1844c006e08001250289408018083d18d0000b080a2085f74d00005c81c611b14000487dc2b000780803f59005dc0815e10f2ac01180f765c002619cfb8002e,
  0x8009e307b0d480120800a21002948804c08096cb01107080380800c2f005c80800408008150e7d6880443a80500046100003d182c9480081523a4000c080151f2f947c80a83f9cc4003408002e70c5f4c8062080078b0691408016375774008a02508000120803edb015654800c0801549020ea4800e080132741b378805a0802e79004d2c80d608001f301bd08802008032e903f8188012090dcab00002c8112222b40000c08115eb001188810e08000a704035c80444bd13c04b608000fb025e9882280800ef90cabe8800a022ca400c80847d9100006480120ad000000a08087cb00180c807a0801079012818807c080058f03c600801e174b4c00321c73e000582b05300062080854f001cfc8186148a200016070b9c002a01a0a00060080009d080023b17b561000c08153e3000228801204fa4c002a0807fc301023080320800119047a5c800a5d44e8006608001678f83d48026080d70b001d80800a,
  0x63188001c08060d9006ea08032be3444001c11901c000e080431f000548801208092150002bc801805f354003a2a4e60002408920800240385b00014081b0d7000f988018108328001831469800f0080075501518880ee0800d8b02880c819208002330d43e883360a2caff00000c80080801dd70653848006080f0d900016080523cb16c000207308800120993e7d00001481e00c7b64014ebf9bf802361eef74007c080004f0aa82c801208e7aed000030804e0800c0b0763a480020f6a30001c3056880008a6ad68002a08009590415dc8004080946300414c80a8080141b00174c803e08062db0024a0804c3b071801380809283000e28801a01f0ac0006085e6d90001d880240800593003f70801c082db050001f880d2080202902427c800e08004633465f8809c5151e001f608000250666fc820ad16760008a1a205c03ce08008bf00c1308042,
  0x29220004e0802c17036e1c8024080654b000abc801808003770e0c94801a08017c900a5e8801e1a3a34005804fa940014080353b02be0480580800c91011544820a08015970c5ac082543214d800520800815a07d3c801e0800a750123188002080022d502da480c00a32bc000631da58003c080486d008b108046058ee400329f4fc000900e72e003e208d6fc000ec931c000103026a000142ecd3800ae20365c0010080033737b9cc80420806b9f019968800e08008e114a6bc800406af14002004fa5c00220f2550006e262a5c008208018b301fdd080500803d430005b0804c08049b5002a7882ea0ff62c006465ec44004e051c00004aae097c001cceef8c00780807f79004614802a2e2510007a080094d004b94805804bbdc00500b13c4002a7344b8001c1970a004700800a3ddd1ac08054,
  0x815f4c011608001cf009b90801008006c51a5650804208062410007bc80ae0812db7000ed082f4080854b000618819811845800a208046e5000e4c802c08000e908003d700fbe50028080f9710004a4802c08002cf19177c805402dcec008a060658002a0369a400060aafa800542ba51001420800c5f003c9c828a78b218001008002390352c880300b99e8002c08002338c87e080960f8434001c0295a4000e961fa0005e08138b30001d4800c08001bb080031303404500081019d40006cebf10001c076d88002408004b100ba3080960dac1c00020800853008d40804e27656c001e08018d1001e5883ea0800a2129bb5c80a240291001d40800481080065b00692900900810e8b000e78805e43a6040006083aadd0000c080c208019930374cc8018080064d007d54800a047058003c01da00000809713000647c14d8003c080092f12cc30801808000df013c808150,
  0x6e4748021c0804819008aa08048541ed0003c080078d191d588004152b500006080007f30d71c80424f164000e0061c0000100529e0004e01e60c00381f7fcc0028d374cc0024080394106de0c80025c70f8000a3b8e9c013e112d58000e02d524001c08004271f023c803c08003df0076148042026bc80036080618700042c806c02439c013aa941a0009c0801bd709b618800c08143270009d080648702b8008408011a7024480806c4a82a800b09c3cf8018c22ae30016c08002810a4c28806e0b44f4014e08000495104e0803008001b1d90f80800c08008e90054a880620803ba50061e48022080047f3dede081160800481017e2480460801d7102fe3880f88fbd0800700818c490000a88014085f1190002b0802e0831f4500027c807a08006790044208054237ec80036084c23d00007c800c0804031004f9c807c049cec0150,
  0x39f91c006a9fdbc0006208005771debdc80340801c2d00459c80300e418c006e08000c73935f880ba27e15c03d20805f95015bc080e4081387d001748803030d1480016080005342aaf4805a0760980036080008919a124803201d55800642f63a000cc3d7d78003e0800ed100196481562bfd200028080258d0034b0800615fa1400ea57e6100012081bda900191480720800427873d0880602024e800084125c80024370f3000e2026d54020c3ee6b402c4080015b0138a4808808002570787a4801a080b4b50006588102189e9c00ca08006f700f9f08068028900005e080358f000444813e08005659b2ff8803012d12800360813bc100116480d80801b2500bbec800608000bf08000fb0408c10072080b8670017f4800208003f11aabf88016080077300426c800808002d7080035900ce55000c0804a81000724804202c08001fe38a84403ea0ae830000c,
  0x1b9bd00012098da39000024805c1adc2c00280804adb00030c8066082c7a30005e88038093fc6f000038800a094023700000c802008080e10110e481ce09ab98021008020770ed508801e0807f61000d84803c08005570424dc8040080058f34cb9c80c610c4b800020822a2700052480420800029080080507c1f1001c17f118000608007511a156480780801a930045cc80f008001fd02d39c801202b4880200056de8003002bbe8001007c7280048080034700e44880180802d61000e5880621a4dc400a80c0cc4000a082aef30000f0801408001cf00e588800a15e604003c08033ad0005dc80182f049c00c2058178005208003df0839dc80c008019810374dc8386067d48016606d4dc0012249d980012080092b65e64480c0081ab8b0003fc8030080155f0a662c800208406fd000140801e08006470d32ac80e430fa3c004865ba440076181bc0000c08002cf0057a8804a,
  0x80664100120c800e01e0d000220800167042e9480061c4d6003f0080ded70054c0844a08a4d3b00003c808a764dd8005404965000264f5fec003a080109108523080840873b4700007880660809a4f00933c802008a933100001c801808019ab01080480720894df5000058800602012c005a1731380010081181f000138802c0800bc3034330800c08020b100f118801e0ed3dc00124d81a80024036910000608039fb0297d480c0080094f003d24804c40449c00607258ec008c03f634004e0805855000f0881e00800c070047d88550080fabd00529880080802c57000ed8809aa38c54005a0656a00014080166f169bc8800a0a322400380249dc002a0809a750004a0806a0a227c00728085a800080800185123d88801e0801b470012d4800c301e4c00160800ffb2177e8803808009ef0020f8805e080004908001cd1dcbed004208016a900214880180842280024,
  0x804b6d0017a8801e0812c1f0044e4800a41ab580036081c5df000594817a19c008003608094c3000324800e0800d794f1f3083f40824c79000078804a0801d89069e3c8006267a28008459944000600eeb8000160800167080018d0282e50048080144500144c804e7f4838005c080c1bd005710803c080f58d002ca880940b4ff0003e08035d500056c80525e8c300254080016f07e4788012080050311e8ac800c06f37400580800af105c8bc801a0804d410339588012085467f000034800a2a7cb000208511d00030aa3c90001008016eb000c90808608005ad080074f004c6d00de58fa7800e20803457000d5c82d26955c00196080f8f9000a2c81f497ca9c0064080045d0470ac805c2b208c002811fbd400020803b0304b4b880520868bcf00002480140800191936acc801208003732276d880065153cc00161f1850008c01f838001e10000d390bd34800a08001c100c738801e,
  0x2ad300100082ecdb0004b08072081705300018c80080addd400940968ac00120271b0001802cdc000065ba124002408011ab002e14807408091f300026c801208012294ab4e0804607a1540092080303b001d30804e08006a3002f24827c0803e7700046c80fc6fa1440052028800008a694c2c004a0801ee301ab1882b818a71800045b0da003440800265013628804e080433301d6bc8016080049d00c030801e23a4ec0032080033b00c2b0801c0815e59000498806002872800066a944c004808002f942d6a4802609fa10003408001a3236718808a080038b00486c8008080aa170002ec80060800c61465e988004574170001e0800cf70a8e04802a0800a7b008ca0806c4ac598000c33261000800449f00004080036d026a78809602748c001418b04401f60eb9c8006c0800851004cb0801e080007f08002ef0d93d500fc0237fc004a,
  0x52a0fc00243cad0c009608079c90011a880286d0308006c0834f9f000360801e080457f04c68c800208010c10498e0801e08021d7029d4c801c0d386c002408005cf284e14802402a0e400086791a4001e08db90003c0b71b27000008813008018f5000b2880380f8608002241e76400d20801df50bfbe080780862a97000150801e3df40401dc089275b0000ec822c0800cbb1ae5e4826a081d7eb0003f080985a4d6000069294c4000c1bda5c001006ef940002080469d0006b8804615389400120800ae5009be8802c0800907006790804e080033d0053d4803609ccb5f000008801801aa5801aa310edc00061131b80048308078000c5e4710002e08005b308007570039e5001209178f500003080840875c2b000168808408023bf0011408038081cc030000d0802a4ba99c0246083c34f0000d0815438f0e8001e073cd4002a0804855010ed88104,
  0x8746000a0050460005008000bf28d480800c08024cb009548800a060654003c08022f7001cbc806208029ed010838802208ba77b000024803c06c6fc00060803b21001d10800c43ccf800080b6e18004e01bc8c010e144730019e081d5a900023c83b42a8f3c02ce080d95700081080320803e57028eac80160f10e00020080260f00a22080600813cb50000e0800a080326b00f8f48014081fe7f0006bc80641d2f44002427e45400060ffca8000c28d4f000207df1d001180800b3f2cab40804408006110055d8806008119390001588004081ba25000210802413f24802186fe5b8006a08009f77ed524867208214000180545d0000858910000280844b0008a28f8fc000208046c90006e8802401c0d0005e05226c000808f22bb00006480160804ffd008ad88098080164f0010a880460889d350000248038080564d007a448018,
  0x8004fd042e70802a087e0890000e4801e0819afb00036080f0174780004e0838bf1000054809808de57700003480c60800e0900137882f40806f61001340801e0804555005d64800aadb050002405e2d8001ab3572c00460819b0b000e8880140802bf302cec0800a080085d02529c801208075eb00a1e880cc042e10006e081aa8f00027480281040f403cc0b2cbc0116080033b031c008064080024b18a158807808261670000a8804227c96c003e0803a150013d8801e417cc400220800cf700a8d8800808058150004788030351448001696f264002a0800065036af8802408013372681d0800e067d6c000608000df02ac3880b4199600004808016c3000f108094348e8804a026aed8002e0800745006144809e080576d003cd08018019f40004c052d8800249314a002a80572f00006ce32cc000a0806179005af0801808075a10006c08050080df670046608060,
  0x80025900922080720800335017864808a0800859006e788138021718001c08002e7005dc08080255ac000225975dc01be084b21500008080043f6d98000208002a111a3ac800a08051c1007f20801202a09c001e08002e303d20080fc0801ef7016e4886181924080018aca0e8007408067ab000940801801cf10000a0d38b40020080092304d6d4800a080038b08003f5008a4900120808957005214803c58eaa4004a08000fb08002950108e9001e0806a9100038c80f608006d90022308118080811900f3608048084d50004a0801b55000994801208064ab0197988006081a5df00064c804808003c75f0d34801e0811fcf00028080647ced6800443d6d300018085423500010080a010adc000bc024bf8013808006b9007ce8800c81f340009408004810c0ac880ec080052902df4081082ed9b0015008002ef1a8610820a08000c508000c72fcead00040968ac900000c80380463fc004608083b90005288084,
  0xea9f8000a01cfec00a4080022308002e300b565000608030d1058e708082080036d0075848032080bd610037d8801602b9bc00849bbf4400300809d610008ac801e080074f002c8880622568dc0078964ad403400813bbf0005dc802a03e310004e08085f90040ec80140807ca300b91480ca04b79800120800101ce679c808c1629d4004803821c00d00de684044a021fa80042080024100b064803208000673526d0801c0b4d380020080a28b0084c8801e03457400720818a4f001318801817b14800480800b5701c89880400820ee7000198808608939c02da08002cf00991881820810b95000524800408002a504aa3c804e08023ad033bd0802c08001d315cc8880303f6aa8002808011ef0426d88024080366b0211e0801e01fb9c00060513a8003805ceb800120808f5300169c80461db78801c89442080060081533b000618803226f4bc0012,
  0x8137290000cc803810586c00e409634c0010168f24003c18849c0018083cdc700057c801208051a7001c20809008013273efdc0803802693000181753600060080007f02512080943342d800c84257080124080066508412080480dc8f000020809b1d0001ac80100800cb900558c8008c22dbc001008009ef02ecec80560801d991407d081a208004c10e7b64800e11d07003dc03022800fe0801511005b24802208003a9004a588014080012501fd5080060918e43000034804601cc980074488870002a0829e790003f4806c024a7c0058083a58f0001bc80602e224c0018080124707cf44804808018430506048086d17e3803fa080202d00141c80060801b41015af8801e080003d2fc8d48020080634102137c8022b41f08000e08007f7006fc48022080279d005a188044080013909cf4081e0080d7150002808052080035f39a7ac82ae04fa8000480800287016f30806c,
  0x6f87a40066240d58006a080122900a6148024adbe6c0038080071f475694803c0853b55000064804008cf077000024800e02937800460802b690009e48024080052f9f594c801e0806d5d01c0f8811408015b507ef908018080017b023a608056080023b91cef480700800281268674810e080038b13444880c620ca9c000892f05c008808001c900b85c818e08001d308005cf00c6b100f0080bd71000670821c08019810086c881c096e358003e70460c008acb513800181175c8002e10971c0090039c3c00a80800f3134a37c801429b714003027626c001c5772840002bd7d3800220807e7100045c80120805e1b00cba080027e114402160800a7f0d3850814e35913c00300805cf90212dc801408082f9000ba4801c080346d0006b480b06ef804004604f8d800560800e3b0a2e54801e0800d2d00a64080224501d4032628f91002340673a80022,
  0xf0e9402180800a1f033b6c802208000117287788024041370004a08006b9389af4807e1b8aa0003a080074b033924806804314400a6093414300003083440804f7b00ebe8800a1d24f4005008053f500f68c801e08002cf0308c880e46ecdb00006080d48d001a4480400800f4f00261c80aa08001f701409080be0445a4002a08015d70d1820808a4062cc00800805fcf000604803c08287750008d4802202d570007e20ae04005c0d1bfc028c04137c006e1b3d2802a608000c5080013d020c45003a295d88003008ca4b9000018804808005bf08007790029b900300cb928007a0803dc9000fdc8096080041928868880041b303000140800067080006b25da89000a8741f400563d9348030c0752b0003a080661d00bd8480320801b3b005318800405e6b000140899fad0000f8800a041a0c004208025730021f080060800f5b0301a480560800281080032902d3e90028784b7800aa,
  0x80026b34e0388042081023700109c809601e1a800ca08336d3000924816a59f1b0028208516c01807aabb4001801a45c006a0805957006ca8800e1cc90400423b85c80022080030113452c80a822fe840014dbfd6c001c08021350383ac80980259cc000c082d13300021480100800d81004fd4803651f5a0009c080017f00baa88020249f28000a080080f006c848078084a42300003c819e0367f800aa020ccc00a608003770217c880980835d1f00006880be080019917358c823059698401c008033b90724d4806c084b2bf00006c805c9c9104007008002690800287060535023c14020c002403c9740034028e54001a07ab10004c098b245000018800e079574000433717c006c2ffd3c006c08001cd08008f50091750020a1c8f4004e080d9f7004018806446ba20000e08014a1000c64800c08003df58b76482109ac5d40070,
  0x4578c0080080300100a94c8486080023905095080ba080257301270c8028080058f002f7c804e65625000380d2080003408004fd021228800c0807e7d00030080480800683006e1080120b6c1c0014080230900088c80280eced4007a04e460012a080b215000a2c8002146458019e0fddb4004802984c004604335000cc8390580024080007f02067080182b3f20003c080266f01bc4880c608084f100df14803811a4c401140800d21001cb481360c346801fa33a004009a0800e57008130819808004270db6c080326f7b2c000c0587d4002437abcc00162ff7f0001e080448300414c80fc08074b100135c8018028b3c0096080010d08002c5074ac101c40801025271b68800a080a43b0034bc807a08064db00053080280803c010017a0822208010e700a9a4807203d368005c14c18000120303dc00101c4214000240e3b80048,
  0x56bcc8000e08029a70089cc807c0ed6b4009208001c10a5340833602c2f400c0080078d2ca0f48028081b5650000e4801e080060700c70880080800287062278807008426430000488008059e48001c0801709094650802a100000b08000ef54decd003c080241700aa6480080a588c00521d61900002cd834c00100800ce51743cc8074081423d0000f4801e77d0b8002408000670c2b00801c1a6808000c60789000200800db73292d08016081526500014480140803d8501217c80600800d8d253fdc8130044a54007e080015b02940083860945d4b00002c80521a787000a82871000042086b44700002481a08f98fc00a80800b1b02201c804608008bd11b620801a0800e7d01ca14801e096722d000010800a0800a7f159dbc80b00804c0100820480be465600026008012fd002fc0802a0800175080022d02f98d00100510cc00de08adb0001e080153d0047648008031024000c080356f00b32c8028,
  0x8028df0008a0800e0bbf25b000004803c340d6c003a080403f0034088036080578900261c802c0804d510040548016080036d3c2c88805ad0bc5400e603ced800300810d8100068882da2d3bf401ce0808d29007f0880bc08015bb00dd0080241f90a8005818b1d80042080247f002f7c8126080357d00eb088242080014b500a1480c6031438007ccbb1d000a20503640012081b00b000b2880381771d8001008006cd17fb9880087a6068001e258c64002e09f3f0000c08000c101e258802c023ea0006a556734000e0803a2b0009508012adf3ec00c6c48380030a08001df0099cc83441086a402020884703000060801a083749f00047c801811b7fc0084080187710dbb480cc080120d00ce14806c08103210002fc803008059b101ca5c80160455580024231ab0000c08002f50395588012080a039003bdc801808045ad029a3c804e2b12680018,
  0x80066500eb8c800c01ad84005008006070e629c800a08107a1000e40800c080055d80011880300804f670003a880800ebf780274080156b02dea0802a08020fb02aa44803c08001190614f480e008003f500556c85920802f4d05efb080125a1ac4004a0800089257a68801209ae27700001480183580ac008875132c004411407400f007f0fc007c08690d100005480300800f1709cc0c803608161230000d880080801f75002608800c080163903ff40805aac721c018a08000a7080021d01bb89002c05d4a000521a6334001eb11ec000088cbbb000b4080349705ca688006080052f01369c804c080269b00471c8038041f8c000a1865a00084084c78003008030d10060188264ac623003aa0800dd3002e7c8130681b3400683e75d40082080223900b6b8803cd2ab30002c0802c7701d828806003980800401331b800560c36dc0036080232f0009408010,
  0x1525cc004c119484004a0a1d58013e27770c03a04af274001e3c33c0001e032f0400ae08e60bd00004880a8081f537000ac8805008003b902aa5880344eadd000020804553000b5c80300800419007c5480420d517800a20802b2700d28c80185e151c006410b6cc00620806b750012688016037e5400ce08004fd003b60802806a3b0009808200c3000a6080ac0a9b4800800802b6f0006f8801c282d50011002c5d0001008001f300df50880c20d8f800226179dc0026080187d1d3738801e05549c0036080bde3000d0080402f5380000608003c70bad44803208004ff08005a7003591003c08012410189f88006905614000c0800407004154801615ebf800860800c830247dc80ac19c92c0020052e6400761f8a38000c523260000c075e58002408031b1023dc0802a02d51c0002320e58002e,
  0x2fa304000603af70002a080bacb003f14803c080dfb700190c800c79349c00640800d81009c848006081173700142880660430d40020080085304eb3c8030d91c5c00060808f65000da080060843b3d00004c802208062530029108074080068304d038807e0801e2f046834806608dfa5d00002081180800be16922508486513aec03cc0232a4004440892c0072080aed100112080180800d870549b080346132a80036080091d081d14805008b6de30000bc80040b9cac0006023bf8001808414bb0001088066080c07d001d4c8002080183504bf38801c4a90700008080b9150036208078080490d007f7080060803173016a2c805a080b33f001cf0800620da3c00480801e070458fc80100800f4302d8c4801408001f300757c80060856813000040807e2e1abc0012080112d0017e080480802bbd00fcd0800c0489880096239b04001e02fc5000120e1dac008e0822a53000b1083b6,
  0x6fc6c00364fcd58000e08035a1000724806008005cf13282c817816337400560800a7f05474081540cdc0800265d9ed4000c66655c002a0801f97005a20803a080017f18a614801225624801dc1d9bd003168d4314013208001750800257030481000208065e300054481364665f0007e0800bf5010cbc80180c9564007e080173306ea488090080032b1b6fd881380800fa70014e8800e0d30e4002a080470f01ac48807c0bac300026080467b023e0480b4056ce400ca11f47800120800a2102610c805c081a5af0002148006082cc9b000140806c0803b9f016ac88066080672700035c81ce24cf80031c1a0cb801d6071dbc002802025c0086080033551a240801647d1bc000608000d345f3a8805008019cf0042b880fa08003fd01cd7c802027317c0028034ee400ba02c6700036714c5400c0098a33700000c8006080139100afc8800e,
  0x800abd59de54802ac2c138002808006bb0103c8802423d060004208178510000cc81580802d4d0475c4800a08001611b457882b40802ddf00145082460803aa9000cac8184cf204c00144825c400ca0e99a00048080e5cf0012308024080001d080010f9bcb9900021899a400420800067063e00802a1df4340012080397d04e0b8808208004c10041ac800c08001e716650c806277a1480036026ddc000a08008c33acd8880020804b6d000e8c80a6292bd80090a4ce980036082216b0000fc800c080f0790007448008087a0c0228922da4007c1d2d6400ba0807d750009d8800282a3cc006a217530001ecc545401fa080119b0029208370080a8d700018080600800209026ac08012080014b08002ab033205000c0bfcac000208012b9003b8080100801cb7001620802c08022a3001d68813ece449c0046080386f00690080300801feb15f66080180806703000c9080260df2640040,
  0x8108c7001194804a0669f800e408fdf4b00001080526ab27c0024080156b003174802008001016ec88480a6081e90d00184881bc08073c101c9e08062027844001c080786101767c800208005d502d460802a395464001e3455900060080015102cf30803c080035f01887880cc0800f2906730080840fc898019eb57f6c00b8894b4c009c080c101005454800e14d248005209a23ed00000c801e080094d2f194880060800c6d22f2cc8014ac6bc40208081d1cb0001a480360802a6d000fd88006915a1400681aff0c00820277f801282a3668003c080cf89000140800c080092f193d088024082c719000160809a1a53bc01381a2c2c0302080177b00d8f880be052914002c01c9240024032fec00e4095734002e0806f79000498801a1cb3c4009a029fd0010a040bf4004c08059bd000dd4801e0800869140028805a080002bdc26fc8014,
  0x343f20007208008a51aad5c8060085aa8d000084803e08002a5781f40800a04e1ec0002a2f218000c08006df14e930807671e3ec00da0800ad9002170802296ed2401a008003d70099ac81a21cee580078080033703550880960832fa70000e48366081f1d70000c08230080098f0a1560804676383c0032af1f50003c1f3c48000408020ff00aef08014026ed8000c09329b500001080104380f0001208002f500ac7480600803c710006e48006107160004a085a5e30000a4807e080028da8da9080124c58fc002a08045d9014fc8800408002cf00a2908096287b2c00f802e44400960800503002f6881661606d4003e08004b1010d0080de08006a30a42c481841e05ac0138061fd402580700a4009009b37c003e10d380001ed83164001e080069d22643880180802b6d0007b8802e15ba6c00661bda1000120800ae500560480f0,
  0x1dc8c00460800a6f008928813408029e90009a084860803cbf00242c8004080002f0abe04801a08011f501af688058080048b0331c880360801a51020dfc800606903000780800e87002a008002080039701facc8016080312d019a10807e080130d02b9a4806808040f7022d24812a08002510a7fd08008080014b885a60800a080649f007d7c805a08ab96b000018802c08011a53c268080f60808c7b00184481240800337500fdc803e080004f092b10803a080059302ef2c80084f999c003c03b1a4000408038a70012cc80060800577137940801e5917a40018080102b0047c4801248ee50003e029dac002a41ae2000e40387b8002a08760f900010c8088a8b9ac018804607c00c4080031301074c81e20cccb8008408ebe5300001082580206600138080258d09ad50802208058c1000dbc80660394e0001e0dc9ec002a080107b1ad27080620807f150012d48046949bc0000808001c1012eb08028,
  0xf0714017a080016100c13880320815f0b00022c80102951c40014080137b1e1c7c8016080000d08001af388651002a0e5df400060800eb10165f08078080018d00b280803808014b1007310802e0801915006b9480020800025081ef0803c080022d0098d8800615230c004816923400b208011ef01d928810ed15644027802edec001ca78ca40500bcd5240010080014b1fe80480507ffb1c0058a6176c0012080008b3c2b20800e01d75c003a0800f592681708038202ca0001806e2900052081951300024c8006325c80000e095652900002c80be21f168001e08012410171b4804439774400340800133232fd480380207ec001608008411ee3a08002080150b13697c800408003c703fabc800e08061e100fb788166080058f00f294813a0800d8105f7b8813c08003731091408078080014b08005b301d9710014024ec8005e0f723c00140b8acc0040080016f01bb4c8038,
  0x8010af010afc816c3e6ff40098630f740090053bcc0042086e0030001908028080074f057a80800212112c0016029bb00026047b54001c2bf5fc009e0a541d30000108466080179f0054848032080a2950003e0803628684400640806f9d00cdec801408013af00380c802e28e0780036a08c9c0038080060709afdc81021a2418028c08000ef1c7310803c080046308005570035b90014080121f14d770807208012cd00d0b480160804541000f00802a080d58b000bac802408018b30482ac8006493de800080803c4f0193288006080101f003164800a0800f471f7268800e1ae444002808007cf717f248056081910b00121080421b42ec0004a39a040024080a81d008274807209297fd00001880de39c2040230080836500107c81fe01c0c0013e08018710033d4801e080132d41c728804608003ad18282c800609cd5001160800af30019fc808e6c49380030450e880156,
  0x80a32b000204805c0803ca700b74480040820a5b0003b4803808477650000348088080341305204480140b929400b408025970897ec819004d544001e0803b7102ba70803e0b06fc000c0802a5502e96c80460826b190002708018080d2a3002c40803e0802e03000f64822e0d10f800660851240034084b97d000324802a0834871000360801e0ace6eb00000c800e0826d2f00006880522d0d5c00fe6ba838004608017cb000da4803808000952fe25c80220ee33800ce610d3c002a0842d2100009880160804d33005b8c801a080058fbfe6b8817e0805c3300042c80aa0acc3ef00000880a807893802a60807a5900c584802e08003290987f080263521240010318b7c00060815ef9002718807808002930a71a88006886fbc001e02efe0002a6fd5b400328b4a38003a057ef401b008000fb08001f704c3a501ca0800185080032b01cac100721b2e4c008208059b3023b388054080078d4ebcd0801a,
  0x800ae5032e58805808097cd005dd8803c0802ec10050d0800c801798000e02477c001008e41ff000024808a03b3e80204080059504980080ec08001fd080076100789901ea3103a400e4130fa4004e34b1b002300d241001741d0978002408079670045e0801008027e30039c0802c07ccd800040a086000f8032050001238441c00040ddd3c0008080020b0763cc8040080536301071c8038abf0a4005212ace00026080a7fb00193c805a08a0b170000a08190080000b1ef000837a080170901e514804604b780000201f58c001e0800b1b00cc4080100814515000ea08018174870001e023f4c016e01a71800e008015c50013a880280802f41001a2880de082cf93000084804a2d5498000a155184008c080fef300520c800c7fbd7c003c03203c003410b7bc0164882fa4003c082ad670001ac84d2080ff07001350805a,
  0x800dd50078c48022b073780006022c740038081c8bf00010480ca08010a300277882a00d1478048801c65800060800269102304805211b3380014080187d0023608010080002f08003590aa041001e038364006608006f7003b88812c080009d08000e5022ce10008abb230002415720800121d819c001614a6d8005408017952a69908020080efad0002308018a27d6000cc0801e130025488024080210d025c40836c08000fb1ee4988012080082900d7a48042092e1c1000040806041960000341acfb80048080b2130012788036061104000617bc500014036e08005808001f704c908800c0800259339120808a080d9a90041ac803001f2fc006e08356390000508270068870001008052c70053708008041fc0009a0800ed53d0ddc80920800e95004c48817401db00003c08750550000288034080134900846080661f3aac0032080a3af0002f08064080017b0188b880c8,
  0x8011ab0d3630804e3c0d0401241a5cd4004a06b21800240800dff51f8b08004080024b0d5e28803608314bf0000cc80720832fc500004880260800ec302e2d48126601600001cc88f0802300801c5502efd880060816ef1000b9c80160d5b1000300800959001e9080b01c6430002258c4940156080975d00ca808012080215b00084c80860269f000840800a3d002e78812a1036ec0006080080f02da0880060801c990009b4805003bc0c003c08008c3014a1c80960813c690008f88030080b449002138801c080008b04a100805a11ec5c00c6080161501164082720ef3ec001808079010077e48016072d8001e80801e49015610812409b4d800f008057d10138a880146983e0002808019a905cc108002aab42400300809f7d00042480c60487a000d267306c00720803afd0018b8802a095a02d00001c800a0801697000b708078080260f002640801a080c8c0018,
  0x8001d380cba4801413b014007832e54c008ab91f580036081040b00031c801208047c3001298803042b85800541d9620008a080042500696480960b77a003283d179000180c4f20009206a0640006088f30004e08001cf05737c803c0b2eec007e0802065005920803608032b300197c801c080051b006dec80540807dad00974480560be2080052836a540002080017f146380822e02a86c000a0da2b000c608007d32c883c811a081938b000bd08084080069d0048788030216138005a0802ed301b9b4805a08019810031808002094de4004008009a9102e0480a4d352e4007e08007eb00f59883d65b737c00369653a0009e034dd4000c89bd5c00540806f1101a83c8078080055d041b4c801e080184302024880fc08000d302cd808028037050000808003b91192a080160ab8c4007a68d700001c0801a51154c08808c,
  0x15b5ec00080de6bc000a0ed840002008008a5270500802e0803661008afc803e04b788000a07feb4024c0800427003a5c82d8080033700ed3480a602a48000325329ac016c0809505001434804a0800ffd02c3b08016337044003c024e4c0068080010f010cc4829e080e5a3000c00800c0802821074a1880260802327007a5c800c0802eb1008b4c80460801f6704e13880140c1250000a080008b0ecd9c804a081e209000f088024081e3ad001ae0807622aea400247a478c0074080006b08001851f9e4d003c08022bd0049348048082277d00007484ae2fbb60005408029d701f21880060800dc9003ad4802a081036d000138801464015000945b123800a2034b9c0006106ba800200a0bb8001e08002a102b96c8058080403f002874804205fa18022268784c001411c2f4001e08006f104ff6080663a2e2c002e08002a50094f88006081b133000fe48024,
  0x800359013780801e080402b029224808a01c850000a0801aab1509e483a208006fb008a188020080079d042b98802e0800fe9214b84805c0804c0f004fe48006080170907b5d8800608008050127e4807c08059030045e4808c032be4005ed91a60031212999c00e008020e3057c1c801608055f3000330801a08058d3000d8480460801c730086108014080003d08001b764d549001808dc189000058806a08030bf00713480300260f400f2161a20005a080a30900026c80401ed08c000601bc60004a7363b400a001c4ac008c08100490004048072080153d000d90800c080179511208880300800dd5032368810801b098019808001750126888360080080f026f388118a5fe28003c0800871006c30801e08083ff01026c80065f02f8003c03921000d209df4400961d33a00036082c7c1000144800e080aa95000158803c02ab6000600800b290014608010080002b12f840806802b0f00046,
  0x81e38f001188804208000891f769480060819a930002588008080078b98c3d8809a08011f5045b7c801208001190fce4080082b9ab000a032fd300038080009d4ef500806a056d24006803f16400d6080ed110053108146a6966c0006cd3fe800662c4314003001c37c00040872afd000084801e36de78006808512dd0000e8801608002235010cc80020d74e8001c01f59000c02fdb70004e080055d003ad480202a373c002e082b7090000d88408080569b00c1988026081b5930000d4804007f61400023223180078335728021604304c02a40800059b6384480361db5d8006e037bac0040027b040030068de40008027e240054080368f00268c806a0806085003b4080062beaec00140801ca50b436480b4080101f009a54800408001070203ac801a301478001e04801400240800773007b5c804e081afe90002188024,
  0x581d800820e289c002a08051d30009c0806c08014e70d64e881b808035c302b13880786a97f800120801337008f44802208002e30837608024beed380072050e44007e080067f00934880960802fd10009fc8446073c4001f00828c6f000ba0805408002b308002cf007c99003827615800060800aed00218c801e080013701588080f008a35950000208058080063d0047108078080017f4e4b00800c08a5377000018803808005270200a8800c0811da70000e0801c45b6b800fc08046250003f0800602abf4002a01ce3001100802dc705533080a208002b3080032b009c1d002e0801c55104cd0809e08002f500bb248018355c84001208228000180800683106e50802208297b9000c9c80ec08006654385848010080019900c60c804a0800b9933638080a608007c900af1480f00821bc50004748054080052916509c809208001079d54b885d408104e7000120802ad60b54007e081452b0000f080126430a400380a214c0022,
  0x802b99000a208078b99bb000741abdc8003410001c11c8d20823008001677f4440804c0858b6b0001c8802c02c390000a080297501544480428984e800d421b83000a81720c000600802afb012080802e080016705984480368e5a680086077be40028042e3400320804229011668816c0802c35000de0801e0808b5d00039c80200800cfb007304808a08e27290000108046082cfb100036c80c6023898004e01e4bc003c080014bc54c5480c20800aa962fea08058080001d08000250de5d1002c0224f8000a0686c400e00800359007cac80520800277007620811c706168048c459e9000781482e00048080008938063080460989f4004e0801a2f00103880a20807c490002948054080124700e70c8008082061d00010c80d008001511332248026080d7d1002780803c401768008208001c90bf12480020d84000034080661d00a7b8804808004b10033d8801e08005813e3de4801a,
  0x800aed0019b880460fcb1c00ba081a0cf00046880683a1db80088080014b41c1d886c215fac40004083a03300069c803c0807091018ffc8006080048103f6a88054080026509f6c080300da520006632b764004e1ba878001e1ea44c0032092efa7000028802a08882d30000ec8028080007104e75c802616f6e80012071edc0034080008b08001cd097a7d0014080094365f4148058034e240066160f0801ee081a1cd0000ac815a06b418006c01a61000680ae080001608009590821c48074080175d0ab004801c031dac008408000b508004c101476d032a08005814ddf78802a67a784006c080015d08001fd00bff50048080062303d05c80020800f0b00170880880800259688698803e080033d00632c80780945b7d00001c80280ded440008027fc4004e080022d6303e08036080029308bdd4801208bb0d3000050807804c5e000a008000c508002231a496102960841be10000bc82a608002d702e5688004,
  0x823099000ff0800e043934002e7a7df8002a0e823c01a002203c021c08018c111d28c805e0808d37006d508060080378d0052b080364961ac0452099c4001744fcec8001c08095f90007208110a3390000040586f800125871e40020080b89300014c803c035b9400040801fff170f648048081460300012c8012080700f001620802401a178002685628c001c075d140018080ad650001ec8074080dde7000a64800408ec2c000e03921800160219e4000c0800ad904c134804208038650021f082760803f7d000cb48362c03260002435ecd8014247615400308e4c34005c08378ef0000f48066080052f0157908072b2d744001808021fb01d66c80d806802c002e21f330003c080134f09f6d8801222f74c00ce0807e41009b1880486c8518007c08038d70192f0802c0b8a18002e09e4fc0062,
  0x7843d800242dd930008402529800d00309a80068080065b00306881140a7170052608521f50002dc80240807ba10049bc80b007b28c01f215ef18007e0804d6b000c5c801cd01ab400060369a8000617fa24001208000c5080024b02abb9006c08003a9d00c50801208022f70069e48072080012501e828800c10d67000320804f85000a84800615f7c000b4080028703d2e8800c36cac0001e08ccb2900001c80100800a210066fc801a080002f0800067071651002e02cb8c000826b804004c96f11400060803e630212a08072144abc001408359400542fb474015a081cc4f0000a8805a16a754003c474fcc00d208009a3019008847c08005152e8a30802e080cd3f0008dc806608005bf01c9f8802c08043f10011b080240801183025aa8803c0800e7d02bed0800c0b1448006602c7dc0036080166d1361608040081774f000420807e1284cc002a,
  0x8003591bb5988054080a04f002100801a0803a030008fc8004080020b00ae3c800e804ae800428499d4000a08015490039f080364d9bec004208000e3050e20802c08007b5002a88800a2e1bbc0024080321700372c800601f4a0000e0366d4003c080a9a3004dd480a608002a50106808050116f200058080009d080024b04b391006008000d305e2f0801202507400a2080623b0043c880aa0af394013208006a363ac90805e080095f004c8c8012080099b3207f080d4048478000608201e900044c81c675b37004564028f400300800e7d003c6c801a377510001e08034bb00187c804c080017508004a901b2350024588b1c000c50dc9c007e080892d0090c0805c08005ab08005c9003ae900704fe588009203572c001e08011e7000fe8808808032f30005588012080003b03fdec806c08214b50015cc802c08000590d4ee4803601c028006a31a2140012074d000062080d5b5000fdc8072,
  0x2d34a4001237063800920211fc001637db3800860800de5021484805a080194914df8880360dc00c0010025c44000808003370229f4804c08008bf04ad9c805c0807861000e2480580bc51401be080f13d000c40806008001b1080030102968101cc072498015801b60800180849f4f0003b8804c038fd0001415de88001008005570144d8808c08002bd00c710825208010870099dc828e080628d000a9080160800ceb7cccd4802a9151500032080c21100019c800c0800427019e7c800a08872d10000c0801e08000ad0800337033f2500180cdfa400681c061c000c3cbbfc0028048c0c00120823a3100013880c608055c004e080e2c90009f080f605b9d4003820371c00760fe0e800540800067080010f06dfe1019a08110e30038bc801e08059b3008a50804204a49404ec0812dbb002824816e082d493000478801e080152b00144480223363180032035a1c0016,
  0x89051b000094803c02280400180802c69001eac80100a6d3bb00000c801a08062db001bf88030b00528003c0a44a39000010805ad5f074000c0933cbd000014806c02bd4400c408024d70045cc80d86a4c1c02c402e79401e608017a502f22080ea15c18c003e1dd170000a08013072f74d480440802513000e6c803c08017cb1964d4801804f37c00301086dc001e088a9b9000050804e06263c007208002e70937f08012081c7d10003ac803c889dd4009008566050000c48010022e0c00aab37f4001ea0201fc002a08bdbe700001880060babc4002cc6e704002808004d50033fc801220b5c000c208008db001ce4805a08002d70800355005139001e332a1c006c080028d0092fc80423d2d1000280801df909e0a081640800c8901f898809c4bfe6000f40928f83000018800e11c1ec007e0cae20030a0801c550046d480a2437fe8001e,
  0x8001510172c8805a4d64e400320800fef0015e080f0080026501d7408064080189d0014288374080109d00295080d2080d567000fbc802403307c0022080fe41000360804a094062f00002c801e22f3900022b77fd400560800593085ae0800604e33400600de97c00160da8980026080332f00b0a4800a080088300232880ea080092f0036b480d208c82e10000308042080170f006c8480440801ead023f6c80f4114dbc012c7fe51c004408000e908001cd02623d00a8199ab4004808145630026fc80a80800c77002d4480ac02cd6c011a08008510af5c0801a08015250ebf6c80240fbc74004c1eeb8c00720801d9903bf5881088ce39802be0803b890006cc803e3a6fc00006045974000c080003508001610916f500121d79b8002a0807a6900134c80841ea954004c080207d003504801808ee9c001a0808ef7010fa08006080a2c5000404801802d2d4004c4809840014,
  0x281a4800b0082df7900029880100cd3f8000e04f16c00400800a75001674801208000e5080032b042c4900200807dfb001e68802808001d3021d08805c08044a1029c0080a008007d302994080541a1df8003208017a501ffac8034021b4c0018080366d00159c801e10a460001808002b30152d0807e134d9c0006080b71d000bb8804813d478008a038874005c243f64003404eec400a8d3b69c008a16a580002a0800241273894804e080013708001fd01d5b102344aa82800b4080e7dd0024c0802c08114dd000238801001ae3800f00800053080073704b769003808001cf0dbf38804e6b9c2c000668b85000402465700018080ab89003f6081fe0d8894025e0802285008dd8807e084dbc000eae6290006008013ed0625d0803a02f19c0014080419302187480160807a9f000378806209672400de710608000606197c00722b49f80010,
  0x80824f0002488012080abfb007394806008f4dfb000044808408bda1900001482c4093d867000034816e0803059002ed88006080232900841c80220809c7f0009a8805a08038e3003a4480180806187000a5c8068044a4c0046080263504c1e8801207e0cc0012051a5000680877b1b00002083760a24bc00ba0fb64001621b674400aa0acec930000088060080009502c428803c080015108001610276710076153b0400601d21ac029a9cc210003c080033d005e6880080818809001198803c93e15000300800ce5006a9080584ad4800018080024b080044f013d11003e14de14001e0a1c78001e08709fd000074803a08004455251088008aa66f800be080029508003f10085d5003e1d2ee0001c0801645093198811002e6b800b408009237e1e20815c5ea5d800d2081abe100008c8366356218022e7a6d4c0004086c09500002480420802a01050250803c0802ea3049a2880cebc9fa4003a,
  0x80704f0002f880a2187aec00c0025a7401f2558fe002e208078970085348034096104b00000c801224eaf0003c37def80012aca9ac002402e3d4008001f2dc00a6080004308001af04356102700800d21003a80803e08061550036148030806ce4000c023aa400460cc00001e80809da5006eb0801002055000cecc154c001c08206990003e4800c0aad3c000637a2f8000c08000c7316200800208dbe8f00003480248fb894019e02772800dc04c74002ba3326fc000610000474492c080220859251000174806214ac58000a1db4c40008080122b3f31c4803c08003730086fc801ed3b5600028ab04b000481b9180004408006b901b65881240803707018e70810808004090417608312080154900b0f4800c0801a2300ff9c80625ef7e0005a080544102a9a480363e3480005e66066c004808000c101296c800e,
  0x80035b004788804406625000a20803feb001de48094080021d14d30c805009a24401ba04e63002ee42414c0054081d4130002ac853608ae4bd000020800a4a0214001a080122910c2688046804ad400020814629001568800405ef8000240435a8002a084f24000208000ad07e3e0807e0800abd0359e4800c0800593002efc800a08bab2d000048800808000951245f8803c0235f0008e080687100618c806c080099bc0b8a4805c0432f40006cc2548001e3636bc00840ada5c0046080077916b6d8802008004432f7b48802e1d3a9c0036c830a0008008001df080089f009e2100ca08913c03ae080f2b1002b5080d81b990000c2020b1c00780800083080009d154595019e03a5d00084080368f00d138807008002413ea2e8802408000b30595e0800e033884000a038df0009e2f15d4003401d2bc004208000bf018648800c080015100fc308014,
  0x739278003808009ef0529b8803c08003771ba58080780819a89000f508028080089b2f364080480800bfb008c7080c6081af170013ec8080082206700014c800c08006ad00ce54802808048b9000b7c803e080016f00d9c0804e08001bb2dd99480700801acf000a2c805a08098b900021080ba08014a12b665c817604ae9001683b0d20003a080025f005eec8080080135d00173c80220806f2f005da880023d1b94001c08015d72e166480a8083a8190004ec825a0e7ea800dc08000e30310508002bc155400601366f4008e0803e33060930804e051cfc005028740400b4085ccd500008c80280b232c00e406768c0234046a34000808004fd6013b4814e080020b2dc18080b4080067f031b18800808034af055c78800c08009490c74b08036bb5c1c0096082839f0005a880060801a2d01613c803608109e70000e0800408001f700aea88026087a0a700008c8018080048121e284800408623cb000054804208acdcf000030803c,
  0x200880002080456102f0bc80280800509003ffc8026565ca800100800755030be8803208011ef0feef48022080023905f8b080145f5d6800340801159076f20817c080125302c1c882e6082a48700014480ec5f00bc000c0404fc004006d8cc00b4080048b0076ec801a3af610001e08004bd022ed4802802f2ec0086080abc1002b78802e7500e4000c02a9fc02d82052ec001c318a14001a080b9e700429880e2024c0c00022077a0000687eabc002e08005a70eb338802402c3d0002c080052903902880cc080002b579f80801008007b54b53a08012081c2c700072c8008082c1c7000604801e5f4fb000340b5878000253198c00f0080860900712c80101a14a400e01a461c004c080017f08002d70192e500ea080103d0249d881940860d9f00017081ae0803b39000d748038080016701f73c801871ccec01360815cad0000d880c20838aad0000f4826e,
  0x2150d000605bd2b0002008001c90d7a5080a22b0dd4027608013c3024260802e5a9774002a0818bad0000f080808c1250005e400aac001e224f58002a11ee9c0024d6a40c003209abc803d80800bfb06e158801c0800fd15357d081fa3291ac00a2083b3c900020880462ad08c004e080001d8479b0806008000e908001d3047eb1005a08005ab03879c8036080060d2721f08038100005303d060804e08095f9002654803c0826b5700055c811e0312f00084765b880174146e20004253a2c4007a0800043080020b142149005208003c73fde0c8002080028700c340801208003d1006064807008037ab00fc9c80fe153040007c0967bc100001882ee08012cd00273c801408336bb00011c822c096174000c09d0bc004a02a8c000280830cfb0001b08008080064d002ce080c0134260009a0851f400201e6c5c0058080319900054c81dc085e5d90002b480d6,
  0x242e8000c0859a2300012080560805f65002144805430e32400160805a0d0002a0801e02cd3c004a0479b0000c286298005e0800b9b0b79b48090294b1c000608032c9011eb0800608000350800049066b35400c0801c19000f6c80660cb82000b008013d501e8c0818604af9c00220801a1703627080360803577088314803803e59c00f0080026911cc2480105b415404ee2bb3b8001c260700001218bb8c000608001a30800223008af1000808004c108004ff0031c100420803e2f00149c8028080004304569c8078292ecc00020600b8001c082ffa700054080140810957000cb880340800355009150809825b500000c080f653000ad88046080d1bd0009cc805a08017270011e8802408002f9033720802008b0a000580810cd30000f0802a08224710007ec806c08066e300029480360a42f800360801085007dc4803c01bd5c000c08008711886ac80120805e49000b58802408007c3005c108030,
  0x2495001981705a000fa04c6a40176031fc000060e7cc40024080260b001474802e08003d702a5d080c6122db4003e08001cf007cd8800c080904f00419082e6080065b002e748090083f7a3000444800208002c5026c00800a028bcc00900801393001f14802c01febc007c08000e94824cc80e4dbe4e401880effe40012080108547798080160800a6700f1bc80ce0800cbb0130b880fc08017bf28a3c08064081fb31000168803206dde400c0cc8dec00be70597800120813e4000c08011c3003c6c80560809bf90010d080481e96a00046080052900b7fc806812f814005408ac8e900007c8052080031d038478c0e408005c90632d08050426bb000160800a394ed284811608010bb1b359881c80800f95000e98800609a2019000014803408434570000cc80e40803ec9059a9c81220800503ab1378817a09479c0136081fbd30000a881f4044260002a08014bd02d3ac800a,
  0x80269b0010d4804e01e8e800e0080efdb00582880060801609014d5c807c19fefc00540812afd00033c81080808f2d0009e4804208017a502ce688074049b70029e08004fd013bfc805008003e506d73c8058080016108003d703caed001e0801e890008288020901b2800b208011a74d2764803808dd48f000034800a264840006e0eb51c014408021d7001dd4801608ec0fb000030804a08008ad07868c8018b66b1c00120aaed800222807c400a8096219f00000c806008005db07e444801e29cb68005465cc100026080015b02d44c80760800805010188800c080408700b0408044080055700806885144bf6f00246080092b1b6ffc81380800283006c6c8014025754004207a9c8001e08001eb05e1fc80060e44a0000a0801a3f001c7481860800815007e0080180cf8d0004208006490040d4801208002952d622880aa0834b97000574800c0803983002b24805415a68400a008039dd00255c8002,
  0x808ad100b988800608005cb01037480fe0b3780011e1129d4017c131d5c0030197bcc001008003473e7bc485060804d5901a2c0803c080258100d95880363a8ca400120800f4f0472a88088141858000c080006d034ad08012141384001e082b193000210805a73b4ec003206a868005a0bbabad000004801608024cd094278808002f2580318080b0fb00057881840800b9b5c9a008056080107305996c801c01b93c001e38d120001a083a3ed0001248004077184001208027b9000780801251c06c007408078a1002cbc80180800b6f28190c80ea080c149000c10851c08da97d0000288012080b3c500b54c80180c9ca1b00000480280baa1400200802b99012a7c801003e10c002a08fb6bf000060801e3465e4000608041ab0052988066080074b2b12a4801819551c00a8167a3c000808005cf0577c48052080002f711af881400dbb18015a02607c0018,
  0x8055a9000808801c938d90005a57c144003c596a54021208009c76de0e08268041a3000f0080064100fab080020800c11015d4c8046080014b08001d30a122100660806ae700114c803c7ca73c0012b932c800300801afb0631f880140515b0014403f03800520803cdf00050480ec037b7c001208578ad000038800aa8d9ec0018081b08900017480500f913400be0adbc8006601b564001409cb8c0012b961b0001c038dd8007a080e431001c7c80a208001b7036da080060801ee300107c802a080fadf0006808348247fd0011835f1c001e60b3634002c097e7400b468e2d400160800c2f09c2b880e4080044520cac08066080009506528c8018080082169bb5c80aa04b8900048080025f010d60801e080d2890001cc803c0eee4400220805a110003d880600853a4f000348803c080269f00357080360803f410081cc801a01e3700004,
  0x8451790000a0803c0800c6d3c65188066080101f09fdac802e080030100f180800616babc000808003130342dc805261f5c0002c982c880036b73f8c005208003f5108468804208001f71a967c800e09ca81f000008805801d0e8024c080007f08001150d7eb1016243c4f401da198738016e08005d107f89c801a2ccf68001608099cd0001bc80140b40a4003a08009a901b120800208007cd017164801e1292e0001e0813f250001948006080079f2278e880102174b800e0080b3cb000268805a0803775000ff480160ec0b800140800209067570806c880058008e039e7c000c01ccd4001a0801da7167a7081f01af43001b81a51e0003c080afcf0004a8802e0801471002cc4804a6714c80196cae324009e08003b30176f08156080005308000ef0798c50112080025707818080f889c7d0001c0806a7b0043088068080762d0017f880d6049d64001423fd8c0006,
  0xb447f4000803dfe4002a06eb18003c,
]

theorem S0 : RSFrame.seg 52999815000000 52999815997954 0x414504000111505115140155141145514555154554145145045144151145154145145145545145155555555145555545555155515555155555555555555545555145155555555555555155555555145555155555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555155555555555555555555555554555155555555555555555555555555555545555555555555555555555554555555555555554555545555515555555555555555155555555555555555555555555545555555555555555555555555515555555555555555555555555545555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999814991808 0x0 D0 7550 = true := by decide +kernel

theorem F : RSFrame.finOK 52999815000000 52999816000000 52999815997954 0x414504000111505115140155141145514555154554145145045144151145154145145145545145155555555145555545555155515555155555555555555545555145155555555555555155555555145555155555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555155555555555555555555555554555155555555555555555555555555555545555555555555555555555554555555555555554555545555515555555555555555155555555555555555555555555545555555555555555555555555515555555555555555555555555545555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999815 * 1000000 ≤ n → n < 52999816 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999815000000 52999814991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999815 <= b) (hhi : b < 52999816) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999815 52999816 RSData.cov b hb hlo hhi
