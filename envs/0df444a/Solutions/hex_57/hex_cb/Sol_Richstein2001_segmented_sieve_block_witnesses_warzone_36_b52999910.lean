-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999910
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:26.428456+00:00
-- url     : https://prove2.me/submissions/d6338f4d-a8c2-493d-aae1-67493d707b65

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999910. Every even n in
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
  0x4936800f21de9c4001001af640036080078d00487880260cda8c003408006bb00489c800607a6b8003c08ce30900009080a4080092f0019d8805808d10800200dc9a800422e55b400220800e3b1060b08038080042d004ae08078080163d0015108034080e8db0001688086081864300009480308193dc00463e9250004e794154007a5712800070c75120057c080fe4b0012a880480801e2b01f7e883e008002a500dd08802408000b50800313089871000a08057a101b9fc803c081ea43000114800c04b47400500800047080010f18a13d00125b8f580040080011b12dcc8805c1cefb0000a080166f00621c80061cf890003208258d900008c80360ee180001c0802ee7009d6880029690f4000608000c7ddd8a88040080029506df68804403e2d0005808001a508003a900f781002c08036af0483588036080107910b3f4806a0771d8003806551800300236d81610,
  0x44c2c002e304c50000ca4deb80018083a2b5000048809c08125db0000f08002096a84002a04a39800dc080018d43c08080d85a6bd00044080cb03000ce8800c53edf0003c080028108003ad025469000a06930c000e0803eff0008688022094bd4500000c802c080075724565480705680a4010a2111780478097968014013fd3800fa0803b1b05b65c80720c645000021914640012b238b800340801fbb0018608044362ac80042313ad4019e08221b7000088807e123bec00720801cb7001708802e08008a50031448054080285104e9fc80141ab37c000a080021dbc848880200801127025378805808008bf424188803c090630002a37b66c00120906a80054080116903e430800608030a301ba2c807e0803037000d688012094da8700000c802a08859db000030804a445cc40004080364f03e64c80144db07c05b2080052f1259088208,
  0x80017b08001cd09b6c100660802e1f0461e4804c0bbddc003208017a500219880726ca414006c0802d6503de3480ee03c96001ca080e879000af4801e080048b00a2508018082a4eb0001a0802e02895c000e080625f006778809c0807c8b000650800c08022bd001b588046042f54000e08000d3080055d01c1510058080db31007740803e0815c2300090480460bcdd800aa038e3403061048580010081ed21001578801808003130e47f880ec080013313cb1080c40800b5d0ae498826c0805b19003a70801623e0d4000259302000220265a40072080076d54c4f88008087343f00011881a43b402000820800683004164800c080022d00cf84803c0813c9300053480080823d710002bc80461c7af0004a08044ab00721c80c6080b62f001610802a0800a31001bec80f4082330b00132c802454fabc004419412c0034080006707943483d4080064700e5cc816ea207d800a8080b28b002e48822607c23c0068,
  0x87422b0000a8803c0801cc900cd20803008000710800139699cc100503cc8e0007883ddf0004208a6a4000401e7ec004408000e90c8a6482700801a2d037c54846e03ba20004208a06510000bc8028080060d768fe480aa0706a80042080062b057f94800c535d3c000a040a28003c0800d13007e30803c080526100145880803864b800540800bc30022d0801008004cf6b5ad0803008006cd01c2908014062d280052080082724e1cc80720805a0d004a40803608002410800823007efd00200800cf7035e1c809a08051e300a1a0806047aae0015c08001390140e88264080812f00db60840809095b50000308042097b235000024801878a38c0006a3fe90000204ce8c001208afee30000b880900c584800060801c33000e148084080edd9000104802208585f5000030800e080ba790088c4800c0e4ee40018024974003a18214800060541d4003208002b3008a08800a080006d08003c704fa35004a,
  0x3c25400042d0d74001a08014bd032d88803c0802ff902c5f0801e080051700523c800c080296f09ce3c80300860fc004c080095f005c0482e4080314508405c8064132dd400620a16305000010806409ab180050080006704dab8808a796c2400300805d170012c4809a0820b91000f6080320930e59000034801c080049305cae4c0480cc12c0026080022d00827880583829c801dc0800f95009f4082568aef6400960800335111b58800610dafc003e0823ea30000a0803615170c002e02bea80090bbfdb8004a0806c2b008b04803c367564007008532790000b4806808019990afe2c806a2fc178014a73143c01b0097386300002480bca855ac005496d6fc00720a378890000108042080021d5c459c800607e5e0000a080007f080016f1ebcad002a02662800440800a1314ab908036083214d00005c803c08aeb110000748060080166d02455480460396c00054,
  0x81600f00084c803e08004499f8d10801e7af5ac005e7cd95802ccdad580004009a80000740800f5301c65880a02b651800422839bc0120ac5834004a08002c500968080520806e7700032480140802cad004acc805a080006111cf0080240807d090059d8800a0800be128c74c801408006a3003fd480300802ba301395480723d64f800ba167ecc00b8080636d0009cc80303ca6a4002c080064d02c0b480960808939001d9081680803dab005720806c0800eb7006e3880780800233080061f0077090058080187d00a0c880181feb28004a080018d2b56ac802a0811557000230801e08058c1031894804627a7b8002008161d7002c7881420800fb300aefc821c3580ec024c080234501413c801e08001c908002410284590008082514b000b18801e0801fd3026b4c8076153fc0037e4993a40026862b580004038550001a0805c87019ce4802a28b6c800ac0805aa3007c50804e63ac5c0038,
  0x807621000ad88376088ae59000054808c08000b540dbe4801c0834d830000fc8002080377f000868800a08037f7000c0c804a0800aab0082308016080092b0ba324804e693348001a0807f6300c704801208045af00095081e0041030004808009850101e080b408020690010e8809408015d70019b0804208b6ec003808007db03496c802ea6af40003603e7fc013210d790003606711c00242e42bc00120437280056ce470c00a801a174001e08023590009a080b40271e8000c08000c7080020b0486e100040802c930ae7088002064474003a01fda0001a08000a3080015d043b4d01ae01e930032a34296c008008019a9030c7c8048041c840042112a38005805194800201c5ae8001e08060e9000a3c800c40d02400961fed28003a080321d00074480800801db30068a480281c515c014a6e9ee0027009f0c00032039b6c0028,
  0x8001d300de94835208016c307bd68804e414f8400420800e8f0a3878802c080024b0093b0802e147c0c007e080002f076ea88018a6eee800602a631802f6084a6a700003480e80800b934bb34c80300744fc002c080396b03d90c801611d468002447f5e0006c03a6980038806548001e55a8dc0028118734008c0814d55000e5c804e378218001e1270540012080180701d8a88052087eddb000054801a74e22000ca080250700f834803e080354101123083d00800ffb010f508090080f961000b708024278628000604d48400180d02540024080127d02f5a48038080164502b3cc805a0817afd000aa0835443eb6801909a1e9800240802a130027f08006080017500e2ec801e0cd1e800181c19b8003c0802065002220800201fe8c000a5b1058002c0869b890000708018084340007e996ecc009608007cd0671688090,
  0x800b6f1c644c802a06790800de090fb41000024809e082cecd0000a0803c0801edd10f4c8800412ace0003208074fb000ddc804e0606e0004c08008710058f8802408027a700450081d4039d38032c08000e3157300802408013eb2591f8803a08506b90000fc800e082f0590002688006062a7c0004080012599c7a4803c08006fd01e894800c080010722e7a4809c080003b16524c801803a07403e601b89000c4a6840800b408013f3001aa0800c08004630a10b88002080018d22eab4802e0800043080014b0bf44900b0081117100015880060247fc000c08001a3084b14806c3ea4f4004e08005d513a3908108bed7e0024c346b8800cc5d329000cc080cfa9004b388016025c74001e1012b000120271ec000c0802303050c1c802a080011b00d6e0804e04052400860cbcf800b2043e6c00620801cb5016030802208000f14b4eb4801a08062db0014788048b2aed8004e,
  0x32da6000100800e9b5e638080061a214c0086ae0148001202cedc0066081e04d0002488672484b64003608044d70090e8802e090a64b000024804208022b7002148805008d0f810000288040080c99d001b18804a0801795000d5480180818101000734809601d288004e0800dbd00e0ec80040800cf10ad8ec8012080804700711080c601a0f4007a0800fa1003b5080660809199000394802e1b8c58004e08030b9001b54800608003c70800827004f21001e0808dd900999c80300818fc100153c805a0802c39000ab0805a08000b323b164801a08008ef208178800c0c0670001608072fd0004d4802a08001b70800281036211000e04d894007034f83c00200800aab4ca584801e080037304ea2880661e0b6c009008000e301595c80dc900c840098080083f0054c482a61c4908002e0d770c006270e27802d0080b8d5009778801608074e10001ec8018080a05b00042c800608004e101c830806808001e7008440800a,
  0x80013d05cd84804a0800049084bd880104f1328000e1eca24007e08006fb1b6ef080600800293008570802a171454002a0323080006080835300e024803c0809f2300625c80300800265007c0c800a0803c5b0340b0801e08000c702577c802044c80c0018030104001c080090736948c806c08039950439a48002081a2f3000130804e08054e90213f480520809e87006c30801a0ed9bc00cc03809c067808f021d00001c807e11a808002ea35084005a0ea0d800140801da5101300806435bf38000c0803749008be080126fd2cc005a080004f05b8d88072080591700a3bc806808e66c016203d5d0002e44a8ac00920800f0700205080580838963000420802a080043f015a14803208018c1001a3880283475f8002467a250003c08007f78ebf488014ac715000220813b610004bc80540812e870005c480a2333d80000e5354a400220835200140,
  0x9abd0001e08027d1062dec809a080067f0082e0811a0800eb90133d480e60800d0f00e96080120804bb304288c8010080a79500320480020802c09039b988028080c9df0015188032080c031002c2481e008007091ffb44832a08004d5d717708070080373f0005d0808a0802a9702277c807a080afbb004568825e04c90c004c0800b3f0e4b7c800e0386680052080013d0ba504801e080326b00b83880540832855000270804aa162ac00340807f19000294803203dc70004011ddb000061a9e740012080022d00fea0804a09b2cc00520391c8000eb14c94000a0259f80006101ff4005602fe400118080229f08511081ee44a3ec00ea0800c2f0050608316086177500027c83a80de0b400064aac18000c0800043080026b399b410014081875d000b48802e080015b0800511013c45004a6c8188002a0801039167824801208000e90125b0804e39b41c005a70c060000c08012411706f88016,
  0x68f5c8001e0808c1d0002dc8018ba4e84008c06cb540028080be6f000ccc80a4084b29300014c80960447b0000a080518f0005c480480879d5300006c801a08078dd0002a88046080199902d5648002082441500006880be08010f1080dfc803c0aa42c100000c800c085ca190000fc80120837d810000d8802a0ef2740030080026900a9bc807e0e58d800f203091c002208431950000c0803c0800065080006dbe1029004e08002b3029eec8032062a2800d80848cad0001a880f40802beb03429081e208223402ce01f0b00032247664005a08062ff004208806a0801f9700c72c804a0837e310000b0802a14bbec004008549af000114804808018c1069b7c807208023c5000828803c274290002408000a3acca8880500482d8008408f0e0003a080017f3202bc82061a362000160802735005d0c8012133bf0001a080330705ea848004080018500c39c80680368d400a86b30b40012,
  0x6e790004408011fb131018803c02b6700006080cef50060d4804208015d7004b8080820800a9f00393c802c0a447c00522ed88000200800f4d455d40801002e3e0004840d2b00030080671300885080cc08000ad04b2888048080089b13e198801adbe78c007242ae100042100009713ffc48012080015b0261b8833a080246b00e9dc808a08001070d4dc0828a04ca0c003a08005cb0036d880f00805b2b002418813a4c5f5c000a08009adc7a070803c01ae38002408001d30847b0808c052c88003c1c9a80005208032350175748038678e44002a5a4da8008e54462c00f608027c508ce50801a043d2c001204dc0800101122d8005c080044353f3e0800a0802e9d0856ec80089ef15c0048080db8f00044c8018689a4403ca3bdf4800f07baf0800143e1860002e08002779dbffc81221f7fc001e0080064732b9008004,
  0x80265300cd5080320980805000014805202ed28002689e5f4004608025930dbc9080ae39af740044b10464003404a43c0024080085136efac80c21471a800cc047000009a0abef4010e181830023011be70017808009891724a080603707a0001e080065300453c800e0256b800420822a7500007c8012083e4910000e080280800f5904f230804808000e30800337014ac1007208256c700051c80c8568c0c033408001cd01cfa480ae08029c304564880080cbc78001c08003a90357c0802008001df07580080c60802803003ae4802a0800209061b208004080005908000970287290074074590001e09bbe79000014800a08013ff019e6080728222340012080158f001638801a08077d500278c8048080042700d73c804e9c5128006a0804289004ecc80380805567022aec813e080004703cf58867601f764003808019ed075e74800a3235f8002c4bffb0005201e93c001e,
  0x1c0664010c0819cc3000ffc80a208055fd007b6081e61ac91c008c082c93b0005b4801206cec800540801733009a7080460820c7100078c802608083b900048880181c9d6800a001bb88002408002dd33bee08066789c24003008001393ff8f480da5cd5c00084036d580004080156b0323d0803018bd9000204589f00154080a44d00a54880500800ab50064b8806c0800649007ab0801679de140038080069d00a58c8106484db800664aced4036e080385f001d20801c5d9198026c080016f01171080e80817945000fc0807a0801e17161f9c8010080040908007730061450098b5801c003a0800047080013714bba9002c08433df000070802e02628c000e080008308005090339e9005408013df07ccd08042035114002805ccac001e0802737001500801e080120d0a3e3c80600828fb5000b7c80121528200060c0522000420797ac006e08008dd001f4080fc0804bd9007c28801c,
  0x800d85003e18801c02f1900024080003505af48803887a32800760809ba1000bdc821e09165eb000010804e080562300b54c8016021588006c08019a9006ed0801265c37c006c0e38ec001403a844007c0802d890045e4801208003d7047e5080320800fa3006be485b24671880136080127d24abb4800c08420d70001a48014080015101299480180802cef01de6c801e0800abd004870800a08643c00446249140016785c28002408005fb77c400807202e764006e0659c000300801ad501da20803408c05c3000018804406aab0001c080042d0f5e38803e0255740016080025f5c673080180800f2900552080f008000a7034e0080720805e8b00bf4c8062120d1800123581d4000a2fcb2000060800eb1289134805002c2640028080021d0b3034801a0c89b0001c08033070025c8800c1ac8e0001208014cb0245c4803608003e50f9030810a3304840420,
  0x806fcb002dac803c5e9954000a0b6550000608005fb2839d480060800641095bc880500802f270788488022033b64001a08003b300fe60802805b5900288039b400414050ec8010202f72400140800d1306584c80360807105007b80804001f200007a2af0bc00300800c7700d16c800408c362300002480260ada98003c08001c111eae0801601f8e40006080010105deb8802c086a700070080085d001fb08108a7e3e00032080a9370005d480180801a21008164801204233800a0086c1d5000078804a181e8c00545d9c6400880805c75004f448026535310000623a724000c361d5c006608000a3080038f0570210030084fe2b00028080ee039c3c019408019b10f3fc4844a0383d8002a2408540012080041b05c8f0800408e86c100001880060810339005ba4802a3d78c800020ac58c0082080013701d700805408068710163388038,
  0x85278003c080118306531080120801bbf006bf4803608017e10062408002137c44005808010bb002ab4803e080a06100061081540809e27000c7880c80800b9b0276e8807204a044004c3d308c000e0ebfc00066274444004e0801e0b02b9e8800a080846500117c8036d92be800240a33500098ada02000584a65b00240080090510c470801208bb70f0000248008080001d2c4b7480ca0803a1302d018802008004c10c9938809657c94c007e06c7000028080067f01d01081ce5183dc034a0806ff1001280802e080057711826c802a081698d002cd08038080033b015f20805e08000b30800761015025003e0800da300222880361d318c002207e28800263ca3ac0036dc09c0005a67baf40024080010103a3f4801e0c05f8000c080060d0173b0800608251d10003f4800408f96400264525900048080030500c680808a080044f06154481740800fa706334c8114,
  0x80144d000d0c80300949663000034801e0ac088003608098c300af04804849c1140010080233310368c80442b085c00426c66d0000a02d2ac019e4869c000de19718400020803aa504910080063777bc00060801ab101b75880ba0804a03001a54801c08002951bce4c812808012b91ad4cc822c08001e7009204824e0800cf70e96d880540ccef0001c081dcd500019880a208007131968cc8026d6c7c80114080430700f02080e20ab27c00080257a4000608ab9c10000808034080838f0144d8803e086ad4001c080c55f006cfc802a08006538a6390818e06f69400a008038c5006144803208052e5007b70800c1ee108000a08000c708001a3058b3d001a067a50000a0800409952254802a080026900d548800c031e9000568f8b7c00524c84200062c4982c0036a9dfb00196aca1e401d61d01b800ea09b66e300001c82e2269a8000dc,
  0x318154006a1d72b800ba1de23c002c31b83c001207a2a800b208b98730000b480c81dc02c020a03bd70006c0801d3f00278880660801607018e9c801e0865cff0000b080240562a8006a38724c000e034e5800340804c8d004650802ac3531c0008090434007201a168009408005bf252e4080380870673000070807c512418001208022670218f480663cd5a8001408030d7031dc08016080240b0089dc8038376acc00ca0800a490191d0820008063710002b0806c080bfcf001be880b40800529685f70806c0485f800460af62c005431ca3400420800da31acac08018080075701c47080ec08008f9003c28815402eb300036b1a344002c0ac04c0022080bab5000828803c080103909ced080386c56e0005e0819ab10006b482ea261070008808003e5bae100833c08001150382f88084080018500ee80803208003d1108b2c8024,
  0x80c27d00026081e60817ca100186481ea08183b300054080745577c80010ac1a480066054dec00380364e40064080109308c90480140801b2502b5a480060800329005d80804c080035b0302288096c9903c0030081e229000354802a083621500016880321d8d8c011808002394a41748066024288009e0ce7d401380943e402260804a0f009c30811408014e3081d98801808002f5006828803203a5f40058080042d0176c4806208003470ad380801008023b103f4e080301cc20000200b62c0005401e8a801ae0436ec026c0801003002f848088080134303105c808c574f9c002e2464e0013e080062f03e94c80240806bbd00a6748014596c0c004e52a9d8001605f8bc006e084c57d0003d0802e08000ef080051501110d002c1cd0d400181c3b2c00fc0bdbb4003c0800e8f5bc4e4829808002690142ec80186d8f3c000c01ae8c0044,
  0x80042d01a6088040080022d212bf881e8083b4801ea0245340032080036d08d740800a08009f5002c64801408005cf17f4f4806008153e500073c805e0800c410664988024081d219000fc080384fc0d0005a07cc940078080016104aedc803a080254f017538800c0812b87002ca0808c5191a80018089312b000098801e02d194002e128940007208001fd133fd480b608036110039d084ba08020c30048e480f2080131902cf088010269028008c0afb2001ba020e2c0008a86f5c000c080060d01d18c805e0800dd3126288800604e9e40036080056502b470804a020f9c0190459984002001e3ac000c0896d03000074800c205874008a01dc78005222d994004a0801387017e6080fc57230800ca080078b0d26b480960802ddf000d08806601d3dc005a08000b50f11e880b00800f0d1973c8812c080038b00613081621467c4009add36e8002c,
  0x811aaf004b30802a0802dd3001d4c8018232704001e85cef0001a08b72c004003ba0c00500253340028078324001a304af801cc0d8cc0014a08008f9011634816ab591d8004808026f50dc1c8806087aac8003aae71f40038080887b00596c8006080438b0224988012a5743c0018114ba4008408017b30aa68c80be9e7540013a2289ac008803b79c004e080521500042081dc0256a8000606118c00ae0808003012b8080186a6ab000124b517c000a080009706c13880140d72300004906cd8002cd5dd90000c1a885800220804ffd00411c81080812e0b003f54801408302e300045480880800bfb42b22c813e08024af10fcb0804808000fb0152a080422a141c003e93ea20006c03905800a0070f0804680733f800143afdb0002408012b52237188036080aae900c4dc802a,
  0xf7720002408016d322d2e8801c024c60000808001394712b08048042d00001698b1dc001e0800abd538a28804a080307d02e44480240801b4f0031fc80460b11b000ae2364e4009209e298d000010803a0389f401640e24240214084194500012c81047d017c037e6236180046081a561001e6c803608030370012f0808401afb8020008000b308005c901d6090034080032b0b71e0803203cdc4003a75a3980012080046306ed0cc00808006b9044144800c01d68c001c0801fb509b5d480060800fb3004fc880143455f0001808073e70003a080600801e6d0194208010080142100d5c08018308f1000420800bdd0aeaec802a08005290114a881d60bd8bcb00000481840800049052d648192080006508003c707b1210024114be8046a09b5cc000c4b7e040012080395b0041a880060913cc001e01e340001e080067f209074809a45e01000b405ae58003c,
  0x190eb00016080268f00072c80020800e870d6940801c08002cf83ea5880020813c43000bec803a37b3f00074758c3800280800edb001218811008007550058e882dc08011ab114800800a149cac0758cb2e440012050cf8000a0805b010004ec80180e2d3400060800b2d00ddb8800816cd7800060cf5fc00180a628c0010082afd10000548014c3e0a40024080268309c07c800a080399b00ca08801e080101f01b4a48044509d7c002e080004f08001cf1a06e9001248bbd40042080130d06d05080960800199080024b00f1ed001e080006567f158801a2bbc4c002e03bad8000e02a5cc005808007570416dc8002374938000a080708700027c80243d647c001437399401f6af1bc806cc080015d048fc080c008062e9015fc0800e08be7a100001c80840279ac000401b96c00240800b9b00b7848068133c3400062ef630000c148858009c,
  0x80017b08001fd05d9d50006084416b0002808022080013702c45480a83260ac003808038d5000f448016120930000e0801945000b84800608085db0004d8800c0800239009d108066080130d00c8848076091608039e080d43b00146c820404b59c000a0800dfd2586008044043138006a03d0ec01fa0e8ff000220c2bd40024c3b9ac0056a131c8000408082f10006308024080059924079880482ce6f8000818daa80012a3de04007c080146b000aec8024080109d016584806008004bd4210ec800608000bf7ce5e88050c7f1c800040801625139b90803206003400423d2b38012c16ff30045ab748e4001406e2f4034808004690202e48046080033501e1f88054082ad2100009080200800dcd003070802a08002690d12dc803a03f6d800800a21b8002e0800337006d8c8096080041b021cc0807298847c002a02fb980078084ac990002588014,
  0x81a005001ebc80060800df3003ea8805e02694c001a08037d5000e388022084c7d50004148074084ae400be08001a305d2a080da08009ad00a3c4804c08004cf4ea9d480084f01d400ac369e4c01b208023030050d8813c08001fd01f53080e01e33500022080bbed000624809808010fd001a5c80220800859003f18802008003fb3616188016080139f04890c804857c29400440801c8d00485c800a08000c549a4c081225fa9140318027f1c001c08005ab08e3a4804403820c00be08f9d000320800e171caa5c8028080017508001af08b9d54044080b659000754806411f19c002a08e0d8b000078808c4ac860005803d6500318025bc0007abf1604001c0796440012080018d012c908020330c70005208018fd00e43c8056082fad10002e08036127e640012080063d01883080300803a6d006a10809a0801ae301743c82b209deaa500001881380846c9f0001c88062b0ab3c000c,
  0x802b31005168804e080cf610003ec800c0e34040016031b18007e44775c0056082308f0001c08018080019100a5108048080ca9d00898080280800dab238890805c1e6e68005a07eebc0010964b0c00840803c9700c51c80440804f2d00371c800c4fe7dc005e0800971011ac080060800557227e14800e0678f80018083149900023880ba1f2094006c0808e7f0004ac803c54a744001e04c4480102b0ebf40046cf0be800180806dc30047e880c8058cd801020b40740646139b18000e08090c500dc0c801c9db00c0014070c4c002808043c701809c800c080566b0009848030080021d0086c48014080125f20de9c801608001070a02908012080011904ff7480320803e570011a8801e04991c00300803c1f000c04807e092da71000010809008010931fa890800a7dd984005a080065300820880180800c83073b4880c608195e90024cc8116cf3980007e,
  0x8009e3027e4c80ce09e015d0000088022080692f002f7c801a023f80002e080298700083480205b6654001004656c00c008d03c900003c8096c6cac80020066268034685ef6c0014091bfdf000014801259f200001608000c108000c50ab93d0068080103d281fd4800a08b72e7000090830208045ef000374822e4a11f000de128dac00180b0df4005208700000200628c00010d474e0004a0802a5f00699480240800dbd004424803c08049e700430480be0816c03000b70801a08021850012a480947f1a2400240800713007b3c801e080002f08002ef1d64910020da8e50001c05ac78002c08000a3602c608034239898002608006f1b2ed548178080025f03aa4c806608025bd000690800c0631f80078095b50700001880de08007e132f4cc821048a71c0480c0f5dc000608000a3045240802c0800dc9030b98805a5d9304006c1fce34002e080b951000180805c,
  0x7cc298001e08005cf00c5e480183f49dc002232be48001819d508000608002390635f4801a0802a83008c488072567ac4006a1406a0016e08003a904a13c846408029bf029f84829a080550d0007a88028080047f0dfae8802c08003a91f02e0803a081120d00282c80780800e71065fdc803008002771c5d2c806e19c580001c2a09d800360800b0300309c800808000a7016db4805208a2b9f000018803e080012508001e701828d008208a198003603b7b4002c0800065418c34802a08000670bb8d0805a23e304004cb9f9c400200801c1901285c803a023eb0003e080254b002aec80640831b310000e48134bf82a4002208000b5024f608008080534500b7d080240800ad9437f68837cbe16d0000c080136901c2d88056080357d0048648046080014b080015d060f01023c027da802be08116b300360480a60ebec0002c0811519001dc88042c0bbb4001008016db071cc4801208049d30035a08006,
  0x80002f080003b288ac100160800b514e9a2c801208000bf023af08050d93910001c08007370027188024080009507bb708006080011b080012520e4dd00300466d400360800883002958805a08f9271000024800c083336700027c8026338da0000c0807663019d188024080116f061a80811208000e50adc34810a4bd2c80012b8ed94002208004d5004f208006404e2c001e0802029005e98826608047dd02e13c80468a7bc000420801105018cfc800208055a9005438801208216410000d4800a080011bb0a780801a081dc350001ac801eb9c830003002d9700034080051126d378802c0800c1118e81080526b414400cc08007d300390c83e43b165401ec0805a1100858c802a080051b02514080125d67440048080db11005d548026c10240006608018fd001a148060080002f08004091e7abd005a0814225000280803008052a502b3a0808e080139300be1480bc08259c90001e4804c083160300072c80a40804bb501211c80fc79acfc001e,
  0x80534100844c83220805bf100bf588006031e0c00500822967000154801c08005ab005b4480020801a87001ea08028080003506e73080480414c0015007a8e0000c0575580020080d5fb0034e880240800e2f108280805405001801360804855030c24803208052b100224880a60a349e500000c80865a0f100070080006b3532b080249fcd38000e02eb140004b494140054081825f00009c800809dfba9000014808a62be38032a287704027c080b4e50018048202080e0b7000d6880028e44140022080033b012f00800e083c92300007c8016ccb5c8000e08135310002d4809408017b9001a3480120805047000ff0807a07f6f4002804d0f40006080006d024000802ab31bf400080bb6ec1000004800a272cb8001ab7da1400f460c204015e082591f0000b0816202b90c0084080055116813c8054865a4400f60dd0500076c89ae40512,
  0x8114b900371482e2095d9001c8061140004e0800d4f06f78c805036233c00420530000048082e7b3000050801e0800ae5015284802808000f1080010102f275005c062af400c445dfec0038a655b40004082de6b00015c81040802f8300183480840800a5700484480180a31fc0054140aec00240818cdf00052480540801a35003d2481061000065795018801e08004e1069564800c07743c00ba2c6b80009201cc1c00943e0c34002008193fd00031c80f408024cd009a1481d608093b50027a080360801d71041f54806c0264bc007608005fb00c1b081dc205b5801bc0800a9904fa00811808013bb00a950801e0b8134004a0803235001100803c351778002a0c8fec0046211f0800080800679053588800a0808563000a2c80c0081250500018c801e1bfb8800240430800020080063d00a840801020412000060a8d84b00000c80960801b2f00fa08818e,
  0x66d1000a0080489b00f3908038080052901bee0804008009eb0055e08030080028700cc008026109bf40058c2d654000e898888000602512c00160806f4d0031b0800c2fcec80012080187d1fd934807a08009ad563980801218379c02a00d2944006c40388c014408198eb000734856a081dae900197880460817143000474800209fa407000008803412c810001e08000df080026503054d0092198bb0002a0e0c3c004608060d9000390802408004bd008f58801808007c9002fe8803804b9e800540800f4301b2e080340800c411e16388006022d1c002a04441800120815bbd0000b4805408465590002c48060080004f211524802a0f7ae8008c08014cb001de080100bb2c000200803d03000500800a08016af2f5c74801808007cf2aa554806c08002f901323c801205dfc001ec080095f00c1c88050276428001e08008bf001f8480e80807e3500e12480922702680082,
  0x800fef00b484800c722b14001e2b1c58001208033d302118c8024081eae500024c804215c9d80062080116f067fc4809c31e7e4000c08025d901b97c8094025f74001401b2d400160800aab008fe885a80a7948001608018b91b321c80c296e648016608007618c9ebc8050085cc1b0001648094080028701ea8c80024fdff0004208159ad0001b4801019671c0036a5d44000020805117000604807008089fb0038c4801a084ecbb00008880040800ce50124208026080004908000612140e5003c080359b024c5c8004080336700f444802402673c002c05d7cc001008009230040ec80c0172ecc00bc0800f0700139c810e08000d3050c8086e80802d3b001e3080060800e1d09e244809e124bc8000a080181d00dd648012021750008608008593000dc801803d4fc003c0803b2d03aa4480166d3530000209c822d00001c802808005b307da8480321b2978005a080036d0567bc802a,
  0x800a57467c6480360805f570002a0803e081c27f000334805e08096fd002388802608003f102a5ec803007b41c00300804a6b00b70480162fd2d000302360700042080260f0ed384802601af80019067e5a0024c08030e50053e885b809511800500800e750027988012080098f23fcd48042a47970003c08044170023d8800a08093e500044480060b7018004a080158f00ac04801e080033708003cb0065390004080038b017fa0806e022d0c00460802be70011b88062104014002203111000140aa4c5d0000088030065bd800300805215000988800a020db4001208001a505b35080020801c8b0074cc80162bbc6000740f215800900f1678013604cf44059655c3c002a001ac000024046b68000c0800b15001660801603432c006c08166a30000fc801208000d320dd98805411cc10001808060bf0007e0800208001e7080050300878d00360863b0003a,
  0xa882a4003e01e2080034086dc99000090804e080102500120c82c008087a100034480721931500070080658d00c210820cc9d8c8023e0507b400860670900012045394001208082b500dd9880100800b152869f8801208000c5c1a01c827e08004690067e8802a08074b100040c80344cf32c005603764000ac08020330057188012068d6c000c02f61c00086b8744000cc916240046092b98003c080018d018f0080d8080913300027080840800d553a6d5880140ac7600016080016713593c8084327dbc0006359b200062082035d0000ec81f8080047f79e88c8016035a00016e0800c610426e4800e08006cd022e8880ae215cd400de0809445011350841208249b3000354803c0c9b04001208001cd082b90806c08074e1000f48803208001a5080020905455d000a0c1920002467b138000e28e99400de080010f0463c08064080bbf9004e488036,
  0x80316d0027b880c60800f53032eb4800a08003cb029118801257b994000c080f193006bc4807e08001a30491d0802c15cb18002e317a240054650c1c00320c1690001ec3f6d40028081d587000e04800c080adcb00b4e480600800313071ebc812c6b646c0176087c3250000b8803c01da5000280805e8b01b720801808001df01b510807e07e8dc011ca4399c001e08004c10080008022337e3c015008215cb00057c82f4080c1e100014480fe08001b10123288006080127906bcb4804e08000fb054af0806c080034700d4f8803a0803599022eb4807406295400b80802d890071f480060803bcb001e60810a08034d301bcec803a08001af0800293047599000e080ee7b005c84806a0804fcf025548802a08014330012fc80f808a494b0000a480045420940008224f5c000c080bd59000c048030053a5c005240749000b60801c1303f454801c0804f7b02f4b4804204e888002c0ce330002e,
  0x80273701d060803a07514400020800481043cd8803a03dc140032080003d049850809a080158f036e1c80140800d0f00398c806c085698f00008c8054189394009c08000a708000c10e4afd010c2117ac01b2080046900df0080600800095122a40803c0a5554d000008802e0ad1fc0006080015b094f20807a08003ad1c321c80160801607000cc0805408024dd0006a882fa8ae6340378bda73400140803ff1001454808208081bb014238802c08061870044f080240801a6b052298804c080010f322a7080323f7664003c08024cd031604803c05ea54001008002ab0980948066028bf0004208009c7002f7c80a46e55ec009c216c1c002806ba0c0036080023b1463d0805603b6d4002a04e4d0000c0802383023498804c08082610004e0802402a8880026080a7fb001b4c80a00aaa9c0026080006b0714808198029cf003ae01c4bc001827445400e2080001108001613cf001002c,
  0xd798bc000c0806b9500cc0c805c64a234001e08000ad159088804e01abfc001008011fb002e8c800c08100e1005a3c802005f0e40508049f5c008608146150018c8818c080097106c980826aa7129c0006155b60001e041fec00540d6e440010081bceb0017f48060080025901a0048002082bcc10002d8802e08313190000cc800c0802327002544802a08001cdaf7cd0805608150b50006dc806401b27c002408008150097ec8026082792b000788804808027d10ae8188004083243700009080600a3530002c01c568001e0c81fe70000048180080531d00046c80767a20b0014402473801e6738ad4049e08012d1061aa0803808113bd0010f0802814a2a0003e0803445003cdc801e08003131b5cd8801e4a87ec000c0800ce3001e7480120a8a70000408008e100e898805008018a7005008803605f344001e029aa000342261b8001208007bb01f59c807a,
  0x18279c00300803e1101c83c803209062000d80b053001ba0800a7f00722482ca03aa2800360254c4010804e90c00025bf958001202d7c400160512b80026237974002e08089ff0003f080140b02b8002409fe8002f808009d901cbf081f2080029519212c805a07e70800240269100002081999100008c80900800065080007f13d925002421a534003608015830071a880220bb1c4000c0800e5d001be480262b85300006903ebc005e065fe800e009be3c300000880d854656801725e77e4009c08010c903162c8056080496302c290800408001df0800305055219005008002e702ee8882e21fcd6c0154232b6c01dc0800dfd0046c4804c0835c5300033c80440405a4000a080454900e31080b497bc780044080004f7222c080b2080276b00060c8032080fdb7000ab8800c08008db0a87a0800408011a10049c880240800b3f010950801e,
  0x801f39018314800608000e9019ba08004080079d011b3880a2080676f00033c802c080164f015a8480be0800047080007175240104440251e802c602c3e401840801afb00518480661783380008080097724ff2880600800aab17687880780800185c249388018080025900e7e88024080025f080033b009761001e08178030018a48004768abc0006080560b025470805a19d664000eb9c9c000c40801a7d0193088018080d09f0069a880200800f17005758800a0800af3287f1c8002055270000c0ba398001e080008314174c8088080074f096a8c8002080ea430018b8803a313a1c002c08006d9006b9c806c081a3cb00040c80120822f49000280807808156fb0007d0801c138d980254081fcff000170806045c3b0021c080018d080075700af2900ca08001f7011a24803e08003a1005a08803a35cea400305873ac000e08006530165e8808808001b10ca6988054a63200001e06bed4003c08008338cb134807408089c30067fc8040,
  0x62e08000360800493007efc8026161cd8003015b4680028080351d0009d8809008004e19d855880ce0badc4013608006a104e750826a0bb64403f2080860f000358802204002c001a190240000608007b5228344801ec1b57800600993b8000a0801391048684800e22340800122591ec002e08005db0038288024d095c0003c0856e0d0000488018246ca8007e080094d79b7bc809e0803071000920801c080059f08bc6880cc084046500009081ac0828f790000e8801c080130d0c468080320a418c005a05ab18005a080028711e3c4822808140fb00034480ee0802287000ca8805c0800ddb003d3080a00620d0039e0ef444003638ab980034208680002c0800e71003a5880180801b05002df8802e08020e309da0480020802ba90025a8805e08001a30800517010ac50018c4869c007402084c002e1e0f78008608114f5000934806a071ef8012e,
  0x2f55001dc081245b0014c88012080061f0188b481067c85580072080029336b904804408005c9007b7c8426021190006a464ed4000c08023ef004a64801e080002508001cd610ea900500970d8005808036e3046398805a26af84002c023674000408008c31c60a48006082ca89000af8809e08008330033148064080006b08002b302559d001e0839c9b000048808c2935a0001e0504bc00587ac48400260809037000538800a47022c00244e3f9c0006080345501a7c0800e080094905d79c808282b120001a0800b9398dd0c84264707e0008a039cc404c802762c001c080792b000e34802611c8580004080125f000f908030023c1000925ea3ec005e080665b001110802608020ab020cec80121873c0009a080011507572c800608000dfcf180080140776a80006083504500004c80100800bcf013d94803c080009d01ee4c80120800463ac18b0800c344388003c,
  0x82577100006c81086fc15c0032ae474801260cd724019008ddd40044026944003a037440007801ce90005a09b8f8d00000c8006025050003208356b9000434809002f41400880300b4001408055d900a69c8030080f5210013f480c41c46f400c036beec0026a96d6000285ac3300048080003508003971523410044130988002208084af000354802003f904001e0e2c880178039eb800122d1bb400ce080bb6d00063881000f64c80108080d4830010f884e0070c0800020804c0100c50c806c0f45bc000c42fcbc00186c4b1c002a080009716d00080340801d990012d880240800a1f008af0807808002e3040aa08072082161d00141c809842fcc40042080b8eb0007a8802a0dd30c00583f0cb400141b745c001cacc5cc000ed18298001c08007c3103dd0808c08a72b70000288004,
  0x51c2c004855f334006608002f5026a1080d808032c9011fc082320815e99000c6c842e0804d2f00370080f4b4f318001813b6a80024080017f16cc20806022416000262a7d3c0004058fec00800800b1b0037b48040082169d0006e48050080121f001f3c8054080fa5b0022fc80cac93330002a0800d1f7fd37c8032068458000a0882489000024803208001250eb600802a08871ff00001c802e0802f29002670801408001c1c27f68804e1ba41400b4080511100034480880801b4f036594809c080001f5a65048170080015101904c80840822b4f00044c82800800d8d049aac83e602d8c8001e01dd740016543e40001408001151386e8802a05617400107f2b94001e0801079005f58800c080082109b73080680800b9b91d600809607004c0024020b0c00162e06200006080003d0a470c8006081e313001398805004fa7800240800071080011931e3e100160801d630030e4800c,
  0x801ba700b480800c13a48800584784b8009e10bc7400180800061236fe480a6080009508000b5203a01001ec47214000208009c700194080780800bf50e12b08046293034001e08001990a0728805626ed44005a0261980004082bcfd000060802608010bb00229c81260806c59002c48814a080763f0005cc80420802b4f061490803a0a824cd00000c801e53db400036080d933001614801a08032cf0030a080068f741c01186022bc00e46799bc060c0800b6f3dbc24800208006d300fe80801008002e70343e0801808003fd009ed08044080009d2fe5b8801e081a20d00008c802808013bb004b3c804a0f06f800280801525001308801a0800f5b0068ec8094080011576a9f4810e080137b0423c080740f3f28001801ffd8007808002ab01c558800c572560004808e010009c0803af301adc88016080016106d344801408015cd0053d4800c02d4ac003401c91400560800071080007f0b8f8900c6,
  0x72dac001e08003f5b14528803427fc3001a008000b50a3bb0817208281d5000d5c817c08000439b0dac814e0800d01347c58819a86b534000a80dab000260811eff000c8c80940802e9700f744805c08ad4e50000c480600801ea1010544801608009434c0ab8801203a74c00420802eeb0072f0804a080144d13c6cc800a4013b8005408398e700024081820917b8f00001c81d818f7a40066036cc000b60801d4b0007fc805415013400100845f400625565980058080033d05c50883ea089bccf0000fc80e60800d790b7f68801201d4d4001e0f7d7800ac377c400044080065b011288800c06b360003c146c180048081d55d0015e880180701f800224e2de4001208000ad019500801e04ed2c001408256190000dc802811a6fc00861607c0002208005510d08848054080094d973134828207bf3001c210e234001208002b32b02d88014,
  0x801d3504a124805405fb14001e08157c7001998809e03de140076080110b000f60825e08000610580a48116081dcb90003f88172080006506971480bcbd4d2c002208001f30563e8806e0f1abc00b808001b1564d4480864bcc40000a0a2ec5b00000c810a080729b008e8880220811a130001ec810a02d4c000a2080c7bd0001cc800c057f6400280800dc9002d6c802a08006f1028bc0801e0804735037df4806e03a628007811f10801620802a5f0024dc802805ac24007e0800133c344588014522f8000b80800d0317c1308368080003b076840801e081de9f00067c80de08008294b6998804809f76ef000008803a0548dc003c035f94000c080148d00c36c80b41bf0cc001a052dc80022080254f0e73fc805a028fe0007435856800280800b9339f46881027c66ec0096082ca530000a88150080001f14b1e880bc080079d115be08006080457f004a5c808e0801021208b188002,
  0x80010d08001f3035d69002a08007b500272c804c020c340048089e5ab00003c806c0808ed30006fc800208000430353e0804e08fe75300002c8048034f1c00120264b000b42f17d801d82b8e28004808000950d9ea88012080715d0003848032080009709826080660256c40514035424009e080058f97c610803601a58400c401bef4000e383ae0006a08000df0800407029b450018080046907386c80620eea68002a241b7c004004854c005615f358001c2c3220008008000fb1139608018080015d010b508058027780007e0818f6b0008c48086472378001c080010f037140802c08083d50006c880121c3954005208001b71f66e0803617538c00ba4bbac002a806da9002ce06afbc006208024b5000eb0800c376a98004c0882d33000060800c2c7b58000c08586db00009080080812175000320801237ce740006080727f0004f08022,
  0x35364000c3a20b4008a080004f080032905b2d900f008002e306e65880aa03339400540802c770185cc83cc0416140010080015d05a744800808016070013dc80be08006fb02b84880e04711a800960801a870a97ec82a001e0ac000601dc900028080006d0800083089d01000c080e1890001088006108744005a0fe5f80050080064700614880340808ad70001e0803603c6fc0030087643b00018c80b408059bd009bac80020261f8007e08040eb011c7481180800ae7017bec801808000b308000c10dd095006c0e1774000633c4980036070f8c001e08001515dcc00805c080033500b5d8802e69594c00e00827bdb00018481d239fdc800da0805827001da48118ddb95c007a080452b0018b080640805a3b001ab88044080056506d8e0802aa4a8bc002a1314c80082065bd40066b74a2801ca0808b0d00158c80ca08026050234c080e00800463013a00807c0800f5902ae288008,
  0x156ad80048039d78005208010f105ad2c80f001b03c000210001750c32e08004aa81b800420801a7b0dc65c801408007730bc65c800a2890f8003808001670924c880820806a3d012d2c801208014b114ad80801e080015b080060d0112d5000617c1a8003603594c0024080025f080028d022e550038ac501c0084080010f014b6480fc7a7e2c01960802e0d0335b8826408000830d94a0841c20acc80058038cb800621921ac001c131a840006080061700d290800806f020000c0800107572528801208003010078c4802e08002dd00a7e8805001dbb80018c8a6e8003a1ea4c400082374e400f0090b5c000a2ea640000607b3e400320f049001ea08002c520cc1c80a4166b64000cb8b3340048080312d004834807608003f1051ea0811a08034c90004448006080d1c300036080601ba4a000180803463005d30804a0c4483300000480c4,
  0x8110e300015c816208029c30621188002080135d000f64800c8c510c000608e31fd00001080fc0692f800d6098c9fd000024812003ed54022e0804d6b004650817a080890b002034830208001330315c880160d5714002022de6c0028080ba07004f2c8008c2540c008a080017500dfd880707468c8004e08051490009cc801a080260b008ff8801808008db00bde8808408008cb01fe50801e08158b10003d4800a08000d308002f506b3a10050067c0000363fcb74003a0850e87000060806208231d9000104805a14bec800ac080187702f9d080440800bf5618b68803c08002ef1e32f0826208acdfb00003c812e080214100119081500800ffd00cbf08018080033701c1e0801608071e100200480740803f370026d483ccb4f64400160800061080006d6b33b900121c8a8c009c0801d4b003aa48092155f48003608006df10a4a48004080076100b76c8048038bd40008080118100227c806a08007cd06ab60800608012790d740c800e,
  0x16d6cc00a008030010021848048080da230002c480427069b000240815e0300289880380873b010000c88034080078d003a508020dc57900022080016103d05c805008064a3002c0c807e092d20100001083880800761008be0803808000c7016910801284b1ac003c5e426c006ca3f19c00fc067fdc001608a147f000018802c0801f750028c08016080019106f0cc808a080a86d001080812e0802ec1000b54812408001b102483482b80801c8b00174c803c03630c0006080d9f7007b78802408005ad05dde080a808024f70012f0800c0800aed001ab8807a080017b08002e7030e8d002e396be8009606e04c00383941ec015c080106906adb480e443a92c00460802beb077c4080b60806c19012f14801e080159710a0d8802408003a100a010802a080187d00346c807807e3ec007c01e33c004e08009490047e8804e0209040002035c1800880801d3900712880423889bc006e08018350316888046,
  0x8002572579b4804208020c300143882204cf96802a8126b38002408010a30163c080460800de72b01f4800c077574002a34b738008c080716900ce5080120805a290076ac802201bc780008050d08000c0815b47000d60801298b1540010080161b0f82bc800e6085c000160800377283a4c822a6c0c40019e0a4b9c00482a2dc4006a42702000122150f400540eb92c000c0800f170043748038080025104bc4480402c5bcc00ba08002b355ed0880c808001b7760048816808003fd016af882d00801d4b001108812a3b31b400060801c8103efe880140804645002db080100800407014cd0807808000139ea0c0802608dd040046086729500022880140855bf7000040807e034dfc0120080038f166abc802e080023303ee0880722c6b8c0012080160901f860800e56e35400d60834b2b00004881c4080024107cd3080dc08002bd04daa8800e0803ba5005404809c,
  0x718ac02865ee000006801ae90004c107e38009c0800277303ae0804e080094d00e37c805c080002f0c6e44804808143e100025c80820800239056238809608016c3001104806003060c00ce0839a79000290800a03dcec00260805a2f013450801208001af05790480fa080015d03649880300804bbf03ca08804a08002770394e4801c451794003c080010f025224801e0227b80096451f8c0080085b5bb00010c800c091154006c021cf4002408018f508a1dc8040085310d00005486a457424c000a02e1e8001808004190800b8800c080d2b3000210802c464368008408003370055f08018917480006c080175d0077f8801e0802f830007b48052732d9801d40844a9b00006080fc0821a8d0005b88008080025184bbb88046080008b03216c8012387c78002c09108810000108024033928001823b9e80040039228003edad914001808cc55700004c80a8,
  0x8008e909f9cc810801a1cc00b6123b30008a0eee2c0034082dac01b0bbe3e4004407e52c0028080dfb70025bc807a080751f001738816617792400c62dced0001a29501c0022124548005a0803079035b4480020b4e60007804213000a8081c68700092080820c9f6c02d60353d000500800b03009670801208007eb00ec24802a080876b004558801090ac68009808003135abb88804213444c002aa3381000181ea880002408001cf01f3d8809a0522cc01140806c5500c954805c080898100034c801e0800e3b189518802ebe52c4007a13184802804e33d8002c0801b4f00a1c08010050460000e080719500022c801203e0e0000a1a86ec002408009a31a073c80f208002bd08004cf006fe100160805a5b0003e480740eb1d4006ad0b70800320c7b7c00cc0857f910000ec81b008006650221b480a8,
  0x8000fb11c71880120800eef04a6948054080819b003114803008080ad002184804839f3e40038080115900496c80280804c9302271c803202fd98004207878400889a34f40032083e033000190806c0943ac100003882a00800b7b06123882580ae308002855cd28001201fa4c0006034038001298ea34001208003cba5f5a0806e08031db007e7c80460800043065dd8800e080074f0316348054088f47700011c8196272f5802c0081c3b50000e8803408001070800167011ee100300801bd900cb40803e0806c3101fb94804802148400100801639000ccc807208003590eb5308020076550001c3ac9080020067be8002208007c92b728c806608000bf01885881bc108750004232af3c00020801b6b003988802a35c3a4000472d344015e0800ffb0015d0800671b8f4004e08007f700905883be01f644000811a6940006080db1d0076d0803c08132e90013e88046,
  0x211e900006ad6484000e08de911000058801c0803c710005d080300800e27000ff0809893dea000340885d8001a080092f02f6fc80220800b571029c08050067d20001203736400881f64dc001408002a108004fd009ea501060800a67036588817c3ce74000ea08029650278fc8022080035b101b08862c0800b511cbeb0805269fe4c0018080374f000ffc80500a30dc00900867ad500005c801008003d7018a8c803807a224001608032090009008006211cd4005c08037f300125c803609eb947000010801c0804b650062b880a8080686900c28880080925a8001008011690b5a888132db0d44004444ca1c007e080024106821080dc0fe898001a08020a1000adc806c7880e40028488b4403da05018800360806e150028e4827a402b280030080002508001a5400e49002c082534500007080280805f95009f0080240801f4901dad8802008001cd02ec2880420c8b7c10000048016,
  0x31750c001009bfdc0044085207f0000bc80100803bd101cfbc80380254cc002208053db0004088044080fef5000290803c080060d00e81880105ee558001a080005308003a902fe65000a08001cd00eeb080120804d2700135c80ba080f367000978816405a250013e08005a7009e8c80e83a5dd4018c08009eb005c1c80680b7194043827593c0006067fc000280801fff04f0b08008023f20000a3f1494003e080008308002a108e49100040801843003a3880540800abd0028e0809608018ad01a5bc801e0800aa922066880480800b29041f28804a08040f7006cf4802e225588001408011a1374c9080462ce944006c0800ab509f504800c0afd340018cda3c4003003885c006208246a90010408214211a58019a08020ed032ac481425660a000cc27c2b800f208006ad0613dc82326dc50000200805e750020c0804ecad494002e1cab68009201c664000a,
  0x4eba000080800335491bf080300e629000405b4490005a3e211c004e0801163046e6080300801b37137e8080480822d110002d0805021f430004604e0fc0230ade15c032e0809631003468801e0800ec32e86fc8050035bfc00040415d4000c242c64001e05799000ae6053dc008a067e6000561dc584003c08029a100868c824639f8500138db97400046080069d0709bc8006080017f1577b8803208120b30033bc800a142590000e8d1fcc001c08013af16af94800e08008e900a240804c03c9d80062ccf9ec000a08016e1014850801e4e42fc00022ab39000048f33e800960209c4004e93744003800379c00010055f20003607c67403d40807a4b008a64817e08011c3460230800c08005ab006e8880d4080062b0088108042158344000aa46d4800180240a800aa,
  0x5fb8d80036080310300054c815c0802ea30b3094802a0a7340001a05026c0018080205f0e109480543dc09c00660f2788005a0803b2d05dc6480c0600a94000c22565c005e0803d75006a208042080ff8f0001748042080c895000168803c08078530104a080144752e8014e07fdf400560801d95006e5085f82c0280004a0800fd3195034806c080df850003d4817a0803b390201a0801e0800bc301879c800472aaf4004e022740009004d8e000301c9d40000807cc900016080165525a30480921c05a00046080195110f524801e45d1b8001a0801e4f064ebc80062abe580040080011b04f2a88014080edf500059080a0081a6bf00021080540d3188020408106c900594081dc0801d6306e668812605f6fc01fe2bd9c0000a080110b068964801208001a5135e8880500801367106408801c080c03b0098d0802c08001f312e5e8800a0801c4b00843c8012,
  0x2d9b4c009e081e5bd0001d0800a080070940bc3c809e16472000180aea70000404ebe800b4082f22100018080a40822bef0002d884c60640d40036086212b0000c080180802635019710835c086a28f0001788070081a4b3001188801408019fd002650804c080017500dcc8808c0800b650091a08016028f74001e023ad80006080129702a87c80560500800004a6f8a8003c06ba00000e01c2bc00480804859000e8480100800239133bfc80022e7170006c0801c2b0156f88154080092f0a9470800c035f8800320ef494002490fd0400240802ee70006ac801008020e70016bc802c08005db02041c80540800e4019c064a640102222a3800325f6044016e08004c110e90882340865da3000220823a3998b4008e01d1f0000c080c8a1006558800607956c005c08e0d7700001480042ab5bc001e673e90001a08000b55fa7e48082,
  0x3f0cc0030081dd7700029480aa080170f004948801e08003010776b480904349540018080cf0700287c80340341ac015e08005f31f4b188036c3a57400820276a800ec080076d007d00812008007510e3b4083b244b9bc005a08251d10000d88078080210d0a984880ba0800517408c24813e4466b8000257a2c400460800a39003318801e08002bd012d2c800c08074e101113c801a0800cbb012590806008169d300011080a60905c40008c1085c000c08012292361bc806c081df4500196c80780842c6d00010c800438dd5c0056080015d060800804c0802ba3022428804e0801ec7000cfc808c058e0401a40802bbd00a45c8300dd840c027a030ee800c24598740052177c30008c10c868001ebe067c0030080d0e70004f4803608006a3006410806c0806037001dd880160809ef90079ec80420800a492e2468802c08000d3080016f043b1100340c4c08001808002230168188006,
  0x465c0000e08056150004dc800c0802c9f00086c801e2f15b0005808006ad19a3a08050100002f7c8b80801e4d3fd4000c0834fab00004c80540800a9f03187c80361ae2880006087fe5b00007c8066af15400064080dd87001338800846d1b8006a0820d110000fc805022dc8400040801cc918ef04803608003cb0247808008053390002a0800fb50036dc805a04e008001608013d900af7480e026888c000a112ab8001a088b75700001c8028080092f7a00c4804e42c6480032081098b000de486e8313b0c00140204040018080259300523480180818bf3000194804816ae7c00a00a11e40068080759100f724804201eb68003cbcdb30000c0807033013828801c080004f080015b10a9a1002a08008291e507c805a0be7280050048e0800c60800115080061f015d4d000a0821e8d00034880180803bf501405880d80801a51054fd8800203f62c002858137c003c,
  0x26a00002c08001392209a8803008029c300fa288064080819d009d8083142d972800dc05efe00020080033b004f60801808003cb02d6b08004082283b0005888054080002508001d3078a810128080772d00025084da04072c0046265c50006c0d3fc8004a03f7ac000a12beb000240e8b78001a22cf94002431289c0016b1d9800020080017508001f301e941005808002bd021e10800615990c00060800e270135a880b0081e8bf000fc884bc080092f00586080280800dfd00da10804e7025c400360800443005b988006386274001206d24800b408001150490508006231a74007802a7a400361e9be8000e080022d00743c805876bf24005a080dd5f000e8880082ec4d8001025d568003206270400b8292ecc00ae080035920a858801a080571300f0a4800c01e97400de300a6000a2100002b195764822011d2f404ce,
  0x8b01b5000048801274a66c00320801c5508a4d0802208006df077e2c805a080f82d0041e880f025db9803aa029bac01f20806d3f00f820801c229b48002a080047f00a884804e08002e70b35988038089ec33000068802427da80000a0800eb90d07dc806608016db2a07e0807a079b14006a080110506ac9880f851e6f8000408000fb04ed208032080796900028c80100813edd001b3c800208035bf04ebd88046080cdf100828c8026263480002e58065c001217670000060fda1c005408352c1000234801a072d880082080016f164a6c8074080065b0306dc845406909c000c08257b3000624814408010af0559a48380080024103e764803c0806b8700050c805808000e524aca4804404fd440012265fd0000a4d6d3c00240806c5f00b3dc8060080726700198c802608010510e09d8800a608d3c0002c2d2b0004601d0c4003c08034af06dca4802c08145490000d4809a,
  0x28c44004405a64401ae01cc3805369470440118080127d30f024803008001e70a2b34803e0800d21001d90801008000c705acf081be08000e303269c802e08000c508001bb0cfcd900de48546c000c09e202f00000c8008080119b07058c804204c8d000042259a80008024068001806ec7800100e82d80014d12cc0003a080773500162c806e26c150005a08002d70706c480480800a3900319c80760800727310a4080d408032770006b88016273c3c00060800293040f208050040b4000240fc63804a2081b2f300021c83b001f35400820656100024080a8c1000ac88020085e03f000188801e20266c005808165790000b48030034b6c0002086ec33000118802a02fc6c00120800397029e00801e0366dc000c08034010008148148025b8400960618f000200998f830000108064094e48001e080091d0551648044080072700305c8016,
  0x928880004080051508006c5003511000642497400cc080eb07000264827c08319f100012c830c080e29d0054248030080047f0bb70480cc1b9864004426fffc00160506d0004808074ab000ba083420a473c00540807e410137648012197df0003e080602f00250c801202b570000a02f90400089587a400180805db90028cc800606d3700024080006106249880f019fbe800040e2020000e08017b9004714800c08010a505b33c805e0bcc100006080786100143480444c64740084080161500908c81aa03638000e4082762b000c8880160384b4034a3dd138001c0f8ac0003c0829a97000528805c6505f0003a4b5e7400cc08028c100854480aa08028f7001df080061840340072022fc0002257ea3c001e08003b94c59c0805a0815fcb0001448066080013910fa4080020dbecc00060802a89005cb0802a0801aab02902c8028,
  0xd9feb8001608028490524c48012285d98002a0a14f2500000c802416b5c4000e08040430004308070085493500003080ae0800e57007104803e0df40800220fec1c001a100000d6e0f00802208012bf07b6cc803c080098505301c80621bdb8000c00804369044e0081c6080022d0d7b4480142091ac006a21e8f8026c2885600136080010f4ccb54800608000ef080010102848900300d7958000c08001a50926d08036124c5c001a083db29000050805408015f7050d38804c080008b01e2d0819401cb9800c6441e9c01b008030fd0065d480066948d00058080007f041d0080320832dfb00013c800a0800137039df880660801a2d0142bc8014080107b0512fc81020605300028033840005a08008dd030f54809808867b9000064801c08006230090e4807208002f50114c080060854c4003e080006708000891a6dc9000a0800b5d002f94804428a9e40090094a1400100801a030d80fc8002,
  0x8240bf0003c0800c08023b1104f88801402b40000d8034e100004335f28001a080597b000634802a080009d39f440800a08002a10084e48068052ffc000a01a178013e08011f5014394835a080e447000618801e090bdc004808010c104dff480080800be1034abc801e0633800036080179b1b9fdc804c080009d0506f4805a072498001408020e3005d2080340800089097e18801e0a36e4f00000c8008093b0fb00001480123640a8005408005650160a08030081ecc7000140804e03ec2c004808006d9b47454801601c218008c08010a30087d0803a0801ec501df4c803e41cce000a008003e500b0a080744485c8004c0f67e00104080007f08002ef10ce99030c7b6c8003b408011830e8f2880a808017c9121f88810204c4540072080004704a8a080d01575c0000c02746800420800a7b0043148042080187f0064e080180804d2f001a708014065ea8001608001b70467948032,
  0x30edc0012725ac0000c081d2d90000a880120802c9f014b4480bc08027c500440c80220812faf000a68803222d3fc00e408032d1022bf4801c0ab57c002c063f040040080004f15780c80fc080003b10287c814408058b500c0cc818c080d7cb000384802a08014750680a0813241ccf402d6080247903baf080120b3d3c00380cae44000c0801f9d0dbe0c807208057d3009280809c93b2780036081904003c08118ed000374802e082b7ad000078806808eee80012090f6af00002c806c081fa5f000bcc802a4a22b800125f8f0c0004081b6770000cc80380803b5300984480120589b8005a4132cc0096080215907f108803c080e7cd001430800c08015910020f88070122a4800ec08019ab05920080b4127bc8001898b28801d4b9b54000e846eed000240800d130038588182761014016c270c6c01ec0803daf0008348050bcfc3c000a,
  0x191b60003c02fca8016e0826ffb00014c800408015bb08edc4801e034ab8004256562c002623e29800120801aff003b9c802208003014e20d0846a0801ac9002cfc803a08034ff00067880063095ac000e20fde000e2080103f4b8eec8318080b381000b0480180800fe900a0bc802c08008155a3d4c80100b23440050076b5c00580802f510057b4800659e42800c201fbac0066048fe8005e080012541abc4805a09a2a80032080795d00ce74800421ab8400440743240030081117100028c804023126400440b336c0054080001d07f99c8168083b6bf0003bc82920436b000b0020c90016808ef0002e89cf17000120816d330000dc801e060950003a1a21340020080051500bc0c800a0800dfd40bca8803c5d0cf00048080015b0327008030080002908001016442e100720802e8503d0bc807812a53c006818e3d4004c,
  0x1ebcc000541ba8980024147530009008005d50213d080c6bd20bc02e0091cc1700002482840808f3f0006ec8058035cdc00500da3a4007c162084003883e1cc0004080003b0800107231bad00540801933010ac4803e0b2a48000a1000013080003d1b509500549603e4010801c52400140802abb005414802a03917000188c3d8000100800d69008ca080140812889002a58800a6bb6ec00200bc84c00340f0b6403b404e5640048080e68d005124802c1a3594000ab015e8001e0802429048f3c8084080478700eb8c804e061f980078293568006e080acd900061c80ae08fbe3100001080b4057598002e080024b0e20d4805c080089b0700948078080d19900015481200800aed3a04cc802a029b3001a8433a400038080422303b8d080284eb1000090080015d13f7a0800e080ada50023cc800c0800f434e82848016080064100558080b0,
  0x56934800d0049d58005025f58800de4eb07403d808003733818e48130098964006e01dcc000cc08037f1012488804c2d9b10006607119c002c0800067114ab4800408000b5144d1480b478f5c4004808021350477fc802a080bcb70062588012080183b10278c806824f38c00962848d80012081cde700128c80780803cdf001aec80580805ed90053ac805008021a10011bc800a756c00004443b29800480808a4f0002f8805208072070009e4844401f62c02580a346a900000c806e1519d00012228f6400485be5ec00a6080112d003390811a08006fd01c56c806cca083c004408006232444bc80360484f0001206e6a4008a080d62d0008f8804c0282600078080007108007cd0210f1001a0d988c001c2054dc00140808d910071b48006d5a9f0000408003a901462880901a60e800080fe0d8003c0a4f6000f0,
  0x8052a50015cc80500831a2f00010480040802975003c6c801a4896d000360bded5100000480060b33a8000c0804bf1032ec0802e080472f0076a480380240640024080cd5b00422c802a0801ec7006bd8803008013d9039f5880de1f69ac0030da053400180496ac0012080251308f468801059f2c8002c0800515003e90801208d41c1000014800abf4ca800840808c9f0005708042082353d00072c8054080235900d4dc801a080e375001f10803c080b53f00b52880cc0800ad900dae080ee080635f000bf4829408007db03c30c800e0801ddb003640803c0800fa1000fe883d00800577047fb881800800aab00b3e8800e089c6c004009e81400060c1c800014080b7910033e880542927b0003a16f9a40012080013701cf38801a092a1c0058080f8f900017480140d4e9400820816a090006a8803c8b6fb000200801d630011908078080170f007ae0806008008a510a72080360815a4300016c8006,
  0x813c930010b0800612ddc4003c08014d50078b4808c0cf31400cc08a3c2b0000c4804208bf773000028804608002bd0061bc80122103d8003e08000c508000e90130c500161f2420004201c62c00022f2718001c4e35a00078080909500db90803e08004256299548120191bf4004c02918400600801475039774801288d4a8001a08006cd24ef54802e3bb66800120691d40006080015b0c88388086080028103ae8c80cc3474f4033a0800b51043c2080061d7aec003208000fb08003b3015af1004c08005c905aca88026082496500007c802e041bb00078080018508005a701e301001208006a30cb7248092080038b0068488268054228013e08b437d00009c81e6080166d001aa08002024d4c000c0396f4000a0f561000145640580048088ab63000098805e080074511b9d4800e1a8760004226bc3404fc088f5b5000054801e155238002c588f500052,
  0x80139f07bc488086188d0400700800095031bb48014072bb40016080ace7008bc8803c08002a1008130800808173a7001d6080460239c4002a0242400006080098f0e8ee48096061e7800060811f3300455480543170dc000e0807f31012f28802e0804f85014274814a49219801a650b5f40210080591b00115c840208cd2800046df170002a0816a4100198c8002d0f3d800760800d8d0a3fd4803e18e05000ac1f96f8001e08006c501eaa480badb0ee8000807e7a8003605b06c0028080110b005cf4803850dd3400040802d6101487480060b0c5800600859f7b00004880383a96e8000a083154f0001a480260801073074c68802e080010f034ee4809e155870007608008ef06c71481e2080263b006fa086363d20f4002a12c920001008008e121a980806208000bf08005c901786500220804eb5009a988042086f5ad0000fc803e086523d0000288004,
  0x267dc01660417c00218085c89f0000d0803a0800287014d9c805c0bb63c000a080571f000510819e15a434022a080094f7e22c08042080015b0455d481440911e400fa0802335004440800c736b48008653024c004008950ef0000fc806608000c5080010f081a51003008ff100014989b880016080137b0091ec800e08004072bc600807802ed500016080099b008cdc80aa0800115508930800c0cfbc8002a05d74c00821d86e0000e01bd24002e1820e800060800371043bfc803e08030c700c4a080160864a8f0000848086c1ef68005a055a5400400800b93003dec80f23104b00082080066513d664863e080ae4f00aa9080ac0802ff50028988036080ed65000dbc80e008005cb11520480520b0628000821f208003ac64044007808072b301a9dc8044080628d00043c802467dce40036082494f00027880160800223775254806201a5480010,
  0x162360000c080a3af00277880563a172c001c0269dc001808005511c0be48024080095f2c0bbc8018080059397257c8156081028f0002108164080038b17478880224fa70c002c080359900c2b4803c64e43c00220abd50003203887c00580291e4008c02f33c013003efdc004e080010d0115688062d31fbc002808000531dde7c80500800f4700229c804e7ea4d800ea08253f700092c8166080002b080006b0b4e8901f4080013302981080040805cc9021a68801850cbf8002a0b2674000c0806155005cac803e249170001e10492c014a6a958000280800137080025701a191004208007bb837624809e0b1550001e080ef1b0046ac833019d344009091738400ba082d96d000340810c08008c300af08803c08042070406b0802a0854bf900006c80180863cc5000204801808001010308c4803c082746f00006c80248ad8cc0002080013911c038800408000a7025a108092,
  0x3178800060a26e40092081d27b001c188018085c8c90000b88022039024005c08060110048a4826208009ef5440f886660807af9000c24815608011a702d9f080304783b0003047ef50006880afa000180c2db0000c080079d00d048801c08018df001e6080140b077e3000008800a20a1740020080085d01edac80160245880060080443b003fd8800ed1ebdc009c0ac8ec004239ee600072080c457000554804208000e9080017b0150890040c029580032a9700c004625ee880056080b82b0006ec803a3bca48004e0bd7a40036030420027227482c000c1b0fd400600f8ce4006613701800de0ddbac04620800d85006cf881f2093914000abe0ce0009c4925b8001a0903dbf00004c80220802d4d02b35080320800455027b0c800408002f504cb84803c0610740006080183515e40080480800cbb00dc508048,
  0x221d84000e151610001e08003050513bc809c080013d08001a50123f5005a0800301016be880b80802fd10362e8809e04f03c004c01d45401680811a4f00015c841608042dd001fa880540800ddb002500800446c7e8011408013f9001530819a08005bf02f6248016080009d1495b08014080048114589880d60813d81000abc802c031d2c008e080010d05935880440800d13036ee0804c080c37f00079880240802f83000b4080144d1ef800d2080792b001f7c805aa3bec000401a58c0008c024238001009067800124ef1140002085f6510000a0809aa0e51c001a02c6c8012a0817d4700098482a292f7a0028c08f02800300803ba700175880da22126c00820800e3b02a3f0807a5b5e7400c625eb300154080263501e5288036080016f2c7e3480060807c8b000c308008080071f70c780801801d050000a0920ac0038ae6554001608001250eeb60800c,
  0x8005991fb53080040851f7f0002e8801424a340002801bb100014080094d32f4f8802e27da1c005a0805f3300d81880de6d06bc020a03b1a804100820f6b00062880240faa0000280829dd10000f08020033b500064080481302ef3880320802f6f00199c801c1bc8940152029488001008000e5015498802608001750198448084082a5f9000b5c802817c9ac0072081fe79000240801abd7c94000a0802c9f097c0880aa0807d9f003dfc8004080eaad003c848050306f8c004608000ef0319b081269ddcc401b00800c0b0027e480f85d1354003002a74c002a08005e70066a0825809f910001008026830008d080020810525001784801e08001e700f7d0801e41da0c001e2177f8003408029050007b082100805e73007ad080c8db10000064080795d0057a8803008028df02c1a88024080018d080055701da310014080a2d100ea58802208004a905ca0c806e0803661006238808e,
  0x8009ef3416388036080fabb00083c807608161e7002100806020cac00014026518003c0801ea1064a20801808005ad080d50801608001b700969c80186264b400b608008e10043a880340fe940009802f270016608000df0800175059afd00120800f7f018ba082122865f40210080232900278c810e06e5c002e60801093001be480542a59940056043120004e08196f700020c800634616800588454a8002a08005f38858ac804208000e3080035503c2d1000c08000d316cea8800609551a700000c805402c0dc00842866ec00560819f25000230800c0809cd7008888803c0b2ba0000a08015bb0030cc8006089e9270000c0801e0800161080021d09567d0050064fc4001808089d1000764801c08000491d6e748036082a7910002708068ab664000e208002ef060bac802408009eb21e5bc80360800ed1398a18800e0b5de400400806439008e2c806208050c90023c8826408002b303616080061ae8640192,
  0x2890b000542e93080024309a80003608029d501049480080d82bc000c11099c000a0800709002028803c01fb6000060800dbd01845c8068080050314a02c803c0b00b400c40804b7700030c80200ce19e7000004802e080012508002f5043b790002080258d000c44801e903c3800d00800727092f88801809cfa800988b656801de30a194016a09b54800be07673400720800dc90614588066080ba5300102c804e080362300c7508068080009701c8808030080d3a5000e6082744176a800c051ca98000e0802dc506fd348004080004f84d9d4800c0a2774002ac0a1b800bccde650005a08c460f00001480ac5388e4000c84f27c00561a9320000c09bdbcb00000880780a030cf00000880600e348804d81a857800b00806887000328801c3537f000240800139747618800e07915c007008012c102210480060800fe9028c808014,
  0x80782500064c80c60805713018488800630016c00641b81fc003608009a302f5c8800c05f04000ec0800095747d18c034082ab3b00018080b007e520002208000b572f624801401abf400280835f9b00039c8026080164500aac8805e0800373043b5480362d435000980382c0000c08061c900081884240fcae0006697392c04d605d2d800284cb348004e08034ff00279c8002080007123dd2880060c3d4c000c0979b4005408a294100003480100800257099f84805008174c5001234802a13f0480012083559f00051480047fcfd4000608038c5074d608044080003b0d242880480800ac118bd9880400802a5f070218804a02ef4c003c0801a9300703c805a0801ef7006c58803c0935b000221a268c0008070594001e0bba80003408007cdd042f880240802593008a90800c0801d95003b8884040800f5300349084bc18611800400829cc30002b88024,
  0xcd5544003c04d86c000a0d9c20001208003f50fd0bc800c0800aed006d2c80620800a850170e0804e0849c6f00010480a24e260000a008004e103fe40818809392610000108112080f551000444800c106bfc001408006d9028e4c803608000e915a420800a01e60c005608000710c38208018080b3810008908042083d4630002e480120802ec1001118805a06701c00160435a8001259adec00ea0800f17005310809e080f86f005b5482e808aec230000448226527d480032080043f004dfc803a080474b003e408008080872b00127080300800e9500275082c8080003d080007f049d4100120828efd00069c80140fb29c001e9c810800cc080230b001de0801c08018550226c880260ab59c000c081ba090002bc8052080174101fda0808c37b148004c1c2090000c0801c4509e958804e2f8af4000209897ab000028811208018130095dc83bc18518c016608006170515d0814a080c89300159c80ec,
  0xc3bcf7000004801008a5fe3000054801e02b86000ce08041f900230c802ea6c9f8003c0800a390566d0808c09b708003013ebc8000c025b20001608129c7001e24807e08000f1080032b02dfd9002a080078d0079a4804e080023b10ee28800c081219f00087080966d6cbc00a808037c9004e3c80380805beb0039ac80420800b8938b1c08258083a52300023082280802b4f025b40804c058488000c0800f9509c81080120513b40018080074b00999c81220f08d800280818695001f38809cb19750000608000bf12a8e4809c6b0ea4006848a37c00061e46f0001603aa640006080038b0800493009a09003c08006110065a0806e080510d0012ec81f0056ed4013208091c1000f0080620800959002eac8018080878f0001dc80460800ab5005e8080204285c0001c0311580056091444005e0800647006060801e08003cb0cdbe4854608036bb0009488074080038f0158508028021ea0001a,
  0x124dbc006415849c002408013910181148032080138b00c6e880161206b400060801ff3014d00800201a2840016383a3001863515dc00bc11a22400be080277f00d2f0805a14a294006c63222c05de045308003608161d700074c800ac85ea8000807a15800060ba9bc002455d144000608002bd8051d88022084cce5000264801a081a22d0012208120080010108002ef0747e1001e0cad1fd000004801e0800565006bd8800a0806d2b00081c803e0824bf50000c8800408004c7025950802408000c1066be88054a60020004a0d8dcc0084da1ca4004608017770015188026080007f080008905d1e500160800bc303cb40806608046e5006abc80806ec3b40040080006708005570426cd002c232c0c000404b45c00a2080694700459080181615e000aa0e4d34002a080007f08003d10635d9022e01b55c013c023f04002608002330ddbe8820a70410402c4,
  0x80332b00aa8880380fa168009408000c708003010bea71003202284c007808026c900b2c4828c085d0ef00003c803c08003e5282b3483c829ba2c00b8080051500656480b40800fd1048f9c801e0800277035b08803c0807a5900213080b6081bdf700070c804608102fd001008800e0801de10008e480b41b078400480ee26400640907a4700003c80e61c1c900022080167500687c80069ca680000e02891c000a08bd70002636a7b4000a1f041000145157b8000a7ed3a400b6080005308000670f7179006c1372d004b601b9ac01b008bf14d00001482280c642f300000480280805abb0010bc803c08000b501c11c800208005c9125a28803007b1b800be09c4b0300000c8020077a440010080230b037f8c8054029d3c001410072400240813163002b848022080c51b001290801e2a7cd40012705b100012447384001e08009070059108048080177b000f60807a,
  0x80020901ad2c801201c948000a0802c0901a7b480087075240036081a85d0004e8801c02f0a0006008158410007208074080ed9500026880580800bcb004938821e082e1db0001dc801c080092f70fc8c800c0807f4b000a44800601dd300002080132700d0f480780805dc10007c4801e084a45f00010080480800a49026710809608001c133ed8c807e080a1c30014c8808e0800bdd005afc81700804f1900141482e60800dd5003d8080a87d145000301d96d000980800209012f20803408000e30326e880e6278bc4000608075a10042a0800a080035500786c800c04b0b400bcc746d4003408001bb09638482784b5eb4008e0964227000018808c080bdcd000530800a04242c006e08043b50029c080240800fa1004768801c08009eb009cc0810e08017a500f2ac80aa025150002a1a32040036080185500b9308064039018008a914a3c00bc0800eb900ff8c8052081417d002fe8801a0800557206c2c802e,
  0x35bcfc002ac1ede8003608012970026a4800c080743900dfac800408ea0400ae080103f00a7a080240540180018a29e88000e306ff400c003229c006a30a098023c080044505d38080460800b150027e4804217ae10014003f4f0009c073648007608d2d7900002481ce080bb09003e1081441d4ac8005001ce88003c7ffa50002a08004cd08ffd4801c96db84000e37e568003c118f9000340800d031a797880080a19d800600800b2d0ae9c8802442f0b0000a1f229400aa085d48001e071d1c0060d342e40076a724a00002080b7cb00ac94801c1692540020053ad4004e0830a9100062880700c2e9801c4080008908007cd01d7a1004608002e308586c800c29880c002c0f077c005a080150b0981b0818008056b1000b30812a0806e89001eb481b60660f0043e083abcb0000548014,
  0x8001a51da9c0822810eb10019804d940003e0800be906a6b4800c0bf3ed10000048060080119b002a1c80de3870d0007608030a30035348026307b38008408005513c34d08090080195b013850805a080116909da3c804e0f548000420800fe90565fc805e1710c00060c0a6800176ab26e4002e1b47280006080ef6b001ac48032080364d0036e8806410440000c289306c00540752cc001e0261280096080043f0041d48016080033b01e6c08042081c6870007bc80cc9511bc006c0801c4f06d3a480420800137045d68824008007f791bca88014bbf1e000a803a5d0001007d3d00036831444002a08004271f6dd0800e08334b50002a480060b4b08001002113800540806811000300807802367000320800d3d004624850e284eb000020801bef030c6480229fe3e800680800955209d288052080103900335480540359dc0008,
  0x8065ff002480803409cc18000e5bd29c00220201a8000608008bf00f7d480240807bd30002c48060080071f011b5c8018690bac00540bf544006640fb0000b608002570cff7480340a3ab9b00000c80da01a038044a72b30c01b011008c00240801fbb05cedc804c82122c0056446498008264b6e40048080281300096c800278dae000880816b7d000c3080780a6c200008080d177007c70804008002dd03ecd080300801069016530805a08000e53f1bb4802c268cdc003a080060d0028b0801203fe94006852021c000a1f64280090080179f09220880320213c40022030f60002a080303b0458c4803c0238a400f801e6c4001c080122304de2c80660806cfd013da0809c053d4801269ba0840026080025f4916f0800c1c6bb8001633629400722137f80068080222b012c8880101a5c3802dc,
  0x808ed30004b4802e0809d55001ba880320801a2301075c804008004e10e7294806c0801f0d004d34803c4c800c009e0a02080048084103900035885940800b23b021b080fa08004430578dc81ce08000fb0876c080c80ff4f0001c080007f02c80880bc080019124118080881d3f100036080d8230019ec803608011ab0020888002080062303ab3480060aa758001680f5a4006e01cb80001002f160000c08001d3315df880300807e2b000c48802c0a36b4300001080be080c85700024c801a080006d04502080040800e4b001938801a10c274001e3b1aa8007e392cd4005e0e145000d40f9b780058086f5801a0370048063a0c85d4001a080006d08000a307009101140a34a8002a0806607018584803408acc5d000024807404987c000a08038cf003570800e4d52dc00465cea58002c080161900c6108018080b3090010a0800a0851ad30001d480d235a3480014,
  0x8255430000888006080013d02257c800a080058f16e2588126d45434064e0800a1301d820801a08012c100203c807e76b910003c08719ff000098803626da9c005208006fd00aa2880502daa78003c08009230969108082080013d022d9480660800dff0588c0800208000e50175248012020498004221f0bc00289ffb04005041d8b40138080081556728c803c0671ec00280815a99001734802c0807bc700832480100b8254001e391728000c080019102ffa0805c2db318003a05ba4c000804f40c03f66b70e8047ab9047400820802ea3003480801299b37c000e08000ef08000f101c3c1001009a86000d80803bd70182d0801e0800b5101ef24800e08003d720df88805208004fd2742b4805a080bef30003c0801e1c3a040018081883b000edc8012175b3000060805585008e8c800cb853e400080801d690012148064080124107e00c8090650f640020,
  0x801ba7001074800c080a5cb00549c806e0800bb900b590800ab57fac006608007132a3090807e0829d070006e480b63a01d8006c080018508004bd01019101500863f003a61a2464001808119230001448008080067f00670c80660810b95005828800a05370c00e408053ab001f2c804458d18c0070080c3130006cc800814b444002a0805fcf000410801608059f5004c74805a03537002f0080115f0028908024080146f000b1880120259ac008e436db800020a0a0c028c52ee3402d61d40c000680808fad0016908010080001d393870801408005992c05d88030080461300056880366db41c0010175f2c000c080460901f4648014122884004e080094f09d1e08070080006b2481008096aa42f4007203dfb0004e6cc75c009608083410095b88032d6c154000625f018009c67f580008a08636a700019c800a08013eb000e2880320801c3303f35c8006,
  0x803d7b00149080100ba090000808000df0d83808016080069d0fc7ec8032080944f0034d080400804b3100033080626fc81400120804e95004e98808e260cf4002ac52818001e080107b03eb1480260800139080065301415102a60a1ab7f000014807088461c004e1941780054080056504eae0822408056f300fb38801c08010fd0f942080fc080127108dfa8803e0800da30306d4807c080273700681c81b2cc6d30009c08051f7000f68805a08006fb069d9c80960804a1d01eea8806a080060700414c80a80911f850000548006080281f090e58801408014750046608022023c34007a080013d84e58880180800ce5535828800a25b8c40066080db25000258802c1400c0011241847c03c015ba0c004a057f98003a0572c4004a08020ab020180801e08006414502fc804e032e280078ab539800dc080438b000600805008094c3002ba0812c059bd801c005eb7800083aefe800fa,
  0x80473501f9f8802609a2ba3000014805439c97c0024080074f06e21c802a08219f10002c8804634c1c4001e0802429014ee0803c9a75c800303f3c48002601e0bc01f6be4f10005a08008a51f8c5480984f8df400b434a014033405ee240114257004001a080872f00268080041e1db8000c080803f000960804a04798400284854e4005408000971623cc809c204c9c000808002874dd644801c08016e5027114803c08000c701e65480360ac8900038080059360b80080eecdd85c00cc3846e40014ac3cc4001c77478c006e08092e7001c70800c872ae800120a858400547469d400b808016f900183c810808001370177e48012114c48000808021a10431d880060501dc004c08009c7039e0481c4080ece9002534806001c6e400360800185098ea080120800b9306d40c80fa080368b0052088066487f8c0566,
  0x8006d300f810802a080024100993c801213c968000c082fb73000120804407cf2800d00800185080035b0106090086080042d15b23c83c607f4e0008a080cec90075d480460802383095340801e02262c00060800aa917ac18802c04bda0005a5128dc00400848ccb0002f480620d8a1800700800599002808804202e2cc00f20800e1d216920800408006413ee0c880240bfc7000120800fad027234805c080138700eeac801c0800a492e98e480320827e59000c988022083301f00020480e408000e9795fcc809808006473adccc804608009eb017910804e080c065000e4c813a0800c253e03c0860c01d73800600846aad0000988084080028700eba0800a0800925246774806608007ed1e7b00808cae8728004608000f101adb480020800ed5043df880100800445004b78803c080097100d5c08030080bee5000ba0800202c164001cc7be64002a080038b040bf0803c0800ec31ebec880a8116f8800c008022ed0090d88048,
  0x9c7b9900001c8036080034708003d1007de1006608022e5031924826808305cb00038480ea0840cb70000908074107ea800041e33c0004a10a99c002408001bb0174d4804c080151109de54802a08ccf110000188026087d26100015480ee41a7b0002008002d71236d0803408a078009e080009d054d6c80120800c95003ec8800c0814f5d00055080308fc450000a06e10c001e568c80000c02866800bc0a66983000010805a01eb1403fc026104001008127d3001efc849208002a508005d1006601006c0269b80012081363f000c6c80440848b4500011c8046080176300fb70800c02050800320948a400b202cfd0002008026d5009dd0804809f140003006dba0001e0805f3b0022c480362ea198005a1d1e44004c08034e10006cc800e8dbd1000460800745001e9c801e0805f99000e58801a080161b227914800408034010102b4803608c2d91000060800c08108f50008e8800c,
  0x3c26ac005c0852ae30002cc8030080078b2f9824809a080ec0b00024080ae0800841002fdc80a4080085f0a5574802e0872c3d0000c0805c1130c800b808003e50bf6b880ae01b63c00c808018d900120480f0080089b37f4a480240803d0d00085482a60dd3c8006a0839ca3000174804a08ab4e70000d080460802ae3006bc48048080008b03246c8014c7811c0036216c2000180812763000610803a18000073bdb34802a250a28001a08002b3019d9c819c080013d0a475481340801f9d017b9480220800f6b00c270838a0800b65005bd4804a2bf56800300800be91b9e78801e0c592c003a1c4fe8000c01c5c0003004b720009c0802d4d014478802436fba0007808004630582f0801e08001250b7ffc803250267000760800641021c9c803224c5000078068a7000720800dff0d00548052080fa6d000d6881ca080100f111604823208069d30008d080500800d2d018cb0803018be300042,
  0x258bd803ee082097b000834803c634aac005a1fa400001408003b91583a8800c074ec000280803bc30228f0800c080232900139885ea080801500020c8004080044304740c801e0800869060b40801403e588003c08001fd0800305012a6100060800b9b2ccf8c80360806727006d48800a06e304002a0800a75004440801a0800eef1e5e9c800c046ae4001262db3000522cc09400921dcee8000676a074004c0498cc003c081059d0042cc807a0800fb3449248803a080009761dd0c800808005a713ced4811208007570800815002d3100960801669001ecc80f207f4c002a439d3980110049da8008a080047f0031c480702404a4001a0593b0002e0889bc005608030df01f10880280805ae5000708840803c5b80008080051500a6b880360800425a75aec80300801d7100383c801e158a700010337ad0002a53c7e400360715500080222a1001a2,
  0x80d1bd00243c8012518e20000e095e1c00240800a2107d5dc801e08014a10017c08048080016f3c6a10800a08010c908739c807a2f5ef800120804807000ee4801210bb2000184ac0300012080302300127c813e080089b03f6b082f80805e49012de0807a0800067062e0c80661c41a0001008007f70af140802a080116f001ee4804208039250707b8800605b1ac003028d09400480803d1b008454804e080223906db30802a0d71fc00320802c170128d8805a3a64e4002408000c705b39c804617d09001a608000fb080058f021875002e0801933000be880921d8b040406080046319834880600801c731ab3c8800e083647900019c80180800a3d418454802a082a677000578804608000e305d9e48020080017508005e700ee4d000a080065b1341188002081947d0001e48088071bec002a0802069008130801e0803c29000d74803c47867400381c183c0042bde498003a5bbe64000224499000b4,
  0x804ad500318080c008040f9013e0080440803e41060e488030a7b138003c08394e70000a08078080013901b17080300801d41000f1080240809ce90003c8801c08016cf01c59080420801ab101cfa480360800b1502e9e080200803feb002c20803a23a93c000cbba604001e08000c1080043f022f9903ba080c22f0004d4811090eb4c0078058994000a081d4cb0003c0800e08061b500443c803a080061100ad10819208013370e021481140800e4b1d8ddc82c60804e5f000938800c08362990004c0800acb97b40038061bbc0084c80b7c003c080277f06fe1480580d35fc0018080291100f05480383f2554000408005a708005d1004735000c0804bad002d2480080812f2b00010c805a08480d30001a88030080026b0dd2e8803a08000c16598ec841a152880015010000971625a08032081ba1300040c802816967400443b2b7c001e08003a9080040f0097d9002e0802f410192cc80c82533e403d00804d9b022cec803624eb500036,
  0x800e7508ead08050235c30004008016d907785080121cfa4c01d6414fe00204048898002a7e250c005a0800e8f002ad081da08001f700c17c80361d56d00004080f88002a0465e4006008007b500bcac81a608032e90749a8808a081d7bf00008c80d613e8e800541741e0005a080128f000c5480248c6cdc00b40c6a74001a081ed8d0007a880700828d80084588a2000ec0386f8030008002a1016dd880340803bad006ae080080806e330011b080160291e4002cd9c67c00122a8978000a05252400e408007cd00c51c81b608132e900066080a2090779500003c80842161ec002008002dd0253c4801208055510066708024080062f01fa388006032a3400221031e8005408fb5002f00800a8b02ddd08028081c9d9001140805a0ec9ac000e042fd0000a069324043408009f509870480180800ae5003d248022,
  0x80c491002e9880ae080045508005cb0071c50032080003d08001d3313e5900b408009ad002900807226a97400ee080006d080016f08b741007208018a70031d480080cbddc002a08022e100212880100838147000078816208212e900057c81da08002b306a7a080180818fdf0008d080382cb540003c08cda710000388060718e68005a74fe240024dd4dac001e0801e17000af08030ca82500040083385f000150809614fcf40074080397d00086c80b837aa0c0380083308f00025c8208208b0c000e08001a30d8340801c473e98007a14d92c003a080fff1000960801e0800b3f058a34800208001a505b160803c01d5e8023a083eb7900009480fcc74a1c00a00807a1500ba9c801a08000c7015ba8805e1686fc0030080d1990037ec8008080d9ff000514800a0801db3003b88800e081e2ef0002b480b2080042d0849788024080065b012d80805c087d821000118800c049e50001608043250134f480961a5f980024,
  0x80005308000df0a2991041003e8f0005e08031a9022f44801a7c96600064080020b01cbd8809e06413c004809013c001e0804be301711080cc026a6800180800f5b03c658803c3e4610004c05dbb800360861f8700009c801a08051c10017f880460b850c003c080025f011a2480740a2225100001480a208018df003268807608003d1473394802a08088cf000858803007de3800b40826777000d20811619f7fc0060080102100ffbc80f6080008b1cc5c88438080062301c4f8816208001eb00f7b48046080039700a3088078080785900d33880508a27b800180808fb3009c58803408043c7003a20800c0800463170058804e08002571a11d4805408017f312d8548030649eb4001a08001e7014f30800a37f9d400c20801c55005a388016092f1c00a805d63c000c080044f04a4b480380803ab7003b74801c7570d40056080a295000610801008008833417f080180200a000740259b80388,
  0xc52f0c00060448b800400800c25011688803208032f900f7f4800a080cbff000ab080a4961618001641841c0156089f10001208031090007448012316008009601cd34003e0800199016d0080c0251f8000600b72c00034080025900afc8843a2f674c001e08002090e1e98833c080004f080009d6ddcb1001e5d695c0016080552700a6f880260616ac0034077d0c001e080004308001011834090002641404005408013d903432480423f9f38000a09cd440054a8956400e60e5fa0007c01efa8002a0953ac007208005270059d0802408003012534b8804e9fadc40030035dcc007208000c1842a4880140800a132c8520800a0800a81027c248054088ca1f00002480c2080207d0284e080a00800fd11321e080e4080159b04198880020822769000314800601bbc800240812af900040080041caaa8002c08042550005e08190180000d6c378080a8,
  0x8009250223f8801208002b31c0d34800c080096b223b84804a3423c80060559bc8001c05b8f0002a12bcf4000c08008c38315dc806cc087e4001e080006b339a50802a08008ad63fe0480e64e2570002408001df02c1088028a28e6801b0ad0e0802a00800e87032b98806c04dd00000c0810da7001e4880960c30cc001402a37c002a08021fb004ac0812608121b7003104806adcdbe0003c32ae280068080062b00aa98805a08024bb0287fc8048080022d214abc80cc08004ff003a6481aa0801f010089a880160800d2b00d4ac800208005090443c8800a1dd17400260800455014c68801c080067f03b6a0802a08015c105973c801a080eb9d0004e880640800199080027700a8f101640a57f6900000880120802921001034860008091f30104ec80220352e0001e0814e8b000144801a40ae3000402aac50000c0823ffb000768806c080824900fa8080300801337032be080360224c40050,
  0x63b61c00140c4bc400841d099c01aa3d4e88001c29d9900002080032900c83c802a08005cf01e308803438961000300259b0014001b1d001840802ba904e22881c208009a307074c8306090ff030000488026080092300f64c80280698dc0096399030009c08d7521000018806e061d540066196bd0005408b14a5000038806c02c1d00010080768b00d83080e603dcb400840800da30029a4803420d51c001a08000ad2fba6080720800167055954802a08043eb00423880820cc68400ba73cad0000e08000c101567482a63223a8000adaaec400621a88d0001c08051250017288212080112700e5cc82820800a490568108012141bd400280839cb900005480721658580048080115f03925880b408035c30301808050080010f09faa0807c08000f10800355022ab90018080152b05b668809e1fafa4001e0800d550062c0804e0805f270100348016,
  0x35cc44010e060158030008001e701bfc8809608011d10d2b7480220b5cc800500801bd71fbc68803a4abb54001208004bd0d7790800cd217e8000c08135fd001260800c01c5a8000607f1ac001e0800013080025f135601005a080006108000ad0f8c65004e11ea7000181acb8000200395c0000a080060722c134808a287448002013f7d80018080bacb002a3880dc0e5ad0018c0800eb700cac88026080035f00df94801c164d9c004808e9d404680800665005f6482700896bff0000fc801499ab7c000415369c000e0a97b5d00000880060220fc002a7cf35800b808000b508001070a12c9002c08031ed05c06080600802849001a20809c0800a7f030638801c084e35300009080060801b6515f684800e083307d0003f8800c0800b1b0046f08048199360002a04a3d400be08014d50075f0803619e744003208006bb06ad0080360802b55008194805a080da5d0014e0800a,
  0x14feb0003c080c685000d98801408012370068b0812008000a708004e102257100dc6643c80036dafe2c005a08024df0050e8806002a2b80108080387d006ee8803e082b35d00013c8094080a187001b3c801a080479900499080b808050e30017a0804817ee300050080055100521080600800be1003c50801e0ca544001c55a6ac0024cad12404e20d0e70023408005270031a88130080092b002da880320c50a1b000004806c08005cf00f35c802229f3e8001406be00002e080033d02b4948018035c94002c03b2dc002a0800a9307a288800403e3400018047730000c08000c7080015b37a2f9002a08022f701d214801a4492300066080cca700071c803c0842dff00035c801c4621ec0024080281300267c804403a1e40094080c82700236480783475ec006e08014bd0019f0800ac5621400c8080033703972480969534e0051667944400280af23c0008,
  0x1e69000200800f6701c5b080a6032094000c0800ce3034e54801408001cf007bd480160265f80020080060709bdf8801e080028d08004cf015e2d007e08002dd31a380801e0869d4001883e9dc00ea089c2bd000040801602088c00260534680096080d5910004fc8226585f9003b6a0186c0022080004708003a1034e61000208030df001174802808001fd00c80481dc080110500312481ba08001eb00b8e0824e116b54000c080013d346574800603ade000280800a610485d0800c080018d0092588066080a0b7001d6480240800359005eec802083fb3400240d5184002e035d0000060804255005ba4807a0801a2300bc0080a66d22dc00aa081e45d0001a08132080e08f00032c834e0803d6f060220823a080103d0bdf748016080240b0d4340804e0c8514001e0800bcb0025f8800c08019ed03ddd080500807dfb0064308058080006102b980806c0801d950650588014080185519dd8080226d6af400c6,
  0x80480103b99080305ec9d0006ca3946800180832075000368801208005db061fac8010080138b00132c80200804bdd00880480b440e50c001c65e37400540800dab0b208c8048087c16f0000cc8008ac712c002a0800a49010178801c069bd0007e0800053080009d30a7f5064a0800265006f208010080236b0006c080600800a136aa4008018080183b0032708024080008308000e30208c9003032350801500892a410000d8809231cf54002808029830a73dc804808008db8b8a2c80780806593005c6480b008001a336a0e480b40dbae4002408001cd06a22c803c237c5c0006533e000028085bbdd0000f080c6080d0ab00678c801a07dad0004e08025bd013ab48048081924700036480ae1854c800e808005fb7fda7883e64f8c140046080035bbe2cc080d8d0b4b0000662d57c0012132de0001a04b364001803fe54004808004cd0b9bf4800c080b25b0008a4802a08040a30070008088,
  0x8005d506c96080b4cdd388005c08001154627c080180800cb901a8d0803c0848cbb000178800a0807af50037748020089cf9d0000648028222b1c001208005b352bc908042053244008014b2f4001e080ea890059f0821c03e5b802280801fbb015e1883480802c8100c938800a21d53c00180800161051c2480ba08793610000c080420804b31010a04801416fd3c005e080020908002b3007579008c049640003c0ff958002429fe0000166b532c00960805723021018807808016b5005ad880960801b2f0eeac4806605cf400008080161507ae308006080052900436480ca080fb8f0002d080980bd6200030081acdd001b808028080022d0da43080329aefac00a00801a230516e480a28b843800380a4908001008003a101c6c8822408004a902123085f2a4703c002408016bd000a8c803608a5af90000d88006bd1884002c2c3dc4003a080002508002e30e070100380801337269ff08060,
  0x2122b000c8080037704322080160800529007b84804408027af00d43c80060819eb3000860801808020fb019b50806a0800745008d0c80620a07473000008800c0800d7902aac0803a082338f000174809e32b310000a2518a400de0810bbf004a4083e0026f800448027e700096080092f0058d4803208137b90006e08004b41398001208000890df4c4802408001370253a4805c0801c1300779c808acb01a0004808000351ff9f0805833e9a00042080065b02b1f4800e2ee940002415ef180042080af2b0014148022038250002463931800860aef5c0076115b30000808004fdc321208030081b9c5001e80803408001b70b9e38801408024cd00749080de08033d300529c810608008bf1aa64882b208005ad01577480e0082932700005c82dc029dec002a083ffdd0000388046614c4c00b43eb34400300804c070016bc80540809d2d0004148014080199300278c802408f03670000148016,
  0x80253d0032b080248f7a78003a92ce5c002a080199305f820802016cd6000d255ef1c000a089808003c08501f100009080da12cba4001679d310008008016e1042950801808bde8f0000208018081e4a30000b0802808050290024608024a89048002408342e90000f0839838ffe0008e08813af0000cc80f8080041babb3148072080abc50033b0803a08105bb000234804e3661e00032080467902cb3c804e10dfe000c408049e50011b8803c027a200092081b13300139c80720800de5169d6880103496f8006e0e71e400482464e4002a084f45900003881d40352d0002a08207410005e4804e080006508000c7044f6100065f05f4004c0a6074003006434400d80803c53011ba4808408000b3d230fc8018080018522902c81342c27440378080de9d0001cc809408729a300009c803608009f720a078803c08054b301bf9080480802abb06f00080b008048e50341208058,
  0x8002654c0840800623b52c00181be3cc0004173a3c00922ca1d8014e09921c010a08059e300360881980806b23003118820aaaa484001c3d5264003c0ad01c0008081275b00017c80640bd81c00360f8fd000064e87fc004e179088000607bb64004202d9d80098050b28009c14b33000780b0ce001f00806601000300803008075fb000360800808031730005508142100003b3ed96c800c057cfc008c08004cd00cc5c806008418401260804d2f002f508120064c9003b2080051502886c8018080210d094be4800c08001fd0c72fc805404d49c002a15a338000cd92390004e1845840008032dbc0084080440b001edc80169871b0003e0f176c00723df870002e08004252f771480f820cda4017408057c500a18c8004080b34500687c800c83a48c001846b204006e,
  0x64028000a01e294003c69c33c002007ae940016058fb0004a1079a4006a6b503800b0ac56e801424d283c000802fd8c005a0801633025a8080780778d000fa0800773003f0c80a808046270008948020080003b0a4d948012250348001008006791d9838804404ec40001e2bb0340028aa756400b608009eb0e183880540800c83036c208022080094350cc1c80080800f3100152c80b40808c890006f481120294c001800462c003fc112ed80006030744004a080043f00c368803c569cf0004c080b70d005b988078080073701dfb880ba0801dc502277c802a0800d813bc2e0803008001010dd4008270b137200026108764003c0955b4003008d8c85000064806c082d2890002b4804202642000120818a4f000d648024092c0dd00001c8018c0811c004e080052900c2d8802a0809ff5000724800c9e6bf4001e,
  0x80276d02d5fc80060924d0000a08035dd003eac8056082e10001e10d164003a0802905058ce080b4080038b0054188032080035904096c806a080002f080006549bc0100122e2b0400120800e1700520880120801c8b1910c4804208000c1085f50801408016af1212388058bd691801460802c5701a33c802e563910001a5dd2d4001608027a70134108026080010d080013904310d0058561474002c15ca24001620df300042081fdf9000654804e76065000e00ca4b001ae2b164c021c080028d01b4bc8060080c25d008f4c802c043504003a08001370a983080500834e49000050801e080007f0800089036845003c081aaad000eec80d208006d3003ef8804e16c1d400665467d0000a084098500003c80020800dab016688802a22a714005408a96e500001c8052080e61100205880140806c830135b080a80802fe702fde080360802e25004b2c801008001fd08005a701788d021208002690dda70834c17b0f80008,
  0x2a16c012408003b90075e4803052eb7c009608002cf00b6708002335af4001e0829c23000550804808001a3008c208006a68794001003c06c00540800d2b02f4fc803606cea0008408000fb01870880260891a3900001c803008000c72a6cdc80520803b59003618800869bd88001c0a8180004a080010f0239b4801c0836d69000744800cc337bc003c0802c9301919480560ad8c7500000880de08164e7000a3c84ce0915a0003a4948a4009608538000140d2ec800a636cb4c016408020ed002bac80460800971a44c7880860832e390001ac80780227ec002408102230008fc802216671000081a32a0002e0b0dfc001808004550081e4804e8cb248002008146f50001d880280807de90152588042080206500dbb4803202d680005e08025730f771c810a3693d0007c0800af1543678808c290f60010e0804d8d0019fc86ac03a50c0008,
  0x5e4a4c0096064e200046326db400aacfa340003008008ef001d608016080f3050001ec80384f4d8c001e08016b5000d5880420c3e6c0046227a78002408208250002d0800e080125f32de0c805a0800859002ce08090081c39d000c4080ac3a351800480825363000d6882540800d550152308060540e500006b72e2400720add80017a0f7e8c02dc08002ef00fc74801c080025f0de27c8008080456100d7b480726a33180046080030508006f1008665000608005570ddc70804e080017f011a3c802416d82c00e0082956f00013480420844c15000058802e080eec100396c800e080264b034b108022095e3e100000c80360d9ec00006080034720d954802a3002a000480800b1100639080920903b8f000044801608017632aaf80809005f160002431b078003e56bfb4006a0803c17005058803e03dfcc002807cfec00aa08040870035488004054de003ce,
  0x80079f012a50801a082c5090005cc8022361ae8006208051a70025e4800a08001af07eae08008100010d1b073080ac08000e50c29e8805a0804e8b008c64817008129d300039480060800b99055ef88058080a4b90041b880065c334c000608357b30001b08006023424002c0cd8f4003c083fc97000044809c08007eb022894805a08005fb0089088652080101f1644e4801a3b8390009c080043f03f778803402d5d0000c01c9380012080455300b124805004f56400d8080561702264c804202f780006008000c12fc740808408002d70079e88064c837300012081ef77000f3c80e008005cf00ac64802e080013d011a30802605732c00a0080399100537c801e081c5c7000f48800c08000b3080014b14aa51002a095d0ff00000c803805425c002801fc44005408006a30b751c80de842388005408000fb0158708686670f64025c0807a050186e48006815160002008042b50015e0801c081f13b000498800e,
  0x81573d0005c4809c0813b6b00263480080800e0931ca84800408017bf0aec3c800606b5b00024074c88005a823074008008985d90000bc8016290e980044081a94d000da080300801f4b001f40800c0801db301b548803a08612c700003c80180801d1b17b8b480540af4f401802b0cd4001a0816793000f688018080883700650880a208035ef005aa48036080016f16b508813c0830a4f0000908452080006b057094c02a080732b00a0b8800c08000ad1f30c0800aa807a4000e0816c8b0001d0802a86bc1c003408049550003cc80123a20f000620800c5b0b14648054081649300064c80ac3719040096080410b00774081f44f8718000408084250108f08078080150b055ce0801a0803a4b000ecc8064240d2c00e00800ae7015de48004c823a4003e795b2000403f8760000208025d90059748084081036d0004ac854408002870800745006c8540da0802abb006a58809a08000c50182ac801e08006f100ed18803c,
  0x80090509fa7480b6080015d0a97d88006022cdc000a02a4f801940f92f000600800a67061d908066080013300f1f4800c46a81c004605f7c00038061510002e08034c9004854805608004bd00b4c8807001fdb8003c080144d0092d08002c001cc0012033b3800664e022c00305a379c000c08001754cb8ec800603f9f800d60800f170015e481820801a2308b1c8801c08002dd0a1070801405c5e8006608013eb00e9fc81900801a2f000ce482a8c1d5f402882352f4005e0913e0017c092e86f000038803c0835257000110804c081bf2f001638800e4ac4a40010082420900015c802a02c08800540307e00030466ec0005603ced400420802be706a1b0804012b190002408069970030d880a40800dd501030080600877003000040814e085706500009c80e0080163300280c834002d8dc014008000bf0800293061f3d002208b85c700006080ba,
  0x801d7b027724800608008bd11e300800c0800049062c788030080181d001118805e087534001a08083570116088084080c1cd00a730801209778c00040829f710008dc80440800b8d00139c802a09ca0d7000008801e0801a7d17156c80461dc1c001345c8bb80064b6dc30009e0800dd301630c8066080582b000a288016080019108001fd00a14d00aa080570700369882c8040b48007208000ad08001eb02651500b6080035f89d6b8837808dda8007e4910d4003c5871dc0004080143b000dbc804201c4880036076104002c1288e400480806ee300976c807c080201d002e5c804a525c98001c3359a000180801dc50084f08008099a4e90000208034273d0800120f825c0026084f60d0002a8801cd2363000840803d73006d38801219083c0020066f94001c03ab84002012749c006c081b30d00057480fa08185cb0016e083f608059e30094ec820a080001f080009d885de1407e,
  0x809c2b00078080180800029080067f05ed1100065a774c006265f480007e473c240042c9ef00011a0800e7501fb3480240819ec500165480b8080728f0050f480140ef3a4001c080050b00756c800e080064703f0f8801e3cc8cc00300806fd3006f4c800cd03514000423889c008c17eff40052019e600030035dc0065a68f9f40012068988000808001b7032f7880720803055002ee4803c08015910022dc80ee082c15900006080380803275003710804c0800a7501405880aa0802f0b007c0c801e13e6c8000408006f11f470080d40e7158001213bf2c009c69181c007e08040eb0163008018200810001c0801951014238803032a5280014080296509c130800c049358001c27ccc0002a0802c2f03a6bc801e08030a3015ab0800808336000120801b4f000b8c80045492ac00d209cc3000b4063af8002035a1e8004e,
  0x80343703282c80920a6670006011a6d000220803e2f00dfec80422fe9980006080059f00279c801443786c015608027730033f881f241c24c01603566c4020a08001c100a770801818dc20000c71d6a80096098e2c005001cda40064080009579f9148002080068300dc10801e0800e6b006f1c800c08011c30018d48010d699bc008631f4b00030081d755001430819808002a527236081902bea80004a086a579000034800401f134000c1d973c003608048a100c5a0806e0490e4003a0342f00020080349d0006708120081d9dd000310810c0800061080009734e979012e08000df080013901d0cd0076279750000e0b493400640807ba10008048096082ab1d0002a08140080a5c5000da082b60848f4014a0800b2901a160806e086bc4002a08001390162b0802a080034708004490119b5010005a774016a08000472799f8801c0804561000930803609b1dab00000c8012,
  0x81716d0000c48048da1604013c68ec8c004808070ab00228c8008080251902830c800a08008ef0157988048080508300df68801401b2800016494c1c00440803481079e1c80b408016db07897c80340598a4000608375fd0000f08048d156e000fc080048176cf9881dc084d1170004108096080f7550030ac805823d5dc001408001c12cc1048046080062f121f20807402993800c4187b300116080041b0354ac809c080143300997480960801525002d20817a0a7854012c080496904162480be5f85a8003203029c001008004c1af43ac8032238730002215f7440014080425300370c8142078d80007420b408003a118b3c0018100000d6387e480fc08001cf10eb9481800877dcd000024810a0269d800061645f40004024aec0042080792b01329080020c806c0010daabdc00b408102290000fc810e08001eb02c86880d40816aff0019008016,
  0x83f75d00008480180807f19001974804242d6e0000209559c0028080125301a96480660802d61000c0080780800e1d55179080069d076400240806e7b002eec8068854d34002a080019102a14880be0801f8501818c804aa28768002808020770018a88024143250002a0800c9100d3ec80420a06c8002a129bac008608264a9000268800a08004090c6774805405a09c002a082a6830001688072030d5c001e100002b080007f08542900e008061cd0002d8807008000436d44a881d408331cf0000c080b0085505d0000e0803c52b758008a18f50c0012080a8a90010908022038ebc009208178030006b880dc0b33d001e008001670aa91080de021ec401740801c8d01eb4c801e100085f037cb080320c268fb000004803015edc400840801247022354800608016750b7ef8801801bef80060ce6738001604ba5c008a135c1803f205cd140036820d680012,
  0x4cbfe8003c0806e9f0006b0806425a4a80030080d94300148880305f3598003e0800eb910594c80780800f6b0033dc802a4cd3380022af25dc00240803ee700aa04801e08027350048c080180800a8b0d30b0801a24f8fc00542864a400720801d9f08f63080520801a21164484801e179a90032034f73003fc0800c77029eb88240080141b077fd8801608046c7021ef4804408001af080029500d4e500040836da50000fc8018080016701080c8006080061f16fec0800e080bd7100585480047438ec000608000b314ecb080200802c870032f08016080015b075b6480060805a95000768807436cbf000b2080fe750060b480240800463093a7480060800a4900a518802c08019510125608018080032904ccf08028080881b014520806008001070e7c60803c0ff288000206becc0036d95908003a080021d00a73480121b5b2001220800a1f0343648348082ba4039608f8600042080049d0095448004,
  0x8009a3183ac0800402a348003e8e286c00940801867000d74801e0898957000018805c0804d5100082080300838c000700bdf60008a080006b03ef0482b440013c01dab3f3500204080008904526881b008007f70b4358801e20f0cc001c08044db000f3c802a08006850079808008265610001c2ca918004a080d3fd002a8c80420801b730b6860802209aaf4006c080419300099c80a8080a07500482480380800dbd39683c80603842e4000408004d531c764801208041330114a88060080040708bcc880c09386b8003c09c720003208d16c0016080187d0145b08014aa3d38003c619070000a203d6c007a09c53fb000008806c09bd1000c45416c80066086b8c07880801e07000af480100803f3700144c800e130e10000612568400100802479018c5480320801ddb000820801608011ef00fc548096097a29500001880080802ea303aef88018,
  0x5c1dc000a080007108003d10250990042347f94005a080031d08003470076e100480395d0003609e8ec003c44f63400d80800107577704808621db70005e080033d091944821239b5f002d608010f33d195c80100800119080013d25e84d002a080015d1fbdb0806008068390158d0801e185ea40090081e8a500009c80f0080020902541c807a5de180024a0804d8d001f2c8020080222b00694c808808046cf0395c48018048d5c00481fe7140074080059f003fd4800401d91c002639ff20001e0802329006a0c8016083d40900010880780ce268006808010f100e608802a083fb090000648292037b00000e0804bbf0106b48060193fb401420805aa90010e0817002c140006008001990a3000811e08020c500873c80a8065db4010a0a60a000280860a4b00009080560d2c44004608071e1001338805402c2b000f01da7b0000e080012501284480a608025cd0006d88014,
  0x8033fd0004a480321d4d7803be8af5340294031c2c00080801c8d000fc4803c080fc9b0019e4804c0764c400ce04d878005a091e74009608007732744a880120801ab90879f4805e085215d0000a88002323c84003608009c755b0e88028081f6750003a8805401aac000a2085c58d000234804e8722e000bcaaed08005206b2a4000c0bfcc4000809520fb00002c80420803865032408802a0800ceb5965b4832402d5e401da08123710005d88294080055702092080660800a854f8f948090076ccc002208ef6cf000030803204060c004c08008270081fc801a13eac0003a0840bd10001448054087347d0001748006183438000c080016f57af80804811e650007e554964000c19c224001e06bee000480804f85000990806c0820167000f7880026d6c7c00427dd8300022080334104b89480e4080004308006bb07146d001808034970004d48044,
  0x802cef04905c809608007c3023028800cae2700003c06f61800080808cb1006ba8805205cba400d8797f6400c80877f4500019c8034085866d00003c81080805d3d007c5c83ba080144d00394880200629a800304a9c080006080576d000904804e4ef6a000120806ddb00114480160800c6d020b50803c0ddda80006080c34f001f8c8074080060700e6d480240a1cfc04960803653008e50802cc1a8a800240eef100028080033702b44080260800049065ecc800601fac800286237d800781203a8000208012413bc4dc803008029c30668e4801e08004a942309880ba85bbec006c128ac4004c08066f500609c8078ab6bc4006608e968007a02f3740006080259f0e34f880280815161001818801e08149c500027c80ba8cd6a801b8084f02700030880420854bb10001cc800404bc9c001204cf0800061739ac009ca21c44006c,
  0x80030500dd20800c115fa8000a0cf684004a6dcde0004e08030df002eac804c0b7b7c003c080293f009c0c80200829a2b00053c803401a4e40026080480002808042830006908192081012300093c81b80500bc00dc628674006e70a0480292111354000e02dbd80120080712100b938802a08014cb00e624807855499c012a080025f73b7b080020868a2300004c807e29b0300046080015b096a8c8008080204d0191fc805a033fa0000a080582d00063c8002038d38001c06c5100036080a1ad005b8c80f80800b6f7c2644811a08051f700194081ba518acc006c08acd1100006c801208005e703d590805a0804bdf000654812e08014750022c0826e641dfc008a029610020023d8500042baf194003033e48c002a080035900c6e88012200000d956bdc800408fe995000054801e0800923d018b0808c02ff1800660305cc00c4,
  0xad442c000e321178004008012df010db8800e080258d00151c801c4524b40014192db4002808f84d300003c80020203f80078080011901ae4881025db9d400f4d1691c00e4090f5400500800d4f21252483403f83f400b00ae22c000c081b1450000ac8084625dfc00100802f830017ac80081527740136080eb63002178802c080817f0034a0816008016090df1a0804207326c008a090e60b000018800213e1c400480811a4d004724801c7b125400480817d71002394803008010af3e1264803e081d50f000bb0801e0800bdd0186ec8042080024b080059f009d11005408000f10eb2b8803c080009708001070288b100640817daf000e5881c4080148d0780e0807608008f9002844814a080075705fd6080b60806e030064cc83f601aa88002eaa4444003869e9fc00280805395011ea4803608002e34c4b8080181ea290004808006a10c6840801408172b700048880368f0a740126,
  0x9367f8007e0801acf004cbc8018080067f0496d48006087f3d900009080240800d8119c788801283ed7c001e08002a100d998802a0807af90023dc8018080005308001f3138e3500361fc3f8007415a0f000040816d270016388032080ce8f00016c800a0801c5500c4b080181ffd40000c08005cb011e388026042d9400300dd824001c08002cf169a1c806803754c00060807b2b0163a8804808438e300039880225f60ac0012098c7002ea024a9c02fe324d20036e0c22e400162fea880038080045500d5e88004080019908006cd00a7a10074080008308003b90914390048087be4500005880340b7e4000da207d54002e0800119080047f014c71000208021f1001414802857a1ac0012080035b023268800208002870747ac8046080028d33a8d8801e04a7cc001e192f3000309e9eb0000e0bf7dc003c0800eb12da874817854fcfc00020f3778003602fdbc004c,
  0x3c87540014080138b005d4480060800fd9031eb8802e033eac00320bfdb8009a01c86c003e08006fd05084880180a97623000008813608049e10007148014080013307711c813008003fd015d1480747af2ac004e08035a10014c0804e08001df0724ac80822d0d20019e080e837001cec80180801a6904470c8306304b7800bc081156f00041080182c4d00009a080008b01e63c801408258f10004e480284110b4001a040ea0001c0800e9501327880fc06ea90005076c970002e080061737710c8044080055104c7e480b4987c94001604d328000e081e44b00043480be080001d08001752cacc10044041608001012dcf8001a3c0184002e17d3d8000218df04001c039fe4001804377c020c72989c0144080091da8a41481380853d0d00009482b809d24c02fa08023d5001948803a080006d080036d03951d00480800cb502cc64803c080069d0023ac8042,
  0x817ca100021c80680c40b4001002a8dc006224efb0000c080031309ca1880460b4564000c92226c001e08002dd10b58880080800b8d00f02880c047c438007e0801f8500505480d6bf19c0002a0800067082ac48008080159b00b99c81e60c7ed00082080007103596485fc08017ff000f648022a372b0003008048e5012b70803805648000100802965000720804e08000e505d54c8044080283f000f8c80120d2f0800044d7270000c0800923004878801808000e90e2098800e0724dc0058042b1c003e080044f2c758081f20414c40028258b04000c087959b00005480120800119026610805a08003c701f734804823afcc010208000355a9ee8802c0c5ef00018091a883000040800c0b83a8001804c808003c08016c300428086940808c1700379880680a130050000088034100001158e060800642c53400028a2390002e8be3840054,
  0x1fa94000808007f713f6e4801607890000187951b0004296858c0018080038b1455fc80b40800d8102937c805404031400da1353f8003c0800c9d113320828808007ed0508d0801608006651965cc802c0800b2db02c1c82c40cd08401b408002f908004d50058bd03380807925006584801608000d3080062f01224100420800d8d3d5324800e080dcd50009a0800608003d7985db4800408001150a75ec80240376a40018080156b08c6ac8054080020b00cdbc805a080031d84bc58802a08007450088a480303032dc0056080063d01c5088042080c38500a064801208005cf090bb0800a080013d018564803c5d68c4002a08007f70168f080a808000b308dc008128080098500347080180800d87352d808006080bb9d00014c808801f7ac016208c9197000060806c05eb480048092d8bb000018832002913802621b870c00300801e6d002874801a068320000c080234508ecd880840b6780002a71c0d400c4,
  0x80202d001a8880aa08f67e5000034802a080060d0df9d0801c1722780036080fbb1001cec80ce080049d03529081268737f402ce67b948014002ed3800762acf3c00240802627002d9c800e080052f03c4e8800601a74c002280d8e8002c85e4d0005808006f7488dc080a2080addb00077480ec08032ed004994813c087c10b00015c8038080762d017674804819dbdc0006080186716a36080820efb2c002403498c00cc42099c0036290bb0002401eee800181d71c8005008000c10354288024080febd005d10813626010c00680821bc500007c803008017a51f4ce4803c0877ca700008c80340801a4d1d664c800803fd54014e36f4c80038348b18069a08010c1181c4481160fc2c800040800049082ad0801e08016e500611480320807f61005210801c0800dff032e3880080802b5500f6c8802205e38c000210f9c0005a0b81d40028,
  0x20a0801f2a8782c00160800dc70a4268803e19ef440006081fd6b001640804607596c000e0dacf800a008001a30225a880a808002b346bc48806699497400441de6c400700801fe70d6c8c802a080015b0db18083920eec6c01a44e6e44004608024f5013368800c0800167a699b0802a08011d7000ccc80b608000290800241197b91000a675b1c00f82c3164000608000b5bfa020805a080a1fb00d654807c0a311c00260800b65b8e3b88076080d21f000c0c801802deac00140703cc0030080c641000eec800456da8c00f008000a3033564801a08820e50000c880460800371007cec803c08019c7009114804e080694f0205c882360c57cdf00000484420805117000af8811409b730001e0801ab9018bdc8012060150003e160454003608013f3000da880ee083a7e30004bc806208be980030030838009608005276a9a5c80060832d000421dbbf4003a,
  0x801e0106e94080361622ac004a090d40000c0881b27000038809c08205b1000190823a0802cb700e114808e080a98b0002a0805ad19db4012c082f7ef000084825a08008e900562080241aa2480016a5c36c005a08196d50016388006080202901431c8048069b7c00aa0800329011878806c08026dd000bf080540806cb300083880240814d0b00034080f62d2f2c018c1fa64400280804d29028884801e0808f4b00a5f080180e1c00000e08024b50006ac80a60801f1b000cd8802cd2b0c002fa080031308003fb01cbc50034080003b080005936732d00480800d3d087da4801a0809e2d00cb20800a0800281010be48002d6577801d40802abb00f32080a0080fde50005a0805c0807efb000518804608025bd00852c8024787b6c0096021708010a0817c17000cdc81660801147512328810a088f92900004c800a08003fb06d6e0800c0925680090080ee670036488008080e89300341880060803145086fe4805e0834f4300009080bc,
  0x976980050063c0800160800dd53dc8cc80020804bad002758801c171600008608100c100022c804c31e08400127d3328017c084df770002c0818a080078b001f448230808114025808f0bc01785c8fec00200800bcb142954802208082330014e88030081f1ff000288806c080050b4571d0801209355cf0000248042080794b001ed8801e080039701bcfc806ccd2e4c001ab3ca80001e987aac000608363010001e8807e08006830e72d48028398c94000808034f10019ac801e08027170200e080460b8aac003e080001d178f1881441f2ef004aa08885fb00002c8174081511900051481f8d347c4004e03c7e800060805f090004f4802808007d31ca244800c08000c51f82f4801e0834c5d0000788018054258008008029c301b778802e08122710001bc8042081cf010000a880120249e400c6080009708001b11625890054080003508001cd27b61100240804ce7005898800c08e1d00048,
  0x800b6519b82880263d7a1c06ac0704f4017c08046a90072ec8028be7184000808002090a6e5c803602c3b00010080052f049b90803808005b3006a00800a080033700492c801e048930008c353858003c393ca0001c0802e3f020bf880088ea738003c08157a5000be080340800b93014f58805601a854001806d2ec00160802b2707479080380800a8509bc808012080033d00a4a4800408006831ae11c800208074fb0026b08010028b90000c0800bcb00766880f0080d0130001c880020d7b64002e080017b08002090336a90054095f700182378d5400700a9264b00000c81fa03add801da0800a751d4a9c808401cc0402b210000138b30d8800408011fb070ef0800e08003f50e899c8034c69aa40054080095f550d6480362025180020080042505c908809008b558002e1474440032081d891000aa8801019cff8000c080051b007d40801e026b14007e,
  0x8000c70f7560804a08002e700727c818a9acf08017c03608000dc020d18004801a598007e08004090fcfe4802abdd6f8001a0801db7036b848004a006bc00440808aa30078148004081681d000c848036080003d60cab080481000017080003b10cf2101c40800c9d795f8880c0aab628001008088ed001c9880500c83980022080d1170021e4805a080021d08002b3040c210008081e2f50000d0800c01adc80024080632f00ded0816608003a91646c485f40645240042cf745800748590f0004e01fb0400286860c4000832882c001c09f116d00000c8108350ae4003cd41aec006ea8500800be39ac140012027498000808015d7004fe8801e08007db00272c807c0de4d400024b6890000607655c004ecb9bb800640800e750c8a60801406806800ae080011505fb34803a1e151800140801c99001f40803c0501b801a8,
  0xbc59a400301188fc013a08006b9028a6882b0037d28029608002b313f15c82863b7db0000e0898e400360aa7680022269ff40008021944006c0827a4003c33488c002a3c9470004e0410d4002e080a987000588801e1c3f740006082d985000a5080140805597021a4880120bd974005e08065e300dba880560815db100118c8010d87d1c0024058b24002a11bfe000380cebf00006080021d0348a4808208004c10f996081f408013570063c880540a08e8f0000108066700a440162080017537238080105667600062080049d10ba7c802408015bb000c34801008004c7007cec804e080a289000af8800c0800e3b008e808018080401b0003f0803c0802303016818801e2eb9fc003203038800900808293000728801608035c306a7ac80440802a9d008d5c8040030774001a03e6f0020e01a2ec01526f911000e8,
  0x8031b101818480be08005ad00288080c83c2c50003a080144d002d848042c8ca18001e064be401d010a3a4005a080c0bb001328802a26c24c036668fd38004c08005d100b8b0803eb8219c0016704ad800304146d8004e08017cb078a14800c08002f55f360480485880fc0062080155f069da080dc1265e8016426d9e0002a08005ad005bcc801c08008270155dc802a08444d70003c0805a02ca24006811b6f4004e092f74f000020815c080361101c4a88130106ae800080806f5301025880e408013eb049390808436c778044808004eb27ff788014081590000a0339cc005603457000605dc910001e088414000a0800359dd05e0802a610d4c0056026ba00016091a64018e0801e8901f1c8800c01cfc000a80800107d6e3b0802e037fec0038c6532c0016080e4d3000588801208011e70010a4800c,
  0x80014b08004cf017fe900b60717bc01ce0801a6b0199f080c604375c0016080035b0095588018274e780038081ce7f000148804c08146650003c0801244634c000c080039701bc9c8036080951700bbc8801e090264002c0817ae90002ec807c08001e7009354800608001b1017400806008015d70474c0802c4863280046332d6c012e08000530e3800801801f57000040800ed508f8388072284d84004e0801ead00ccd8835008003970459f885e8080013702096880640803463001ef080204bfa90001608d3f7300002480320800fb5002b40801e08001df05cc548010094217100003c80080c5b6c002208018670009f0802a35eb9c001e0800db704c5008014550408003c080229d00ed20800a0932bc900000c805001c41400060800bcf23f5a08036080b8cd0062a48006080047f00a258808208004550034bc80660803853014268801e08029650b466c800c0959c1f00002480960c4848004409d270002a,
  0xa026c01b817f78c011a080015d63ba68806c11f62000220802333002214804e038c40003802d6b0003408021e500ee9880ea08003df01b7d482d8082b88300011c820a1ae8b00006080af270001f480280e1b0400180a2b64000610000433b8698802608009d90537a480100800745002d9c804227eb380030080862f0003d8811411acc00062070ab4001cdb3abc003c9bed9400200806c9b00371c804e080107937055081ea0819229000834811c08004d50178dc8022a574a0003cb113c800140801609000d008276080392f0046048018154d6c00100264b400245b97ac006004248c002aa18ba80006d9805400ec0800049080033d14240d001c08972ad000054800c080e90b00117c8032c7c1b0005e43602c005c08feabb000014814a058e5804863f3cec00ca12a18800127e8b4400380802da100a714802e,
  0x80006108000893611f500260806bff00ad3080f6049064006ad75410002a080e2c90001bc8024d6f32c00ba08015170d55408210080035f00bee0801a05f2dc000c0b773c000a080002b08003b905eec10062112a8400520801bf707af588012169d1c007a084f7e7000140806c080032b013168817e080a1b7000654829408038e3001dc4800cafaf7c00501aca2c008a0800aab001838812c080d0cd000320807808013f300e6f080161dc9ac000c08042e301383c805409cc45700000c809208000bf2376e080ea06b08c009ad65dc8000c0833b6300018080da0801dc50016c4801608003713352e0800e01e37c001608020290eecc8817608644b700002c81c00984aa500000c800854d774000a295ab8004448ed40004c09b4a8013e0dd88c00961f740000080804b43000550805406f1280010044ef80068126cf800a808005e76973888034d59ea00042,
  0x10378000c4039e28007a08002570fa5dc801e4d640800040800b8d2ed7c080180827ebd000090804266648c003848036400280800623004704804e080715f001d7080840800053063b2880a4080072704f1e08130080ba5500390081880208f000460d31940008080065520d1ac80420801231002650847406ab2800041b6ae0000e080e90300541480161fa4d800060b499c00361b0f6000140814ef70001a880b2104d24000237853000220801169005c0480840823b150005648008086578f00019480ac,
]

theorem S0 : RSFrame.seg 52999910000000 52999910997572 0x410400000110500114000114100000414410014410104104041040110015050015504011514004051455511455454455551554515550515551411555555555551115555455555551555555554555554555555455555555151455455555555555555555555551551555454451551555555455515555455555555555551555555555455555555555555555555555555455555555555555555555555555551455555555555515455555555555555555555555555555551555555555555455555551555555555555555555555554554555555555555555551555515455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555554555555515551555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999909991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999910000000 52999911000000 52999910997572 0x410400000110500114000114100000414410014410104104041040110015050015504011514004051455511455454455551554515550515551411555555555551115555455555551555555554555554555555455555555151455455555555555555555555551551555454451551555555455515555455555555555551555555555455555555555555555555555555455555555555555555555555555551455555555555515455555555555555555555555555555551555555555555455555551555555555555555555555554554555555555555555551555515455555555555555555555555555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555554555555515551555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999910 * 1000000 ≤ n → n < 52999911 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999910000000 52999909991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999910 <= b) (hhi : b < 52999911) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999910 52999911 RSData.cov b hb hlo hhi
