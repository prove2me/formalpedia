-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999765
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:04.967231+00:00
-- url     : https://prove2.me/submissions/ece973f1-808e-4338-a52f-156f6c15bbeb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999765. Every even n in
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
  0x800d2d00a85c803625ebc8000a0800ed105bb0c85f40807e9b00dca4800c5198ac00a835625c00140803367037d3c808e0db330004802c3a00050080d013004e80800c0308c8011e24cd2c007a08004d5031318800c08049e70009a08046686c040038797e6c003408004071ffdf48002056cf800100804fdb02032880140801d95001090800c08000a315599881020830d3f000064802a080046302050083c00800c0b001a808028080074b0168308020080ecbf000250803c08123e90000e8807806b6d8005a2c79bc0042080c07d000410800a0805579002094803610da3001082a204000740805179001988802e0813a41000384803c08057230003fc804858478400144b65e4004210c178002e0f180c0014082b24700009480be08000df02b3f8801e08b894b00002480360800fb50206a0800e62b19c0024043b04002808050e301800c801e08024af000c90955c,
  0x8014b10010b8805e02ed1c004208000df08001f70318a90020084548000a43d1b400120800053552210806e38e7e400042672ac0036080050907356080020801ff300e54c8018080536300178c803608276e3000400806608004d500fd3483ae0818445002168804c3da34000c00808365003fc0800e08000e30800463013e8d001811f17c004608010910477a8803c08003b30390f080183abe400038080139102971080e808001f373e600804808007571c659082a808016eb006920802e0814e1b0004d48032090b42d0000208022082bc03000084809e08010a3010ae0803008001cf00f08080be0803373028d4c8068052664000a0800c3100a8608116080368b00698c80220833d000620802527000f7c80fa046e1800620feaec0192080020912d93080fc080187101fd08800a3883740018080c0d900060c802a08024fb0601808036080021d6ddeec801ec006d8000e9ce9bc005a5ee8d80016080010dc2d864808c,
  0x80038f44e49480246ae0840042080160f005d48800c76b0000030081286b0001e080180800a6700e2b0808619e0140018080040900f02c8034c2f64c000e22c99000d802cc0000d80af1900202080004f0e58b484c8083f23f0004a4803c08039e5002bec8092080aa950001a0808a08a427b0000c480ba0804f490014a8801ec969940006080ff1d0008b0802216fd7c001e081e107000090800c085946500007880020800607082cfc8034080085d244ddc8086080004f090d40801e6eefe4003c0c0664002804b72c002c391e7c0046047448004e35e29c00ea080020b0800259032da9000e08002b300590c802e164d9000080801d0902bc6080700802f0901368081d00800a9900202080d86880700006081545100062c80340808ff90006e4806008039ef048324805c0800481119a048018089c5c00400800b998d6384808c71181400a2080a0b70001b882c809663c10000188080,
  0x5704a40002089ca0f00007080880db54000204800002d796e6c046080020b084954800e1dd688007ea5035c00360800959075730814801ba20000c609798000808035770018f8802e73266c003e0800427021520808a0a3d8c0046a158c003cc7701780002ae3344001e021dd800300802b990178b8805208002cf009a148002085de150001a0801838c8f0000c1c2b18002a080013d0aab6c8070b7e12400d803f9e4000e086288004c0801ebb0258008012080c7cf0003e4808c080139d005194804808001b103657480a8a1e534015a0257d001260d8bf400f20800241019a00800c159308006604048c0028080089b0415d4802c63a75c039c15ebc4013e26bc40000408043af028008801abff824001807b34400220801e8f07eb108018080047f0035a0805008007270049408016321f240018,
  0x800599004d208064da49a8000cc456c001201182000012080385301307480022e2928000c080539f033dc0802408019fd000de8805e26bf8c001a080002b0f1018802a080042700397c804e0809a1b003ef8814208032c9038034803208005cf2d6710801c19c008004a0f104c005408935dd00007c80540818b590001248060b7269c006a0477000062080075702683481420b1048004e080018508002410168cd001e08002090208208084025e480090080016f09fbe8800c35e260000e08011c50221e4805401cec4009608006471063d08118080d96f006a8080d40755a800765b7bd400de748bf0002c48b0f800c6081b0050008e481480802d4d0028148170080443b00377c800a234f18001e3c33b40020080383500ee8480b42867fc004e11dcc800d60800fb5002ba480bc76305401900800b2d10e99c81c2170e8000120801d4100363c8084,
  0x800455212748802a08001fd00a3bc8074080023b00c88c804002c61c00aa01b38800ba08000a7031bdc8048082880d0002fc807e09df480034080001d0848a08002080a1530026ec806c0800e7d0493f480c60800529026c48806408054a90071d0815605247c00080cf2bc01e61771d8006c01c490001203f55c057a08009590023b8805c091c000030080eaad005fe0801008002e300a08080140b2388000a0ee254000c080139f02c40c803e01f4900042081aa3700037c801608003b30aaa00801e022524000e4341380004898b60001a096d5e500002c80100283d4005a02dac8000c08001331a62808012137004013882b1d400b60844059000080801e01cdd40006068b28001608164a70000e48078080162502a39c80140278fc004e0803f670188a8812a080abb9000bc482764671a800b00984f80208080009d0683888044,
  0x78e800090561d6001ba093cd3f00000c80320800823017b488018b26ac800222a2994006201a0900012b59a84006409f67ef00000c8036080074f09e7a880308d6648009ea7aa34004c0800f590085bc814408000f102577c8050a6754c00ca080010f0467588108088bd230000a880c20822555001204827c41465c001c080138703ad3480420800a9f0b57408018079e3000020800935001a3c805801d46c006608000ef080013301b9310038080043f0bca20801608006fd775224801e089875f0000188080cc1d98007008000c5052ea880020800a9702abcc80d80803191006374801608005b3005d78801403c0d00094021f480116084cf570000a480280821cbb0000cc804a080013901310883b8658b480018025f68005c080d9ff000140817208002333f465c81707b3934000408a4b5700006c8008080174100274c806409d044000e080061141360080400803e87000a808054,
  0x80025f0369bc80125defe0001215f89c00180804f7b00056c8006082cf7b0005008012084e6cb0000a4806608001eb046cd0816208002c52c8f0c80b80267840072672b28008a6ba42c007210000119c7500810801ed5000561d5ebc0006043738004e08007f7105bcc800c0815a910029cc803c0b06bc0012080a09900725880425b74ac001c0800df303d85483ae02e29000320f124c004e080b609001a5080a8222b80002a08738df00003480120800de5007d7880360d9e1c008208049df00a5188102092d540048080946d000d4480a80801d23053904801a3b6f8000968cd5b4002802a384000e398458001e20e31c00a01b07bc00e4045ccc00900801127011a0c808a087c7e10000308008080098f008a20801e08016eb002a1c803c0cad3c012c084211b000104820808040b100a794803e028f180006082c5e1000634801e,
  0x2619b40062060b80003608af7c001209b3a450000108064080730d0006a88026b54bcc005231c9080056098d5c006a0801813010788829c23c38000ba5048ec00060804531000b008028080009501fbf08006080050b166aac805a08002dd0dd8b0809e0882ea900010c80c4090158b00002480e0080c4a50005bc845602f540003c058cd800240800293026600806008016db002440800a0801c99002094802a083d1e7000108803008035170007f8804e0800ed108b5fc804808003c751903c80200cc8c4d000004802ac2e8f8001c08797bd000180800c1c7d18002408000bf0140a0807a566a040034dbc18c011c080df5b0003c48088a433340120132da4004803a2cc001210003d704f788801e0800427014574803e080d9510033108004158148005008f59ef000058817e080cc2b00189c84da0800b6f001b4880144458700034068a4800060d6074002c,
  0x8019b5024fc881560811a5f000c4480300832c4b0000bc80660802c390161c080160800fb330813c800c9adbec00560800f31337750803c08003c70270388022080010d0216b4814a08013eb084000815c070de8002002283800ea0867f8500011c81300800fa701bcb483aa079b80005a081e4d9000794807209dd98f00000880040800869001da080060800eb7024ffc800e08000fb0216f8802408033a3000ef08058080008901ddc0804801f7d000320801d090979e4800408000a71443fc80140803fdd000a7c802e0800d4f01bfc0803284b92c001c31e15c003e08003970112e8804c4c9b9000b6081260d0034dc816e799a48022c0811f75002610806cb9c6280048080f2800ba08004e1024d74802c713f8c000608009494b43308148083e2002b21fe00c001a248638000a080023914de348038080af7f004114801e08001330715e8803408023ad003f6080e61f1dc400161ccc980012,
  0x84f72300007080480818cfb001b80802a08020ab0008cc801e08fdd000e808031b10059a080d20ce01c00ec080d9b500015482aa0803857000510801a080017f0e8a8c82985cbc5c013e1bdf500008251da0009a0800d873b90f4801e0801709090f90800808082cf0006e080307ddf8000480905b0002a0801efd06085c8052081227100064880180888b43000048800e06d39c010c080010f0800355056d9d0018c79e2400080800a85002374806c0800d4f10084c809a08009056f988880c208034ff000d4c80accb32d400e008bc0b30000ac81201498840454080f0670044ac800c49a0f400da080156b040088807c08017a5014d0080783e74500030c543300002080069d2ec2a4805408003a100a1e4800c71ecc40058080b00500087c803e4ebec000360836b210005a4805e0800b1b002988800c71a4800032080f0c001c08079b10040bc8078024e7c000c34632c0062,
  0x80007fa68f308060081c049001b3080847db1b80002472204001c0800097080012516782d00268b73600012080044f94db4c802e0800b9b0022e0800608042dd0086c480120800dab19cef0805c070b9800c68a970c009c32bcdc01f201c8b002580800d3d023f20803ac115ec0126081360000825fcd000e8080044f015a80801e5940cc003cbeb3cc00060fbf4000120d46940050391c940028080039701d6f480240515c4006c0816fc70000fc81e8051f04001c0806b5700df14805a01d31000180800565725760802a08092c30005948074080033b015dc4801c08016a91c494c800e9d7c500016025a34001ad10830001e02858c0076220f0801940212e00082aca78401160800043179cb0803604eb0c00f01e7f3c00100881ee100003c8012403f200072021fe40012080002f3823688044,
  0x8000a701a8bc803c0a5c54004a0633b00018073cc00024be5fb8001008078850021d8809e021ba400a820f22401060219c001a092a080003c100001d49f6188016080007f08000b31906a50036080f5b10003908006081034500021c80140a52bc001c0800e2f01b00c8056080279b0058188040023a18028a03281c02bc66ccb400900807e2b014b7480021f66b8007608021fb00ecc480b00805189003d1c80240a5d6c00640365340036085fce7000120803208005030066f4802e08004cd045ea0c008142450001e03a05400340800b290019a48012055878002a0805dad02397c80b002998c002a07754001980800c0b02959082340888ac5000058824a03d5cc008008017a50014a480ccd529b400b40821e290000a480760800ed1001608804e08002934579bc801e080051501983080b408515d5000138804a08161a1000544802e4733880024,
  0x80006102ffd0800c01d418008c14f86000482eca5000280800d870ffd80803608044bf000d2c80f658a7a806bc08008e1062290809608057a100028c8046080395b00a308802c080075700ec60804c04e738002c0436900010080993b000e70801803ebe0005c0801b250074c88028080014b08003b9034f6900080d9d08000a080500300273c801208121750002d0804a01ee0c003a7426c800320828d65000a24801caebfdc0054147414000806157c000a08008410a72e0803c0831cc30004f8801a12f4b400366566d800341567e0009e080ff85000524805a279d70005808000133e418080c80da110007008116fb0003f0806cca0008005a0802c0f0546b4808a02ddb0003c08503ef0000d8800e2921440034021fb4012208024fb01de908030875b70008a080002b080023339f1fd00dc0589bc02e208123730009c081dc5c32180046,
  0x800dd300c3fc804a080082300d83880460800a13078174804208155b100019880d401c160002208171e5001c44804272bd480018082e48f0005588008afd768001ec12e54001008006a347981480540800199034c448050d60b34005a0805f4700a3008028b13930001e081eff100026480267eab08006408000ef017ca0801853a6f00092080978700196481a20b74c801a4026b800014ae785800361eb684003a08015490055c8802a02b9d4008408002ef00696c8008080050b08db8c80e40801e710007e4806401f73401ce080006b1cd0a083d48eeaa80006080232700208480480800e9b019834800a1226b80050152bd8004808007c335e768803c026da0008a2d247c001219c5680028080008b1d293880680800989bd5ed8807008026b3004f98802408000b51609e080324a879c0078080099b00391c801c0801b83002d24809208263ff000d308010,
  0x540d8002a080014b00f0fc800c3fc684001a08006073b2018800c1474100010081c1750007b08002080f1b700215c8004427cbc000e328aa80088bd1998004a95eacc00163b7d3805368cf4d402c4021bcc000604ea58000a0988b3f00000c80060801c9903a5788008080509f00f2d880162ac50400305fc04c001e08007b5001f80801204dbd4003215696800220b14740024080939700e934808a043f38000622f62c001a080158f00de0880120ec38c01f842783400100808f8300057c8032041d800004080016108002e3019c9900420819379000594802a08011e71874a0800c08050b70003d880440f550001c2080166f006784857c08785b3000184803a4727d000260803ff1000dac802208156bf0010808024080050b3027a8800c026d6000300783c000260808a790139cc8022082db4b00009080061d7444003c,
  0x8030fb041748807e080580f00f984802a568218014454495000920803a13027ed480ae0626f00040080009d08001eb019b3100020802795000ab4801e080032b080036d0059b100340814093000108805a06bb2c001a0801b050f076081440800101035bb882880800305005d9881f208e00c001008037df00168c8024239c7c00bc0522ac011a0800e3b0162b08016080262902c214804808034130008dc803004dff4000c080521f01ed44800e0812dcf0004c08084200000542d1f8800aa1c55c000c092fb2300000c806c0800043041514800c031cd400060801a8703d530800e1dd104002822ece4007e09a788000c08001fd0096f0816a08ebd510000348006080062b0939d08016082e8cb0000b4805408150fd00027c8008081e67f0010c4800a6352c8007e0881c01000084810808000c11de044834a30be88017a0809127000224803a08002f93a22d0800e04b6d4004c0802f4500288c8054038c040006,
  0x8004630fe0c080a836fef0006a08005d152ed1481447e1a7c009e105248000a0802cb701e8ac8020021544003c2b2f94003c080152b0016548024089461900002c82d008089cf00048480c402e6740134080049d00a6dc82b2080f22700026880060876da50000d480602f621c001c0810fa30013d480060804e9b007f38804208382c0014080c6590095cc801c0c393c004408040610003ac8064080ffef0007bc8030024594002a080f21b0010e080842f6b68003c081e30d0002a081383e307000142d2f9801980341f800a023c6b8001e080a4d5004cbc802408058f1008394801808011f5016dac806608002690069a8800e082442100032c80a634b690006808007c902ba6083de17aa6401b007222c003a114330002054ce50001c08059b30002e8803601bb7c00120828ecb000078806e39623c002808005930902f4802015742c000a,
  0x3217c0000a08001190a6a0480e41f209c0072080002b0772808008080f96d000af080fc0801c81004b08800c080012508001a50cde21000618877400360821e6f0000b8801204284400c008001f371bc24801c08001e70829bc8264080876b0004bc81aa0801837066d5080840800107010cc881ca47d9ac0082084064f0002d0806c050b38001a0800f2518f0148036080cbff002d68807ca19ca0000604d13c001a080122b190f60803606d17400d202831001a80b33400012081bb3b0010a4802008009d9007d74803c570304001e0804505040e28802a0c5b3d7000004804e08000c106f2a884362acdbc001843ef8400120801e8f15d93880060ac5fc00140801d7b001cb4808e080099b06169880720800edb0e20d4809008003fd01b44480320803cd100c5c080b8082e181000b708056081120d0000d4802a08017a50183d0805e08183650016a48012080016f00bd9080440800a9900633880180803dab000908803c,
  0xd6b500022020cdc000808004cd010e74807e08002d7021580801008014450157e0801a080fa21001a2c807804e50c00781d80e4001c046134007a0847c450000a080300832ad1000440802a47d07402b0073254024e080080f0d3df081927de394014408069970047ec8006080946d001a18801c3736800042d85ba4006c080217305514c8012080947b003c0080141d32d8003603ff74001c0c246c0048025ee4004401ab7c009496ba54003e0806f1f00023880640800443005790804801abe0003c8d4278003008000e901342880500804e79017b288024606ca0016008300a30001e0801e080035900837c806208001cf0281208064837f18010a08011450770bc823808016cf000c2482f02832ec00d6080df670001f8804808021850012488032428434003a0801e2f000c60801e0c1734008c08025b100091480060801f0f0058008060,
  0x800d1f1e54008044080010f080052f0241b9005208001eb022b548032b5651000221ca5140056086180003a08055630027e480600807a4b00303c80f20800133080032906510900c682b82c00ae04778003a886eff0003c080f0f7000ea8800c7469e000ac7541e8002a183ec40032025cf0001c03eda8004207557c0006c5ae8800ba485814002602b4d8007203418c0132062ec0011e08016190038ac8018080071305fc0480200802ba30005b4807828544c005a081412b0007d080a801d4e00034080011508002570309a900361be7e4004e04deb000c00801ff300321081bc08005e70086e8801408158350000d080640806073000648834808008dd62e8a8800c080044f311fa0806808009f70818f080240809215000a28805e07659c002608010730ca60080827d88e400060a0bf0006008005cf008130800853d020000c08006c50349e8809c,
  0x8b6d1100001c800c16b2bc00040938dab00000c800c080094f0dd964801e5e812000960800a6f015324804408097b100188c810e02c9900004020fb8001408ffa15000020805808012fd007cb0809609441c006c08010af259c448162080184d06c2e8829a08006f1006654800e080022d02a0b880101ca6b8003c080026b033a80800e0be40c001e0276b80060b44748011e025f1400b00287e400e420b33c015a08298e500027080260803923003c1c80240800fa300112c80040802c590022bc802a080017b00c5a080389a2590008e0a5e2f900000c80320800c31027d7080100253b0000e080074b0563a4806c081aa910002448070080370702c2ec81340b57d4041208008ad0245108026b7918400700801d2107d1e4800c0800115267084803627a5c0003808004bdbff0b0801e9429dc006a080004f08000b51692c1000c0a7478008c268330004c1478e8027c,
  0x8000e9080047f024df90036080080f001ca4802a0333d80062083fa0100005c81fe08285a7000068806a2a336c00780944f400321665e0001c080619d0061c880aadccb2c002a0a3580002e0800e0915741c80303340a4001e110a1800060800907021ce480080a5b240076080005308000c5056b81002a080da71000144808a8851f8005c0817aef000ce080f0080123703758081b00801a1100ce6080d6080017504683c806e080485b00600880d631d04c003e0806b5f0085108096dbf60400ba03caf002e80814099000b00802810000610da190805a0800a2101860c801a8354c8005a0408bc000a0808231011d00807801f5900066108bc4001408022e101bc1c800a6a7388002a080281f008fdc801a0800029080080505cf81002808000a7080019102751101080644a0005a1b3e64006e080365300413080d80801fb500212081bab9a4a40048099c84001e0802b7b0021608026,
  0x8004c72bc690801c08009d9024768803c159c6000d808003772d0e70802410f158000e03be94005a5b14e8001808007d32ce898802423ed200030080128f109480801208166e10001f480220802c41034a288026080011b4dd7b4802a067a1800040800a310026d0810898ffa0003c5ef1e8024eaab96c02c40dc03c0274028044000201b69800280854580036080019901761c80060800a67134bb0800808000670800355042a01006a05e824006e080036d007190802e080da59000564802a0873589000120800c08016bd007998800601a964000e080121f0e7b2080d80cdaf000d27800140046080009d08000c104f381009808001190d621080b40808365000278813c08000fb00fbd080380800b8900e2008006080850d0005b481600800503044064841608005cb009d18802e02e53c0018080040f2cad8c805a141e58000c0807c8b014eb0800c04a6580014080089f5539f08034,
  0x9b5d6b000010801c08028310046f8800c0800083038d0080240801d9500eda8802c080018d04972080220800e27058b3c803608c9eb7000030802a110a240026353f3000524428cc039605b5c000500800607014b6081d80800a1f00453082e48cee2800040801d3f08fe20801e08148af00311480022031e000a0c6eb2000181bd17000064febc400684d82ac001c03db0c0024652b54002008c173f000064800a08019cf04254080120800407052a7c800208058f1007eb880480801607002498804e53cf8c00360814227000200800408270e9000288806604c91400264413200090438a40001608169970000fc800608008e9038fb880960804bad0021fc845601eff003e6080d71500074c802216dee0001a0800d01149134805425db9c0066080c3ad0002c8801808002f50110c8800a0a34a0300000c8018080052908a45c801a080037101903080be04b8940002,
  0x8005ad0176b880420810e7f000b64806808021b30035cc804208058a30002c0802a08009eb00404c801e080027701f4f0806c0801c8b00a26880540826cef0000b0801c080707900a2a88002080010d0dc6dc802e28a358007a080061f17203c802a08006ad002ab08082037aac01be08028db02e21080180bdf2000160800133c55f8c80e6d667d800f634a4f400a01042bc0008088b2eb00007c8036080012557a400801c085af850002588018619c68004e03b28c00ba080055187c588808c080235301127080ca03260400e008002dd0bd184827a084f9ff0000d8802a080a18d000744800e080078b233e188022995b8c005608000b3080043f0543b900420800133080033503d84d03240efffc0024080025708002bd008f85003a08008bd518ac0800c08010bb0055c880121763f400a4044974003aaf97b8008020a868011a0801f390d48b4808a034f00005a074354000613ef40007608007cd008dfc8002,
  0x402a8c005a6b748000b6096a11f000014802808002f90a170c802c08004a9008eac800a080001d106de8802c080020b08006bb00c70104080800125162a108046080181300cc9c8008113f4400880801b4f0d590c8272080046315446081c2080b5870031c4800c0811bc70010c4803a08005951295d0803c08001c1041208803608000430372248018083447d00009c80060800ceb00b9d0800608007cf018d44801808000a308001910c353500260802795000b48801e0d78dc00d208001850bbe8880960802965000c5c802a3cc548000a08030710019bc80a4cc95140004b045ac002a08023dd015ff0804270bad4005404bffc00540807019001524803208001d309c878814e170fdc000c67a0640678080bb9700083480020808a6d00035080940755580002080ab4d00351480246256e400160800ae5b50ef0800c128b38004e08004c7012d2c802008449650003c48034cf77ac000e1d3bb8002ac85ab40016,
  0xa2cb3c000c01e784008a08012bf07db40803650f674002e0c1ae800368fb5cc001208064ab000a0880da10fe6401420815f43000150813e08017a500864c80800819c13000bd48060d7467c02d40a1814004a04f658003a080095f001e3c802a0d7c7000080d4260004e0a11a4005a0e33b0035e02673c002a0800a1304d700800c1a1e280074080009508002091310010048080660100199080840805c050009288004063ea000363ea54c0024080009508000e526f34d00320800815032ae8802e096dcc500000c805a080a289000a98803c080025107a6408030080009708003b303c4e100320800115031ad4802a08025130008f8802e0ebc4400c002a78c035c0b7ce79000004800c080016f0a10d48064082e7c90001748044027c5c000c02f3a40010049c8c0002080c07f0007f08058220ec000081d30b000540a9168001c086ec1b0000f0804e,
  0xf42dc007c080009708001eb04020d00388b2754001068bbcc00b608976a900005880342e4f1000c8554720000408104bd0010f880200798880016dc1c7c00320987c8007e080a9850047ec8024080325d002644800a080035b00e190800e08107c30035a48004080148d00caa4801a163058007208cfd4007e08001cd01260880f4080a7bf000270804804a7c0001a46012c001e052b700084030518006c0fb3b00018080003d0800067d1764100300f99a0000625eba400220dd9700032081d5a9000544803c0803659040e4c805845a3bc000289e78000420381ec001008d3e40018080321d01ae2c80aa086c2f9000158822c7d3d000044082cd6d0003c8801e47008c0016100001fd488f0800843b400003c11b5f800a639533400de0801feb00348081ce0a5aec004808009552331b480180e904c005c,
  0x10f46400360800515002d48801e080156b16bfcc801e31f0e0003008000b3080020b0a2b4100060aaf0e300000c807208024a1034d10800808004fd009c40805808013eb0d87508032080e17f002614800404c59c00840803761002964806c08001fd013cbc80d2080008b08000a305c2e102940a4fe800020801763000ecc86a808005cf080074f00496d00101899cc001a0802d1f060310801e1a746c008e0800fa70529f8800c3f8820001408027b900071880125cf81c0052080549d002970801e0ea62400300801391004e9c8012057030000804de60002208046c702db3480261071b0000408026ef001f98800e080230b000acc8040cdadcc0038080f8cb005a5c8084081396f0009c4801808018eb002e3c800a0807fc900039080420800bcf46e024802c03c7dc001209e37fd000010803a08011d1005604805c029c9c0088c990e4039c0804f2500e034803808ed5401360800101058aa0825208016ed01f1ac8098,
  0x6beb8012418e6d003301e5250004208004eb005b8c8044080033d080058f00736d0078080775f000274802466766c011e080013908001d3025e310006070d6400321cfa20009601f43c00340805053001c1480bc08000c708001fd09d9cd00a8099bcc00480811221002c248192080637700061080281a8440001e08089d10003b480242b2bc4001e01d28000140c49a800340819fb100069080f80a430000967ba6cc01da084c5c5000160826a4955d4003c081c58b000884801e08002d700d5e88016094d5d500000c802a080491f0008588006080011900ee5c804e080012508003ad00d7110018080658f000840806608021590212c4801201f4d0001e03993c00745a7e74002e080018500b5b0802408004cf013128802a0800ceb67995c801e152da8005c18044000240860401000028801c080047f079d408024080690d010cc8800e01fafc00160820831000c308078080003508000474fe0c1001e,
  0x8011ab0b2c8880366fcfbc004e2f648000300800c912c612080640800e4b4b9348800608108170002c4806e0207d00018080092f034cc080220551ac000284ef98001e0807bb3018334800a1152a8000608120770006cc8008083689500037c80063ef18000183b68d0000410000132e1478803e0800a7f003f74804e755a50003487a818004419dcc000060698ec012c0806cc06e40802c93000c7c817434cfcc000607d5a0001208007458d0584800a21d6380048ad374800480b67a80002081500b00091c803a15cc3000480803cbf0075c080363128340002080035b010e508004089cd9900001880540804dfb037b6080200801e2501252080280800e8f11355080149031e8002235cf94001808006cd002f3480780802c2f00a50c8002043a8000340245280030826c98000c08016e100f060802a080358d000f54810a,
  0x80120d00567c803c08004b1090a74809008004090079d4801402cd14001e080073701355080288617e000122499cc001e1162800006080058f01119c803201c7900052082252b000564802a872f8800800866901000028828008005170bad3885949db33000180802ee703c6c0802a452cf40008083635900023c801608005570d3470800e080124100424c8006081b7db000e9880220800a751ce9b4808c048c5c002408097b70104fc802801a2440012780f30003c08f9ae100001880120801a6900468c800ec3c448003c2d8ec0001e0800b65003a64801807e9d40054041764007e088150000a097825b000024800e080051b41d08080a23cd84c00121f5d78015a0800137094fbc802a08004eb48873085f40804a45043b18801a85a5ac009a080026b007740804208015b50375b4800e080017b0138208040080188f001560805a080094f004ee4801a532eb80018,
  0x17346400040a7d9c000e080189d18def8800408002e707bc30807808000590fcd2080260800dff02cb3c8040080042d0697148042080279501df108194059068025c33cc300038080297502fb00804c08b218006c0292b000d408009a9014ac8800a2d369c00e0080259f0412ac8006080028d1e8ae8801c588870000c08003b3164838803e01dbf40016a916100030080366b0048f080140a370f10000088010090fb9700001880cc08002c5015b1080a208020ab01d424810a080103d4810e8802a0c198b500000483b408008c306b51c82e2a0fd6800220801d9500d56c80020800115416290802e08405fd00003c80140803a870037dc800a08034f10066a8800c08011c5002100803001ed200048080582b014670806c0ca008002c08001390229a0805e093c07500002480064fec480006080006d080013306ab6d001208003df123e88802a5330f4002038a7b400480240340022080336b001380802a,
  0x810505001f10800c08c66bb000028801e080552b0003d48036080064900581080589cd44000260803b5f00baa480d6080063d0042788176080224f00b5b482fa081a8a3000a788256087bdc0122051038000a080f521000edc80600921b40006080015d08004810117d9004a124b8c001208ace0000a080729b00843c80e608000e9061600801c01c3680026080024b080030101e82d00180806d610019e4804c0f7e3c004808024d7008f34805a080007104a790801408022f71254f880540804cf30036e080100800265035e80803e0c32cc0124080403103e604800e0800c310f5a20864e23791400102967b4004208008dd00252080aa080217d0042d48082080006d080009505848900ce080016108001cf02cbdd002809987c00487937c40096080109300c7e08012080b5fd000834800e08137b90006208006876cd400220800371377af0803c0c25c8001208864fb00006c801a025f000052080b93900065480480675e40008,
  0x801d7500fcf0802410000a3035ef8805ac39aec001211d1b000ce0800eed3fc754802208097430039f0802003f890002a3e4d940082a44768003c17b62000560bce215000004800c089653b000064803a0813b8f00076880360858c8b000114809208e1c8000a080010f0185ac800e0806c5500ab88803a01f11c00020800b89017a10801c080e7d70057a880c808329e100020880042164e000500804577007340806a080b0cf00468c800e10871000280c9000008a080019933aa34803e0fc97000124453dc06ac0f2ae4006203ec30002a16790c001607b210000c0800509cca9c8801e08793c00420800757188d78808608004cd27eeac8030bc150c001e2f44900070029fd0003c0808f1d0040088012080357d0005f4801208000c59a94d0809e207634003c2da0cc002a098788002a03bbf4000a080008302cca08038,
  0x801d8901b04880ae080009706504c80320808a5f00077880100810a0f000f18805a40eccc00360801d09001698802c080dae9008300806c080220f0158d8801e02842400b208001bb0b81e8816e0801b37067a4c8032080e5a50014d880640814ef7000d80801e080b213007674800613de68000808008e10041d8808408091f3000e60808240ea5c039c4abc5c01d008003f100524c80161db488002008023ef000e48801608a73b100009c802c08009890018048024039e8400540804505001084800c1ff43c003c080018d0a0f64808209bcd0003e050894000c080164501d65480460806da500081080066da2a400022536a0005a0801633002cb480e2100004718c258800e08062a5000be48052080015b01fcc8804a0c83b4041e0800035048d0880021a62cc00301203ec00120800071b16890800a117b64001e080ae4f001a408002053cec00c408004cd01b71481a6080189b0a33b8825c,
  0x805e2b00062080420269bc0046083886d0000f0801e8812ec00a8080018508001a51001c5075c037e8400260800283008fc08078027dd0001208005512ebed48022080cac90001388020080018d00f3f88012080f74f0028cc802e10000353bb63880140803f670004008070080002b080013d06d921000e08002f50065b480220800ffb0435c0809c4c0218000e0805a29002ad4805a0d06b800240804b070022f080a81067e00016024534003c0ed7a4004a080052f01098880160801b9d05a8ac8002031ef8005802bea8003e535594006608132a10010c083fc08005570068c882a408000e91c0980802cbcc0980094080011948ed008026358e6400300edbec002e080824f001fc8806008009770126d880180800e35002fe880420811abb00164480120800239013da0808408002330080e8805a080131901c49480140a733c0046080017f08001fd014551000c080db25006918803809db9a50000088066080152910a93c8022,
  0x80177b06a30880bc4801700078361b40008a07c864004c08007c3377dcc806c0800035326c1c801a3ab95800e8080205f01b73882ca0307d400740801a030060a4802a251918010008162a30001f8838a08006fb5b23b480060a7aa800440825e730001c0800a08004490116048006316b6000568e790c000a34dbe0002a07866c003c5c2c8c001a0472a000540800a8b09ffe8801e912664001e02a340002e0808a6d00363c8038080edc5001d8c80420800209006ef08036080006b041b9c80be08002e70800679005a1904e201f90c021c01bb3c00120424480064083eb0300006080240800e59010e188002080377500067c801608006a10031c880420808b210001ec800c08000b313455c80300a57d4012e05b3100102080269f00757c80345a9f9c002608286490000e880040800dcd5aa2f080660809fe500018c80140800d4f001e04800608000f11330d08018,
  0x6a6e6801b6367e44004208da54f00003880602db6f80016082401f00008480c008040db00287480420868f8000e08074e10087a48010080077321c12c805a0822ccf00007880de54714c011001b2b402fe081254b0000f081b2083f941000194804e6ff890000c08fb280010b6dd9800200f866800240804ee900eed0801010d4f0014657a594001c049f140084033aa400120800071080010704638100361cf2e4002a081806b0000c080320803ee10003a4804008008330931a4802c3eea44008e083ab850001c88024033ea0002a1b104400143ebe1400160800ffd0037f8809004f398008607360c009608003ad086b6082fa08012d1018104803a080166900ece88080080049300ff2880de08a1b4001c0808baf000b7c8030080758b00450c803c0800d5500edb48002080009d08000b507dbb9002208231a300009c80c2062aa0005e33c474001e,
  0x82f63500058c803402640c005008020330b4db4801208000b53910c08016d07d9c00800813b250022248052021a50005c01c258004e0806697000304803a080019955af2880200800e2f03942880300aec6800f0cc5ee802f8080013d0313f8803608003470898bc801268a2e8003008046d5042f1880480800a750022f8800cbd97e000920687040018240104003a0804f19037e7880840812c13002130800808003b300a9c080a8080014b00f73083a0093608d0000308054064f38001e926c34003204dd58003c4308d000460c6cfc001a722ad000666fac0c000c08008a557e08c81062800003822d4080c8026b70013608018d70026c4804204704000021c432400468961300014039f38002e01a304005407e24c007e0800599003fa8801e087711d000024804243ab3800620800083d10b348082082a71b0001808044,
  0x806745001120804622931401d01149f4019208014212ab2f080d60800e9b00393c80440bccec02ce5c904001b20807ba1000704800a0d3a28008a27981c00f008008f5068cdc8042080152b0b0cd0800c0800d1f00ccd880029c8b7c000c0c659c001208014590380a88076080426100c2c480321287980022a3fecc0026080305501ffd880468cec8c002a02ff8800e40803a51000ed0803208000a7017c84818c080006b03df8480420ec7100076080035500cdec805a080a6990007b0800c09130e3000018801808000fb0cb9e88050080c893004ec880881da5b800120229bc003c416d6c003e080179b0023c0804c0803ffd00dae8805c2ad090005208004c7002fc480e608036d100a18080280321f000fe0613e4000408004eb002ebc80da080007f080011b1590290064080035900e1f0835609f5d401306d1bd4002408001cd02d5ac800e0802f750523c0802a,
  0x1faa2400ea47cbe000f2312a0c0076080289701f110810208001a306372c804408019b5001b34825e0edb78001c08002cf0f41708032080399b000c5c80100800bf509573c80ec0800265d0cb74801c0813e91000c248038080076101d6a4804c81b9f4018c08003ad00a62c81fe2068e000501787c0007c0241380012035424000230c9200046080402b001d7c80440800ef912926c801e05fa70008a080138103efe4801e0e9480000408006171162f880ce08003770090c4810cb23704017608045ad021898803408001c104ca708180080276b011c70801a080060733efbc803008dbfc002ac98798027411586001ce1895dc000e080095505ed68800a08000bf06c7748056084f28001e0800e3b008b6480760817e39001b008038080416502cb30805a08c3ba500002c800a0673f800140495a00006028fcc00040855b4700005480141958140042,
  0x8004c700373080b2080121f018d44800c08007616398c4801414a40c0012080001d12b1288036080240b04717c804608132cb00033080300cc69000243c982800ba9fe4540054080543502c97c81a00801ca303e9bc80102c88b4001435924c0016b2aaa8008c0d564001ae0ab90c900000c80c00800641005fc4816208014cb2c0b20805c0284d80112b0358c0012080223109d4a0806c46ec180032081215d0002448018b1fc8c003c0800d55002fec8012080871f004658804808039010009f8803a080123100429c80f8080041902cf9c80340ccd14005c08040bd00055c806022b10403820800f25021240811a083c2a70003fc8062057868011408425570002208010080000708000d3375f01002a0800c8903894c800608004270074a0803208415430000c480543a394c002a0805aa10158c080280db750002435d2e8000e05029c0036d8eea000f0080009d0649c08046,
  0x8017bf018f8880900802d710018f880048ae0400024d50738005a0f678c00e6080492b02b238803a080940900033c801e049c08005c0800ed102f390801e0312440042080097700b090801e782d8c01f8b23f2400d6080003b0a4478808c081d4a30009208052080ef450015cc80080804db300974c800a0803dc1006b288024080002b08001193bc911000608000ef01629c800c0800e094fa904807a08164fb000428803c0800c611ebbc080be3637bc00680664fc0178082462300105c80b006467c00cc29261c004c0803029000f3c80a8080478901542c802429292c001e98aae000240809037000348800c080006b02de40800208080a5000284801e048100006008003a11fd240802a0800b2306f0948076080017f0ba900800804b1d00048080dbb90028a0807c1ade28022408003978d48e081de0df2b40026237f88020a08007cd0fdf0c814a6724100180080193123f2708030,
  0x808eff003498800e2703640016080042508005bf003d510006080783d000474801208000251034a0800c08002a103f048804404f540000a0801a6915c30c8020d4a56c00b408009a91432b4800a03615000e435f02800020b5acc020a080029500bab0812c2bafd8003006c778000a82bb1c003c080058101278c802a08012cd001bd8806017eab8009633d55400060800025099000802408085f9004a88801e080085900920480d20800abd228af8801e0804bb3000bf48018080baaf0007ec801201bac8001289801400180c840c003208020fb0742908082080143b0034d4806c04305c013408096a700961480ca0804dc90003a88020356648003608023ef011bb480220830f230004f8803c0800f4f002370800601f80c00b608c94b500002882500808d790014e880741b587002081c74c00212081a70d0000c480700822ac3000834803608002bdcaf29080081000013da1940806c,
  0x8019a301214c8022080021d08002dd0073e1001a0801d630b912c80ae0f07f00004041fe8007e0801181073074803808016cf1967fc802208029e900b268804a0835929000164802e7e40f80014080058f038140803608019c70b5de480b408006b9012094800a080082700604880380801d09083a28801e780e0c0028080d1710001bc806e08000c7025b8080180800a7b0972d0800c080028dcf3898811224207c002c0800fa147e4a4800c02e1e4000408000a706ce4c800e995680002408061e1009208802423c530003003059000904e22f000c608060d90021d4803c080289700869c87980800ffd0011ec801047f964001205209800240802831055bf08060080285d0249f0801e081c051001464803055518c00420807b8b0005d0804e03932400380814b8700040c802208212cf00018080120820ed300074480020b4445b00000880760804b6500614480025a4e680028049a88004e08130990009248012,
  0x801ebb002c54801008027af0aa2d4802008000d3080015101eadd001608001d3047fa0801e080004908005db04e3b540420800e7501272080b0d36900001e07c00400120c06e000ac80e218001a0800fbb06ebf4801c080e1970056ac83b656c9b0017408001d33716f8800408090af000a80800e01b794001e08157c70000b8803408002d700744080a208004092c7294806205bec800be1327d4007a0800b7b0661a8807858a428000a550a1c00260800095049e08800a08003fb1c4724801270a340003c4dec08008408001b73591c0804e0eb49400740804f1902f99c803608004ff13c67080dc081d4ad0010988068066bd8008a035e94036413d43c02460659a0002623977400c4084f26700006c804e6f3570008408001c1081f188012080002f0663848012080013308001670a19a1009e2cfda40034c967ec000e080a5350025a0801e0801dd700178c8024080084100319c803c,
  0x93e724001e640ec000140803029037fd880960801669003cd4801c080008b710cdc80488d23dc00d43f10b4005a0a3a1800ba0801d7b029d4c806c08024430023e48040023b8c004e42b3a000140800a5700cf08807808000652b446880049c36c0001e2edab4007e0989b8009608496eb00003c81bc0802d4300e34c802c080067f02ee348400080080f038904801e0802da900219080847aec08003808016a9011008801e08001af22496c8064b60364000e08016b5015268801e0800dd309c3148064080202704818c80e00800c9d005674803605aad8001e0800a990062448048080671f01c67c80540c98a4000a466380000e08248d1000b8480125035c0002808030df000c308008080176304d420804008001af04c1a0801a0c1671f000004800608011c3024aa080540800b1b01ad98802e18e094004a08353a5000788816c29ab10009c01c158000c2d8ca0025a,
  0x305350000a03192c00120c2bc8003c105ea0005a578ab40090081088b00014480803b0d04002808058970290ac801e05bb00001e08001373295d4800c0f05340018080092504e86481101e61e401720802821009fd8809808000470bd0288198079d38021419b6f0003e080022d3b45bc8022028170002408004cd5cdb28800e08012b50195bc809608002d7396b208010080e08f000180801a01ab1c01a808001af009a14805a092a265000018808c03f8b00018066b000082101c04009026be3c008c081cf5d0015c4801008100c10000e4801e4ec04800380822d1b000068801808001150360b880d20805a0d00127c80c008006653a0c64803a081125d000ab0801e02aad4007a0801b9d03b60080c00ec98000b2080002f08002f512c30d002c0800e6b00a2c482860803ae50291a8807a080279d003a2483a8080254f0abd9480043365f400240800cbb03180c8054,
  0x8004a91c6a888068080568d000bd8800a0800b5110f2e4826c080de0b00142c80be080002b0800827054001004408010870300c88058ac72680012056244005c04a344003c080769f00049c805a08002651250c080a001c9800188320c5000606a6ff002fa0801931010504805a081f6930015688028080025f782f58803c080023b128f4080840bedb800660800883028cd480502aed2c00540802cef000acc80040f4d340066080262700c39080d2122934008a080079f3858a8804e0800f67485bd481a43c0bf40084099ae3f00000c803808001fd0cbeac8028080013308004d50129fd003208006d9036ab8803412336000800807e47015260800a08003d115a614800e08004a90042b08016080044505487c8026239a28024008051f500e9f883123bdd0400d6080009d034f688056080c509003b8480600803bc30148fc80220800067080042d0b53690036081244f003a14800e080074b00229080d808b1f730000408006b2fbf40012,
  0x810c030010e4813e0bfe4003a0d1ad800404375358002808013192410c8802ac8f85c001443f2ec00180c70909000004807208046cf0110d880460212ac000e08010c9002410800a0800e751340c48042086eb55000198802a080008b030a5c802008ff5400464b496800020804b31000814803a08010bb29afc080067d7114005a8f3700000208049df03f994801e08074dd00a3c08034084a70b00004880601a19480038465a580030084106f000128802a0c16c5f000004802201dbb0005a080128f0039b4801a9a7048005e1c79dc0036c78660001408008a5011db8803401a9d00054095b147000018825e374334008a280000794bd98807a0805f57000cec805e080009705c568804a02b9ac006408019c700183c8062080154912fa4880364c1854001e01d3e0001e07135c0012483ec0002a618c04001e084d389000110813c,
  0x80044316484c833c0821140160080029501e56480026cf398002a08000655da2448046080062f15f04880d80821ed700016880300cbc58002a2556fc004e9993d8015e14df0400d8080094307e7cc800a0829849000138801e0800d2d24945c80420807ded0064c88062080aa83008a6480c008007f700224c800a08000e5024540800c080836f00703880120854a190000b4802a0802f450046b0806001aeb0007204dc1c00020804bf70264e880040800de5001800805c16b818001608005e70243b480a8056874005402e8b400e6080062300731883e812421800242bd040002c1287b8014808000c1111fa88012cb16b40012091a86b0000308020080036d24ed7080127f6cfc0096080087104e080803c062578002ac6799c000c3c2cbc002808012d105aa748006081627d000cc0801e55e7d4001e3494e8007e3c68ac006078b0f40068,
  0xfcd04000a08008bf0570608018361cb000300800233020c10807208198190002f4809e080232901d5908042c8d2bc007e08125990011f0825c8a75a800569a9234004039585c012c0497c401ce01fd88002c080a3f1000440810813c3700046399f9c0002083ffb50000a08036080016f01213c80b80b2524003c01ba14007e080c0d3003f30805613577c00120bfa8000520805e2d000b7c80680af19c000a080578900ed18801a080819b008a5c80700803cc7017d9c8080088e14005808110e30034ec80b00cc20c00060800bdd0094e880120ef6ec004850d37c003627c728004c080419300d2f0806c080028105d2e880d408000d30800115041c3100460829a370001a480fe0800a21127828807c09801000421aa77401dc361c940016080713301846880140817e370017808006d6b314000a25ffe000320b9a740084,
  0x800593002e10819608b755100003c800c0800727026b44804408dd76700001480161efdf8002618cb6c003008006df040c948036080107b00e6c08034080e6570003a8808603b2340060048004000408020630022bc80380801e25003a9c80360848745000038802a0279d4001e536a88001674e0d4006c08000a3080050301de5d00260812c77002d58808e300174008c0803215000e248096080038b00845882441d89e0006801c8d00064021588002c0931e09000010801808006850478c0801c9dd98800a80801df50015d88006080bfd5002c9480d80803833000d5c805c02210c019602c5c8008c044800005e076e24003e0c932800c419b540006805cfb0008208039410181bc81f40802d3b00862c80a6080c2110023288008080ed3d002368809618d5a4000a080042700745880720da3c400625bf540001c09daf19000018809c0800ffb034bf0800e,
  0x8026d5005a0c803807597400286c28a4004e02bf50001408114890006f8801008004a9080ce88024080044f0bcb208008080ac61001d50805202115c003c0cbc34006e080ffa90036e8801805546800100800241080040f01429900900809373006738812808cea35000088801c0800c9d06312080320db9440006103f9000180b6000010c0801e4d1811b8816808011ef0025088020081b953001ef8800c08004a30055c0806c0803ee10199e88010080009506e47880f60960cc00c8080f773000f44806c26b66c0088080326b00749483260805b19029df880eabdb39c0054084b37100031c80060ced70005a080787700097c8034473ed40018047de4001808092ad004b54814c080dc610011e48058cdb15c003c8a8544005081faac00ac0800281007f448018080335b000b94803208015170183688036080c6dd00037480d608084ef011af080a8080dc9d004ce0831e09221402ea,
  0x800a9702676c804e08027b900f61880369f0054008a0805a0d0012a8809c080051b019fe08002915c1c0028279b4c002c081715300016c802202c310003208021f1001bac80040a48140032080552b0016a08138988510001c803f5800b4081a593000150801214328c00540801697082134807808003b900744c8030022854015c08001b107b00c8188380f0c029208017cb000d9880e0b7dd08002808181f70001f88026bfc5cc002e08002bd3f7cb0805014329000406c73b00042080085100ca7480363a6c800008954bb000702cf310001206bcc4000813915c00060f0b300096080637700ecb4803075f07c00480804b1f004edc80a0080079f228a8c801a1232c0001601f95c00321dc290005a3cd0b4012408000fb014ea481dc09235e3000014828c39954c025418601c00d20abef80046,
  0x8008530039e4800812e744008208011d74c57c8810e08004ff298e6c80a43572b4000a08000fb080011b2603710002236d8c0022d4adf8000c4931d00036080395b02e5e4838a080005939a8f0804e0c7b2400420b7030005408029e3000738803e080514901732c80186a22540018080020963934c801008be1ab00005480ea03778803de9b216400180800ce5004f44809e5681f000540a1bca7000008800a0850651000174802c08040f900079c80181e1064001c080007f08002230eb53d002067621c004e08008410a63d880720d068400062eff180018127eb8007c1216800038080050b047e30808808018eb000f008206080052f03777480062b55d800120800c950806bc80be0809a1b002e9882ea31c04c0222ce977000d2080281f00718c800658d680002a86d704001c0e381400123cbd30004808020fb0021c080120cb2d40054,
  0x80044f294c6c803e0800295005840808814b83000c24dcbe404f80843b350002fc80a67e0bd000e60341d40004080283f05339480087d61d400c60800257113000809a068514003c4005cc007803a47c00060814ec7001338803c28000055581e080140247e8003401ce90001a01a1ec00286ad004001a8d97e8000408066d101b510800c0800c830053e8800808009ef082b2880a212d4b400f4080298f0275f480300dcddc00201c8b8c003a08019ab0033a8801a10000e90297bc80e208020c5000d50802c080100f1b40888004103c50002a02cb2c0122080040700392880a608002d7010fa4800205e8b8022e09224f50000148186b24f80015c09dd0800c034a7380034087d639000060802a080623b000354803608013bb00b8e080020e7d9c00d0080e4e900054c80a4c9328c00c0084345d00004c801c138e4c0030,
  0x8000ad01c35480041a4a5c0062051850003c080050b00afe8806c04b6400048080092b001970801609bafc002c0802e1f00086c802a01bf58001e080146b02600c8016082a235000b10805c08001eb00af88801c186180000c49e10800260812ec90003f480161b7b3000c801f7600030080011b036700808e769344006808025d9000d6c8078080e9d70001b480ae080026b0405b8812008000a30d8428804008fddb700001880e0084ddbb0000588024a43200007e080025900885480780812fa300143c846008024cb011bd4803c0805957015504800c99ec94003c08010a3004a1c80a208001a31fa95880aa080594500647c804608184df000108802408022db002b20806808039a7016270809a1a5bcc003c71d9cc008c0bd6b5b000004800c0801c19014924801e652c78000a0801381005fdc8032cdbb800034060258006c080013308008db00dd410080080032b7fc940808417f18800be,
  0x28fe4027cc437240022dae668001e02e4ac00ec0816a8900023c809a03d9e000060d2504003c08029bf005d5480680595b40082080023b33b0e8802408013ff00c9c08042905cac012c0809635000eac81200804f09009a2c803c0800c07002304802a0cb3e8005a0803dc100f9cc801a080110b052fd080340804c1b007098803e0a6e1c002814b23c001808002e3393f9c80aa0a6dfe30000088040080055d12bd78810408001f3078490802a0801345002bdc80a0058dac00080802f4b085054802e01b4b0003e03cd0c00580800ef902412c80020cff80001692928c008c08024b50094cc806a08011c5139f08818008002b306d00881020b79e40032027100004e063184000a0279f00050080d40500817080720802be7087f348196317fa001a41a134803180fcfa800b6031d8c00240800e8f7324ac8004081a0a50001448008,
  0x81cf5b0013f083fa0815409000564802a08005c9012f78803801b758000cb31a00000c0acc57f000008802e02e6ec000c08003f10a878c801e1c3e7800da080beb700435481bc08000e303f244801c29dbdc001408015bb0829c4801e01b350004602745c00d20b61c00048080020b6eaed0800c5930e800360800f595348348014651d34006a01e6300072080052f00db84800208001b18741c8810808008cb3054b88288035308003408002410140408012042a7400240803b2300831c80061b90d800d817a31800500ac64801ce08000df080016701433d00a60800337022ef080060d93ec002c01dedc00b8080317f00ee8c80120df188008008003a10094a8830c0800377016a00804213c0c400364f1fb0007216b88c004e028ff0002203f60c00360887223000120800610e204002608000c1465f08805222878c0080,
  0x82942f000154800c02e68400160e7ca80008046c280042080220f0038fc80960aa8c4100000880c01200e8003c05c4e0001e49f26400040800859014784801e0acf2001580800b9300ead080540a05f93000008802a08082d50010e4800601a338009654d094007268dab8013e08004b1005984801008088930011648060080121f009d8c80f008005cb5ba0ac80c208020fb00e638800c08000ad058c00800a0800101010374809008014a13248648026126580008a5b8bb4001c0800c89216abc801a0800313016900819e3272840048124ef40384080016100e27c801605b20000063bfbbc0020a6e2bc000c081ef250000748034856644001202a2d000601b0bd00036191cf4000619276800cc080006d100440803c08000e302a228801a07cad4000c0800b89087514802a08033b90104f8800a556efc0096093e937000018808c,
  0xb0b9e8005419be60001608003d138d45c803e0800db7004708801c774480007208026b3000eac80960804937018bd0801210c4640096088406d0001208002080b91d004514802808003370253bc801e021a50002c0800259172d78802808036b9000fa883f8afee7801c86c680801b008f0d8008a0b596400160974f7d0000188026081b1790009c48018050d64000448e2440036a6bac8001408002098ce9d0801c0800d8500ba18801209e61c001820679c004e080396b0153d8805a0801aa70010a480028c1f70002e080051b00a89c800e08007730a2bf8803a0802f2700065480081d47ac01a825c4f4011a55b1b000242a56e8004e080259d0221c480600302ac004208000b5046c0880fc08000650479d080d2d63d1c036608040f90006c080a808004a9004fb080260803cdf00064480468f2a58000e080016f00ad14801e08002bd142c408012,
  0x806bdb000adc803a07fb180018080006b08004cf03a48900564103cc008208d886b000018802432ebc0003c080020b0b5878808a8261ac01fa02da40002802fc7000020c1304005a0c05a80034398fd000625be334001808008ef0122ec822c29a0cc001e26842802480698d8004c135060005c081b9050001e8801e0802d1f0014cc805807c8e4001e08000430800047a0e9c100028f862400162161b000ce08016970e216c805854d6440096c620b8004a08003370057d4826a41b6300058080236b02970080387591f0004208011a1002b0c806602b54000280801d1b03a8308030080095fa587f0808c0817cb70000c881fc08001331351808006887a3c006209fb9000068f7fa40022605be0005a09173d30000248014080130700187c80421d4b0001e0a04fc0000c020be8007c089babb0000908014,
  0x5fa500094265398001a6577f4005859304c00b02a080c000a03bc70001a06b6540064557d24002408045f701da24802a080fc73000c7880060900f15000024805c0800b9303a69c808402162c01ba0800ae5939a38816208018d70009cc80ea08045e300054080500800281b7df60810208007610099d48018084243100022c80c40812659000294802c080089f10b2b4801e080df5b0004308018080125f00a6a0802854d2f00038088160006c08e69a7000068800a08251d100053480660804b65003588801208020fb002b44801ec84cd800029ca0fc00a80812dd50029e481ec0bb4e4012063715400242ec1a40054027f9400d8080d41500353c800408115e70006e4801a01f580005a27ae2c00c40803979000f8480c26ee94000f62b993c000ab24ac0003c05fd78005608309f10001cc807008000d30198e480b001e5e400c0,
  0x8008bd5f59648028080314b048b1c80425c7cd800380a62e8001c0800a1f09c99080140271b8008808016f700b5f880420e3d3c000c76878c003c0806db10021248048547014004a1022c0006a08000ad08003f5035dfd000e08002510f5770802e082ae2f00080480420800de5019050805408006c502cd4880061f8f240062cca4180016081f7e100155480260809cd90017008070058020008008009d9230ea0802a080017b080022306f28500764072e00140051b200064b6d3a8043408024c501751080240d6808001203e59c00ba080d5490016f080a6080042553ae94802a0805b3d0009f08012080246701773c801208001c9222138802008001d300b248812ca8bfb0022650454c003208007bb1428a0800a82adfc004804977c00120808a5b01015880327dd6c400340803745009e1c8014086cc650000f4800cb505dc00ee02bb9000c69b184c019a,
  0x1993cc003402ef2c018e05fcb000a21b8014001c080024b008274805a0800097490800801e0800a970b6e8c808c03e8ac006608009f502cba082d4026ec80038080bdeb0007a883f0080f265001ca8801804c7c8001c08001fd0331808018bdd9b00030bd1350003c080116f0020e8803cc68a00000c084b5f300004880420802c59068b1480441a5f1c006009244400120885f8d000038802e043764001e065be000140805c7d0054e88016385dc40030080531d0214d4800608023b1008760801e03a704002408181ab0004ec8012080a80b000c18807822b9480024080254b031bc080cc10005ad07e5e8802c0800cbb001250802ec4a364008c03e9e400a2aae08804800a2e0f500000880ca08000893eb7048134080028ddbf47c8192088d98004c0800ceb0f1c208044315ed8000a0899d5b000024803e6bb2c80046080008b01f20c8008,
  0x6227e0006008045a3016e20813c0801ba703cb58802c080334100ab1080a6080064d00b10c81b80b956c005a025820004e080048b01757c83a242fc80004278c6ec00400800be90079bc805a0800185022878803e025fc400940b612400120c6c000020080009508000b31e46c100060813ceb00029c802e0800281005928806c063480002454d93800360800f53000fe48056080101f03e660801e0803095001cf480dc08070c30020f4806608000c71fcf2081520822fb1000d6c81680470140046035a60002a030b4c00aa01ec0800580800dd30015d88090066618031437bf400004043c980014080045d053bd0801c33cbb800240aa7f00042080a3e7000ccc80620800d85002b1880461619dc00968d813000aa06afe400280808b09001494803e08012df43e5b08028080002517e6e0809e45d3c4002a34631000280801b230087c08086,
  0x1dc244006608000b3080035f0a807901281fe75802d008b996300002881c680ac8402ae080009508001150316a1002865be9000440410f800160801b41009ccc80260820281000490802e0800e1725a73c803647f89800240836400014903188007808302fb00015880100800647158538802c026f3000b80800083063fc0801e553014004a083d99f0000b0800a67170c000608005bf008b508078080045d033960801a08053f500a9048094081d1970001d4809205a22000c008000ad0d8d60804809159f30000108136dc185c00508354e4015008015290017148070080003508004c10714e5026636612801b60806f85001ab4803a08083e7005e3880720800851007854808a08020e7009120806208042dd0308a4802804e264001e08003b903cc30801e3a4ea4006c0884b090000248018080166f00a9d48006080017f0bdc00808408145cf000f78802008003f50800653004c5900840804807031db0803c0800593007708806c,
  0xdda48006208219eb0011e480a20800779b7ec20809608051f5001e9481d40fefec039c2d1e4c00ae9e30d800b43059b0001008000a71100708032021ab4004c08579fd00003c80fc6fe03400060807705000750801803618000600e2ec0000e08ed4f100004c80a06a238400260805f95000668802210542c001208171310005d0800c080085f013518808c08001df08002810447810072080022d080065300676500460818e8f00009080542b9c0800de080025f049c448062080074501a438810208007270038cc81ae0f93a802c408005d101b00080068a2f1c00ec062d0400e4023a9400b81c5d44003e084a9710000f880060800ae70295cc801803c8bc001e08007cd0041b0802803456000600800ffb001860802c08ffa3900003880820808fd500b1b48042080004734e900800c08145130002b8804821f6a8001408004bd01df30804208134830000dc80040813b8b000edc8030,
  0x32258800700800ef901e5e8801e0801367001b3c80060807b350191408036054c6c00a408003470053e4800c53134400280d4544001e0809bc500aed8814408000b3015d2080303498000024058398002008390f10002a8801e08012530022c4800a08836ff000168808a8d3684003e080015d01af6882a60802c69061e648046080030113f2c0801ea305e400180897fc00300800c9100585c8020080038b02591c800c0801669002e4c801008003a9007a94800c9768240026080013708001eb00c5f9026a22a234003666fdb803460800a6117235c801e080014b066210801230c24c00d80810c1f00096c805a1066c8002c08001b7034150800a0800a7f1558448074080b84007608000290c02e88170886c8800360800a3d0022cc80040a89cc0024080148d001c2c804e29a510000608ba32300009c80140800e6b6d5c4c801601d3d00062080c97d002e64800a0823c590002b88018,
  0xd5930001408005cf0185388084080042503620080640276d8005c182f8000280d49d0002c085468b0001888084080074f105c7080120c4a74009a0811fb30006a8803823bad80088080009505efc880440e83d0009c0805bc9019cb8803408141830004b0804419c1c8000408001670a47c080a80803d790078f080a20911dc00b008b794700002c839c3175dc0132967e1000100bfa30004a0800e7d001264808e08004690032a0801e0801bef000b7c80300327fc0020081f13b00076c804026544c001808049450016a480ba06e8e000180803437000e70802a02ac24005408008ef0a362c804249a2500020080029508002a500f3b1000a080005308000c50627850006d5a230003608001750800199009c8500389d775c002e080094305146880600800fb50063d880200808447000f68817401a390001c2a367800441270f0004808004c10048a082767c02dc0186,
  0x23ac0004a0800b8900178c8048036664005808002dd010e54801859f8d400080801ef70082dc8036599a40003a08023f30082d4803011a24c000e02291000360ae4cc00100807aa50001d48012022aa000440369e801ec08130eb001b4080e40806cf5000a288546041e4c0030080d40f001cb4801008022870015b48008080033500628c80100800acf002e5c8078080089b002f048020cd3e1c002a0801ad50418788046080092f11c61c800c08001bb00b85c805436d2b4008402376c004e02c928004a08002d74115b480167513c80024040ec00018194550001208029c300ee14801e3beef00014b066a8007008007137400e880120887cb300006c805c08004d53409848076222c60007a080099b00e56480580824cd7000a5c816a1cffb8007c3ed57004ca08278e100079c8082094d46900001880080800293109b2880ee080152908f82c801e,
  0x8be7dc00489826f4009608023a700fb48802e080490d0004448050081daeb00196c800a08009d9004ae8800e064f0c000c01aecc007e2aa8c8001865df2803660800427b8d024828e08076b7019c40816c08008ef40f2d880080800c7301290880401487e800307552f80014080122b1b301080126c9e54001808235850012748004164e74004a087da6d00002080a60802eb1009b1c800608001fd043758807e025f44002a9e1198000806ba58001e080030120c45c80280b13b4004e31050000900801e7103f4e080620809bbd0001f4804808011270d81cc800a086e83f0000a880120807b550152ac805c0f1e2c002a984d28001c08114c50005d08024877e7800b469396002ae080085f02800c80362cf528009c082a80b000520806402b2d804040804393007c30802e080032b01161c80180382a400662eea9800320809631011204800a,
  0x2d82f8001a0429a4003c4b4e4c000a08000df0baa9880d20800be100a3bc802608004cd0a41b8801c0803bb7037230803c443a1800120808ff9000234801e308d78003c080019108001af068ee1001e080ad53002ab48048080170905bc5c803c07946400542d2cac0036055b48000e14f48c0052080067f00dfc88014057e6000f4080071f5b4508801a1045040010080a2f7001d4c80ae080065b083628800805f49801482420e801862ad08c0414415b9c0080080314b0007248028080013d00de54803c7f7a54000c100008983f7e48072068430003808017b300188080421f7764001e0283c000660c6485700000480120804705000910807059f2b000246f7ba8000e08000fb969acc802e0488700002083e7f50003ac800c08023c5007c0c8030c4624c005a0800a570343008058080154110ff50800e0800ad903eb54801c1547940014,
  0x8006073ba9f0820004e97000d042b130002008032630011f080420800f6741a9ec80946f91ec002407dcc4009257b5480030080074f00249884d208001eb04f1f4804e0803f3d0007f8800e0aab2400421adbc8001c080020b1522e0804821bf1000301f8810002a08010e71b80dc8002080064101a768804e05f2e4003c0a585c003a082d91d000210807e080492b00bc7c804a1814c0002a0803b5900dcdc802a0803c170027088028087883b0000a88050080673f012a1880ee080042713f0ec80260800ce50047008046aa217c00743d8bfc00120c43b80070080153d0011b880500812fe50001d8807e080155f0128a4819801c454027a0800cb9001de8815e03df9c01c20398f8000c08006bb2d5570807804a480001c08003f5009a98803c032f10000c9f6678000608041f3016e548026080c3010025a0800a080023300ac7480380800611059b948022,
  0x2471cc002e064c08000e080078d048b2c8022080e54b0004c8803203dbf4001017a03c0032021320003008006a100614080287de4d00030081c3610008708066185d5400e46b7f2401d6046c300066080012519b71c801e08001b700a238801c88bb70008c0802327006928800a08009f701d04c80147bf854001644bcb0003c0803aa9002a18804e186b0400621462d800480807cf70007a880720805bfd0094e4851a3e58f0000c08fb9800aa08041f900b44c805a080694f00e2f0802a5f944c001c60e4b400086db0dc0096080424300e67882700800f251fbb7880640800047067c80802488bdc8003208003d101697c800a08072670030c0801e084d22d000384802c098c3a300001c805a182938000a0bddec001e1bdd280008080002f3890f8806408000b37e0930800c08040a300562880aa0806fbf01d3cc807e08006496c4fa880ac,
  0x800bb90387fc82300df4bc0028080af6d0076d480200856fa50000f48034082e9570000e4808c01d53c003008fc09500002c8034547bb4008a05a180000208000a305b4ec805e0800be10018c0808672134c0034054c2400300800d8d0780cc807408000250bc3ec80d608011c5002028804809b579d00001880f80800ae7051d18809c08000b307a02080ac0815355001f6880140bf36000a8199670004c02aa980524080cb3b000b90801e08015d709f4348016042c78002001e268000a7bed9c000e0800277030c688066837aac00cc08012b5000fac801c08013d51252a4804202ba280020081fef70000c8802208000c708001cf0193bd006c080191b07d7b4804e08008cb001e00806608002bd0097bc802a01a0a00062042ea4008401b5ec0108019e34004272fc80003a3f7ecc00e495946c004a0800a9900193080cc09333f7000038849608000df080011915008500d4,
  0xe9f54001608210350006188062080addb006944800a08007731066b0802a080119b16211481340808d2300036480a0086505700006c800e5f409800780371c8004c0803067001d708018552cc001f225865400500801d8902605c80540800ac1003424802808079ff0002648018735f84001e080019108004a9021df9000e0649f4008e80fd600042072894006e0806f4d0058c080fc080032900c488806a0802443002dcc820043a6fc009a080011b02eec0803c03283800fe8c1ee400160800dbd073aa0803e080c9df0018048024080236b013f7c81266576d0006c080040f036ad88238080a0f10065288018080080f009e28805a0bd864001405531c001e0801c99025d8080b4080206902abd8803a080023309d65c802a08000a322587080200dd0f0004e080008bbbabb480160800fd9046b48803008000c1080016102038900ba8c862c003608008e1018288803e08023ad00083c812a07324801b6,
  0x801723002a688024025870003632fd44003c0c7407700000480181fd504008e3c954000aa6d24ac029e0394b002de08021b5090c34809a080c367000240802008000470428008216d8862c0036c4d69800580350e8000e0800209280d8c807c08000d3a12a64806008006490348fc806023049c000e0801a2d019c28804c080ea2f0004b0801ebbff4400200d3e5c0012080733d000230803408000bf034e48804808ec7470000488038094f4b9000028801641a624003e1351c000300805111003d60804608006a120ba1c808ad94f40002607364c00ae0d323800b2042f5400b699560801d4c36d60010608090e900a8b4824c080062b0165e4838c773384003415fa2c0012080061705c3e880140801f9904c0308028570060000e59944c00069c398800040803cf70003f0801a0801c5503ac34809008018d90039748024,
  0x96a68015c080094f033810840408458930002c8804cc2e830002408008c3001c988032080628d011c74810e0811365000208803c08003d10055f0800a08054df003d2c80200818805000164806a08005a7225bb88092936fdc0042080327706680080a8cfc050002a160cc4000a17d6a800680653a800060800a3d023294806c2853040004320c340006080018d3dc380802a4dc754001e16323000181689c0000e0802e0309964480040957da100000c801ea5c3600164080881b0009b880be07539c015e080024177f120802408001f30a79388058081ca0b000a6885340bb500001408234370000b8803c080253d0504a0801e08037a3007afc807e0836b650002f8800a0803bd703d02c809608001a5b28018807a0800355016ba4800a290460004e0802b3301109480680897c3f00005c800a080429d00dfe080d80806ddb0002d0802c0a548af000008801c08007cf21672080660802c410020f4800e,
  0x8dd92f00002482a608094090004b08054084024300013880740802ae300f0a0802a080096b137abc802e08012970016b0807809bc40000ea8e4940024032254000c08027d102dcbc801808005d50052cc8058040cd40042080735701a6a0800208002ef02fc74803c080440b003214804e08ba517000038800a028dc4002c085974900031480100dc3bc002054aa74003601b7f0001208005db013fe480420a8f68004804d198004801d3c800161c22ac023a0802905031c9882b8038ec800ea218fac036608896800140800bc3008b30803009f0700010a33bf0001a0304540004080acaf000c3c8014081d74100023c802a025378001c04ba8000020828def00008c8018080038f079f9c81c20800ceb01ecc88064080bb2d007e008038097130003c0886e2b000028808e08001857398cc80444341bc003a08001b101f500805c08110c5000c088070,
  0x80003b080023b40f78100ea15b3a4003408d2349000024800e021f5800060a2c04000607625000540b4638001e90407c0004080289f00114c800e08002bd00d148804609d38b100000c8002050ba800060800755181dd48030768c74003608000830459e0802a10000259d2c1c80c4080000d3cbc3480841b9c6c001ac155c801ea024f0c044c080179b030a04816e0254c000300896b99000020807808779f900007080060800a670088b4802a08a66d900005080042b8078002408fac0007a1354e400300af0dc005a08059f50022d8808a084a0db00004480160eb48800140819a89000190805408319cd0001588010080034713bac8804e09daac00385e16840004d77e64001e028a8800060b531401202e82c4002a080075500dd88802c4cb14000a62b26b4004e095aee300001880fc1c97a001c8080180701ec30820a,
  0x8886c0012080060d0e51a0805c080035f012d2880420809e870059cc80520c64800144080083f0f10c883e4021750006c0800679006828804a08051b9006454806a1ed29000420804fa50065ac801815ec6400240818afd000174801407702c004e080016702b010805a080069d010b04803c08005930036bc805208024190c27608240080191b1573e0800c0800823002778800272c92c000608000710beac8807808033eb0005c8803c086e32100005080120747a4001e4b20500024081548b002f18802e080100f000ec480d40801b3103b5cc800c747e84006065647c001c088092300009c800201c9300018080046905f9208072080188f01c66c8078080565d0004ac801608049190113a0804a05420c0018739e4c004808003fd201c8c801c080010f054504801e6243a806720802fb3006f9c801804658400480800c6d0175bc80800803c3500d4a4805208036cd040110801e3f261c004a,
  0x8004ff41ee0c802a1700d0009c1e47580068080458f00bde880486a19480076080010f14d2f481ce080d62d002e50835c0801a3f0008a8800632819c00340fbb8c000208015b5005cc080540806731001ca880460eaa14001808003fd00402c80062be630001a0800aed00430c803a040de800500804e8b000328804e0cc484005208616af0000488042080242902bf2c80720802bfd0c02a0824c027588000c05e170000c1e0b580032612a1c003008af7ff00004c8078983e3c008819eb7c003c080022d006abc81680800509005364848e1c56d0001202dac400820201d80002080082109ecec800a7466d00074022f88001c215550000e081e27d0009dc800cd8772c00180800ac107da04804801a66c0030054c4c0046053490001408002f503ecc880b808032cf001278800808207af0002a8812008029a706e2e88022,
  0x80005307086c81b208001334582008030080110500a9608022080a6c90001ec804402b3c4007008cf9fb000084802c6214b401126bd3a80258457a28006c02a3f000b60801db3023b0c809c9f37fc0024080116f013cac800a0455d0004a06d234001e4c85e0002e0802f810045cc805408001f701a40c80242a71ac005a031fe00062371fb400580802593001dc4809811b75400f025ca84004e085700001e08007d30afba4803a083f61300057081a0051050027c0a4038014a080715900071c807008008dd00fc54802a063810001e0801ac9015534800801d99c002e080166f011838809808004e1023ac88058080015d080051100e989002a23e25400a87b45fc0048378d2c004ebbe1c8001408007cd01f55080be08092b9007e8480380802ff5002b64802e26c3e8004408001c13f8c0080223b9094002a0800d3f72af688042,
  0x5eb0400044cf05c004a0dd9f8001e13509400061b61c0004632b58400b4080061f005afc81dc044c2c0360080f7bb001e04827c02728c00060805047003110801c388d280006035454003c08020630064bc8006080ca39004308803041ad38002a11bfd4005a0856e6f0001e080141535d800340805527009a5080bc08001b161884880841f62d00034566988008c08122f9003950808808015d7107e808054d542a8004e0809f2300071480080800641179e7c800cc13bf4008208138ef0003f0803008021c70200d080440801381073b888220080006108000670358c9007e08000c108000ef0fa92d00321d22880066080924700f24480de0800161013d0081562fc0a4005e080099b003bb8801e085b24f00008480424b21d800140801ad5002d708088d0002000508bb500000408000650a9d88802c030860015a608f340024116d540120,
  0x801e4d005d0481260800083080010f187b41019c257bf8002408000e508001b104b3c1001859acf000b408178af0009a880080d992800caab818400120805da9000c60808a277f2c00660804c55002b808044071548023e059acc016e03642000140464d8004e081bd010000d4809608004a3003e9080060800dfd06e114804c0860c4002c080148d0ba29c801c29b0ec00060801a2100ce70805c05147800ae0805b1f00307c819e080762d005f6080de08112130006a4807608001afa7ea2880720424740038090784002e0802fdb041238800608033790231cc802c080467b004d9c8024080009d12616481ba0800047080006b47da9902a80801025008a0881b008022870009f8800608003f5397d6c80f4080068504e6fc801208015c116b120808401a868000e080137b05834c800408000d309ed84800208001cf03f71080a60850b0d00003c8030b32ca4002a0805ed9001770802a1fbad40012dc95d8004a,
  0x8002bdd402b080180647a0004ad70fec000a370cc800180800b3f65a588801208010bb0ade4480020800fa301a9208088058830007e08011d71074cc801e08001c9020fb8803208b2ff900004c813e31df78003c58b5000024080055d026ba8806a0800f0b53d96c803c08004d506768c801204f5a8008403024000060807225001fa480140800c2500a58c80d260c598005e0823bcd0001448158082058b0001dc832e0804ea100de60808c41436800b2134b740030a83dbc001a08011f5000e90801008000a708000c1029a9100a20296c4000c08aec400380800409051a048030080124700da54808208000c50608408024448cc8010808117a90001088002080006d02515c80960804613000a28801608abd990000248026080002508007b509e0c10022093c5400cc08000c1023364801e08035ef000798800e02c9b4003c0c7425100000480945a85d4004408049df000344806606b3c800c6,
  0x2d4fa8007e08939eb00001c80220800d8507e6488050022d78002e01df94003201aeb8001e0889d89000044801603b3d00008063280002a0802c170805ac801c0805c09001a1c80a408143c90015c4801c035d5400120800e8f0015f080ec0ccea8000a411b6400080eba6c003022b3d4002808043390007bc87ca8b0e5000880fe100000208003d1003bd48030080e89300481c807c0811f4b00180c803808002cf00968c801e0800c3172bb1880f4085d5db0000308044020108000a1903bc004e080022d080023b01baf9000e21328c001208084410009e8801e057014000a372048007e08085d50002ac806e192790003408006f70052f88002080658d009ae480240a14a4004608017e9000990811409ce851000018801a08001390461a4803a637ce00446375e14022c9d64c40090080ce990028bc8002080022318e8a880969c8b84002e,
  0x800cb923718c800201cd200010080003b3e3a00803608003fb0b62bc8012081699900171080d42eb5c800b2080085d4f323c81043bcc9c02a05087a400a00803e1102442c80262853d0009c0cd648001e611aec01ce253280007c080015d080025f00d3f900180801ad50017b8803c11322000060800a570028bc80c208b1b00036080bbcf003484800a070fb0006608005ab026c34803c0801a2d0025748018745b9c002a0a2648000801c9480040240bb800920858d1700002c80340802cb30021fc8078080742d0004ec8014080067f06604480be080009709d4b8803e080013301fa0c8028467e5c006c08014d516c1dc8018080118108aabc8054049efc00ce03cd4001120b2f8c05dc084a6bf00011480a405dbfc003a556d88005a08141b90002948032033d1000303691900022080059f06a0ec803003474c004e0818f49000090802c,
  0x800443040e5880a261b19c05b608001a50ce9e880f2b9e9c400220800f31003c3080182cd960000823ec900046080013d49ea44803208019c713a420804e608adc00461629d8001e08000c708000df0ca8e5000c034ddc001452c09c000a0800d21003e588002080057700e954801608010f30016c880300828dd5000d68803208038c900095c801e0800419013a18803c06d3400060080269b00070080040d1b08005a10000e374afb480080800287009754805417787400a03cf1ec00bc08234c00dc04029c00ec07f024065e0497b8000c080015b063ab0803c1e2e68005a0800fb500a62c803e0de158003a080f01700021c805008000b322d3b480300807a6500145c8016084b83f000348804a1284ac0022091d5bd0000308038080667d0093a08012189e14001e3021800088080143b001470801e080766900044480747c771400880800e7d025044800c,
  0x8a0a5001b0185bb000145f62b800060806a7b000dfc80a81d27e40046080325900c3c08002c22b1c003c096d88d000014804856c864011e08007eb059a78809c080044338c940803c09d49e500001880360800c250085a48020080a27d000eec801c02c1e4002a0802417000e10804a080476f030ab480400800be1311b44807a0801e1311253880fa087a25d00003c80bc080011908001992196750222041b5802b8080051700336881a408003b311d320810c2ab5080018080c92f0005888012080c51b00030c80180ce304004e0801337001008803202184400700800f47543eac80a8a4e83c0012080275f085a70802a8e671c0002020938003618697c0018024b3c0010045e64003c3eb3740020081a86300125c8012080009d08000bf3274c10010b92c20004493ba28003408068ff0017d080622ce3dc006a085410100004880141db0d000d8080006108001c10718c100cc,
  0x80035902bbb4801a09e750000a0801675007224800809d0fc00400233f4001a0a59651000008803c080134503b800806003c1c000280800175029a30804208017ff02682c806205db08000c08000b3018b5080280801da5006cc08086d5eac4003c0801a9322d0a480c6080570b031f3080100801505001c5080781b5d600056b46c4c005e0813429000948803c08004c13bf1c082b8080043f29e7708014157058003c01bcd000883a34a000020804b1f001804803408000c101302c8062080229f00635080dc080279500a45881b608023ef0e97b480140802303018ed480d008007c30d9c2c800e272558006c0800557c4f8108030baadf0006a080020909c15c80180aef54002002ce0c00300212a40066026fc0003c080007f09a268800408021f10096c080c608e606b00006c819a0801c7310eb0081fe2028a4001c0800f2906c0848026081c24f00058080b4ca17b800f4,
  0xb673c008c080b21500089c8012080113902edb0801e0801da70009748040208c740032081dc6f0000d0801208001610244c4803a08001f3280a2880320908d9d000014804e08000ad01c658806410485000020504ec001808060d90002848036289eb0005408001d3099968803a08008f90bab948294080510d0008ac808c0800a13006eb480d2084ff810003708058080006502c160803c08142750012a8800208002bd05300c800c0bb96c3000004805aa391d80292a8b04c011c0800e212995fc812a09d84800200800b8d090a28803c1afcb00018080015b03c44080461a31e4000208038e103c730800c080002b08000c505a3f900120800e270021ac80b2346ef0002a02da14009e0805413008380804008000431956008006080089b001fec805c01f16c001e0800c6104c9008066080c8f9000844803a080013701a7c0805c08001f3121958809c080099b095710807c4fe01800120dba740390430c440408,
  0x613380000e1ba5a40048144af4009a08010210298e0805003cd0000101274a0005424082800200802a13001478820a14d58c000a0807439004ef0805a61e8f401a60a2110041a0800f0d00cdf480880802ff9069bf4803c08000970800985017afd002a080222b03774080ba0806ffd00095480062e22400062080006717a814801e3788c00010080048100f420800e08204e90000c480300623cc009418000076b4a5c800c0800c6d02736c800e080114714bee8804c0674d0000207ff4c000608048ef00f2e0807c01e3d800323cfd5400160cbd7800ba0b232c009811927c003a0800065030c00807808002dd008070805a08009ad0124bc80c6080322906a05083a27a9a3c000623ec80002c023d8800725cc474004208015290083c0803642a274004807c5f40064ac749c02a605df9001aa05460c0018,
  0x34997c000a08053ff001320801e081208b00206480240802bcd000e04802470cdf4001438830c021c0800223045fac80ba084f8002a60800c8300165480ba043b4001fe041cb400220800281012180801a08004fd1357e4801c04245c00120c5490000c0800a21010818801208876490000b480780800bf5026ebc80126deea00066080f607000c6c800c089f30700006c804e125ca0006c2a4548000c0809805005190801808023bf09ed00801808007d30141f0804a08381d7000214802a08010c10031a88060083e2800be11bd7c01d6053200001c0810cd3000738802c080010d3eb730801c080089b001c9881040806631005b90805e415f2c00080804115000e54802e16e91800de02f4cc03200813e010005b4800c08015c1008fb48016080052f54820880500a7c6800540802e85009e80806606898400580d1a6c000c58da5400bc080b21300325c80fa,
  0x8001b7071dd081e6081a2af00074c830408000650622148068210cd4000408c04ff0000248020080010f160e7c800a085da2d0000f0802a359754002acd0c38004e080214f005b7480260800dcd0c2f60801e526b740094081603300152480200bfb6c003008016e500428c80220813faf00013880200735b800dc080028700de60801e08014b7001944804444891c00e21021c801c2080715f000abc800c1b2de4002c08016750032bc802482f6cc001808007510126dc808202afd8005403b34000ea27fda4048608002570f906080080dec70007238a994000608001fd32b7e0803408000ef8a42d88026085cc1700002c802412def4001e0839367000058801208015412a0d54802a080de7700169080644a3118003008a7551000018804e08009594e384c80c809496c004808017f30d8b7480420f6ed80006080f859001e94806a080173300a7588080dd45d801da,
  0x803c53001d2c8034080135d0bc3f480021fdef000280802b310838e080321f98c400700800955001d6480080876dfb0000c480dc4307ac003c74b0d4001208003c70a6e78815202342c00e808000c104329c80024ea300000a080403100054c8080087437b00008c80586f93b400249081e4000808dbb400288ad05c00620800151090010816612fa14018208001f701ac0082fe6712a400020800443003a0080425fac74002a0a4d080022bfdf840008080032902fe64806c0810c79001874810c0804be500c4ec800e1a3878004e080023900b7d480520805bf101912880420ead5c024e0800b65097b68803408000496ecd00802c01c888000a0802e9d017cc4803008001c90f881480b00937dc0004081e1cd00039c805a124fc800260f814c000c0808ce90005cc80341d7aec00380800a672e5a7c804608001eb35403080e408000f107ccf8802c,
  0xd2e18c003a08002f900549080b60cb3a4004001e26400780362ac000e03f06800c0080021d017f48803a0485ac001a080013d19183080048bea680020082b68008224fc0c0050166f34005a0800d69558d9081260801795002dc48442080038b0e532081280844900054044248003a0802a83033b4c800c0800373006864807401c4bc0040084ff9f000054801a084337b000140804e06b474005e08001cf1108f8803209d40c001208003b901dce08022080017fbb19ac804e0815cad000a80800c319698001408254d70005c0804010000251d5440803c082957b000198807408030d10297a080ee080448f021ef480da0802d4d01fdb0802a080b2c700b494810066888c015008020e3000c0c812208206650003b8837608020ab0070bc803e0676d00042080300d0010ac805448445c001c080421f000654807a0355780066075794000a20ed58000e,
  0x293b6c021c08012c103492480ba4d2840012c0802add0009f8800a08010e700321c803808051230005548004160cd400740802e7f009734801c080127d007254803c08009fd00492c808002c7a400460802f4d0453a8802a2144dc0038dcc2940052498bd000e00878a03000070808808039bf00a500839c052b1801520801a23027764805a05b190000a4655340062025cd8001e080c1090005b4800a0800265008778802a08d03210000248008852ab4008208047ed0009608014133198003608000d308000e503294500d0166c44012c01e39c004e080057705bba880bc080191b0205c0801008577910000608486080481903a28480200801f010029848042080682d0221f0800c0c19b800820803feb010c448042080321502e830802c08087cb012fc8800a0801f0f0c4764800c0801021002e7480140810d9b000404802403d66c0030196d5c00400800f6b438b1c805a08001a502e5a88062,
  0x807bd3000370802808014450bcca0800804063000040800209018d3880123f58a4008608000250ad43880546daf3000460800e7500d2fc801ece19480086d1e2d4009c274a24005a085cf230001f082800808bfd002b5080aa01ad5c00161c593000200f76f0002808000fb0145e08020ce8c60000a0ec034005a0346680068478f1800cc0771100228086c2000101f9c80002c0cbd58005e08083e7001704807203b20800080804ed7002698802208b002f000024805a02b08000a8080085d0024f08042080259700bdfc800208029d50012e880b808042830097f8801e01ab1400080800df330a51c805a98486800a80800f0700309882800800ef9001f688230080023914967880184000b8004c2970c0000c91c0380020175ac8002e08000531949ac8066ade2c0001e0800265a130f48026080394d00b5b88066,
  0x800fb51de788800887a4d80030a4d178000607b43c0018177fbc008e0800511027e7081c2080004917bd1c8048080206302271c80b613edd0004c06f10801520801021005614801e242378002a080601101c71481600536dc038acf5190007e0bd0fc001e080025f0b35f8802c082e8070002c0800a7cde4400562e6480000a0808d2300fa74801421def4007808363f5000274808a2926c0028c089efd7000018807207785c0038b0b58c009608358af000098803c915a70004e0c4b7c0006080444b028e6880160fd944000e08f9c0000608006113d9f648084080183703f49c80120e8f5800700ff4c800320816ecd0005fc801211b8e0003092b3c0001608001f323db4c808c08005995d814480a03c74f4005c088f01500001c818408db1c01f408145df0001cc80164c2dc80080392c68003c,
  0x4e0c04020e056ef8001a0801a030108ec802833da4c003e083ce210000f8800a087dd29000024800c085628d0000548030080413501a514803808244250010fc80d610353000ce08d22c011e080205f019698802c080aca9002d8080101b7f20006c024af80020082b325000548827a0240b40024080b50100b22c801e087a0f5000030804e08c89030000248006030438000c080002908001cd11c3d10020054e30006c08001b108001c1080db9003a08007bb02fa9c801813af6400080804e9b00382c809649f1d8033c300fe002b61c4874005601cdc80034080004306c6608014091a217000028802808006fb07ad7880260809241000ca4800a080ed79005718806017bb18000608541070000b4805a080003b0abd3880484845780230084c58004e3bcbe40064080099b00b61c807a0800ac1011380800a0800e5d002964800c080181d002154802c080144d0ce2f4800a08051710030188018,
  0x30eac00680814bff0002cc802a080006d0d7d98800c0e2ac0000a9b0b8c00980807663002f3c80881cb18c003e08162350001f08024045428000a10167c00207f94b40058080599f00243c800608928ff0000d8801a01f9dc015c08043e700079c817402501c012008008515a8f748064036654004a08000bf1442d8804c080032902bcb0801e1c4dfc000c11088c00e608017bf0261108126030acc01e608000ad0195c8802202daec008a0802027028e0080063e214c009614b3080084080e33b0003c0800202500c000a0801d390067c88048445d580006080788500693c80260800139330ec08054048b18004606b9ac0020083a2530001248072084326d000178804608093430010748036074f7001b8098c00013c08000e90d6ff8800c080067f0112b0807a0807baf00050c805a0ef79800a008012b9005f88804e0f819c00bc,
  0x8008211734b4811c19a42c0010080017501235480200cdb8c00123ce0d80012783e3c002a04ed90000a080038b08bc2c800e08040f900d820807286d85400100915fc002c08000ef3ed38c8034080035b2aa0bc80540a3215300000c803c080629b001c2c80421209a8015c0800223075cc0809008d48c1000060801e080067f02f55c80e650c06800d2081de1900028c80100811255001014821e48eb58010e0835c8d00008c82340bd1040186c1e398001208003a1009c348024080503f00032c8070080025102673c80020b18b59000008801e080083f01328c803a444be800260801f0f01132c80523fa9f8002a15e40c0006157ed800060800acf001b9c8056bb4e00002202f7540042080001f080005929c689019e080872f00b10c80ba08007db7a36b882be0b72f400de081f4bd0018f082ba0809505000d24802e080035f007980801a080085308842c801e0803aa5016b50800a,
  0x80562f0004d48032826418000a2bc85400740801279021364800a20f9e800420840f6d00009c801408115ff0002fc804e0e2a50005a0cc74f70000048064080049d142f14803c026454007e0803c6b00c900806807d6500024080040f01e15880a208007ed072c04800a0800025080006b0b26b10048080541902be008078086a90018e080334101212483640cb67c0330080277f07ee048018cb87dc000c08027a70077c480200801dd70182d4801608003c7d3375880c8044f780010080016745ba7880320800a3d0071fc800c07666c001e6c8290005a095504000608113b70024b08010081f2df000570802c361be80022380afc000c2920140056080366b000b90800415865800320569a4002808009430180fc81d61f8298009a2ab58c005408001a5023b1480e6098020015c01f3d803222196e4007808006f1015dd4811008036cd00050c8088,
  0x48be80036aac34c007208551ab000048800c0802303001fe0804e0800e09002a9c80b008003290123c4800a080082110ef9080560219bc00483d1d44001c2f93c400140800bc37f527480403113c4006c080050b02294480f04b315c06840800f4703708c80266c1108004208015430016f4804c080018d07092c80ae0800aed161c70809c148368000c0bcbe00056080139f003b8c8028080245f0010d4803e0800287b2fc2880045e5ae0001a09ad9a1000014805a08001370800199022539001e081625500148c8058020f34000e080007f0dc8b0800c08008051a1ef8800402a0f000f6080001f2fc0dc80081081ac003c30b42c00240c8d0ed0000048006c99f88003c404b300004080eac7000828801a083a1ad0000ec806c429f4c00660802c57023470803608333fd00032c835408004a903c94c83249cb674003a01a7600006082869d0002dc80480801003002904800c,
  0x74e650007205f75400180207b4001408e3a8300004c805a1927c0003a090949b00003c80a808018551ba1dc80e650821000a642a1640380081b1c300015481681d91ec01fe08135530022d8800aa9c5cc001e08009f5436908807a01a6b4001e03f038002824ab48001a08053db00c734805a06a7e0006aabdb6c001208002ef010728803c08cb7d3000030801aaae0fc005402e87c000a0819a3b000180800208013930080bc802e080023308002c500a321006814d0b0002e080028701746c801e08014a1036678806c080248500a9e0800212e51c003a080059500c108814a0c78cc0006024558002408040a300168080801d90800268081aac500027080126fdb6c0024d7f16c003208016f700256081f601f98c00da0538c000c40800e35071e38815208024cb03441480a008006170771cc80021f7e10004e080655f00613c8076,
  0x8013ed05da2c8074300d7c001c08004eb4229c4802405a174002c0829f5d0000ac80240292f4003a56c5b0009808af2dd000080810e10a9bc024a064b900212080517100085c803a0386b80048080015d1b8b6880e008091f300fd8880f47dd000019a03efec00062db3c0000a080254300d71c80ae095070003608001b123a59480780a85f1100000c8002083eb1f00049080100800059233f7080500801bf7009010801c080393d00e6b8802008003d1333d58801e08000d303e59480041045ec009060f1d4000e08019fd00198880420810f405640335840028555e04001e08030a9001ce08060b482e0001e2481fc001a0eadd0002a08c16eb00004c8058080049d0651e48066699120007e0819e7700015c805c08486710002bc80ee0803a5b004ad0803e08000950fb194801808039ef03025c809a852cf0000e074e4c00100981cb50000248042,
  0x81212b0002a080ec0822069000958809c4b06b000300801c8d0134f080a86389e0004e050464000a02fb50002a040d9400184426d400500801da517d64c8028080061700a70480540809ac30012b4834406f75400ea06b2b800841a969002f2d55364001208013c31b6d388006080684b00138c800c085f9d700003c80440afae4006438a3fc004251e1f0005a07d6c4002608068ef000610806408000df89d1c880801c257800940801a7d040500801408001990306088066035b4c002a01fe68006408006d90f795080201dfd1000cc0803b5305fc78808e0800b1501200c8098bb72c402dad01bf800c6080247d061b84801e08003e507a2b080203656b001540806b9501c60881dc88dff0009c0831e49000158806a080800f003804804e039b58002c047890006608016af00a4a480280807b2b0007d480141cef0400a0,
  0x1fa240028053244000208308b10001a880180c96c8014408018a71988c085021074fc0128021aac005a08001a302faf8804610ba4400360800fbb044040801412be88002e080020b01188c800c0800dab001314800608004b1026d48801e0800b0336db9c80060800c91092b50805608121d90024a4805e0800edb041b088008053488003a08048b9000b04800808003b30304f4800cc1717c009a90064800ae0800d0100b0c480140803871000d648142249000002c080268100132880940800251733c80802008000891e5d40801e08000e502ea748006053ea800ae08047990033c4808801ad24050c32f644001c0813e4002c01cb8c00405141ac007e080024b044418800608000b5080015107f5e5000c08000890ace3c803e0816a2d00012880180800eef001408805a0800f534dd5cc807c080624b000684800c4b0cb4005a0800137080017b065fa1002409eef8000e317f6c00ee,
  0x81959d00024c803c0ca374000c0800685004524808a08019b10c4a1080060800a3d02906480680800419029abc802a0820897000280855003d860000c0821295000108801408dc9e100002080dc0800409008fb8800208c66d700002c803a080067900411080300656d00012080050b17076c8068777bd4006a081f98b000888802a0249b4003002f28c003814c4dc0006097fb80030034fb80046092f52d00000c802c01c814008a08000fb7619c0800c95fdc80100080016f08001af012739008608002e700509c8058157b24008402084404c2080091d04cfe08192080184302c79c8084081f9bd00123c8090085b1ef00027c80c024eb2c003e185848000608a98d700002c800a0801357011388803e080065b6fc94480360226300006080089f0062d4806608000fb1add28800608007db090cec801e02155000ba08003cb0544dc80e208000e9a7adc8803008000f12b9ae88038323fd8004e,
  0x16be54000a7335300030080027713e6308006180864000e0faf5800240803a67001de0800a08019790066cc800c257f4c000c0886999000114800608a61db00003080c2080326b00fbb4805208014330170288026081fdd500137c805a08147800460800419071fc480020835143000808803a0804df9000954803008000c1080022d052ecd000208010fd1a8b40804801e7f0001e032354001e217748004c30ba60005c037e9800300817f35001f1880120803ec30014248048c028940016080067f0347b88030081daeb0007f8811a080201b003d74813eae517803e0080006108002ab0915f90316073b6c0024080107b085c5c8014035a64001608001b1405e70800c042618000c08001d30800527016f21000e08084130005d48018050dc4003001f7d4001e2595b8005421653000120e4db4006a0800cb917593881400801273021d58801094dfe80030081394f0007688042,
  0x10000253d402c802808005db00d68c802a080099b1ef528804808027e30014e88014088d4a90000d0804c81bda800c0080049d02e6f880da080096b00223c808479949c00163afef0002a9d545c0026080009d08000ef0ce0f100a0027870003c0860e99000048804e6401f4009e983de0000a080385f000f6c802a04a718000e051dfc00ee483a8002fa0a5510d00000c8260082d65b00038c8094080058102f904803e5c001800247db460000a0a0b240038044b940040053c94004804b47400325e4ae800120804fdb007514800a3d9dd0006e08005bf037b6480463e7a98002a08051a1001824800266c5500028040e60000601f404005a080022d0077a081582cedb000a808023b100a82083f00800e8f45070083ac0800107067968800c08009f7002850800e03f274000a8e926000500806e750004c0801c8006580002,
  0x812d550001b88076080078b08349c800208021e90990e8814207721401880800a21396e8480180802683008d1c800a03d83000781a3580000602ee24003008001c9121cd4802addfac0007208006a10064bc80380d80940006d96ca000e408092ad0029d8811408389f30001108082092ae0b00000c806c20a1a4008408005f300a37483a2080009504b288801a08019a901bcec802a08005a70131c08042080568d001744807008007cd31ecb4830221dfb8000c080083f017e408006315914007808003c700bf8c800403ff6c006c0806a07000dd4802a0800fa10039f0803c082e1802185d4798001851b66800120251fc001e0c5b480040080020b080021d010b1900500800b6f56b5288004080b9ef000930805008027c10008908040088e75f000030801e08019c701e81c804e0800b47afca588018092ffc100001880320643b405c40b7d0400e4096f59d00001c80880805a2f003bf4802c,
  0x85176300006c803608000971d6490804a0800a7b00eecc80b244ca78003c080006b080023b0817e10360080010d2fe02080503356c0007808002b301d2f0803a084c1090000cc801a37c1d803400800067643ae880200818569001e688012080055d0042a4800a080045d70deb0802a080b82d001c8c801a083f92f000088807e080033708007730058dd003a080158f0022c880384ebc48000a08005110033b480240809f3b0054e480bc08ade4004e5eb898015c7d17600004176a7800080819acf0007a880042c4a8000180800371c58e90800e09cba4005236ea9000fe0aedb40022080dff1000750819a080010103c3f4803c09076c0034080e767000b64804e080178d04d0a08006080263f01b6cc80a408135a9002f3c803c08032f900449c80ca108e40003c0801e0b05b7b8801418956000cc479498003408014d5001c2083ce080c047009c44802e0801a510024188054080017f16ce0080e6080020b4bc374807e,
  0x38c2c0010080003d08000e507d33500300801933006dbc80186f2f7c0050219514001208043250032f0801c0806dcf00dba8800e0804a1d001384806a07b3a8004a08001510166dc802e08006854b1548811a08038e1042504812208000f1014f008166083cfc500006c800e0b523e7000008801c080089b04bd20803008019b5030a80800c0e2338002c618590000a0753fc001455d644006c14fb4c004608000650ada9080de05001c00c6080d9f700199880e408012fd0b90a080440334b8028008000e92e5fd880740a5c363000010807e0800ad943e0048036157118000a08012d11dd14480240800cfb2dac4480d405c4dc00d285a4e0005a08303e900037c81f2032258007008065a10031088008080247f006e7880360808acd000f1c801e0813625000310802e0b8ca40078bda95c015e079a68004e0d76e4002e080038b00aef080068df2ac00487f1ae4000c,
  0xa003f9000010808e2111dc017c3127840058080071f0042248072084d5cf0000488024080020905c9a08018080028108007cf005a31002ad3af94002608007c900457080100800edb0178b0806808025ab0ddaa080ee0816f2d0003fc80e6026ea8013608045310511bc81620800da3196ed8815004c068002c020dd0003c50b0d80030080061120a42880460fc99c003c23528400080803f0b03c0dc8156082425d00111882d608201bf00010c804c0c7f44001408003d701e56c8010041e74002a1764a8009611982c004402452c023408013bb2cee2c80600800dbd05b4b48054080178d0401d4801c25d544008a080033b57b0e88072083c82d0000fc800608012af39802880a8927f18000c21bb5000480804193008d60802a2488ec00da08002b300a7c8800c08006fd00b48080f00800d3d0a12a081b4174be8015e07baac015cba09ec002a080163d0ea7908036,
  0x1eee8006008020270ad688805008004194d3e88805258da8400140808aa3003a7c805888631400200801a9314c6ec813608007790022e08044080149900b4c8802a080101f0095a48064080037300597c80ba05b63800c8080230900716880aec233740132035c980214044250002a0802ccb001884803e0882800064823488003242097c0010081774f00083480200801cb500395c801008002ab1d8c14805c0d22bc01060811e4b000450802a04e6cc00380800dc710f054812a9ba2e800fc080000d8f8e00c03eb7349c000c0b867a7000004805a01adc800dc309f000030081002d00042080f2066d0401080800e094742fc807e1c0310021608044d701ba3c81267527e8001008008f903538880ae0800ad900a05c803c1fe2c400140cc267d000004807808ecbcd00001c8012080684b004ee880221360a400a8050304006c080a0330002948026,
  0x802033004474856a080553900149880400802afb0008b880060800337077184802a08084ef0053e880080805123016fd8807208028670a6fe48028be2a74002a080014b1030808026081c79f000efc802e04957800020800e3500588480180801ab9009d0c801c08080bd00036c801216f3c8000e0800623ba7aa48046080037300c1e0803c633a6800ea08012bf0011ac80207e77b400304083a400340d7ba4001e08000a7027c908072080006d08001fd029f3500120802fe701e498804209a64401b0053c6401a403c99c00f209722801c008078e50146b8826a0816ab9000114802002ce34003a080c2b3003bd0800208005b3029aa480220252a8002608010e70453ec806c08000c708000df018c05002a08008bf0087b0803c0801c4f000e78801622e51c003808023270c5a1c8022080030101090880440802c090305f0802a08006b9019cac806c08008cb056984806c0b2ebc005e08003f5015b10806e080015b7c2cdc8226,
  0xee37c008e0e1cc0004e083f9af00003c800c6fb784009208185b7000b78802a0283840072cf2690014a0806b9f004294800408023351275e4802c080048102ec54805a378cf8001208007cd10c1248004036d74001808000df304e0c800c022d1c000866415c00d6080445300235880560800e5d001cf4801e0801d53000cb080066f370c0082da32e0002c01a378021604135402b80805d050079c48202082957f0000d8814c081753300013080784770a00010080003508006cd057e41002008038e3001e80801008034ff00f0608060080008b08008a501c56100f608001f347b9a480307188e4000c080001d080015d3bb26d005a87bb080012080e7df000f9c80020314200012dc36f4002aae08a80004080207700cea0802405ad980014080085f00a550801617b89c00480800653077ae480381205840036087bae100003880f40802da101b9f0810404b0b8028e,
  0x80008308000c10e8c99000c08011591cc53080aead7ad4005a080010d08001850ffc0100b45b84c804520800ddb001864807608adb5d00001880060846153000204803806e194001c02dc9c0002080004f05a8908036081b69700064c80245b0b5c002ed9d640005c0804e9b000448807020ac4800540800d870b490080a20803e570114548066caba50003c0808837000948803230a5c4003c0800265ab6f1480480808f4b000304808818969c006e08013f30dc1e0811a15459403aeb6eed0005e853254000e4a0cc80024080236b007790807e0805d7900428c80242996cc000a08029050cdb18800c08012291b750080783ba030008a05588400185ef674009e080074b46c5b080a808002a10080c080180b2a30004608003fd0a863c80960813d8d0006a8801e080034700cf2480563c40100072256fcc000401f014002408012fd002eec828808709030000e481e8,
  0x651930001211c4840026910720003c083fac90005388018021e4800420f160c001008005650091ec80060803f41005d48800e080215b10f8a480181a3104005402ca1c000621cb780024a5ff40000608004fd0037dc803601a5d8001e0bfbf400120809991005ee880840800f4700562080ba0800ae7007bac80dc685c2c01760802275004e68827a080dff300081c804a08000b3080025702c5c1004e0808ee70002bc801808002a5055594801e07004800122569f4009c20398401b0080013d02a2ec80de080089b0b53c0810202c27c001c233e140060067cbc0014a8860c000412c9fc00060800065080013d0986b9003659115c002a08006df0061f8801e0800d1f564744802a08014bd014868803c08006c50d80c080a827c810005c5feb9800a892d1280078067228004008011d1002fb8800808343800520801b3b0080dc804e,
  0x2a318005c026680003a082576900006c80c603138000e404ab68007206a3bc03261678780244080267b04e3008114080158331564880a41b4b7000cc4171b80006081e9170008ec807010f914004a020ca8001ec3fa7c004c08005ad003c3c8062080143b041c2080340832da30000788014080b28b002b7080280b9a00003201e10400760801feb0124508074081ace10003b88018080368b002f18802e082b83700005480680800827005c548070080050926c6f480145b35c40036080a3e10007788040029958000e2d7b94001c32ab040032081c0550017c080d611577c004e0803ba70306188456080092bd99a1c840208039dd0018a8800e085a2ff000044800608024b5010b20803408000470518888054080050b1ac2b0803614ef5c000c08cc17500003c80320963c79000028801c08000e30a6e30801402fc780018059fc8002e080bd610066848036,
  0x8001610199d0801007701000c6080047f007914800cb43f840032197eb8008a0829ca1000554806a080023b094da0806e13dbcc0004069ccc006603921000320cb96c00a01c5c3c0098080137b0062bc83460801e8f054150800c0807eb9002e08802008061c9000248806a080233304617c802c0801163002e94805808054550006b4809e080004704be60800406397801e6080b213004a4c81c40807ded0101fc801e0808bf70007288028097cf80002088a10d00007c802408006d30931ac801295b958004c080103f0095d0807208001b7080027706d02d00180518f400060330f000680a1500009406754801b230202403dc080128f0883bc80149a51f40016080043f0050b8803608056710336cc80140800f2544613480180480ec00100804c57001ca4800208018df103880801c080175d00f7c88068080010d0158c8801e045e2c00600800aab01b0748016711510000c,
  0x116f40001e0802a890011dc80060801633017208800208127a3000154807008005110069cc805c51008c0054080690d0059fc8036082628003043604800be0205bc00020d95980028080bc41001bd8802608000a357362c806401d13c004e0874ef70000d88014020840000c0803a27002cd8803a0800d130f2b14809801a6bc00fc08024f7013994807001f1c40102d8f8e801e608546df00006c825e6eaa20000829461000c60b1224005e08002692fb4e8800e08cd74500002c80a208e100b000028807c33e490008a0800bcb0032f4801208393e9000078800e07793c003c01d8cc002408000c7039fbc808a094d080114377de0001e080109d12f77c8010081aa53000294802025fbdc000c080070968e0c480180810bf500016c800608010b1002230807e0c702400160805461003678807a0867db1000124803068eab4008aaf38e00018,
  0x18488c001e08002091111d08024080074500b7e8800a0800eb75dafd4805c080015d06a634802829673c009830100c001008052a50038f4803e0555800088080009d029970810a1929dc001c368c040012b3c40000aea68fe400420800b93025da081cab601c403d808003d10bbb7480e8080033700564c8140525a84004608025730daa008024080b69f00061880200801d63006e98801e1eab1c00240ae47c000c08004070800595005105008e085440008408112690002e88024080376106dbf08018028ec0004277fde4000849317400700803bcb02f634800c08150b9002b2c8008080f265001d74807008207af000bc480020800af10a2a40801c08914ed0000a88030080004304acb8804e0800119d53d2c803e027f1000701eef70003e631874010e08029f3001ad884860807027000b8480ac809a3c00080805e210022cc81420b1ea0001208001c106e844801e,
  0x45f640012cf76b8002a08038d501c904804c08003598473bc800c07104c006e047f3800a00803cc70539e880a20305dc00729871e0005a1941fc04a608001cf1d54e080180895b4f0000d080460d9704001e0804f25001578800c08069c1002010804205b11c003c17bfec0086080245f0b1448801c0800d8d009870802a48390c00680801bbf043b4480b808f67c002a35683800561b97ac00340800137051c54801e080467b007c98802a05112c001e8c413800080800fa100c668803004da5800120801c330036dc8042080040739173080300802629020510801e9104d400ac03a7340036d0a4f001743c3138058e03c4a4011608183a1001220800c0803307058478806c4db1b0001e082ba410004c4802a6c9160004c152bc800060b7edc001831cac4001a1f1758006a080009703933c802c,
  0x871cc0054027ab40004087006100015c8006080166f01b2e880240800805011d00801808001c1080035b0099910038080020903322080700801e8901848080f808005d5012070811808002bd017520832c08005a70c7238817e30351c012c08000ef0e8c5c8006080142f049ea8802c08002c50256f0803c0803ebd0005d8800609c64400220c9c78001208006ad007cbc800661426800680800f5b30551881508f8ca8000a0c8ea4006094d64c000e188f480054d9b4900046175554003208028d5054b20801c37ca580030080082900793880661336d4004a17f2b8006c0807d59000790807005e1d0001808000ef080015d028f810020093940005208006fd194d8480ce03d60000d60802e2d004fbc82ea08008153be880847a0c11e350000048060087e5ad00008c800c08059ff0016c48010081e3530000fc80060467e800062c685c003c080333501334480f0417954002c,
  0x2fc08001c02ecb0001404e03800701253280216087751900002484da0fe178002a080011b103e54800c0c51cc000e0865400022679704004e08009350da52080c2080467f001024800a080076104405880061061ac0062080b01500054880480854577000118803005c4e8003c088ea57000110801e0806aa3000734803c0c02019000004801806014c0010d6e27c001a49dd980004080016f03e55080ec1ec488000408045c702af908002301ccc000c0259940034080038b01341c8056080041908005170076c10082081c24f001e3c826c023dd4053a080010708003fd015a710034082cf11000348802a06240c000608a65c100001880b611fe7c00160809517008c70801a147fa400407b6f0c003c081751300026480085b967c0018080aef5001c1c804c080022d3dbabc803608062830044a0805408b66800322f7ab4002e11e038001a,
  0x45e44027c0986b401685e8bcc001c08002dd0210248032034f0000460551640012080006b080015b089491001809bb2000380c0170004608003cb03816c80141e3b2400760801ec707a610801e080027708005e700ff9d00ea080035f05760080320a6abc011408008bd002d2c8162080151f00289081ec0800713023e28804c080003d08003fd0fdd41002a027a2c0002081f4ed0002d880a0080015d025e48809613aff4003c0800083080040f02afcd007e0800a850074b8803c08136430000f08084080003d15e058808a55bdec00f80fc694014a080a1001800b50f00006080009d03242c8010076fec003818004c0022d25790003082b99000320803533000ff48016080017f080019113776100f808016f700df90802851e3a000840927d770000488014080f2ed0002508058080001f080042d199801003e0805e7301abb4800a02eb90001880f0400020041f0000340802359014b988098,
  0x1f8880028080005327283881da080e4d30018e480920803fe901e500803008199ff0017608082080091d24594c819403e9d4004604789800d80807b35000228825ab786bc005a953170002a08918d30000f4809408005cf00a62c812c08059030007bc800201fb38000c080238f016d208010080b7d30012c0805443d6880032080110b1235ec80400802e57000a2c802a2d10e000140844b8001c080146b14e980800c06bf580002083240d00046c8052c7b6c0012808008db0389f0802a6ee5bc006c0801c8d008ffc805401c8d4009c0801bd703729480ae03d808013e08001c90094b4805808016bd00b7fc8050070bd4009a08392cb00010880860786dc00a008029ed00a404846a25b898000a08007c30071c480240991b6100002480300800f7f05645480087ae0f4000a0801ac9009b28800c08344a1000150800c08031f70018788008080e0450015f880961cc214009c,
  0x400f000a65456dc0020369b5c00b2080007108000e32fce21012e43cfb4003a08002f53628b0801e2d2cc4000e3905d8000a0ac5fc00962891b8008a2a2a6c0038081bd790001b4807c0831b8500090c81ca0817d730002f880043d19a0001e3c21cc0056d1535800400445f80096080d355000fcc80260808ddf001ac080240659f8016c0801df9032b20845208159c100016c80485f33cc008a058e880010080049d004c38801226a954000c0800d1307992c8014080b38100210480589294b4003808052db000bb4801008001f300db6c800e0513e8002a08003d1015f7c800a09e7f0005c74d0e8028c08000ef023c408036b1c86400028c023000300800449650c90800408fb597000018806606ae84001a126a8800161c9644003008008bd00245480860a4a465000010803c024758009a0800ce300a89c803e,
  0x8012df017a5480aa3402d0000ab0bcbc001e0ba8a0002c0802b3100cc588064080005979ec00800cb03e08001a080023b11f24c801e08004cf037f28802a0805fc50002b480b2047040006e0803e0f02a5e48012081259f000c408010528420006c080203301ca288146080032901657c81d80800199009c54800c15645c009e14d63800b2484104002a0804283015180804a08017410035ec81f0080690b000dd4821208061c70018388016080739f00023480120801d7b007e18802a093ec8b00000c813808283130005c480180801e0103b27480560803bff03b228806a27ccfc003208001af3c3d40c00a4a103c000208000bf052ca880d8081742f0000e8819e087936700007c81420800071148e1880420805eaf0004ec807a0800b2d09aac0806c413278001608114010000fc8012121128000801d528001e35fac4005e202350009608016cf006f2480ce080772d0014988036080009d02554c8066,
  0x800e09006bf4803c081caa50001d4800809e63c0064080015d119b7480267d82c8000a08005a703276c804413843c005a1129180070080a229000ac880685ac718004e104c0c000a08129d90006a880082d3fe8001808006fd2a4af8809a58b384004201d820028ab7ccf401da0802b55019238818c0802285136d8080d80800175362b30800408003012158c881140800c618f7d20802008011150192a0803401f188004e082c26f00078c8096080074f06fab0803e041bb4009c08aebc001c0806863001a64800c08057a90212dc800c11e1ac003c08014b134cd04802608000ef0122f0801201efec0006608620003c086419900003880d6c4562400b60801ca500cdf0811808003970a28a0802a4eef7c002a080408704b91880ae080b07b000a7480722729b8008a0db2f400b608013d50099f883e44cfaf000d2080206900a9f480222a6dc80042,
  0x8008ad00503480360800239021990802a08247ff00047480020af02cf000008800c0805341013220802202de94001e08060cd0020a0808c1080280052079e3c00a4020dd406340800dff0769ec80aa01baa0004213be2c002a08b08800b40ada20003a08008cb002e14802a2c4408001e0831e4002c08001f300e1748024076e94003a0eec38000c067c500014056c480028080094d6557e8804809d338001473fc0000ac08005d10cae488134054440000c08001e7042598803a0802b3d003564808028b734001e01a8d80030048a78003c08301370001608028080003b08000672055f1001ab4496c002808046090076a480720811cbd002c58804807db680036d7d02400900801537000c0c81b0080025f1662b484040806ac900095c814201ed20002a603c8400f808037010009ec80120813b2b0000f8802e06e9ac003c,
  0x80103f012f2480020426e8005801bac800320b9a340030365704008a282f4000362354fc0012080267b000730803608008510800955001f3500e21d2680000c081302b000c1880740802ac5048880808209f565900000c802008125d100071c807c16ec5400120800241080024b0082e1001208004270094d4800e086fe0002201b4ec002c02d50c0012ccaba0005e080223100fbac801a100000daf98d0801c031398004808009050316c8800c080398b0012f0804e080728f00666c803c08002f5080040f004ca500a808003c701418480066a9ce0025408000b302be5883d815d8c8002208022db00674480a4084974500013c801002bd1c00aa080733d0032a8800c08004630032f080b214cd24005abe297800a22cb6a4008c0801f97000dac80c60250f00004082e0bb000138801408001eb0ed34080240802f810099b880040804109021210806c05ae88006204f58c004c,
  0x80011502d0b48018083a135000054805008044bd005cb4801c02a21c007a0808f590008b0802e4c38e4005a302be000081c73b00240029c30029a08018c10216ec819e0ffe20028e080146f03b26480460825f1f00013880060b49e4003608003cb0078c0802a080134f003624802c03392c0028080042d12200480062c74c8002657436c002e317eb0000676d784005a0807c1b000e10801e0f227400260805441000ad88066b089ac007608011a70085508036289a9400380805eb700109c800619c408002e08129dd000a8c807a4144d800520802ee707755c804a080011500ce2080a00800c2500432080ea670b5402820e21b800081c422804d4080032b01805080ea0e11340048088069b00001c8036080279d0ea500801001a16000380805411026b10801215bf54000a0812f91000498800203a99400280805bfd0004ec800c,
  0x6ef678047e0806b5f00096c802004c4cc0010d698cc001e08005d51667a08036081188d0006fc80381937b400360800fad017d0880640807ca3003f90803215c4dc005a08740c3000088803c08016eb018280800408046270018a8801a080059f12d62480101721f40120080016f0834fc800c08006470155f4805a08013f30688f88026104c540064ae267c001a1000013938ab0805e05100c003c0800c1102205c80560804c2d000df0801001b030005a0e95d4003e080057703c8e0804e0381940004262e8400560816c910007d0801c080e681006bb88146080095f049204822005097c028e080010f01a7f083660dee1c00c0a42bcc001a08000c714d070800aa512fc005c08014d5001474803008e184004e0800277088288800c080033d00ca3080301c1170004208116ab000674803608007eb096580804656f274000e080bc77000698800c08006170289c0806a,
  0x80232f08764c800c0803ebf00c454800c080128f005d2c800c08007bb01357c801808004ff01a984805405f74c0030080048b004844801e4f4228001cd62330001406a268000c08002c50bc4d080fc3362c8000604a834013682cce0020c0253d800640c3cc0003c080055d386658803e080083300d904808808233ab0003fc802c1213c400a0083b6e90002648006aae21800681459a8003aacee3401e608001cd037f98825408004fd00b1208012b6659c000a0801871041e68807a0806b2d00043480540542ec008208000c5027618802c0820efd0000b080d808000fb01588080b420efd8003c0801915000a6080a687e2140030080dd530004d480f808003fb0500b480d217ec6000340eb338003808072e30002c88028080003508000bfb4f2b900429533f4008c3bd1f4000a08020c5005a48809002fcb8007e2e578c007421cf640066,
  0x5a889802c4080014b0f7080817021d3a000541196380046080fe950000e48008199204005ec9c96002400c792001e8748df0001808019790050e0801008078ad000600800e03193c00240588ec002848255c001e14031000389d06a00036080037304b5748046854808002a02702400da080205f0101e080220a3df9100000c8062088cc1b000028804e0803a270018a4815013339400221facb80036332e7401c80f3d8c00240e3d0c00384df83c005a40add000780800be107e04080186c8690007608cfc400440e374c00dc080003516973480480803e1d05fc64801e22618800d46a9490019649d4b401e008002392739cc800e0800199034ac8801e08034570017e4804008002330345cc8020080bb5b00035c81260804ed70296e080101411800090061b6000080802417004c308006,
  0x730e8000c09695000420800e7500152c80b270b37800207da118000a08000ef0d221c8030180000b8808cc81100800ffb00887c80520801843001410809e080149f2aa18481f68bda7800925a33340018082b289000854802e0808af10010f880060801aff048b4c801a41b4c8003c2c3da0004e0801bd900241c80220804451001c80800608036e3000c3c80060800c111338a880360802fc30223a480fe02510002500589e0019e0cd19401be080867d000388801c080416b005490803e06a00c004c067d04000806ba34000a08003f53a86d882524319dc004408792fd000064802a23e318006a08733ff00009c80a20b9820006642483c00261275c8000a08000490800095b4ae9d005403dd1c0074081057f0011e480120a10c0005a080013302b1548028084d1670000fc803e0b75c00030081058f0009e0800c29da88008453d34000dc,
  0x88d7330000648052081979b00010880560800ce302c62480f60802419036eb08006071b9c0036924e6800b23e7084015c080015b08001df049c1500020b50a8000c08001cd0c938080180800989cedef0803c08b52800ca080224f020e2c8068d325a40082350550023a86448c013e0a1580029429cec8001208112990013ec80980f0f1c002e7aad08000e0804c0700068c8012308108000a061e54000e1e5008003008017cb0198c880604c649800040800053080033d02d5d1002003fa90001e0805c0501307c802e4c2b880050080c4370068d8801834fef800900630f8005a59480c01a408091db00131c808e09f8d000c20427f4001ecec590004c08009d91ddbe880144a443000a20800fd1003394802e2afe70001808009490238e08042025dac01b008000591c20b482fa0800337211608800608001fd08006bb00d015004a,
  0x39314000a08000c108001670bb08100c008000bf080035903540100080816619000370810804efa00012540d8401ae30ca2000ba0800dd50f1d04801401bb7400fc049f8400360eb060003a195bc404d028e60400640800bf515dcd4803601c1e8005a080ceed00027c808402d1a400141b27f4001e0803cdd003cc880184e4c48005e780edc002a08077cf001f688002067f9400666812d8001808005c94a82f880160840d6b00003c812e0800209022190803408009ef0096a8805608018ad00b7d4801670ec300008082ece50004608048080a9eb00c310816e086228500023c815a081e31d0005408038080006d080010f0243b1047208000f1422de4800ed88e30003a080095900279c80080800c2f101924800a0809bb1000408800202eb1c0028080044514a294801808098cf00066c80da230a8000060a0b3400400800a3d015ccc8012080009d029e5080024a101c0030,
  0x80010f8e06a480067264f80024082a073000270806808531490001a080d205ee14001e083efc50001c0802e080006b08000710778d5001a08016c3002cb0801803d100001e08003c733b0848096080135d0064e8804e3b831c014808024b502324480e602b8e00036080a5c1001e4c805480c0ec0010025e3c001a136d48009a08009d907143c804405006c028808012973c3fd4800a0800083080017f073fc9001408017b3001bd0805208001150800161017e150128660664011812e2d4002a21e7d80002080088300345480160d0ba8005a0311c401401d177c01801eb8e400040e9f94008041ff8c004004b1bc0026a0a980021acf65340012143ec8005013d048006a6bd09c008a0800b570199e080480817cb300039080b008001cf09a150800a022d94001e08009a3006720800208028510332e4800c10fffc00c60444380012,
  0x8102bf000bd4804202ebb0003c3db1780088080032b00c198801408004cf49a9808012080d3eb0017e4808408008cbc0cac48136413598008c070b7001ae47d5c4026607e238002802896800f60ea3e4007a08009a3d43ea880ba2c2afc0028080038b00570c8042080bdef0005d0802408013bb069438801808086b3003a38801e0cbb140036044e500042080075516ca3480620dc41800e2081654700039c82b40802d43000514800c080057701271c801608000b308e608800804d798001c08444590000f080085800002c714fac01055e8a000a4080476f0004b8801608019fd0027248012082185700010880560215ec00065de5d0000a080018d01712480620850fbf000038802e0803db5023454800e0884ff5000040804608003d701e63c801408001eb1e52fc812601bdc00214080031d0180188114080001f67539082dc080022d02692880c00803ab7009bb8813e07f02c003c,
  0x80022d0182c0804c08728a100004880200804f7b0229e8801e08816c0064080035b0053ac802008b732f00005c805a0800869107350805a0800f4d003224808a0801d9f00b6a8811a08100fd00507481aecf88f800e408015670037508080bdadf0004808005bf093bc0802208dc3c0008023b3400288290a4001a082c4d300008880240808be10011e0801c1513f8002407f020001a0f48c40012087868002a080267b00368c81e608001c1013f88804608007270327e4800c081497b00135c80924efe600066a905740304075354009e083ea31000050800408f72df000018801808019a309adb8802c037f4000d8040f3000647492680014080ad530002608016dd64cc000e08a995b000068802204a3c4001e080bf9300193880f6080009532ca9c806208036cd000ab880064c1b1c000a080187d000c48801e0800869042ce4801e0801db7000db0801408086f5004978805a,
  0x99c9400121c47e8002810f818000808243b3000cf8820a079a240016080cb9f000318800e0450bc005a0db148007c080012502a000805a03bfdc00bc6719fc005a0801697002da0828c0800641143ad880ec080101f003970816c1c2fa800f250d95c0012080467f0115f080061b91f4007e769c58001c08328d5000090801202fae4003644f580002408000d306d3f8801208007e11f298480240a770c00420800b8d0037c880620802f110120dc800a080062f013f50812e0817e3700026c801c099948f00002481400800d3d005edc80040fc45c002a0800101010800801a04d29c00c00800cc70138ec80b240acb8014a0800737002bd480962342b800de9eea7c00840804bd9000cb483a85aae9c002a0e4cc0007408330e30000888004779c700008030d4000540808cf300e33880364bdc7c000c023b7c002a,
  0x885b94006208010871be1988018938198006608008690164e4805a08007f73855988040c3f468001425150000360c3f3c9000004801c18bd84000e08bcc00208080b5a3000630810a0808da7009d9481ae080049d0111c081bc081304b003348818208aab970000648052bd62a0003008000f1028140809008114d30007e080061b608400865bc9e8000604eaac00781aea14000a080040703cca8802073c7f8001e080236b1084cc805808001b1012174804408016cf038c74800a08009ef1631d08036bfaf3c0056a1d778009c0800a8b00d960803608029c300b29c80540806c91000efc857a0805083004b1881dc080045501a4a0800408017950013988096092f64002413473c00200800e170255148006080074f2464e8804005b818009c9a87e000360800151080051701c9150062080016f080023300c7110018080f24100044080180800b5701589080042b981800242157c0001a,
  0x2ef1c80204080792b001bb085460272fc011408053db009674800608000b511111080041f8918004e08001f700d5548048080727100141c80240802615002544801208007cf002eb0800611efbc0024092554900003c803c0800cbb02952c8002055a2000100809527003d80801a080384700b08c805e0800a750055b0804a080018d08001c101aaed00100802fab03fe4c802a4fd3280054025b600054150408003e08066e30128cc80160212d000560812f050004f4800c2e97bc003a08eac4d000018807a0800ce34bbdec808a080033b0065f0802a0cfb5c00ca0968ef3000018808c0806191018df08028080e6e3002100818603758400440800a6708785c837208cdc0f00003881cc3b8e30005c5266e80012036ea40034123eac00060800f29008520801e021f0c001edc3458003206494c00120800a3d4c06a0808e080e963000474801e0beb1800480fc2e8004e,
  0x1020b401c4080114702bbc480164e1aa00026081799b000e74808208006d90048308048081a10700018080121293b4002a086c0d100010880241ebdc00002080fdf30008fc801e0802c5700208080960b831c0070100002515b2d4800208042f100065080e253189400444f336c007c46587c0014080cd5700454480520801af30164a081520800f6b0d840c822e10f9a000fc99e2580076080227304d88c80187b0a44000ec35ad000040219d8002a080061f38c5bc800e0844ca100041883ea080017b115abc8108a65f1c000409552c0024081313900063c801801cf2c001808002b302217c804e08074e7000348802c080016705743080904ba25000226a983c0044080020b03d7fc801c098071900002480180815247000234802a67b558014a08002f539c0548012104670002a1084a400061a739000d201ca340020146c3c005a,
  0x41550006206590c014a08008f500c358825812e6c800f408002230161a0805a08028db03c804800205ed48002e080018500b1e4804801afdc00560801b050141d0802a065cfc009053ae9c0100080007f3904a481340808c0b0001dc8142080788b000690803c080314b0315d8800c01d3a0002608003d1080079f006dc5002208005b38385308038083693d0006e08018119ff00004d503d8002c080b477009730802e08030fb019134800674bc6800380800e170526e880d2080119b4e2b048108a97a1c00f4081257d0002c480c2080073702273883a20931940076084bef3000078801e06e9c400e6080065b0029e0803c0800089080018501c5e90004080e0b7000420801a0800565080079d0036ed00185d065c00641072d4019a02d7c000cc080543b01ae588010082eee50000a8800608003351b1584804e0800329073020807e13fa7c001830791400680801c09000dcc804208022db0165208226,
  0x80312d010ce0808c020e28008e08007bb005394801208009e38570b88074084cb7f0000e080364388ec00280c6d8c00320800e75005ec081ba01dba401a4080867500404481024efd8000082d8890001608004433439a480264919480046082727500021c808042d3c400881eab0c00260806ddb00353080300800f530013108124b2ec480132081e0a9000ef480020800011118000c2440805623002328805c01f640006008020c308da00805a08001f305efdc80060812b81000f40802e0263f4002a05d6f0002008169ff0001d0802816980000e408018c1000d6880b6085a1750000348030a09c0c00c6027a6001c2080132d00cb84800c080a64b000d048010055c74005028957c00400800dfd086c4c801a080b1b30003d0801009aef0009e0800469015cdc8006da9fc80034080004338f40080303a27e0000208de89300001480340804903000d448012,
  0x27f3c060e2fe8e0008808008834ffa7080061cfd1c004e0805a7f01870880020440bc002e08005db017868808c5322d000160ec4e400aa080233500b3f0805203eab4000ed262f00016049494007808001390800503016045001e08009c7002aa880140801ac907a530803608022e50019e480180c63c400de0877b49000028800c08024dd001100801e0d9874004c07a3ac003802fc5c004c063dbc00b60803bc301e12881560dacec0036081c529000ee080283896700002080091d0103c480dc6617dc012e2044b8001607f58401d608f139d000020831c023898008015ab680022353f94000683c26800020800f0b001e64800c080024b08003a9023ffd0060025cdc001808001eb17f21c808203b568007851fa08004223f8ec000c0ce70c0086040cf00064299b98006c0987300078,
  0x3694001f60800aab002cc480200ffc04004608001c121a0f8803c1dee9000060348840066080340f00c468804a02f384000408015bb002dfc80563104b000220806efb00294c80180800089080019904e51d007a08674dd000068828e080477d0146fc8336080051ba1ea00802a0dfe2c001c080545f01764c803c0cef04000808003fd1866bc801e02507000341001fb50039a8800c4e34b000e4b8a8f800a8080043fc4cba8804208001a3045d5c805a08002931756208018080188f016fb080060c2ea4001412152c005a0809517003428801202284c00709b50a400125adaa000320800eb7001a44804c080ea4d000e648006081189d0003d8806e0800a630160f4801008135af0007448048d8ff0c0050080546b00158c80647a23ec00020801ae30225a08010153d80001401d7b80004080a88f005df0806c34e16800240811cf500051080660800b9b7d2ddc8174,
  0x801e0b007f1880120800f5b0b039c801e0802e6f023ac880fa0803ae10143ac8026222818004c366f3000b091a5f000285a9ba0005c080146b01e4e880068bb29c00d2082023700008880361aa9f4001601f920000603134400620800c5f001b70803c08000c1057c28807001dbc80026020cd400d6112f8000c8080534b0211f0844e12f0b400180801df9061374804808001af023d0c80023811f0000c0800ed10369688022059c4c000c17163c006e080bdbb0008c0809a08005ad007d0480bc080501b02dc0482b80241b4002437aaa4003a42f1c80006085794005a0800419028bd8803e080a10f0008d48004080010712a70480082ae86c005a0396a0000a080099b001b9c804e0af7d0004a0803463037fac8058045edc0026080e2d90015e0801c3e8e78008c08189d7001730816e0800af317efb480a6023e380134,
  0x802e190011c480067456f8007808000430fe088800c080002b22b6c0803e08ed74f00004c80240800abd002a9480182353f4018408002411bb69481ce491a7800320f4dfc00062b3c48001e028a8c005482ddec005a0e7ca0005e0800e4b10b00c803e79f88800c608063c500d75c804c09ed8bb00000c80780800971391a4c8014d0043c006a080035504b438803c08005a7004ce0806e0801c73000cbc8078c1c834021408000a30d4cac812ece9ef00030080293f0debf0801e67d95c00100802f7d01655480061f0cc8001408003ad005ce0801008006d335bb00801408006ad00fc08806cbae60000d60336fc026412a2cc00b008074e100b41480180807a2d00e1948102080af33000e78802e09634c500000c800c809094000e885718002208001a34d0874802a080b80f00a5f081560514a4018c09fe1c0060641ed4000e080009d6a03708054,
  0xc9d704005c068d4c00fc080f2bd005e548040080183714b08c815e669f8000160e6d8400360800191266ef8800640c7ac00e408008cb02f304805403d80c02cc0841575000044800c080f4bd00215c80d60806ee900105080240800c5f08c028805a08000e5015504805008086c300bdc4811ab9f440015c0bdd5800280805fd50002588098087e46100006880aca1769001320806c9b000474800c04722c0020d3b1e40018437104005a080149f015f10803c5b0e6800a603279c0078080c27b002e7482d68443b00156080023b03f7bc80020803c4f007a0080400800fb5141d80805606ebc4003a0800d3f001f2081e808014b1000af080a00801ebb00a230801808026830877e0800815cf50001e1d39740084080024102262480b22e8b8801b80800329052a788016401c7c00380800679005fb4803018ea7400cc0805d1900235482c208003350059a08006,
  0x1c83a800540804b13000cf080022925d4004e085a26f000070805408000d359816880060801381005804802a0801ce1067ef88034038a60004e0800c250f3c3c800e080026508002e3030209001c0801f01000f90803e4a65fc0010080011b8317ec8008080ca9f00095c80060aa556d000008804003ade800d45b6c10001208006a300a82c848403a794001206d200001e0e7114001a035450004819eb000046081bacf0000b4802a0800059221ca08032080112d0cee5480520825f6d000b58833e702ba40030080403f00059c8030625b7400040388bc00181b06b4008408036b903be5c803e08112270002208010080295d0a1a008048100003b7361d0800c03fd3800440801d7b0007d081624028bc00b408011c30869a4801c5d83dc002a080061f59e338803814fed80030080729b00047880544ee720006a080073715558c801e0821265000e708110081c4390001908082,
  0x2647c008ed54710013a080a74d00018480e20801645001d88817a0808c6f006d4480e0080387d0009f480b449e22c00640804c15000ad4808a08001bb06a680803601d16c00920804d5100163080940fee680014080095f2185608132080014b00c2cc80720803023000d788064c3def001b81417600016020f1c00540863f9b000234802c2d818c00dc0880d0b000024805408018071b23ac8002ceffb0006008002b30468708078080f60d0008208208970ef000c2acfce40006080032b0321408054d283480024267cd0001206d37c005495d004001e0a871800580776280012061554003c080283d074d548002080055700eb78800408013f909a530808aae46440048080036d148c5c8042080375d02a82880620878a3d0000ac83a6033fa800484bc61800540800a9702fe80800232a60400820814c23000168803c2a4e000414,
  0x825b470002bc807608011474185f08078080c59b002220802008007f7423560805a04e9bc0004080022d01bf3c805a942b7000f6080006bab97bc830208001b70db4c08012080008908000e30693dd00540ba1fc004826d344007e06fce800540821b450004c08004b03b6800180807e790012a8800c229d70001e0800aa900ae848096603408005408001eb2552a0800e030b8c000c1ae2a400284a73b40036be09500104bc9408004c081743700039082cc08001e70e9a9880cc080170f000f20803c08066cd0010e8804c08000290c6cf0801808045a3008fa08036080089f143ff4802c2f08f4002a080111501f26880460802d1d0017c481160803be10691d0801c080049d159ac88156518604005c11a35c00ee0823c5f000198801476cd90004e032adc003a03222001040a1f1b700000880f408001395952308008080df2b0003208004b1c378005408093e5011c708032,
  0x2902a8000a0802a8b01fe84802c03d09c005a192b780024081da05000b608010081b66d0003c0804408001150800185025b890010027c480042080019905a654800218d7f00066059f140144080434f04471c819008008590090b4810a0873fab000038800a0800737046f5c80540800833d93ecc80921688c802ce080880300060c803009196fb00003c8036081fa870000c0804e080052f0f1b5480a8080003d3ae86480bc0d880c002e0800dcd1ca100801e080207700a5cc81520810f750021e0800c08003a9003e38804295bfdc001e08013d9040df8800a08088910005dc80180821277000114803009e9d6100000c800608031ff01a71880680800cbb02333880826f90fc001a0a59f0700001080c4080055d016b188032080037798f014802407970c00c0081f5cd000fec805a0800ffd00315883fa154014001e0800a3d0137b880e4080044900d230800c08000e502c0888048040878000209a00c00225531400002,
  0x8009e30d8438816e080032b00564c801a0803acd002fa8804808000830224688012080048b753ba4801803ddbc008a0c197000240505b8001608094e7000ec4837e029be000621c94d4000c7dfb640096080b7d30018c8807c1b73e002120805aa900ab94804808013ed0020e4801806064c00306b3f5c004608017cb0f8370802608ee24f000014800c044ca4000c08611810000d4800608000c108002cf0d4a59000a080a44d0032dc800c08000971e21cc80480803eff010044800e08007cd055d50801e080075704076c8016a8865800780800ceb0e17f8815603786c014a080a577002208808a33408c0098081f55b000b4480529d4eb00150757830037a08a0de100006480460d22d00044c82688002801c9c8000e082f47f000a84802a,
]

theorem S0 : RSFrame.seg 52999765000000 52999765997296 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414014114414105505015554505155511515555544155155155454545545554145545155555145145155551155155555445545515545155555555555555545545105155555555555545155555555154545555555555555155155545545155555155555555545155151544155155545545555545555555555555555154555155545055555545545555154555555145555145155545155555145555555555555515155555555545555555555155555545555545555155555555545545555545545555155555545555555555555555555545555555555155555555555155555155555555145555555555555555555545145555555555555545545555555555555155555555545555555155155555555555555555555545555545555555555555545555545555555555555555555555155155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999764991808 0x0 D0 8078 = true := by decide +kernel

theorem F : RSFrame.finOK 52999765000000 52999766000000 52999765997296 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414014114414105505015554505155511515555544155155155454545545554145545155555145145155551155155555445545515545155555555555555545545105155555555555545155555555154545555555555555155155545545155555155555555545155151544155155545545555545555555555555555154555155545055555545545555154555555145555145155545155555145555555555555515155555555545555555555155555545555545555155555555545545555545545555155555545555555555555555555545555555555155555555555155555155555555145555555555555555555545145555555555555545545555555555555155555555545555555155155555555555555555555545555545555555555555545555545555555555555555555555155155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999765 * 1000000 ≤ n → n < 52999766 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999765000000 52999764991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999765 <= b) (hhi : b < 52999766) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999765 52999766 RSData.cov b hb hlo hhi
