-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065070
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:42.243855+00:00
-- url     : https://prove2.me/submissions/13c67578-b457-451a-8689-7e6272f268f6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065070. Every even n in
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
  0x6b894000c69ebf4004e2428f0000c080135d0871488006080325900d214802208035bd01f128802c095047f00001080be0805dc700294c8002080006708003ad0229710012080199900308c8016080022d396660800208eeea700001c800a488418002608001f7013664802a08c458049e1797bc003a08001cf44a5b884f80800df300dc988012080467b039a74805608807a90000688016a3992c0014041884000a080001308005a71afe5100120801b5900084c805c0313e4003022439c004207bad0001e08040df004c84803a3f3420002408009a300505880900801391000e288008080a0c90001b88012026a1400187948c40034119c9400360804465001440805c0e616800780801777081bc8800a6d9c14002a0800557003c908008080004f092fe08034080005931cde880260ae31c001c0806b7501ac94802c9685f4009408015bb012b4c8014081fba700067c801c96bf94162e,
  0x8004930058a480a20801f99005fd0809e033e54021a038f40000e158b9c0136019c9800ba083ace500003c80d2080332b0005a0804407f0d8002808047bf004578801a0e07740022080083f024a50800e024974004e08000830ff208810c080574d001980819e080207d008ab4823c08059ed00378480300b03540096080924100764080884f02300122080061700c9c4818c14a52400240800fd900346c8018080153700271c801204ae28001c0801c27000f008012080002b0d4ba4800e0800293007fc080120805b79000e24801c14d02401aa0801c0901ddf080080800eb108210080060388e4006480f58c000e05c59000460316a4002ad05210001407fac8001c0460b0001408000970b6518801c0a6950002c08018b31a177880220801f6700081c84989b5b6c03ba080050b00acb0800c08008510029b8803608023510056ac804208024f70053e88002,
  0x10000177bff5c800a0801bf7000870803202a83c0034080f5fb000e1c809e0802735007418802208006f7ba287480242ca8940030080025108007db008fdd003c1f121400981977ec00a21ce0b002fad1dd4c00f60800347211b50814807740001c4030188000a023c1c00620800b6f1acae0806a3f6d8c008a0a63f80030080046910ed988054080f01f000510801e08017d50085a4801e0290e8007e485f9400140800949da602480540866a810000948036180a00009c03cd28010052942800f80824dcd0010e8803c08007090810a08010080a49b0006c08068080025f33dfd080100800683002f10803008051710016b0806208033c10094fc80720800a5711ef58804c08008bd80b29081160808851002e6480ae058808033c080118d001450824c0805d0500ef98801e0804e670006ac802208b812700001880063683c4006810a9cc001608000893596d080060626c40048,
  0x80008b08000ad1d5a8100880800a7b05af308068275960006a08001b102d1bc81ee08008e1001ab080c4399be800140316400022080078b00725480b40d46c400cc081249100384c84da08004fd00b1d880c80af820b00000880640226b00008080051546826080de08108170005ec800601ea78000c0802dd300c100801608c880f000024806c02fd24002a0960d8000e08015bb008a4c807805248c002a095c68004608000b508001c90c669d00620805e850008f8800680ef6400120800dff1776e8801c0804ffd0004b080148fcde8001808004b10087f8801053bc68000e08001f30375d48012818d88019030c5b800ba0e4b7c01a019d97400a60802597016d2884d60803cb5001d8c81604c98fc0008028bec001008007450f372c80680267ec003c08f2ecf000034800609e8f8d0000088072030cac00101d274c00449a9f9c005208003a1093d98801a,
  0x8005bf00f1bc800e08000715de8a8816c0c2b20018c05212803440810c79000100826a21a58c007020dd2c007e0564f000867347640012080016f0390e0801208003291ce6ac800417e1dc007e080015d0540d8805a08085cd004d9480140801cf90c317c80049da1540062045370007e0bc654002a08002f5005f008058968c70005c08043270016a880fc08037f30099a080640803bb704c09880080800bfb02fa5880521790c40008326464007c01e4d4000608000250800463060db1034858bd8002fa080b569000b64809e08001070988f0805a080430f01f414803a0800c0b010db8800622e474008a786168000208079d50017e4800a089a8cd00003080320801cb5001a9c8024119b1c008a08003fd003fb0803601c24c0084080684001c080122900f75c80bc080314301f9b480160803bd10004e0801408007bb0055d8804e0801a2d000c44801808152f30000ec8036,
  0x5e27800243f2b800072056544001e0800071228660810e0800abd001674808c08059990002d4801014b5240006036c0000140800dc90cfae88006bf6bac004e05f6f002d008002a108002c5007f110112082864900011480263e53a000042a7f68009c1649a00086185d8c007c315b34048e095440000a53850c007e08003f50456f08014080063d016738800a080021d024cfc80500800d8100bcfc801e08001a301119880220801a6900c99c8042080064701f950800e0ddce4000a100002594eea0801208003b9003eac805608069d300043080a2080274d002fe480640af35c03b0080425b000d9c801002ca9c004e0800269066948802053e238004e08003b302ec6480160801b7f001c208026082141f0004dc800c080156712a37c800c08086a700022c805218078000800806085011380807008004930086a0805a080480b01c9ec803208001910ae02880a80803cbf0497188052,
  0x8009a302a984806601a868004e0800277346d94800c08000e3080042d012f9d001e939dc8001a1000047db09ac8004080051b00fda48014c515bc0036084931f0000688048094d53f0000288046088f67500012c80443450ac00722862d004f8bc7b8003120a1f2c001c8b34640006247cf80024147f30000c080010fd93548800c08002a10355e0801e0dc6d40024080d20d000ce48030d0c7dc005a586608000e1c2a04007808051b9000be480e20385980054080028701ee70800c08002930628c8806e0ac8d4000a225738000e082577d00007c80660433a00126156dcc009c02ab840390080551b002554801603c210000e020114003c080016103a41480880802da1004884803c392e8c02cc0800119078ba4806c0c656c00d2075f20001605d2dc00721861b0006808086210028c0805e08012cd0f2ff4801e,
  0x8cf51b000038801c08000e908001670303c1000608002e30104ac8036031bd8004e0d0e6c00021193780030048968000c5629f00006a2511c000a080060d010e90802a080a35100855c802a08297370002b8803828995800361383ac001608005510e44e080c6082baf30000fc816a08253f3000080800608bb8c00340847425000054802a08017bf00b9b8805a0803ff102ea3480182018dc00e00805bfd0007ac8012109870001c019ae80066b016fc006608025cd00bfa08038080336705e250804c08029a70006a8817a09b056300000c84ca0e7a1000103f927000240802e19003d68800e1b5d4400061dd800004e181ea400049094d4000c7c8e9400fe080127d03c47880ca1b015c008605f0f8008808001670245b880aa02f65c0028084baab0000b4800803259c000c0800455033914801e08001853227b0802ac9a18400dc,
  0x897c0f00007081aa08138950001b480540800265c7e47c802e0800449b292a8805021bfa8006611c63c002a415ef800b2093846f00003c8066d6153800141e7180001208003b3004b6480b4080be07000e9c8076082452f0001c8800608046450028ec80426940380032080cabb0002e4810608001b700a998855208030e5001e9c80605715fc00320826ccf000140809a080017f20cc1c80362524e000145b8c0800104bfcd8001a0802c6900058c8036370048007608005d1006894801208001d3028938804a08027b90b090c80c60800427b5d198801c0804223007e90813e70de4400660809c4d000528802c08000170c9a7080a008f359b000030800eb461fc000408002e706ba548026080032bb5e500801873e53000183488e0004208054a90064e4803c080142f006764803c08010b103533c803608bb663000040801808000970800107062f5100420800bf50059e4805408081a700037c821a3d707004dc,
  0x8130e1003c04808a080a88f00b240806408000e901012881140801741007ef08024087d213000138801808000ef1d1468809801bc3802142b1e8000e60803c6b00073c802a080078d001de0808208002a18ac9b480ae0800ac1002400803e09abdc001e1120d8005801a2c800960800e09116ed48066d4ce2001ac01e86802520ae944000c0800407216f64801c080008b080021d0bd9b500020800751002ef080220802be700234c80060800043080035b13980140247c1a7800484562880098080716301a85882c23821c400aa082e3490000a080540a194ab00000880462d1f1400305fbf8c009e1e8c50004802d440004e08002cf71c0b48004080026901fcec80549a220400c2c0e710016e08010030fcde4843804124c002808023bf02f6f4800c1fbc24000c084a7530001148026986cc8001c080022d006d20804208177d300042c80720825e53000288809605e7ac000e,
  0x43aaf800400802849004f68805a0801369004eb480384dd3d4007c08a1bc00ce080005936e0208180061420012a0632c4003e08561f100029080460847c870002648414c6ae3c0066837b1000027b6d6400821507f80014080143300ba2080120808a5f000d84801e01dec00046338d6c00440822f8700013c8048bc580400281e2b5c006e020210010622049401740800a1327263480420800133d43118802a080c6130010bc81560789a8000e03a1fc003c08004d501ad4480f60819ee50014488060024158000c0546200012039e5400360802b9900ba70806c0800ae70978e8812a031c2c037418e45c000a08c2680050038ed8001c08000e501be108024080016108001cd0170b9003208047ed00194c8016549138004e0809df100602480203d9d5c003008007d31397cc809c0823135000ea48076080042d5f87888002,
  0x803491021d388044080075700c350807822d8000190080049d04d76083ea0809af700771c80ce3ddd5000ac0800035080004705935900c20803c110003f4809a1000107d2bee080f203f37c00487055cc000a08027a7007d58803c1df2200038bdac100018080017b0293c081140806e290003388070080c7c10027d8804a02a86c003a038370007829814000067230b4000c029bbc001e08023a703c5a08116a177c40126110858012c0eb2b0031808022b70539e080ea0c6164005e08570230001b080383457a000361951c4006a80d1200060326a60001808002f5528f90803c08181d50005588018080016708cb388044336d00005203c4a400620b86280064080009d046b90804e08a167d000024800c10980c00720c7ea800060fce040018038604001208030d7048a98803008008530045d880480813c010012a88008,
  0x81a701000178803c0802a97006740817a42e6b400880800061394f44803e59aec0000a080042d050d0c8044080348b007714809a0800dd3028830821e5f381c00d0082f4dd00006c80bc08011ab006e8c80400807ed300a7348260080033700529c804c0af3ec00de081959d0003488084081d9ff0003008006023f0400024f33f000040830f83000198803208021e50049e480600224fc0012252d60002e080e567000dec802408008bd01f2848062080013d0122d8802409ba82f00001080223b2c14001e08001af080076d00e8510036080124700278481b80800fef0274dc80601d8fac04f8081b29500008c8306080d06f000c2880d2cbffb40042080076100a87080180800d0f00ba80802236411c000e0835c1d0001a0802e08008210083dc8024a6a334001e11ba40001e2f712c001816896c000611ed5800300cc6a8000c04b750002c08016d30474b8802808dc5bf0000188018,
  0x80077300cf6c805c080305b00a0f4801008092ad0041f48054080badd00aee4800208005030047d8801c0acaa0003c080b1d3006a38806e080741b00ebfc8192328918006408000f102e02080721fe2dc0018102aa40002127d68007c0800943144ed0801a08cfac700002c81e40800bb933f174802008003ad007ef48064080009708001af04617d008608001bb012b0083940800abd008ef8809e59cb64000c23f7bc009a083dbcd000150801208017a509f21c80240ac5f9f00000c80362fce3800320293bc0190080a4ad00066c81f20780f0001408019cf00296880286b965800140392b000124de12c00340801d1b00c1d480200668d4001682f09800267b157c006406f15c005c36ea7c010808217ab0009dc82d40800c2f002664802a0803b03001ce0801a0d096c003a08007d3007818800208001753f0b9c800401eda4000608012bf00a6e080c608695f300005480ce,
  0x807aed0121b480b802264400360800b6f0cccd880565822a4002208048790335588402080064d8d2fc481fa049900008a08001330f3ba480300804f7b00035c801208049730159e8800a080306703dc14802002eb440082080325d010ef0816808063b3013740800c0310c800320819d65000434802a2c40100036086ec7d00003480042eadfc001e0816e050000c0801a02195c0028086bec01ee080164f0224e081b0820c00004208003010072c48034080078b9d3d7c80300a9a4c003608097b700be9880500800a39baa44880fa054504002608004cf3c38d8833c7959500058080017f31d7c080180806f1f0085b080020c220c00c608011a707a680804c080008908000ef1ca9b9000c08010390dd8b0803007089000204fa6f0001c08001370717488024d16bb00092080a3b700e72c80dc0800071251c6480aa0804c9900de80817a01e614035408247ff0006a480522168400012,
  0x8010c1000d5c802a29eae8007a1f775c01c60800481005bc8803c080ace7000450802c084a77f0000988142378fcc03d208014590d70708002084d1370001fc80040804de1029ae48042080135d002a60801a042eb4009608034c900d480800c06c32800640853200042051ad40048080015d15f57c803e0806dc1000ef0801006639000ba0802c8100a95c8062080050b028ce880f60464a40088124fd402d8082282f0009648076c8c76000140803eb9001a18803a8a28a4001847973c00620800a9302a2b083ae080188f0048dc8166080051b005f2880301cc038013212beec001a0801147013b508018489dc0003c0804d590009f8801c01d250001e080010f143c948032034ff000a0080047f013590803008009e303a2f0804a082a0d30004b4807c1cd8a40038080601100898c822207297000642cb84800440515c0004c08010bb01abc88032,
  0x8003291afd9c804e0803bc3004e1880980801a05001ec8803a08000e301fee4804208006fb034ec0801808002e7083cd0803e080161b002a94803a37ab20007e0801c9902c70c806208007e10048a0800608004cd115fb48034080045d003c3c8044b17ce40006080074f0050a881080c635801c8080327b000c3880580800b1b002b38802408238090000c0800604641c0008085ab3500005c8016a2e11800b4362cd000fe2ed32400d208329870004f080181123400076185664002a824d00006c08000a71a7228815c439410010a2b0bdc02d017f35c00f602fb700004080085906f0d88006969ccc0054080040901545c8074478eac00360803c350266c080120801d6900ea0480103477e4003225b8a8002808019b50021a880480800971026a4880302edb6800369c51fc00aa04acf8001c0800b51001860801e058fd4005aab2d90005a,
  0x1b9c5c00181cb1ac005e080094f0019b080240c274800181c6c380038032d280010081a38005a78be1400fc08003b3011d9c80a24a2e4800bc09302000fa0801a69059c94805615cf80002408005290040e8807c08008e104a1c0802c080be8b0033c8801c04e930008a087a5550000e48038084eb7100014c827008059db0003a480a6080023901bc0080789180f00012080751f000f6c801e5d4590002608010250e4fac800cd60ce4004e080004908000ef1e20310028080258105226080aa080142f012304823a08005ad00f84881480800e7500faf8802408001b70231c0801208013eb0033b4803e3f4720004088afa0015805417000ca087bdb500002480500805a9500032c801844748400100c46ec003608046d3019200804a08023f9039c1c807e3e10b0006615ffa402f20802a6d03294081f41ba258001ed80e2c003c0f11740010,
  0x800089066db080120800e7105e3bc80aa080aa390001b88070080b43d0020e8801208007eb01c6ec802008020b900555480a084defc01a6080059f02025880180803001001378800c43706004148e6828017a080063d018584806008002099efadc801e69d658004c08002ef027a50801e08002e3019a7c80301af0c40066515448001226a15c001a489a300028083b5b1000120803eb9210c0012080aaab001f00800a08001c9080050b018dd5003840396c0028080157f12b25c8018a1fb8c00180800de7033444804e100003d4715d0808a02ec44002a16f2d8004a09081bd00002c82160801ab1007da8814408009e359708080420800e950103b48040097309900000c802a097488003206d36400422141c0007c084eac7000048802c2b93d0007e07b68c005808008f5001ac48096081afbf0000a8804408021730009b083540861fa9000068801c0de3f000542966580146,
  0x41f2140008080427300c92c80343c26dc00782d426c015e080005908002b3043de101ec08010213b7c68800a08004cd385d648006080085d5edd78800e25672400fa0802813001368815804a81802e80aa7603000008822e0867040004080082100660c80360804e190004f880020800f4f00b1bc801e40977800960a2f440028080016f06b9f4802a28a8f8003008001af09fdf88048036a68001a3725d4002801ab8c006e39f668027c0800061179a70812c01cbf800420f6bbc001c08000d307131c803e0ff460003a7f818c002a3c8fe800ae08045f503659480a8080ca73004f2c80207edfb400401abe84027c086616d000174813408663b300004480e80b7d1400080e597c002ec84ed0000c0800359005f2880f2080356500604480845e0e2c002eb350b000140800f4313fa38800a082b9250003fc804808002dd019674805a,
  0x8002a1bd4854801e08002f501399880360b3334006808020b10012bc8034068f4c002a0d41000014996b18008e421284005a08000972c4b28801877ed28000c0801b2f022740802a02de0400260800277083ea0804809107000161da84c003049d4cc006208004bd0add40801c08005e7002ad8806e0802d4300217c800a0803b7b019a5880060800d3d0b022c80308ac7ec00060238e0007442348800720800e09001924806a080011b0156008272082407f0002e48034080403f004644801208379570000f0803c0800823004d588030080035b080044f009a99001a098068f00001c802809cb48700000c82241e419c03f403b3ac00b408003cb49ddb4801a080023b00d318800a1413240012228f90001e6ac8b4005009f70c000c3fc26c001208f033500003880aebee92c00245dd544000c01e3ac003a04d7a8006e0830b170001648004,
  0xbf30d0000e35a7e400060807a650176688006080014b080016f023f3d000a0800049950e9880140800b7b39d3c080b406e1b8001c0800de72a10e0800201dd9400160323d0000651a314001e0229c800ec08001bb01a5f080944605180152080062f00e1dc806c080457704a1d480e808001010131dc83ba130ae8012008000670721088132081b22d00084c8020080458f0015a480580800139080024b01509d0042080a1050004508026080c82700185c807891dd34003001c994003a080007f02664080480800a8106bc10801ec7eda4000e8e3768001847bd9801263f923c000c171d640054080026908002a5005d6500280800a7b0488ac8002080010108001e700e58900120276a4004208000e30116e08090027a0000660f7184000408004fd01d55c800e08079670195b080f036ab10005aa5cf6400060801f49003470827c080041b00dc7885e808053e90212d880289dbfa80012,
  0x81309f0009a881201629780032083790d0000ac80066c60f80042080051107855480180807393008a04801e3a28680010084f5a30000a8800e3d85e4001e06fd7000de30550c01ea0a8fc0000c08001333327d880240274e000740ea1b8003c01c000003a0808db500683480382ebd34014e05dd8004400800065733c0081b608004eb9528ac8006080364f01107880180b2bf800160801d7103f87c80e008c914300005c8010047e8c001e067c500068084d6a10000408004081d63f00040880060dd0c400cc08dd8cd00002480420800161080025700a771000673c83c008a08025d901e090805605aae4001e080017500ba2880280813d93002598807e29db6401340800cbb00230c80b80800655002d9c81b808009a314d6048196080489b00400880fc1ec3f003b00803805004af0800401c9c800020289c4000a041370004a0804b3b000cec8046,
  0x2fa2400c80820d71000bfc801208001af080061100a6d100462d659400c808002e7011c0c810e080531d006f38800c080008303a64080a6080040901d04c81c40832a5300004c847e020d90008a05ff64002608003d102ced080721c66940082083921700004880b668023400b40802bf9002d4c806023de6c003a0806c5f00e5e0800c08007270494588020080155f0011c8807001f4880036081c8af00009c801a03b638003c081451f0007108042080076d003034803408018d1098f6480b6080ed5900029880300eb9a800100921eef000018803608008210095dc811628000053c9be080780800a850020308048303ca00010025140001a04e6bc00d23ea4d800ee0801c5511c6f480c608042c501a400801e0893ec500003c826a08a77b9000030840a0c6f7c007e3e98a000100801bd7026f408060033900001e0257c40008068234002e4491a8006e4fd81c000a,
  0x8ac3d5000018802a8de93400a4261ea400ae080efc3004d50833a10000ad07d994805a0809a9100ab78800208002a10265fc808a07e0b00054080429d040598813c022f50037a0801f3900109480360e6a10002a0800f6b649d54805a730c1800240800e713c5aa08034065988000c0dcb6000364510a4002a976da0000e05e784000608088eb0020a880662b8034002808115e7003a74801a0800f7f00b8e8806008024410028e8801c080007f10083080120801d870029f4804851eed4006627d2f0018c0800025080010f092a1901b8168d480034081ac1d00018080325759bc00a80800ae56ad36c828c3391bc01e6080022d0ffd0880e60806751000b5c8046081750000e22ebb4005208000a30800371016d110014080025714aba8803002bd38002408002ab014800801008936fb0000608080080388f003e208058080062f3f90308014080159b0032c8801208009a9009d9c8010,
  0x819dff0001bc8014af7ce40018080393d0117ac805208468d300010880060488dc004429b21c001e0b520800520a89e4000e08007bb0066888010059ad8000801f7780144982a9000d00800035080004f690871021c0802c6900ee988036036abc000e08000b5030af0802a0801669277dec800c15d06c001262f5c0004008040df000fc08044084fd470000e880ac850320004e05943c001e0804327033c1880081cde28021c0800c91048bc081bc08007090044a882f8080004f0800713032e69001801b8b8004a0811545003a4c800c9a19bc00280800133014e8c800809395c004808015671f9d44801203bc080106080072747e0a48096080102b195210806001f9500014080055d31dff880701d35980050080a58b001d9880420801b2300725c8036324478001c080949f0001e0802a08000710d8e7c8042111078000c11f490006e210b240016,
  0x804f9101e54c80020800a99004138800431c830002a08005170038048018080030101056c801808069b5000a74800c080cf07000384801208004810581a0802c0896149000088806c020d500022080a279000c9c8006a1aae00066055c8c004208009fd00ce7080c8060e80003408080e100043880260803103000f4c800a04ea680056080545f02018c822c0211ec033e08017a5050cf8836a080008b01a40c80240814e8700021c801e084f7dd0001e080440814c110000f880183419680042080121f0ee27480100f45fc004a0800d4f075290807e030604002802bd34003811362c0034182bd4004e041910007a35fe0c0006348790001898c200004eada23c00160b2038001a08002f50052ac800a15ff300024047b3800061a25fc00bc0c65e4002a085bc5d000190803001fed0003c043018023e080321501a4548204,
  0x43804001e0fb5a000900800d8507c640805e08010250051e48044080177701efdc803608216ef0000d0806008001c100acd0802208004c7ba3594856037ec04012640900001fe0800d0f07bba4800a08053630009908014081d02f000958804c08005990028508002c9a1ec001039f8c4002a080363105c7d8809808cf48003001bff80016080042557630c8060080384b000b4c802a0800a39008fe8801208002570097ec800217da40000a01a07c001e0800eb90013b080688cdb200028080202d021db080301e669000089dd1e0002808001a300af508048021f0000140438b802ee08063ef0005e4851c0832db500026c80180804f2d007f248042080d83700073080780f082000e4085423500003880340800065038130809608045ad002cc48012d7af60007a246f94001c080022d006ec4803608ba90b000018800c195d500038080518903548080280803d1f0020d0802a,
  0x850a3100008c8022028cb0000e080149f00120480060821b4b000e48803014d05800060ac6e400160807e01002fd0806c0c9ac8000221ce24002a6592a000100aa4000068082b987000110801008340e7000510803202b7a4011408037610039ec80e2080015b0263408002094004004e08044f9047ea080040800b890dc1288056080259d001aa480de0cad90000c7acca8001e08052ff00034480300d3b2c001249d518004608171e5001554816208000c1052638839c0814f470019b0838a08007731602e4807e050640003e080013d0aba64807e080100323fd088006080017b6443a4802e08002876ead20800e223b1c001e01f088003a086529f00009c800c080071f11739c805408abdc7000024800e080232f0cdad8806c0cbb60000a33b79c00020802d4d000f588078052e08004c080139103ef40805c080281f004a38800c0803a3101a230800a65775c0020,
  0x802e0702001c827ebcf6f800cca44d1000120802dc7000b2c803a1664e8000c080118d006540802a6d092c00840810e89000114803c08c8263000024800808002230275e4800a3f904800a202fa9c0014080064900310c803c0802db3005a74804c023ab400080800b990ed254800c0800f5300105480368cb91800d60806dcf01c91481fa0802c35016c18861e121f2400280801c8b000a8c803e080236b000bb08046085a7ff00009c800c055f74001a080f1ed001fb8806c02b76000700caf8000320800d3f1baa44801c080644f000894800c080059f03ff848018080025101392c803c1f6f2c0012080010f08004eb0315010078080364d000bd08002029e84007208003d7005f68802219d6640056024d78004608031d500960c80920800e350027c880a00801fe1003fd880060812eed0003fc805c027af401064daca8022e1302e403120800bdd0084d882a0b44a880032,
  0xb54ff4002a08000e5018ee8801e0802ae30007bc8068080061f0ae1cc806c07dd7c00644b960c0012081ac0b0019c880540906300074071098005e03cda40006080085300fd208012057bdc000c08000c1019f14805a08015cd002850810e13b12c00ea0801a2109bb80800eb5c9c400060816735001c58806a33093c003c0804a6b037c44804e55b6f0005c0f24b8001206a87c02800801159003c9c846207deb0001e08131b300102c803608016af00a368801aa965dc0076080047f012438801a0ce56c003c01f20400600805c7500026c803408019fd007524801a08358910004008060269540012c0834b910004b8806c392d10003c080409101faf8801e0801c331d2fe480340354cc0006c49c08002a2e995c0024080385303aa1c802a35b12800e408028490e445080487d7120003e08022a30a8dc4827c08079910087ac8214,
  0x80035f016eac805a0a2bf0006c888998003a08008db0cbb44809808b1851000014801e080007108000fb03d0b90324080dac30048b0857659c83400c0080052700a42c80283989f40032080411102c2d0800a14529c001808043570468cc802a4c0e78001e08002f512663c808a1eb868000c3f921000780800b6f0a5960806808000c1039f70803008001370f61908016080e1970012e4807208809bd000120800c4a2d88001808001a502dd38801a1c8d24000c08484c900019480100ab264001e08004d5036ff0802008012290f3070800408604810000a8809608008bf0a53e4808008003f10252448076083a1b10000f0809605670c003e05a6e802a008009a902c61882700925480054292ee0004c0803fbf0003d880f608002f99c8cdc80d20800f6b2e54688018ac52e800ea48d434004408005570aeb3c802208be6cd00001880741ba6c0000a080010d020f1cc04a08019ed00cba8805e,
  0x80184d0040e080025fb22c0028080139109855c80560800b8d2a81e0802810c4d00036080031300a7ac804203eb20003c08004cd01c18880180806f170003188050080017f036a48807c5bbae00056080444b00cac4801c080458f00b6dc8012125ef800200800935006d28800c0820e33000080801e0804d0f000754802e019de800ae7514f4000e0812c2f004490804683451c0024085c7c700009c804e080020b01d40080028d754c020808804cd000024819e08083510015f0827208001a3080037701874d036a0800e6b4fd268801408101f9005810800a080236b0f15b480e02e3c3c001208030c700bd8880400803509059988800e08220f7000074800c080074bc353fc80969f1f780046080011b02bc148036080003d348c008030427aa0001e2b97040020267cec002413eb2400180355b400065baae00046150b9400200c39e8b000004806401caf400060800a1303f900800e,
  0x81452b0000f081b60a2e0ad00000c810a0801093000e308100d847d0010876038002541388c80142080370300051c807a080020b0538a080420b50540144080071f015214806c0800c0b001454811481688c0022080201d0c7ef0800608077b900a83c801e1bbcb8003e2e28cc00042d4c74000e080013901eb4880105f79a8000e682fe40070080b65f000474821c12d644058e039d380228080006504ad48801e111ccc001828efcc000e436120001208002dd00a49c8012081e0b30001a8802a0869d4005e0856e0d0000a8806e1c493c00100df6ec00260244c000c0752ec0001608014cb0015fc801465acec002a080512500095880040866f6d000090801e0e08ec0038094ac8900002c8054031c1c009005de54002408024cb02c65c85040ae4b402b832b42c00fa05a858000ea0ee9c0136,
  0x24f14005a31cb4000be080041908dec4802a080016f00bc7084440c8c88001a0811767000874802208064210037b08002080078b0707d48088081c93d0001a480de080c0b5006d2082b4133fd80006181c6c00160815911000d808026080a6ab00652c80220d8750001808024b500abc080200808411000280801808008f5018050801c4c0998000208006a300ff048094080af57000fcc804e2472f0004e080120d0188c480065c1d380104157ee0003c73c9e8004244ebd40018592a140004080019901e204803e01e410001209571c013c01c35c010a08002ab00dfc0846c080033700ba788050647c7800120a9984002a5524d00012080009736851c807009896400b6c0a9600060080069d1a59a080480803d190029f0802e2fbf8c0090081dcb10002f4801a080100f0017e0801608002570dc53c800c15762c00aa08011a1003538801c,
  0x8018a700b580802a08018e512cad48042080403f0045d8807a08086d100d8dc80582107140020b0fe94002a069130002e080bee50001a4803008239390000cc800e0306b8000608002230279048006029780000a0805b010062c480f808015492e9a5c80342d096c015e0805df100cc288004080011901701080560805093002d7c801e48b998007e0821a0f0002bc810608001eb08003a1039661024605a6e404ec0801b9106bd0c81da05a2e80054081a9510019e0801e080163d00108c8006033d68000277197400160523080014383000003c036008002a08022bd04da34801e0800641016bb880060802ea50028dc802a2204680024080068302bb508018080205f007d20801c64f668008c055730001221bb6c000c0800b990067fc802a0800527005440801e0ced4400242420b40036037f70001e08e851f000034801e0801d41007ce8808211856c00b0,
  0x800679690fe4806e08003471f550080240800e590015688030026eb80028048b28000c7fbcf0001e545754000209fa70002a0c733a100000480c40806d3100486c800e080041b0437988060080808d001888808e081c283000144806c080659301539c814028114401540800283080037300684d0018080c893000774800608004431816e0801e67e24c000e0871c090000588082045b04007208011e705fe208092080253100094481500800829052724818a0650e8008a7753a4003e0800925002998804c0800bcf00bd6080480e50500056080b107002cb4804201ab600064080173327e9b8806c08003b9122100801a08173d50003dc802e1bc030004208005cf003d2c802a0812b81001218801a0800cb9026b7c80041e7b24002008001bb08001e7008a4d005a08003fd099b7880b2080027700be748030083a6a90004748008063b440054168d6c000604b2200220080009508002ab154ce10182bb8a6c050e,
  0x804f85000914803404958400660f879000500805f77000ad0803408026ad01bf78800615e244008a08022bd031f98815e11aa8401ae037ad002ee5cdda402a0cc6b0400260807de9001d788088ab7c98008c08072fd000b808024080ae71001298800408013bb17a2d08008080177b025a6080820800f4701142480441d17e4001e0bdcb800520831e1700024c8020080368f00d4ec81de7e30a801380b4fa8003c0801345006510800608156830012fc80267622c800420801ca3000a2480120806fbf00b87080120c76b400220802b6f006c78801a08047050029a480840459dc015006ae1c00660800a6300e240808208006bb00c6fc8090019e6c033c080049d5aa41c8042080033b005520832008eca001b001cc0000363f91f4002e08066eb00ef88801247eee400240800133054534803203c2780022080217304ad84800c0801a210a43948018,
  0x8019ed127428805c6759d00030033c10001808002e32120e0801c24196800088bc19800640861300036097332700000c8008099a0c02620800b03540330811a080013d0701dc805004ddc4001209e6380144083750028e08041b7000acc803c3566d4010e437b60004608000f10490a480420fe190001a0f0eec001807372c006a080009507c038809802cbd8003408001c90fc9c0804e0800fb3009e4c8006061308000c0800c071b5d0080fc02356800382d87580006081e1210000bc8028080a30100024c80261b0c70003a08c76c022a6f91e800a603d11c00a208006171e82f8812e0801c8b0083e4837e11c2c0007c0837b1f0000488032140b6400e40800757006644808a04f9a80016c8490c001408026d501a8c480583446c400b6120e080040080017b08004bd00a6390024080021d0bb8f08026,
  0x14d018000208003b900ae1480540808fb30001c4802e08036370015f08006072e34004409b044043038877c01f2b74578002404791000380802285095600800c081c5490016b88042124fb4007008271490004ec802a081f9a9000150803c08019b119e9a8811a0aedd401b605fa180062b119e400129966700010080130708cdf0809e0fddd4000a01bcc000200e7080005a082df9d0003bc807c88f23c00660823980098080b66f0007e8815c0800a1f096320846801acf000280800e1d330000800c08000e50830b880620800035080007f09cac5001e0bf698000408088f3007e6080380807075000790800408023e300745880300827c650000788098080029524a9e8815a08656ed00018c80a4afa204001208136790000c88082080aa3b0001a480c67c2d08007e06954c008a273e880066082334b00015c803008000e90551c4802606e960001c,
  0x302598003c08002ab37d7c0800c06c9a800200855eb900032880120630ec002808023dd0016bc80140800edb001aa4801c08002815c36948018508404003c054cb4014c08034910461748316a311a801fa08001610182a4801e815768000c080e17f0009a0805a024854004e0a5050001c4859580006080041903f4d48074082f14f0002e480a05fd08401f208010035da740802c080b82d006848801e08020890ea1fc801c08001d31f5edc802c443d8c00600800e09002b34801e0802921002da080be2ba214004e21c64800de08000d308002a5052a9500c80800c910684ac81cc2d25bc02de08002e30b8b988082642aa4004a0800251022690802408003a9786d4880360ec58400060800a4902b190803a0738e4000608118610029d0803c0800fbb14dd388236081d66f00098c813e026b9000e40803a6706222880b4080013d0800151012701000a08065ad000b7c80120801ead0031f88018,
  0x8230350007488012080015b0abc1c80880ed204003608117f7001b18808a12681c001e08002c501b828800cb00f100042080137b0c7374809808004cd00454c81362e97d0000e080025108003b300ea7d429a2053000156080f3d1000ac480100b2704005a08028210547808024025338001e0805243000c9c8012080ee2100022880b008039a700bbe880ae0803d2d00453481420800de73d4cb880ae0800d5501cb3c801e0800335199800805a08280fd0009b48032d9a678005408001eb43ff40800a5e5b04002408012cd01e1148032080004f62df808004089e7bf00004880f80802b55003ae8807208006ad00219481443e8ed40064080021d010e548006083eddf0000d8800608025b105c094800ccc05f4001a059a500052040614013e08001f326aab080660800925001a7c80620808f5300044080d227c7f40252042968023208164a100147c803008040df001b54800808005812ad7e4800c080ecb90028e4806a,
  0x8001512a30c8858c0800359012660802a1857e4005a0800e5d023cb88030c175c8000e0806409000304801cc1260c002a080ae9d000750802c0800259163298800608004c700386c807e08023f90767f0802a08058270075ec8064d14b3400600800cb301e66c80060a34e80014080d88f000c2080cc01f35800223bd2dc000809cff4000a080035508dea0801e55196400120828729000c0080860550f400060804f6d011098804c0803b45036d508032ceea74007e0803b5304ea70838e0805d47016d6480b4940d0400540804d8300269480b408004ff01a124806c06b94c003e09204800be944d54014a061ea801be080340f0267dc801801cc24005e0800ce50415b08074080052900c518805a03658c003630c478003428a82000500b3d800084230c48004e13494400a2abd77801920801a51145abc81d4095794002a,
  0xb5b00003e0b048c054a0407d0003c08006f7035fb88012231e9400305b6a94003c0802afb00f6cc80e00804f0900451c80dc2fb92c0060052ecc001e0801b3702848881888014d800a09d24f8000665952c002c08011390ad18c806a080b82b006780800e08972c00888cecbc005008002bd01d7dc800c0800a57002c24800a080a5110001688044080141b00860080a008005fb04cd4081a40a72f800c80800eb900f998818a080fabb000a4480500807e9100df64815408032170145ec8170090c17d0000148028080013d0c47ac800e01a9c0009c080082170a198809602cb3c004e0374c0019e080093503f454804808005510131bc8022080a6e7000990800661d4b4000607078800489b5b780080083558d0007a88028080058121cf78803208005fb035584800a082926f0003c08036269f64004a0de740000a12b304008478ec0401d6,
  0x802681002568c00c08005150e9100801a196ff4009a081977700013880720804511002ed4819438c12c013e211330005408017ff0829a880460805dc700032480d80845b11000294801208030cb01c66880a40722c0009408001cf0352c880540365d000780800089080016751600100180ce010015e0d7c2c0016a96b1800360485dc0132080001713d4188036080093500ae0c801208016ed045408800894fa98003408011ab00141080080800c1125990080180a1798b000010803001b770013686f4b4028a080bd1d001330804208004d503842c80c4172a9400e408007d3004d0480b014e15401ce85066002160803d970048ec8004080023303a704803208039bf0039b8800a08001152c3fdc801e08377b3000048800c01cb60003e0805e2d001bf4805a091c197000010804c08079af000378801828b9d800602e3488003811e7f8006408003fb00abf08014080021d39b0c88004,
  0x5e05cc012c29727c022e1dc1c000140684f8005a08006cd1bc02c801e363e0800060796f40028080044f107f1c801a020f4800460867933000114804206ed48000c080610f009b7080200ce6b000c608037750005448010019ecc0002080064900410080b20819fbb0009cc80180a4882700000c803280c0f8000c080044300e030801e0c0275b00000480dc01d73c00500dbd3400f008a350b00001c82526c22780036080124100356c8052507b58004a080aeb90051dc82d499b16c015e0800cf10291b0801008079ab0005108056080018d17fcfc801c0808bd500027c802a0802ddf06d6088036080058f47406c80fc0801ba70010a4800c0802d65004914801e080123100da40800208060bb0015648018545a8c000a022c080036192714012e04eaf000727fe3bc01b00805419000bcc800a080003b09eef881b20846cb500036480a81d245c0046,
  0x44c9ac004209c5b8005008000530a430880302aa9e800e203006c0018080061f41a8c480564b30b8005e080085f001c8c800e335a7000d80685c000fa056a9c002a0800d0f25c128806c08004c70046e0802a08005a7019f14800e01e5300012032e3c004c191dfc0162080005908000d31478d1002a080151101428c803c0800e8700f114805039c55c007608029d505515885fc5085e0002408009f50fd13880120ab38c00060800b8903e3d88040080103d07f818818808001850800407039c8900e80816fff0021188026080025f0458e4803c0c3b54000a080015d011a30800c0245e80032127b8c001c080040f0059c48014080146f00530c80040807cdb000234801e0801aad216f30800e0801a11002fa4805a080062b004040810e08028f7006f74804c2572bc005a0d6b480068110668012c027c5000be0804ed10106a483b01e9ba4000a0a2cc00066,
  0x80035500858c803608167110001c88048080102b076548800c08000ef11013080380803c85044bc08048080049d6caed08004081523b002748808c080013d069950815a02bc8c0098080094f01b754804c0852eb5000144800e5fc21801d80f6f480080080079f05487880dc09b790001237a6f4003208051f5000b68800a0800d810c37bc8068080986b000b7482c2027f6001f8308850002603c2d4002808077ad0058bc80380802e79000b84807c020e14005008064c700087480dc9aa78400200822481000374803c0812a87002f0c801008089d100209480c80800463046eec809403356400aa07c93002982ac84000c00d1ac0001abe1c84001202883800040ba96000246b9b68004a3b2c7c00766a1328002643184c003c08a7fd7000094800609a7f8007802156800780800e7d26ef18816e080e33900042482e208001bb1a7178802e,
  0x2b328006a0800f43015edc804408015052c7d6c80183bdab400280809c0100b67c800608001a5096120800607acf4003808000fb013574813008050e302f46c827e080fa430052288016163bfc00920806641000c588016080e4530000fc808c0bcaa40058080980b002bd480020d84c0007e080a7290003c480de080198107fcd8800a04b2940012084db7300003080480800301008ac0807808002a108005ad00e5b1007a080035b00433c80100800097080057702201502127175a80054029230012a0813e77000834808c082694d00060480120800b93001ca08006083cb5100064c80180800f4f00121c80360800ac10767f88024ad4d30001097c3500056aaaadc00040828e0500053480602e4eec0032a5de08003c169400004684a044004a08084f100a6608190080903b00594080420800a136879b48030080d1d7001fec80605bd874002608f04bd000010842013e5f00010a1be300096,
  0x8000490306d8800c0f9480003c08001fd008bc8802a0805e3100063c802608028bb010bc880820800e275b938c803c08005ad0e849480b609b980001e08032b700164c80400809c650029ac80c008141b9002db4801403b8e4002a078cc8016008001cf046b7880fe082869d0002d48424038cdc024803ec440060097a8c0024080008901edcc80ee080099b005610805a097fa3b00002480140800a314dc9e4802a08616450001a0801e080510b00ae94801ccc687c000608012c1009ea08068bd5590001008040a9000570802417f8c8002c0800e8f1b40d0817e08004ff167e5c815866f94400220ed1e0003608028030a167c802a2386e0009c08fef800140800053070d008030a469e0002a0800959003f3480160800a570016e0807445789800040802e1f0019b0823008008050fc1d080a805ed8002ee0800b1b0adc3c801c4eb9640024072f840024162aec004a,
  0x99e88c0008045af4000408000c101e9cc800c080d73f001404800e01fc60006408027c1003e2883620c9df405a60810e89001d38801c08007731f38908036080534b007f8c808a10000251495b080180800101572ca08026080b755000164801211161000042afdf8000e62747c0010204f6c0024080838f014b2c803244ee40007c0872c05000198808c08063ef0009d080280800265098be0800604e44400200823c4001001a7cc01565a6e28006808060850006e880580801e0702d138803c080f9cd0021f080800837c630000508090af3b50003c29567800900edae800781962580036707b04002e06a7a000c0080161304f1a0801890915006f2085cbcd00014c8102087938001604a5a400744543840010080101f00474c8006080452b002f58800ca5f7500044080010d01c5e8800a08083cb003174800808024f705281c8016,
  0x8001b760c048802c06e0e0029808013691a0bb080d408004b1125ae8824c3377b000040808105000948802a03e8ec002cce2e64004802964400460b05e001700801025008e00802a13fbdc00160801607001080803210f02400a2080ece7000d58804c08001c9029f4080660800dd5002754806208be70002201d2d400a40745c401423c14a00054081a6c9000fa8801a082ae4b00006480348d6dec006c08022a30294b4806608b4b80494154df00010255f30009808003f5080051500c74100be0800f0d00743480e60800db73bba08801008165b300082880502a6e7800042295f0008008008f5352af08052080aca900123c800208000590ae27880120804789001fac802a085d8f5000170801204456c00100235d400725c6b98006e080044f0050fc803a08059b3000528817408012370030f0800208002ab3a4324809a080062b14f388803c08002a13c0300802a,
  0x334e0013208024df00a11c80b60800089056d10800c02c04800c605c864014403b174006a08000655ae1f08008080a40f001280805213c11c015e080017f08002a100c9e1009608056e700053c80e808007ed00d55480b607be38001c1b6180000c0801aab03a5188078081140b0000d880060800653005e7480780803805000bf4800808014592757ec802e080833f00321080121d811c0288084733f000384803203ce38003008066610054f880a208010fd2b654c80847511a40034080013908001d304d8a5008a48ce10005c08715f3000088812c0800377006c40809a042da4020c08248630001ac803a081f609001680803c080116311df78804a09a94c006c0803be3000cd4804e01f90000188859100010080beb1000870801e0afb54001e080d5df000ac8800c01c9e000080809b63001450801c08254150000d8808408005db62f610800c0aa8f80078080d7ad000198800617088c00a2,
  0x800107080014b1fa1fd000208006b936e138801808041cb0029d88088080006d0254b880260801eef01ff84802a08000c70800119018bc9004608001c90e9a848044080317f008324818c08000ad08000b305251504b44f2b64016a187b800004080033b1432388006080078b00300c806204b5380016080096b39e52c805008003cb237f1c8040097cd47000024800e0800107092240805a2b1864008202b038004a0800fd901a0bc8006029ff8004201ec340076080125f0626e8800c4dd8a0001e50784c0006c193c8007203e934005a080ee7b0001808026887f3c0006be85c800402592a8000208003974e0644803a6099300048081973300012080e40815df7001ff880a808001671bc498825a1bfd4c0184d0a0ac004417e00400de0800d810b99d880a20cc154002e08003d704f878802c02a970002e080136700171c802a080e3230010e0805c01db58000608053fb017c0c805e,
  0x803d330047f08046725214002a100000b2e21b08008772000010805a830003a11d0b4006851a19c0006239560009a01a33400300802b270042fc800c10554c000e099e780006674da4001c081a19b0001d4807e0800bb701495880ec0aedc0001c0810873002d188092019d9c009c0800dc90143cc80064b9e20002812f390001212fe64008408019fd007d6480d401c01c0096342d90001c06b508001210f41c00ea134760049e26061c003678d848000257d4240094082ac6b00060c8020080120d011e04802a081333d0002d8802e08005b3030384833608003470368d0801253664c005c01b8b4001e0c55a800180801b4f0348e880244de7200016021a8c016e080157f07b2b88056ae4784002e08000fb6f24308068080064d004a00801e49ee24004202c740003a,
  0x8087c7000950802e0815d9d002724800806dedc001e09d7c4f00000880540800c890018a080100800d03010740805626ad0c00240d99f400580a5ed4b00000c80980e162c00040368c40018938124000208000c7027bf0802834ab2000e4080a7ab0005b8802008019b10517e880760829309000dec80b60800abd7dbb80810c0256c80284080089f01d66081e6080007f0abbd480460803e4100073880029a64ec00180810dc500335c803004939c0034080019919f044c09c04824c008a0800029080015dd451410060081d7f7000c008074087b6e50000c880a801f04801740801327008f20802a0839a2500041c801008014bd0d575c803c2918340024144ffc0038a9db34006403ff0c00366f6e5800080800bcb001318806401e7b000e4607278019a095894000a080016f080023302d5a1003ebf2ce40028080061100318c8044bd7d9c05e0c300e4000e,
  0x100002b08000711d97194002025d74002408001b767869480400801d95000f248038380c0c005a080277f0892d880d60800e35018a14806c29df0c006621760800aa0af00400541b90bc012408003f5af3b9c85900804483000b248004080e5cf00194480f0083166700096c802c0679b4000a0804e1900372080420806e9300e7b4801408036d1000ae48010a6c22400aa08004bd08b340804e6dd9bc00820800dcd50d7e0800608014750024fc8020080930b0002bc800a081012f003fc08018080097109e010801201a9c400620800ce5866a288084080eb09000220808e080002f0682bc8044a3c1b40016080489b001f50809e080006b196a9c8006d0538800b4080240504cc60800a080008b0f81fc80c2a29de80012080674501deac803488914c007e081a4c70006008306080266f0063e48384099f7f500000c817408007090fc834801a0207b0002a08095b90024c4800c08009230086b48018adea0c0042,
  0x80026bcea8188054080040904ca80801e1184b40018035894010208002e30c73d080a80800a3901604080281552b0001e080002b080ae481ee62d6e8001608001a301b5648006080396b0010e0805007fa80000a0804c330031ec8036080130d002400803c040848013408012cd133660802e3aa81404ce08029ed01177880020801ad500134c800c0804bf10092bc801222aa380046080012514a8348008030cd4000408017f5153da4804e08004a90fc28880fc080462703f870800c0800d81293028804a29ab3c009c08000711e3bd4801271d4b800be03282c00b628d140005a51439403100803cf1001ac4806e05ac700010080dc3100081080600802a6d0040b08068b793200378591cb0001e0803a1500f28c80b405641c002a4488f80064645750003019083000140832ecf00012880105211480002454cb4000a05a2d0000c,
  0x803a2700f18c803208003f5088c60802208009ad01e954806e25f100003022a920001608698150000cc804e08009ef299b6881200800199278268807808004e10098e88002080227f06db8c802a3ff910003c1f0918001271e634007209a370004c08002410800257010ba900f807868803ba0355f40016b3db88003c08002ab0832b0805a5906ac006808050ed0114ec811a080001f08002bd181349003c080618b00aa0080400800407230e80804403cc8800460800199731c1c80325d837801b00801e8f00bed8803a344bec000208016eb0072d0805446ac3800700360d8018608d5c6b00003c800c02705400420804dfb000900800e061e8c004c1c3ecc0038080c8b700019c8022080086900e9b8801e0807e0100020480e606d61000220800c070128c483f2080017508001b1044d39021420e140003008008bf1ea9e08002080091d00c61c801c92478c003c0d61ac0002,
  0x521008002e08007b500222c802a4f9818001408a0d3f0000508046080580d01703480440803ee700450483de08088430001a0804c084c69d00019880dac46ad400c608001a315bc3881f8081d0bd001b888094081509b000270803808002dd006ec080a002b680005a033ce400780800557034974805a0946f7b0000188024086d60007401bc88001e064c9400160802fc307f410801e080ebb700039c80480800199008d3c807e10f06800180800517008448809c08005110196e0801208007d3013e2480c0080032b02225480a808591dd000054800c2e7c6400200479a4008e349bd8000666a31400080b2d9c002434238c00220800abd315450800c0225d8000c080fa5b0002a0801a0408dc004c08043f901d33480c6080cd3d000a9880d20806dc1000804800c0f8ed4001a021368000a0801ddb00657c807208000c708001510cd3e1007e23517c0012064440001e,
  0x800647007690803a080666100030c8012b4556800a2020184002608092870001e8800a0982a4019201eff00342080008303b64c80321fb17800b2082067100063c80480c477c0024080008b05229c801403f28c008a08054eb0290b0800c0803dc9039788801e0605a4005a08c2b6f00002880fa0321540098082883b0005fc800a080d177000f90801a087a0d700004c802a08020ff0024b88070080157d01906881340806779001040803a08303910008c480141013ec00220803ebd05c16080d2088ba7b0000848002950f48002208014a123ea9480ec08b8c400360804115003bf0808802da2002540802fdb00390882aa08003e5093b7c80d80802f75016284807a100002fa7f080802a080bdbb003a3c800c082a1e70000c4803c05eafc002408004bd045de4802808cea3d00003c801e08026dd07d1188030080fca700181880480808baf0029b880da28563400069e0ba8008808053fb004e488020,
  0x2af84005a0911700020080fa6d000230803a28e24c00d424845c0030080313906f58c80481423dc0076031c38002408032150015f0800624a824000c0802ba90019748008138bfc001c0249fc00145845b400247b1b4400943a19dc003e080060700a3f0806a08008a5005b2c807a0801115001148807608ab2410000b4809032e4c4043e08003df06fea082062168a4015a080008308001853169e100140819c3700086880540802777047ad080600923f0004208003b30117748054031a2c001e08027550015c8803c14561000120800557005d1c803a080064ddbbb688032733084001c08018b9098754807435cb640004080473500df74802a08010f31571888066080035f010d948006080dcc7002a6080b60802813000eec804e760c58000a0cba9c003e447898000c080146f05aad0809c1522b8002e261234017c09171bb000034826a,
  0x8049e70250e48300080a29b000fbc80461ff3c8001e10ed1400560811b1300053080362aa804007808087bb0052c4806038772400400bd08400422c40300042140fdc004e08028f700615080182a2f400006430d040042080058f02acf0801808004bd29d300806008004fd0192c0801405ac2800a83f6ec8003c08009230ba9d08046080051b6577bc80061488d8002c08044c900d2e0801c0810ae9001d88808a080d09f0005ac809c080136700231c817008004a901207c80460800869001ad081920406a4023a2428f801bc5f3b20006e21db64000a0ee7700006098035500000c8014080160f00304c80063b2e500030080178d0011b08016080015b080018d0d26cd0030080219700093c8024082543f0005f4800e03956000e80802543001950800e0801c99003e24802e054ee800fc08004559fbe20803248d144013e080107901b9408522084703f0000ec816c,
  0x74934005c099e82300001480c0023344007835d40c000604cbc80022080928d001e2480020800059080026b0806f1008803a5c000260829cc00a014730c000220df50001e080329f0017d480160828d8d0000d880bc080009501e05080160802051001b0c807a0e1bb0005a1e22b401c00804739007e0c801a080cce5001418802208000bf08005ad017725000c052aac00d8447fb4012e01fe200100122220003808002b30086f084680804219000560821a08057c5000bf48032080131900af7880040800047667200804a081ebcb00014c804608008db6fcd2080b6080006503c3d480d6080961f006bb8801206144c008408021af0080948032080221b1281e88004081aac50005d08014024a48007008015371ba0f88002125dc4008204cda0000c0804d95000498802c08035510008b080b80801e130312c0808a08001f322d72480020b561800420800fa7005d4c807c0815ba10000cc8404,
  0x241e00000891bb3001363f4bfc006608004bd18f138807e080024100764480b408001d300e94c800208efad100005080a8080cc2b008300807e1add0c005808000b305220c8060db573c022a088afe900004082b0088fe00030629280000603bacc0008a78d140042043be0000a08004490b5b3c80660800257537f00801208001670129fc803c0800287017e74804234fc20000e31ad8c0066081c40f000a78801e080032900800c8070060aec001e08031d50379e0803c084ab1b000378802a6247d400ea08000c1551100804808001d30ad61080503c2f30001e0fa0640052d34f70002008001f72a94108012214c7c003005b144000c0801d6305c744801008006797f39d4801a231140003c0800a8b0326f88082081dee7000eac80a40803b9f0020ec80e2060df8064e08000ef5ec2b4808c294bec0040d6425c0044080071f597e8c8058,
  0x18226c0108080c433001d6c81c608694000b008044db047960803611923c001c08006df005d0c801e07ff80001e0804e8b0174e480620813481000980808e080014b08001fd00ce05007808000bf118e2480b4080040f003b4c805c0805b1900313c84920c8e30001608c6d5700002480140454b40054080a8fd001f4c8004080085d09ed3c804e08095e900dc5080140802011011968804603ab2400180801ef703da6480300806fe30009e4800608018c10108c08020080006bc4310080900ddc600036080087115fefc80fc0800b5192aff480ea0804165035a58825c28f59001260801051329ab480300800067086de4801408000d308001b70a94fd003c0807835000ab480b808061f10049bc80ae080041b09583880b0084674100017880f40801ba7021e7082540443f800460c431400800802405005af4802a0800f4d14b868804005473800060711b400446a84cc00160800bfb1271e8800e0800251041d7c80280800cf101c26c80ae,
  0x8002770aab38806c04b33000e608114350004ac80e8080f0bf00132c84fe0f2388023608345c003608000ad28c5e0801e08004b1086e94806c0569b4002821d2fc001e0805c75003fc080085247b0011871b98000060780cc00060835fe7000078800e0805bd50013b480641a538c0036be47d8000e4e190400304f739c006c081f23d00045480be0801619028e4880980804ffd00660880720802681045f04801808036f70004cc8048080074b05396c80725a0a90033c0801a05010598803c06e02001d45070580004089b4e90000308036080ce4d00024c805a2c5f50000e08005170108d480be080011b125b68801219d7b4004408001750e029c807014931c00784d538c00260800617003490808808002cfa3b4e0810e08005d101b71480381c3d7400540bb6b4002437a9ec003a0a2390002a093774004e04e7800092,
  0x802cdb006ad8801c08137e100081080140801945003898802e0800ae757f2f48092082c4350000588054081fca30011c080960b906c002e082a1910003a880680801a35191738806408018f5001ce0802a080241700b2d4803c081d21900065480500800191012034801e0812a99000208800a12ac14004e2cf5080054080222505f7608008080059579d33080480c820000945beca80078080008b260fe880180800f59125238808a47363400e60800f47002a9880a2082f3e3000634804c1368fc00020e6c3800a004add8051c0a938000da083a7a70002748180080014b03b01480240aab3c00100802beb00a07480260800bc3001898801c080010f01a9a0806608000bf013b548056082f5550003c88010d6f5a80032080a5c100dde4806010e7e4002218b16000181d4d500002080774b006bbc80481ff81c000a9094c800e40800b990477c0800c0800617078df880b6100001108000a776d9d5000a,
  0x3ec88040408001fd080a808024020d08005a4a4cec004008d4ec100002480ae037c98003c0802773002370808c08032a70044088030080002b080078b05ac5900120a67ec002a0800acf2a2ec0801608001af03399c8048080036d02f7848014080dcdf004b4c804e463b4000760800425004b3c804408013670029fc80340800089080045d066fe50026080a53b000e188028b38488004804fb780044068b3000480805dad00082080d0080159b01110081d0033a600088084f07300003080d208001bb069bac804a030788005208175eb0000fc808a0800dd500216082ee0de114000c080647500600c8116044140008ecfedfc00067479a8000814c8480096080153d024e8480100801537003834801a1d40e800ea080485b0009a4807812b1a40018038b7c002a080032b0238c0803402ba58003263c7b4000628f95800660800eb927a7a480341b099c0476,
  0x80252700a6a4814a08280e70001e083fe080037700699480a83f4f940066adaad8000c081386b000770801830a600004c6a3d88001202328c003c208c5c0050080058109ba1c80520800a1f0041588030084a7df00013880620800eed0074548030a1216c0028099c9c005025c79c002e045d9800e607bcd4002e0800dcd001ef0806c080222101ddd88018023e68003274aebc015408001b1080055701b21d01be3ad30000b4022aa8002a080cd3f0002e4844a08005ab039b5081b404ad18001408000ad0f31a0801008002e70807008032041f8c000a02cda80018305fb8001208002938ed8448050080109308c50c80580a7f1c000c08005cf0243cc801225186800862820c4002408032290009c480340800a6f18f75c800208129dd001ee880241bfee000708bd4c0011008014e30071e0814a088800300007c823e080854f0039f08084,
  0x8032ad00674880400689b80012080032996f9848014080e68f00056c8030080240b05529480280801fd30e7fcc800808000e5080010d1e3d0d007008581f500012c8036080006b2f5b30808008055c90010f080840803d75001088800408000f10800409010e6100060825f3300017480080800ffd0fbc2c806c09f6a75000014804608004190cf1208090080052907c080804408002830eae3881cc0244e0001237c9a405e4080018d0e49ec807008007d3007314802c080078b1150b4801c3c30e40012081e7930001e08144112f6801580b8dd800240800aab0229a08012090194003c08000f103852480464c64e80002082f3710004ac802e0804639000ac8803e51409400100800061080024b24ab5500200802fb3001f7c800a2256780002189bd4006c01fc8400220c6d38006c080359b001b90808c0448280330080033b0134c8800689d98c001c0800d2b47aa5c803c0805fe700039c8006912ff0003e8896cc00a0,
  0x80002508001610bc97100c0080002b1b14d0800e0c0dd1300000480581ee0340014080dd6f00031c81ba0806283007188856050ebc80022144e9400ce08006bb006d888034080030100c840801a08105e30002848052645ac8000e128abc008208c808004273404c002c080cdc100047c8030080570501249c804e0800313554510805408366d3000188803a08c439d000024806216dd7000b21d76cc000c0801ec509bc94801804152c001a6b8ff00064080005907f968806c0800359080035f013ad100ec083f1c300003881087ad87800841d056004860802ff5000fa480720821973000610801c01fab8000c26b020003008001f722b780803008000d304bc60801e0809cfd00078c803c08042830010d4801e08189c1000570802a6b385c002a1142b8000cc353d00030080013300d590809c080036d029808802a0298ec000e17e0e801a80804717000768816e12327c001a,
  0x1fd24004603d1d0001808000c1080035b066fc10024080041b289d58800e3964240028080a837001aac800e08004930d45108046080148d005cc4800208812dd0000a0803a085e00300009c8066080b3c50001e081700ac7c00072445724023a24a11801540f96c0005c0800d8508e6a881200800e7104c6b880060439dc0016080227f04eb10801e04455c003c67b7a400083379b4009a0800b9900c1088006080010d026a3c807e08003ad0071d0807215ac140048281ff40062084d2e5000038803408098bf000a5082c401a3280084024360000e2013d400120806c770006208006266b4c00460809e27000a68835c0800f6b2dbad0806409ccd80002080009d01a32481680b381c00cc088a131000034807c080055700465c801e02a2e8006006d0c800447011e000940802a8b0278588020810f58001e0335ec00640d13f40042,
  0x1622880030080002b0800161071869000c97d3a000ded0b5940062087dd170000e08034027fa80008165fb800a608001b7095c34802c08007270099dc80c0080619101b91c806c09b6b4002408019451d290c800608006a30021c8804c08005e70b838080360805cdd017eec80423b5290003208142250028dc801e080018d9000b0814208244bd0009b4860008032150045fc802a080368b006a68804808001b70d73b8800c0800e9b054f3080aa0eae14000a087108001a08001070107fc801e080002b072e98801e0411a40058080040f008454800e0803d790003b080780800905018fe08030080006b08004090841c10084023768003c0804ccd021f408186934c040006030028002220589c0020080038f0785e4801e0800c25001858801007b4f8008608016131a096c80c6019c70000a0800d87029514827c080094f99aaf481b208000fb02324082be476b7c00043f7b240014a34114000c,
  0x38440001056a7e00072046cd40008948cac001802b4cc000608318d7000050803032f890001e08007cd0ce27c8028041784000c0802d6107b4bc802c0802e1f002f2c80100354e4003208345d300023080d28fa7b4011a2b8f9800109d120800e00b29e806f008007132e63a880340801655001ef0801e0806c65002f9480683b72a4000408925df0000cc8072080319103a8d8802006db980010122118000c04f320000cb3bba8002629f92c001008001a508001cf01218d0006b66850001e082ebf100089480380800d21003e44805a039850007608095e300c6e480020800b65002e40809a081b655001794805a080055d7650d881020800c9d06d944806e0764780042251eac00d608003ad0e9f8880081f623800900800599033c68838e085654b0000548324790a94002a08104a100186080546866e8000e0858c0d00014c8022,
  0x80368f018710806408005931978388020031a38007208116c3000764806a01e0f00020080385f001850801252fabc0016081b27d000fc0807e08002e308004630132250002135ec000947e29280032223e94005a082e663000b0080460809bf90011dc8158084560d00004480c602456802800800ac15937d8819201bf5400c6080083f003138835408007c903de60804422e458003a47f10c00360801159001d58803815e878001e0801525325ff480280804e2b033e94804808114eb0019148008080090501513c80780803b230009148036028580009c08465e3000038802a0262dc001c094d34001e0805c3900108080200805123000640801c0803d2d026b08801a26698c008808013ed0a66bc804a0800cfb0070f0801c080085d006918812208292b7000de4826e064f980054032a90029a0800b93040c8c833046620c003602d0300078353340001404fc48006c,
  0x812afd001de0806a164fac0014082f4430000d48028080f21d000114805a080007f02aa20808c080015108001850325b9005a0800eb70032248010dc04c400147f402c00160800d810df0e08048bc32500008097b400028039930000c514188002408004fd016ad0802a0ed144004e08003a105442080084915f000880809a13000180801a964934003408000e595d5dc80260800883012ae880226fdf4400120e7ed000420a2204005a2119080002942e9c00040571740012082187d0001f8802058f32800a610460400c002e70400482cbbe402300810b950004b4860a080001f080004f60d21900b60803e2f00c824806a08010af0488e880020800edb001c0c80040801faf001fec805a08680770000d8802401fd100050080621d001e50800a08007cd04563c8002066088002e0810001000174801456e7fc002e0800eb90212e88092083ef810000dc8012,
  0xa84e4003c8570140058080754d01a304807a02e8880144080298701717080a0080035f657210800608029ab09ad94801405092400280800065031bb4800e0816c490005b0804c080689f00f52880140801b05000d70805a080567500100480460801a89000a5081100801d7b063e5081500802fdd0021108064080e55700673880980efc180016192894000c08000610538d482040812aaf0004ec803008379910003e4843408314b7000254815a08001c908001cd03b7910048080008908000ad03e4010026080259708eabc80283ca17c000e2d8e480012096d11900001c8028080010100ecac801e08298130000a880020802ecd0022f480408c16fc00740bd9bc001008465b500012c815e82a23000181c9a6000583d80900012a8825c00140833bed000064803c22d1d401360809ce300d5c080b60807c9300a33c8046082c7b90000d884ca080fc9b0016cc80ca08000a74f8120802c084f753000088804611f43c000e,
  0x8004ff0036d8804a08005030e7604801801abdc003408069290022ec817a0803217021a3883ce6ab7cc005ac6d6d800a20427e4009a0800f4f007e008002080092b016544801e0801d750454c0804006ce4000300811d4f000360801a8c19a4003ca2e174003606602800240808f4b001480817408001cd411248800408005930877b08042161afc018e080033d00917080f0080004908001df3ac8b100ac068e980084230610025a08039a10070248118080049d1c928480e0612f2c00040838c65000054800c08008dd004c14809e0800a670084b081a20398640014290284001c02b77c004208011a7001f08805004ed5800c40800833007da0805cb731480070080215b14ad6880440800683006c40803408043a9019cc8802c169580007208001dfa4f92c80b4081f4ad00073c808208000d3042c90815e0800313031dec82800805f4700051c802a7489e00128080164f001db0801e,
  0x277004005e612360007208013af004dc4811483835c0114082c75f00012c805c0cd93c00065c724800840836f850000a0803c0ff93800160812ed7001bb480e4079b6c00260800fd93f0e78805408001af00c880806c08041330008488052c7779c00da0801a7d000cd0801e0800ae7021aac81ea6abe4001760808dad001bdc804e0800edb0358488010be7778000c0831a59000780800205c374002412a4cc002e0800cc700e838813241abf402ca6d52a0011408030010080e8805a081159d0008ac80320801393058ca0801e0805ddd003b9c801c08043cf01ee7c80360806d2b0009c080802fd140002808001911349d080b6086c2f900020c80160c1c3800083b0938001e41c4ec001208006f100a438802a0d8aac00160800425086a78806e0800dd3054644804e08008ef008bd0808a096eec00cc0abf4c0244b9f69401989352140012,
  0xbf2431000004801c18057c0020021424006aa21098000c08174d100072080320811c0f001264801201bf58001208006b900c494800c0805989004d6c801808004d500815c80e4861a9c004608002bd00ec888008080fe2f000d4880c002c82800342b04a000360801b830ce88c806e080ed11000a188252542fd40124080080f19c67484e20a9dd8004c01bf3001041ad53801b0025c1800240809d61000b2080169d1a84004e0801d3904879880020800ceb0402f4801c02f6dc00360811f2d000150802615cb74000a08371d70000f080360800e7105a00c800e08015bb01c98880842cb000001c080062b0212b88042080033b047f3480e60801f0f003d48804c0800509018ba0800c080003d1577b8803c08053b90006f080b00e1650002208006ad00417c81220a78563000008813694e984034e8ff76000480818c9d000a50802c080d4e30045c8812c334a600042,
  0x80089b002120805e080269b0041c480266bf3a8007ea8ad74009c10d2840036080259300297880d60254ac00120814e0d00016880da088603f00003485743ebd640038080006108005cf045255000c082116d0001c4800c08e358d00005c805808779770000fc805008040db000f0480120802e03001b58807606ea5400240801b650045e4809e080267b012a588064028f80015608147050009cc80ba01b4e00032032974003a0801bd10103c88036225e940030283b9c006e08002f93895a08084080546b022028802a080618b00b0d4804e18e1c800b44b6280040616565401920802fcf043bf08044070c78002a0800e27003d948018080007f080094901d11d00400802fdd01faac801e0803925003978803e0859c9b00004c801008003470e040c80620f78e800a0083474500046882f4083578b00030080301b95a0001e08000b301f8548038080084103679c802a080021d00a1e08082af9efc002c,
  0x81db790002b880240af6b0005001c6f0000c022858000c0801b830bc6c0806408001c9213ee8800608021fb12fb1c806680142000260706240024080062f08007450038fd010c362a0c054803733c001e0fc9f800460b9184004e10a100009803ce90025c0800d8700109880240336f000420801ce1000ce480020800e3545c11880480854d61000038802802bc980080080059f07d468801c154050000204259c0058083ea6100003c804a1a88e8004e8e1dec00100800cc70288248006080a5cb000ba0800808034bb005dd081fc0603d800023e6f8c001e0801327005048800a0ca41c005c080b66f0001c4813e080507100adb0805808009ef01c7a08068085f9bd0000b0801865dd600040080006d08002ef042c61001e08036e903867c803c0800b1b00d4dc8174080057703d224810808005cb070d3480f608007f76740e880142776a000120800a2100380c804e,
  0x662480148080245f00e928801a764654001008004250800869004ddd00ae0809257001488839e12448c00300441a4016602139000f00808c39003750800808005a700526080780a49ddf00001080e208001b113593c801a0b5748005402fa5000b8080332500cae0800c042018006808037f305b64880640440d0001e080022378aca4803646d1a8004a03976c004808020e31657b4804008003c70df5cc80b4081178b0002dc800208048310003e8807c0d248000320803335014d4c802402de24002808001d3cbd1bc80184767b400b43a740c00b00801af301519483ae0800a61006230837c08ea16d0000188092ae7784002218f090000e080f881005fa4801605575800960800eb1019884802c0552f4006c0834f1b00005c803a1d986800364463dc004a09f633f00000880640800a7bcdb330805c080d6430001b8801229fc3c002e0290280030,
  0x81f4350004c48030080188f003e0c80160801a7b00aa28802a0802c9302ba1c809e08042610097b8800c0e1c70003a080052f0079a480b4082cc5d0004ec8386080b11f000338800a080187f060f6c8020081b2710000f48042080019900947080340801343055ba880240803857001e6080e60804339001e04802201b4b000080840a570001408016456144003c5ac9fc003802a194006608000bf4a6d2081c01c4fa0002002cf60008e0800d8d16e7a4803201b820008208003fb0096e4810208003ad007f0880a4080f67900013080300801ca30009508012030214003607df20005e0800de500183c81104d7b1402e616b198004209ee0d700000c801e080394d014cb88038080cf6100026880060813fdb00049c80180820195000d7c809c344d4c00221939b000540801b251a0b988038080017504f65880187d02b800280806e3b0002288054080e791000db080140809941000ec8810c4f3170002c,
  0xea510000c080325d00880880600800a9f10cd2880241efcf0000e02ef6400640823035000204803cd4094c004a0802f750046c0807603249c02000826bc100005c82e29485900028080018d1bfe40802a02037c000208036b906395880182aa7a8005415db1001c80802d9d031b80828c080016f9c13c88062177dc4000c03bfec001c13637400b408160870009e48006044fa0006c09ec88003c57b730003c82dfb800260800a856a0f548046080004308007bb04fec1002a27d95c0056383fc0017806f1b00108849fc000020800107062fd480040800f6b002c1c80786581340074080007111632c809408000bf02811c801a028c00004203271c00300338d40010081ad1900024c807411de740076080491f045138821e0818a5d0009748192035648003a093a19d00003c825a0800b5d0ebe20800a0585e40044,
  0x21330000c1f1328003e0802353019b7480ac08015cd084564801a0800eed418ed0820a08071330095b48066c32bf0021a0800f0d12203480020802ce3028978801805cfd800162f93c400bc080033703970c80d8080034700592c823402372c0174080049300f8d4800a209a900054083058000808008db1d6918801c0e790000304591e00018a4307000a80807c930014a0807855f410000c080007f08000e3114b29002a08006a30737348006080006b0d3ab88026082e72900055c80fa5a6ac802a20808f1d00104c80c60f539800c017958800068b01d400460801bc50009908042088cc1500005480124ee8f8005aa58694006608000e508005c90259c900c808000c1080019108f01902da0805615000a448008bbdd640052065b5000140804445035a88809402b4a000060ba0fc000c61f31400503b9b4c014a080010f01551881560803d9d00f79c8166,
  0x2b608c00a80839b5d00015c80de269cd001ca08004cf1db664807608000b301f1d081d4080016108001c90a2f79039008016ed00412880fe0810007001ebc80100901edf00003c801870aa54003854fe5c002a0df8e800a2200a64004ca82b2c0020080554f0020fc802acf698800040802063000c60801808000df9c0cf0806e080249b00874c807e78d7d80088051ca8000e08093ef00560c803c1c7ccc0010080136d17277c80560801c4b0b3ee880462227d400cc0e871c001e044f28004419e08000d0070da0021e0800fef1aefcc84d808002830a4d2480de0b8a58003607940400ce09a88ef000010804c037488001402143000180801e01006ac0809abf4bac0006080004f080014b23100100ba86112c00200e4b5c00280801c810c099c804408009fd011bfc8012023150001e04f12c00480810a330049fc8016b9ed880024,
  0x353c000010080062b0034e0804208002a1080032b00774d009004e8940006022a100012adcbec002a08016a908ec3880181eaf38000e427ea400b8026c7c0002020ba800100802ccf0232f8804e080282102ab9480240234e40006081313b000bb8804e12c53400200a9fc4006c2e199c014e0804c7f00148882f0a90e2803f6080187f066c7c81b0272d4c00220802ec1001ea88008ac73c800160800a9f0030b4801a634b38007608003f50044dc80020801183003fe8801e081147f00017c804608000a3053700807a0f412c001c0802ba300074480664026180060080013308002cf0177d9000c01a4f0000e2cd94c000a080006b08001df03240100322caa34001c080010750db04801208005d59548408020c5b9000084080cc61000d88809a08053230102cc800e03d3b8004c0809fb3001f50807202129400e6384da0003c082cccf0001a88016,
  0x3e19c00060802c9f003318801e1a016c00200563840010213d140084080af09001914806205698000400800035072000805c080244300974882ac1f661000b4080119b004598838e08038ff00239482a809c6f400cc05e07c00300999d77000014801e2334080046343104003c080e4eb00012c802c0e90740022061668005403666000060e4fb4000c0800c7300506480360328b0000808006856c7100800a598d7c002426d114000208007ed0e8ee0801c0c5bf8006617b34401a60800ffd007a5080780d2e20004e081b0a10004c4803008002a102d5fc8642080538301892080460520bc00b416d0dc001208006a1003fd8803c5823f0003808206ff000560806c964f480094080009d0754e0802a0801d7b00c5dc801a081aef1001d6880220800df3012dd4801a080c4f70016a0802e0807033004a9480900800e1d0e67b48032,
  0x8006652e37b880029e90d40058495804005c08af95500004c845408009a9b5721480a8080179f000fcc805a080010d08003f103e7c1001808003d10ff330805a080089b290d548020080259301a26c802e080013901f2c0801221d47c002c01bf2c0024037e94001e0236c0001008005a779fe6082e8591bd0000e0800da303b44c800c26e48c009601975000ea037144000427fb340002298070006c14a4e8001e88013c00100c5cdc000c75aecc004a0646300060080035b011d50802a0806227000be480c0caa68c00b804aab4003e0803e8702cdd0809a0849b07000234800658b6f0002c080344500050880101be298032c080025102f420862ea424c4000e0b68a5500000880040800c6d0055e0802613e41c003c0a0463b000014802a08240f70000f8800c0800407008870800a080149f012d8c804208000c1080031d01f3394062080089f01801c8010,
  0x3a20c0036080017f010290800e89d214007e086362b0002688010db0e28007208025f901404c801808001370261fc8006083257b000048804a080031d015394802e08bd3eb0000a88002024bbc000c08086b7002354808e0197700008063520003008004e1108100807caf7a48000e0802335043504800a08032750042d8806602466c00d20930a8001809283750000188024080008908001cf103bf1005a029c34004e080134501422080380802b970bf030823e080051700999c821c08006233c55bc81640437e400061395e8000a08046f902b50c804aa547000024082521300020880640803901033270805a081522d0000b48066080011957a5f0808c08020ff0009b8801c067b60005c083d9310002c8803038862800480e1c98015a0800db71d4fe481fa0803e65006bf0800407fb18002a033aa400122d63f000026e69b400460806e330012c08054080112d0325688060,
  0x10002570baf30800c154278000808121430001e880300a061800168716740008652084007c0802b3d08accc80060814f570001688104268cc00066294a6c005210155000360496bc001a080006508000c50cac71002e08000ad01ea8c802c032e6c01c21a2f880036280804014a3dc8e8032e080201b00336c81ec0803059000ccc806c5beedc0008766eac00400824ef900006c801e080003d0800191054d210012080189b0009e4803e08022f7000980801c04afb800020800e870a8db481789935f40068083f9890001948042086b000028081b3830017708084a91bc800e4080015b01da608026028abc00609ca834003c4602ec004c084ad2900003c80080802881000afc802813140c002c10f214008a01a608014408093d70002f08180093e18700001081c80cffe000460807d3b00f69c8350048a7c005218bd90005a,
  0x8193e100039c800e0308c8000c080097710df30804608019b100333c810a080077900343081d40b478800780201b80052080033d00c0e480a408854e300007c809acfae48007a08009d900607c8034b0b89c00c60800065080013702b11100c208005990740b4801c080715900051c8012080229f004470802a0800511adf094801a080049d708e68800c023ff000222d441c015e06b0b0029e034cd401ee1b8798000a0802ff9008bd480a402dc2c01a25d9738001e1068b4004a43e728002408019491aac20802a1e5b9c00d201c9e8008208000a704094481aa08004e101ad9080180800f53014160802608041e7017944803a080060d00a56080aa0809a61001804800a03868800200800f170184e8809007ca4800f40859f45000030821c064e7800ecb45560005a01ad940012a4999801c001c8180048080076d0097c880560801b370e7d7c805e,
  0x808867000b4c800801c304001e03d2e80072024dac016e0966680022080058f4edc44805a0809b27000ab0804a0800d0f1eead4806602a2b000400f6150002c1edfd801e401a2b000f80802897082be0801849f030007e081e431000d84811850cf1c0110081924700127482764e08d800760800a7f06561c804e0803ec50493508048080162503f2a0815c08001912e03688036081406f000234807a080082331c148800a06558c006e2a8768006c08001cd08002ab047841004e466e14004007c05c006e0a9dc8011e086ccbf0000b482420831b8b00009880340394e0001208018c10a812c8006412410002c0c15c80064080109d0157508056bcbe2c001e080189b00c2a880180802ec3009a788064080048ba21590809c01b588008a11f574015c0800fd1159f3c82c40816f9300048c8090084af0500024c80f2a65b6000066fc32c0058,
  0x8004e1004f30807c08002bd0299b8802440e330000e0858643000094801802d4e4000a0800cb50a6a108060080a6f1006ff08072123ef404a6080c0ef0036e0800c029ac8005407d920000402fdd8001201e1a4005408004d5a963a48018080021d08004450208bd002c0cc4f40094080061f23c3dc8030080023308002c500c415025a52523802ca08003710227848012318c50000c04b418006a08000a7cb118c801e08006230151f880900800f430f8b98806008200f9000438802c096a2a500001080103a4fd0003202c77c00520975c5700001881041a560000a0080e48f00024080b625027c01960800d81024978800208064c9007bec808e08011450022f8808a2fcc1c01b6080007f080015b033d3900c002461800740806c6700086083700225c000e0080552700bd80801e081324100014c8030080008919e9ac801602e668004e080341302c6dc8036b4f030002c0253e80022,
  0x8082b10001b0800c05539800080802f110157288064038ee000980801b4701ba30848c97d1f800280800139080032b071ad900120800a390183fc808c0807385000a0c801c6331d4006c05d21c0006091deff0000308030080010104b1b080300809a1b000e10801e083d0c900030c800c08167f9001ac4801208017bf0838388084081efcb001230818233a58c030c08792cd00007c8042081a05f000250800602b034001e343bb8000c9b2cd0000ad36c8c000c0800f5300242480120274e0001a50132c007c07377c003003294c0036133c6800ea01e6b4005a020d6000600801c5500ada08024080020b009df882b2080009508001a50328d501380802e6f009384810a0806d310097f0805e2c19cc00427a33100110115fd000de16e85c020408067df0127248006117e00001e0800a21016b7c8012080051ba08760803008018850049c0808e45de9c007a,
  0x3e3b44003c0848ebf000054800208107cb00458880180802a8b013568803c4cb0a0002801afd000e00800823007e7084de080134301f70482a208004630c1af081600806cfd01d5b0800c0800a1f00253880081f04c800180350d8007608014e70041ac803c080044500750c80f801eb5400900800ad90765ec8004080091d00950480067a90100044b8c118004c080ac3700081080423a1964001402e514001e20d068002408040a302e36080700809fa3009300803e0801675007964800a08b9c0f000030800e08004c10062bc802a0804a03001400813808127850007f08258080028703a5e084660a4382300000c801e08073610010c88006bd3564001a086a5cd0002088040080f6df004518804a03c03401a44cd264003434317c00141ba6fc00482a527c001c0805077000b04802c09ce5400c4080017b452c34805c08003715f5414806c0541b40046080026ba2cd08806c,
  0x4edf8001e08013d91b9a5c800e080151f168c20802e08027c500165c806008367eb00012c80320800f6703e4e08052080029308006f100735d009e08003d108f480802808010fd123db080200804eb500e1b0824a08007c900246c802a020328003c0800c89015630802608006f7002dd480102e8bf4004a04667000160800053080006757f595003608000e9050358804e0800823006d148012080e0270027d880fe90449c001e08000490c55008010080058f0286e0800e08006df00895c803a0800a63005070800639735c000202c9c000280810ba90000f082ee12375c03320d30100006080040903f404801c8e0b6c00263bd620001608018df01125c802608007730048588034c5fdc0017c2cff98014818a21800300800443048318810e03ad3400482d173400260829a710000e08042123c6400302b6ffc000c080b567005b1c806c07fbbc003a08017270bc3b8806208e7e8f00004c8028,
  0x8035e700322880ea08983470000548018024bdc001e074178001e58d214000c0810e1f002b5c803c083455b0000b4800c0805e7300039c8012080018d080028d00b5e1003e1496a4003008003ad6e95c480ac081da7d00068480ba08cabef0000188014080bf5d0030d0817808002410118e08060100000508002f92c7ea1000e02c624002e089aa80062080383301ee14806a080076100a890806203d21403ea5ffd88008a08010a30facac80c6085425f0000c8804e1c05ec000406db6c008c09995c002e08087350009c08060c95d000024080a2a90060188002080008b131d1c803cad16ac00340800137080043f026f1d003808107f90019b4806464ccec00f207df3800bed58de400f802321c003a1159080174d921500090030f3000720c315c000e08815000a227d3840040b757fc000e63caf004b04af9b000840806a7b0009b88028,
  0x2c30fc000a0801669015228807208005fb25b9fc801e080010f05e4b8801e04b2dc000c086ec1b0000fc813e180e58003e08003b900d6948040023e4401040fa2ac04e40800f0d15a02c81ee0801c4b00d2708004080285d07a0888078310008000208018370434cc80280800137011364803e0815ef90000e8800a1d3b8c006e7480e8007e0228640040080028d5484fc800808001cf5e8134801e080045dd176d0802a08001c108aff4804e1522000016047bec00440804eaf01e3d4801e0e8210000c08098f9000c2880340800a6f285270807e78e13c005c08012fd07fec48006030c700046080fe2f003d44801e72f6d80048080023b01afb88018080008308000d301dc89004a0f0ca4003608fde9d000038848605d8a4017a08001cd01463880060806295000a8482ee08005ad220c60807e080ab07001a548034035c1c005cd9e524000a26c2500018081000000c,
  0x87a59300004084b004922002b23f2b8400520800e8f0c6dc8808ad6cc8c001e050ef8003026be48005408004c10154808030028620010a0826d2f0001e480b8088ce2d00009c80261510300018087e07f000020803a0802eeb00165c80a80800a8518da1c802c0800e4b0df8ac808208000b50c9600800e0801d5d000b84800a08001cf0800653008f11001408047890129388006105fec0004080025f185b2c8038080553d01876c80100800d3f0057e4804e080698301c5d88048080015b0137b880300816d8d0004c880c264d08c000a080086936366080420800d0301767c8074080011b0856e48036080325d002668850a14596c01140802875000b6c8022060b88002a0800355ade83c80b6080037101ca3880100326280006080241701e42c8008083526100034c803408021c10069fc808c08085630007c480220be6c8000602e524003008000c5080018527cbdd0024474bdc0074080038b23d5248010080e98f004efc80f8,
  0x82fa310005d8801c024450004e542b8c006008010c903732c80180d88ac0042080098f27660080180802f29016fb080320802f5702bf64801e0800b930099508018b6a700000c0804ce1002278800a0800d21074e44804209ed9000180802719011be08006042aa4003208001cf0106d080220a4456d00000c804e080014b0cf2d081b60898d8f00003c81a403a6ec037a2ab27802da080170904e69c802c4cd7340028154a4c005a01c938002c085f77700004080529dfa1c005402502c000808007ed285494801e080a3730063f8801e0800d2d001264801e04ae9000c0080010f03743080183e060000460838bc7000234801802f1240026cb98280012080047f00766c800a0801a8902c640804a02697400340e81dc00f8081280500423480123b5010003c627fc8007033d818003008004ff0043f8800207426400520404d00008,
  0x80063d908c7080140800a7b5dfc9880060ba15df00000481962df9f001bc1be4a802ac080032900dda0803e06c08c00966ac7a8000615958c000c174a7c001608000e308005a7022819005a0806857002a9c800e16fa18000a73ae44004208001373a4e8080080800f950bcbd080245feb680036033ed400120801093005668803a1e9e1c0036080024b00ac98803e1f0264016208235b10005a882080800301011e3886860e131c001620d2d0002c08044d704a1888058ba5208000c087d2190001508018312ba00018080d235000390805008283130000b0801e08018b9037cfc800c52e974008808008e1024b94800e2be97000220641c4002408011a50181a4809c1000059155c34801883154c00860804577004c10800c02b958003608002a50d033c80ae01d09000de0cbe6c0408080062f03920c81aa0807c19017e7081ce0801421003bec8156,
  0x8006a10021ec81140f27ec0016080d1ff002d3080140800be11134b8802808039fb002748802a080007f02112c80900806c8f001a94803e080032b02d2a8800a0823bcf0000b4806239329000160229d400967373280030197c580048080001f08000bf0d0279003e08017c900d3ac800613c160001e03d1b4002808002f92d5cdc800c16e48c00f809e594005e24b010001a084845b00021480349765e40026439cd8001612f69c012c0810543000744800c49dc040120081764500092483ba08002d7058f6883ec08010fd002b00808e063eac005c0802c87001804800c033c2c00220804bbb00e91080560814c11000254803c083aebf0000a480360800e2706a3408060082bab900008080063a78fc001c0844f5d000084801a0800209080023303a85900420801df9000d84802a0264b0002808095b10008a080320c9f4b300000480885f56ec000c08002ab0058d4802ad569000078,
  0x8198bf000390802408053ff01a658801408016f7004e208018080403f0003d0803c14e7f800580800125438e28800c080158300a290802c1d7aa8004202fc84016c09600e100000c802008002510b1f94849c0804205003444803608305470006d8803c0800647b7222080320803c4302bc54804204b0c800302e6988004208009fda28a5c80e208344ad000690828a127d5c011808032b70187a480260d63000004080221b00fa68801208031b10008ac800e08011a7201ce88004080094f2d0f90800e13447c000a04758000c808014330019d080060de734006ab94b1000507fc0300018498d400078d52030004c08109e7004bd88074080071f05735080580805f650007e080b608063670003d4808e0800313007668805c08025d90464e0817a79861c049c080047f0800761004c75000c0800a130034ec80562e7e30000a0b214c004e0803ee100da4080500800a9311a220803408096a1003048813a,
  0x80bff30001a4803008006b9003a74801a089c98004608020c30157748018080007f059a3c803c68826c00067e5a780018080070905ec3882ea0801a87018ebc827a08010c10f975080660810a8f00012c803e0c44f800ca0c81e4001e4563a80056080951700049c80126a72a8000408000e50800139035fa1008a4f563c00480211440002082d69d000a1881da51b294001808030d703ff148034080e5250064d48006080181d15d560808425c81800980800d7900173880400801505224c88800e33380c00061cc180000408015c107ced8805a0a032c00121177e0005c04b00800100800c9d120678800e080132d02468c806602ae20001c2c8ab8000c0802d61004d7081e80801f750296c08454080134f05db88807a0802b3d08bc34807808047dd045454807608001f3008fe880300804919000af8800208017bf03c35c8096080020905b1f8805a93385c00d00800b2d00a22481aa,
  0x3d7180046080e131002ff48002081a4dd0008d8801008005d1027fd8800c08e7a000483ba45000060800c31003a5c80260801faf007b5880d6068dcc003808018431e36bc8082036a08000208004931d32c48058080025900b13c807e0804ee900379880b0082171f000cf881fc592c5004b008001195a477080ae0bdaa40080080025f08006230075bd005a0231e00040b1c7200008102d30001c080009d12e058805a08002ef0bf52c806208049d3014ea080103e0a00006e08005ab008204800a08049ab001e308044035c98000608404f30003a480847256b4004e494cc800340800f530575d080260800ed1041aec805a0807e0100053083a6089a80700002480021aa82000420666d4006c01db1c0138080022d20f0bc80720808fef00461080900803ec3003b90804608b217100008480d418437c00d204cb0800a8276518007c080051500bd908078080008908006cd03b9410012,
  0x802c590052e0802a020334001a0800ac1844888801e0b97bc002208099310004688134066d90008a7dc06c00900804a8100386c859a08001cf04aeb880223bd1a4000c081abeb00008480720800185228f48803203034400d6209808001a080102504e58c800a0800d79753150804a080028d00b8f4802e0800da3079500801a7644ec006a08000c506ae78804e08000df01e9cc805008381910001dc802a0801343109b688054080021d00c5c08036a62c4c00a00b2f2c0018080044f0053048030080121d008fac805408002a1120c848006029c700002080133704376c800a150648005098fed80094080299b00069080260829ce10000ac80900801fe700740c81a208000e515234080082f2a50002884c6600018080370010a08001331796b4849808004b157140c81080c1f1c100000480f4020f0400025b8530002808035330013e080440b0638001c080007f08000950718e1005c,
  0x8005db458c288026cdbacc005e081aeab0012f0802608000c708005e70279050012074680004e0b79e7900000480a008001371b7e24801802049c00060804d810202988054bef44000440803a31006d88802a080052f62e1cc81d401d8e401a20259c8000c155d6000320a23cf9000014802287f468003c0800b89020640804208301c3000924803e081b01f001e408096072a1c00307cdabc005818165c003e08020c3000a7880161fbd2c001e6742e00012080035911790c806e123c200052080b2b7003dd480ba081698d000138833001d4d800140a3f00005a14fb9400360840787000260802e128fc4008a09583fb00003084c20292d4002c4ba5340022327570000208006b901421c802873431c00205792bc004e0800115159be080727599ac003005d6dc003a080010f08003c7016f090014083267d0001408028080269b0022b08048,
  0x80106900154c800a081e20f00015080380800469011480801e08002d700ac6480044b072c006c22743c002c11f9e400cc081240900387481f8080246b03aabc81fc08010c90017ac82340800515203fac8270a616c4010a0805149001ab080580809d010013808006080018500dd94802015430c0048080079f00724480100833dc0014080161b257dd48010031494001207c368004208808ed000024800c080210d00a0148014083c67d0004c480960803c1103aa988052080202d0022d480120800a6f4ecd2080140801607004538803608061870047d48064080110b0011ac80620a364001f2048044003003806c0036080296f01db3082a0082159f0002b08438ca4d20005e0800c5f003a44801e08002232fb2a8804808000970c8f288054082d6a3000750800608011274002cc80a20803d9d006a20802a08090df000bdc800602fd00003c589a58000e080f155000be48004080594d0279e4800e0314d80028,
  0x802719009aec80500641cc035208007f7010c98801e080c109001374805a0800233008fe88002071b0c002408356c005e0b061000380804c550394a0826208008e1050acc800e4e87400064080026909af68820008057610013e8801e08003291aeed480e408ed84015c080095505adfc804e08078d90148a0807c0819513000768800219e454001c080135d00341480247ab08c002406fb4c003c080001d1d7d44801a278e90000a080673f00099c801e0800565009060808408576dd0001088032af5d4c0106084b44300004881340614000070080013909bca0807ed8075c0048955854002a080014b0c69c08062328754027676ced00102474c44009a100002b08000490fd7e9005a8e815c001408126050001e481c01e60b400aa080205f084e98801c0953d0000208005570c08e4801202ac8800340800d3f1114e0801247d204003c08003e50fe9ac8020,
  0x802e85000fa4801e0803607000440803a0809b6300ff3c80140801a6900fe24801e08003ad00651880c63c0404011e0800fa70011a081a421394800c80800851073e08826805f6b800620841ca100010c8216084a6ad0000f8820e85c77c0024490cd4000e0804c7f000a48800a291b1c00020808dad000190803c08001a508003df00ea890052156bf4002608000710386a8809a680e1400260806f4d009e6880060801ab1001354802e3061e0004209376d100003c802a08f328003089e15800440803d91006b6080b80853ae5000030826008013ff10d47081c003a0b00344080025702fed880220cac8c000e0850ddf00006880161be49c004a08d1711000088802a08026c902d8d480120800679003e90807217766400ac0677ac000603e7d800720a2b0400140ba1a77000004805420ecb4000a080011b07d880801e5e4d0c006813c46c00300818bdd0001048064,
  0x205b84030c032e74003e0800d4f3d4ea0806c08be98003c8e32d000360a331c00280810fc00c608063c500c438803c0803ee70048f08002080075700296c805e098310001a023a2c003a2666b80038080a52b0025b880540954b00012084c59700015480c01b57f40012c442a80040049de8004a080316100052c801832c0540046080016f040d888050081f2dd0007e8804808013df005bd8806a028e24002a0800ec321a920806604d8ec035a08002870807608002080037700536c845a02a618007437ac00002274f0dc005c08005955b1ddc806608002ab554e188024051e300024043a4800ae0a993c00f6080745d00c9a0800a0af74c002c08016450257bc801608170d5000258800208001af06286c801079cd4c007e070bd8004e080011908001fd079d350014a521a4000a0807a7d000b70809206c4fc0018,
  0x7defc004808043a9035c3c802a0805f4700e000804608004e175ff84800c080346300275480900800a5704dc7c80364b9e10006208360230003d48012113a68005a08004b10064e48024080836500020c8022081e4f9000af88002080044300382c80120802c870206808010c44ca000360800737038d6c807e6dbe580072243fe4009c080b3c5001df485820802afb015288809c218d6002f0977a40004808014b705ae9080101473f0003e0b062c003c13bb0c00829624480008b7e37800040806449000300802408046d5008ef8800e278adc0018082cad70003f4806608197690000a0803a0805cf900036c80200506a4001c092fc4001e08027af000f4880c2086055300007c806c29afa400541e197c00048617d40056080f4630002c08088080009708000b31295d1015c9ce4180036029f6400bc080058f007094808281d1700068084b0df0004408286,
  0x81fa44003e190648001204f804004e08000c70597b8807046d2380002a36cfc00640800a6334cd34800e08000ef0e4fd081087a182000a60801b251bea3c812626ea88004408002f571b88080403a4a0000421e1644059008036610014cc8006100006d0faa50800a08019fd0056f4804a69fa4801ea0800469260a24807814897400141bb6b4000608000e3080015b05771100120808edb00047c800456d834005006446c001208005a70051408072082a26900057480061365500028a5708000180801471085470804402f3f800c0081c8bf000ce88060594d180004080134f018780809c08005ad052c3880023080d4004c5aaecc00201ed444002a162ed8006a080025708005170133d50032082d47b0003a0801608013191656848036080d3eb000798812608011a7165354814c03785c0226080855d0081d88276100004708000670f88a5007a02b38801aa,
  0x420900068080006b080080502b54100060807d4d0034e4803a08000c508001610636c1004a021ecc0024080d7bd005be4802208001a508006a1013c21006003aaa0006608033b9000654806c08026d500ac8c819e0805e4900240083841567080026338e340018ccb66c0060080107b0bc76480220832e7f0002b8807402b9d001c008000fb080017502997100921f9f7c006c06577c00700804e53001e6c801e131748002c0842a850002e08024080254b0a8e38805e0808c39001a6480240a1ce7100000c8032035630006a29ecbc005c0496cc002a135c7000040623e800428b7ae4000e0800c61009b18800c3b19b00172080008b080025717300500f02d2db400bc54c9ac005a080036d004a2080185de2f0045c30a118017219245c002408003a902a744807408eb34001e0802c59004f888016b5512c004801dbec00361d460000ba080083f003a14806c,
  0x80014b578ce8800208044ad041554807e08710590001b8826208001370885548018080b30900015c805a086fcb9000030806208004c1029294807808118c7002734803408007790332648038246134006652cf280034080062b0047108038080033500f8c0807c0800a9700a21882360820e7900085c80360800bf505fef0803ac84a8c005089566c001208011e7008098801c032e80002013f24000160329dc00480800a816ccc9c800e3fd98800180800b472ca958804607893c000c08006a3103c5c8150080f50b00083481081de92c01d4084177900006c82a8080abfb007a24803a1f1b9800622e058c004201fd500018d93700001808005570431508010b5a3d0002408001b101f278806e33f6ac001c034d1c0026bd12f8030c02611001980800185015ac0807801f1f00052081faab0005dc803008054370319a4805608030ef00f620804c6ce058003c,
  0x3eef40072080062f8ba8a0801808062d700173080880834ad7000060813eaee604013408dfb2300001480280801855001a7c80320806b0f0006688064080040702aa808116080fe8f002174801e085e6bb0000388028081d201000558802416e780000631c914002a080006708e6e0801a080172302968480ae02b4b00012080013707cfc4805a08002e301ea78803c0ace4000340801fe100460882f60804db1009e0c803a0807d770009a880baa787dc00263e2288004e080205f01348481a8080105100b37c8102080240b08539881d40b23e000dab37fbc000a0800aab00487880aa07832c005e0803517012e8880024be0a4004e08000e3699ec8801e08003a900f854801604d640000808016450051d0804c4fc5a8000e080a0f1000be4837207eb7800d80802a1d0016588016172b3c005c0800c6d00adcc802e04fb78007808023bf0ca78880de037074015e080001d080027708c8410154,
  0x15b1b80028496278010e08035bf01ee6480420803995031d58808c080016102927080540800a6314c8a88006053674006608006852a38308030d0e2b0000414bf3800a4082480f0002008040083d3bd00048080240ed76800920800ce50441dc82b2bc9f50041e082110900057c80840802bfd00cabc801e080a6cf00a050800e06c95c00540942c13000034809a083de0700004880083195e800041321e000324e5b64006a080ebed000258800e080095901ba6480820804d9b000be880081396b80006ca4164009a08008bf00cbb880080800f530be9d8805a080356500152c80340800443080066500705d001e080092320d3f0802aa9fe3c0018080099b007164812e0ad2f00018080014b04f3008006080560b00035c803c0806b2700283c804e08000c53b7e20803426bf3800d204bfb400c20803f5f00089081d4080a8b50065388030d5a0480244080008901c5c081260867a470001448038,
  0x8003d70800e08082054564002a0806cf5016f9880ba02ae7c000e0aaf3800120401d4000a080047f151e008026084ff370000dc805a08006c510e500804e080ed1f00389c8016080007fa296a880620804ce10309c480ac0686dc014a080001d193908c0c606be4400749d1c440018080236303eadc803c84c20c001e036d10003c080080505d6c880c0080fde5002a5881da08001252ee7c480e2066e40022a46fb74002808005770041c4802c08052e5005bc4802e0800ec32af5e8804208001af1d16cc805001a054002a08027af000c10808e0807e9b003bac805a088683d000060803608797290000cc800e2933d80060052d6800040801e2b0668d080080ce54000120c3736f0000048064673a1c014a084bcd90000c0846e019e54012e3d32080022100003537c7348020a4b8d400041476b400086b7f1400100800623003dec808c08063f5000cf4807e,
  0x8000bf08000c502307100427a50d4000e0800de700c650808808016db0112e080180804bb300de90809808005930055c080760800397094b54811008003d719df8c80e20809f610020d080020259dc00168d8f400018080139f05727080b6082d33d000244801c080107b010fbc8096046740007408624a100014880460800b9b2f481c84fa690aa8003619c5740006085820003c212128003c081130005e080132d004f148038097993300001c80460812ac7001848801e080475d001584801a08002e303b0c880100817e970008e8805442be800114080c9890019c88030084940b000048816401ed90003c1fd978002e08015050549fc800202ff1800460800805002c1c80e60800287758200868208ea7c002408016eb004d34800e08039dd011d98803c0800c6d3610608010080022302ac00805a13e3e400c6080014b14394080060807fed0001bc80060801697020ce8800e024044000c0c3a64002a,
  0x8041110228388046c91284011a08112ed0042d8801a0a5f8c00160802e7f0010388008808838001e7220a4002a0a8ec4900000880842fac7004848268d800c82181f8016608084770131c480240522e4001e0800607019b78806c0c6f30002a080051500ba6c809e08010bb00134080060800aab04dcbc80180805c0f01ca44802408065b900ab5c807208000490445d8803a0801567002f94804808017cb12f864802490f7d4003c8da4c40038080247d082ea48006080010708001c10670e90066332c6c00ca080125f0132d8801e08014b70177fc801e0800acf1bffc0801a0800611002864801e0ef15000f408004190a6728857208008e900246480c401e48c00140871e400be269da800620b0dd400a20aeb30005808011270028e0804208092e700303c8084080029301c23c8014080034701d45c801c1a448c000e08236f30000b8801008001b100b1d8804a0800eb1008b64800a,
  0x8030b901ee4080200802405001900801804c750002407af08001e09aeac004e0801f0f000bb0802404aa280058082f6d70001c8800615ba54000217ef580066081962d0000f48096081a9570002b0816e035bcc001e07aab80016083e73b0000b4842e028730004607a6ac000208000710bb2808028080010f08003b9037651009e08003a901282c805a0802a6d08e940801c36e028001e080440b00063c807a0baec8002201e06c00b07f01fc0226080033b01240880c00800d3d007998800208696c00360801c2d037958800608129070005d4802e08389930000f08012084d75f000114803c0752940084080469d00891c801279bc78004878f7080066081bb83001704801a0801ec103150880280807703000f48801a0800301080040f0107a500b2054ff0011017bf70001e0806b050043b4809a080008b08001192cd9c100c808131ed0000d080ca0f2634010e33798000d4,
  0x803533073f7080480803637013f40807208112b100063480a007970400684e7a74001608012b5346c20802c08001b1044d88809a0805747021d8c800808006df08c99c800a080014b0186f0800c0825b310000a8806c080007109e700807a034c3400820801b9d00121880d2080892d00a404801206dec00096080393d00936c805027bd5c00220800f4d0198f0807e356f4c002c34f94c001c080040f6010a48014080127d00773c83ee0862ba500012080180800c770018f084a4080356f01d628819808000130be5a8802008052ab00d2288018194518002e2ba03400260883e130000e0800cad7398008e0807eb900ec948056034400001608004e100792c801e080080fba14b8806208458a700007c800608007cd3b26b8802208003b33199a480380805f3300b8e480300a25a4008e08000e5123288802c08007bb0101c080a202fd14002a0abb480042080151f0025648144081714f001c9c800c080141b0043048022,
  0x8252a7000654802a0898e8d0000608006038b5c00480803a87036984802a1c4c70000c082da7b0003d8809608000e32a924c8086109220007e080c09100070c804605e428017673ee74001808035ef000a94805808084a9000f3c802a13345800241267b0001808000c50800151118201000619a7cc0048083834d0001a4806224f020003c08007cf2d04188018a0329800b40565f002a640c9dc01ba1c99500030080017f017d9081d007655000f6476bac00ae5c265800362a95740016080009702ad50801e03e094001810956c004a0801c8b009370802a3c89e400f4219654012c080be1500389480080801a890016648024080dfd5000e54805e0831d8002004fb880004037b00007808001df060c3081740e04480032080003d05e2a4803408025130760bc80020ccb680522089e3a100004c815401a454000e,
  0xc62d100010083e0f5000150801a085fd5300002c8006080037300703080520807a2d008fdc80d4080df13000164840e0736d802460802b3d0069c48004084204002c0802cb300097c8028080245f00093c82ae080007106b81080340800a1f322788801856d888001296fd740048080268100caa4802408001b101fc5c80180801877157f7480ae046110003e153524000a0800de7024ea0800208069a30003f480101d4f9c0018080065504c25480200800e87008abc80248931a400d608000b308001cf03901900780389b800240802ea500f5a080140210e8005e0811fe300107480540808c1d001c148018025854002a08b7df7000030803c080370104a988809043a1a80006089e4410000248050b1a93400401c5c54021808087bb01022c80d80710fc03c01cb43401800800a8b0057f48072080170900107880960800bcf002dd4801811e594000a08019330364c880063652bc000c,
  0x804dcf001110803c08020fb00175880240800b6f0216f0802a066954002c26fc240082080026b0315c082ba0d9dcc022e6db9b0033c080cd49000aa880400804b4300c348800213bcf4003a08000e95a468080124ccdf4002c080011b01b08c8022a284c00014065cf80036080075722a56c808e0814b01003690803608016690022bc802a0801fb5021cf080620800665003e24808e0366f000080802eeb016ba0808406a1f800b80440880114080050988fa408080083f2e300004082c20b789400260b65100042061e4c002a080032902609880940f4f500078080006708001cf027c010132080037312e934806c0800f31023cf481ce08a369100004881b6586a7c00c60814d85001b30800e03e944004e1b6a58001008c01f90000a8801a0800223009dc4801e0800065083048803a08037c900081c800c08007eb007674802c09517c001e055a6800c40805dad003e408008,
  0x2b500002c08007b502c318805408033d300d00080a2086f1d30000ac81d202938803244dae7002b208001f308003f10233c5004a080359b030008801e61e59c003c01e764001628000057a6dd8c00e01ca2c00180254b4002a1eb248004e03ebcc005a085a5d5000058800a0826dfb000114800e7cc1d8000cba5fc000e23530f4003e081df1b000080806001e04000a00800d2b01548080420801dd7000fe4805408048e50007a4803e080195b002788804002125800e0080039700fc6880100822bf7000dc881ca080356f0082c4817a0e4110021408016b50292f881460800611008c54816805728c00060803bff000c2080120800e8f1bebb480285ffb7400060800065038520801844e5900060080213500765080180cfb40008421c0a801709c0578001e38fdf4001208015650039588046080081501f194802c08003710286c4801887014c009a,
  0x8007c32f841c802a08036070785108026a50374021a080eb090000f0803c03a9f8008a100002523efa4804a0800bb7036c7080060c15d0f00000480220bb74000380803eff0004f08112356124001202d528000c031ad0005a14e89c0084083c0fb00009c818e0803707013e5880120804e3d0347ec80369c0b18016e10d7f4005a297ea80070080101f012a68804e54d7c401041c0f340030627f9400be08003474d5ba8801a0be59400580800727003324801208017090022b0801803522000560990057000014801c080028d09989480c021ce4c032080fcb401f2080009708003c70859e901ec0db100003ab92944003808008f5b046448022019878002a0800943649b3c8026080041b088328807008141af000438801e04626c003002b2240090080292301d8d4801e0801ca300132080b60800107080017f125cfd00960809e3b0001e8802805c088003c,
  0xc3834012c0808ddf00030c800216fdd800064592cc000a081d15b0000a8800608007ed0333b4803601a0d0002c0b23c17000008800a08192d300014480447f1cb4003a0800119080035b013879004a0626bc022e1ff748001e01f84c0016080003b082ad0800207be24001208000f10cdd7880160801183003d5c807432ca44001626fdd8024e0a2be401c00803bd100468c824c080a56d009fcc80ba020400004202fe2c0068080254f001064800a080110b0192188038080024b007468803c08015c10584308004a6f5a80014024e8000943695b800320803e2303397c807e03123800546fcf5000100801e25001050803e0aa654004e18ec98001808193090002c88082214eb4010ad529f0023e081b43300018c80440802d1f00b11c815608027730009e0815a27a23c00200801541016e2c80485799040012045bc801ba,
  0x1ec120003c0aea38002a100001737ea44806208021f108b3d0803a0800257162594801e08c017300006080543ed4c8002a08011ab000cb48030053cc400060dbe8800062cd36c001e08002cf006c30803623cbbc0032080007f08000a37c6661004208001f3080023901d405000608001af04f5b08016d0aa6c00300809aff0016bc8008080096b0028248046218718000e08888c0012037168004601bf6c05040811cc50027b4802c0813d83000e4480ac25425c001802f9340054208ecc005c102a8400120aa1b0000608002575e3a2480060800419006dd8801e080179f00350c804608027170089d0814c024e180012080037700c10c803007aad4000a080207d0868e080d203f30c006e080004f08000e3064061000c0800abd011968803c08007c90048d0800a0800cf7012ad48036080028d10e990800e5c0e84007e119908000a06eea404640810015005464828c,
  0x376a4003c080010708001df181dad004a0801981037e70801e01dc0c007801f88c001e08028df000788806a08299710002948008c0f5fc00421b2620000606c64c001226dd700006077624002e1ca778000c08013870135308024bbcde800e62a1fc4000a080028d0b3b08800617b974006c0801d9902480480aa0800301004a50805a32c57c000a0806221020268806c04c1d000dac7205c023473a2040426080078b00b46880f60b24bc012607f550015c0800dcd02aef8804633224400082f2ccc00400802329008e8c8054ccbc4c00061849680056080010f95f09c800a08001cd10c27880120800b5d003a148048121bb400785d17f4002a08001a304be70801e51cd8c0006080227500a518807a0801a8708fffc803a039ba0000c08003b30fb3888018080008308000ad273bb900240806887000870804eaf836c002a,
  0x77d4b000200522100046081755100099c80020800509106000801608036e900054c804e080095f0040f880660805a4d01df7c8018080038f006954802a08008db626cb880d2080008904e714806602b878004e081d98d0000b4803c01dfc400f80ec06c00601eabac00821263f0008a0801fe70053c48006089e945000030800c08004cf002f58800e0802a6d00061c8118ae600c02340802b3d00977480240800b23b2aeec800e0829d8b0009a08072085b97b00011c800c08022f70bc60c82440804c0d0416ac806e22780002700829b63000260800c080009702a0088160080020b009168801e08002ab080031d01038d0050080c8a100719c801ed492d000522df5c4001e080017500fed08090080005907ce90802006b8f000040800665004c38802408015cd01a5e0800808009d9002c908052185a9c00080a23f4002205fb98018e080017500a99c8096948c7000de08854d10000ec82fe08001e708d70883ae,
  0x9428470000188024084e33d000270810e1c94ac006204c3700010083cd1300009080020800e5700472c8022080484700094881ac0800cb90a4bd082f80800035080062f063c6100060800b930017dc805c37b784000401aae400c208068110003b08046080100300255c80020800061080007fbcd7c1002a02f48c038a08032f900a95880e808018d1139ae8800e0806553000a7c802408003b90047cc801e080004f184c2880280807cdb001e7880140838305000050800c20d3c8000a092a079000024801e0806e93007d5880c60800b7b00cd8c808a12cc48002a0801bd719277480c25ca910007e2f579c03a00800dfd007a3480423bb110004a01fcdc000c48e0a404c208000c73d4620800403f7f80006080881f00ac5c8056081314d001d208046080c857002e5c8024082a0e3000474802008032c9005cd48016083a0fd000660803804759001a20345cc0032a14ba80018081827b0000f8801608005c90631d480ae,
  0x800f5900638482e80802335001f5c810e08002330af1d08008080036d049700801e0981d4001e08008dd0bd6c880360806631012de4801e080038f185360809c2fbd1801ae08004e10c9504804a3d9a38006a08002f541e1dc8014080025f0559c4806c01ae6c0054080302900c2d48078080094f5e52848096132520001608042dd03b55c80260667480034080008b136a40804e08000e308002bd01a19d0020165604007c080a09d0002ac801e037b3000060a770c008a16cb9000780428a002900a8a0003f402e2480012040cd400143d018400180820c4012a922ae800021a3c0c00100811b310002f4809c08010fd008fc4810a01c778002a0802e7900077c803c2c8624001208abf3500002880720ee57400540801d35003acc80100372fc006206a618002841e4580092080008b08002770207bd001808e07c000c0be2c40022,
  0xb06214002008000830608ec833c0322c4053408068090013c4800a0801b4103bad8802a8ad044004205c400000608037a3001ee4801e13afb80014080085d05a8b0808228c5fc001208047bf005cb8804208011a5209a84810e0800ed120bab880420800f6700318c8006100608002049f4c8003012d5b8000c1e2c80001c08043a5002aa8806808015b5003c8880180225e800720803c5b05fc14801e08042970042588028033df80132318894051e0808c7b00d5088042081830b001a848046033e58001408415d9000200809ab25fe4017c08028130024dc801e04d318008e05139c000eb59ea0006c100002b3bff18801e0e143400d0a97d9c00840356dc002408000c5080010746d335002c080063d010334800a0800377009f30804441b1f800ea67e21400940802135000ccc801e0800a1378c75080d2080157d000c0c802405010c01a4,
  0x80010f02952c800c17e104005a0800acf0082f8801e47dfcc011608020ff0025d0806c2a7e3800180804c67005d2881f2884dd4008a23d230003408059b1001518800c080042d354e708008080157d014780803a082914001801eabc001a0802e7f004c58803408010a309ccc0800e0812a99001354803a08005d519bc90801e08038e3002afc8006253638006629520c0030181ee4001808000e30188f4809c0800d2d023b4480c8080183b001574813c20ff340038132f2c0012081bd0d0005f880400800047048d08807a26bf7c0346084996f000048813e080039702466c806e1581a0002808000115192d08030080fceb000270802a0813f2700378c807a085d1c100017880fc0800a7511e0d080300840e0b00017080d20800a39003514801c080098918b2448026147f980034080026b109500802a23dbdc0002080051b14eb88803a021fb4001a08005bf0aa800809a08005150d51d48060,
  0x968580054563190000208016d9012ebc802208006a10ad988801a0808b9100eca480b40b0be400227130e8003008001370c08588044094e8000180b539000240805c750047188034080223100c7e08024039bb8000c0800b6f358a4080180866c4d00003080d26ade8c00720800b51010728801408355550001a0809a268a34004e0800313d83ab0800203dafc002e04db5000d8022680010a0926f71000014845008394ed0000bc827a04e3780036085295700017480320c57e801500801a110034d8805e0827ebd000084803c04ac34001a0807211003400802a08063e9002c9c800a0800071187e7880bc0ea3200016773bd400180a8fcc00ae080062b05bed8805c0a53700058080002b080004f065101003c088c64d00004880de080079d0c6714800e080066501853081000800fa30103b0803e275d14053e825c78004a08000670800167038c25003c18d0540034,
  0x1debc00bc0801ea100da8480220800a212500208014082a0a7000128800601ca0c000a0804505042f188066080157f00129c805a0800337014868808a1bd1f4007a0c99100042d0d6ec0004db49d4013e0801a890e80f8803e08257f500010c801e1519d003844833880070251bf80032351ebc008a0811ea3000a30804810000254587208010080052f51d380838c0b12a800600800c5b01f168801c0800ffd00c6f0807a08047fb005b0c801801db4c00100e948400260cdae0004c080123100595880360800e210162e480260801aff00181080700517500002083c0e50005e4801c08000f1013944801218e9d00054080102b000fd880867670d4048c0280fc00469e69880012081497b00012c802a0813d51001080802008000fb011cc0808808001e706e9108260080058f1dd290824608002bd08113c801c08108af0005ac80742a5dac001801ddac002e,
  0x801f0f000e6480ae080629b013b4880f22d4e3400b4080018d18059c80a008b71d500003c8020084fb310000bc80940800125082c44800285280000880300f0000c80572800180803055002cb8802c0b803001ec05ca0801b021fe48001e08001250ecd1484b022997c000a4836a80012080224b000c6c800843c84c01124415d00066080062305ec5c8042580d4000544842d800b408004cf01d2b0804207998c0032080013707bef8801c130410000601f2e4000654157800149f47f00016c61b840008080630d0057bc801c0801d9500162c802002dbcc00c0080aceb00130482b819be2400040802c09013c14810208030a9024360802a084f59100011481020806ebd000d9880680b5704f00000880c4081ab13000a5080260ae284008808002951d8284806c0820555001224803006e60400540cde3c0024080076d453e048048,
  0x4aef0000c0800377080039700905900881958e800320819a9300026c80d60801727020388818e8654e402e60803d1f003e10801e0801d2102ebb48018080d24700078c801e2a4488001a026af400c408003350160bc8062583168008208005d5024f0c8018080006d04f62c808490507c000802c7ec00e22a4c3802944e891000a402373800100808d5b0006d88050cbc378007008043a9000708801208004cf4cb984800c080051b30ca14802c0eb60c006a08003972290208008080040f021310805e0904281000054807405714c00840b1634000a0fcf300032084757f00008c8036dbdd80002208009eb2c5c5c80e0124f6400280855c1b00015c8746149aa00096093734001c0802a6500132c80601c1fdc003819f52c0010080016f2e12ec80021d44d8000c546490006a080184900425480364c89f000080877f4d0000808016,
  0x802ce30011888060081028f000558802c0800b2302c980801c0800e8f0bf838800208000fb090ea4807e080191b010aa880960816b4100010c809a16b91800f2080048100403480460813265003bb8828408010a300697081860802f0b00236c80284f15ec000e058fa800d20800c615fd014826208028750006f08002089cd7b000044803c05da9400180802b27061844800c08291c70001cc801c68ea94000c67544400d208008f50038b880080ce54800f408004bd00432080a20800a8b01595480387934fc00a209c9ce500000882ec07e45000c00389100024080090502d6788132061efc000808001d3080043f014405002e0b1d6800140d34b0006a1b4164001408b0540054080177b003cf480780bc4ac0034080024b0c15848020080c109002524801008008bf0105fc802008007610080fc82881ddaac018c082bd930000a4802e322ad00012567c5400060231000008,
  0x81dca5000a14803e08006bb24a2e080d808007cf0101508070080e73d0002d0817008035bd00059081ba1b795c001405968c001608047cb01c428801e22004401a6070e20003a04fbfc005008002b3bd0cec80100800f670113348072085b9a90001c880441a1f80018a125634014608011271806a082100809c110004408024021a58000411cc10001e019c8c003c08214a90003b4804a01ee98000c080015b080050300b0b10040080025f1aad5080de2b8e6400cc080587b000354833e125bc0010e01bfdc0012128c80003408005571cf7588024080b01b0006908014080074b6751d8801c04bf30002408006fd002808803609c68400020801ff3100b0880340800283015990804e0813f25002094801e12dc98007808000131c7e38806ca7a630007a987c0401ea08000c1c76de8806c080050b08008e1002eb1001a1f6fb4002e08000f111508080f85d9890007c,
  0x4e39c0032080041901c04080300be52000240802ccf00ea088048080d217002f088052022fa4009286af40005208002e300594c80120204a8002a0802afb08433c804a0871d0004c080011b0ae2b882c0080510b00ba08803c0810967000100806cb16f58002401d7a0002a080019100a6cc800c1b0de4001608001af0118988024ce4f00000e08018c1002c1480ae1524e8019203f30404420801c4504dee080500810e8b004c40803408086b70008b88006464c4c000e08003f5013f7080585a0000001210c644002a081f8c700025880120800ae726694c8086080102b291d48806c080094995c6808004080099b03bb6880b4080060d026eb080180800829002460800e08083dd001cb48052038820011c084f007000188802e080010f047de4801a0803eef0609c880181806b80054080124100328080647612380128176668014a1589a4002e0800fd9001068810e,
  0xa5fc00002408797802cc080153706eaa081480815a430015308018068d60001e01e7a4001a337c900028109c2000060960d3900000c80140845b3900014c801c08001fd36ee8c8050084010b0000a4803c0681a4003408022db02ca8480540800821115464800e01dc30002e02132400140802e39002494802e080254b02397080380804bb3000320800a124b0c0044080051557775c80de03464802dc0804d830006108280027e1002243e5fa8007001bc48001208fc64001e0815a4b00016880445de380022808000530369708012090fb9700001c8010080058138b164800e4d60f000180877e8d000020801208049970036c4805e0800923022d408014321488007c133b60000c5a73c8001859c118002632e33c00ca080095950c92880683a9a4800160f1374003654dfb002880804ee900fc0082f4080057704546880ba,
  0xb9ec9000a80e0840002208006cd9c4cd4805c08002696f8b1c800a08022f70038d080d8040b00015208f23400f0022b7c0028172a34004a08009d9001f88834e0859ea50001ac81800812afd0018bc8100080cfb300423c802a0801433009768804a08008cba5bc14801c021054004808001af00876c80a803126c00020861fb1000038801e08008ad5015bc80240801af3000adc80640807079002bd480a202f388004e23c79c000c17fe8c005c08015bb000e84800a5650c800421a1c9c028a0841a2b0000508018172120006401f3c800620801229000c7c807009b5ac700000c800e080d0150002c880340800b9b00e01080e0434d70001e01bd0c005a1067800484097248001e08006790236f4801808001190392ac806244bb38004e080013d00f6f480400802fdb02cf948026080139d000d60803408002f90b9a48804e08002770068ac806e0646000100,
  0x25bec00540800943001a9c8010146034009208008230102988034b537100044081912d0001188118080003d080006d10fba9006c080007124fd808074080025102207881fc0dabe0016497b188003407e8100026112b5c006008116dd004654805e08017c90af548800e0832f93000124803cd710340066529dc8008a0802c410049cc803c7405ac03ee0f0f60000c080b9ad00115880080841a6d0000e8800a0800ce30013bc806608015c100ba188014440930001608000bf0b2bcc8008099ae2b000014805208004cd759b10801e2cfea4012801a30c0036080044f049ce880be13409400242e81a4002a0800f6700e4c0809e180000b7815bc804c080214100389483b608000a720d380804cb662c800140800dd307094080160741cc0024a77c6c000608004a92c97c0801a08000ad433bf480160802dd3000a2080241000013489c18804a0804b0d0019e48034080016100f1bc8146,
  0x856035000268801e2749b4001058bc5400bc3cf2b400660800d55072808802a026d5c003c08048b9007d5c8010080062303299480c012125400de465a2001a0080102100b560823e08010730059dc804e0800185080037101e9d9025a07b2bc00ee1f53d8001408004a90075d080f035a4d0002a08122530000ec80ee0800049052440802a924084003c080033d7e1a7c80120801b2f00ad7080142822d8003053cdb8000c0800ce3173ef0801e08011c5003674800a6e2da0000e0805f09017824801836d6c4000a0804c79000480807808005d5002610809609d79402a02bef6c033625738801d408001150800607015f9100121b84e4008610d2a000120800fad2f3564809a080006b0274088062080de830046c4806c080078b0dd7ac803c06c1c4001208268ff0007f0802808001d3080024b061501001e08001070b4cb480560832bb7000058800408001b7116130803808c60e9000020801e,
  0x805345018df880bc2e3db0001007e150001808002a108003c7019381000e0809fe500103c80a8080371b0475cc80300803a2700aaec803408847e500012c802a04da780012080013307b96c80728cc13001fa080163300616c8054091083100002c804c081e77900092480780cd53c018808100610012a482d0088a69b0000748010080123703b73c8020080083f05f35c803a080139302ea58800c047e5000300800959006d5081624c0ca4001a059ed8000c432740000a080021d171b64804a080b580004085439b00015080146c24b80016080047fd60e84800208001bb022a688028080003d080015d0bae8900264507f400a096f03c003208001dfbea0c880dc08073c9000b4080de04bd44013408003a9080046900ec5500ee5ac24000b0080296f00e6e08100084aebd0001e0837e080026508004270104350030080044f0069e48030c3a80c0014080094d0064b4800c086374006408037df00045c80265937b00054,
  0x58fa000a616419c0006080169313bbb8801408001f70127a08018080307905a2b0801c0802807025a8880440800761044a70800c080e6390056f880b208000d30800329059575003c0800c5f054bdc8044080e46d00739c803466bdcc003008004690116c480380800eb900714481180811a4f0002c4807e5ad110005c06d3d8005a0581a4002e6e6328006e33b56401120f4278000808002f508003c70082790070a39ae8005c0856f110000e0806008005c9061760800c04542800ee5bd75400fc0473f4005c05fdf400ae72e860006a080059309e754806804585c000628a290008874aea0004408005db027f28802a0819b0d00139c81ea0800a1f002fd0803202aae4006c0806785000364804c07d4e40006080024b069e10803608055f302319c8032b3dac0004e08005ab299324828208003fb006ee0806c591bf800ca44a03c00e60801d5d0f16188010,
  0x81949f000730806645d144005262d120003c064ba8002c08049e50003b080220815be100033c809e093a300028709680006e192c4c002208015c50bca60806e89fad4001204c6a0000a58559400441c334c004803d78c00de04cf5804a409b629f00001082580c9880027608004c103020c8006080144500c7188028080091d00f0d8800c0800c07037aa0803008003a108004930134410036080089b005634802a0f0900001a0805a01005924800a0800cc70afcf88030080487900d06880021769fc0018080014b01c2bc800a080041936d89080300807beb0010b08062080082901994c80120803229002fd880220804c93023c348030020db4006c11e1040018027aa403a208001a301a2f88560080040f041018806015a898006c08006fd002680803a08474f100003c80261d0d40002208662770001bc8060069cb4002a080009d01d808801208032750169748032,
  0x8001330245a0816208068570007d4840e080db110003c0821208001eb015d4c81ba08163c7000198800608044f900f8dc800e41a0800024080226300f51880781f080800060809e2d0008e4802e0800a97278760803609eb8c004e1e42480014080084102d1108010080062b0218d08050081fbd30001108054080ba25002a2880060805bd500f3c4802808003fd0fc6e48050080036d4eb69c80041b7df40062080003b08000b3067e81009a08454d500024c803008060e90003b48032080085f00c27880700cb50800a40800469007e2080420801f011591dc803c4e01fc00ee520458049208010e73731ac8014080a4270010dc83ca080074f01534880020800ac100532480a6080014b08001f303e2390002080095f058f9c801608009a903409880140803941044800800a07248c001e080004903eeb0801e1ee304000816d194004e080024b042fb8802a02ad94007608017410ad0e8808608054fd0004dc80302013dc00b2c3caf80014,
  0x8009771bb4908006080007167b9fc8030080103f02742c800c08029210006cc802a09afc800020801ebb01ee8c80060818101001478804e080a9070015ec807c73172400020804ad50085308036052474008e080010705c508805a2d279c007a0efe00000a0853beb0001d480c608003130ad520805a08000b536d5e480c6,
]

theorem S0 : RSFrame.seg 52065070000000 52065070997980 0x410410000114514514510114514514514514555555555554555551514555554555554545555544515555515555555555554555555155155555555554545555555515555555555515555545555554555555555555555514555555554555555555555515545555555555555555555545555555555555555555555555545555555555555555555554555555555555555555555554555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555554555555555555554555555555555555515515555555555555555515555555555555555555555555555555555555555555555554555555555555554555554555555555515554555555555555555515555555555554515555555555555555555515555555555555555555555555555555555555555555515555555555555555555515555555554555555555555555555545555555555555555555515555555555555515555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065069991808 0x0 D0 7515 = true := by decide +kernel

theorem F : RSFrame.finOK 52065070000000 52065071000000 52065070997980 0x410410000114514514510114514514514514555555555554555551514555554555554545555544515555515555555555554555555155155555555554545555555515555555555515555545555554555555555555555514555555554555555555555515545555555555555555555545555555555555555555555555545555555555555555555554555555555555555555555554555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555554555555555555554555555555555555515515555555555555555515555555555555555555555555555555555555555555555554555555555555554555554555555555515554555555555555555515555555555554515555555555555555555515555555555555555555555555555555555555555555515555555555555555555515555555554555555555555555555545555555555555555555515555555555555515555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065070 * 1000000 ≤ n → n < 52065071 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065070000000 52065069991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065070 <= b) (hhi : b < 52065071) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065070 52065071 RSData.cov b hb hlo hhi
