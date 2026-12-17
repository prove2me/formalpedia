-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065422
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:26.873816+00:00
-- url     : https://prove2.me/submissions/179e268b-b8ad-4007-a4a2-f539ba56d03f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065422. Every even n in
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
  0x8004a90293b8802408009ad0797d08012096927100000c80020808d4100824880188a56c800460800445011f048038084b44f0000a4805e080052f00c48080068af7ec00321ebcf000d608028db075174800c080136d01d394802642b90000340800025080002fd4a28900c0299f58001a080080f00923c802803e93400684c1f9c000a084a23f000150806008001c13517b080980802b6f0c0bc080580800d0f7b6bd082dc0802ff50471a880f8080004fb2253880040800ad92f4c60800c366318001e080586f000f24816408033ad00346c805403eb1c0006080026506c6108048080020b01c900809c0802851084dd88084080041900adc080280800577006090802a9543fc0038086b2670001b480ca08000c73aa958800c08004553eac008014080018d00b8a880123d45dc002a1c0760009408000c5042c4880180805d9500088880380800a61011fa880360605140004804f0c004a080011517fa10804205342c148a,
  0x43dd1c0028033abc003c08011ef000e0480360800cfb048f008014113e18001008004cd1f68d8800c6a8060002c08003adc0bba880b82a4cc8000e0808fab002204803a0b074800120800c5b001704818005ed34009806ecec007608690df00004880f808001f703aef8828c08000590800209148801025a080146b06574c803001edc4002e06df5000b608007bb04e46c801e29b828002208003590076ec8012127f80003e08014bd004594802e0802ce3021e588014080392306dd8080040800c0b069a3880240800eb112a2f0803c08008330090d880440724d00010ab753000060800f53002814805c0e7ddc00600801c2d007f0482d6080e6110009a0801015f540004808000f1080040f011a910026bec9f404b40827c2b000e1c806e6305200060129260001208000b33f970c800a16b618000e123c640088080084100fabc802a0800fd300b92880200873c630000688088,
  0x875a9300002880b40814b4b000190802808070e5000d2080120805f27001fbc80381d99cc00180817fad00040c802a080028305f7f8805208077a70057fc80a80b9d84039027f93c001a0800295008f0080060590b4001e9e597800540800445004870802a0807967006d4c80164d2d10004208003b300587482c6080b98d008680808869c090001e0801d990044f48018082c8e70002f4801e0914d03000018800e0800dc90012c480120814c2d0005c8804003a3380018081618f0001388068080adf300290880ba0801e2b001534805a3dc22000163b6c94000894d7f400c0d5cdac001e18af88002208045bb00036c801e08490a3000048808601bd7c00827e7f3800b0080050913de8882400800161aa8b38823e082947700039c82e40807b9b0030948024080d0ff001d2480b40802eeb06da9c802208003fd0cfcc0801e081190b000144801e080149f1ecf78802c080008908000a7040a51000a0811d310001bc8014,
  0x7be484001a080017501ec58800a020e2c003235f7a0007008005ab002700800c3a17a80008084c97900015880280800d1f00d8a880382ab7e80064080101f008970806808003ad18a480809608033b900418480d80c3c40f00000483761067b80006080078d086f4c8012080026903a96880240800f430342c08030037da000423d6f2c000210493800180800139068d288028080b2ff005f58808a0265a400f2083f1630000e080460800287030c9c8222080014b21a89080120220440032210bf8002a334b7c0066080103d001048804e080c7bd00015480040807f3900660c802c0803d9705b514807e0807bc700b03080ba0c7204013e080082700608080340802e03007d28803e5e5bec00a23c326800be080441704737c81dc080e4710006f480040aa1b40054080069d01b81c80540804b0b008184802011e024001ca0cc440012080013708002390e8171005c0714680030,
  0x7b15c001808000890b1d2c80200800a3d36766c803008030a9000dcc8016095bc800180bb7b8003c03bb20003002b440005008088fd00b3e0806a08357bf0006e480d8088c8c00da01cb9804fe0802f5709d5bc8022080059900cfd88038080008b06060880540808747000d10802410f10800c008001a3127df8804808064c1000628805428c0f0008e0801ca501cdf4803074dda400060801e4d000af880261ea6940082285c18001e0802b6f0035dc807e08216f7000d808018080076d060e10801a080144506e1ac80220825a2f0001c8800808038e1018808809ab28d14001e1258c8006e01e464002e0e0a60004a04a7c400580819f3f00014480c008030b900f4a481f80800f5b0035c4833601fe00019a100f7c000a080015b109ed880e0983b88001808008e11c83288024051380000604b79400660cf8f8004608038cf0149648048,
  0x8072d7001b80801c0802ea500f288837ad0991c02da0308a0003c08007c913cb4880d40801d87033b80800c080179f010828801c03b970003c0daa4800500ca50800780800c0b002918801804a9d80004080166f0ba150802a2237c400020806971002068802893f2b80042026514000617f6b8004e08005bf08cf7c806e08009710230c08046080010f324474800208009eb3980b080ae08017e100115c8126a3da080198080cde70088b8804608002e38b02cc80180814e610019bc804e08197770001808044899798008abc3864029424f14c001808a61ef00007480ee0800b890b7b10803001fcb00014080224f000c6880100259f8001208060bb01d49c807e080f6dd0001c880ba080142f0c5c7c80a40a7ce4000403213c003008008052255c48008091df2b00002c807c08786c1000114800c248ba4000eca1c98006408cf40000c01e5280072,
  0x21e9c00340803dcf0022d4805a037ba8003c0800c9500f330803008a6f0000208162c70005cc80ae11dd9000ea03a8340168aac8e400646896ac002a0818049000bd08018080064d70b1e0802a080027722a934807208009f705c9e8802408005510f9f60807808001a30190508048085c20004e0800119031b3c8030093696900000c80325af88000249469a80010080013319b4c880080800a21c356088090081cb8b000128803a082146f000384804a054aa0023401a198046e081f7bf00016c800c05ff2c003a080006d7522b080060800665027e7c800c56a75c000c08070c700026480a208011c50054f0801808010390226e08006141594002c026f8c00187031e4004e021d90001c0804c99016c0880360800bb906495c800c0d68840012081095b00291080780836a0d00006080206174a0008a0ca0cc002e04839000020803f8b05ba548096,
  0x2def000a00801aab005c7080142bd16800520807663017754801808007eb00351c804a082dd150001008052658c5c000e0800371014e40800c07451800280800359080047f0043f9000242850c001008004bd004c74801805214c00560800f29005be88010d49cb8004a06f52400181670b4005808003f54f36d480860800ce50014d880c6080716300537482082dc2dc005001d2dc00100fd9ec000c0c894c00fe0367480210159ea80264042ee00022080022345d23c801e08019330da5e080180800bcf0bf9d08012080018508001c90263f50002080571f012d788066080753b0002748046280350001a0830037000974804608000e52ab6108030059190002a03069c003c0800035080006536c66d006e081a9d50001b8801e08028bd019ce4800a0820ce30006188072080300d0005ac800843bdb400660802185016318800402a93000380802e370ae4a0801c08004cd5e35d88302,
  0x8073210012c080660804b5900177c81220bac5000fc6eb61800e20800529aca4cc8054b31204008a08027ef000b888030782238001e080c827001a7c8030080018d01152c801a080684b001028803a0801229006b7c801e0806ae700d15880c808062fb00aaf88156080114521dd3c80e208001eb02aa08820c08036ad01fac0800a0358140050089ac510000f480120801f510181a8801201a89c019e080229f10bcc8807e0209a400400f4fbc0042080006d02488880a2041754003808006a108007f700272d004002bb0c001e0803be102e278800c0803b9f016980807824ef10005a0800089024d148072081ec5f0004f88020629008002a0dbb54004c4cc29c0002049f48004008018c705f628839208032770284e481d80830ebd0008ac800c58b71400020800119080076100d8890004080028300ab3080c808008f5c67e40805a081084300077c8004080271700129c810e081ac990005b880440353e00048,
  0x8f34cc00c20800133080038b00d239001c1618e0016274247c01b2081c8af000b38809c127100013008020290037e082a245e4dc006c0800e8f0292fc80120804c7f0182608052086e05300012c803c080f743000654803c0800641002cc4803e085ef270000b08010080c3010005d0801e080a64b0039b480840801b7f05bdc4811c28800401126e6070000e080083f00916c806c6d397c0016ac2db000020bff740004082de530002ac80de0847425000078806c0867571000150804a056aac001c08003c736110480ae0e8a2802060d3dfc003c08018f50022ac800c0ca92400300331fc004c080336700294c800e27717800a003346801be080076d08111c81081491ac001c080032b0808a4807808013ff0497dc813408000df80015c81560ad4d00058080035fa56840800208014e70065a4800a2314c8004a807a4c001c06a3bc000c1095cc0042,
  0x8003fb006bd082160b0a240080321434012408003d77f250481160d41500070049b9000540802303019d58808c080013931981080be0801d2100134480c81b7d8c002208028bd02e320807a05389c000601c160006402c5380090113508003208010511c847c80363a9c78003408003a905d48080445ab6c8009c08036e3009340812a08092210028bc81462884a0002408000bf0937a8800a377244001e0809d3d00019880aa09aad400f0080215b063b2482260801afb0030a8809602b98c00240800c2f0189fc80141a659400a2080078b16dc78801208002d700dc64800a041eb0002a2c0eec009e080002908000611b4221000a08f0fdd00003c80a80801fa5038ed480020829d1d000208808e05db340074083b3c000c081c2e50006a4809008004eb01bf64803603371000346b794800960885c7500012c801208003df2593f8800e055ef40010,
  0x83316f000108803c01eba0057208116510009ac81360801f67000c9080240800b3f039bb880360818625000114802608002e70b2f708028883b00004a14679401da08200c3000188803401fef0002a080595700f0cc8008388f4c001e0800c110167b0801c0807969001188802004bb68004e0789a4001008341f300027c803032aa44003802f81c00600804513033c8c8030080013322292c8016505b600092080026908002ef00f80d00520803923007c08803e08f4d6500005c833a02f14801f82720e800064dc31c008c02b3540004d0d2440026083e96b0005c080e808051c100039080a4868f48005e1806cc00981876c4001205664800120801951002d8c8016082c8ab00010880300805b01000618803e39a2f40006080bbb1002020800c02429800340860d5d0000608020338da0002226a5c40006081d4af00057080080db4400148,
  0x9319bc00b66f40100030372170002a08104990002cc801606e070007802b5600042080062300378c808c08013f31b3c94800401b5340026080587b00b4d0809c0804c4b0054f8802a08001eb0a8ebc803001d7ac001615f798000c08051f7009a80807e0220d4000c080026b007e54814c0c1141300000481ce0eb8080046414594001e3af590001e525324001207cb900048085f0150001808024080004708000610e5e4900182764c8001208000df0d2f6c80b6a80038021a0800161899eec803208041bd004fa080a6080a21300261c800c02207401c4488684000c6b19d4004c035afc00440808491000dc4806608010210743b08018080422f000ac080720800f31034a54804608dc1410000308042080046301299c801208058df005088802408b0e0000c8e7f88007208035d5003a7480b0094a8400180819fc900088c801c08005db0117fc8042,
  0x800e5d45b550804a080f0e3002f2c8042080136700575880540812e230001d08004b5cba8005006ab28002a080101f006b6c80c6244f58002808056830079f88006084f8d900006c8056080013705fd20800408055b1004f98805a0402fc00c608022750fcf78832608ef75b0000348036080119b0224e0801008001df140d0080240809f2f00d0c880085c44d80034080028700b640801408017f505b058806464c4100032307ccc02a6041ea0001e081014b00016480d01289dc005402c694004e081986500018080743c00f800340899bdb0000f0801408079930002a8801e0801a1103a3f480521ed9c8009808011592ffab8807e0803d1f005b7c800a0800e350036d880440279e000400805a950227a0809c080024b011358802a080052f10c0d4801808021730450fc80080800397235d6c800a02f10000120803983007cec824e02fe400454080c34f0001f8803808029ed030fc8807c08001010bd1b0802a,
  0x3beb001f208018fd006bdc806cb85a74003ca914240008a022bc00421d54c800780ae42c9000008807c4398c0001a08012af002824803c033674003aae5ca0006c19b6a8000208005173f599c80060306c800a2080477d0012d4805208015f7002d9080a21dab0400c608001cd07fb008224080033b01470880540800d3d579e3080063341a4007008273b90002dc801204dd00007a269f5c017a080c005002a0882bc08000f12d41a0802a313f140074314c0c0022bd9c600002080468102df74809a25a718000208006a30060f48018080064905acf48054524614005447c4340024080062f0095e4805e708ba000065cdad40024080032b088bb4803c02db34003c08001f70217d480aa08013d500149880ea10c1a4008e01e258001808002f900c0d8801e1874c4003c0804b07006b6480240e4ad4001e,
  0xb209dc004218e00800660747d400ee1f9c20002a100003d9c78cc80ea0800bdd01c57880620800b9900311c80481445b4002401f4b4001608ae7000300800cfb007170802a08008230a191c81aa080908b0003d8807206782400a208000a7860ac08044052f18001c0800301167880809e0803a63006104801852a8f4001e084e91900008880e4088cb8700005080a80859a7d0000408142044c64014a0aa2f8009601c7640068022cb400106b3fdc0014d0d6bc003c08d284003c066fbc000c089f0d900007c802e6eee000078084ea5b0000908032089e9e1000034802a049d6800960801e8f086c548022080058f04f2a880e418672001640a069c5000008802a19210c0028370e9c0002080890b008f90800c08005d1182458805e4bd4ac009611499002666f1ed400ca0800bc30afd10809e085cfa70001348052,
  0x815d49000818801006a338001808008f90020e880123b09f4002608332590001b88028ae14880012a7526c008c21777400ae0804e53000c20802808000e903bdf081f2377814026a0804ccd000dc881f80800ed10050b880a80800049671088806c01e90000382466b0004c038bf8004e08574850001d4801406e434002a0892ce70000a0807808070c7018a10804008618e3000030800608000ad08000ef49c26d00622ae120002a3329e4001e29a8b00030447fd00018080006508001990693810030080048b0708a0803c0800d8d00ae388012080586f0090448066089ea490000288036080b46500020c8090438e84007803457c00520800b513499c8802008003f112bbb8803c080015d0139608034091158001e093aa4006e513260001201aa4c00c005812c001e03c38000280353700032a9c36c000608001af00d3408018080b4f70001708102,
  0x8005cf004314809c01d04c015208008ef03854880160805b250014dc8068081a43d00118480822b4ec8006e0800257650e3480be0805e750010b0802458e73800140369200028080033d0130b0800208106c9003134802a071f6800722a3c7c0136080020b009ac880b40800397017f408050100000d1aa760804808003d700ccb081a21480bc002a08009f709a30880480800b2d0020b8806e081a7a900083c80960800b570124608084810298046001f878000e0ca37af000004806408001510239f480021432f0004e0ced64003c2105b4004c2a28d4004208002e7ca8780800c0d624800960801aa7002ab480a21339f800360839df30000cc802008ee675000064803cc577540022080004f03e010801e3e38a400180803d3f000a2c808c02b244006608014a11aeb4080720800d0100554c800a080802100c768800e080337900604c8034a1322c00c62cf5f80038,
  0x3544ec00140800af100641c80785f8ae400043be2fc00f2b253700300a251b000b408afdad00003880dcd38a500062d55a5c001e08003b90b12b0800c0314a8000a134f1c00a8b88c9c0210113b74006e1a9eb8001e08023350e917c8052056bf8002a135324002a02d3300012096d140050814f1c002a83958800ea05434c00162d5d4800a2045e04007e0802cb303b568809c16ed800248080150b0218f08010d42230004e080155f00c984803e0a38880004080406d012db08002023d5c0078025bac002a02e0d8003c1a72b0000c1e4688003a4d241c00480801271051da480fe0812c49001138841408057610221908012496fc4001c082ef0f00008480060199c8006c080333501449080060815605000a5c8036316ba8001408012bf012e908106,
  0x8007c900333880720802be700223c80100473dc00720804553008850804408004810165f8800408001f3069180805a06b73c001a080028d08002e7005fc9001c08011150f13208090040a40006629ceec00423ed4b00066080016703c86480020803071003620801c272238006c11af30006e4e460c000a8165a00008057370005a084161b00038c80400801537047b14804e08128d70003c08078080010108001a50b649100320801051009434808208002330800397008b39007208000c508001a30369e5000e0801a2d002e58800c03ddb0001c2a33780042080035908005930045e5001e04ca280074080056560775081ae080026b00783c80f008a365700003c81340233440052080026901420882b2079374005c5c6ddc000608028db00788080162f9f7c000e1bc0c800d0107aa8006e01b854003c080018d08a2cc8046415db8001e0618fc00129467b8000e080266500a5048004,
  0x800fb506f01080b83beda0001e080684d00d83c80140802b3300059c80940808a8500fb0480d21800005dabdd0816aaeaa2c000608002e315ab5080280800d031212c08096027dd400025809d00076021c9c004a0a44b9d000010802e2d1bb40056052a18005819a50801a008000fb029678814a080ab110027bc80420f878000cc0804e3d014e78801019be8800240800c95001680803c080f8dd001068801e07506c033c08221110002ac80a21bb25000660a6b86d00000c800205fe4000180800a49005c50807208009fd00308c80160800373005d0080aa2feb3400280800ffd00249c802c080075107e51480240800d1300e41c800406fd2c00960571c8004a08001258c83e4802a0800397006b6081ae080694700714c810408297a10006ac806008003b38b57f4801602b290001a76060400420bacc80018854ea80040821268007a0801da500104c837e,
  0x800ab50173c4801e08016e50742c8800234f76c005408037030009a48052080010d0250f880260800b150a231c818c08000350a81fc83060817d0b0011c8806a0838c6500024c80fe1906a8000c080028105e100801e0800a75015acc8004080161b00717c80246474cc0020091a3ad000034804608011a74606f880620f5adc019808000b3080037106812d002810469400b4027d7400020496d8002a08c26d5000094800a52a430001e03729c006c08012af0070bc803609a6b002b808396a90001e0813e05604c00360801bbf0af18880ec343d60002e649dac00c80815583001e3480240800c2f00b0a4802a0c1fd8005a0800a97001b348078080111501c6e4807e087cc51000038802e0801565000f8481ac15a65400de4449e800102b711800d4128d80005a171824004e0809a9d0002308004043308005a024b4c00a808da5c300006c8042080194900342080c8,
  0x800617009df480280802ac50016a4804408ef5eb00001480040806ccb00b58c801a12c2a8006408000c53192008012080d0690001d480664ad030005a021c3c0008022084000a183c48000e04e67c000c147b6c00220812a7300024080420a9df400ce6a9460007808057050304d0817a2f21d4013c02343c008002fdec01840808edb001b6c817c0827b6f0000dc80360800cb900888881e40800107021db0802a080586d00a1f480480800b570085ec801e0801f91012f308006080c577001efc800e082e9c90000f88034080205f13ffe080da081bae7000374802408c4f4000a0df0b0009816fee0001c0801c73006b88808c0807361004e1080a60fb634015204546000245c23780054080009d08002b301af51007832c000003a08000c7151b84813e08000c508000ef02d571009c08007e100c978800607202400141c370c00940801feb0233c4806e08004eb1341a0805e,
  0x44d90006e080346900169480403601bc00e408016af00e94c801e08004cf05e4d0806c06c9a8005c0802a13005c60802a07a4c400280800e210096fc801e08000c10c39c08014438608003cdc1420003c08027d10006f880880832d5500007882be0800c1137110c80c6080267b0011d0806c1fc758006e043f840006299710000609ef5c00ae0807d0900879880100802f8309dff8812c21fcf0005c3256e800120801c8d0a79a4807808006d9005a8c801805c90c005e09767cb000018803808142a90022288064aaf8800036080a22f000b34804a0800623003b808384171c5801ec263320000409a24800060800191014bec801a080003d111188803c0eaa60005a08dbeff000064805808030d7003234803e0806e75007d008004080041904da788006080afd500470480321b6e08005816d688003eb223d4001608006fd0228908026bc6d940084,
  0x824f070001d480f2080090770e0e080840c0f98004231c1840072080055d0119308094350ef80008046378000c03c0a0008e4af73c00920804e37001160816c0802ba9016f688020851e8800240d160000c636c7e40036080357b07c618802a01c4cc000a093de0004208020ab130fec803608003df39fb10801a8bae34000c082ca89000094810e08133d90003b8820a128714011408002ab0182a4800a0980580026086e53d00005c802878aee400840801f1b0cd4c4803215c89000706a22d0009c0815ddf0003a880382fcf6800c408332e70005a0802aa5d224009201e81800a0117ac8008408012532482e080c80803b81004c9081240801727005fe88006037eb4001e08000a7301800803e6aa1bc0016d0f518008a0602ac00260801ab9042b4881560dbbb4024608003a136d4c0804805dbf00010,
  0x804d9500262c806c08085db00f874802e08053630017a0805008012370d51c08042021164009008152ff0016cc809a080329f02c4d8805c9fb81000c6081ffe10005ec8016028f9800560e1a3c002a244a0801a204778400f8080076100cc6481d808004fd02b23c80c20644f00042085023300008c80040800e5d087da48026080036d602ba8810008008dd0cdcc8805a0806d2b00237c80740800c6d18c68c802808111fb00411c81e001ab7400c64707000002073e4400421911f800126861ac000608034c90051f88022248634001a081f633000130801c01dec800200804dc900ff888030191af8001e080259d0d5e7480ac08b990f00008480361efe2803ba0800a99001d7c80f0052e2400086389a4001e08000ad014f7880122f8fe40022080187702199080320330c400e836471c01500800095023604800c170244005c07e59c0004,
  0x11b5b401220800c9d020d408006761194001e1d8e98000abfa4ec00064f3cf800900367f8001e0a594ab00000c801e1578c0000607b3840068bd9e140162081165d0010608336084cb7f00004c81d4080db91002b9c80240807861000814801610d178003208000fb0800283046ec5003c08031db05c38c80700b3064000c02877c00124e16e0001a1b69a4000a08001b10800377016ed9001e17f574003608012af085cb080420801fff003e4c801808028df0009cc80968395b0000c08042230026b880380803ea100abb880289b03e8005a0800641006234801808012b3000ccc803699313800b608009c70098e48234080077903671c808818f54c00360809b8d00229881460800355a33d7480b207cc0800d80610380078080048101ad18805a0342b400260a8dd1f0000088012bcb84400160800ce50f4ab8803c0800049080009503db01006e2dc49c0048,
  0x8004930ae13482d6c45100045a0d3764007208000c70800833019d290084c515a0001a30d3c4006408f994000c54588c005a4b7638002608002570f5d5c80489a5994000a0802e97008b088038080052908005cf002bd90070081dd8b000168804a097c98700001c803c02387c004e080a2230013f0801209202c000a0331f800540801dd7142b308024080010d015018803008032f900e29880540800065146580805a0769a4005658ada000220800cc727ba6c806e08004e1629000801004c920009208017e903932c801008001c108001fd019b55005408449a50001748092c19990003a17e7dc003e08002e700802080a20bb1b4004610da300512080f68900053c8048710384002a08000c10259e8801e080187f0094dc801e1b4ab00010080059f00ab90808a01e8c400360816d8d00111080b608001190fef5c800603f9f8002a225d34001c04a4fc0174,
  0x661c180010c0a2d800120801f49007e3c800203a57000d02419b0004215653400ae14c190016a463fac006403aa340050110c9c037e080095f27fa7880a808070ab000368801608001a508003fd018e1d00420802479055938805c4e1e80006a08098bf00159c803608003c70291c0802408057230003d8805c080569b008d4080220848be1000114800e08002652c21e08010080029500864080300802ddf095460803e1d9834000a0813caf00345080442e5218012c080181d0c1d50821a0f1cd401520804c2d003dd882ac08061c901c3c0801c1a38f80054080018d01b960803203008c0010080052701b8dc8030118ddc00548cbe5400300800859ae162c800245d07000d208153a7000fd48006080028700b6c0805a0846abd0000a4802e253770001a5c96e4001608009070034b0801208934b700003c80124d7888001e080073721b49c800cbb72a40044,
  0x8001b79f738c809c02ba94009608084130005b8810408007b5379ed083280e3e2000f2082915900019c80b28cfe68002a0803c0d00174c80141c4c6c000a10e108002c03d1f0004008007bb773f10806e0800fad0569d48034080035f0058a48078b68f2c001a03fb38008a461bfc00961f31680022080b5ed00681c800608004c106c73880680805e2b00d7d88006080266f001fdc80365fb0100034091b78001408010211268e0813008006850032408032080ced7000d64805a01f4a800544bf200001208047b10057bc8034a2d674005608010fd0c656883840806e450007c082ac2bd368000a098b38f00000c80060806ca10074e8804208349670000548014080285d01f084800a6a9188004215408c001e132978006208008291102fc80340801105096a8c80cc0801253016dc4806eadf33800100800a1f0be758801408047fb00032080480804483017350800c,
  0x819cd3001af4804e08b7961000018803608007d3319374805608019310038b08084080011526a818821008003b30105e8800c080025700997080d025ce90003808005cf73ce208058adf730007a0806493001454809a79cd8800b03995a801c2080adcb00031c80220802e3f001aa0801e332e74001422ab1c00400a81d4002a18c6780038bf1508000a0800617085aac800c6ed3fc0066080001f22080080540803f0b0020b88078043f3800aa08000e9d48dbc807005184c008a0800859034e60800608016bd0013d48050a6c8d4003a0732000002085462f00002c80880800b99009f2480ea0285d80014080251900115080826e466c0038080abaf0005b480300ba0bc001608003a908008dd005371001419b158007c022770004222787400e6080080525f580800c08053db026c18808e08010f12511e48024080011914eac4802620cf08014408170ef000170806a,
  0x4a52e40018080326b0391ec801a08050710004188072080a0df000b6c801e08021d7016a7880700800a210499f8869c0815f670000c0805c080260f00063880421dbf6400349f48b400140800e3b001ce480061e74c80070080a9df00016880087c9a080028043db800180800cb908a37880740801efd0084b0801625e57c0012080018d00f6c0802c217fd800280802e7f021828800c049b00000e7201c4001e1f4678007202d0f40016100000d100001f2bdf29005a08012af0024fc803208004b101e8808042059aec00180813fff00230c80ea048548045a9bab34035008075890003d48004080094f0a6d3480620805cdd029cf880a64476b40002080e6530002f8801c08003591c39b08042080006d08005db02bddd00360809aeb004260800e080359b000cec801e08fc787000038801c380000357a0d080120827f910005c4801808071c300a1c480380800e090023fc801802d70c00103518dc000c,
  0x806db10007f080240805827003b18806c4118f0002e08012c1001f4480f2080121f01117082440800281bea98880a42b7180014e082cc51000054826c0800c77004c248040080266501c9ec8048080222b000c24807ed82700003e0e3054005a23f890003a08087bb0001a48014204694000a1291200072080067900d80c8030d0cd1c009608010fd001ad080205b41b000ea12530c002a0800265bb073880760235bc000e9f82c00006286294002a0808f450128e0800a080022306c96c800e0800355125b308012027f94005a0210f8016603906c01fe080074504ab508168b924400012082274b00045c8002056ba80048332af8002e0800115013674807e08008330060f0801a42aacc00720809127001948800aace864005001b7dc00760c2148002ab7e7540134080055d0215248024081d5b7001bdc803c029f740010,
  0x5efb400180843123000044808e08005110445808036080034738577c80b008001a3018034849283edf00078080094306092080c601af0c003409e6f400180817065000b4c801803dcbc0012080009701b288801426e30000040809fc1000918801a08104f9000a64800ab595f0001e1e2364001404e584006406050400301f00ec00900b3a54000808038530089e4800408302650000fc801e087481900003081f808004270035408036080e143001164805081742c01c002e2fc007a08cb7ad00004080ac0800dab0eb728843e080079d9fe214802a0800f67092b988044080016728bc70808a020edc005a080281f00b0388006021604001e083ecc3000380802204d34c002a2a2da800500802e19000848802a0801de1000d4c802a080022d16c5a080280800be100c8d080aa386f1400400800b8900651c80420e3a18003216c054004208021490176b08030,
  0x804831001b60801e08025cf001d1c801e0809733000498804295cc640168080316d000cb482ca0e1fc0003004632002ba08004a35dbb84804c0800eed00abe480aa08002930800581007e81000a12afbc00120800fd301f27880143aa120004203930400400809ebf00246c80061bcff0007808002f9049560801a1e4e44004608015110107a0801a0819d4003c08052c7003b9c80121d8eb0000c080403f023168805408334db0000d08096119fbc01c006bd24006608027c50138d8823a0ac61403c60405d8001e0260ac00fe01a7e0001c0800679003e288044080002b0be960800ab1c114003008003b905e98c800208010bb001388801808001990188388072c153d4000a0813ae30000c0803c07def800020800e570080fc804e0ee3d8001e08008cb007ad4808202b9c800380a13a210000088030080013d02c31880660807c93001f9c807c034aac0104,
  0x8003df0044c4800c080009d08001b10e1b05000e080015100c518807c1d6e8000200800107080018d1705c1001e09d0d61000014806c06518c00520821fb3000078800c0869fdd0000908134080438b000b18802208000c5451eb480120382e00024080954b00ab48802a080025f06af2c806c02dedc0254177be4054609de0800040d9a10002c01e27800ee049d04004e08017d50248a0800e02a4fc001e0807eeb00779880640807d3900150080480800de5198ab0803808003ad146e00801c08046df0101b880180802c17057d988002a71e5c004211d230001c0815683001c68801808151cd0001388030305b38000c030630003c722238001a16c4a40028040bcc00065936580026080a7d1002524801e08003e5129e20800a04557c009210c9b80018061268004c08052ab0019e080b43ddf280018179a48004e08007db00e4fc8018080092f00d434804e,
  0x801a0501b350819854a16000160868c5300021c801e0814167002d78801e1000011318ef4c01e0800067232800800e080099b00c7e480040800b5d5662448006081458b0007b0805408004a3006d688126080071f019224838c080fc4f00042480d2080370300e56080d208152a50000dc801c08037a9000abc80540801bd10047c480020c8b4800220baa8c000645a968003202b13c00a8080580d007dd480160812b230016c88014081e5b70007c080066151ac0054081baaf000314801230f238003a084f49500003c8048099344500000c8048080035b0791048062094f1d300001080960826d53000b24802a24d13000b402174801800db8d804260800e2771d2d4803039e2cc004808007cd150af4802808000fb044bec805a05683800b65f5624002e0197a0002002026000ac080096b059c88806001e1c8001e0810e77001fd4802c0827fc00640803095005a9c805a8b35180006,
  0x8004490533f080180254200052080019900dfec80620ae00e700000880060f6254002a1fecf800462c3ae40096529fe0000c7c55b8000c7a793000128434140026ce1d00008e034cbc008a080cc230004b0808008006650fa45081140289780036149ee400220800779092a7883a40800745004ed0813224011c004008000a30c68c4806c059cdc0006080c51b008bf88014080013700c2c08006aba18c00421df330007608005e7043dac80c00800593019cbc80540800fa30f1d64802c080147133a124801e088f53700012880420ae1540004565bb400660805df1000ff0804a29c464000a0826db50003a8801e083bea900027c8054147414003602d6480014064bd0008208013d927f95480ba040a28000621e3340054080067f1c66bc800c0801f670bf70c8002083fd4b000358811808015c1040818801a04a29c002a,
  0x1988e4004c0801e0b0b6db4801e0800313032af080480800a7f00f180801a0a8a54006a027f4800307a4a0800300820ad300025881bc0806f2f00ad40852e3b8fbc013e0efe0800320801ec700a4d48054080102b393844802a66a868000615f52c001817264c001e080220f000e50804c080009d02a558805c07b2c00028080101f015d5080800840e8f00005080160801d5d00bb1480200851e330002748064450654001a088ef4b000028801c0800cb900bdf080aa0800a99ae40dc801e080263b03254080360801cf904c45c80e809c177300000c80e008086e9014f44819c0800059080017f030a5d00440225f4002e2763d80008080a26b0002d880304c178800dc062e80011c0806ac90008688058c45df800620c5a1c003008078ad010fc4801eada8a8026834d4480150c5bcc8001e085867300003c806208111df000458800a086516d00015c80020800cf10037f08030,
  0x80202d001148807e0800d852a2f2480d0080112700413480663455d000f808002dd05c84080280800b9982d0d08002b1475c004620436000020196c4001c080021d080050900b61d0054b76b04000e0356e0002a080059f1e0dfc801c0dddfc002a080000d0800043555001003c08015053630a8808c08000d30800115017931001e115684000a10000a367a520800ec0094c001c024204000834cd44001c263ab400320804109000d60800c08056d500188880360c09dc004608277ed000150800e0802b270c607c8126080031300558881a42c5ae006160466a4003e0870655000088806c0801bd10d0ca08004080183b01fea8803c0c1c2000121cfecc00382ca10c0018033afc0012026278001c168e400014080332500e168801e8cc10400e2080175d020da8802c08ee2bf000040801608245e1000f3c80500af58c00220806fbf001830804e2220240098,
  0x8449500080711b900010132ab0022a1c0e8c004608000d308003c70210f1000c04a8f8004409f5f0002e08001190800259016015001ad26e0000300800d2b00c6e080a6080098f0cc48c807e13cab8006c1030800240080011b085e00819a080044500592c807208079390062d8800a036444002c2035cc001e04e94000120800eb70039448016160ef0003808022bd00ef80800a63bb14002008003f10107fc801670740000bc082dcef00020881fe080031308003ad0191cd00e408000c5040da480ac93bcdc008c042a7c000a0675c00054080a5e9000888801e0824a19000714801208b686300001880145517b00006082a41f0003ec8006a9b268005808002ef02b6f8800c048690001e0800fbb1a1e348030152ab4003e080026500dbe8807c08095ad000ba0820c08036e300aee882c8080078b1276f880e402439000d8082b14b000300801408001c104d9088060,
  0x8010a342ba2482760858907000048815808003f576911880180836ee1000748806c0802975007df0801601dc1c003e7f2428005405e940016c08030cb00cfd88276084cfc003e082e3cf000400801c08006fd00ff18806621f7ec002c080011b01da4480246ebd0c001e030d60007c080a9a3000cd88036097499700000c815e175600001c080089f009b28803e08044530420ec802805000400420800ae502e758804a0489ac0070086b7f7000054813408006534253448070080031309792c812c080010d8d4e54804a080bb6900347080ac616638000c072a20008008000bf08001b10317e100ea0803d9d00281c801009109dd00003c80080800dd30026748004080c7cf005d6c80260804ac500156880b202a47400c2060da0009c01c20800d608006ad034bb483780804445000384802002941c000c49e104003602e9880022024ffc004408017f302e43c801e08006a30c14808028,
  0x859a230000a880060801499008afc80541771d4004e0864cbb0000a880663c8e8c04f20807361000258803e03778c0034109c14002481b514024603d32000020801391001e948018afffe40004b2f224005008003d10498bc8024275b1c002e48642000300805bb10027c0801a080097701e07c8034082206900038480d460b3ec001201df38007c5158200056084c4c000c08000a30800139068b4d01ce080009d08000e3091e81015008006c500f0a0803c3168e8003408009fd0fea00800c03e658009e0e9b6401360802f4d050340811008041ef0071608226875cf4001201bbd000380817edb0022c0800c0c78f80028080015dadd79880120811a7300339c801808024d9026004800cc579b400245df69c006c087161d00018c802a3c9a38004e080020b00ba6c80384f03cc000a10e738000e0a08a400ae8430200016,
  0x1bc220002408001af0135c8802e02496c004208017770a7058800c08c09a1000060808408d1fb900001880f80812b87001b68802a08058f101816c80600800269a8918480300801e0102e564809608002e30800443005019009c08002ef0899f0802208007f727caec807e509190009008010f10059d080020a9e34000408000e923b314809e08106450013a8813e138e54008a18eee800a607a7cc0006080551b012c00800c0812adb0010388042624d44000e02baf8018ca457300016080006b08001330265d5001208002392309a0800208003b9216e8484fe3bc2a000240803e63049fa8805eb4480c003c0818c49000984800610c308006803a1c8006497fbc0001e08306cb00006c801e080341b0102d8801808000352a4a288006080a75900087c807401d17c0012080008308000f1034101001c0802615003e5880b4b3af60003e05c2cc007e6b4ea80010072d380050080ed370001288028,
  0x31c980002080d03d0006dc80544e95cc0046080035f00bbe0803e01cbc4012408147070003e4821e08799f3000020826a08006fd05941c809c12e32c002e040698003008008c3c528488056080139f0042d4802203cc180012080824500030c804e037878000224a52c007608272750006a88006080052901bc84806805c8ac005e0801a510176a080200806a930075208058080074f07d9708048080062b0199208168938670007417a54800040803a4b000ae0803825f5d000660352ac006608002e703b36881480865e67000048809e1218440022489a08003c080045d12fdb080ba1a366400a28b1d18027805ee3800281a69e800060805117014b2c801e829a1000aa08000e30a5ab4802a08028070057b8802a02f5dc000608127630004d8800c0800851040ed0811e0893a9700008481a60800f5b200d288004080082702016080360b790c004a,
  0x8005cf243864801e0802ba30471908086080302900631c800c08e05400420a5c58003408008bd006960801408003e500ad388012be1cfc000408001f7010b24805603f8e000126b1fc4001803acac000603f64000180806d39000770800c925088005a08086170002ec808851d1dc002a0801d4b00b52080ec087f51f00006880221765140024080025100c78c8020257b6400fc08dc0f700007c806a0801915039ed0807a0801ab90083a4800c0803b9f0008cc809ca906cc03fc3665fc007e0800af101c988801c080229102f88080261d4d7c000a063ba000ea08220db000c548006080006b02f1c0806e038c0c004e4989b800100800cb90beff8801805fc28000c21e3a0001e06ef64003c08027e30006cc8032081173700359880280803dc102cf8880120bc154003808213830000d4809a08005db010e90802408038e10008b8804e3aaba4005a,
  0xa29f080006a6165c001808067df0181fc8028080e25b000204810412589400300824fcb00037c801c080e0d700012c806803340c0036c6cdd00010037a70002c3e907800041243b0001208000950800133036a75009e089116f0000b08016080014b080bec87142cacb4003e075b60002401c2280018088c28000a083579700048c800e08013ed002f18802e08000b3042624807e080004fbc6a6080722fd59400240800823cc02f4801e32f0280012080151f03d6d4804a08019930038c0800a080083f04c32c8026081f4d5001720803c0802a130259b88028080020902d5288044080006b85b8b0802e0a18f8900000c80320e1dd000580715e00012080006508001755def1d002c08387f10002b4803c150b24003c080074b0066ec800a080366d038e2080140800445049e28801c0801369001bc080da0425a4006403fb4c0366080002f1c018883360a296b100000c81384a91540018,
  0x80118d0035ec804608022e11318688036080017f237264803c0800a750176dc802a08004816abc60800c6954a8004208013d502fa548024080035f07a124801a08000e9080044f00ff290016080166f005db4803e0275e0005e03ce94006e0800e21005248805e081449d0000cc81c40d862c00c4081352300279c81d60802a7300f910800a080038f598c74803001eaa4003e1798a000b80800907025d108036060f9c000e02ff3800587854d80008074ca800060875cc004042fef400ae081ceb90000c080b6b4e5f4003c34b874014808038c901da54803c08002950441cc80120800fd100fc30802608000670b49bc80b40f707c000a03e8f802a00805147024f18821c081b7bd0000f0805c0898e8004e08145130017d4806608003970255508096080042d0047b4800a027390004202067c00201c811c0096afc12000040800d87372ac880440802033134230800c,
  0xa7399c003608003970371c88108607ce8011209ae11100000c813e019848030c66c8d000680264a0006408000ef00fd6880e49b17500056080023901d0cc80060803d0d038de88030052988017204f9140002080549d00241080308a7c90001e1da97c002e06c1f8001808001cd0800557011bf90062080079f043a6c800c080e41700284c801206b1e8002802e3380030100b480048080210d000d98808c54b23000040423a800f80800a7f035b58802a121e1c000a365850000808012d1019f60803c085173f000038808808001cf00b808802c6ae20001d4080049d0b3d588366084c3f900024481ce080b69b000490804e08005d10062fc807659f0580024080658f0002a080067a4504002a0801537027fc08006222f0c002c08005cf57f3d480966a82f0000a4296fc000c040cec002ca2a9b4001608000650b4780800e,
  0x6227c00060420b80030082f3d5000298802a02b73c00ca6c9ba0039e0832cc300012481320880549000040821a08e5b9d00002480080c14e40058080079d01004480367478a0001401d138005a0c4c75b000004803007bebc000a08003df01581080121ccee40018143c7c00740807c67015514806635c0c8000c08107690001d0804e080295d06575c801e08002ab10c4f8800aa4def4001e0800a930779e8802c054f50001208051f700070c8076080012508001cd07eea1001e08001b701a00480ae080029560f468844c0800a6715b0908010080215b0c549082ba08006170043ac809001aadc000c0907bf700001c800410000290d16f4803882001c001803a20400460428700020270dd0001e08001df062aac8012388610006607d104001c08165290000fc803c0812f3500087c801e0823d3d001128802408019311441b0802c9e4c980016080174100846c8014,
  0x5cf44001e08fdb800164a5fa4004e082fbc7000690805a5894f4001803d23c0012b0d28800500821781000088800a083e6b300023480442c171c000a1d48b8000c08000e901926085460d07ac013e080290308fef880320e572c00363f0668000408004930800581006f01000ed8fe54000c26d6f4001208002bd08003a9022e69009408001a37c8a8080622c5d5c00b83e9f3400c608029d500b0408026114fec00060b25b8001808005cb26eb68802a060c340004126b04006c081284d000ccc80500804f63007d448058080305501a5a4815202e57002940818c0100015881d808001bb017fe880fe443224003a08006ad3fe74880087481c8001c123d8000cc099db87000018806018dfc8000e18758c004608065e3004080800608011ef2573ac80140803215003ea48028af53e40114a3dba4001e08fafab0000188032,
  0x8007cf003d74800812403401000e387400360802ff501756880e6082169d000b6c80e40801981000cbc80667c99e801421c3f8c000e080052f006698801e2348b4002a0804bf1006658802817da68002608cde25000044841e080340f002ca0803803019000280800c5b0df320802a40c89c000208000952cccd8808208010510212c4801a080083f18299080163ab54c004e716868001801e108005a0800101014454802404368c00200803847013574802a08fe479000058802408014bd00a94080a60b2644003809a9ac01620a0ac001f8044b7002342d7958002a34dc5c010c17c844006c68b8fc000c08060e900246c80980801ba7004c84804c0809f890003fc80440800829007fc48010078d440006d7811000861e0674002208059db0018c080180804897000450800601d6940006080015d0acbd880860800b65026be4800c,
  0x820c1b0000ac813c080fd550003fc805a0808d79001f688206057a0c000a0801a7b001308809c0805a110133e080a801e81002580801aa7055260802a08003fb08d5c480500840e9b00004c80300af11400120800313007f58802adb68bc000a08039bf01548080243791b80138082398004403a3c0007208004d500febc801e080341b027020804e0800e7100c38c802256cdc0009e080786d0058dc8012080294705df208018080b951004cd0800439c078008c080a10b004090812c08003d70148a8801617eddc004a056b880028080454901a6b880bc01e17001320800f0d0064fc8106781a4003a405aa48003008001390377a880540803b89002470802808929a7000060801208004cd08006a1004c7500380801529009a5480640a1b140020433eec00660800f4f001288800a080330704311c802402340c003c080bd8b0020ac80c00fc8dc001408005cb150d9c8052287b08002a,
  0x8003fb02fdf0800e0802a2f000a7c801831c4fc0004082ed5300072c801a035af8000a9cc7a40006134ad80014080010f08003590248010004c99978002a080096b092bbc80268c8f8800480801247003778809401dee000e008a7f8d0000208030080926b00848082ca085a7c700019c842a1785180050283c28002201b2dc00120edab000260801669017a34803c09e1e8f0000148036cbc7e0004e0857c9d0000a4801c13e1ec002a8145a8003808319090000688010080035500574880129745d4001e0802ab90bb428800c0800c6d01a85080d2081e5270011ac802608005573d3e4080649dcba8003201f79c000a9d1a0000b00801583093b60800c1c9c880004a62180001a08000ad0f5b7c800a0800067085278808426d2100048092b20000608002f90da91c804e0800d8500ff18802a0ffc6c002a9a941000260801ec10cfc748090,
  0x800119c70648805a159d3c00e20804285018420806e25d3fc02b09cb8ec001e2113980060cf16f8004a25ada4002a096dc0005e080755f00cffc8072052860002a08002410edfe4800e08000974fced080060892339000064802a1008d0002808004bd066d8082ae238a54016c08009d93f770481d608005bf08cce080e801b5700024105108002c0806da50006b08040080406100a650800e444704000a0804bd900678080602ace40005cb61ef8001c255330005608019970ed13c801e0da5880028645cd8012c968dc0006e76e76c001e04d978001207e2ec004c40f19400380800cb3002b9480b80801c330072fc80920ccf58000486c460014c0cd2f80064080042d44610082300800c9d1cf5208244208cf8004408001b703691080be08001af052b9c805a27f960000c081069f0037c8803c,
  0x236eb0007e0801f9900098480aa085edb100020080ba4cfa5c01c002b974003064341c00120804f0701b048803c08002230cfe708020080025708002cf01b17100d60804b650002f4809c080008908004490803f502be082449f000b7080ec0a57a19000008801001c78800a402b4900028082da000242f350800180857739000138801a080e071000fa4805a080060d024e8080300800137080023b0a16610066a97804005402ca94002a0801ee30085e881080808a4f005198806051b00800540800f95014420802e5b692c008a040b900014080468b001da880a205cbac007c973a34005408051cb028ac4800c080cf6100099c8026100006704700080ba1b9cc40190080036d0091d4818e0314f002f80800a7b062460802a03e28c001e118c50004e17bc140020080205101754c803034b94c006a080001d3f4ec080029f9674000408a984d00008480080864040066,
  0x98e4000184b37d00046042ad400320800f31002ba0814a071cfc01a24896d800080800b2325aa08805e04bcb4007e08055fd000780802604cea400a606025800a4086ff7d000020814204e2640096995070003608137c90012b4805608caded00002880ac08007610f8880808408001a3008f58800e08c72d700005c803c20c714007008036230144248020145fcc00700812c2f003c5480147bfc74005a08002879fbf98805e0800c6d2594f480d408022f700850c805e01c06801a45d62a000ae54db3c00f00800e5d00798c802462b92c0006080005908000671e93314086081514f00032c806045455c003608005090162f880060800869005b04806c08160730011fc8232426b70000e080146b0abcec8018081bc9b0001b4806608117f7000c088054025b5000720800f4f0060c4806608003fd00d8e0803c02c678005808004090050b8803846f8b8001c,
  0x800935373e14807602d8a000060801f0d00f9548048080026b058e6c800c06f7bc002415f30c00060802173058ff880e6584c0c0022080032914b90880e62485ac02040809c650037e480a608025bd003b88808c0a6130007c080071f019e48801e08002f9391fa480740803ffd0004c480280800e87001f2c80020803bd70009e080b42e0ca800d0b6d9d801520970b3f00001c8006080094902e2f8807c08003f17b62108038cca7c0001c080006108000a30347b9002a08005d54b29dc80ae1b85680114263d30016408000e901f9288022081a3b90009cc80369c5688001a080005908002410c398d001c08025010313d480145a44cc00ca08005fb11f55080149e34580036080100f03d21c81c22288d8009c20e840003608002f90529fc81d808000891fbe04801208010b1001b0080601fadc0007408003cb3a72a8800a08a206b00003c80660800f252cda98805a08c1faf000024823c0828a030000ac8006,
  0x18042000305a9cc00018080767301a0d080080800d81025300803c081d869000898807008026f50008b8807e01b96c02f402ddec00240443f4010eb16de0004a080e1bb0002b4804c0471e400121a391000f0080043f00495080fc01f9c8001e08c1540014d0ceec001e080160f211948807208018670031b480b409b3e7100001c80060846cf9000140806c080021d00fb08802a080e8db001e8c803c0800443cee6cc805808019a9002c1c80200800bfb17fbc480fa0341e8002008024d9006788803a36a344000208001f30bb100803c0800d130d84b880101a5f380006077c1c009201b5f802883dd10803a6080094d0026048030063dbc000c08009a303cd8c809c08024bb009714804803960c006857da5c0004080303b005ae4800e0819867000658800c0801fa5002750806008066310004108034080065b21a4e8809804c4a80010080d8290049988086,
  0x800175022b388048080b5fd002ff880040820635000480809605dbac00800499dc024408403c00260b9c8000720800607003b8c801e0803ea104cfa080f6777b440066080226302c9a8808e08002ddba987c81760800ceb0aa62080820c81e400ea08000d33d03c8801208009d9016cec80260806ae101bfe88024a0fc700022187944007803443400420810523003d388026045f2c001c0801945000924808002d05c000a021240001e080a28900368480202910440022080010d015f0080560800449018934833c76804c0456bfe310000c456f2800185be3b8001808af71d0000588018210f880030124d780004be7d60001a0830c7f0003d4807c0801e4f000edc801458657c001008028c10b5284808408015bb00312c802a08003b3006150804a01ab04000408012970deda48026087d731000028802a16750c001c0801541001284801e,
  0xe3b70003408000670800257054c490140107ab8001c28cad001440805ca7000558804a020ee400482513cc002a086ad230000d08070d33cb00060022470029c3c0478010e74108c00600801b2500223c80f4063a8c006608009a32433a88008080f86f005108803607adec001608016bd001b6080322748dc005e08228e300054080ba0800ec300746480c2080238f0614c8800a080f0a3000804803e080343702a00880287ef018000e172534016e50339000346454f801b01ae99800320c6bae1000004802e080becf000168849a08005d1589034802a1571600028081a459001950800e080042d00dd6c800a0812017000ba0800809dcd0000a078cb400380811d3b00037c802403b83c001c0801b91002ed480c6376a40009e08147a10001ac80ca0801ddb06bc1080f008000d346d610803201facc005205a22800060805281003d748032,
  0x40f10037801f2e002340802c9303750880ba0811d83000524809004fe64006a2ac270001e1998fc001a0801723010be080240816cdf000208802201cc7400120814c2d000270802408199630001988006024bdc00360800b5705bf508068088ac43000020802e0839d5d00018c805a08ca71b000090801a019d8c0022114c78005404767000300805029001d10801e0808465004344801856243400aa080637100079082a6080050b02028480880800463003d5c800208014cb1ce3508046083220700030c805008009a9078f8c8016133c68000c0800641003b4080780800071080069d021ab1003008005a732e41080025df47c00220808f1d000d38804aa06eec00101e0dbc000608002650baaf88030021468000c1503f0001808015291257c080069463140078080227f00683481c2080368f0462c081c808006df0c8190802a080c7ff00015c8008080009508003a9029ded000c083a7c50001fc8012,
  0x6db94001e0c89f8005805b78800501acb1800ba08002ab3fd264802202ee60004418d7d800ae0841995000044801e278c800040180000b4a9400809c3986e800960805c8902676c80060800dc9009510801808059f300cae08014082e1ff000068805e5a9444000608005c9038010805a08006a300b3dc8078080084100890482721286f8007c08008e134c2f080060a8e94006208127a30003a080067a7ea40054447dc4025c0835393000054801208243bb0000f080a4080031d08003b3020fd9004216b46c0058084316300005480180833b45000084804838165400140803f7903bc14800a080010d027e8880c69ca224008008013ed0040c4806408000e3018a74808c24339400180502240036146ad0009a080089f028764800208000c51511c88024080111500bdb0805808000c7020a60800c196e78006253149c00ca17f610002c080022d2940888024,
  0x80c029000b38801e0818679001f64808a0801b3b000d4880302f1b48002205001c000608011d7004ff8808c080044f0290608034023f280002064c84000a084e0f100006080620800191080024b012e450030558c2c001e878a800036019ed4008a08006b9459700800a04f61402f011332c019c0800503069c54806e02dc38006aa6ff2c008c080008b0db844807c2cbca40012080c731006150802608cbeff000014803608cff8004613d85c001a080018566ba98803c02da00000408008dd061b788068615c08002808070e50003a88014081c277001c90803c0a26c9d00000880460800a7b64bbdc80360801253006fc080c00806689008dc0808008000f10800257018041040203631400c01a1ddc007c080040f3a275c8036037c380036083a42300015c802008b559100001c80040ea1740036035448000209136c006486b5cc007e609c300086,
  0x36ea0000e1a98c4002408931e100001c80423fa2c8003a23df6c0020080ff0d003d7c801208089090067a0800408006df00b59880ce0820bf100106c803628f070002a1602bc006408010731900d480680caad9f00000480160800c7703397880e61c125406b208006530d510880060817f09001c5c8014081b4a50006f480280805471000b7c801e0891f8d000078802c08055f3000470803a08708d900002480205ca0a40004080043f2476d4806802d3dc00660800301006458c02408003b311c8d08018100002bae45a080b80801bef03aad0800202d884003408002e7080074b00579d001473400c00581141bc000208001010800251021e99004e0802a8902218c802802e284006808029d70012f4801c080125f0187ec803c02f64c002a08010a33b914884701628a8008e08031a9005ebc811408001c193039c800c19bc8400e48888f4010ece6bf8001408683a7000160802a08001df00995c802a,
  0x80187d001100804808007c30499108022080ce2100087c803c08043eb000eac801e6a08180024b62b90002c081fbb3000d5880a60b66f4000e08004a3024bf08010081cd110011108012081096300144c83982075fc01a40800cfb7f229c80602ff72c00240800e2f001ae4804608000e5080017b03ca2100240854c19000348803c460e60003203ac3c0028067854003c080001108000b51e47f50030081379900017480360800301a82268800608005d10069e480540807b550001ec8026080062b080062f004539000a092f6c700003c801812471c001e11bf3800b40a8180001e08029c300a464809c080b5790022ec809e0f88d0000a0802ddf0096e48002040448007021a2d8001a03c5fc0048080223104b88480d008019c70126b4803c093c67500000c805405928c041ab5db20012e020f84004619c7e8008c080624b00ed20800a080083310b264800608000ef7c7400802c0808d5b0027f88064,
  0x958ecc000c08008290199a4808009c9bcd000014808a525ac000ac082ceeb000348801206deb4005a0807e2b00e550803208034f10008ec80487c9cb4005201f3f8007e05d9b4007808006df5fe1c4800e0837f930001308186482374010c0372e4019e08009f503baf080f6080004fb155bc80fc080add1000444803e081073f002230802424a0b8005a080d50b0001548016100003d38a7c88012080653f007404808a08012af106b308056080681100043c805a0807ef1001bb0804003ef700014027de80022089fac001208000e90286e0803e0874ec10000d48012146a40000c29d788002e1dfd5400e0084f9c700003481d4080c64f00134c85942af914002e73a2200012080a33100018c8024101cac0002b64590002208051a700e70c8014080038b3787e4803a08005cf347c1080140805347004f48802e2ac3cc001e47d4500002081925900094c8066,
  0x8007eb003530802821df20006608c66ad00003c808c9ed9dc001c18203400140833fc001608021b503381082f0080001d1afe1080f0080dc490003d0800c6cf60800d2080894500023c80ea080594b002f20800c0801613019bb8801608106d900050480440802da1003cdc80460800ce50074b8800c08002f5b20b308062036ca4003401a0ac009202bae0001e0807057002b9c8046080008906e478805c11062000220801ce10055748060080a91300d50c8002080565f004298806a080167502979c802a240810006e227a2c017a083bacd000220821608014cb008b54804e0800dd31963d8804610e744002a08046f90055988042080016100ba24800208011d7001270801e080018d9f589480040803209003a8c80300800dd5242f1c802a08122110025988042080d3b100021c80329e15b0001614da44006c08077a7004b3c803c08000593d2bc480020819b23000110804e682bbc0046039dc8001e,
  0x80151f001f2c803e080d5b90002c880c0082d86f0000e880040801a3506d0e0803610000952616cc80080f9a240046ada40800a808064c9000d0880680865eb10000b88034084b83f00015080361acf1c000e51372801a40b4ac00076080285105033480b40800035916c5c8012037b4800380800ce30694a880400800649007578806e0800a670017748040455ba4016a3720b80108127048009c080019108001df02366102221955b400dc080002f080010d21582d0036afc398003208022bd005abc802e0245b8005ad8b9f4000208001bb6ad20080282e5e7000083df220000a082a68300021c804e0804de100093080b43aa38800920800fbb00d12c813e087239d0000388198081c9750001b8812408000ef01a550806e0803835001f0c80100800959d1ebfc805608505800640802b3106a8008030080468b0118208038325c1002e0048bd000a804a160002a09a2dff00000c800e,
  0x9e4d800200803ec500ca58801813872800040800a2100b520800ea24c64005a0801d39004b70801c0800abd062fe8802602c28400187d85ec00060802c0f0013708010080203304c2f0800608008a500a2e481c403ad8c0058140154028417e20400240340e400580c92c40086ca9ba000462f99c400f0080072712ac7481d406c00c00200816f7f000ddc801e0800407014ed0801c0f403800141505900040828f90002c152c68003c0800e2f001e20800a023d3c0072080038f9fe178800801c8680058081653d001ed880504649d8004220243c0024a868e4001823587401142228ec026e0ef0e8002a05f28c00360800059343ae880b00802921002588803a080193101056c8032080127100643081680838f230005c0807e04679c01920c332000160808b5d000d74809c08031990018e4800c,
  0x809041003fe4808a0360d8006e080912700d5d480220803a3100e0b88042081e67d0006cc8044d0e49c008e045d80005c08045bb000ae88064080201d04e30080b42680f800240802333001dd08014080026b01a398801816d97800240800233943fd08052080a85500210c808c02470c00e8080ffd900249c8362157760017408002ef02046880f4080332f01d130802c08004cd01d7c8804c02f5e00074030868001201e164001808182b1000c8c801c080103f31f254807817b86c008c89aecc00660eb558003c0812b57003460801008463b70000c08078080a3a5001b90800208b4667000014806603b0000028192ed000300801ab1035070804808008230413408030080018502dd20805a087f9c100003c80183a73f401e605a69001d0b52590025614709c00200804bbb02be348088bd47dc00140800a1321fcdc8078080118100215c805e4676400054,
  0xe123000302549b0009c24de380024be7f30007604faf401586e479c008a8bde40002a06cd9c0016080079d35d9c0800808153000761f74e4051c080292300264c800e09a94d10000108030081813d0003708054080156700531880420800af11f7df480160561780002083a85f000044801c080124700630c800c08021490343bc806c04286400020804f630021c880101d0808003008006fd82bee8802408000a7080011917ba41015c0855f1500004880748cd6e0004202738c0006081282d000910805a05e984006608012c114f350805a0c788c5000004804e08002875a9c40803c08019a3055d98803a080091d0467f4807a08004556645e080580808b9100039080ec7b7268054a4fb32400144f78cc005a12ee78004c709ad000088b3540002e296d24009c080462701427480320800d8710dfc88012c9727c004e0679580016,
  0x8013930768e480180b4eac00380318c4005e12645000cc0803f0d00979880c80d5d48004e083f013000334838e08004eb9312f0803e080517900def4802a020740001c08002d707e85880069d1d84007e055980003c08019b102af18830c04737000540267a800201bf238003001d648002408069e30023e080300830919000100806a14a51c001869ab6c003c080034708006bb007dad005a0197700014080980b0008a8800c08002810b34d08018096bd5b000020801826e1b0006403bce800780f694800e4286b3004dc084548010066e658001e084e32f00021c800e57952000540800c4100224880280882acb0001088092080028d031f1c80100804b13000fb4808a06c6f0001eb1d2fc00540a9b8400b60800859011b00800408005c900f2b8805c0800aed002440803008017bf0b5e2080100248400026bdf20c0012,
  0x800ec300554c801c081aac5000234805c08001fd020adc8072092e7000700800ffb03a890802a03a014003808003e500cbec8046080968f005040802a08001150715d4802a07d2c8009e0800de500869c801609aef000604d0190000c36cb580066080618b00b49c8080240f04003c95bd84000408002f90073d4803c8bfdc40006080127310a38880720728dc0054080366b02739c816402e7cc00100800dab12e72480140802f2702cfec80400800cf1006654800808009fd784334804c47fd0c005a0801ca50c9c30800608001af0362c480420800ef906c4808062080028d0acedc80100800ab59437f4804e080001721ab0082e2089d9df00003c818e1a15e001f004d4c0006c0820083000c78800207e88c005408002e708a044800c0801e7102d26c800403ce1c000e08080f500128080480800907009bf0802a0bc5cc002408000f10df02480528e1d9000680801105007fa0800a,
  0x822d1100066c8044080c7630044d4815608c67a9000040800a0801f3903a13480a2080007f0d21f8800e0888e3100001c801e6069100016a510a401b60800101080016f04b049003e0435bc004e080067f19ac208028107850001aac879c003a080045d00586880026f8aa4005e08000fb0476e88050080189d0091b8804208012cd3b57fc80420800bfb00cf80801602d87c0026080010fa9bc088082080993b000384804a08712ab0001d080061548ac00280800f3100468c803616e408004a080003505a07c83c609bde130000088042080087101f2ac816c080146b25f20c807408c6fc700001481f205b6a00010096fc0000602763c002a080010109c9608024853ae80006558c6c0026038fc0004878d0d0006c130ca8010208654b3000104801c0801a2f00390c801e08004a30d46a0802408001a33578b8809c04e2a000780801297038e50801208003b901cc5c804a081402100015882fa,
  0x1db54000435057400140807b170017cc80f00b921b3000004805e08052c9005a9080bc08017e103f4588108056378001c030b70024e0b5994006a080bfad0031e080060439ec003208000e308a71080040803a4b006fd88032086c3fd0000d4802e0810079000948800e0800e7143807481080ac7a401b00bee0a5000004800404eb7c001e08024fb00af9880ccaaa300010209bdfc00da2fc048023208003df04f4348018081a9ed0000e48050024154001c080067f003f9c801238cd18003c08006fd08ebc08048080013301e7b080020ba044003037b9f4006a08014e3001698800208067790193fc802282155000b008034010037f08034080122b0088c88078080009dc833e8809229074401067e6828008a02613c010e0801d39003fa880500869e950000e8802208019db003dec80380bd78cd000004805403ad24007e0800a97001fa0806628b0f40070,
  0xcdd07000360803d4302da2c80a408004ff1099fc81260820f0b00031081d80800e7d10b0c08042090eac002608392cb00059080480808ab300c9e080f4080026b091db880428950bc042608024cd005418803e2296cc003a18e7d8000c3e9a60000e3a607c0034080684d01dc04800e06058000180ae7f0000a2e4cc4001e080060701e300808c5b5278000c08f6f8f000050806408002b301b46880c20809cd7000304808a08008bf60cd3080ac0820f6b0000a88054080006d08000a7084a51001a081a3570001848004098815300000c807e424e78003808aa67b0000288066083eac01d80817a130013a480d208000f101870881220800755003de48006ca3ac8008a0e5a2c00e20803c1f000d80809c082701d0000788110080229101b398802a080132d099ff4804e08015112711d8802a0861bc000408edc4300006c801e100560001a03a16c0004081197500039c80840800a6729429480e0,
  0x80134f031fdc80a00c0b4c010eb4fa3800420800d2100632480360802335001a2880625994dc00348a4a6400120801421000d0880da05567c01a80800a21027864818c0800f4f42903c80de080082902697083660aaa5b300000c802a08003d73e883080680808ff900e500801008140dd0002a080500800eef0019c080400803e5702d0c0800208008e100c09480401dc0c4002c08033d304133c8010082562d000fcc800868035c002a08272390003a0805a0801b6500331c804208008f900a2f8803c0810753000370803408000e92f1be880420a48a40068080143b009fa4802a45ade0016eab926c00a20801f0d03d88080a8026c50008e080087100cc6c802a4869c002c61331cc01e41ab1c4005a080099b9555188014020630000408020e3029f8880bc0802615014d70807234e254002208b8dd100001880421a363400601641e4000208a620004803ed100010,
  0x8006790385e080660800ab500219c8050080982f0004ac82e202a17000c608087c5001fe48144036b5c00fc080a31f00a48c806c01eff4001e08f9103000010803a08007e1106b0c800808003f5013d148022134da8002a0876a3500006c8036082f08000c0847a370000f08018682440001a21bdbc001608008270024608098080015d13a390805e0800e170236c480f2080940100041080340800059077d18809c1720b002ac0800757181638805c098ad3b000020804c0800647128838806e08039a70074cc81c20800f170169b8828201db1c001e08003d1019c48804e082e04300006480280802275000e4c8026100670000408001c9066768802606485c00040800d130046a480f808000a301b8e4802a08002bd1f3df0803c08088fd000bf8809a080d6c7001794802a08228d90000f0800e0b862c7000004802808061f10007ec80240800053080037303d5cd0096080150b05109080320806809013ed4800a080033d118668802a080412101ef548020,
  0x89b3bd00002c80180800a8b027b84805e040278002a08004e10e10fc821208018c10097c0803a085d64001408064270115dc802803ec34006c080107b268f2c800208039830024f8803408082f1007c50802c08007cd064a488048080300d0007a8836ac6d1ac011c85999400dc0800595040adc80187e1374000208000b3015550807e4601cc001e0810d3f0003e8805208019b100d2e48062080065500f37080460800da301da9c8050080015b026ee48066082de45000088802a1190440042080dae70008c08054080377f001df88006080bc770001cc800a08019790026e8801806ab78003802d398003a0e1084003e092428003c08001990a9d30802a0ee2ec004e37be00001c8b40580006034d340054080b393002acc8024417894011408004eb04c64480b60801079459b988006082148700012480420802c2f002908807803bfc8004208184eb00017c802a08daa001c0,
  0x8334ed00064880240e97c0005408001f301b4f8800c3b0b800012280000308000676e05ad003c0829f1b00027c805a08039fb01d4f081fa15f13c002232e0080422080b9990001f480fa18000050800089703141004417a7a8000403fab0000208005b30080ec800a01b2b8001e082123f000084805a080fadf000f488018080152b00289880380c3788000a0a30f4700000c8018100005912635480380dd6240028266bbc005008142810001b480220814ebb0025e0804a080125f00165482145cb56c006c080014b0606cc8020080456100043c802e0801c4f0298b0804435481800400801fe701c0f8806604a09400b008044ad00e074805e0800ec303c4808038056db0004e128974002a08005cf02fda08072cafc3c00f008458ff000034823e08021a100162080360803d9700444c808008005ab15638c802808019c014a080009508000b302b2f1012c01dcb8000c08004ff0031e0800c08003cb00ca688032,
  0x4e2c58000e083ec1d00013480120f402800067f91240054080214f0541ac805a08305c30002c0800a08004ebd9ee7c80480801c09011934804a0f272801a40613400130b6d660002a083929b0000fc8014082df71000374801c0a5755d00000c803208054b30002d88010852d38000c0801ff30013b0803e0807d8d00899c8012080014b0318d08012085c36f0001dc803c09bf5c006011e51c006a080002f08000c10efc4100cc080005903d578804e60b484007408057af000fec81300800f470047948120cca0ec004a02057005aa30498c00083d1384006604f0c0000408012bf022f68802008002b3005398803408000df02bdd080a8081ce89000b408012082a98500006c802a2589d800200ebb08002a080402b000d3c8010080017531653c8026080ff4d0010e8804821e4b8001e0812dbb0002e48066059cf00060027cd000280800f1701b1e080b60804e05002bac8016,
  0x1cf2c000826839c016808057230006a4805e08001330561908018080008302df60800e06f86c00520805dc700222080540b2f38002a0800af31c37ac80900383340062080de770037c0806c080eb3f000118807202dac40088080ee7300021c800c08005b3c814bc80421a347800d20801021340d34803cc5e8b4001e38000036ef88080680a1f3000280801b5900f8a08024089dfbb00004880c00808261003d68800c32ef800014370e08009c496fa0002417738800766facbc00b424ec7c0006bb5f78007808006d90cc70880421c01f40042080023b028c80802008003ad00854080dc08073ab004b18822e08062dd002274801408000a312e9cc807c080f7b1000dec80260813fb70001c0802e134a6c00f6080006108000672874d900746ca43002f8080016104a2e0800808002f500bf30802821ce400072088e2af0000fc80982b4bdc009a08010a30390188048,
  0xba92800468bac040084050db4009208331450004a081803f73a00256080035901809c804a080095911fae08006036a240018080066551685c803a01d490000c0b99e8002c24634000ac056b08000221c5bc000c3455b4001cb6bbe4006ecdad88000a08006499c53948056080026b080030100e2d900601601d80022054bac00d8080064700ba2480ae0801d630009a8807208003df036f6c80320212200010080a0002a22a52ac000a1b0a3800064de5840060080008b29172c800e08c70bb00004080280a22d0000c080189d086178800c046ec0006c0d39c800c0080010702617880565281fc003419242c013408091f3000a9c82520800d8b018508800c5c659000c6082d731000074812008005570133e4801e0809073006c988034080011b2496c0809c080020b2443f880360a6c74002a01a8f8004e,
  0x9f03dc0022523e48004201b72c004e04ca58001a34b1f400fa090118f00003080b008893000220808eff00093c80420807de9001128806004fa88003e0825b9b000d9c8016080215b0f4e60800e01d41c001008001990b2f74801219bb4000b4080230b002fe8802a0805c750002f4829c6b9bfc007e0813d51000110802a0809a7f00247c803408001f7080055d0180b500da240220003c0bcf9800784b3d18016c05d420002c08263ff000188802202a1bc001216c92000c0085fe3900006080240800223411ac88014483790004602b31400500805c0b0050bc802808000df020034800c08aff970000b4803c573474003c0801069020f94816208053870012a8804a1298fc00349f33b400680800c9d4ad14c804608006f140e21082f6080fc7300377c800aa57e30003e40f47400185959e400420802b13004960801c0800b3f0050888008,
  0x8029a10307c48030081cbf700023c80ba059c50018008003fd1521d080d8036280001001abe0000e02c19400280806179007434800c080016f08003b300b8ed001208000c50628f8802c0800b032c19a0803a080101f258ce4802a0801e3d01d8c8809c05a4e005a60800d850a052480680806d7f00043480240804b1300091c8010080038f0b35ec80360802f0500e6d080260274540076080b95100133880a808378e9000228802a08001cd00ee5c80440805c290002a480400801511000bc4801402912c00a23b73a000100804807004b00802008014d50043c080340859935000048803234d684001208068d70003d0801c080001f423ee8804408006b904ee50809008003dfc61d50807002dc90000e0802291000c64802401afec00420800c4103f0e881380ff598010c6a3ce0006e0801b59029cd4837e5c9ed800cc05e750005a08000c1080027708cf4500160285f000120801567002844801489512c0024,
  0x81816d0002ac804242ea78007a080da1d006cc4801002e7dc001e04a838001e030a2c0018024bac00fc080083332e04480e6060178034601f76401dc093c3db000034800608007c301601880ae080221b000f4c80360f9e50005806bb20004e080034701e114804a0801723009bb0806c42cfe801b601be6c007c0803a31000444800c1cd97c00380817ca10004c4807026466c000606f78000020801505055b7c800a365088000208004eb20abbc800615c1e80004185910004808014e300c840804208069970008ac81200401ac002a293718001227e49c0024086677500014480bc080334100cfdc80a2023680024008063c5000a0081e00490c0001c08f6faf0000188002047b6c003c2c24b4004608001251bf3008018022050002c0800137080013901fd09001e05ff24003608f3300064083be9f0000488002,
  0x25af40038694834003a080005309d158805c870040001017a2a0003e022264000ad81770009e082156f0002e48016019e18000c081ca69000450807e025b0c006e21c208001c42ac8000201800005378ac0803a61f02c0020068bb400d67cc6e0009251f98c01440802eb700066480060804b07004b28803a08006d3004fa4806019f644005608107ab0001b880480800427018598803a43eb1c02300800f5945ee1c817e08026830027a883440800e093a41a0802a02074c000408002d70458c48018080f0d300051c803603d3c8004475b7a0008478d9b80006080188f01763c807206d02800580803c53036678801e08012710010a4800e08009ad06f0a08022080413500255c802a0801003009df880a808099c700bcb8802008007f711ea18801c7b0180000c080018d185f88c10801a4d80008080b449008bb8808808020330931f88006,
  0x80a4690006e880180801d410355588042080dcc70006d48016083527500007883a40229a00030059600000a08001af134f348054080b875001b3c80680805395000a24802a0800b47016760803408004450800685004cf9000c08008f900f420803608001f774bb3c818608115f10001088006780c9c02d608001fd01b7b080500802b970045108018080062b0048e080180800161054bb0803c080357d04e0b8802a082b26b00062c800c0dca4400340802419057f5480440c9e5ab00000480060808551000d10800a03ee5c000608007f700d290804e0800e7d089424802628e4e800d6089a43b0000fc80f808059ed002d3482405d964c00a6573a200024080078b370938800e42b39c001c0801aa700167480305d942c002604a2580084080540d010c7080280800313061f808012080187f0ac884806e036f80000c059858004e1105b4028e084502f0000708178080132d2325c082a208086a500047c800a080032b0052688006,
  0xcc6a402a61f17f8007002b3f800240800a6715f1808012080068301311c803825b6bc00060b8ba0000a08078a1003174805008bd3eb000064801c02e71c00200800d79018b14805e08004c703b4788008080b5bb00023880940800c8348a44080b608085a3001ffc811e241c68000239d6f4001c08020ff00fdec80b6099a7000220837ca50003e4804e08007cd4208d080120807c6900021c801e12381001b8073b400058740490003e083633b0003ac80fa08000953a8720845e53da1c0112255fc0009c10fae8001a080401b0003c4803c0800647003544801808043f903507480040800d8b002cf48044080860f000dfc804e08000a708001a50fb48100ea0801ef70063ac800a0805e07007f9880300a11a8006c0800065036a20800e35adc4001208000bf06bc60806408008330089588018080136d0293b8806008013573c2d7880a808040250033d880421b1fa40042080def5004fb08044,
  0x823b790002dc80720807c3101393880cc082bed30003f080200804555000830801c0807c81007cf88048080025101c308801808529790001088002080025f0301c4804008076730059348008030e0c00fa080ab9d004e9080da080701f00161c80720800239022a188036081577b001c948040080955f006aec8006080f04f000a2080320800dab02cb94805a01e8c80036af028c00ac0800407005ae480120197a0005a08006bb01224c800608080e7003420800c08010c900106880360800aed001e24803875c2cc05da0800a99007728801a60e33c00400800eb700249c801a3c7db000040800d8738dcd880b67358d400460803983022830800c080059f3528d8807808005bf020d48800c081bf8b000d50805adb033c0012019ba800080801c45008228800c0801849001670803a06cffc005a0800595006e2880540ad220003808003050ed0d0802a022c1c004208009351a95d8800c0800b572ab0c0806608577400c0,
  0x8000c1322788802a080008b08850c803008000950205bc800c086bb21000144803008155c300029480ae081e99b000b70802c995b78006008007b5011458801e6264ec003a08011c50357d8802a8bea8c00540259bc00860800425006ac080281b29d000ec536f08008e61b4bc00020804bad007348801c0804601008340819401d878028808006fd24b488807017fda800740800067080021d0b2fc1000c28263800b20800397003ffc80ae226428004e080637d00636c805a0800edb004608801a082e5e9000814811e0805d4f00139880180800d4f050c8880321d2a4401da08002a10273208010080b9b7000540801e6913a400321195a000a2080d23b000154801611349000600814e0d000210801808021f10045c08084054bb8001a0797d400220801b4700b9408024080015b015d3880320e351c048c08176cb00068c800a080860901369880081bf1b8000a250a64000c,
  0x443910002a0314ac004a1650c8003a01ad3c00f6080443b001f98802c0800d69010ed08064080036d030dc880480800e870311e8809c080111505d2a080180817e7f0006f0805090c8f0005408384f70002c880282c69e8003c1502a0002a080025101640480f208085f900c998801c080002f410eb080083757a00010080024105e2c0811c0801cf9006ae880720803b7100725c82500804cf3000aec8038a5fc1c001c0800617035484801e08004c78eb8a0807e08000290800427136705002c08008052185e48004085369b00020480380804d8303aaa4800a080006d22adc08050cbbbe0003408000a32fabe88032080163300445c8144081c091000394816e0800a1f002210811a2b9d0c004e0801bf70015e0800a6fe2bc007808000531ab0448030070a7c00720800b1b015408803808006cd023ba8808408088f30006e0837e1d484400103f825c001e202d580032080001f077efc801208001910722808034,
  0xb1b78004c08000f108002cf068df1001e24b70c006c0299c404560805c29002190800203e4ec00120800c7317043880340800fb5005760800e88735c004c08005db03c0cc800e247c10006408011d1002e9882340800833076c20800c08dcdab00001880b00806023001978801208a0d0f00001c806608005f302c7b8801808006f702dd78805408039790033a0807c5306e8005c08058d500fc50804c080751f00025880120583d4008c0800151022d9c806019e19c003c08353e10002fc801e080b91d0004e880406b2e7800561fdd740028835b3c0092087c171000028802a080029501798c80280800a130518ac8038025cdc00060802513003268801215977c006008008bd1d9e64827042a4cc014206de6001040800e21076b68809c0800355035b60819208320ad00005c8058080025f4e780c80260bd680003c0806a8002a0517fc001c080a41d00108c803c080011b02190c805a,
  0x80319f0010b8804008006fb002a48808c084cf2b000340801c0802db3000588806616cbfc004a0810f03001d18803c08039ef0054d080cc087fec1000068804c0800fe909b1008048080018500f0f0800e0e836c00544d64dc0042b83ac8003603c6c4007e080229100d3c080420801a3504ff9c8034080006d20ada4804208005f30446708048080127d0722408078080023b00c030803008ac3000140803e05008cf880461c87ec00207c5b3c007017f3ac001244f778002c4fb6a0002e67311c007a08051f5002c5082d0024dd0012408000a7243be88068224698000c080002908000b50a1e010028080004f3c9ab0804a08004070eb874810c08016d30367ec81c208009ad39d380806c1494480044080048b2cb5e080f0084063900004080240800443004468800a080096b00410480321a8280003620c854005208072710022b080c608785a700009c800208000b303322080480800e590010108024,
  0x202b70007e0818ceb0000dc8012064d50002ecb496c00621395b0000608a49c0010080658d000bac804408211bd0001ac8060089d55b00001c8046080001110bff0c04204de4400060800949175b60803c08000e501f428806e554344000a08000470c7f3880845f9c700032052bc400ba7198a8005e0800071021d14801a0a5b71500000880060802203001a9c806a050b68063008023b100088880147353800024080009d95445880040800a75578e508050080394d00103080b81a8260000e4a1a0c001e094c18004e08019a90018ec8016100000b2e5000c030080008b08000970286e100a80800d1f001d7080900979b000200806d4f0163d08018080018503cbc08082b344a40014080811d0091f480240badf400285bbbf4006c080028108002f501ef2500d8025c440068024854004824619c00360800089080010f035c09006009a568020e0801fff0689ac837a,
  0xcfa28002802ca78000e080305901a44c801609eb80000e0801d41000f4c80660207380054081cb250002508054044ed8023a08000a3639fc4806a080003525e60080064c87a4003c08066e3000294800208027b301c4488094080f5950040b080540805e69026118803044b7880314980120009a0b6dcc00543693fc000c17799c0054bb46ac00380715fc002813905c00cc08002a501f6d480080801a2d0041bc802a2b9ef8000421ccc0005c053f48001e0800d1f04e19c805208006a155f878805642f08c002808066c50007148002080005308001f72f0b49005a08000891f4f3c800c02896c00243b64bc007e0804451001448802e4115f4004e0804c2d0013e0804208004c700f7ec81ac0d3a5c01fc080007103e9f4815608012470e71e080b60800679006e2c80460365e8000e0800a7f0266d48042281f080202069204010a,
  0x289940000408000ad1a4a68800808002416b8e38801e08000f1013a74800a0800b89090c18801208009c706f6b48042588b70002605000c0030081093300058c801202fd20001837bd90002e01fecc007a026b600022080a5970002ac804408027ef016ad480a20803055008c9080ea080793f00023c80340839f3100030c822e5b22580278077ee80034198f600006704eec0006b73918004208259e70000b480502d8e940018174ed4001c1a1f9c00800800a61316f3c801808b9f400f607f3a001ae080007108000890b598d002c088899700002c800a334278004a019d740034106ddc00ae14b980000e08013073b1ac480220802267000de08020aafda0004c08042230278588032087871500008c8474080161300a8d48034081c3cf00143480320297d00048080121d00b56080280800557171930809c037ed8000c08009a3196b008074,
  0x8008516de5e8801808942250000d880260abf940082080341b02fec8805a03f7a400082722ac00340800617094d4c800208008f5004238806c6117b0003019ea10005a0b12ec001e180000751040080a00800c9d0e1b4080900801feb00dfe082880800e1d0042f0809236385c018c0cc1f40280080082701242c80ce080062b00a7f8801c30c180002002c9c000340b7bb8001a0800dc92d41548036080402b001b38801cbd60000012b89eb4003243b9c8003c03e900006070664000361048e4006427909c001e0801c730e2a70803606c21c0002089d6af0000e081980444b0002839cd2000a8080036d06cb10836858f1c00436080047fb69ff4804e045fa8003608005bf06546c8002080006b04e6588004080067f0129c0802c44ab78003a080076d002814804a0876e4100002080240800a990075f8803651bc5c0036,
  0x80001308007610cce59000608009770d571480300800cbb001ca48066081851b00069080800804c79000430804008002931416f0843e6001d40036090428100001880261cd7d400a008002597f9a04800c88b264000c05ac9c002c019ae400240a03c4000a02d768001808005d500db188038030fb80010346bd8000208069df000544809608209030003588012080026500b0cc80280832ab500056480a4674ad400180d7da400ae089b19d000040802e0e4b1c003808001cd08002c5008fed004e34ab18003a08000b55d159c802c594cec00280800b2300195c801a027da8005a08d2751000014808210b7b0010e08000ad08000bf03c6550030088a42700006c80c0080006b08003cb024a2d0002249e90004e0801c2b02407c834002988c00b00810337000724809c08023c500b654824a0800335077bc8803208c340f000014813eaa162800180813753000448804c056160001e067bcc0066,
  0x91788001a36dce4000a0c444000bc0823de5000788808e082869d00089481b208002f9006d48814a04ed6c0408080157d025c9c801808acd8d00005c8076080ac8b0006a8801e08172330004448030084d00f0000b4800809252c700001c8028080328d000b34801e01a7f0003e026b240076b875f800860802e3f0098a4803408008bf0f366c8042132db00012019d6400180643ec00200804c0f00ed64806003cdfc005e080013d080023902cee100e4039ca8000203661c0018080107b013cc480a208072ef000320812001a3200130993a80007a0300440432084ee810000b88016082166d000a14803225dac8001c223aa0000e080546b00052c805a01aa70002e1a35d4002a08001c100f960802a0805b190002f48044027c7c00400801df5002574800e08100490002c8800a0324540146c08068000a129cfc006e06b4f80028,
  0x2ffd1c002871a1a400f05dcbdc0282079c9800300802e01027108802a0c03b4001e6abdc80020080386f001bb880420720bc00540a7b04000a080d9f10008b880e4080bbed001e0080080fdf100034080002b5728f8801408025430235a0806c080089b00bf78803c4323b0001e396b2c0010780114000e08f00800822430cc002c08229c9000274800c01cb1c001c08099fb00048c80b01a216c004208016db026918805808043930088f8829a080467f03680480ec080e44700694c802472fa4c01ea08054df0004b081b2572ffc002401f61c00165a2da800263d2e4400361be4e00042080008b03b0ec807008001070484d48014080bafd004db4804ec4434800220800b57004944804423414c000a0826b63000e28803ed6de240004080006b155d54804203a8300038234e2000d2080188500a58c803a,
  0x18801c003e0828379000e68801c0800269019c80805a18f7a4003c28d8a400a808f0a9f000024823ab8c4d000fc08006850c7308808403801000020cac107000004805416621c002a08001cfb31550827408000a708001250917e90114b84880001a096b40100001480ae07fb50000a0800035042a14801a08001bb08004c102177900541ace0000120d81dc0012442348000a0800841006d74800808079d5005194803c0800b93087824803c0805c5100eb94805a038050007e0fecb4000407bb940014080094f93be7c8018080534b0013648058080033b07092c80780801a7b00675c80aa0800c0b1671a0803c09224800046157e000ba0800a81778a94803608363b90000c0806e081d49b000cdc8012080141b001340801201f16c0030080041905ee2c8004080166d073854807a080071f17e24080184d40b0014e3be314001431d81c00a20a1638007e0517ac0210,
  0x8b4f6b0000b4801208023e30149e8800e080e61d005ee4803406a3d4001837a2a400601873bc001852d6dc002002588c004e16bff8014a830494000c06feb4003c08012d10a15cc80220805ffb01e2a080540282d8002a08001f3007ddc80bc1bfa4c00220639780006212cac00b60342100058080001708001fd0a2181007e080836500de2480680802479008834838a40bce0012619af5c0052080008337f5f0800c082e9bd0002b8800808022f704b4d8803408001250ea2a0807a2cd6c4001c080922f00d5548012080016721b79080a22162c400080ca6ac001609e310003008182330000f080a278f9e40030080049300486c80bc080422300070c800a08001911a57408060080001f08001f32c07010036080f5f9000cb4802c088f0710000bc802a0803401014948804c08761570000f080325696a400ae4c4dd00004768468001e605c64000c,
  0xc7fbf401bc03b26c00640822df50005ac80089cad24001820ede40012220300003a1629fc001e080009708001e71b7471002a080042523be6c8006235530000c02eba8000e01cb940076080016f019a7080560f1a8c0036080100f0150288042080082101d30c800a1ab860007220e08c001e02340000600474c001ce09e46c00a80800a991970c4822208070390048f082d608002dd43982480b6080022305ae98801608001bb1866b4804a0803761000b9880280802a830007c8801a0800a8105966c804c08007570c6264800e0810e71000100804231890400120800e75003fb880360680cc003c0815f9b00082480b26f621000260b4a9c000611c9a8006008013450261388018080820700306880042c5bc0001e1ea22400ce53df28001e07342c007e08003b310ed70805282419c00480271bc01941153f403f4,
  0x2e1fe0004e78c724000a0800397016ad0802008069170025908088c60ba00002080259d0ac5948040080048b006714802423fba4005c0801091014ecc801c0abc0c000e33ac7800220803aa5003d4480de0801bd90229988030028ea800200803afd009e9881f612eeec01fa08008290029c8827a0808867008ab480260802bf3072c6880480800af301bdd880280808ac700ac9880a8d75ed8000e080090500c4fc801007040400180a3ecc001a0d4fa8005e081f2d70003e4800604cd10001e080010f0132cc802608015c5011e8880103119b8000802793800ca08070ff01833c801408008a51263c4810c08024fb040a1c801202e2c0002c08028bd08dff8801c0857100080834f50001c080d459002d48803e0800853004f9c801601d9d0002a08002cf080033700e3650074080253d05cb0c803008005db0065bc8082080008b4b9e1080ba0800a2115dc4481ac0800c91013e8c8420,
  0x5d65ec000a301ce00026081403500046c8016080009508001b702e249005008006cd04d0f880120802d43000914809c727a9c00240800f0b276f14800a08011a706d4708026080842300a97c80240800dff009b5c806a3b29c8005409d68000260800ae500b9d48006021f08002a08401c032a08008510462808046080226700102c800c26042400120ac3c800180807e5500055880082e9dd8005a3edf44001e5607c800340800071a00da0803008bd40007a08230b1001304804608000a32d48c080560806f1100067c80340d0a04002a08002770059e88006062994000c084ff810001bc8042080446f00e070802c0806713017c38805202f30400120800e5d03aad0814008000df349cd080b20802669076ee481da080089f00514880a408006651afd50809a0badbc003e085c87f0000808262b952cc0038080476f01096480dc08002e300a08c800c080c8cf0012b4805008022630f66ec801e,
  0x2aff000aa04b4dc003a1691580084815dc005fc0806c6700f15880c6080629f01918c808860ebec000c1d552400720f051000447cf478005864750800440800bc301e430800a0800b570a98fc800e169ac00006080001d08001cd0eb24d0006976f7800640823bab000420805608001753d589c807002f25c000208025e10008308024080064113e958803c0811489000230803408017230036488020080580d02993880181baef8002e1a02a400a40244240004080009d080024b0651550056bbb6e0001008006a3009540800602063400120800be9050f70800c05be7800360782640030b4c9fc00c6080011502fb2080500b0180001c07f848004202055c02d0080049d02124c822e08005a7009798801e7925f402dc091eb40032d116d0000608010fd17aebc8012080008302b7c0802408005db035618801c080078d0273c08026,
  0x80179b013df8801e083794500008c800c0294ac002e0340380002080f02f0009ec8046080793f009ee880020801609003ff4800a66f42000080800dcd02d7d08016081e9f500009c80780931d67000024803e0800d55077908801e081780d001b7c8040082b64b00024c8014080fdeb00025c803402108400260834025000220800c080021d08002cf00cf09006608d7fdb00001c81600804be3016d1c807e0801d4b021480800c0803c1f001458812c08001a3411ff080380806fbb000760822808045bb00659082500800ffb0023d080020570ec004e025af00024080191b1143588034070260000e08078fb01220c802808002950094a4800e080098f079a38806408001c9232050800c08004810109c8805402c370002c08001a3010c788024a282f0014a038974001c08023450254ac8096080026b055d88806e08178cd001cdc8058071a8400d4080ab4d00025c800c080467900830c80281e8ed4003008000c7080010103129d00440800089223e7c8052,
  0x800527212dd880180273780042097d43900000c803801a324000408016450126e480140521e400460803fad00cf488062080558500e69c801c08000c70192e4801e050460002a2253cc003012440400b608024d7029b00804e8d7a5c0186d44ab800d20803b9f0192bc8054a5dedc00fa080002f08000b57e1d89001207bef40008081254b00080c8070c7163400300802ae30007448018080c68500039c80180803bb906519c800e0bcd880024a890e0000c08000f10a27888016030dd4001e02622000600801a2f006a20812c026538000c72d170000c080134300a33880240800a390105f08024081f9f70000a8806217e264016813b044006c080293f027a9c80c00800b9980dcdc83460809145002df0800c04c5780074166a90001008001e700a350801a172834019008002f9006b9481b60827b7b000e708216061d94001a7140b0000c,
  0x5d59bc022e0800101080060d022349001008181f70004f88042058d0400180f77f400540805135007be480ae08000ad0800209075de100060800a210301a4803c0800fa1001014803c080118100206480140cec740006080088306ba10801227053c00340801db300a4ac804208000bf0b41e0822a28a59400400855a110000fc82c0510574004e06bf300028c959a000900800043069fc0801a1d504c0040045f0c017020e1840058080a22f00227480e02dfbec0054080059901107480ea4206400016019ecc00060800f0d03a548801202172c000c0800577012084802a080606b000378804408004430147d0803a0eb8b400aa1eb308000a358a640002c480100028141540001408003d703dfb8843210ced4033c8be45400064ab090000a0811389002bec80360818ce3001e30803008001c10b71b0808a08019310563f4800608085db010cb0803c,
  0x5f4c40012080685d00e7f880d21f540c00163e81b8003ed18f64003c080da7700086c801c08015cd06a554802a4122a8003e0800e1701a80480460803413077640800603519c00a20808fb700cab0804e1944fc002a0800eb13ee080811408014d51fe558816208025f70008dc813208000d3029cd0803e0803275029dc480180800eb705654c801008014330b1c9c807215a380009208034af00337c801208004bd005c18804608318b30002f4806e08000e5080016714a071003c08b01e5000058807801c808001e080be6f00022c80220800d030019f88120086a18100007881b207387c021c23d26c00300800e353a41f480ee08001851176f0804e080040f0d29cc80360800a971acec8802a0808fb900287481760768c800b80800067057768808c080009d1cdb00802408071950005d8800a6f5afc000c0d580400080800199086af4802a081b0b90000c8803610987c002e080089f5c0760800ca581a800da,
  0x8006fd0130b0800201cc0c003c0804bb5025924804808089b300019c809c05cabc02d416ebac00c80a7ccc006c9a06c4003c0274dc00160800161013ba880d8080023b867978800e89b6b4006a08009a3b1613880d40aa6b00246081ba3d001fb4802401f054003403bdcc008a02ce20000c1c75f800303f51d8000c081616500015080b6acfc84000aa27f500038025c6000a008003010050a0800c080032917d13880120803eff00146480500800373012494801e080023900a07880407074d801b20804c7f000b9c8034085416700003c800e02056000400803a5b01e06081100801df900eb00801603a97403e005939c00d019a31c000608008f515a2d8801e14fcdc0036080249b00b1c0808008000f1011440801c0d4b38000206a144001208002b30380608070080005316f0808032080329f037d848054d0d534009c,
  0x14b39c00540f4bd400060ec1f8000a0804d65000f3c8048133794008a01ab8001e80806ee300ca70804c035028004a16f36c002208139510027c084f401ecf80022134c34007408003df0328fc801817a9ac00240800d81001aa4800a08003713b5920800e4260ac00720801393009aa0802402144800100d4418003c080051700b0408054080327b03940880722987c4005a0801a87004080806008002c50cda40800e02158c00ac0814add002274806808018c1015424804608018670b3eb0803c0464b8007808945b500001880262212c4047e080871d0066c0814a12e9940024080001f080013337a2150014081ad5f000094801ec4b4000022080069d00f06c80987df2dc0046174600003c1000061331098803c080649f00ea308018647d6000c2165cbc0016080024b0e6850803c08011d10148f880080ab3e80006080d0e70001648016,
  0x953b5700003480a20800d0f0bdf8880900800e5700125882d6080127909e4bc821434d39400a8792d2c00360803079017bf880aa0d394c00640805d190213b480aa0f4e38000608d180f000014803a094848001e252b940018080282104a34c8056080134f00cc50805a463b1c0090103994004604a610005c0800d691d1308808a082b9b5000784801208008bd029e0080220d9f740060044d5400900e2a1c007e0800d2d4129e0802c080c6cd000238845425542000ce0808ab300755c800a15add0005c202fd8005e080add5004dc48006054ab000960fc9cc000c05ba6400300abb1c0008080b96300289480ba08003f501179880060228940016080e6d500021080320800d4f0680d4805228a658009208022030009ec803c0823c830006f480360802a130371c08036081731b0006bc802e0cb718004a4d7d9c00ae08002f900f6c8804e,
  0x80005308003b303dd4d005a037320005408001370986888054080465d002f70802009c6d0013808005cb24f8e0807605c544006e2f5dc8006c080011952e6408034d35c48000e08020b90013ac805e064b00006608000a3080011b1d6a3d001208027c100093080180800dff273f60805a38b32c00f217682805140804cfd007320801a239bb4001c080491f0005f4800e0800679016ec8802e0804b3b000bac807a028a78005238f82c0044027d6c0078080249b0006a480164eff000080080000d196400802a02071c002808032170011648006080004308001b71d3f71002a06de0c000c06af8c000c080103d001efc80561fb260001e08012cd02db54800a080689900d110803208006ad003fd480220802f1100a6f8802408001e701f0e0801408036af007378801c080023901fc80800e52427c0052080020909744080060800f5900300c804e080014b1ed8a8802a10872c002c08000c108001070dcbc50090,
  0x8003f10085b0806e024c0402b287e1b0028e082f62700076481ba08003373577808018080094300f270801a08009fd03a6c4801c08089cf00435c800c0803feb00542480323392f8001e09d4df1000014805a089608f000028803408000170800071470371002608001190d1344805808004eb347db4803c082012b000354802a4b1c98009602d384015c0d091400206eb93c000c27de8c002e0f0f30009c0d5198003294364c00460662b800143fc2200042080175d00579480907b46640204039724016c08030a3005c04809619917002a61e92ac01220801a2316f5a0801c0800133afd1d8804e0804429000ef480863c25c00064089a18005c0813d1d0001c0802208017a5004dac800608ebac500003080080801607001a20800a12534c001e08011050109b0801e0800d874a72c48026389348005408012310141a0806c080f8e7001318800c082734f000590802e,
  0x2c8fb8012c3828a0004208000530800097971b3503f469ecac003808cea5500005c804208001a551e180801208025e10007248006080146f000df0804c0621a8001208000c5080044504961500060800355047f88801a0802849003e9c80d808039fb059d1c80460215e8000e97b794002869897c0030115104007455d17c0016080244300ead880480800a93016de8807408b025b000040801e5628ec00700801231438c6c801e0801d0904bac8825a0218ec00120801183003bb08076080c76700849c80fc02295c00aa08001010909e883e8080013704a9e8801808001df023a4880420801aa70199ec802a085bf33000180800608000f1016df4805403e4b40002080044303ff388018088e24d0000388006080545f002c5480220802ccb02c47880320807b8b006ea4800a0ec430001808013d90eca608080694a6000340800151015fa8800206347c007e5b14b8008a57805c002e0801433007c08803c,
  0x8004c702ea6c80240df97c001e6f7eb8004808001cd080083300be79000c1698a000280805afb019ef0800835d2c0001802bd300018080005308004250417a10040133560004e08018490060cc800e080017f03d5f880360812fd7000ac480640800397004a7c8050088c219000124802208000670ede70801e4375d4002a28728000080fd910001276d91400660802ac500ae8080de02674c040c0801a230057e480febc3d70003608498d300011c802208000359bac0080c6573d5c0032543fd0003c3d4e8800042327d000180800125061920807a06a84c009a1602480068b603a8001e0802cff000754802a0800dff092e78808e082c8450003e4800c08000f1012504803c08008ad00cfcc8014063f5c0040080e1bf00036c80180811f51001404801a08167810012a0800c01ad3800220fe76c01340814a2900073c80820807f87005da880240800a7500a95080ec,
  0x8d2cf4002408204910001a4801e080017b07f440804a0806869002c8c804c08374b300030c82600e51a403125d67f0006a08187570025bc801e080206900582080540814f15000948803208013190014ec804067959c0014080010f00d85c802429e5c4009c08e9d37000014801c1f1afc00380801079001304802e080215f018948802c0801b7312f550802e08000650800239142315001201b0f0008403abd8000c08261eb0005d0802608001df080050300d4e5001803c464000a08603ef00006080ae02199c00320b2420001e08018ad005f0c800401f92c00020801253066388801208492bf00007480125f8ed000ac08048f700fee88024087865b000030802a08004eb0197948108096a5c001e080af6d0001b082d01aeb30046e080be5d00033c8036030018002a0a1931f00000c80905759ac00200800c0b012ebc801228cc700070046f50009e0800a130982ac800a080005903cde0804a,
  0x8012291fd3588026161bb400ae0800a5707b0e08010080002b1878008032a9ed9400e808008830078b4800c08000d358623c825a08003c722a900827c0ecab8008208436db0001a4800c10f3d4000c1826c400064a4318000e1df674004e0c56f00016080064114423480cc2199fc00060849c0001e0804d8300d65c8014080030511c924805a0b0d08003a08002331fea7480327582f000880800e2f045cc0810a080028d94ec3481bc08876cb0000bc83b201b270001a08003e5014f8c80d2080025907a0f8803c09ce000040211f80001e08b262d00002480300800d3d0056dc80260391480072080195106e9e4802e05e3f800500800a750020a8800a0f2f1c003c0376a400540800779006384801e3cf2b80008080150b005fd8803c0d9240001c0291a8000e10352c00600800e21000fdc80a00800ad906084c80300804ad5032a548024,
  0x8012af1ef384802a08005170279788030134ef8006c0801f97000900811007bf20004608002c500972c8014080037760bd64811854450c029c3fa2bc000608048190003688022080010d03d8cc801a080179b001640801806929001560804945016954800a138f300002080012503afc4801e2fb370001008015b504d610801808360850000c080440800827004718800a019adc000e0ad9e33000008807619ec8400980804159039ebc803c268fe40078080f91d004aa4807c085a4f900009c813808019b1026a84802c0bba1401e01ea70c01c02ed3ac00140ef8b40010081e8cb00024c800c0800989023eec8020080ee6300074c808262406000f20408a400f0081654700064c80a608024dd0372308162695304001a08010c900d138804808924800d208008ef06a7bc80280818e870001748006173b38000e0801231003efc804c397b54004a8dce00001c,
  0xb6d70000660800fef3af534801c0802beb000594802006a05400ca080020b08002cf008cb9000211000c00281ad0e4001809d3c7700000c80d80802947050d6c803215a750007808005db08faa08244080788500e3888030083f583000108801408054130037308060080132d0360d0807c0800ab501741880020869e9900002c80184cb554005222470003360800cf11cbb04817408008cb0069fc801a08001a30751e8804e0800c5f00524c800a082ab450001c8802c0802cb3002630806008022f705711080180803f3d046e8080060775b4000a665d6000480801aab01f3b08036028374002c08185f900070480ac0a6734016a080010d08004b1018761016e11dacc00d80806113001b4c80f40800577006bc4808c0802983000c14809a08010210058e08014621838006c0802fa500406080282ed970006e080280d01bfbc801e3f261802380809e870019688002046834003a08109030058508074038278002e,
  0x8002e701155c801208077e100cdb08032082d79f00023c806a0c07f800cc0802eeb000c0080060d17e4001e037d28004a14b454000623172800167131e4004e0809e270007b080ba08062db00132c815e08058c1002420803a68f814001e02be90002415ade800426191040026058798000a217734001e0801a2f0091f880561bc194002e106500007e080032902fd3c801208000f1080022d01eae10020080684d0028a080fa030ffc00ea0800b4700619880c628b98400e60800d853c7e80801c080163d0026e8803c080580d0004b080960edf6c00621222a000060800529258e5c8028a7f82c00263366680012080042d21947c80dc0800101080028303242500bc08001af023c148064080b75500024c801e4c19a00470499a000010080091d46bae080122e0b54004a0818a75000ab8801e14cf2c00100bd08400a2081dfd10000788044,
  0x2f7f6800f608030cb0087c48006bb17a00040183a200018247530002a06f414001e106da000c20805615001e4c801208002410d7968804208009717d872480520802737000a50803e0800139013424838a08000e93df600802a0479b4000a0800101032e38800208029f300c124808a08001af6b788080f40bfe3801ee04ae1c002202f478002001f3580028080223903bd788018080008b3a7a1880840800241518970802008024190b20d08030156cb00046080132d008dcc80301bfad40072080cb53005040807a04fbc4002e0629d0003c0800cbb00511880206b001800ac0812dcd00042080420800611194ed480500800a13006b44801e65ba8002081f32900002cf2c7400160252c0009e0800e956a547c8150080029360122c832a08000bf0407f0811a2a59cc001e0810217000e60803a08080410009e480180627fc00421d18280042,
  0x8000714a91f08062080025138014480301ad1840010080100300267c806e0801fd303113081b608d865f00007480e808005bf0100ec804a080018d013ae081420295a4040417948c0022744c900008b92d0000340807fb5000858803c080de97001920806608000830f36848056080a423001108802a080181d00796c80120801763002b7080220819d65002214803c8e01dc00445ae0d400520810c810003a8807e080599900945c8224bd63a4000618192800288dbb38007808000a34073b880b009ddc8009007de1800a0c9aae800b4083178d00015080ec08003a900764880be0800259080051b010be5006655c29000200c079000600377300036083acf100064c807e0800a9300557880481d09d800ca820f5c01c88adf2c0002c97090001c165738002a0800823008e148048034d7c004a0801ca50657e0811e23493c025807ad6c000e,
  0x3fd8c0078154a04001e0800a1f028d58801248cce4000c0801c130036cc804208000350800083754c99002c0895c0006008004ff0188808046080001308001b126e22500020815a9100035080060803cc700257c800a0800d870b4630800c1209a80008d244c8015608049df017d7c827a4f7d78000808003c70252f8801c0801ecb031740802a08bcfb700009c803807288c00be080051b00768080183bc670010a0385240394080c91700036c808c07658c00041e8694002410c614001a18e6d8000a02f7240014080047f0800557005105001c08000c10255cc800c0858b0d00012c803c665b5c003207945000180808d370003e0809408002870140b8806c0806f53000d2080b608000e9949cac803a709e0002120802c17001acc801808000d308001510ad4dd00460804043054ea0800609ea84000e0df088001024ef280044026b30002a061d3c000c10a674000a,
  0x803079055cbc8086080e767000f3880ea2504ec050a08001b700fc50802a083f3850001cc80b2080002b080010f0b404900360809eb30007748066080610f0076e080120a40940030080035f080087100623500022f35480012080089b006d248034027c3c0012122f2800260800b9b0101cc8004080275f0998c480427e8730003c0801c2b0c0c48800e370cf4004c08004fd02b0748018080386f002cdc801208003d700cd508008396c80008e0823f530003fc803c080817f00873c804e51fb7000420800bdd08421c80380800dcd05bb448052600a38008008001cf06d088819208002b303a3e480b208044c9016170800884086000700800097029040806204414401f81ead740010051b04007a06e75800640801c4b00d89080480298e0000c08011fb11ea88806c080017f0445b0802a080056501a7248006092a900044081f99f0002688034222ae0001e085715d00003c805c082ef750001948034,
  0x829b3d00068480024ce3b8001001c4580018080170f0131e880264ea8c4001008074ab001d3480360800607004680801204e96c000c558a140084cd902c00cc0800b5d05e8fc800e02c25800300807c8001653b38c001e080007108001f311784100128da1940026080e2fd001970801e080b0bf00059c801e080a00100492880160c669c00261345a000480802f51002030837808034ff00fa6080960800265019ea4815a347d0000c808006d90868f080060816b0d00044c808408013070079dc801608000e9080067900fdb1006c08a826500004880480800cb3150ac880260806c7300190c80580ff5dc002605518000180a7950004601adcc00ba403470000c08014b10070f8802c0829b390000e080460800fd100357c80603c30fc00120802b4f0150f080780a548000320800c89088b7480780a2df400ca08cece700007880b608443c001008022850030248084,
  0x80050314d0a8800208000bfd412248054084bd270000c4804608013691ac880817618d15404080d89f401da0802bf301b6508046023bd40006022c080092080008b2a02ec800410d4cc003c08086c50001bc8038080025f0800287055835000a0802a6b000ff08090100002b4eeaf0805aaec72c001a02889800340800653139c20804208105830013148054080501b00077480380810f750034ac80061cdc0800e40800f07031cd0802808000e908000fb285ea100920804e1d01476480160800b891e6db0800c08000c58ae6888002019f4c001208008830d1b9080286c3c0000b40800bcb018138802a024f9c006c027234007e0803acd0014d0809008000ad02e0508110a448f0043e080076111a904807202d0100036858ebc00340a04c40018a9fdac0018080071f010df4802a02a828006c1b2a90002449573800600598f8006c08001f7502e30806008004c7002f708012,
  0x811e4b001690801e08006cd472ef4807803bc6c006a0801e25003870830636318c04867178e800262976ac0004a66c14004201cf8000020803235035e1c8048080dc99003a4c800a0801087011298803008293800480622f800060802051014bd4802a024798003e53257c009c08058bd0006ec8006852b38000a109e54001a174580002879f770000201bf64002a0800ac10042e88018080138b001f4880723c183400280801ec100207c80ce0800923001d98804808007f701970885ca080028d03001c812c0f101c002e081400b001b008006080215b01224c805408000f108002690ab7bd006008036cd0006248024085bf9100012c801808002f900cf0c80140805a170245d4806008089fb00a3fc800a08037c90137b8804a0433c400100cd6a400440807a4b015a34801e080169300116080240415d8004c0cabc00012041874004201d7a80030,
  0x5d8c94005a081ad59000558803c08109e7000d50811a0800d2b006834802608005b3016570804c0808e7f001e488084d6c3b000207c6bb0001008061390090f0801a411bec00c61f11b000701b46500054080010d08005fb011809007208017c906276c803e0800eb70035688006080011908004a901e4c500284d5fbc016827978c0392ce8d1800b40802069090590800608123fb000b54802a0800445087490802ad837ac000662a2f000161e8e5c00789b55cc004201c1d000e00801ef70feff08066217694001e0800bb9040f5880b408022850010a0801216eddc001611b590009e054964002e0ff0180024080000d5fee30806c08005990031c88008a7bb3800a221b224008a08001010389f0800a02c4840014080233302644480ac08075bb00117c80120acff800e037e9880028020ec8001408004a3005fc0809a72078c000e,
  0x39f08000416722000120a1b2c00240a4ea4000605e3c800aa08057010019fc802208001c123aed08006080629b00c12c805a080315d07179080860800acf2a9bcc851008049e7000ff4805a1877f00028080013708002590386a1000894dc30000a6a851c001a0b4606d000008807008011d100afc8800808001b70439e88082d3e0fc00360462d8001a08006650ded248028099619300000c802a080001f08003712c835100e4080136701b078800e210b2c0066a840a0003a080230b01a6048030528ec4007208000bf10b6188012080047f003f2480422a5e800006337284007e5e30f8006806a9d800540a7c0000a00e0f4000960ca44c032c0800b23011abc8126414490000a092c4cd00000c804e080a76f007740806c156af80030046218002007e33800727b4334001008000350800049088af500120818ceb0004e0802c0591080046,
  0xcad118000808021fb065f78806608000f1041a8c802208004d546fa5881400841ccf00014880e254df440066082f9e90003d881e21a155c0360080640901720c802e3459d8001a08006fb03e83c803a08003971d7d20806008171310007e0801a99e8dc002a02aae8004801ce38016e17636c000a05e99800140800175010810800c151168000a0bb4940062463fc00052080ae8b000264809c0233f400ba0cabf00090080d0ff000ab0800c0802a010035e8813e080018501b8ac806004ffbc00240809e0b00927c800c06a9bc00060e1390001808054a90164a0802a03603c010e0809cfd00e910806203906401c20800d8d393088809c080008b0800355061271008408002591e4948800408016e5020460800603d73400485f8fec0078548c04001203fcf00018b7d8000030080fe630019e080140801e01099898800608009a30302a480a2,
  0x967ff50000188042080003505856c803217ea90000a07bbac001208019790882a88014140ab00010116fd0002a23238c004a0809151001648814405d1a0002a0837bd300006480ae067eb001326145cc040e0a306b1000010807208089db0067cc80d808011a5000d24802821983400240800dd5001ecc801a080003b9ec230801c082405b0000d880420b643c002408003733d2534800c0a67c9100000c800608003f501c66880420217d4008a0800bcf235350817c3491480012080015102bc64807044d45c007e0801475037ff8800204cd74004e2f2ac8007c080b2f90090c0825408022bd0118b88054080114500323080b201bc240032080846100e9988022083a33d00006c801a3b399000ee0c933c00a41b8a1c001c0803e050008ac801e1ea2a800680c59d80006101c240034239dfc00ec0821e4d0000f48046080548f00d410800c,
  0x80058f07d0608030055640001608025cd013b9c80260800c2f3f22588046080b8a50001a4802ad222c800620800d4f00373c80b20805a1f002640803816b13000b208a3ef500006c806c02835c002a08006fd34bb40803808703970000d0803c084bab1000058802408079d500ef5080460801ad704dfdc801a02675000581bfd20000e0abfdc00345dc6fc009ec7ebe000f61df80c04bc08f0c2500001480d008065f300609c8018479afc009208001f314bc78804c04a4f0000808011ef1a01208028080551b000b7081343253e800583db438002408017a50178b080060804d0f01449c800e40b1480012080607300389c801e080739f000478801655c7f40008502da4007608000e92a6c00808661852c03d0080019908005db01755d003e0800d03019cd8801245b10400e404183c008e08003fdccafb082820cab2400d2081ca470002b880b00553180028,
  0x8000c108005cf0174b10090080010f354550804c0815659000c4880e00802f81000c8880be08001c10a7d0c806e08000ef14a92081ea1d99f400302f64e4049e0800f4d270210801469cc6800c40804d2f012d80804203033c002c080386500a18c80180e597c000696d448000c080891b0002308036048004003608025730007d880240982e39000010807836d6400058080037761e1b0801208001a31307f48044072ecc007802cc74002e080e0b90003a880083bd088002408052bb0004c0801802d95000a8080015d02a1c0803c35d8d8006408004bd00438080500433a0002808014cb00f2d08030ba18300114085840900022880c20812b8100040c800c0800b570f9934801e05947000285e812000b68d88b4005a0807d4d011cc0806408008230d687881e215afe4001c5f93c400844ce27c002c3bb0fc02d4b60ab40042044b500068,
  0x2b15800320800dd3002b9c801e0e0ab800548451e0005e08009a93aae74844c53361400060266c000220803aa50004d4800c0800e210015fc803044b2b4000c0801837002de4802c080007114bd0c811e0801c33031b18807e08000df18f6b4816a080d09f00252880dc08f2b0003802a520002e0800115398a5480060507a80098033958000a08094690003b48006092122f000018805c08004b128e470800a0800cc700855c800e048040001c0804fbb02b518800c92d810004208047ed007b0c802ac4fed800bc77ea200210081cc03001480839a8fa00c0020080e875001c94801c0803e2900495c80440801c13009ea4800a6d150800560cb63c003a08184270009488050080015d0499b8803a08000c70800293034ced00020839b5d000200802808007271bf270802031171000100808bfd009c90805a05132400800806c670140cc801008002dd3a6ecc80420800ce51f66988044,
  0x8008cb2362388042d63dac00320510a000340801115118c0880680af4f800540813643002380801608038c9005d8481da080219509102080b41319e8009c08003733cff0081580807af9001070812c01a258009a14952c00140ea6bc00de0802047004ba080400808f1d000ba08018080a897002730803ecf1dcc00a813a58400a00800cb5001e0c808649aca8014acd3784018c083d5a100005c800608006530903e0801c0816c430000d8803c873b7000300800175018c908002cecce4000a177b58005a1585bc00f60804c3300310880660800bc3069834806c08006fb00ab2480c808cea7900001c82a0023a6400120800061080010d16720100ca0be2e40072039498005408014710016e0801417b8880048056c4800280801faf00b83880180816b490000a8801808002ef00b778802408614830000308032080102108b47480940800c5f00149480300800647002a6c80ae,
  0x9021d50000148004080467f00bab4800612a200001808005b3053a908024080017b018a3880bc02785001e608129c70000f48004080055d00b73c802403815400240288fc00300aa9dc001e08001a51f3d70803c080064714a318804808004450412f8802a03a554001aa5ad80001e08058f1000314800a080085101b270801a08001eb03376c80060800a6100a4b080287996e00020099dee1000020800c0800dc90083f880940b80e0003e103d24032a3c3af0042a100004305b464c072a1b488001203756c00140ce6d4002406751c0048080c8a1000f148016080060d6a2d08800807b638001c798780004808009fd00339080e4081bec3000198800c08001c903543080027e94cc00280808d3700ad0480060800aa9064650801808004b11d8c80805c13e0580042081093d00134c801e041938004003442800ec08005fb016f30801e0800443029e3cc016,
  0x1c2c480146080db4300010c802a080023b2d5d98807c6868e0000608001a307a6ac80021c4ef00030039a30004808001c10470208012083c78d0001548066081683b000770805808004272fd3c0806ed609fc00480801cc9000cdc80641bb3ac00146f2d64010c0800f4d006dec801e1d7f9000446f22d8000c08012cd00b450801e454e4400900823053000aac8010080032908003cb01296d006e7a9e78006c0802a010541c080fa0d03d402ea0343180202080035f12cc5480240804bf10025d48006084cd890001e0800228e464006012a8c4008208036b9005f58802c01ac80001e01e67400240803bad000b0c8022179e98006c0e20e000260c0aac014269b8b0000808001eb5804008006080507100041c806001dca4002a02cc60000a50b5e4003201ffa8003a0800e8f17631c8098080a5c10005cc832a5ca5b0022e,
  0x8006a10038d8802806b448002009535db0000288036032aac003a0386e800120800e59002e2c8084080055705226c806008020c508c8a4803c05c0dc0060080121f494bbc80da083030004c080079d004098824e9008cc005a080451300abe88064080001d0cb3a080140aa6de1000008800c08000c708000d305faa1001c229c3800020808c8100161c803a1258b000600774f0004202edc4003c208dac01c21221900102be4dfc00f2107bd80046a54a4c005c0800ad90101fc80060e63d80016b3eb9c0020081248b0000c4806608093c7000f40804208000290800089222285009a080254f06c91880369d2d5c005c3159ac005a0806c5501955080220f785400080317d400c60808d230108b0805434c018016c100001120e65080900845a69000090803806f6400010080074b00c7208068080198117b1b080e20806b2300098480d2290b380198,
  0x8077b3005134817208009c7007e7881100e0338001c08000f105e9b080025122fc002808030c701b714802401d844008002b86400520807b010002d0833832b340006a0555b4002a03dae8000808005e705d638801e0800427080045d0082b5001850788400040801b7f002eec802a0800335053ac0802a08002810ab0e480d4024e54005408004c1b7a76c802e0800097357e408092080489b0143fc80a0270bdc00bc08000df01fbf4809c093ba4014889571c0038080028d01abac802a0c99c80076081604b00020480240802ea300e19c80360807901005868805c08fc00012008020b900d9408186082b80b0000ac81620ccb30008a025f1c0048080661d001534801c08c40f300003c806853f7ac003a08169ff000e7080a89eef800036082dd3300081c803808000e3010964803c0802bcd02caec81c20805e310004d880700801565009fa8800c080b3c50011708012c52674001a,
  0x80092f01c674800c061c14009203ce3000400c6bd00044080026b01af688030489c68002808000e3080027701b859002008416390000c8800c0844293000160801e8ea564001e0805381024d2880820801b2503630c805a080065b0061b0807a01d23c01c208087c700b2b8840e25e40c012008003290081c480584dc8ec001a0c2618005803a7e800240801273009f00803e629fe4001208001990110e0804c0801ecb0c6ca8807e596d0c001e080049d1fdd3080182a5520001e08002cf01da3c80900800db7008bbc800240970000a008007b5748740804e08009f709311480aa09c2b000fc080283d0d29888070081f16f000978801a080526100626c802a25cd300028080e9d70001e0809008043a9017d008012080c3710099cc802a080848b0037f880062086a400180802fb300f4bc80060806727017340803e07f84c001c1d66f40012021978001e7827b402c0,
  0x8047290009cc81740800cfb00b58c80ce08011ef0015688036080d66100028480300803e05001b648028080413f000e648026083c3d30004608028080032908003970059110020080022300e5f0800c16cc78000a029574004e229de80056080ae9b00029c82283085f40082080036d08003f10043f90062023f54003608053ff01f7c880580801c730f8d1881f46b6d400300080992900074080360f263c001008007cf2410d480140800e590cbc54801610000b3493fe08078298650002a51b484000c082657b000c0c801a08007db005690804008001cd038cd080060804fcf007a94801201f3e0000c080138b0026e8805005bf18005201f80c000c0804a5d000d14803c0818f5900078c80540451740018285c9c021e03902000180cf410020e1877dc036c08002ab00bf7c803618b2b0000801a48000a808005b3011990804e0805f3b000464800c02191c000a0872dab000168801e,
  0x4b8ac000e083a9bb0000b080b40806421000cc8800603c62c003408085db0016ec800208005c90026f08010080103d0267f0806e08037d500071c80669f957801d8036048013a080017f045d048192080006b080041b02c7e101da01d35c005e0800191075150801e08020ef0507248038755b94006a0802e1f001950802a82c1c4005a0804c0d01b6a88014a0694000420800cf70942ec80340809af700021c801408000a7080051504ee6d0018070b4c000408002a101116c80de0800a9737417880a408016cf006a1080f0091d500022b5ead4000c08004454fe0fc80980e2664006403405c007e08003df03f6c08024142c98009e25e92c00460801dc50353d0838608003ad1283cc80b20912c0008a08001fd01fe3c801421893c003007315c001608165290008e8800e0805e450027dc804208000f1016b98804e08016a903ae4c8006080028708003cb0114d10010080154109dcb08036d27fd4006c,
  0x9002f5000018802a08001cf0090e4807e3243a800504c03d800160832be70004448110080040f080062b00679d0180080166d00488c82340cb724f000004802408000610572cc800a859248003e33721400ae0815dbd0001d0802403e91800400800c9d09edd8805a0818b350003e4803c1320e400560800209073910805e08006d30021248018080393d0118d48024030864005a080003dba18a880aa0d0c9400cc0277fc00dc08001e76b26bc801e080127910b9a8801808000950800199231769003c080038b005880802401e85800020806857001784804688b918000c081e71b000090803c08011fb0559c8805008021b50952a8808a0801b9d0a495c80a22012600010080033d0114008194155fc8039408000c58b2030817c0800dab0243f880b808006cd019b788026080193109013c80341d3de40024080041b00b424800e06ccd00012080008308000a3064fdd008e080241700531080a80800061080026b08ade1000e08313d3000964804c,
  0x81df1d0000d880620800dfd0028dc8028080050905a12c80506ed94400180805045021bb4802408009e33ab86c803c2f9e640052084dda300003080241174080020080175d002378801608ed1c01ac080160f018664808e0807a690064688096076ca40062080004308002bd05fc09002208000ef05bb9c803215bb30008808001f700816080140800089c01a9880cc080016f00c6e0809a042f6c00de25e630011021ec300034346d28005055d498010803cf68002e0824e5100006c800608002ab02e77080b6065b3c00060f37580018080946d001eb880760801eef002a6c801408009231148ec82560803f670399a880c8d39bf80022028d7c002408006d900b46c80ce081e263000c508078080991700ee00802e133f44002a08009d9017cd08002054ee4003625c36000368d490c011a81db40023e080044f30efac804808011a101089c803c08003370e63ac802a,
  0xc03a000280800101080019114dcf100020472b400120806ef300e4e88030080022d00d058801004af580024081298300096080666307140042106a70000c071b3800bc08001cd009e0080840813a99000a2880b808001f70cd0f88006080095f00d0d4803003728400b4080161300174c8050081ea4500199c805a31db60006a0949e6300002480bc412aec001c575f1c009e0802309025ea081d80801acf0e7810819808001a500abc081ec080109300fe88809804fc78000601ac3c0006086f371000020805e05c124006e11aed8004616ea5c00200803fdd019654805409527d900001c800608107fb0011f880222763cc0072080018d00a0208020080130d005d2080fc084353d000068801c080003b0800115a24ef10048289260003c080c1db0007988008236a68003008029ed09b698800a09e8b8100000c80781f5c3c02cc080a1e3000c7c807e080040f08005db00406100123b087c0022,
  0x2935b400785fd6340004080096b1805048032080016f080060d010d19004c080023b0257408050080059f0d9ca080b40814669000cb8800a0800445011c9480240813aad0005948060081ddeb000654800e0809cbb000200802e028dac0048325074007e08478eb00013882fc06e3e00012080028714819c809408cd31300006c803e08005292703f8821472e010017c0f9c2800880801951000f18800608056ad02048480140802cdb000df480101820f4000e198b18000a02424c00260806731000608805208095090019bc80a85acdec00443e213c0070083354700009c806c0802da100a08c80029cad20001203109c000a08008dd023118809e37fbd400d80803f910003ec800a080017b296ce880d8a95a3800f2b355ac024c054ac402e8085e2c000a08002230449e8805a0800ffd006e7c80080800a3128c43c803a08091bd005fa0804e229e84006608000bf08000c1bc3929008c,
  0x801e2b000a3880840801c270b0b8080d208022e1043ddc82462738d000a207f764001a0804e370005c880480386680006244a44000603cf10009c08015bb015bf880a0080501b000528811c0416800180040b80018c080378d0006e8803c08009e31aa890801c0801ebb01ecd8800606cb04002008022f703c5b480d6080065b46c5c08030080007f08001390ea5a10008080232f0b527080120801073002b04801660ea00002a0800409248f9480c691f6e0008c081911100129881da02257c02520800241008fb0802803c060002a08020fb074b44801e92af90001808007eb8f472080380a31b0001c37774800660801a890bedac80a80bd42c01fa0ee1a800040861027000060803e08000ef080035901a645006408000951139c48018117bf40006332520003025b90000665f94fc001208055970115b0800c0800d2d018fd8800c032220001a08006fd00269c803c,
  0x817b0f0011b4800408018eb00498c8002162f88003488d7f0006e080463d0008cc804c08001df01529480aa0814c1d0005a882c208005d50ffb34807e09ea48002ca936300004080199302ae28805008101f900050880040d38c0000c064d8800440bc9e000a808012231351f080280b1a80000e5c8484007e525058003c1b805000640d2ac8013a04f19c0328081165d000a5c80a20806f650002a0802c01e998003c0802353001a50800c08002d70451288078085deb90000288052b594940014147e6c003a12694800181c6bd800061f089c001201e378007808029bf01bd688254080269b004390800606101c00d00289bc007808039a70042e48020080041b008c8c805a0814665000280801868057000100802f83000a50802686b4140034374fc400320803f5903897880160800c070081fc80d40800773063554805e,
  0x8073f3002b4c809622fb68012a082e0670000e483fe061a780028cdb9180060080011b1208b8800c095af0006e0804a23001c64808e1dfd180206c615f4001c080275502808c80861b3b98004208001a508006cd012a35001c13242c000c0878ef30001a4800c080227501071c800608371e7000270806049f7d000080801f8508c5c0801208055b700eccc805a080224f0123688018019ce80018080d83700423880840801471009100806c076628005e0207fc013e08f43001e2110534022e0301100154074b08000e2801fc003a08000970c2e68806008002411337e880200803b1100cb48804e0c64ed300000480220801e130358f8803208001850468bc80a642f948002c080321d000490801e17180c001223c8f00016020a54000208020c302bb20801e8ca8b4005808054eb015b3480060800685031c98800e028a44013c63927c0308,
  0x8009a30475f883264260d4045008019330027bc8004082856d00006c800805030c001c6d09a4003e03c0a00028302af000140864beb0000288034c17e8000560c914c00100802d1f064c74800e082ddaf000338807c080097756c0a0800606a6ec0020080215b000a64802a08000fb08001c902d80100060800ae50d774c8004cd3f44003012dbe4004e080080502451080c808001fd08002330358a1004808044a5005ff0802a11e24c00280800a7b2a0ec4815008033250021cc80200858a0b000104800a14c6e800f00806791003c78831e060a4401ce0803d7b001680803608005090151a4805093f5b4001213f750002e080259d0036b48024260cac002c162184006602bfe8016001bac8000c05865000240df638000208003df0061ac801c1203cc000eb15d10001c20ddc800440800cb333a8b0804e0801dd7115144804c0219fc0014,
  0x8009ad00ec9881cc0800377012f608060080083f00d260802c13334800165dfb9400122f7078004408001a548c290802a0800dc7001c1c804875898c0028d11d44001803345c0042081267d000948800e0997e4006008d08c004208039230174f88054080049d01a2408036729134005408008e91095f480480622f4033a0800cb9001d88801808017f300d998801e0801aad00daf4803808008f5248ca4800403675c00e40956bb9000024803e0a6c00012a080022d1b6c6c81b00818dc90002f48042083a94b0000788050117da8000c9f6470009c0803bd702dd28800c01bbc00078080080fd86850807c509c8800420806253000b0480320800071080017b0d985100660396ec00841caaa4003a97fa58000808006b90038688004c0f1b0005608008bf648f5c805801f2b4004294b81000060305ac003e08021dd0023f880300800eb90054888058,
  0x1064ac006e0801ebb0039108036080064902d784802a080335f017e30801226900c0040080051700ae3c80020800527008dc8806a0215ac009e080c5750018b8804207b16400040800d21002cf48084084ff9f0000b4800e9d2f0800282da908001a080de3b0037dc801208025f7002740800a036414004216e168002408000f103e7608018080041b0037b080500ba85001a8081951300024085b80808e150021f0804e08016ed000ce4802c34dc3c007e080253d0d2aa080ca08058f100051c80a2253cc8000868c4b8000a039fcc003808021b5037774803c0858dc001e080045d017740801808005d58d2090801c08085b7000258800e080014b01d7dc801c0702e4006e03ec18004808032f90012c88024021a70005e08039950748d4800e0808f83003388800c0805beb000460800a08001eb00d94484a60820a250002808054080562f001e58805808a3c3d0000a880a808000df080042d03bad90110,
  0x50664004e1a2908005a068844003208001df02a620801808000df0180d08012021ae400121295a80054193b80001c020ad8000208006170fcd3480eea32768004e08008150d076480b40800283006504803208009fd34a800805802d7b0004a03aa540042321aa805460a6cc4001678f78000480e09100008080007118fce0809408010a50015a8808c03c520007e02959c0006024bf8000c0800d1f004580806c09dd7800040800e213979e0805606da74005208041b7013d10807e12addc0048080245f0029f48044080138b01493c8078080016f00efcc801608079c90005a080120db5dc003e020080000a205fbc00e404b5f4002401ccbc00503c70540030080018d01f33c8094080354104d1fc80b408051470007bc851204b0b800183f8bd800109d2a6800984d9d38005e,
  0x8006c502b074804e0834277000330802a0801b2500203481ca08001337498b880a206479c01fe0ab41800ea028dcc004c080019900e51480140c9ed97000004801c3ceba400480800503307ee480b432bcec002c70516c006409d5b4000208018551a73e080b80639900018069a80000631bbac00a808012d101fa1c800608028c100c228810e047b2c01c23900d8000e0ccd7c009408002d7262974800208024d901ae10805a080040901458480ac32f04c00bc71b46c002e08009e303b6108098020c60006c13ed78000ac8c9ac00061f8be800363137ac0066080183501d010808a0800ffd19ac4c8276245eb0002c2ea8b80046089e9a700002480083f325c00120aedce7000008803c14c7e0003c067a1800060839ee700070c803c05e18400a63c8d180122080001728210c812a1e19800216,
  0x5e3bc000e08664ab0000e080a0080ced700072080380803ba502e810802a30142c00a6058b300006082399f000edc831e0800af1001d2880120aed44003601a9b8001a0807a27004f9c808408005db1218c480100b87c40032021bc8000628a854000608178d50000a08016399fb400560323380096081649b001ccc8052028cf8006270ba7c00180800097080024b0383a5009c049f9c006a2e03980096080095f00521482ca0994c800f208cab79000014805a08003b9041960805408004c7005df88010080004724cc7880120801d1b024ccc800e752248004e2cf59c008a0800bfb0016d88022ab01ec008c01d7c401669513c00032970e6400a001f6bc004a041c6801021571bc000608007b500242880060850081000074804205c5a8009a080052700ebec80120806f2f015f30802408000950f8208806608001cd2221bc8018,
  0x22db38000e0800371007c1c805e0800097091680800608181db0000cc8002060ef0001c0800c419cdc98803c05f1c00018080015d13d8b0800c613518024e0806c1900c80c80126f7fa8007608003a16703a48026080e791004480805214eb3c001e78b22000ea0941f4700002482100fbed40326080116f0d4720800409078d50000188014080bef3003730800c08020b900b7f880360efd4c001062aa14001a49d9c8000402a57000240800527002c88800203e66c0016080079fd6b6a8809208112f9002ecc800c080108501c924802a155be8004609261270000248068188fb400341d3a6c003c08039e500102c80cc0346a4000e08fbf830000588040039438010403a19000300802867001a9080a203d09401f08a58ec030e080637f00041080700800a630018308050713c3000060861a290000ac801604bd98000e080003508ca048010,
  0x80008b1228008004080002f08001013830e90236080371b02c8ac8064086281b0001bc801208001d3297c60801e390b7c00980cd669b000004802e0800f4d002b98808c0836545000640800a71b86c008c040484019e25841801b40800301043170804e08006854277ac801406fddc0048021764000a01e61800da077f5c0168081618f0001dc80ae08145c70002988076080020b025ddc800866aa8400160800241080025705f281006c0a9cf8003e0802fab031d44801207b7b80004814e00007e25485c0164080248500265480d0086e453000054800608c969700003080060801a23000dec802408086b7002ae4804e082d6f70002a08048080035902cf10806206826c01e60800515105980829a0800d3d4759b480542fe75400043428f4007804f7dc000609f120007202d2f400248056a4000ecbe228003c08020ef005c60803c08015f700137880040842e950000608084,
  0x800137bf41b080600812dd5000450805422f488005011fba8004c957d500002080013908001eb048045008ab7dc880066081fe590009c483a0c4a01c0182083c7b1000268800a0800dab0c67a4803211a1d00024027178001e07dadc007209f9880004451fe00066084b9cb00003c801e08005a70460c88008081c8f500032880a20254a40028080049d0602ac800c1f4c34000605b2f0000c0800ffd018d08800e17d7e4004c124ddc003c1bc7a40080d2e7dc002e0a6cb0006208008210d65dc800a6d41a8001208006f7003804801e08001c1026ef88030503d78004808049e5028fc882e408002cf00eec081a408047dd010dd88228211528001c0812973000ff080802cb8b0000a095124003c080160700117c801e0801e2f0397f8807e081afe700033c800e0c8c5000340800d550261d8809008000494e1f088014080635f0036a080f0,
  0x800d2d0017b48006086fbe1000028800a08021350311dc800209a491d000010801008003a11b2730807208016b518a764800819544c003c959764010c1cc83c003c08033f100516c803e583888002808003131829288044019ee0000c0800833066f08800a080236302b854800c7877ac004208002e300da888066080013330ef1c801841b5fc003008014a1002f7c807e1c7d00002420f17800f82a2ed800f00ad172100000880a2019cb405a608001f307a82880040800d01054bd080121339140026425360001e08297050000dc803408092bf008964806008508f90000e48006080024bd52fd0801808062dd001440800c134b38001208330c1000054800c0843b350002948012080b087000d0880360fc984000208000ef08001cf087b390010349428002a080033505d6cc800808d430b0000648016081058f0004f8800c021030006e08014330139c4800a1877a0006008033ad0054608048,
  0x800e210016f88014080007f050ff0828e0800161016564802e08611b7000078800c051c00000c080766f012a68807e2f88fc006e080013770a17080360829f4003a1000017bd65108038025f400022081387f001674812c0881e4100002480f6080007101ffc8820a0e660400022c0720000c02c1b80040b3ba880032748414000624fb6800a60800175080028308c065008008072c70133f483fc0b9ec2300000480c0080ca5500139c802880190c002014b00c003a080034705bef08018081143d000f6080122ddd640008037514001e71651000408eb4b000420805df10010a4803208018f508f6d8805a08000c701b5448066082df8001c080a2a9001d10808c3814b8001c0825c7b000240807801e990007a0c637c00040800fa301230c8080074d040052080092b918f3084e216949c01da0805471001f2880340badb0000226b694000c,
  0x805e070260948054081e30500114c83ce27631002400928305000010801e21b0d4003408004ff227f7c803c0ecff400960be8480012080586d01266c80020800355075760803008085f900b200806604f57400040806f6101ca0480122ab6b800c045d278000608927400b602bdb00066620cec000a0a683000140ae39800462d8d8400087fe0940010d9b504000608844000f613ae5c003ed005b801cc08017330048c0819808023d50015908138c449a001ca08004a300e36c801808012b9000be480b4081012d000674804608002bd110778801e04d0dc00786178d400320803d7b0008d8804208002654e181c800a080543b0003c08012080006108000bf0701dd00020a92b8004e082a7c30000f48042d24f78002208146030001148068080d013002fb48102080056599cbe0805e08004eb0800517003c9d006804b0bc001e0802dd3001a788070,
  0x8002ef043a74803608a3aef0000e080060800e1d00168480760b4a68000808e6edf000028800c0802363000880803008033830012208022080a111003834801a08008bf3fd5b880f0020a0800e408017e1023b00813c585d9800180802f1100100880780927bc5000018802a080041b0b93ac8014046c1c003c3a4ddc00280804613000dd480201dfe9c004608005e708008db002749010e0800d85313e2482f00477dc004e0317c0002e080132d014bbc80060851869000228809008023330328c8801e0800185011de4800e2943a0001008000350858c0804a443f84014808007d300945c804a07d54800b20807ea700edcc8074836fcc0096080100f2af310806408002dd3ea31880320819c1300010c802e2ee7980018062478001a08012af006434800604d4b8004003622800141639d000060c87bc00be080001d080002b08cd4900120800a970352d48096080138b000d0880020801a3509a5ec8040,
  0x807225003ac88032080417b02ad54801e0801cb700155880480207880076080071f1f64dc80ea0864def000048825a67d59c014a3b3050001e083621100022480100801b55001f2c805a6f1080004e08005f3028d4c801e080286701594880c80cefc8016c080089f005ac080b41946580014080e2af0013708030080230b00091080344bae48001e080012500e36480d808002f901410c8014082a2d700005c800c07afe4005a580048002808003732a1ae8805a0802f6f05c3dc803e08060ad01c1c8803c0ea5f0004808008ef01f88080100801613015ae080e607225401080816baf000494824001b7c4000c08066b500136c803aa0921800480201d8001254b3ac001e63436800d225d3ac004a0802b4b01ba10811e08000350eac54807208000bf080af080cc03160800061b8754006c0358bc0038080006d0911ec8006184ca80094080028103dc508002,
  0x8025d90057cc812072a4ac00260800805145480800a0c3864004201f7b8009008018d9047d7882364ac4ac03d2043408001c77268000121aefec002c0ea4cc000608100790000e8800c182fe00034080ede30006d88026080019908002ab030bed00540804ce7001384809c06728c0078081450300224c807c082a1210000e480380802141000d34800408007372141dc805608001f30c83c0802808000437cf8308048084224b000120803c38824801e2081e14300064480220800125010ce0803e4cb36400820800607b6292080500828907000140803a0815f9b00066c80020469d800ee080011bcbf6dc802002b55c044201a47801160801cb50ddbcc801e080163d001940806a081328f002394802601c820004c4db42800320801b470030dc800404670400260801b3703a93080ac1457e80032645f44001008262d300009c802008459b9000244803a0801ebb0171c0803c,
  0x80118300ed2c80a20800c9d25be98813607d7b40284080424303a2c4810801f15c00dc084340500032481f40d8a3c00b20800481907770802c08000ad08002650357f9005e08005b308054480020823a5b000de880840800af1070430801c037a28004e0967e7b00000c804808001190800503010b6d00260801849028580803402c26800121cdbd4009208012b302f9f0801008003d704cef080500250d0000435ab580026095b5ab00001c802e0802db30016e0801408080230036c8804608148790001ec80b608001010332c080a8080f0a3000e90806a080024102c454857208023e300522880100805789005358803c08001c10bfa6080301830c0001e08001cf03b12480c829168c0010087186f0000248032029e30001e080009d08000c1125aa5002a0802345051c2080340800251020fb88008080ae4f0002a88028286d88000207b9c40030080a9d90015048046052878000e0801f5101321c801e0849d0004c080092b0bcd188156,
  0xc28eff00000480761ee98800260800025b06e048078025e04005a90df58001e08002770800337008c8d00c60802f57000a90800408ab6dd000018800c081fe3d0003908006150c840032080085f21cfa0803a735fcc00244cce3c00120802c09096a808002080055101901c803c08b829d000044806445e67c003c0804f75000e34809008014e700f95480a2080037730732080de08000b501394481325112c0042008000c1015600802c08015c100d3a8808808002570060788062080189b019814804c0d4e7400c80877d6b00019c80041787640074080015b08001c1032195400c080296501f16c800c903e6c002a064e28001c08001cd19440080aa1b69ec004e08003cb0641908040080109d00105080060800209105c0c801208019c702a2a0802005ae60001e0800151080086900cea500900c8de130000048010080127d0035ac801208003fb031f8080a4086442f000148801008b3e990000a88066375bf400800803f0d006afc8018,
  0xa5fd800300343c800120e780400ce794188001243063c0024085134f0000bc804c1a373c003c059ae40096be59f00128b95d2002d008060d900d0c082ca035b840036073e4000180800b23008bf0801c080011b05638880121a37e401080197dc003c0804ecd00033c802608009ad00a1e0800a0800c9161c8e48086080a7d10002c08030b31d60001203b074001c0d0f44000e08b78c500003880a00801f7b09dcc88042080d6c3000f248018080156512ca5c801208000ef672690803c08000713740888054060030004272200400021d62d800880800a1f010c688048120d680012c03fe4006808093a700020c8048080004f080005394f03d001c214a64006c080835d00a88480260abe88300000880f40815b3300084083fe080095500fed48198080020900ef6c800a08254d70006008026080380b001edc8040a9413c001e269c580032,
  0x25590009e02c43400640805fd5009e34807a04b158000c08003b32a794080580425d0002008041bf004cf0801008008c301383080b47eeb680002080187f00392c80ac08272e30000e480321d2738013c08075e50002d080ae131afc004e081a34b001878802008042dd035ee8801c0744600032047f44003c08007db0057d4804808030910a38ac8046080552b000858807e08f57b500003c8002080062377fd988016080017f0800679014bed002c0803f0b05ee04804c01f53c00360801d4b014ee080685e16b000340801ad70112c88042085772500012c8002a18fa0005209d067100000c803275b258002208011f507dd9c80360802a250005e881b8080332f0008d880a60955ab500000c8336520800000e18a3c400d00803ec900123c81c4236a44001803054400160800287ca2420808408002830167e8801a18fcbc0010774b1c006008037ab0024cc803e0825cfd0004188028,
  0x80164f2fbf20800218cbcc019c983754006c0806bff0021548320080241900061c800a0816af90005e88050610d18002408333fd0000b080060210440024083700700024480a02e06bc000e08000bf024ee0809c08178df0003e880780801349010a18821a099d8c00240800a31001c148024080033501640480c808051cb005e4c802808000df00ff3c801e08001c905d04880842ec1700048080023900cf0080b00808e750042e080122fa4ac007e0aa38000a0039fc0015208003cb08007c3004e95019601a790001a120e54003c3cb32c0006024ba8001c058380009226e1bc001e0803b03016ba0802e081f99f0000b480c803bd94000a01cf20003e0bf9fb30000048010105fe400320db4a0000424b298006cc420c0000e0809a7500f13483ba0879ebf000070800a01c68c005613d930002808010c90182a08054080103d002dd88054,
  0x1df34c001e478260004e100015102ea0480fe08036af0663f8801008017cb03e238800208057c502058480240801c450077b4805e08036cd03a620803c8be28800628fc6a4005e081125d00040880920802593000b2c81540801a7b0010a480fc0804d59009fb4810a0d05b0020e5c06dc024cb6c6940024097404003e0d71b8003408003771b633080065f96c400020836649000460800a08023f3000b0480080802cdb000ebc800a081201d00088880140801ce1004fc0815001cba0003c49f618003c08097a500fe3080221dd6b4003c0805b0f0004a480140800b6500da9c8042024b9800400b43d80096080092f002334810a0a3da8010c465f90011a080067f63a92c805acb2518001a477c640012b793d0000636710c005e080c8dd001a28805660e93c00600800bcf03d66c801e080457d00b2c080707fa820002603c76c00fa,
  0x801f9911997c8366080058118cb70834a1605ec000a080215b0594a8803c0919500068080049d0661008016081a9ab00038480142061c40012080027701db58802201a2ec006e04dae8003005174800403835f8001404a9e00010a26840001401b3280018080007f08002390f73a9007e0a648c002a0801c9900f7d88012080ffa7001b1c804e3344f8002e08018c7006cb4801e08d3c0004ebc826c004808001a509e4cc849a0802f110070608192080a6ab001b6480940969d8f0000248044080035b0e74dc804e080432703181080640801cc904e768803c0801b550492908014077848002a6ec92c005e7075c800140a64cdf0000108010020670002a,
]

theorem S0 : RSFrame.seg 52065422000000 52065422996962 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000110510104014414114500404514410110510400510404114510004014400104510504114014104100004114404014010100404404104500504414414014110400404404014500504510410114510504114414010410504114014000010400110014114510000404400114514414015105515554515545514414554514544515555554514555554555515555555555555555555555555555554155555555555555155154555555555555555555515555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065421991808 0x0 D0 8564 = true := by decide +kernel

theorem F : RSFrame.finOK 52065422000000 52065423000000 52065422996962 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000110510104014414114500404514410110510400510404114510004014400104510504114014104100004114404014010100404404104500504414414014110400404404014500504510410114510504114414010410504114014000010400110014114510000404400114514414015105515554515545514414554514544515555554514555554555515555555555555555555555555555554155555555555555155154555555555555555555515555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065422 * 1000000 ≤ n → n < 52065423 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065422000000 52065421991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065422 <= b) (hhi : b < 52065423) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065422 52065423 RSData.cov b hb hlo hhi
