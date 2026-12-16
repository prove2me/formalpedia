-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999760
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:50:50.941779+00:00
-- url     : https://prove2.me/submissions/6c8e651b-b744-4311-bed3-d56e39867e68

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999760. Every even n in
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
  0x1fedfc001e049f48003008000e910d43880460e058c007ac673e8003008001df0f125880a2096334002a08001eb0087b080580801273112560814408a9d80054089336700009081800df950004808003970067e080080f46d0002e74730c005c2e96f4012a08093dd0067c881a60806ebf00062c80cc2a136401c008002bd00bebc804e08001b103ed788134042b0000160801e4f0aa51480140800577008c3c800a080c09b0004388008080727100f8f88064281ac000203b6c8000460800527067e6c8062746d70004206c10c001210c928001c077970007808002936e69a0802c0800eb102e46880300823a2f000298806408011ab011fa08006301e9c001e232c68002c080189b025b40801208224830011e4806c2f7974006608001510173188018080050b0068a8802408000a708001c1035c01002208cff0b00006c8018082db23000084806009574dd00000c956a,
  0x286200132080493d00030c815e0800371004240803a258d2c00061551c000080827e5100059082c808000df04d2e080cc0819955000288812c08003b3020250813803ffc000140281680034028530004408011ef3e79e88054080017b0d85808028080368b001d7080080332e0002e181d6400381bcf44005406cb84001e032890001e099199500001c801e0a362ab000008806415af50002c46923800a00b58180296088bcb70000ac801c459c84008008103bb0001f4801e4374980022080128f000c0c81804e2afc002c0748fc04bc16cad4000a96c2d000320811381000814804c021b4c0084080b48b00048c80120800f31411888803c04a1f000201c627000280800301090960801408001f34e363880240d75d000064e841c00280805a9d01626c801a080004f08000ef0fcee10012134f2c000605e1b00006,
  0x7ee7800360bdd479000004801c60a854002405529c0024371d840014055a5400643219fc003c0800a1301641c80380800b470202c4800a0aaf28004e0800b5751168c811008941b300006482c8027a5c035c809aec0016d40e9800080801fa5018ef880840800859052d60800a10227c00620a30fa1000008804208ac5c006426199c00380a117400220800ad90027a8801e022f5c001e08023ad0ad2b0802a23ba7c00c8080258d022bdc8064080205f000ce4801207f980000608005fb1625f4803c080015d035d0c8062080204d0156988156080011b0e10348252086c4800160802581068de4805a082607d000078803e08003a1053f6c800a0bbd580026c89c2c001608046130009008056083525100004480663a284800664f8074004e08004c70803e08076022b54002a08006b9021de0803e03c04c007601e43800cc,
  0x436f900048100000708000713ef80140969367b40030c410a401ce0801139000cf8814e05ba64001203c2e80042a0653c003e08032a7003b3882ac080080f00a7c0828eac6d3c000a080a651001230800e08215d100061c802e055d8800ae0802f05000eac805a01f1b8001446a360000a080052f007524805a08425e1000288800608011fb0044dc802c080374504c48480702723f4003008093d7000234809e0804ed1000fc880be0da5d400440891123000074802a701de0013e0804b770004548028080105104a8a480542ceb3c003208006857091688096080483103832c85c8a2f834003c0850a4900024c803008002dd01782c80120801ddb03945080180e4ae00008080177b05aeb080360615dc00a6024d38012e2428fc002a7cd8d80042080001f08035480180af8c4003c20b5dc002e080243d0f7260801808002934c311080443715880030,
  0x8019990084e88024081276300104080ca05df9c002403a404001801b21c00bc0800fb3145fb4815492483401b607e3480050122b58005a08015050031ac818c08002c507571c82027b6ca80002063a9c00f00876f4002a06ed800076025bfc00028787100030083281f0000508022cde86400b427ca440042150900004a0826239000344803008024fb002414804608005db042a80801ed74ce400140802a8b0022fc804e08017a50683808136082742700012c826408006839a53fc800808008051a406480584b6dd4000e080341b02f0f0800c0800595003748807608008512dd71c80060801c4f008a60805676a3fc0024080568300265c801890959c01ae08004a941d120822e08a974100006c800616eeb8001a50b81c0004145cd4005608016ed003eb080421800013133abc804808003e582bc2c80240800a85001cdc809a10000839843008038,
  0x88f8c30000388022034e6c000c345dbc00320800d03005fa880602c846800c616522c0028080863f000c84807202be18000808021b300da48828c08000651ccb0083085e0c70000a0b9e4400380be6b40036075400008e0800d550024cc82842cc14c005e080023900c660803c080008b0a588880500a6aa8000608086b3000764801ea74640002e8253fc00e4080134f014b14801a08003d7024548802e08f928d00003c804e080458f00fb7080060800b03b9be0c80620fdae0002a68a8cc00186af834004019acf4001a23b0d8002a0800611009344803a558360016408003a900d8088064de22b001dc058408022008008bf0020e8802c08023ef0628c080049b4f18000c72b5200060080028308002e300aaa103323f43e40018080179500cfdc800a080080f013d88801a0810e2b002aac80100801777003b9480540800b1b0024b4801a,
  0x13c79000600804be90124d0818a8caccc017c095d6403660801ec10bacb882340801c550513708028080135700306080180801a4d0018f0803c171a08001408001cf01be30803026eb7000580723c0005454f828006615e1e400120ba1680048039318003808000fb2537f880820800329010d4c8032080042528a3c080acb604d80062054074005e0800c5f017028803c14b5f000180e6040004816daf000080800ce3049460802253f2bc00600800a6f24f7748020080008308000c1025d3d004e04174000600800685007780804c01ed98004408002e7005f60808408001df01641881860800e0952293484ba1f3d58006632cfdc000c081689d00240c80448d72f40064080283f03dd34806e08002ab1fd248814807852801080819a890000a88014365e000018080064903f47080782254a0000a0a789d500000c8006080004308000f12baf41002c,
  0x8020690225ec80220801a7b005418826cd91180015060eaa0015c51e588000c039cb000a25d2c74001c2595cc000c02b98c0002080b40d000f38804008005e7db7c688066080142100ae9c8032482d580016081f37300015c8084340284003c0802351001ddc8092020f08008a16235c003402fae40090bc583c0116064f70009601ebe4006a0b3eb000b614286401f8081a20d00093481fe08069e3001cd88082099114007e08002232ff7d880a4080019901b7d0802e18f1140026081217500024880100803a2b004cc880123a6c7400420800a3d13c26080e60802d3b007a7480280800d3f00750c817c0807aa50003048016280000352cce0c09608009710021fc8066080f9250001f8809c03d29000184b408000141d8fb8000c080ace10014c0800a09d7cf500000c80564cc480001c0800065513d3880b6080385f034f1c8036,
  0x2c0dc001a3f1d00006a52abd4005a080566b033d38802c08043f90015a08006023b5400120801d990c53b080820803b9f00150c80023ac208008a066a040042080a69100769080a6025ddc003c2b6e0c00323ace8800160850891000084807808001af03ca5c83da1779f8016c080fc430001808044027a880082080004938bd6480080809f4300032c804c050c34000608002e7047f40805a91cb84008c48cca40016a5b6b800563e653c00600273a4001e08026050009a080542a7f18002808017a50fb988803e08018eb099bec800a08000c708000fb04ce79001e1569cc004a0800f4327b1f8804c080005908001190807f10008080a5a3006ce0801625371c003e6b5ec8004e080062b002e7c801e08007db13b82080780801813006590800a0ad4e40014081aaad0000dc801e08148d30007a8801c100980007a08001bb037f64803c01a48c003c,
  0xbc1aec063005895c004208004eb006f908014081abe1001f188004080036d089f4080500800ed52c9e60804c0462a8004a9dc60c001008022670393b480620801835003b5080163090e4001403055c002a0810ca90000e88024256060001608001af0c2fc480860803c0d000818800a6f0d2c0014080130d00344c804232e9e800360813d8d00084480780800d1f3c0ff480640577a400427b570000661676f400140814add00019c801219e9e80052080016f0102e48014020d2c000a2272c80020080046305397880420e2a2c0028131ab40002127cf000a801a7200048854ab001480800139017e808390cb4a20003c080095510234883020800e750af3e4805821e4cc008c16932400040b919c0026082a34d00051880701e3c48007e08262c004436a4540010080214107157480f80c1d0f50000048010,
  0x800a8501fb6c80084076740162080003509680082080800bcb00153080f6024b4c01745d49a401560812ed700099080420801645006a44803c07ae5c0054080136d001524801e0801bd70068d08002b60284006040b01400780295540084083d7e700019480a808019cf03037c805a10b0d000ae052f9c004203421000b20800a9f00a05c810a08028f7002278803a94ffec00240806607005d6c80247f502400c20811357001cf08036320854010609b9ea700001883660829f230002f4817a08011d11a99e880b6080021d6bf95c80040807fc300ef64801e08008830be008808608001cd00f0bc800ac65538005c54f6d0002208008e106d5848068080017b08002950520cd0082082ab8f0003a880081000017d21fb8803c0800e2f091cd08070d853d000383a0240002a09d6fcb000014805a02d2a800400800a7f004f0880141d27b00072080da0900012480a60802e850472e08006,
  0xd5b1e401200808d5b006a5c810202bf2003b6080af99009fc4817e0827e990001f880420855e40074320c14007cc7206c009008008bf0072e48012080321501d010803e080394d00f11c801e0801543038c08805a080146f02017c80349ac4ac0024080093500f6cc808c08181430006f4804e0806221002500804808ebcdb00005080ea01c58c00280839a2500005480560800bcf10996080dc0802669000ac88014080028d0193c080a895bfd00022184be40006301260009808016332a75b0859a0c0e50b00000480b2034e480042080187d033f9c80021000043122870800a022b3c00320800b65525a58801c258ba0003e51764c001802134c0022216870003c08023350051a880322cb214000a08002a504f2c080ae082334b00009c8030082791f00012c805408174070024b480ce08001251070c080220f5a6c00260a72cd1000010801c080038b3d3b78802608030ef0127ac80ac,
  0x80009d0e35e480960800f07007f58800c0800d13067db0803c0805d5b0034b8801008012b5004428802a53ed64000e08002dd00ace8800408009e3009000801a0204bc007608001a5011a608014080091d007bc8801c0800b7b006180808a15ef3401b208037f30013e885fa0800c7356db74818608004690862888010084c6ab000048801808000ad08001b7048a39003c08001f30a674080141b0f38000a2322b400060801d210171a88024080010f0105f0804a08032cf00afac8010ad7fcc001208000ef040938801a08ff06b00001c80040806a930019a48026080006508002c503da91000a0827e9f00021c803c080018501b2c4801404fc54007008075eb003d8c80440ad69c0034085d35f000054801e8aced000660aafc3b00000c80120c5e2000060800dc7007b54806008001cd275c64805608006230276c88048246ea80034080c5fb0003f0806201ab5400760c0a80000808001bb103d90800c080128f3149f8803c3c87a0005e,
  0x80031d20f918801ec51494001c0965c4002c84b56c0042476e58008218e514007808013810b1d2c803e28ba1800162f40fc001208002dd0082c8802608169f1002dd4803c31324404f8540d9400a82cd40c003406192c002c080035b00890c801c0800305035ea480260b725000460802029065e14809e0800e87002c6880100800cf100e2f8801e080760f00027c804e04bd50000654e51400365cd8880038c105b80034080010f080016f09d081003c7f0968000c049e90000208000610800095029fd5004e080032b0b7b50803401a448006284340c002802b464004835fe8c006e079bc8000a3e82fc009608321b500019882fc08002091250f0816c080f2ed0003a8806207761402aa0800805004440822408004a301a608801208f28400160803ae10109c8803008003cb080043f00c949002405d3000006b0c5d40050,
  0x80de970001f4809a72da4000e61bbf8c00900721cc026808bd2a500005480bc0ba4da3000004801c24e604000e085b6ab0000988040080078b1afc5880540806b59007770806608099cb00b334812c170c340014080029300dacc801e080157d006de8802408006fb02864080780813f3f0027b08058a0236000e635dbd4015409563d1000024819e28a6d00002023774003a0a6098008cab86e0001e2303bc0070082d7c004e08069650046388030084231900016881700800e590f21c8800a918dd40038cb95cc006c08069d3010114804824e71402ca0263a8009a080015108002bd00dd1d006c0824ac10001a48002d05b48007008019db0254e88012077f7c0030080110b008124810432e6dc0192080413f0007e8806003d1980010c42678003c08010c956fd90800604644c008c0801fff0060f4804605dfc0001e080003d056d9c824e,
  0x80068308efc880020802fcf0058ac802208057ef0006008012319044006e08039eb01250080100814e5d0031e08084080099b07d6b8805a08001070100a48012080015d0d410080320802c4103ae64801e01e16000163781ec001884d6140036080055703c2b8805a0800d2d05246480ec1ebb4c011e0856b0f0002d0803c0800257095e98802aac98fc0014dc50ac002a0dd3f8002410fcc0005e080150b02652c80c6677328005a048d74002a85d91000808b2fb0004e0808233000a64803c0805723000b5480220b647800d207710c00900801d09003e04800208e79430000508018080026b01b3e0801008001e7065b808014080006d08000890401c9003c0811e91000be0801e080560b010e8c803a20829000f0080346904d97082ea08003cb006754800602689000280800b933c942080a20887ec500006c8008080049d00fd848084281204003a0802a8902f49080200263f0004e,
  0x80002f080015b2a5d2501fa0801a870029f08006100004f148214804008822130000248030080097102fb14800c0aabc4500000c80180800581018c84809c080e7c5000c24801a0802285040e70800404492800388c1c98014a01e58c005e0fa6980086098d4c000a0801fff0044b880c80800761028b388220080006b083e38810e08002e70708248074a62d940006a5ca280040965148000608009430018cc80364e71700018080059904aac0806e0af3dc004830e64402e0080004f353cac809e084ee1d0002788024025cd0003008004eb01cdf0801621629400140234ac006a08020e314f898824e25c6640090244e7c001e020950001c08024bb002748803008003b90d5318801208001670144cc807808017231d6c4c8024980a9c00b075001c005a038158005aaad46c009a01a46000bc082db57000128857608049d3002a1c80360811cc5002ef08004,
  0xcf2904001a54c59000160800b652044ec800c02bc740036c671a00068080043f011e1080b40b3a9f7000008806c520a30008e080544101f4f48012080006d04263080081e568000340813e1f000708804e26e374005c080033b03373480be0847cb300016880cc085d281000150843808033470255c0809e153ba4008805a2dc0188080027795b2948012312ec0003c0812afd000c98802e37caf400440827b6f000cac805803456c0012080364f001050800e080079d299324804603cc7800920da73400360800265008258802e0811aa1000d7480742b915400220800923354750806805bc00003a08017bf0083f4800808003d1007afc80a20d1498008409a1300468080048b021ca08028498630009608000fb57e874802a1f6c50000625d214001a61aed00094080232904ba38800209cc4c00ba0800bb90b653080280800377006ea0804e,
  0x28a54007880fdac000611afe0001e080b213000a9c802a080aa6b000230817e080cf07000eac80bc9867640558087cd1d000034803c0c1a6ad000004801e0804c4b0203a8802246bd44004208001a30370b080d808001bb012f008038088418500005080280800313042cc08030081b6550011a0804a08710b900016c801c0aed44002c08b354000a081d8b5001038801e0801609029c6480120821fa9000af8800208007614a836c80227dca0000ae1ae9d4008a080f02b001770801208312eb0002048014080009d04907c8022979b00000810dfb000480201a000480f9cb0005e7ae9d4025e0804eb3005238807e08014d500326480b60802753014cb0803a08000890488dc80261000049d8f35080829a706401286f01ac02ca03c8c8000a08001eb01b384800c026dcc00a4080a6cf00103c8018080036d0c4d6c81320a5d400042080a44d00c224802a93a2f80052,
  0x3ca830006c123ee801dc19df6000be080580300924c806803265c00dc08001f300d01480260802f4100b1d080160801139014304804e0800c896cb26880aa0800b9900880480e4080083f0063bc80180801a030027bc8066022a3000580800ed50024c080200805383001700806c9b0798003a080058127c2ac801e0800a7b005b68804e1455e40132081106b00037881b8080e3630003f8800a081b25700105c804a190e20000c0801d750ad278807c0803d1f020cd08014093568022c08020c50013b080fc080013d161838825a08027d1003e3c8004081c97f00186c803808003a90589cc804001c8b40036080049300b94080da08041930003ac800c4ba354002e08902800420e40e4001a03e120001e9b792c001c01ae740048080028d0244148014080cdbb000c44808e085ddf10000d880320846a4000a0801d7b01ef6080c8332b90002e05ca54002008016eb024be4800c,
  0x14376c0048081d66b000a8c800c08007db138f9c804802ff3400060dd928003e070a74001001dea400061750e0000608007cf7b05ac802a080035900cd8080140804e1d008f38806008007cd1017b8805209345df00003c803eb1abf800420801d890057d480340d5f0c000e1acc9000462619e4006208002c5038f2080300c0440007c116358008097c02800a608003f5026e74806e90df60014e081174f00018c80b603dd7800c6080025105b36c801e080908b0022908256080048101c58480b6c04b98010c0410a0018eb0a2a4002898678400988d2b24001c1a184c00060ba84000540896851000018800c080001f3bf100806809c0c15000010801e2e8d3c00060830dc3000208808408003d1005360802e0875f400200801b25000884801803ba14004c0843b4002608005d100557083840801b9d00aa38813c,
  0x80224f05766080260803daf001acc800a08093c70030c0804e083b7790001d4801e08001c901120880ec08014b71a1eb082c208732ef0000b4809e9f661000040936d80038936788004c66dd40009c080b93b00043880a20992ac0066139068008c1a332000181d3d1000061dc2e4003001a3fc00240649fc001e080096b72e44080544081a800e402017001ea08001c9036f9c81440801391014544803208000c5172c10c15408000df08002d70154390114053ac0000e09e1bc002e01e168003008848bf00004880063097140054249f54004203b670000e051ebc003c0800b896d4dd480ac0dce240030042984004a0807c69005bd0807e02b59400780f02fc00a20801a210119e0810c0284b8012e02164c00640801367155d9c80c2080009d080010101af6104ea080022d0800821009835002a02b8a800324aa7c40004,
  0x8183bb000b34800c080189b003dec8012644dc000664dd3e40026a26ed800340800f6b0404408006938e74007a08005fb129ec080125121ec0016024930002a080228700a67480180853bc006eab1510002a6b509400fa085117300007880200800d4f01ed18802808008bf06d6088092081b7af000e0c823422102400c00800f3110be0c855e0801ec1013c1080220803f7900879c804804577400500846f6f0001948004073a1c0032029a50002e080074f005fac800608003f101420880020a112c004804135400280415ec0006178e7800b492e410000c2d2928002a0802abb0262a480720800067025200800e082a4f10003ec80d008007c902fe2c80180803a63002bec803c0803ee7000ccc80300800a7b00159c80060802da109d9b0806e0800841001d5c808208010212907f08002080035500772480fc57c214013c080112d1981148020080836f0054c4817e,
  0x80040948c4ac801c0a7dfc00187f0704006601f6380050080080f0100a880a83e52e800f62a1fe4002203802800442452c0019e080032b00ad8c838208000b51096808008080006116c5b0801208042730097ac800c0f20bc01080800d550656cc80100800419179f948018081af030000e4801ebadab8001808020b100091881fa08014cb030b5c800645ecc8000a1314240020d2fac400340891bc50000fc806236c688004c68f2500096080e3ff00018c8054045e7c004208060bf006be8802c08015490010a0806608009c7007cac803a08085ff00b8208014089a43500005880060802b69000cd4800c027e0c004608006d94506788026080c8d5001a8480161f2b10000e0830ddf00050c823e029f28036211a374004e1559d8000c0800fe900880080ae08032c900188c819207eb8000160805ed900180c80388e651c004c0800f53002e7480a8,
  0x7da434000a08008efcf9480800e0cd894000a080045500cab0801e111dbc004808000bf5f57948020aeb1c4004c0800cb303b094804a080024128b2688064890e5003c29ada74026808159c1001c5c80680898683000094803a06f9d8004e080b7c10001a48036080142f1200f0801e2e02b4003c03774c002c2cc77400cc6867a4001e0801e95000c5080940800b990354a880e60801b3707f4cc803408009770056c4803201b3d000760809f23001dc48008080031386870c80180801dd7018e1480669123e8004027f108009016b3a800b6080368b01177c8072080169700a31881da0c151a5000004812c5eecbc030a422fe800486f46f80006080565f00cc3c804801d6dc00ea080041b0244088054080b11d000360801408036bb0005d8803c080059f0772c080060801e49000a24806008071e10002e48058080008b04479c80ba0ae090001407e9580006,
  0x8299f3000a3c807208001c90c1f308006046d0c00160805125000dc88066082202700036c803805f794001611b650009c024f4800660800943244f8c801416f6fc0004083963d000444806217a03800ac053a60005018de80024c08026dd00486880346f738000505c73a00040080062304bf60801e080bc770004bc800e3cca28000a08086750002348024589a0400a20800233019a28801803b4a80018069b88000c2e1c1000a210c7f4003808cc7400a208007c93e69a8802a083af970002cc80d20804b0703e600803480ca1800aa07153c01860adfe0300000881c808008bd2bbe4882be1b1cfc002e232890003c0800287026268802a01feb4000c08000ad182c94804408b5a350000148004051abc001804836c0036080011b069fc0803c02eb48009cbceb900018081693300306080a803ac5000fe,
  0x1616a8004e4fe4fc002408007c3008f9c80360849f6f00009880ee0367a4000e080103d040d608030917c80006a0807d9f0036b4825e08007db646c5081d008001af0af1f0802204b02400140804d510041e4801269bcc000280800abd07afd0802c08023f30037888006080204d0021d4802a0800aed0be23880069bda9c004208000d3025e9882b0346488012808a438100009880b83306d800441533800018d384f00058b158200042327c8400060ae9300014ca33b8004e03e6cc002e0802d3b090c30803c08000e30101e8800e0800265028684801e073a200016093631f00000c830208022f7000b5080580800161058ec08044093f291000028808208000c147868c804e0800a93258fd88018080078d03d788806e093ebc00f008006832d27dc812c1acfcc001208004c70091f08070080038f0046b0804808005bf002dc080720807e7100032480a208004430b85d88212,
  0x8204670000748010084f6210003848020088ef4001c08059b1017a0c803043dcac0036080004f0ad010801e0803ae101e2dc801a080c9cb000e008004080522702bcf8803203aeac0046081dda7000af88008178388002808002873578e8800e173aec00421cf8b800dc08115002282c5e0000f2080019108003e500c4dd002e2000003d1f240804e08048ef01a97c828408008530abdf480fc11c12c00060e3378002224dc74002c06e55400f40263c4000608002bd013938806608005e700fa1480142540cc0078080087101947480de161498004e08017ff08f0848004080020b08006830081cd0044b008cc003404317c01fa080006d02cce0800405bcf8001859401800780800ed502f7a880a4080010d023710804608000e308efd48066080003b05161880080800097117938803029beb8005404eb800082080017b08001cf0262d5001e166140006e028f24001e,
  0xe7dc0003408042c50017e880080882f8003c6c05b0004808011590062c080be0800bb711e98c800c220dc400120800f430ce74880504cb0f800280808eaf002c88802a4460dc004e08002770127c8802666b9cc0054081381d0007fc82a4051dbc032453f2d4008c09138c100004c800643e38000900428200028080025705d4b0800c2a88f8000e0801933000964808e080610f000b40806c12dd58004a3bd3a4008a08007bb00f14080641430e8011a080cf9b00018c8050024334003415e34c000e1ec0e0000c08006112092e88004495600008c01f988007204a444001008003a1007cbc805003f4b40010251c6400fc0a84a4009e0a1ef004780800125510300800e05e564004008021b50062948038080052720b1a481260f31780082449ed401e80801a17044f8480640800e1d008b74811c,
  0x6313f8020c0800f7f033ec080c4b6ac4801dc080018d00e600842607fb14000a0806b11015ba0802a20928c0060225dbc000e08009552d0ad08012083c22f0002848064042e4c002008106390048a48022050d00001e0800493011fc48002080002f22f9c080b20542ac00020800a8b0026488054868790001c0801d87001ae8806e206d94000c0751f400040801ae3010c14802a082ba810009d8801211b824002a080010f07c290800c08040310005588012056e1400120802a8b000630804a69e71c0082150a0800608b7328005c08008e900794083f4080045d17dd08825a08ecf4008220c5e00134194e58005a080089f008c448012111b60003c179198002a05a58400280804847010adc800868cb6c004608000b3063948803c01df10005a0be62c00300514ec003e08012790590608016107094001a,
  0x80099b141a6c8034080d23b0003fc801e04b70800d401b970049c159c18000c080016f2e70408012080261503fce4801a08039cd05fa0880180801999007b2880100800985477ee8802408110c50001b0804e08004eb0aa61c800849a50c01b008006ad04b4ac80ca890190009c2fe428002c01d660000a6cdecc007469f2bc010603efe80012081bbb700012c8020080f1af00019480060ef91800040826dd7000120807836f750014ccc9058015008095b10005c882700810a71004a78811e08000e501692c801e080179f079fe080200b9f6000e208134350000e481a00803d0300047c810808001cd00cc2c802e0816d530006f0802c3b9d38001607adb4000c0800aab01b57c806208849b9000050802209ed44d00000c8012b04828003008200b3000168800c35cf70002608013ed2a2e84803408007b50027fc806c08000c1080023b0a19dd004408007cf0030148066080034735e490807c,
  0x8195bb00204481180807901014334805a14efb00090080ae23000210803008044fb004710801ac9c8d400360801381000bf08046080813b015b04801e02c41800060800fd900117c800e04a9e0003008001fd080025f016a810040080016100ed00803628ab5c0054024cb40026080f26500532080280800fa3000ff081c20842c400de079890004808000ef34c980806209cef4300001c82c8080564b00531c82ee044670004e1ef1440012080007f41cc10801404a5d800040805cc301abe080261f558c0012080138b013010801234a2640006080017b4b13c0805ab0da3c009608c6841000020801e08004e117b43c800409f954008408022850006cc800e01da6800420b3fec0046080bef90007f880c804deb800a2080189b002254811e0800ef90ccac881a00802e1f002768807e0821b4500015480e81a088c00020a7d0800105976a8000e0801a051786dc8018,
  0x33b59c00180828ac900005c80ac080e9030022ec804401f0dc000a080233301c968800c403530009e080047f02096c840004010401160800d13005578801208002390af22c8016600a68000c6b5200002a0801b2300384c80d80829db900030c8206084aa770002b0804c08011d7001278800608015f70161ac804e08002b300549080020fad0c001e0345d000120800347006b74802457b09c0006089d9370000c880360800bcf025f54800a170fb8003049cdb8007e0baf240036094a8630000308080080cc4100091080220800167080020b00f15d001e0bd030001a080082900eb648058088bf5d0000548014c935cc0028075c840042081764b00015080300800eb100189080080800049d46020803c08006fb036cb8807c0803d9100bfd0814a080309100ccb4802c0805eaf0003f482c2020a000032087103500012482b22130f800e40a8fb0000c0ace38001e080260f0019f48024,
  0x80085f01092080060819b67000eac80240801b37000f6c8018086ebf100014480200801b3b06025c81a85ea0f4005a01c6f800302f1a0800020801aff035924803607d4f8000a08039830037a480320224f000f437b8280012080531500065480020803259001d8080420801da7002584800a0801dc5001d28801e6a3eb4000608033350553e0803602b5e400aa0803ffd002660800c080024b10335880460803637013d9480544c5bdc02e80800a97002dcc800e08004c73267f880302426d8001e0884ee70000dc810819bac4044a01eae800f008008830022a8801c4269900048081f89100024080080800115011e90800a8d9f3c00180822cd900123c8078080006565201480062f2bf0001408001a50800233009039004008000a30800199041c29001a04504c000a331080000c080dfab001ff8801208040a30545c4800801a524000a0801d1b00192080c008001cf0fc8a080120805fb3000dbc8038,
  0x459b84003a0801d6305232080d2080079f052ca484260800ed5020790809e080280700e2fc80101e1e6c000c0810445000d5c800c54c5340002955de0006a0bc034002c08007450804ec803008000e301078c808e08b36800620812cf700142c802a0801aa700286080223089ac001a17ebc800308e41280016081bc550001ec8038a6f5a4005a080059302ad28801e79cf0c0064080003d07eb1c80e401a85c00ce095cb0027c081573d0000c881ec065480002e032b5c0036080dfb7001c08802608035ef0005b4801e080122915c7f0801e080034702060c8054080080f002804806c08002d7006bb4802ed0858800480813dc500070880320800b6f11d794801208030d1009200802e086729d0001ec8006080767300d278807802005800080800b475fc078800a253ca4005401a1cc05c00940dc00ba0803a03002008809408025f9056dc080380806e930187f08058,
  0x80005308002570e8b01004e0342e40024086836b000024801a083f875000598803c08028670e4050801008000fb0dc7d080c2c12ee40018148b6400480800101023104803a3adad80050cfe398005e08214d3000c9c802408070c30158dc8066538ab800b6552164009408d57c003e740f08004208fdf2700001c800c0804c5700dad480120803c85003658806401ef90001a8b11440190082984900008481b6080188f007230820608b36c00e408112eb0038bc800c080011b02885c80b208000dfa2438080483086d00048080281b00a0e08024080220900d4e8814c080808d000c8080301e8d20009a2d0d2c0030cd0014004e0800a85003030800e0de6ec005a2d2b60000c0800737002168800408070f900f600800624810c0008068ffc00761a3bc800487acc5800500800a7501437880480bead8006a080089f008bec80300800abd0098f48038,
  0x804d6501ae448038835ab400420487d8003c080010f317f90800a23733c004808009a9016b3c800623e5c00060022800001a07489c0528326d7401f20802a01028c88802a94a0d4006642a118000c0d7c6000580804d05027a50804e08002572cd0e480ae07024800080631b800701da048006008004693848e8802aaf7574004808003b300bdfc8038032d34000a74ee60000e09601c00421a7200000a08021af06cf84800819fa0c0042114b6800400713e800183d41d80074080018d00914083ae080099b0c6df480b208011ab11cd0083922ad754000a08002e301dfb88084711fc000145f82880010082a0950009d880260806d5d0003148016080bbf7001e008018080049d9b81708072044cac00560859275000040803a93fc3c000c080025f08007d300669d001e0800a61008b6880140814dc70030b08028,
  0xb023d4005a08009250ba420802c038078001808002d70800515006779002a356ad4008208072b3004080805a080017f3c67ec807808027c10313ec82a634ddf0016e080015b0e037c8002080031d208370802a08125e7000c5c803a0802e19000bb8802ca26bf0002408000e505a6b88048081f5d3000d588042080327b000c1481300805fd5001a1c805c0801b6509308c801808029ed0ca76c80a0080230300234c81741efdd40158081014b00010c801e080a26b0004b8809408215f3000150800c0e4798008a0803b5f00ffcc804e080af43003048800e189b54002206c948000219ce0400ee0b2c68037a08008f501792c801808002e300f3ec807e168518005208028bb02745c804a0395500294081aa73000f38804c135510002c080550d0002d88018080619100e13880c407fc80007408000e90b06f880040800e71066570804e080a213002fc480384aa674002a0802eeb08773080280807f3d0005a08102,
  0x5d9b4002a0800223119d00801808012fd009c30803ed2d7b4003c0800bb701c69c8078267f64001e0831bf100055080a208003a1004034802ab5bd480028147a38009e08b40d900005c807008b3acd00006c801202c4780030080151709f3a8808608107fb000fac80d80d703c001e080073704cf90813002cd90018c31837800f2080130d0055848024037664011205f2c802b2080019908005d100ffe500f808009a9565d24801c0808333007b5480e0333f8c005213c9080036080902500165c80b648e4a0001801c670001e080008b08002a502bcfd002221f45000181b1a4000125a83f400360803925061f50808008140170038f0805249d6ac00da083f55300038880de03f97400a80803cf100cbe4803a062e0800480802b27005c88806c080022d080038b00e97100ea08034e1026dfc81229e86d8006c0800ae500790081320509e4009a53e6f8002a,
  0x800aabd720a881540800059080013d04cd11003ec602cc02da45bca0002a08024190054fc813a080016f00e318802e0815bb900171c81640800c5b1bab5c801e0951813000028800a080034724930c805408005ab0cfc3c802c02eb7c003412c29400a840ca1c002a08000b3035b38806e2bbca4002a020e5801721feeac0020080552b0038d4809408063c5000ccc808a080b26300bfb8821208001fd0424dc803a08000c708001190a51b1001a086c95f0001e4814a292f28008ab6bc0c003402b194002408008290e50ec803e0822b11000dd8800c543e50002e08016c301f4648018085d1c006c080025f0107dc80260803db5018a608082083f16300038480f8080753d003f2c814411ad0c00e20803b030016e0805013cfc0002e0806ccb015bf4805a160b300012128154002a0800a2100e7d880cc097aa000f00800ae7029dc080e6063a0400b4081cdc30001e482502848bc000c,
  0x83b32300016c80465fc2e00056082ff65000104800c09d57c001208015b5314ea8805a080009d08001af2bb2a50090080051b6ab59c801c0e54c400e608c76d9000020801c080c2210007f88014080303b0a8e808040054f00007e080f3af00021c806c08003f5006684800e080f3000f60801625000fac800a1bd65000380801b3b161860802408001cf01d0d880040e65b0005409c7f80002080246b01d9fc8012083ffa300008080160806b5f018114836e080bcff00447880ca1ca99401200804d9b0019ec80420800b231bdda080140803e6300243880121280d4002e080051b0607f880b0085725f0000b880a808007d30097d882c2080076d4195a4800e0800b3f002d588024d8b720000605bdb4006c02c774003c0805d19002a6480060838bdb0000b8800404cad000062a5e140066080008b01a1a88018080152b008838800617099400180d239c006c250b5401463f32180048,
  0x8033c1001d94809c0801c8d002814806e102818014a0f337c001c08cd3d5000024800e83b4500010084a47d000150800e0813e650013cc805208004a3706fb0801e080010108001b111f75500260b38e8002e080042700dc2c80026803f8005208013450c1dc4804201bf6000f008250b100048080020803a2b000fdc808473dd74012c0808215003dfc8196080279b07c770804866b160003c08003df040f3880180804067040848806808022750010a880fc2949b003d20802e190275bc802201fed800961a58e40026638530004818680000700800167016920800662dedc000208004ff034ab080580801e2500096080621a3b9c002850b3140006082aea500084080301d1420006e0235f400240872b210000bc81c2044ed80070038fb800660802875002394801e08065ad00cdb0800208033a1087c14805e07e9900006089bda300008481e608127010014288446,
  0x87a9400466967e00078a1d630004e0800059093954806c08003d1426cb48002088b6fd000028800a29acfc006e08000950199d880cc080039706881080880b41e00176089cce900004c82d008087bb00023c806a08001a508001df0a10410008080156b158d7083180800419007a8080a80df270000a0f77ac001808052c702bdac8006080027701d52080900234c0001a080681700755c802a0f9b7800ac080232f000ba08098083743f0000b08010081397b0000f08018080001d080014b1398610072080023b1a38ec808c080041b036b2c805e080286700c6788044080079d0c58a0800a87288c004e0804db100237080600875bb3000030809e080dfc300111480467a2ea80008121c18001e02407c00520e77080030093cd800b407b75000e601f0cc0018080151f0a1b348342080b795001690825c0800d8b004db8803c2a4c80001e0801b6503261c80381346a40036260218008e,
  0x85878009c080834d010c20800808274150001d0809a04056c013e0286e0005c08007db06d348802a06ce8c005e08002f9008448816a0a0a5bf000014816001a3f400a20800b6514c10080aa09d714004208006f7026f9880042bef60008608002f50d4f1480043897b4002a0bc4d8002c5a5ce000a2081e031000104805e6a302002a8083bc4d00007080d608004079ab2ac801808018d913cd3480420800b470014d0801e04ddfc002c0800617039ebc80b436b69c00a20807c8100043080e4080041b9953988048080011502643880cc0801c3d008080802e0a7191300000c802408001f30d391480307e7adc00020b5838003c080052900370081240477d800c80801e3d001d08805201adcc00b407274400bc270f8c017a3649d001ce080020b023f9c80280801ae300624c801e08006f127919880060801e4d00bb74803809428d300002c8010085d040020,
  0x84144002a0801b3b0c226880a8081244b0033a88168072378014002d87800880807c19004a2882cc75cd30006c0833dc70006e88010080215f113e98807453bd30000a042f54000e0800cc7007d20801c080019108001cf12a7890098056348001c0d2d80000c0806869017238800e0806367023b648018027cbc00340ffa2c00180800ed103c39c803c2330dc00900800e9b000f9c80200ca43d900000480e239ae1800980807f61002248801602d2ac00800ca304b000004801c080250101d75480e608007c300d3b8809a08000290f6fb4845e0dd9a8009601ed54000a08f7c9d000048802a08001d308006bb01209d0008080502903182c80ca14b1a00050080118d2341408054083504b00033882e8080b755009d4880060801cb70912ac80220800d01004bd8803c0800d3f13248080120800e1751219c8008082fb550000c48070082126500155480680800d210018948058280c2c00081ba7240022,
  0x43e87400540a773400b2973698002402b770000c080230905f2f880300807a5700037880c00701e800fc16d160002a02211c000608039a70021c0804804b8d0014c1c334801000831cdf00034881400800e2f03b30880be0801e3d000d5c81da0417480038d98758004808033f10245f8803471e500008608039dd00614c800408011a50010bc80741ff2ec0028080819b000234802c056834007e060e2000061114c400040c08c4002c0800bcb0ed3f4806c393334017a080044506890880de080274d07376c8018cf35bc002e080010f08002f501ed2100860801ab100aacc811407108400700801a210324e4806608008059a440080420800d8b021bc4800e02a0e001e008026dd0156a080600809c65000be08214471e28001a02339c002e0800cfb12f6a880063163d40030233904000e08002879e216080122ac6640058,
  0x9019c0040080050902b3148066256ef00072a52fac00aa11a448018608001a3080043f018d8500be10000133bda50c00e0803fcd0018dc8058080010708001610320dd000c083c79100063c802a0805c75000dc8803cc98d60001e080b9b7000a44800e081d4050000f8816c4687b000440800115012d1880463b595c006e083f6a7000280803a08291d900006c80420800665032688802608008590127cc802a053e88000a2dc21c003c08b694d00006c805405649c00c013dd3c01c450842c0312080a24700185880f608014d50ab7cc8006050c3000280800a99006cc080e011858000be0801cf903524480260834d65000508800a6a155c000608103990001c8800c080064906c48080840801c27020ce8800804ca18001e021b9c005e080139100e0d080540988dbb000018802a081140b0006cc800e183b78002212576c00060f05b80054dc38600020080cfef000460801e,
  0x1e4adc00202a4cf40010080554f01f89c80f808009a901b13c800402c43c002a0814111000fd88086027304000c06dccc012602243800300800bdd4b56d8800c05908000040815647001038811a0806b39000ce48032080944f0015e0805a0b386c006c08a0f3300004c8010020c6403f60ec6b8005001acd8005edb49a400566ee3c0001008016f908d1208018492f30005c0a2b48003c08002e700a64080120809e5f006064802408035c3003394801e0f95c8003008062d50003588178083aae10003d88086483fac010e08008e90036a081ba080986f000c548014080478900c08c800408007bb28d79c800c1979f4008404259400240802a8900180c80920800f59001a3081aa080066507d6cc8052080149f002028803825e9b80022080567502889c807a0800db7001e10807c052cf800f208244250011bc819e08016e51c0388806aac4acc0044,
  0x100003505c6cc8006080135d14679881486cee3800ce2b37b40132086ee9f0000c880480803c7101d258800a10c95c002a0801ead011880800e03575c003408003b900648c803c0da7b40018080052907152c801e14ff5800b41326f000240800cb9152b3880860800e09018544800408018ad00b15480c05d681c03480800f0d10bbac80f2080d23b0015208088080010f105ed080fc080722f000348800e08011a100628c8060090aa91000014804ea644a000be082b87100039c8194733864005208005d100316880501a2e28007e01c5d40078080056587c274808a080142f0104688046c76fbc0024080041901ac7c803046b8940024cd041c003208c6eed00003880520805093001e3c805c0674ec008a02cdf8014e1a00dc036c080187f00756c80300a526cb00000c801a0844f290000e080600dfde000160801c19000ffc82a60885f55000078800208067810046548028,
  0x8085a500add480484065c4000a08002e3033bb88024a779300036080094d0037d4803c18f84c003e080001f26653080a08839b0020c08024af04136882e6040074009008000f1080041b0147cd00621235c8006c080529d022e70806c081fae9000218805208066470031ec8036080048b01db9880a808001b108002a5063fa90012080010108001d304248d00680805c4b01f664803c15d78c004026589c002408013f900411c815e03d68800060ca24c00be33306000aa0801fbb0156bc819009180c00c80ea614000c38759c0066080091d002d688162080028d005eac805e3ae798015c0909c0002608006f103acf4804c08017b90db594804218a4e800080fd05800ac0800bfb4308f0802c08005f314b778800408000610291f08006098e62700000c80d801dc7c00c0080003dd554cc81520803c0101d33080cc0b4f38000608c5d7f000014813e080f925000290802e0a056c0050,
  0x80b5df005fd880d803710800ac0800c890d7640805a62898c005a0800067080008946cc390300080745d014ec883664cd2ec00c00800ce3002f9480c0080259f015d2c813808000c5455dcc8044082f8f90000f4801222d170000408abb5f000018800e088018900003480781f67d4000a080014b0131e8801e080065b025344802a700c38003607f3a4002601f8800012080031302d62c8012080083f5ed0488036080ace1000db4801eb07d100100246510000e2da7a4002a0832a770003a080600800c416bb5208036054dac0018080035b018284808408005cf0071fc8018080e17700041c80d8080ae4f00141481dab79a4802d4080006b49338080020800029080004305d8cd4066080011508001af0a69d1004c36be0800a40800101013990800a0ec154002a7fcdb8006e08015c10a0c9c8006080011b0dc780805804bbd000d201e18c007a0802c390008488084080177b00305080a00802e7f00b07080da,
  0x2430a4001804a644001e460198000a08000c1080013d01ed2d00380af55c004808048ef01fd9c800a0800841009600800c087670b00010880140816a15001b40804e0811cff00035c804821b30c007045d5cc007408005810a157c8160086d5402d008007e10209dc804808004bd1cc854808002959c0070080009d08000ad0e243500961d5e9000309bfc10000211ea840024080003b075ea4801e1a3a8800a802c72800367d7e44006432ab1c00bc10bae4003c08030fb0099d4800a0bd060003208001510baa7c80300848bb30000ec8070080002915e76c800e08009850022a0804c0800c610722b8800213b7c400baa55630000cb2d33800460802fdb007c74800208099d7001438802a0803edb00688c80a028b3cc003808052ab00080c805858b1ec001a0800101080010d16a60100100668a0006e08d7fdb000014805a061f30005208008710756248032,
  0x80a27d000f10808acb256400b20801b2302bd88803608011830b7054801208093b5000618800c0800c5b005fd080e427c108030e481654001c03cb04000e080b2490027b880121cb98c000a0800da32935808078080010f00dbf080f80800257965aa0809408357ad0005e88098083664f0003e8839015d468001c080637f00069080fe08ea72b00002c805802f574003001bef400445a93140010080b813000dec807e080139303a5c0800c94b9d800200800f5b311df8800408015250170a0801e080161300741c80684309e40030080685d00bc5c80402b6374001408002dd051f9480a081f86402ee080007fc710d08008080080fd205e0803c180de8006057539800ca08095570030fc808406830400440800e5d00a294801e0814009003098806408000c50120c082dc09e14e900001880c0080004904d268807208000e3031b548078080038f02c184802c080006703c644801e08002a5048ca08006,
  0x2107ec000c080c8a100051c8068aa7fac00840800e5900e07480cc94a63c0022080014b048510802a075d8c009e080b6590008e080d230039401920800359a363a8807803f5980066080098567444480460972f0010a080031d007a9c832a0608f8011a0afb7c000a0802b8d09e160801e8a348c000c080061700a0a4802a08003fd035bc8803c5a5b8000540d4bf8001e0c366c000c08025930ddff480bc0800e4b4b57ec802a601eb8005e08356f9000114801e0802cad0114c080260806193005a74801c08191dd001be4800c0800859019b6c807851c30c005c1af30c001008005bf27621c8248080059500f1dc820e089c4c10000f0800e0304ac00b4080102100124c80220802c3500211880320800907001ccc800a08058f1014970802a0800f4d00189c811c0800b51002704806c01a95c00063ba7000028b1fab0007844c1c000f2080017f094cdc8066,
  0x2519800400806f85003cd8805a0998c4000608033c100a488801e080094d021c3c802a08000c10317288084080007f058a408032d6462c00541f3acc002203a7100012080006d080012502952d004408000c1080035909de1d00101b07d400aa0a6da99000010800a082cec700048c803c080595d008e5c81ac2c105c00240b3da4000a12df50005001b8b0000432da0800960800df3001a4c808c08001cf08002f90385e5002a08045ad000530800a02e1c400ba08249f100016881ee080025900985c83e80863ead00006c801a0802195052fa88028080009d017688800e3cda14000a08000b308000d301a62900740802e1f06b800802a0bcc84006a072d38003e0800b653694948012811918002408027c1003a308088080058102c2e08030409f8000a2082411b0007448012cd97e8000208ac163000064803c080115f0ac544803001aac400160357f0000806f200001eb8d99c0004,
  0x9007c30000608024801678007a3fb15c00342689d4002c2623cc00601b634c0024b3f1dc000a08010250521e88048157848003e080009d09d0dc81200801e8f000fc4804e539da0002a047794005801a61c00722449c80008053fa8000c08cc50001e06840400d2040fd0000608000c70164a4800a080085904d85080300f369000240803c850359b8833c2d58b001e60800d810803ac802408006471ad1a48036039930009cb3047801082d4cc8002c76f910005a0802351000844807627fab00168080002508001c915fea1010208006f1a7688c801a0aa78bb000008804e0800dc90029b48006080017b1171408022a28afc002608003ad0063b0801828c600001e02a49c001e1f17f8004e0479ec00060800e270b10e0800c0800c5b04fee8808408c8a49000040804803581004e01f8d90006c,
  0x8006c5033960806c087618003608003370144cc819877e6140002080041900ce4880f00851403000068810808000ef08005930108e900460800029080003524abfd004a084bb0500009880a009f7c8001e080099b1d5a34803e0802f510021e0800a083dd8900005480607a8014004405e51c00160801f1b0d27f880140c2290004e08014d50d22fc804c0958a4100000c804e0c28e0018e6fc0340096080017500cd78828c031e00019808d4500138408a20007a0912af500002c8028080013d01cefc801e08016c303d02080420cb99401622123b8003c080528100d260806208437710000bc8024b7def400060801693080f1880220803199002b4480360fd8a800560bd93bd000004800c0409840022d543b0000e41405c004849a67400be5d379800e03724a8016e041dd403be080130d208950803e08001d30225c4802a09c940001e709afc0052,
  0x98182300001c81680b1d840058080458f00636c804402c2f40016058038003c080036d006de0801208000290ac5e480bc056c8c0022080365306a380803e0c93e95000004805a2a70f004a203483c0098081c38d000f0480fc01ccf4002206d0200018465150000832e060006408002a1009df88036080276b00492c8012087cced000108807808027af012cd8801209513c0008649774005e42bfe800440803055002260801e08020c3000eec8058081836500009c805008722a100002c819e08019b100693885343c95f000420252c40052c78c480002168824001c200ff400300800b110017ac805a046488005a08000df08007b501656d0032080007f0daf20801e0f260c00b80d725c00069718c800cc08000b53ac290803808004e1025760803008ae2c9000040802a080048b04a7f4801c0801ebb001434801a0844df700040080400385800090,
  0x8007e14d9af880162236d4005c5a769c00340807bd30006e48006082f03b0003c0800e14608c0030080229d05e9c4807675a968000c080051500b64080240815997000318801e0800481005acc8060082152100014480381bed7400720b5bbc1000008801008075a700dbd881fe083ead1000474827e080e0710005b0805a081738700072480b403d9e4009608018c703a3a880060800c89031694801c64203c0060067adc001e61e858004a02fbdc003cc063ac012a083c1bb00007882a808004fd0d20c8801681daf4000c19bdd4000604756800300801f01004338804a08144730022b4803008097250003ac801c0828da10004bc802c0495ec0006dd14a800aec32eb400700801d530dcf748170083bf57000274806a026f2800f265912c02200802443004d34803ca35bac00866a868000249c7b58000608007cd0056a480780845bbf0001f48018,
  0xfa8b8008808006552ea9b8803c080067f01c350802c111928004c02c34000242a05580008215848001e0800b7b94b2b48040080055701a7b4801e08017f5011070803c0800b1114ad68805c02a040005408012df1e329880a0080116304903880b002aad800ee06c954003c067ca4011408061c700efac82dc0800737068484820a3b90d00002511ed40024080010d022b14815608078bf00270880282e0fc8003e0807d3b013dd4802e0800595741990800c0800283007c98801e022b840002ac7888006c09ba0910000208052084ac21000084800806e36c000c177bbc0010080539f001374808008011590f2824818c080089f00495480dc081809b0029648038080109d0245cc8078331ae4005e1a36b804a6c4753c011484f9a4000a0c2880004e08000b502b0ec8024080006726b9ec805a080b69b001128804a0805a95004a44800c0826f8f0000dc8012,
  0x21774001e08a8ca3000030804e4cc6ec000e08032d100cde88126080609d012ba4843e080031333be3080220800c61022d0480240879fe70000fc800608007bb0083b88032080072701d5c4800401b624008c0897e3500002c800608f7d57000028804056b75800360803d9d0671ac80602c24f4004408001a30800355008a4d00e808096fb0009fc8026b3b418005808000ad057cd8805a0a6dc4022a08000a70322c08012081c4fb0006dc80ca080094951d068808a0806c31002cf4803c08000ef4971fc800608f490000208001bb08a4e480282b41fc00500800269bb1ffc800c1dcf140030080116900148c80dc1c41fc00e00a61fc034c09c03c00180ac2e0b00000c805008005bf1a54a4805208003d7b90580801257ea84005a0dca580084080033500cd20801a07691c00fa0801c8b000ca8817c0800907005780805a080959f00f33480184538ec001802189c002209598690000188038,
  0x212e90005208022db06be448014081c5dd000fec804e0806a75000508802e080100f005ff480720a49b800b408004453c60c080080800265008390807808003cba23dc08070080095fce1de0805c0804db30066288036080445900930480040800175389a9c80a20224d000148cc168004695502c003c63812400ea65d210006008023a7011790803007cd100026192b5c001c0800b3f001ca481c202e3080036aceeac009c080974900e3f4802c20db2400241b4a8c00fc11290c037c080028d146ae4809201aa500088072a2000c2104eb400040857e47000054801e08f3e47000018804423fb9000047220280014082135b000260801e0527fc0064081ed67000984805608001f70306b0805808001e70cea008066084cfed00021c80d40800acf002aec8060080abd700087481ba058908005c0800a75011f2080a24a7c14004008009c70054fc8018,
  0x89abcb000078801e02cb8c00d208060730028c8804e079254000614b7a0002c086f68900003880040af44000d85195700176080017f0107148088080035f011ab480320803a03003310864689ed94000808005c9004f8480060a31fbb000008800a081f6750017c480b6080019119fc58801610a154000601da9000180800a97040e6080020824d630001dc80422299a8004e1b5614003609e0f00012d8e21c0040074c04006208015b501edb8802e0801c1301641c800e44b810001cae508800540c84f000187c2f60000247912c009a0801edd0007c8801a01fd2401541fc3a4015808005cfd47c1c80d00806b2700042c80420364f8001a0801fff0083d4807e08082f9000488801864254800040c453000980802f6f00a5a08108d23410000a0800d8100192c80380800cbb3f15ec8058081b2950000fc80c008003050ca56c8386,
  0x8029e9002388800208029a104202c801208ca78700002080d21911d4002a080006b028e38802217dd8c004e08377a10000d8802608118510001548030c9d96c0016081dbf3000870800e0cd2d4d0000048006030ae80022080365902fc048008399cec001c081790f00210c80780413ac002005284c00ac019e6c009c08514c006e080006103b5608004080230300f8588006086913900003c807208001917a1e88806e8fb274004c08007e1050604802a08004e10194a080380312b0003c53ff08002a41459c0034080016f08001c10126e5027e2d58c0066008030df014e00802a08072e3007124802208016eb01f5a880140800dd30292408024168908000401fe90000ec49bdc001c080017f1adbdc80180800e4b2ea9c480063c9ba00036080059f010c14805a78054000081e935000300800829002d5080d608025cf001794801415504400460801ddb0021908024,
  0x85e561000084800e080f4130006f8802208a44a900002480480800f1700e55c805408010b112e7848020080026532fcbc80d20803ebd001a68801608005a72e878c801424ae7c006c6c3824009a0800239016068800608a8dfd00003c8018086574f0000e4803c080c917002d24803017ab04034a0bb8d0043849324000a80a0150500001081140803c6b002018801608be7e100003c8014039f9400040800101bd1134801a08008230c41f8801c08002a5059400804a0e337400425b2d48003608027ef007b64806410fdf400300302dc003010dcdc00387d48d400100800053080041b10cf5d00308064b4007e080813b001ea8800802fba8000a11463c006608002d701b5b880727518e400180ecfc4003208e9e45000020808205b1f402c408004c7593b5c833c0800a9f00402c81b8080092b4a932480fa08003a1032a48805008021f10010e8802205a00c00020801c5501ff708004,
  0x1a5bd8008c0814ddd00236080d8080e1bf000d1080101000017b4963080420a349400a808036ad00072c801801dafc0050024dfc008a080055729fc488018061018000408013910bb860805408001c122399880140803c850539b081b611298402ee09d9b8008e8e601400f2058748016203ef740034858b1c002008165f70000c48010080014b0121a48024080057700d92c80060803991016008804408002871340e080640803aeb00a3f8802a2c478c0002099500003a09d38c007801bc9c001e082330b0010e08008080659300199080ac080999b0009d88066bddc8c0042082a0b90000a88036a30b840060080116f06897c803c112f2c00720800517076da080807bd36002c808006490066f080f20817f3500012480b208005c901cc9880202a72c8001c021e700030080029308002b30087f100f20e4c7c00465ffd0000020214640064,
  0x805d8002e080651100b4548032a7199800be02070c0090080092b00ce94801e5b2720000208290ad0000c480540801aad001d6c80640969e4004808ade7f0000b4810808232bd00023480420801b4704dd78802c08003c70100d0803ca8a018006a084006d0000b48044080166f000dcc80220801877001a888258081db070001f8838a0814a010000e4800610000a7182cb880320803dbb01415c806a245e5000086a13800048100000d743830805a080669b00c364806cd4383c01cea82ed801180800655418728807a0c3b3c0010080103d0620c48018c905dc00244a73e400500800577076bf480a6080009d0172e080aa08009a391ebd48376316e60012c0460c800260f06740034080015d1029e4807808000c70de60c802001fc7c00120a43800016080188f002ebc801e039df8003e0577cc001202862800c4080019102ca30810405792800b8,
  0x800593c90038801209a3cad000014801c436224007e08007450020408038088d925000050800a04455c003e10aec0001c0a8d68005a080088300918c80863599d80006080046320a6ac8064080022db35344802a0802bf3012f60802a080082908e254806808072d70007ac81b00810e7700024480ee080006508004270906c1019a082ebe30001dc8204083e87500005c8012101c20000c088a5c30000388058a2ac68004e08089b300300c80b41aacfc013e095a480096794574001e080276b026010807a8a80a4001808701c00243785fc00180801b4f0243948028080205f00105c802408001010800335013f75004e0802ce3012360800e0803fbf05c084806c0396ac001608003f500dec080a808145cf0004b08212080e21900062c802a08031c7003e7880340800097342ed0809205092403cc0810693000f04801208009550050f0800a08001c1063204802c1f9ffc001003672c006c082966f000144804a,
  0x610ec0006cc1480800fc08024b5008d3080080800463469ae0803a01f89c006c0800f5901035c802c25d8c400880621fc00380801675002af4800608003290131f0801806760000c668c384006cc1eb8400a271eca802e6251b2c009c3767ac005a2f99a00014080a2bb009128805a60babc0162080051708ff00804207009400ac08008a500a704800211cc6000280800be95289f0803808002a1c423e08028080875900843080b403f31801020800d4f0103a480561537e8001808080210002d8805408440530000e0808208e28400240f3e04000631fab8000e0db5e40018080110b259bf4802e0834eb5000060801e08018d907e69c81042c52ac014265ae28006208053ef00951482200804045003aa481e252a590000a0800cf700b8bc8038080975b0002bc800a08006cd115d28802008009770ada588172080013900f8f4815e,
  0x6d4e8c00c00805f57000f8481f201a7300038030e20000a0807e2b00057c806808016d30040cc80660800971004810801e0802fb303b494802408002950fa8d48022cab768007e0330540008080d39300014c802e78720000620fc62c006c033fa4000c0f82fc004e08c31f3000050801e0801f1b00df34800434f374001233d9f8003e0e555c00be0800eb7033c30801a0ead1c002a08000894d76b8812c0804043034ff0804e097f540036080a99300158880d6081045d0000fc80740808f3f006454806a0a6e00000e317264006a0883b0003e08009d9211e048052082ad1f00009080249d7e98003652dd2401ee045ca0007808087f70005b08252080038f0625b480e80800a850374f48162080378d02a258803e3a89dc001e10dd80003a0800823157dac8036080002508007cd07c3e1000208039bb001e4c801c08042b5007a64806e082960b0002c88124,
  0x8048b900b910802c080cdbb0006e880467095b4002c04867400103b70b4007a0462800012081fac9000094800c0800fa109149c8072194e600088080011b0197d0803c77dbe8003008007793daa48800e080510d0005a4801211537800363f0134002e01b030001808097d9000540804208011830174e48018080066500c21c806c08098b10003248026080a2b30011f8805804d59803360872c8500003c801408f74e7000014802208461b70000608042080263b00c5948018080ba650046a48032271a08010008001d3022a88841a0bd984000e0806053001df8803608035b7025ff480063d46000028086299b000090805408078970025c88018bebf7800563af5a4005402e814001008254b1000354800208001a500ffa0800c154c180024425f00003c6d60a800100828ead0002288056c247dc008e08015d7005d6081aa0de39c0020b5488400ac,
  0x26dec0002408986db0000b8800a0803b11002cf480180805f990022bc8084da7f3c000e02e5500088874b0000e628a6cc000a080036d13d76080500800647002a8085b802a250004c087ca8005c054bc00016080098500c57c8024080004f096ce4806208005650512f8800c082cec3000050809470a35800060801ec1017cac801e058b0000600800043080006dc015c100c25cef9c000a36448800c6080058f0175bc803c0801e6d07a19c8024080052f0705fc801a02a488001202814400480802d07001604803a0810645002700806262dd4c001c0802f4100a7dc8042080013307c080802c0800517cc65d88054080008b05068080480813c7b000350858c0802c59006cd8808c0800fb500cd4080041d1fa800d20801dc5000d74803c4b1f74001413b6140042080160f003910803008029e90043108030228fd0000c08040a300b75880a208006530071e480180808a49000734806a,
  0x1ebac8008e0800265014424804e08011d11cb8a0805018cbc000040800511011988811a08791510000cc8032b6a32000540800047080007f1a387900d80800257021b08810808009ad03222882800264180048080061f0512e8803008015bb00a5a8802a88e92402ac0800d8b681c5480f608000e904ab50803e5d88ac002a0802e01034520809614cc2c001c084bcbb0000e480622a7da8003c080094f1b5bc0804e08001d308004a300f38d0016c7d328002a5fbd0400323eaf40001231298c00f07cd51c00a008014b707eedc810e08014e3270420800c080066501ebe8803c0800b2d003e1080aa0f31dc01d80c023400140803ae50076f4805408015170026a4801805d1dc002e080814300027082c00809a9d0001d080160e1dec001e156a98003008afa801280e26b8001808041ab0167a880880800623007128805c080c95f0038e0807236aedc004608025f90342308158,
  0x4af2c003a01bfd80048080246b047538810edb366c00622995d800528dacec0054080115916617c800208e17af00002880ae03d9340088080375d00bb448212080017f013ee88390083b11f00032880d80ac73d10000088022109e3c000821ec9c002208000b30151e080500b654000180805a850111b080040800ce3002bf8802608080ab0003ac8004080024b00cdbc80684c6da4003c22c30c00ca0800529002f58805c01de60004c692658000c08007e102cb508018cb5740006c28d4d800780806d61000c788102080008903366c82d808086b30011ec8004080290300851480240800f6b0010ec801808004a902451c8006080016fafacb880200803995060568803008063d9002678807208016931e8d1c80c40805cc902c3f481800b2ddc00d85a5ea400ce3cf5200144080481d03276880d80800071050518808a550cdc000c027224002808018770016a4804a,
  0x800409004878803c0a9b60003608001c1035424809c083aafb00008480ec0800359128eb480d601d02800ec080187d0096a080e8080043f00c15083680866c00036080125f003914805408039dd03526c801c081b7d900021c80482ba5a4005004bd24001c080041b02cc7c80680801f39001814801c3f06cc00380a10bc010008024d70040bc803c0810ed900018c801202d678000c6b5c20003c080326b00109880540a40400090085add300006080200801fe1048a60804e0815133000ebc80280809b170002ac8026080586d0020a8819e08001bb08003970327d503600801aff000904801e08007ed0076d08028080b5fd004da0807a08005d1008e9480120800cf10c9368800a0b631c00f0084e47300039c8036080007108003b30b75890024306ae000540803001003708802607ef2c0016080bb3d001ec0804e081405d00021c80540800259573a2c8030a9e3b40002080e480102082f4cd00023c801608001d30800293007ed9006e,
  0x309b8001e080121d04118c8042370e5800040800017080003d198cc1001a0804831000b9c80340802141009f248036496b4800b001f01800ac406980000601bec400320801b23024d3080240808e91000cc88030083365f0001d880240803cbf033b20805e26da74006c07f5e4005c04426c007008006c580add480bc08089db0056e48058080f58d0001a4806608035dd00090080a20c81e4000808005db12ac0c80823e18e801221f388c04fe080011b022e98810c01d8b000b483e1280032651f2c000c0800a3d00427c803a080009d0202c880f60801d89149634800e0a653510000108022098ab4700000c8048080017f00e2ec803608170d5000270806e082f9030000748034050c9400200d32c4002408183970006c4802408024cd02711c8054080813b000b24806408044c9000504809608000bf0132008048282d50008a08004b10cdb8480328674b800060806e450028e4800a,
  0x8006a3009c1c80400804c6100039c82f60363d000280800d0f003480806e05155402b66055c80012080025104164c80320801a05000d30804c09bc665000018806808034690127a8802811a4f8000c0202200006b1bf3400300800e210b75dc802c18547c001c0805683000bf48080082a61f000134802a42f770007608001390415d4804a08008230047b08042080510700d7e481a455952c0190080011908001850e3dcd00f20aba4001920ad56c002e08002ab190d40801808006bb02e83080260a1bc8f0000148022080ac45000900802608005090413ec80660803335004888800a0a8d1400360800c61009e888042d382ac00363f0d38000cd0296000360801a0302688c8056280000597ea58802808000e3080017f018679005a03f71400860808509011a6880c4080007f032730809008a94230000908180c21330001408001df0099288082080025700cfcc803206740001ec080030502c3f88390,
  0x400ce800520807a1b001c5c800e080914f00594880360380fc000c053ad4004e0800e750093288004080061100381080b608011a524f4f48018088291b00012481a8029274026a08000df080015b033091057208255950002b4803008065210003bc801062f394000eb35c1000060367dc00280ca11c00060fd9c80038089405b0000288004082d5db000150807e080011b015054800c080159b009f6c80320ad6a8005a1b530c001e0802659001618801e9a9f04003404a9f4002c08020510ccddc802a08002d73fda1880360f23bc00b40865f2f00005c82ee3902a8009a080006703423c81ec7f0314009e080457d025fc080400800c8302a9c080600801da500f90080c20223dc00520800ae71fc8a882043eb110002a080011506e3c480260800b6f0135b0805a0b5b44005208038c9053e38800232561c003608009ef022ef8800a422cf4003c01a6640050,
  0x8ffa31000014805401d5b4003c1b6ea4004608005956c085880143598d0005a01daf4002402240c005a03bb0001a813f6b003140272a8004c09583d70000308056396a2400100805aa10187a4802608018d9014878804802bf4800120ee3dc0040289bcc00740800cfb002cb480d20801e8f00ec9881bc08016af00aee080121eb5cc001c029eec00180800449004ddc804819d4b4004208000291b3f008002108644001208005cb0a8778800a0ea36c008010bf2c000a080006d027cf0800607cecc00ba1828b0004a08009433f557c85260801dc500afb0803028000053c05d0804e0828e40020080074502b78c812a5658c0008408006df004218816a038e0c001205e9c00022080023b05c07c805008b7d510000ac801c0cff0c000c025c140012bd7728000608001af057e1c802008022e501c0fc8012,
  0x800fb500201c805008073c901afa480a2080092300ad088198080341300ea38806410833000020800e270840dc806a0611580006052ee4006e026ad000220800ae701b48c805a1aa61800480435a800a82c1228000c080006d022b00803601a10c001a1e8de0008e080ef95000c24828a0803cf70073d0800c086f7c700009880360802e07002af480a202d66800048621a0006c08003590b4fd88080a0b7e800f408025cd0248a080260e40a4000a2697c0001408029d70018e880240822cd9000110803c080010f093268815a7c848c018e05b2f800ba08496ff0000a4812408073c1000b04802c0800a970b48248058080f8e70008648048537a440090081d82700008482ac08002d7004e6c807e31b0c0000e1bfd0c001c080050b1348a48014080444b00134c8096080058f003d18805e080685901ccec806e08001af00f68080640800d814d0a788012080008b0752dc8008,
  0x10000b308bc2c800c08645f7000024801408009a300410c808a0d9df0004801ba00001e080a0c9000a7c801c06e9c400ae2cdcf000240c62280098341338001608005e726142c807e0801da70037508032080022d00786480cc4b7b6402981ceb64003c1e0684004a046738004c0803db5005340801a08046010046cc80282bfa6400ea07d6e8000c081fadd0000f080ae0840f0300033c809c08009fd7bdbe4805408020ff005c7c8056080417b000b18800416d7600078080042d003d508014071858000a05745c006208001cd28a65080520800eb108f4cc801e05f250000e44e4bc00047826940014032f54009401d1b4001218ef58002a6392640050206cb40040080335f000e7c8176080006b022af8800c080109d02dc80803c01cb38002808002ef02f5f8801808020890010f880380827a990000c8801c356ca0002a,
  0x9f4471000014806c04ae6c002e08003970074e88096b39bd40030623ae400d8060a5c001a080222500f7488006938834020aa4cd6803a8197b78007e080018d0347a4800608080ad00410081b60805c290013cc809c728bb4001c08000a7062e748012080015dcb3400804e12c36c007e08010af0852d88054080388f000fc080060802e03000aa480242800005916d64c03643950000244c23180018080006d0a08d8802c0802653011930809c4a3c980040080063d004f68805608018a7212aec801c0800e9b136bfc8026a642a800f4154920023ac699fc03600805215002f6480200800251036614801808062dd000904803ab8b82800200811cb300014880180800ceb0021688004087f9fd00003080080800049060f408082021f0c003e080048b4898c0815a0800b6500f7ec81460804e1700200080c4080023340a088805a2039c40008080e45300202c8018039b4400d0,
  0x8016c3001b2880dc0811651000210802a02691c004808003a905dc8480201463fc007c494874002c15b1940178080545f006f9c80500801b470081148108080696b00d12c80423148a800ae080127300109482400802f4d00cd4c82d692cf3000280801cf9057de080ba08003cb970f2c808c08000a318e80480e40806295000ac4801002dd440024080001f07ea2c800c55cc14002a3129d800060b54dc004e0800cbb00d53080b00d9b10000408020e304132880860800d2b6b071c800a13bdc8000c0800d03004c50801208016550285848080081509b00026c80c0080092b394094802e08001d308003df00d4110630080013308001510123f100200804e35029e3080304696d000240806b05000248804808021e9006568801e11bcb40022080139323cfe880140800493019430802208002576c26ac80244f51d4001404ee240028098c1c0026063aa000be08027b3000da480381199d4000c,
  0x76a55000387d2f40001e0e0c9c00d8081bbf90000dc81ea080051b0e538081580805dc7000a9080180808f9f0040a0807c080036d00718880020800de70666a4803a0800371013f50808a0c6e94009001a0c4002601a7b0003408344470002288036080177b06f444804808002a503ff848014080fe7500242c81080806cb300034c80280805d3d018f548062148900004c26caa8004a1179bc007608591a100007880f208000e33daa44801602716803603afb48039e708dcc001e055ea0002e080011b08001a300fdd50002080403100094080be273504002a5731b0001a0801b9101a0cc808abfb568006a06bbec0024081911100210c800e5444f00036082925d0003dc8006040648001813ccb8002a0633bc001279915000a20815a430009c4807809a5c6300001480227722d800122ce53c003c08028810177cc8002081adf50018088018,
  0x81d7c00ba080102b001e08835e0801993002904803e080009708001c1053b01007008022f70094e0802667c5bc000a08086c3002ac080de5c9274004e0805e690026288092080062309a79c802408016cf0029d480540802275001b64806a080007f0763808012049d34002008a0a8300004c804c0800e4b145e9c800cbdd3ec00020809a7f0096088058080113900c888805c0ebc0003240800ae70b2e68802808001af00bef880060800bdd003d8c80060800fa7068790804a033a3c0078082569f0002b4821032623c01e00aebe4001208003974cd4e8805e08000d30275f48024084d7bb00003c800c0680ac0024080052f14bfec8096080150b000fa8804208003c719d85c80320801ec10a32708006080a28b0006f480820800611004740807808029ab020670802c080425b0006f880282000003080008bad49d9403005a3d8004e0670d40030080002908001330f417d00380801867000994814e082d0fb0009c081440800565003af881be080063d422a448046,
  0x800edb0ad5e083ae1a0fac0006080014b14d9a8800c167ca0000cb93748008c081d9ab000950805a08047dd00cebc80420812ae7000578800a1d0a9c002c0805903001ccc802e14db1002ac04e76800802c9de8000a0800185021b64809208015970229a0800a0806fcd00b22c8002046528001e345a94001e08a0565000050803608005e70119248096080296901a6688018080016100f51880880802803001668803806033801560928533000044833c081d0f300008c800a080f5b70000f0804896ea00003e02adfc0040b6cb74007808110c9001584805a085f4cb0001208036061494002008069430007c4809a0804ac5000a8082c004340000280ebd1000260800abd008cb4801e1020e8000408008f9a98d208018080004908001cd0c0331000e080050b0344d48042080e01d003a10802e17a2f4001404cebc000408006d3182bd4809008010fd34fc5c802a08236710001508152,
  0xb9aed4000c097f2a300001480160c58f80024080021d080033700d3810014036328001011f7480060080507100b65880201a71a8001e11090c0078086be510000ac801e080dfb50001d0806608001330b9f2c82400800b030e56dc801608008531070588044080041b00bd1080160840a2700018c803035b3bc004860fd5c001e0873f390000a880c602df3c00f20800935001d9880fa0809413000234800c83174400180802b7b00df8c80060842781000240802613861c027612998802220821475000754812c05f89c000408008c30977c480020804261000520802276f9a4002a08011d708cc58801e080082105e95c80a2730d280006093e43d00000c801a0891f8002425f1c000584c08300020d28b1000785c332000220b2284001206e388004e959e44004e0800df3001d408024b42178005008011ab0d8d5880101939f801ec,
  0x813c7f00094c800c08029bf00316480300804a5d00080c804639feb8008c0800727002260805a080c8a100024480180801a110a85448022081ccc70002b8807408000896a9e70802e0800cf7001284801404315c0054963fc400221befa0003802429000060809aeb00e434807208449930000808024363a580030080007106a28880ae1618e40006081a2510010f08082080007f08004eb02a39d002039b69c03960801ecb0008008138080011574707080520801a6b000e1c801e080033b01b1b0802408a3baf000048802a086d08500003c80188e3044002408000e908001670428c5000e080042d016180801e09e074003602e868005208002a1094584800c0800a214d21c4803208a1c99000058808e080feb300153c8038080000d44a55c803c02fef4016608004090800481011da900060800c5b00264c8018080010d3b690480a208018d9005898807a068f8400d20872a6d000110805808001751233608108080102100117081fa08011a53e5f1c8288,
  0x32104001e3e7f38013e08007730c359c817e01a5e0003208014bd0010cc80040800bb900768c802603b548001601ed1400120c05e8006c0800c7337d3408248080125f11c090834608219f100039c80e40800bc3264a44801488aaa4001824e42c000ac786f0001a1966e400dc19aba4003e08013190630c88034080008b1082a080360802fa50009fc800e080f4750016d8806c07db4000460823e6700012c80080800eed09611c8006031fe8000a080059900888c807408008150c9b44805a0800779041e88808a080007114531c806a08000ad08001bb19278100960800a490db00c800684cb280008080092f003058803605507c00660c3d00000408000c72fecf88038080c659000158800a081792d0003e480500800751068e7c81968c9da8004408047e1009da0809a5bf1f4031802b0ec011418e91c002a076740001a082d68300059c802a037208001e,
  0x2c2c8007e080042d2bd6dc803c53dbdc02526f7410023a0800139022e6c818c1a097c000e08000e5013ec8803a0aef24005c10aca40016080006b08000d307c9b1000e0800e4b0575b480060a6858006c05a1700094026fe80032080044503c7e480ae08004bd0bbe8880540801b9d02e3c0800a08008f50db12c805c6adf9c001e08002ab006fb880fa24a02c008c064dd40018080074501297c805a080a1750003f88144080789500f44082e00801a3f019080809008001fd55d6a0801808011ab00741080060800065863de4802aad0bb0004808000b32c33408014c6ea38000c4ab6000004080074b003d08806009974fb0000188044080430f01bbf0804caf339801f8080457d0102a880b001dbb8003c08288d300007080dc08191b90002b88084082270500087080201d027000300660d0004008018f502c4308008081406f001420803c0800bcf0031288006080152901918c8084,
  0x801915008b14801464510c00360b61680034081f79b0005a080120234e4003e080c2b3000280800c8516180028156e880006027c6c003e01cb1000180801a2f0967a0800a6ad1840038143ee4003c08da4fb000014804008175a30000fc801e080323500cb2880260712ac018613d510042cd3709802dc0806fcb00e140804c0803c0d00dc98804808001fd0f34f8800808016af2777f8804c7ffa700008832720007e0804d1b00072480041e52140026023870000a080c5510051cc809615d47000120cebec00540d527c000c08dc26d000054800e080129700f1f080040217080008066d28001c080ea4d00018080360804a0f03a26c802a080215b004bc0800e1294dc007201e4400058080128f011490804e0847d6100006c803208001a301ba90800a08177dd00024c80ae0802a6b001320807e0c47f4006612f9a80138,
  0x8006bb10f734804403886c000a037038002c08988db000080800cbf4178008205c6dc00120800301d94dc0803e080050900e2fc80400801e8f005bbc80187fd394009c0d63a4001a053158001c3acfb0015c8bb7f8012e08003d7069f2c8076080172700f0f0803e17ea7400640a1394003c08059b300051c817c08052c900098c801e02db80002a20012c02d0d01f2c00306be33c014a6eaf880016801684000e0800d03011db08010108ed000360626ac0072a240200038a9517001120801d751466dc803008005270388ec80a2080060709f4f881ac0383b00022080132d003b1c801e0452d0001a042be40034080020b15864c863804816c001208577810002e080120804205049444803a083556f000138805a0a683c00420233100018082c7e3000ba08014029038000a08d36c0024,
  0xa757e0004e0803d1b00182c808e0823a9d0002888042080d76b000f3c804e385f38003e19b61c022e08013d903221081bc083f2b1000058839608004b100bedc80642e96a40002080257307154080780802803000710805a080014b0104e4801c4491840018080035b0075cc8014029a7400048aa53c000272bf00003a0d7844008c0800067061bbc800a4a7c6001560801e2b0032648036056d4800063c7224004e0800c6d2ed9a08014080022d0800425019dd90016082aae50001a4803c0805d1700099c8008082ea710006c480161e4f38006615a08c0074d5397401180824c170002f48018056ebc00968ddc980014034550000c0fe6f8000a0801ca505e5e4803808506350002448034080051117e82481fa1e12b802206dfe18002a1e7b9c000e03506803ea0803e090030d4802a633220002e1d070c003e068d58000a,
  0x2ded0001e0800989b7b34c80300295a400085238f4009a0800cb900d77080980800f530192a08352073074024011277c00120928f75000018809208006a100916c805408043ed02ddf4802208b9e21000018808c08025810145d080460801d230b0eec8026080031303b67880300800abd0f6508806601a6e400160e2500008421f1c800140a0b7000ea8717cc0016a649100020083c31d00013080060802ba300590c8060c85d44003c0802aeb0053bc8006080102b1034c0803008033fd0317608018083bb6700011080240802da907e9388016b1cf240050197b8400341b9da405ca08007ed018de0800e1b7a440018024cc4000c0978a4000608005090fc8f080a8080340f0093a08072383ecc0094080059300ede4800c1e9a5c004803c1bc003808000c7080038b062d05000c080016700d48c8006175fa8001808595c3000038804603ca44003e,
  0x473498001c082b8e300006080f00800397062400804208005511165a48038568dbc001c5865cc0014081f4710017e480be81cf30001a02468c0012229358008a080161b06994c80700803941004bcc81025d4da00284080035900f0f8804011e698003603e31c006e904af000c008030710051708024080214900f1b8803008015c5001a3880840803b210024e08004056b9803f2158f14009c08007c900f6f480220801e2f01e318803008078dd010b78803203722c0006570bf8001e0b168c004c02c454003002d27c00020802a1d053ad0801c0802ecd001038805c08001d3051980801c0805f57008bc88080315718004807b5a801fe08008dd3a60648012137c9800dc080bfad00096080800cece0007008023f9002d0080904b9de0001e03b9c4001e0801763000a98800898ed080084080035b01ae90807814a5e00058,
  0xa18cc3000010800a080002b08002ef125a6d00060800335060f9080c008027b9093b108056080101f0016ac800a3740d0000208076690002e480a20800ed1001738807608001a300efc4806608001af00ff90800608006070a6b3c807208001a5040a40833c7ad07804a40bfa00000c081381f000168800c080692900081080080841c00030762ca0003cc02b58005e081930900156c8014080035900da448024080aeb900368c802238f5c8001a0a393c00280800139226df4800e082514b000d888006d9f3ac00180805f95000e54803a512e08000e211e4c00240803cf700501480649af2cc00fe29dd000006080c905001d2480220252300102080009702052c8398165f34002e0802a83005ca0806e2e28bc00963f6e3800480ddd38025c0c6330007808007c9049c2080125a67a4001468165c00300cd9c40004080156b0023948032082998f00006880d8,
  0x802aeb01a298807a2342bc002e088afeb00010880ae080036d3209dc806c08001f702f5bc80e60910167000028804e31226c00a01351740266080050309f8008066080833f001514801c099edc04080885003000024800821953c00240800f67052c8480160801247236298808a12759c000e0856e5d000238809c080f58d005c00804c08002b369c67880360d27d4006613ffb0000e0bbf4c0042080089f31c6d0801c14aeb8001a080092300ddec80100818707001cd4804408016250122d480880802e9d0009548062149d28000608024af0438a481360ef67002b40e9278037c08011e7014f70805c2656a80054080002f08000674ef791006408004bd080088300373900240800823001b6080080472100030053930001c08034c901a058805408003fd0054f0802408006532f4288801a08022e50140548040087a8f100002480320bbd900040085797f0002108032080a74500c7cc80d80ec2dc0006,
  0x1fdca403540803c5b0061b48010616c74000608003d101d47880425b8b64008a0804409018db0800c082a6cd000078800c080b855000720807e0802ec100b7b480562c9c08011e04374c0002347b4800ba080026500773c80060802ba90097d8800403f990001849cbc00060077700005a0a2a3bd00000c80a20801aab0037c8802c0d90f0004008098410047108002a7db2c00040383dc00e40a25dc015e081d10700052082dc080468b043e9881e40800e09023d6080500832071000380802208022db0e868c802608034f1062110809a0803ebf000a7480860801f850008f0802e080021d40ce54800e422d88020a18cb44000a08000b50575d08012080047f00bcdc804208011050390d8807e0800065053c6480200801ca50d2874801c08005bf21d5cc8050775b8c001e22e6380046063b64002a3dff9800125acd8c00b44663ec0014080109127ac548046,
  0x51b4f0009209272c001e0800593033af0804808009a9010220804608001cf01b60c8152080058f34dbf0818c08025070009088234080bbf70006d080780800c5b009280801e421784000addb83000480801c330032a0814430dae8004e4f67ac005a0dc038000808002e7004da880049b02b0001a0800e9b0b633c8072080164504f3e8807e68a484000a08000250de828800c1178700156080ffa70001448140080073709a0f4806a0803b03005eb0800e080cfef0004dc8076072c4804b0080a4690002b88078080010f03aab8803c37cce00020898ae0000a80cde400260a97000006071fcc001015fe4c0018080b7cb00672c802a080001d10e87080300875a0f000030816a6de2b400580800611031c74803e070c10004e0d987400d20807f190031308006080035f0a541c81d4027154025e08017c9002a4080460800815003aa48020083f853000244803c,
  0x80007102fe0480be1c2870021608000fb0dd37c81f8085bb4003602e8480008080bc230012e8803c0807385006a40806407d3e8001208051f70120b4806e030698003408028ed01d5b080300aac70004a080051b009df4804c08002570bb644802a08003fb004290800208016eb153464802a04e3e8007c08113bd0004208014080009501a75880f05f0f08022c17268000ec0851fc5000118849c080eac7005370806c082aed50000a88002073c1c000c080026915e7c4802e081c69300012080b608012af00553c80480800b4700b5b4800a080067f0c2f7080080800fd3016300801e08002a50b69cc80160836fef00004880300800463ce6e68802c08000d30800347018aa1009a0236ac001a08007c3018098809007bc3800040800065025f5080c008016bd02b7d08032080def10001c4810c039e1c002a08010e705070080540802755022728801a08005510041d4809c080036d0045ec806651b72000be118ecc014a,
  0x2523dc004c084214300003c802604b308024a0801b23004bcc800608011c3006018803607133400602245d4002a080023300727880121e35ac006c420a5c01dc08005bf01afd481680806f3d002ffc805808003370059f480440858f8700008c800a037ed800860fff4c00100800e093ba5c4809e0800be900193080100800445043290807e24d8e40134080229105224480408b5534002610db00001c0a4568005c68d71000300800265080049300877100b808005a70327c080d2080250100093c811001b20c002e0800065036f60801e0813c87000654802a08070a50045f0803c089d8c10000188038081ca510003f8802a080ecad000adc8034080130711714480ec080006d08001a31b389d00e23c27f001280800029080017f1c520100f418d0c800f8094dd8002428c960007e0800dc701046c802e08002650611e8806c08011f5005a908006562044001a080031d0f325080840802849083b78804e,
  0x2b66dc00fc4b0a8400d208152a10034f0840e0d7b0400122639300052252dbc0098857ddc001ca7259c0002033380007632d1ec0032396c500054080050b01ed2880401bff18000c9d46d000180801609004a4080120800ceb11d174809241c6c80034080045d0a50f0802a01a2bc004e0803637064aa0804e08033a1001c8c8006080c25d0072188090322218005c077560001c769ed800380808d0b0004588088064b1800c80818067001568805a05989400042184cc009e0612200064080336b06c07880bc19e9200342080045d00eb04825e667a60008e08222bf00015c80d808238e5000aa480140e1a6c000408038cf03f2f4803c05613c0048080019103288c80380814aa9002fe48040081ef170012b4809204e72800ea080013d0101fc800a0e5c20003c080007f0269e880440857bef0000e0802a,
  0x46f3401a20dcae800e4a203f0014a09efac01ee08004493df280809c080c1ff000a78801247e19c0040080059f009c84801e3088f8003c08003d700585080442a56980016080b9a1000264800cdb65f4005608010730693e8804ed490fc0046081ba1500123081a06fdd5000283bbd40001a5da91c00400802a4f04989c803c08004c7041c6480620800ce50867108012080c49d0002bc8066042a6000c40804ffd0002e88038152c3800ea5abf2400ac080042d07b71482a2347198001c0e12400032080026b046e8c806c0ab70c005808195d100174c800608003b92ea3e88078080004911a108801a07c9ac003a080cd4900093080540803f7900256880440800a8100de80805808142750005d0804a7798b4004eca8820003c0224480126189cac00640801b370bc94c80300803e6500b58c809e0800b4797c9588126080074f0116e48060,
  0x77667804fe08000b504e9ec803a01d9e8002008011ab4ac3c8808208008e100c4bc802a08039a700f630806803434000cc0801edd00857880e40818b3f000460804809d0221000010802808000e5033d80800c189b28002434f9e0000ebe6214002e64dd18000ec7d36c008208204370000a880060820c6300012c804e080013705efe08036097c00b000024805c080ee0900429480822565180042080017b012da480960800a8542a6f8801219a664006e08010fd0036f880520800ce500146480180831fcd00071482909a4cb4021c200b8400b4081cc33001aa48174080015d4d74dc806404872c009201c0a000100801f75032e80800e080015b08001fd046575000a390ff0001e0804219007644811aaae920001806ad70003225ae6c001c0801915001134807a080059f0066a080ee0803ffd0069cc802ac5235000ae080243d101694801a0800047085720813008005650039008182,
  0x800257080047f0078c5007608002930731e8801e084595f000114816a679a4800c608009a3011eb48052080006702cdd88054021540007a026b9c01682ff1ac0022048e8800081ff088004c0802507009210803c080026b00ab788036080013d6d2594802608107fb005320802209aa7eb00000c800e1c288000be0d374c0074083823100013c827c08fb29900006481ea08018ad0078f0803008013450144f0801a08024f505176c804631b2100038b719c0005208006fd004b6c804e08000713df680800e0800aa90225bc80cc0802a1d0107b48052080006d142698807208003351107cc81a0084db490000dc80d608045a301ab3880440801183208630805a0817ed90001fc801c0474b400e008414c004205f6e000d61c5fe4001ede2508004e313854001a080715d001508806408060650002a080420800125080020b060565006c08041bf04cca480920826b9d0008e080d24a02e4004c96fc5400e6,
  0x197838017a08003f500dc148090179d0c001a266510019808019ab00d1208006044f8c002e0804f7501fe7880140801e71081d308054060cb8001c022ef00002be9ef4009408197290001bc815017c82c00240518ac00260807219012730802449ec98026e05373c033802d934002e080067f050fa0801408001f7014b18805e08008dd0346bc80da02525800e4155680003602565400400e1024003c08027b900f864805607b410001803dac000060800ddb027064807c080281b023cac803612b5500080142c10000403ded80032306424004208405e90000a080040c7608007e1362e4005a350a48000e7742fc015a0800641036a3884d0043988000c100000b080004fbec2a14004269b68000c175980001e0e130c002c08808c30001248028082fdc100006c801e01bae000e6,
  0x5a896400b070abac00221d0508000e084fe190000448004080236b050544803c080a49300018c801e058ef00026080219700277480280800293aa2b8480620803d7904b1d0802205b23c01203460d401b60227a005ca080044937fa64802002912c004202982800725bdaf4001cae7dc4000208009d94237a8802e081e7b500057c80680dea9c002e08010af08256080426cde54000e080085f051500801808023d50c95b0801c3e06e8000e0876a3500007c805a5be568005abd483400122000007480e30c00c08005ad489e3880120748cc009608007cf0025788066818414004208007e106191880360801d41001d448022035448001808000d308002870539e9001a080078b00259c801808021c101ea04803046364c002807b96c003e08117130000e88136081849f0001bc80ec2ad82c01a80810f69002424808c063f0400421bc7480040,
  0x80f35f0018d4800a08006c5015e58801e0d953c00d2080115f05b278804860775801f808003551694e8807a08cbf29000014803458a2740038080122300bb3c802a080076d32c4b88028080006708000a3029ec9012e0c5728b000004801208046d3005578802808033d30009d880800800bcb02220880640f2a0000140833780010356a78010808000e9013ed880200b90c8006408092470001e0800e080402b004ebc802408087470002448142080032908003df004a59028adc316c001e080064107be4884b0080049303a568806408018430042c0800208003df00848c801c8e86b4004e053598002a96afbc00120dbc90000210b06400603a0c94003417901c00123325e0004a426a6400060811fa5001f008016083407f00030c8078080006d35ac3c80301e19d40042080cf5500270080320801aad004e94800a0800dd36c53888060080008309b028805008006071e660880540800d87001880800a,
  0x27f7a801f208002f505d514833008004c71ca054800c0818bc003a1a7dc8001e055c74009008015cd1d9c94805a43d178004e08001b1080045502c6dd00b6083006500013080582ffd00003025176000363d4a2400426bd090000608233ab000084801a6fb710004e0f5c84003608006a31afc088024b4d7e00022387dec002021a8ac002e08011d1062ac08086080b047007a8c801c08038c50013a481f208089f5005a788108080010d1744088198ce2fc801c409fcd0009c08003a902b9a880160b93dc0026080048b0b2a20804608eecc002c22b98c005a10000c1020d68805a08fec4016e02e1a8000c647ae00016080580300036c800608049370008e8803201fd74004608016e5005c588008038af800540822069000080834608004a30319d4802c081e413001124800608013df02db9080b297473c007e0931d3700003080da,
  0x1dd980002e0803fbf005124805a132990002c081da61000db8801c3089a00050226b40000a0801999001fa480200802a010008a4833c0dd234010c08002e70092c48236083b8db0000d080460803aeb040b6c800619e498000c01a940000207246400187c136c00100801c271260fc80680806f530130e480400e8e84000c080006d043dac804e080059f005e08808c08024430294d0802844e68000a208016ed00d26c80800815d130009f4818408bdc1900003c80180802485001044804eb7bb68016a632384021609f4a8002e0807ead00f114800e080c3cb00359080700802ae3012b108002084cb01000034808a8ebbd801360807d1d000dd4804a08089c300059880781b9a58000a08006a302fa3c80b40800a390018fc80300800a7530ef348026bf5ae00064082ed3b00043880980801091005828805a5ee08c00280ac1c4004e16357800780a94e800e0,
  0x8001af028e9c803c08000c508000e5028f1500681bb75c00e40579dc000a027630004808019810010808072080b15b00bea4803618fa50012e0800a75199a3c80fa080069d006c60814a38e9d4014408001f30dff7480d2080003d0800199251be10066753ce401ec04fe3c002a08005d5080092b002bc9003808069170013d8809021887800180800c77147808803c080567100529080540808cab000308800a61c104000666385801045445e00004080246b00b11880144dd010001e213fbc0048081742f00046c80300801df9002da480160b2e780026040ff400122a2948001c08009f7006150803e02551c0016591a68007a0807db700029c80ea13708000d8080009d26aa1081ea080035507c5cc80a8063534001a081a995000368806a09560400420800fa3056d6080120806f11009fe480aa28c718007e083afff00061c807e1cb29001fc73d448011c,
  0x8003d124ad60802a0800c0700241c801c080083f00297c800c07269c00120802f51001158806e080064d3744d482bc08003ad09ba3c838c0800d8100d87480fa0847c6f00004880b6080ba7f00a42480364d5ae000721be9d400042123f4004208005e7002af0800608001cd01df7c800e5b0418000a080025f00cbc480960820e2b000108802ac639b4002601a5e8002858bc4800d4084b51d00005080160800971005994803e0804d9b008a68800603a44400460800dc90c8af080620cbcd400161ad240007a03e494030002734404a40803c8500ec448004080059503ce64800810000176926fc801c0812a5b000264806608000e91136b8805ab0bc740078080ca5b00083480a4080188f028754800a204fd8008a093435300000c800c0807a15012984800e0802e6f003620803609a905100001c8034100019903150c801408001fd00dc7c804018fabc00564cde5800640802f09036e10807e,
  0x8bcf8c02ba0800223655b80847408adba500002880300800125080066500d7a9002a01dc2c00220800f0d0319e0803c0837dbd000318801a2aff1c001c080193300d11c80600801f0100150c803601e1b000c8034900000607418c00040809c4d0010bc806646d8e0006c058a2800360800ed500444c8006088098d0000908024080076d0489d88008d7c66800160823ff900024c809008040f90004d480060800c770b06a08026080016f03d55c802808004a300a04480060800595013338802c08022ed005ea0819009a500050c082bb4d0000688226b4654c003c0803a4b04980c80080801e2b0101ec803a20a8a000126a259400720812eed0000d8806c080021d038f4080020275d4000c516ca40036a84b080034080183b02c3d080b60801319003cac801c08003b30044ac800829f1dc0028083606100006c800e080020b0143f08024085b4e300014880220cffcc002674aab8003c,
  0x313bd800146da450001c081e3b90001988020083652f000098802808001370381d8808c08006230084b0804608280d3000f54800e0800259023068829a1cf0b400a815f13c026a080c6910059b081383deb00002a9a003c0076a77fc0006608000c706e25c807e1000025080003b0651a94084080844700219080ec028c48004c118f800014029848003a080ad3f00ca8c800296742000120523cc00344d9db400060893b5f000078800c0fd350018c0800b6f0033d8800c080004941be00800e1d6bc40022080137b3d81e0800e0806c5901885c804e0805aef000488808e166554001e0834d830006f08012055e24006608081b300bbe0806608031ff000c2480aa7d7280000a08be6c001e1de7d0005091a330008808168bb000780800e02148400940805761003d5c801e1c5f00003c08004c7021018804e080062f00f4748018080009d08000d35db6c500e4,
  0x19e3a800680832e4f00021883a8080e1c10002a8801609a18950000248042080194905bff8800608000b35c502c80600800e17002ea4805c089e0c013c0217ec0024080090522fcd4803c08000b502ed048006081b3e90015908008081cfa30013a0803408006530044e8802008406800a01113a800964a40b40066a6b90000780800097059070808c6c6b0800a8083d537000088801e05e1e40052abd398005a08000fb03f114801e0806157003a088024022290000805ba80008202828403fe08000df07cd80801808016db017d10801e2570bc001008010850aa58c80680801e25041554800608054eb00269880181843e8002e01f5cc00b60530e000dc30c6a8018801aa38015c080ba29000160801c03de7800680b241800940800a6f069ab0800608005bf011b1480481fc50c00260808f6500026880360800b895f45cc801c6aa0f40036,
  0x266c08019620d0240038049ebc003c50f12c0046080dd87007d2880b60833be700004c800c08009a94f26ec8042080d82b00389080163b2e240030087030300003c800807e1fc002406a40c001c08022b70015e4814603c3b8002406e7200040080323500156080180817c6b00015081568692a4001a080044901153080180801d4b04e0a0803a2008bc001a0800f67273478801e0eeea4002408003e50567148010334794000e050228001229eb64009c089014900007c80280432cc0066080561502c88080ae63e6dc026a080006d0baf308020088f0b70000d0802460eca8005a514384005407163c004e04df9000164cc4ac00600801ab9103c2c8152080016f01ec40833645effc00120805c0b0015b0805a08005d101580c804601b57000380809b59000b0080e4046828000a080ff9d0002dc80060801115004c388048,
  0x8008e12b0cec803c080a3d500507c8044024244002e08c3e2300003080ea025cbc02a008000fb080071301e54d016e08002ef023fa082a808000a3018b508034312eb800260800fa3412e2c805e08006fd0d93e08024100001347e2a88084a2c090001408841a9000098804601e36c00140841cd70004fc80121ff31000f066067000b80800a13001c80800e02af8c001e063f080024c0322000c408018c705791881e802c7080156880c34054a621f4800422b670400720800af30310208006080321d0118148026129c9800420c3c34005e081dcd5000198800e5ee344000a05257800080c20d8000413da00004a1184140028081d4e90001bc80022c88c8007208080d7003a3c812a0800ffb0ecee0812e51398c0018080032bcdd65c803608000d308003a104f329000c08878f3000130800408001070290e880540800f0723b1a081500818b4d001f8082e4,
  0x8000f102d078802a080031300b19c800608013370010c8809008098c90001c880f00800b65088a8880240800623006690803e1b178c03c459edac0218080a2310038a4800c0350e400963179d800a008117d1000588803e325954006ad5df68006c043fb0002c08118cf00038880060805cd10009dc800a081898500028880320802ccf0c122c806408006f752ca64800e0673d000340800611098e0880300834de900019880d862ecf8014c0889de90000a086241873a8001618e634002602cae0001e1290d4000c0294f4005a114e180060084633d0002f8804608001b1008dcc805c033db40010080399b008784800c645a14000c07b54c001e08013eb00ba48803ec068bc000a081208b000c788012357fcc001e08005cf09b9e8802408010f300b910803e093cd6b0000148016080ba65000498805a05fe44003208009f70082d080480b5fc0000a,
  0x80b11900053080180800119158000800c0db238001201e70c006638fe18000612c35c00c00badcff0000048262080b82100757880ce0324dc000608007db001f00801058962000080800bc3024830801e03f13400360c84580016080042506c12c801808000a3080010d0db7d5003221eee8000a08015b5063174806008000830800665032c4d003808ab2f90000648112080a8b5001200800e08006c5448f6480400fb15400240800029079974802c08ec0c00c40dcb0c02d208000d3091d98810c0772800048080275f000690808408000710623e882d2080b449006d7c805e70093800140394a0003c080017b3b1098809a5e425c00080829c53000c9480c00638140016080040f061c688014080374f00dbd0805810bea0003e024bb400940801ead003f54801a08020b9004b38802453410000360800ac1152f448022080954b000330800812c14000342b3a580030,
  0x39f54c00d408000c7352d5c801208000e501f2388070080037100ee98803201da4c00122949a0003c07ec6800066a663c004608058bd000cf0808008003c7118070806c08020e70032c8816c08035ef045c608012100010d01e4a4802a054f1800800801d95050128824c50dbb0028e2567ec005805bf74002a080d88f0007508008089bde5000020802e08c55c002a0e1ff0003c08245e100061880d2080179501046480081f69340078074c240040080107b0b4d1480620e9a7000040ca998005008002c5b9d128803a22d55c00a80806ac10006cc800c20250c00140802597005354804e0683f8016c0801459002370801a036d6c009439e634002a08006cd0021c08090ad0d6000180801e890007b0814605193400e208000fb021660808a0aa79c0372080008b05bba8800802fca8006a0e16e4001e80a0a8002c,
  0x46cbc000e1185e000400809c01005ee0808cc361b800240803a03048040801e080023b05137c8054672f7c00220809c350004f88050036508017e080159b2f8aac8044080b309000e14865a8c4940009a08015f7002fdc806008001511057bc800608216230000c080740801591001928800a08008a50bd7a4807a38a550000c084e2ef000088803608008830469ac804808040b1001f7c800a0810a4b0037c8802a080862f00621c803808f30f500001c8004080010f01214480145d3d94006a0803347012120801e080014b080085900fa45005015d3b400cc086605b00002c8024080217300301480100cb6dc0042034080007809fab0002008034bb0011f080a808000e50cfd0080460801079019bcc818605890805d0080296501fc38802c6de310000a08000710f000c801a04da380064d7aba0003e0805df10054748028080872b00272480360800c25004ae8804a080134937fe1c805408fa607000034804c,
  0xd3e0000d408066c50002688006080011b03aa3c80360feb6000108148c000380cf11000040a648800720800b1b02dc3c80ec044be401e00802ddf049f1c82f4080215900c2cc824008010bb012fd480e807b02400146445f4002807067400029a69780004080c9890002108042300b3400262b7d40000608000e308000fb3d4fcd0016081fccd0005288036092842900000c800608013ed01db50802a088516b00011480c80801fa504141c8016080010d080035b06708100060800c9d00837c802a08003590ea4e080384f80b000521684ec0044177a9400c40802ed3000e9480800562f401680827e9b000a9c829e0a4130010a083b0d50003c480a208bbc802d0080bdcd0050c8810c049aa00006080150b02f22c80060800355006b5880620800a390222ec8004081427f00096c8066131a3000361dd5dc001e081fac5000138800c0812c710002d0800e08001fd010e5c804c,
  0x8058a90006dc80900747bc00b208003970070808012318c84003208008e91d3e8882160823fdb0003ec81c8076694008808015c1001e24800e1e93100028081cc0d00054080020800d2100439481420801df9003618810404a230002e08009f715f474800c08011c3011184804e08ac825000060803e09017d70000148040085e9c00540801e0100a92c818c795684007e560ce8008008001190277588180080159b004738800c080146b0b9570826808002d706d38080360800b9303297c80124e42f00008144560001c0d1b38002c4a2a3000d8453f200082080164501389c81764ea3d0015a080128f0024fc8254080c95f0005ec806a3eaa80004e0ab301900000c802c201274004c2b5a44002a2dbd600086bad44400220801327000db0806608016af023c1c805a026070005408000472f6e688024080012500f1e08032080c2bd000c44807c08001f70179648042,
  0x8d8f58008a3954b400440818739001c8480b8613b3c004a08046450043e88018080060d06e278800c0c76d0006408024d9000f188026080143b0cebf4802e0800d213bdcc0803804f3700100c74bb0012c0804973000f78843870b6d80002179f74004c08002b3023c4c8036ce3d00001408ba0800840832f0003a086a5a300014480aa4d96780006dafbcc003c726cdc0036080036d00dc48801209d18400d2080022300b8108030091be290000108070080044f6a059081020800bc300bdb4809808000d3b7a994803c0802a6d04955c801c02e74c0018080cf5f004734808a1214e8002c064ed000060800a6f008c3c800c0800de500101c806008453b300013c81088b898c017e0801ab117bc20821008026ef0328808050080af570003e0807608007db1e14dc800e4211a8000408013432669d0800e24f67c0024084a9c300036480280801d5d00150c808c,
  0x5727c0003e0803feb01672480760801c55004ab880421dcfdc00120443d0008c080119b002d588294080016f054b908276082aa070000ec82ce080d685004998801408000970616c0805e1f491c00120cd9e000080807ebb0007d0809008004bd0282b08022081264900045c801803fbdc00120800649012d68800e18523c005802b0a400301146e4002602abe00028021ff0001e09abca300000c803608001510459d880026807ec003609d89d3000008800407f3b000aa5c6314007040cb54015c080044f05631c81be080ce7d002ae882460800c11007ef483360805921013930804e0d3f0400163e6028000c0801b4f0dfa1080800289d0000608006ad0295ac800a1dd090000609e4fc0078b58c24001a080241705726080220870e6b0001ec80380803c0100242c808e0832ca50005d08032086a44007e78239000be0801e2512f4a4816e,
  0x8000ad02979c805006cc04001c1279a40012080157d001c20806e0825e9b00094c80fc08a380500001c802a080160f134ff880060801b5500141480120d3b8800160801393046f8c807a07f928001e07dabc006c024af4003c336814005801b3e4011408017f50da42480260800337037ec8801205b0cc000c068b84000a059388003e03a8ec006408001c10130a4805a981a50004ac7e3dc0004080b1b900a2cc811008002a100692c80f405c2140050080a82900016482f20247f801340800eb102d82080180b2f1000281304a000142de24800401026a8001e0ce814012e080006b08000ad3cb8610046080ac0900bcac809e0585b8011a08018b302c3e4801c1381a4001a7ebd58001e0235fc009a080195b252f78802a02a4a40044087d3d100002c804c0780e4003208083ff0001f080402c95500078,
  0x8003e5104bcc803408000e5023364801401efa400160874a190000a8812608054c501f314813a0800805010e88814a20c56400767fa058005008001eb00f938800a91565400204a2bec00120cef9000786000002913ac0c01c1a7bb800ae8ce8b401460800551004a2080f601db2400221364d000180801f97003180803008001c9125ca080aa1edffc00220802849000af8803c08c824b0000308030080bedb001cb080381b7840002a0e612c001e08002337a16b0800a05a8ac003e03092000340802e85000828809c080038b08778080020804393000a7c803c0ad8e4000a04f4d0006e0824839000224815601a2d80166062f7c00c6080ecf5000a5080e408bb55900001883180801ebb004038826a0fff8400201a5b94001e0808cc500ab68801e01fd2400040800f250c8c4c800e0acd0cd000008806a5a5f04002c080a0390032a48010,
  0x8064670041a0801eae7734004808008cb030c0c80bc0800d1f8ace7480040409ec007e080009d080042502c809004801f3f80042a103ac001e08013494138f8804208afde700008480306ac9d4000c08005953552548006080001d239c40804408000bf0323c8814a0803ba7000cd48040220674000808008ad029cd48036080f6610011c880ba080058f048454800a080023b00726086a2081bfa900009c803214b9b80048080373f000758803c319f700066601b2c00162fe0c80050264358007208003a901f6ac8024080045500596c80041000011d54f74803e1e20f8006c080014b080026900cd11006402ecc80002080074f02ee64806c32dc44002a08019a91d7a18801e23698c0046080004faeb370805402572800560814b0f002ef4800a0800d2b131e38805a083c9f5000474807a080055d0ff10080760800065080006702970d01d408003b900a0bc8090080065b0043a4812e080035b04b7908090121ed00066,
  0x171808004008001670dfe78801208004b1414a2c8044454f0c000c0801e4d002e0c803c08017a5150904802443416401ba060450012c08040f9011c88824c080332b0057c08002172d0c0030085fac70001ac80220aff380014a0ab30007808004274a4c80809c0d5838003405dde00020080061102ce60803c164fa8001008286e1000288801a49e28400880800017080003518be7500720817bbd000ae080aa1e934c005a0800b6f6c33b8805a080013700e0b4808208002ef33312080620c56a8100000482c40800239026ee48168023654004601f518000208012d1153f5c8016080227f000828801810ee28005079bec803e40800ce50047508028080489b014ca080120f669c002a080122900d5188012024c9c0012569fa000200803be30348e0800a0800259b134a48006080063d0f15c080386750100024262898001e080079d5e7c8480f40802c9f069c548042,
  0x800277010ec480040800511010e248008080db430026d480340801d7b02483480306c4e54008a08024a100b9b880361c2114000608005652194b0800608088f30001bc80380800d010085348012080028100d270811a080035f54275c800a0800071080013d05d8b900a20837b070000e481140800acf015f24810a080016100a74881080b8fe80022029f64001a080009708004690473c100343ec448006c080052f041e80803e081187f002b848294080d709007b34802208011a102d2b8803c020fa000120802af100141c80500897dc01560cf610001c030e2800300e4b88000e10eb740022080041903ae188056080091d0123648022080161b0e104880a2080076d007c7482b483cd44014806f57c001e0805aa3014730802a17243400840800a132a7554804a0801115476aa0800c038428007c11c6d00072080015b475b0c800e080422900149080e2199ecc00540808e510002ac80480800c73133bb48056,
  0xe459c00881556640018080b25b000b64801a79539800420b01440070080023303e6c4815e0819c1f00023880821570bc0030081859500029480c60609d8005408023b1002bb084744a4d08000808004070156088028232a58000c8726d00062665c9c002a0812eef0021088058080022d00cfa88086080954b000314801e0800463039340801008006ad0385e0802c0a91c6d000008800a048744000e0800c4112e6f880ca0e61cc0062080365301cf40800c0229e800960807aa5009664800a0801a210008e8803c08004a93999f08050080b22d000190802208028f70014348132035ef8037e08005cf0715a4802c0902fad00001c801809a4a4004202fde000180800257026030808a04b17c00703ae84c01be081e7af000080807e3cc53c0024086a3bb000064812c0888b2300006480300fd10c000a08001a52e81b0809608106510003b4800201dec00012,
  0x8103210029fc80160529e0006292f69c00cc080079d0aeb5482aa142f5000560800c5f014924800a07e630002c3290f800220800115016764810808017e901f9d481a00807e710001dc81300808c6f0005c480f8080015b02d2bc804008082b5001fd4801e0aa08800361015a4000c5de1fc004a0258200012beafe4002438135c004815c2b4001607e16800a206ab54001a088cc0001c070458002c08041bf016010800c8de22800dc0826c1d000060806808079930196f080466607d404da08000c702d8708188080299b018d40801c0800e750137b880200546680006080215f0009348022151e48005608bb50b0000a4811a029068009a08005030c81b4801a99205000367f9754007202ae2000540a184e5000008806c080040f4fa7e0802a904c3400520805563000468804e08002bd00bae480140de4240024,
  0x80071306a2c081026bd504001808046790462cc800208a78bb00003880a8080103d1abe38805a5b7e84003414862c0036260190000202f8dc0028080007f08001bb0d9e5500028fcb88000c1b2fc000300214a00024080023b22d2b88022080090502424c80840811cf9002304800824b7ac0016080031320e1108006300d2c0014062b9c0066080014b0696d0812011d5f0028008006a100339080320800c5b196e8c80643801e400360800445021ac880ec0308e0043806e9b0001208008ad0405a480720800a9f001fe880420f99bc00280800bcb04f6d4806e08453b500009880100816d590011b8801208001f30da1e4801a0807e7d00034080520806dc10004ec800c0800f7f3d6e6c80300800f6700855c800ca36794003808005cf150cc48004334cec00a8080771b004fec803608017cb000c48812c230100004208029110112ec800e08001cf0331a080a608193f100021c8044,
  0x801a7d0352e8811e0800a5716830c8018080049d0193bc80300800c5f14555480300800e950439a480ae0423c0001a42eadc000c080156b001f1c807e088333b00006880820803bcb017f4c807e0ad5c80032087ae4004e0808c810009b880be081fe59000534806208bfe8b000028805a0844cc00960b4208003a0c9aec001e0841cf9000408802408001e700dce087b808004b100cfd0800c03a5c8000c08d2425000040806408a87df00001880080800eb900a798800a0804c0701d7e48032080157d003730804e046b2c0028b68c44000201e200000a0238a400601d04b40084080006523e2548032080358f001f408030097a07900002080282bea50000208010fd001aa48018098151100001c802808004e103888c803c09708c001808006fb006cb4801e08000ef8cd858804808000c73270a8800c057f0001a0080269b0925c0820e06e484031a085853b00007081cc08129dd000408800c,
  0x3388ec02ba080046300fdf0800c0e47580010080163d050118801403e990000c227a38004e2c18fc001208018370023a88004b47f5000060808495002b14807837c01400ec0800b9b0fe4c481f80829f33000a0c837603d9e0009e031d9c001c026e44001208016090b6f888090075a680006080345700051c80240809bbd0063e4801a08021af03ec60800a3d674c00320812515000b68803407a34000440806191019168805408776c900007081260801c4f0a13d480d208017bf0f57e0800a08028bd04764c801842882c0006bbec900066091767900003c805008002870402048016080d951001008800609c24c0068080253100064480164bd3b000141b91e800240e4ac00028080043f112fb080a201bce400800ce1940028026034018e046e40053285f734007a080336704d648801808001f35b3c58804038dc780038,
  0x246f30003e045c94004809b6b401484ba85406a4080961f00022c804e08001a3ca3e10801814fba000100800095a2be80802c0bbf78009c44a250001c0801669001b4880500801ce10009f8805e033084000208001b101fc2880060802fcf00a2448046081ba01000b40806e0801c450180ec8040080026b0104f4800603af980014080015103ad9080163ef994000808001df029144803c46d23c004008002834fa52c8006080010f013830805c0802f7d0171c88016080119b008dfc801e0800aa9006b70813406fa48016808010730031e880160803cdf009954800608042cb0023a080080802acd00c05080c408000e50a1598841a0800755362bec82d808018131229cc80300800dcd03256480340a3cec000608654fb0000308002081480100017c8022080fc43000f4880080ad678000c080a6c90010608028080022313d5b0801808004a9003ae0801e08092ad002664800cd7a3fc0068070c6400dc,
  0x168368009c080021d200990800a095e5c002a2799d80044080007108001330763410046080450500210c81580800d79001f2480420800373339c80800c05acc80012222464000a08020ab0284108020839a7000640800445005ef880423730bc001408033f10054dc804627f3f00024293688006808091d9000238816c08002e71a3a0083d20802b4b02bb2481f20800a7f00349880060800869008874802602bea0003a08022e500bb44802008006a10806e480066f96a0003c0f73b8005410594000340815e470006d8801e080394d003774809c08000a708001af021b4d016a01f250001c08006cd002aa880482184480032093678700002c801208106730008c0800ca32ad800240801357066020802a08007cd57a51c800a080017f600f1880127d5e6c00504bb9a4009603354800060807357005b3480940800883003bac801a0554e000180836b7100061080ba08006d900772c8016,
  0x7c020016e085a9f70001a485b40df994002a045298000a0debc400141701340078080092503e17480640800d034e0d8c8056463b08000654787c000a1c70e800081b42c80028080a4ff0002b880120808e25000564802c0371d4004005f39400fe08289db000070807e544e340006080164f045f28800a08000c50b89ec804e08987d900001880020802c0f0013fc81c00801843005d9c8012037d700036080035904ce248012af6440001a0800ef90046f4805e08000c766e91080d408013ff11de4882ca0806d6100ec5c80ae1f4e18013204f72400be0805413001ea8803601b69c0050205ce4001203c6b80082081d02f000834802601bef8008201e54c0006b77f6800244aa600002003d6c0007608012df0750e4805a627960000206a6ac004c0919bc001e020f280186080227f1448f482ea,
  0x80370700094c816009ad20300000c807eb12be0000e0279740012080280d0149608018029fb00040080037105301080484dce200014061aa80084784d90003c080020908002c5013eb9002e0479040038c3ee6c006408002594858bc803c080052f003d4480260808bff0078e0800a03039c00fc1c5edc019447f6cc032408046f9010b7c80e408000490a774c821c081d5a90003ac800a08003a1118f50802c598108001c080120d014b80806c0424c8005a0802e850040ec8026080eac700018880060802b6f006e44804008001eb0513b480360c1350000c080015b121638801208001fd00732c800c06555c0006080dcf9002fd080c20520b40040080e375000174802a08007bbd8d8a8800e9f357400100800aa90164f480800802f11007ad4814e0804c55001e60800635becc00b04786fc01080def740042ad1220001c0801bef000948804208008150032048042,
  0x8005510091a8864c08010af004ec080182adc50006808020c500eb40800c100000b08001334707990004572160002601bc2c000c08006bb00bbfc801c07122c0056080385706cde8805e14bf14004e08000717ee280808091a98000420e9524000a5270b80014253f40003608001cf00d09c8070084d90500003c8050058ebc00e808001af0287ac80986c5144002208006cd00acb0803e080a2d700ca94808a03bf0005b0080c5470007e080060802add01d31c803c080038fc51e1c80180cb79c00140800ad90537ec801008000ad08001070a3f5d001e0800bfb180a38802008002930062788094080008b0be500805096cb20005a08084f70093bc805417e874001c081f5cd0001ec8042080022d0294a8802a080a00d000474803091d4b4001ea2a158007810000fb2625a881a00807fed00446880060800cb90042a4800426ee3c004a08004bd02078081b407978801ee532f5401b0,
  0x800c5f0018a080067473f400340800a63615f3c80e408005b300b7fc80da1046300144c519b801cc026c70000c080c385001e48803c059dc000385708f00082374b8c000808066e300e234800c08004810c4f54800a067e30001e04af4c003e25b4e8000608538b500004480820800b030058c8800e038164006aacff6801fa33b44c05fe2f03b8003e0914bc30000148078112cf400400802f29012ce48012080222b002628802a05301c0036657df8000c05208000028db054006008d8d400100800883039c6c80fecdcd60000c1eabb8000a01ff2c003e125b1800600b07625000008802808001f7072108807a080855d00035c800a066c600008080986b0004d08034080247f0281b88002080c8570003ec80101af814007a322990003408000df368178816408000e93c1de08172082b7ab0003e48032,
  0x3556c001608003a106ad40801257069c003c0800f313b8efc807401c9b40034080059f05391c806802de84002220a24000066993cc002c0806a75007654800c08047e10349cc80407442dc001201c56000240806227000288802c13e38000a608009a308d78c802008020fb003b9c803608196b1000158807608005ab00311480c60851c290002d0820a080114700315c803c080607900063c806601a6b8012c03efa000743d77c8040008c95f5000048801201af94005a5953e00012080082900af1480320800bb79b8ef880160801b23007eb4803208006f70c4448800c27b090000608055a900292c806408b42fb00003c808408003df087a2c80080823939000a3c802a097ed00024080120d000e4880b4106d800010080096b001b608068081dfa50008b0802a0351c4000c5e3714000c37343c00180c79441000004802a080d159000668816c0b21d002a8,
  0x8009250af818802c0801b830029f0801229398401245dce0400080800a97343ab4802a08015d703df00802a16f40c005801e9b400d40865ef30000a480c60a736e9000008837c01a85000ba3ad5a400080801a350435ac804c0867a990002348018071004002a0800869005af080725867940026081d25d001c00800a080112d00123c8006162ae0011408af2550000488266080032939c72480480800a7f22ad1c8046080122304cd1080360b6b74000608074e1000528801e080082305265c8026083ead10000708054084f07f000038806016eea800240872d910001a080360c32b3f000004800a08002e72f81a08066080009701e6cc800e0a307801da0b22f4036006ba2c007024c2ac005a01d070001427a3d800a80801b0518efd880460800eef00153c8024080684b00072c8042080006d08000890c21610006080265304482c806650e098005a080004708004450347dd006e0dc1a80186,
  0x9564c000e18fe5000ee0802d49004254803c0800ffb03b04c812038e6ec015e08003b31c5c40800a08003f15f2c4480140807271001814805208072190014a080de01ff7400562cddb801f85252c8021c0803d2d0006d0801208125a100116c801e080f7eb000910805a037924000a58fbd8006e08006530f925480360805cd701e6a0801e08145b70010ac800a95013000a80818053000540804401a7e8010c024420004808006d903fed0803c099d680036193dac005a9ca308003c080827b001f8080060856ec00300800281007a7c801a08385970001a0804c080078b00dae880c0314dd804440800de502b2c0807e08035bf040d1c8054080d661000174802c08006bb00403480460800175017bf8808469fa50002007fd90003008005090614908036081cd1b0009f480721e3dc0000c08039fb0040888004037c2000920800b5708e54480d20801f510008988058,
  0x80299b02a6f0849202cc34004208001b78c4948806e03b90c003c0805d05000ab4806608248f5000148804233eac4000c06de3400b2080c047000318804aac8a1c000c080045d00e2c4806408005cf86f7e48042080683b00a050804e08cad0900008480500814395000f348010080038f0358ec805632b298001e3565c4000c080007108d1ac800a2427c0003c9c1368000608060bf0205a48078028c8c003e0511d00046080a7d100c594811c08000bf7de684803a10aad800fc0800ce30020a0817c08005db986c4886461558ec00180800313a815cc803801efdc00180800e3b00196c80420c00f8000c02f9b000120d53040016c3efa0001e08045f700b574808c6b55f400064ac380002a100001f86ad6c801c0802bcd03da1c800604e018005a088ddc002485cd34000208031ed0120f88066082060b0005a4801e076fa0009a,
  0xc30600001e27ccb4007e080008b0800097194629002002250800ee080253d005c1c80da87146803cc16a9e0010c08001a31b14888006080013740749c80300966d2300002480120244c800620802fed0009bc80060361480040147438003e0369d400960801297207ec0800435614800420800b93067c14817c080422900620c804e08023c50053e0808e067df400620800745018640802808003a1763050800e1c565c0060080694701f84480240804801000af4800a080153d003a688030072ca800d8080170900eef883ea080a24300021c806c080467f0101c4801817b1c400a2a738f8000608006b9348f3c806e0817fb30006e080845ba128005808013af0125e880c8080538300809880120812be900119c8048dcbe8c009a0801ec700f8d0800e0f3db4003410f3ec00020800dab4180b8802a0800bc37e112c807c0800251012ef4820c026bdc007e08017e1032288804c,
  0x8022a301bc00800c08009ad36e2c8801205097c007819e7bc001813a6340224235dd400d039036c004813c4dc0002080abb90025d8801c0800a5746d43080360805a7700a5cc801e0881b570000a8801208001195b815c803e080132d0ee6b8802e08010f30056f4801e0801a6b00ba9080021fa71c003a08002e700bec8803e080392900068c8076080042712c4b0805a088174900003c80fe05c98001aa080059f017a5c803014228c003408019ab0038f480cc6642cc00060800101080015104bb410020080033b082b80801629880c00c608ea1a3000018804408027190797c082ca0800e7d00a39c8102080021d0800409006f0900660813a170001dc800408080cb012f6c801a029da0003a08003fb003d748006080028d08f6a0805c0572380016098e30b00000c802408005fb0d812c801808007f708b6bc80a257d680018e0d14dc00600800b7b011464805208002ef6eeb0080c6080132700b424803803599c0082,
  0x2570802100386c8001c697cb00048193e60001265241c00cc118bb4012608024050036788036662cc4001a08328310005a880100801525000d688060080052f0071e88002b77574006008066c501c6fc800408011fb16bdec800222a788013038653800981d34b80012080833300032c816c3e2914001408233b300030480760801b8303d6f8822408025970111e081ea0805189021924819a08044590151488016080023b013f7480080803cc7000c74804c0803ff1000e048072a5d0e000140f5df8004208dd7fb00007c801c08021fb0028ec802a08317ab000858809003d968003e52457c00720802abb0057b880040827f4d00006080020950ba5000014805258d2c80152ab8d4400b4080061709f22c81d4080198100787480f002384c00a2ab9460000478ac98003008009eb07f758801e2ad944002a955e7800360800599008d9c801e,
  0x8006413842888096a8f3fc007408012b30053cc803c0fa934012606acf0015c0899fa10000c880300829123000298807004de68001e0270240036080701f0083d080421899e4003008003a915245480b4081330f000174810a09a3900058081cec70002a080061c03ec00500804fff001cdc807002a774002a080024b07e9c080380805f27001870810e4f873c006a0802cef09c5a080620809d9f00127c80123f1718001e42deac00be08000350800071277a4102ca0b68a401fe10ccb00074088b4db0000288084080279502174080c0080a1fb006c40804e925ed4008802b0740020080d96f0001cc80700fa5cc00080b67c400720800a6100a180801c0800089080019904cd5900749fffe0002e0800a8505aad480540806b870112bc809608701e10000908090023c10001408012411f0b88802408019db0153e080220803e77001bfc800c08008ad021fb480140b452c032a,
  0x9eb42b0000188042080486d008b74801e08016b5050c58801808011450040c8815c08097000c8080010f21286080b208001bbbd4854811c080055705df94809c0802063003fd480c6080156b03b00080ae0a69e4001608002770070c880302b6ff800a2080ea6d0029948024080184d026d5480540823cb90005f480fe080010d178c888160080004908002a11a9d49006e08059ed00071c808e4e60f000740813333000e6882140801b3709c7208008080152b004f30805e09c935100000c8008b1614c009408485090000848078080071f005bd480fc08011c50813e48110080059f00f1fc80100800029080003b1e287500540cbfdc000208001b775dd6880540820c4b0004a0804220cd5c00060801db30e7d10802a0801871000e2c801c080097122e354800c0806b59000264801e0f8370009240f01c000a080092f009c78803c080010f00e28080c0080003d1c2f00804e0dae14019a0801e3d0e75f08150114c5000f008020ff03eb10814a0800805082504803a,
  0x80201d04a6b8803e023b1c00c60807cdb0016c0808405dda8002e08631c000e08009d905ef4080409e874000aa08002870b9a7c802211f928001e08002cf00cdbc8062080399b000578800c08b76230000b0804622cb0c002a082e79500057080900802141000db0807a0804be30182cc80160805855005f7080ba0272dc00e62f7af0046e7360ac0028175b6c00122707e000b408001df0d810880cc080011908005d101b361000e080540d00e48c804808003351850ec80480800ac109fa04807008022b700207c804208000ad02184080120d0e9c0072dcff68001208b9d4000808205ab0001dc807c1a39640024080191b0012cc805049454c004608009770358c8804a174a34002e0805d670038e880200800647203a288048080ddcb0005688012080177b0009c4800452a04c00261cff60000a71feec0048d0eb7c00545e055400780800d691174448006,
  0x8002a5006c5c80580b28b400c008004270242ac807a080ca010003a0806a080018d00c99c803c08012c10d6c74800e02a658006c0850e9f0000a080180a1547d0000108012080d5130032e4804e08bcca7000050802a085026f0000bc80c61524d0007608030370025a48014080064700947c8054043f0c001c043d64003e01b1a0003a08008055384dc840417b56401c2080e7cd0068e0805e080014b00f4bc8048080051b06b2bc8006072b28003c080011998b4d08084041d78000608039cd031ee480fc08411bf000384806202e34000060811ae50007ac80c60801567006ff8802e0829bc900035480900d32b4001408271fd00007c800a082a22d0005108032025f9c00fc03cf74000a08000e30800283013c810032080015b02b04c805a0843c1b0001e8804608f9d7900002480ba0800c312bdec880300804135000948800ed1130404861d61e0015401ed98003cc4824000f8080ab5b00d3d08004,
  0x22994008208051c100459083b6080ff650004fc806a0230d000080827c9d0000e0801008039fb003780801e08147dd00060c80b00800c890a7edc802e0819585000618802a76ed5c001e4235e8005a0411fc0084080041b00e3c4803641c3700002578bf4007808017a501156c803c08038650155cc802a08042610005b080603b7910004008042b500a290801a0be9c830000048156194e7000dc08737bd0000788252080a1c3000954815c08010af2ada94800208015bb0c98c8803a030dec004802dedc00aa0804465045e808006080524b02fd64804803025c00c6c0b138005208030d100050482fa02fac00036062d9c004a08002dd0478c0801208004810e5a9c80045ddee4000e080283d0024f880468b3d340074080149f00154480786fcba4000608001c902ac88807c08901f3000030802c0803cb501abd880461a4da40098637edc000cd0d8cc0030,
  0x265140018246bdc003c07e1ec006e08004ff012da8801c5e48e0001408002594dfb4880785e8b98003a01bda40024080064106870c807408048a10006048054080012507a7ac807604a55003b40816f3700133880907a8068003209b1d4003c084351100025480365d838000360802141000c5c81ea08005810039c0822e080083f042b1c800830c454002a9c51800018d3e790011208002390333b4803c7443e40020a56554001c08122110018cc8036646710001a0801fa5001864802a277298003c08033350054b0808a30366400dc928d04006629c1d8008c08011a5000e60800c081276300122880a60803653013b2480020811557002f0880960802975002abc80180c131c00040805ced004a1c801408071870003dc8010085bb9b00006c808a58ad4800420800bc300a2cc80200802e01014d5c800c0887e8700001c809c080c911000e3c8078,
  0x480880016080d7d10001ec8024081a0ad001be4800e9eb208007e0279d4005a08075e500cb488018080016708002570c26a9009a083aa8f0000cc80860c2738020a13cbac00d20800cbb00efc082160800fb3005a2c800a08005950c5400801e08003fd008c1c802a0818365000690801889b2c0016e0710ac001e080007f08003550f3049001e087885900003c80508686fc0036707da0000a0801a931700048006052440006e08d783f000014800408000d3080010f0af7c5000e5e03c0000485e6d80050b48168003c021fe00046080051500393c80620c7ab000dc570af8001208d96c0068577bd4004c13ce9c001e0800c6d333db087860806fd301742480680806c8f00487c8006080b47700a688803c08008690034108018071b40000a21fd1400200801da50ec6e4805a08003f502a4b8800c083da0000a080df8500081c80a8047f04000e080052fa6c2e08022,
  0x8d754004e080c029000190800c0814275000d7880768dd614001e08639310000f0808a0ac860300000c807a08a77801ba09a3bc900000c82ea080199722a200800408007b5013f98801208001f702010c805c30eb4c00c4080069d0035c4806808011c30057a4800a0800cb300eaf0804208068ed0002348038401aac00960a05d000042c1a3800480801445004218801e0800f7f36188480260800eb91cd390805a08007610375ec8070902e8c001e02efe000502e13000034188fe800320800ceb00367c804c03dddc011c0804d6b0015c4810004740c02b8232eb4006843ae84006a08003c7028ef0805008eab00058464d00013e0802e7f001eb4812c080002929e1f480441a71fc00520814137000f008008080028108005a700daf1007e0c8828100000480d00800209009f8480801601840034080052900a8b4805004471c000c068e9c00302b81840096,
  0x8103cd0011fc82b6337e000278ae3d1000124ce29c001e3fbcb0002e080747b00ef1c800c0800049080006709603d00480801e0b0024e4803c0800d1f00152480062d7278003edadb6c00180800b230d5314809608a6700012080269f08930c8046080002b08000a31f7821006201c8a40048895afc001c08002a576956c806c05dc54001408017f300686c800a08000c108000fb031e01001a080008b1499ec801c5823cc004808034a507755c805a08003d7015510801819d5e0002c0800b9919ece882d00800d4f0170a880e208001fd0ab9fc8098be526c012008069a300466c82ee0800b110019a880b409d6d0001004b21000240812d0d00016880540802c0f000720804e080164506db24802a1f719000060805d41001d4c80120802a5500c480801402a4880064029d90001808003df43afa0800c1025580038022678007202102c005e078e280084a005f00002,
  0x82ee5b00028881280804c9301a19880b29b174400626e6540000408002a1005c88804408029a1003c708052a0a40c00060800f5b0fac80802a08361390005348044060f7c000c062d4400d001c6ec0032080008908007ed01b789000a0837de90001a4805494be940036267060010a080011b08002c507cdb50396080013900fe20800a0802c3901fdac801a176a6800fc0800b57011c6080460800f470edfe4803c080001f080011526ab4d006e034300000c08002bd00551880283b9628002408006bb00213080060822147000084801e0a4c2800ba2f4aa400bc1030ac0118080da9f005de4816e080019901197080ec0804c3300c9b880400987a8002408043bd000a5080201778b000820802429001f8c811001b94c01c20802acd001ca880c4020d000054080026905251880180803509011568800e0801e3d0569fc803c0adfb4004c02dd2c000e0665e000a00800493722460801a,
  0x8004a90082cc811e5e8e8800660716c4005c0800dc9001244804208002b300ecf0806402998800600800c8300382880080800fe94f5fc8803008001d30c8c08802a2aa0c4004e0494f8001e42a054000c080089f007e348010022dac002a08001070c42c0803c059448011c081577b0007708004c5f5c8002c08022a3013f308100dcd4f000ae32f10c004809f6e9100000c81be0809319004a3882080801319000e8881f8080035f67c51881d699a654009a0800101080049d0120d9003808016af0976e88010080207d0009d8800e145abc0046080a56d001110801408013f90027c880040800a81075d8080140b2f7f5000008806a0e8e6c002c08033fd006e2c804608e4a5b000060800264db9c001e0800b51365ba0800c0807361000a4880b20ad28c00c608080f50004688036080177701e96c8332590b2800480800ab50cc02880240800427004370801e08024b5048cbc80ae0a301801f0,
  0xa8b2bc02160e6c70000610000d3015e34800c080028d10818c80200818b15001cc4803408e36f500002480060800ed1258f7880c25a9e8c00225c0f10005c080049d0481e8800c01fba000160b244c00bc01dc14002e0800ab500b0a0811c080147100666880240a6f60008e080062f0bc3f482a2085106b00004080060800653004d6c804e0800e2f0051c880b8080068300d338815c1565d0001408706af0000288066080016773e64480340a43040018094adb700000c8020aa1f2c001244da00005e0801f010260f48056075ae80124080011b0179d0819e02339400080f96ac0006064dd8001e0800355be211c8028080f7cf00069c8002080038b009d5880180800eed1b76b8803c034840004e080197900e47c806c439b1c0004110e5c02480803631001354821c08b8c91000034807c080018d276bc4806008001e7187f74802c01bab401ae43ecf0006e,
  0x4dc2c001008209dd000114805a086020b0000308074080017f080030500df1901e60447140040080b14d00c36c80421eacf80018210ac80024080279b0a9560806612cf84002a048c00000e1a3d3400107631f4000617c2f8015e08fd067000014817a0818e7d00123880720800d13008b54801208005ad20710080040831e1f0000a88012080050900fd2c801a0800b150ad0e080700809d970012c0801e0796bc001e0804c0f0038b880126df14c005ad655700048084873f0001e080540800815408168801405cf5001265d55040070080071f74159480120342c000ba04ee7c005406735c00920803c0d00da80807e080038f07f9f4801c081fbe50007d4800608138110002408044578ea80010080d117000588800c08000c5016f8080660807d1b00423c80d2080d29d00057080441a9488025609f741d00000c80140800683009c7480f008f100700002c80966b27f80136,
  0x80dccf00035c802808000e3080036d0866dd00a88b017c000c080094f0cde24800e141ea800ae1af7f4006a0923f19000018803c3b9fd0005013e71000120563d4010c0800e2127108c801e0801cb7007c38804a1a9eb4003c9790ac0072d7cb1800ea33586c008e14a378003c34a70000501b9ee000100281400012089d975000024807a078938004002e7b801aa080813b003e948036080611b00256881f408038dd039b0083240807aa5000338802808017232057e8800e02b474002e224af0000208004cf28157c801608017c906024080120805d5b000dd4803e080d661002ce0812c71a17801500bf9a801300801a030307688006025d4c000c03a7dc00020800175080064d0147e1002a05789c00960800617011aa0813608005ad0760748008081373500014c80161e5cb800180cca08002a0806bff00506480500223e40318,
  0x4d85c002a0802b6d022308804ac2d28c00280864bcb00005480260800e570950f8807008102bf000228804a08123d30011d480360800c95320518800c080bd5f00013080b8081c5bf000840801e0800af312b79c8084080804b0006cc803e08028bb02fc0082d6080187f02f794816208002f9011db0805208006df0198e4807e080775d0107708108083807b0004e080c8080051500e77081da0800bfb00520c802208091450005b8809806c1e8002e08080bd00ab5480180a6944002403e9f4000e29388800460801ac91f12d48042455e9800320b8bdc003c0802033000ab4801608017b92a072081280800529007bd080b8165de00062260444001c0801609001e6c8042080022d044d608008bf0e90004e07858c02aa08019810019208030080004722d58082dc0800d0f00c768804e080a1fb0001a481d408018432448cc802a0800935043cb080140873e80078083d2290002f8800a08085a500021c80800bea03b000004800c,
  0x1249ac00e43fff740012080011919f618800c04bd4000600869de7000100805e048e4c001e08008ad01891880921d7134007c29166c0030081dc5d000384803c11d5dc00120933d510000308038612b8001480823b15000b1081aa04533c03fc080038b0829d480e60801c190718a880160800bf50053ac801409badc004008006f107ec24802608f014300005880341287f00024080002b08000df17d3d9003608020ff0010ec8056080115f0752b08018080dac9000440801eb8cf640006a5a078002a4077f4012c07a9d40010,
]

theorem S0 : RSFrame.seg 52999760000000 52999760997350 0x410400000110500114000114100000414410014410104104000000110414410414514504514414514504514514410514514514514504104555454515555554515545515554114555555515555554555554514515514515550514554154555555514555555555554515555155555555515555555555555555555455555555555555555555555415555555555554555555555554515555551554555555555555554555555555555555555555555455555555555555555555555551555555555555555555555555551555555555555555555515555555555555554555551555555555555555555555555555555555515555551555555455455555555555555515555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999759991808 0x0 D0 8018 = true := by decide +kernel

theorem F : RSFrame.finOK 52999760000000 52999761000000 52999760997350 0x410400000110500114000114100000414410014410104104000000110414410414514504514414514504514514410514514514514504104555454515555554515545515554114555555515555554555554514515514515550514554154555555514555555555554515555155555555515555555555555555555455555555555555555555555415555555555554555555555554515555551554555555555555554555555555555555555555555455555555555555555555555551555555555555555555555555551555555555555555555515555555555555554555551555555555555555555555555555555555515555551555555455455555555555555515555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999760 * 1000000 ≤ n → n < 52999761 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999760000000 52999759991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999760 <= b) (hhi : b < 52999761) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999760 52999761 RSData.cov b hb hlo hhi
