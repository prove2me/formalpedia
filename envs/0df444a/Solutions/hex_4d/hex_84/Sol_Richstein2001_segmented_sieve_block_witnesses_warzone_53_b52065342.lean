-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065342
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:40.964818+00:00
-- url     : https://prove2.me/submissions/3437eaa6-dc3e-4fef-b6a5-a07a88cd072c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065342. Every even n in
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
  0xd41ed0034a28b92c01ae082501b000120812e1f3804006a0803bc3001b30813a080115918976c800408000ad01bd44800c0880f230000b48012053178002c07f9a0001627d14c002c33649c00041774bc00383e3a340018080922100e6e480127bc55000162971bc01160ae26800e80802b550068b8812e235f1c046034d5d40072214038007e89bbfc00560801ecb046b40803c0ff2a800be4f5f24002a0227e8005008f6c80012080213500385480760800923927f78817408000a701e5a0800c0800f530029e88014089c913000020801c01a92800022a0d5400420800097018f208042081881b000ea4802404c8c400be0803ae100b478802c1148c0001014a1e0006c02f9e800500816cf3000538806408010693671a08020084bf610000a0800a94767c0002080049301a43880a6c469ec15a2,
  0x80001f080002b0b220140360801d8700b8d4804e1fdbf8003c3f7380000208050030004fc8024a0fd5c00040e20ec00143348a4000a0800161080017b0d63b100780801f9d04d1008026423e6c00d83be14400e81daeac002a09612000c808205b5000590804e08f0e87000014802208025cd0316b080240e5f38002c08113000b41600d802440901e002de080f35f0002d4820a08046c900055080a00467d0000c19ace8008c9fbba00010857b80006650bc5c00aa0800977029720802808092bf005370809e06fbb400223cc33000443644a800ea0802327006d1c800a0804a57000ba0803c080b449002cb880ea3a158c002c3663f4000c46bcec000a188d300068402f800048039e9000280818b570001e080080803e6500dab0801e08001a30091948046080a49300a4b880680aee00100000880b2083d4b700029481c2,
  0x8051a3007d8c80d2147328024c01f430001008004691fa0d0800602ea0400140bfcd4003a19c3f8000c08033eb007e90808008002ab023cb0810e4e7a9c01140800f95615d94802e02841000180800c410039c080360c1cd4001e12a248000616133400540e4e4c00140824b0f0005a480f45610cc013e0802d650072d880fe01b73401ccc0f4ec015e049448018c063a100052060b4c001a0800c950051288004a1b95000480ccf00002471ba88004a0800e4b2b15948006049fe800ee08001b103d0bc8002169c48001648c8c40044080134f08a5d48034068bbc005608005150af01080420241c4001c0800a7f16257c807e0801511003f78812c080e02d006d208320053ea000040800b1b112e18804e08005ad022ac480a201b798000808000e506e34881febdc52c02a67594600070,
  0x61c280001e5dc6d4002a13c810012608018ad00223c815008b177f00008c802208185ff0009c0801a080014b027ed480642b3fa4016a061d300486080a175004c048034080c103004b8483326cf958000c4000002b3b5f8c01cadf868000c084f00f000030800244486c001e4b683000724d3f740028187404000c0800883018b64800c101e5c0030080018d0783848126080001fa421a080240e9e0800842a02d00038095d36d000020800608024d9008e5480820800d4f0536d080140830299000058801c0811545000330800c02260800420304bc0044a6d2340016080003d080004905bc21003c080178d08761880ea0802239008f1c808c36c7dc00d6080006703069082c00834efd00007081c20800607003e2c80600425ec0004098ac2b00000c804e1181b80048542fe8001a080676f00974c8022082e72300006080423f36240014540e9c0084,
  0x801b5900a0a4802002c42c00040dde2c01d608002f50206388006097154014a2369a800040800265005ca080a20802ba3009d448044b69a14009a0838a1f000120803008afc0002a08014450ac46480480800b1b07c32c80a40a4f8c002e0a972800540e499000fe0802f6f000664801211deb0003a0800e4b019a1c800c4bab54001e08003fb0071e88002080652f01cc24800a0801cf306627080c602d3fc040a034bb0003c08002a108003a900a13901c0080016f00a21880620802f2701410480460800c6d00241880120d18d4004208000fb080010d02e981005608003d103f28c80b2080062f053370800c080193103874880906070c80006080004708001bb03ee2d005c060aac003c080adc300079c806407248c00243072240098090ca400462bed500066080cc1d00018c80448ddf9c006c0751f40016080010f2e399880020c96ac01023afb1000a8,
  0x306a0c00060801541032930800a01b2dc00380789a4006c45febc019c0216fc00d85e3a94033608564b300012080f60800593012b94804208003f52ee1b08068111da0000a01a94c002a61f878000c209b20003208033730112548030080032b028eec806c080cb1700695c80426f6b00006c0807a9b001d0881780f95e80020080015113e368803c0805e2b0147808022080089b122ebc803808005cb0035848064080de7d00012c8194126b5c0312064ac801c005f838000c0800043385c208090042f0000601ebf400020080004f08000610af601002a0806b05001e04802408afd401180800bc300486c8180080116f048e64802c08006bb0ba04c808e07d6400018080124702853080080802ee7000880803001f5e0007006f240001a0800b9904f7ec800408013d9060d44803208001b700a6a0808419d648043e14c6fc00480800233701f2c8028,
  0x81a81b000110800a0800d2d001ddc804415f83c004e0800445005b1880d089494800f008021f5032628810a3d849c00120801ec1015e60801e080c221000484803a21255000180f91800090cef46000e682ea54000a971280000e08026ef003c5c816608000f1055cf8807a0839f1300004c820403c4b4005ab093c80084081b9b900032080160c0c3c003077abdc005008000d3da6114801e19b51800760331d40084080023945522c805408002a500ac748056080010d0153108076086d555000024804a080016701c1f0816601be7c020c03103c0042d8b0080004083f7a9000240812008000f15c5b00800658a06400a4032bfc000c08001fd080042d0079e501ae0e773800c8a7580800f40800f0d08a540811a0800ad91f7dcc80da0805dd7018ea8802a08029f30020e4807c0207b400080800e2100425c80280800191023b74805a226ff8006e,
  0x2eab800e00800a7f010598800610cf0c0034080085100212480f264234002b008067e500552080200800757d675a0803a081d8eb000bdc802408023ad003564800e15e3d800a64a60ac0024080261505f25c801e0803a2b0140e880060801e6d00099c804e0848a33000150800e0800da3007e8c804c05211c001a25ec680088080265902c17880c8080018dc83458800a08058030025bc80260806d0f0116d88196051ccc019a5cf2180030083363b00074880ca0804bad00216c802c080014b3165d4800c985684009a06de90001208006c50078fc809c0803659002b74800e08810130000688346080a75900407481b008002c58e22c480060800119062d00803e080003508000e506dbdd0016080240b0086e88060080062b005688800231568c00180800b9ba16d2c800a0f1dd0001a02461c001c08077f900d524805c080051b01a57c801c0803ebd000aa4814c1433cc005a081fb7d0003e880dc08000ad02571081d0,
  0x8014b7001774802a0800f5b002288802aa883fc00420238f000040979980060105318004801c098006c01cf800018056c10000604c14c00de052008000211a884002a274eb0007cba64f800c828f58800d8670c48001e08095e90012ec80580801021005c64810a0800199084da880a25d1664016208011c300e2d080120800277024ac4838e0802c2f0006308188066ca0002808000b5018390801a0c989c00186a5adc007e08003711c151080640800043080009d2e7689000201fec400701bc324001e654a08006c28b3f0001a084cc2700028c80040828adb0004a48012063510003208002930613dc802ad7b9d80034080011900dd10817c4cd6180022c2d23401040800fd951d08482d008036e300742480167c4520007808002571ddb70802a08010c9003d14805a366ee80062089d640046,
  0xfcf9c003c3fd1c40006080001d08001df30000100389a7170005808000a7038fa0804408004fd00dc78804001ebe8006009aa8800083fb528000a08177c7000f6c8042081fa2d000750801408b3f5f000098801808315c7000838802e0809f950003cc80260d2ad0001208019ed172b2c8012080197900090880240800d0f008ce0800a2befb40032971df80010080092f010ba8800e082aef300019c807e0801a3f039a3080f408011391a49a8839e3d834400ac0800199010704808c02fb24030a0800943018a3880b6080e62100128c8024081219f0000d4803c8ec97c0034080008301b4a480500805aa10010cc8066051a4800120d4fe4005a06fef000120802b3d009d3c80160800119080015d01cb61001218ae9c0036080031325a130803c59ce08004e080532301ac3480180351b4001e08000890e8fb08038080004708004cf08c96102440802159130d5885ac08003df1b900080740800b2d008248801e,
  0x5c847000140f00880010633288001407b7a0002a08a7940172080c9af000e288204080011b4d9ca080180e56b00050182c50000c0801145030a78807e080307901679c80e804547400e42800003697544803c08315410005648036147000010a035764003605338000040dba9800e606ed640090080010d0621f4804ed6993006a62bdde400060804a5d0204d8804208007c900354c8006b0cb38000e08001c968e27c8012080b2bd000238801215566c006608021b5003a58801e47e4b400301b92fc001e0805d6d021200805e080098f035c34808c03a18c0064080002f080067f0907ed0078080017f08001df04baed000808022b7005824800c8bfb2c005e0800af30ccd50803638e76401740820dbf00033c8044080013308001a301e45507cc08006fd05b88480202a86cc001e028d200018065e900018083a9ab00004080040804b6500fdf8805a,
  0xaf4dc005ca5eac400220800493026a608050080002508000bf09530100102f0b20006c0d51080186080690b00fe9485be0b14800024080064d005e68801808026b3002bf88006080963d001074807809050400128dd81800ce0995adf00001c802ed06590004402cb5800160cba3c00083027ec004e0802395003d908012080023b008374c02a3121a800780803d9d048d288048080296902cd28806408001df080025f0242d100969aedd401520352000022258cb40068672cd400180b20cc0042476a6800a210d27c004e0805f47005e7881ba08175db0008ac802a080036d0f47108008077d8000042e1388002c083528b0003e0806a08b2e01000024808c24e96c000402831400aa08001df0afad8803c08256b70008e08010080078d83f640808c397d9801f80d4cf8007003bcb802241b059000fc4978e80004,
  0x80015d039390804808030d705fca080140769b80006080a9d9001f04803408002810a28ac803008046b10029f4801e1138980026474934001e0bfc60000c0801949003b38800c08091c900c0108012080024100bfa48034080035f6c89f480c008096ef0001bc80a8130374017c080075719b074822e0800a7f010180825c1cd868013a080328d002174822822b8fc004e6173380036c0dea4002a08018fd03d37880100319980048080098f87c1f8802a0804f0700cfcc802461fb8400bcb01d84000a096f90002408005ab006138801808cb3ab000048802a0ef7cc00962e16e800c20801e6d10213c81d20800301793fb082280b21a00050303740008208008dd01a9348134078f8c01360de738005c080023b008fb080fc03c09800540801fe101aed0800c080017502d2a8801608000e9080018d01cddd00740800e2700118c80240801c3d00155c802214d438001e,
  0x801a87004bb480720800557012d088018080177700d69880380800151080026b0260c900283638b8006e0883ee500014c808808038cf0007bc80440708c401bc080443f0360d485d0080609d000d34807212e8a801a8081c8a70008b880180802507007908800c08019790311d080549379c80014a0b1a0002408007e1d89878805432ec7000240800d4f42378880060c5f6c0034256464003808008410087f480280800bfb0117b480063d2a380096bf6fc4001439309400040800119022e6c80180800727002a3c8030080059910b0e480900428f4006001f4640026871150002290d05c00f808000a701903c80f40808d2300ae54829a022ec0056c03d9e8007008000e301a74880180217f8000e08003297b3cdc8018a4004400d23b49c800240800e6b031d208010031800001a080033708003d1005e9d00464f77c0002a080574d01dacc801a16eb480004,
  0x845e2300018c8192377b380474783d5001b20837e8b00010c80240800a996c79fc800a08012cd00f3f080860222bc002404dc5400101872fc001e080067f0030c0801e49a4e4006c0801a51000ad4801a0a2b24b000008801008009d904e8b88018080028100ea188030080077965b338803208320e700019c800a3e64f0003e0d643c001008000b50800241073f8d0050082c03900006480460a1298005c08004a3003710802a08002a5061b0482160801ab9002bd080a25298ec0480084528d00003481ce5dd4b0010208049690007dc801c1e01a40012080098900c8d0800e9c419c001c08002a100af8c801208008dd006f78800c078f0000a2080a561007e6c807a664958001c080049d0044d08030295d10002a8476d4001e080178d003720803c080146f227148801a44e5a400460800f2903b5088078080079f0870a880740211d000a0080b051000b708038080013d33fc20800a,
  0x83d949000144812e0800bcb0086e0800a157794009008148c300086480860801bef00b6e0809c0830077000088801e025e4c000c0813e370032b4801c0805c7500027c801e08273c70001208024080020b053f888062031414013c080006708002390f84cd002a104b6800084b5068001008050800120801475006f248008080146f1bb8cc80340803e630078cc80f80800f47002c9c800a0354a803680801de100fbf8817e080066500651c80ba0811eab00034880ae847a640302080d56500027880c40800397013650805408225770006d8806e0ccf5d90000048030188a4c00060807f870006a0804812e5300052080129700f9e48002080191b122468804203f8a400340801f850a4094803208006d9029db8800c085040001c0801877001cc8801e626cdc006c2b616400a82578140050080079d0127cc8016080048b00bec880500800119167c68801c08018b9000a808074119048009a080d069003a2c8054,
  0x8ae49100002880180c0218005e080029306a29c801e089fb590000c08006080033d01905c806c0802b270008dc8006956490000c080121d0017e8806c080098f6460208068080fe95000f70812a60f2ac0086080d6e10016708030ca80d0001008006233205b0803e08008a500887c805208005bfc6e31080380939ab9000020801008001f3041700801a28247c009414bf8c0002080092f0037a083b85767b000ec021508013c02d660027008011810027008002080028700e86c803c0823c5900105480180af594001c085854f000054805a024d0800928bd87c00543c40cc002a08001250150f8810e08000970257fc805e0801ec102601080140800745003bf8801808000ad181dc8801c033ae0001e080775f00029480fc4f044c003c080067f011fdc8134024dc40084080122b42f8fc807e080022d14a9c8801608b93c900003c8020080362300473c81360800905014df0833208007eb293ca480e8,
  0x80615500075c809211ea3000dc032748005a09a31400c20805b2b00dae0808e0872c3d00015c804ac0d850001601c23c00aa080010f00f9b08072ab2b040036048fa0000c080161500bb58800a0e88b4005c080007102260c801c080317f0459fc803e0805c330026f8800a08308f300027c804445ebc40072026a5807200b16f2b0000088028aa2cc800060d3cbc00cc08002a5032de480cc081f7d500018c803cceb58400203301c4000a080281f0215108060080001d261150804a29533c001c27afa400300d11b4001408000b5080010d01d2f5002a0804dfb00a0e88028080637f0019988062081bddf0002bc800c133754002a6d7e88002e0802c0f0050dc804831d04c00060800d550b079080243868f8000815f3f8003008005ad0047688192032b3c00480805d470026748100080020b148ee483e608004631afc088144080038b0093b081d4,
  0x8001cd04bd4480240d87d40002036f80002408307d5000158800a79e684000201a720003622a8c4003a08000ad0152408044081165100390881360803c11000dd4808a08000e5092e68801a2bb87400060800f29006ab88004222c9000bc08051d3004b8880a6030bf4005608070ed006080803a0e9bbc016e025b90002008076b7003d90801802b1c0017808000b3024bd08018096c6002420c455b30000048102da28e801fe06043c00ac5830bc000608000ef00f3d8800c0802b8d0c22e0801408052a5003958802a0812247003554807e08573e300009880be309cb4002a059e98002634d8dc002e08050fb000d50800e0805a77000f44805e441228003008004270307c881e8b05e5800420800e5956891c8022415c2001440803b21032d188066080052f004ddc8006080008306f180819e0802dc7000d1480242c7f5400440800edb003c4c8040,
  0x8059f500028c80c00801c810061e48018b917f4002e02f2b0000226cfcc002a0801fa50f8558800a0810bb300156c801a080e1ef0025d08016080341b03b64c803008002a563b6f4803c01bc9c0026080243d106c408138080049d1a83d0803a080422f02a90c80d40800b5700150481f2039a7003941fc12801be080507700049c807201e4a80022b8fb6c0056027e68002808092410012788006114d74000c0800f9505dc84806c08222d700030c801241d3d8000608263330003b480420801c2d115c3880e0080018500e0f8804e08002ab00891480460892e33000090802451d848001a080277300073c807e48b04800703f037800500807a1b003518821c19bc4000e80803067000bd08012c71e2c0030084ef8b00003c804e080586d0180308084080033b6afe78804e080116300702c803ec98330000408006fb1a73d884c808000670872b880c8080ef6b0004788100080cee7001ed8801e,
  0x1ced8003c081d7a10000908066081d2cf000084801801ee940060506cdc003804c52c004608085f9000348802a08010854ad44480020801a7d018f808028319290002c0826293000688801690d40400187a3934000e0803bff0088a080360803bd10555ec8006085227300008880244c4ba000220ac2b40162080014b080045d016ed904700814953000c6880107eaae800720712d40018049f2c00b0745f6c006608050930114b880047f61d000060803ec30191048020080221b01020480520803fd3000de0801e080003d0800059074a0d002c243e540024021c4c001c08037a3000b4c809e080042507e770800c061e980030395198000a0801d3f1b20c48026080166901d3d880240801087110570810208000c1080010d0605fd012c0800067b7d754803ad21c2000b6b6be1403e8080156501611c80420807a9f00066080600800a31ac15e0801a0de134003409a190500000c8164,
  0x8001cd03e92c81a2080008304620081a0046240001e4952d4000412042c005c08a584005247ad200038080433700c050802a0802f290113b4805a093f580082080050b0063248174080496d03a194826c08357d900007480d00300fc006c080010108005fb01641d001e0808353005010803c08157c10002b88068060ff8003008039230111e8804e0894cfd00004c80340855a9500003c8044081a20d00066482801a46e401be080045d00748080300813369001ee080480431f0001c080887b00022880420802e1f091f2c800211aad0002801e780006c08002650eb338800c03fb10002a0800a57001cec802608004fd577e70806638b2ac0006080ebfd0007788004168990000808000c7094c0080040801c8b001398808a0802d9d00081c81b60805f09000258840821f378001e08012374406f480261d4f2000120824f85000f4c801e08022f7001a8080fc07f198021c08041350081108124,
  0xfa9700322080058103369c80ae080fda9000ed0800e03e27c003008000e308002c501174d003002d56c000c0819df300042480460800233006db0802008020c3000c50804e0804e19000a648096139f48030c0b0f90029e080085903c12c805407fee4001e151ef0003008019b1005070801a12233c00180807ded001dcc802863de9c00480248dc007405169401d408e428900004c8028213d44002c0826b750000f4803408057e50013d480122db71800020803b9b014a2c801808b873500001c80466d975800a4080047f05a6a0821a0800a3100f7448080afaf0c016e33127000b248d7c4013402911c02aa080fdeb004230801a43648c004c080047f31f5e4804208001bb01e960800e082e1db000764803a0a7190001ea4ebe4001e0807bfd00d1e880240808aa3002f708014081181f0002388046187d1c0182184358013c0801a210376e0806e,
  0x800d8b326974800408005e7089664800e386ab0003408020fb154a88802403b2e0001218be4400e0080085907106c8064093d53300000c802414e2e4045608065e3005880805c1a1f58004808004eb03c008801c0800a813c1e00803c08022bd01d3588518316eb8003606e83c007008035a10007bc80022125e80010086fb8004208984400060800071080015b274db9000c080013302cf40801e080095903a0a480120801d71001fe0805c05a6280006082088d000494800c08c0263000014802aa0d9b0001e3c2dbc0030bc1bb400d008035ef02f4e484d4080df33000c24804a08001b78f6a68801e0800b9b81361c80220801c4b0008288006080b0b1008a9c801a08a928002808000f1127ae880546c5280002c080213500d808803c0800a31055cf08030080022d08007bb0070d1009008001511b5470801e4d29940088070b0c0014961fcc0022019c68003005cdd80014,
  0x8131570000d0811eb3a00c00620427f0006a08058c7000d448006082315f0000908032030a9404a474563c010c0800f2900d854806e08000d30119908046080001d08002691cf41d002605ae980010082603b0008888092417634007052a25c0024053db4004208002a100d9c880245760c0003208011631b61c480040316d4000808019990299bc8058473b8c00300fed84005c081c9e700008c803614d1f00024201a480034bb30e001e85f5a50002a08013810e2c4c802e0804d2f018120801e080bb1f000714804a0800c070097f0806c08016250076e882580800bb7002c388246b756bc008a080800b003d18801608052c3003dbc805a080110b10b078805c03d070001002193000366d7904008026722400161b12a8007203caa400500800151034114801007b7a40030d27644002a08208d9000240806008bb000086,
  0x80019108001b7022f9d026ad65530000402728803e6080026b007d3c800a065388003c080001708000ad78f8710048080359b011280807e0800b93181764800e04fbe8002e080307900144c800e103810002a08112eb00250c80285f12dc000814bc6c00160804e95000b1080b422ea3800b0136e380076081add70006b48014080077902ef0c80460383580032080a05b00cd7c802208009f71ea200806c08cc5800c20825a2f000844801c2a2b7400069f49e000ea1dd534003007a9f4016a223168033c0803eff000fa0820a2b43d4023208000bf08001911915c900060808eaf0007448008080491f038314800a08165e50000a8806602e2fc00020dc808000a0800e090dc20c8042080210d1057b080cc0803f5900b6b8800805a938001eb52ebc00340800d850025a480f20807bc70017608096186434009c08000e308001a50819350046080565f00627080c008072a30005d080b0,
  0x8008a5a49020801c0ec7a8003208b9cdb000034801e392528001e08520510001348046080016708003730266410036080017b29da5c816408038e3004a5c80e208004fdb51658823408a1d05000060804a08009e3003d24801eac6db000420606a4006058a8b4004c0801d3500684c808c0800de500670c807805d64c0018080785900140c80120801b2f020138800a0808a41000b1c801477fdec009cc76b1c00b8703d7c01a424908400080800935002cec80220801591003828800858eb38008206ef7c014c0802e97001bd4800a2a7cf8000e080055d033844804608017f31dde10803e086191b000104803a27f30000960800b3f18df5c8002195af0005408002ab7d97e880120800923063304801c0804a230005dc804a2e9628006c04e4a001ec0801f9d144368811402a62000482be9b0001008197bd000750802a0a896c005001f00400121227b8002a,
  0x8002cf249a9880180817891001d28804e08179e10000b48084083acbd0000cc8030080b791009e34800e120b18005405fed000ac0806647000438815e1da77c00c0082cfd100013c802e0442e000200802527000be0804608005db00911481880ef82401060800fb3009f4880180800aed09244880380cbac80040105b28001e84c51c050a12109800500826fb9000e18802408ef60004608000e508005270201cd00380e360c00700a7372100000c805c0f0754003a08000bf04b2e8800269b13400c63bf13800420801aab00794c8034a87f8c00a808018e500185480020956731000028800c080118d3ad510802e0801d95017ba4802c5a950c007008004b1073494803283e80800eec34e3c01b6080062f027c90820a3b7ce4032a1c43e8002607f6fc00300806b890036bc80520822937000ac8802c080629f00232080180528d0002a08000590809e4801e,
  0x28df00154233ec800560826b6d0009d480825951e8044001a8180012080091d470a2c801608000b30800175019cc9000c1b1f50000808093d70022a08028080009708001f70296110060080180700ea30803606351c00060800905103248801410a470002401c528007e26d194004e315c50000a03342c00425e3d88004a082ad40022080016108001bb027ea1002408001b7c865c882540800a7b0a2e508036060a4c003408032cf000dd480842c063400c61b38e8006c0a2c30005004fe5001b408000a3036ac883d4080007f0800089210101004c0800649cf811880440871f3f000020801e05c4d40070080298301f89c800808002c5080048b013fb500345df69c0014080006b08002a50b58ed001856122c001c0800239033f3c80240c9744000e0800dff004888806a0cef1c00480800d210ad91c80aa0804ec1000aa083243c13e8013e08008cb00ba34802408008590ac4248046,
  0x82238b000238803c6667100036080075707894480d018081c000208016d30c5500801208097eb004f24813612c4b0005a08000e9080015d0113dd00440801c550039ac8042179c90004e8307040012080e9030038908094031638002008005b300a7f8800405718000144bd238002218a92c00780821bad00062480d40227cc016808060bf0030d48304080085300813c80240800ed500107480240f9f84007e2ca4980036080707500609c8326080014b080036d01c8e100b20800cb90ac824802a080006b08000890263b900860375ac00126a8c98003a0807705000a1480260800dc711b028804c4dc520000e1cca24001802a1dc00ba30a1e0000c0800397004628802808029ab0072d880020803341044ecc804e0808981003e08802208016cf001aac819812e85c00483d140c015004d4cc00625e0630000a0806f3d0002ac80aa0a7c2ad0000088034080fb7d000d2080f8,
  0x800e210057a8842248e30c01d2080033500b43080bcce75d800300800665011f08801e0800f07006ff480520800bdd002268808a08004c100468c8002028ba00034c3d0680036081692d00093c803c26baf4000604e6a8001a11b4e4006408000efabd164802a08024670038288014080af6d001af08030080296900113080843d66a800880800a7500541881e64188fc01b2081d03b0007e88066019a14012c67431400a20af9c000880804ce700225080ce02808400f6080226700bc98808a951f1c00880800139080066501173d001408031ed0059fc808208140750001388012081b5e7000594818c08008f919335c802c086ad4001c08084ef00dfd4803262757800460f0a8c000c080263f000d14805a08003fd00cb10803e8a0f74001c0801ec70b70cc815e080946700086080c408000a372ab48828e25974c005c08080e700f82c826808015831c794c80b43d97940062,
  0x83c1c000c85cfa4001a0800e9b02843880340800ed12a23a081e0080020b172f208026080063d48abac801e08065c50002a8803c08172b7000320801c097d7f300001880502e6898002a036c2c003a08001fd080029300a2c1001806849000240500e8006e080ea89001124810008b81ad00002481162129c000300c29200004029628003802d2f80030ab4868027a08071590004bc8002080258d0010f08112058fec00982dd12400c00801475006d7c81d80802eeb003f24801208002872d0ee88014080319f000ac080ca46c35c009c79dfc400b4081643f0015cc817c080040787bf2c801c4e18fc002a0d6b780014080d50b0006e080c04572a0006008026cb0010a0801e04619c0052b6d3c00012080cbc30008c4800606bd90008c09665800e20bbb0c018e0b8928004c0800d2100138080e6a1540c000a4353600024,
  0x81b7bb0000cc8008787aa400062f67400024220e8800302a29d80024943f3000487cdbc00012080b6b10004548078175f64007005f7e40008080078b005b248034080015d01181480c008006f71ad95483000375b402dc2934e4003c08159c100186c805008019b10028cc80060803ad50021c880060974b6f00002c80288c748c005008898970000ec800602daf0016c080329f0442f880b0b3ee08000cc526600024080fde500254880245870b000062c6924012c083f00d00044c814827654c0038069db4001208000650365f8807e0807883001474804609ae000006173f1c00060b2ea8005a08002570322bc803e080195b0059f8800612f40c00e80808ad100c864808c07dec400220800283054780803c02ebd8026c080a577001210839408003fd0a05788002080202d02974480249cf884008e080006d0668a08066,
  0xd65b1c0008081b47500008c803609ab993000010801e7105f400062ef0b8006c0810d3f0002f0800c08001c9080026505f399000c708ee0004e09d572f000014800c5323940048103144009603431003a808017f300f0a0801c08014e70bf4188014080033b019cc0803c04b458001808008590033e88042088819500002c802805093400720801d6300f360805608005b300b90c80fc09466c30000148126080134f0026308018080e6530001c080340582780030081b0dd0003d8800e080102100719c801615aa1000f8080dabd0005c0807044316001582cc2900004053b0800440809f05000820807008025bd00a440804e2203bc0002080763d0040a080100c438000b49675d8015609c14401560801051005ac0803e30e414025c03a44c01da08195e9001278811a099d09b00000c8018aa0d540050080122b43a2b480900809af7001084800cbe02c400a0,
  0x80a81d00b5dc821608554ef0002d8805408001f77d8190817201f59c00320804643031c78801c09b73000141a72c8002a47c404001c08001e766f6fc800817e45c00040800377005f34802a080050b00f63080360b5c14006039a80c00bc08001eb09917c8030080020b08002cf00ddcd001e080229d0338b080340f16380038088621b0000f8806408028f7065010802c026678009c080c46f000e2080a2082b6df0004248144ac26f4002208003472d4e30800208004c11385448058080039700428480960803ca7008df080a208002776fabe48048080010701760485160803d3f002e50801208041bf000f84803e0800ce300349080220800d210feff480421358b800120800a7b00392480840800989ab293481220802af100087880065c6e1c007041a23400140b3bc4001e08047e1023cc880600800a611217a880b40812d25001a2080160800c5b28e09c814a0818d9d0014a08018080008908003df07317100c80802f4d026420803a,
  0x242c74001e0811fb3000c8880cc083856f0006d080948efd2800d408001cd08001cf009321001608001750e1cfc817c080aed1004b4c80900813fbd002b3c8022026fb800a80ca0f800080a7e111000008800601d2240010080bb43000834804a019d1801181272d8020c080365300655080ba023a2c0082080044901abc880ce041cbc000a081735f000438802c0801f4b1011b080be091bcd500002480320800241952a50803a080f34100018c821008000490800071054ead011a04beb801b637602c002608061cd00c01080360809fc70019cc801e08006fd002a38802a08000171ae544803a180000d8927a0c050034780012408081050141a880720809fdf003894819e11f718006e05dcec002408635d100005c802e0c5f88003608007d30e5764812208158c3000c288090080044307ef888006080222500aad4800c080cee7004d44802a268cd000101a81d0001a080973300eda48046080127d01c95081d6,
  0x125bb000f0080005905799080540809e2300094880260823c9500032c804608001bb013ef080840800a7b77785880422c98a400e008015830a2884801c5c3184002408086f50029c4804a0800611008650802e08308a10007d4800c081b16700029480a2029058000684789c003608008f901db20803e153dfc00fa080091d002130800803586000647b4cf8014c0fd3c0001008000a7297de080840808a230017b88014080da8d0016f0801608008bf064b24803208005bf040820803666d2dc0042072fd0000408071d100046880200381f8005808053f50002b880c01aa5b801b008003b902fd4880aa1e7a0c000608007eb02ee58801808099cb00086880827ce9cc004208000b301710083980800493941d7080640801ebb000738804208044bf0176dc807806083400ea0800b51008dc080840800d550432d88068048998005a7e70240006080263501ec58800a0818f050009248008,
  0x10000a703f24084a4080006b924c18c00c4028a0006208143470014e4802e928d40002c081244b002ee8808a0920a40030080214f001f84805a16844000187e2770001e043ce4001e100678000c0833a5700038080d6590d9c000e0d4758004c100e60003c0ced78003c031b90000c0e49a8011a299274003808024fb01193c8046100003b44f5f8801808001cf06e5f8805026d1d800e4026b10001c08001eb065ad8804a080fa7b0018dc804c0801b0502ff6480020745b800125ab224002e17302800c209819404083baac400f0812734000c01bcd4007e0800d8706d520805401ffa8001e08038c500179c806c019ec4005208011d1002e80804e08116c3000a8c803009927c0072081412b000360804808086390003f081440804de10013f8802a080011b11aa44805c11e2dc005a718e98001c,
  0x80032b00acd080b408045f7001bf8835a2aa61c0016080006102aa088018072c780026602e8402380231cc002a9c3be8002608019450935bc800c0340c4002a080838f0001d0800a08391c10002f4803615e430003608017bf001ecc80029ebb2000280533d000140800df304b6e8804608006bb13edd48018080ee4f002244810808009a300a8cc813e2527e0035408001b700dc98823c08000590b39008036080036d00b8848028c727ec000208003b300a640805808002a14e0630802c0e7a7800b21de7dc006e081eb7500192881800800e7d00f4b8811e08003371a2d7c800e365c6000823bcdb4001808bd3af000084804843560c005401d58c001a29d100001e06cb9c00121fab6000360806887013424801e0803c89000c6880ee082bbc7000384806c53ca84001e941748001e080326f006ec48002080043f004cb882d40801105001aa080f0,
  0x90e17c018c08001611e7dfc81c20f5d28014a08059b300ad3c80a00801607006a1480a80804d81000b1c8056858cf8001008000e308001f30188290008080052f00527880100805a6700031880f00801bf7001b18805c080044f3f034080f00800647003020801235469400160800827cf47708030080028306639080240800a8b004428801207a8d400123f89a000120800713006534805a0840d950001c880a4080030173d68082280346d003240801df90b4fb8804c080181d00bcd0804e1d5f44009c080030501e75c801409c53c0016137b0800d208003a101278c80140806f1700024480300ab8840004ba25ec000608000c105efc8802a081012700021c8008171454004608007cd5b2108800c0c6a2000900854e99000240809c08001cf16753880140803a79004060804008093ef0010208014080535d0002c8800410012df004050801808005cf080067f00318100849fb1d800c2044e64029e52d50800d4,
  0x70d340104084de4001c0804e91004f74805a5146e000300903c000b0031de00010025bc0000e080445304aa7c80880801b25008034802a08004070057c080488c52f0004a08022ed0033d480460803daf000510860608004813f348c801e6fb058000810a818004c0800503480a208008955990003c50277800300802dc5000b68802208114490013bc8024083e15300003c802c0802d4900185c80061b6368007608005ab081324803e0240e0000c0458c8001244d784003008008c3002d4c80240801ff300115c801c08000a302b0ec81a43e2a7c01aa08041e703c198802c08002590e0ad0801e0800f671646ec80881f365c00143c388c0018080ac7f0004348024a94314005a0801d9f036df080360801b2300496c80340968737000024801808069f70047648074080280703a99c800408033cb05937c803e0800e6b00154080280801223004830803608c7840338,
  0x80064d2119f480883c42840012080217d05a2b880320868a1700003480d8052394000c080056502c204809a0801a7d109158800e05590c00ea0805abb0008a8807e081aaf70000948066080022306c6b080f40286380074096c80003a08006b94ee73c80560801091000ee0803c080069d9f26c8800615c14c00180808eab001ccc804c0801093000d5c8030021bf4003e08026690bc048802a6455ec01720800fef19a1008204080703900280880680ae1d0100000882fe76539c015e4429d0000c08267e3000118801208008bd9852dc8022080467b001170809630252c0030080004305be3c809e08a05800100729d8007e08c54e900003c802cab874c003617b4f8009c01b790000601c6240064595b3c003c08062ad01a96480180802ba9000e1c803008abd99000024800c08011d7011784800e080bdd1001d008042080042501027480540892d4300001c80660811a730003e881ba,
  0x72268000a080008308001d309b94d003e0231580060080caed009248836c0812c53002b40800608003b303541c8046305e080002619fb4003a080025f0c5490806608005110c3324806c080001d08000ad196fa5001401f9b4000403a3bc00541d25b402002d349403280803833000444801e4dce68005c91d39000400800b8d0036f0800e045f7c001008018ad00267c8008080bd17007984805808046cf03cbf4802a2b9fe00390080022308004cf0181810042045984000e0803059008da08024080679100b42880965a0c1c006c81010c001e0800805004ce8804c3bfac0000e080044929992c8088376f8c006267db90001c031b7802c6083d7050000dc8058080069d002394808c01c58c008208001eb027cc0802a41fba4000e49d8700468081dcf3000100801c095448006c080041b0057f0800c1470a8001e180024006e081d86f0001408012,
  0x80098f1d0730802604d254001e31d678004e080d3870001cc801e091e1000526682ec000687f6c000c00805b0f008340804a080109d01de6c80960800d1314c4808028080c07f0001b0806e08121a500029c8252022450002a080648d00148c8028124bfc007208066610003a88024080258d01de2080a8080cb35001d7080ce08100e1000b6c841a0805e2101afc0818007cfc0006a08004a900a04480120809d5b00508880240802173068b8080060784d400180801c4b0032c4806e86688800424c963c00108dae3c005040121c004042ee8c004a083248b0000d08022081123f002c648008080097100b414803408106bd00018c81320804ffd0355508032230c5400c429a87c00bc08012b309fe8c80883b05d4028a08024df000998826e080023904248c800c0801c3d00d62c8026080159b0011f880340a38c0001e1b990c00260f6928003a0c552c012e,
  0x1bf5000180803079000b8080240801ca30013b88006665a440004080044315300c801208006cd155700806c0800edb00afc8800805cde800100802e6f022ab8801a40cf04005405c00c000408008bf0038c480840800397356c7c80c2a00fe800e208a2df900003c806e0800061050398843208055c901dc8c833a1fea50002c146258006a11aef4002c2589dc0060080006509cff48030082533d0003bc800a0800cb911ffe8803c56d660002c02eaa80064080073724ffc0800808003d105113080042393e8003608030fd051abc802a080015d08005ab01f6f900182c42b800d8080001708000a71dbed9000206608c00062dfbd8002a0800277007c9c80466945d8003e081f3850002ec814208003d7008f28809610814401322f758805ca18e5ec006208003df6901908064080068302b728805c0800a636125f080160800199019a7c8042080044367f20080082908700010,
  0x298ec007a080008302f9788012a0dee4004e0800fad005b88802a080188f0e773480b80eb494015cc8d2c4009c038de40020548134000c080a5d3006c148034332244002c080127900c17c801860226c002a0315c800b208009eb05e89c8654368154013e0805261000c30802008019790774508016081173b0008f480060da1d800620802f05004b048042372e500024080023330fef8809408000170800029637bc1000e08b970100001c800c40442c000407b42c00960202f800542f0af00020c9c550008208002dd34161c800e23fbd00054080018d01c078800c080457d0173b08018080055d04fae0800677150c005a05252000240803af300093880840809c110063d0800c0f042801180800a6f01552881640801b4105f3c0842614d2d402bc01e00c0096080017f01155080ba273504000c08006a300a3d4802cc040ac001e,
  0x419fc8001e446aa40010054564001e080080f011010801808168cb0000c08008080052f2afdf080640822da5000078808c3b4610001e28000056d5e2480ae080037300bd68804c08007cf0a6fe0803608156010005c48014080047f00520c80129fe0a80094301740046a7b4d8c001814a00400280b7414000e08084f1000290809608070e500028482024c42e002be08061570073ec80081a2f3c002e0bd018001804fbd8003807b1180034080010708002810130b10008080050900a120802411b11800402b02d8002c0803ed700070080300523a000340800f253a92788002027824008a08000972ef460801608202d5000dbc80f60800599642be883d208559f700009c800208007c9003160801601bad400800801f670333c48144082002900013c80d265f84801b408014b7027060806c08011f52feb48800e03331c0028080374f0009b48024022f44000c,
  0x55c408013c080035b0116a0800e08055a90018bc808407267c00300528f4003a080037309bc588008d2fb38002208018d10039fc802008127bd00052c805403d8d401685cc0a4004816de4c00520804a8f0018a8800c080438d003bd080320e6d4c0040b42b14000e08017c9000e30802a0d768c00a808009231b17e4857a0800053080006d221f59001408002f5007430801c55162800380800407006b188034080007f0549c0804409e6a800100800239011778805609b4bef00001480fa7efc4800c804b1b800b208002ab01b38480aa0618700064080fadf0004c880140801727000a4080540800b5d0125188030081be53001478801607f5240032080cbc30015f8801c9f8850000c08024f700c4c88026100003d56631480ee08004ff405690819a08021dd00198480220801387150198803c0800359580a4080c8080156b00527081b408331930004f883e00803fe901bc388016056c7c00aa,
  0x8136f10003a4800c080062301ada480f681cc980084248a20010c2dd458006c035e5000ce080d081000404827027d0f401800800c25007ff48102080008b050ff08144080033500d2988022078f840002019960000c080329f004ec8801008461d70001c88024080052f03b7608026080aec500a214806a08137cf000180802408012231a5bd880300842aeb00004880480817a7d0004c880060809bcf00047480020801069001ad88046081b5bd000d2c800c080d7ad00018c805a01aca0003c02812800180800c9d00b598804a08ab7cd00001c800a082c3cf000390801e081858700041480603f336c003eb2ed78000408024af00c330804e08016ed0027b4837801b15c01b6080002508001250b8069000202d08c0054321d64012a0919da9000018822e08000a701e3fc8014af01cc001608000f10800409032fb9001498f5c0002e02118c002c82267c001e56fe100028080014b065a008014,
  0x80189d066828800c08002b308bfe080140b31727000008800a4e23640032080153700214080640800683025cf88128d56958066c35a3500006080aa83000bd4800a080e84f0005d0808408001b704639880329bae74001e080e9b90005788018080f13d002938801c025fe000060bb7040050d3f30c0016121b780026080c547007b1c81249ff45c0014081577b000dfc80520b41c8000608005d108e6bc80b60806a750009b0809412ce2800180aafe8001a56b96c002e1f6c68007808003e507a388842207229c02e008013af02459480fe0570c80030b4273800280383880044080d2350024a08016080082700369c801208014d515e070802a2e95b4008c080025f00ba7c80a0178b6c00363fd8a800500803d1b01a438803c0800ae700f1608022080314302454c8024080082100306c8054344cc4000c1284b400ccd043940008,
  0x9900b700000c801801fe0c006c080253d09f204804a08000fb049268819605e68c004e2f5050002008013af029270802aa92dfc0028aab41c00020804adb002db880300804ea1000598809608093ef0004fc802a3b12c8010c080285d003030804208002ef005844800e086c991000070801c08000c50899b8802c0800277190d008450080056539316081a801c5f0017c08007ed0065088016dc0d7c00ae2b65f0003e1eace4001e1cdc48008a080722f0006bc806608083ed0041c88034078bd0000c08004fd003be880720800b9901df94801e0238f80068dbfb18000606be64005a05099800b40feaa0002808010210018f0808408001af015d388008085b94f00003880220800fd9379b9c800c080c46f0052ec802608045ef001ff0807608150350004748020028e5c000a0806949000b10800808000a3087a00802808001df08002f9044d9101da01af1c0032081449d0003288010,
  0x800a8b0263c4801801e4a4004a024ff80034080025973719080262f3d8c0118080189b00156c8026080007f37ade880400973980038080013d00bd388012086b50f00011c800c0e48a4001208001250800161019c490036062eac001008029f3012fb4802a080089b0063d88014080454900307080be1bb6c40234348edc028e080017b0f201080364244f4006e217148009443d64000143512180054080501d010030800408003c70127688410084c20d000088804207467400ba0805d050021708046080159b04653c803001c224000208002cf0726a0808408043b5003f58801e10c36c000c080009d019db48006043dc800660801e010027d4801c0800eb906444c80140815bef00042480540c38240010080069d002c4c801e0802b1309913880660800a3100333c804e45c720006e02074c00ca080035b01449084f2193c5c025a0803847066a588096080052700aba4801c,
  0x1a82e800ae23e06400240633c400600356a4007c0800b3f2c03ac8086d15f900010080616f000570802c0800e0902a188802e080670300027c802a08013df1810c88002081e9f500007c802e16a2f801440224400404353608001e0801105040cf4801c080169f05277c803c0b814c00060de3c00042080045d004074800202db480030b139880034080026900f39081c8083bc1100006082a0080003d0699608018080024b00a7108032069bb4003008001a31c657c801608005ab0222008006080010f08001df083875000e5538e8004c08001c92dbf40802c181f88001804167800180805a1700068880060800c91065e4c8040755d840038081c7400420806b8901089880781d91e800060802e9d0019dc807227f3e8001802a57800e20801cb7113a2480320800dab309d3080780800a75010f60805a08753a700007c80dc080364d0025ec82e403821c0118,
  0x4179c000614f8980002218b3c00940800089080038b020635012e08059030006708084a7732800100800443005898815205f93c00045ee8c40012082e01b00016880300891c8d000108810e2bcb6c00d8080142f000b348576032b80011010eca0002e0620ac00a8080678500d194800e0802333000b78802e12633c000608003cb1ed8f0800e01dd8c002a08008052adb40803c08009fd0e63488012058ec4002208b51b1000060800208001330800185019a85000a08002091c1fb88014024be0004208001670107fc80280802ed3002274804408337ff0003ec80060de158016e14c7ec007608346c9000630806808023450080e0802a0801a7b03a18480460800c91629ac081a0080033d39c38083d608065a5001ac4800c3f01a4001208025cf0006d880a8080064d17446880780242e8000208083dd00040c809c08001a50800653009ced02500b46540008080062b00d2c4805208000650800265164bf90008,
  0xcd8c8000c25c0600106d58ebc003e080493d00a328801222a8fc02ee080006703ce18828201e6ec005a080bbf70007a080a808070ff000970800adbfb1c0020080615b007e1480d0080c7730089dc801e08001a5018d2080480804561022110812c126ca800cc080058f004fe080b40800b5d00a5a8803808052ff003028801008009890baf18800e5160ec002e98d690005c155e180024a3b6d000640817dfd0019988014028ac00042174f4c0024080096b0088548040083054b00036c806070d2bc0134080006b1bb834853208091f90001c88038058898001e08299e90007cc831208001c1028d48800c08018d700290080060576bc002e08028f70accc8803c3577e000300801a7d007ec080060802a73013b6c800c081ca0b0001a480200802527008a2c801608030a300bc108072080e23d005f7c8036039de000480800aab009990801408001b718d44880420800133b337748040,
  0x34cc8c010a09c9980150080015b080035f00b43900420355fc005809ab00100000c801a09a4b00054080708d0067a8800c08003ad00497080040800cb353f658800605cc4c002a08029650228d880b408002c500792082364b33c400520801e25126e70802a0802f27020034808c1cb76c002e08004090112c8846e0217a401340834e4100076c801c08095e90008c480f0080077351dee4805a08001fd11cd1880480800a990044e88014080067f0320008036080cc19005324803a08001df08a8a0800c080cf61008478801488e6a0002e0801529001be4802c081032b0015148042026ea80054080008308000ad06cb01004c0800f4349d928803e083d5d900007c80fc08117130016cc814a0802573000920806a08373270003fc804867662c019a085aa802740faaa00012080006b080077902d1d5005c3d2cdc000a0817177000c308018081054900024080180803f59001470801e2c35ec000605aa98002690a75c0042,
  0x806ff70199c880b0080565d021638800c0cb9b0004c14e6f8001a0d13a4002208003770600c0802a0846e4100003c8036080071fb46a80804e43e0b400840801edd028d7c80560805107039c10805a0fd8a4001608001e7b55e7080245fd498000605e29c003c18de24003827dae4001e08023bf020288802208009890020dc8078080025703ab8481040800b93111464807c01d49c023608011d1022d38813c0812cbf0003c0801e050064006201b5c00018936cb0002808001f70381c0808c0800c5b0475a880ca081b1c30002ac808a0800dab001980801a01f36c00640463a401f408012bf1254f480700800eb700d05c80260802903015dd08024081f4cb0007b880dc0800b570023708038080006163f100803aca5c5401a6756d400072080035547e24c805ea7bce000b00f3bc001502107a0004608001af15eb2c807a080164501f46080ee3af9bc00fc,
  0x8091c1000b1c804208024d901fe00802c080030553bcd8807608000c703554480122b5d68000e038dd4002e0b8920008c08002411317f8803a0a30bc001a0805917000b60804608024b50d6b248068bd4ae401aa93af90018c578d98019e11a19c0004307fec0036255fd8001e1780d4001a080089f0df44880068f5b1c003a191988012e082351300028482980809af700183c800e0363b001aa080071f002b7c802e080855d0008a0802c0e7b1800a608068d1019efc801e08012fd0669c0802608001eb0be1d4801c08000d3050154802a080410900184880ce07037c00040800529017a548030080158f00297c8084080143b005de4801e08004fd025e6080ce08031a9002bf48144c186a4014884cdbc00180800133022e24806802971c009a8026c800240803901037b30802008000490306b080961eed1c000c08002ab08005090151fd040e08005270956f08004,
  0x80042508a48c813809eaff900000c805008e180500001c802208000b50800185089f89000608000e531c65c8024080d04b00012c803603625800140805d3d02c3608010080063d12f480800c959d7800320804a810176bc806c085333900008c804803158c0012019bb8007c0803367002e80804e6f437400a8039d8c027e082ad8b00005880de55c2c404cc0803469004c74801a097836700001080940842b05000048804e080908b004d1c80e44469dc002a084e4330000f080083f7de000040800071080021d1974d900020bac0070000048028080cb9900036c8044080073726434c801c297534004a6e9170000604702c001c0577d400200620fc006602cb60003a01cb9c01bc08001190311ac821008028130377dc80f20803055011150801e080ce2f000a6c80a00a5a29100000c8038092afe5000014855003878400620800db700616080108a2940000e01c2bc000607e208000a,
  0x7a56bc001808009c70037a4801e080008308000b50432f10002080415900046c804e053fb0000603a3840052080085f02346080142ed1c8005a080045501282c801e057d78000c0a57b03000010801c08048a100bec8810208002a112666c85c005b66c007c05df9c001e654900003208037d50005cc804c08febc003c08081c700585c800225b33800240801849006dc0804089424000262501d4004608000a371a3188078080738d00142880080eb178011a3a5584002208009550614d0804201e99c006e39ed10001e042d4c00127cc75000a0080006b08005db0231f1001e5292cc00ea58ef60005608168d900070481ea080004f08003730356a1020c074ee80028081762f0000d880020bd4cc006a07f9e00066063e64006608000e902425880a808005570ed4f88012038c34001e0800c9117d6a8805c080015108003b3016fa1006c0803e8702424881f6,
  0xbdbc400086381b6c001c0801615303c8480a2044dd8000c01d52000140318280022080099b0c4e2480180804dd700054c809e18fa880022080279d005e1480260838ad9000238801077c358001a09d034001208000e503ab40801e658e4c007e0723b800340801d3501ffe0808001a96000040801eef022c3881321e83c403720801da7071430846a080060d01516c801c0801127117f3c802c08007ebd72c0c803c080d8ad0003bc804e080024b11690880640803775028b90800c08015bb039f48800c080005327456080c819813000120800883154234800a0ace48001e081d6990010748080033f7c003c0800c0b0037b48004a2c8dc006212998800b4080055d006670802a08045bb0027f480787eea5c01eac97b7803aa0803b11006ebc80344d2aac008c6982ac003608015cd005e4881061ef30c00a20c3fd8008c470690024a,
  0x80d4050004ac807c3e744400d40a174ed0000148084c859ac00160800083080011b0cc07900140823f990000b0806008016070018b0802202a804004e080146f000d50805008417110003d08028080008b01b9c080020f9a34006a1dedb8001408003df124e4080aed8d1a400580b349c021cab1f5c05c6019e10004008001eb01e3f080362e55ac0020083b7170002bc8052081b7ed000120803e08006d304696c80467532880056080457d0006a4805a042dd8000c0809e23005b6080100802291005d0080560f6404002e3f5d1800020800925028fac80240802d490007c4800a4d9b68002c080856d006140801c6a4208005c3bb61000240350f8003417412000023c7eec003c03b48c003a0242700098080b8cd001a80812a8d633c0030080159b004c5c80020800cfb00e49880fa52acc4037a4424600030080183b003c808460,
  0x80129700b3e88020169dd8001c08819b5000030800c039a08005a080221b0b3ed4804401a4bc001e081180d0001008082087044700002485342a213c02001f8b5400120802947006c70809a08020fb1583dc8062080226700dd48804614214c003c080341305b134806e03f12800121c675400280ef04c001416d1a4002a0801ff3052d98803401a34000e0b5a780000c08011ab0cc3088004144d20001808017c927d230802c1245b8006450ccd000080800329080035b014501001253b9dc00421537480004080215f0d1f70802408046b1004518800e24352c00160802a9d03804080b4080092b002238800e12d7ec004004538400d408a25110000dc80f437e8f4001a080470503b6c8800a0800509039b3482580800d2d04a9ac81262deaa802160800c0b002e7482cc0808f150006ac80040800649042654801408016b500198480f02f11dc0024,
  0x800fbb0084a8807a08003010333048012080012508002ef02260100520800a6304de8c8132068c58003c080051b1fc380801803a170009e0b1094000a080fe4d000f0080082c6750000c080074500b7e88048041378048a09ad7c0042080002f080007f0add91004e027b4c0018a19484000608001510176588066080041b01e294800c08012370258cc8006080f19300037880203a99b80012097f0f300001c800c31b24400a80802bbd004b44802a080042702c768800c0a0a30002ec2cf6400ea0803a1f000d8081fa0e1f44009c0802e7900171480ba080ecf3000320814204359c037a087ccc90000b88024080109300296080de92d074005408006230cd1e4803a080664d0005b8804e0e040c00c208004a947e928803c080112d463550800a08173110015b480240800c898f1024802a08004c100c600802408003ad260b68806608000a301fa0480ae080289f000b7080900806fb500387080021e463c00b2,
  0x2ad16c035e17d69000120818b9f0000fc802a08006ad00bda8801808020e3001578804808001cd06be68800e080a5c5002714801213ef58001c2a6840002a08001cf0f9bac802008057a1001b64804c08003e52b587c803098e5fc00a20800d3d00195080320800923001d24800c08008c300c22c803a9a9200004a0931cc01de2bdcd000200bb090002e02529c0036b90ec80050080341b0010d8801e1c3f6c00b8080092b01157480de08000fb2ef0e08002080042710454c8030080150500c4f48012080016102e408805ab9f09c00ca75d5f0012e723d1c00d008022bd00a9ec8062080223900175085140814ffb000408802a152cdc001e18f85800140a2e9000160eb644009c44625c001a01f17800400803f8b02fad8802c0800eb703e740804c3f6a0800c808004c7648878800a0f134400860800e711331c8820ab9158c00a6,
  0x800a1f001990803408008f9360bb880e4080134900894081e8406910001e0803fbf00f8fc801801984c001e09384800287e39180038080023303d97880460800a7f00189c8072080c349004ab8800808000ef027f288048083c8b70000e880360801499007b64804c08076330027cc8012345e10012c080d82b000c488006080014b01bb1c802a264a08003e0803c1f0456f48048587ca4018a080080f2057e88212080391d03027481f608002e726cf2880c008012df005cb8817a08081050003fc80a834710c0038135f1c003609d8fbb0000088040080567501b348803c42b3d0004e9c2a840008080039704e9f48048704be4003c08031390188bc801c08000ef01cb3c80d83aa70c002c156ba4001808010b12d2d34803c080534500118c80840c9ea13000004804c0805e2d000e4c800208010a500c1f080960807d3f00055c803a08155b90002d0808001d53003cc0801f1b014de8805a0800cb5006d2480fc,
  0x8001f713fd388084080103f007f60820408083b1010748801c08002570fc420801e0806c1900057c80540802c81010c44800608006fd00b250800c0800af1110aa8801e080107902f5bc8020080238f000dc4803408023f901b6548024080033d59336480900807e73000f5480f6c2a4200050019b40005e071dfc003c05a954013a080d28b0008d880400800ed101b5b882a6064e9c009608008ad1159e0804e081df2700072c803232ea200016181b54000808a83530000748034080bfe300012c805c66f22c00a0653f64005c08009ef00873480542eae1c0072080021d08ecc080ca021f5400300d8ce401340800dd31167148054081a1d100133c802e0802e6f005be0804a0800b033141ac80720885f8d000148800c0801d410166708076080524300032480720807b3b00210081c2080004f21192c803ead870000043eab880032700174004c49653c00260455500088080016708002330159610518,
  0x82b513000b24808208008dd064470800828e3e0008208002e3080035f00a31500560804a4101f670800c08011e711cb7880521505640044892754010c0866ca9000024808614852800ac080010d77d1b080506ee45001d4317278043008003b91094e8812038c35800560802f81004e2c80d61ea8f00008ac62a000520a6ba8100000c8006080085f042e70805a08019db00af5c80060b96700012399c24008408000e302c16c8038081c7b700049c800c082faf70000a4803a03e4180008081bf790000e8803c0800035112a80c05e034bcc005c261d0400280801d5300467480862fa9d000ba0803c17000614802e70a3a0021208036af000e9c857039c10c004ca25334000e0818f05000ad8801008008e9002f88802c1addf0001e083c3530000ec805829052c002608005b302a518800408007793c453080060817053000684803e087a26d0000288016081432900023480aa,
  0x4e840c00bc0801e4d00dd2c8058080433900096c802a08032f9002670801e080cb170009248026315208000a08002330107c4802a0803509000b408014d556d800280804393026598801e080074b9aa6dc800260d0e8019c081e12100009080064b44ac002a084f7fb000030801220c31c000c080462700081c80b6090118f000058805e08072cb000a2c800c0f3d2c002c02618c00604cb54400a8aeb9d400060802d43000d0080240664b8000c2f19e00070080246b00cfc0800808007c30040d0800c0801877149fc8803a122bbc00780b765401200801dd70029f482b2080008307161083b026a13000be0234e400560828fed0002f88016369fe4007808da821000054806e0802beb0036708016080fcc5000da4803808032cf0005148016b5ad1800440dafc000780803a5b001310800a16434c000c080251304a03480620e5f6000280866bbf0000f0800e,
  0x8bc7f10000a48012080175d059678800a08002ab0dae44806e08016c3008818800c08018c1053320802a0808eaf0005a4805e0849739000030805602ba24000a0fa0b00062080582d01a32c804213e6680004032e80008c080033d00cae8800a080615b00075c801208001af138990807208022b7005cc4803c08007090c1704801e2a51d80018040d88009208027af0021dc80060863f19000028803c056cc0009a026514005015e8c400c6080357b07126085c40817fad0001d8816808009a308d418801813e5380012c02aec000a39e9a0003012dbc0000e0804997007e5c8052382380002c0366b8013c0804e670008d0800e01b14c002801f71c00840ae3e40002203128000a080353b001164800c14e91400120807e9b009a98808a0800a49003624806e0811f7d0001b88148081e05b000378851896f5a800280800c950047288006095b63b00000c8018,
  0x81b87500013c81da100004faafb58813803ae38000408083ed001da08156027d440026080602f00029881500805e45000ba8801c2f9b5000060800d8b00114c803608001f3014b98801e055cd4004208617a70000a880060808bbb0007d48042080062f00a9388018080064d0680588012341a3c000c042abc004408021c70034b4829425cf940046019c20002608007c30021d48046730758001e0804a810008ac8068034a0c0010082c0270000b4805a022e48008c0fe8d000405f1570001808325a9000060801e08020270011f4805008006470072bc803601dd9800760800161010fa4801e6510300188224da000dc257b68001a2823ac008e080059f104d48806c0802add056ac0800c08000c144ef08802a34d274002028e9dc004608043cf0140e8801a2f32940160087d1d30000fc865c32e2a4001e2c4160000468ad980026,
  0x51045c0032080156530bb9080a055173000200800a21009650802a0801fa505c374835eb50440001e033ffc000e154ad8002a080b6870008fc80480806863002cbc800a080047f073110805c5fe46800a8080296f0077188124081cc79000660812808019a3076f708054080035f00fd588018080023b0c73d8800475f330005a1dcc640024080015b013b0c8048092fdc100003c800c0801a2f1843d480a227775800320825feb0003a480240800bfb001324850804b09c00680801ad500371c80ee8f6e20009008005d568f70080740c5c3800040814cff000ab0803833f0e0000a06c62400020805789000a58802a06c73402160801763000b0881320800c9d00121c801c08015d700591c8032080619d0012b8801e0a0e1c002e08012d1178170802a080038f00bacc80180800883001ecc80360800d8144b68080182496f0009608044290068dc8114081e20f0001d480680840f6900023c8150,
  0x6a54c8006c08000a7080018d01bcf10014080812f002b58801608087dd0128f48002080db250014988052080001d08001b1859e0d007423326400760810c8d001d4080320841f290000bc801806b4dc001c06af2c000e08026c3095e28801208066f5000b748078cd1b0c008a080153d02ebd08046081a9a70021fc80186aac1c000808004c100e4ec80520f1bc000f6580764001408082f100cc74808e08009f7010a708002019d44000a08007cf68d1f8803c08019fd005d00802c881a98002401c120001e165d04001e6f2488001805c978018c08dff4500002080421a921c009a08006c50dfe48807e1cd34c01e2080094f002b7882560800119213dec804408012b9001ec480042a306c0044089e2ab00008c81b608026b3010558806a08071fb001d64803608004190cb6e880660800481039bac8072277f38000808002e705973880120800ae70eff9c804808021730014d4806408002c5166ac48024,
  0x80065302ffd4801208004c100b4508028080503500b9a0806c0800e17012168802a26d48c003e080015b414488802e0800da3277c2c8020428524003c08004d5004484800c071dac006a1b7d28002a0815ed10008ac808074f10406040800d13005e5c80a208000710939188032080230b0024a480120801bbf00727080420800a1f010744813208011d120fe1880a2081c7e3000454802a7c0bd0002e080c15b001af480020f06d0004e1a8a7400340800a6750f814801a828aa8001010ab68001e08b153b0000848056038630001606aa9400261d4368007817a958001c0800335303a50807e080078d379e6c800608014e7031b788020080041b116ba8801202d3ac001c49d2a400721856880008080383300e6c8803a0803dcf033ad4800c080079f011f1c80360800191010b008060198fc0002612481c0022029f7002eeb3580c040208004a93745508174,
  0x800f4f009170800a0804e17000fcc800c080076d0023dc806610f3c8000ca8a14000720a02fc003c08001bb02e41c815001ac1c025802e77c024e89b168000a7efc5400188b7b74001e0804f870007c8809808007f703789880fc081744f000290800a0827c0500009c803e0801051433e40802209f904900000c8002080025903ad688012c8fd4c003c08008ad9f94c480460800301359250804801cd400012076a4c0084081b7db00030c80800801271003af4809a08001014ccfe08056080ab0d003de4803c0801697000fc480ac720b64004e08047fb014b088002080010d053c3c828208003fd1012c0847aa2b47400be050d30003204a69c0016252240005a113d84001e08012af42ccf0803608380830001748006073c08002608001a300bda480460c7f8000180807f39000270804e100007f54b49c8012031cb0002a02987400660ec670006e,
  0x80217d001814803a33724801a40800685009ed08204080b5670002e883e408003ad00e1c082400807361005dc0800208677cf00002c803a201e5800085b5f280006019f7c005a08659470000f8804c0691e000088d04700046084dfdd00009c801413ae5400180803fcd0012448066d8c2e0008a03bdac000c080150b285acc806401d5a40024080083f17eb0c800203bea0001e080eb61000524801e08004430059c8800a08045af000b34803050a474002cd9b74c008a0820f690002188006cf5edc0048080181d006964800465c75402ba243a90001c08128a50009d8811c083331700020082d00800c7300e72080121e4b04009c080a58b000814802808004550047348048081d21900012c808c1dd724000ca433fc002a08a2a070000e0801c080035bb7160880bc080059f007030804e0804b7700595c804601ecd8002a063f9c01081b4ddc004a,
  0x53c32400780814477000d04827c0c6c9402b6141318001208016b502ae04804870539c00380800d8103d244801676f548006208100c3000de48088080092f213744801e0b476800b4bc1db0016e0801a8700cef4806e2e5568000408033a300b910801a080095582e5ec801e08000354d134080126fd85c002823787c016208003472ce158800c08001af080025100bcd100240813e01000d98802c08218e30005b0807e14080c00341a1f240032038ac800c002ff98006c5a6bf00030135bf00262080018d06cf0c807208000c11be98881b810000653bb37880f4080a2c50033f08176080116f02359c80d804198c003608a7ce300008880060f211c00343e4edc003008ea7c000c08109f700012c8050081138900035c801e01fb80002a08010af3d18f480100267cc010a0819ab1001aa8801e01a1a40040081b5d7000264800c99348c002c,
  0x58948014e0246fc00060836f85000090801a0800617ab34848018080100f001d3c807608007b5014c408048055590004407f258000a08085a90017f4800208008410261d0808a0800c0b0a61ec80120800c610619b8805e01be9400bc086b4df00003482100800a81a2bc3c806c0ed46c009a0800c41003b58802a0815ac3002b44800604daa8019e0800ad9002a84805a790e48001a08011d709ed0480a20803bff0029b08184083fb8000802d8a80010073e480024081e700084080024b15dde8811a08017f30229ec806208091f9000ef0800608004cd004f6c81a8b739240026080e17f001a188040080269f00dd5880e63bc52400185682ec00040eb59c00c8080312d0076e4801c0800035176fc480481fa54400b408015252f2f4480440801c270211c480d00206dc00fe08049df01e5e0806018a3a0002ac8297c007808047ed01039c800a08000c7080044f01a0b9003e,
  0x8004d5ce9bc8803c0818eab0001b08048080163908f160801809ff3000440802f05002e2880122456bc00f403e73c00da04667800480804133003878800a45624c00621f1840002e1e302400fc10890c00500cda1403f008023c9001ba480c0a790a403903174ec003a08000350435a8801e5953bc006c080015b080048b03557500180800d0f19fcec800208121f700067080040801a9307cde8801a24de14003a0800e353128a0803c114f780012085e32d00029480180800e09025adc808608038a7005518816e03aaa4002e9b6e50004e086483b00005480e02f71c4029e08005f33b95c8805c085416d0000808042080bd4f001874803634e430001c1679580026081614700058c804e08002ab0081d08042191dd4003a080033548a5188008acd1680022080009702b5cc801e0802dd3004f988078bf01780044080017f0ee45080640816eaf0026888278,
  0x41676c00560800e75008fb080101b5c10003c080051109a308802004022800060806d0d002cd486941414ec001408ec3c001614f0d0002408001d3062fe8800c01a190000208010210e0fb4804c1e2cc400120802335033c30803c080008913a74880140f30b0002208bc83300006c800801c2640030b4547c002a08001cd0084f8804008228e30000d880680774c80024ae53f00022025254003c84b844003e080037701dee88028148638002a303294004208000b3015510814a26220c005408016a900974480e40240cc0002469168000616ccfc00fac444a8000e080344500052c800608b598b000020808208e3ee1000024803608367eb000090801e08003f5006114835419f41c01bc08e23c01dc08010870033bc800608006a3005690801208036ad0010b48018081ce8b00007c803008001991f9a3c801c0334d4001e,
  0x80109102e318800602335c003c2984840054080e3ff001da4809a06973801be3f463c0004082d36500006c801804da0c000c08720af00002480f8023c84011e021000003e02b26400361988480004080089b007290807e6e0bbc000e06fcf8000c0800b3f02b160801608004c1004314802a080460101b2a0809c2adfc8019a080253d00800c829408120a90000dc83ae0585d0004c3f8d78006e0801c7300104c802e0242a0002419660800540236d000724ded04001e7947f0003c077f5800424332fc006c080279d045624800214d0f80010059538000c080094f168480803c17335800260800d21005e9c801208011390023f8805a0829611000e0c804008029a1038b748026024298001208002410800347016dcd00180800b510a6294804c51317400240800d1307a93480420800a6f01f0e0806608001bb4ae89c809c,
  0x19ab5c00ec69bc8c0054080574d027b6c8012080079d002f30801ec3b1bc00181a7d24002e68cb08000c035a90007e083f80f00009c80361179a8010a0800fa100bb248028080017508001cf019bfd00aa0f4f90002208332ab00072c8044422c3c0022065340001e080010f0e4e648008080242900138480a202935000c40820d59000348812204b58c01060bb9f800de080045576ac4c810a24f47801d80390d8018c0a95c000840804fcf00043880500806fb5014c08803008031990100e8802a08063e900ae4c80584d1dd40032481810007e0800cb3002804806c95cbcc00d801a54c00040864f030000e4800214c8c0000a171d14000608000830800493042361003211920c00122195d8000c08001d300e600805e080ca9d00141c808c042d7c00e208004cf02104882dc080002f08000fb05b711027e03c71c005401d504005a,
  0x80202d00bc0481520802a0100415080520803d1b0640448038212f0c01aa0418d801a808017b319b94882002146e80048080354101188880460bf58c0024881fdc009208008ef024970800a0abc53b00000c801807c29c000e080465d00049080160809ca300eeec81686c92f400380800443003ebc8072399c8002ac08029e30019e8806408003d701aca080360800a850bb64480fc9e30c4000803b76400340808acb00075c807411c07400840804f1900052c80be089e45b000018803c0801ad50046e08050bb6400021c080824f006758809c0a34be3000010805a2e0ea4004047c76c0084080166f0071c480120857a810001b0806e0e0d74011a09fc2002e008140770001e0800e081edfd0015448010080b4e5002094805a080009d371c708018080033d0858c080360ce994006e080594d028fe880220800529002de4801e888558000216cacc012a080082102da208456,
  0x800a630808a480682597740634080a9eb006d8c805607458800900802c8708ef48805813855800a80806d2700391881380800da31307b8801e01a0f40086080062b1ca9c080a6019adc0008082a3010009d4800c080015d508a848076080146b000ba0800e080085d069d4c802e19b828006603339c006e03d7c000400800ae70330c0805422fae800860800cb500180480060828d170001008046080384b00c12c803202e070001e081447f0003448054c0e45c07bc048f74003a0800ac100b7c0800c0800083387708801208000f1010af480a47ac714002e10e5a0002608048e50003a480100cf26400140801b55000e2c800409a4dff00000c80540801dd7027b7c80aa10fb8800100e1f480014080023902f48080c455cc9800060800fbb0ee1c4809e08004cd052f70800c31ad08002a04a8f400600800e4b008734804008133d90001bc804e080001f0800107234fd9002a,
  0x30a30001611c844012208692f90000a080340800397038d78804208046a9000534802a04b5a0001e080005308000b510d2a5405008000ad08001f30d67cd000a08392ff0002d0800808015bb11c6e0805e01a4840062080024100b4a0802a08003ad027794801e9b6a10006a13c3d40032061cb800d2074654002208001b100a890806e147104001608e3033000018801e0444fc0042080add10036d8807aa8bcec001208018df06cd90803a088bb400fcb207dc00f20803cf70014808292081112900021c84321142580030d6c6380002080fe5f0017cc8042027a1000461c1c7c002008aec850000bc801c08005650e34cc8018086afed0000e48044204b54005a061de000120843b73000154803c040d6c002208006f7066fc080140801ca500cd1880c4416a9000080800bb9001300806a03a824000e98167000463529a40072d6d5e00012,
  0x80334100045c8024080006102522480123bbd4000722e443c002a080ff49000228802603e7440016080046901e9f0802402ce9800c008163f7000a98810e080109d00101483f25dd1180024518c0000160800167ab3c5481440b7c9c00b008000fb53113c80480815841000df4800a0802fc30042d8801e4e3924003044e7c40030dbd7dc002a0bbf080090080c91f008bf880560298c401baa31598001208024bb000bf4805c187ab40042026ed800060800119039e6c80244a770c00be082ca73000348802c0803d1f00e890802408004c108004cd0048f90004080035f55f5608042080727100297c800e3e2cc0001c71e9080056cb84bc001658fe3000662d0ccc003208000350800161153a0101c0034f8004b208124090012648246040e50001c058848009c080033b009360805a0a2b1c0036080151f00120080200820cff0004408018,
  0x80f6350017948744760b0c003008004cf004ac4803c08022b7000924800809c935700001c805208000df08002e702f1c1002c0660880028080035500e958806264ed3400660800cb505ebf88040080621700aa5880240801273000cc08038080130735c410800c08026cb005be880d00be84800443c9eb000460809ce300081c803809a2640010080030500d6ec801408206470010cc803c0801877007ae4803a080463d008a6080c8080644300ab5080162653a40032080052908c140818630dd24026a4b8ba00504020168002a0802755002ac480220801583000cc0808c08015b500e758802a09f2571000014802a08000c703b1808016080623b0179ac80060f09d8001861aad80062042f44005218cf30000e7c3f04007c0976eaf00000c800c081177d002a84804e4f27f800140902ae5000040800a1b81fc00140a103c002e0275280024080011ba0b1e0804e4365e4000c,
  0x8011471cfde8802a08010bb063dbc821208049ab0055f0821008099ad0004d0808806bac000180800d03006ff0803e0801639062ffc8022071e500044080011528aa08800a163a340044287a440012021a58000c0807c690048d0807808a980003408007cf0ac5d881f40816949000f1080243b9dc802b69c12cc00383209e4004c08ae3400ba4ba50000962ee30c0426080201b00fc48805a080063d002cdc803c08000f10a6df4802a01c578001a09e96c7000014802a080011908001cd04e68100061377dc003408509450001a4800e9430f00042081e7ed0000dc812607a1a0001c035628001e4c3adc00200802395001c648064080134f1ba1dc80080e627c00660800c07731ca88010080060d03991880440829af50003a080dc082c89f0000d880020802c9f015e8c80460800265013128805008002572b16c880780b0d380046dc0dac00c608005e700963080ae,
  0x804613043ae4808e14d2b80074093a225000020802233a1ac0006019e90002408000bf08000c71d2c09001e07d754002c08538bb000134800408003d72a8bec8032058e3800c612c9c4008a0941c8002e575844003802fabc006c4a0edc001e08481a50000388010080ff2b002dd8803808328910000c880d008000610398b8808408016cf105630808608c53bd00001c85ec13374c0026080980500062080fa37f95c000e01bb90017208012df001adc801e0806403000450800c0806a8701021880180802b27000888803c0b841000c008016c3066f3080187c8f0000380800493004f10805a080092b0945d48018ad666c002e080842300195080204755d000660800df33958948076084b2800b088eda8008808d708013408011ab06b78080581ac7f0004a08001990649e480d63bc19001b8020ea000660800709005294802802bdf4004e,
  0x800ce502577c804a085491700009880109a1d78008a98bc7400b6514648003608003f5008b1c801033eafc0014081949f0003f4809408008f9115efc80060800377024de080060e4bf4007e056b0800660809ac7005acc806e021b50007e029efc00d208008bf4f87d0802a6e7db4006c080017f062ccc80e2269fa004400800f4f00a7e0803a09cfcc014008001af080060d009f75000408014bd0056ac80740f823c005412295c005a08000b508000bf3a6661001ccbadf80098064b08006a080c07f000294803092957400380cfaf4005a08000a71b1960803649354c0022080010708001af020311000c11f598002c084a54900008080245daf18000408001bb0165f08056080d42700013c81f20805b19002920803c0800e2100a0488034021cc004400801bc5017ec080101750e0000608000e318dcd4809c0318e4003c080b43500021c82c60800833782cd8805a,
  0x800313004d0880a00be758001e4e01ec0036081f55b0000c0809208053b90083a4828e08006fb003a00813646032c004a5c5f00002216f35c012c081a9530013d4802008004c705c63c803008102290002d4814208012bf01ee40808c08003a900a2b8801c08023c5006870809808005cf192a4080246881980040384918003001f7880096da5e5400068cf8e0004a4cfa8c00460800017080026522e6c100320272e400847c15cc01f27334f0000679897c0046397248009c0800c89078ae08024080030100caf8800c0823c510000c0800608000250940a4807e03e0b8006201c88c03d00800065080007f7cff45000602692800060805d5b00459c80480800b290016ec801a390e78001608026530008ac801ecc2130001808008bd01f3e0810e08002d7008f64803c08198590001d480540c4164000208014e70190a080580809199002bb080ae0aad2a700000c800c,
  0x83a8f10003f0809e0261ec001c0802065021ccc801a07c318005eae533400fc0412bc004408045d902f6b4805e080275f00075081e808ad3210000a082e80800fb50854508268080eb310003c080440819a470000e880be080028d02904c803c3311dc00380800943005a348010b43f84001e056ec80090080708d001b4880560816e830001cc80220803a1f0003d880c608008210028d48050080890901370c801603f330004a0714ac000c0802615020bfc802a0800e5d13cd90808a0811f33002864803a080f367002538802473cd4000c295fcfc00e801ff2c01ee72c35002260f5b74018e097778003a0802141000b7c80440c3124002208001150bdf7880a8080127900a938803eaef7e400c6055af0001c08016690085c8809859d5a800b8080143b0027a881160800e9b00b2e4805801b2c4002a384fd8001225eb1c00980800fd10c949480c6,
  0x5e0cc001e0ada50002a080100f0a2b0c80be080001f08000ad49d40103920822f09000434804208023a7036358815403a11000ea16356c01f408000c1063604802e0800b293d75988050203078001c16d940002c0850f830000588024080154900ea2080a002d7e00074249f8800045157f0004a081c09100046c805a4a40c80034080035b013a40803cb2a9b8003c080430f0437d0804e0361ec00ba080136d0096c0802c038eb8002e080035907a8bc803808072ef002e3483f64f78d0000c0800151257b78801e08000c59d3384800c0800a4900c374810c08003b33063e480c80524cc0034082be73000624817c1c180401c20806fd700a228817a08013df012dcc801c080142f004a1c8018080069d1ede84801e0fc5a0000c183b280018045f1800060802a550595d4801e040050004e08247550005948014080ab710044748088080348b024a4480322e1c180004,
  0x4da78001a08009f50065548018bd01ac004e07dd28000c08000f107bb808024080103900dc28802a022ad40078080003b08001073d6d2d00ba080060d003080800a0800611d465ec801a0802141008f68804c08225050001e0803e08036af00bfec80120800049d70f00801808018c1001990801c080d343000af88014b5a15000b4415cd801c208002e30f0d7c8064032a5400800ec41400280e9bec001408115b100105480460853537000168800e027f94007223690801180807f3d002a1881280801d35042ad882741c143002f60821a790003d4802208000a31e0ba080183b53b0002416ce18001e2cc244004e080158f003b7080241ff2d800020b49ec0046080025f295d88814a14e68c005a0800377026610804e954234004a0800a630512808030080016180aca0800c08099af003e38800a0800151038a9c801e0802ec1000a08800206739c00360765c8001e,
  0x80102522b01080700efd3001d0080047f08007b5004c31009c0803103053e58801608002591b891c802627d6c0001c23ccb8001e1c980c009208007c308008f90024c9002801c6f8011c159f20004007b8a0015208008db02bc64803a04a688016a5a878c0250080291101a33480121bb7f000f80800f310f56008124080ef6b000ca8800e1208bc0018089d24300001c800607f660004e0801b7301f384801e0ae6ff9000008801e302d64006a030498012c1157a0008c0801fff00c3088042033584006408bb1a1000084806c08033a10030b481d4081eb51000564802c090ab790000448388080913d0009848054081739b00285c823a080023900cd3880120804b430263f480020805dc1011e70808e0805689019314808c9ab7f4001e293860001888a5f000ba080013d00e7648018080024b14e69480523220f800140828e13000280805415e998003007cb680070,
  0x80b903000b40802c03a798000a0803fd302708480120800b1502e0508044a29a18003a080bbed0002f4803804b994013601e3d801e60801d3502c0c4801e26aed0009e080f7f1002d3480060abd58009adbf3fc002c081db25001984801608003e50c0ab0803c08005db62d9d880800800f170048e8803a0800ddb108dbc805408013ff23016c807208030590004c881fa08004cd422924808a09af79500001080b2080058f02207480442eae9c009a0b2fb000080818901000e6080b80800dab013ad080f60800551014334802c08154fd001424801808003e50883ac809c05deb4001c04296c001a01e358004c08038c50099008036080969d00096c806e34d3c800ac08120d70001e080620802f57002804841208032c900e8088216080307100093c805408013192e6be4802ab21790001e08005b3069ec480142092fc0012080029300e1b8801008006d93834188044068ae000845d5e480054,
  0x886f9b000024805a0863bdb000048802608017d519c724802a08005f301748880a001e0480062383f7402dc08028df0160648070b318dc003241b7080018c52ef800f48c3a00003808000670936d080d80801e950119608294080139d000ff8813e0e438c00700804a230043a4801206a308002a0393cc0042080009d0b9460801808724990000308030080004708fc10800264edfc00228a68b8001808020e300ef28805008000a708000b50191c9004c0679200042080028d03315c80540800059080020b1529ad00de08abd5d00007880300807a1b004bd880aa4f871c000a204990009850f8c000ac06acf8030c056370001a080363b0035148066080052f03d090802a230c3c00d2080cff700060880162ae4fc00083d704400ca0800029407e688006080063d01296c8002080c385000128804e0803cc7002ddc804e0802ce30686c082d02bcae000480800d0f18db708028,
  0x802b6d005128802208005d58b226480081957940034080037300e99480c00851a970001bc8006080032908005f3005cd102dc40fa5801380802327089c288168253518021008006170025c88032080b1730010248060035e84000c0810c1f0000dc8036080ae9b004e50803a08066d10003e4804408043c700238c80220333900008080123105bd20801c080082708ce38801408001c9011bc08058264cf00020082515f0002308004081c621001008801e01c8fc00260800bfb0055408096a1268400ee14a16801700800151059dc880c01024a80552aaa07c000a69b460004808076f1008f10801a080e383000c1c801e8d8560001e0800a390045c48036085738005a08006bb03c4e4802231f80000360800aab00267c80920800c910038f080e2080051b00f1748006073320004a080006708005d504c80500640cd20c001a08018eb0050f0800a09261c0012083b7530001f8800e08028070016348028,
  0x5e82001eac9ce7c00b40804b65000d44802a1bd65000781893600018693870001408016930010a8800c23d070000a0805b1f0008348018d9bd74005676ffc0001208020b90012bc806a0834ad70002b8811408027b90808e080140802cb300ce68801e6ba9f40030081758100146c800a08006a1026da8802a080189b03e01c80200802e9300a41480120801609000d70801c097b135000018805c080763f000aa080cc08033f100f5f8809c0801b9101b35081c6082154b0000e48030272fac002408009e30b2d1c802a3478f80032074734008208001a5061da081a40800f0d001248812e29b16c002408155b10003dc83f6080089b08ddb8804e073d84008a080b28b0009c880180802033001d18802ec5a504003608002f902ee60801257948c004e08000e308001df0bb321006808142430001f080de27499c01aa08181ab001540808208020ff000b7c8012080019117b8d8803eb38a440012,
  0x54ebf800423ae7ec015c0ee614000208084e300066880b20805e6900b45480020811a9500041080180ba980002e08e78f500003c8036080139100529880260e196400664bdd2000c4080206504b5288002651c64001038a90c000e08054fd00c3f880120801369002ef4804818e86c004c1ebb8c0068320284003003352c00520801e17000dc8804845e838002c8f7ef000b408003fb01586880c01f96b805700802923005af88114026aa0000a0810a0f001a1c800e088197700011080d80812e4700020081ec08009710b75988030c5f228004004f1b80032022244003a080023b011a30801409459800700806a8d012438801201f98c0012065e20004205f73c000608004eb8130308008080059518e780800a0803ba700060c8018963984000c082c13d0000fc800e5cb858005e08003c702b0a4824e080003b080039716bbf10348,
  0x2652400243bf42c003008ee135000034800c0800dab0026bc80780805957005864809410000b302c8ec8098c80ad40010175aac004418aa44007c0ea6cc001a080207d00b8d0801e0808411001a5c804c080ab05002bbc8038041bf4003c0800071048224807608024af01c878802002c67800700f8b68006213b49c03246b0a4c03300800f4f08148480dc080eec9000294802c0809c3500147480181092ec002e67542000c64a9484001a276b60000a2da22400540800b1106e2a48012080029304b780804a08011c500459480244bc01c010808005570066dc804c0483b40044081127f000fa4802a0832e8700046080340801af3001cc88042ce2d4c00962bf9c80024083295f0000c08014080378d000538806008013d9000c0882aa08003f14ce714843a0800c6d0012d0800a1c4ba4000608009eb00c210801e2ce6ec002a080034711c4608084,
  0x8008a5050d48803008015bb0367c880720800f0d41d81c802a08008690922e0805401bc48005a08206fb000204800c08035770048e4807208004ff047ad8804e4821e4003813a4bc002e08152a10008a0802c0fd3d80006bbc454003a025b180002179744001c0802dc506aaac8042084ad6d000048800208003132fb8a480eea0ed680122080064105dfdc825208029ab008bc0853e08495370000fc803090bcac0024080420500039c80740840a5300004c80f44f938c00241e99e4001a4e697000180805b0f01ab60801010000074830008012082d87100015c800c0829873000654800e20c0680024082ffc50000a0805a08e01a70000148016080001fb2ed80806213022c0012080002507e7a8817e3b0cf400320629a8001601ad6c000608005770786008014190058003408000470bc430882216bfcc00061f8ea0000201d54c000a0a2378009e,
  0x20000054da0e0808e02765401020891c0018872f05000066480c4012608008050023d8801e0801147090e6c806c080c8a1000154801c08008e11c223480020802ccf003728803a32b8e4003e0805e2d00fc08804003ee08002c062bc000100ab96000245005c8003c080033700d7a0822a071a4c000a0829e8b00055884ac08006d90483a0c1c20dd3ec000c097f94001601c7b8007808007370560288036184a04003c08064c9000624817c0c47ec00700210fc0002031fb800122e10e4003408076550179f480442e7354003408d14e900005480420800185041058803c08054d100945080060810da70001ec800608006df008598800e080134f22edac801204b06800283bcef8003c02c73000aa081e0b30014a4857604c450027001eb3000540800137012928802808003b303c85880020db8e400b8080218500078c8006,
  0x80336b0245d0801a086801700002c8042122d580012041fa40012081181b000230803c152138000a52793400e408b34df0000248006c0ac50003008cdd3b00009080243871c800e0080030534bc8881f20800773007904805a419c9000160a5bbbd00000c8024080357d007ca4802a0800685003318803208180e500233c804605764800980805e1b0059a881d408012af000c808414080392900d828806c0810e650050808034083a3910001c88018094ba80036080025105e8b48008080051b1137bc801c0800257237f0c800c37e90c001210000e508c3b8800619f92c00120801d6300b5f880140cf560004e0800241080031d009ed500660393e8008408000e3229870807c60a878001e0805615014ed4805437c68c005a040da0003208004cf69415c810e0805e8500f3a0801601e0540056080ffc70004d88082080425300099c805008001f3026f8481c00802777000e348156bf7138008c,
  0x575f1c000c0d9524001e40b7680002081b42b0001248088080f137000ec4805a0800017080074f11be3100080815d730000e080042efb7800d408393d90000d0802292cc04045088b75c02f408013df009a5c80561c7bd8012c0801cf30b0120808804f290008a085224002a025c38005a08008ef010734805a0800e7d024540802a36941400260eb96000040800bb900cdf88038080134502c6c8800408328d50002a0801405fcd800180802add0043d8800c2fa350002827b4600014080115f00174880183fe5e8000a6cdc14002c1ed0b40010131ea4004408113ad001d0c804808000e3045334806c08002f501433c80480407fc001c08043e704265480324a57600058041190012c0801dd700205883c22557f403ee082a22d00058880020804adb040b14805a038a400040080690100e340803208007c3001ed480120265780064,
  0x89a75c003208005030038a88052080006b080020913e3cd000e2b61d801c6080a279009edc80e00800107031b04801e080399b0556a081f602c3640038091899d0000148028bca804004a080016f08002570765e1049608013f300c39c807a08066d10008c08046080006103fe1c8014097a349000014805a0751480022497a8400362f56080056080092b02fcd4803608005e700ba708016149664002a456f9000080800d8100eb0080529aa5bc001a08007731b74a880040801609068520804408015250185d8801608051a301eb1c81a00802af103fe8480f608050c9020ec085a60802b4b0137cc819207fc70003a813d1400120801fe70eff288036080380b00870c8062080067900764880940800a751774208006080170900144c80060800dd300ddb8800e43d164001c081630700057c80120806241026250803c086718002c072e800012082d1fd00005c807e06292000062549a4009c08035b70004c48028,
  0xcbf419000004805a74fc18000a08004cf0882e48762080a8e50002708006080121d01df1c8006080019108002d7016cf90006088229d00003c801202e0c8000c080067f328e3080024a2e1c006606e56000760649d400240800bdd090e4c805a0802395003f18800e080390102dcc480f6080c5410007f08046080032bbe31dc812c2db5bc003214b6e8002408004a30f48a0801e08011ef04556c802e08058f10049988002075fdc00061171180054081556b0000b0803a0800071027984803208001f71d1988800a08228c700012c80a8080a597002acc801e08004ff02d58881d6080076101c024809a080762d004de8804e080022300ede4840808341e9000174818205f9980060031fa80060080c43700494880040800a632ccc40803824af90009645a04c017208007f73ecc40802028c480001688e93c000e0801231002848800a080409100525c807e04768800060aef9c006e02d140003a,
  0x800fa300c008801c058da0002008008ef00d8e080781206b0001e08009c700535c808214b95004620c47640098b450e40006560db0004808041770003e0801608000c502a99c8036025248001408040430004a0803608004bd049e0480b20359d000720d1b5c004a080026b3a59b8802a0802303014bcc801c080035b03534c801a08c96800c6045734013e07f0d000a00800359023cd08026080170f016f64802e080147500175882546f74800270080183b000c2080c40800c5b00d6388018c0763800242d6ae0002a1e144c002a1e22080134081997b000170816e08002650b875c8046284d180014080069d112f00802a029e64000ac7fd58001e08211190005dc802a080055d10ee588042080019102ae4c802404986c001ac35168000c0cfc70001c080175d0b47f8805c0838000006087ab3f000124805e08086a7000b88806e,
  0x800b7b00286c83220800d3f008dc08140134cc0002e03690c001e080010f462a0880320807673000d34803077f5b400180800d131dd24480d00805bc9000dd4803206581000120800d8100721c800a02920800420860dc002c66bedc012408036bb0007bc806c88f50c0002080003d0ddd38800a726a8c0026080954b0031188036088a0c00d00c99b400020804eaf02f638804259b4b400460800c730140e8803e08e4f55000014800a080039706bd7881860800107186c6c803e0800cbb0067a0805808074fb010590804808001255ae460834a080010105057c80ae6f0bf001a8080004708000a7254be100aa05827c0052d3bac80054080763d001bc0803c20fbf80006081832f00132c809211dd48000426ba70004a0cdfc4004c08c32d100006c8158cfe47c01000800c95002c6480240512340032080010d080011b10b5f9003c348cd0001c080d8fb007ed88020,
  0x8007377c5e9c803a0e196000145ccc68001c0802185009fc080209a1780001c0803ba5027f788090080153d0590b8803808004c7032ae8801e02cc0c002a377008007008000c50582d881d602e8040226087b0af000150802616cc54000a037b90008a279c8400420801b73056178802c029b00005e080010f249b1c80140804dfb03bda480760800611580a7083661f9f14003e356648002a80524c00240808fad0008fc801c02a414000208016930108b080040800ae7073098801a027fc404d2b5767000b408016e1006dc88008080002b08000650a4b89002408030230012b080a608000bf015024802c0886c5d0000a480220802333000918807a0edaac0012080c2a7002090806a08002c5023e14801e0800827018ae0801a082e6ff0005e48036084f40005e043074001208000b5080013732ad21002c083fa0100005880240800b2d003ac0804e080ca93000164803c45b98c0054,
  0x800ddb00e9bc816c08015430036cc83540801c190009248108ce256c000e080008308001850431e1005e23a09c013808001cf01260c807208005cf0d227080020800e7500215c800c080e0f300770c800c0e846c006c0804a3900d0e4801647e9c8005650945c0018082973700020c801e08000bf080015b067241001c0809931009e28801408024f5002660808408005ab33ba888346080103900686480ce0385f0007c217098000208015f7027d9c803014f824001e08000c1025258804c0803bd1003900800c0800bf5004d58801408009ad004c40803c927f9800d610b8ac00260800c9d0eb3d0802e20a7bc03fe084a2850000c88030120cb800c4080008b1b67b0800815e60000160802f0b01176c801a08006a1022f60803a0806b5900426c803c080846100c8f480aa0800a31004ca0838802ee30000828fdc00004c2f988003c08109670005408074080dbad0001b8806c1e9200002a116f0c000c,
  0x1fafb8004808001750160c8804e0800359070b84803c080047f0679bc806208006fd0025f0800c0806d93000c08800a080011908002230e38150012072ae0006e1a63bc00040802903091b3c80480cce940008031bac00660323f00010055050003004c650004808000fb044340802c093decd000038800443fc2000d4081998025213ca84000406cb04002a0811c8000802693800be6c65ac005608005930206808058080d5c7000450808c08017950ab868803a0811c3b00012c800c081de8d00087c801408024a101d38c80660818a750008d8804608034630048b480600641f400aec36b10005a0800805033d8c800e2cfa4000420800cb31c8514802e080037101572081e808007bb051bb080040807e29000228801a0377a400168f22a8001e08018d7188ae480a8080055d00bb7480840cd104001e080c917000f788018080002fd707488050062398001e,
  0x8004bd02bd2880181e74e800146fb0c0001808007c9002cf0802e8c5f5c003e0f2198007011e278003c066660007aabcc940072646288000462c88001e208000fb0800617022b950096081984f000530802e08003fb017a84804808014750964bc8236097bc800f6a2ffd400280253ec0026080f751001670801c080055d0305e882d0080332b0008e880f0025f0800a40a16109000010800a080139f28c4dc805a4d3fb8000889b5c8002e037efc003c0800a6102706c80060804b13000828801a081716d0018c4802a080add10003b080240804a8101928880060800c2506b12c8040080011908fab4802a0801f850611e8802c0800f29144a70809a01c1dc0236080bc8f0035f080400806e7b0156908038708ce0001e1a18d400421000565004f60801c04fed800740879800072080686b000fc4800c080012501129c815c08164030001dc8546034b400034,
  0x8003291f94f0812c41af68001608002a504caf4808a12763800480897697000078807a01af0c017e1c18c805d808043cf038d8880160958f2700002480065050b00020d03c70000c08025190032d880280804513000d3880380800a93976568816e0a1ac40088080006d080028d04fac5001e0801b31000a5080662dfe940012080222500d9808014080011b080016f0994590012239654005a15e180007e07658c002e080035b0061088044080481901a4e0802208186b30002c4806040017c001408d84c900002c808249671000380801583000e00803c0c879801ae045dec006e2495b0001c0827ccb000108806203aa5c00ee08001cd03aba882900800167af553880b26481140084094f3d100000c806e080062b0030b080242ec3b8006c082ab9b000310808808013c316bf6080b008000a713da80803408004cf02af18803c63daa000fc0a600800f809446dd0000388250,
  0x6bbfd8003408000b308000c501e5a105960836b7100017c8040080a3fd00d53c80080800ab50648f4801e08236ed000f5880660d8d3c002e092040003008003c7073c2080063ce49c0068064054000a0800209dc0dd0807e080031d080058100df75001204cf50001e01bb0400080800107029414805208008a50059a0802408000c10181f88050369718000409355410000308098034840001e0c22dc003c080280300095c800a1040b800360800eb90174fc8006b518800018080946d00075080d2062904006608002e7019e6080a2080115f2b763480c65626b000180805afb0011a08012080c09100042c80c808023b1021b6c8048080244100514c806003e7c4003c08067e5000a64801808001190e75fc801c0805179000b4c80a83530f40030080249b000d44800c080042d007b0c8012081d8b50001b0802c0807b350027c8801c080009d0205808020080283f07eec080ac080771d006ee88062080a91b00032c80ba,
  0x800e270f70d08058068ca00014087e5f30000988016047cac00260644c00052033dec0144083168d00005483300800e3500a2e482100800fe9001e84819208005b302af30813a08007510e227c8072080114700735880060f3e74000abfaa08004408003f50110f0801e0808e6300479c80660800e9b3185d880184765d8002208002770f5724801a0838dc5000040804206496c0030080102b1be7a4803008043e700042480160807d3f004530801206ad4c008c038f54002a081bf37000340803a08004810a008c8026080246b0dc48081fe01ace402681edb5401a4080b791001cec801208a5f3500001880561fa92c003c08005b303a774809018463400a0080c09b002f3480840811d6700090c80060800aab0121b0801e2d6f54000217f9b0001202317c0070019b9c00443720bc003608001d3057838809ac634ec00362236c8009e1b25c4026a,
  0x41d39c000808006f709c02c8040060114006008421610000b4805008031f7052724805a3421a0003011c180004608007455bdff481e20807151003c50802201f92c004aa359b800160810ec50004ec800c0be2540002d4951000c60800ce5002d5c813e0837dbd0000c880520801e0b01d274846a0800c5f110450802a080428300fcf4801c08017e1013fbc80660800cb3012588807e08008e9696e64802c0e80ac000608e8bad00002880ca0800c31002e14803008006d9006e648012080189b0daf408042953d9c0060080006508000e93dc5fd0014038c0c00460e81e8003e2e531c01fc080010d78fb7c801e0801543074838803008061c9006a08801407ba300042080815300d61c81440875347000134842635978800160e07b40026d1d9400018080c59b0069b0803c080217d09a6488004080021d080033d008e51003c081b257000468809c02f9a000740802af1036538801e0813ba30001548096,
  0x80e7cd0002ec80040800cb5098844800602be18015e11d1ac00120803aa5002ca88088051588003e0800293015194808208000df08006490117d90050088168f000028800c0800071080008309e901001208003e501b4f4803a09c468001e0592140014480f2c00c402df0c008002686c00f027dd74008a080048021c081191b0009b081900803be1000690803001d37000068b830c0080096be1b00001c80340805c89002604808621ffb0019c0801247022218804e0801b4f07c884801a08027af007e88801c0804541020cd0806c08000172cc65880120803bd7018f3c800e13fcd80016080275500c0cc8056040f60008e02f844016a8ecff00022344b8c00b408011d700f804807408010a50084f480120474f8003c04bb0004c0080014b018780801a082e92b00031c801209d2f8016008073df006228810e68ff7c00c208002cf007c5880160800251019014800c,
  0xb943c0072080056502e02083e0081fddb0006e0839a0800a1f02298c8038a094ec000c0800c07013b64800402f9640128080007f0413848016183720003c3548b8002408018ad00daa080660805345000b7c807a06692000c0080025f02d1a0801c0b6ec80006141534001e0800137025920800e1628840028080026900a74c80560800449058c5880421c2d24001c0389ac002a0800b230177d880325775ac00104a0574003229e55000ac0800611197fe88104902e3000be53d8ac008c0801c8b0c16dc801604773000ae0975ef100000c80de0804e370007f8817a6747cc01746d374c003c104154027608000e37e40c88044085e7bf00007080607940b000060815ee90001f4801e080007f0800083069899001802432800900acfb6d00000881d8083869b0000788008080ddab000148804642663c002c08004a9009cc480068714180006,
  0x80ad3f00462c8044080007f03f674803a0801f1b01eba08020b09aa0002845a47000963c6a2c001208187490000c080de0916a0500003c80f890d7140186d421d801180675d8003201b8bc00341d1a14000c0803a5b00f48c80201d22bc0024080114701606c802a0801163001678803407a1900036085469d0002ac80360800b5d587b9880d208006c500b88c827e08002f5005de880120b9c0c005e08078d3000fa880560800cf703d75480462078a0011c0265b8004803f92800ea0af2f400280811b63000264801e0839d070000a880ea0802b270673d4803e0d4618000a30ecf400240800a3172b67c80d20800407003a98807808024b50244c8804a0f24ac00a82a7e9400a8080122305ffb4808a0801625010cf08054045868002e095b74003e0802a13016fd080400800259045b1080360800827002d5480183faa4c000612cf180042,
  0x98e5c800b85dd128002407d6d000600800fa302a030801e080006d080008303af5d00481b83f400c811218400f6b73f2804f238c66c00400800abd004a7c8018087aa40012080046311a990802c24fdb80094080006708001337e9211000801ae000040080f93b000180807841b35000060802069080ebc8014127ec4003a08003471d4fd8803c080eee1002eb0804203e99400d2080072781ed4880060800713637c5c801408058550187f4800a62d900007a080024b098b6480e807e45c005a0800761004728803c080044f0094508018080183707f6e0802414ad080060081d13d000168805040bc0800160800b1b9358a4802404aea40002081a2bd0017c0804671fcdc00204b4d2c000a0800b476bc460809c080014b05605880780800dfd0d006880600801fa50065e8810a02b6c4008408008bd14ea2c81420a2e8802660c80a4005a0801d3f002f38805e,
  0x4a564400b40ae12c002c08c96b900001c81260801af30e9450812a0800d21037e9c81d60ac99000a2080ad050018bc80a00804297025ee4843a08002dd009458805e6caadc009817d61c001c08004933e3bd480420801bd9000810802408090b9009a38808c0364700064080004f080026507852900021abd840016024d98004a120d3c001e1e3088002a4f6244001e0800e3503ba8880365f4d34007c043b3c0038d3ce34007208014450056208022030fcc039e0808fab0067a08016b1824400200b07a400120800c77076cf080340804603014ad880660800971582234801a08bb96700002880220801d751058f4801a080008b08000970a073100b2081427f00393c81be0ef9500090068cf000606af690002809a6e000566191440058023d9c00020801db30a0b40810208000b305c78c82520d1068002a1b7ffc00040c6774001a,
  0x863bf8002408052930096c0805c0ea218002a080006d08001192f081d0076057468001872e53800180809ba10039d880540d6d40003008015250221a0803e2cb01c002abaa790001008016eb220fb0804408121210000e88006081d7ad00018480a6080010d1839908036af8b64006e080337900b7b880422c135c006c081e7eb00173c801608093d7000b40800212bb9400a608004c10d4d9080a208a012100003c800e080015d04db90809408105a10006d883800216b8014a0834ec01b001d59c019006273c002a286080006222b0dc0040080158304a4b4800e179f60001808028ed001c30802e080010701eeac80064fe67800360800bc371a7bc800e08001cf67ff00806a080013d073e5480240800c2502274c804408001a5034a5c80340aabd40006d1602800200250180070139de8002c0800a750055d0812c08005b3003fc8800408002c50b55f0802a,
  0x8aec53000034800a139338001a080044908006650064fd00342b4a6c00e40800c9d506424801808017d5000d74807a02cf30000a0800bb70151ec800699b3d000126b3c4c007808001a3080065500a02d001e46d9a0019a0803c1f009e2c80788a9adc008408006fd1db99c805e08e5cc100001883da0800acf01aa2c80be08002090b5248802004a528006008012470c7528802e0ad70c00064e11a0002a20706c0084080fdc9000204804239abc001c2080d42700468c807a088a10d000128801008072cd001b48801e08005d50f7eb480840812e050007bc80140a6d74000c080132700f70c8042594220004601a274003c0817e310003e480d40eb85c0016607128002608054c500715c80480a1f5c00060880137000020802a1e094c000ac851b8004478239000060845f9b0003f480d642c2b8048c17b62002ba736f7c000a08001b108002ef0201490048,
  0x1a59d4004a0800b57010fc084e408003d700d6388066080134500386480141b45ac001208005b3054a608040253da003f050cb800038197ed000161c578c00500801b310085fc80122c4820000605e2d4003c53e14400a8080080f007444800608027170292408006355d7400a0080b5ed0003cc8014080207709c64c802e0800c5f002df0803e0800c9500c9448016080ca8d005dd8801a0800fad2edf9c800c0800ffd00574c80a82730bc00a20b5c2800b20de9cc00b4944ae4022401a09c00180802d07098d448070030d140012124860003e53f16400580801c4b001ecc80020801475194f90801e08ed47b00001c809a7b36000042099e68300002480561784f0005a02658400a83cd874045001b5140094080028309e21480180261e4001a3102e0022801e170002e080015b01b564805038942c0054,
  0x18791c00b80800fd90019d4802a0800a67001ad0801209c20e900000c8006086c0cd000120803c0825e1f0006d880480803605001e78803008392cb000678800e3d4aec00420e44d8000c13fd800208642990000cce6178002408006f1004e9080140963c800a008086d1000408800e152a7c008208091130007388066c2a8340114080568f00819c80020800599006b508060081341d0005b0800ac8ccac0002080009d01d6c8800492ecb00044218558001e09a71403d60801a11001440819e1ac0dc00020800859004600808a6b32fc002420fc5400880ad214003c0847a6b00003c8078080a17d00155480440802b6f002a3482980666b4014c0800175015bb4802e08082f1001680805c0801639001fa880120e8d140004080fe4d0006fc804e08008274e1800802a0a101c003808008f5008da4803408011c3044fc48002061150009008009f50908f0802e,
  0x19899c0120458b5c000edc0de0001e086a4ef00004c8082081d4a3000c6080a40840f130001e881720aa5a400860819aef000098822c23c19003980802c59008360802a08c37e7000014801c281934001a0809a25006560802e080011b080059500fb05003e02fed80178123d6800cc494e80003008001251c9260805c065d5800160800b9b0dc05c800806493c0058080103926ce74802cb2c054003608028df018fe88018b1cdb80012083e30b0005b4800a080005908000b50af231003c08003050068888018d04f88001408001b10c1780800a09b650500000c800808440a10000f4805a64f0e8001e08e0771000044847e081e8b3000270803808000b513cd0080fc080094f002a58802a0800e9b01e034802a089d62d000020803c0805e9f00d808804c0804a6b002a3080960a46dc000e38a208001008036f70009d880f80838209000098820a0804bd9003ee4807c085344001e1a43f0000e,
  0x8082d500144480420859189000190807c2296080360082ef570001f881dc080637f016340804c0821149000078806e0f2b34000a08000e582b97880840806bdb0021f0805c081f9db000428809608339ad00005c81d4080337300325c8118096398700000c805c0aa02400b808004e1044e5c804a0801b7300bb28801008002a502d3a880180ba94800260836ccd00026c806c0951e4d000034800c3381140016234000003e0800abd023044818454b814030838d65c000c1c6bdc0028080e36300111c80203c1844001c08004ff0051cc802a0237d800500811f75000ec8804208019a314b1b4806a08067370060c0817602536c01426e7b70021e0d45b40010080220f000d7480140801949001204802208053fb02aa3880080800b6f0f1f18805a08012d10039bc803c2f9fcc000408041ab008664800e08016690c06c8801808007eb0028d880660230d400060800c837fd1e080120294740040,
  0x3c1228003404da00004a03db14001808013190038ec803008090fd00196480043aa7e4006008014e310e30c800e0894e77000038800a08097150013d480060800053178ab880360805f3500767480ba08003b908b5d880dad1dde40024080e77f0016f4808a08015110db3988070426618006008007ed004218802a08063b300042c80ba0fe280019a03af7c0502080077983dc18804e1cbf0c000208003f108007b5006159003008148af000518800a096dec002a0c4fe0000208013f312441480880803229013d4c80066c75c0000806dbb0006c080011508001cf011c3900a2081755d0001e4817a3756e0006c08001670f2408803408001c12446e0801401ab58001802ea38003a080f5d100078c8060080162509500480246cfeac00180807673011a548098d22044006c080125f162acc8034d6833c000e08010af004990800601b40400ac0800043080007f0787a50048096e4c100000c8014,
  0x3d616400060810d270012a8803c080051762c340806c08007db00e3888038080058f02a568800608001eb013354801e08007ed068ad0803008006a304d09080d008000ef080022302cf11003008001f3c1221080420800655002874806e1bc310002408009f51225788084d6ba6000e4023c08005215069c01a608004b100eab883de3dfbf4005e08084650001b08038080867d00bb0080d008abda300006080140800943147118820e0a7fc4003e0805723000aa080042ece7800380809e81001b58807058d118007a0802a130106c48042080061100a0f08040b86e90000607ddfc003c08012b906acd4804a08933fd000038805e0800a7b02cc34803e080157f301100802808006cd38c7f08036146844005608000e9051f688012036cd4006a3ee020003c674958006c08ac4b1000030803c080089f002208820405d6f006b00a145000340349f80002080097117848480407ec0b4000e,
  0x8016d90abbc8802208009eb00320480421e91200054474858002a0804b490211ec802008957c0006081f369000098802a0ff58c001e22e9580082080c1970014dc8026209ea800a60909ff300002482940aa41ef00000c82f408002c5a0de44827e1fdfe00004022638000808027b9002558806c0800dab0935b0805e2653d4001408001a3080023901fe5d0096084e200030080006505bcc080280800b8d18a65080e00800233080041b0274f10010085b8eb0000f08102080263b001f1480060800047080043f0a548100b48a0fa800503f0ec8005808008695ebfa880202006680036080a5dd0002d4803418a86c002c54f2b40036080411105a25080780bb700004616d34c00200804a81005b048184cf348c01140803bff00126c85121efb200060090c6e1000020800608110810013dc8010068664001808004070ed4bc801808000c10473048018084807d00009c8026080b069000de8812a,
  0x2ac0a4007608000ad080014b1d7cc1001801a370000608d420d00003c804a9e7d100090177010027c041f4800ee081b9fd0013148030080064742660c8044422ce4028c08000594fe3cc802a30b7d8001408128dd003d008088034c50000208032e9000604801e0824791000190800ac9c804001408009250044fc80be08001150217c882960800a39019bec80280802905005b8c80922e7258002208002ab00e5a4803c03a89c0024084d4730000cc80020827c9d000190800c8ed588004202f18c004c080204d005904801a08060e9000f2880b20ad49c007e236028010a080017f030124841208427df000090804e0864fc00080879ac00180807fcd0097ac80481ddf04001208002dd01abc0800a080bf930050ac8030080089f3caadc803e85603002680805bc9000900803c080570b00a4b88020080d7b10002a881600300d8007a0808551000e5c80460801a8901c3088050,
  0x26792800280800059091218800c080062f00303080a80800e2f073b00803202d094002a08242b300008880d6080058100377480140800133294e54803446cfbc035a71b4b802280802bcd0036d884a4043140000e0de05c002407330400540802c41001f948006074bb8001e122aac00660865c410000a08034080325d00079880140801e250659b0801e8a844c000610d2d8002e216f54001211e5a80060080146b096df880560800f7f0073c48018060f5c0024145d6c004608009c707f7588206133a5c0084030e54004e0801369001f78800a0800727013e3c80bc0800b89038e64845608000a3080011b01e19100480815e35001a6080640311b8001a0801c8b000944805234fbc0003c0826b85000438803c08088eb008bb0800e0843c8b0004ac8006080bd410010188018c1cce801e408100790019b0801808010bb058080801e0a1fc4001e0284b8006e,
  0x8002230a8ab08062096dc4003008002e3080038f008aad008e0801da5000d508032080074f1c436c804c92e434002021eb3400120800da3061db0804049a8b00026454cb4001e1dc9c8003a080373f003e0480680801e2b01975c800c080592100063480b8080008b080010f0290650018080035502082c8080080303b002b0c81a40801d690075bc847e0850c29000078800e0804291007a54827c0800295a27394808a0808d7100994080820800b9921da1c802a08001c90d29d880200804a45002938800a080edf50002f48042326b50001e2c9964009c082791f0000fc800e080028107bd00800a0800e3b029a84803e0869f3d000050803abcf18400420800b150098e8802c085438300026080043edeb80020219de80004175fb00050080c4f7000430800408005117a0e0880140807c1b0092008006092e6c00100800455007a64804208004ff046d7080260a6d6c00a0080563900612c802008000c7080033b019065002808002a508005990053ad003e,
  0x1f6ec003c0faddc001a080002f05aeb0801c148a8800060419f4005405bd1c004a027230000a08004fd027bac8042704358003c0804f2d001080800e2b05c4002e0804531000678802a087c58500003c8066080044f1038188042748014007a082caa900005081f809278000d008495c100012083e40805c770004088138c9d2180018030378001408001e700daf08012083345b0003ec812a0800f170019c880f808020ed0286e88040085ad0d00004880120800c91017afc80260a262800180802485000f0880f608019990503bc803417918400081b5cbc006003b8f40010056ff4001408001df519fdc810c15bacc003c1c611c00c80f3cac000611c110003c27e708012008263b1000538820e0806b5f00315c8092130d4801fc4f23c00066082701d00072c8032070610006a08017b31eee5c802a5f6028000c,
  0x80044507b2d0800e0801ad502881480240807663005abc80fc08019ab02b37c807608603410000488084d97a6002d0080005308002d704560100ae05ab64000e0c5e280054550e20000c08121b70003b880180321880054080159b0015b08082080001f0f89348044416504007008004cd003a7481500800ed50021e4803e080010701713880ae080674500a01c809c0801a0504de04800c01e91c000605093000ea080085f045c1c801c195474000c836dcc00209670cc005e08024d70009908222081799b0007a484c43c2b1c012c16057c006008002c5129d6480460803cd10005a080320800df3040aec8016025dd0000c236328003601f1c4000e084c913000070804c13de08000c029f400002080082901f5ac801210c688000a08022ed00729c800c1a396400d21515d800028ad604008a811d30007e01dc0c00cc02558c0070,
  0x80283f020ae480720bebc000240800827024888804a29a29c002e080023b1ed368800208233290002248046080078b0b0b38806608001fd2ba484804208048130053e88002ae92fc0042028160002808015c1029a30804a01b014004e0800dc9003b60802a6925b400ac0ea384003808004c12eef6481cc08005ad04a04c812c0a18ec00320807f87000370816004749000600800083033a5080c2080158f00482c81720800455222c18802002300800220800551d7846481280801de101f1fc8012080419300f7f0801e8d622c002408028970b2c0c801808069e30095d480100816ee300032480845205e4002a080002f080003505f221007e0ccb4c007a08035d5000af084243b1618005c08019c70c64908006d9fc64008e0801fe700070880084ac73800040818ded000b108006afcd34001a0248f0006419258801140800b7b0099c0804e080979300162c804a0572900010,
  0x803c1100451082460800f29003bd4800608001fd011588802e850ddc00300800db70a785c801a32b8c800a6158c94003008000e519ee0480140801b830031cc803a0800175080034705e921001208008416a39a4819408017b300e24c8034044cc4008c0509b40088080005308001391072150008138f14000a080002f0bfa60801e0802d43016d1c80360802e9d00a5d8802001d5a802d02efbe804840806839002df0800c168c18001e0800ac10030e480bc0800f4f00dbec804e5fada8000c8119100022080023b0e5a6480240806ff700567c800e081764b002a2880063365e4004656a09000786b4720001e080077901c32c801406d63c0076080009d02b590801e17a1a40048080075700c06c804a080043f4540f08030102650002a18277c003a08000830248b880260804dcf009a4c800401ff8c00420267f0002c33c93806b40bdfb00202080c4cf0026c48024,
  0x229100012035fe4008208010b10014b8801408001378d532080120802e01013b1480b20800b89015558800e5b6d9c001e080013d242b40800601a3d4001608000df080047f0216d9001802788800060811d3b003ad4805c5865bc00e2080019904f8f0803208004c710b76c8186080c7fd00076080280f9cf000f21e2f6c024609cca00124032c280032025834000a0800595175fe0803608006a134c0a480ba79998000422c4714009608001cd00ba90832008007ebc98fb0801e08003fdaad854808a0902c0004008008710372c0801a08684cd0000748070080333500369c800c09c78c000c08000c7ba9c0c803c08669c500002480a8319dc400aa096ce000160629f4000e080138b009958800408000e307e87080420d7ae40060084964f00045c80d808016e524ab6c80982407c400baacd10800fc1e938002e608332e700018c8032034db00030,
  0xfe8e800ac4263c0021218953c004e08225fd0000808048080009d6be190807c0d3a88005a91d97c011c26a4640006080823300970080040951177000018801a08004bd23bce4807e19f3a800dcc6d89000a40807807009518805e08149a70012cc80c008155f300057c811c0801ad7004ef48090080059300415c802e080058100e5f8801e083729500033c8024080020b1e822c80262c47b80066026e34002e080013d080051701ed2101f244d59401be085dd21000080806c080d1570008388010080011b1ac2988006088506f00002482180809b6f000eec801e080003b045d30807c0801e4d007608808c080da15002c0082ec082546900010880a808000d317a8b880540875bb9000030802608063430179fc805808001e7018114802c2b716400181eceb4003605dec0001c0800095304788802c080215b008b9080ea0800ffb34d5cc800a061398010401a2400354080586f009628801608aef13000024803e,
  0x58f1800362d191c002a08006fb0800f880280830c830000a8801835aee800b019ed48025ca86720010a087e3c000628a8c00040032ac0001a50152c001e20977000160802a2f00695480667b64c80026571ccc001e0ac8d000160800d210fb5ec801808008f5003b3480c8080146b0084c4802e080031d167bf8802647b214001c080260b036aec8026cea9080016082097b0001a480c841350c0432080058f0389d88082080025f0110c4806e080026b01dcc880129951f4006c08004cf035f5c803401a814001e843a08003808000f10db1e88046073314000e08018c7000e0080d008025d90050a080620806e9f005354808208002f500f0a883ae02c39400362f90d0003006201000480802149005ca0804408015c1006668801202b4e400fc0dd5e4001e080055700d3008016019efc00540802b990c945c804a,
  0x81890d001d34801208000b3301e1880142e8080003a08003b9221dfc80120807a150049c8804208011c33c1d1c805a55683000681398a001062aab8400546c8b740014080e63900045480100803ebf0025bc806c0801b6b08835c80a40801c090114948030083d87d0000dc804608000a308001c90174a9002008034450161d881980d4d2801de080ae71002c04812217684800100858a80054080066508c3a081b20801073000f04812c070ff400242291bc005e0800b8d203a60801204a13c003208024f7050ac8801c88b5a000a208004e15152d480bc07252c00ac01d7cc021e080121f088b5080129d8244001e062a70007002b350006e0897f9100007c800a080009d036720801e028a0400bc24449c00be08002bd0f5af0808a075384047665405000ca5bc314003e2c6ea0000608000617c4c8c801c236c7c0024080358106af8c800e,
  0x80387d0014388006b532c4005e0807d53000270803608084910020dc8246063c48013e08006a30097ec8096148170005c089a68b000068804c080399b004380802008522350001c0800c125348002e02970c00026e8f88000c0806371000890806028d1b0000a081340900030c8018080018583ae3480a80824e0b00008480b608077a7000950821a095b37700000c818226907801000808f230004c8810a0fedbc00c608ec8c100005880540728f000a6080016f08001b100f4a5007a01ad1000840800679006868801c080043f00447080121b681c00021327e8004e11e244008e081ee17000690806619f37400480800d13070b24806c03831c02bad1abc8006615180401f60802185001c50806e03183400ae0801a87018208805e2735dc001a0cb348001e080aaef000874808808000e308002b3034f2d00747f411c037e0524a80036280b440010,
  0x42c07c002e028440000208023350007e480a00c43ec002a080125f006828802a0800c7700b6648044732304002e04557000660801a11002544801808004c712150c804208316930002d080505fee700058619aa000d20806efb00393c801a10ba78003603914c00220800bdd0676f881c25ad38c003e7bdf280172a9f56c057608001610dea988038025f18002a0801b2303a534803601efe800180807a0500023880780801f6700f0888018037f5800424451b4001008053150003b480560800335064028801c0800115080017b021241004a57c364000636a4e00010020e80009c15295800505253c8001e082400100033480720800347080052f0094190004050e80002a08004093a616481bc0802eeb0581f480560800d8b00a61882da080004f0560f4800e019a48001c0345000032080aa4d0003bc804e29ae0000cc080271700c7488018,
  0x8f519c0012032fb003a80806c73016d60806a0805e6900030c8008086920b000184804c0950ea700000c808c4c1e0c0180b38a5c001003ee14000608001d301a22080200802807000b20804e058a8400040804b0d0006e48026ceabb0000a0811d35001d94808c05c84c003401eb1c002447df2400900ea62400720800565002a9080900802fab00c4b08074b2fac8008220c8740020081cd9900017c83e8080055d4a60dc80e00222bc00ba080032b03ee40803c0802ff5007c88800c0800755017150802a2803cc018608000b33e6830808205129401ac02de44006008220e5000074802e3452b80012d44c6c00600800fd342b19c800c1a589c00124256e80006d16b1400060221a0004e0393fc00d80801d4b0aa73c801206bc70029c08005990492c8816c0788a001dc070e6800360681040030,
  0x8014b703bd048184080a309000e3480383a26dc000c080102b000dac80580334ec04b22e506802be03a83400b408000bf0164bc80487e056c001e08031ff00bfc88028077b3800241000e0001e0800167044994801208001750840c0802438cce8009cc69e40001843929000420236f4004a08044a100038880d20868c47000074803a0805b0100b8e0801a0338d4005a03ed080046042bc400720d9848009806ff28013208032ed01165c812a9427e0043461f4a80154080490d00c69080320969a4005408907e100001c80280770dc011008010f1011bac80360cdf480028080063d003d088006080686b005f648008080848b00a934800c09963cf0000148102291160000a0b694c0018080154107e12c806c263b44003c08015c500486c8032080214900273880341a79c0003e080273708dc44815a0584d0015e,
  0x80108708af848188080c6cd000f74830a080082903e4188356080501d000f448064099d5f100000c800e08014cb007208802202df0c005c0503a400280535bc0024845e2c002a0801e130036f08074080d2fb0027e8802a054f740040080017508003e501e27d000eabc3e80004080034725e21080f808000c723e6a0802a0e0f8c008208008bf44ad988012d2164400cc646ac4004e048cf00008065fe00012080067f056c3c804209b5a8004661205400380b68dc00b4038edc00166bb5d801a008005510059a88082081112b0003248326080096b06b25881840eabd0002a0843b19000114804a080015d080023b023819002e2be5340092119c4800400c6618001a080040708006d30042f5001c08040a901185c801e1d6100002a0828c4300030c8086080040f0041e080040a0ba8001a0802285001714804608001bb00c438806e1a159c00243ce86c0054,
  0x93b683000024800c08002810a41fc80c80801b55000814803a0800b2d45159082d8080038b2fc38081cc246cd800de08029c301878c80420802513035358801a080016108003fb027c5d007e081d785000cf8805802c028000e08059bd0076e4805a080429700119880280a855802a00918a8000e080224b01772c8078082d0a70000f4802e0800e1716dd0080f00800d796c936080060d5a5c003c58a37c000206482800d20922f4000c08324a700086c800627263000a2080881f008e4c82643d4a94036c0b8754004e08128bf00083080280a35000006080049300a73480360e14c8011a0804ded0013ec80d20ef010000208005d103572c80300e41c400041e5664001406bf14008a080013d07a638800a080042701038c80de08005150f2a18801e0803a5b04c8e4804a01d64800340800ad90906008026080b84000a10bba0000e2d4eec0190080607900039c806c,
  0x98ec3b000014801c081eb5f0000e480c202598803223ed5ac001808076b5003a74816e080103d11002883507b10a8011e04260c004808009ef034cec80021111e800b40800e57173fc0801202ec0c0018d5136400180800935311fa480400800ffb00a02c80081063dc001c080008332447480e0080c325007dd48010052e9c000224595000040800223074d4880060802ab90042cc804a08000fb00e1b8806008001251d61b880a02abfe800080803b4503fb98802a165d3c0022226d40004aafa9cc004217486802680800da3008e08805c41ce6001842c0bc8020c08006a3025c0082a4080002f08000590991390098080283d01284880344f8f60001e09fe49300000c802c53ac4c000c080147100ea7480520801b83007230806e0326ec002a992f200006027e0c0040d8d6a40008083801b00004480249dea340046080006d08000e50230710072,
  0x808837010cd480ae0800a6700229880360be14c0002047608001c080410900c750801a232ff400040801c3d01f7f4807a2cd9400078080035911cbf080720800751013da4803a080585d01438880500800949206e8881fe4d6ce4052008005cb031dc4800e2fa400001008000c11499a0803825c6f0001c08210b30000a8801a08001b70e521c802403785c003620c7d0000a08006df0fed9c800e0800ceb0881e0800a08007f7001e5480ce0800167031fd0808208002f9077a8481c2092fc490000188032080051b0045348058080016700f44480300801f8506246c801e08036d1020238801808188750000a880d8080004904e1388140080ba0700147883a2080010d032384810268521000182eaaa000060d25a40018080044502902480ac080007f023184804279f518002c0825e5f0000b0804208000b30e89f48028080035b0e75f480480802351000f0c801208030df002058803c0806857004fb08086ba8e7c0060,
  0x63d1400050cc322000040a8918007208ff04010445d70c012c142ed405e8063134000609707f70000288022080029505181c80425bf1d0000ccc79980012081aa4d0001a4805a04a4c00138023430007a02d4cc004c08017a50030848008080152508e934802e08001392a72a8805a021bdc001a080064101dab08030085844500013080340800377098238805c0809517003370804e0802e03015eb4801601ae68000806e578005a198aac0046028b18005a0800be90487748002080096b038f20802e0280a4006608009c7053778806c0800f0b04b4208002080c4f10086ec8016084d1b5000210806208023e3008ee48034049bb40062083657b00028080540802dd30010888460081600f001188816e08052eb00cef4811027e13400ca0804c57032268809e0800a9900ec1480e80800167040d3480681be1d4005208033a3004a88812016b498002a,
  0x8062fb0154a880427926ac006608000ef080066501ec09008408031f701ec10801607512c00900801a87005f0480660800065283bd880b60801d5d0008a4805a0cbc18028c118e00010a081bb0900008c800a080020913b70880140eba500364080f1e7000378800c08043eb0013b08020080061100d6f08016080112d01ef6c803608051a7023bc8803e637b94001e1949c0007c080014b6ca1b88008025138007079822801a08be0e80142264354004208030d7090810801e08584fb00006c803208005a7014770800608005655a8074804e080249b0022e880660800265010ae4818a7230d8048c08466f30003908012088517500003c803208006d90050c8801808005515568b8801e0822e79000c04806a0800053285258806807e908009c0800125201700801807ecb0001008006df0ac71080b40a1ce800120800043080005307b835009870754c002a0259a000160801aad0019748056080158f0089088004,
  0x802d61000950806408006230212e880140800f670013c080181041d000360801db700158c80062ea76800780800119029d2880c408008ef071b20821204ffe4069608003d109191080840800971028fd8802e05db34002a0800d3f02866880180204d8004e041ff4000206df480076100001f848ebc8014965a4c006c1c94a400840c3b9c002808004ff004f44802608006550067e8802808039dd01303880a8080413b0545b8800c080336b00e880802c07af780024320320002a053b34002e1a6f70009c4f9e18008a081073f003d44803008019ed21ad0480a8081bc7300008481ce07ea6801c208004c7007c7481b008007cf0e2f14827808a83c000a080221b009c30802c080894d0008a880c406d3b0001a0378ac00c01ebecc0012080d1d50012988124036f900092195b2400400807bc700e28c80020802fd10471b880120376dc001e,
  0x80036d4da5d085520ad4b4000c1857fc00b4065bd4006e0803dab0008f080540806db100981880060801a3500e8f480280800b29a098b4802601f28000a8048350002206440400b0080404300d03480b8080fe9300024c8062080046930c448801e0807825001894802e08015bb0122408024080017f08003d7027be9000e675c1c0022080006d1092788006080493d00041480020800d8d09e408800406f300000e080022300c3348006304598000a78e2ec00e008009050141ec80040800fd1264054800201e068010208020b10542fc800a0ed660001a41c59c003608d7fdb0000408048,
]

theorem S0 : RSFrame.seg 52065342000000 52065342998764 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014110410410404414414504504514514510514510514514514514514004404514504514114514114114514515515515154115545504505155555555515555154515555515545515555555515555154555555555455515555555554555145554515555555554555555555514555555155555555555555555555554555555545515555555554555555555555555545554555555555545555555555555555555545155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065341991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065342000000 52065343000000 52065342998764 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014110410410404414414504504514514510514510514514514514514004404514504514114514114114514515515515154115545504505155555555515555154515555515545515555555515555154555555555455515555555554555145554515555555554555555555514555555155555555555555555555554555555545515555555554555555555555555545554555555555545555555555555555555545155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065342 * 1000000 ≤ n → n < 52065343 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065342000000 52065341991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065342 <= b) (hhi : b < 52065343) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065342 52065343 RSData.cov b hb hlo hhi
