-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065337
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:15.661043+00:00
-- url     : https://prove2.me/submissions/462fcf86-ab95-48c1-a067-36e6b40581de

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065337. Every even n in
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
  0x85cfc3000058807e08021f10bf84c801c087e0e30000848024080fb75000594800e080132700850080fc080004731eea88030a26a180004080033d005ca08002080062b00ab1c803a08191ff0000a8801e0806b93003894800c080007f080023901db750026080410b006c6881b421fc60025e0800287080032900833500321b3100005401d0f8003c08016b50b38a080a6080065bd4b7c484e008003ad024474804407abac005240ae6800921000e4002408048790124048004080f0010002f48014088df0100003480040ea08400424dbf80000e95d19400520800751037bc080684f645000100af0b0003c091b19f000018802c08046d302b10080180804c9300229080060b7558f000004800c08012fd015e3c8022080143b0fcc18800816aea80028080089b3fbb3880500a29dff00000880300803b9f000a788084080016f01700080c4082366f000c18803e08036e901589c801e080085301bbc0800a080116300da3480845f83bc1616,
  0x1abd0005a0800f4f10c17480340802b55011b2c824c080023b04c98c82e208005d10fcb8880500907e800220800fef011a248044187c0c00540803db500856c805a05dc70004217017400220804b1f006b88802cab39b000360820d0100037c8006024d480006191e340036080085d1c1260805e080f1fd001e0c82be1a7b28022209801c0002080100f012fa080760803cdd000a1480080811a95000fa48054080bef900437c8066ab97f0001c080d631001ea880320803c7102ebd4804850c7a40012d36160001008010510a1a0080380801a89072e50802408004c120c1c8801c0810c9f0001508020c72a90013e08000c529d4cc802a329600010c0cf5e8032c08005932fa49080400802ec103d290800e12f15400720801ca5000fb08030080503f0005f0801c083c1390004c880c008000ef013e48801408112b700037081720801cf301f5cc80f2080175d1ad0b8812402a5400014,
  0x8004cd08006b9004351004208008cb00258c80a208067df001d88804a1670fc007c01ccd400247c449c000e08001df1b335880040b46300014080f0bb0006f8804e0800c910664cc80460b7c00000c072978000208050d5012884804208006a11fe32080220800be91b5064805608005290034d08022abbe5c005608003d101b080802a04660c012c74458401061ee5c800ea0809f89000d2c800610bc48001e061b3c002c037dbc0022030450007e21ce7c00d80800607082f2c814008b3c7d00005c84c0080022d0887ac80260800eed005b5880168872140026080a31f009ca0802a40c4b4003a081c2a1000108803c7abda0007411fd380006080c9af00026c803c080018d06688c8142081b9fb00045080a8080313909dda08012080158f1bde0c800e080630d0005208006081943b0001e480b8087aec003e17d1b8000606e8840090080181d0035cc8006,
  0x81399f0000e48062080cd31000320814808006a3446af08330d4e830029c08128cb000388802e02316c000e0800059080024b147401002a08005b30031fc80062de7e0000a0800dc72b0e6c800c08006bb08009a900246d001a08914000700806db700b5e0801208078d300be2c805605bc9000240800dd30026988064080107b009d80800e01b25400540800125080015b02959d008808001fd0ab06c80c608009070a1a6080480807a4b0042f0815c01ada801460805cdd000f448070d4907c02c6080095911f8a08322064fbc00020804e05007e08808802adc8000208053f30346b480341e1e6c0032318118009408002e7010a70803e080075100356c80040809f3700705c806872224c0052ccacf80014080058f0038b080fa281334006e8aeea0001c13444800660b94fc0008043c3c00120800239027cb8806c02bff00046082c5130000fc80ae0648a8041602296c02b6,
  0x800647044d9c8014082d1c90006dc819008000a308001850bb44d01a4070d4c012c082141f00006c80b608009f5001d38800a4dce5c00320d2be00084080042502d128803a08011ab1179fc801809408a300000c80140a94440096692c20004c080096b0722b880183c71b800440c419000581dd120004408003e5005128822803789800280800c250205f880182a0348008c12e570024c01aeb8037802b598001c080035f15fa50806e080039700b07480160800aa91eceb8809e08006cd102b5480280809aff008a248006080074fbecb90800608bd94900003c803c02a2c4002608007130a8680801e080008b021e9c800a08010e704b7b0802408000b308002a50469c900180808ce90061c8803c08359dd0000c0807208008296d1c34801a0800d13383a2881782fa948005008000610d4758807c0d4e20000e0802ddf00106c800a08043f1001dd0808a0800c11169be48018080006d0243cc80380c74d400ac,
  0x8002ef1a3a00800c08001a3018d0880a40813f870002608010082aaab000780806808038410254f0836475ee68015c080009708001192f94f100a408013bb2fee6880127d663c000c01e9ac006c08042e3012ba48048043394004c023e74002603f62000520802cb30152ac800c0805bb101215c808c100004f04a21cc01008002230fa254802a087cb6b000078806e08182210001cc811a080067f0288f880ba9ba6c40048183cec02ac08444e300025c802e08002d7143f708012080127d1a84f48006a30260005602fbac007c0acc44037e08001c108001f301c381011ad97844000e096260b0000108012744724002a080166d05438880240804273002990809a08000472b99d4803c25e0e400540f924c00320801f7b000718800c08004b115cb608048080015d3330d08208080011b02220080600817239002c408054041da8026c0842787000440803a080003d162c54c01e03c0f00008080008908006d9039501000a,
  0x8005b30078c080388c38700042080176301fd9c804008046c9000c3c803814b61c00220bf3b8002485c230003e08041cb0422e4802a0800107184000802e08003e51b867c800e080564d0006588018022508002208020fb0c1a04803c03cb3400203dc204000407ddb4008c59eeac00a608001b75be6f080b0080042504c45080160836f4100039c800208010c92666e080cc023f98001e080138b000cf4802a08016e1000d48816008008ef0104888218080011502709880360dbe3c007e1683e0002a0802d1d025d3c835a43f7c8002e2a1f8c00680801fbb003c9480fa0e6e0800721a82fc00080939f81000014801c07bc2400060800125bd978080080802335002cf0801c100d880068080540d005dc8802e080eb9d00111c80144dd01401fc08034970025d48018265c2c001a2b2ce800ac08005cb23a87080b616fd24008e080008b025ba88054,
  0x8005abb5638080240801e6d0351a880842e4cd000980842000006080057719cd6c800408008db051bc48006080a4e10034208032a272c4004268a428004201d18c015c0800b3f00e5cc80060804339038ed0801804348000161e35ac00a2058350005a080051709644481e60b00700516080011b7cdea4800c0a4f64002405013c0098080326b05a76c80460800185040038804a080092f03cd1c800608075f50049e8804049d898002c8b8a1000d24bc4fc000c0800049080006d7f6ebd00b20800329029df08162021b1c004408000ef063844802a0338f0007008001c901d910801a055384002208005930142c8800808082f100ab08805a056b54001660451800260828fcf00063480120802f7d002af8802a0bac8c70000048102028a00040608008bd02f274804a08025cf04ade080300803a5100fd0080167c4fdc0018080165500a944801e08000b50af7b88294,
  0x803f0b000abc801209c83110000188008080021d067d68800408001750254a080240b2458002a08036e900042c80480801ad505c8d48038080844f004e34803c080147500862480400802e19020784801208020b10106c88038080017b235a98801608002dd01c85480680801c130a2bb4800a08296ed0006d8809208022a3008e9480b2a59c6002f008084250024408012080653f0004b4801e191d2000100800065080026b02de41001e080037307806c80260801a87003938801c3408000054080340f003198810e0800409005acc822a03e708002805b5d80006044a6c00a4088c50300001c800a2e31d00002080076d30442c80044f7934001808f70c00980f0f14003081f88c007c08001d3080025101491d001a0800eb100311880060ad6540030ac324c00580802c8700506481c41f40d4066008006bb00fb44802e0803c1100b838800c0229e0007e0801d21000f6c800608093950008b880624d375c000a,
  0x12f88000060800089031a2480120337f0000608350c003a0805035000e70802a06c384005408000ad08002a10eb0a5001ea6dc580024080141b162cf080ce057e2c004e686248003c08011d1229ae0808e5590ec011001bd1c02ec79cee40248081a2db001ebc801c09daf400aa0800c73002630818c0857f1f00023880780805afb0148588028080115f00262880066d182c0056080025f212d208094110388002a08019b113527c80620800a3d31e620800c080832d00048880040800029080083f07fe01000e08001011d884c8018084800700013c808208064ab012b70804406425800580802737006ca880240800a818ca7b0807408b588001621de840006b07630002008935000e8080095916a40080f20c2b8405040800bb92126bc80b80801ef7111aa4806e02b3e8001c0814363002df0809601e47401b834a2c4004e16a70800ae080275f07f6248070,
  0x818e63000dc48066080e219000af080580801c27004c80807e08010c100180c80b078af3c0040348684019408304c700014c84060800455014c708132080c56f000c84813a08076c30159f88004021c30002403fb28000e312afc000608005e702e2e08024080022d0579f8800695c7ac0028083d57d00012c80300578340002317a68005a0807d9f004f9c801e0801933002c38800c0da1d0004e32db9c00b801d784000e0c7d78004608007cf002ba4801808007c32ffed4800808006a1006d4c805a655568009005894800040800e6b0159c080c00817497001a40802a0801541056c4c80141fcba400a208002bd613c0081d2080005908000a70324250750080013d5ce434804408011c308744c8022080033d6a6770801a2a04f400044ecd1400180800a2100a434803215ff20003410ef7800440800fd9001f708018080374f000700804c329e680032078d6c0042,
  0x8034af029604802408025cd0cd194802602e41800580851880044080421f0003e080280224d000c01d14b0001206510c00d40800581072934803c08084a90134d4808a080758b003c9880a010b798002007c088025608004a944283c8050081686d0021748042080195b0452988004080159104dd60802408005e7013d8880120800ce3160584800c09b824500000c802c2e981c002e08001c9057c788030080107b0c6be88050032728035e0871bb1000054822208007e10044e88140080069d00cd78807c078b70007e1451f40008080170900e30c801808004699db8fc802a0d7f60001cadcd18001a089a2670000bc8010095c4c00364e9258002c580810000613e0bc010808015cd1048cc800c1546ac00820804723000798801205169c002408030a900057c801a0800101101ca8803a080771d0010d4801e08a1f8009e08008e100b054804079f1640068,
  0x8180d70000fc8038025204000417247c0024081138100087c800208006c5d1a998801c0800e9b241560802c080032902d6f8809c028d500048119900006c0821d91000bf880be080077900eba480c00800e59027d44806c06ba9c0060080004f08001e706294d000e085b841000038814e4d1dec0350080fe5f0049ac81d41217bc006003a88c000a315e40006e401f0c0064081888d00183c818e36e3000016080067f07035c801408a006f00002c80360802e2501ed40800608001a5080044f00d9f5003a2e794000140806899000548810208213610000dc80b8080082159b0a48050080007106a19c80047f851c001803acbc00120eb848000c14c8b0009c04f908003808025970188688382080bc1d0007ec810ab04e3002b80800cbb093920802408043eb00449881c20800c5f00da84801c081a25d0006fc800c080038b464a2480020800bb901fc40801c08012370017e8804808001f30121688006,
  0x1f2270007e03cd5c002008f3ec00ac080017b70d28c80bc08a53c0078105eec001c08003b9030174801e01c98000081c265000460431940006595428001a08058d30002bc80820800f0731632080143709d800ae10ecec02803cd10401d610b7d001cc686298000608000832cf9ac80500800d850016e48058073a1c02dc080001771b8e4802014f1c4006c6582f40018082f77f0001c4804008006ad003c24805008005090325c4806675daf0004608033f101352480480800bfb1a466c8026088d0d7000028801801f8e80004ac48500054080015b080028701f4e9030238f43400fa086bdc7000150818601fa94004e0313f80012c6dbfc005c08018eb0008fc805a080326300bb58801e08082b5006374801e08004ffc99320801e0198ac003c05206c0028080540d000e4c800e095a8000a80802a6b001430800a,
  0xcb644000a08000e549a6b8802c096970003c02eca8004e080109300e1dc8012080625100a85880c463fed00108080010d03a7408374080184909a6e8802401f150005a08140fb0003f480602577ac0024610bac004004e60c003071b4040008aae6dc020208005d501386082de185314004c0800ec3141d5c804a2cc398001608002390137f4802606a300004008000897f458080065840c4007808032d10021cc802058fe94001c0803d79003294814c90815c005e080c9530010f8809e0803b9f00047c8052100cf8004440b1100006a1b69400600c3a34002e023028000e10873400c6100015b03cf80804e0853b0f00008c803403504c01640803c17000bbc83c408020770df644802007121c002808004071db5fc80248bee1c001e0800059d601288066080337f003564812807ef1c027c56a814000a,
  0x8e53ff00003c80c8046294078c0800d2b02247480ee168000002a07010400f204412800180813d3300030880060811827000124804228fa78003a0513b40006034a88001a01ec1c00160832f630001388014081c201000400801008004c110aa60801a0606ec001c080075505dd8c802a1f91a0003602865c01507aac5400801f01ec00340801c8b0e835c804a07f718000c08002b3082a00802874eb90000c080cad900028880fc5a17a001da06086404161f7cc000465e580400140800223013a5c80241c109c001619618800bc0818a4300032081203928a0000c08019510105b88058080011b0b0e98801e08098f5000eac8078d0901400062e6aa0002c041fd8006a08001f30075cc800608000b509f858805c2be290001c94e648001232cc6400383e578400404db7f40014,
  0x143898001801d328006608063e9000324800608001b10a6d1080260837c7f000074804c0800c9d01be1c801808004b10a6fec800c45e37c00081acc9c00040801bc5001bb48002027f980064085aa390002a0801a13946c0004080103d0044f4801a08093ef000230805e0801b3700192c8042052e9000bc41c66800369c51ec0016085822b0000608068080f743000590800607867400404b7584007e080061f004e78839e09ae53100001484ba0805053002c8880080813451003f088054094833700002080300800ab502a080808e0ca9ec0012080260f0012c0802608116a5002854800c080831b0120ac80340800b0300b424806c0800409029004804eb98800000e120a3c00060acd180018af69b800280800e593828a8801e2d40a4003208038ff00081880482fb378000a2b2bdc000e08417cd0000588016081bad30007bc80e00800b7b0037c4805e056af00066,
  0xb7146801ae7c731c03ec0db4cc002a063460006c081c529000248807608015250297fc80180806b8900024c80180801bd701e81c803c080016102f9948014cce20c00ca033a68000208006df007c94804c59688c003e08002654675d0804e08ecef100002c80160730c8001e08000bf080019107ca4d005008001fd09eee4804608000170db6008048529c5000fc0800101281ef880420801c19034bfc801e08062fb00f438803008005d503d78880480800a390efad8806e08794fb000104801ec9793000160df254009e0801fff110ff880180a8ab80006082d3d3000244800a08003a9d69f98807a0801ad5000dcc801e0801ee3032ae880520c6e34001a0c337000e4da4cb800f008031ff004b688028080887b00073880540808e73008490808c05a7e8012c0800f25001be0847418464802a40c483000ea0800dc70025a48092080109d00b43880602bbfb8000a202d340036,
  0x800061080006b0e9419001a08008ef01d0d4803a0b3280002a0ac3ec001a08009e31b9b08802287930c0024080090702045480320d18a8000c080009d62ee10808a08000a72f69bc800408000b508001cd032afd003808033cb01223c8016068a18001a0803e77047c3c802808001b702a99c8110c98bdc0366080067925aeb88582055e4c000a08000d3080078b01a131004a08015650012ec8004080ef9300554480181dbc2c0020178afc00220800fa332ef208006022c740086080badd00572880781bc1d80028080c9df0012a8800c445e30000208002650800773006245006a1b7938002a080081501ae8c803c0328d4000c080398b0020048030076df40062080686b00c250802801b0c0000c08004bd0137b8803c983af0002c0721a8001c0dde20001274ca0c0014081ccd90000dc803a01eba000540808f2d006498802408018d7003b70807208a3e400c81095bc01aa,
  0x80010d0ac5b880a6080082900b9dc8086080c623009350808208190670000fc811c08005a70029b4847805fd5401e8080022d0096148076080045d13fde880320800b110053b4811208000e9080023b0a02c1006e05b844003a08036590004b08012081d0bd0007ec802c4a872c00600802d1f001184804606db48003c0800a7b0693f080a4080cd810006f8803408000c7080022d07dd01000808000b516489080060802077007714800409aee4003e4164200046b3f99400549b478c000201d498003a8b6944004a080002f0d9ba080160803ec300768c8072215190003c0b194800201b9428000c0a78400064080163902d138803e260f1403c40814b5b002ab4801808009eb0086dc8014080004f080006506f07500c423d12c003601cb48005c082d385000170807c080062b00283880200800071261268800a01b24c003e08b2c09000068813e0801af3004934814807869c017c08010c9000e1480be,
  0x800ab501f02c80b613a96800d808450b900005880168bbb7c009608003cb030ed080122d7e3c00245dd0740054080112d1fa2748038027814001c08ef0a500005480260825bf50004d880660223dc002e3cae0000062271cc001eb48988003089e4e800240918f0002a071124000c0803f41000b348002080051b1cb320804c9168d8007216296c0008080dfa3000bb4807602bcc8035a08124b10001d48020d685bc055881dda40006d74a58005e0800b1526010c803e0805fe70062c0806c08009a30310a8801008162b30021d8801e0287c4001e080815300051080262612e400344f42a400bac68b08000c080159b02f0108026d10164006c9bc35c00069e45e0002208046a90006248042080438d016848801a5f6e3c0054169c9c0010080327506048c800c087b9400020810655002680803c,
  0x8e64c00940807685002274807208005dbcbf5b0863e24ff4400340800cc73c51e48042236568004e07e06c00500e1ddc002a080097103d978806c08000c7080024b04b98100ca0a5a14004e0800869616650807208023d500cfcc806e080067f010cd0806ab5ab8c0032063638000c0885ad1000140804e085dec008e25d028003602435400060800a617251f0803208ba619000014800c08003050e3fd4804e6b6bd8001808044bf0043788022080059f006864806e77ed4800fc080098997fa90810e080e423001324827605ab68048c0935041000010800a08000492123c48006080010f016170800c0800fef0068e88078080ed5500022880064ebcc4000e6d67c0000c080036d17fcf88030080c455000aa880280beba800780885a8001e081443b000c24803c080074502a87c80d2056010000c468ee8004208a24250000b4800e080eeab0004488010032a78005a,
  0x81c8c1000ba4800a42c7500020080312701f390804e2cee1c002a0802d610013c0800c0802ae30005a880300801a21085c888016080008b07b54c80320800e870cad3880220805d190085a480922b6090001008000f1be9bf080301467f0000e0778cc0010098991f00000c800c080250701827c80080bae8400600d2e14005801cb6c01164747300048063d40019003dda0000c08009ad02911882ae2f8e740364032e44015e080e42b0001d88048051b08003035ba18006a08000e90171cc801a0804b59036dd08022080895700192c8018080048b005cdc800e26c8a00070219cc0000e02cb3400040802a55009ffc802a08008dd0077e88030089268004e03b6640036080005308002870356a100740ebb68001c6d0d40002a088a6e30000b48008545294004c080195b02d93c80120800a57002d60805008271cf00080080ba0fb8840018,
  0x7838000641e18a800ba019a34003c117ce400440838bab00065c807e5e13c80042080062f007a2c851a3392d00026570e5c00060beb9800b480e1f0004c080119b00a488806604410c0096030cc0004243d6640036080f35b000b10801a081fae30004e480040800fa7007c44806c0802abb05dad4804a1e83d800043527a000420803455003c24801464aa04001c026bbc000808004c7165fbc801223b1c80018421ee8000c02764000060804855029914800a080094f793560802a30732c0014062c0c0028181ddc004e0d3f680002051a4c008214bf50006276b04c01380904cc001c08008e903710480960812b1100115880cc080017b3f6a8083f002376000062ab49c0476ad6ee8003408000ad1038c080024d9bb4004e0d4960003404a898001a,
  0x8296d10000dc8144048b3c003c0800b2302b454801008006f1064e24802a253098000c10000252667008008080bee5005a10805808000e5080041b03624100aa2a8d5c003a5bce78001e080002905d9248024048f2400143c8f1400360b3aa000360800ab50017b4805208000c508001331106d1003608007130064d4802a0800115020490803654aadc002435b1dc00020809a4b000b38801608001f784f1748012080ac57000fd8805a15c60c002a01ea8000420369840096080251300e97080987cb62000527561bc016e01e5a002060800ef9331b8c84f608007c3002ce8800e1f5764000a080010d03d308807404355000400800313022c508030062bb0002c0801499005b488012080e275001744800c09ff7c0036027890017208012b5001a64801402ff540042059c20004c08008bf024018800c08010910454b08006084863d00009c801a850e700018,
  0x80c55f003ca88098085748004013e34802c006ce78006c0803b59003610802a8e9f84003a0223f8000e03f7c4003008034f1001f9480d2d2506800e8082287f0000a8802c080023b00d2408018080120d180e90804c1a45b8001ec413f4002a080036d0513d880180ad6280050034f4800cc58000028dcef6c05e5d1c8c00b0d5ce2c02980ddf6400120dbab001040800cb903c5c8803a080007105bd648036080e3830005e8814008086390043d8802e08125ad0008c480c008000bf07128c826a4246080020080f4800284c777800180b491800e622049c000a8af558009c0800b5d02ce208096080089f03f53480020800e2107ab10802a04dfa400720805e85004a4880782dc428012c080246b0160f080d60800049032f34803c18ffcc00320ec228002a0804ee900bfe4817a0802fe7008ba080dc06bbf8036e,
  0x7f07b400060807967005c308066082b43900007c807e16f53801ce0805b2501d86c806c0801cb700136c80520839a4f0000f0801e02e194002a080019100b580803008006d315a4a0803c0810d0f0006188048026b68011a080224f000dec84d4080233502d30c80b6080014b01a0b080340805fd50003d8801803e3e8005608fa9400220800fad03ed1880200a0078000a088c71d0000b4802c3df97c00120801b2f00297880343a6ad00080080119b001f10800a3d104c000601cbf000aa0801dd7003ca480e257bda8005a0209c401b20800061922cc0800c080023376b718803408004cd1932c08032080064d006d7c801216f37800e8080552b0010c880bc08059b3005f50801c08362f5000228800c08001752012a0802cad1c38011808011590043688092180001f08689482620871d430000f080f89600400018ae9bf0001c027498000e0868f9300003480040800e5d02615480ae,
  0x8051c10006c0800e754b8c001c080467902088c803e080065b3263908016080127902e80c808c26334400cc286e4c000a080063d815d00809016eba00030080289f0679808014080022d119888801861524800e4b8aae002b0080024b3c5a0081bc080001d08000e565f11900c29fc42401120800e713ff7208038096f2770000108004080163d01354880807c085800360a41d4005808015c100ff9c801e035190006e08042f100ced4814201d730001e0803fe901a4e48042052530001e041eec00aa1a1620008e0306540002080159b000a408006d4cc2c0036080409100ae6880be02a8ac02ba080228508c458804208119390003f48028061f140018080fc79002a3c80422b50f00144080931100211880440800e2f052e40805e064524006008017a5043b0c820c109c8401da0bdb980022080753b003594800c080060d36ea548042080065bacd118800e,
  0x802c35023438814808006fd01f2d881ec2ea7c0002c0b76e8001c0801391000f908264028f380060080017f16a328803e086f6eb00004c8048398e1c00368a7010004086631000320a1854005ad08628004e08003cb0062d480480801639005f9c804c0974c4000211bb1000349b5068004e371f7c00b60806695008ae0820e080352d03a704802038e6f40028047acc003608012b532722880623b39ec001e0801697038498800c115730001c4f8ca80098080e2c10001a880240805ebb00050080360a1cbc00040800d81008964804a028e5802f8080707900f4c882d60a30a400f0080038f080095f0045e5000225811800a821d208002a0468d4000a8a804000020804e0b001634800619fa90002e08015831c66a480a808000f10e7bac80623cc94000d202d0140084a70adc001208030a30061308058,
  0x80015108003c7024f49001e080503502fc7c801a080073705b1f88004080135d00213080260802eb10140248006663ae80022085a21100008480081b9eb4001201bdc0003c074e18001e01bb3c00160800c83019aa08008080493d00f2f080160526d4006e08005f341b5b8801219735c005202d7800036a81e540026080042d54d798800c0804c61002d70857603d63c021079a82401da08003fb662930801208000df01f2a4803a081bb51000258800c173c4000200801091048b008010020b20005a481c8c000c834da40020080a56100032c8012080474d00a63080101a1bd00096080203301701c80020654a0002209e037700000c80180ceb1400ba0220980074080012503877081300864f610000308182d4752400643d23cc00960801d71005028804e078a2c002408018491dcfc48026991d98000608004e1007fb4802808be98b0000248002,
  0x113d24001409294df00002c800a0803a130137588116081e79700035c802a0f82a8003a08008efb3d954808608594b5000188805e4cb38400c80d83dc000c080dbb9003afc80941abf1400e686c8300028080011943f200807a02ef040174732d6c02500801fa50bfb74817608002b3005908817e08012b3020d3c803671d2100008080b3110004a0803a0825fc900099c8048080166902490c80bc0912b65000014807008040a9021654800808003fb08adf480040800bb9004d7c801a080016f0647f8801e0cf134002a27f42800a008030bf0325688020080085d0f4a18803608003010b95c4801608002cf01d3d0817a0800407073fec848008017c9007a94812caaeac4001e42b5f80032080443b00274c801c080af7f0004a48002cf5008003c365470005a091f903000014801e080300101004080e41200c8000c0801583007ee080ac08008e9035f28800813931800a2033a3c0016,
  0x80277f003bc481628ccb38010a1ab8dc005e3c64f80092133634004808004b100316480602d1714003608000d3080016f0790290030080a07900651880302de7f800280800d8d00127880561532e4009a08bba8010a084e05900014c80d00802e19005f1c801e8575f8009e0812f770011e480460cc060000808004a3026b90806619846c005e01c008001e080188f001e54801a02b4f8001e90aa2400c60494f002040800e57059a9880949f28e00092090c28b00003480520e8968012e080061700ec74800c080b1b900020c80600803c85001784800c080042708006bb0076f5003a080001310000350ecdd900207c8898003a0824dcf0000b480300979cd500000c809803221c0046361758001e02ced4001e3644d000b60881fc01a2022560010207251c0168a4418c020a12004800022f712400160884b80012,
  0x78a7800480800b8901dba880a80c0f08009a080018d049644801a088db0020a073b8c004203b3d8002e08003f568331c804e020ac00024080023901744880185a0318012e08002830b47cc812a0801445153138818c08001f709ac8080ea0800049037b848044084944d00026c803008089450029848010080136900561c80360800577009d988032081a5cd000a34801e08005db4080c88034080154300e3d081d6519b54038e0b2bd8002c080008b080013336ffd1001208019b500504480100801a6900222c80c809c1040066081f523000190800c0800e351a81f880307a99c800d6b2916400620804a410003b8802a0800eb711e5d480fa0814bf10000c081b20802659003754804c0804903003114800e08023ef001c28805eb05a64001e080cb09000b70801a08003b3025eec8028080013708003d700ca8d009808084f7013b64805e0857d5100024080ec08011c348c8f880520803c1f00081c8048081ebbf00008480a8055ee401d4,
  0x2b76000040801e95000a68800c044940002602818c003001ccb4004e080015d0225c880900801979033958809609736c04689d8064014a0c852800a00800b9300acf8801e09269400cc080158f2a2ba4808002d4340016080b3c50025c880a817d8e8002001ee9800060821f0d00088480580800a1303cf24804209e598f00001880360850e0d0001bc80360800223010260802a192edc006201ca7800580800bf5798948803008005ad003168803607be04000608007ed47e740805008000e90153a0804808029c303d63080280cabc000aa0fa3ac001e08037df006590803a10170c00ce08a5d3d0000e0822008010b100b8208258076cb00002a0846c002a0807d6300d948812c080d393000400810c08006f17bb088800e0815805002534807e0e82b001182dee20000c0a6c38000208001c1080029303b21d00580807aed003aec803c06ac8c0062,
  0x809acf0012c0804808014a100b7908006058074000e084c5290002188010031c980048080016f012a9880300805435001368802408049970003f0801a08e74d5000014805a461978024408069f70030c08546080094d0221dc803208006410b81f0806621295c000a080115900baf0800208021fb00fa9c804c7e462c00080801307007b94800408005cf0a37ac809caa859c00f60800397004188806e25346c007608f5a61000030804808020ff001140801e044694001a06473000b488998800280806d5d00e268809e026fa4002a08012310192f8805215249c001e1e0ee8001a7cdccc0082c42a5000ce080020b232034803a08817d9000060809804c2d001a259a75c012c082f4eb00006c808a0801c1302c10081e80801499073130800a070e84000e080011b013f00805a3234ac0016080114700f06080440827b6f000388805a063eec003a05d9300008,
  0x3083d0009e0807c730055648012080768b000c50804802e5e000ca068a0c007e5cddb00014230918004202134c010808073570069ec80f408003d100444c8002080105119715881de08005a70127a4842e3f56f000a2080511700349c8150080446500166c8064256d7c000e11727800100bf478006c08013670018f0803608057b500edfc8006080a44d000828800c08000530769808026081b9f700034c804608007bb0082688002080138b00d28c80040803be300600c802c0800b3f00743c800a080524b0014d080b408001c10139088014080020906dca0802e0c7404009208005db80bf60804e080035b00c3c481749d3d84031e093ba390000208420130ca0002208097eb005ff4803208005cf004468800408000c51256d080443bfa3800220800d8101c82480140e4fec00220803ba502b2d8800c080001d31ae20803e080072731fd8480300800565101abc803001d71c000a033c300048,
  0x80241900075c801a086ed8000a122ea4000604a92800440806703018950807008003df08006790067b1003008009ad00d29080427f85f4000c01a5a4006e045f38004e080623b002e1c802a0264f8005e62df6c004e057ed0007e08003cb0cde6c805c08016250014b4801c080977f0001ec800c4e64d400620800080028080025706640881b0084b70f00043885d050b008002c08005bf0aa380802a149944003a051eb800300fcbe8000c0800683072e40802a9f273c001e0803f41034fb0801404b338006c08004270b359080a008005ad02505080060a76f4000213b46000a805b85000f008003d10074308010080109d132cf0800e02f23c005a08009fd7a4c40808408fbc6f000028801c02e800001a08005170391648022065ef8003c0a75b000142043b8000c3969d000340800df36bc2f880b6080010f0a17bc8076,
  0x80368f00421c802e080058f260c40802c819838002408ffcb9000020804220e99400361011d0000c08001254acd3880480801345022c48806c0800dd324e9b08004080cd310001f88044ae2060001e0b9a4c00060ec998004203d55c000a080052703e4c08054925f08001408002a50b77108052081b13d00012c80864c0ac00018080005903b990802e093ee8100000c80740805c0500cbfc802242ccd800066c71f4000e234160001e1ac324001802ad6c006601f3d8002225a2d400680857740040081dd2500045c8092cbbed0012c0b1ec0b00000881149d7b3000120805f330109c481560816103001e20800a1d30dc0018080022305bd1c802a168ac8002a08062830003e4800c3dafac007e08038a703a3e081e2083c4c300004c8486848e10000c080a301000268805808003b90390a880840802443001080801e077dfc003c,
  0x62d240006035e20000e080136d00279480be0806a6901cd888062080e81b003d54806408060bf00189c80442ae8840016311d4800840836b83000180804e085537b00012c806c0824d8700009c8002080025f2a3668801608f454006e02ba0000761e648c007a08001c10800397011321002a01f3e40060024ff400dc2d13ec01a4cdca94042c080346d04683c808c0d405c00640808b0700108c802c64cd2c001e08011150ad140802e0800aa90033e4809808013eb106b34800a0800dc930732080f208000fb00e50c806405f9dc00a8a4d7ec003c518fc4001408015970100cc802a0260300012080087102bc64805a09ef4801020807b1d000fec80401853dc00e601ac68002a0811ccf00473c80a6021408005408087a10033c0804a4f997c004002dc0c003c05b85401fe080148d010a8885a6080079f018c0c804a3f41f8001e,
  0x8006850150c0803e05cc7400120802d1d0035e080782be6100010080021d080730801a0819be90003d4803a33f498001a081460f00028480301a27fc0028080f50b000b9481be08006530023d8805202c31c04c20263a0000e65d3ac001c08005657ceffc807a04aba8003c0d5e2000060809bb10003dc8006326368007c0800bf56bd99080480802903003c00800208193fd0000c480706c0f3c003c0801693018444800eaf71c800060806ddb00082c8042633f08004e6129f40054285cc400641f3be400020693c8000a0806d25011e74801808043f902d24c807a08000c71b233080048fa85801700803bb700042883b40800151047c20802a1cfb14033a141c18008405055000781d4de000081700b0001e080123112440c801608031d502311880026ee43c001601da1800261102b4004e0199100052,
  0x3d7c000b4080010f0ddd3880d6082eaff0002dc800e080232f0049d0800603db04005e022f68003e1ad25400360888200042080033b080035f00544d01d4074d5c0064080959b00039c802a229188002c01a8c00010080003b080006107602100841527a801820801bd70a110482160887f800a6080011500d3ec821e04d6200030080032b312b00802e045c0c009c09b2bc00cc08024cd0cab2481a006c64c01bc080035b01ceec802e08001f70300c0804a7ea454004e0800151159b5080060534040006082626d00014880221688640036abebc8000c08007b500405080549b56c8002a080020908003f1019bcd00c004a07c0030080cbd700030c84a6084a60b0002f8807808fb88009aa92eac00861a70b80060080080f00204881ea742a1c00082060bc002e080a5c5007818806608000bf8331b4822e0849b9b000030802408070ab000fa88054,
  0x8018c1002bc880260801a2102998c80d008823c700006c8036080006d031fe0804808001cf080033d00a831006e8becc400106a06bc0206080015b07350881f602bf5c0320080193316f2c480a20216c800c4081077d0001b080d80800de5001e6080800800e9500ae20801c080003d080010d2876e900140804b49004240800a1c212c0036080bf930078c0804a02aa4c000a1fa178000e182da4006408019a30682ec802a0808e91003120807422274800700308280014080560f000790805208001250baeac801429e804001008b48290000b48026302188002208012b900165c803e080844f002f48801e32cb7c0022080fa5b0013f88336085858f00003c810838ee540044a8130c00ac0864f250001ec808c023f9c009c3e23940046080046308009230038410008080044f4dcb90801008015bb139ef0805608017f30387ac800a164310000208008f900e284800608001911a3d408042088f70700007c807e,
  0xbb0ef4001c080116f00107480180804859000594800c12fa74003602b03800200800fbb00192880700800fa70419588020080092b47bd08803a0800095643a0480240576cc000208003cb006dd88004081596b0008d080120803b2d0004d4802a0804ec100169880120807e9100078c80200f80ec001002ebe4001223be9000060e331c004e0800623013ab8803808047b1000bc8802204a3dc00ba39b4c00054080137b01bf788102080510d01d9ac808601d828005e0801b0500813c83ba4b07680056085dc5900002c8016080002b080012521d68100200867369000040802808000bf0650108044080001f1775c8808e08003f105d9b48012082ed9f000258800808002d70317a8801e08050d50087d480a6100ad000682ed44000161cc80c00540626ac008058282c00f608168890002008004080013d11ff8881100e159800360287a4000c1d20cc002a080b9a70043008064,
  0x930ba8004c080e4cd000cc08002087804900008c800408023350d1b2c802408001af01020c8008c246f40066080321d0118f08096080580d002d14800a4ac31000180edf6005c642a48401560801fa50092a8813c080161b005190806c082083f000318801810d568003008000591621c880080ac66d5000008804609c0db900000c801e08006f1c0d47080140805c3902aae880820800c2503a3bc802a6b00d0004a080146f004c3c8030c3317c00f60802303011950808e37d3040026080ba5300a1c8806608006171b4784801c08006cd073734802408008bf01989c801208082d500280880bc08000c1080016107df0101d41a4e68031808549350001b8830c0246d00052080ee0f002ba480060804061011160803c0806fb50003d880380c0098002208000e900f6e4802a0802e2500d3e0801214f0f40018664404003c033f6c00420842481000090803875c520015c01a90800101371180002,
  0xc95ff8001c0804289000a50802c0ec43800120ee7ec001c0804625000744801e554100000806bc30003609789400120532a0002a12c88c001e3600700016095814d00000c80e6080094d37940880cc08003cb0359c080ac0820d0100007881ac020a5000540802e93004928801008009fd921b8880020ad534003a8a0d50001a2c9564003601e3b00004080076d053478801e081d81f00066c80da0800b89008d6881ea0800097080026903a2b500d40819c55001f9c80c60800e8700a0f08070204a50013e7e8934000c1c152c000808005e700e09c803a390e880380100208003c08025071159c0800a0825ea700048c80080803c3502da4c8010080163d00ac7480180846ac500014480060801583000e4080500801a2d01a320813601b7bc001a4a248000760800959003aa4801406c0bc003c11693c0082082a5ed000b10802008001c100c230806c,
  0x802c41002774800a4fd8c80036092f5e900000c80329a3b58007208e674f00001c801e5a0d8800360d216c015001e77c009a0d9d58011a08003710be6ec80ba08001cf015810801408045e300228880400ddc8800920806859019f3c803a08001a30198308282080002b484dc482e8b976b400420b84e8003008000b508000c703cdc9000c08000170ab720804440e20800460842f2f00033c8002806678000ca91590004e054ca4000c086127f00002c802808001010294cc8044080357b0062fc80e402971c0036080170f01f8d0801c4fb348008608000b308003a101e8ed003c17006c0060080006d02563480ee0bef9800b446fc5000500321500016080b311003ffc80fc110fac008402e1ac000808000430da554803c0806f53008284804e080090700ab40801206f514002a05a898014278a07403ae084692700004882524cafac000e,
  0x2ba880042080073720f39480ce080043f0800665006d8905fa08024bb0006f4808e0a9e7800240801d5d031050802a0803b45019f8c804e080571300102080860800b3f00461c802a08036370016c0802e02e55400c0080008b08000e3060bc500068da2d80006366b4c00080800d3f00b25480700814ee50008f4804e080038f043ec0800c080371b00097880140800fb5100100804208007cf04cdec80462a4590002c0dd9f8009404929000140889bc3000058809c392bd00252bfeeac009c08cecc004608aac65000018805a08001c101c1f4800609cdbab00001880ba0cf06c01f80802e39021e6481a01f08ec000a0822291000c308036080077900483c801e08137290004f8819e08088cf005ae481620779580044081b433001400805403cd5800101a92f80002080fef5003514802aae33e0002232ac2400320801d99005e58812c0805083006aa08070080015d08001a500c301020c0b250f10000088006,
  0x69c68004208089110084ec802408011d70080fc814e09e10000da080970f00e6bc8282443788006a080166f0582b48110041f74013e086445d000028803401af100042080733d002cdc811c271954004e080062b29ea78801e3f30a4002808000ad02a3b4804e08087c5001530802428c3f800d208007575c8c5c801e080c881005358801e080051510e1ec801223ddc8001a56764400163430c80014080073751d42080460b205c004442544c000a0800ed500f31880ba67952400f0b4a9bc05d6080296f0015a8804a08021e90ccbfc800c68c23c00040881305000024800c724b9c007a082eb05000ab8801229935c0054021c1c00b86e2af4003608016af033e70816e080340f00054c80180802e010032c480560803db5003c58805a06a8a4001801b6040082081962b0008d08008080c2ff000320803008005db004ac080d850f3900004,
  0x82736d0001f4800c080032b03532480e46520fc00e8080245f0a46948042b661f0007e08003d7301f5c80080801e2b08a77c804808006a31efaf482700805219003b2c82320805e57000a5080260803e41003c048040a635fc0012080028100f3c080320802c3900b414805208071510038e8806e08020ab06c31483cc0a6ef4003608015290027c8801617ada4000c08041e700b64c8006155c5801628d04740008080009508000e368a04d0058879a8c0024080931f003c548030080094f021e34803e034ae001d40bb678003a119d9c0210db585c003e0806e9f003bd8804e08cf6c001835042c004c4a514c000cc405cc0018164f3400ae0829c5300006080b008005d1094940821638ea54002803441c000603529800440800071025ed080a60800455015924800222f2e000528dc7ec004e08d720008431ad48009c08023d5104b20817c,
  0x12f75800b8080041900e5f8805a59ee84001401ce2c002a8bc79800280801d750502f8803c08000b301851080140801d23148b38801e0808dad005bcc803a092778003c01cf800002080a56d006d9c8432026d28002e086023300003c806c08006070c9204804208024bb000c60801e0805551001b3c803c081dfa500069c8026083faff0000e080069f016c00465750b8008432e740000c74fda8001e0800e6b0f80dc805610afc000044094b8006267672c00cc9689fc03340a2da4d00000c803c080a1fb000bdc80121a5458002a080f8d700342c80260806295012cb8803a08004a30f5c1c800e776fd8004c08002573ee77080301c0d7000321050c40022080006d080017f61d77900420800cb90018fc8078080028d8674a480d2080243d004d7080360800af300d46480240800b2900822c80d81cc6740006038400012605a39c0030080016100a7348008,
  0x913fc00160805a4d008358803e0804a7d0108dc8010080b8af001f2c800e08000fb080024b00f1f1002208000df08004cd014a55000c0803127002a6c805402ec14001446336400ba08018d700b590803a07050c01f80803ed700884480c6288fc001fe87db24001407f7740558083492100064c800607b5600060463660001608008dd00a434803808098c002416c0e4001003933c00325290b800040814287000270807204c65c004a2ef288001e0c9e3a700000480120d7fc800522c4324001408000f11277548030080007f08000b5022dbd0058080051106210c801809c81c001e080034724d1108050080063d4f86508172084e34004e309210021c08000250800029387f4901b00acfc800080800f7f21fe0880341af760003e06e52400727000002a1e6e4c02acf5c9c002a08003cb10f5f8800c08114070011c0814a08015bb000f0481840a256a300000c80b6,
  0xdc974004a08120df002f688024080000d6764c0801e08001b7080026900f06500522348a000120802e7900524480680821979000374807e080006702891080d2080f8270001cc8012a27bf800a005ad0802120800e6b02b30c808808273c5000a2c82a608002092700a8832a08069170109ec80b611e3b800300828da1000248802a1da8fc00100806b9f0007bc80020f5e70001c080003b0902b8804408017b3000b5080600801f7b0048b0803002c210000a08000d3015c9c80f6080040f08006cd0048f1003208004c7053b84800638a5800004bd4b18007e08012730017c4803008021b500105c80081a24e40022113f58006e081bc3500091481b408009ef048594802006817c0078080577d000524801e0c18e8003c14152004ce83fee401680805179017e0c80d003e54400c808001b10800853009a4d00046aa7e4006e0804ce7012fe08088080052f0ae5108030080a2d1003e108024080078d00d158801a,
  0x801a4d0087c080ba081689d00015c803608000712e07a081c40804393000388806c080006b080092302290105980802ddf05c5508024060a680002cabeec0052223aa0007808ea055000030800e080db85001f9480661f2db8001220fa8c00a00802d4300107480064abc68003014092800320800cbb042a9c802e2c3bc8002a04176c00c8095d94015c0669c4002a080c2a700089880a0081364300160880720c07bc0038d9d5b4004608003010064c8801208007c300aaac801808001010136a4803e0cbbb8000a0960e400361858c8000c08005ab158100803208004250045c4800cb9d2ec01a2311dc00036080314308fe14804a0800e5712cf40811208032e9000624807837872c00a2262f0802ca0876a87000144813208187af000090804e24420c006e034fb8002a0817b4f0003ec805e080044304d38880140800dc70226c0804208003d101ef5c8010,
  0x72dcc004eaaf438006c0282e000ae029f8402bc35355c0128a385ec0054d8b78c00a2441cb0004e08000c7080031d0161e500520800fd1005f1080240834327000708800c08005c9007bf08038080a65d00068080e20b84040006080006108001a5050911009808000fb0800115161f81005872f330000c0fd4e8000802b318004608011a70017348014080017f048d3c80280800bc34ea7dc81940ed28c016208001eb05fc7886100800dcd28eee880320800059080006d031aed002a09d6600058081271300069080a408000f1014228805408013d5194b4080463d071c004a0d2620005208001c9012e7c80240805d0b000d5c8026080107309a7c8802816d298005a073dc400600805ddd0002dc80260dd408001c080001108000b33ca6e10084080c9eb002868802408009f7063ff0800607d964000808ecf40012081721b0009b08018509ea000a60d9a940012080c4550009908018,
  0x80065b005520803c08018d7021d388062083c00b0000ac80341a2e0c005a0816a6b0000d88018030078002a0802965000b7c800c0800083080009d1658f500480800a210258cc800e25f2400004023e68008408006bb034b9080720864d27000024807208017f502a1f881b008018b30fb6e8824c082bc790000908282094ae2f00000c80260915c8b000020800c555db8004e0800c5f068c0c80de08002810077f080125cc08c0006080e53f000e80801602259c006e08222370006b880641119300014074ab8002acd33c400d80806863000464802802ec44014a0800821025b60801a84e05c0010177a8c000e08cef0001013d850002608273d30002cc81060834b7100016880481482a8001408000970a9d00803c333a78006c08024c5005230805a39d3fc0046054ab0001e66d71c000212df7000a80800c2519a5a0802a02a824001605be600026,
  0xc51180036080062305559c802a2430d801440804adb000450805008004cd0098b0801e08002e7004e9480280801b3118c1148186080260501333882ba0ad734015a080083304b1b081a4080025f00b3e881ee01c094007008045f70004bc802c04f1e400280810cc001417621c002e080cd09001140817a08016d30033b4802408001f301356c800208000ad08000b3045881000a024aa40002080e933002f78802a07bea40036080af7500090880240b06200036d174cc001606178800360800cb901fbcc80320a4412d000008805e081196b0000fc8042080047f005718806236e92c009403ae6c00020803037007358805808a50590000788224071cb00414050c480124080002b8c5b608042083ae6d0001a4803c02ba340086087a2a5000088804c08000f1753b40805073fd2000664f867401020802dc501d0b08058034aa0004a06f854000c08066eb009554800a,
  0x80139d085e8c80d83e9eb40346081048900022880b00837f81000418833030266800d2080315d01219c80480c345c900000480160805d650025c88060022128003e080157d07ae348046080b8b7005df0800808000e50505a0803a080085922c80c800c7aba34002a382a40007e27a5cc001e08c4553000018802c08016c3021d3080461c7de4001227c180000c0285d80038080035f02b528801e13c1b4004c0de9b40026039028001633f33c0096080062f13638080aa37433c00d20c5e8801da02a8d4041e3f58980074061450005206c53400200801a23004b348028450fcc00240800a932fcb5c802a08001513b82608002080058f007ccc802e309180002a0800a970058d4804e5d765000ae0818f2f000c54807a187ac00090285620004608170db00018c80020801d7d00f5f080300876ad70000d0800415e2380048,
  0x8003370f48e480482f747400240818ac0054080277300710480260820b9f000a7880b4080040902003080a24f73e4002e082b73b000330805c1ba7380012038bb4000c08024fb08b98480480804c0d01d51c800a0800a6f2cf7a880080ac8c8008407886000a00800acf01afa08146bf6e4c0432080553d000bb080460b6c04006c62181c006610bd800050080bac10003a080fa080002908000e3290c7d00240800c8302151c8018080933d00024c800c4a418c001a0a1b58000a080052f0800647004165003208001cf00c710802a02275c002806243c005c0813aed000ca4804208f09230000508004082a58002608166e10000f4801003e2d4000c08086d70026ac8012093720002a08516b500003c802a38da98004e080046314975480d208004cf053e08806c0344a0001e179154003e2363d8002201f494001238f340001408b19800a2,
  0x812e6b00074480180b42dc003c1b87b4003c0986c1900000c80122b3d58001e08002c52ed7848120081f65b0000b4812008001e708002930476dd001836384c000855326400b4461a2c001e080207d0dc8e8804e32692c00820802beb00b7a880500815c13000238808402f17000280805e2d0021c0802c08014a1001fd88076313674000608007cf002550800e17e324001c080ae230033cc80501447cc006408000f104f77c80fe0801ecb000cb880420802b4b00097482ca08156a70012a0804e25feec002819a52c00920a6e0b5000010808e02b85400360d2108038403bb800180080002b06df80803202b634001e08c8c77000020802e3ffc2400360808ddf010ed8801e08002a5009c6c801808878d500006c806e08013ed00f490801e2e95c4004e14af2800ac03012000020800b03087e6c8078080143b07b8b48054086ddc500004c80d60801039015c78817a,
  0x58069c000c0b965c002a080434f000700807c1bee68006608000c71ae88480c21b44f801486904680212080acf70001ac80e8080022d01761c81ee5148b800600840e800040800aab0c01508002030c14005808002690194f4809c39186c010808015c10938048146491888004c01ae50002608083b900115c8036086e4bb000038803c096c4000480805f09028f1080dc080141b0114d8801e0801a170044f480c604671000600803a13013410802408dd55d000018802c08038e3009df0800a080afb7003954804a45330800303851a800d208000c7080013706683d004e18d97800ca10e8340158203b24003003613400300806f6500024480e81e9a14002438094c006808001330124b48402048cc800cc08049550010008016836b2c001a0215200076080089f5d3864801e3cf2e800b40422100024080009702e1b88006,
  0x2468dc001808033a10108fc804e0804fcf008670802a04f2b4003c0872f23000054817c02239c00e4080d34b0004048030084d43700010480d601a9880026043694003a21220800de9343d400122ccdd80018082976d00031880080533c800a808099ad0001b8801c080dc27002070804a0c8fd8d0000048012080011901d30880ee05dfcc00f204454800226d1b5c00120800649080b50802001fe1000a8028fc0029a3f9d540270023bc40028080068302232c807808014a1005664800c0a1a0c00380800419035624805e08000d304e9188008047ae8004c01b78000420240b4004a0824943000c28819c0800c2f21309080300222f0003e231e3c0058080f96d001c8c803e08676390000c8807608010a5013cd4811a080514700106880984ba1d8004808023f9014a888004184bc0004208001190376ec801e04ea80010a,
  0x80dcd300049485d60464f00108975d4000e4190ca8004608079390004ec805a0800c5b0174a8800c08034370024608098080fb930001708090080074b023990802ebcfc04001e169db80030080c9b50023b8800c08011fb01d94080c60801b9d1ddaa4800808000e3013e5c801c080215b065fdc801e080025f029430816a08001c900c364801208bd380010080010708001b70194590006080928d0003fc802aa71168001217d2340014580f0c001c0801693000b948020080056500878c803a08023ef013c80802ad35cfc020608090e90001a0844423697802c4048eb00016170d54000e078d1800120c73e6d000004801e080187f003308802e08000a79031ec80060822fbb000600801815c7b000600800c31008550800808000b3225500801008001e70337e080061403c4009208005b3019190821c08006fd6c3158801c5a15c0000c08000bf0314e8800208111ad000824801c0805f63000dd48078,
  0xb2c0002ac0800577064b88815c08009a3005e7080f008e15a7000070842603a4ec00b406f38c000408137d50036cc801e0387180002b84674002208507cd000090804202e64400980803c65038c6c80340830ffb0006e4804201b5d00002082e28b0000a480e8082fb190001148012080036d0247c88038115bb80004080076d1635c0804808018b90018308036455f1c003608001f79d2648801208011d710dde4803c68ff4c000c080201b0289d4806c080c8110004ec8030080732b01335c8296080005915be408168080032b2db810803c0c3f28032e0f252c0006080b6e10031b0805a717384001804ea8c004208001bb2ecae8801e0821385000bf4800e0ec230000a080062305ee3c80427d1888002616f8a4004008008150027b4804807fb540060080033b0966cc80bc741f8c004c0e6b74001a08050d5000398803436bc700050c1dc50002a,
  0x38f19c001e080083300b5808008141e50003408015430adb0880085c6458001ebda36c006c08000d30588ec80700802a730005dc8020071ccc0120058ad400a06863ac0096080052f06e3e8801e0800287005d8480d40805c7d000304801214f87000220344c400245963ac07144da744002a0c23e8001e08002d7006c9c800e080011b20dcb0800c5fbbf8003c08014cb0013608048a2fb500096082077d0000c4807e0801e2500e578800c080039701d6f0801207fe1c00281caf1c004208027b90295c88012080019105d54c8042080110b012c30803201a24c00e806aaf400440bb5a41000004800608a508001c080015d285c90801e080550d019aac804457f1fc001c6f82bc001e080004708001af0d3fc90056080033b2976a48094080635f000444801e0f6a9800025f716c003008008f90019248012080904100046080ae0800f53098efc8042,
  0x822e13000590801001c41000380800a85d53b8080041b76f80038080d0bd00368880160ecc7c001e0cc660009c0801a6908bfc880920805b19000b14816208c48000ac067f9801ee08003ad080061f00836d0010080387d067a348012080075506d698801e027624002c080106942e80480a0026f4c000808004a3121f24801e08015411d1848805e03b4b4001408516370001c4816c0801f5107a0dc838a0800305976578817008025f7006b38804e080123701246c800c02d364003a080bf4d0040b080200935f00010090f2b500003080a4080fb4d003058801c080259f0006908002081ddc003c0803cf70004648030457f540036080050b0155f8809608064f900e84c801c08199f300036c803e4fe9c800f0051638001c9f59d0001e07da0c003c0805617008ed4806080edf4002c08012b302c8f48192c6a600014e0802e370ab2dc803e0375c8001268b43c0004,
  0x8666650000b8800c0804d59005380806421772800620211fc018c08122890004dc815a080280d0015d8865a080060d73aeec8018217b0c0018080026900d65c807e080783d013548801a0801bbf01354c800c080116f043414801e08004cd4dba5080280d4dc0000248968c004203ca28004608000c511c574800208005652316e880be712c8c00240ca2cc007e08004d50ad32880264d6c2c00420814c8d000158800a1e2a0c003808062650043ac80126a40900024049b08007c19a0d0001255e27c00a20802dc7000888806c8e0cb0001408087f7002af8803608006a3aa905c805408007c30368b48588080384700110c833a021cf00054348048004201c8540078080078b01fb6c80300353dc001a1fff0000540800e27019238805a22489c002403e39c0042080089b0d61c88090119ff8001c080485502da808006093c3370000248032,
  0x97f44c0024080f0170013748044026a2c000c0800a571deb4c828e080c7c10029f082ee0ddc2400040805e2100077480240806dc1007b9c80060896e800800866d800f40837c9f0001b080d4080f42b0012f880060fb194005a089df43000028803414556000060800f7f0fc36c803208084650004d080100800c8304f3508036034f8c00480802b99000bf480320803091028ff0804e0801d4b000e2c804601ad780050883aa801f008005030726a8818c02eef000540801aab01888883482c3fb800d2037074001208000951831b08012086e57f0000b48080083d67900004c800cb3be4c00ae09e8a8b00000880cca47440001e083f11b0000ec8024214214007e08001f708002a50071c1005a05599c00580819b0b0000e48078080340103f72c803802e64c00d0ca703400600b0a2400562c8f90002e080655f00e57480320848ff1000230800a0803d7b0023648002,
  0x9a0d10007e1b3444003c0448440068081a95d000c64804c12d404000e10b098004c08002a50275a08002081b059000334800408000a70514ec80060801021002148801e08038ff00891c805a0800e9504f30880260802f75000cac80ea0214d8013c1131c0000e1c52bc00a808006cd002e04832e08000bf08001372355d90030080052901c3088030050a78002c0800b471dd1a080220310a400480561e4003002b8b400060f89a00050080015101f48080062f5c4c00d602e578033e0802e79002cbc80300819b0d00031c800608002650495a08064080bfb9006078805a08001cf14f4fc800608001bb08d25880380801505018cb88004022e60004a080062b009884807008019510a736480a20800727b1eef8801e189744006608c54e900006080260800b7b005dc483ee8e4d18003e4149ac005e861cc0002c080116900e1b880400800dd301ff0880240ece200006,
  0x80015b0282fc80564c766800b473cbd0009a08004d500bdb4801e081f3850002a0803c01b5e800360852a8300006c800203d2380060080a39f001ec8803a093613300000c80320b56a00084045808001c03bee001e28afd7c024608002d7009c50813e0801d53005b54812c0803509002a4482822eb36800d801bc9800060332a4002e08024f701ad608012c36e1c001405faac0016051b58001e080002b0c3a8c805408009a308772c80120802db5000ea080020267a4001007edec0102098ec8012e100001d3aecc48202080d531000138803c6bcb20003603fd140042484b90010a0803e1d028c6c8090336e6c00220839199000138800608116f5000f2480da0802b3100e6a880ba11d1b4016e44246802700801051213e18800a09717c900000c80140800a7f0069d480660d21400046080c7f9000474803c4396bc0066,
  0x800683b0160c802a080015d2522a08078cb4e7000480805c0f002520808a08099fb000954806c0817591001be480145683940070080044901ec54801a08028750022e8800c5436200052026c7c0044080102501bd3c803a080023306af80802013f24000e8080385300819082ba582c1c011808000e50b03c4801888d1540008039be40052080c115003498805a0803daf000fe4806e0ed028001e06b7d4000a0801b55000888801e080285d000bac801a08193f1000118802a081cc1b001b7480120878be30000a080160685a400560819f75000ab880640800fd1002e80829aba5ba40056573460003603b5dc003a02244000020aa9e4005a0824643000d18804ec78a9c00421cbb18001e01b514010803c1fc034e08002dd0e72008114080012508003ad017de900102a9108001e078ec400189f9b040024084aa6b0000b4802a0804d0f000d508006,
  0x80306705df24801e080384b00b028801208007eb015e648020080046309d69c800608001a300df188042085d6f500023c80780af27c013c080085f0263f480127f80a8000e08004ff08005b3008c5d004c08011ef000e948024b8539c00084cd174001e0800c73005cc085ac7ee97803f607f4d4001608002a508007c9006811001415678800044faca0001a0800d69097dec80300875df30000bc801008077050016748006080132d1c9da080020b0aac001c0800dcd0b1bac80120854acf000180800208002bd1ac87c80040415a4009e08046e5000c38802e0810237002a0c80204577d4003a0800611121908801e080091d00defc805404887c0042080183b000fc0800c3b4228000c080de3b00033080300801855005730817c03ae08023e04980c0014151d44006a08021f1007bc0805c0817d800ac080007108002a10646b1037a080020900a7d48072280e98000c533cc00012080131900fddc8034,
  0x481c801580800db700122881022a1ffc0022135f30019808004c1006120810e1dd39c000808003b901e1048064025a1c001201a958001a7bfae40010080205f015324804e33370800860867cbd0000ac804e68c95000540803745003608802e0c0b3400300800c73367b3c805008006a31a848c802e093090022a081407700019c82be08082f10067c080e8080191b00fab0806e1348b40024027aac002208a2b7d000018805c0800b0301aed080fa080c1bd0006fc800808059bd00487480c449ea2c009c080003d1b2bec80500831ac500007c804c080224b01e1a4802a373e00003208004cd140c2c801038c2ec00201dc234005408005810044bc80c43422f400b40800101080035f05bc5d003c077c7c0014831ddc00d20804f3f01ebe08148080049d08008f90033f10306084e4150001bc811630ed2800b408032ad0052d080b8ae12c001220800de7069b44801c,
  0x15117c00ea0aa07000120801625089d3c8054148e0c0024080038b14f6f4805a08106af00070880182072e8000e08016e5001154802a08002d70854f880521127dc002408021dd0c4fd480361172d00042081198d0000cc80020800371009178800c08005c9005150801201a3ec0054080032903976c8042080d5590006408058080637701065080c0080026527867081f25861940014085909300019c803c554f5c001076bd7400803304c4018408455210000b481c2080003d08001012ff761005032b040001c0802327002568801ab84e3c00589fbed400380801807293eb4800a281760005c0801c55031178800a06a284015208000b5017510c02208002c5006ad4815e0809fe5001330804e0c801400360802441123008801e7f6a140006041aa0001c8a571800b60800a490298c480480801e070060ec81480808ff90031ec81b80d93b4008408044bf0005bc802e,
  0x3445c00060800b510081e08030162580003008008ad00262080be3a3194003008010c90020c480200801ad70009c4801608000130be5a8808c34e740000a0804e95000d2c80060800bc355e720802a5545ec002041e21c00240801091006e2480f003ee0c02aa08008cb005730815e080021d63a664829e086228100007882060800bf509f28480640432cc002402ac6c0042083be8d00025880200800e570ccb6880167dfdb40072174528005c083af67000050800a047cac001408051110308a4802208006fd0a611080aa0a961c000a220db800b0080344502f738806608004fd00388c803a080040f01beb8808a1d4024007a08093c7003b6080dc08000c10241f880082315a800060800dfd00149c80a80d7404017408007cf03d33c8042086e015000050801c08002590e1048807e042fb4027229970800a846f738027c01e8f0007608094b50004a48060,
  0x174750005054f550001e091d80300001c81360800a1f059118804a0804bf7000434802a08009494caa80802e0fb25c001296db0000902746200026080040f017c1480fa080010d5c652080da10060c0046080501b000ea080e00808131001fa08262815ab400c8083b1490000f48016300c60007208000290725f4801408032f9013ec4803608005930800a4900288902bc08000fb15f3f0801a08005294e74b4800a42fc18000c845c1000480216c0004e080c2cf00864c80140800283844acc8090025534003c058e1400be537eb800ae080316103e58c803808078d90007b4804e080003d125900802e0ac284020c0808fe1000a1c806408503410000cc8030132414027e080890b006c3881d20560c4006208038a7001a0080160362ac0038080107902f4a48034083bd4029008009d9021f4c80362ed110000a01cc44000c08011c300432c800808124450001ac8024,
  0x8756d4000a083053b0006c0804a0f7204004803381400a6080044508bdd080180803c1f000660806c622c98004208005ab125ae4819a08146b9000ad0800409acab50000188032080305b00056c801e148058001c0803acd035070804a083225500005c80f40800d0301c8e4804208005a7010170804e065c940038081a5c3000ac4806a080081505b4d0803c261d980620080413f000bd8800c09e180001208079ab00fbec800a0958c8000208011590b2ff4806c08a908100001c80de08000610256d0807c0cc3d80006080341900363c8012080112d002e38802608002ab01dd44801602b1d0001e0805c6f00093c80560800823006238803406cfc001047d75a8011a080c03100073c8106080045d5c22a880180809287003d98802408004a3047700806c0922813000048836805ffa8001c080043f0044a0805c02dad800dc08e5fe100003080a4758d880042080a5df008ca4802e059da8006c,
  0x80071f14cbd4803602f388003c088c1e9000030804e0800a31015e9480a20a803000c63c894c005c082405b000524801008020b90007bc80501933040066080483d017f60803a080170f001644802c0802a5f04b4e480060801d71004ee8802204002c00623ca18000a828a7d000186b7d00000a08007551156a4800e09aa500006080ed8b000784844208000e90cc6c0833032a1e000180806317002b50801219031400140c71bc0048088b19f00002c800648e42800ae08001e700fa54803ca90c4c000608042b50006b8805a06f16c002208000e3080013d0ae4b1002c0803b9b0039e880160873fc003008148ff00018c8014a6597400d60b2398002008042cb000fb88040a600c80050683a68001608024bb004434800c4f2ad403aa023140010608001e7059b74838c4a18fc002a083ca8d0001e8801e01b34c008e08012cd0f5070800e,
  0x45451c00040cd434001a0800d0f00a1508054035ee8002a080582b012fa4809abdfc600014080ede5005cc880a6060b04001801c2cc006808589bd0000a480700827bdb000a7480aab837480022ba18e400320800dcd6aa5d083ea128824000a080195b1cba38802c24ceb0004c3886c8003008021e500739880741b56b001b406d30802944522200068033fd0000615629c00123a03a000229836640020932bcc0004159f0c00600239040054080018d012aa48048bd557400fc87522c00e6d9a84800d80800fad1bf9c8800a0802fdb01b36c806808003f15798e480be080012551967880f0028bd8000c08045d9000bd0806210729c001e072670015008001a5080059300de11002a080004f0985e4804008006df003fe4839e032e600076080a62500015c801a067e40009602bb640010,
  0x80b3f9001f08800c08010870ab90080360801a35005994801808012c1008ea4800208000ef08002a101bee1001208141d9001d548018080907300ac84810e080095f862790800c05aa880004080ec0b0006f08048080022d49c1408012081d4f1000084803c080653900eb44826607a34806160801b590013ec8026080395b001be0807c34bd980020080170f00ba288064080064906c120801a713d4c00183ee58c001813ae04011225189800060803c0d001044801a048f8800100801f390096788030080006508002b3121549009816820800343625b000300800373016170800808227050012a0800a0809a9d00b2a4803c080055101ce84802a08001f704a1008008080166f2463b08004080075500e0b880420800529034074818827c52c01f808077d50024dc81360805bc9004a5880b004337800e811d01801741de0e0003008030e5001c8080c6086017300003c81947cc7a400641bc2ac00f80850e40024,
  0x67b45c001208043a500e1308006be923c008a023d9000660fdb6c0254952b9400040801a2d000aec804a0804681000580800608cfc4900005c80780802f4d0047fc80309ff1e4004e08001af1c4198803c0910255000050800a080018508e224800e478de0000408010730064388038089c18100005880120ab5b400280296dc0012080227500fc3081b2080144d0038ec8054080165501720c80401ef06c0030082d3590005dc8002088093900002080ca0415d4001e080305b0009f080060823ced0007bc80140800d8500779c8076789ff000960b99940098082098f0000dc800a08008f9047b808104080316d0269f8800c25dc200084ba06680072030d84047abc1680020803a83000ce08005cb005d3480182fc384003a414ff000920816145000e14804008001bb605f6480020800c6d007ee8802820be480042829e840026080307d0401688028,
  0x802fb3002d50803670403c004679996804a6ae9ecc001c083b5570001d4816408108c1004c1c8028080e1830000fc804a453dd8000a13122c004208004bd325710802a0808baf000294802a0804325001878801456bf40003408002cf82ecd8805644dd9c0084193eec01842f4aa40044315764007c0800c2f0c4584800c0811fab001d64802c02de6c002493e954002408017d502e2d480760802849002c7080600800283075b10802620b1b4005a09877bd00001080a822c36001cc0800409c93fd8800e03c4640028080075100dbfc801a8be908024c4e109000f4026298025a0800773003ddc80400c15e4000208007b51e5ff08046080e1bb002814804a08081a7016f70800408121d5000a08807e02636400320800bcf085ee8801059fe98002608006d9372d548016087198d0000f0820001b31001142d2f48004c0800565298cb0807e,
  0x8000a373cc048010097caf100000c8012080044501603880142f62300006080864100308c816c080b15b0001d4807e08d5d000020800241163d5c800403b52c002c0807d4d006afc80660800b57b2cf00811209c5c40272b6f648001c08016e50fc240805a125b8c00020200f800189c3b48003a093186300000c803e08040250014a8807228916c00785de14c00220800265415830806c029658001e01dfc400680816bd3000dc48006092360003c25b9f8013e0c3cf4051a080049300e6b8800608018d11551e480144a572c009408b817b00006c80c808000c1015014804608002952492408138080069d0022b080a80800757a1a7808068082f8f9000490801e9a9a540006019b880088603798002416cbf00026080009708001c9068195003408106310007bc806e0800047080013703c281005e0802ff5001ac480aa080b963001c30812c08020e30c0bd8801c49b1200008,
  0x80d405004e88802808010210156d88030233568003008008c30022388050066008006c080085d00454080d20800d6905c704805e0800301007560823c02b65800ee01d3c4004e08000c508001bb1185f1002c0800d8500a4a88046080c5ef00027c80ec08000e308001eb139bed016c06413401be0800071080044507b7a1001c080152905a4c8802402d120009e2e2e7401060803e290010c8803c0805fe7008b20802c1b4288005406e1200012a9db34000c6a40d4000a13db500012c9930c022414a6bc01140811f5900475c801c08001610216fc80500805107006e44803a32fcd0001403a0e80004cf3fc0000658230c001808b08c004a028670000408049ab035298804e0db894006640f980008a080ca8d003a5c80a40800a8501208c80e408af27300005c804808019b50e2f4c805e28ce3000661a14a4036e08069c501b77881f608048550305ac8080,
  0x8002810087188008c1d4c8004069e3e8004a0d5734004227fd700022080782b00294c8038a2bd1c002208018fd032178800c01cd40000c08000bf08004d504a5c9006c3e7e70002c2022e80036db586400160e2860001e02e5cc002a08003130205b08030080004904407080b408002b308003f5007d29002010ff28000c08036d10004f080100806697002df0800c01d4d8000608003010800305018505001e0817a0b0027f0811c08009f704bda880c0080393d0137a8802e1464b400aa0808ee700971880462ea07c006802684c00543e062c02e6086ae6b00016881b812d29800160800dd303e6f48098072dfc00600801ac900411480a008012d10014dc804a0a45b8006402a810017c07130800280802eeb012d9880680824fd30000b8802808122c90030d8807808005990dad488024473bb0006e066074003a08078bf004e608122080052f0ae67c802a,
  0x83b4ef00039c80060802e1f004f208066072f9c005c15754401a2080006d1c1da8800c0801a05026b80806008001a35dcfc0806008014e7322200801208028db078a5c8012080179b008b38802a0800cb5003bac806e080fde5001cd880e8082e10f0001c8806807493800a60801e8f0226ec800e0a838000de080615500a12c80160800905002658803204f12400ba272e40010608000c1030b4c80b4419394010808003b307580481707fe974006c4d469401e00800943146edc81801c0aa4021008a4dc70000a480a6956ec8002c17210000100f67e000540f2ce800240802dc509fed080060833d8100087c80781178dc006042e154000e0800ab56ec6388012424d24002a080005908003d10cd761001c0802c87049b4880480800097022278808608001f70095b48034080008b13a66480bc080fcc500011c8046080060d0e5e6080600808f71003060834420537802e201ed1c032e,
  0x801a87000c088004039660002615b7340028057324026a080007f02cb50805408000c1080016101390900440800ef926dc80800c08004bd096a58802e08004436243b4800e319c30005a081abff000ff480cc08018350020ec802a08003a901f090820a1a47b400f0080136d0012a4814808036590519b4812608004810643808030030720003206ef740030061bac000c080214f00593c804823ba84000a08001cf4bde60801a385234003a080602f0098e8800c0800f1700ae60800e0809b590052dc8064080060d006e94808a080160f0249d881ec080045d1a8ad08140b11f30007ccec0280006082d17500009c8024268464007a0806c31004a308058927de000860879fa500002c80c60a3dc800068c0d140060203fd400f608059ff0009108126080df4b003194820e0877c930000788152608a7c004808017cb00148c8016533c88007a080b7c100488c802e08793a50000788066,
  0x828d2d00012c801e41be00017404abf8024e080072700326c80480803dbb00199c80286ee50c002c082aa430001ac80a2a2bc0001802c2d0000960813ab700092c80a8084e6cb00007c81b40800a9726ea34803c08264230001748002b9f1e000188e3810006a080042d0514148048066e940030080139f0326048018a91bd4000696bc70008408034bb0391f8802a08068d10063b482300802a9d0128fc820413888c00760cad400054080577d00055880200804ce10245d8800408005a7045810803204057c001608001af5346c080120837d0900045c800c0611ac000208002c5048400800c080bb4f001d1880122b908400480230bc0040080017f25fca485a612b11800080807b1700ba08803008008273f2fc8801e08000c5080017f0351ed00040822d6900054c80a80d84d400201c4c3c0022094560000c0806c35000438800e0800407006c74801e080034701c9108024,
  0x80556f0004d88028023f28000208003fd08005db0084f50006087ad770000b8801e2c71fc00041ff35c00da19cdf00018a35040004c080c3470036d8802c059c5000040801c3d10fc0880687621d8001098b248005c0817807000820809a1744bc0014080f95f0017b4804c080083fb0ba1c808c14e754003a3974a000323bdca4004808001f301a82480362014c0008a53fce4004e08043b500c49081060837f930006fc80f802ebbc04680855140046096228000c0806253000960805c90bcd8002e0800c8334446c8138080011906fb1c800801a5dc000401d94c008c03a67c0060083d3cd000634800c65fd74008e08018d100a7e880481000047185298801e0800d6911fafc800e080103f01c1f080fa3a9704005008d975700001c80480800a630dce4c803c08000df019474802222617000060847c4500030c806208bb7110000208052,
  0x29d60001818e8500032080035b004b1c805a01c6b800245d0250001e080085d00616c80a0080099b0054248078080048100639c800808000fb08001f702c9e5000632b5c8008a01c77403360863fc7000038807c0800acf006570805a633cfc002a080025708007c900949900141898e00022080035f0694bc802408021dd005604802a0816fc9000900803c08a62290000a8801e15a3a401ac080e0d500049c805a94624003c00800095067fc0810c080169306d908803c080af09000570804a080206504dcfc802408b5dd500001c8018026eb4005808003f51000a480ae2ea8c8001208015bb004d4c80322c7850000a5f766c0056070c7000180a1e600172080a03f0015e482d6613290004204bccc00147f27fc00060802c23000f288012081d12b0013cc8004081227500060c801a08038410046e880961586fc0004b864dc05ac0807ef7005fac803c080b33f002b748056,
  0x86e353000054803c08003df01b90c80c0c15fe400f808022630397e4802408232a500007c80160800ec3182400803008022bd047ca0800c203f2800180803637001b4880060933fd300003c80021dbb380046080074b07647c8020068684006a08004ff018588806e0800f4d007f9480b2080037302d0d880f664167c01c808000592a786c828a0800a8500309883e8037ed80014552da000640802c69011f5881044eff7000041ed1580024080031d0173408084080004943ba68c01a081ba1500028c804003024c0002080032b017000801208c8dd700002c801e0230600078080bd000460807d09000ffc803c36e16c003208451fd000058807e0388e40024088da401a208d0c001b00800067080007f2d0121006e0879940010080025f038e8c822e080fad90010088002080148d082dfc804803e89c008e0832869000288808a13f85403800808b210001b48004317994004e,
  0x21d2c001e12147000660811333000a44800c03297c001208c481d00001880382ea678004cbf7f0000123c7554015246e5d80078208c5802440800443067d40801e080023308003c701cd7d000e082cc350008c881c208083290082c4801c0802bf900306c802042ae94001c080008b03a9d4801e01aad800d4080040700e690807e080073703b7048064080d6850009248176121c60010008002871129208134080374f00068880660801c1300440c80220409c800380800b9b00b428800408070bb00099080720477cc00ae08005ab1b7b30809e02164c0046080138b005f28800e080062b00cb54802e08001c996e5b0806851c56000464ebb44004a06ecc00022080179b0013bc80ba7b8f58004a08036af01ee44803014da34072413c7f4006e08016d30115108054080011b00ed688030da6c18003408006f1002a008012080249b021a5c80bc0801d89000bfc8004,
  0x819c25000588801408011c3003da0801095ebc0000c080025f013a888080080020b02fe5880540801acf01b10080066d48940064080064900b22c802a35833800180804109007b188054025500001808cf947000030803c0801c8b0008288024177b7000ea8b2b7c008a080036d01cdb8803c033810000c0800a7f0845b8810208027770087b4800e080e5a5000cc880a804bb480006a609ac0052b5e7f800c808010690295b880ae0aa59c00400806d310195e4800e94a9b000a60800049046cd480660803277052e1880123b7abc032c1556e4018408005db4c13ac802c0800355051fec801e186c40007802c4500096085e3e1000034801c0800565387c3c8014081f0670001cc800401dbec00541617fc00ce080052704b8c880cc082abe70001a0807828bbb0028008000e50457b080c20800655256874807608004190258008030082a577000060800608784390000cc8024,
  0x5cdd800900686e80096080235300c4ec802c59416c0010da3cf4000ec067a80046080d5b9000c548134085c4b900006480d068cf1c030808011050b9f2c834208001a5080052900adb1001025cb30003c4eeda8013a08004690f5c548072080010702b420807e08abd2d00001c80040ba9cc00060800a6f00f930802008000f10357508022082b1690000cc80361e2a60007a080033509dbd4808ebcb710000808001fd0283c0800a0671c400080806e93000d3c80a01311e40078c596c4002c0800c9d0075148070080013d1bc50480180e505c0036090ecef0000188078080085f0aa358800c139dd00018080e40100012080481cfe30000208003ad09f424802eae13b000180802ff5004a40807e082384500045c804abf183000120800107029c5c80160980a001d6025214015608001eb01a87884d8083d93f000378800e01d6cc002408007f700520c8076,
  0x564ce400140255440034d8c42c005a03c5d0000c02ba28009c0800151014280832a084b34023c2f263403ac3c153c007e08010c900c4208048082307b0000f0800808001f322d0c0804808001b13a1bf0803c08000650287f8803003c688002e025794003c6f28d4000608000e30800233127939002008008691f4bd88042082fa1f000184805a029b00000a08018e500246c802c0803ea100d6e4800cd0984400360a9a90000408011d1386f28806e08002e70b652480280806b5f008b2c803eaecb2000a6091608f00003c8008052cfc00181dc5ac000c08004190c66f4800a071e680038cf776800d60efb2c00b0080f8b3000cbc80f40a7e7f700000c8114080015d0404ac821e08002331669a081e6080191b000cf480060828d630000588012058394003a0800bcf0eec50802a144dec000c08009493c63b4802c4d81b4000c080cbb9000424805e,
  0x8005fb0029a881f80a3fa95000008836c080009708000d31dea81000a01ef9c00180800133074fdc802a080015d1f6c38804832fb980038080048100338880280801b650106988020095ee7500002880d60428dc0086ba6fa0028208004692757f4808a043a98000a08038ff004e3c8006032388003608038e1000ccc8002a6ea28006c090f5c5000020804609acd400d401d27c002808002cf0220ec805a7fa5080018082343700088880380801b73042ec880040800fad01a640806c0800713096288803ec5185c00766b970000bc08002f508003a90185d9001c080811d00495081040800dab01b0988136080017b035ea4820c23bfb4011e0806e803622b8d3c003a081172f000b70801230000059e2644807808133cd000b048068080a97f003d84805401df8c00047ece04006e0802cff01be2080060801e6d00730c8054d095ac008810f32c005c0801a1100373c80180802b990014248010,
  0xa75ec004e0bfdc000060824e510011ac80f6080040f23a5e8807808010f3006228802c080042d206e00805a83efe400160801051076f20806c080166f0142688398372088016c35c7c0007e0800d3d09f1bc80a2080001f09d80081da0814e09000cfc801408002a100847c80960812fe90008f8800603535400a204b51800880813d0b002268802c0800d2b2e1b40800682c42400061a23d80072082c8c700073c804c08a4cfb0000cc803008000e905543480240800071a6c5e4805c08038c90009c480ac0f737401b608003ad0233e8824221a1fc00d657b1a8025e082800100042c814cad30cc0046080396b0009d880360800abd00687c80080802ac501a254800c0807c8b000a24803a0800949253890805c1562a8000a081fab70008048090080715f002e44801e4e904800207a12c800540801ff30ad9e080303ec200004e0800b5700305c810208010af02bfa080460800c95026d3c8146,
  0x1d878001805a9080034050160000e01c4fc00240c4f9c05ec0cc90c002a080038b0057f08042080017f01a7b480140baf5c00163c1608002601affc01421656480066750dec001e0801807012d20803208089f500621480302da99c002a0212980012744f64006c02b604016c7e44ac00120801229000ff0802a2b9a6400262f5a30002a080043f17df5c8010080e8a900251480020240b800821652c40032080095f00181080f0080057700aa5085a0080438d00acd0801e71c97400cc206684004c0800107081dbc80d20b32e0008608008ad00e8cc801856899c004c086c57b0000cc800608010c1023280800208084f100023c80060b7af0002e08022f70022bc801208038d5014a3080240802ce903af0880e608017bf005f6c804008123cb000594800c0801e4f001c4480320240200028080007f5593b0805a,
  0xbf5a05000004805802dfb40008084334002e080143b25cc088122080002f08002dd06ed1501262ad1c8006008bb9800601bbcc8003a0802b3f00483c8038045514009428aa5400ec2a8f5c008406d6dc040e080127900eea08052080002b1838648018bd498c004e080006512fc30806008033a1002730800e937ab4001e08025ab0191d8801008045c7015eb88042093144000608008a501fe788044080071f9dece08042080092b00f914804e16cb40000a1c656c00260fd8e0006606a85c01ea080017b00bc4080660804f7b00b3948008080079f00812c80840800115011d1c828808001a305427480c4069a44000e080359900786881023a609c003446e7d4008a3170b80084080189b0e96a0808a8cc454002c080158300109c802808315c70002f4803619b2b8004808074150009d8803c796cb00050b819b0003608cf440036,
  0x33c9c005a241fb0032608004c1a4347c806c080037708007c90047b50036044b000064080673f003ca8804e08000e5080015b099265003c08001a5080051700e0c50098187f840066080021d00b188842c081642f0000b0801c2569080030080227f0db9a8805408024d900a6508012080016f116b74803208037c9022df8802286b41c00320a3b20004208008bd0064dc80ee03180000245fc4d800264b6b8c001c08000e90521ac8008080006b0369a4800a08029ed01f6b0805608430eb000304803601edb80088080064d048e5880080800655080088300275900b20228e401c25eeb1005e476980800060814afb000964801c080f4db0029c4806c080b9ad00675c8020089365300011c80101500240018080963500f9e480380800a9300172c80702f4234008a0b0148003e4a8b5c009608000676f15d080940310f800cc089e4b3000030800208029d509a90480240801327001acc80040b46b40044,
  0x5308040016078fc0009e0801e49000884806c08168fd00022c80b808f00401e6080150b00ccf0822a08ba90b00002c816608004e103ca50803c08000bf08001750986e9002a01ff5c001a080c5d7004210801e78861400b4080039707db4c800c0503fc0012080260b000fd08010086962b00003081a4080317f0022688080022bb800c0131098001c080062b066c30816e026574000c95138400180800eb1002004801208fe1e90000188008a5b8d80012160f2400222a54f000f801d0600018050570017a0802051023e9481b00801db302ae0c80042a453c001e067c0801460800745003ba48012084cb830000f882ce12d91400260800061080006505d2c1000401f9f8001e09f65400a2115d8800120800305036684801e08025e1000be88024080adf50007b08042405a5c00063abd80002a08065ad012f2480b60e194000ae0244340010,
  0x823ecf0000f0803c080015d0219a880c602652c005c07321c00fa089ee0030008006173a596084f80800e3b1e39308026408c640034cecc6400320800cc70883d8801204e02c002208003fb3771f0802a865c740042084fce1000078803e081441300061c802808020ab015d14802001c8340012021f38006c0813f070029908048052100008208007f70180848014070e440010080229d0ed174803e2870a800120391b400960a94a8000c0d3310006c04af68000c49f520008405af88014803a458015e027a24010c0800be9005cc4815608081a70019c882a80464d8001e080234500cae4801e08001cf00aa0080ac07cff800060801f4b00bc7c80cc1e39fc00b60528f800c464f2300036080cee3004eb480bc0800c07005074809c052894002208005e7045b10803e080534b024d84801215b5900012,
  0x8010bb01b8008052a76f7c002608043ed000d708090082d4bd0000b08028080004303dda0806c08307ab0002e880ba08028bd0ac494802c092c19900003480ac080148d018c84801469497c0022080034738e4b8803878429800d80808f9f002a5880540803e2f001a508012080230301eafc80520802a6b0208088044080307d01efe080166d82940044080d8e90006c48024080759700f8b4843e9d7c3803a608007cd06bd9c8036080007104779080120804f2d003d2c806e0800199199330801208003b90bf0148010080178d000c84801809723c00020800ec300dd188034080217d02db1080121e056400080801997000fbc80548242b4009c0889b3100001c8180021af4008208002b30d19b8801e8116ec0002080510700137880a802ac080070080006d08002870667f900600817cdb000ac88044080032b0100c0804c02d378009008019cf005c28801405006000062a2fbc005e05e9f800200800ac10097188064,
  0x801183002568808008034bb008368836097fd68003c08520a90002208004080069d01594880060bbcbc00ba08005e73859c88026056864000c074c5c00160743b80006050b74006685fe3000b6080103900151c80a8041dd403fa0800049443940802c08097150090b88006028a6c000a08c8f80006082728300018c80a811a80400320804a5d001538800a080011b232fd480120447f0003e0e986400520800755009b108032487b1c001009d9a4000e08362b10005b0805808000890e472080242a1158005c082bb6100032080180f81d000a8098a8a700002082f8096b7005c601c55c009008010fd044e3480280804bf10005ac8018080d5ef002244801a08007cd0764f0803006b2f00028080005308001910fb8210050080040700d640804e25fb34001c0801945101d9c800c2000005866b14c03cb0f964004404421c001001fa1c001a,
  0x80fa5100071c803408abf4002a080085f0125a0802c042c580022080026904890c8062079900005e0800fbb00266480fe27bf6800a2147fbc01720800a93007da0811608275b100032c81e62e346801c002e09801c272da04003086685c00020394c0000a01eb1c001203784800202a96c800c608002b3015644803609481a7000010802e080961f0001a4803e6aa0d8006a4960d400920805c05012b8082760802443033b84819e0800295192de8800a080055105f0f4802408009ef018e948026080025f00f650808ea6787400440800239a11b3c8076021660005c85a3d8008e0833cd700006c81281699b401ea0800239159ca880140f6400003c066e180064a31c4000660802c8102df848044080051b08007f700367500460802b3d037320804401a2a8000c2b82c00084066988002e05e8840074749e3c00ee,
  0x7516c000ca219cc006c0801d7d00181c806a08004cf019ec080843e62c8016ad48274034008006b9007a04800e88e688006a87d6bc001a0800061258640831e0800685a0bb3c8052a885e0001808094c30005d0800e08a404000608009e3008ab88024080014b080025100adc10046138bac00201ff7540070080025f080092b00786d0042080947b000c3080200800101018a30801e0801ca50023d4804e08608a500002880701549f8009602e8b400a811bd7c00a208008214b9ac88006c2d2dc005c08005272a58b4818608055b1004858822002f59800cc0271b001260815faf0022bc81aa087daad000030815808064c9017ea080240803191000548804019a7480038171b0800240800455007d2080181c8bb0001e067a8c003c0deb440028080127311e44c800e08057d3000310800a08058a30010ec802608114890005f0803696673c00b208008db5f5f208062,
  0x8b6beb000070804201c6c40004086c6e3000054803001dfac00620a9e20001c080b30300a9088020080056501f5b881422cec440146080023b0901d881aa08086750007b484d4083104b000064804e080e453005900800a08003d701a454800e04ca5000101a12d0000c0c5148001e08070ed00adac800c08000e3669eac800c0457d4015c080efe900606c80a808005bf0155048026c0eb180042912acc001cd994ac001e080002f0e742080440809b930006688004148bf0002408038410044e8806eb122cc001657e100004e37ccec002c0800b3f003a7c8012080395b00159880580803a3100124880ae03402c036c08016ed193f5c81741ff83c00961b69f0027c08044fb012eb88006035604001a08043390034a8801203f4b40036098458001211e4b4000c0822fbb000de48048080179b0019f4801ec084a000220801459025764802c,
  0x1fae0000a08001fd1fc944801e08001c90e1ff08080081e23900029080e8080085304fec08066084cecb000054804208405fd0001b0807e33b3c400ba0800e274b438080de1a8cec006008011ab00d8fc822824b88c02d20800463014db0801003fa5000de101a6c0062291a1001060800b7b00d674800e3b4628002408000290800425057801006408035dd00b928804e30969c004832814c00200801b23075c94809613c8e000303cf8c000540290d80042081a64b00071c803a53fe200002080001f0bc78c80700818d1f0007a4803e0800139299a4080a0072000012202c1f401b696a5d002a008007730026308184080017f219078800802e2e800b208018670017dc801e080022343ebb8808c04144000cc842eb8002e0800fa75db88c8042080d55f00262880240800b2d018d80803c08616db0000788032080a9eb000dfc80220801d890962a080a8037c500020,
  0x8003df00752482ae08000a3080046902e0890010468eb800247e65d00026081e76900113c80ba51745000040801e13002bf880184d52a802780800083a1667882520882ee500007c8034112b3c006c128454003e0b1c880034080eb6f000180802408006df015fa880180800c837b2f888024a63d4000181414b00044081d59f000b18801e0800bfb07bfd4800a51ad8800320800e9501967c80461000053182dd8807a080157d002644816808403405ca08044a500a25080100f3b1000aa061ae4002a0804b070036c8808a0803491023f14803c02f42c00040802ddf0009cc80242fae7c00480801ec513857c802a08100e1000798805014069800280812407001458801e01ba2c004e10000176316208026033734000408001c108003fb0101c5001408091ed008a0480c60283d8006a081605700114c8078092ea4003608041bf00265880260800cbb002e7c800a08387b50006188014,
  0x64e2000065572dc0006080a187002fa8802808001190c4428802a2f61cc00262fcc68003c19f5a000e42e6b38002408d5b000060800d87015824808a08003f50a77d08048080019900dca08048080727100a3f0808a62717c00f00bedfc001201c64800ac080004306ebe0807acf901400e4080048b03839c8058050e440014be3acc006a080b82d000fd880440801079181bb080280804205025920801415ff880034ce5b900056080397d0056cc812c08004070295f4810c080036d27bdb480240803d9d009bc482de5bb4d00048080052f00a1e0801208024d704eeb4807008004cf0d95e4805a080050b00cdc880cc08483e500009081762122cc02fe14c26800560801d7503230c805808007e1006714800e080232f0022d0803a08000fb08001850a8175008a04f0f8002c08020ff06bb1080784230a0001c83af1800200828a09000068802e02006400cc,
  0x817df10001888010080b963001578803c0810229001a10804a0a202c00480800e8700211c831e0e831001182f9280003c0800815009288830e117d0c00060803d3301e82080a00865acb0001e0800e0801e95002c5c80043ce3f4003c370fd4006608001f30161e8805408041f300e6d080084bea8000280814bff0001b08012080009d05b2fc80305b67ac001a08001cf047038801008005ada02198804e578bbc00187c6dc400083ced44003408009f500180c808c0800c61368144800c21a07c007608001bb08001eb052f39002405abd0002c0808939007898804c08001670168c0803c08007bb002b0883d408003558c162082020800e1d00dfbc801a08004a31040188034081466b001e00804495f8b8002a080050300afb480be45274801a411f76000cc7923a8006c08014cb34a790803855e080007c08002952fbab8803c0802527076cb0800202dfa40024a51c840012,
  0x20c9f40018080065516ad84807a080455301bae8824008059d1002af880a20818d400b20800cc72c0d30801204b4a400ba043c0800ba2f15ac001405071c002a25c138005208062410003cc8038031024003a0803631001b608426085d39100012c803608a36d900001880180ae1080002100098501ecbc8070baac7400020807ba1011930803c161198007808192bb00248880e22db2d402700800f7f0fe9948008080d4690009dc802a080022d032c2080423510ec001e527f60005449afc8003c024440001808031c305c63080720825bcd0001b48016a7448000089a787000602eb190001e0867aef000164809ada094000440800251154258804e080610f002b7c802a080023937ead88058669228000c020d00002c080153719f3d880540802333014e0081b008003c70317e080040908ed1000018801e081578700011480ba08001851b52388020,
  0x823c590002a8801e4d9824003a158fe800a40803e1d000f108046080032b08005f3007615008c0809007006cc4802451fd34002a080363b00ded0804e080b56900055c834c0f4fd4045e0803703011a808190085f20002c06a6b8007808007db0bdb1880180a3365d0000088024080f769000160802e08004fd3e772c801e0801247066828803208002f9080030500805d004e12e49800280800b2d01f6988042080c81d00015c803201ca50001c080015d080021d00db19009e33d9fc004e086da7d00004080486ce5d0000a08002870f7c7480720801079001638801808001eb0262f8801808292210004f882ea08000b508001e70e514500fa300450006829e84000a808104090005f080de0800223035eac813208022ed0e2c3081a408015cd01f59880040800c77108a80806001a64000022b31bc00343ff9b4000c57c60c00601b0d8c003005cbbc0038080048b36f9ec80400819e910017dc800e058eb0006a,
  0x1b918003c0800115080013907b0c1000e081e2bf00151c807c65bfa4004a080749b004a188034081a4790008d0804478cd8800103fddb800247497c0001a0804b5900053c808a01df98003404f6500048080848b001500800664572c0006087b6370000d880b40800c910109808024080052f003f488008020ee8009a08004cd2146ec805c08228b90000ac80222dc49800747161d0000418f198006e08110c90001c480f0081eff100014c80520801c33038bf8804830aa580402081e9a90007a4838a080001f075900810e08030ef0008948024080006708001d32fcde5000c7c1784008a080008908006f7026f71005a08254d700111c801803c0fc0026080049300afc0801205dd04003c25e34c004608003590514c8803c080058f08eda08014026c78002a062af4000ca0a3cc001e6fe8f00018080d3a50071e0809008001b724c580800c05a628003606ca7c002a,
  0x5c84e4001ebca99800061f02ec000438d294002401f6ec0038080006b08002e30b6c750028091e52f00003c8018080085d03939c8008076c34006c080285d00ca6c80dc038f7c002a0803a27001128801408003c70ebdb0801008023bf000ab080325b5454004602a7e0002a033fcc007208005030840d880360803835001404848c0f02dc0012080305900b400817a8dcb1c02640800b9b30cf3c8098479f84003a080006103c960806c26a288001a08019791be02480542aa1cc0042042da8000608008db073dfc80721e04e8002e0800a8100a44c800e236300001808e6f000a00802ff9002970800c080682d0038b8803229a8ec00b4ad1cf40066b8d720001208000a7080010f5364ad001c08039e500809480540cc48c002608009890043d081da08687dd000044853a08498d3000368800c0bb9f0000a5bf944001e08002b301e9008024,
  0x866ac800701e376800a25ba664000601cf9800c63a92cc00420805b2b013f0880441fdc50001c0801a21002418804403ac700040080033b0dc0b08078c21600000608001d300a41c807ea17a68009008046e500094886780800d4f14869881020802a2f042ef4803013a84400361134a8003808006a100fb1880480806367000e6880243471100018a72120000a0814ced00180c806615654000180eb710004a11589400660abdf0005e783c24001a08000c7ae44c08054080300d019da88048080002f08004431a763900ac08037ab000b70800c678228001a0809355003f34805408003a9013b7c8012080035f02b3d88034080032b038d3080080800161080024b00e661004e0800a210178f4807608133f70007c8803c080045d1b29a08320080179501df2085aa080d65d000f9c812e3f8d10000ca22378000a08006f7003aa4800c080071f088ddc80120e42b8001a,
  0x800d810281d080180800e950bc9a0804a7934b4012c13f1cc03dc080081558ff5c80660803db5003bd0808008015970354d08058080028100e2808002035c8c00767d5ad0001a08001c905fe8480240800b1118cbbc801c06f63c00788003ac000208017f501e2a88018232708001c02b080003c08012b30772c8806c08017c901d97080180800655cae600801a08004fd00814c801c01caf401e2080064d104f50801c08030d7001f38801e206c0400147d9224002e08001cf5f482880c215f6ac02ee0800ae72de848829a0801549009d64824c08066f500040c8010080460300105c802c0800f0d00322c800a09186000440bd8a8006412a2f0003c08150b5000438800836914800160806b87007ecc80440593fc0060053e7c00640800c2f03fd8c80240802443057fe4800e08061ff0196e8802201f164000e0d39a8001603b364005408017cb002b8c803e,
  0x19061800282da84800140800cb902b7f080541a1bf800c60963dc00120801ecb0011a881c608090df00d95c82420800713021388815495dae000da0801aff00588480c6824960005e0802dc5012ec4806e0802a9d022af8802e0843027000174800208b0e5d000028807c08016db027cf080540800d87007368808c081cbcd000970802a5d811c026208003350127c8802a3369e40008258424001208009f70b2310804c080413f0050e88050204788001e0800101080011b017bdd00dc080eabb00633c83f02f3ed4012e080005908000890d6389009c02ef90003c0803eef0197a8800a080042d00f8348044089516b0000bc800a10fa58001a245b340012069a30006608003d71bc6bc800408012fd001e9c8042080007f082c98805451c0f0003808002bd0170808288beda50011a0d6fac00101bd8840066b9b5300026035494001c08210850002f4801e08009fd0389708060,
  0x8002330247a0805e081fe4008c9d92a4002ad65d48000490f990001a055d9c001e08001f70a5d00821a080397d00b40c826408051470005ac80ea0812cdf00219081b00800265009330820a0801997148adc803e0805ba30007c0801801c7b0001e029b24002408160550001b48022080004f0846a8800e25d66c007e2a54b0001806f20000120800557003e44805a080135700c2d8804808001d3030f388058080021d0ed918806c0800151054b1080a201c584002007afa400240caf2400a221d40001ba01fb0c016808012710570cc8050d7816c001c01a61c00f208dd0000161a95440026087530d0000988012878da4000a0685b0002001df90007e25b4340174083dea1000064835208208e700106880f80784780040095964d0000188032080234500773c801008004ff014a6c807e080285d001c3880300800371245d188008,
  0x8026ef003180802a1469ac00080bb5dc00c4080403f00915c80740800ac10017a4831e0803095003550807e02e894008e08091ed00142880300807e7d002f8880f008004c1901f088230086ac730000388006031ba4003051254c002a020578004e3eb1e40042056818000a212e8c004a0817c15001cd0802808001e701eae08084026178006c08075d900750080b408052eb00b71880ec0592c0004643e00c0036080b2130030a88020081c7710002d8800a09e4ad500000c805a081ea1f0000c08072613e54014a0800e3524ed1880660806dc100623480180801a8910e9fc809c080024b287f1c806603ee38008401c14003b009fee001327bd40c00a608156470000f08012044b14004a080017f0c9398800c0e5220000a30d9d4002617a80000583dce30021623514c0038080030108753c80480801c09000fec80067b7ce8003c,
  0x802b6f017850804a0d51ac00bea69da0008c0800761cd3498803408004074999e0801808005c91b6510804a0800e3b0019fc804c0802e25067b84801a080025908004cd0085710070080ced70011108416074684000a089601100003080204b1f9000040801625005dd880120807bb3006bac801a080037301a990803c08001fd080022d00a2e900040804219000db0800808002b302b480808e090e940008084b1af00008c806c0456d4002a080ff4d00228880040801ec1003c60806008027b901e96080da085d5150000a484262472a00030080281f001100801608073c1004164806c0803fe90090b480561cbeb0000408104210023b880f20804c0f00547480e457b8c4005a080119b004d48800408003cb1d8c20801212c21c0002063ea8000c08000c508001f313ee21000a33717c00aa4dd058002e080011503276c806e064a000072b388c400a6b19f90013e0ff50400421f14f0006c08013670599b8803c,
  0x8010fd00e28c80a216c06801b845ccc801c82073f800a00813b6b001f688008443818003601db84008ece118001324f421400200a81dc004608000bf08000fb17ffd1013808021f508b260806e0801993220d7480100806863005244803208044bf030e80800c03c6f8003a08070ab00d2b480080800c73006e2c803c01f46c002e6c2c70006e468f14002803cbc400aa0759500024330ba8000a02a9cc004e08051d3001ff882ae02182400e2081013300133881b8080786d000d48828212cf5c002872cd2c00b608000d308006a3022469005a08840c0004080a49b00018c80c00800139010c5c804e0800119080052f020bb1001e01deec00480801c4b0016bc800c08009a9003bac8020555404000a0800821002268804a080032b006ee4803c06b67400160800133080022d045601004818edf0003c0a6a28001205814c006c041bd40006,
  0x43128000e06dc1c001e111b2000460264fc005c3ff19c003015563c00600801505049514800608010510014f080180a3cc0006c081ab800c6080011900d73c808e0892fff0000c0809608194a700014480b60800043049588807c091ef0015e08019490eb22c80f063713c063a046b60001208003970b6bd48002080ecd700167880c4022410000c08184c900016880500809287007508809631b9c40082bdfdf8000208009e301f024800c085a9c003a08001a30800617008749000c03d320001416eb98002e0800c5f0d023c801e02bf20000c08016330013c8801221cb040062105e60010807e3d00058080e9630001e080260c11d4007c0893ac00240802b13001134802a74fb8000301bf060000e2e76e4001ccaf9a4000e1522300018084987d000080802208015b501d34c812e08021130054a081a2,
  0xcfd40006008005270bc980801e18941c000c042c94004608914d7000060804805ae70002c080595d0052e88004081bad30006f08044032de8002835626800900f87d80060082b60f000078800c08002575e1ee0801a08ca44007e94b17000c4724db800480800e9502f89883d40804ce1002ed08034020d18002c06cf50042003b03000b2d8891c00560802051052a608028080064101dc7080500800ad91ed6f0802206591c009e03fa7000360800f17566dc48036080ac4f0007d88018080028d0af3d880160473dc00183670ec00240dac04001ed5c2e8002c23f110002202507400620803055025be880be0800a21cf81cc84383131ac00482cc0dc021e0802e6f01355082fe08516bf00012c80720800edb001050803c01a9580008088958002aa990640096040a480004080008908000c104c9810024,
  0x6268a8000a07452c000e0803a4b00cb78801c080703900be80802011dec0002408051970042b8800a0816f2d0005dc801405d6c40018518d14003608006fd1b88a08054080118100116883f40815b0b002370800654cf54005c08057050005cc80120751e800b20802077007a64819208006830401a08068080275300463080182ae120001008000354c5f008006083c4210000b4803235011000580802acd0856e08176080b6e30006ac803c0802e7f002b54826e08027730373e0808605c0b4002ac79fc00028080011b02373080180810c000440808819001d98800a08001af029b8c800810e53c000ad48500000839b2d0000a0800f2955467c803608001ebb4e0708020080098f06edb081decb489403fe0800a99095ed88024083bf9500037080469d2f24002c0516c4000648f4400034027438008a1a13b40054570d440044028f04002a,
  0x805903002220800c08d38a70000188012071e74007e08121d9003948806e1770a4000c2a54f401ce4cd3d805c40804fa900289080100800713159c90800e0e300c002808012470010d48002080003519640080580800f3116cc50805c08289cf000488800a08001cd21e1fc801873e5940072080b87500add0800c0800943005c5880300d32780054082a67300009080020800aab00478480760802479070f2080244b23b80042080062b013b54804208045f502de10803e54a51c02041060ac000c08120e900076c8054080016701eacc80067966c000340800de70b89c880260801d3f002fe4800a0800e4b02bf9880180804d9b0009a88078275ec801e6080aac9000dd481e0022efc005a080358f02e518802a31f62c00c003f18c003c10a0ac004e080017f01857080f008003732959b0805c586c58002408011fb012bb0809a086667900005483b00801229003a1c800a0705180020,
  0x805213000504801a08059210092b0800608005ab0de19480100394a40248a89664017a0800b6f031d2080600803b890032e08010080001708000bf66600100683e9dd0000a2ef9a400200805a9d006004801cd0f8e40042083ec75000060802c5fc398000a03acbc001a0802ddf008380813608013692cb74c8006082678300007880681e4c580006080034706f70c81ae0817afd000690802a08002e72e82ac801e0bd840001a080003b1d19348034080004303cbf4802c182314001015efdc006c04d31c0032080234501ff3080780807c73000d00849c080908500031881d00800df30011d8803013bc5800040c5340000e0800cf7142a2c80dc080356f009d7480020e61b8005a27793c00b20800cb93387f0800226659c000c080008b04399c80280800a31001c74808408018fd000e34805408bfd7300009c8048080162501a70c802a0800ae5007d708066d6b78c0008080f5d1005c54800a,
  0x8002c50422f8829e063cb400b403da940014080b0cb000644807208b0f0f0000588034080659301df10801e0337d4000e0800989003dd880d608005e77d613c8042606ee800e008391c300012880525d681c01100c0fdc02b835b4cc00cc1828fc003a03b80800680416a8000a08549bf00005480420fbb800012080259f084b4c804808018ad0057e48002082c77d00069880d808001150281d8802e08014bd01cc5c80e00800577007a2c8022080b047009048805a9aa2140030898014003208028310ca940807c416b38024205c5c40012080e2cd006c2080460d34dc0078426a4400b4080043f01a96480180804937003b0481209ec09401340800f4d06efb48004081e26f0003e480240800cc70bac0c8260d993640006710bb80030201dd8023234539c0006080008b0736688032080033b024f7c800a08000b5802c80802c0423e800b2,
  0x813c990006b880520800bf52d2e44805c0a69c4002e080166f2c8080803609a514700000c80e699fd78025608017b901689c80420800d55002a18811a08013bb000bf48020088f0e100007480700217ec006e080095f003218801026806800200818895002638802e0800de70088bc802a7d70a800624e070401420800269882cf08252080475d00089480da662578001e080455301102480240d411c000a080065b00b4608002ad3b6c006c1a3cd40004080290505a54c806208008590de9b8803a08005152ca06c803e0800115062368801e0857ae70002bc80840800101bf45ec820e080b4e50005e88258621af8003e03221c006c4566c400280aa40c00240f698400442258ec01200805219000d0c81420802cdb009e4082ae9f450400040800419014cdc80124d2f3800440810c4f004450800a0800acf0f0894801a0806db7000ef8805464ed40005a0800d03029ccc8042,
  0x7a6e8002675823c001003c0e4010405c1c40028087084000e0fb5a800640800c110a6b60800e0852f63000044803c0238cc002404aa2c00a608006b90026288012cd038c02a808058ab005bfc80d208000ad01b2e0805208000c5080027703dd7d008c1bd2a400d208013eb002900800608068390015a483d6c6e1a800064318ec00560c6370000408001390800199021c4900420830709000a2c801a0391700052079b540002080b5a3008438809ca069f000f4080122b00445880320649040012080028d007d808006056f3c002e0804627042288809c1121a001620800a75352e0c82e4d18c840060080094336a5c4803abb00e000240805a6701fae8820c1ba04002b80803455001ff0802e683c4c001e0820851000078802a08009250040d4802408014b718465c80980800445012ebc8028165d14002008021e9008b3c800cc6fde40006,
  0xd066980042080085f071034800ec86878000408001d3007fe0804a083ada5000124802a0801acf01e3b8803c08002b30388c080580ab0f000081fea000064080d2830065b8803e081a02d00064c802a0812dd3000dd880240800049080006503c6e1006408723110000788018083f71b000048809c0800029082d7080b602531c01b602c5880232bef2b40030137b4400b6023cc80016300d8c003273a338018408016190f4110827e08000b5080026b04dc9d012c09d6add000014803a080146f003258806e080060d0292948022090b167000048800c059fd00012c0551400a2080076d0a38a8801e3ab1d4001408454d500031480280804c0702d4bc804259a51000200801d7500275080963ce9b4014208088f3000540803c080bd610002288080136148000601ed240004089874001a080015b00b600800c080015db132a882080899b802be082ad8b0004d4800c080048b0110ac807e,
  0x586af40020059fbc004e7d04080034530c70001205880c001e3ebf50010e020eec0002019b10003a085cb4900009c801a08021e505f3d8801839d8b8000c080125f029de0805a08015970018dc803008a138f00005c80760800ddb0097e0810804305001ee088de3900004c802a080006d08001190240e1001c021f18006863f1b8028808001a50246f880180cc728002e080115f0291e48066391d70012256260c034808224830005cc802a0801d9911b67880100957180012030a2c007407469c0004035b5c001a041420003ac2b9140006081663700012080247f1d7800180f3b280042080eea30004a480f80804087000394803a0800aab0fa50080540807cdb0001c8801e0802395000d44801412a684007e08015372dcaa880760803d1f00f48c80d408053e900062c80be0c0fa8039226eb44009a0801f4914805083e4,
  0x11cd340010237cfc000ea0c150001e0a1ad4024a08004e100c420803c660e2800660b22b4006e0801c450e308080e8699630035411c418002606b8f40066019d9000a0ab3930028439c9f800660800641003494800c082b1d7000184807008001e704f05c801e080062b00b2f8800636612c0062080a543000418802a08325d300017c80580810607001c74801a080cf650010a0804208030df00413c805808009ef01173c8092080049300d8088060080254f014b18804e080d187001d0c807c08021b50b172c8134054934005e0801bd7000db08032209c440010080010f21521480180807b9b008ed4801208008710032b8806209d86400784e8edc00a2080001791e50081320800071080014b3191b500040800d690b3d0c80b408002bd6e879480620890c5b00002881a2080008b01ae44803808079f300172480b80803145006ef4859613b728000a11c094000c0801bf7006414800c,
  0x80001747115c826a080dd7d000498831a0802e79000fc480300e7cac006c080b387000d9481e479664400ec17970400be027c00002408007cd009378803c080004904a1c0c03c0f469800380800089080011b027da9002a0216bc00640d9ca4001a524ff800607e5df8004c08014b7002670800811cda0000608031f70032cc804091cd94001427891400344a487c0002081bd25000080804e09b5b4000a2aacb0003c080c1cd000168803c5d4260011608023c50284e486ea0800a974b8ea081ce0250940046242b38006e027524001c08000e511546480183751740006080356501e9a88036080d15d0002ac8042065148000206cee4001e3f743800661dabe400160800a13037740806c0800f5b00196880480802ac5031e18800608000ef67596c800e081170d00191080a6090705900003c801e083cc130000788036471ad40008,
  0x76548004a05d01c006408009710bd0b4817a0805d5b00bcb8800608000ef1cdbd480540801723004c14801408006d30021dc803009c224d00001480120815ba50028e88028083d18d0003a8803808023dd001348802e090ffa300003c809e0804291002a40803408003d735ad6880860803b7b000f2c802e102cf0003c080ff49003b88801e08001a52b3e3c80a408005270046f4803c05f204002248c16800f20804d2f000e9c82e808941750000ac813c0811b6700146480c808006113c1694801808784af00003480540801cb5000b5c81ce080004f03c4d88022023934001e0823b2d000a38801201ccbc00740915ff100001c80c0080010113719480d608001cd986b508044119bb80016080048100402c800808000ef033a1c80d801fd2c000a080cf6d001b78800c080065b00b130801808238b50010808018296d900050a05a700064080e1bb003c18801819c93800503a9c58001c080014b016da08086080105141afec813c,
  0x814ad30005dc802a2cc0580024081e0cb0001808036039bf400080800c310239748078080134f0d514c804031584c01e80801f39005cd480460c031800fc08010910117c08090c54120005a08002c5008cf4800cb6268c00486ce5a4012e080008b40ca488010080094f0046c8800c23adb000d8080050b0a5d80807a038e3c000c0800b5d7de1ec80a80801d09002e7c806608046790015c8814810000250dbd088248083a21300041880600429c8007c141d80002c0843c8b0002c880480dc5c800160800eb915ad94806e19261000fc11d1d8016e40031c008e085c1fb0000608066068cdc0024086394000e0802e7f071030806008002871a5bd0803c082640b000d48800a080009d08000f1042c85004e8f1a980018080230900067880120803dc9034ddc803608136ab000798800e5eab1c01260be2a004240ab288000c0800a3d00330080241f7c280078,
  0x39912400240977e6b00001c801e052ec8001008002dd021e58801408011150272e080c07f2760013c10ff98045601bb04019ea6cb00008a08002a503564c803e080118d008050802a08134bf001354806008005d5973114800a081fa330007f8803c080071f088950800ec2161c003673cd0800040802581008940800202b52c001e01c100004202d6a4002a58935800640800b651054208008080038f2e65d0803cc85e880012080254b001a148034bba79c003c080006d08005db0236f50032080207d008570819808007790799c0830c03cae802f408d04db000040801c0888e9d000138816407e34001ec08008ad0ce338800a08403d900030c802a08007bb24e7008002c84b2c001066addc003c0803f650338c4800e027c88001c080157f02a0f08042027a14002408013ed0012b48044450bd40076114f90003008000ef00fed0801e0802051008ea4800c,
  0x80752500d1c4801ebb96f80026080093508dea481500813ae300124c819607cbf00288085fbdf000180801402d27800b40824629000610806623808400120800ac10ed40080480802011075170805208025bd050b148002abc7580096080020b14f96c8060084b84003c080038b080050900eaed000a0800199727590808408000d34515d8803808006790079e880dc9d65600036043b240014495b44000c080cd090087ac805a284cc000100800e752657a0803e14e6040028487fa400080266ec002a49dcb0007e08012b9009d2480408d036c00500800f17001c54808e083029f0002b885220800095023e8c834e3a09c800140800acf00d6f0808203d59c000e08011a7001cf0803c081df890002c880600808843000ad8801e16b34c00120802ab900d2b880460800aed00410480b0054794004208017e9051da8804c08007eb0487b08012dc0a1c000e08533b70001708042,
  0x8044fb00ca808020475240000a08098a70047c48044080041902420c801c080429700063c805009f97c0034192c24004a059e30001008525830002d08030081517500021080420801613009b3480c60f6fc0029c24e438004001be5800502e017800182ceac8002408000d301de90804c08000970e17088008080bf71001558800408709250000c08032286174001c0872ce30000b48044087f4400460800f0d027db0858408021af00b8d88052080068300c714804808013570019ec834808005cf4e69b4802c081e57500029c803408005d1014fdc8054080056529b71c808008004c101b13c8006800710000408002ef08003ad004f090014020a20004808040b1000dd0803008000b304a630801e08007450095b48024afabe400220860d030001c8802009d391b000008801e0803899019fc4803a0805527002c2880080802573000c08800a080004908001e721e275002c0801e6d16be8c800603c230000c080394d06be48803a,
  0xf25700016083cc4700030c80c615ac08001e08026690633cc800608008f910b0f0800608019ab000ce48030080061f002ab48036080446f034338801a617df4004c05598c0014080b45b0001b4802466a97c009a08009ef75616880965c3724001808001150858248110090a4a100001480480800bb92125ac800a15b89800486984180072209c1c00de641388014c08510410000e0811e0801051000f5480360b0a48000203e87c002e0802c9f040d58803e08010af0108d4800a09e40d9000018803e080037367e974806a08002e72280a8808005daa80022026664003e08424c10000b881188cac18004a08001e7033f7480ea08014e30012e082d6ad815c011e9cd7e8001809b868002a0803e810011948012080f3d70001b0805611cb0c01c808004d50041b4831829b13c001c08fdeb300003c8008024ebc0010080189b00e4cc804a08aa01d0000988034,
  0x3111d80026080c197002b348012037f18000a0819d270014ac802a08001a5428c40800e03f60400640acefc001808c185b000024804a147988001c0870e650001e0809008075f5008f4081bc024b28068a229254004e1afdd8000808024d909d9d880241188400040334a40002008001af00fa00801c0811939002a78800608000b502c10c80240800b3f5d1d94802c0c6fec0006086444d000050801e0800191080023b0b8bdd00ae928b58001806b0d80064167e8000240801c33002ec88032259c6c003003790c002a0800815026c2080540800d2b00146880240d26d0004e609ca4007008003053d5a5c808c128044001e0b19a0001c151cf800260696a40012021b78003671707c002e0869da90001b0800c0801f850035e88020908c98006c0801c550454c0817a08ef90f00004c817408013670125fc810e6c46e8033c,
  0x4c28800720f0c5c0016080033b080047f011e3900aa0e698c03fac63b700024d14d08001408003d70eb4c0804608034910046d480e62cac58016e242984015c0800f4d003224803ac793e0003608129b50002ac801acd3fc000ac08171410000d880143670c0002a08008bf066d04802408001a5017b9c80640801183009b64806208049b5002308817e0807be9018f9c802c0800fe91a9da48010080003515aaf4805008001c1046eec80341568c4000608001cdda19f0800208005db002e7c80b204cb48000208be1dd000014808208001cf080023305dde100c8080385700e4708256082d1b100036c846a0806a7b000250802a0809e5100463c80840a08bc0064080028100942c80240832ab500005480962db2680018036f780024080006102d480801a1ef0f4001008003fd044304805408022e1041c4c803c08057d1000354802612bcc000ba08029830368d4800608cd32b0000408058080150b00a950803c,
  0x40700400620fd02800546bde5000d053f610000c163e48006608029ab0053f48036080229d056e80806631a6dc00300ed90c00066544f800960caf74000605d75000128d231c004a0800557005c18801c07d82000e0080017f0800185064ca100dc080119b0039788008080005919b0f8807801de18001c080aee50015908030029df000860852e850002ec80280811fa5001e9c80e607aac800c60800d55855b24801637b6900056544ea4022c46cf7401dc080289f003fd482fa06ad80002e36ce7c00061452d8008a08007c308496c808008b7947000014803abbd0d00006082c3bf00015c80180a7192d00000c800c0803923001be4801808012c1001a3480180805c770018e4804a6bff3801b6080250700652c80a0a2b21400e0085f0f9000274800603dbd0000c526ca80094033db0000c08003f10054788038,
  0x803ea100060c8060035d8401a00b7d9c03dc2f631c003c08004e100af74826a0802921004218804415fd90005403f0b800700802ba90005b880243427e000360326ac00683790ac002416081c004608000c5028350801e85cd9400540d7ea4006e151790003c6fb4f8004c083c763000180801a08130af003d04802a356cd800161cc59c00140ed284001c08013af216d74804401d09c002a080440b000890803a0375b4002c15bec400f608004635629a8816c08002c500a8008026080041b36abac802408047230006bc824008008334d1c04831e081cedd0016708082081a7d1001bcc8030084e85100038480260c61000006025d4402d6081458d002ff88028d437a800122a2ebc0014056764000a0802bf3006dc8801875b178003c0800d8d002d30801a08000c106dfdc80222ad7280012080002b080006709b8d5003c,
  0x1d26801740a13a0006208040a900481c83e831b1a4003c71dc840018080041b1aca54801e080228700ed78805008001cd0fcce880300800ec3004b5881000824001000858803e0801327286c34801647448000840973d3b00001880120390b4001a08086a50084e08070082c6350003c0804830405000c0080064d46b5d080e4091f12900001880146f524000480258b0001208a64510000d48016066720006e69cb140064080121f40e1bc82700800043a10184801a0800755218ae880300387880064080257301e1808020080796700274080960301cc0046cead080356829f340024080165504021480880800c6172a7f4803207f8a00012080087107b2d4800c40298c00040806265000f84804a02123800180800c07066358803a052b84004402a24400281580f4006e080050b20fd708046085003b00008480200bb634001c0803a67015ef48018,
  0x12f114000608017b900f36080560feeb40030aa23ac001608296a70000a880d20800259018cb48012019f20000c0f1a2800362b5594001a08069b300251880580a5138010a0823f6f000404805208000e508000f102aa81001e080036d0257c480361d13d8003843d9d80048c09fe8003c08028df000d60802e0802335001dac80907b794400922da940001808024050047b084bc08003c701f1d883304c69b8000a08002950ad91c800801f174001008019cf0120b480440e1464001e116f30001610e3b400180800989264e34803208002ab03a210800a2dae0c0072c50a48004e6ebbe400c6b839b0009001e9f0000c074da8006c083416f0000c0800608c029b000024800c0800a7f002f94809e481ae000f6082874b00012480cc2b05640040080037700eb448014261cdc01ce080539f001e08804008000a708004e10332590048,
  0x8000672724a88002533aec003a4d9070002028d350001208010bb017fcc80fa0813b250000d8800602511c009c05064c000e0812dd5002ca8814a083d1230000c480220819fd5001440800c1b90780206080008908001f701c2d50042022708000a089ba4005c0801549007abc80b403505c00b20806f7d000600846408a675f00005880580801a0308284880c01c47480048b466780008080085f00f1d880280800683186a08803cbc1660003008005a7114cc080080803be3021470800c04adf80028080078b3d1e6880140310600036080480700127c8054055cc4008e0800bcb8ba3d081040901bf3000028803c080002b741530802a5ac9dc065a080040f00e788811a4ab94c0034080cf07002eec801e6eeef00044080630d0088b8801c0800065080010743e571001a022994002e080006b08000971dcf410036080387d01a304803c048a14001a0860317000208803a080038b00417c8144,
  0x80949f0007a480b002149400a0083b3ab00047480c20804ac501ca00803c762c68004008008a5d4dd08802a0afdac0048068c3400120800d5538040080260801ba7036bcc81f63696d80260080210d001948800c9a18700018080102100e8c080180800cbb014470802a2d166c001608533ad000090807e157614001e616f08004a080a8c1002b948024111eec0046080bb5b001ad0801808007732301c0832a0e864400d20800ffb0163f88060285d680174080b477002b208032036d6c0004080016108002e30193a50012080006508003e50cd1710008080c8ed002300809608011ab01bbd480489af16c00a2b530000060121c40008a08012fd0299a480a2080114506a6a882d4080207d02b1408024080002f1115e88026c8b7a4008208000130800089138a99000e081403300186480580809c6500765c80e008005db0381ac842a089aa8004a081a5af0018dc802e08048a10058988036084b3a100006c8012,
  0x801b2f013bd8801a01d90c00120806db1001b4080220800b150015248024084a5850000cc8084080109305dda4813a08032cb001b3881680802b7b00053881c20802f290006748010080167507b00c803c093a4400324dece8000a0800283080051b00909d009e1c37c8005474a2f0001c08019790010688020080078b002768800a08006f15da86c80560326c8005208000832640e4800e100be8001c0800db70024c0800c26a67800681ce458003408000617a8230829c6f5f980070174cd80030080049d823a8881620800e7d009504817403369c00729e9ef8007a04278400e808028490011f4800c438da402c60800bb9004d0080601dd1c0001277bcc400040800071080065b0255cd00500851b40046825fd800027e61dc004e6049e800ba047d7c0036080770300122881ae04014c01220aa128002a080103d001f3c802408003379f70048004,
  0x800565004c68804e065484000e08001e70089c0800a024e340044c1c244013009b2ec008a2bae5000141246180042086864003418117c00020886fd1000088802a0e062c00220800359009f00805c225f88002a08016eb0cd4b4803a358680000c96b3280062095e3400ac0801bbf1b89dc812237187800640800b8d004440829025d420002e081daeb00009c807208b860016e09066c900002481260802f2700157881aa080092b946e6c80320fa1000030484ba00006086834005e08009ef0054a88038adff680084080690100fbe0808a4b95fc000c0800067080029502795d00723b261000540800ad90c6ec88096037fe4008809ae9c000608004551555e0802a08000bf0ae7748066080015b24024081dc0800e8703f9588378052808002a0212b400040800fd10042e4802c0808893004fb4806408010c1000f848042,
  0x2ce1a800be08087bb00f87c806611364000c8080142107b250805a84bb24002a08002a5080040700cc69015c0800a1f004e70803c099e0800220a86d8900000c8068081b4330012f4802e080011906d36880180800ae7001b7881b0080438d0008e8836e080197911cd64802208003df016608805a081a50f0004a4801e19c33800060ba51c000208000a703054880580803c0d0094c8806e06c884001e0801a11005150800c98f5a8000c0881e0004c0803853001728808c080045500be7080be080bbf900993c831a085598100010080dc08b7145000048803c080008b6f867080060466ec002a0ec6d0006e100002b5c973480760812761000108801a24af940042aad6b0000c0800445443048801e0920a5100001c80a808004810e207c80646ee77c000821a4a4002208021a10262b0809c0800b6f310878810a08009a9014b9c8576521798003c08002ef017f80801689a99c005a0800175ae6ea08114,
  0x802b4b0416d8800c08004bd01324080280800be10022b0800c0801ab9139428807e0800de5107d24802a08007ed22cd88806c01f05000ea080062b02c7848074cd07840096036d18004602da44006e08001c90111e0801e0291140118081c93100011481681f3fd4010a0b887000360809185001a9c800a04c470007ea9b8f400121a517000841168f8001a0306ec009a080161902f400806007bfc0000201d2b4002a080074f007ce8800408004072341e0805a08070390036fc8126081683b000720836ed4aea4000a080008b08001df0384f100361e7dc4000e08080bd00a7c8806018bfd8001208006d300446c801c058f5c00262f1b00004639dfec017c12993400b804b0fc004e7f305000800804e6700b35080100848c070003f080ec06132800a20806a4b008cbc81a20800acf062bb0800e0ab674006408009ad00186c80c2,
  0x80f3c001608003b3020c10803c08005d502f5f8808c08077590094c080ee127fd402ae0800d2b1608e881ea081180d00078c81be0809e8100bba881e00417f800340a50300048080047f0ac9808014081426300267880300829497000148805808001a5080027708d5b9001e08002f900cc9c803e080013300e110801201e514005208023530ec4d8804e0814a350003fc802a0e2458003cc0ab60002484a818001a20ebc400c417898c002a080187102edb8801e080277300066c802a0800a7f24a2a8806e15736c0060025c4c00220e2368015c08007e101566082003ede20030008000df012820809408013bb1ff8d8813a022edc007875ca04001823ffd40046a2efe80036083f57d0001d48056080088310258080220e4894001a0800d1f01f378808e0801885001e3c804e08000b33ad2508002080b17900017c8016080395b00e52080d8080010f07ffb0803206076c005a,
  0x80125f00d2c48042da7fa0001227074c001e08028c1006f80802808002d700c0f0806e080098f0148dc808e0800b3f2eb828800c08000a308000a75e9aa100f208048190018f4800408003e5b7d674805a08004c106dc8080360800df3173eec805a080097700192080500837e8b00004080b4086cf80058080076100796880540800065077700803008004454972208008879dd00012027f5c001608023c50b004080c6083e1e500024c80e008012b30e23fc803c20dc7c00460811fc90047d080060e240400383430c400ee044418071c021e2000a8083673d000050801608117ad000714803897cde40040b540f4005a0803401065340815e0860fe300004c800c081d8a500016480120803d43001288800a1194fc00080810f5b0000dc8004084e227000054805a08eadb5000018801a080cb5900274c8016080110b009e88800c08000672a45f08056080048b0033048040095a61f00000c801408003cb062224808208a1575000018800e,
  0x808333000378804204823400240816abd00012c800c08058d501686c80420808d37009ed0807e0800cf702bf2c80440b248400a20801d5d00645880ae05384c0066080244d042a40812008018d1011d808534222f6800de5ae0bc00425201c80016c8f85c001e0800fa30d60b0800cc95a78006c10000130800035387481003c0800185038658800205281c001c080260f005ba4803608006110205208030100000b08002091f1401001a0801d7104f6f4800a035c58003e080010f01b47c804602fc10001271c79c005c057e540022080079d56f0d08054081adc100094880480d3608000c081eebd0000c080c60802bf907731c806e0519c8000a04c20c00e008046d3000c4c80a608017091bfa08802a083c40300036c801e043f98002608485f50000dc8012080430701e96881960822c6100062480b42ec5b4003807fe2c014e4b41b802300b2948030c080ffef000760801e,
  0x80cd1f004f8c8020358bdc004c080004908000831132bd044c080025f008084800c08058150052b4806a0800139080025101710100980802419007990800c0800f176562488028042bb80038080023302d59880100448380044086ad3500007080de0800ed502497480ee080a12f00d788808408005930270f0801a09f68c00ee6ecfa0001a0879fd900016c80464c032000263590d4002e046968009037699800aa080b7c00ee034008006e0ab0f400460819acf0007808030080122b00c96080020afa3c063a182f8800140ad380003c03f7580028be7988006202e0ac0042080043f3a20b08028d32f6000680800cb321587080100932b27000030803e08002f5067ffc8004080029313ad5480181e02ac001a1733f800d69be8cc0050120f44000620bdb000884a11e0004e0800a1310374c801a019db0007830df600004,
  0x805dfd000a34805802e0a4042e089120000a081e199001284800e06943000041088e80084094020006204340c0052080008308b7b880800801b7f004fe8804c140ee0004e0d76ac025408000e301e63480a208007c3013c18801c08005d1d54aa08036080d0cd00537c800c6348b400300f753c0012036768005a54b604000ea2bbb8001c057c90001e39ecf400605c17a40036038e6800020739cc001008000b56cea6c800e043478005ea704e4003e037af0003484e11801d40da160002c165a18017803b628000e18a88c001c083af510001d4800608000bf0156188054085b0b50000908066080f1b700063c810e9f6a9800c208013f31e3d0c802402db3c0088100af4002a067fc80042081364900057c8020080621d006d4c803402387400260808189000a008052,
  0x80eb390010e081fe0800e1d31491c80123a51800042080181d001224815e080062b00e2c080d0080005908001a30e3521032c0814fad002ae8800460fb40001ea2524400540809f370001bc80a893f06c0072618828012608026dd00264c8098084b55900017c800c0800dab039ebc806608003ad14b46880360800a6301d464800c10c9e4005408010a300fbe480222cfec800a208012df011f1c8080084311500013c80600800a67037fac8064080076d018bac809008000e502a21c8078080006d238554802c7aa20c00e40209540138,
]

theorem S0 : RSFrame.seg 52065337000000 52065337997524 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510510414414114510114514514114514514510414514104514514410514404514514114114504104514504510114504514414114404514410515515511544505155514514554514554515155544514515514540514555554115554550510555514514514554515114555514404514515515554514115015514554551514514455514515555511514514554555514510114504454115555514514515514554544515515515554514555554114514504515514514515514415555515555554515555514514554554555515555554554555110554514555555515554554554555514504514554555515555514514515515555554554515515555554555514514555514555555515514554555555514554554515554515555554514515515554554515555555554555555555555554555515555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065336991808 0x0 D0 7673 = true := by decide +kernel

theorem F : RSFrame.finOK 52065337000000 52065338000000 52065337997524 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510510414414114510114514514114514514510414514104514514410514404514514114114504104514504510114504514414114404514410515515511544505155514514554514554515155544514515514540514555554115554550510555514514514554515114555514404514515515554514115015514554551514514455514515555511514514554555514510114504454115555514514515514554544515515515554514555554114514504515514514515514415555515555554515555514514554554555515555554554555110554514555555515554554554555514504514554555515555514514515515555554554515515555554555514514555514555555515514554555555514554554515554515555554514515515554554515555555554555555555555554555515555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065337 * 1000000 ≤ n → n < 52065338 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065337000000 52065336991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065337 <= b) (hhi : b < 52065338) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065337 52065338 RSData.cov b hb hlo hhi
