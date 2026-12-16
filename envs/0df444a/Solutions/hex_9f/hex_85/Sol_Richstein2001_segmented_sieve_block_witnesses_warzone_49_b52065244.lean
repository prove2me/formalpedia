-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065244
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:20.816178+00:00
-- url     : https://prove2.me/submissions/8f812440-6b6c-464d-9e18-8e38852816d7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065244. Every even n in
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
  0x2e9e0003001b60000300802c59002ee0800c9a6a88007e08001d3080025106a5fd001803b6f4001e0847fe700012080440634e8006c0808e7f0031c080060b2d9c00b8bf913c00fc08000ef0177b4800c3180b4005c1178d4002408008db01c8a48004352eb40036252540007e080944b0068dc8086d99118018c0800515009760842a08009231a564480f801fd2c011808002ab00b28c80860897e0002802aa50000cae18a8001a0a553c001802e9e4009c082825f00044c803a0b6ce800480811a4f0007f880184f7148004a080029500bf5c8036080432501e4188030b015a800280800b1531ae988018080033d035478807e080085d540984801208008e101ec788006080e4710044dc80240805f27001eb480500801445290d4c80481004d4002e0805e07001c088014080609d0009e0800c08001391e345880040800f250039c0803c04ad781628,
  0x81b27d0006f0802a026f04002408004a30232bc800c0800067038ba48014db224c000c0566a4006a080062b05368880260b099c00960d5df000040802ecd0617b8802003d8f800a016aa48006e83f92c00049a73040002155e00003623eae4004e08025cf005c4880c60800cfb287314835ac5bdf8002208013d515a8e4806c08bac4004480a544002408082b1000cf4815c04619c01360a29d80032068b1c004208012d10089c0801618ef3400180297540014080016708003590162bd003a083a2fb0000a8812208007eb0199ac81507e2b8400244dd914001c238af4003008001757ff6d4801208000650800529057721000c0801505000ca8802c245a10065808003a18586c080e60c97fc9000004802e0801639005da8802c087a7e300004080a02efb000056066fec00222402d00006080581500cad48024034fbc00ae,
  0x80008b08000d3068389000206c64c001c082b8dd000624805602090000100800eef01da60800e376d44001208006fd002ba0804e216b1400ea0800fef090bb080040326280042c7e75c001aaaf2d001660800c5f002bec803e080378d0096c880e807d08800de5b212c05400883d401dc0204ac00303f2e54001c067a34001808015c1003f6c800e2bd7800004083659500028880120801ee30ebf14806222f43000182422600058080055711de1080b62230f400100802ea30005048020ad87d400660809c1100c4d88084091b3cd000010807e6fca0c001608000b5014d18808408000a704c92080440801a23002108800c08015110028c0800602b7b4001608004b10731e8808a080b76d00387c8570098697d0000248114044de4000e06cd1000288b9080002008005950326c080060800617015a04807838aaf4005408149b70000c48076,
  0x6e2db80042080163d0d2bac802c082ee7900034481420802ba9014838813e08000df06780c8114080010f080017b0cc0e50180080602f001ac4806c0800aab006edc808c22d6d4001c080efdb00507c800e0854e0007e12fd24001e08076b70003b88006080121f0e8984802408001750737e4801e08056ff0003e880461429a403420803565000cd880260d040c00840c8cfc00060a6018001c080123700273080980800bb9002f80801614444400f00800d0100240c809808004a3015b8c80a00d2aa40008827804001208014a10798b080c6602cbc000c0801381026ee4807c08031c3002a0c805608007eb281d38813808178c3000928810c080005908006cd05a0010068040cf000061d2004004e0800c2f002ae8802a05341c003a080006708004490b4241002c080a3870035a880fa0801a9300843c81700c4acc006c080096b0068e4804638b83000360800a61011e148066080029300e3e880e008182b70001e88028,
  0x800cc7004f8c802a066dc803f2083b9bf0004c4802ab35640002447cf18009a080065b763014806e3758d8012c0d9f90009408004c100a578800c0800eb704f4d08008708640009a02ac3c0096080015d5552a08152089f0ef0000ac81a29ecb6800500492c8002a04b724000a061fb000200803acd000c508010080092f00f69080080804e67003880804c03af6800120804fa9001314805c163904004081873c03da080022d48c5c881960800a9301f02c802608059b3012920805e08078ad006ce4806e0802a6506bb1880280800c910023b8809c0802e1f017f40800225655c0078080502900ed1c8016080ee0f0011a0804e080bf6b00038480661a27e800020801dc503aa2c805a0800f1700430080d6042774007244a6300056d66874002a95f51000345e0bd801b813668800780fc268003c0801343003b90804208011d709944c8022,
  0xc88c2f000004801e2906900040081a11f000090803008017b302a990801808003b31c6c8080061bd71c00360ac66800aec657e402640808c9900038480500fa0dc0094029f4c000605c13001b208044f902da54801881ed1c001e080102b41b340802a4c00640012629d580024080116f40fa8080100229e0000e080044300cb548108085fefd00002c803a0803c29004ec081680800265011670815e0801139062a5c80cac5d7e000260800f6b00184c801608930a7000048821e0801b6500181c825608ad5a50000c0801e042ffc0030080268301c94480506a915401a80c2f640038761524001208007610084e0802206d9a40050082136100037c809c11cf84000608d5a19000058803c081cdcb000080804e487cc400640a1a0c003e08006d30556a080be6edc5400ba0803437082b9080aa080143300544c805801b654002079df7400d0,
  0x8005cb080b288004080259704f1108002080038f042b44801ca68e04002c08003a9d78cf4800a08154090002b8802a08086a700f17480240802c3508127c800e02bfd000be08439f1000084805008b0b4f00001c802e08aa6ff000078802608000e387e29c800a08024cd0978a8803c080201d000a80800208013f301dccc800408040df002a24806008007ed4d9694803e315ae8002a080028743cedc8120086a0550000bc83c0374854043e0800e1d75cea88016080002f0ac5e4807208000b317f38880a4090b2c3000010805231b7bc003c0800a853177fc8002662c50000c80bca800040801c2b00cc3080242e2948003008003371671d880060800bf500687c801e0800a1f0028e08020080330705a320800a080161500d50c80d20803a1f000bb8802a05c73c00c8080035908003d1004785006c080949f00e9fc8012080329f019f488046090c8400420801915002e08808a6d992c0152080028d00a7808108505d9001903cdef000c2,
  0x2c7e8002408005d5003e00804c02ff58005c08000e508001850419f1006a86c37c006608000c5025710800808001af3c610080221137240074080151f00277c8052722a9000360800c410312b4819e080244106a00884a04708a801181814e800380800af123ec58800608059ed001b7c8076080d3930005d0803c069738000608070a500167481e608022870091e0805013f04000240827fcd0001b8800439285000266d9fb4000608000fbbbf5b8804c08001071ca880802c080079d002f4880240810c690000e0800a23e554003801e4c400c6080181301fd50805a087878700004c801e037360000a08005650235bc802a08007db00e9e8808a080026908005bf012e3500500801db7002e3c80160802b3301cae880864ddbe40010103524009008356570001d480ce0813dc500023082da10d13c011a097324b000018804408005db240040801608001b700ab0c803e080467b0023488436080085f1b02f4807a,
  0x215ac000e582740006a10000df0209f4803201bc380078080018d039f0880223f3aec004a0980c0005208016eb000b7c80440806d0f000314800c080da0f00125c802a081095b002168801e04f8d400c408062ad00033c817c01d2b4000a0800355080044f0103f90032080020b08002e7045d250034716d6c000e0448d00030c5c05000769123b40066080203301147882d6336cb400021c167801360e3094004473fcdc001007c67400360e17c8000e9f8cfc00160800c5b01f3e080300800af3001b0080a208039bb01137c819a723f8800a008e929d000018825408001c16ef6e080d20da71400300800089080033505b3fd0066080207d0009b080a0080043f054ab0805007495000366b63740018a0e24400040935ac001e080ff8b0027908056c4e7fc001e0412880016080006d08343c805c08006bb00356c804c080038b021b648032,
  0x2f7474009e080500302b4f8806c01f430014a0804a0f00151c805a08003d755fdd8800c019870014e0800f5901d76c80e0bd9074001808602bf00028c8006080336b0007488018751e88001c08022e5055b9080540b73780030080384b0165d880240804bad0070e0803c08000832abaa8800e08b021f00002c8328080160f1acb7482e2023328000e2d7d9c0034d31b44004a61ece0000a0379bc007405db2c003a0802329011a90816e080041b01fee4801e060be8007202f424007a08000e91a72c0801c0545e80030080013d00cbe88050080036d0183588066083fd0300004c8024081f4ef000914802a080052f0452e0805808000430c621080fc513c18003e118d2c001eacd5c00030c49fa0001c0804dfb003168857e6146cc0046080085f1e56a0800601c58400620800a99039130800a0800b290ceb1480d40800685238da480540805b0f001d6c8088,
  0x8029650648f0803008000e30244b0809e8595bc000401986c002c0803b89005d64803408d28d700003c8020027cc4014202452802b2460854001408001bb01aac4806008000e53121948034080e3c900404480320801f0d000d10807808777010000808006080460100793c801e081c58500060880ca75ef0402a00800c8900cb7c832008262d300016c801006788400021b4900001e08000ef08007f700edbd000a0800dd500609080020819021002014800a080013d3afba8800215b0b4001e34554800360800b031edf64801808041b7001ae48066080155f009c1080be08003b32c295c8410080062b0fcde4801808593d700002c800408000a71eb634800c055e3c00ba072c90002a02db34002a313ae8000831bc38002408000d30a1170807202138c000c08008410211ac80f408212e9000b9482de08001cf00a27080a8088bc210000a08082080085901a52c80180278dc0038080232702858c80ac,
  0x27306c011c08066eb004214806a521c2800840800209818160c1ec097d28003605cc94003808369b300007c8018080733d000e5480900803d1f00278c800608040b1014ef0802a2b82fc010608005e700ab30804238cd240024066c8400c80800fbb002974808a080030102050080782d0ef000061080140046080059508006110030a900b60803d91004c54810e0810223000b90838e08028310005dc810408021e5000eec801c11280c00420800a1300cc90802608032770024ec80d0910f8c006c080037106948c8018656964005a2533080032080b599000b24800601bf280046457524002c08938ed00001c81ce0818653000188805a080cea70008148028080189d019a94804e08003b308006ad00433900601cd598008602516c005ac6e1c800a0094453f00001881a6054f1402b008136e50009e4802611a260001caeddb8002408060bf000360807209285e100000c8006,
  0x800cfb6185d0801808005fb090a20804808000291a60d08002062be400820800f530031688024b17980003804d150004c0cb0e80008084f747000038803c5f585000700ef010001479425800941422c000a408000c508001015ed049007e080002f080003b10841d003619c31000be0848bef0000848066081836d0015d88164080625f00cd0080dc0804771000bb880301a365803080801159020a688004039ab0021804b9a000d00e9d00006608380ab0002c4806844801c000448f27c0056bf59d0008e083a1690000b480269663980016191ff40062134de8002408004c702ca50814a44585c009c5c803c005a0f9f10005896ab6000060803ed7015bc48128083e49700026c800a166110002c027518001012f8b8000805ad1800ac08001a500933080c00800dbd15f87081160800e21004a24805e25fb78029a,
  0x2847fc00440bff0c008a080023900d048802a087f49900010c804208063ef00092080de37be8c001c0801ec1030a8c804250b758003c03cb1000420864bc10001a4800c0f3fe40110757724016e0cf1e8000c0806b27000e808076bb515c00180803a310126e48104080070900223c84a20808c7b000618803e0800d012030d4803c08001f3010d8480461b68e800123a398c0084105f3c002008165050015ac8054085108300010c8142080002f080006d09e70100089b761000040800edb00be98800805d598003c08ab600016235a4c003003915c000815495400460802a6b0039788032080135701ced4801808132b50031fc8034083ecd70000e4804e14dae0003002cc40002008000fbd4c30080580834e1f0002d0806803e78000120800407019ea481981fd164014e08002f5080038f0281d10392083655d00011c813004cecc02b4081683b0007b4800a,
  0x8004ff05b7548186080b201001fd080a20c06d4001c087f70f000084802a024cc0005a08006fb0088a48066b706c0009e0804291000f8c806c8fe2ac00480801da7057b5c801c0ac7f4007a08016150066d081240800cf10d12f88012080042d04b21c800c08076c3008d6c80300800527172974805a080099b008868808608005772c4434804e2d0970012a08007bb014d8483560801633000e50806474df48004e9a9e0c001a21467800e2080033b0a82f4800e080019908002a504b129000c0801a2300afa08016180000da64b7480500800bfb004a84801e0802831003ce88006080b3870008ec802a0c8d980064082230013a09416b900003480a608000a308421080a212e1cc02e208034690242e8803208001a3013a748028736be400080f3b6c00060802ddf01c5c880040b83b0001e03677400b0080100f0132bc8388080a17d0028a481580802a1301922c802e0825127000b58801a087ec5900004c8028,
  0x81813d000390803208a00df00001c8006082169d000080804c08001a5008e0880840803eef028ce080380942700022080224f00b67c806609efa0000608ba78b00003c804489017c0046113c40002a89b14c001e0359d000682e9b20007c100001f2a5fb8826c080013908001af0101b100280561c0002a0593940012019a8800240800373adfa0081e603a32c001408004c707042c8066d97440004208c8c4b00002c800408cf9400440801079001cfc8082080a45900160883cc101910002a039c3c0102080215f014b088008080050927d82880400800029346a2880260800c0b1efc3480d80808eab0052fc801808000e9080061f00fa4d0160716afc0062080046908008ef0036b90016080b82700726c802c084d08100040c8034080e933001194817a080377500082880b6232db4002a0807e73001e5880240808ce300a31080c07972f000220b9874004a0854c3d000068801e08026b30ce98480f0,
  0x80037300a4d480360b3090000408005a7247e7880486173e800440800599027a90800a213294000607cb3000d408002d708005cf0069c9008208001c100dc148002080017f32cae080660816e2b0002ec808a0800bdd02dd408042080bd17006a8480100800cc703702c80ae0800df34ee7c080540805381004ed881e27c475c01fe080746b0005f881503c1f1803ac08000e9080038f01ad61007a0800d3f011b6480480807ebb00d544802e5d048000688facb000242f5058000c080ef4d0003b0803a080078d02b14c800808000e5080017b0ea855001008039bf00b7e48024080003b080006b055e25001208015650453c080060803e41002424804e08699ad0000a880c0084978002c0800de70098c0801008005c9118b6080540501a8000c0804e0502dd20803008492fb0001808042080059303e13c810a066e1802d0080179f006bf8858e0804609001714803c05377c00240f1ef4001e13c7300022080085d08088c802a1ef6780054,
  0x1d45000a6080001f168d5c80f2080e471000560815a0197dc0110080033700d9948036061f60004208023c50027ec800408021410619d4808a080a8e5000cc083c60800bdd0040d480563ced68008a08007b5987ea48016377d48019808032cb00289880147c5250002a080263b01dcbc803692dd90001601c6ec000208000e308001a50ce601001209a36c004608005d1018c9080360800061080014b2ffff5008a08006dfae1470805a08000c10707f480920de338002a0973c400fc0804bbf0393bc802e081985900015080c01faa9000cc0801e25000eb8801a085c551000064802a029570002a2425cc00f01f7164001c87c72c043e336a38003208012b3004804800608022a300a2688072081c80500016c8052084450f0002d0817007fcd002200800287036b70800208003590095e480b408058df00036480062a7da8004008006c5005748807240c854005623e7f80096,
  0x456184000608004eb00d150803cacae28001809c6d2d000008807e075dfc0006600040000c080556f00bfa8801601d49c000807c34c0046080908500b460803c08037f107bbb880964f674c001e08000590800071623101001e082159900050480080803b390010548048080f03500130c8012080009d9b0000800c079958000a15d5cc00323f93b0009408039410053e8804a080111500d1cc81f82fcdd4021c15810400060816c4f0008808010080004908001bb123ea100aa080108736e534801628e7200026080033b004dbc80340800dff0641ac800c11c79c006e01bda80010a5fca8005008001a503d74883ba08024f500065c802443e00400ac079c140048346194000808008518b78dc807e0383c8004c08071c3000ed0806c029118003c08009eb0022e08060083ce9f0002a08020080015d0a8ca0800a080007f076a3480480800823002bec800c080018d080027700b0dd00aa,
  0x800ab500d9808026030c7400180804eb50372ac8052102120000603e18400620ebc7000c008011f5009dd0800a0884c9d00003c80020b8d48005808000fb6a3f3880a2083438d00086480bc08000830945d4802208006650095e880f608001390597cc80080802c87000764801e068b30015419b40805f044a2980046080092f07746c802c08009c751154c802a080020b6f88908030027b9000705798700030080254f004e908006083401f000234805086f38400288dfc24005a0a4a00000e081c8a700077c806c0803b71000fdc805a263e780030080e329002d8880720804f9100190c80121545500048211ea0005a08043eb000904803a454db800180803d4300046880120bff94002008005db0d058c80426bf4e0005e080076d0e7bc480240bef8c043808001eb0abfcc84680805a950002f4812c01d64c0068080ceb700022c8060451d6c003c,
  0x93b94000c0801a0500489c808008053ff00b1a48492822aa0034e0801c2d00f854800a0801ab9069b7080a4081b81100017880120819865000974803608146b90003b880040801993005a30802408002e312ce588008080170f049c58800a186ad400420d5ae0003c0802b9901ea988038733748002e0806e9f010be4803c08003371921d4804e04852800cc08000b5073a108030080ac5b00375080146cd83800223ec91c00121b3e40006008006ad065880801e1077fc00140c83b1b00000480a60800b5701b2d080422088fc005408026c9001a1c80600800eef4bcd14801808002cf0fa56c81e0080074f00b88c84e81e9c2c003a080009d0880b080480814141001fe080260803533000e5480ca0800611009240807808000c7213270801208004192c27f480029a2158000a038d9c0012be97100014159818002a08004eb0fadfc800c081f1d7000cd480340844ebb000084805008008c33290fc806a,
  0x8043cf01eca88012099dd4009c0800517002bec8038aad5d4003011a6c4001627ebb00084042948002408000e301c4a0801e08003c708006d9004495000203e620001c5d24a800180803067000a38804808021d700f37880b4055e000008273470001204c9b40030bc786c0004080124702b194800601f1880032688b2c02980a7025700000c807e0425e8001e080072700dadc80ba08000c1051b28801e08130190017948012080644f0002e880020800773003574801008001e70cf3b48014089a1c00dc2a8424030208004c70900b0812a2bd91c00e6023950002e080810500075c80240800e95019a64803e08007e1002ef0804806ec20001e080a80b0001fc80042b1f040074309efc0036090d8800040801df901b840801e08132830003cc802a08002ab007b908014b6c2d800dc0892cdd00003080088f7040010608062410273cc806c,
  0xbabe800e474496000ae756954000e08018d70013b8808408051b90217a0801608020510022a4802408002510099cc8014a05a0400061a1208001c08004bd011400805c08016c300bd088072cfd7cc04ba0800557018270827c080011500f8888006080049d005dfc802c08953bf0000bc800a0800a494e7680803008019a9024f60805c08fc4a500003880100a6f68005408027a70174608036080049300eb44807a6c21400096081d023001004800c080224b0582ec802ac937d800600800e2f0084088036080135d008b3c801802cf4400247f2a940102026900002e5cd66c0050080032b0167e4807e022408002e08000f101d6dc802008005ab00836c8006253c60004801bad00094270e2801940800683009280857008022030046608024080b32d0009388070039fd800060268bc009c0800c77200a3c80860807fc9000728802a0800fb5003764800a056040003c,
  0x2f218000c080125f004b40835aaa02c400528cebd80038d492e8000c0805fcf001960806c01ae2800046ee800005601fc34013808326050000a4809408010bb0015548080080683b0101848004160c44002a0b6ca00050080ac57003bc08004080015108002d703b6590018025038002a1d8764001a08002a5018100803c13ad58001c0800d81006930800240a4d40004080017b0a0a94802c34fe64000408001e70f31d4801a063110008401cd18005a04c25c00040803c0d00c66c80441341340006080327707fac88070026b38000c08013811823a080620803ff1000514802a0809b35002528806c0800125017ed083240800fd30023d8839c06e3300018080be15003a40801608032b3013d7c80620803e7700d670803422f1880030080260506d9f8804403fe80004008010f3290a0080060801afb0599ac8018036b9400180816b1d0023348036,
  0x805a4d00124480580222cc0002022798000a0802a55001fec80420b6cd0001e03705c00022b985000280802ba9000d20801e179bd400360805c39000498801804af5800c00803491004f388050094efc700002880580804b770298f8801406fb90002e080309501bd74803608013930013088066080098900f6cc813a077098000608000fb57f10c808aaf71f8000a0802c3902313c80200802b3300736480a80801ab1013c3480461c0038016a0f85ac020808003590f666c82e42fa184009408107c300276c800e0800c91014d8880582ae298002a080f6cb0057248048033654004e0879def00019880f608001610236ac801e0808687000510800205dc64002208035ef003ac880260765c4000c01f814001808870fb00001c80c42cbb3c003c08033410091ec8014b181ac001208019b110b8488006197ad40054b73ecc0028080621d003bf483b6,
  0xd82fe400100e5f740012080006b08a7b0807e0802b6d001bfc806208011a73dcdf080120835a4900008c80120837d1d000068808e0802f110005dc80140bdb3c015c101654008e06a77001a60800bcb02a71c81b00719fc034844108c005a081dbbb0002c0800a08009070034d480680833d130008ec807c0c908400960800b030343688048080224b0011e8801208073e7005d9c803c08015431173248006152580000c0800083080038f0551b9003c1941f0008a080024b8bad9c802408050770035648038054f4c000463aa0400303974c400a81dd8dc00260801727070ea0801008003e504d100807e720bdc002c081b3ad0006c48018080138701334c804098e9d4002012f5bc00a84ddb84008808027af090a8c803c08000a33ee2cc8072050d00009e31ea0c040801f5bc03ae08ccbc900008880040817581000b70800640d76c0042aab2c00002,
  0x819649000a4880184eb3d8001e08136ab000314801045d73400debaf63000080808bfd0004a080360800a13013b7480520816c67000210805008e7aab000010802e0800373007cec8026080be2500044880404cbd98038c0805a95002210803602c8dc002e08039cd0071e8805a0886e2d0000b4805c08001cd0c73348078081443b00052480e45ae6b4004e14be080064a28e200006080139d0034ec800808013ed000d3c80063ebdd802ac080110b0a6de0800c080422f0069f8800a0591fc00ba080007f42d740801e1709940018080a2f7007efc800e080233301d4c880840805fbd0167b0802a147884000a21aa5800d206d74c0138080094f0caee4836c08071d10025bc828809e13c000e08001a50665f0806408033fd060618800632f2740032036c38000404d430002408028bb0077b8801a0804f070010ac80420728300058080110504ddc0801a0804e79020504803c,
  0x800edb018c18804a11f344000408284890001d4801a0800a210265d88006080902500a7bc800a08002e700a2a8803c08007d3836670802608002ef1e9964801808086d100d664807e94c238000408032c9007e3080120804dfb008304814c0d9e7401ba0800fad0a2420803008000f108001a303ac8102122d98fc023804d63401d655ba40001606dfbc011a080fcb5000120806e08c298100001c801c08054eb00f66c8002377bb8001c0623d000320b1c5c0088080264b0042e4805012b464001e083d66300044080160804327002f1c800208001cf03e51080462bd4e4001208004190097e0801808020c5001650806c08016e100b50880082eed4800b2912e6400b60800089723ff881360802ba3000654803203eff8001803ac8800fa086823700014480ce0a6748008e0325bc001a068fc80090081045d000218807008003fd4bca98c24c06f30002d008006f1980a608074,
  0x800b57549bc4801e08020ed1178d080360801369158f7c806e080033b080085d0045990492080694f000bd4805e089b63500004883f6083c1bb0000cc8008094e94005e4702500050081495f00025080300844f000284dc8e000a80800cbb4119f080080e29c00034080028d03eaa88078082d7e700034880020800985081e24801c01a07c002608286f1000160801001d340006806e2700004047778004e08063170004748050080279b015fa4802207f3f800380800925044a9880220925440056aed9b8003408016b501f9e08030080036d13b3c08044ae16280052cd0e24001e08000a3032a788210080c9af0002e882d221604c04cc1d98bc0036723870001408020e701ce9880300e25b8005a08664ed000154800c233a4c001e084100002a0899fbf00004c80280801a2f01d8d4801408010e70047b480180ccd24004008015d7002ab4807a09f92eb000010804c,
  0x1065a8005c080010d022f008010211aa000ea08650ab00018c8012080637d0160f8804e08007090030e4805a08ec047000018800e080fc6100425c80520f14e800923cbb6c00120802e5b0287f0800c080006d0a787880040800bb90105f080268a9d940148076f5c0062080c8f9004b7080240252b8000408000ad285d80804a080298f006d8480940f7044025802c394052a0802c59000740800608a240300005c8034080004317a804804a12fbc8001e08005ad0045dc801e08008e90334c08010680e2000c608037f7016dac80069c56e8003c0800dc711b4108054023658002c08065ad01e7f080480802e0101c28080ee019f2c0042261d20000608005db007f5c80267d6188000c080267b0402d08022080202702b83c800e02ab30006c7fdbb80028080d4890009d88018080371b001218804eb09f34000c0800257051f24800808054370002fc808e0459180006,
  0x8000a7080046303c6f9409621f6dc004c0288fc011c0d4ee401d20823d71000078809008036e9020e08811408000130e9160802008316a30007a080480801a9306a150800608035bd00067c80780804253016904800403179400320800fbb001348801c10000351abef0805a080dea700015c82180ba7539000004803408034450115bc802c08031670004dc80ee01c3500116080b1e5000ab4800c08008db02773480300797fc01ea5c64a8004e01f50c01460802eb7000950814e080336b0052ec801a03e740002808694030000308054178038001a10265c0058080170f003eac801a080075504ef5080caa27524000e6b780000300fa3a00046c6bd9c0008a3a05c002a08033f10299b0804295570c002a01ed48056808cae0500004882a882f8b8004e081a4f10000c4801c6d6dac000c48d344001408274d50004e4801e0800a67008a5880460803079063d5c8012,
  0x8000c50f6e6080360a8eb4002808001df0c2cdc8020c8c78c004c08603d900003c80b601a9200082040d3400260806be1004ab080400808eaf0016b0810a08074b70004c4802208033a1001008804e9f363c003e741b60006a084085b00012c8054081048d000324804e0804dc900178881a637072c00181682d40046080106900db00800630f29400120779d0000808000d3178cc0804821c4d0004e0800a7b00463c82da08037030032a081863fd7ac00ea0819f6d00030080ba019b5400080800fd9004004804cad1fb400720817d1100240081a46e803801260802669000dbc802406e70c0032086f1ed0001c0803c08005f338f9a88072081fcd30000d4802e080055104f908800e080103f0022cc805a080334700a4a880660800cb9115afc8030080073743fd24812a080081500700880aa5ec694005e0810f510001f8802617693c000658beb0001e023a5c0006,
  0x80002b08001f32bbd4502a20800259b0f89080580829b0700030080261c78ac00520801307001b9080967450d4029c02240c02f20c86e800260802b4f0005248052080029557b50880080a5ff80094080038b08aa2080184045b0000e080bb3d000574801608001f70f46c880080895e800043e619000380818a49000160803634481c007e08003c722e0b88028074358007e43c35c008608012370239e081140804d810029d8806001fec8022e0be3b07000004818a0800a9f0015a8801e0807fc90002c4801208003fb08a318826c6a6f3000a805c20001ea0806ff5001764802a0800191080019900d729006c0801319001b00801a0800c7756299c800aa4c868003844dbf8002a080079f03d33c800a080083304b2a0803c62b39800f2084facf00004c800608034af033248805e18fb04003c0e078400060800dbd0441d8802a0801ee300dd6481ce080010d0cde48829c124d9000d8,
  0x8004a3080062f003af9007a023594022e05915801b608000e91504dc80665a656000765fe1dc005408123dd002484801a080051700480880040806e890003f08012080026b036804802aa53498001a0828c6d0006f4800408016b500404480244cc50c00e005ef1c0346080116901873880240807ded002ac08020080026b028280804853ec7000060239d4001008020ff009d14806208012b5001a00802403df280010148398003257f884013667ada8005408001671079a08036080055d00354c80d49d016c03ca089d6b5000018801208008ef02b02c8012080bf87003cf0801408003e50faf78803a0800089054354825401dcb4021608666eb0001c0802e53b8b40032080141b002e00800608003ad54976480160e7f78001201ca34000869ed2c00c0a4db8400040805dad00cffc80260801da50c4ac08012083041300085c801608001cf0803d08042496aac00fc,
  0x8001b79addb4803c053bec00b408000c108004c703242500260802089004eb8802e08002dd04d994801e10b360001a080384700850c803a1ec1c8001e1ec8c40054080134f002b8c807e080004907ecd8828a08a2f1900005c82200987fc00f208011fb16fe20800608042f10003ac801c08000df08001513cee2d00601f3e6c003687d8f0002c052118004808020fb0e4d28804270a594001e5d7258001e08071c900ce54816808003f5003d54806608024cb00337080fa168864013e0800de708d1808012080562f001674805c0a9204002843d334000e1c25a8006a080029300eb1480540892b75000024800836cf9400be0837b010000908498080064116c2008068080a29500b030802808d38a700006080660800fe9016d34801e0805707007de880240800805003750802608035e70053cc80220806227007b0080080800bcb148ed0805e02a5dc005608007d3002a58800c0800083080026909eef1002408006a10024288040,
  0x801c4f002394808cb493dc001003ee5c0042080039700403880720800e9b00150c80080bfa94007808002ab177964805208054370043b080320805e5700c9d480580800119080020b13341d0012080091d055848807a080ecc000a027ed00044080075106092880341a7c60005a08002931de0748012c60048005c08132cd000130801604ac34003608006470982f88006022d340018040974000e081f4990003e080c60e3314013e085acef000238802a028b7c01ba073ad002d209f49c012008603ad0000bc807e080055121bd108088084ae00086a5983c0066c3da98000a08f814900003c8012080188502ed70803638dbc4000c080187d002214803c080010f3a829480560801fe70111988054b7adc0000408009ad297d38818c0800f530011a080420d571400d20814413003318802a0801aff0056c480620804219014aa080160d7ed400480801163001f748060,
  0x257f0031211ff4401ea0801ca31a9a7880fe02918c00240801237000fdc801208017cb001930801008003dfac88108006daa8f4002a0b4330000c87ce58005a080199900cf3c80a40800989006c4c80465e4d3000a2080249b0a6194800e0f2ed00028109680006802441000420e02e4000408007eb005e14806614da98023402f130047037d390004e08008dd1685ec8072082656d000430813c2d091802340803095028ef0801e2baf940012080014b080021d012571002008045c700bd508048080181d028b8080064bcb8400480806085002794801c02592c003e1eeb3000520800751001fec8008080efc001c081b2a70000b48026a327e800544f5d10000608018130010fc80ca0801a7b157c50800e491d5c00400820029001134801808017e9005b4480c60711d801520806fcd01d7dc819c08001af0bb1ac820c0880eeb0000348388,
  0x20b20001e081afed001a7c805c059cb40010087cffd0000548156080e6750001e0807a1b686c000c50aac400580801ad503ab848044080089f048cc480366ca99000f0958eb001300800d03274350806ec8abd4003c080266501e31c801006f6cc001a080009702d988800a080116901ce6c80207676bc003c08003a1080055d0096ed0046023df000260802d9d0157fc805e08a7cd500001881f208004c1004a94862a080da7d006270801e1d040c0080081906300052c802808001c10898ec800c080013d0132cc801e08000c5072ab0804a08104290043dc804208000d30765e8800c37c8e0001272379c002a11c9a8000a0802ae30009848060088b5d9000024801a080722500176080c4b2a3b800860815c1f00275c80360801d530176e08024736cd80004080005302e8308014030dd800060800b9381efcc80120803661000e688094080071f7a427081b808011d13268608052080032b0834fc81a6,
  0x8040670093b880220e8dc40138028af4000e08019790801c880100805fcf0233888026040864003cc65614004c0802ed300a8cc8018423da4005a66fe88002408007bb9dd490806608003ad1905b48002080062f14bc0081fe920adc00fa666c30000808007c9326e00803c08001f7041f7881080801f910009c88046080035905daec801e08003d103639080360804f3f0027e48006114198007e1c0e6c01d00200ec029a080834d0007a88082080e4d3002f1c802a090c300024082682b000e28800c0800f291f79d08018080016f009a8080440a3cab90000088028178c3800440819d870015e080ac08018f50189a8801a037f94002e2be768010e0807d03003bac816808010850a2f848212038a8800400219480048080678501b46880020cf20c009c0e831c000c08002ab45e354814e08071cb00c43881e813d04801ea0802dc70032c48008c4e85c000a,
  0xb1aa40006080006b0321908036080010f04494c80cc080015d080032b024b4d00aa1edd4805100277e8025e09b1ebb000014801208002e7ba01488004080015d059cd08006d64fdc00503ed4f40042897c800088967710000c896358001eaff95c00483ad1fc000608003d702f580808a080e25b005b44805a3a71a8001808051a301e948800c08009ad35c850808a08bc9dd000084801a076468007e080621d0003648088080052700c60c80483455dc000893f5e40004080007f0e8d7c8054152cac015885c5d4005246f548016808097b100181880240804b13001fe081d60801e0b13e1c48244080155f0079a4806208334ed000328800c570170002a156014001c080004f080005902cf4d003604bc78002c0808c27000200801e064fac0022081686d000d80802408002bd3d6d88803c2676c0002c568388008a17634401f208075250193308294,
  0x8001011ab230803e04ab04007672b9e8000c0972900030080032b00b0108042470634001e080006d039ff0803c0961e250000188054175590007866234000b066eaa000f60801c8d07d6b480060801931002828807c5a8cd000180800a57008dc0803c033768002acc1adc0002080235900a0d080161ca694001e08020b106bad880380800a392c62a8803a081023b0023048018080e6f300078c858a0800923006860809a08000bf08007eb0128350036270fc0001e82506c000e0801edd0023d880760805c1d00029480780b744400c0080b61b0006e4801202d708004808294d90000d8805c08004ff44ad6080460800119c50a5480722f5b3001a6080031316a7ec80180816d770007fc803c08005030f845c801812ab940036080c3d10051a080820ad1e4000c0809d3100786c802c077564000c0252740012080aa390012b0800a0800b2300a314802c1291b40034,
  0x801e170038c080043b2f08001e080356502769c811608bb1f5000050800a4bd67400120813e8b000fd880b408005fb05805080660802e3700f294808408008ad0045cc802408220ed00042c80143463240066080010f03c6e0801c0803e6300ff488042830db40030083c841000144804208000890fb100800208058030002bc808ab2b7a8002e0e88cc006e083e8db0000708028080c3c7006c6080746f6148003608007cf01dddc804210d0380040040ea80008072b3800ac08062a500c960801a08a245d00008c8022080010f01b4f8812c08013d9003e7080c20805da900829481ec0809bf9000974807208002a5046070801008075bb005af0800c080040900de78801e080016102e62c808008047710006f48570080615b00ae8c809608052ab0013d0800a080037100f0e4803c0801945002cac800c0801fe1000f548036cc3900000c080187d0072d8808402a660003e064114001e08017ff204358800a35bb0c0012,
  0x5ae4000380809e230021b0801c080040f0083e88030282fa800d20534e4002a89ebc0005a0846f3300008480780800a75020de4808a08026590066a8806c0a7190003e08007cd006ff4805e74ea88004408019cf000cb0804240060401d80800a631e1644818608004fd0a8390824608109750002048032080fd0d0031c08052080368f00054c800e4ca08000c40801cb5002a48801a080b3770093bc804808004070800593004e1500240f5534005a023c48004c080cf9d0073e0801e069fe402ee035388004e0a1c94001a1d89a800160805cbf000a14815c115b6c001e020ce80020092c2450000288012246944001e080035b744878801e08000bf0234f480180800a67003464800c1ef524006a6ef820000803ef9000069c857c00d80802b4b012afc808a0804d5901ed40800605717c00103a7fdc00fe0805149000598835a41c1ec0312,
  0x80094f013164802c067acc00640801ff30aebac818208011e7002530819208132eb000a4c808809c4e1900000c80140800dab1ed7d483ea5f5a00000a080043f804d1480360352800054080013d01b5b88090959da800620800259015be480a837a50c00a0118d94007e0787980014080538f0023c080547e282800041839f0002a080020b053acc80143b7c44003a08001751531e0806c03d15800140801ea1001360804008059ed01b7208024b464c80032b5502c0028080017b011db480120801835038700800c2b65d800f038b0f8013e08adec0020080009da0d7dc802808002d720cb8c8054089668500002480380803d6f0604b4800c308b04004e08002690149b0814409e15470000088094080654b000a8082b80801c730014d082182c08a000220801dd70015b4804a4a93f800480af8c800c408012b30b469080aa080281f00f8d480b4c19094003a,
  0x80193100219080720800089081a14803c1129a40050081c48900016c801e08e5135000058801608000bf04d81480023e96480046265374001a08043f10483f8802a080092f0091dc804eafd5280160c850c804e20802d65024a0480a00800277474fb48048029424009614ecf8005a08000fb080019101fe5501e80800115035c14800c0800b6f06dbbc800c09376ab00001c8004128a6c00320850dd1000178807e076864001c08086e900fd8c8002309380000a035b440026080018508004d501c1e1001223835400723c7588000410bf900036082c9810005948050082b19900014c801c080a30900245480e408036af050c7c807a4072700004600bb8001e4e06b4003872b99c034c2d8d24001201ae2000120800017080011920934d002a03bec8003e08070cf000e6c803c0803a6d00127481a808077e10199d4801e0801763036a68801a08f8c400061549d8000a,
  0xd2a0080044bd8ab0001012ff30007e040d7c0056080894d001f1880462e7f3400300d2324001404e3340016081f3e5000168801e08e65c001275f708000e09361401200800397019ba48034080016f02cae48222080015100df8080c8080bdb3000e5080c409c948004e02d6e401640806f6501c79c83160eee4800020b471c000c08024410019fc800c08000e303fb0c805413b8a4007208005bf0cc2a880160bce140096076ec000b0080003508000830777e1000c0f7b38004e08181970007e4800a0800a75028848800e080067925496c80100800b8d0426e48018194454002c0bf06c004008001a302a99c8078056a0c002ad0569001e808002cf5843c0833008006bb004820811401f5c801b6081af17000664802e08c15a3000030802a08000d301944c819e0800a8b02ee6080300800745034b0080062789c4000c08018d70bb8b48036,
  0x2421d40034176d9c00060800b991d7cc0805a0dd43c00aa080d603002738842c0800d8d7ae520841443152800760803e410021fc802c2702bc0006083673d0000c8801c080142100ee5080060809509009c3c8036081d9ef0001f880d80805d0b0003a8804a08002a10121348016080007f1af658800808012d100a558804ccfefa000420805ebb000834800e08000c108002f507a4810018295730000a08040450007d4804a08b3c83000058801c080dbcd000e1080129a7f3400388e64d400283320dc0090094dac002c08c021b00002c800a06ba00001e03255c0078080007f08005990212c5003c08035a10190a4800201e5a8001c080008b080019102f5e10048103ad00080080405d00f4f0884008001bb145d308010080142f014910800c08002f5005e6880380ed68800520800167038e148008721aec002408009890021dc800a120618001a0427340070080d4f9001bfc80080807d4500274c805e,
  0x8003f502bb7c8216085ac800464e4e6c003201c7f8005802aa08002c0801aad02f36080222f499c000e81a7000010081bc3b000c608036183ec40012080007f0c3a50800c080011b01d778800808000f1080013709738900700800095039d388008126268000c0645e0003008005e78816c0805a08009a30073b480161978e000f0080001f07920080a86c2910002608077b9000a4c80e2080006108000f18a6de1006c080071f00f0d88048080078d03c7688300080022d008148867408000df0e60b08006b8c5a400340a45bc004203c3d80002080030500cae4800c2d96440006325570004c053d780006136adc008a0801237179cb88020084807d000488800a23b734003ca893b4002605a2e0001806b510004e03d57c002a0800a75004f40801008014e72913608074044848000608016f9021d048096700300003c080060d019ca8802a,
  0x2b6044001407fe7401f60802b330b1e2885d0081052f00055880500800065840dd8809c021d100024667958004c080028195277080120811659000234803c0c5eec004802c934004a39bd70001001a6d00050080004f10b490801e08006a178f424800a080760f000f0080840c23e80008020738001608020ab0014c48030550c440014080085f005f1480729ec6500024080041b006a188090080010f022c28804c0800449006450801e0800d0f001dc4800e08015050d67c8807e06fb440016094d57d000030800836ca40002a151474000c4220ec001e080172319efb8801cb03be000020f320c008808022db000dd4805a08006550046c8800816f948001e052f0c0006080541100044080601cbb00004e08012cd0016648048086145700008c80c00a618c009488c23c008c0804ed100af6480b40801a111597e48198050bfc03fc,
  0x806253002dd080040801bbf000888803c08fbc71000030808c080071f002f1881b00808759001e28815c0800d690033a0800408012cd2938388026080008918e80480c001f4fc0046ac5240002608136790000dc802a08fdef100002081fc08000e919660880f2080028d0d312c802e297678009c01c7100006081f6eb0010a4802c61454c00120800167080043f017c4900461e240c00960802429001b9080020803d9d0201a4809c0877c93000064808e2372b8037202d0540266298408007205451400060800191bcacb880220e40e4002608002690ffde88070026ad8005008e08b100006880f00b0198012a034ddc002c0808b0d00688480300deb24000a38cf880024170fa00138080075500249080140922b43000028801207d59c0066081bc430000c8800a025044006643075800560277840024081890d001244802e137568008409b22000d2,
  0x802ae3012dcc86e208015430057c080500806df700182080708661c000b4264b5800140800fa1090d908012b23ffc000608010af0a9000801606cf84019403a77400f01b40e400225cddc8007482cde000549a5b1800105051e8001a02ca74000a0e9430001e0800d1f0c7d948084080426103b70c802401c3d4000245790000b80802e3308cc70817a0eaf6c033c08003f50086c4819208010850c7500801e081ef25000c9c8042080b1b3002f40800208002a1203bf4800c0e812c003076249c01020800a7f0083c080040800b11441f78801a269554005403aba400a808036d1004f4c800419a6dc0006159528008c0801025000fa080c00807efb0006a0807e2a935c017402248400b80802c9303f5dc81040802e030058dc818a032c1000560802ccf00f78480f0059a6400dc080b31d00069c8024035214004a,
  0xad79a80002026a4c001c0800bf5048dd4801e038a6002040e011801d00a3782900000880fa7f4e5c00bc2718ac001825250c002e080017501734081220267dc01cc0de9cc0116186cc800820807f1500b364800c0800b6f00189c802c276c4c00be0800abd00e4a88078a23a68004e095877f000024803e4898c0009c08000fb0800295034c89000408005cf0303008038301e70003a080321501caf48038124474000608003a90055a0801639cc84003822db6c0420083735d00011c81c2082f3bd000340804e080021d2e3a4480fa043470005608055fd0005cc802e5ebd68004ec39abc001e08040a9000930801408046f900036880460c1cbc00120803ae100061880d408018350020b0807608008c302268c80260800fa300440880340800fd307b390801e08075fb002ea48030080c8cf0007d480d8080028d01b444800602785800500801697031858805a,
  0x806cf500048c807a5d53e0001c53adf800d4adc3c0001e080047f01c28c80945873c4000608446d5000090801456c218009a3bdd44007208001cd04f5908792932c0400020809a750014d8808205f00400141c702c003408065ff0216cc8008080164f002a74801c08003c70095c48078080037701edd480440808d8500c9ec805a92dd600034081619f000348800c2184600024080009708003d7073a59003c0754200068a4b490000c080151129ed688010067368009e0800fb300bbf480660244f0001e7dd214004808006d90070fc804808002590270f48360080d1c30003bc80be0a5468009204adac00d2080004705eeb08216334ef401d20cf72000140800e7d0c1208804c080024b02b3e0801e09ba3c0014175f0c00941e8274000c41ffdc000236ab9800160806bef0002648126080229d107a00802c08000a702ba788028,
  0x80103f363e74800c08000e308002770ca60d0004a32f6c00720416a000de08001cf1d8fbc807205520000b40eeb7800e6080191b00121c80420ffcf80052021bac007a080bc3b008030833a0801e9504a22c802a08015d700b088806615f18c00b0080b6870001f480b816a4fc02480800de53a14a4802406268c00787cb724009a08c5063000030803c08008510ca848802008acec5000028808a7cb04400c40801c3d000d8c80da084d0450001d8808408083330011c0800a080229f02efbc8012042738007808038e302b8a88030081593b000258801e0fe1b400260885517000130800c287fa8005876cd8800a20801223002f1c82b20800083021840804a08c08400be08000ad0336f0832a080b46b006cb480d8080014b9427448002082e95b000388804230e8c4001810c75c004e025af8006c050980001e0d2f5c001e694f48008208000d30800359032cf50078,
  0xb00fd0001e0360fc00443bae3c00160258c0001e0b4f8400860a1dc80018080510d00333880d808083cb0019e88036081201d001c1c8012032168003a4041b4000608001e744d918802c08001150672b0802a062ad400d208317ff000118816808286510005c8801c08afb49000090801801db80004e081d1e30001a4831a0e43b0033c01e7e800160859a4007e082463d0002d0804e265c74000c0250bc004e080064d0167408032741e0c001042fd14001e0849f6f000300807808000fb0b9d3080120aa6ac002a036528000e0253e400460810e7f000270806696666c008601edb8004605685c00560830a990006e080cc13bb480040100d58002a3e1da4002c08016af0012f4801c0801ad700912c800808152c90013248072168b50008808137c5000960800239bd44008e080034702c340800e,
  0x19940001808036370017f08022065b74000c1fa094002408007d30c3744806c0801db302b4ac809c08b50ab00008480424321c800d42df4d0012c08001f71415388088105dc801b0080006708000c1051d39002a05424c006c1e3bc4001e0802897007080803029b860001a0803127003a04808808775cd00003c800808007c90dd09c802e1640d0000808041bd0501a080060805897003814802a2c1a00001801bb500040080340108a63081080809d01001ec0832603c8cc017222b9f002a208002cf39cdac802e0d65f0000208c0527000014800c08d584008408618850000348012080258105a698803c0804453052510806cb4101800187da00800f008211bd0015f88040255ee8004a02e1ec0042bc29d0004c3835680008198fc8000608004c1007f0c80220801d950059b880080825d930000c8803a03f63c0018080006d23a9cc802a,
  0x800445046ec480901029ac040e9932780060080015b00cb68805408055e70042b0801c3df158005014322800040821119000d50803008000c1019b30802a081511900071480248bb6cc005c0369a400060901c41000010800a5de034000c08000df091c4480080806b930002b4803408000b308000c51d0395003608245e10005408054050d78003e1a9a14001204f0e800d608039ef000444800c080059339552c80309653f400920804a6b0088d080ba08084830009bc8172408e2800240808945000690809008001cd010890803006891000320806e7b01960c8256080005908000bf35520101760221d4007e080699700507882e2087431100004c802408002393361c4800a080098f10bd388072182bec007833cc0c0018080e23d0072e48048080050b038cdc802c08032c90023d480400800683298e24803e0917aa5000010801c6223c8006c4c1d00006e1d32240076080094936f52883bc,
  0x5fda380008041ca8003008008290444c880840800233056950800a080078b1334f4803e1dbde0003008002e72c0740800c08005d1131df8802408001070bde60804c0800dc900d60880960202a40030080085908814c802a08e3f8004a128c5400160820b5d00025880c8309968014e04d96400809448ac012ca26efc00160802cb700a9f88054045a5000021ef60400340707dc00b6075608042a6edd2c0192080017506330080504820e0005808002b3575fd08014080602f00dc7880900804e5f00035880220800f0d00141c801408020330b41dc80a208016cf0a0168803a08013f9011b2c80540801df90016a480440a0226100001480280801d391bcdbc80020805f570136408024080de3b0008c8802808003b3080057700d399000c08000a303f750802c1aab98005e0800a130ddc04800e16eca0005230c684010803642c00d408023bf022dbc810e0801bef00a258832a,
  0x800ab5001f2c800e0803ea10299a8823e0801a05002eec802a080026b02a0a8801e0805e27005ba48054080305900e82c800808006b9003e2c8064731124009208067c10198c8801008216b9000ee8800ec4aef400cc03f1dc003c3a1464000a08051250005e8802a08004d5080051700660d00560800565005398800c0800071055880c01e08525c5000034803c0815f9b0000a4801208006df0077d88016033f840014080bc83002284801e0800d2100f0f8803c080247d009820801e1c5d6c00061031080016081117300387c8086082b8dd0005e0802208016d303345c805097d0fc00ea0407c800100802e93046f68802a2bbf9c00780331bc012e463d7803660848adb00004c801cc5801400cc08001f310fd6480d808028ed00648c836e04918000460954b4001401ea040006039d40001008013df003de0802a080496900e0ac80b4080349d016adc800802a224000a20000072b14c0800c,
  0x809ea10003d481680803275001f7c803a0b5170004808005090dff2082660800b89033bcc80224c2d5000601e1e9000ccd62dc8000e032e54002a4d51780006023a8c000408007d300363c803c08073e500633c8018080041900bed4800c080281b000744801e080348b00ecb8803208001bb875cbc80ee08013bb001ed8801e07b90c02c0c98864003c01a50c009408029e300b43c809808003a901fb3480660599600018729ad00070ad40300116085a00d0000c48186057028020a035cb4014a0800e6b024310805806ee800036147b04002a044c40004404767800100800455a6f75880140801139005330803408133790037c8801e81ecdc000c1ffefc001e1472b800260803be300085c809a0802f29011388832008032f901b158822c08001991a2f2080200800067080013d063261000a0710dc00020d4548003a08032ad07c0d480a8,
  0x5c6d000121532dc000c61a424006008280ab0000b4800e3fd418006c0c8b000070025560004e08000c704d8a48030034f4400320652c0005e0800d8d01554c800608002f91e00788026080064900301480280800f5301806c801e08beef70000608066080031d005244803c08000d304a40c802a035028004e08000e5080051b015d75000c10b45c001a080055100a060806a227424032403db3c00fe0801f010889b880b408000fb08001f701e26100c6080295d0016e48274830c1c01c829088c0008081693f00019c80067d30000036080079d00b2f4800a0801f0d02e380801a04cbec0034086296900003c800e063518004603d62c0012c1cab8002608012af0089e481d808000a709defc801e0800095080033707446100141bab080030137018001208021e500130c808801aea4000e080568f00308882aa0800cc7008fac80da081714d001d00807e123f3401c8,
  0xa3c738001c080011b0773d0803208003710155cc800a0a9e4800020952dc008a080010d040100801c026268001402d9a0003c08027c5021058802408016970565a0803a0803fd3008b5c800c0801a0300116480960800b2d6e36b88054504a8000c0080005303fc0081c408087cb000338838a0819e770008bc825e0aef1410000088198080010f0107a8819c181740003008010af182be0802640220c0052080a0210012f0802a835bb40008021bbc00100805c4d0006e48014020894000c1ffe6400640205bc000e0801f39000ec88004085ca9d0000c080843db648000ccf38a0000605f7cc0060130e2400781be49c0038436a0c001c0800359086db480020801bc5029c48834818e318001e5cf24c00960a12c0009a0801511025674805a08045f700040880a834c42800e605095c022807555400ba0ad7280004,
  0x2d7e4007c7365e40008080283106fafc8028b0d6e4007805694c002a03b280005608024410019b4801208007732e59108036089f240016080121d0fe2f8801250220c000c08053fb00234c80ae187080004208023ad000a2c808ad76bc8011049dc080178080013d10b738815eac9504000a080035b0360d8801e080976f001f2c80260801b9d1e058080062beb74004698c6e8006e728764006001d52401180805c7500f8348078c42a5c009e080058f00d9f080b8080420500be80823007eda00048080028d00c9b080120246ac000608040f9012760800aa67a9c0060080007f07b12c801a0438c8004e04c03c0226080bcd500015083d4107248000408023d50153c0800c08006fd001ff8800e0691b40024080026b01334c8004080036d00993c800e080006b0ab0208030086dfc700014080ac080169f0028f8803875e8480018,
  0xa3364d000010819e097167100002c82460a62f7f000008824003a4a8001c0801499003e70800c08002b3080048b009769000c0f0480001208002ef007bfc80120803be30010f8803c0f5c4000020d2eec012a0803ca700118880b0115c58003a07d55c001e083f283000318802428eed0000c08005c9010d8880121e045c01080801087019af480740222ac001808021c7056a5c802a89f188012073c29800fa97c65c010208003a12b5de0812608045ad0362648150080468100e4fc819a3ee400008a0de1dc000608e5e0001e20e4ec00b2080029300894081be080be7900013480060804bcb00aa98800a83f2a4000e01b8980066080152b0032b48004084af59000204807e08021af0007f88018080009504ab3880080801aab00b78880824c3104003e086b2990001d8805e01a6dc003e0805c001f808004c1041470827a6e43540374068ec4006c,
  0x1ff38006208a9c1f00008c812c081abc300085c8106425a30014608054910030f480222c34c0016aaae0e40040080011501611c802408568610002ac800e080040f04389880a608002bd0443648012080004708000ef03ca9900620800f430937c4802a724180003472ad880042080031301caac80ae9c71b8013a649b5c00fc045754007204fe8800d608025b1052b9c80840800f0739123c82c01dbbd4003c0bc3fc00400372b4030e100003d1d0ce080040895ae9000018800805fe18002a027a7c0004095663100000c803e08016ed0019f080760807267000ef480ba616ef00030bb70d0003c8f09e80002080b1dd000cc480068512b80048080060d02ac68817a083ed4700017c806408003fd045d44802c08009490903d4801e08075a7019fa880b2080314300b42480020801169004720802834d2b000302451900044116c78009608010c104c41480c6,
  0x8001910383e08094252ee80194080011958c85085f80810327002ca080420801d75007cbc802a08023350018d8801205a6b400020807a0000a0800c9d00119481400800043044444813878c524002e01980000140d3b880018d0e478003408001eb2426408032aaf98c002e08001510241808050d3e0a00018a7e19000580800ae503d5008134080da15004448800a080139f0347c48018046a7c002c09c7cc0034388e84003e0819f03000088800a08008db001e9c843a3d05700060080016f2ad0f0819808017bf0032e081803c062000ca07059c000e08001cf054e50800c0904c0500002880160800dc718729c80020d2dd80058080ad5f0007c8801e14115c001e1800011862380c0268acd8400640800a9f017b74806c080062b014724802a0800049080010f0675c1001e080109d01a2d4805c0800acf0cc4dc8094080003b06cc3c82785b199c00b2080027702ab70800c,
  0x80d4e700032481da0995b804aa080085f01ce8480c017d38400260884ef50000b880247b4f7000180800cfb011480801c080162506862880120800b57003e7c801e02cb08002408029870301208012081b8a70007148014080091d345c5c803c37010c012a0802635001c98812c3ac41000260801147002554800608a788000608000fb093f44805a080ed5b003db880640804d590249f0802008013d90092308024035878001801b1780052098da39000024806e080a54300d94886400800cb950ba8881040801d87001ab080420dcc9400348a935400060817dfb000978801e464964002a0800755007968800e08036ad005f44808808171bb0002948002d98008001208009f5003df4801208003014a7cb080061146dc0082024a80004a0800199008ce480361ab780002ad7ac8c000a085b7e90000a8803036e14800129afca40026080085f015638800c089b2870000508048,
  0x8056d5005e0c80fa0b7fa8014adbb13c05ac08018770764c4807e080095f161700803209eb24003a0800a99007ba8800c08002a12fe95080200d5ef0004e08010a500125c808a080030505ca2080060803c2900b8b48054024b8c0052026598003e080d68500019c801608001190532e0801a080006508000710fc10d001e0803857000af0806408000a39db318808008006f70210088070080166f077718806c080018d08002230bdbd10006080060702bdc480920800acf007d008052080654d0009fc82720ab16f300000880c408002b3c874b0819a0616cc01aa085ad5b00002881bc0814c3900011080cc0803991008ff880460311ac0060848e2c00080804115001fc4801208000e502c3f8800a0802b6f000dd4802a0387300080080009708000a306c25100d2a8e47c000a08000e3a0a028802a0b4d2c000604f69800360803aa50169ec80421fa7d80086080179f000d54804604a610000808001a302b0c081ce41b6b400ac,
  0x69a340094080022300bb7481ac0806bef00033482bc0e0c0401862720400162683c94000e2669e0000a02d1bc00200804e95007d8c80180801b9d06d00c8072080856d000218801e10a68400a01fbe34001e01a940002a2e98fc00a8080472f002afc800227cf68001c08000df080013334de210086066aac00702b06bc0012442ef000142dd558000a207b3400b008012d11b44748042080092f006a10821a03309c01f2569e380386c78d54008a2b31a80040069d68008c1a8720001c080667d022e18800202a6ec009a0800443023c10803248aa2c001001db5c001e3eb5f00036080371b043254800c0800e214f6c4480a4d5056c0010066e0400842b142400080801ef700922c801e08001b7009fb080a8292460000c08012b90204b880b403e4e00030080623b0027408072,
  0x1f49404e68f16900074080050b00c9588042080275504e82c802208003a92d3ba080180413d0005459e6f80026080028d359f6c8012084cd5f0003388018080071f00a5f8803a2505e4002009c68c004208279b5000070804c080025f080045d01507900740800fa7001270801808005bf006dc0805abe51e4002208dec8b0000488108020a18002a03015c001a08008ad0aa7d080960800b990241e4802a30745000d21acf3c003a09c2e8001e2b3a0400680ebafc00d2588718060001be18008207667400840814d3700014480381429e40016442140002a0343a400260802b99000aa0801c0cf3d8000e0cd0ac00d208015c5008f38806008000a70e1148801e0807321017594802808000ef3ac23c80186add8400020800a670fb458802804e3a8001e080becf002d8480e4068e140012081f9e5000870805c080026b030cb8811a,
  0x1d2464005c0ccf940012080048100426880040800dd312edc080ea08003290454748020058c3c0048080398300286c806c043cc400780804e370012d48004081ff0d000084800861cb94000601b1f0000608083ed000cf4801c04bc9c002448ca5c005408001f300711c8074081a64d0000c481d80804c0d00a17c844c36fb1400fc080169f0093ac80480800443cfaafc80820561c0004a082c6b70001dc80a608002e72cbb6080b4084d1a30000488056a8e404000440890c000e663c2800460ea834003c12f56400ea0804d6501a43080381c1660000a0800607080574800608016f9024240809c0820b6f000bb88014080046300da2080a00a0e6000bc0803d3f004a18806408000ef01d220802c082cd11000268802805e818004e3e55e4009805bb8c006a08000b520d768805608013bb0255f480760800df3097b00827c080044f058c68800e0271fc00e8,
  0x80049d06da88802c0803b45001ac08054525ea801080bdfc801fe08578570001648528025b2c002e0801e2b00ace08024879348004e080055d4e4854800c080023b00a68c80300800c9d003a8c80ba062490007e71304c00062000003aa1e28802c117c100036080138700991480060384e8001e0800833c1282c804624a41000060fba54007208001150f8100806c08000ad03d1e880080800e17001f18804e11c66c00049afe54000814896c001c08000e3080010d09ed85003c080134f057234810e52201800f0764748019208005ad7cd18484f81dd90c00420800f1701c1a0802a0803109065f0480200803f3d001714803c24080c001c54dfbc003208100b1002008801c080467f001bc080b0048820000407cab80018080092b0196f880140aeb80006014c8c0004808071d1003890800c06f1b800240800fb303b2708006a824d40010,
  0x8113b70003d084960802b99000abc811c080134300e914803c084a3bf00010c8016080878f00a0088074080020901c340808208007c973422c803c0803b230028148012080085f0037208054036198003c08002ef01cb00801408003371e5788803c0818f61000b60805829f3100008073f600070080551b0092408012080a829000264800c9f5a240026080739f0022a8802a5d58040046080010f08005290174a900da0b44dc0016087683d000078800229756c000601f89800e803fc78014c084914500010080a20800bc30014d480300817afd0005fc804c081251500273c8096053e9803da080d98b0001e481b4080099b0096b480360800905003990801804e960003c0be638000e09f94c001e08020e3001bb080060815bb9002ad480109a683c001e08366f70001c8805408000670efa008056215c74001ccbea7c0024080e4a900117c80566900380018037408001e0804297042ddc8052,
  0x80ed0700066c8474027234011c0802e1f01f5c4800608005950333f8800415af2000240806251002598802020c858000c08040df00d4c0808e088c6210000548056080315d003688801208018490026ec803c07108c002408047cb01a90c80180807baf00b8848042080079f002020803a11915400440263cc00460ed828014c2e0e4000b208007cd0303548032285cf8004808007450024e880940803167000b4081340adf5a100000883cc0815f0b00014081c2080064103dc34801e080062327ce0080041026180032080026b019964800a08004a9011e808014080aae900b228802e08000e50f6504800e8e6fa0000a0d50b4008a08250010001f8800c9cf0600062020d7400462d369000300800761022bf0802a0801f51007a3480c608003771c28708026080023b035a64801844914c006a08001370f15c0802008006550110808004b2c4e8006051763801261e56dc015e,
  0x949e6300000c800c464574001e08682eb0001e08072080f96100110480360e7c9000547a6b0800420f22bc004a0802a5f00485081d80800b570f68a080c2d40b64000a09b9e80024080006b08000837876810080080007f0800a3901be8101541cdc2802f4084cb73000090834e0805d9500057c804a08016e100694080420804681000e2c80300c57b13000004800a08004433d8be8800203337c00100800dd31041cc806c06eed4000e9351d00010496a70002c1ec2a8002a12a9ac00240805a8500224c80840802135000a4c805a08026c30238a0801e080157f000ac4804c08027b3006a8c800ed41a30004e08186d1002774800c1eaf04001e0801f490e8f0080307d46a00052080112d0059ac805c080051b0279c4801c08a2f5500006c80a20959b801340802c690057208006440a2c001e2a2818013c0433e0003c0807e0500dd5880146e540001d2080118d01307480e4,
  0x216834000e0ac561b000008802e967434003c0807d3b000d2c8384080334702451c82fa08aa980012187c440020080305b03f214800412d41c00442a4eec0058083648100012c803c063114003e70fbe0009c0c31280018080041b08005930038a9002a01d6a4001c2b062c00560270400060080159704d380800611ab840012051190006ace6a2401161f7db000e2c6882c000c0c19440032080061f62c2d0803c08dfb8001e0800af30163b4804e080025903cd40803c0253a801b008260290001b88216080ee49006c6481da08005ab071fa8802e8ee8dc0074083bae3000244801c05775c0036080c0ef000a2080480225900036081dfa500026480600affd4003608000df878898807409a449900001080220365f4004208027c1001f08801408007eb167ea08030080da3f0010c080283e3250003208016a9008bcc804c,
  0x1247f801265a43dc007e1c7de0007608008230c7fd480020d29500046083ec89000084804408003a90151f48046415c500030081980b0008708122c2158c06e40446fc028808d044002a08011d711a70080100800751028aa080180521d00014169688004c0803daf003570800c63ca080030080004308001fd059809001208474830003e480140809c67004534800c01fcfc00660800e21004a98804c0803eef048630803608001a512266480380804bd900064c801e080051100bb88802804ef18001e10185c003c087212700002480903b442c001e06fcd8001e046cd4006005acfc005093fff4002413c124006a85818000123b85fc000c1d7054001808008c31142048030080526100645c804215c0f0001e0800293b4c81c802a0839e690001e0801203396c003808074ab00022481cc080c1730035048024441f9c00e4,
  0x8000ad01c470803208003cb5de05c8016035340005008000a7788f20803408031f700148880240800607004890806e4530c4014a01e10000a2864f34004e080289f08c7e0809a419f0400200802f29001354810c4f364401ce29977802883ef83800080837e8003403e430000624ee2c0068134d94001c0800223bc9bd4805a0800dab0081d8800870a2280006107cbc001c08147d10005c48050070ad40096080098f2c97f8813c057570013207b02400ce037cd0005a08001c1014384c01c028cd4001a02d3100190080032b0404d0808012991003781ce76002320c48e4001208000a30313f880120804cf1008d6c802a080017b1eea60800e08005b3227b54803c08010fd0012f480060800a8101aa4080580e27d0001a064844001008015cd1bcb64801408052bb00a67c800c070ce4001e0a7840000c,
  0x820ab5000ea0801408096d1000c88804c22f3e0004e10338c0060056a6c004a15c59000247cf168041a08052810070548124055adc00aa08004c70fdf48803440c29000920528ac002a0800779837bd8804037b28800320800f252d3d6c80fa080c17b005ca0801a100000d080001f38174d007c59cafc00300a4184000653f208002a0800eb73d47e4806608023dd0035288002093b2400dc20b68c00560813c790008c0800414abe80024113af0001e3bcff40014080109d003d548058082a859000b64807e029460006808012c1004f90800c080006d0d0b3880b4d1989000360801f5100c07c815408007eb002d9c801a0ea80800165d3174001408034c9001e2c80301075340054080135704717c811ea22f1001a459b0c804bc0831dc90000908032080207d00cfdc805208001cd00dc98801411dd40006c082b20b000098804c,
  0x80076d002b5c800e03df0000cc08007db00398880960806011008a04801e080e00006a082c9210000e4809e0802e330006b081540cb1180122080299b01a80480b20fa6e0009819a7b0006a2923140090080044301c55480380800c770020cc830419206c01220800137047a4080300c61a000423571dc0036337f30001e411b9c002e0985c80018302bc8000e033dfc00100a476c001a080004708005270727e900040819ab100009080180840c1f000300803c674f2800200800e5d089df880420804541000c1c8054080080501c9348042080003b08001c1558fe9009a05e3ec04e00800ab50020dc807e080ba0d0001c880380800841001cb8807201e934004208175130000d0801233e354006a0800241d34a1880600800209009e8881ac0801073001240804e082efcd0003d4809608001a343e83880960806037005bf48012020128000408039a1001ce0801e080c623001b848042,
  0x4cad4c00901cae24001c1e6e7c001a080085d5adea0800a0806e77003c0c800c025cec006271ad10006032027000040de048005a08005a707e36c8050080082732ef848052080007f138f30812208007b502e3c4823e080772d003ab0803c08007ed02b30880562f182c01de08004a3080064700567101327659b4001e1aff700056081154f00017c801802e49c007c080004f7faa3c802c0800ef90408ac802e9d4c88005c02e130000c0807051003bf8800608178e700073c802222a028001e0801a7b000f848138081b7c00da01d0f800a202a76400402488ec03480801615031224820a081d800036020574001208045ad04f5f0801a080002908000d31a648d003c0804121008dbc803c051724009c04a764001e023ff8001e08003550903048054031c6c00460805243003378801a08009f70158a4800414de64001e13b270002a,
  0x100002fd6232480140801241001144801608019a30040c880140800137018f20801c080158f021a9880020c946c00a20848bb30001a0800608022ed0b91a480fcb6eb5c05e8080e545006c1480900461e401b40a533c00960800eef009798806201c2f4006c08045af0366dc80220b02080012084d4530000cc8020bc0f9c0004081447f00024c801419405c00183bfb04003c082fa3700019c803402bb0c000e09a32800180768f80064054fc0000208072c7003c1c8078083765700046c802e08002ef0eb050806c0808639000b8880200805da30067e880360800fa71ae6648022ae9c18001a8ea9440046243918003c34f2f0000608004e1d6338c80c803c2e401ae0800d3f1ec288803c08009fd002d00850c0821869000a58802402ce60001808096a1000470807e08003df00f70c8004080657100a1c48002080c9cb0085888028091f98001808012bf1c9308803e,
  0x8003a105dfbc83c6081d2850000a0801633fd5c00300815c400326e069000164d652c01287d7cd4016e5ffab8000a2000007ba0bf480120940e00030083040004e08001fd01425c8036080dbf7000c488048089e5730000188042080238f009204802c0801a031f064c8042084b0c70003e88030089e7b50000988048080006d0206488084058ab00012080417b00f4c4800a08007db0bb78880140800d1306abd08018968540000408115250001988024065550001e211fbc003c12f1a4008a03778800e44ea3e0010202c67c076e47b8000096080d6e100030c804e04084800180372d80008080263b00444880540801a4d00595080420306ec00180bae3f7000004804009c3e3b00000c8050076a6c003c080db250006dc800c094f4c500001480480b191c004608016e1000ab08096245a9c001a909010007808007cd00c3808052,
  0x64dcc000280802abb0143d0805008004070691308088080595d0288c0800ca2493800421540ec00140800623086764803402079c02d20807a1500313080a80800d8b07486080349933a8001e1962b4003004383c001e0801cb5017520802c2001b8000a080069d00b064801e080064703c198803c080091d020f40800808003e56e34b0802e026fc400680b6734010208001330800223053981038208032f3001b3c801e08011830141c0807408031b100105880e408008db0045d080a8080397d00334080c019994000ac0436c8004208708fd00003c81620885073000120800808000f10370908028080006708001df032ac100028f9bf4001002a864001208fdd8002a52cbb4001e283908005c0801733005dd080121c8b4400480a02a400642124fc008a080000d6b1de080840800e4b6c88c8803208683890000348052087d0890000308032080a2d700092c812608001f702c860829a,
  0x80094d1d90d080241435f8000c470c700032080065b1f471c8046080a4210001e08078080006102cf10802055e89000240802c2300077880b80826c8000604326c008c08086cf009e24803408062e9000b7c800e037c1000580800cb9011820802a0800577014f4c80143609940010080082302d74480a808003ad768d2c813802cc7c00e008003057baf1c84e008038350092ec8048d057c400120f2f500016028c1400300824ea1000fcc804e0800089030c7880322192ec0070086ed7900006c80ec88e0ac019e3fbe30008808001390a608080060800acf13f79480180800d2d00c444800208000a7088cc0801609800400a808002390134ac803c05544c00024bc2a80006087468300019480220801475018dc880c00800a6f22e88880729b0e4400aa0801f91003c40831208007bb0424e481c60800df30331508006081534006e0801ba701fbb8806c0800eef000f708048,
  0x800ad90232c88096106d34006012993c000e0800287023f20801e031144001c080013364cddc800c08009710027fc807e0861d8000e083ba49000344801c080017b0aac9480b414373c00ea42b3b80038080121d266038825208004cd00505c828e0800c7305d8088070080187720b27881b20820e61000de481daa1c12000cc0434f8002413ae4000060801bd7000db48022080150b001530802c0800da360c6f8803a08000c10a422c802a1773f0001e0802fa50025d4804208025d908e290802a08095b7009894801e0800f6b01b300802049c6c000820a13ac00060bcaf000c00800115087ff080300526500072080170f03a89c8044032b54001c050d54005a080011906532881640800e3500197081bc08000a7080031303033903ae0803d97001aa480c60341f000240812479002b58801c14af90001a0800277006614808299082801080800065039f18807808000892fc3b880b4,
  0x802f750499b4800a043b6000320f52c4006a08007cf0048a880143449000012192f8c0054080019908d35c801c08000a311c8bc82640c525c003808c1bc00e842039c0002080026b0073d0800c08140db001678802419e5b0012c08003055d374880520800c6d00d5548050080103d00b56c8046080612d00d668836802d098004e80972c00480800a7b001e34814a0a42e8003c0b5c600006080269b00f104801c080015b08004cd0104ad005c08029e90108ec80400802da1004be4800808001516b4034803a08000e308000e942e8210018080630501227080bab3f31c018e080015d00b060805a08007cf01510c8016055140005010072000040800287021d98804216e9b40032080e095000b9084e60352ac016610000676c733880ba08000c77d9f64802008016a924151c80160801e8f0bb668809807c52800285253a80006081cb3b00021c806e0eb4b0002a080a5fb00a96c800a,
  0x80dd0f0007a8800c0804021000790803a08004a94db7dc80e0906e54004c4d3c1c001808139910010ec800e084deab0000588010c404880236080350900051484c80c588403600801e25019b1c80100802add000f6c801801b5340074081d5390000c4803008001b1cc028c80160803ed700088880061a4744002a08063d9006e8880500808a0b0006f8800c0800251011720801c0801e1310e6a8801e01dfdc007408279d1000074803408016e106c00c801e05fbe000021c7e640016080030161b9908006080013900d0d480080800a9712353c801801d2dc00165191f80096089383f00005480c208015170779c88004199bc0001e080040700474c804e0800053a6fba880125b0bcc005408031b101a91c804e091c80004808000e3045e10804e4cff2c01bc02eefc01441259f403ba07ff20003808001c100a450803c0804d0f00b048801608006c50254f48018080026b013b548014,
  0x2c1c00084091de8001e0800d8b09879c80020804df9031e6880246d8d7000040f7db80056540d340010d8803400081394840102092a80b000028835214c544013e08000950f2a18800208076b7000974805a0820f000280839a870001e0809829cdb0015402314800da18f5ec014e0801b4f001db8808008000c1080047f030ed900480803623034528802208587450000848036039108011408002a50800709006511008c0800a3111a728803c07d18000180800fd10065f0803c0b24680046080098900b2a4802a080001d08000830fa87900140800e8f0053f081ae0804e79001bcc80600800095d4c4fc8032b63f50019c096bd61000018806c0809f2f001a4081bc3429d80068080035f0050d8809c08004ff008bc081de0826f0f0000cc80f608007e10060788020556bf80028080058f0d65d88008080e33b000748802208033fd0007148038085258b00005c80820800a39225cc080240cf4080038,
  0xd13ff005702941d0002e080708d00092480189601ec004208009a3482e20801e022b3c0014080187d00bfcc80640403bc003608005ab003f7880a80800269007fc8805a080014b00ce34802a02a3900024100000b25e2e88012080015b080071300bdfd003eda0e58001c0800151020970803c3664c80048080438d0018d8800c0512d0003c0801edd003fa8806e05ee14008e0c978000b41282680074080f6eb001a908028080cd31002760803c08017c9006e2880020810a4100061c803003e47c0030080bdef00074c801e0800aab00a0a8804c0808c3900027082c0080359b000bf08268163380001804bed0003c080012508003370125b9000c0a8fc0002608075eb015fd4804808006f10079cc802808154d50003fc801e4330c8003e0835963000574808404117400d201f9d001300420300122080aba700088c81a8080015b03c93c804e080001108000951e816100021305dc002e,
  0x8029c3021280800603f46c006608000fb080015d00ed690078a3bc38006c19136003f427523800840803c35010ad080080d3420002e080183b0f2ed4801808014450458ac802008095b100082c80229b319000c01ed110000850704000c40800dab3ded088014028c10001c0231a800b008008270104f88286174b9400ba080009516fa58803e0bc57fb000004801219d638001836ddf800100800053080009734d8990068025138001c0800a8100288080f808000f138e4b0819e1fb01401bc0311fc00041995cc0012082d7000a4080366b002d68800a08004a902007c809e080ce93000598804208003d1009dc48016080008b2bcc0880146b9540008408002590c4fd8806a1cf2e4000e0808dd3007ef8800a080017b010c4480120803c17011850808c080931f001ce8802a0e06a400300802c2f00cb0c8022080443b0006008060b4ce4000080fa9300090,
  0x21fc0000c47f538006e01a8b40006080009d080026502264100960800abd040b2c802424a4e4004e1192f000e808000890268208060084e84b0001e08582080122921b5748126080011b021f90806e0806ef90004dc809415c9fc006601de80007e06c444000e08057890009c8806c10d1b00010069930003e08051cb007f9480840ba50c000c0800287013c0c80540801091001eec8078081143d00013c80060803b2d0502f0800a0814ec7000aa4800808039e500bbcc80c6029180001c080003b482ce880360800593d983cc80620801eef0014c8800c08007db0029008012081397b003e6c802a0801a3f0e2a988078a60a080118080a6c900019881040277a0022c0823efd000b2880207ad1b800220cc39c0012080004304eea0803e08088850002fc80cc1d1004009a08004630376988002063cd4001e08000c502e46880240804f81025b708064080064177b3988084080253d0008408020,
  0x477104006a098130000e08047230012f4803439a95c00361a058000b008c83f5000020803c29a3280130037cc80386415fdc000c081b6a300082c801c081d1bb0013ec802070468c0028080b1dd00bc64800c09ad94900000c82a808066b900043c80b216515000140824151000c888016bc4d2c000e12d4600070c1e6c00054080007f0e5f9880ba080a625003f0c805c0805cdd000d9c805201ed0800060add54003608001395bf110804208e404007a086c1db000088805a05438c001202b700001808009c7004a508022080006d080015d020d85000208016af06c2c8804008001c1028908824c0800175bc541080380800a3d2a2300811e0810805001b8483bc019b7c017208107e700016880200804a8f001438800c08001a5288f10801008017d5001770803c33f6a800200801cb7000968800a1a298c003e08001b110107880b2086e9090000cc805a5b311000a8,
  0x10990c00900800f6b00353c802808078830006e4806c096834007210d5680024163aa000500800bcf66cc40802808000b50800427059d31002c080181d07dea8806021a0e804b404ae5004a60abfc400108ea544005c1deb44000a0800373006ca8800608068e10085a48006104a60001e0811239000504808a0806e330093908002080c289000ca4809a0807a6900bb98804a82dc2c002e08000fb03d908803e12aafc002a0826ca100024880a2049e740064080010f02ac6c804432069c002e0803229000b5880140825885000440802a024b6c0046080184d0014a080c0080062b019b6083bc0628d8017205de0401bc0804fbb00389480300800b15365c04807a08e798001c25f0800020048a40009607724c003a08000fb38b620808008000d308005ad010f61000608003b309f67c80120805e2d0004d0801c0800017080009d1c7e39002008004250cc2d8800c08092870066e0804e,
  0x80017b784d00804c086646f00007880300803f0d002a78801e81a7ac000c0e568c0012080089f1b825080d80802da904c1a081ac0924f805580a4d58004e0279a4001e0801d09152f0080400b11800006081bcad001bb4803e3806f800dc080004307e54080300800551009720803808588c500017080360801d391439d4800c23a3ac000a106f08003c08004cd0140a080360801343015f6c80066088f8004e239afc00066a68c0002486b2a8005a080463301c14c809e08005d534f1c880220800b9325df94801e0e6bc800440eec00011802dff000a2080023b080040900c415001e082c23d000570803e081201700028c80224d853001dc0808c3b00030882e208005e7102b6c81740822e1900032c810c8b9404009e0802b3f00872880280801609001158805c080bd41006c50801614fae400360d519800142fb2b00004080141b027d3880060802921018edc8014,
  0xa5a62800180806983008528802e9614340024a1c46c000e4a3d08001205c3cc001008009ef0035dc80b0292d14000608451ed0000c8808205166c004e0803307005358801401e620009a734874004eaec09000ea0831f270000848026125b7000844ab5b8000408006d910c26080ec03cb780064253f80012208d79c01000800653269f1c804417f37400f408000b319fdc480260802e9d016a80809a19db8c00740802a650cf88c800465ff1c001452116403d20830f0003a024edc0008080010d00d89480160801e6d0088e08032080007f08002810691cd002805b55401ac1505bc0010071fc400e40802d65004194800817850400be08005274354e0802c0837b8005a3e2c340022420e70001e08000bf080026b0c4bb500ec08002a5009cac8046067dd00014520b580042082088d00008c8162,
  0x82d56b00006880b808016d3062988802408029750cfcf080540802717004368801a9ed6140018080079d00c89c806c026a5c003409ad1f700000c803e82514800780809bbd00bf08807e0800773a6df748054025c7c004c080014b1a7f8480360800f290c6db0801a080619100808480220801c270154f8803c08001c1080025900d3810012377f7c01a4088eef500005487c8080280300060c80a8081049900156c801a0e9800006608004b103f91c8034080543700050480120398280020abf6e8009408048cd003fc080020291ec00341a3f94000808009ad011a7c801cc7da6c0014180c0400129b32c0000c08008db0eca6880a027d788000e08000df0800355019a8500060800557165940806c081019f0014a880065a88640042080199905ab68803c1d786000480eae30003402d6d8001a0839bdb00008c806c4b514c004608313b5000210805610ad9400e2080008972e520802c,
  0x800dd3142e60802608209cf00094c806608080bd0158c8800a0271bc004809edb400080800f290c5dbc80480803c53003d1c809a50bb900068080089f007b808048081a6bf0011908036084576f0000bc82022fdd8001dc0800f0b005d68800a0804717000534849208a4e870000908078bdfa2000b602c2cc0022080064900d290806003b3d00066080399b00c5ac800627f708000208001c90089448064bcf73c0050080a81d001414801208149c50002c880720800e7d48472c80420800e2f00e620804608025310d0224807e080010f06409880500800eb1002608802e080f3d70004ec8020034c1c00c65a84d001f20803c5b01cccc80040856c0b0001148030080049314562c80a408379f30004f4812c08006cd015884827c152624000a0493680090081e28002681155c00340800133020e5c8078afd5bc0206081642f002248802a081186d0011a4800a0292e000120801a4d0778d4801a,
  0x807bc70001cc804e08018b90300b0802201ab2c00f67f9980002c0d0798011a4923dc0010080090703753c80360806ca100109880362ebd5c007e0800955001b00806c08084a900f58884f20818527000b348042080019900ccc0809641645400240817ef90006cc8120081bd2500017480de09885000180806fcd00252080749bfb18003c08001cd08003550422c1002a520ffc002a03f7a800b4107f50002408004cd0752d8803c0802f7501b85080820831ec10004ec80360800c2f249d808032082c03f0003f4805805aa74005c0b4b24004e0806673000ad880060803a7900c5d4805e0801aa70257d080ceafc81c00d808219970002fc807e3ad3380660a98308003408012410025e0803c080323505d918808c08006f7022cd0800408003e502caa8801e01bdbc001e083cbdd00039080a2199ac400863a0880004c0700f8000c085bb9b00003080300995700048,
  0x5d2d4001c048f54001a04a09800282ac978001e0800eb704109480360800827453180801414c7b8001610221c004208002f53350b880180809d5b00442880a409cc88b0000108070238a70004e080cf3700630c807408013d5002fcc805e3c82b00042080238f00a04480120805f630003d88006080060719fd1c800e080009708002c5026ec1009604e9040046080008b0800425022669009c08000d301afd08006216bc4001a259db0008e7881cc00060802a890b974881860811ddd0011f4813a03e58800fc06b6500090081a6ff0002508004089523d00004880480800eed232458807e08001a3a4c0f4818e56b9a004b008122b30001c0800608059890084dc80460801c4b001a288036b3a42c00a2080026920cf88800e081e8dd000074807c08059990003b4803c08016b5000ad4803e080ca09004330801c073ae800240536d0003c7811e80026080100f001cc4800a0800e21540ac88026,
  0x80111500c77c800a100007f20d93080062574840036080ede30008b880b40817861000750801e080210d00348c800e080164f002ca880181eb378003008036e90244288096080016703706480d02498f4014c082476700051487560801e950026f8800c080486d000e60800a080103900846c80540801df903c8c4800802570c000a1d05800024080280d0578e8800c0800e27019320800ca6a238008c348cb0000c297058002808a38fb00004880141bbaa0000408076c30014e88038081006100167880a6855084000e040480001014bc20000c080038f004c388024080044503f900806007e9c0013e080017f00fe64803857bd8c00162ac588001201bfb4001808006470eb0a48012080052f09a0b08002020524004e0280f0021608003473da224864e062f38000a1e5de4005c081d4ef000104801808003cb02e864803c05dc74004208005ab68b2d08036,
  0x8080cb000640806605e06c001e023f98001c08007cd005a0080aa0800683008ee48172080009d0425b8800c0878d000020806fbb000c2c800608868e70000a0801e08db62f000064801208035d50046c0825e04712c00900801c8b006f64816c0810523001f44800c08005cb0033fc803208127bd00215080240859dd30000288186249244001608000a718159080480800053080026b057c01002408000430800047b1f379005c0804c0f000700800c0882bbf000158820808020b902c568805406dad000562b61240012080a43b0005e08088022530005608003e5008b6480b208002b352e9c0801a53d38c001008007e1004494803608015c1004080800c073b1800aa01d86c0102080bf0b00a51081aa3eae4400469a8cf001d608013af000ca480a6625db8002a0803c0102309484b0082e3ff00072c801e08003fb006af880200807d5900e518800a1a424c0038080682d017c1480484fbe3c000c080021d02887c803c,
  0x8011c30c96288040275478000e11f1140042080084105ebe88052080074b005ab48032190b4000ac95b0f800b4997b0002b4092e58002202cae4009c082d66500039c804a0801df900465883a204d794011843c29c003c330f8400066f48900008082d91d000380804c4bd4b800140800d210011c0814442b368006c08000d3080010f0c0621001639b544000808006850c191c8028080044f5f81c4805c08609b5000034801020e5e4003e0800c912d938080527dd4d400020f5a08000618e584000ac0fdc800680803497032ea8809a082c75b0005f4803e0802ae30089f880780805c050002f88442024dec04500d2d14004e95efc80014081173b000d60800a0801091004d4c801e05859000d81f15200018080011505c8b0801a06503c0022080006508000fb674179000808000490a976880460800481043fbc804408004251c87e4802a,
  0xbd66bc05b8080fd7b0002cc8132477838000a0469d4001208118fd0035a0802669df84000408002831092cc803005af24003c0800e27001584802a08009f58abca0800608003fb37c83c805402e56c006e0b0e1000541b85e8002e08002950bd24c800e080061104bd30802201b99c00381d744c004602ae1000a4083fc31000098803452110000cc11dbe800360800199080d84800602c67000240835d9d000678802408002330c486080300802e5b00060081260323640014086aae700013c80120803e0f000c08805a08003ad00427c8138080094d15d774833c097416900001481ea141b5800121ecb6400183167640012717780000229aa64001e08007cf002d40820a0690ec0114080037100d034805808000ef06aac4802c0223b4001002dc0c006608002955a08708014368a080130080015100db188024080005908000a3084e41002c,
  0x42084802e2058cf4045c08935a500011c800c52fe2c0022080017503d7a0804e09ae9c0008119fa4000a1233600018080010f0616b080060818f6100198c801808009a95e719c80b408025730008f480327e1898004c38cbb000020803749006a94802e08024dd0007b0806608001a5033b94802008bac3d00003480d208134090002c08070023e2000567e78f4003a0e6ac001f4080692f0036f88322080000d24bdb4823c08005990084a48064080017b08003a1018c0d000c08023dd002034801208003f10062b88026bcd11c006408000611bd8848002080694f000880806a0a7ed4005c2d0244007201ad5000d008000bf08000f1019951000c025a880072085cba30000cc80380800d3d00f7ac8006035548001e099cc9f000014807008003b3004a1c8116089c48b000050803a8a8a3c003208009e35e13c8800c0802a9d03afc08018c29e10001c0373f800bc08005e71c76e081da,
  0x15bc340152080038b03511080a00eec50000e834db401120cab90000c0804dc900070880546548d000260804be9017bdc800a080f2b1000db0809e08054190152848066080029500ba5880520c8d9c003202eb20003c1063d80082081ca4700017480080806401000254806008006492b2d6c8252080ede500263082503f17700006271f1400304e254400240281c4004a046b580054054ca000b20801253001464819824c054013831d63400c6bdbd900014080940100c868802429faa00022080552b019c2c80900801fd300138c801e080093500f480804e080031d08997c8062080f5170018a0802a0823d95000b2c805a080021d5bc138801e080025919759480a20805917000658813e080157d05cb848022080236b024c1880c6025d1c001e15afb0000c939948000e0322840060197d2c01120800c9d0021d880cc080d70900012080d4,
  0x800043080005304691501da080bb3d000228800c03840000662570340050177afc023a23cba001ae0db33c008c080307904408c802a072658016608007db00561c8006080040f019080800c03adb800d20f594c00260813747000388803c0801a93001c00800c0766d8001202c06c002a08008531063f0803c08002b30b8f8880220801505000fe480ba080032902b5c08096027eac025a0801d4b007a60809c0800655055768802e080303b00ff24808a01db0802f6080b2c3000e7480a006bb5c01b80800de746625c80720391d8000a080706300024c8018183054002c2a4d6c00460801349006390801204266c005c5153b40016081a0a1001db8801406ef200046089e740026065848002a0c8074004c080007f0627b484d002c3cc00820a144800200801949026578803c08033a304cb4080ae0801357001534802e10e798008a,
  0x80003508000a3079eb50066081bfef00036080c6080060700297c806c59c5ec030687add00012080075768ed7c8032080eee1000208803008003a10d73d880240800a610f7dc08018418b70003c0b35b3300000880180804fd902ec58803008007cd0fd7c880360805e2100792481ea08127fd001b788284165d4000420754fc0064087814b0000e4803c080dbc70004bc8050af44c4001008271a90000b4804808026d50eff7c802a0800463289c08801a05701c0054080094f4d29c4803065db440010bd5d3c002a08001f7054ee880200800977001d78806a08e42b3000024805c15bd1400a801c9cc00f4ae7d1c02420415a00036080020902dd7c8040080024b4b411c819a082e19f000200807e3362cc001cb0319c00200800f4d00326c802208058a9002778802a08005db00308480a450686c003647084001080807de900029080ee122c94002a080468b000600809201f9ac0088,
  0x2176fc00820800101080065301b9c1009008010a5007020800239c04c0094cd2aec003808110c90017e4809426bb9c006028a25c005a080b9390001c881b00801fb5000e88804a7221a400ba1ffb80001201de4c004c080451101140c80080802b3d00119c809c04f48c00660801bf7006a9081300810111000c9083e4148188000206334c000a034ef0005c042188000608fa6d5000014802a080074f0043b88060080015b08001b70341a9005aa704ec0024100001708000f12009ed0060506824000c07e724003c0809043003e748076080ab8900c120805008011c5046b40803a0be7ac00142c00bc00f40a245c00120801183004a88803214edbc001e02ba9800ac0800a9f0071a0800698fe44007410e00400c608004c7040d6080a6cb6ab400fe081b9bb0005f88034b50470005ab0562c00147fc27400063f554801ae,
  0x8002390092108056177dfc0028db61a400200802fed028e8c80160b4918000e080d3c9001afc8016080006b203a00803638bc5c00ea08007d308ff40807272ae54000cc787bc004e0754080074080621d0209c08090080f9fd002ae080ee08016ed00120c80c8082a90100017c81ce0a46c6d00000882c408173a7000b9080284b3840005a080009d0ead448026067c4000e80de990012e09b3fd300001c80067fbf380028080035fbecfc880247f5570001403df5800220800239080075100833500200801c4500a03c8030089d23700002c813c25c38c003cb3d654015808015830012c4808208018eb003540806694659c002a08008534a4960804e0802011013fec801486ea0c0018080028704f4e4803adb12d8000201f174003008033eb001fdc816e01b778023e3ccd44036208001d300df8880045f5e30003c0894bd10000188038080245f0594b88042,
  0x803143002fc4801a02798000220800943052c5c8006200f7000a808001d301686080b60800e5906994480c608003d100416881b0074d58014e03b6c4002a0800d8500aed8801408009c70839f0802a05d064003a080399b001ab8801e0802d7107989c80301544ac000c08001a31c049480140800e1d165e2c8070080033d080079f005ff504a6a5f8e000ac7bd6380006d537d4003e7472c0003408001bb01f4b880300806ae70003788024080534b00945080480806e95000960800c0814fab0001f880060845811000114803e0800edb07d78080a0080026b3681c0800801e470001e080038f01111c809a08000292451c08014080cca700032880f608019a90241648096b1838000d8080222b0042d0808a0329b401d40563ec0126080100f01c1c8833004a3f8001c0800a750f54f0805a09522fd00000c801843a28c00240af3bc00d208000c507f3e080240649c80072068f1c0042,
  0x8556ed0001288022080135d0cd55480200813c25002744806c95e5dc000a0800a7f097cf8800808022870748d8801e0bde0c00340a74a8700000c803021fcb400cc14fe2c00784a6cf400380923493000014802803ad04002c09035df00002c80400803fad00135c80202000e4003609d5c800240801c8100389080ca0942c9900000c80b4080047f019dc48206080009508001af030549006c080950009a0800209331be4801408001c1011564805208001753cbfd0801a0241940082b661d8014c033ac0030008005270044c082da080023b1cb18c800c4370dc0020080056500fe84801897fa0c00245f2bdc00180809f8900556c804c08023ef08466c80320472d00090704930007c8597b8002a0f417c004a080c8930002908052080002b0751d4801e16143000361d0a84002408008dd002634801e080016708b740800201a12c00b208000ef080010d1352b90012,
  0x800abd00f1088024080020903ea608060019e6000a4c8a14800220802f7d00108c801e080011b0fb628839e080086900221c806a5d2d48002c01d93000100800049158f10805a050ab40050080b1bf00797c800412cd8c001228077000262df4c4002a0810efb000130801c080743f000528803c0803e1d0003c0803c08004550093a8800e07b734007e025df000e4a5df5804324c5d940030294fdc00b404d31400fa115b48017007a5e80022080ea6d00582c81d608120d7000248806c0836d39000320800a08056b10040ec800c06069c006608001cd5b2798800608440a100003c80201a3374002e0800a7b30e400800e0800b1511171c8010080e171005f04801e35aeb8002a0930e4000c080336703ab3c80424db42800140800eef2d6350800c0801a2d00381880ac1911000050074260030a1930d4040e36a1100014,
  0xac1d1801ac0800257068c808070080015d4750e08072032afc001a114ec8002208007270910ec80bc080115f054644804e0570d0000a97917c008671479000180315a000420807aa1000a3480402e182c00ce40e7c000a83211f0004e0800805028c6c82800800f6700f74481b608004c1007d58800e080b70500032c8006080003508003c7061b41002201d1cc001e02d9c000e6065aac003006269c004e0802903005458800408006cdb2e9f080800c78d000f0080d2e9000af08288c69280001601b33c004402da6c00540fb974006a082657b0008d0800c080008b080014b07b4f900b60c6d34000a080f583002d1880240806727000d508006add06c0012083baef000240801201ad9c00200804bb500037c800a01e468010a3f51340186081d87300135882ca08295030000a480302ae7d40106044c58002628a1a4003a,
  0x33e5400c60baa28003a0800acf007ddc802c0830f1300050c8024080016f02c4d48022074a0000968f8e540006080215902f05880086903b8000a033cb4004a01a8d001d40bfc98044a08005d105964484620800841001c70802208044a10029dc801208003fd006c78800617cf7c000c080028703af5c80120290a0000e080b28b000304800a244b300014082eda7000448805808095cf00a668801454bb900016080396b01e39c802a08046e50006f0800808000f10184608006c3e084000a1d2380006808158410008b08010084745300015080967f6dac004a0801ec10c557080a8039f8000220a7eec00067d217000140800161080022d044729000a13bec40002080062305dbf0803c08044c9015e18823806a6f802660dee740040080385f00ce3480140803b810163f48004a3c614013203e628006e080028701b76480402b33a4017a,
  0x1c0a0c002a08649870000b08082061af40030080083300542480320cc448001e080186700152c801e10f630001c05059800d86a86480042080065500549c80c0080085d01b3fc812e1cf16805820803e410018f4802408524b9000064800a08034af000438802001b9f8009678a114004208002a504b268806a043194004a08003593285d080ca080b16500945c801208010930608e880a208001df01eb7c800c0c522c000c71e97400a8080268304a2d4808c080041907ad5c801c0800e59068e5c801e121a8800260801319001ce4820808010a3001fd480061cf4a0000e080157f0c27dc801608280450009d880e00822937000188804c05e74000c04edbc00396c61254022408005d5009b848100085f440056080128f078320801c0cdbd8002c08001e7620270802808021970006c0803e1bf7b4002208000ef08001af015481001e4aadd40042080088347f640806e,
  0x9d97c000a080b3e100087080360800959293bbc804e0804a5d012eb880020417d40078d15624000602e9280036024754007829484400760a716002100b1300002a02037c0074080ac5b00cfc48060164f44002e08006cd0181c8802a0805381035a3c800809264400120801597002a208010080034702700080380803acd0009b0808408086cf00c0e880a802d848001e07556c00360809deb000610803608014e301a30c80ac08005150125ac806c080003538c7cc844c2427ac001e0816da1000520800c08044230004d881120b7234005a106290004208700e10001a48012080040f87ec288054037fe0011408002950127f88068c0b2a8008a0251d40096080006b11df2881c00801d9f11c868803e080010146e1b4800a080035948e1a8806201f2ec002a0800fb3079180803407eb880020052f18004ebf4a9c003c7973b40030,
  0x85a2d1000280801c14f8f8004249a90400120800d8b0350a0804e08003d10800407007bfd006e08005e704d468805a096f6e70000148004080055d09af5c801812581400360a6470008408001370800515019bd9000e08633e3000184805208001eb061a5880daa88d94019608035330018a88236081f59d0011bc802a078088002408002832159e080160800ffd2615c4803211d550001c102c48000c0fb7c00102080023b020fc481560804aed001ef083687318c000301054a00054081a663000a888004080050b1b2a30801e50b0ec003c0803145016d7c800c084bdc90001a4806295aee000460803095003e0480141d5a8c004c080049d004eb48006057dc80026080194507189c800601a8f000300818cc5000250800c080025704f688802408005110183d080460801c19001d4c80780800de766f06c80142704fc00cc0800be90d099c808a080b03f00c7a085c808005db04a0d08020240eb00006,
  0x44d9c8001cc74640003e0800305044fd480162e5ee8005a85f254003291c18000b40804d3300054880f60837d4500004481e608001370279a080600800869010ae080580802e370402f0801e23309400240807267002a54807208051d30321a8800c1012b0003008002f90845708006093d5a5000024807812954c004206dfb0000202e4440016080025901b96080f008020b104cc8082ac080fd1900031881be083df0700004c8010081aa4d00029480f00570e400960807faf00078080020805e27001e5c800c02f9fc000a061f5000120802ba9000cfc806608019a30374a0809e8ff53c003408000590f1f8c802c44e87400fa101010015e081490f000284802a07b52000d60922a2f00002480ce03f81805220e4e3c00301702540042080017502f390809a08000610701dc80140800a6f015fc4802e204d98002a8e353c001e0802a130474788014,
  0x564aec00080805639030c8c803c08002dd05a334803a08006cd8fe1a08230080386504528080b40bce78002e4aabac00540800b2301374c8072080079f0045f0803205bccc003a439f68004a080b8d50007ac805ead9fe803ae08003a1012624816a0801127032698800c09d4c0001c2fe39800501473f800160800f5907242c804e0214e00044084c10f0000c880663e20cc006cbf138c00129d121001cc2f863801440854f710000308120080aa8d0004b08014080015d017138805208026ef0062c4800c0d386c002c081c09100016c8018855d3c00700800e5d321ccc804a08005bf018cd08010081f8ad000090801a080016165b0e480040800199097794801e08437db000138804e08000ef011dcc80260800acf004e7080900c6b50001c020b080056086ed590001b4810e047dd003cc05acf800304704e800340800593025530806e321554001e,
  0x800841b1cfd8804e244b84016408603b90000a480fa87bca0008c22091800ae0c260c008e038c7000e608043c703a87c80c00801aff02e5ac82882adec4005408137cf00011c822e0318b000c0a09750000409cbe800186e54e8001e081f1270000fc800c0a3c5c003608004ff7af6b8803805cc98001c1eb550001208000250887ac8018080518f001e0c801e08001a5b38ec0800e562b2c00ae0801145012ab8801008059e902dc48811008001c9011ff880f4080335f000ae0802c04c2b8000a0839c9d0000cc82d60800eb11ad798809c7b075001a608025930c7364816802a7fc003008e043b00001480ea059e0000240800829004a3880160806e3b003ccc801a1356080028080046301e4f88042086d783000024807208082450028e080320800b7b13f4bc800cc67a14000c081adc000a0278880038083e25d0001e8800408012c10b988080d2,
  0x8004930039c0801e0807a23005f948012080013708002cf00c8a1004e08007bb0099e4804808016a9004fec802c7d9354004c96738c00306b3a2400380800139027d9c8088408d14013a17cab000368926f400cc050dec00dca8057c001208009ef002850803208b51e3000014800a0f6b580020080037101c2e881ae0f9edc001eb6fc400038085c70002a080be210021ac805e08002f90141c080d803cff003020803457001e6481ae0800101013470800e080108704567c803a0800c2f0134a0801e04db2c0026081c1b3000118805202bc2c00d8706efc039cce73e4001aa40dc800240800ce5401e70803a055b84001e28c7a0001e03b7b40032195c40000a542fac002004474400240999721000014804e485708000c0801d710262f08048082fa5b0006a0801c0800047080008b0336a9002c0802ac50ca190801e0c29a4002e,
  0x8006a311af3080cc080565f02bde88012081cbc70004bc802a3916e0008a0262a400bc081a7d30020e4800c083008f000074800a06faf80012080575f0059c480180e20ec005a8816a0001808001fd0927f0802a0800a8b005334802c969eec003a08083690098708026080015101714c802833884400b416e7d401fe08079070031b0812e090c64005809398f500003c8248282a240012080166d03fef0800a04e504003203633800780934c3b00003880600807dbf002ba8802e02613c000e080068504fbd0806408079250008b8801e20f33400068f0760005a0800133080060d012145008c08055c901654c800a0800c83015fc080180801127010650807e0800cf70674f4818208008f50110308130080002908000350fbc1101e808005111f6ae080520a4d8400560800b4778aaf080d2206084001c0fb934004a0c48a000480802b550006b0801808017f5001420805a083c35300009482b6,
  0x865f2f00004481840820f2300012c80800800133080014b0f583d00600801d7b003014805415e7d401240808fe100fe4c81020807aa1008a608024080c5ef0001f8800e080041b0045ac802a08106c7000578803a264174009c0804adb00033c804e063720001a080555b0040b48004025974000226cf20001c0d21980042092eb4500000c802c091b1c0030082e32d0003ac80de07ced00198d1b64000fc56ad4804f8c9ff980024080538f0007d0802216a22c00a408009fd5a9f348090b9ae8c00100612e4007e0800301156c1880360fc5340050080446f003074807c0800841002c7c805a08083dd00ac5080060d0c7400ba1c707000300502b0000608035a100192c803610002dd0120d88008080074b1933b880280801b4701786880320d26f40046146388001e080028101020c80ae05841000300232500014081bc37000f6880a67dee9c0066,
  0x8021b50007f8808608b66d700001c807c0806415000bc4800c080078d01a1e480680800d8500af0c8186080546d01a0f080300801583003d3086ac0559380104085b0eb000230801c08000b50259c880560800959b3998c808a08000c1037e08800a0834fa90000e48012080025700df2080181d68b00012080101f09ae54800602784000681ebbf0002e08052e50007ec802c07447c0070086a3250001d4805625391000040803d910016c88008286f88004e0807a11006c3480520800067080025f084949004212d8b400741447e4001e0801db30ae1708006085ed0b000064800c08632ff0001c4800abc27880038020b28008e1490c400120801af3000a98815608002f50067d4813e0b9ee00086080635f008f9c8006754178002408001f70dd440803a18f0b4001e0802479000750803001ee100084040ea800da080232903abec80dc092a60d00003c815c3836c403089c6d7c006c,
  0x801a4d004e4c821c08190a30023e482be08006410780a083728a8344000c08657a300013c803093c38c00c0050234000a08004274cc47080860801e0b0ccd04800a0198300018058da0001e080f17500015c80981b223c000a8d89a0006c133428000c4db050003604ed8c000c5dcd5c0090080079f1e6a14800e3a1c500006069c64000453943c000e081e1430005c080100ecfa0000e56b3ac00648d8004001e08009a90d8f008012080020b00acbc806c029e440036142578003c08032590073e0809808168d1000fd0834208053ef00ab44843c086342d00006c80429597300002083573d00008c8004080388f05f70c80300844cf9000324807408e030b00001c8018035f54001c08006cd240f54800208007796cfc70802a08155e300230c80100801d9900120c80123a7e68000c18000053f4800800e08097a500c524802801b8040006,
  0xaf6ec00420802ce3012fc0805c2e9c2800ac080013d06a710801e0804bbb00075c812202807000c40ee908022a32202402160e80e801fe080671300048480be08023b1002f7080325576b400f4080112704c70480120f834000202b8e8000660801e4f000a94801008001a30113dc806e032cf8005a0215d400700800599002e74800c02cc4c0018080038b583d64801839e33400060802363005ca0803e3a69fc005a0800c83001db080960813b1d0001f4810e08020c5042248816cbd9030006c08002950278b88096033864016e08000b50cc4b081fe082a0b50002c482280800dd5019e24800e33d4680060ad1da8002205cb2c0008036ae4003c080ffef00023c805208017d5003558808a08034bb0190a480200800647095dec800a05637000440af4a8001008002f932c7a880ea028e0c00384e3efc002a080582d0028f0804e,
  0xaa640006208b7e40046032df000501110d00070a32c3000184fb9c0002c0800407003f388054080103f0f2ec08084080269f0009e8843e08001fd6c2b04800a0802f4d075378801808016d90036a880141b7ff000360800359080063d007f65005a0800f5318ed10807c61846800e4028b90002c0802ff50172a8818608025bd02a14c801c0800d010099b4804203bf700014082a8c9000178805208006830a797c803208012290019a080d03b0d0000ae08010bb1fbccc803208000e9462dc080760800511496344804408001f7070834801037f4dc00263db6a0003c43f5e8044e0808995000b1c811c08005cb0393bc809a08ce7b9000060814675e20400040817140026037a00000a14a4ec00800e53dc00be019fb0002003485000460800df3040f7481200802ccb00627c800e080036d006e18803ca481500012080048b0180ec803a08dc26b00004880ba,
  0x808ba9003fe4813a08174290002e0806a08cf04001479d60c000611370806161c02fc00186fa8b400440801c8b00e86c803c02687c00960dc87000b80800083057ea080720913f35000024800208043a90062488058080079d047aa88002d11dfc0012aaa560001608008ad001a7c80022a82f00028080a97f00c360805003c880016808006bb004b7080a8080d0c10056e0804e0a1b54001070e8640014082654f000c748010086c60d00003c80121983480054260c70005a080970d000aa4801e080013982dd60800c269cb8003c08002870800647008e510060028050000c0fe328002a0800b2d6edfb480da08011ef2727b080c408045e3041a4882f405c4c000420596dc014a080003d08002b305c7d9002c09dd3000240250a8003408043a50004208008080006d188cb0801e4b3584003a083cb15000120802c7ea198028808009a339a50880dc,
  0x8ff14003a080130d002aa8803605433c001404772c005a08001df0a015080a0021e70017004e8b001aa4f509401da08003c708003f50062790154793e00003e080eb8100253c805a080b16500a5b080100801a6909ebb0806c043218000e068e640042082b0db00006880d80803a310126b88004031080002a08007b501836c810e081c14d000e1080680805441000a4080a008006410c2700815c546c18001e08124070000e480080fcb5c00be0802965000780800e0802a4f00482c80ea9bec1001060220ec00ae0300d803740c5fc000460800e590078e4803e5115f8005408f2fff000010802e04c02c004408174e5000754800a3d9038004a044294002a080047f20f1b0811e08002dd0b3844808cc31d7400841b95d4002a08001cf244c00806a0bc19c000e080033b1f255080c4080011514abb880e008024c50576c8802213470c00d8,
  0x28f40002e080082309d80c802a080063d006bd0800e080911300052c80ba08000a308002c5088b81003a08009fd403344801a12d3b8003a045b7c011608042c500a2f8835a08006d9098cfc80220803e63001bc0803e074cbc00100812bad00021c802a080015d01359080a808000b5d1c400805a0801a11052044817411297401b8114a2400c610c9a8004e0801e07001bec80600773cc005e09a230002a08001f3080071f00a26d006c0cc87c0006080014b08005a700d429009e0800f6b0126dc805a080067f003928800c0803bd1001970800408004452e2a68803808024670180c8811e01d0c404b88e15e4000624c860003608029470d5fc480220800f25001410808a08000619a068c800c04aba400d40801c330e8bdc809a22699800e60800685027aac802e080001d08005ab0ae901009008013670016208038047330003a080cc1d0006fc8044080154334880c806c0801529000de4808e0800065027d80805004a420002a,
  0x5238c005a14b2c00014080df85001388805a0d483c003c01e974016c0215dc0044abc5bc04380800259080091d007215004c03311400500bc40400460dc728001ec5fbbc003e080062300a82080540802f4b000fe8801e1b74bc011e073c8002241ad458007e022594003c0a064c0006080035b18a0888034030b70002a0801feb00ec4c8012080121d1bcaf8803261708c0034555f24002408098c30032dc804801f404017491fe54007e0dda9000a202a90c04080a6764001a0802cff022948804808b5e4d000038800c08009a9002660802e080061f009ccc802c0a1e94000608001e70618a0805a02885c003431c9ec001a0802519000ef0805e080166d003e7c80b008009eb001c5483a60802e0d009af8800608005150175748078080015d013b24805a080a6910032e8802c03bb60005a83e1240096,
  0x800685008e9481b00805297000f348544080044f0d1ed48018081e1070009848006080103f4c45508032080002b1628bc81d432a1dc001608001e718ee08801e0800b9300ce7c803682f530000e029804000a080612d0008a08032057e8c00220801e2500640880060801085041a24807e0800101341a30808656396c007204b100001208006ad002a44804608003df131eb0806c080048170daa88020180000d9bc3c880187bace8001c080147505f850801e4e093c0012120930003e25f28c0154080041b008acc807e083d5bb0003f084982b9c20003cb48028003205f63c00a60800097029838801408001d3016f308058702d200014c308a800060cde1c005418f104003450e8e402b2080059300c648806c08039bb00d4a08018080071f08007c3003811003e63580c0054080046901249c802408005cf1936b480060a4b7800360950b400180b7474d0000048034,
  0x80052f004a8c801608007575d8298801403c7d0003c08005510562e880b218e31c0108080019108002f500bfad012808000a708000ad43fb1d0016055758003608005c9005bbc804e4d71e0008c593ae80048080026b0092c88028093018004a024604007208092c5001370801c3530b800261f9da4002a646838007008001f30076c8803c0800b5d0984c0800c0801d39022908809008012370010c8808616d71400280476f403780812afd0008ac813a084278001e1ab564002215d3c8005c0800aed16b61080b40800eef02d028803a0803b9b0413dc801e080016f048a38805601b194000417d294010ab5d9b0026206de6c001a080229f037ca88066080595d004dec802e0803ec900075080180803577000f608032080649f000464806608033fd070d90800408077ef003498800e08003b31a701c800a2ef1e8008a08003b96b367c802c0ef944005801aab40044,
  0x9cf9e700000882460800167398b648004a5c144007851d20c00fe080045d0c4a48810c065310000e066a2400fa39dce000504d2ac0000408037ab002e9880900804f850214988038206fd80040127698000608021fb000fcc80a2269d78006e01a0a4000a0802a6b013d58803c0800493003cf08048082f20008c0804f630005a88120092d3800908ce89802520806065004724826822a52c006208246cd0004908064080026b15c678803008002d701c45880120800cf700270c811406300c01580800dff00120480420809395002c6880900811fab000158817808016eb0e31d8806c0802c41029be080020a4a1400040800ce511c784807a080dbad005320801e089b340016080974900f82880509f44780016083cd2d0000fc806c080007107b48c80ba083a03f0002a080508b2500004693bc7c03ea57972000fe1d6fec010e0680180072,
  0x71e314000206296800700801a930269888006080644300111c8068080058100352480640817e39000ad480120805cbd000360800c0801aa700c9d8807e39ba0c003c0801b2f00092480a4082351f00012480460800097041d00840e16995c00080808f3f00b39c809a0803e87000420800e0803d79001334813c06d89c02a61d7b40008008018c7003d40801808040df00eb70801e082c18900013c80d6080043f009e88801a03ea340030080095f0026cc80241263640006021f40006c0ec2d80052774b94004a1b7e50002a08018f51eb2fc803a07ba6800740801f39007a00802e080114513cf2c8048878f6400200804a4500cc7c8006080079f4b14c88058080887b003ee880248cd5d0007408024cd017b88801c0800125080040900c631005008027af0192508336080259701faa4801202ba80000a08061e100b58c80380a69f4000416610400420800d793d0ad080d230fb940062,
  0x8195a30018a88158020a68019081aae800de0801f1b0e3814800226b0280046430584004e3441300246214efc0416084147d0001d880160800a5700210c80360755a00008080501d000f10802e08025010010bc802c1e1ea4006008020b1001394800c6b00bc004808001af030cd48030080271706a2ac801808015f70034fc8036080fe410006588010a3327800ce080078d615b84804863fb2c0052056b38000808002bd03d598800c025ea0001c08014b1126198800808004bd015bf8801602bb8400125a0bb800e608f440500001480900828b1700077c800a08005270170b8801e0800a610217bc8030080167500399c80560801c3d0220c080e80c0210023c1eb43802a608012c1006fa482100801871000f948060080adc300025c80602a96440058089703300009c803c7c51a4007a080041b00451080b40806965002558802808011d1267f78806602a54c0030,
  0x801b47000e5c80a608002a1356d90800e8fc0a4005e08016a90187f8805a08038cf006e7c801208025e105bfe0800803bdb0008e080007f581fc480c208012b300317080a808003590054e0801c4874e8003e081f3cf0001e480280815d63001134805608001010143f0c02208276b300069c800c03ae3c000684b8680048696138006204a95c00d008009a38e962c801a02b5e000d0080010f07e24081ac0806a8d002be8802808004cf09c888803008017a5000978801808008a501e378801a081ce7f00037c80dc3b72c4021e08037d50132e080e8039bd003d45c2fb8001092eb480014a7a3200006acb62c0010080074b06c1ec80141394440046080020b072240809e0803cf70045dc8046048168000e08004cf23a5a4800c0800283009514803c0829c2900029c8054078bfc000a080024b062af08090022e90002408514670003a8801a0fc584003c087194000a,
  0x8002c508e7ac803206f20000d2317b7c009c0800ac15e999480400800b47001aac8012080002510b180802008117670004c0803004cf60008e23e9ec001a080433300073081d80befe0012c1380d801e20954bc001e0ed44800224aa21c00b608005150800869003689003c08028d9003f20802808016391b5a30800203c3bc00a80875973000064801c0803e09006bc4805c08006f13b5e5c800a34f878003e10136c008a0805deb000c588094088500003606cfb402880801a6b18e3f4806208055e70013c08036080094f008bf480100802d3b03786c80209a090c0102057590006408000f108002c5041929002c080b0e9003f10802a081d417000574802404ff240046a97568002a08000c7378bf480060800641011fe880d2b1651c007e0404b801c8b9953801762a32fc001808326d7000074803c1d719c006a01a0d002e401e4280126,
  0x80368b00f2a080725e613402fa080144d269b988002080521f0347bc813c01c3d401f80247bc002608042610009108030080580d01361080160800ad91b38ac802c08011a14d1734801c080170f01c194805608002b300be88803c080110b179690800a0809aeb000e1c800e0d0be0006622396c004c0bff7c010408035d500c5e4808a080158f012b208028080007108001cf32b351020a080112d068ed480e00802923005c0c80a60800ed1197850802a068184006225f05800e808000d308001eb03ddb9002647d22c01f659f8b00032080206303555480480278140064080020904eec4804a081c3ed000ec0805a1092ec0124110364026c4aad1c008a080145900461880160c33fc0014081d8270003348012081412b000860808e04a0c400180800089c16fa480b48dd76401805bd12400140f131c002403152c00240323d400ac02343c003c07221c02a0,
  0x1ea8c0020a4dadc00280a68b5500000c8056080059f07f7788028036b5804140d68c000028b0ef4002208018671dc958800c080e09f0010e0809e08415150000bc80700802867001b6c807a08005bf343ab082089564c002ae08060ad003dc48028080260500570c8020080050b005a14800a080132704efc0806e0310c40004039444001ec09c600006080051707c59c802c14239c00a00800d5500563480325344880012100006d183914808a0807835000320803606883c0082080f805000b10832409b0ead000018820c0800859009c10800a08237e5000e34803209c5a2d000008800c0805461002f0080ea594754020208005ad01897880083e1ef80070042558007a080142f052e64801055dfac00cc0246fc01980802a9701275c801a03cd280004080473900b5208012080098f0026ac80020568a8004208004a90993bc80185132e4001c08005293a64348036,
  0x80138b006c9882c801ae680350082ae2f0002f880340801ee304b4808008147fd000181b62c000780803745000830806c0800853010b8880341d36d0000608001df00bd24806608227ff000138806011782801580800bf54bb368801e039f6402400654ec0024594d0c0004080011505c58c800c0810e1f000294804a080d393002a5080100800923010770800c0812adf0001c8810a08e4e1d00004c80dc080343700113482fa8dee38024e08026150ba1e48004080016112a404803c080adf50002f4802c0800905004f6c80244781ec002e080006b089d00802051d7c0002a08001e739cddc80100c7bb4008634694000040809caf0007688018080006d08003c703f1f900841aac0000141d8bc802d60809da5009d1c812a080035f0800455014239001a03335c013208077d50026c08096092734001c02c6ac002a4b430800b65a43840046a6bb1000440800259008368800a,
  0x8005090cad2880a805cfb8005a0b547c003890d61c022e0b202db00000882b8d2b1680186080050b1b8aac823408049ab00090480780800af300290c8064038b8c0006904bf0001808000530800095133c81002605cb0c00220805afb00621080380cff80000425d0b8004e4204bc002a08154b7000888802c08029050c9a1080fa0800c8304aab48060081745500057c80246d18d40050995f5c0136021138012c08020ef0bb530811a1e8f64000601e030001a08051a100064c8018084d72b000164803c3204440124080024108006410108250068082247b00058480d064377c015c08067130006cc8266080023302724880045cd270004201e69c0038bbcc54003c50143c0070080017f0c66e480141d0d4c003c2bfbd4005801fb6c00080803a6700478480280826bc000e0815493000178807e10d3ec008e08007cf0056408014,
  0x407464007839ba5c01865ea6c801b004d348000a08376030001d48006080e5a5006f78807a0800d4f2f1304807206a1f0027408015cd01a1788014155200002415c878003c61664000340801aff0008e8808408028750015f0802a0805bb100081c807e0800133076980805408a6bfb000048820c0802069001640834c075c1800440801f91038360801c08003d700b598802c01cbd000e408001bb055b68806c080a87d004f30803c080553d0099388018080980b0078f8801c0bf8b0001808005a701cc2080901000017080001f188c41007e25887c007e0bba58013a08035510578a4800408029bf0a4eec80e60ee30000360800b1b002a8c800a0803071000d8080200a9dc0009a666054000e080555b000850800c0822e7300008880460819d6500071480a8080b747000264800801defc0054027d640030028de400c40d4424006670305000661a13e4004e,
  0x80132700177c802082fe1c006c0218140010083e60f00005480420800e1d036e2880240801f39116bb080023fd31c001c367be4003c1821e4006608003f559b770809808000973c1ba0812c080026b0800517008ee90208080f6970037f880621bb02c001606e4a8003008028d905ef6880080200f80012594e9c0018a4ec9c0010080026903bab4801867971c00204128ec0004084354008408002f5006b1c80025c98a00006d7d9a40052108150012e080325900310c81de03bad80278049f180046027b7c00081570ac001e0ae470014e08069f70008c480540800e8f005b148018c524f4005a0875dcf00010880b00800025089b18817e0e228400ea01c2a801260801c730017c480860540e0002a0800f4f081e74806c024f34001608003a153cfb8802608001750ed64480120801807227e28801e5b4834003c,
  0xc67c50001e080024b0800265006655009c08005d5a2678c802a081215d000228806e08454a900011c802a1ca7f80036080756b0026b480280800119016014800c080013d010374815608427d5000048800601c56c001e04dbb000f208003fd07d17c80fc18f0ac0322080011908001910293d1004e1f059c0048080055706c7a480380800dfd0bc5ac800a080000508006476c000100680827cf70007f080541e5af800280d921800180851b6b000048807e0800463009414801e080044900849080360804f9100e034807e08036bb000768805608001b100890c80c4101ae400bc080176305f23480dc0802c2f05378480f60800bf506607880e6033d0c003c08003290a543c80240800c9d09419c800408001012f6424801e1d01180096a4349c000e10700002dc0737f800581cbf18002c0800cbb0b12c0803ccadf9800580806e33001ab8808a4f91340054080295d01bb9480b053b6f4046c019b540048,
  0x8adc210000608218080010f0b6cb0800462506800082e2fb8001e080028118ab34800a01c5a8009608039a100678c800808028df00ad5c80120542480046141da4002404305c00440cb9491000004812a082b6850009d8833208007e18e6cfc80823cea90005413a9b800140800f4d036140801c080040f27940880480800859ad9928801a1cf45400460800e271353d8804ab3791c00b208002772dce40808c08021e9038d8881d8080fc5900013880ec02d220000602846c001c44967c002a1549080044080018d2ef30080c005d080009a35d80400180801d41006dd480240800061080070904e325000e0801c7300383882820874e310000a481da08005ad0adf008106337f5c001808012370047ac80180802e3f00624c805c25a38c004008055fd0062c4806c0817387002994802a08006072c8b9080261ac5f401d40824c830000dc801e080000d1324008052b93cc40066,
  0x812b350000d4801210a43800302479a800662db9ec004e06ca700030cf60100004080289f027528801a06662c0018119a94004208a5b750000208084202bc8037e06136c027a0463f8006e081e9a900073480100615840042c8f6b800a40fa36000180f57100024049918003a080227f007b9c801a08006d35ba8008064080222b00fcd8800c0804b31000d20802650f3b400042dde9c005a08001fd207108833e0c63ed100000480a80a666c001201f528005208914d50000b480360800c25009318800e0800f29139604829a080698900cbd881b44309e000b410000130d5a9880f008314a50000788018081000f00451880361a0bd4001a33936800a070e228001a08c5640034080033506bf7c803208383c50000f8802a080325d002a5c8004263dcc00484290b4009e2ab12001ec080040900863880f4,
  0x800de5033e7880360eafa400645275d4000808010fd00191c80600800ffb5301d4800a08006c516623083920802a4f002d04823a0800a1f002ed8822245dde4000c1d3c9c001c080022d0130bc800e080112d0019b880240e4be0013623a624005408006b9005ae480500802033046fac80580802903060e648030080170900131480060801d3511c07080541fe558001a029fb4001218f4d0003c080080f032e78806c080001d080023b5e2a41003c353c48002a323b7c003a0800043080007fb8560100180804337005f70801e47c424001a100005308000a304466100520800b7b00492c806c08c40f100003c8050144a9c00221a4900001e0806f110038c48006d254d801bc1c1640004e08000890b6694829420b29c02a608004a90078f080360805a9500041480180800bf549143c816a1b47c0005e3df74c00141c798c004e100240001c08195e9000bb881385087e8003e,
  0x80326b01204080100800fb508e0e08008080049d02ae5080060804f8700ba8c803606a2f8002a06f4cc003a081925f00009081fe0800d1f01cd9480f808011e711510c803408b623900002480560818b3f000130802801fc80000c0323e8016a080090505abb4802e028d88036c08869ff00012081c80bd6f0004e0822069000cb4800e0854480084080005307609080360800a85c2466480241c62ac000608007c90028f08018996020004c0235c800180800e9503f9d8839c080008302982081501800013215880802c2d67a8001e0800167017794800a08007cd0c4188800209f79a50000148054080013d01972c800a08003fb5b186880146e7970004202650c008e038190002a10003c703ab8480240805c7d00146480263c533800241e4b20002e0e88b4002c01c9fc0018080b435003a1c80180800d0f49f3dc801e08012c1074050806040607000720575ec0012,
  0x8000b509c39c80120800c070269e880360804b5900285c8014030044004c057e3401585a831402280235f401364d961000c808005b30115c0801e080663b020bdc800a16f3b0001a01b7240012334e080022025e8400c608028510036d882be08000c74dd4bc821e45217000220800abd0abec48032081b7db0000b8802208001bb00b364801a0824cef000070800c080011508001eb0133a900405926c80036080078b00336c802a11bbd800c2101f2c0082081c79f00021080e00800dff05f1508124693f48000e15b4640114080ac63000a6481d82a8ed4015207bc50003a0fc984001808000c11a0394802008009850b533480040828f3100014480560a733800a60801e2b00945c82a208024f505696880ba0c380c0022289b300086080153d1057f4808e080006b60d6c8800c07ca700012036a7401b008001a5011a5480aa08020e3004478809c,
  0x8001a500c49880420a6ddc005a064740000e0462c4002e080094f01c0088042080292108c4e4802422905c003208000e508004a902b8b9000c15cc8000a008005e701584080600586800038080c14900025080724338a40028081ecbf00026480e008089b900023c800a08020a1035d7880069b550c003808a2e8900005c804c0803e33004a4c800e0346a8001c08017f50e88608062080017f0123f4805808000c12f7d5c802c082a6ef00028c801008013f9023e148024080ae61007d7c801208096a700a0f8802428e900000208120a90000dc813826006c005250413801260800fb3003c0c81f44c9b1c0376080083f8ebdf8839eaaa53c005208009f75537b8803808000970d3538805e080dd8700150c8008080094d0140b48018022174000a0802383033678805a0800e8f004b0c80180816a9f00018c80020800833005780801208011a500d51c800a0800b99b107f880660809fa300029480020813e7d0000f88076,
  0x3511600192638194009c08021d709b47480040801583025764800608002ab006630808c06df88005e08007eb001d94801802cd0c004804c11c00ae080158f000c0085a60800029094944806e0812c49002fa8804e0f89fc0046db20d0001a023a1c0006091a5000780a0280011808065710015908084080166f02287880840807d8d000240804e080121d05d8dc801408023ad00337480e41443bc0012115550002a01deac01200814b7900118c80221c9d880030bddf08000e0801da501960c801c01b90c001e2e32d800508d4cb8003c080f769000710802a080521b00038c80640a9bfb100000c80f8035abc000a080235900c570803208015cd002e24807e22c3f00018023900009c2e5ae800ca08018350d62548032082c32f000050862a0cdcf400ac080130d03fda4803629827800180611b8003614e1ac00d2,
  0x80142f0381a080422590ac00b408f1dc000a08008f90031e08056147f9400280810cd3000834802a08124b5002b50801e08039b30023ac806208006d30167b080665e4e4c07c29242c0004c082916500046880bc080018d657850802e339c840066080159702a468802a08000a308001a3020e4500020fdcd000060800b15c4ff7c8094081ee2300072c80380805a11000e448004171a2c000c08083dd0004ec8036080580f019080806806c730004608265d5000114800e06b138007808021dd001cb88094209c70013e039ffc002a081ff8d0001e0800e02ee440082067e00008a9537cc0096787140051c080011b0120488032787e7c00120800971001f008006161014004e0eeac8013c10ab2001440802b97002d48801209fd44000e0ebd68004e08024b50021f480602256ec0010080c6650002348006097950001408da9ef0000288084,
  0x80ee0f000100801c083a1d7000408801a080252700158c80420810d27002630801c080d04f0011e8802a08000c7080051702594500260387080016080001f0a728c80ae08863090000308042051e4c001814c5a4001a0800a99008b28803a08019cf0182c480201365d4000a181200004e080058f011f04801a01bfb000ae21277c0102080116f01f45081740800acf01ea88806a0bd5340002080ca390005f0848a062c04017008492cb00042480040800be9093054801e08001c9013878801208016c30611c480320805b1f000d908006082d2a70006c4802a08007cf05eab0807c08002ab007458804408000b30152f0803a0802263051234801808002390079bc80600dec240012081fb5f0000d8806005e0c80026063814007e,
]

theorem S0 : RSFrame.seg 52065244000000 52065244998020 0x410400041150510515050115514015514414555551515555451515514555515455555551555545555554555554551455555555555555550514515555555555451555545555455515555555555555555555555455455555555555555551555551555555555555555555555555555551555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555455555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065243991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52065244000000 52065245000000 52065244998020 0x410400041150510515050115514015514414555551515555451515514555515455555551555545555554555554551455555555555555550514515555555555451555545555455515555555555555555555555455455555555555555551555551555555555555555555555555555551555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555455555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065244 * 1000000 ≤ n → n < 52065245 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065244000000 52065243991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065244 <= b) (hhi : b < 52065245) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065244 52065245 RSData.cov b hb hlo hhi
