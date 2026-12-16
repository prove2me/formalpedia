-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999788
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:57.446711+00:00
-- url     : https://prove2.me/submissions/6eb47f5b-5ecc-404f-a5a8-b7949345a437

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999788. Every even n in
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
  0x800fad0053f8801c08000c5074ac08038a005d0005e0801b3b000e348048080016703a04480301d10cc002403a4dc006008009e30b6c04807e1d6be000320bc87c00340801381011a0c8026080035f09963880840f4f000006086385100002c8084080046906e7bc80b20bf358008c56bcd0006408000b50800151042529071c02a310000406403800020801625043054800a08000f103b730801a080095500e984807c0a0c71f00000c804a1a94d0001e0ab32c002a08008531e8c00803607c75c004e08068c50006f8808809df68003252fd5400640a3a33b00000c801ac566f8002e080103f00873c801408008a5028ec4804606a2480018080531d02fa788014975520007808185810002508004080271905c56880061256ac0018080049d0430ec800ccc62940054080038b0283a480060800869042ae080180802e2500d050813201feb4001402c27c1636,
  0x8000c7026be08018dcaf10008008005cf021c5080a00276f00054080c77500067880300401e800060805323004cec8048080002b080006d248f4d002a080ecc9005f8880060800665036b7c809811284400a201c2f80094080009708000e9058a710014c41788039602356c00060b60f0007808030df01e1c0803c335f48002e1f7b74007808063430004ec806c0801f1b0020c480900819b670002f4805617003800101842a8003238e78401e40bd08400ec080051b00c22c80c408001dfca353c800c8347d4009c0acc8c700000c802a084d95d000168806208021fb048c4480e802b9bc001403a4bc00221931b8000e13ddac003c080003b060224814e033078024e0802875005df482b00800af300ee5c800802e7cc0006080fb170002c080100803cc700c8a08002793a54001231f678010c080084100732080208ef7600046d7a12c000e,
  0x80120d001c508008180920009649a32c001601c428005608002f50f4b1c80242a5e0c007608005cf00445880200803cf70009c88012081d4290001e48046080836500022880f82d05780030182eb80046023d54005408050930050c4806e080357700083880700800fb50237488072988914002c02b2ec000aceeba8000831afd800f001f29800a008040610055c88030080020905c77880600543780144080244d0335d0813a0803b9f0005bc812a08000c1123018829c093dd000840800b0314e718802808007d30137b880500726c80264080018542ba7080468fc5a4000608007bb011808803e3dfc84000a2b27f800c0080079f144af880240800851007aa080320843ced0001e4804c08002b3066a5c801a07f990005201fee4006e03d99000100800b8d001b90803c08395b30003d8802c080169300254082828b36cc00cc08240ad0004e48082,
  0x8058970010988024080004908000c5051901000227aa84002a080357d00095880060e6cbc005a08141a30002f88054049c4000360b3e7c001e0957f80048082bbdf0001b88082080a85f00074480840804ffd000e0484760823a8f0002b0809a0801337002c1c8174080028713d634813e0800115080020b0bca19001a080153d0019fc80be080721100538880680812d25000448800408017c9022110801a1f5ab4001e07f280003c080e143001468800a0800e8f00921c803805575c00040800acf062ae480740801a930d82cc803a089e200008080070947f770804e07c534005a08b5e49000040800c080c97d0010b880a209aa3c0070080b54b000aec80080d33b401780b1cfc01d6361588036c08020ef01a0008018080b4f700457080040d05780134080025f4de22080160803d3f001014802a08000d33a2ba0803008002e3019f80801453c31800522bae740012405bd0002a0757d400c6,
  0x4f3940001c08036610021d88066084a9710000b4802a09e196f000018805001d758003a98fb5c00020ca130002408016b501d63880640800295a632c0804a0868bd900004c80342c925c00ae080394d004b48802a08003b9095f4c808c08015490011bc81420841fe70002e880b408002e7006e10820a05016c031422e9640102080059500c35080360800bcb0a7e248018327874001608013df00778880320800355101594804e2faf28010026bf080024080006503b4c0806e0803ebf05fc44801e0801ad50010188094080a98b000300801408001d300f1a8802888c3c8002a080118d00378c803608002e30360488014202ea00022411dd4001e08002933848a0803c080217d00bf8880180800101075ac8825e0a9134051048e1fc0252080524b0064f8800208006835160948066081ea8001e26182c001017a0540002829e98002801d53800028da7240016,
  0x77531c00528b138800841f0d4000a40803acd0018c880a6046fa40054080092b7e9c84846e1714380336021594001808095b900a92c800c081ab2d0005dc806208001619a6f70801840d500009c0873dd5000088800a2d82440056c0bbb80036affc2400240829dd9000184805e02af48000204908400540929d07000034801e0805f950015d0806c0890a09000098801e39d7ec000c0800c31010994801e0238d80072244da400165f1e28003e0837fdf0000f480521e3f78001e434f4c0074080071f00a94c819e0803e0f065588806a2954dc06120800b3f0033c080120b7a1400aa08029a7001f588006080540d0029bc80964714d0002e08072e30047ac802408002a108002e30378850026080040f00c6a0805e0fcc3c008c0800175080017b00e6d5003a08005f301afb8800c0800c5b42f0c0800208448af0001b480100802fed00120c80440e4cbc002a,
  0x80152b0a8b1c8042134ac000080404f0000608001fd05977480ba47b67000580802969001b00802008009f5120340806c080020b080028302aba9000a0804be30061a4805a0a8ea0000c083abbb00070880324ea6c400181086f4000a375a20002408006fd0512e8802a12732c008408077e10002dc80243d6c7400d208000e50121b080180804847001ce081460801163000d0c800a08017330c4e00855401d158002242024c000c03825c003e080017f79358080ba288f1c00882e41840024080385f057bac80540804bd900d46480902a06e40042cb83980014080004f080008907414100ba080185500d3cc805a080ffef000398805401a75001260803cdd001bf4801603e5f800202ad1f80046092f7f900000c80246a404c00420801aad006660806201b2fc001c080266f035d5480540e84ac00180805b790097bc801e080058f3b71b0806819fe80008a,
  0x8770400604990340010080374f0022a480680800359a8f284814e085e61b00003084100800a6f2726b0804613b63c00440800b57196d9c801e080144d001ea0806602f57c001c0899e4d0000b4800228e0b8000c08016f9284f008022080085904098c801e08018d112bb808002080f1930033f4801c59e7ac000c080055100657c808a08004696d48f8807a0801afb0022c48058046404001e140bc8005c087c80005a0dec74001ec395b00124067758002408000ef2b2900803e080644300035c802a137d5000de08287ff0005bc802e0800049032a78800c080040745d20080142678d802aa1f695c001a58db30008216bf0c001201e85800424a33940042100001d1107608044077be8007eba652c00c608037a9000c50851019453000fc686ac80040047d1800180800c258a5328801808021c70032e880060295bc0024,
  0x8027ef00096880581172e8000224e054002201a520001a60286c004e02fed0043608000fb21cc6c805411517c009208018ad0babf8802a159a6c001208001cf08004b1007ee1009a0629f400500304b4002208b278021808005a70b7268807c080001d080003d10f7a10036080363100072c80aa0800a9f13dd20803a0800a6f0040ec813e0800ae5002af080180800f3100fd80808c080115f440588803c08069a301f2b0802808000c50bb860800243296400363fa4f0000c0800649456118801e08001d320218c81ea080a7ab00b47880a4086ba1f00004080100e0e20042612c9b4005603597801421000017718c5c802c2c0ce400040f8ea40014232ebc00043670740014080b76d001c64807022f4c4004208024f7009b2880c81e4b28002a0800fb300308c802a0801db7001af0804008494c50001508014750ba80034676ec000320800481138f4480c0,
  0x94f9c4018408006f7080124836808034e100169c804c081dfe1000f54801804a1cc000c0817ff9002304803613eba0000e08069bb000fec802a08002f9006010806410e22800aa08019fd01c22c847a08056e7001ae0801808319d50003108018080015b027500801639c8940026023428001e0a8a5400b86679a4004e04ca40004e080098f02877c800608039ef0006d88074080030508003df007fd10174212678012c080014b04f9f08016080260f01c95c80420bc34000300c79e0006608039eb0043bc827e29343802d408005cb43bab0804202580c003608007377230008012080002b0af794814a0800419688e188068080a1c5000b78800a08000b56605c4800e0803373035be8800608010fd001094804e0802a7300062080300427c0004004a7c0001e8b6764000e05e388009a080205f0e475c806208163150028f080d60801fd3033dbc8026080049301fda880fa91f0a400b6,
  0x80074f0192b0800a055c74001eae300000080231b000f008002b3148f9080482f8a800024080356f000b18803a081196f00054c827802f8b401080804bf700d05482e80ee4b4001e01adb80028790788002a08003053a1844801245c150000208009f7001aa480dc080a6730007bc802a170220003823521000042ac5b801f2080031d2e22dc80440806da500098c803c24e68c0046213738004a0805b4b00838c800a215fd0002a08002cf16611c8008080146b00c8cc8012080004908000a705d2c900840800aab1a8cc080d0080305503dfe08246231f24013408ebac00be1c359000de0839d0d0001d4823c080048b007fc480180806dc30088dc806a07033800302f6388006e0893da900005c8034080341b0098348014080025701acec80580805135008b2c802008028f70bf21c802402f9cc009a08000c1012b40808003a1c0000c08018c7009aa88012,
  0xb692c00400800209b028e4805a02c59800540800377004e0080143f779800e20800649443634802c0800c83001c548066085b63d00019080840802a130012b881a401ba6000fc08306fd0000688006094137100001480400307d4000608006ad00c5d0801e08283090000b4802a0838800048020d30000821cce000065b35d4000408116ad0012cc80300800a6747726482062313a0008208000950e05bc800e0460c0002a3e9744006a11e158008014a9b8004608007bb00a4ac8560095f4d900002c809a0801ea10897a8800e08001611d2cdc804c03fb1c003c08001c104c56c80020800fd3001108801808dd18004c08005cf015720805c0285f800a8084f6e500011880303cdd7800421891cc000408017770016ec800608001371531208014024c58001c5189400050080564b0216a08060080061111a56081420803d0d00576c80300a6ac6700000c8056,
  0x423868001c080018d013830802a08000c703dc14802608001a31d443080361d6a7c00ba027fb0056415939801ec08022630160f08016dce48c000e08000ef0505188016070e54006e0801c1300136080042387880044511610000a08000df04aafc803233e9f8003a6b93c4002a080092b539a9080ba0815f85000c54807e4c84e0000e08001c904016c800a0803979001f508018081484f00024081201b2880003e0622e400601cd4bc0052080dc490009608108596c100006080217d004a4c805008018b90201ac802a08020ff007ab080a00800061080023304c65102c68428dc002e0fd3f8002408008dd04ed20800808003a105d010800a17121c003c7c10f4006008001b700939c80780801dd700b1b48054080a9c01a40380dc02ba0800a7b00b270803c080045d05ca08806649337c000c0b9886300000480181793fc0078260b54000c,
  0x21a2c004a08096e5000f1080f642263c00cc0fd90400160809f6100072080780801b9d0195908006a4a27c00261d4f880066080047f08bcf4800a080089f109488807a21fddc004861ee9c00b208003133784508006082248100009c803816f714001c08265850004d4806008029d501bf3c800c08012df056e8c804e08155c30007c8800c08002bd0626108108080001f2f880085fa0dc23c001408000d3080029302ab750058083f8e900057c8048378ef4005008071c300ca04801c9a63a4003c0875cdf0000e48002085f49100029080367503c40060080164f01c094805e0800a61018f188086673c1c002a0fcef80004925200002c08053830118e8801208005577d60cc80362213180004081ed0000c0b2bd8001808154ed001cc88086080625f00203c8006040a50004e0800cc7001a9c80a8081522100049c806c04a12c000a080e68f0047e8803218a8f40036,
  0x80848b0074e8802a04a4fc009608000a76fb7d8800e11174c003c0bf2dc00460801da7000f488026080652f00646c802e0a584000066a7b1400420800593060810802c08098fb001d1880880803feb00070880d40803dc9001a6080f616bf7c003408289d50004748072042e880072047a3c00b066fc14002812d23c0032080e1ef001b50835a49114c012a2107c800186f8e38003006379800ba7500cc007a1c5250000c08038a701e338802a4203340010092d24008608000d3080010d02427900061751ec00460693c000a2080015d080017f0157ed00081b7fc4003a0800b6f01912880660800617017f34807a0bbfd80016080098f10ee34803c0803bb905e7348036022ea8010a4a026c005808008f50811ec807a0800223104dd080880845c470001e0842209f964023a6415780016080adf5004f74804e080008303a620801e,
  0x81a0a700221c802408936c001008001c901307480bc0b89cc000602e19800460804453000cb4800608000611194008048084c900024266b0800b408000470800a1f033e4100c00800007232bc0801eae4ee4004a0804333010010811e3085a400c2080de41004810816608003df00941482a8080077900697c803c0513f4000c08002a500553480364eb668000c084669d0002808058d75650003e080094d0ee00c8082080037708005570040b10030080032b006ab08036abaac400261bb8b8003408002510ca7d0800c092fd0d00001880b408503410002708326086a11b00010480cc0ed53c007e0284b00048175ea0004c0f7ed8002095756800040801a11007b00800e558b6c00820cbe20001829cc7000b408006ad012798800c080062301c350803c04a7a8008ab2efcc007808008410170f4809e08017b302f9188168081b3b3001f188030080af4f00017880a0,
  0x89ef0002412dfd800ba080127302e874801c272cf40096080029343f890803c01cba8004208011a7001efc80b408001af02138480ec0800493006374822e3b55c800520803d43027c54817a0800fbb0bf640802408000b301b4388054089f10001a5eba040042080552b009c68805a08030fd0181b480300224ec0022072b40002401bf480056080017b016cfc804c08070390003fc82b2030ed001980d54e0000c080026900b298800293b65c00120f3020000c15c208006c4afbf000721d0384009a069678001408deeff0000108040041070001e080010f0800137095905001a196dc000661a8f2405be0f6dd8003c08018a70ae38080580821631000ab0805a08064c7000264800e08016b507bb008028549c3000c808302f900016080dc059c88003e08020ed09bb6c817a085950d00005880887dd258000c080006d2087d08026,
  0x82e81c02529856e000d8080006108000a3866cd10014852a280048081c3030005388066080144502995c80280800925126ec48092080072704db488030082368700069880660800d3d0029a48018081a8c3000274800624d790004642e0dc004408177b5000fac801801ab0c0006080247d018140800614ba740078080421900e21c803009bc5c000a080001f080043f27921100420800f670cec648020242cb400160801b4f0061208002037084000a05aa0800380800f95032cf880289adc88001e3587ac001408f18c1000064803023c2e400960801e4d0007b8806630c334004e0875b0005a1c86c4002e0800e5d022f20825e0800dfd001c5c831a080006105c110822622c584000801a044004e08023ad00089880b208003b3019b0c800e080775f004288802a0801aad002714804203a66000524549d400020221a8002432ba9000280800bcb025da08008,
  0xc6318019208005ab00af748030081c42d000a8c8048081126900246c80140678bc000c0803a130028ac801c08006fd0287f480086140cc001e1669d00004101e98002c2fe03000780822da7000380801808002c500a2708006080022d05077c805e44b548003208236230000bc80160800a753bcda8806008001c100b838805c0807b37017c8080880dd370037a39f4ac05341a1db4002a8c224000d81cb190002208004813bd414804e0803ae100177080080800abd003620806a11490c003008002950142ec800c071b5c00243d7c6400301152e4001e080def10070b0801e092c640020086c343000064801c15fbdc000e097428900002080340801607001308801409793000d2081e589000124800a085b8cb000228800e0545bc00541d3a14002e1bc8e800182c9b08006c5527b00162080016751998484c27c02d80012,
  0x93624000608003cb019f8080065662ec00320800f171d713080e80419400048080356f00729080da08214ed00021480de69fc40018c071e5805d009b6d8000a0801a8700ffcc806608005651314d8800c06a9b0002a08015370034ec801e151b0000080804ecd00df908034080006d036d988014080a44d00ce60806a0802c17008e4480780811eed00012c8026242ad000181e33a00010075600000c08001a5011418806c08004c7019950800c080024b00fe8880080260d80022080a5a300ab0c801a138a1000c403337800240800ce30f5fa0802a08076b70018e48012082a8150009d8801e08000ad02ff94803c83a9b4002001bdcc000a082ed0300006080840598c8004e0803b530009fc8012080094d182ce880fe057aac003a0806695000b288066593f3401c808001158e8d5c85842f0714001c05d71400140800bfb00d1ec8058080c9bf00090c8066,
  0x29e28002202bd4c001e080d939006378803609b31c0024804e6400c20840693000040810608017c90281f4802a081816d0004e0803c1a57b8000215b4ac007202798002589ff0d003ca030f54002c0802ba5000aac8084080015d174e24804027cdbc002a10000250b11988030302628012e080151100fd848016080188f097da08012070ecc00d210df88000e08133bb001684804208337f10001b8803c0808b07002e408052617a3c001407029400b208000e33b05b08020080268300be908012090803b0000148034080fb470003b480ec080197900310c81a4086880700004c81ba10653001ee0803d1f001d3c82880813c5d0005bc803c0f8b840010080232700219c800202e478002a0802a8b0005cc811a141ce0001005e380000c08007270028f8800c33d4100042080553d0007bc8018096fe40054080048b05a9b4800608014e7238e7880ae,
  0x194a54004208398b3000450802c7ad50800104243c8003c0611a00066080064d1cc17c80d208000496355b0806c08016970a1208805c0800061049a2085ca3cf3dc016e0c21b000100292b0006c08004c700ec88800802d4d8003008315d90000688018074938001c03246000781826d0000e06738400ee080025902a048803e08016b500574c80040800329cad454803c07a46c005a0a0ea8005c08068d70129d0809a0682140038080cb1700015480ca08009770031f88012080010d013f74807808000e3080069d01c23d017408e74b500002481e2080026b01f958804e08021950d081c81604e25d4004208002b30421f880180857a4b0001c8804408001a5017e00800601bf7c018608008e19de2388180088e8670000b8805208005d5087d74813a0800aab0fcf1080480800281080028700c1c100644a8878002010db5800060800acf0b9a74804c080013d08001af0c3e05006c0860efb00015c8062,
  0x80485b004cfc84ea0800c0701734081940ae2a800220aa3dc005c0800c91912f448052384ee800740803ca70007f080100842599000270801440ab480030080020b00af88800a30222c000c23ab94003208433330000b8806a080002b08000614f9c15002a080128f000c90800607629c0018081972f0012b4809c080052f1a577c80022ce318001c08003131dbb008006080082300372c805a08005cf018cc0800e0806c5f001a8480780ca6dc0082080e86900093080980f410000b80801f97000bd0815e0b6d740450083e77d0000ac8282059bf0000a0e25cc000c021b64005025bb3c000c35312c003a08004cf01d29880840805cd1000810800807834000581225500008080060d06920080220309840050a0be44008ac8aed8004e43121c001608004bd3ea6c0803c08020fb00b568804e081a3b10000e480aa0fb93800040802363000750801e,
  0x80019112788480fe031c100112085efa300005482040800f5300462c8056081a55b001298805e08002930a0134801e0800a9904cf80800e07f52c001e0800b03004018800c98dd70002208077cf017814802608069f700a480800a376bfc00080802dd3003a34806c0800c2f00b7a4805a0872d8d000130818608007ed0098b4805e080048100910880b401e7e0006002c160002c08010910228688082098e7d100000c847c084f505000154801808008150ae2ec801008000430794dc809608001cf080021d0386d10026080946d0095e480a608003d703ef88801e52e4740012080019908005cb014059007a0801709002aa48018082c92100005c8064031764000c043a940026693328002e103cbc003608002f500bd00804219a40c0006447a500032080038f00418c803c080003b4afe0c801e035818002808132a10009d8808008116e70003288064082106700084080062f43cc00dabe2c80005a039f4c021c,
  0x80035b5f52b48066080008b080028104eb110020080265900f950801c08018fd06d8a880300805999000e288330370ea8009008005c931c548802426e6b0004408005fb008248809c0a667000605814d0003a104b440024080074f00f1ec80063e39b80024080da050005a0800208002e73671fc801e06dc6001c00801c2d009f6082a8082274b0005508016365d5400480acbd4500000c8078080067f00660c804230000038b6d20804a0799040036d8d7600028735b1000a409a298000c080299b00061080245a50780036c638bc02165a3fb002dc081039f00462880580801b65008da880544036800006050814002c0801877004d54800a080013d3e67a881221ee1a4001608000e304bd68803c0801d3f0250e08044080004f3c5c78800c01bc80011408779470001b8801c3ae7200144055038006e34229c00480c6424018a08000ad055d888066,
  0x405f18003e0800a3111dadc803c355624001e2d9a880030080122b003e688042081b9bb0015c480760805623000ee8804e080044900a5b48018080019901a94c80920809cd70001b880480837b9b000728806084224800540800af105849083b208004d5053604804a08080db00a67880c40800ec30cadd0804a080037708005f3006635004e025a8000a041d0c0001462cf780198d83ff8016008001150ce1a8805003ac28003a094787700000c8006080017f0a1e98801808000710a2df880f2081f7b70000dc812002153c000408006230bfb2c80a814c364007208006cdb5e94880960803173011a8481280f607c00a8080065506da54800a08003cb2b6788801a08009f7044a7c803a3584d0003828928000640459a8005607b26c029403c85401f8065044001601aec800c23a3ae4003003705400160800529007158804e080166f08a84c80249cb85c003c,
  0x802335044efc801e04f3880028080b8390001388038083e1790005c880220800aab03902480300a71f4300000c80a80800ae50017ac80021430900042174d6c00c02d49fc0004080c86b006804805a093ff000d20d266c01da07603800c00800049182fb8808a05eb6c000626afa8003009bd38100001881ce105c5402601e80a4006042a8940004080010f01f68c80780289140030096294006208001254d8a80804217b784001c083d82300039c802608008f5004bc8800a080b11d003f0c80300831d6f0001d4804a1e1d500066080059900be84801c08001b70ecea480085703dc003008000712cfcfc8040151d34003826e9fc009002447c00420800241080033703222903ee080dee3005b74824e080018d056c30807c14b1b800200813cdf0003e8801c0801d41131580800e08001373d1b4c801c0ec61c004a080a3af002a88802208000a708000c11805ad001e,
  0x32634003c080d4690015e48008430124006a080002910fbc080320259ac000a084e7930003a8807a729dcc002203d17000121544f4000803729400400b3f1c002c08005110143e480e80804cf30049d48054c856440204080ee090005dc84ec09225c017408717b300002480de0c4638001408177010007a0806a080001f080052f092acd0030092ae01000024805424b064002008035bf00461c804217b9c000302151a000360826fc000609ffc67000008802e7c90ec000e080010108003130105b100c40800c0b002478800e1e095c000606f5c0010e08adc21000044809008691af0002248042080038b01208080245eaa38004603fad403b6080058118b140810c08009e380a8888018080009706bf2880066f972c007408227d500095c802408082cf005b5482be6766c000a6110fac006808019b1001dfc80f60817daf000188801e1c15dc009c,
  0x12855000140801697001d788010083632f000438801408006790037008016219e4c0026080038b008ae8803c080d21f0007d0802a08029ab0080b4803a0801cf90a5f78825208001af0c1014815c02f244001e08c130003808005e7134ec080664662ac004e0800209009758804808001991dfe488078081268005e054fe4016808257db0004d480da04e5d801900800c9518070880fc48ae0000a808006cd0023708012080236b10babc8008080b2f9001c64806030a744001e6a0e80004008006a30ea900800e01ae04003c224e34004e080118318eb10803008009c70035f0802e080048b00429c80140dfbd4005a0804c07002708807cd1afc001d00aa1a0056202e89c00442096b4009cc132ec007c11b2e40050054b2400400800ef90027fc80784ee07c0092074a10000c089aaef0000c88018735cc8001229be340034,
  0x6be2f80148080010dcc5ad881c408002330260008094080000b280de8802a050a84000209a58000ee0805ca7017b1480123f6d80000c0822e3b0000d8802ad25e8c000e414c28000c08005b37585a08046198c3c01f85890a400800814c390007f480c00803145006484819607582802ac080015d4da360802c135fb800100801b6b06f7c88012080024b426dd4801408003f10694ac800c0806ae7001a6c8006c8fbb8007208076b500031c807e1cb26800720801bd1001ad481d40800eed058a54803a080786d000348802608008a5001c7c800408037a900525c80480800923c3f2dc80fea168d80072522784004e084da9b00011880280ea49800680f49d8001008004a300e178802a030ccc004205436000660800581706b9c806e0f5758007c01f380016e085e5ef00003c851c14723400320801c2d000aa880280801a510043c88002080009705d3f48022,
  0x801ce107849480480905d4062208192470003f080440367280048080057700b16880585e23a800260800ae7005e9c804616f170001e1f979400c2080023900bf308076080cbff0002dc801a1a2a300028080013902ffa080320801fff002074803c080065b002434803c079064001808002bd01fa84800a0800ed10187f8801e02e08c000c0803dc00120d3e30003c08006f1002b3880d2374b2c007a3b7ac000065f6e64000408000b301d21480aa0cbfc801980800d8d04d6c88060080189b00131881f00801ec5010848821208230b10008cc8090089a61b000034800417a9240012716538006c0800095080032b05d3c10180268bc0006608106510013d4808c249664002e100001708000c729310100300804cfd013c20806e0804087001864803c06bdac01420534a8004e08055fd000504802c08039a1021d848028080082300e30481ac14b9dc00ae0800f07112450815c,
  0xd25d540038213854007c073b9c033e6fb5c000ae232cac00102c0d9c0054a29714002a06d3c8000801cd380082080089b01305c8096026c88001a081ddd7000d64800a0812175000540802c080644f000608815c0800c31002990810e082268b00049c80161c8e5801520801bbf0bef64800a08011d747883080480800e9b02142080022de4bc00b88fef2c000e1b5d1000463efc340182081636100098081560800de53d070c8028080047f06327c803c4ceb04025208007c9a0abf8817cdc8ef000900e1b5000100800ce309c690803608002e3556cbc80020800a61039940802808084ef015270803608050d5004a7c801e370788001e0800347006bc4803208001cd077af8802205ed64002c0800a130024bc800a080296f004488801a52acd4007c03c60c0084080157d01fa1c8018345114012c0800c07096f8480201c486400fc,
  0x80075703abd881b06a7d78007a08006fd0ee4cc801c776b5c00140f02d400120800829001d608012d1591c000609d910007208777c02fe0a2090018e18d004002808183a10015fc801e1a6988007e080011b08001b700caa50002083a6800b40802f0b0006408040100003d0483c0817c1271080046080a7d1000a74803207c118000a0e42c4008a1aaa5000c808005dbc755e080e83d39500038774ca0001c08e6507000018801408002e3005d8080be0c5bec005a0bedd000180f7e6000440801a03008548801c080748d000f60803808579000460801619003dd480080806c970008e4804c085a301000114802408009a907c8fc8018158bd4000e0b1882f0000088198969f88001c08062210009c080841aab5800dad0ce04002a080094301ab30807608001c101824c8174079a7c0086cc5270000604e9bc00d0,
  0x800265736d4080aa0800119080033d0146ed00125b808800d0371aa800363ed5ac00260887e6b0000508012080006d4dd6448022160ab80134081c5290000a081f61c635c00b60283a8016e5eab3c001880dd3c015c0800ec3007604811a0801a2300e9f080100806ca101e2d0800c0b50c80066098705b000024801a08bbc8000c494980004e04c23400a00800bcf0023648054080d2e300330c81fa081279f0001b8802a080119b0021bc8052080b05300975080180806187022da08048100000b68b7d0801e08072d901296c80203ef834001c08009350035ac802a1668d8007808029c3001ae8819808000530a36388210ceddc8002a032ba4005a080040900a50080363691bc0008d5c6140030080014b057b5c80120801d2300f800800a098e93b00000c8002b4417801b09067e801780a70e8000208002510800371009615015c08003e5016084804608005951adc30800c,
  0x4666500074080501b000b6882c4042e6005041661a800160800fa3020d54801e170b500032082b1c0004080052f0ff4d48018080bbf70073a4807e08014a1003858805a080224f143ae4800c049b9c00480802b8d0013148056222970000c080034710dee8801c062640000208065e30004c48034080191b00b18480ba080042702fa60800c0801aff12d1588066080443b00080480305da5fc000e449380002e0804be9001b6c802608062d5001898816cd8b100003c01f818001e2a80ac00020eb65800581b53b80020083633b000428801270bfa400c61964c801180a59d8015c08014332d8940857e0821775000fac80180800dbd33e674800625b23800b808006070168488006328f74003c3e59bc00080331f4019c08022db001df48006080373f00294080500804133003160803a09e4cc000e08080d70100d0801e08023f900149c800a,
  0x8000fb04203c80180740c400200800f955ada0c8034849abc00300723e4000e10916000540df73800520fe9ac0002080042509fad0800a27fabc001a0801c45002d8880180810b5f0007e880060554a400840855f6d0001cc806c5cdb7400540794a4002e1965a801a618ac54009453a66c00e61b16e80036081f1a7000094800c0804ed100455c8010035ebc002c331eac00400804f630008dc8042da887806b408002e7032a00800e08008231235848030a59d3c0010046b84002cb13de4000c4e044c00100800a7f001f2c800208005cf080065b004db1008a0804f67001acc808e01ba20006c08005e707b2288068333568001e0803b45000494802e080018d0a6fe08008080aa17009730800a081c97f0000fc801e080002b06b40080503f0e6000241b1298006c044a40000c08101ed001e688036081a5790000bc8196,
  0x3e2e0004a02ab9c002a080425b0003e8806c43f06000481c2910004e0c760b9000004807008008530576fc801e9b0208002a0350c4003c0b217c001e1abc500044b60a58003608efcc00a0c0b1e400c27ffac80174146090027a16ab2c03e60800ceb18e05081020364840048307f0c00100ded740032085f9cf00005880240af610000a08b3a40006080457f0022b0800c021df800420803f3b00078c801e02560801080808ff90001f88020081d1310005a8804c073d70003c08003592c8a5880120804021000954808402d30c0026082423500008080be08001df0fc98480741a96d4000a080a24d0069a880a40c22c0002415347800060800f2900a99c801608001b109ad408078048c9001a401cf380098089c2d50000b88078810e1803ac0800f5b04db5082b8080359b0049208036,
  0x1ba0080036436efc001a05fd9800161515b4044c0801b4700f40480e2082154b0000c0802a0e7504000e08029e900bd5080180fe4a000160801091007404802055ed040006d8561801f8080da7d002cf880241544900088726120010407e26800b40d1c5000124b421c00100800cb31026cc8014075f64001008001510a7f34801e398d780036976b3c00060dfa1000369f804c003203bde000e2080035b0054b48206081214300281083ac08000ef01b8588014353cf0004cce4fd8000c0800047094f20803008016090c4500803ca43538002008003df0fb6a880b20800f59026664804a080f2db000c10801620df5400300818ded00057c803e0862d71000178805e08020ef013b0c82180801d3500ddbc80540a65c4000a07cfe0002408130eb00097880120815e3900017480b014869400e808003ad00a17c8072,
  0x80051500582c8026081393f000260802e08014b703a4ac80180b16cc003224c9b00010080055d056910803606696c0026839078005a08071ef016bd4829ebe0ed8038612ec14018608000bf658930809c080f7690000f88028081112b000f18807208001c901cadc802408007eb00c66c8014bbfd2c003c0800851090a04808202c77800660800191080028d070b0d0018073a0400782fdffc0038080decd00418c80520896d3f000048806609929fb00000c802607c0a0005208000e553b194802608007d3090cb0800a06c2ac0008080970d0094348036080002f080003505b4e1008a0bd3aa5000004831808017a500264481e4090f6570000248306c674b8001e080109d06d47c80c60800407005280801404a7b80048080b1650003b88006028b4400061673f000cc55959800541d8d3000166ad19c00386200fc000c0cbc0410000048076080002908002cf35d81100ae1289940006,
  0x4ae644001a080285b0d3960800c040c18001205eedc0070080089b0c8154803208007c901efa0800a08003a90337d4803678bee00014a836380012082c84300013480460836d9d0000a8802a0802ea500078c801a0800a750048808094049698035c080030102d9a082500800d8b01ef00815228745c008e08260cb0003c081623c084c001808010a303a8e480a42e62a40010037c5c0006080023900e4a8804202888400bc5e1194003c08005a7004c948072026c80000a03ee5c0020080411102b2d4801e0825ca3000890802e8ec2cc00080801d890679048048080545300051480520802b970008d080aa06e1dc00ba02649803c008002330079e880240800125011cc0803a080035fc2c2ec802a14b1e8001208a94ad000024816a0800b030047008078a95c10014828d58000500855e00030081a61d000280805e0372540090051834009c,
  0x817455000708805a0804fa5002f1c801442872c000c0800713002b54817a080082303c41083820b2224006063eea400081020f400760348f0004e101ba40096080052f09c3488050021218009cb82830006408000a7033c1880ae0f642c005608006079d8ee080ee34251c00de2d38580032080045500e93c804c07a5bc0062160588009c10000070800053be603100e406d23800763523d400aa6f2f48003a091764000e080178d0038a880060800191121db4802805f5d400ea08025e100c978800605253c00060801f990060f080081df36000420844dc005e080247d000ae081500803857000cc083da08c2c75000044842a08071ad002508800e062bdc0046081f4dd0006308006080023973800c800e0800ed1034748807e0800259321644800c140bdc002e0800b7b00574880020d807c001e08035bf00dc288016095e26900000c803c,
  0x32ac88004c038eb0000e0825fbb00019c802e080729b01ce48809c0a1a600024084ef1f000168800c0800b5123b2008078082fb0001208011a745450c802a086eaa90001c880c6081b15500012c801808310df0008dc80922ed99800760800409011754834e73df1000180800011922e00800e08027350020ec8006074c780016080025f13941c801e01ca700002ca999c0064c6f894005c080034714534c805a08567cb0000f8806a08001b7b04f3c8374080d6af00011c825e08446bd00014080a807957000a001b6f000380800239070340802ed13f1c006c08010c901a36480020800251087b1880463260f400140dae1c00766bfa180002080df2b00143c813802aa84001004beac004208021dd00f6f0801e08003df010bcc801a08853bb0000a08052b00e44002a078378007408097c3000c80801c1453f8000c2890b00026080062b638e6c8016,
  0x80113901b208800c0279700016057024002aaf7790005008005930b9090800a0804be3000774802408008db0087b48080080356500937c802202601000140ef9f8006a02d9fc000c01bf6c00fc08011f500d07480bc0da62404b4080fc730001d483061011d8000c36fd800062092ec400a208003d7004a3880a00be758000e08024c500c11c804608507a700003080441b08f80016709d7c00062b13d000360800377005b8c8030080468100930c800608000e301fcc8801439f2300006bf323400540811b370024ac803c080008902d6948036080038f0595788030080155f20b138803008003d137424880064f6ea400d69cce4000740802a250031e8809609299c00e40802027004c4c84e028213400a87edad40024080e40100020c80820800ae702cec88024080006d0558c0800e08051c1025cb4809652496800720803d3f00118c8036,
  0x411cc004808008bd010fbc804208009430058b080a20802b3d0a7f1c8020b038dc000a0d99c8005a120b340012080059f06bd00803208033f1000b54804e126400008e080649f00657c80b63d6ec8000a080038f00e3c48024080032908ff7c8006795b10006c08002391db36880080bbb98002a4e3afc0118063dec032c0801ba7010b64800a06cac80018080092f0402d8802c0800419008d50802a0800257008164802201e2b800c80808cdd0004788010080172300b4a8816e04185c016a0800115060fc880e21459a4002a0804c7301b120800276a57c0024080179f000c7c8010128f4c0006c8188800300efa48007a0e40d4007811b62400580800c7718e76c8140258314016e0801c0900540883f6081cd9b00019480780a1a4c000c080325900562c801609c4803000018806608000c50800175058c75004a0801cb710b2a88052044bec0026,
  0x46a9801de280884004e0239a00110080083399688080342452c8002608009551e8da481b6080118311b12081ae080d8a1003dbc80326d7560000c048b98000a08000431148c4804808005810044c4804e058728001e0d0f5c0030842514000608001bb0211e08008080138b000e30801e52a69c000c7f389401d4086cf9100004c82800800d3d03a89c82b43955fc00a81ae59401981d3f44001c03075c000c08017b910ebf4800ca9791c001e4e3918003201c03c001c210354004a6819e8003a0822b710001d48006402d68002a93806400c6080094f083958802008000e5080044901ffb900221c590c00a4469a3c01d208a058300001880e4080041b07e240804429772800222f997c007e55a6b800c81820680234028d80009c0ec6f802283d1ba800101ec258002a,
  0x80fcc50017f480183158ac005a080058f53dd9880420800eed0b8b0c801e08080470001f8804205517c004e080079f00a908802a08005cf596d8480d408018430049b48076080e3c50001e08080081a69f0000e081860ae79c04b61ad2c80010124878005c0370d000ca08265d5000b34802c030eb400340801c09146ff480480828b40008080025f04a1dc804e948ac0000c0485f80016080564b00645c803c0805297002a5480c60800061080020906718900320d096c001c080055d7fc11c80029d00a800e8058998006008011c51822f8801808017cb18e4d8806c080003d24c84080120b54f4002004741400460800a7b2e7d90800c03c5b8004201a37c00200803c4f00afb4803a08008c3cd62008024080024b0104b8809208005f35cf8648096089be800221f75ec001831fb2400784b54cc001803b01c000601f4e8003cc14130002c,
  0x876369000074806608009c7010c3080100a3110004808007db0151e08014489fe80016023c4c00540800577002de4804208005510d32608006083131b00012c800c0805b1f00494480140cb263f00000480060800199696f988034060ea0002a08016eb0fd9a4800208001010e9878801c080060d538dd080e4080085304693880aa0828eef00085c836427aeb4020408006d9a9836c815003be5c008a0801e2f005790802c2a1858001c080001f080035f299be1009608004690084e480a4141d940006080fae70006e080181176b0001c0800277203ad88032080a4ff0003ec80060819dff0000e8800606163c006c08033a3005764801c025044014c0801a8900099480e84ae37403e40801f1b02862c8026080013daa0390802401a4f8003004f9d8017a182054019e03678801200b0dc45000008801e086578b0000bc806c2f7bb40016080c4b7003c48802a080004f058014803235e6a0000a,
  0x804fdb03a2f0800e0d0204003a1f1880000808000fb03ad90803408005170607f8805c080bb970076f0800a4ddffc00a81923540006080023300b6a0807e044ba40038507ae4007808002e700934480400801e13000ad480ce0f296800f40c49800036039084010a0803401009a0080180800dab43f2d086b4080089b00645880220c9b64000e8aadf800161d097c00f0080058108c73c8024b1fd14003001e534003202411000040801bef05bdb880a804b9d8004808005115db3288014098d4c50000208078035db0000a0801835007cbc8048082265b001074801e0217b000542dfeb800680800c070252f8800c080319f087f80806c080078d00f428801608001b719f38c804a21078800420801e2b03736c80540817843000d3c81ce05d3e00220cd8d20014008000fb08001df010161048612e08c00060807cd500116880166e8ee40020,
  0x800c110e8f4480260800a97001a20803c080031300489883ba08017d50013f48030320884000408001ebbe6c8c80500801ab90009648004b7e9ac00383b0b84002848216c005a08a57310000308006080062b014244803004a7240002778e40001608018d101aeec804e082be79000708805006254800360802b31004cac818c0803e29013fc4811a08010a300346084fe259e8c0004080214f0e8944801808006a102604c805a79d7a8004801ccc8003e08112b700479c803008041bd00067c803a023d78002c081f42f00010080761124340012086d6a90001b0803608002b32dfe1c80c00dd8a40012184aa0001e0808d7100ec34802405edf4002a0788e80030080150b01bfd8803208000c14fe58c80060810a75000388805e08009890039fc816409e8ac004c09258bb00003c80bc08335c03c626f608024a032f64005a080246b046410812e03dae400b2,
  0x81016b00073c8006080854b001e2880280205f8013a080a6c100052c8058085603500006c81e60811aa1001008843e1fc6a4000608000efcc6000802a0826b6700006c80d454aafc00365f7ba8010616cd1c00c606120000200825e530001408046080011b06318c80260802d1d00114880600e3098003a080036d012edc801a0800455088e8080480802d3b0092908004096ac35000018801457dfc0005870881000421bcd740002a07698010826edd8019e0f58f4039c044bdc025608025cf005f28800c08008ad11bec0807408004250e9978802e08013073ffdd4803694cbf0011405a468003608005270eca24800ebd75a0002a0803dab00064480b409bf8400be083019f0000d8800e0802f110329848070080166d009b64804808000e301b384807a7396e8000a5745fc00b0080a18d00067c815608135c5000878819021b2f800f60825c67000ad48048,
  0xbd4680014080045d00f8e0804c064a2800c6080266907935c849401c7b4001c06210c004239919800080200c8003c0813bdf001250801c08021350008e880d4082a997000bb0811808011a511af00801e080c07f0014048014080144d079a2480340d787400ec081b64700008c826a0293c8000c089f30001e82e9ac00161f3668000246834c007211be2000520827c41000474803c0800d8d858edc8020926dac0012025c6000ee09dbcc034e1000025069858c28417ffe0001608000e308002390f24550066080045502d7c8800c080035901dbb0800602bdf4004408017ff121654800a7698a800d8082aa270000d8809205f26c00340d80fc006208036e301803880044a5b6000d2080015d00ac7480500b4b5c001808030b90354ec801808206630001b4803a080187f007968809e06026c008803cd8c000e0800dbd0160a08006,
  0xa34a0012208008e1032b9c82c20802d890018a8823608c44e900006480040800a3d494c7c803808002412c796480641d62bc000c08009c70f70ec80b63022d80046202af400c8077b34001808009a9151244803408011ef0011948066080021d08005ab01423900026020b4008a19e3b0000656b39c00045280e400120800be9513fd880c8080704f000848802203fd5c018e92ed1801b4080dc0000c08022ed00778880480801147053e688102acdd0c026c080065b0585ac80ac0800223080035b009e9501f231218000a2088085d000024802406240c0020086ace10000648072080044500535080ae5b16cc00060b4bc8001808026cb003c9880221bf39c007812d86c0026080050900a8e881420804d270139bc80d43ee51c00a014b8b400860837e5f0005c0805a8acdb4000c0805e2100053c801803dab40028041874000e0801ae30009b88088,
  0x80059315a2d0806a08157c70002f480420816655002238804e0aed2c0078083476b000354812e0c5170005a0840f610001cc81480903fc02163631e0002a0800de700fe34800e080092b9cf1f08054080103f1dfdc8807808081af01121881ea080a4e10014ac80de0800c2500181880d8080183500b1a8800e02a4840018b21b7c000c093e40f00001480220803079006ff08060080048b1e9150802c1fc0b800305b428801180809ff500c018826c962650000a0800eed06036c8008059d44004008b383300002480c80806a6700392c81e6080074f00aff08028024720005016e2c0000a03b40c02060803aa50003e0811208003ad0c723c805c087a0e700011c80280257f400260800823078a88807604176c001408005ab048d3c800a6bd780000e080016113ba4c804c08002098ce9d48030063dd40006081cc49000ea080ba24d7f400302095bc00920251d80004,
  0x264a8022a084692700029c81c2073160003c160268001808014bd08700880400803eff000738808a08018fd032ab48036081e1430012d8800608119ad0002948012080be2700046880240e3b80002c01e8380168081982b0001a8808e08004c752551c826c08000ef012584821c08003470f48bc8028080b0fb00873c80120804d2f00f76880020801a930df264803a0b75400018180a50002008032b3047410804008013070019b0800c0823323000ca8802a038dcc0050038f44002a0828d0002e03168c0012087dabf00015080020805b4b00d87c80e40800e3501fc0481f608003c71123f8813a0f2a64003a0800f0b0773708056083aa290002148004082033b00018c801e35da2000062ce7ac00660361c8009812a01800a0499e48007a08006175697ec81d20800083279c00820c08000f144c738803008006bb064858802a034504001009eebc005c0415840006,
  0x20578007c080163d08d6c0803e081780d000614802401c55c0012272d2800840831c0d00005080820811e930001a4800c08003730263c4861e4c83480020080069d7e8df88004074eb00176080006d1559cc800a08092ab00189080140e32b800100448c8005008039bb0020988022369f5400380800cfb0113d48006043fa8000c0800ce50099b080424e0b5400060800337c93760800408001c101b978809008026590081788032081e3ad0003648168804e240058080022d0921e4804a080014b076b4080221764cc00026c48c80046080077300a3d4808c080bf390001cc80220800c5f016230801ec112d4006e138cb800460804b6d00db54805a0801ac91a51288092d18904027408024fb086634826c08038a7000404801e080058f080071f0036b9002e080064d003b34811416a9f400200808621004954802e080080f020718802008000e9080067f016b9900225a86640018082841d0000848066,
  0x4d85a000b80800b03007bf0802c080b4350006588010080e969000af8802c087a5d90000208018080544100b750802a0910fa100001c801832cbc4004c080629b001e54808a0d4f4000800800f7f00adc083a6093714000e14e4d8036c7e2080021a03cf54004e0801279064b908026080577d00028c800c0a08ac0018a0685c0022318048001a1e19cc0004080296900750c801e08856a300006080924f328c010208005170fa0d8804618ea24000c384984002408000a30ece14804e01aa30000c08020e70da598808008006410026d88028298f9800200804705007cd88154080204d009f6080265e780c02e63c1e7802c006e1e8001c0706b000123af0d40026080009d026c2080483f24b0001e08000e92863c4812a078300003604a994012805f674006a55c9b000bc08009714698c880340801e010028b0802c,
  0x6c8540046537780003e35d6ec00ac06f63c0050032fa4006a0803a790009d880120a88c400602b910400080bbaec00c00da31402040cd9c40594080927d0007b48052045c900078025800003e058f3c000c082de710000c4802807a6c400060800407022650801e08001010743c48008b139bc002e08017950615d8806e0808eeb00c13c806a2feab800203c1648003008000b5134408801c076e6000540f1d58004e2bd0f400d208000c5080064701dbc900180802d3b00898880120800167080042501206d0006071a1800500806fd3005e188400302fb800d208003fd07ec6c837808000e501217480660803bb90276a88026095de59000014802208009ad022188805008013f3008518801c08c4ac50000308056043964005a547a30003608085cd0012c4800c20bbac00880800853007b848002080edd90025d8802e0298bc003e,
  0x4004400de08000290f8da8805414ad80003e095e6e3000014801e08083e7002af8805401a1a001320af58c007007e08400207980d403d28c8018020a01c79c00100803f910071ac803005d36c005a070290004808064f7002b20802a1dc424000208003b9414778804c08001190f0a50809e08017e903c4b4802e38ee780032076d4400ba5ca440000a08001af075d1480f802cf8c0016080018500b6d0806c08000530667f8800e07d75c008408066f500248c80ee0800a750188b8802408110e300015080720802519097bb4800c08004b12ab61c80420800e5d31ddf0804803096000080801b410030708052091e3c02be08002810092d084100800c8904e6d0803c8b0438001c08002a551d0e0806c0801b050032288008865cd800723f414400fa080016100c1e0808c0800223017288806a080034703ede4807e2a84180014162a900042,
  0x5c19c00c808698dd000094800c081bfa700074c801e08fcd8000a0804e2b03cf84801a0800679835270803a081e707000444802a08016c311a648801e0f4efc00080801b7305bfac806a0846d5d0000488032020c840012d49c00007e1b8234000a022e30005408000e908001af0292f9001a080041b01256c800608967af0000988046082e77b00081c80500a8184007c08499af0001d4805a083df0005c505a780004080125f0ce250822202f454049e0800a132b3e3082460801df511366480380800e3b072e0c80040800f59002a9c801405e174003c03358400a62efe00002006b740003a0fa62c006e07dd700054080068515c2688012080172703f5e480ca0234900054080a6cf001de8805c0800f470018b0800c098ea800600800b57001678805e0a5789f00000c80440809e170009ec8034096ad40012080062f83fdd8804a08836db000134808a08065e3002ea080be,
  0x1dfe4000a95d228002408000618da1d0805ab6081400260809517000970802408067e50004a8801e0801237022324807c087271900002480ba0818103000a80801a083a0c700035c803622fbe0005a09e20400120805ced00194880240800bdd9c514080180800a8b55b850801c7790e8002c0850e8700010082c20800f4f0043bc82d23dc3d800120315c4001202bd3000400800dfd06a8f0807408057470232b88060090ec802340809000046080313900057c80140801e2507be54808208000f1080015b04840900de080d943001be4808a0800d210071b880200802333018bc8804026bc380008080133701bce880a008018eb001fc880080805f77009f38801808005d501e098802e080134f0c29ac802a080016f021ca881b83996e800e20801529015bf485d20f8060001e0800b9b1f786480160800f250072d8808008005277d5ee8802e0800295080032b0334d50014251b0400c6080006717c098803408006a11527c08012,
  0x395604000208d592f00002080280800a210560d08006082895d00012c806e08199e5000a78802a03d474004208006a10147b08088080043f01a1c08012485ba40012aa1c48000c080e07100012080b0080026901a800804c0850c6b0003a880e408006552e5d20809e02658400720800727003f80800408003f107bf18802a08009c707cbb4806e024fb8009a08317a50000fc81a003ceec00340800f5b064cd4827e08000c50122f082da0220ec000248c93800060808447003a3c807208010212adf4880127d4d6c01540800a67003534804e080260500f42080140837d7d000068803c031940003c08079730025d88034080003d080009d1a8ce14012086e34500005481b20ae008000a1d5f2c0008080b1a900107c800c18fb5c001c1ec3b400fc0695f400481003140086080080f0061f080c408018e5008dd8824c080017b00a830843e734f64003808000a708000b504a21d0004080384b0025748038,
  0x81147f00062c821a2663b8005c2f6570004e080370700056c80225ab97000061153a40050080187d07becc802808007c91fbad481100806da50067fc803053aea40052080289f00be5081080a176000320ad4a4001806491c00780556e400180813b6b0003ec800605a920005254fdbc0084080103900b64c8038080188502140c80420800f1700f80080b808376ed0001508368046640029e08002bd006b1c814c080cb59005d2c80940250bc005a2f94f00078080006d401fa0801414543800160802e39008e74800c22461c0026ba03e8004c05151000900800abd049050800805bea0000a03a23c00c0080a39f0015b48020060f44001c0801db7002a54801a0949d950000208006081bb950005ec80720cb0300034080046917464880b652a164040e08000ef0bab8082080d51b000c008009fd001fb08020bd88700166,
  0x1d48c00820801025009918801e08018b3000abc80b4063624009c5df3cc0098097f34000a02bff800621f6a4400220877b990000308014389be800063406ac003c08001bb03a9e4802abe6ab000341f903800740804325005320801c082b11100073880721c32e40048126bac005003c81402b001be6401ce080038b02f17883fc0e09a0016208019fd01086c801408002ab085e5c80343dd484004a09e58800103aca28000e08c0791000034800608066cd000730803408004d5006318803e12a864002208009594d2608805408041bf05a2a08008080622100bd10807829da60007208000595334348042080263f000a28804e0800841001e44803c0992ec002a348cd0004810df8001b008006bb006760810c080253d0018a8802a0802e9301e96c81640822c3700044c82200729cc00247c0d1c004a080ba7d00731080ba,
  0x80082306717c80427e08b8005681c0f4000c0808837000274801208000a7080010f01a8610076083073d000144801a080022300ef80800a3b3a54001a05a668003c082391700014080120a9f940018082380f00038c806a156b88011a081b0250006cc83000310a400f6080169700bc28801e080010d32f07c8014080a427004c1c80120697f0000c791cf800ae08007450b39e48042080108500975880242d81b0001e38692c004e033508007808001e7009bf880fc0801f3905041081f8206e000006204a54004008005c9237054802608491110001d8800a0830cf10009b4807e080051500b5f88014022db0000c5270d800580830be90000a8802c73d4b0006408099f100289880a2080024b1695fc817a0825e9b000270808c0819b8f001988803015c18803be03fabc00540801da70242648002098a50006408011a1026988801408000ad0800139454dc100a6080045508006c5005c1d002c,
  0x80615b0029c881ce08002930231a4805e080298701ecc0807e0800e090b8ca480902770bc006e1131c80072085fdc002a080183706ac708028057e40003008005c9007fe0800e16b22c00a00801d63005b74800208000290d83808010080003b235320801e080075100c6fc801208007d3417f008032080ac5b00a774802208002ab056ef8801a1b09440084141d2401548bc7ac04261fedc8006608146f50022bc80ea02788800d8080246b000c188014080551b002830801e0805b190030a4803a080166d091b00801a02df34001e080023308003e500f1f100102c39700012028044001a75c8780036080061f00d57c806608020e3001fa080120b83419000004811e02ef80004808190070002d0813403d1c8000608001c100fca4807608001a507bdb080500801ff306cd108012080094313315c804e05c230032208004c1033c84837e080092b0157b08012080eb5b00026480380882440028,
  0x8e5e640290080962f001afc801e028070002eb39fac004a095a20005e754b240002c4306000180a7b30000a1117a4002c0804a8f00059c800c136c9400305f492c008e080082305d570800c13438800aa055994014a0a0fd002920801aff00146482660976c000240803f41003fe88070080810d000fd8800c879480004a21ed7c0016080001d08005cf191f4140a4080106900a0a8800608002c52431648012081d765000388800a0820cff000174803c080e56d000114819ed07b8000808e558000dc08003fb0125e8803c081c687000ff080620804d51000f74802808000530ff234802c088b5e500002c80f00424ac001c082609500030c80960800af300906080300b64c0000eb43b6c039a03cb1001dc08e48230000288120087dd8003c04d180000a08018eb017d6c801e7f8330000e280934004c08389d50001bc8032,
  0x801db300b92881100a320150000088132338e9c014408004b10155d4801608015f70daeb080c63f5ab400022a25a0000418886800c201fd4400343edd440012080026b07783880d40802ddf00aae0803a0367bc00300802ab902718c800c08024d900e6948066084ea1f0001f880e60801e4d014e8480a60801ac9002fd080180800209332d60801208024670d7634805cd1113403f6a0a5e8003408003970255308018140580002c09e26bd000008801053b09800500b5c377000008805e0899bb900002480060821fb3001020809c0805b0f025878819208041f90007d480c0170064005086dbcc001e0800dab428558804208003b33f37ac800a90cbd00026b6801c006a080010f268cb080ba080016f16f74c803e17f6c000161128cc00440babad90000048066240340000a10bc84000808090950017b4803c08009491f9d6c806c03c26c00c6c3704001ea,
  0x99fab100000c82ca0802d43001b788054673bf0006e0a2614007e0333f800480804e1d01664880040308a000680800151037d90802808004070093008092080c7f90002a4804e0800095076040802e07a19c002a53d810000808ab6bb00008080101e3d20001408006550108f880180801ca50260f88024061f400030082f29d000260801008011ab133d4081d008032090031a0808409854800060803c1700114480fa053fe802e202a8ac03120642900044c2838800302bfc780070d7aa98003e0800617030cec80060800137069820800a300000372f3bc80680800be904943c800604e610004e0483440006083367d000418804203ec7400ea080e6e9000f70803c23a958002808d2b8003023776800080800115025738802208049370354548024049c8c002672d1e0002a15fe1402d008006bb1c415c8078d0c474000a,
  0x8074b7000a7c809a08018f5032250800808001c123f500801e01ac84005849d40c00680964fc001c080028700a974804e10395000c0081396f001ef0800e1d2bd4000a08673ff0000c0802c0b3cc8000c04a0b001c0080004708000c1044b5103fcbad908023a081dabb0005f4800e0800f0d035758804205fe94002e0802a89024078805a25b56400240803eff01c944800e294670000a08005ad93b16c800e047ba000960800a3155a9a4802e042dc8000e0805f57005aec803c5561fc003c0803607010ab4800a421cf80138020f5800080815b330005a8809a08000e908001610553ed0008044cb4000c04b8540016104130005a080309507e35480a4088f04700003480160ce8380002095b75300002c802e08005090d3f38800e6c92a40016053820003c57a998001a080090737c10c800c0802987004dfc80820800397064998823a024c5403cc,
  0xaf404002619d8b800ca1cb7bc003808067ab00031c8016089918b0000788020350c1800ac5557b000ea080076111663480de080089b2b5fc082dc080138100103882ee01b444001408055d90006ec801c0801709018d44801811220c00f0da169c002402f88c00084caa8c00485fc29c005408012df1475fc808a023408001c080006d32082080021575dc000c03b224004cbe1c3400020813ad70000b8804e025ea400220fc618000e62b544000c24a57c00124cea90000c08085e100093880a868d358000603a60c004cc3d23c007a201b9000c008027e3014470815a08121a5000384855a1f5ab8003a080013916c194802408042730300e48018080c4eb0004bc80a264bc48000235ae5c00a806b06c00160801d89015618805c05f1a0006c01ab48003008003fd00f0288012,
  0xf8b0c005493213401684fc0c400249e578400040802d9d00063c803008000c70800239013f75008469c1bc003e080018506f7f080540800a1f0910a8808e2889e400da0804aef00065882ca03f71c017a025990006648a3fc003002a74c00580803bff00b8bc8002080032b38d6508096080189b000e24817e0a3f68000c01fbf0000646b0cc00360801ee3001e48804e0a7f6400481beae40036080006508000f11adea100d80803aa5053850802408004c7077ad8803e4c1a14006401fbfc00b00212cc0036080480b00b2888028080968f00b538806202a404067e14e108000c2d79100018ce2dc0006008000e308001a5013c01001c319ff8005a0801a9300a1ac801a230de000700f1e000002089dbc00460800773009e10803208cf92300007c804608011594c8780802a10c7ac001ea157100096b5083c0030,
  0x8074890008a0807e080015b01494c80305d174c000e080078b2313c880060827f310005a48036053dd0000a08001eb0215c480260803167003bb0800c0804a41002b58803008221630005c8804e08009d905fd9480160818445000ff0802c0958e8016202343401e408018a700105c812008004bd967b0c806808002651443f480300826f870004e4800a0802fdb008148800608000f111ed94801a0fcc58002808002090180a88044080076d002a7080840800af106516880121e68d400300804c3303389c80a21ff34001180800b9300183081ce08013eb063f3c8018080585500177c80c0080059901476c80200847e43000374800608038e10722788036080fb93000164804808332d700079c80d80a328c014807e7bc02ca0896ae7000018811a65001c001a08001df1a3ec080720b9f5f500000480460820c71000630803c02fc58006208002f50222ec80ee0801c4f0106f880200813129000178804c19e36000020800eed0cf29c8030,
  0x8007b50122348092080206908170080be03c48c0018065b14004e03dab800c0532f3800b008041bf01e2c8812c021c80005e6141840024100001f42858c801839cbc4001208911b70000788054080065546788080b008001af00e42080702418c0001408037f1024fe8803c08156f50000e080ba0810523000a54803401d6dc006802e33c00c488683c00ae0800851002eb0800603f9e400180829e99000984800e3a63d80036080072701810c8160152514040e08553ab000030806c08004a30043f8802008001c90238d880dc08598ed00006080020817acd0009bc801808002338e166c806608009252ec660800a1be3c4003015e91c0002288db8003478c54002be080a83b0001d4813ec57c4800020790b400900801b83002ca48018080065b00755c808a08324df0000a080045e45c8001a03370c037008011ab18996c81f20255600060,
  0x80518f005324803c08029c00220800683006de0806215b51c002a039838003c081bda90001d080b4086ecdb000038800c189eb0006a1c4e2c0044057f14046c1892dc008a0811543000f18803e08007550073b4800408260b900108c801804aa3c0006080432500cb58802408017f5005a0080680800859019610817a080080f0079dc825808096a1008c0c80d834f3c4002aac7c68005e7c740c004a084d3cb0000888016046014009e05cff000a00800b5115d3b080064b9b34001267b4e000120830df70007bc8030080363b07686c80360807e670043b08012080009704c64480120800ce3098178800c0a41f0002a1bdd6400244041cc0038081fd870002d480220800ef90a1ac0806608414bb00012c80505e649c003a59ece0041c08004ff1218f88016083648d0000548048105eac0026755ae00030063c40000a027aec0084,
  0xa9112401a00806695005224827c038b5400420802d65024a188016087862500008480a80800eef0a0dac804e0801e8f011a6080c2080161b0479e4813e0321e000524fb5f4001402aafc00fa08105a10007e0801e030abc00f2362e400006086f2ef000064801208010f30028108016080c0ef002ea4803c08002b3013fec803013080c00327f97f800344cfa400026196a0c0024081cd410000c4803008024f7020164802e0801b4101a730801408000c701c35881326fd96401fe08047b101e128807c080131906123080cc08004c133e598854e09c5619000014800c047c1400469b9b3800aa10edcc0028096b94001e151e48001e0800abd6e888480666ec8b0002608007450c05ec804608126ad0001f8803008005810048a88062083e1470001fc80163513a8000205b574001c047d9c001e08005b3002850825808036230005a0802004cfa00042,
  0x808b91003f5880d001e9a8010408197cf0001f0811e08033ad002064802a08001fd08c0a0804e080046313944c80028b57400030ce7a6000f020fd80016808036e3068a7082340800167081b4880ac4b09f000242cf628002a4e857400a8085ba4d00003c801e0216d800260831c790001c4825c08004550675e4810208001071dfc40801e080068304cdc4800e08039790322b8801853ebc80036223f9c0058080024b08006f700972d009608003ad0168f0810204d33400ce080ecf30017f0801801daa000480804f1903bbf0803408004e10bd528801e03162c0044080603700035c8070a49d3c015e0825b010000e8825608004d50058d480363b69d0005a1caae4005608000a308000fb036971001202e4ec000c080009d02371c8070080800f00024c801e08009a929b6c88056080044900a09480160800137010860800e01c61c00580dade4004e08001eb03dc988002080458f00df5480a0,
  0x800e5901bcd8820c080089f624740802208038b700c18c80065d7ef00036080712100285c801a68e5b000fa080ae7100023480ae08095cf007980810a1d822c04d401dccc00585deafc000e08000471fc928802a080ed8b001f4c80220800e2f0386a0803601a99400560ca2e80016080f4450003fc80e4226b24007a8d04a000120800bb901811c800a080102b0cc0a8801e0842733000264804a01ea88006c0826d050002808072080045d0053e4803a955248003803f6080028594f18007208002e7011424805c09bc0c0010080019900e934811a080a09d0015a880c8080d50d0010a8804677e53c037a061b380064080016f063ea08186b4d44c0012a5b13000200800841005ad0800c08f66800403e84b8005c03872001da0828efd00009480100800821001b6c808adb1bd8000e1f432c00300802e010017fc803a1212a80038,
  0x948e94015e06140801decc368400c62cef50002c0d6958006a080ef9f000114803ec10c78000ab42454010808016f7005f1c800e10a678001e097ef5700001c800408002770450e48056979198004c080002b080017f0bb501003c0802d1d0b8428804e080b7130006b4805a988728000c081f471001260810e098b63300000c801808000df053b14803e7e7048000a08006072d0c6c804abe6610005e08009fd361d64819408020ed00182c820a02eaf80132081f4c024c067414019208013af0187b880040810b5f002bb08024027ee80008080254f000a8880180a6048002e0800eb900eab480380874cc00960800fa3007e708010080179b000c30800c080db3b0005e8801a081080500149c8022080f47f0007208150c147c00036645a5c002a0800773410700801808025f7003c908024084a00f000108806c08006f7035190802a0295ec0012081237f0004c88030,
  0x81579700169c807e0800301080049d00fbc1001c08dfa8006e2c39b4002403d04c001808032770050d4806005627c002e08c178d000018805010226800600809949000208801c08137e3000600802a4c872c00860807075004b2080b81e549001460f3a5402920397800006107364000c15381c004a0883b6f0000888114080119b0087a0800c067558005865d4980020c166e8002a1383bc01f208624b50000e080ba5663e402ca0805d310009b8800c080ab9d00724080042476680006080259f00b9ac80360237c00056080260b078704802e4b5028004891f098001a08005f304129c81da080075102f5c083cc0803bb701d7f8801c0c0c30000c0366a8003001d7480048080274d058068803009220800261bfa6c001c81855c000c0800f0b1f59b480440aa66c00160858f69000078806e032c6c0034,
  0x80e1590074c48014080032908005d500ce25002e08012df038a90806610dcc400062ada58002a080021d0194c480a40327ac007229c91802520883bf100003486c0080c37f0002e4804801c39c000c080240b0085e480d60806e45003240801a1b0d4c006c045f1c000608033fd0009b8800427cc60003c08002414e4c688032786b0c000a7acbb0003004d2b0003c03f228001208002ab1f6df48006a4263800300284b8000609f81ed00000c802a0803cf7000438804808158ed00112880fc0806f0d00036080180806bbf000db0800208001c183a0f4802a085a9bb000298803060524800160800599374f34811408023c90012b480480800dc701d22c80360800581025488855e084f34f0000cc8108643fa40014080089f697e44802a0805e750003e0801801d1b00024112b98007e08013ff0c19948030080085da4560c804201a3a8002ebc71a4006c081e67f0000e4808c,
  0x21648001649a03a800ac056a60006e074404010c080307102556c82480802b9902b9dc80120229d800240800b651e4730802228c2cc00300800185c93984805a065478009601b60c0108026eec023088e7fc00a808000ad04767480fa08009ef14c088806243eb4400120803bc300c470802808012b5027000801e1f34dc000c06264c00449aa35400960800be1031b08800c0804b31000320804608085db002bd48008080036d86a5d48040080c7070014c48062c88c00003cbd477800340800833008d6080660975fc01bc0800c6d1ec7d4821208005b303dd1881500a2248001c087fb6500006080fc3e386800aa082845900052c806a080007f2a594083c80801b3b071f30800408d2367000018806e081297f0029b48010050ff4000c080089b017304807a080011b00d2e08028a8b7f00098022fa00004080035901a358803e0800125a868448004,
  0x839abb0003348076346c8000a408007e1275278815a0857b6300006c802a080052f301830805c0801525279fb8802a040dcc002e08000c50a02a880720936ccf00000c81e808000c721161c849c0800aab60e214803e0808ac70002e080040d48080048080006504f03880806d4ff8005e0800529002d9c800c3a6014002c3f48bc000c08149d5000244801c083884500042c80200800acf007cc480280804bb300120c802615c0500018080112d001fc08006080856f0026bc80520833c9b0002d0800e0800b2d010d8c80400801e2f15a17c808608024d900dca881aa327f7c0034080041909ea0c803e040c10000a068b7400260865359000050812a08097390015848158080854b013e14800608003cb00af408004d1aa6800301c4238002a080fc9b00306c801ad293100070080332f0011d080180801fe1091a4080360803ab7005db480a26b931000800361d0000405a288000c080078d00d7108078,
  0x83bea900031480060238e80172b8b38403500800c9d24887c80dc03ddac0074278ccc010e0804b0b0003b8816c0810be50002a0800e26227c00287ca6ac003e0a3b28005a080031371e114804208000a704970080400805a9d001f80800636171c00182e5c3c0026035ab8001e0801c9918eecc80700800955145314809c01e6cc000e0802f4b031388800a0800dff146ebc806258b7d000ee06e67c03027bb0b0014e14f004007808010253f7fbc804408253b5000874803408035b7000a448032080947b0001d0805e4a028c00202f2934002a2df86000521837a4031e08002a50180c0806c08000a7061d2880020a6f64003c19153c000a1f76b80002026ca40036082ca950000f8802a0802b8d001e64801e52e298004808000a3018e6880245816800054cf6ce800dc082b7e700012080802445a0005a,
  0x13d9c800300801b650ba6f8801ca35360009631c0440002080148d009790803a08005fb2ca264802a0800c9d0161e8806e4bba04000a4bc37800140802f5108be70802a08023510e56048052080d62d0001988036023544002403f51c00ae174018002c0b69500064187c38012e0ec87c003004b4b4006a19f5d8007e0397bc00ea0800e5700844886080802d4900884880120801369008c3c80301f4644006a080094f5635e08078080481300891080140e055800060817e390009c4801608000e3014fd0802408009778c80c8804808000250800053760279001e080129700425480480802eb1012c54816408024fb01b61480040810ab900039c802a0807685002d488014446c6000300801b41043b80802888395000c6080069d183fe480622838a00016080025701557c800e08001c1021fb88078067588004c080097100a7d080de485604015c080139f009ccc802c,
  0x1b9a8000e0bc1ac00460818f6100015080062c8284000e0800c7701aca88052080036d186d2c809c0de8dc001408062a500391c803c08e1f890000648054080061f0209b4803c0805b870002ec803c01e8ec013c08779690000b48350a23704009c02a3d40150080002f087ba480286b02ec002a04de8000780803821078510800c281aa800085be338001687c39c007e1cdf400020216d00007e08006a10a88e481ce08184f9000898807807d488002854ed18002c023db00028135a80000814d6d0001079f650003c080038f13f1e8803c08132050013208054082a5e700064880140815e1b000130801c5a16f8014003b2b80022080024101952480261b90e801a20800eb9004efc8144bcfd240332048578005204dbbc00b0080ef45002f6c81060801fb5183d088218073418005a080033d12062c8036,
  0x80052900b2e8800a55aeec0030081724500018c809206a480001008000fb0178e0819a0800d870339dc80280800ce5013614805a080164503b80880180b8668008a0800fa3043dc4806e080065501d1988204080003b0784008430028e60000c080004308002c5037e19001e080663100027c800208010e7003ab8803c08041e701bb9080040800c111859b8800c08003011a71b0803e080a7230033448042080ec69003170800a035bbc0038082270b0004f4801c1cc3a40026089a2410000c8816608001c1084dec801e784860003c318978006008243e90002e88008477a18019608153b900171c8038036ee4002408022630568c480120804dcf03fdf08082047ebc00de01dd3002fa0800ae71701b481920928c8024828e00800040805da90070e0802020f960004e05b394001e06a7d800300812dbb0002f8807c0bab7000cc080068515bf28806608291550007bc802013b544006a,
  0x8231bf00022880440805f650019a0809a08012310e5a7c824e0269b00136080009d58791c804a08034f10828b0805ac42104005e08000d308004e10424e1003c0fd668001203ad0401260800bf532ad08829a08018f516803c82280836cad000504803c0800a4903fdbc803808260c0016080040f148b60802a0a21ca100000c800605bbc0005608036ad00d04c801e0802e570164c8801008000c7027d0880180801b47047058800e105e74002a080a0db00692880909079d8008a50cb940012094fc0002a0c3a9c00480bbdc9b00000480068b0f10022608005d5003da480800804e1d031384805a73cb100046080183b001e6c8002026fc0017a7cdadc05b008000590aaf1c8012982428003c0499b0001a082af77000694801008005a7024264803208014a1175798801208002ef053a64801e0c59f8008a068bb4005e2bbd9800d20c432c00300801279004fd48026,
  0x80298701f75c802a0b9fb0002408009a3018208808803811801082beee8002408003e502f8808038cc9f7002d00804b8500131081560be234000a080097729b7d0800222aad40040299e44005ad17cd8000c5249a000020803c8900e0b48066080856d00461081da0476cc00840802f0b00f334813e16662800220808d910004a480060286f8001a080146f0029fc804007c98c004208071fb018270802404a71800120a79dc00240dfa7c002c1300e40046080028710819882de0df04c01840855a1500012c806647f4180042081156300450c803c0260f400f20287f8001c027390001e5efddc00aa080169300310080d608031db01536c80080803847002e5480460800067080011b178ab900485b7ce800386774b8000608013eb00424c803601bec0001808019cf04d690810202fa4400120801f1b0042888040,
  0x8d82c00006942eec007036a55400060463680036080087101af1c80023e400800300803d03016ce881cc08001370824a0804808005bf0275708086ad38340040d16544006008032b701865480480810ae900012c8084082a02f000174800807dec4016c08000a71194548032025ae0005e5dc26400b008149a500011c804e081e089000b78801607743c008c63ef2c00b20895b7f0000c0807a037f6c02343010f403a80991ac500001c80042d2d5400060803761001b008018308670002014aaf0001698975400ce080174100225880d212bd4c00b808380fb000114803c11a084000c080305900162c8092284600005a2fe0f4001669a1a00006cd4904000208012c100fcd0801c01a118003edc922c0334080013d08008c300f99d00d2433b9000020800e8f082d24802e1035f000780800b230cb100803e,
  0x8ef5fc00840806607007b84802c080060714557c800402c634007e10b70800ae080102501ddfc80c0080094f79ca3482102dcc0c03ba08001cd00cb58838a2b9344001a4eb1e00012082bc750008e4803a08003550ae768801467fca0001e9888d400306cd27c001e7280180018080149f0177e880600801af31d3e4880100800d690a1688803c08223c3000240800808001d303409080280800a6f0065a080920800e1d00be4c800a5aa6f800020868e5d0000dc8018080092b1d871480061e5c08008408158c5001060803c08003f1667ca880d205f06c0006080efad006c0880345a5910000208025ab0010b480063c4dc0002e080a40f004a7c80d208008a500f6c080920a920401e4080690d0099e4805408016bd010ac4800e228970012a080041b0058d4800c08029830148ec80385a294400720800b9b0ccf50812c01af4801fc080024b14820080982c32f00048,
  0x79235c00b2036828001403e840000a0800829002844802a08012b3003888808001fcb8002885b888002408007db00fcc0802c05d2f800ac080065b01fa708012a7c70c0122aa612800127f70740030054d6400ae084cbef00041880de0808a35009784832e0800053080010f0aac7100381c72400046080e8750072cc802619f1780012080f2ff001964802a01f0f00016db761400087ed2940016080033b00a8a8803c08038b7041fd08068080cabb001640809008003e5022820848076e0a0006a081ef8b00198c802046eb6c000a024048005c080086902a740805e0804739022a94800c080287501a25c80801faaec0016080014b11a6c080300397200020115120008244102400620801bbf002638805e08bf14001a080023902cca8802208023f907eda4804e04a808003e049dfc001c0801639002e2c80020aa770006a,
  0x8050030190f48052080023318724881880bcfd800ee080060700be14819456c7d4002811568c000e08006550080d8803c08007f700388080cc685348013c3c30900104080bb61000ea8805e0845c40296228c80000a080100f002ed4804204594800181236480008937058001608012af0fa5cc8108080016701509c804a4a3d080030785de8002a2910340006082041100045880dc0800463421b60805a08020fb00080481da08012313b2d58803208001334a0144802a0dedc000a08d2100005624593c0028083358f00012c812629a25800380800a9300a028800a0800c91001be480989260d400a84b7ea402b605f298011c080362300067080180962c25000020801c0800c2f0034f8802601ffe4004008193c00da08009fd993248802208005c9024ad480260819961001cb880ee082dabd00047482fc08009ef0475c480040801c450009fc8038,
  0x83d95d000164850456e5ac00520800065080015b2423b90044080075508b96080d608101330015fc80305effec000813348400823b6c40006e0801cf3008d94803c0800a31003cf48004080089f03c5c48026080eb81004268800c081c40f000080803008975110000a080660817e330000c4801074fc64000c6be734002a08009ad027d38802034b418004e1a0674004c1da834004808003b9080061f005515006e08001e7172118800a22ff74000c0800a85002acc803008428a500021c8080035cec00702086a400660801c2b06b9d080d40801bd7008338827c080017f00d070800c08171530001a8800a0800dc70c3504809c081c79f0000fc804802ff1c02c69078b0023e3ec46c00800801b4f0ec5dc801c0800b6f18b49c803005e194002405fd5400420800ac1006bd0802a080682d010fec801e28b1e0009e0800b2d006d9c80160491580026080160700cf94802a01f8f8007e,
  0x1ff54005a0804e350006b88004082d85300012080680804f7b00365080ba0804df900030480600800841d5c1cc80280807db70124448032262f28001608005c900333c800c1a07b4004202652000305bb840000c08005db004c68800c0bfb5000c00801b6b06297080422e386c003c08028f7001a7c802a06714004bc08000c140615883e4167880003601d004004e0802141002a78808c087efc10000208030080009d080017b041501001607a6dc001a08017092250a0801008001bb00b880806e080476f0026cc803c080065b054fa4801208002510065f8801c08005cf002fd0801e080006d03ca8c808408013270c2124803282cfe8001c036330004a080024183eea4801c0801b590025d48020080102b31ac44806026ef6c00120fd300003607ed3c004c08131e7001efc804a0810ed90008d8803c0803e0f0005b08048144da0003c0801bf7001078800406daa001e0080017500b5208146,
  0x8042190240a0804208015d7116c8c806408043af0005dc802c0a764400ae0801c2d174d60814a1c621c001811268401fc083c8050001a4808a0800b99001cb0803c0800641008ec88002080940900d21480720629b0013c08008db0f16088314837370016c448d58001e080391d00a5cc805c08077c0006dcb2980058080644f00568880b0080b9a700029880a008003f1051708815008000df01f7e8805ac8c3640044080014b080017b032f2d00060358c0001212a68400ba080016702be68803c07f130006408017b901ff98807a0800de700e1648040b155a40014046874001c2ebbf400206fe3bc00220808ce90005d08056152ac4035a08005810319d083c608864ef00004480100805afb0258fc8012081af0300066080b608006ad0f5c54800a5bf6200006a300d4001e2e768800260820c1b000694804608000c51e63c080140803be101112880a2080174103d504803c,
  0xd2d0c8006c049ef0005a28cf7400307a4c84007a08007ed0260c880600800aab001e8880240801997000b00801208242ef00007c867e4f1b60001c0800ae5145ff8805008002f50250d8801008079390022088002157b74005a0802f4d04001080460803f3b000384808aca671000480a1400003008002e301026080140801ca30009f8801008003010800397015f79003c08028df000de0800e0800107030904800c08003b90105f4803408002a1087a4480da08006ad0039d080280809a9d0003c080721265dc00860802753016bb0817808004c7803ca085041ec9a80168081e359000cd8805c0886d0000a0851ddb0000b4804a0800139080019101514900120806c350012ec804206808000c0080004308001a525f301000a03456c0044218654001e08095bd0001d880280801c55005358808c080a2d70028408034027b28005c080107b00386080160803229028404801e167568003608007f70074ac8024080024108002f9047c950032,
  0x80d0ab0065108020080014b019070804208003a900f8d4c02a244ee8003408046c903087080061d5b3c003cae540c00d2039fa800c208005d1003c048210168004016e080096b4b7ca88598085a33d00007880300804e37000d68802c08008cb1698a0803408026800060800f9504007480361265400012641ebc000805d5fc0012ce09480024080015101e3a080640748f8004e4dd51c0030024414008a06241800383c128800c40393f0007a0f991c00fc032b4c01fe07038801c804ba78003c0800517185ce080a0081b0e5000960800e080661d0015ac83b4080013d08001eb0c18ed00fc35684c00221cfe600024055c9800d801bfa8005a0800b5d00b52c801408001c15f251c800408001a30111cc8006171fd8006602c37c0060080fd6f000c24800e0803335014510801c084f41d0003488012a21b0c0006,
  0x8001f30800257008131000808159ad0026c080120802fdb00293c80600808d85001afc801240983800a6082cf7500024c8066080022d05e1a083fe06329c02d00c653b5000004817a08017770983f0805e03b1e400504fd4ac006408102df0002dc801a080689f000898802808000c7294258801208091f10001d480180555fc003006d8e400123958b00072080a6ff0001bc807408010e700aaa4801610e438001408985c3000050801202b56400420dacd8001808002d7047438807005cf58000808004691278c8800408005f30b4ea080a20a5ffc006c02244c00800800a31004a9c81a8096c9c00b423102400ae83949002640261d8003e0801c5503b944817e0800d3d009cf080b49433c8001404f2a00018080010f023d108052b5aacc003e0805c0500653080300801ead01469080040802bf3006eb8804258b7a4002c08009490b25448054080164f19043c809a,
  0x80d99f0004a4804a0802cad0bfbd880fc0851cf100004082da087820f00008480080802717008234801208001a50800233019bb900460837bcb0000b480c6080666101074080b0021d6002d60d78fc012c088106b0000dc8046082f7cb0000f0800ca1c20800060801d530013148060080033d6f8f1c8042080acab004b78803e5d701c000608bce5700002080520801369000bf4808608129e50003b08018063f80001854f3500076a788fc00780800ffd1ccbcc80122f36d000182beba0007808005934531508110083332b0000b083162fa924001e03f4c8005058a6a8007e08012bf04ec8c812a06f6d8036008199f30005e8805673a0fc0018120c7400060e6770000a08001672a1be4800e12b4e0001c0800bf56b1d68801e0800281042aa480120806053000288806e129e1400180805f330112348058081b1f300012c806e087929b000050800c0807957009958801c4fb9600048,
  0x11aa3c001c3034bc009c08009f500270c802a083e81300034880482221c80042080094d01b9e4807e08003cb0479e8801a0802dc7001004801c031ddc0002080004f0313a8805413c87000be06c3e400320e1490001c0801d6307f99880200dc1d8001026e788000c032040004808175f30002708036080009d08001d30712a5013a080009d058790826e01bbdc0008d70354012a080002b0ca35080480801e95032d00807808001510a533080740c3e7802dc15f13001c20a7b34004e0807a9b0148908010080127d001d7080260803d3f03fae480101067ac00660800aab1581788026080df4b003af480100806ccb011bec804e04c470002a01aeec0080a32ebc001c3c1c5c002008046430006d4800a08001c90e68b08048cd0980000608001b10fc06c806c080076d08008210026f5001808017f30076ec80ec080817d0011848010083299900023480060800f4d575148804e,
  0x7869800f03fbbb800041ba4700018080006d080033d08b80100de08008db6f87fc80501c96640058109fa40006080008b022788809c08009eb01a19081f28d8214034408057d30002cc80e8125304000208004c10038f08016080220302c52c800e0815a4b0029488034255e4000fe23d2bc000a08009d9129b10801a6ed6ec000c080016700a3948012080003b0422c080480800f0b007e1080e408dcec7000028816608880610000fc804a088718005208036cd001f74808608002c508004490096590082080024b813f2480840817c8f001c5c8018082e3f900006c80b42d89f40044080281b0a98ac80a204fc4800183fb7c800160800d3d01ae1480480cdf2c00aaa8fa7800a60e3e44019a086609500005880b408001eb0a0ac08234690e18017a080036d00b39c814a080067f008cf081120800bc30025ec804e08000890800115427dd1004408003b904166880ac0f3a50000c080010d018fa8806e,
  0x8001395af1808006081cafb0000b4801e080cca700025880720800af14d303482180c155c014408004cd003524800408006c5002d24802402867400081400ec00064983d0009a092ab1900000c806208043f904b1b880041831b0001e0803bb7005b14800e087b7800340815df70000f0800c08005d5060858802a305c4c0024080010114b11c812e032060001c0800e710027d8802a183e3401560803ba500fcd881d403378001700524e0002808016f9007710802c08052c900a7c88058080335f03d398800c75eaf0007e080008908006550340bd004404a7dc001008001f30c492c80540367bc01400801d7b00df0480902a8af4003a080026900951080180804dd700c5a0802c4a3228000c01adb000462a806400189b933400ba0800061080006518c901020008000df0800419019701005abbf6f4006c3f3dc4002a080035fcff160802e0e4e7c00325136200024,
  0x81ab4b00062480180f76bc002a5e8198004ec37b54003602ebc0000c09353a1000018800608003f5130fec80aa1c7a2800d208135e500240480280803b53024c848072155b500038080463d003e8081200e7dc0004c08006d905b9f8800602879400480e508c00060820f2300060080b0052de0001008002d73ce880806e128c0c01540d7e74002a08002bd1953d8801e0dc4340026a3fa20021605063c01a20802eeb000bd0803c080062b376d288024289e900038082e11d00008080ee0f1044011a08000590a5f30804a0800d0f0339c4800a1a17f800380803eb90380a88010aa7dc8000c23eb600030044ac0003e231a3400101849a400a408624970000f480c4155b2c0014080eae5001064801e07d750002a080101f06735482760800f4f0081b0826408008f5042598801e1e2e4c00120802ea5000b688004,
  0x571f80006b6376c003e080c3ef000d30804808021f507d240802408123eb003b38802808001cf02bcc8800802f638002a1f14a400220bcd00003206edec00cc11707c009a08007270093f080300805e730011d080360800ed1041b4480620205c002f80686d00002074384002806f024000e0b822000460800c0b01a10c8180080062f03fabc84ac08008c300fe3c808208041cb0038e88018029e9800300800ae701dda8803e0800cc70019e4800a871ae80044080144d0214d0800a0809ba1001554807a0c6ec8007008022a30084d88074080032908228080220809de7000264800608005f30c9db0800208049d300d13c803a1360c8004a081022300029c80901be59c01b4080e1ef0003cc80081bf6c40102030a480462080aa390001dc822825e08c00ea080d1d5001be080280800bc3022b30801a12f7840006047d100016186354000c,
  0x777f80022081c8610000cc8020b576cc002e08012af05e6c8802608020b10455a4800646e340005a05bbdc00100800aa9d7490c800c01f9bc000808529eb0001cc804e08231d30006f8805a08004b1003164802e85069800081aad7800a20801115353dbc83b4080e52500331482e2080e1830011f8817a093b77500002c80160805f7b0019c880080b4e78006601f874001cdbfbf400e00802a8301cd44801608002ef007cf880120800a9f0c77ac800208148a30000d0802e080077907e3248032020210008a021a7c001e194cc000280804b31015ff0805a062ff40054080706300f18c804202c0d000840800cc7094278808a115eb4003608894e9000048804e7e4f8c0048047e44000c0801a892273dc803c08000e901563c818e0849b490000b0800a84c0fc001208001a50800407024d3900960842fb500003c815c0af1dc03f208fd9f100001080be0802831000eac816e,
  0x80024b0114fc801808107cb0000fc800601cbc0000e2fec1c004208003550066a080340801c2b002f5880200b25c8001cbacfc00036020ab400600804801003b4c803628531800300f4908000c08002690153f0807e08008330894cc80ae080033b01ad188090249918002c081857b000c20819c8026c80054023580016875b8500176287b0401fe029218008e089281b000114801a04bd48005213c014001a08000e32001a080f408044ab000be8801e083a1350001d480080508fc000a08002ab0a84f8800808011050029d88034080001f0754e0803008000e52bc980805408001d30772c881a40800a9704ac70801407a0d80006084214b0000d4805472bf24004e080d855000d48821c080049d026f20801c0814243003a38803c025890009c080029301819883ba0803c0d001c8c8264080028709450c801e06798000320800ce300583480040800527009174800e,
  0x800305a5724480420b6cd801ec08031db0014b0810c22ed6800c60acc65900000c80380c68d400a608000654b4a1083560800f670144bc808808004ff00459c817c080038f05c24c80040800b9b02bb6c80a814235c000808301910004248072080134f00c4108010110c10007a1919d4000608000b31785b0805e080ba2b002e74802a08002e3447420807808002cf08005b300ca5100080800095019a60802808004bd07a130804821cc0000540801fd3013cf8806e080118300301c811811d86400860801aff0c334082580fa9f001f2c6274403ba06d1d8001c14430000300c8460009008039dd0289808006292a34003638a138001e080199700a674804a08051e30004b880289fac3800060217ec005a08006a102c748801a08022a3006644807209fb101000010802e4697f40018bbbe0400240801d7b0806c480120800dfd157c0880ba57183c0044080089b073d3c8010,
  0x80871700eee480368efd0800460800df306027c800e356590003a08002a500855c808c080368f00d4448016080025f080037302e789002608269f900033480580804d59011934815e083f80f0000e0809c05a33802400809a1b002558803428f440009c35d13800244ba2c0000655a67c001e47efc8004808005ada87b7880063f345c00140805293002374805202cf10001808006df006c608008314810004608090fd003984803c027ad403f03eb5fc00e0da9b4c003a0476b800320808ddf0081bc8012081387f000550802a01e734001e080079d58c420804cddd6d8009608033470395c480d20800a6756e0f880ce0803d79001c6c80e201f8d80144080010103b4f0809208083e900044c803402d45c00380805d13000634800a04374000380804a4101ad70804c11a91800620801db309537480421560b000360803e2900056c807c0800c5b507da48020,
  0x801fa503e364809802dfbc006c7e025c008a0800eb7020a68808811323800ea0f695401ce080ce99000ca8808009fa1800fc08043bd0014f0848a1d9db401820298280078080c6b9000a88800404f86000120800a6100b61c8036082522f00009080080822db30002c0806608005a7c1497480580829c9b0002f48012080095f043260800806ee30002206279c000c080059f2f47bc803202b09000ba08053150017848004026d9c000608013af0164b8800203e074002e01ea08004208000ad01bc3c8054026a24001e080b1f1000a8081940801c2d09dfd881f6080decd001ee4805a08010c90901388086025c0c00160801cc901608080546c78a800060802f110005dc808008033350006d480360801ef7014ae080ac08000a718475880121247dc001408005db004994802e0802b69002220802a080024b0384b48062097558037224b4f401303d152c0050,
  0x80ef630006e085d0185f00004608002570101ac8078062e14004a0800c9d0103708070037890001408070ff001d6880060800cfb0128cc801c09af8c00928b6480004208d1da100008c801202e64800be07893c002c0fce8c0028080315d01104c800cbe617c0080080059300cd2480160801c13004e908026080759700056c805208000c101c380803016a0a000320800517916744803c0815787000c048076028a280054080042d003b708558080a22f000c0082c6a9537c00580800d4f0ca65c8008080050304f15c804808002510066bc80529f048000140802f570006888120080116300359880a80800649d64a58800a03aecc00483f88ec0012080003b07b0008020dbb140000408005510b36e88038080028108004a3016829007603a3d40050021ddc00164000003689750803c0897e6d0000788002085d25300005c80a81556e400220f31800036d7bfec0048,
  0x80240b00af508030080094d005df0802a4c3a4c0026117770000c2159a8000c04f3a000a20801f85001304805a121c4800be080d4630013148012080179b1888f8806c3e2290004a143404005808064c700ba3c803202883800c61fed0c0018080548f0006c48006080a10b001cc0801e0802fe7032b7c8118093864000e0aded800d80800355050d988094080002f05f220804208001f327938480740800a57019384860c0800871220e7c800448c054004407907c00acca01f400060800e2f00472880560811629000944805a5f9c080006080a4230003ac803c10f14400840800bcb00ff94804c026274002a6b33700020080004f13be50804691ee94006c0832f2f000384809002904c0132080013d481908802c0e503000240a665800700801bd70052388014185a4000700800b7b0039608018080191507569080480320a00140,
  0x800419009a8480181883fc001001aea4003e374768001c33eb20002c934df800281e1578000208a46cf0000448046080075100220881020856deb00011483d20801d99088e00802c0db9880054080b5d5000b008042230bb4000a080111500ad8880560800fbb001b1c80640800fe900e0c480720800511006b10801a080346900094c803003986c00520b67d800020800137033c04800c08027c1000cdc8054035ccc007281ea1000127be6d4001808002f9006994806c08003550080e480160d6488001e0800f950594cc810a080d34b005758803c095a10007008001bb009930801a08038e304226c80280800bdd04c32c800250516800280a0b1800080806e03000308803c08018e50079f08018080615b008da080580802a97000a508144080043f0d50a880f00800a31c077e8813a5a829400224bd95003e408043af02ac78826c594ad000280800a1f84bbe08048,
  0x80564b01709c800c080144507b29c8006080015107625080ee08015b524f0fc8036080026b0325088038100648001e0800ae7029abc800a08035ef0039488096080398b001f5c805a080783d00a3f880323eea6c009001c454002e08068030230b8808c449d10023a3d5e2401f8085b57900011c80b2080017f01f9c8803202a5e4004091c2b40006080cac3001ba8800c08008dd004da08024081395d002dd8808c08017f31f5200809c080338300dd98812c08058f90022708154081d7550000d8801e08009d9004a3480360856c590000608020080040f0fe920800a06d77c005c08468c00169ef8f8008c63c0d000e20800161080038f03d02d00440806aa30002ec8028080230300b12480a208027350011d08050080042d01c0708028080112735ac00805c08039250011688028089488900001881b80fa558001c0f89d003780800a750083a08218acab30003c0800cf7130c7880060805d650004c4804e091bb00096,
  0x80244d002d9c816207fea8003e08004c710b13482382e4784001e0808b1300baf0803208059db007834801002150400240805f35000294802c085a77300002c801211cba8002a08007d306659c803c0800cf1692614804c080007f02709c811a3e1a5001020801069005154839c870dec0050080109d04e814804209e6b0002808036cd0025808078081bc710002d0800e5a871c005a08026d504414080ae0801ad703f4dc804008253db0009b480aa2d5bd0000c08052c30036c8801003964800720800e8f14daec801e0803c53042a3881ac0abee0000a13ed44007a0800907065ae8807e080020bb9434480181059f400d004b27c015608005db031da0808c0846ee500014880240a0a0000c0080030100bc8082a6082c9fb000adc8270080043f026ce48018081babd0008bc8004c7fcd40030080240500524480b408003e5024dec804e30841800840761100030b433f0000e,
  0x81a4f1001a68800a0802c9f0008ac80b40232bc00840800dd32e7364810408032ed05bd3c802e0b4990004208097b1003d5c800e0a3c30009609f5d400100802159002334814a08002f50722708030080314301989080120800c730158c480a40bf2b8d00000480be080a22900319882344b7740007408062ad00081880720876a6900003480664eb4e8006c5cf8100064080025f00aa5882be08001d356520c80360805d130004e080140825a290002988004470370002c7fb608000c080074f03218080720802777001834805407e544003408013d5029b8c807208023a7000738804a08002bd04861c80960a10a80148080002b08000e572f1c9404e0805d4100135c80360801949253e908008080010f012ac080520cfb0400da5c11d800d6080134f00ac14819e080045d00b700802c08120790008d88048089a2800b40813f2b0001f080720804025002bdc815a080084100c0d880e00a7c08001002b968001e,
  0x801145241ad8805a5262c400705b6cec002608d63800100922629000048801e17b44c005a18f978002c08046b101b0b0817201dbec002a08006475401c8808632f314005401d6a40282080032b01432080040426d8003c08006a300336080300800101220c80815c55ba68005a17e0bc00180528fc026619353800a202399c008e03337800060801835000c3c809c17634c0012080074b45dbf080320812ed7001fac800c07ad440022053370004885c5000068080238f001390805a085d1cd000044807c089531d000054800c08005150a31c4802c080a0d9000364803025a254007008007ed1be19c804e2e16b80030080274d000ac88356267fec0378080107300389c80b43a11a40016046728002c08005ab00be70804008025010035d0800c0800871007338802403b0100012084f9450000cc803e0807dad007fd0803c,
  0x8e7a1f000034819804d68405220800aed049f5882fe4b2c4c00122c8e78001408006d900a5b08010045450001a080189d013e5c808a08e4325000038802ed3f52400800200ec004204a8280004083d6e5000480801212d3ec00080848f2f00004c80280805db9000a5c800c08020690060cc8018080004307af64802607e6e800160807c49002a5480120865a4d0000d8800c644a000036468ef4002c326f0c006a080b629007db882340800377005400822208f0337000054806e04b4a0014e08003a11448f4816828ce3c01025cda50004a1e2b6400241f03c4004057f894007e07a508002c080042d1dc3c0800a6f55d4003808008690349f4800c52f034002a08006d326c5908184080f175000af8809e0802135101224803601ba600094431298000c02d420001e01b09c00260f2768001e0801079001eec8042,
  0x73ac4001808006c5017ba4801e08468530001b0800c2dc558004a0c854c000a0801a69005d30800e67c0f40054821dd4006420b5540020080144d00b62c801808023330072a480482ad9240072b67980000664993400840801ec700cfdc80300a99ac01bc0c99d40004296c64003c080006b080058f03a6d5004808011a1227d9c80c8080059306adec8034080025700f2ac826cb4c1cc03ea01a3200012200654004c01b93c00062e8a080012055824003204f6100010080026501041080500810cb70004f080220801229001d64805a159408004e0800c412963dc801e08000251d01008096080074b1acd54803608000ad35a2b880140800a81002a40804008000670342c080380800b29005390807608006ad00f6fc80087b226c0012c232f000b406ced800280804a7d007ea880720821a8d00009c807e52dda8003c04cda0004a,
  0x8004cf08005e700523d00420555d0000603d9dc00040db7bc00361656900048080e219005280805001e0a0001e080006504d13480120203800028050b50007808073210051c0802436aff8002c08106c9000260801608008dd08fa8480aa2f53a0001e0926bc00cc08e75c0286080002f04d1c0802008369b300020081560800e6b27864482fe0803b5f0018d880b402661000e6081a27300017c80780281cc00160803847004ae8803eaf06fc002875d284001e08026cb08f40080440a97a8003c080309506c500802a080059900c694804eb205100052c00984001210ffc8005002d35800122aee3c003a6cccf0008616d494004c080238f0511a48036080036d034200806c0804cf3006a68802a2cf2bc004ec057d803c20803e410003bc80a203b27004f6080609d00096c808aa75ef000060800515080078b0048b50024,
  0xc300c002a0800c117865b880680818ebf001328801e0274e4002441583400280bd5c4003c0d8aa40014081059d001d24805431f0dc0022451e4800b408008bd0d0440803208082b5009a0c8060bae284003a034fc8008c1fb7d000289741c000740804223005728874408007611fa410807008008691a4e10803003e55000240800ceb47a4088018ced2e80060713628001208069710002c480120801159318b7080bc2e60e8004808005cb031268802a0800aed03add480a02355cc000608127390003d88002123a7c003a08048f700a29080a408007e1032eb88070399f78001a080307100206c801813cc9400400841639000054800c080002f08001b116a2ed004e081212b0019b0804a080f11b00056c8444677174030c0ef0d4012a0804ac5004c98801e03d1c40030023ab4001852917c0060085b7f300003c801e08000131dfe208026,
  0x80044f00d7688004028800004208055f3000aa48044250aec001e0800347019178802a0800959010b7c805ebff6280014027c80004012ff00001a0800269970354809608419ef0003e081000a67a0002408000bf0b3cb8803e313e4401144cce340192080cd250007d08352080233500614482dea3261000180805455005b008046080399104c05c802a0812e87002760800c080016f015078805c080188f0242b080120828b8f000e6c804e035110001c0963fc100001880148e5830003c051718000c08004fd0224208004080c0ef0030a8801e0c8de4001e0683a00018cca05000660bf25c00300de2040222080035b00a08085f408025930e98f880144cd630006010e590004c080098f1e4a88804408031f7000bf0804608086870006fc8002153b00001229c284001e0800527065420801e080063dd52c8c804208068d70061a080060579040094,
  0x8f60ad000058824017fcc800b40803af3003ca080960801aab00871480222cd0f000267dcb1c0052110ac0003003d56000a20800ad9a49394806c7d4e4c00027edfc0003a08047290012b48006082b5830000c0803c315378002a080008312b7cc807808037f1000474805a8a9030001205c0f4003616fec0001e0802a97058dc4806c08001af121ca48050080010742a6e48016080040709d020801208005b311e20c803008001b70b1aa48002468e080004080adcb001170801e0312e40006080047f005e38803c080315d007cb080e008041f3000770802280598c003808005090550c48004582e64009208019930039b0802e0800dd579730480540800e7d0065c4803608001c90ee500806008014991ffec080324e0e140010032064004a2603480028086b66f0000a8801808003c700cd0881380824dcf00106880d2080fee90004ec83d40434cc003a04f6080038,
  0x8010c900139c80be080027735f4a88018080808005008c36800120802443073dcc800608049df00bb48800a071eec000e082815700014880420800e090a0c84800c084564300035c87d808001750190bc819a0812e05001ac88004027b700008363d000054606ad80054081ff9d000470800a080003d1081ec80480b886c000808024f50015d4804808011ef06a84c801620394000b0080194900c6a0800446a358000c080010708002a501f74100740802f6f0007588046a1e104007a080112d002d0880ac080025100cf0080601a34c0007a151f9c00de0b3950010c100000d080008b29410940560b9b3c0034089f1c005a0800a673a3d10807a3fafc400b408268330007cc83be0808dd30028c880fc080015d6959a0808c01ebc8004209ae1c01860800239007b08801606147c007803ac1400120800d1f022f68800610779c000608003a90187e080180800551062e508014,
  0x8004e1d6ca8c8048083212f0000ec808a080245f0053a880240800c310ed29080405a9f90000c085faf1000288801a0e0ccc00464f1208000e088b2c009008002bd11b844801e0234e00004283068003208077810017cc803a259e00003003b5e0007e080f971000bc4805a080279d000b7080080823a0002808b9e7f00003080d8080056508006830064e1025e085993b0002ac800608136c70026e8869876e688000617278c004e0840f2b0005c080240800d2b301c48800c0816a000280803ab7023cd080020802db30006ec802a081dfc3001778804e0b7b84002a13d948005805e248005008308110002c880062a9e74003601dc800016109e84006c08021b300de248006044cd0000c08959d70000788158992048000408001bb0544e08060080022d03b3a0800608bfbb100003c803c080092b01593c80083876d4001e2186500028c249c0003e,
  0x96eabc002e08003472fdb40802c080062f00bf7880180802b3f009f0880b409a3ba9000010812c5d95d8027c467b00004e08073930006c4805207b240001818fc30000c01d80800180800161097ed8801808005bf388a58814c080089b020a8082ca4382cc01c80800fe9064b048040080204d11346c800e080015101ef40803c7dd658002208005b30e2a6480500ae944002e080266f01453880180800d850013c88042739e24000c0811395002274802a043a28000c05e530007202c70c010e409950000c0802cb70047b88282082326d00039c800614ddc8005a080fdb7001dac801e0800067080006d0f46990014027730000a09c1b1b00000c808c0b98251000004803c09aea400461ab3e00032080049d00b6fc8010080250100b85c810408008cb005c2c80043e27c404820806c29000778800693f3440004472cbc001a192b80001e0800ac10047fc8054,
  0xf0c64001e02aa88002808017a500dc38803c0803a2b03f6908026059f9c002a08003c701f7f0804808006b9006ce0806a0806317000744803e0797500016084e3c10003e4801802e70400860ae56800480f0f68006008610cd0000c881ae0806c9100425480620244d8008808391c10002b880080800455008ee8801011d558006654720c00180800bcb00159c80866d7390003401e528000208024d900c13c8178072ef4007e083e281000048841a18f0b4009c082762b0000b4805c429a4c002a080022300a660801c08e52290000488014967100006c2f04b80012080040f1b51a4800c080044507a1d4808224ee3801d6d1dea401b008007090ae65c806a08ae0df000048803c0800955003a50801808001c900daa080a2080c8b7002afc801408034f102a2b4803060c6ac002a0802735004040802e080020b01cb9c80200800dbd0344e480580777cc002c,
  0xaac79004ca080d0a3002c8481720343f80038081805300104880600802d49000a28802a29012c000a08032c90843c0801a0800c25001eac8046080002f08002dd04da01001e08023c50014048038080003b080015103df0d002e040d5800ea0801b6b1f58f4807e08021f10bc778802c08009ef2ab9508046367d34001e0802a1d0ae7c880cc08028c1001fb0802001d470001ebe029400fc0800d2b04750c80ca27e41801e00803095003528808c0806c590024508012625b1400c49dfc1400b08b49b40046080119b18c918814a18afbc001a080913d000cd0800a171a74007a08006d300222880c6083aa9f00053c80e88841b4003e080060701baf0802408002ef058d18800a08032750006cc8054080038f0d5fcc8032080179b004648807e08010250b17c48022024b28016203408c02ee031188004a081a64d0004cc801e0800dc901688882380223f8004a178ccc001808f9c2b00001c8018,
  0x75435000081efa0000220c522c00440c330630000048096087e83f0000f8810c01aa9001b89378800022080719500ad1c80f60804e3d000a508050190e10000a2ca894000c528234001e04b9a80002040b04005a08000e5068210802e080036d03233480121f9110000c65b0f8000cd73220005a0800815c9a2cc801aacce08000c0a726000520805f7b011ab4801e0c00000150081fb6d000120825408018c7012928816c0b016000506ef6c000900945f1b000020801602df54003045279c0044090646500001480400800955014c4c80080266bc00a0080199900561c8008060284004041745c00440895e0100003480d2080064702b28080ee0801e8913446c806e08001d3119a688076080252703867c80ec08007b500219481540c470400360800773002af0800c03c1680050d330d8000a08172c002a,
  0x876d0f000084803008000fb080017b08ce15002402496c01400801c1918a30c800a01f7a00204497ad8006c080116302e44080f20844ec900005c800608008ad0147d0803a026ae400f2414038000c0322600030058700002808004fd3eb2f0806e0800199080064700f6f5003a0800151081d2080140806e77000238809608000ef0800761013695002e080ca8d001f50808608071e10090dc82bc08087350009cc800e513a9000b208004070060cc800e080132700adb081da8366ec00363686f0001c847a88004e0d0c5c00180315cc00ba080045500b7a88024114a500008080246b0099a080520ee8fc04b6080151103b970806208065a500073c803601ffa0005a080055d01186c804c0802ab90432e480780d9be40014084379300029c80420818ccd0001d880041d3250009c08021d702ff88801e041a84001a2c1848001808032350062a88088080021d8d11e8811c02609003a0,
  0x2e1740002803cb700054080451102650880200800a632026e880300800b658628e88088090e18700001881260800925004284819a080215f002818818c0800161030b008042080d159006d9481680818ba100023c810808012470bcf748004d78ac4001a1bbf6000100282c0005009e8a000b812dd700050080386f000c50816e091b5e900001c801011a6fc000e1094c8003a0801fd30137c4800c28dacc00780801ab10d9d34801271a978001208001f7054eac80800800481123fac800404eaa40218ae1aa400f00a4d2c00a693cb70005a86097c005a080a5e300031880240800e8701a5e08008080481302b030807c080156b002ad880440801c45001db080fc08033fd00fc68816608182b700021c821608034d302d8a081f40d1848003608002f508004bd00c6bd0028081c7d10005f4801ac301a8002e0800029066a44802c0223c400180807a69001bec8052543e400072,
  0x80095522c2b08012020354008e791bb0001e0800115029724808a0800e2f003960801e0801c8d125db4801a0803373000b5080220807a0f00b9c48026080051b046d20813e0780d40414080402b000fd4812071681c001c080552b0036e480146d107400343f3f54000e08004cd00c27880100811f7d000168803c08001e7b04b40804e16a64c006e080cfa900045880061bafcc0022080958f0008b880060802b7b000aec807808009ef652a7c80780272dc0068248444006608014752a2fb0820831542000120d3cec0006c6153000124720ec004208000e304d1d8800c0800455008d90800808003b94d5de0821c1bc3e8017419d840000a02afe4005008150e900017c805254a6f8024608009fd003a8c80f6080a35500a230803e08e9981000044805a01cb4000ba372f34003607b5e0004c2526d8002a080035f007fbc8036080486d00523880a4,
  0x1b1bc006c03411c009e0800133022538801e080033ddd3bb4800c73c0ac002a1307000018da33900018080094d1ee3e08010064980003c08008298e3f98802005fac8000c08006df1f6f70804208078dd01229c801e64c130001e080022301ffdc802401a174002e0674d000020812d0d0000d481960271e00164069a8800d60816dbd000ccc828a025e88007e080094f0153bc80b2080c07d0064f881ac0bb3a00004080646700af3880300800515032568801409c78e7000010801e0806c67017a1c803c3e965c0106080bf9300015080ae3d998c00500b5cb40124158a2402a2050f180010080024101ed98806eba2b24001e080006d080013707ab71003407f45800600804d0500067880540adc4000300800647031ce0803238dfc400280854c1900003c803e08000830a47b08066022bc4015009829c007c91a694024e,
  0x8025270017a4801e1642d800360802fab075e6c803408000650239c480500803a4b0097f480c612f21801440802d07000c70800c080004910fef8804008004690399488048080132d0beed8800c08011d70014d08002098130100001c80180807a1b0006d48004341fdc0020080d31500374c850451ebe4025e07c2d0001c08002698f29688042080062367b0fc800208018a7041050800408002771c6de8800610782c00307e551400146b915c00225aadd0001207c0ec006608010c900e04080662c1a7400e4081387f00180c8026080001708000bf274a2100660545fc000a080510d000a80800c137d18003c080016f05ad508050083e0450000b08004082c4ad000c18804246629c0062080023b093b008010080040925ede0808c01f918001830d238006a5eeb9400de1ce19802dc08000c1312330833601e48c004a0801fd301219080165a1cd401920800a7fa24b0080a2,
  0x697018001e080b105000fa4801ec57cd0000c0827f80076d8675c0050080a5dd00050c84269b960000d0080015b00efa080660804c7300585c80540c93b40080085462500007c81f6080026502a600800e02a70c001894856c001c08005ad015234811608008271441708034080d4830027d8806208016ed001b7c8004080004308004a90a77e50050060fdc0042080cdd300396880044d82f0000608009350c630c800e0848dbb000088801632838c00300802a6d00fb64808c08069a300f61c80a2080a56100cce0801818af7000820804bad00162c81740801a3508774484560846e8b000168808408046030008d0803e080472900cb448088080026900666c803e098758000a5748fc008c080007f027a0c800a0fea18001404dc200012080020b04084480121ddf6800181120180096080952100526480f6a42930003c081be650016188006026014002eda5e30000e,
  0x48f5f8003a01ab2c000c71d9b4002a02b998001213a1b4001e080d2a7005a78800e08088a50004e480060801d1b0eeb108040080258d096ed08068080013708001b701ee8101b40800d01006468803cad2c20006e08000a70a874c802e080732b00043880141e26c00004080151716459880804e0758004c2de9a000780ac110015808002cfb25a00855c3981d80024080004720c100800c4788d8006c080003d080010134ef91002a080361100063c80260802ff50064f0801e7694cc00360800a973d3298801e08a2d400042b9b9c0048a5c1d4005002722c003a08260c9000120804a080051702514480e80800287006f3c81160800059086db0806a08003d1025b5480060677d000680805e73000da08088617fd0003808062170015e0807c09ffa800120805fa1026664800808020470201ac801c9a02e4004a1ee78800100815fcb000948801a097405900001c8036,
  0x718c8001e7c8ccc007a038ab800220800bfb001bb4810e0800125080044502d799024e0663bc001c08015650442a480129b4f60003218586c010208082430018f8801e04d43400be0801ff3003e40805c10439800840800515003580819808000df01603080820d695c002a3a408800607ac778001a1ef99400c436818402a208010a32943f880360990ecb00001c8018086c2a100005c807008006171834ec80060804fa5004dd080020802b3f06d46c800a0800e9b1110a8800208028ed034d6c807c036f0c00ae080015d080031d00c0c10014080201d01f498808407b550004204c0cc00040808bff000d1480d26a782000720b52b4000c080f91100344480721c1700006c080208903d938806e053414004209e49d3000008857c8004b000123ac21c001c1881cc012c08029050290dc804809cedc00540a49d8b00000c801a080037161ab70803c,
  0x2b6894003403a83c002408001992eb1bc8020080006d480b5c800a0800fa7074b8080261a83c4000c1f723c0036080346302dcb0801209e93c0024080b5a30007fc809603503800480801a5100f7588214d865a0002051b0e0000a13c26c00308e09bc00140801bbf0130fc804802ed84015002b9e4005803aa4c00025a42e0003602b9ac00ba08010bb00104081f807bbf001120810fd90000fc805606020000ba0c3b5400220806e75015be8801408088850006a08040080c28f000420805a080cf190001ec8018080038f0141e48140031c9c019008098cf0001d4806c088413d0000b480b4080011b0c7a4c80b6081eebd000d90816e20d6dc0016080089f006798801408079b70170c0800c0800377008378821a08011e701d13c8020080679101012c8010080f11500018c803e080045d02307881684b098800ee0c408c01be080a82b0002b08004,
  0x80962f0038cc802a0778600012093d640070080100f1b0ad4807a083bf87000068802408029d700d160800a0786cc000c080028701662c804e4220e801340800425022f3084ce081bd7b000ea4806408076330002dc80ae0238b0001e1546bc005008076f10074bc80287691dc000208043cf021c80807e080349d00d6c4800c080164503ffdc804807192c00a60808021013470800c0800d8d1bc648801208018e516f404801802c094001a0255d000160803dc100138c801a0823b2d00067080340801d2103c43880081f6c58005e080073701511480ba080eb61000eb8802a080187f000ce48014095e905000014801623e2c002dc0467e801c208048f70104f48072757aa00056c183ac002e08000c5080017b05bf69005025bdb8004e20a93400f445b8a4043e445de80014080091d002c908010bb203000260588bc002a020050000408004b1004db88002,
  0x14a318003c03ba000008080062b01879080120766ac00840809bf900088480160e5f08007a1ad1cc004c03008400301e68ac001408715df00002c8070180004910908c817c083dbef000064808a01cfa801e61143f400c60806c3100184080d0308d6003ec03a8c8000605a154005e08089450006008014041a5800be10000138dc0e4801e080517102fbe080ec08019151cf4f8801208110f50004f4800a080193101e630802c08000650674388010082b483000318801e1d0ebc000c0804f7b0240cc805c986284003a08428800e07896f800220821acd00006c804808030bf003e948126080004f0bdbe881e657e2d4012053186402461db6e000140f165800641149f0000e086f40300004c8036080033b012ff880109f2598006202bd9c00060800737033f98809c0b8700005401e38800e803a72800aa,
  0x807151006c58805e20a99c0146a2f160001c49c7e8007e08004a301f9d4803202e2c8007c085cddf000030814a2c98ec022e08023830c3d2081ee01acb40024080007f01ce1c806c0272ec001608000e302b0988002082a23b0005d4804c0800e8700a2b4800c0acddc0062080032979a9c080960e97ac00960824415000b0881f6080097107c614802a0801780048087d3dd0000488008080a97f0003688012100002b45c34c809608000c5045bc881560809f05000554800a08027530077588066032484019a1fb998031e095a7e100002c8066026ef0003aba759c000c0800137080015b0f086500120800acf03b6408020215380004008000a71d640080f609974e300000c801a0582a0016c02248800140802011024ca082ce08081bb00377480140800305009e24805a545b18001c0cc6f0001e080006108000ad3f492d003e01d8e80088095ceff00001881c8080038f0497e88030,
  0x807f43000f2880481189a8002808002831f5a38806e049094002e845be001560800029079f2c807202fa90001a0800eb706fc5c80520800925015e588014080d76b0007f080fc080560f000368802e08003f502a954800e032c60001c08000ad02ad98801a04274c000a08002d700bfa0802005fe6000160aab74006e080a58500201880d808add1f000058867808012b9003878818001f3a800665454340040048dec00080806b2700b3bc804c0e492400ae080110b00b8988024068ca00006084da070000e4801274c550000c08002cf424c38801a083ffb50001cc802a021c7000125b601c002249846800301c8828004825012800240813b11000690801e08002810bb0bc802a0dc7a0000c08010250204788036025794005a080085105e9c8807e02511c005608001d3059d8080fa0800083047694805a04a9e8003c08000c102d1e0811c,
  0x214bc0084080484001404ff54002803a9d4001e0730e0000609b27400920802a25003670810e08b64fd0000a483c001b9c4026801ea8c001e0d5f480032172fdc001808008dd09041c8004082e0010001748006038e2000604615e000120803b59004ecc800c05508c000c0800cb5029b14807a24ee78004208001b70500148012961610008808008cb0179a0803c080309100b68881440804b1f02c3a0815e08006d90356148060080a26b0041d4801008007d3427fd4806845c61400360808ddf0001d8802808001fd0fa128811c330340000a08004cf009e7c8060085b93300009c813808000df70883480a208002ab4e5ad882f408030010032d0807408002392afae880180800c2500e3788090124208001e0858ba700007480dc094a0dd00000c8008080010f09df6c805e14eab803ec03ed8000220274a40038081411f000b848016080aac9003de08014,
  0x85c389000240803208046090152ec808e0441c00080080250701a5c0822208c5cc036a0801675012a38808a0300fc00da08065a1000a60807008007c3084a80805c05f458000a0800f0b0019a480260800355017ae8801c08a3789000090810408013df0024388022080037101a97c8012a6be4000020802947015a848048077264001c08047ed0268ec803008fd11100003c81107c78940016117288001e080e1e500078c80ce080010700f7d084b0080064901333082280893e0b0000408228028250001c550218008a020f1c000c0f5a9c00203a714400280806fbf004a64802c08004cf004924804208014d504b1608004364668001a283744001c5dc42c000c08003a925dd24803008000ef08001192a2d850026080aee50006b8807c0802e3f000e70805403d128004273560c00540421d4000e08005bf581c80805803f930001e08015c5018bdc801e080597b000528801e,
  0x6e953400066b540800600759b80040080008323134880380283e800a882c79800a005077800de10827c000c0990cc00440800e8f02ebbc807c087390700009c816e08003971f55b88008057cf8000c080078d0282d0802a085dc5900028c801e08000b5111b00800c4cb0b8006a0800c61012084809e08035bd004fa88024080044906c6d0806c08025f703a7a880ba0357ec000a08009ad003e70806008043af01d190801a089538d000104834208003d104416880cc080a1ab000160801e0802b99000af48024080052f1b1a6c80b404d37401a811b71c00480870a8100003c801808074b70006e48050080033b0902ec80046d368c012c02346c000e141f38011e080050b02f5d481100b2e1c006c11450c004c08013f3004adc8060ce47bc001e081725b0003c0806208002f50636d4800c326824001654f9180006080012500f48c801808fe2df000054801e,
  0x4c481403f20807b5f00c028800a08003371d196c80120810d9b0036f0805008028ed02f0f08052030a8c0146080384b006b80815c0802ce900081881c6ba2d9c0014154984008a0802033082f00806488cae800e003cf88009a937b84001e0800fad212748800259a344002802817c00020811db5000f70802408006410039c880220c717c03c00724ec0020082664b0000c48042143b600058080dfb5004ad080740c066800a6080230b000a14801e100001186ed40812c0802065007d28824c08051a30291f080ba4a64b4001a0af078003608011a50dc1bc8030080096b008644801223c7880096168adc0040080047f10cf44808c080013301672c801805b424000c48146c005e08191690003f0805a094a7f10000248074d1815c005e23785801c80800d79013128828202ef8c003808043c70006bc8082080038f02bfb0804a080b56f005e7c8024,
  0x800be11c087c802a03c2c80012080035905349480120726b0007e081ac69000b3c8004080118d20e0ec8002652138000c080083300365080480ffac0001250bf0c001e04e2e000ca080112d00165c8032037418037808976c30000f88070081764b0023e8804a08000df02b04c8010c6630c001a0801c1307b2f0800a0279fc004e12888000ce02068c0046080b683003918801805e3980056040a6c002202821800d20804e8503c60c80360803383002b6880382fa53803480801e010008c8800c037a50000a08085f900387c801e0ad3400012051564000220cb280052066aa4001208058a30002d0800c1b9768009610275c000606be80004a08032ad03e00c801208023d502190880286647e8004441999000160800bcf02d474802a0816a890014d0808a080006d0272f480c80824fbb00006480ac0b6ab40084,
  0x822945000aa4802c5c15440010080008b0f26048044d1a944006614783000188238a0002816ab50001e080021d18db54800e0813ee5001e68801066a5d8009c08017cb040c2080080f0c50005a6266cc000c600c64001c0a122cf00000c801a080031d0800551007889004c08000434f6080c3001a118006ae08027730659c48014131d44000c01efa40042080340108d0e0800cc484d8001c0804045014cd080081286000028080009704ee10805008aa30003c0828c7f00006880242b691000220800f590a44248006080305900180080380801da5000cd08036080c293000284801008b0ec000e0800727002ed8801e3de91c00100855d6300012c804a4daa88002408054c501423080526911ac002443b1bc005408003470154748048080835100033c821608003050df9e0802c181e6800420809053001c64800c08002f548155c80820853945000348806e,
  0x8011690fc38080120810a6f0001f4800c081d4af0002548024057434004808025cd019f648040b868cc0026082b77500016080602f8a60003c08082b1000358805a50311400220533d00002a237c40024080c59b0017fc80ca01d250004e080550700387c83aa0800595020ce080f4080bb1f000288802608009050024a4801808031190007b4803003f49c004e086269f0001408084859088021019827800160808eeb0068dc8038080340f01799c8082170bf800c00800a671531c88018070d8800cc0714f0003c08007db44e0c88014061930000a08006410296c4804a0351f8007e08029ab0a955c8078088ded500001c805a080094f022f288046080348b0160ec80180800ab56fc7a4803c0a31c4700000c807a0800151011920801020000030800071ddb80100680236f003e208a1a4013a0b0d9802640ae7f0010e0801a8900146c80100800dcd03db6c8078b0ddbc0054,
  0x65b4400d4080025f06599c840822c814001c02024400121c06b0002009bb8c90000108012833024008ab90048004c0804273042b408030086bf09000060801e08018eb0058bc801208000d3082c8080024814a4001008093ef0001d480540317340030080e61b0067d4804e080170f04789880500800d79094ce8807008017a5047ec8804e0802a4f00066c802ca0388c00a008029e304a6f482d008004c10746dc8002080396b0048e0807808eaf0004007d970005008003b900911081420842b2900003c843202bfc800e408013f30064208062080074f008ee4801e0800a5705abe0801608082d50003248012080003d08000bf0766b1003c080ec7b0003488026081389500061c80840886e3f000104801808002ef02ebd4801e08008f90fc7a8801e879ae4002e0801421006180802a0800a9374dbc48062c4cc2800840800e87001820802e08ef15300006c8020136b2c00226f4380003008a0fdf0000608050,
  0x9de63f0000088010088dcb9000078804ed63ac400b49306b400b6080127d00584880300802e970006e880540800727cfb3b080063147ec00ba8625b0002823f7c00030080007f037c2080a8080035b00a230802c082ae21000128805a080142100278c803a08002952116b084a608206d100011c82c278f540003808e3c0f000010801e080184300119c8006096de2b00002880160800805007674802008018c1099064801808dc1c004625b960000c080009504a5388044080244300574080160819585000474803602b7e80026081551b00133c800602299000285c6d00004201b6cc0012080199700c6788012030444003c081f80d0000b48008c060740136080009703f9c08050080085d0141a0802a8909a400cc58b9f40112081cd2900009081a6081089500051481420999c00030080015108001e7031921008008000a303e4a08006824ce4002808001b708001d302262d001e080f6ad0067688132,
  0x835d94000604477800aa89df6400a0080011900d41c806201f7300022082d14b00009c806e08165ef001d50800c08012b31f76788546080c221001e04801c0942a2900002480260800b9b00980880460800481388b3c805008004273284bc80040802eb100318c801a08000ef08000f101a2c1002808002ab005370802c1278880004812cd0006602f364000821f734005a080259d00598080cc080016101c9d8807e02ec3c000c0f5d5c005a5ca76000162985cc002a05d12000b4080094f088f988056080a5a900251c800408003730182c480780fcb94005a01dca000240800b2d003a98809e0800fd30f8e3c8070251994000c07dbec002449d19c00b608002e308453082741945980200080041b0050c88036082dbe100025c8286b65350001408009770058e880344190400066080088306ab0c8024080060700f2948044203e1c001e02acb80060,
  0x800c95001d08803663799c002401a4ec00301562140046080416b03799880740803d790022a080ac6a6b4800e0080fa9d000158802208086e9000234834808355c01dc19366c00100824b6f00012c8050943c3400a817833c00de08b94cb0000508012476144009644a2200024405608006a0803afd00882c801832fd3c005a087a1b9000120806c080b50f002dd8802a088a05500009c803008000ef05856c80380a9b94005e07e34800140804a5d0443808096074ecc0028080030505bbb480c8080694300726480c6080025105e948829e06ac5c0030080a65d000264807e080014b3b301080067bba9c00d4080d6610003ec81b008006bb17a9ac80c608002d702d8b0801c080011b01786880080806c5f000ef8806608001a308004ff012a35000a1493580084080aaef00918080061d067c00ea083460000608013df00225c801e080006508002411e33494006080079d2f8f5c803c,
  0x8006ad0533dc803c08006073537cc8008080115f00128c80760828007000d9880800800655076028800c08050d50358408106080017f08a09c805a0800f0d05508080060800fef0043a4808620873800dc3dd91000380de140013c08003b936361882360520e4003a185688003e266114007803b9d4001c039654002408023590056ac8006080bafd0035708002081bc61000554803424c9cc007408334cf0005b48084072b84002e0801a35021be8801a08000e503f5cc831c08002b314fc94804a1beb18001040ef48003008052810306a8801e0801f5104cc7480687892bc008a08003e50c9428812a09cdb2700000c804a080469d000a708048020aa00292037b6c020625283000280800641008ca0800e080233300d72c8024080183700100480c60feb70004058dd9000060d7814007e0e1fd800b091ef38005808033250313688006026f040032,
  0x8024d7009170808208174400060800f0b001740801a08008cb918a84800407cd4c00302220b401ca0804a23016b7083ae08029a7001d8480121c1c900034081967b0001c880300363a8000284c1c4002809635ef00000c801e1dad68002a080059502042480060d67b800960803ff1000924800c19652400600801c2b001a4c811c2cac34000a0800fa1001f98800c080018508002c5069c910074c92d6800220800bb907bdbc813a08316630000b08036a83fec00160801723015ac880089f4478002a08001990b0f14817827818402420800c1100c320805a08178f100077c805e080115923c970800c023a48006c08000bf05a3008030122460001e35613c003208007f7092e0080d209c16c010c97c98c0284080098500334c806c04057400040fc0540036080040f0979b0801a2f2b740064082647f000084818e08009a311b7d880be2820840048,
  0x8005031c110080200800c6110744081de193944061a22b9700006a1c66c00181d696c008208298f70008d0801e56b41c005a4c5660003c031ff80002087f6c30000ec802e080236b000f7880140800293087be0804e07784c000c08257090000dc800a42754800680806191001828806a71012401020804541012030812c08033d3002388800267d93c000c023f9c003c080032900770c8034026844000e06bcc00004080671f005c288134081dc6f001310801e043b34002a0804c01000440801c0260e80014081dd8b0000a08130080019108001a5064201004e08011813f728480b606def800e4081dfed00017083f046c6700018088b5d70000e08030080799100614080ee0804dcf00e22c8012080d783000cc08066080014b0cbf34804402c57c00220800685c75ca88008080062b009da8801c0801381051ba0803c08364ab00055880501620e800280809c4900de488014,
  0x800dff2d97d085b20c573c3000004801c0805c1d001194806e0968b65000028803a08554e10000cc800e0800e59100e38802401a560008e0800e1d002c4c8014117fec00660801ec7003730801c0800c89028c088012080025727dc5c80060f0dc800f64fdbd400500800bcf06181480780800355127b7c803a08006411845d8800c08004a900b220803e08016f90a89ac801608120d30003a88030080049d06e6e88014a25950000a120ce4006624df50004e08005d14eb82c801e08010873907f8815c,
]

theorem S0 : RSFrame.seg 52999788000000 52999788999740 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010410501145414414541414554114454510411551554155555555414514541550554554554514115555554555155454515555514554555554554514555555515555455555555555555554555550555555555555555555555551555555555555555555555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999787991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52999788000000 52999789000000 52999788999740 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010410501145414414541414554114454510411551554155555555414514541550554554554514115555554555155454515555514554555554554514555555515555455555555555555554555550555555555555555555555551555555555555555555555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999788 * 1000000 ≤ n → n < 52999789 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999788000000 52999787991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999788 <= b) (hhi : b < 52999789) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999788 52999789 RSData.cov b hb hlo hhi
