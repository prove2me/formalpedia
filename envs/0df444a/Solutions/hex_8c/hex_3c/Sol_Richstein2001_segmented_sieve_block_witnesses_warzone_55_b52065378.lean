-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065378
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:32.942299+00:00
-- url     : https://prove2.me/submissions/8574ffb3-18b0-4b11-990e-1a4927a21994

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065378. Every even n in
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
  0x802bf30011a0805008000e3117200800a0803dbb02dd2c801e0817bcf00039080568eecac001c080037778d0bc803c080207d0a430480320800fbb055cf0802e080172701050c80120857a51000030800c08056ff000a688038ca93d8000a0800407014d0c82f004f29400341e654c02660979c0013c08014b70313c8837a0aef5c00400803ebf006f3c80180815e0b0000e480080806ceb009d6c801e0800059472b38805e083e7af000174801e04d8200026023594002e080549d000828801402743000c455b1380018080eb31001278800e08142c900014c80060a649000160811f7500030c80140800e8f00ddcc8036082caa9000830801c08009a3003ca88002080144501f85c8004092906b00000c8036ab03c0002a08023a7000ad48054080688700024c800e08e72d5000038801e03fe0c00f6080007103d30080840808ef70001b88048080ba410086a880a618e40c000c08069010004ec805008001eb36284c9636,
  0x8022210ace6c8042546168003008dcf27000018807a0800d1f00305c80540802519112dd481320801645000b1880904d3f38007605004c00321dc73800d833edc801fe0802bf9001aec81b0080df4b0027748174081e1bb0000a481a24e1dd0001e08082f10033cc805416f17c003074550c000208380e10003f88004080028700bbe0800c1e9858002a084331b0000fc801437b47c017e080224f0012f080380ab220000493f6180012aaa2ac006e08005d50840c88064088881d00003080d21d3a84008a0800511002c88802c080078b3d6b8080fa1034dc001a06a928005ad5ceec00be080002508a6d881ee0807967005644804e13b49001000800107080020901e8d1006e080195b00b34480c41ff1340006080044500fb40823c02d26800d008033790029b8804a09942400062db33800222052840050080030178d66c800a08017e1002eb08078,
  0x800e1d0646ec806c052ecc004e567018004a08bef43000034800a080005903d4708012117ccc000e080305506503080540453c80078080472f00104880240801df5060b90807c0800251007308805004895800f4c77df0004e080abc5000b7c819808010930251048168084880b000144806e080229f001348805a0803e11006124807e9cc208001008041f301d9e88018082619b000c7880260800b29865e0480120801223113f78807c11e53004a00800335061bd0803408000ad2b28e88098080017502ad58800c080222b017a808028080277700b1f08008ab1720001e080a12f0003a4805a0800cfb001430805a090d5eb00002c80240800e1701f6c4805a03c68001249f6168008a02e5e4002a080159b02cb508050080768b002f30801208c10a900001c8018082f74300007c801cbfa324004a080023b2d2ab080060806f9d00367480d03800003569abcc00608003b9004ab88018556bd800e00801ca3003fc88016,
  0x6bc798001ccbb2f0000c080bed9000cd880060800107790554802a0805f270024d8800608038410368c4807483f1f4001c080823100044480e60804b0b022a00801c1dc298004a185ecc016ec40fb800542a5410013c752088000c0800f31005b20806cbcd6a800660c0c6c0150b1acd4042e160e800006081c40f00020c8028080007108000e3029fad001e157488003208078fb0068d48076080049d00be988032042a240010234684000e08022e5121e58803c181e8000700803b5f02b4a080a8083e7ad000330801a080134f001bac80d608003ad34d67080087a1520006604e434005208003f500ddd081160800683037b74801c03d3ec00f0080004f7fb80480020810bbb000338800a0801e4f01605c8020909a940012114350003020d9b0006408011ef2cd918806e08099950017d480cc10286c033a080026904542081f408013d90151a88016,
  0x80e97b0047ec801e08013570af97880b20256140002091d500018080006b3ae28080043378780080ba4258000c080d8670014e0801c0803b80014080001308003e52cb001008e0873b3700002480302f4c0c004804a9f407c2c3bc10010a08184e7000a848024080079f01be5480280809f61004b3c803c08088910001a4804ad9eda8003605d97c002a08706550000c8800412acb00038080c3e9000280800a08d9d6f00003c8036102900002c07dc1800160801ecb05051480020800ffb0591b8801c080002508002335cae4100540874fa10001088044d0ae10000681bc5c00c00800527023a8c80640807b5f0004ec80300808e7300027c80320313b801063f2c94028849a1cc006e421400030602eef4024c01fc340040324abc00140759c40024098e78f000014801808046030008b4806c033c74002807ead4003002f7240086,
  0x4d3ca40036080014b08096081e601f36401120499500020bfb430013608003ad00ce4c80120800fbb00cba080061adbf4001e2222b8001a0854469000184801c08008411b431480260802635000fa0804009df20006e080a1c300020c80c6080078d00d258849c0803eff0010808012080cb99004d1c80960800161037410802608003d700cb6c8042afd720004208c4b010000148040080083f0a7a0c80ec081292f000b2c813e0801d5d00e888804866ae68001c177e40002a080006b0ce07c807208027350034c880440803be3000980808808030fd009090800e28c414002808000950730ec8030083511100029482d808016db003404800c1995ec001c08057010073d480367b78a8004408e0e4500005081a808001f78900a0802c080010d271ec8820e08010a31e372c80e4080026b503cf4806002d39c00c83547f401ae080a29b000d68801a08001330800449017385001008001b700a2e48044bcd8d40024,
  0x801d7b001404809206fa00024ac17184016e080101f027510800808015f7006580802808000171732508006022e54001e0800b7b00a248806e5f722c0096085d4190000e080280256b000561d50c4006403a94400440800445012dfc800a0ba4800014081482b00083880100895a53000018801404985000300980b0002e0800595004014803613a0b8016e08000c5050acc8212080009d01dd988216119fb403000800d556873ec801c03f8c4000208007453ea080803436ff7800240800805048930805c08009a30040d8801c02cee000920800f590691c4804e0800827600b208064081e62b000288802a0800ce50081fc8096080e377000378802c08028c1005980800c0802c6900b6088004080016f00be20803008000650800287147c01001a0809fa3003cac81ec0c182c01420cf2700002099c2c01d21a47f800e60241e400dc080a81d003f0c807886d51c0044,
  0xb0da2d000008806a08003d7052224800c088dd7500008480080801bd7062e6c801c0a8c1ef00000c801844d6b40066080116f001db8801833a938003601a844007a09447801680807f3d000638800a08d72c00120800d2d002cd0805ac630b400380803eef00e3a480d60809d5500030080ba8457b4002a08000e99670f8803e080391d0038b4801c081969700210c8008d5769400840800a3100493480586459b4025e033600022e080033b4e84fc816e08004bd02584880542eb2a0003c0803469026c58804e080051716ac4c8032080635f0003e88066052afc008a081f585000118802a0de0d40006020798005a08007cf00820480482e794400360802e25041cc8806a0d53cc004a2715700012236c2c00705c18c40146080c101000dc08036042a3c001e081c3af000f08814a050224012a089b18f0000308042080275501f41c800208017c90040888142,
  0x96f97b00000c8018080279d08285480ce17ff00002805c9d0005434bfa8000c08a09370000f0800e081a62f00128c803a25f860003008001f700ff00804a662a1c00c61b55a0002812c15000081c8680013e080032b00fd6c82bc05054402ea4f7cf800be080153700a4dc802c080931900151c804232c56000761afeec00120800fa108aed0807805b0e00002080d34002a09a4c80040080010708004a901b049007808035dd00aae8800e08051110006dc807e090b80001608029230069b4801e14b338002a0804115030dec801a52ebb0003601efbc00e81455840042080118d1df7908566080166f0371148030080089b004a9c801e031ee80016080a907007374801e1d5e0000aa06f07400641521e4001e03b508000808007c3001fb880ca0fbbec0014036914003a082d5f9000348800c5abeb0005c,
  0x5da840016053f40001e466b84005001c004003a04443000543153d8009c08008dd07413080269968ec002e08000650262f8805a080051701d88c824c080006b08000fb02112d003814371c02ca080155f1cc1f880c00810187004f1880fa08229c0092080061198800080f408043ed0145f88024080bfb9001950800c08001d30346c880080283e800787d47b8003c6faf4000540ae3363000008803c50b8e0000408016750057188006080298700501c80080bc313f000004803a035fe800660afb8400300800aab001a7c80443c2d9401ec080069d1cb4fc825808006cd571bec825c9f965400c608002c5122928802a080132d00411c80141e9dfc001e0e5db0003008033790123b08034a3ed380006682a7c0030078e7c002c080348b0063348028c3d074003c080160910628480da06c098021c0802b690014f08016019fa4000c,
  0x67fb64002807f97400bc08bf42f000014803a3e6b50005008005f3137330806634907c0022082250d0008a0802c0800c830ae2d882c2082a2690008c48024042c84049a02001800060806bef00037c80460800233009e10801a0809bdd000244806c024b3c0022080041b03cea08066602184004a2117c0001808032ed014c50803a02baac00360800c770021f080380800269a1d4c0800a23805c008c08000f101fbbc8018317bcc0004099f49f00000c802a0800067027a38801408002d70fda20800c0e3978006a0808951007c14807a1000013080004717ed010072367b7c004008011d110af648078080041901e984800c061fbc003208116ad003430821a1390bc01ee857020002a080009535d67c801808abb5900003481da01e1e8038e40727400800800f170f4b64805e080d30001e03d8b40012a2c9900030081b6cb0002d080263a0e14000c,
  0xf5dc8000602644400dc08006df016bfc803c08006a3002f1c806e0800ffb00c80080a08451c0003008e1d7b00006084f80802ab9006f90802a0800577002afc816808003f500a47c80c6080157d0029408012cf4d1c00428f05c800323711640024080107b00132480ae0992b0001808031450006a0800c08001eb00980880723b3df4006c08018e50031dc802e0894a690000308038080022300c3408082056634006808009f700574c801e752c500036080009d205e14803c080d2c700037c801001f014006e137ed00036080159100aa848346080013708752880d4088ea590000708352645b64004808028bd00b604805608228c5000af080360c45340012066d40001208007cfab575c800a01a388000c0802fed009ed080060802f6f01b48c803ec31ce8001201e614002a0802bcd0061d0800a080003b08000bf15f57d00540238ec00601b56340032080058f00fd7080a2,
  0x806f110027b881420800821003e94800e08020c30019a8800a080058100da7c801a05087000520d85ac001229989800122001b400600546cc004e0800e3510fa28801a080123702d454800a0800e1d0dbde080242abc58008c660340003a08007b580ea04801a6cb0c8003c08008a500b7a0867c083d019000048802001d7b8002a08021e5002fa4804253b49002c8080003b23730080200803037097b40800a37227c007808075a7015024800c22cc2c00b408006d301968c80060801039001590804a0805b8700a094801e081315d000220802206a884003e080247f0402e08016155ab400303d6f440062083af51000170800408002870924d8809808395fb0002c8811e3ff0fc027811f89c01727625580048080049d2371f88062080097700465480121f0a90002a3651bc0030022664009a080232f06fd088032086a48f00004c805a1c4ab0003c,
  0x806bff000ab4803a08011a7075708800203776c00fc0696bc001c226a640050120e44006408004fd080065500558d0116080094904c100801641588400140800c8316f79c800a080a6df000168800c0845ff7000180800808412730001908018080dcf90016c0801e08fa06700005c803c026b1c00a008018c700d4dc80740cc704005208000e508001076159c1055808037ab048b70833e082049700166c8030a8d4fc004008006836bdc0c8006080086943f3088036242db400064e2250002c08011e70622588046080e61b000a5c803e5b23100054080ecf30003c88048094503d00002880121ea844002a080026503ade080460823c050000b4803c0800095089b5c801e21f2a0004e0802f51005f9480380800a7f004064805457827c0010370ac403f8354db4007c02b92c002c0679dc005e080018552023080260f116c005ad32610005a13c1bc010e08025bd002bc081d4,
  0x273f800482acef80042045b84000608014e731232880900802cff006d48802208006a3002d5484c40802359001b8c851408024d900e0f48002061090002208002932394cc80060800883003ae08026080201d002534804e080224b001798800a0801f0104ca0480360803ec30098e8801e04cefc004a5cc5a80006080346d018d84804c0800101043a1c8032a94de0001608fd0c006c08009f700837c803c08015d7018984800e0a9fa8004e080006d0800071100c05002815c2c4001a2c3b580018080a3fd000aa880780803235096ad880280905fd900001880fc10000292d48c0807e025c7400da080ae4d001690813c080023b0287b8808c23968000180803d03010af0802a083a73f0005b480b22f29f800200d437800220803307043284873408010e70041d4801008042b50066b48014084fcd9000034803c37f82c001008b6e8d00003c8030080007f08000c50201cd006007e6fc001a03b218001e,
  0x800097032a6c80020839c6d0001b8803008021b5005a888042982c340012184bd000060801139082c84802a0802f8302ff308048080246b0156e0803a082337d0001a4826408007ed004dac802608005ab002a5880962439ac023a106be8006408004e105c49081086f8ca000e608677cf00011c801e02be28004c0802ff90012c080020b03cc007e29e240002a075454006408019b102718c80a217e320009c082f507000288801e04d8a4005a0808ba30042d8803e080e63f002e04801204268800180f62d8011e1100dc048c08051e30004a4806208089810016d08034081b877000198805c080035b01a150805a4833bc0010080f34019e3491a0001e080009708000e590f3fd008a080010d1cd2b0804eaff44c00e01e1e7c0078080279d005144803a052b30003802e0a000160813e9b00012c804e0831e4f0007988050080024b225368802a0803e33059614801e,
  0x1b6e0002e0801933000c5480500800e21085d9c80221d0b20004eb10c9c00369d81c8018601ad540018080071f06c15c80200af76c0036080013701b890803c080bf5d0001288018763ca8003608dc5c700007481180807a9f000b948002b3b19800f4122400032a0a559402e891737c00320800b8d019b0880061069240054080c30700014c805a0777b0005808098150005a0804a08089630006bc803c08027e30cdbec802e08001d3164388802a0e7ad400203c7e8c0010bb425c00260801e2f001078802a08003a9026da480040806b1100540c80680c57ac002a0800eb957cf3880a2329f8c00062ad1a8000c062b10000a6a8894006e08000c708001c10e7221007808019cf2377108048080031d0069e0801c0831cc900034880fc080a10b00c63081ce025824000e08012df0030c88052080045500cef4802a08010211f3a4080c60800e6b05b5cc806c,
  0x654ec00600cc8d6100000480049d97f400140801625000a54800c94510c004008284d700096c805a091e79f000048800e085063500002c8006057280008408000a303cf28801208190cf0000f480600828b2f00027480220800925652ad080d417c52800480800989001a088006080374506efcc80165249a0011c0a65897000008819e08010c9027b2c8022614a7800780808747000e28807e21fbf40110081165d00044c81080801ad700178c81c872fbb40298032a9c002c0813cb5002ee480160800a9f1c3518801e08000ef08fdcc802a839358002a080aa95005e2c800ecbd9380022080d6c3000264803e044378004e20030c004666e6a00024080010f02d138802a0800053150d7480ea40449001b669f9b4037204d9a0005608053ef00035c803c080031d04342c804e08011c509a2a08082095b3930000248014080c56f00034480060814167000e98807c0e8e300068,
  0x18adc40050056da4006005d83c009008005d11efc34805e0800b650034b0802608020ed0018ec801608000ef4d3c28800208006cd02ea3c807e089ff800480b7f08001c071430000827d2200010080048b05e80080723010bc002c080807700375481c209f64006c008001bb026840800c080026900b1388042312ed4007c082a52d000144802408068d101c89c801e080aa800ba9e08440086d3ad5800521545b400320461e0000a08002e708004a3014335001808000890558e4809008000f10abeac80200800ec30016e4804e054fa00010080041b004440808008300310002c0809c4ceea800340619e00014080089b0025a8801c08007b50b73c0806e0815dfd002804802238dc60014a080248502a3cc804408235bd00026c8052080052f8776e0850a053bd4011a0800257033198801e0801f390045b48036080b989005b50805a29c7fc000608924670000908026,
  0x80024b00913c8016080134f01af10802a08b251f0000248018080227302e0d480360803a1f000540806c06b6e800680237680064080576d014d30803847bee0000a080163d016a9481e80807303000cf480844076bc015c0b720fb000004804208017e100b0c8802208004496252fc80360803f79001b18802008091510004588342692cbc027c08314e10000bc8012080359b0028a8805808005a77178e880180d543800301d6718006e08000a7815734800a874548002a080d84d00057c802c0caaf4f00000480820802f1102ec38804208002cf9834e4806210000e51de900801608c08c5000024802608045f500b588806a0894fc006801ebbc00340802f0b01eeac802402969400cc0bb17c001a08e25bf000028800c08287230000b08066080035b0317fc80d00800f0b044d248198d1da4400e4084d749000084851072495c002c08005fb0ed2fc801e67f7a8000c0800d6904646080280806d0f0156308012,
  0x40c914002008005659fa4b4800a0824551000498801e0801c8b01425c8026081443b003700805228df7c0020080046914593481bc08058ab00052c83300800d130bf6d4830008055c9000cac801c226dac0072191aa80060966a6800540417c0005a080503f002574805408412cd00006c80b40800cf10036b4808c0eb28c001e0802d1d006c68800603da5c003a0803cc7003b58801a03905c009a080025f059dc0804e03e4cc00f0038f0400960816165000168806c10000ad07e6c0800208000df08001cd01a375004608000350bc430802c08004d503f448837e072124005433ea44000a52b960004e080116f07821c805c4df59c00c44bcedc0014115534008e080013d033180807a0804c6103ce84826a788ea8021a08013d900360c800608002e35bb318804e678e4c002408002ab010164801e0801acf062bc8800608002ef04c77c801a0800d0f00593880043a2f90001a,
  0x800a7b02d480806e351d540004080630d0206f4803601f1700030b295300012ccc5c4005c0809e81007e048018080040f00c41c8054080153701906c80061ede7000040807dad000408804a0801dd7033c1481b408035710090fc802a111228000e08018d9013a5c80420800c11001d3880b801a35801020cf56400923c4a8000220a9129f00000c80bc08005d1006d9c80e8080acbd0014c4850a0b95e00006a11f84003e1a691800184e20180012079814006c0800059400664801808015b5004b7480a008038e100702c801e3b7a8000680801f8501ecb0800a1529c4003e08005110254e08030050540000c0807e610005c880b208030d1062c1c80145b95ac005a3a4ab8006a03e7e400720c0390006e083b43b0001648088080129701448480e61b6928010830b5b800100805abb0009a8804e01bdec007a0805a5b0056c8802e,
  0x3bc130005002a3500018026000002e1b4a04005a5c5e90000808018ad26866080101e4d4000120802e9702d3548060080059f039084800e080009708000bf07b441000a0801a2100093c80200802a55000754802208043bd023d7880060f915c000608b83000140803f0b028028808407dde0000a26f49c001a0b6f78007808007d30f2bb88018080164f0230a8800a17a86400060800277080060d009d3900200801e01018a888040080028d00964880ec435bc00304080394100a4b881560803a03025944819a080051b0a0c88820e080b6ef000ce480c2080cee7004688801c082a3010006008008080098902daf080580800223c4d040800c08040f701abf8804a08169ff002144801038dc540002048550002408037f7010258802802e488000c02094000260801e4f0288f480ae081be8f000998802a08a77c00e2080000b690000808a08016d91f1d24802c02eea4030c01aa44017e,
  0x96a41c00308408ac024e08071690009f880a06dd568008c3cfe0000ca0859d11000264803686dc0000543eadf800260809a4b0005b4805a08435b90000c8801208009d9124f8480841a60bc041e08009c77dadb0800e08119a50007f4806a080092b03d80080120807af900e7fc80382e4aac0006068320006008014210b4460802208012bf001d1c80961ea3500038080033508004e100e9c100a008000979d2d80805c87e648015a2e3b9c0050080187101ad8c80b8181e540198080006703c294802c5796740018080142f0072bc8096024da000420803acd0026cc80e43bc0b4001c030ffc003c0800ef9145f8c8026d64758005e080011b08003010803ad001abac5a80052081d0b700012c802a080dcb5005f1080200809ea10023b08018134c8000828df69c009208135e90026788240080001d085a48854408e6ced0000308060123a50002c6b06680034,
  0x800f670069b4805c2c0f1400c006436400062ee4100018080745d005a8080be083cbcb0005048042080059303f48080080998f0001008028750164d0803c0800107013ed880aa059edc00b808001bb0b1bf4830c0f896401b008132e900290482ac08007cf00c99c801a08016e119c2b080c008009070da17080120800161064fdc80180803a1f001574802408023b1000a64808a04f3a0000601e0bc005408052b1002c3c800a080a58500049880720800c6d0303b4803c08b3555000024804e021a2000026145ac004208006412d9d788268080138b051f4881ac08006f15581f0843011a6f00042028c44001e08002e300d2f0800226e4bc000608005ad112cc08052080150500297c800c08c9ac005609a2f8000a01e54c006601b64801920801ff30014ac801e085e4690001388032080277700f134800a96f4e000080ea790001e080118300337c8018080ba0d0004dc8028,
  0x1b624003608163c900066080a2080b11d00111c80b402c0c4028a08004250037a0805e0800b510a3bfc8030a36eb4005a0848bef0003308152409a5c03100802d71063f54803808009ad0062d48030060f7400640817d470000cc806e0802d3b02cc7880221d6b14001e081986500136880020802c2304422480300f3ddc001c512f34010408002f92a9a5480c61fe7d800acd1e2f0004e0801b8308214c80aa0a80a00028080e639000150810a03b2dc00f404bb4c009008012fd1152b480020743f0004e0800337004dd480161905a800c6080251900d20c8050b6e4d4004e080307d00262080540800d690012b880360806efb002e6c828e08804cd00007081b6511724001693517800080818613000c58807c0804aef0025b0804e0800281006a148006043128003e08080ad001054805461739c0012080082101546080486abe30000408006c56a9f98802a,
  0x8008a52d22fc802a16423002ac08013f9014378802e04f7ac000807262c00300815cf100175c800c038bdc001008f07c003c2c69640114685f4402364f1618012a08012230070d4812e53621800b20801c5507acf4803e08007cd01290880162406cc00500f77840016080055da04e808134406dd80010057fd8002c0811083000b608064080162501be88808a10179c002a081c28300015080660804613001b2480ae080135d02cb9880a408000890c4d0080125bbf94010253d1480024028f90003a0d0794001402cabc00060817acd001ad880be287e44021e080002f29fb30836a6d16dc000e08001f7012940802e084b56b00009c80260806ceb015328800c08002a1080062b0072810006342614002a080044900626080c04a19e000068550ac00482f2304003c46b0ec00d00803e410005dc806c0b0e2c0024,
  0x4432380038089894d0000388042041da4001e08022a30033e880365a65b4002a08013ff00584880120806fd30101cc802a080014b080044502cd81008401f6d80012080b7c100024480720929de7000010804643bd440588080023301539c804a0aa540004203684400520800611087d68808405d6300018080015d08006a100a5610002080045d039d3c80181d5fb400240800a21001edc8018106604000a2a67e000c608073df0099e48012080006b08004c704a1f1005404b1c8002c2a4df001800800f3103ac7080fa0806e0300b67c80d208065fb006c1880380ef2e80082080030105c04c800c0800d551d3ea4802c1602040012081c9c900079080300803d7b0028f08424080006d0701e880ea0d8fb400ea184380000e6653540060205b44003404b3fc004a0812bad0007b8801e080166900b56c8082092816500001880a80801d410474d8806010000251cdcb8803e080296f002c74800c,
  0xb95c4005e2cb950001a18502c00dc07acac005a14b8f002604eac7000420827ae10008a480063805000082086f9fd00018c8012080050b011598842e0800df30873ec80b405abec00161d635800120fe64c00380801d3501880c805e08228b9000a68802a08092f30013bc8092083d3cd0003208078080819d001310805808012af000d808020080041b448f4080040800d81065718807e164e14003c08010a3099e948018085792900027c801208016db0c4cb08030080232f000ff0800c0c37c8002a08022b7000aec80360803ebd00046880aa0801391015904804008000f11a801480481192ec0026084eded0003c88006080022d01673c813c08000e302780483143e0df401d88be38401bc08013bb08b47c810e553f08012607bfe4007807f734016e080023b27108080180800209009db0802a02c49c000806aba4001c2d9b64002c0aee74003a,
  0x22e94004c08014d5027d448018091cec008c261154001c080baa1000fe4802008236930001b4800a08010790b7948804408164f5000770802a08058a9004edc8004c1c1940018d565dc0056054748001e0b9ebbb000004805e080058102bf80803c08042b5008118805008031390045c8807608007cd06e4248026225af00046092dfc001e0807a93010bd8800c0800059151e9080d22f31cc01b008331150000fc80f008088fd00129c850a08474bb000048803228f8dc0012033c700004081f9d3000288801a08223d9000154803a080059f002d60802447df48001e084d4f5000084806c1106dc01200ab48c001408ede5f000014801e08008e10038e080ae1b58840078080487900c0648030080a3a90005bc8006082bf1f000088801008000f1799a88801a05747c007274e810009c0b24f80018083b1800c4080eb6f000b40800836cbf0002e8087dc0014,
  0x801a2102984c8058516e3400a20800c9d002d7880bc02861000180833be7000160800606b984000c0b0fcc000408002950a8f6c801a0801e8f001cc08022081b6d300036c801408007f700ce248022535230002408016af08737880d20800223081e6480d2080066500af8080ce021c1402e612343800a803c348037202ff640066080f7870001988050080032b01d698807621df8c00080806ee30003ac802207f488004a0b4a9c00961b8ae8002a08ca06d0000148048080003b080008b03df0d002e304a280036a0230c001a1077f80036081144900041c806622c2a000360800b99057d24807e0800481625eb88010082344300007880d208001a513446c808008031ff0144dc8006050f98007e67ecc400221a6f88002408119e90001e08020082665d0000e0806008161450002608442080183b11c28c812208040df00ae088132080139f00221c812c091b54700002c803c,
  0x80010d2c38bc800608000a3076f98804e08007c9c5f994800e4f0a20004e080094f01c304808e2580a80026099e04f000014801e0fcda000404d37600032080028103bc5c803608042290007f08028080080fba1500804a0802287000a8480a20994d800100800107080024b08ed290080945e6800060810d3f0034b480ee031320005a0801ce11c6eb4811686f9c000e401e54801443e8850019208135d700103c801011e7ac00020800cf700180880d80803095006f088174060c7000c0264f500280cb2830001e1ef1ec001408001e729cd74804c080b3e10002ac8066081f6f90000788018c9dd28000643ffbc007208031a90019f88036044604000601f2f0005608abec0090a657b402f2081268b000a80802c08017f302d5688052026bd4004245060000080800269014810c04209fb54001c0806bff0141e480620800397108d30805a,
  0x93129700000c80320800185013c58801e0803a5b00d12c80a00803b59004854801a080047f00ed0880e808002090a86a8808c08088ed001df08010080052f06acb080180803fd3009ea080248b879800cc08009c7059640800808056d500b45080040e66e8001e02becc003608143cb00228080ea080026502d1bc84b60800edb00e1c0827c157cf8001808486d7000198801a01fbd4006c0816c8b0001e48006286c00002e080033745b874801808001b700daf480320800481026e10803c08e5a7d0000388064206130002406d428004226a3cc006e08005e7002ff880362461e400600804b13004114800408baf5500002480060827101000078802c08029a7002590809a3d392c001a080a58001255150c00706ef22c001a0f1810017a04e364006a08000b502a04880141f00000148080872b00c810827e08002e3613d84830a080f8d70008a08126637b84006c083e0e300012c80cc,
  0x6ebd40006142b180008019a48001c07f800002619eddc000408000e3020f7c8044808e8c0018080585d0014848082080085904c050803208008cb01cd0c8012025178029408007570447408274055ed800180802fed06d36880328c699c0022022f80003e63964c00580805455006eac83a40800989073b2c803008031f7009df4802411783c000601d03800308beec8007c080001709c00080022631f4003a080085f059208803c4705b0003008042550011d0804808039bb00d32080840800f4f001b488024b213d0002c509d88002e0813e40044031ebc004208043bd0046308022080701900de3c801a0811d0d000298830c12e980056a100002fadc884805808000b3020b8c80020891421000028808408077a700251080780800685013900801001f6e00020027e20003a080c8a100018c8036b630400012080375d02d3848018,
  0x80000b2b3fb0803e08425c00240800e956f0bbc80360801f0f0012e0809009de80010608009fd9e65ec804408010bb096fc4807c0e7024005c0800dc9002c44807c080064929f76c807a08016ed19e65081c0080010f0210f08048080046303c3c0800c08056390201d8800c080510d0008d080381fd060007c0802e0700c5e88090044dd800ec0e1ef0022e0806ff500065c804808129af00019c80be08007eb4c0218801808052ff023e68801e10001611094dc8036080618b0006f0806e08024790345ec801e080397d026b78803c0800a6100bf6080de080006114498c8028cc770400f0088c140036080011b011bf881fa0803091002d5c80060800a1f0c81b880481c1338003c14c98000169eae4c002408008ef07f044806c175cbc009c0a70dc00cc2ce6a4003c0801fd3001014809c08038ff00051c8018815e8c003608000535cf028802a18ab54009604771800c2081bbd50002548460,
  0x8026c90008e882580c0be802e2080dd0f00033c806e0aba40b00000880220e79e4001e039e880006080230300072c80020634480030100019102e678800608095b7005204809608064210173308004080018d076f08801808020b103f79880f608001b1032394803853152c001c080081503ddf480509a254400e201e12001b008029f3005dc0805a0800a2100623480a405c144019e080221b00374880069fb65c001c0a4f25f00000c8038090f6400363f111800120803cf7002a1c803c044e1c004e0804091003590805a0800e17002aa4805208018d903bf8880120809521008e5c80742231a401721dbba802940806fbb000840800ebf177c004826a8a400520800a6f0267308002080546b018a3c805e080341b00507080200800c6d0c0ad0802a08027e30073048052080892d00409883c8590ac8001c080092501383080184c110000420b7d2c003e07f0000118,
  0x82ec090000b4808c0800a6155c904804008020290e910c800605046000a24b61ec002406837c000e08177dd000a88812c08015912c67e0806c4897e8001e08001b1bd6a3c802a047cf800821f07dc004e080169f023e38802a0800593cb393480802c513c0046b02bd8027601f98c0078080014b04d88c805a2b3608000c63c3f0002008009770e3f50806c0847da70000388012025f6c0084083cf2f00007480120295b800341e2280002016f9c0003008d32004fe142724006623279800643adbb000240800773012f78800223c4a4001c0800e35044b2c802a080008b264828802c0801e2500c32080b40800d131bb978829a080070901606c8016080e0030059e8801a08039af000614807808013870060ac800a054360001e0800be101cadc8006080004704a4188012084cf39000054801a085600b000080804c080035f0800a6100418901040807d33000260804c,
  0x801003004840801c080cbff0001c8803808019ab007dd8800c08000b30d5e8080400805c8700570080727f95240438080159b20dd7482844cc38400a851a2d4004608001254d40188044ad11c000044d4138003c08021a10186c080120801231009eac806202f13800400725e8001a60e5fc0016080074b016f08800e08004eb0036a480220801d63022368820050f0c800120802195000f348018080d7fb0024148012080161b00992080520708240024080008304efcc804a080018d080035b04262100843504b80036097d0a700001c800c03c4c4001c08005e700444c82ae334e80045a08005d104bcb4805401b29400300810c4b000a8c805c0559dc0012103448003c01a630000a080095502c13c801e080127d3517e08002080546d00659c801e08000fb08001cf0a5da1006c27e5480022080030555f8e48018080464300039c80b608009ad132ba88090033e38004608002e3090fcc827c,
  0x801f4b0f90908090080021d01daf0800208004fd00ae1c804c0800dd30c6f0c800c01a124006c0827bab0008ac826654f158004e53cb6c0034d34c64004408024bb0b7694802a140738003a080036d00ee8c803e4f0c480004a4fd0000020802ec100ac6c80300802e3f07f30c8034080008926fbec801e080119b0056b880fc0803a31000600821208001f7016acc803422c77c000e0a45885000008807008006cd0043088018021cd8010210289400ba080023b00ec708278ab18a0043208246cd000914802808006657fe60c800882fcfc00283732cc003e06bdd0005e0800d03094a64800c080010d08af84c02a0898f3900004880022dcc640012081f8670011008030082c057000320806c218828011e0876d7d0000cc80d803fd2c002a2740c8003c076b3000984a246000a8080116f3b3a50807608009f70293c4813a2ca710002e0821c070001a4804a,
  0x8006a304aae4805424af7400020650c8002805ff58002c0805ced000d90827a52bd44078c08014d500222c800e0802b3d00a948801e0818f35000e6c8004080004f77f5a4801208003d7010680800e0630f4000608084050002f8802838dc1800260800b57088fc4805202dac8001e08000df0211ec800208016eb003fc8800c0be3400028020250001459dcf800100800bc30129a880120e5d0400b0082556d00020c80641bb064001a08001cd01d2b8806c08028bb001d50800601f0dc00d2080061f002ce08018080e6570001d0807e478d3c0028d76c4c006208228290000e080b208003fb1e468c807a020d88004e08008db00a7e4810e089b9890000508106a07c34001208011c50131a0805c046a38014a0bc7ac00f608019db001a08832a0806c2900cebc819e0889c2d000088800a0800737079c7480120803095002b2080308e0140000c0804a6b001ba8806c,
  0x8026ad04c1048026584f3800060859c870000448042080061101c5c880d296979c05aa08040210014d08044a39c58006c0800745049250800402f5680026bf9c9c003a1c47d80020080025700fad8801208063c10009c4809a080009d05ab1080180801e71000c608006080193300fc84805608000e908004a903eaf900ac0802773002f7080260800f5b01a48c80220800095034200807e08059db00218480c0055fa400b6081d5810003c8803a04253400620802011000be0803008008dd97048080462a83dc00200802c3505452480460826fd50003488404235ee00298080094d00231080482f32e00080095f203000020806094d260005e080015d18d07480060cb178002c0800af100cb80802a145fcc00220803067001a28804208022db00e8d4801a0805ed9000eb080180805d790007008004080556300d8a8803208005bf550814800408003771c632c80126d7dd80026080c6650002fc806a0ebc980072,
  0x802d1d000e608064036d08005a299f64005a586fb0000c080033b05b038801a0aaa5c00220813d8300066080985832b0007e08002690081c4815408006a1b51184802a081082f001c08802a08037c901fbb480080232f4000c02e7e4000608005a70041f0803408003df01de68800608058ff0004d48086180000742ce50804c080305900244880180e0d1800241b9960000e08002090d48348010080349100e124802c02088400c00801633006afc810204ae2800882702580624080d21f002c10801e01c584025202061000122dfa2c000208c5d8001013c5180032962d8c003002d01c006008050a100059c80a8698824000c080010f1b5eac80040800c0714a8c4802a080590300bb80803e0b3c0c00300804c55019b7c80040800e2704a3ac802408003a117ae1c80903e982c00c2080653f01acf0800c08002834b16a880580803b2302f4488042,
  0xc889b0000e0bdf8c0046080023300fd38802c080e2c1000a30809c08015411bd088802808005db002688803c093b85300003080360803bd1000d7480260800565643228801e0801d39034954800404d6dc007201c47000061cd154003808093430025e480843968bc001c0a071c001247c19000140801ca500768880100800e4b004cc8801a0803023012994800c55dc240058050e74038c26095c02e60800595075738800c98ceb0003e08f952100002c807805a76400060800727005f78803c08004490235a0803c081273f0004d8800a080075517ac3c8036082647f000798804e600e7c003c34a49c00240804fff0301d480ba4534c8002608018d1000aac802e06c5d000020800a7534798480f004a024002a03605800067bbe4c0084554e0c00ac08000fb08002ef0699cd038a08000c10800139032c89002006b2d800cc0800833009ca08186080013900ea1480ba,
  0x8018070c5c88802008016e500a928803a12519c0086080467b0004a882e2071fec002408013bb0025cc800a1c3ed8000c44c640000e0801d69015304800a0801b59000930805008023f308bc7080120801609005684808e080122b008b5081ca081257d0000d48066604510002e1278fc006c080010700eb2c8060080146f022adc8006080d085002490808c08046d50097b8807601f88400f60803001065be080ae08003290ae48c80d40ec144043608001cd166650800e0801a2103496c804608000bf08004bd0140e9006e080c655000dc4800c0b97073000004801c080046900c9e48096080abc50085b080262f06fc00460800f67068358805061253800360800125022c6c800a081131700037880b00803d03005ac88022044784003008134810009fc8032080ab0b0056f08024080464504298880a60856cc900006c829008003f1a1872c800413229400b4080011908002f500d0bd017c080b015007ccc80e2080157f1097d081529ee8ec011e,
  0x8029650a0c2c808c080202d02228c80120827a370001b880360278ec0054141a4c0016080051b005a78800233cae4004e3c269800343ea690005c7dc5b8004e02d3c400100ced3c00140c5984014a0812f13000d40826ed858ec001e080006708003e5067f990014081a5c3000500806c08006ad107ac8827a08010af00144c818e0841cf90001b8801c0801ab1050a60800c186348000e0803e33023534804008008c3006c6c801e08089ff000810801457c5180216299284008408003e531d11c806a0b2d4000360800233080044f0099cd007208100fd0003f0802006fa900028080002b1b22e080a89356d000deb55f540134080038b0044cc80103e031c007e03bb5000c20e03d4001e26a050001c080efc30001388026292a84001608000530a4be0807808001f730ea90802004bcb000940835fe70002e88044257b0003e2756f540042,
  0x10000118cffa0805c07e2f8003c089da9b00007080760803c89004e0c80080800829683c54804649ccc8007a093454000a0803509002ee080087a75f0002209859b3000024800c0276e40050c1d08c000abdc0c000320c02f5b00000480ee08005990800607002b81002608056330089448030083e33900004c8046019d880132080055d0036848008082202500029c80660239c800460ed57c0008019934008824546c029601973002be0800ac10024d4801c081bb9f001284802c08004e10077fc801c1bb1cc00020430e800184414a800520800e9b002ea48008afe3ec0024080159700347c8028052c5c00720202c8000c0813589001770802008064ab000310806008006b908008f500287100720801b2f0368b4803408156d70008c481b60801bd70011b88264188bb0001807d340000e0af18c003022f6dc00280801db3000d5c82460800c25002fb8823a,
  0x800335009f64809a08d5bf9000030814617b7e40010255c24005002fbfc00043e6e74001a0f7918003a080100304edbc801e09b42b9000018806e08af2c000a0802a6b0005e8800e080f38b001f9c80880801039164c04800208031a90152488036085800d0000ec811e12db30006e08019cf000dac84d2080c9bf00051080800976f0018419507800020806fa300089c809cb76a64001808017c9003af480125b385800341b08d000260674e4000a080033b009150800c081034900175880d805209800240803acd025c20809c0a6248004e0d3d3400ce2970b0004e05491c005a080042d014060803c19fcd8002e100004315fd2c80361ae9e00012080029300dfd4826480555400b00800883049d74864c0ea02400200322fc000c080078b06a27c803a0800cb3002790801a113bdc002a08006a3002878803c0536b00028,
  0x80ed1f0008708084b2f0c80012d1400c003e08016a91db448806c0437b001ea01d664001808004ff02354480540800c2509bc04822208441f5000060802c08007f7094378806008279a1000068806a08000e308001bb053a0d00e01b97cc0022080ff8f0002708180085ec3f000030838c0801af3004e98800c30cd400012b1425c004808086cf0004dc801231ad58004808016d30013b8802408073e50059908028080169f017c40802407d59800780ad23800e44ef24000262bc6f4004030b904006208000bf03487080ca0809299009fb4802408085cd0132cc823413944c008a3f394802b201af4c0008080091d148b4c8018080b53f000a548198080010d13999c80122616a00016080074f165f9c803e08cfe5d0000688012080139100208c802e212958003808000a708000bf05ac99005a080108500262480be93d21800260bfd1c00300800f5300157c803608001c900e200801e,
  0x8000c5080037104b281018a08000c5080068502dabd001e89d7500012238e3c018813bbd40096080013301721081842d2e0801aaa845240038dad994007608132830029e8801e4befac003c08003a908cbd4800c084384900039c801204e168008c080055d0054d0801c42001800a80816bb90007c8800205c224002a080095900991080d20800bdd00328480e42ccc5c001e0827c550009388022080051b00333c80320801f9700092080400802eeb01aa60806601a874000801d7dc025208d454b00002084de08003134221cc802493000c0018b685fc001e1077900086080179f013c4c80300803b890568c480ac12fa740006080229d043320803c08002a123f568801aaa8f7c002e0801b05010ba8803608000b5057aec805008045c700a204804c083dfcd00003c800c08017d500996c80260e1cd0003c02ba48001e25c36c00220800925006df8801e0eb7ac0006,
  0x59fe8039c081fc0007804b93000e6080994700764c80180fe89c001c01e8ac0036d4a0900042080422f0012848264080094923a71480320800ed1019e80803c4abc1800300800ffb004ad8800c0fe930005ab9cfec001c0803091000fb4800e0801d39000b08801e65240c0100c38ebc001e8efcb00002080bb5b000f0480ac0cafec00722034900002080a2950003d4801e080080f0460f080160801147011334805c027ddc003008f4f4900002c802a080023b00beb88010030138000812f2a800ae023d4402d008010c913052c81ba08514f9000198808a03c7d40056037558004c080017f02d3008050080008b86f02081aa5ce9dc014a08002e31d7bf880fc0800e75017680800a0812a37001f448024b8fadc00c008000c70184d480300803c17003f9c80380800dc71ccd6c801c0806ff70181d480500ace440052080026b5297b880ec,
  0x800e59001798803c19a050000401e2e800060800cf71c320c801409c28ab000014809a02a420000e07a32400041751f400a81f476c005c080351d00b14c800a08101a5000360802467e4f8002c15b5c0002e098755b0000248096242898003e037384010ebe7c6000de080b2130058b4809c01f0c4004097f9a400f608005810423c0801a1fd23400d008013450627fc85962846c00028080082911583080380800517018b8080460b1d2c003c01faac0072d29618001440693000100803a2b00651080180804c610194a0802a07ebf400426d5948011c5156b000780800a3d0052a0800a080049d22d8bc805008045550289048030315004005808008bfc043ec806831a4740024080790700105480461eaa28000c0801e8f0fa6208056080051b02592480340803c4f03ff8480e408024c5001ca4819a0801a4d007010804c,
  0x4222c000c636334001e100d60001c1a35c800180800259022e788066080017500d35c8032025b3800cc080bc5d0022f0804c080a9390006a880b40806d3100153080920fd69c028e0d567002ac08069c1004a7883421874ec001612aed8000605759400480806b5900108c803208e2861000038800a0291fc001e09850390000188060080015b08001bb0120d9000208010f1002d14802218f21000240800b11052008802a080163d292bcc80c61229880002080037155072c80580852e7f00003c8030080016715ef94802a0800f7f00a50080360689f400300800c7300b97c80084a32c4001201dc0000820939b9d00000c8024080007109c87c802408002f9080031d00981d002a0801073027d98802055bc2800ae2cd98c007c080035f750a1484ee0800c6100b96880600808015004fd88432c28d9c000a080019101b1b080061bee8c003c05a5dc0026080ce4d0004a0800c,
  0x800ae709aad48018bb537c00a20ab46e900000880220367ec003205077002e62de9ac01ec08076b500126c804418d184003a080045d00747082e405e898003601ff8400700800b51081654805608008cb0133d0801839110000a60926c1700003c80020800293019130800c08027a70014d88022318ce4001e01a98800360e790c000808000e9080018d011865004004a73c0006082dafd0004b0803205a35c00301cba1c004808011ef003dcc800408012cd0da4b4806203f0b00076080ddf500783c800207cd0002ee4be30c077835d44400061af0b8005408002a52c2380801808026b30046b0801808018d116de2080082f6b10002808057af004740804e080644f004f5c80200801eef00d034804e0803d210024288004b31840002001a3000006038b9400163fd128000808453470000c8808408162370001d08076080079d52173c8008,
  0x121d70001ad4225c00424f3d38001c08d3a1b000060808a230154019449e07c016e08c632b000028803001b9c800880809b1d00d218805008002931a0a288064080001f0cc9308078026dc000120801f99052d0480aa02b558003a080033716290c800c0b3d0c002609b2d0009a08002390113f4803608024050560108090080098f31f1d0804208077e90100bc80ec48091c013c0800bc3001734814411e884004e190d88009802a1d80030080a43b0050f880600800acf002de8807e0802195003fec815003361c0016080cea5003120802408090c10025c880020950601000014806c73130c026808000c102c52c80b008224f50002e480580e41bc0020080044507ad8c8148081eff10007d480ba080008316d1488054607e90001a0805da9008f74804608001b70dbd50801e0800abd10ef84801a081dce1000280803697dabc01020811197001ed0802e0405cc0104,
  0x373c800600201d800840816811000ff080141646080046159ec40014080357b0012d4802805051400360801a3500bda88026081d51b0002248058080008b08001011ca3f500360800833006e7080360801faf000a74800e0446f8006c6e9dd00076b40534037e038b6803320800905006b6c8004a776240030122e4400200804aef017eac8012082b3930000f880061c6264002e8a67b00080080241900353080b40b2f180094080078d9704a0805a0803b1b01631480020806817001f28801601eb4c00560800359048df081da0801e0b004f648118080e6210001d4802c080079d360cec802a01e140001e08002510098e4809a0803aa90018308090085578700009080ec0c14c8003a080030508006d3004d05025408d085f00001c825e04ca000010080061703732080a2080022321f6fc801e1a21a0000817b3d00046080005303267c807a05c0f0004e0800c611fb3148052,
  0xbed4c00d88bbbf4053c08003b308710481c008000718b104c802c08418f1000134801208050d50333b08028084feb30001e080ea544d34000e05b330000409a1a1b000018800c021b700012080064900b5d4803203e368003a2f1f84000e78828800120b299c001c0d9314005aa098a80018081e5170010f88026080ae4d00401c802e08000ad024c90801a081885f000db480a808020650303ec800a08002a10181388014337810003c0801505043a788076080010f0800517020ae50134080151f1b70cc80340800bb7007a1c806e0800f47045880808208003f1037adc80020803805005cd8846208013eb001eec801008b8dbd00003c83a4599224001c080201d005064800c10b1a4009e02a940008201c05c004e0800a1f007b60800c080099b006d38802a361ddc00020806a37004f308006080005913bb548022080091d02baa0801a85ae9400340fbae400200d9c640076,
  0x80033d004b3080480803a51001860804808299810009308002081d3b90000a48036087702d0000e0800a1f1424003857865c001032b89c009e0800985004cc080420f67cc003a5c1918000608086d700110481d608003b3341a10807c080006d080009702fc2900920801c1306b18c84c8c1956401741a3ffc000a08979c70000a8801208003b3004ecc8042161640000c090b28001e081d61d00083480a808004fd0462848042628f9800060b50a400187a23d400440802975046c048048080aa47008bcc813c07f47c001208001eb8bd448800208019ab00399480480800ef90013cc80120831a1d00005081e408012d1047958804a1060f400240802231043b44801e0a1528100001080cc1a81980016363954000e08002d70e62708012070a8c003a080007f080019129fdd9006608eca40024048ce4000e10000177dc8d8801c08038d700339080184b4e00007e08bf740018,
  0x4e68c000608000e501cc488058080224b000948808c08000a308000c1055a21004e29674c021a080009543929082783bf06003dc080008309ae18802a086ac6d00003c80021c67b0001e08324e30001ac801c080890b0062ac800c24743400261837d8001c02e20000a41205c80016081386b000984800608000a30b928080440800cfb009008805e03894c00a8080017f2d9f9c801e033f90002607d7ac0010022ecc005012543400ae026dc8000c01cd90003404dbc800120800aa914cbd4803e09d53800120800e4b018d1c80700e5c140102080007f080008303eb2100f80800ffb0030b0805a080580300c9c486b808226b1000084805602aa600022332814002469570c001a0800dab00a0a080700354c0000c080018508005a700d7e9004401dfe00012387a3400460800a574d6250803208000e904a43480b2345ca8002408007450056a08018,
  0x8000b504d26882ae0801b590462bc81de08098050068d080cc08059f5007ae8803225519c002a0800c9100a6c080220c90840002080f7a50001b8802a0808189000454807012c51c001401ca8c00400514d4000208000ad080032901470900e4364e5002bc0800751003768801e080010f0800745016b25003601e750001a08009f700335c8018517e64002a0803173004e5880240820ed3000190807095acf0004e2685cc005a080118301d10080bc2b58980070080009d0217c8c00e29bd5401188abd9c00d8080429d01541483d40808939005c44802a621910001e01a9a4003008d385500001480d6080188507603880f80830505000448803007ded801980800565006da880fa0f3c9c001e102fa80036b2c05c000608016250020408078087c837000090804807f44000680813d47000490802e08001910800283026d55006e01a518002a6b631400346b52cc00a4,
  0x81fa11000090801a1fef7c0096099edcf00001080283f1e600002080245f0819ac8028099f84002a080025f01f39880240261f000183a5300000634aa84001a03be40004c02d9d800cc08002ab0120f080b408008db0107588140080036d0063f8809a080dd89000f6c81dc0800f0b00254c80fa0800d014ba0f882ea2150d4004624b508000802372800180f9728000608045bb009a34805208005db0147a8802c023f20001e080029504831c800a080e557001fb080860843c610000bc80160800d218883a8801204eaec01a403a464003c52ec9c00140dce140036080327500256080580800043080006b0489910348080107302d1e080620216f40006080023315cb30804635fcac0044080037305a5a4805a0a71f25000008802436c2000048080229d008cf080281bada0005006e780001e080010d01a2ac80be055de800140361a0007c,
  0x595a3400804e6c2c00705c40e4000c365eec002649f0d8001008028df094c38805408004070073808060078cc000744c63b800880817b990004388002080631d00036480c60800685002ff88018080083f336a8880540c2c200004080258d001ff880c0080230300c1c880240bb3500096cd071c00480a93ec900000c8210080001308000ad40d2ed0054084dffb00005483560822b470000e0807003138001080b1f90013426dc38002e080786100afbc80560445000022081888300057c8002803108003a0800e9500f27c800c06bcc4000e0f5b30001208018c10019cc80780cbb6c0210081cd990005b480460803b7b0298b080140219f80084080155f00cce080a80807217003bb0802202ace405a6080009d91b54080200800bcf0cd400802401b4e80010080017f4e84488038032ed8000408dc4cf000060804e144bf4004801db740012,
  0x802ea50004d48012080262900d638800c029790003e0deb24003c02a6040046080102113b3f080140252f80004080490d000420802c44d7b8008e0800ffd0238a48300c9a7f4002444ab340506091bf8006c5a238000060862e3900014c80a208001f707fd5080280812eb30001e08020055120003c0c0b18004208005811d7df4803c0800751087ddc800408097b70025ec8020081d6510017148012080016f0edf4080280800c2f1dfa90801a10be8400d80800f9500e30c807c080002f080003d3f9025000c0a5924006202871800600804819007f88801c5f2d40001e019aac008a08000df04a3d0800c06d908008008006550297e8800a080061718a86c801e0800d3f0b0838803008103db000ee88060258888003808000a7080011b022d09014a01b2740666080006d067d3880dc080025f007ce0805008294000166241d4001408dfe07000014801c080055d0065c48054,
  0x6c382c0702080ac8b0007d88096110d7c00300801349076084800408007eb02150480300801183005cf48066080037301651880140803f8b015e908010100005907b750802a080025f1d249480120800bb919db38803608002f90069e4807e08000ef038130802a080954b000cb4801e080005309eb20800c364ed800080fd1a8006c0800c5f1311e08034035d78002a08000590e124c804a9cd7f00046080033b00978c80ae085c76d0000488074b138800040100000b080002b84420100a238900401e6080043f2cfd3080a42a8338009008001eb43f3a885b6291f6c003608d0f7300003080446433880082080684500c0248008080bf5d00094c800a080083f271500805c0800265009ed8800a080e6750006e4806010fa1c001a08003710235c0807e01aa7c003008d4519000044803c0800e872a16ac800a215da8002c60850000780610f0002a35318c00460831589000210800e48865c0004,
  0x30acd40054080878500a20c802a08001e7015f78801a0805e4900044c801612a9c8004808007db03e0e8808008019db003aa8804604b4a400f608006a31401008020080015109e0c080282600700008080003b043be0802e0a932c002c08268eb0005748028080775f0006b480a202956800aa6dd3140030031ab400d60802a73000b5883aa07c5c4003a08000bf08001f303795100500800a5700173080fa081c0c900020480a233655800e0039098005a9db04c00ee080380b07afe881ec030270009c0c87a8000c0800eb1015d20801a2e033c000caf58fc00040800cf70041f48012080135d1c76e8806003f648004808005c922af88803e0781e4002a08357df0006f8804e0801f91000ea48006cc5e600048026cf00028080002f236b80802c080422901afc8807208004074d331480340809c2f0035ac8062496fe8005a019ccc0096020158010e,
  0x23be60004a080229100568c8054080058f01b0f4824a080052703d710806008058a900759080b4091add300004880321003cc01080dcf7c00b8080bbed00066c802a4a02b0001a08005bf13c6e480b80343ec000808062d50003a48048080606500794c801008004a907e14481f2a423c803c2082df8f0000dc8052455e8000080801f0f026ed080220804fa5000774800e080021d73025080340806d7b000348802c080120d0028108004352038006e28c28c004090d70400f60800107019b00800c08008e1029fb880a20800e87001e9c816a082386d000290812a08185530002f480441233c400640800aed120a5c801e1f3bf0001e08e0bc000e080c3ad000f5880640800151021c90800e080280709118480700fea9c00087c5c1c000a080095f0df7d0804808015910221a080c2b6ef4c05c817a84c00260805a5b0002c0801208e959f000014800a04cd880008082201b000068800a,
  0x90930c0086080042d004610813617b55400d4080112d1337e481bc1cbb0c00e2080018d00984081b61fa4cc005c039e240040080206504f6ec8036080253d006ab080b60fe68400180800ac1001c54806009305c00241826e40082081af5f0019c880320800c9d0b15e4806c08001d3009974810e30607001b42566c8006c08016390245d0802a3105fc00320a0048002e0800053108dbc818608002573b32b08048040a40007aafc7cc00820802ae3004a28803807b86804c60800053069fe48008682e64001c080b885000954800e0af54a700000880120cc8bc0070080147103554480260d20c800540ecdd0004002cc1000380806811000e808046080023302082c803208005154437b0813e02362403401642bc00440800abd0098cc800abb6fc8004207ea5c003c03c174007e30cc00005608011392c6e4c809a,
  0x285a8010a080017f00cfdc802e080aa15002688809c08070ed000a50802c080010708002230a2929001217ac4c004e080238f022178801206fca40070172bcc000e09e172700000883e2080097104113c815e075cc8000a29a6fc000c0844eaf000294802a08021fb002ce8806c15db0000a40a28db100000882bc03d4400042080ca4b00012c802c0815b400184edb4c002a081c5dd0000a080160800a67013134808c02ca04002815cf54001e0800e7138db70808008002f508003c700523100780800949001ea08058074790007a4453cc00820811db5000168803229d6dc013631b7f8011046fe5802c21cdf3400d20800013080005371a121000208008bd04a9d4805817883c00540a2bff700000c801a08354890002b0800408165b90011888098080058f3ccb18806a16236c009801f214007002c9dc0056a1baa800040800025080035924a801006e080402101cd748004,
  0x81ab4b0004e080380800ffd01d5908030081bd99000dd08024080fe09005b488040080569b00607880740800133080063d011f61000a4f2564000c5201ac000803b9240054081ceb90005a4808403bd14004c2e2bc4020008124090000ec826a039e68006623779400d0080136d001a7c81b2437ea8003a080089b009c9c815228e920001c100022301657880d80e89380008080194901adc8804c080017f09aad08048100001f0800061090601002a01f3140014080013714a9dc804e4a30f8003c0801837054fb08052032e8c0132080eb0700088880747511800024451528001c080002b060000803e051a54011208002f506aaa081320847a370000b483a408004d51449dc802869237c0122080090707be20801c047b08000e97f9540022080163d00664880a46bf5c00106080051505bfec809606a728004e01fa4c001a034dd800060801f39019fe4803a,
  0x800329155b0080e208003fd00585c802608000b311e79080100801a17000930801808001855ae460805a0801163010b0c802a23a9d8004e0801cf3009c2480fe0806caf0119008318080055d021310814e0bc79c015808125d1002fa480600800e170012c4802e5516e8006e21b2ac002e08006df03cff0802a080564d00762c807881d5fc001e2a6f30001a0441ac004c0803d3f00b8d480e4141444012026bd94001809afd400140822145000bd4804603d848001a080004308000b339c7550096080080f05a89880300dc508000c04b320005e2b1ff40030082a9400980800649494624800a04854004c2080d7090001d48246080031d06c6f0801ac20fec003438db3400620808cad001e50805a82661c000a0800053062a48802c0538100012080078d022264802408e36d100001c80180b0c4400420800bdd04efd080240308c8001003a9f800e4,
  0x80ac090019d48074202364001608013492f79c08062080028301df2c80ea08edf80082155844002a08001f7007f50836624201c01341644a4004608006a3011eb080508d6d9000104d8110003622179c003e08006ad021d5881c008001f31874b881b0080089b5f9148803c0730b000ba0802e5b09fbdc80080803145068c6c800c08000651238ec803a080392f033a8080f00396600014d3c3e80052166c14001e05cb98000209a994b00001c800c40a2b4004e309ca0003c0802b970343e880300815c1f0000c8803c080013700d9d08564080089f0395a8800ac5439c001e08000671b96a8809e04f30400f07de1a401c80802dc7001d8c80a007f17c000608002b304d580801e065f7c004e2da3f8005c0800133123e50801c080059f1906f8801e827b8c00862a8e9000121a773c0084440b540034461c64006e,
  0x205c4800460800025495d8c80ae45c000051601cf8c03b60807a5700212880401b65280032080037102483c805281bfa0005a0805a5b000d5c800e020110001c0801b4f1bbf58801e0801af301a60480060804e2b001d70804808046c700a50080120800fad1f93a4804208012791d69e880240800097039d50802c0800d8b3c4738804201a11c0030029f0c001608006cd06d128800208003f5812bac80a8075f4400220800511035fd080183d36e000240fd218007245a8840002080014b40b190805a080289f01408c80280801b650013ec80500c103400580809b17000954803e0800dc9002c60803408016d9001638843a080121d001bec843e371e2800be0809ba70041648036080003b0e406080380801ce1001450804e66428c00103479f40014aa7a54000608019fd042f408028080035b08005fb004bf1004a141d6c00a001fe54003601f9b000860334840028,
  0x8000c7080041b013f4d009008c993d000094800a08004a900570080c8050d10031e1cfbf4005824c17400bc58d96c009c03554c004213d990003a029a3c001a08092cb000428801c08004a377ef5080de08137e10001d4803c0260f400ea0800bcb312558808c65fff0003608063f5013234808208016131f2420803c0807d03009d6880080ca918004008009e3003af8803832b1a80094080001d0800133482ac1034e6a0ee402420800c950a50e0818431684800260815a990002cc807201f958006c08089b900023080ac89d408000c080cbe9000ba080420508d4002c0804db3000c5c800641a2a800840805c4d00193080580800071080009d02a301004a21121c002e22e570002a080a37b00072c802408000c142348c80ae08026050015d88078080edd9002b38800cd2dfb00026080032905606c8024425e1c0022080b867000558806e2089dc004e08018df009c40806c,
  0x8054df0178048112080ade700382880d808014a106952881da09534c002c080170f007f3c804608025cd00b760801808000430610b08030b478f000080803fd30440808036186c0400a8080020b1e58fc801e035408000c135f700024080283f001c18803608012b300416c802a080365900d79884de0801c730008ac810208284b90000d8804201f134000e08083290005a880660800335372fbc80480fa364001c08000bf08001910ad82d000e0802a55000908801e08017f5009ba4806c0808d290093648006081c38d0001e8801e080085900a3cc800a0803871000c78803e0393640018037b1c00ea080427d04e7b880846742600016080017b08005d500fc2501be08003fd017978801e08205ff0015ac800c2647240040080aec500af7480ce019e88001c080157d0a0dd0801811b6e000960af6ec00f2080018508001bb07273100040800293235e4880ae08002d7015714804448dce402080f08ac003c0800f6b41724c8014,
  0x8000490e5f2c809808004cf1365d48004080049321d404801469ff9400100801d4b006fe4801406e51c000601b878005408004e100d5d0816609a7fbf00000c80921881e000d80800b11020390805a080052f0383fc811e080475d0012c0801e01b24c00361a99b8004a034484004c08017b90065348128b9e36c025c080028d011cdc82840c7d9b900000480343630e4001203ea90003205847400160cfe40002c0801b6b007048800420592000020ffdfc003c022ccc002a088b7e90000b0803407534800ba7aa33c00de080080f03811881be083cc9500009480900801e4d0071ec800a139c38005c0801741014e90804008011d10bc1908038080035501a320801e093bcdd00003480360eb9b80018080092f44e2e88046024a7400d20808ab500100881880800b4702c24881c604398c00c07bf17400fe080022da4b100802e2beabc008c,
  0xfa24400181083ac00060806b39001db0802239429c00120800c7709a098806e0800e9b000f348028032214022e068a60007209fb34001a33cc2800e408125a100038080422036d400122d96f8002e080581502859c80500810d530007c48084080042701b0bc8016691ae804b033bcb800c0080512502a70880d80800ffb0cca38803e0ca58c002422193c004c083b46d00045c806836659c0054049a5400160809ac7002f2880140800f67002b90800a5408c400441e614c0078081718500052c80120bf2c000365a400c000608030fb002be8800a053afc002c0801529000b3c8042080317f000578808208026ef05141480bc0810f1900050c81a808021950acf1482b203f858045e0b28a4006c0805c1d0004e48010080008304f19480180d97f4002408016f701d49c801822a82c004a0805a13000748800608000d316847c8040,
  0x8029230009f0805408021dd001e1880624dc1dc007208d880006c0800a6f02c9a88010080025906e7d88066080076109135c806c01e324001e085038009608023950528cc80060e3bb00060063ab0008402f028037a08024410b2abc807e4927d8013808009ef006ce88156200254000a01da48003e0805c39005eb4804c0804e0b00ec0480da080160f001ac0807801fff001744cd948000408001d300a9e0802c080438d00545880ba0ed464006a0835c110003c0800c08029bf0010c880444469200046062214002c0800aa9092a44800a2c3b6800540819907000c0080ec080058100a768816208004cd0112dc8132110f00018a47f5ec00540db354002a080addb0001508042080041b89b32c801e080149f37df708036025efc003033342c02940804de100776481ec101c7c0006d74d08005c024ca0000c088a8c5000058807e,
  0x1cc780028259d880156080358d01b74483120f2e9801ee9f2e540006080040703ea70802808004c70c8520800208249650003ac801e076520004e08003fd00a31c80160800095191dd8800eb6e9c400600806ebd00a5dc814e080b0fb0073e083bc0343780046096dd40020060f640012b80088002a08004ff00388c800a0802d6100a6508032080908b00ad54803a0800aedb842c880140809a0f004e70806408001850216d8806c080076d10425080746c6748000419e000002a472df40048080810500bfdc81be01af2000dc080008304d8f880aa0800e2f0d471c82d60811c3f00272880ae3f6d9c0372080033508004c700b51900842d9ee0004c07a298001e08f15e90000248006b11a400024080002f08001cd2bfdb9002657e444002e0978f0001a080446f00224c80181429840010080064d44a8f4809608003cb0794a08048080015b442ef08002080bcd5000fd4805e,
  0x2c1f0002000800097080011b5ae901012c08005650180f8800a09a820500000c803808003f150ba0c8004080060d08b8248012106b4800fe02949400ea08125ad0014f88004b433600044078848008416cfd0021c030d2801b01ed20800100e8c3800120800139080041900c265005a08000710f24008024080fb2d0034c8801e0a9374005088d00c020e08175730003c0801208006830761ac80062666d0005a0a6b840128a22e3402d01dd8b4008a08002656478488096081d1770002148018080049d0e353c8010080a53500255c800c08000e507dc1c80c008057ef00eeec801a02b210001608b1c4300003c816a08012fd02399080242dbdb801ea3a1c94001e1d9448000c08023330a73a080184e7fb0000608019c701f6bc803035673c00de6422880026080061706be2480180800b510624dc801608061c900e8208024bd67f8002a08030010062048026,
  0xa4d180080080033b007c8880725160c4001001c2b4003208001eb0b8a6080400373e0010a0815841000bcc8252080c9d9000278801c035cd000209cead0000408006a3003798805408004270c3240806008001d3010800814a080319f002ff480aa0804a89004c28813c0800bb900a7a0806c080008908001610bd4c90026226a140174080770501220c825e0801f0f0011d8800408009c70084908044080195b193e5880525fb7c400021f27600004a63e18001e0800f31006bdc805a02d8b80110080a64900741880402b78f80150080229f010248802c11ef7000369500d4002a065f90001e8cff3c010208004491cc6d0802a08042dd006e3c819208079070199488070028f98001a3a4224008e028908001e080c0bb0005c4807e081a305000f3080de0800ed54c7cdc801208008ef012c30801807c3200002192f3400a86af6c400281eeff4013e,
  0xbc6370000808002f533cd4080521d9cc4001408005a7006f8c804809e47c002808148df000eac800e1c0b68003652467400305c5d14004e035c9000c0080afab007df08012080233311787480ca082f6d7000258800e03430c003c0808047002d34807e0800e210059d8805e20d32401aa080156b00223884f8083590f000048800602af24001e080eea300048080c208002cf010214801c0801b05000f3c819208011273220208032031edc000a080020b0c5118801a15182c005408003d734c2648172399618002602f83c003a08003f50743e8802c3b18b00006028a2c000ca5a3840022485f28001a080e5370003d4800408024cd0dadfc802c0802581002f8c80c4539ebc006e085f1001360d36d400b4080068501f7c480a46ff6ec0114082baa500023c80cc022654019608202ff0000d88014076540000a080010f07d97c8012,
  0x800dc900232880441378400082080035f005c648158079f2400300800a99003214800c080d1990011a480240800a39083624806408060e90002f48002080a72d000280800a0816a330005dc8032080340f05f8e880a8029c78007c0b67c00006080056503290480f208003130138d080460800bc301a8ec800e0803bad001ca8804c08000b526e8f085cc08014bd001fa880063133dc00ac0802065000aec81dc0801511000a94806608018d70037f080043fbe68000e086e14d000034801003261c00a808004ff022f44803e08180ef000100809a0828d0900096c80966a8c60003804eb90003608001cd2a019c8006052b58004e0c3edcf000004801608000c1015990801814d3c0000208002c5027de4802808006230e9a8480180675cc003801a8c4003a0800a3d00dfc880fc0ca9e0020a0800c310036e48122c74de800580800b5d155568800e15bccc00b8045fb402f4025c5c008a,
  0xaa0a2c003c08013d9002a7480ae08006ad00249880d0080047f003a9880da97997c007823b28c000408d624000c0800f430079bc801e3d12f8002c73ddd00084080161900962880dc0810ab70002d080ae2e26b4003c14c76c000808000fb0214cc802a0803080006cfe28400ac1a6394003e0803f0b001648807e08f44bf000014825008009f500447c8098080e7c023408009f72c629c81f6b8f4e8002608014e30021148010080828100024c80180801867012f9c802a834ca800680800cfb0ecca880d0082dbf30000a8806e9c7694007e08001f7080038b022a21003615fe2c00100801d950010448020028e74006404fd94003008146cf001134807801b30c000c102e1c00120801f51000d8080060807859000234803608162d90001c8807208312c50000e4834808059b100932480fc0803f5f00093c80560800683163e1080640800049080009d03fa99000e080824900808c80e2,
  0x8055d900636c80742db0b400420822b67000460801cd097b8009247e98400ee2d1998048e04fb940202083af97000108802a080392f004dac805a11460000300809d5b000ae08042080026901cfa480020801ca3000ed8809a080334700c324800e48fed800181ccb08003008002230752d8805a02317c00be0800265140b68804408000a302fc80802a0dd98c000a0854a21000078800208001330263bc80660801459000f68804208016bd002b348022094c800050080394d0274a08046081941b00009c80ec0800bfb00e98480700880b67000054827c0801db708529c819e080033d1ad108842601ab5c001201efd8001a08002810087bc804c082feaf0001bc8018d117a4001a0800fbb035fd8807e5ed68400220800df3001698801a0938ebf00001480b447f98c00040800745004aac80080803a6d01a4c4801c42a824004a01c89800060800b57001e8c802a08347d10000588006,
  0x6b12000dc08059ff003e588264223320005008008830059008034289d8800440894211000070805811a8a000a8179e50000227da44000c01b6bc0052113490009c0818fad00124880620589b401cc0ff78c00480800683004434802608001750348e08004080fa510003d8804e088dc40188080033d00f23c8120080043fa2f0bc803c0801391043f1c803408035bf000e6480ceae4bd0006008005170073108028c5b620009c0800a3100b478803e39a7cc004c02418c000208019b500325080700801c450f531080a8080187d1681e080681d67500394080b8c10053e880362cba4c0006080016101c6b080120800a5700df44802a2c66b8001208001cd1c0d4c8006080052961f0c8803c08075770014108018080b417004b60817c6066680010047b3800b0d748f800463ab90c0002047638006001fad8001e080048b012a9c8028,
  0x801e4d003360802ab494a4007e08014b10b2110804a080067f01681c80960800067080019104c2b100cc080030108004b100b63900f4bdca5004560805a1700084c80f808c2693000064803c0c254c007608005090eb0b0800208e441b00001480300804e9100052c800608001250180a0804e0823e2b0000ac801201b9e0000a0800d4f03b13c802c0cfaac001001d394003c08001c905904c80180800977d63b24805a45a87800320804adb0011d48010182004008c1c9774002808001f314a7bc802004da5c01ea083f6230001388182c65794011a03f7000276080a9a300cf448084080909b00b224800c4e4cdc003a059580003c0800455064518828a7e7f9c002a08070e500052080880a72b0003c080010101597880080b75c8000a02211c000608001f30c0a988014080d1e30002c0803a1660a400060800c9d0444c0806079f38000300803119000660803c08a8f5b0000188044,
  0x800acf001b0482e208000d30148488054036b60001c0487f804a60e6abc000a8322a8005c0800829d9e070802e080035f2fd21c8044080051b09f04480d6080055700b94080060804021000dec80847d6e8c007808033fd064adc800e02f560001e03ee94000a0de930003c080041b007ea8801e0803e2f001104806206caa800121fab940096082334b000848800c824ef0001008072ef0006f08002161fd4002808149f300012c8098080009701961c811a0801645001028823a842e6403960801bd100cf3881f607620c00369347a00090897300007a0803457036a5481360801a230a8060804e08009550035f480080c0c4c001c06834c001408000e909326c807c0a9a64003007be94002a082491f000198800c881070000e0809fc7002894802a080004f08001e7033221003c3400a8002a08012970017a4805221f5d0026a5a8f94001e,
  0x8005db040f6480d0082dd8b00030c803c2894ac0026119c30011ed808dc003258aff0000608002810078148084080074f020d7c800ac6c37800d80d2f48008408000e508000e903e851008019c09001920800b0310cf84801234ad08000a080795d002b1484983d61c40078a52c940014074ec4000404be7c0024087204008a2acfa8003c0cac50009c6e104800600804e05001b188026083264b00059c806423dfe4005ad834b00008080009d0800191064a010052ce64b4000cad151c002c08002093486bc802808008db00267c809008007270034d4802008146a5001e94800abbf638006802b748002a080017f0c063481d4056a5c00220a62a800787d4c78000808011a50303b8800401c3500038081d8b50000a0803408029c30006d880240800277151b908048080026b2a22e08098080199701edf080a601c02c002c,
  0x18fff000060803ad500d55480540975e3700000c80b60800e1d00f230806c08001b102baa8802a16cc5400dc08002dd05c79c83c002925c00126084780336080008305ee8480328310080046039b34002a082a1190006a880260806f850017848052029a48009e08021a1018de4801201fa98000c06a4f000163df4c4003208003710082c08006080072700aacc801e1cfe6800228403cc000c0800f25002154810a1e04d8000c08003c70261d080600887c05000070805408407050002d8803a061224002a08001010138c08024082e7a1000288800602e71c0044080018501f4d480060812e690018688078080c59b0008f880d808000590800125040889027c21ebc003dc081258d0013c8805008032b7014f18800c0827a6d000230800c0811a3d00297880463609b40006080a033000660808c08002b3021ff88016061bfc000823f0fc005a1edcb800044aaa50006e,
  0xc385c001cb02104002408006232a78fc800e1babf800241737e0007202a574004208005cb4c382884ea08042dd00426c8066040c3800260800fa70241ac81060a7e80000804a59000fa08001d300ca8c811666431001420809a0f00419481140809343000804802a055d70000e5fc834004c0800c6d04b21c80300800d2b71e11c800c0800f5b05841c8062080079f001f60800c871978007208019810008ec802e0512e8001408009e3006c208160080021d02d72080480807901003f30800eb2df8c00181c4a74008203ef4002722f3fd40082ca873800740802c5707add0817a066c440024114c440042530210002e0802ccf03431480663fe388005c32075003960483ac004219c2200010066c00006cc449b801020802a8b000bf4801401a5cc0016095841d000030805c0c38c80004,
  0x230e44000608005cf002a608042086ebc00a40801c9902689c85340b4dfc00461fb4e00030d48380001851693000260515a4004e08030c700e908803408000490800097c2010100ea080916100356480fe080062b00fcb0814e033294001e080006b028998c024095392b000030806e0800fd3015d0c800a0807a5700222080068086a400320849ba9000310803c26d6b80088081106b0016f8803c080823f008610806e08004cf387afc809a08009a9002d608086042f94015608016391b8398800c08003290800623005c5105b2036e840078466b9400121800011813568804c01c140000601a34c00b408011151074e48012a7107800140803c5b005200802e032f1c00a8080aa710009e4803208000bf05a7108010080380b006e70802a0c510c01020acf3800561681fc00280819de100057c804e08003d1061320800608052b1001d94806008ca5890000248024184c8c0104,
  0x8000e5080020909c901003c080020b080052700778900480804d27004de8801226e65c00260807f6101145880723c583c008e08006df0021a88018080039750212880065f2bb4006c080010108001af0337ed00421ae770018c4d03b800a40803a63001910801e0801645041c9c801608005cbd21f6880ae0cf744006004fb3c0020032bac0028130a1c004e4c17600014080267b01e7a880640800a7b02a3f0808a01ab7400140ca4d7f00000480700802eb1004fec81760b01b800ba080023b0441c48252080e93b000430806a3bb1f40122080268f07d0788034080af130008d080480803a03001740807e08c806b00003c806e095e353000028801eacdf1400160819051000180800608000c702ff6480a2a97130018e22a78c00de14a89800ac080025908003fd007e01000c2fec08004e08022a300069c80120800611cdbc488068020ee8013e0803b9b0005748052080063d098088807408140590002308052,
  0x3e0f8005a080266f020a94801808006559ca834802e0d66c80096080069d78fd5c805001c37c01720811fab0001688086ba916c01305d8b5c0020027d6c01ae6607b000a4080058f003fc8808a0804b0b0069c4800a01a880003e051a2400e40801dd7022e14805a02c908003008000e92815b8802a08349930003c4800a0800a9956eec0805a080006731922480f6080335f006ba080a408005c994bd788142080040f02139c82400801fbb001644801208019450058b080200814b01002710800a080ca93000654806e08024f5001180805808003050ff450813238f3dc009e0806485000d10815c118ac801681d2b08008a08328910006dc80ba0327e0000a08067e501ef0c8036088352b000060804a382dd4003a08003ad08d10880120566c400b00803f6700163480280804a3902337c80aa08000a707f73081b608001995af61482be0807ba9002fc8801c14ca90003c0800f2521d578806c,
  0x8023030040088008056248005a8d95b40066080476f0317a880ee08009a38e96448012086f49300013880cc080044905fc4080bc08007bb07361883f02647a8008e0804859001d4c807a21d9b8001e061214004e024400003008135c5001ba0804008003770053a080668affe4008a0802c5900054080200a610000367d5844006a08329230000c0801808000b307a550803e02d6a40054483cf4023e44e5f000060800a810eeb3c806018432c01da080fb9300015081620800a21c47694836008001eb296a0c80023288e8003c080027708003b9011231001808021b3013b408036022db4003c568ab4007e389ba0000601eb240018092494009a187cb000380800abd03b7808060100003b5d97c0800602a274004602cf880020080020b940bf8801e0d148c001001a82c002a0817fad0004388018bb65d801e01d7ac800b0,
  0x8088430007088030994548001a085822900002c800408012b907958480b608010c109bff08022943f8c00120800f0d001db880143d42600024080061f107df880220ddba4006cbf8efc00485cb1ac006c0801ca30f2d3c801848f0fc000687ceb8004e080e2bb0010d4803208003054b8a2880105fc7a800749d7150005e079a4c001a08002332450e0806408081310043f884880800aed05147880220800305a49cac801202a1e0002a0caf5c002608003f51eb84084b018aea000520803d9100078c8006080bed90024908026080044905743c800a080680900d1708020037ff0001808001850219e080241835f800300802f75005d28804608011c504cf5c800e0b45b0010c080260f04a7188036c277a400540825e190002048098081c3850002e4812a45e6a000c0104be00012038364001a01f3580028072078009e28fc3c000a,
  0x805d3d015db4808e0a96b000380818e7d000280809a222bc4000e081a0a70001108016080083300c51c8036081a32d000228800e0807aed0049e48096087a3030000d0800c08001af025d7880521a21f4003808d3a2300002c80820801949001aa0803e17974c002205dd20001a4c7e1c003469156c00060701b800a20800fb30235148012d6fe3001c808002f501b54080500800f6b002720800608010390217dc808e080017b08004eb01dfb9059408000958f601080e0c34df0001e0a5904004006258c001819e1bc005a080040f00a1d0801e0803ec90448ec80620801981000af080820803b89001cd4803e80f690000a0800ceb001c44802008009490022648022080279500091880860854eef0001e4801c08cec8100003c80267ec0f8002a08001fd00b7d4805a08004cd0044c08102080387100ea5c81ec11a4cc00ae080023900b73881a408027c10010c0827c080a80b0012e880700268080198,
  0x800e2f52355c821402f51403420c7620016e0802b4f00246c807442b60c00720806a75000218801802b0880034123720001e502ddc002a1800007555270803c080109100a8d8801e5b887c001a424ef80010c3dd58000608003b300aa64808c07bdcc0072484dc00082080013301113c802c7e0794014a09c290001808003b90f682080fc0816a770005f8868a08109630002ec80600810ab90009648042088a03700005080280caf8000020802135068684801e0acb400010080048b0e32e080540815fd9000228801208006bb00218480540801ec100176480060809c5f001fe0801441ab1800280800e59006f18805408001cd1cde8080809f2480006a081a17300009c802a0804e950090d880200be0a8005277c994002c4fae2400103f731400081fedcc00282540ac009c1b6c2400c211c96003484d9d5003a2,
  0x8037a900514084fe08001990677a48054025b44006a08008bf4b84d88014080228500e120804c0800d8700292880360ec06400020859f450000288028080cf6d0065b88018080011508005bf0164e90024080bee7002fd080140801b910022d8804008020fb002fb8801a08085e10001cc817e111558001208012c13cdee4805c083825b000544807608023c5052cb080325a6a54000c080079d0bd5fc802e0800257112e788060a672980008080032900a3b880160d5b94019a0800c730635188622082cf5d00057c802c080454900ced4801e097ed000100803865001830801e080f277000114803609de4800680802e33008a388066081794b001244801e7a94b0013c08035c3000e8880fc14cac0001e30f45c007e080050903ff7880020800e21006f0480128013e000280a6dd0002c4fa828001e080f4850009dc800644989000060802225011d7c805e0800427019638806e08b42db000074805408026dd00077c812c,
  0x80e17f00051c8398260dbc024a07d220009e080748d008014802a81c830001c0800161734988800c17ce80000608233290000b4801e08207fd00007880180865a1900004880d225590c00f008010a50acdf480260800805005198802a080064700a73c801808005b31a2594801802843c00280884d6100008480da280780002a03515c03220472080042081227b001cd480d20a9ec000a808002f9832050802008002ab05c1708052080224b000d74801281c1f800260724dc002e080033b20f340822e01a724000208355f30007a0809c206e58002808021b3090678800e084e41b0001fc804208000d33415e880541324700102cc7abc000c0f73e4001004b474004a084e149000040804c0801b73000d988176080011550a0d480e41f38c4001008015290e610c80720800683065010818215e47c00360cd700001c080107301ed9880840800445008f408080,
  0x3f29c01c244f108036a0a0722d00000c80480809151003174847c080388f0111ec80180a8fc400be080010d036000800608016d30345cc801801baec000808005170039448012081c11d0001f080042e6ea80084267480005003f820000a08006df0174fc800e0801813009730800c16dbb80084027710001c0800083029bf8800c0800e3b1e69c080481a0af000d20801369011514802407cd1c0014162074001c080013d013c44800208002e7b0c7a080280805e730071708026082c75500031c83540b3bdc0004949d1c00360b75b8006808270eb000088821a3798e400080805c470041cc80cc080010d080010f0321950198080169f001784800a0807703008c28801408000b5015e50804627e3f4000e5254a800d62ed634000e081ad4f0001608046080025962ccac8062037870007c22d0b800148d9c5000300804393006df0806a080062fc21bac812c,
  0x3dbfc0001e08010bb1f5e04800c12701400723076f8005606089c00761d2e30002a3aa03400120800977062ce8801408156bf000250805a04895c0040094110100000c802a113928001292a36c0012080006b080006d162601408a0806ffd00b2a4802c0800151020e34805a080555b0003e0800a08019b10ae33c80c64aa24000c008000b311d240823008003e508005a7004fa10604080f2f90001f8803e0807ac00040f48b400540b5404007a088269d00015880061eaa14000467e7bc003c080977f0067a4800e080299b009fd080040801bbf016188801401a1e0000c080a3870006588018d39468008e034f4400e03e519c002829814c001e080025108002bd0094b1003c080015b01acb8806c08029a10248a080120d497c004408014b716118c801008080ab000864800e0812a990011d8800c1bab20003a0864a1b000024807e08012410012908008282e20002a,
  0x4b674015a080105100f4c880a40800755003be08010080094d0027008014080006b08001c90380494042303784034c0d0644000e08022f7007ea0805e080326b00dc2c803031725c03ae86383800785c36280048c895c800086c9fb8001e08000c112d9ac80c08c56e400100844eed0001a4800c51078c008008080e100373c809a0800151013ef080540801da51b7908800e080003508001df06a1d500420363380016a957a400aa028bb8002a0bb582300000480ac0806803012e04803234d2d8015a171a74009e08010b10325b882162695cc03964c8dd000fc080328d002c68802e08058d30043d480060800b890054f0804202a4a40012080169f0017b8803c062310000602fcac00ae083d7ff000048808c08046810453108016080003b0b384480780801b470391d480aa048ee0004e096f33900002c80040358140026b135500046161f340012,
  0xc20580002a08392a50000b4802618e9e000e208081b300042c803c06a76400900803ebd000dec805c080120d007954809a0623880042080116f0032dc80020805639003b50803a0803dc9000564805a0805a13000528801806e448003c080496900b4c0803208007b5580114808a0810f510001a8802e0800e750049ec80420d0998001a02998c020209987000b0080009501eb90800a204b1c0026024a30007e6511c4002e0b6b980126081fa35000984817c080413f00562482800800ad90017c48008080018508001c905c525003c0803edb00a054801c043ddc01d408010f1015294801e04593000ea40539c005034d8cc003a084263700007880f208254d70004dc8012080ad53008d40817e1fd72400021c81c000ba080093530d324803601e3e0001e5688d4000a06e5b0000e080c23f0001c48066939dd80028080b2fd0016f8808c08059bd0008c08012,
  0x80ac15002e20802c83c0c801140806ae100a9a0808808014d504d49080c60877ec035c0804a6b000ed4800c0800e8f0b2cdc801e080042d00c6e8800a0804643009b648048088a8ed00002480a80805a2900111c80140800925006cac8016024330000606414c007a080010f080013901fe510154080446f0008e88216080006712a704804e08061f1002e80806e06b3a4000c0804b1302558c80240800eb9009c2c8070080024101676480260800dc900548880e4893a10000608002330800287008a65002e097338006e23891c001602cb20001a08023f3001b5c803c041e7c00420804bf103cd908006080467900661c801e080187d0020a8802a70c4ec00061340d8001819b5980058020148018e0810b5f0001ac802a0800ad9033dd8802a0812b3f00064c80780801ab902a6dc83482cab240042a895e001c6080177b01fc148012080362305b3b0807808115ff0012c0809e080038b007b448004082604b0000cc807e,
  0x84a8390000608008080011b03ce308010d866f0000c084edb500007880185005f8009608001910189cc803608000e312fc3080420804a03000414804e66b7900050a3d410000a0fc71400500815bef00016481f00212c4015604119001a60520b4001601a35800445058100030107c50000c08038b7006cf880101557d800060805903007f5c804a02dec8000c08124b5004240805a51ad74008408003550379cc83de080b48b000cb880240801b59003b80801e9d27fc00040800f43000f248006080206902895080560801ec500158c80060761d8005e08013f902bc2c804a0800af30066b8804c0804c0d000390805a08011fb0377ac82305085ec01f20800f4d001438804c083ce35000300802a080fe1d001374800c01c884000801ec1c0058080009501f9a48054035ea4001e4acf70000c0802a9d0122b880122dc9240008080044301dac48022,
  0x802fb30266f884ba080026b00bd3c802a0d98f0002a30468c0032083750b0001a8800c080db430004c080284e62d000601bd9b000549da868010801a0e8010e08007c91a8884800208044ad02b13880341322100008040f60001842e8d000600800043080006d051591002808000e3080014b027f610048751d70002014d010007e080ac610072ec8096080441700d778803608001d30090d480640a974c00ce08e9a7300002881c0080050b1d4618811c0812f770000e080c005b8a0007201a7440004089458b000084813e080013d0ef08883ea08003fd03c09c810a080013d00b710802476b418001004783800260eb87c00400800a990024e4802a48cbb8001a08042c500224c800a08000715f280080300a2d2000361c91f400381a88a4002a08002332823508216c8aefc0238080110b017eec80ba08001bb00b460801a28ce1c001e0ab7f00028,
  0x2d370c003608070f900034080060863c6500004c804811c90c002a08004bd007a50802a1bb9840058a0b6cc049275fd680006080442900132c804a080374f007f88805218af4400440330ac00120800cfb001298802812d068002c80c1b0004c08869ab00007881020804e37000bac8006080013308004cf019b49003805dc28001e470f54001888ccf400120afef6100000880063cc7ac00f6080b9dd0001d081da69651401cc3015fc00d40c1fac0016080023305049081c203132c009e391d9000720400640006523be000780801c4b061210800424ce88002408000ad0835e0804808e7c0d000030827c080101f231138806608050e301c8cc8032749078000a080e2fd00378c800e02450800ae030604001e0802ab9000b60802a4044bc007202dfb8001822e1b800a60c3f9c0030bdc6b401fa,
  0x972b4005008015c5000b6c8006056aa0005a062ac40046091b60000208262bb0000dc81fc08422ad00011480660801247015f1880620804c99001084c084080240505e63c801208004b1014c68807806aef80028080011b050238c03c0801d0909a8f0807808004a902d480807e0817cb30008dc8014120b8c001208000430411c880480802795002168802e737d3c00720800107029d18815e978e74029e5627d002040800017128568802c35ff50002408223cd000de8801608003fb331be4800c0828697000dbc82f60cfe9800700806511000318801a05d32c000a08016ed002fd0800e5dab14004008030cb01065c801408030bf003ddc80540801a030d26d480482bbadc00182bc42c001808023a7001d5480a60800d852918b8800c059f10008a0800607004b24800e080606b000380800c080120d3d9c28802e080009d0b8d1c80446d790c008808009e3003bf484200801e3d00099c8044,
  0x800089a54080802ca142c8001014f6e8002407fbc000020814e430002148082034ba8002496edf000c208001af0ab85c801c08314290007bc8002080285d005cb08064096d08001e363924003c516f9c00ba0800191080085f009fc1003c12b748034e08016d90010ec80503655ac01a208047ed01f218809223183c00d80a8a54003a03bb8000305e32600020080d591000d608034080d46900022881080802fe706661881d010400800a008002e701f0f8800c6fac50001808010850e1240803e080134900440c808a02cb100018b370800012029504003c0800eef3590e4802a41d1700052080122b005fac813208019c702d258801208673f3000054807e2ae8f80026180001345cbcc806413a1fc018c026f9400b61d209002d454c408006836dc280006084be2d0000ec804cc3a71c01220800a93002cb08052,
  0x80029546a91080080800b1b00de2080960808041005eb4802457cdc4006406f4a4006c08008f5002004801a080016f01f76880040245700042080312d00069c8024079e54001e2413980036083cd5d0002c4805a03ef8800420836d4f00008480300800f2502931c806678df3800180d5df800ba096873100000c803608026c90126a8800c0800c8901b3f0800e08012c12a24c4803c0340c400f60800a9f30f2508018029560001c48f678002a083861500006c800608080f500304880080bd0080036167ffc000a44f478005621fba4000a1d9fb800d2685df4005a3c5a600014085990500008880a208006172cf59c806c0803a4b009f5c816c10000139acca481700801d9f0f96dc803aa1ce50018c98f958039e080025f3a8bbc819c4b6dbc00ce10889800180e9d28002a73062400420800d2b037000803c02e8880004,
  0x800c77002328805a01ded4000e083d0730000988268080067f02884882060803d43000d1c802201e7c800740800257080048b00f40100220335ac00240807303000774802408009f50032348006080003b60dce08032080092f0479b480280cf864002a19d89800d46edb5000a813b9a0006032a7a00052080246707ba5c805c1933dc02bc0804307007f74807e08099470035108060080049d018030801a080045d04c52c803c0787e400de709ef8004208004bd02b8748006080b43d0001e8820807bcd8000e882b0c0034080ed5b00047480085e4644001ec0fc28001601ff2c000c085e4bd0000848032409550006621731c004009d463700000c80ba02f01000564ee29c006c0807de9005e6c804008001a303b33480085d2794003a130ed8009845918805ac08000a7080025103c8810082080033d019dc4801a8dcba8004c08107a10038d08060,
  0x86c14b000114801e08318eb0001c880440800199080025f0091a100660805fd5000f0480f6c87ae800b404400000ae023074010c080048141229c81680800647003a5c81ca469a68009a080f01f00014481280800ed50d397c80107e3fcc002c081780d0001c4801683d6000090080062354d3e0804e391f4400020e1bc0000608016cf0ac15c801608038c50445c8809c08004b101029080ec05f2e8000408095750001b08048083e0bd0005a080140800eb7393d488256080b8c700095481be045e30001e080b32d000a6c80b22185b000205c79d00196080121f013a4c803cc09e64001208001af008a78804a03ad5c002a083765500008081f8091c82500001080480804465001900808208044530007bc801208001c9198a38801401f570006606d0c4014859ace400f67d2398004208009250c051c800e08003976c9c08806cb5b910007008211a9000450801208009a9003894808a,
  0x80214900e3088064083f2750002d08036251d9c000e080353b0079488024080038f018260803608040430051948040813d5c007e49c8a800182539680038bbcca800340800805006bd0800e08005a7007f24800608007cf2525d88052082ffa700098480420df1a000ba08008dd004c7481500800b15105c84809e0a56d000a03ebd7000b60801aa7002fe48096045128005e606924002c080115f000ed480700800a3d0bd72c80dac178d000ae08027190083b4800a0a53600002354d0c001c0800209552e4c801e080207700aba8807808000a701e55880920801b8300381480f60817bd900015883ba35ce94007c47b944012e08027af03fa6080225d9cfc003c091a94001e080121d0049388024100001dc1ea208030141d8000d40cba88008277d3540114024054003e080076108007f7002ff1001008009ad00c0f080486a158000f2be287400dc,
  0x80049d07cf2880580800fef0b3c88801a0802a83001514807c25439400440837c6300026c81fe080bbf70040d8815c3cd9c00142546e4c002c08031c700194c801c0802e5b0ac0ec808a05908800500801dd7010fb881fc080004f03ee8082be1af00400140800377004664800408000b308005db02eb25001e080112d200e3880320803e2900e264801c38a00c000208e29800120801591029c24800a080011b0a0a408038080cc23004fd08004032da8004208001010dca7c80ba08011ef03303080629a610c002e0800fd12e7a90807404f1f8003c0800199024650808a08010f3001654804c0803d0d00a914806e02fe8800c0080fe630013d8821c08016af002cb0817215dd9400a20803f3b0013f8803c9a9f5000081f3f6000181a5f100198080010d061b80846c0822237001308805008000ef0a2a8880040800a9f009300801a03205c006405ba6400ae0804121000af8800608003a90731648092,
  0x8b25a4001608d136b000060804e84fd8c000e0800aed05f918805408037df05bf00802805115001580802a250ad60083520dfca4000c90ab0c004208000170dd7c0800e11036c00960b2ada300000880b808008e1007728805c082b9450005f080340827ed7000cd8809c039e70000e16d85400100802ed300633c805430cdbc032a08000e902d9a88008865ee800540800137080022d049dc1004e0803aa905cee48060080919900c4348018080244d00c2cc801051603c0002115490004e0352cc002e09c870900001880782dba78016807ced8006c080040f0dc380806608606e500009c82c0d6f96c001608004a9283f98801428fbe0002a08199f900043480240a2dac00dc08001992789ac84c84134fc00de697140003608067030116dc800c05391c001e08006a3094980802008054eb00b7408078db62500060080003d08000432770f10054020a880048,
  0x880ff5000028803a08478e500006c801a2109a00042112d6c001c07fb3c0188080021dc1b84481684d0d6400407af28c004208004c1032dc08066080404501d5bc81027ccef0000e08068710082c48064080044f7751948006075a80003e08b1c6d00002c820a04a750001e0805b3d00245c8004311e5c000c890724002a0803b5f0075c0809808016eb00e050800403d57800840800a978afc00809008000e3d23120804202e7ac001209a1505000018803c03dec0013a08016130033ac802a0801d99000a5880280801e2b0080b8801261971c00b40f2fc4001e0801a21004c2080aa788f14002e080aa3500c1b0800c0800191d42128821e080e97b0009f4810c1780a4000c08009fd098b8c80aa0835abf00023880640806da501d0d080565ebf7400e802f79c0036799038014608000f10800101136b7d008a0800d2b04aa9882680801997056e9880182a6dc8003e,
  0x80014b0180b480200b9bcc000a09a1a00054080045d659ce880320bea74002e329da8003c0800005b64000801e1a124c001208d128d000060807e578b5c002402cc04000808011f5000d4c80040800f4f002fc4808c080b03f000ddc80580800d8500254480c826dcac020a050288010e04736c00f6094905f00001081560800065080006b039f45000a0807e55015bd0800c08058b50009488032164fb4003403b8ec00320800dc900132880ee08054d1035004801e050970000c40ba6800c808005290923f8804c0804963005910803c179b98004e0ef5a400360f015000a208059750027cc8176aed24004481b4a1000128350bc000c0a8a14003004398c005a06f2a0003214078c00420801b4717f58880100800e57000fa8802c08007130120808042081f06700016c8022080233503ceb880240800f0d07cef08044a8c3880030,
  0x80008308001a50294f10660054f3000020800b1b00179c8076080327b00d2c0801408107ab0007b8801e088192b000074805a08036370006f880160924cc0032acdc78001c0819f9d0012608056132b2c000408019fd0d539c8050080026b039e0c802e0800089062370802a2588340066080376106837080140f25880048086351b000178805a1fcf9c0004080002f07c56c80561f7bd0003c0801105251a38806a0800283565824800202b9a0001601c5b4000e0555e80022080033d1bf3fc80c8080393d00065c807e0558880006079ce400be08004bd407100805a7906a400e620a38002b80800089069f50840802b30000160803eef00045c802608050030068c8800a0819649000624801208018430141908036083dc990000cc8036058d880024089964d000030804208247f30001a4801e08ee90000e079cb400580800d2d001f44807a0800fa100791081da03a7440064,
  0x4cf454009008158c30017bc8208302ff406b60803b8900a960800c03fb78002402b640001802a77000660800bcf40fa5c801808015bb005a74803609c2df9000008801e5acc44001c0800c6d1f16ac80142ef4b4004608003b3005a00802a0805989001e6c800608322af000060808667e7b4001608083e700f378803c173df00014ca61a8003a080011507224c81b008002a13314dc833202af1001b41e9cd8025a08001eb08009550074cd00340805d31008cc48006c95100000e0342f4003c080202900088c801026f52c0024080107b152bbc8092a857a0004e142a3c007806ea74003c8eae64002a080036d03a13880e80807255001e1880120257c400081fefec004808003fb11a79c80d210649000f408eeed70000188036b6e254000c080175d00e40c80201734740028080115f06b424804204b7b0002c080a397000f888184,
  0x1afde000900805da90077c0800acc1464001e0800af12ad770802a9018840036085ae590001508006081e0290000b4800c1b098400060800347075000808c1d6e180034080071f002580803e0972a4034e17d7b800fc082169d00041080220b3f9400301138a4004e059790000e0806f17000fac8076080b4650005888044084511f00046080640254b800022daad40006084ca93000068800a092e31700000c802a080041b032460810e0802c870065f4803c05d9e4004808000a70b3d84805c23917c00d6746658016e13740c009c04c7ac00c62389c800680804a5d000f9880a85fcff800361d4664002408004251fa6448016063cd8000608001bb00f1bc80061000053080006502d2a100620a1f0c00640b97fc0038021574001e90da48001808000ef10f2588006217ccc002808049e5000ad4803608013450027f0801a,
  0x801951006ef8827c0810df500247080e4b58238002e08000a32a96cc803209bf00b00000880040800265052680801e049be400420e2140000c080058f23b338800c0805f950045f080140800f4700332880dc08095b10001b080080819b170000a0805e0760440018080064700dd3480241a5e6c00360809539001b0080a20b6db4005c0800d21002984817808820bd00002483ba080016f23dae080260800fd301507c8096a2c628003c03cf50001c79738800a201ae8c00200800061080022d2a8f2d003c02138c004608054df0012f08080080a44d000eb08018323e4000b28a804c00081a82f400462f544000a446d34801da0cbfa40028940b3c000608009ef55ca8880300626e8004808045050241988014080467901b250801808010510029208100080059916e7e0802408004070dbc18804408001e7026450802a080214f0af29481020209c8017408d749500005083d8,
  0x501d40046080c547003378802408006a100d4108056080012508003ad05a7cd0018adc4d4001825a35c004c08006550414cc825e0207f000e4bb3e480012080480701d7cc80200803e87036bfc8030080027703fcdc80128dbaa000fc081c0fd0002f880ae01c32400600d51c404502493a40010080172700a8fc80020a2e37900000880241bed8000401dc100004e082ab9b00012c80684eaf3c00280457440018048b1c00b456feec002a0801d71009fd88018049c38004e39b094012808000e515d63480e20810d1b00055880ea08004492ac33c8048080184d04833c802a03c2400020080d933000980808a0803c71005054800c05e09400367b2f380022061af406e00d8064001201b940004e18fd3c000a080222b00213080241b03180006080d3a50003fc8050097385d00001480340dc68c00420800305066cf08014,
  0xc6d84016e06f668021c08012bf02d590800c080085129ab08801808283c90002688046083e0230000fc807e0f6180000c0801a2d0085c8808a0803fe901df4c803c101454000c0848923000084800608034c9000df8802a62d8c40018080e753001b3c80c808008151276b480ae1b716802f408004cd0063a0803c115168009a08002656fe25c804233e43000240801ff30e1e8880480800de7101838802a08025f90e3784804402647c00c60800089080110800a080037300c0e480181c7db4000808018d706c5748016080f9e900261080063489240030080079f49db1480660809a6100043880b40800a1f0d4df0803008008f9012f908018080716300774080ba0d1d84006e0800139080016109a871000c18c568012408003b302c37080c0080050b1b40b08090022b3000a42985680156083820f00034c802e04d76000a20800d134e6da4809c7f30ec0042191fa001200872ad5000120806e,
  0x62d7ec00440818041001e1480840800c41018a1c80be080e5210002a081be08195d1001f9480f40800425067bcc80301a2b24001208066d1007ab8803c08001c9929580801e88f53c00060842f6b000048802c05986000100471c000501a6c2001a2082f69b00033c82ea08034bb000f888124080d73f0003c0804e1f718400a218000072b16a0800e145774003cd0f67c00d8080022d00ec54809604ae7000ea080052f004bc48088126d4400783f0624003e209060000608053f300ebc4801002d44400ba44868000c008468d30003008014270d48002e11c16c005c092a03100001480760800fe904b31880180800c5f031c38800c0800409006570800e9384d4007008003e52dda3481fe339bb8017c0800251010ea0809a67dc0400720253f8006e0806a910005a480100804043000b6481400821d670000ac805a1e4ec8008808003a100949880f2,
  0xa1bd1c00440802beb00d214804e0808c0b0110e08004070b18001e063e1c0024080475d004ecc800c0800a75001c5c80a209050d90000188060080042d0179e880480624a800c2080669b000434809a113970006608000974d20ec80bc08007b501342c81a808006fb04614c80da080027700dc7880e808076f10003788002031e8c00a023fe5c0030082a42b0000cc80200d128401260f5b88007c080341302abd08060080c0bb001e90800c093af8007a18fea4003c1f2fec036415075c001408009e3066a948064080072704cfa4800c0803b45006a7480c80d5ae40370149bd4008a0800d3f118668801e080016f03528c80081eb2cc00a008110bd00282c8032036ef800100e31a8010a0800b2903dc348108080010f08002930275b5004608119800240802a73013650800e0806839000ee48054029594002e03d8900042055cbc004409bb1c007c,
  0x802fab03037880126eab040078080856d000b04805008007570850fc801c01f3bc003c502e9c0002080080f00d930800a080077937a2bc802619d17000064e89fc00cc199c3c00220800455170e38814a08003051884e4803208042f1007a90802a03e444005e08004eb002e20803c0859d0b000228810e1cbe4c00067d6640012008018eb0fc18080e40800f53029a18811602b7fc0046080794b015c00822a022d8c01ea080451304a9888122d9336c0024bd7ba4000608001e702a740807c0bf178003c01c0b0002c3ca5f8002408096c10004d0800608003cb16c35480460b2a58002408002411c60b0804a0800a7b001ab4816608334fd0001b08006080177b0059348002081077d0003208040080023b1c15e0800608008dd1d202c8098080048104fe04863c0807ebb014d0482520a2a28001c0800bb75ceef080182900a00032083de850005cc8018080544900064c8004,
  0x81e76f0015f8804608005e7004cec80a423c144008e08000b3080026b06826900620801709035d64800c03fd04002208023a70088f8801831e258000e318e9c00163bc3a0007208000c1023fc486500803b59000404809a08000a7047d78802c08008510750b0801c08005d50285788318080ec5d002d48806008a262300001880021002d4001e056978002a08007db286de4800c020734001064de44000808020fb001514803c080933b009d9c800608043af001eb8805408027950007a080040508f80050455878003c0802443000880803c17a968001c080037300555080549bc2680012080da59004eb480020803983001a00802e1b8064003232cbc000365128dc0012080051b0049908028866ca0008c0e790802ee0395b40198286d9c0198166ba4008e08032990004b0807a1c1ddc00d2080085f0050488070080170f09c8e88012084e7850003b4801e,
  0x8087b300049c804035e284004a0829f170005b0800603917c0024083c34f00008c80700800ed50045e4801403701c04800800dbd051bec822203593001bc0c111800061ef5b40028080095901e56480c00c717c000c768c2400720800a3100858080200804cfd007940801c080ed11001db880d2080102b0084cc802445e6340026086bcf3000070806408039fb037ea88020218758006a129abc000c1f998c001208185e100052880260801a6b0134e48016080062b3cb7c08066038ebc00060807b350002e8801a0801a35019a0c800a080b68700486080180800293006390805408a137b000018802a1698e40014080467b001894801005984400a402cdc403820801997000c6080440801db30015b8806608000c503124c8184080028d08003a10107ad0176981f5800fa0804dcf000324803208009f700c34080280454500006138684002608002a10098d88016620d5400c2,
  0x22b85c001c082dcf70006e485ae13538800700931c8009c01b7b00090c8ee90001a080edf1006694803a12c228001a080099b03ccec8018035b34007c081a0a7001c448038d4e4d400040801f9912c60c80140803d1b00245c80f60800bb71330408010083468b0001208012080bf4d002ff4804208933dd00010880660f93e40134a9cda40022080038f008d00803cdc14180002080f2b90001e4800608006df15cbd88012267d7c00280c593400480800167026a8480540800d5501fcec80960626a0033008001b17f4040849a08205bd0003bc806a080109108a88880ce0804b0b0027c48022d0cf98003808005cb069de8807830fc280004079830002c0812e05000698800c0800cb5024b808084a67488000cc867e00058070950001e089fb8d000024800c0800a8500348c80063f50700020080010d016570803c0804043001168808815cc180002,
  0xa2f2e4008e1cb82801fa080055701f57c82a65de58800ba080cf07000584804c0803cd10005dc8062bf1758007251f0d40030748d6c00160801da506eef880143e6650001c024f18004e08000ef08001250adc950072080353b01f6c8808c08011f5000f4080d00800f29078d20802a080166d0324cc800608644050000c0804808004d508005d100609100080800d55001160802205691c01f208004c700688880120751740006080008b0325688042080003b0ae2f4817c080033b005fb4844a19541800520819f6d000bf4800c08001c9018d2c80380803d6f00202480160800137904b6080480820ec30000908038d9aae0001e08090df00047c80040801a23009774800c21cf8400260810079000448802e2694240032466eb8006a08000470fb7b480440443d4001e08006fd18cee0806a0e205c002a1486380012052e0c0018080052901152c803008055c902ca9c804e080003b06be0881a6,
  0x80023b08004c100d8e1007643df94000e080340f00923880100800265027888806008001f3070158811c01fac00466080091d5875ec80060801c3d048af88014080187f001f408034080303b004f08800607bdbc00360801fa5002fa080c80800aed009610800c028a08000602a3dc00be08000e9012cf08012080174108b35c8056b9e9a0003a6f43740096080010711b8c0800c0801c1900d698803620643c001e08285e5000a80800e4b646c00eeaaf208026c08002830068b0804e0800e0909a46c800c2654bc00c00877c4d0000348058643b9c027e08008f51880f08072541b9400160807ed3000540801a0800a4907f954802270a3b800a84b9c48001a0223b4008808019a3001cec806eb54fa800763d40f40258067b54001a080543701b3e880100800757001ed880629c7b5c001208006cd019f0080768bbf9c003e035f48000c08015290ce4808096,
  0x802b330b345c83f413d5ec001e08001850188e8805008008cb0f6178801c0800e2f00ef10802c31f798001c2fac00006c080049377daf880022ce24c0012080000d999d008040080116f0049808074097e5b900002880840800b0307e7f0806a080dc61001b5480421afc580014041bd00018080159b19be6080701f8600005c5105f8040808008a5046cb881a80926b800fc0800d1f001d108162184af400062dbd60007808006fd00be50800e0800e8f057d94801c08005fb0127a4803c5a39cc003e0b1d45f000008801c1bcc3000380805d190002c0809c3e27c8005808243d70001c880ce0800fbb0011ec801e082ec13000380801e08003b30062448016080035966c498802a3d4964003810ce74008408001bb0428ec803a080b9e700037880545c5bf00098080387d001600806008018f51309c080283d419000480801fe700612080f20973ac02700235f400de,
  0x8053e90186f080803c2c30000609f65c001217c20000940800727062ef8800238cac400460a15f800140833dbb00076082d008000c708001cd23908100480828d090001f0829808489f10000c08264354eb8002a080008b1174148092b34b800022080076100b304801e259200004408005270583b8803c0818f9b000500801208000594f85cc805208001b1016e18802610825c0004080e2c100216c804e02acd8000808158ed000c888004080c5a7000210801e02390400061bbf28000e7ba5a4004204dc78002208040b7004af4803844060c004002cc4c001202d4b0000c0bb8d80140449ba800d214b46c0178142e840072080001308000495c60a100441b1b380028080130d012318801e03357c00ae03c7b00030665550001408c9a1b000098800a080041b0266dc80b4080166f00e4e480020808a35000478809c080011b01e37080d2,
  0x811c17001f88816e080556700148480460805455001bc08038164c900064080127d151cc880240800bcb48e7c0804a08002d724d1cc801e08079f7002bf08012080a7d70061dc803034f864003a13a148002a0804337000654804808011a1005ea4810a0801337029500818008024050d4c00802e2c4aa4003208110e10011c0807e0814e750011ec806a0801aff0011d0805408015290049688036080049d593c1c801801d9dc0008080553d000dfc8012080247f000838804c021d200024b2da18007802b09800860ee0dc0006373cf0000c0800c61610988832208004a902a624806c080684d0009cc80a808000650800223057ef504800800053080012506441d000608009e30ab780802438e8a80038080b7350014788028033b58000808010af003898800c08000fb101cb08012153a84003408161b30005648050089fec30000dc801808003551dd7e4809c0800cf70017d480160800eb101daf08002080156b130384800a08004eb0243a88024,
  0x802ccf000e2080ba6ee9340004080658d012fcc80320801ae3001480807e85afd4003a08019ed084510807208000e3080052f01f86d018c080026900609c8452715eb000124ecfac007608161a10010e080cc166128009c2d7e90007208009550258cc8038082cf7b00008c8028092cac000808211490000ec80180806f3d0002a480480800d0f02492c80060800b93002cb08012080035564b9ec8034180001f230514810e08c11800c0080d2f10052988192441324001a08020fb005c30807208210850000a480760802dc5002ac08128080243d08221080ba44665401bc08010e700124481b0080024b615b8480160800cf100f318803c2632800048080013d065eb08078080071311b50080da08073e7003a4c80960800d2b032c208006080b4b50013b4801008190210020648006bfab5800487c0ea800201b14c80004057e70002a08001bb1e111c80f20802e01009b68814a080743900056c83460802f7d003d688188,
  0x20437800121797b400b61082a80018514a18001008045530017b8801a0a24ae500001482e6029ad801be027814004808280ab00024480b412d4b4000a0802c5902e770801808008050093c080da0806ee30035b480300802ddf0147bc8036080121f1e8bc08046080e5cf0007a48096080006708000c75864290090a9be5800ce08033830008a4801e08089d1010070801c0802b33000918807a08128dd000224801c3dd5a4002a028cc8003012e118002408090af00027080200384500016080010f012dbc81d6081c5290003588006080403f00b0e4803c086a94016c10d3f400de38250003da3ce86c000c0c2c5c000c0806a93001f64801208f5d800700800cb91813f88042080001f1bdbccc03e0801025034bc8802e053d240002080059300ae38801604db74000808005cb16222c80b407204c0118080086914166c8080080037745c65c8028080071f0135e4801a,
  0x80018d08223c806608001e7141bd08020080049303521080840805eaf005c68806002dcf801ae02987400180803541045e048026080bfcf001190802403dd6800660e63fc00be0800095133620819408031670148a881000801e170072d8826603bc9c00300800851001fac803001d3440004260094000e08024fb02a6c88004080050b01074080a208001df316efc8072080033508004d500c049002c0828ad50007c081a2080085d002274806608e50f9000030809808065e3004a808166080c8b70004a480140804b6d00061c802e08004cfa45d108042036e1c0018087279d0000cc800608117710001b0803809c40000f408004c100c0d880080a9d6800240800251010ac080108b90e001eecf1564004008000a3080029501c8e501980801a9319d55c82d00819fc006e080427302eec880a2027a84000c08004190cecbc80640801f97000f9c80309ce28c0080080a0750022c4800c0a395400240801bc501ebbc802e,
  0x809bc500018080922db41c01f0085980100006c80ea08003010218e8820a080024b0b0874803e080026b012bf880420802b8d02d46c802208002230c8b50800201efac00960da9e000460822f8700129c801a320e6001ae08059bd00477c82a608b0b55000018807a080937300aab4806448a47c000e0825a870010a080180808f6900211080107d6850003c164ad800120803cdd00a2b4806001ee1c000e609a48002a55ad9400422515c0000c0447580070080fbc3004e7880385c3168003608025730160fc8018b4f72400c4732bc4001a714f8000402ad800001208000b5023ea480b050020c002a20ac880018081bd9300009880420800cb3006fa4805e3b3358038c0800503057160800a08072b300908480d26ef53801b00800c73001db880a8080023b0668b880020810f73000854808a081f6ff000c20800c66deb8004e100003516b3148088,
  0x1ba9c02b8080023b0579a48054081249100016c80d8087b72100017c800a0801f1b00843080da0810c7900034482220a94f8f0000088114081a69b001270801c82cea80018080610f001e48800c061dd0001208005a70027fc806c066a44001e080032903b53880ea0803b1b007a3480d80acecc015e0801625003778800c02da4000244685c800040800427009c30803008021b5000e1080bc080085103e7c880700800481034e18800c080214f054ea0807808005fba57ef0801a0802cdb0041cc8040080092301b5c484400807c1901232c816c080092fab3ad480260433d8001e082731d000314800c042b74002409f07b3000014803c07df3c002a638bf0006c1474b8000408000291b3d50818c2d04380104080068578c49080700802209008eb08002bd370400460800c11155e80809008004431a0160802409c28b300001880440478700010080aa8d000450806608032c9005c1c811c0801e2f04e13c8076,
  0x82e1ff000054804a080111503d07080a2022ccc001cca7dcc00063294d800180205c80072084b93700009c804e22bac80014080079f00f5f0803c080d12d0005c8803423001000aa0800335a56d6480ee080002f08007f704fb0100d47f4578012a080582701ea1481040800e3500dc3c800c0804735031174804eac1228000a08005cb02c5748014061f1c001c08014b1000f24802a0800377199380827e080040700d43c801601ef7802c0a600780010080044f00aed880540800107aa23b080380218e0001c0808d0d00592880ba094ec1500000c809629431800500800293276f5880040800d850172e080500803a7901be80806413f1b800860803b5f00052c82620808edb002bc8801a08e8d8300002c8052278670009e08642770000a480060800aa9073f1880220803f7d021a8c801801e54c004406aaa40004061524005607dca800480810f190000f8807608005ab00585c8068,
  0x395bc001c08e17bb00002480840317f403ce080ff07000698800408005d10056d0800e0809d2d00064c800a08192590015608030080085f00f000804e75ae8400980a7bac010802c4940028084a98f000054805608f4cff000028805208043b50015fc800c080146f297d74801e077d9000720800269b8fcec802c08eb9c300004c80c011728c004c08002510800257029965004ecd4dc0007201c7ac00020800e09006db8800a0482ac0036080092f0300a880540ec6100020195250002e0801c73003d2c812e0796480010080008b027a68804a0800611835ad4817a080094d29d0b08120019bb001f80804771008420805225914c00300805117006714801e35c3a0000c0206b80042080274d00362480360805cc3000678801208108b3001854802a080002f08002e719f4a100245189e80054080019100d1d0801e0801613002de482d89c53d4012ca89844000a083c827000498802a,
  0x17ba0405300800e750172648262106ad0002606d3fc003608008276f6ba880160ccf8400bc0801ec700077c801e080aee50001e8804e4247e400580287c4000605d7e0005055d440004c080352d0007f880aa08025cf002e7c803603d02800d801ec580052080040910620c801a0800025080042d08a321002e080a1e300054c801e0cf678004408044c9000bc080160800b03014784803c9e841c002602b4f0001e082ebeb00086c809c13c924010008e6e07000024807e080003d03e3a0c04e080135d372444802c08001a5080061700884d001608001b1278ac0804a0802eeb0035ec81da05bf2801e07088f8002a5e24fc0046080431f0080b880600801279009a38802a08007c3005994800c05556c002405d96c00300816ac3000b4c8014080c57500037c811e234c60037a2d557c003608064ab0048408016080159100a53c803c080232900120c800eaadb800006,
  0x801c730188e08010035ac000180807bc70005108068080067f0fa34080060938d4003008002a5005c54801208d7ed9000050807671958c000207594000280801795000ff0802c1a5f480036080ba7d000394802801e48c0050019a84000c080e25b0004248030083c49900004c80240801537000be4801e0800c5b00e2c0801808304ff000650808e2b30a400da7b434000a29695ec009a18385800d8081002d000bb8803c0800c2f35cfa0843a62815c019608000f1136f8081326b160c00140802b9706b9ec80060800e4b004808807808000ad5845a880ee35bcec005c08010870020e4801808143270003648004080e95f00471c802408216af000324802c048584000c08028970af384804008000e3c611f4803008049030203f480064ce1f800021765c40018bcb21c003c72c4e4010208029bf027898801621fef4001a10e9880034080078b1a5110810e,
  0x2d660000608000df0459e48012120090001a08054d100629c8016080a76b00ad70801e08259610001a4803e080715d007f488016081f4d50002f48044080f6dd0026ec819808bfa6b00008c813ec0d1c8027001d968001cb79c600030083541900024080240843ab90003a880180404580014080a30900d220802408013ed003de880825a9714001e080181d00ae78800e08117ad0005a4800a459798002a08001011a142c801808013430059f48072080146b089280807e82560c00260800e7d430d3884d803dbd800380806ddb0053d8805a078f44009ac8b1700006085c3570000e48036080022353ef9880141e90d0008a046654000a08005db00a7588014080de4f0001408004adff58001803b3b8000e0571e40058033aa4003008003a10260c4801e108ae0004808004930400b080360809ff5003ec48032080452b001ac0803a080223105237480960800e090013208020,
  0x800409005748806608504b30000b4807a08049190006c8801e0811c3f00020c80600d9bec0022080153700226880080800065080038b028ac9001e0801e71000eec800c0514940052080008301e9f0800601fbe4008408024f700561c805c0802881001fdc80ee080063d0078a88080088a0d7000028805808058df02fef8803e080022d080048b00832d00b408226b1000dac8048080055d009724801023d4ec002c053a1400607a7fd400fc0801247062b2480b4080111508807c813608004ff881d0080a408021b5034e5880540800d01593270800401aef800ec0f0c50003408012af000e88800c08003050a8ff08026080711500f1f480580804c0700474c802a01d6a0001e0bc0ac00120800223009900802c16bc6801ea080202900252c815e28b36800a203498400be08000c10184c881b609d9440314c3b5f4001c0805f9500858c803e0b135000169e34240020080ad530004048010080de9d0002948012,
  0x9dffc001202b8e00028163230000209d1cc00100803e2f0007ec802008001d308002f900c04500727f539800ee3bcb74003c444b4c006c08089fb00047480025f3e8800ba0809f6d001aec800aad27100002087c2170000dc803608023bf01a4e080ae05764c07fc16773c007a08005ab234418801c080009d080014b0944a100080803eff012c50801202a1dc00102359bc00241113cc00200800b0301054c806c1351b400822ebeb800301115b8001807d6580044081f5c1000230802801fe000032080033b00616c80160811e930001508050087b1390000b08010080a5dd007a708038080006708000e90b69c100c60260e4007e081e5b700026880ca081875d0000b4815e080562f0005c881ba080129702c3c4832a08004bd057660802008c2525000020807c0865aa30000a8800c0f3930008608150b5001b2c803c0b621c002406e3d4003a0803cdf01a370821c,
  0x800a671de4308040088194100009080060818049001a7c80120805ae50002a0809c0802195006cd8801e0965aaf00000c8032080055700380880400800c770013f8802a0232440014080ed1100010481080ab2e4002208000ef0497e880ea08007c9005124816a0267b0000616952c00ac035f0402d208000a7040298800408137e1002c40800c1c37e800b640af2c00420d7b8801fe0891b05000044811e080052f064b00813a08030cb01733c800a0290280006080031d00af2c80060800fe9002ee080140203c800461ba47c004a08001750bb0d88006aa0104006408000a308000e503bc7d010e03aea800de081a64d00057c8008227b94006c2326c40042080011b012b00806008004630060408012080cd3100012480c40f57240468080020b0136ec82360803023016ad8800a27c174000601f7880008088ad8002a080ded1000284801e02be98001e0803235000464806c,
  0x803ebd0271c881b8080046918ddc883c496de600008116170002e052fec003c0800241012dbc800e01dde000240805e45001d48806008151610005a8803015e00800dc080015b0840008006082f97500036c802408007790fa85480560800c838c6900801c0b53f8007a0824b870011e48016034398005a0e1b1c002404edd402a2080052700b528806608b1253000044801e03f560007ebf1cec0040080cf6d00048c805a35ea70003203b80400460801709036b408054292a58001a05e4a400b2080043f04ad00802008646c900004080184e355000041d1498014c08053830005b080720800139040c348096080044f04e56081ba0813b6b001fa4800c01e2640084441534040e0800259006e7080080801237028fa0801666d9bc005008455390000ac802a080021d080024b057e0100900327a001800800f434c0ee081720801d2302b4dc80d40800821001c548042,
  0x80008b51ff04807602cd00000c099b8800620802e3f000acc804201fa20001c080050b0057d88026046064000c083cc1d0001348096db58280034021510001a0800b230783d481ce08018c1002020830a0800eed07dba481e804ebb40286084a243000090801208002b3017c1c801e9cae9000500800d1f00c1d08012100b1c002838b4f4004a30ed08003c02b8d0004c180000d388a88804e08001a51576bc801e1029c00038ab83b000b8081276d0031e0801a080276b0014bc802427301c000a08008db00a2308078035ca0003e0203fc00a808004c122abb480280801147000ec48134080031303df0c807e05072001bc08039bf06c00880ae7408340046259f80002408004cf638a78805c0800b1113268080b8080078d00765080264eac24005808017cb038e14802a0ff840001208000292c34cc80fc11ceec005a180930006c,
  0x35a6e8002e4d7e1c00380803091011f8c80585200a40048080690100069c801808005e7056cc4801e0801fe108712080861e6efc01900800c5b3333b482540800a576bb5c480b808002510b1b0480080813b2f002594801208c42800b81d18b8001e2622fc00aa080669b00135881240800065025560806c08004a3131478803c5732700026084420700008c80042e715400420801d09008d18804497ad500016080a37b000ce4802608002d7050ae88024080036d08003a90114b1007e0832827000064804e1879480016613e24001e08000530800071031a1100143442e80012083957500007483f40803d7b0004ec829605b190004c1f5df800d4080008303f43080360db14c005a50cc30000a0801a9300129c805a05fd78012008002e30c2e68810a08079ab001bdc8022088e565000090808a1eddf400020803a8702f1f880104039c8005c0b1760000a0802c570007448050,
  0x8046c9002a8087440800b3f003728821608001e7012094802808015cd000f5480a4028504000ac4faa0002c080e02d0039e880880800cb5009108800608add9d000024803038fcf4000608003a90261c080365913e400080806ae7001cac80900815ba5000134800a080327703ced08012080041902b9ec805642e840000a2b1d9c000c6786e4003cbf4e4c00263ef290009613e01400460389b8003e08036110006a4807c069b4c001838394c002a080184d281d6080a2243684001a09f00800a00806791001cf880ae17993400660b574006ae08001a30d392c80266e69f800160801b6b00f7d4800808011fb026c44802a8904c800060a1553700001480fc86b25c006a08000470ec5508002087d0c0040080758900159c8072081293100400881fa068174001808000c5080041904d085002408006651bfa3c804c080094f00585c801408001df0081c480a2,
  0x826b6d0000fc803808005c901501c80120c5de80034080008bb28e708056023e4c004804c0c4000a0800c0b00afe080606f9120003808822550000b080c408024d70026e8806e0800c5b3507648048080201b00395c8016080b6330001b080120800293b8f134803c0824c5300063c80ce08021410045e8836604603400040401f4046a080c4f10002f08048080232f057e208006235b7c001c080539f02759480320c108800180d25d800340801e1701212080420801f971157c4800808002410b2c94802a08060f5024a18801e405b8c003a080ca390007388108066498005a08003f1a3a49c806e18e82800b4080855d000380802e08284b100009c80140806e4500103c800a1b70f800061df4e40030083f9230000e4804408030a90068248034971a24000808006ad00f85c80040804223000e6480500806751007664801208007550093b0800a8fefa400e408002e302f904800e0fb9d8009c,
  0x2c5414008edb033000140800d81293038806474e8c0003ec9f77c000608016f90070b8804260bccc00040d9d94002a2d6b58005c0808d7900026080580339f00080080521f002050806a0815691000d2c820c844b0404da032ff000525e15bc0006d75b600018626c1000b40bff8800080800c2f009998809a094c2cd000024801a04c8b000542d9028000a048f24005608100a500020880400800065028698801e02e17c00440808bff0013ac800608001f70800305007fb9000c08010f1041140801e0811b810030d4803624db580096080a56d0001648090080025f00a42c80481a002c000408007d30064a480120803749004cb0806208029bf0040c4801c08058c70002dc804802aa440066040968012e08353e700025c8046080011525cb90838a08383d500047483920800445619fa8803a3ea48c00601aef74002a08005cf1218308012,
  0x341dfc000c08540400600807ca3003cb4801e0801139282be8801e0804f2d00792c800e080011508001b7045aa10076087ae7f00018c80560350d80028080a1b7001008800ea9d234001e080193100baa080d20ae8fc00ee08005b37c812081d014548004c008006d9931200801e082f4bb0001a4801405af1400042d4dac00866b0e280024184b40004c080d91b000bb8801408004cf0165808168047bd000b2bfa30c00360809355005160803e08006551c78648006080074b01e2f88048080026559fa98804620c5d4000c08082070009cc8062bf9c2000120837d81000064803408017b907f3448020464eb400041e64a4006033738c0008080975b00325c80a08017bc032008059b1012f7482f87fcf44006ca3ff5c004e089cfd70000a8800c08088a500e4c080203e8b8000340802353000948801e7da90c021608022850007b08020072d300012,
  0x80102b030480808c03f868055875a1080022081096700032480080f125c00521815c0006c01fc980018098e545000018807422b7d0010e0807aed00cb0c80f008024dd0006a4803608243cd0006f880e20806ffd0015cc802a08001b700d050802a60aaac002608236ad0004f08028080031d199fe08048082274b0001b0802c24d95800160533f4001e08001398f7a50805a08001cf32733c807a082f18024a080088323fd6c800601981804220801241000c5c813208024410007a0811e024984001a0309d000040288a800b04e7028002808004930053e88030083d3f7000318805602f69c00460804f3f0016208014080094d0ecf38805408004450b2af080060800a8b00dc4c801c,
]

theorem S0 : RSFrame.seg 52065378000000 52065378997444 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110151044105040050410545104404014140101114055110410104505411144500101411004144141504100055004501545511004110140045414000100100144015455114000501010454140011401501040114551144014000104111400114005004101144110444154011041104404140540545014054114140540100400014441105505050150540145004514004011555115145455155545115555554154515545555544555145554515555555555555545154555115514555554515155555515544515555115454554155555505555155555555555554555555155515155154551555515555554554515555555114555555555555555555505555555555155555505555155551555515555555155555555555555541555515555554555515155555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065377991808 0x0 D0 7536 = true := by decide +kernel

theorem F : RSFrame.finOK 52065378000000 52065379000000 52065378997444 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110151044105040050410545104404014140101114055110410104505411144500101411004144141504100055004501545511004110140045414000100100144015455114000501010454140011401501040114551144014000104111400114005004101144110444154011041104404140540545014054114140540100400014441105505050150540145004514004011555115145455155545115555554154515545555544555145554515555555555555545154555115514555554515155555515544515555115454554155555505555155555555555554555555155515155154551555515555554554515555555114555555555555555555505555555555155555505555155551555515555555155555555555555541555515555554555515155555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065378 * 1000000 ≤ n → n < 52065379 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065378000000 52065377991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065378 <= b) (hhi : b < 52065379) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065378 52065379 RSData.cov b hb hlo hhi
