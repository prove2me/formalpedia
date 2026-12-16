-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999998
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:30.975884+00:00
-- url     : https://prove2.me/submissions/d5966e2f-a33f-4506-8781-1198ae9dbf82

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999998. Every even n in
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
  0x70a208008608158050012f480160ddc70004808008db01f9808044093ead50000288034080058f03fe70801a939a84000c3d1ecc00cc37f4fc0018dcb1fc00703bfa9c00665493300008080e807000140800c1cf388003a1d0934000e08025cf001aa88046647eec002408001192c9b7480540800dcd0012e480bc08083d500335c816008019b100453c86aa08d4f00072080029318a3fc8046080010d102ba080120801bc500162c8026080042506d3d0803a0802b8d00180c800208696f70000c880160dcdf4001e06e010001a080051b01c7a4806a5d2c28003036a908001408a6523000040804e097688100001480308520f4000a6802b000660801bd1016b0c801e080021d02c358803008005ad079038803e46210c0016080bf890004e080020364540018080033d027bfc800402b404001a0804c4b036430803c58b2a800400808ba30005b89620,
  0x802ae3009d8c8020b324b4009a08007c30021d8800e024df400281e0d8c001e08084230008a0805c08003370059d881bc4263b003424410a401ec6549740046200c88004e08004931a75c480180805747007e3c800808001191b7b8c8046408c60003008200b30000c0800c4a48b8001e080cf89001a7c8090080602f003924806c0817fb300020481e20803095053210801c084c8410000488002080ded100047c80540802e030140cc80460806d6100054080062aedb400501590c4001c0f9cb4004e0800c07005640803008007ed0206a08032080bf6b004c6c804608015370056d0801802b2c000841f2f18004e18327c007e080003b244860805008039ef003380802a080206900e3e480e408280990003a480ae01f9a800280800b150027a883f00363a8034a412ba4006408010bb1b85d480061a2590003c08044a1040ab8803e0be654000a080004308000471324c90090,
  0x80152b0f591c80304633a4000c0800dd5003234806e1ecba8002408e100b000010800408068710002b8803008005170e4c78824808005cf20cf9883ee075f6c001408015bb0017d4805820460c000c0800a1f0042cc802a8128680026080346304a1148012080006b6529e8801808012fd00a28880420c5cecb00000481741919b4002a08005090ce9988010025de8000c022ce0000ec6ed7400360b23bf3000008802e2cb584005a1878780104080c86b002d4081cc0817ed900010880b433fe400018da4570001e21fb9400b608069a300d318808e080c1db000234821e08000e304f73081a2080076d001f748042d7cb08005408000890de1e080f2080f763000484804013a214001801aae4001a3809080004080276d0027f0809e0f8e1c008a080095f003b00807808e908d0000108048081eac70011808048080074501ffd080b2381c24005c080118d00460c804c,
  0xc0eac0002b23690003c0f00b8005808000d308001cd08539900140903cff0000208012541384009a08023e3065f28805a0377ac001a080095912e120805a9c1b5c007c080007108000b50337ed002c0806db101718c80e80805dd3002d3c828a020198004ea608a4009a800e980042095c64031a0960f79000010801c08008f5451488802c1ef760001008000a707e90080300f56a0003806ea1000122e60f4001208005ab003cc880ae082431900019c803a08028c101c968802008013ed0013b8802413b19001420803f7900108c801205f208002008003ad0221088178080005902f83880aa080071303dc64800a083a0b500009081c401a15802bc0800acf146c7080da080d01f000bb4802801e96c000c0801df5003e9480080820bbd0006c4800a0816f61000bd0802c0b05880012035a5c0030578324011e08029a1019db880da290eac003c0806e3b0062ec8190,
  0x80052905328c804401f01c000c0804031000cbc801e024950004812e7a0001210dbb400180619fc001e09de5cb000010804003f0f000480e0100001409328b1000028800a080312700189c80360d21c800da080038f08004ff006e55026808000950800251052c2d009808005fb109474807808d5f55000014807808026ef000d84803003d6cc005408045ad002aa48016080433700a35080060ab84c00360806d0f002b0880620801147003efc8166db8d7801d48932e00002080013d025d3c8084080337902834c801c084c097000294805c080f595000574804e2ce9a80040080103d09c4f8803808050ef005ac8802a08024fb001714807e042d78000a1bfb7c0020080af570003d483a03bf58c00b4080121d15fe94800e08018771791d08034981a68013241abf400260801d3903a47880340800265aa86b0802608023a7000844802a91a0f0004e0e462c003608008ad005068800a,
  0x80b69f0004f8804e0801ea10140dc800e08021b3002050801e080f7810002cc8420130c54000a08004bd8a7aa084080b81700006080006d080008902e1dd00200809fc700d214800c0800b03001ec48006ab8360000a23a75c0020072fc4000a0808b5d0045d8800c0802bf300342080d41da0c80030080085f0491c8804c0800557225000801401da58008e0801145041dfc800208041bd0013e880600800fa703170880660800e7d003124800a08000890dafe8804ac48afc01360816eaf00082880541db77001aa08000c501ef84818e0802353055d0080b40809a57000508811e25dc6400a21a01a8011a0b2cbc0152080009d751fc0801c08008db012588803e08086cf00d78c801208588800340800293025800800e0805323016a9c802e10cdb800440a3d00002a12b16400de02135001d209c3fc01ec0827b5900012c800e01d0a80046bb824c0024d5ab24003c,
  0x8010912917b08012021ce4000606d080003c0801093029f58807e0fb52c0084080973900075c83800806673009f8c838a0801ae3000950802ea29dec00f8c3cfdc0018036c9400280800c89121cec8030365fc4000c394b84007e0800b150028b0800613e6b4006005a12c006c080011904ca34802c09eccc00d008002411762a48036022ba8006e08011a100271480120c4498004c088bdab000030801a3e84cc003608009490051b0808e08000b302a954800c06cf24004e081af17001c20803e080044f0038b481c803eb24004c110b2c0396080038f0ada3080626d935400d608293410002a0800e088ee9700001c800a080134f1e0b70801e084f5400ec080673100a8ec8010080605f000744800c0ea264005c080368f01053480ae091c6bf00001080160800083069c6c802c0801e71006a2480360800b3f001ba0802a1744cc000c0802ed300290c8046,
  0x80491f014b7880c63d9454000a2c74f8008c081317b000170800a085194004e08000a3958080801208034e1003474800c03afd4005c0f623c000608292f9000080805205a564000c31d49c0066051ca8003c08003ad0ed7808006080112700d5fc8008080425300e64480160800bcb5674088012055f5c00142328f4006a08270370002e8836e080008305a724817a0800c5f003c2884ce068e0c00120804223009ce8801608103bb00279c800208013693a382880166814a400140804e9100052c8040085dce30002c480384f201c000a0805ed9000600804e0812db50000cc802a08003130ebcb0800e080328d006e6c80102e2d74004e080052f0437b880300801279000e88804e01b654002a081e287001338803c08067030004b0801404b48800342926e0003e080e143001ba4803a6b53b00012a1a5f400481b855c001253491800540803b21011d308060,
  0x800b994e2604806c0800c73109c5c80240480fc00608bd01c003004404c0024ce135400360801223007e48801a081f3630005cc8010081131d0007448062a0490000540a6cd8003c08011d135bd2080a824365004240804c57040c68803c081cbcd0000f0803208004cd0ea3bc803608001b1018700801e08a414f00001c80f406f71400e0153ae4017a49a90801bc06b930004e1688a400160800115013ea880240f01e0001e080004926d7d48002041de0001e08bc79d00005c807608001bb6ad8f8804808004c1018198802a08000710800259028a3500363e008800200807ce5001298800a080a86d000fb4805005f5640028080f02b003ad4808c0319ac00e808044ab008b5c800808088cf001e8c872a0825d390004f8800608063670005648020080014b013e74800a08d848500004880920d364c0016080006b09f0d880660837f61000774801e02cd6000440803e1d0009388018,
  0x2af714005aa1a85800420f31bc00ba080316d06528080080800b991934b0803cc76d38004208001f3080025903c37d00700823a8f00120c805408002390132248060510c0c005a128dd8004e334a7c005a0804fbb0005b8802a080007f291a44802c08039e500882480ee080b3450008a0818c056c2801c42f710000283d83300036036f54003808008a500286480a00800e4b00945c8002287ff00010080008302c550800c08006d90091c8807a0f731c002a513d7000a6080001d080009d30537d027e082d6650000e880607d32e80316c959940032080026531a4f880100e55d800184db3c8002c08794950000b080420805e5702b6348012080c365001c78803a0802afb018d44803c080429d0014dc802a08004a900454880740800139080050302920101e00347c000640800d4f002ec880149fb1d001a403f8080022029b2c0098844a84009a74fe20002a,
  0x181d0801ec8a6ce00046080ad5f001734802c0e3eac000a08000530464b8801e1171bc008a199a28000810745800dc0822c210013b08048036fc000246e53f800020805fbd018e0c80400551dc004e07a2f8002608001e71a377c805813ad0c000601c530001808003c7c8d1e080ce080037306bedc807655c908001a080266504444c80280a06ec0018037e6c005c358ea4001e08002cf018ef0800a2ecdac004e08297bf0000c080142179e8006c0808105006a4084d2282bc4003c05046c00f808001bb025dd4808208054a900045080486400e000300800959ac77c0801a080f661000d6c80420803feb03d0e8801c08005ab0b7b70803209e3ec0070080033708a6848068079fc400060d58b00036080524b024e6c81ec0800cfb037244801e149150004608000b30bd98480ae03aed80042c3acbc000c,
  0x8016a90e44b88048028b08004e03584c00280863139000084801a0d886800240809d2d00d4e0801e08004490057c480400807ca300059480b60807e610139e880e408021e5008bd080060802e5b021554801c0800445005ea4805a080199708ec08801e0ce31c029c06f87403ccd8a64c00120351380018460838015c081c14500016080a2080e42b0001b480220808fb7000a98807a087fd3300008c800c0609ac00600810a3300012480b873ca4c005a07f81800242a1fe000240805e2d0248e8800e0692ec00340811f0b00146480545af1ec003608024bb05ed408006080021d00cce48032077f5000540800239080062f007f19000c0802ff5002d508072081cf85000e5480100805d67011ea4804e090e5e900003080660801079040b3c803622be580006025e54002a08002f5005fe880061631dc0002033c980022ad11a4003008078bf0014f4810208001a308002330a302104f4,
  0x23658000e0803901021064810609096001d4081dff30001c8814601e52c033a08010a3001c088038080049314cc38800c0802b4b003e5080a202ba44001008015650111fc808a0802c570bf0e8800e05614c002a08022f7005e7880040800053079200802008038d50141408078080007f11b2508082080055101c6ec814a08002a500c7388002081d945000284802e080007f027378800c069b4000120810f0d00066c80741658cc000446052400fc0806c2900ede4800e067588000604bdfc00226070380014080631d002b60805e08005e701c08c803ecf32a80090082d33d000308805a03bd74000a08283790006008036b316840002139ed000120a6384017e1e177006c6080064d0434ac80442e738c000c0800c5b1a13ec808208000b58499c080080f5810004e08038ff00431c80280807897000384805a0332700020080f5290027d0800a96da7c0032,
  0x801cf90109a0805ea06b3c00120800dc9006b408084049ed800360624b400145c91ec0034080155f00ca44806e080029303e12081560ce343300000482ec7e221400a25eb10800080be3e800040800dc71aee00800608000c53542c4805406446400540800779003b94800e8976980088080624101e9a8805402ee30000c08000fb2bfa5880680802c2f0340e88024775960001e08035170019f4804208006f79b5be0803c0807ba9001dd880a008004e1087ac8804818ea18002a01ef24000e68f2a8002a0800685154ce4825608002e708003ad00604902de193fc400580800935006324800808ac15f00001c809008012cd05d6a48028080005315069c80500b195c0084021bcc001802c2e4000611bd4800825719d400320db85000b2083b6270000fc80debc8f50006e086b5400220800c5b426270800210000df01f504802805bf2c008a,
  0x7e26840034080152502ef2c800c08039bf00a464801a081a1c50000b08070080485500c0308014b00b58004008085870012a8821c118b300024080a3a5000348800e08001cf0097b4805e080017b5deeb0802408187c3000cd8800e0800f5b02ee1c801e2040500088080009708006df027661012608004fd0270fc83560800821009b0880ba1bb294003c9163ac00240800b9b01367c80461e7f980036049a7c000c0800283005a3c8012080220f07ec00802a080238301089c802c29342c0076035b98001a03a9b4002abacca000a8388db0001603b484008a04d6d0005005851002286a68a0001c0dde08000e120b4400160837f21000060815275d9ac02be486440001c06b0b80024080bcab000e408018045ff00006080e44900027c803c080ad05000ef4807e081c2170014108086080023955b884814a0af3d0021608079690027348012,
  0x530610004808000df45f1808008080128f123e508022083dec70003248014048e8c0004bd228c004a080010108002f500ff8901fe0b284400a8080141b00152c8046ada1b00162ad3a84002c3112f400ca08409850001e082f008000d31f520080460f1fec0026080159b168d48801c08020c5000750801813cbc0008008017410bedc0802209cf84d00000c800608001eb080028703e85100320802485002bfc83a0100003d56925c807e08066730017108030068a30000208010c10056fc80540804ccd002324801608001d300b1a8809e0802c35003ac480040679ec0020080246b000eb4806a08059f50003c0801408033070085e8805e5c70e4002408fdcc00b407dc1c003208000c708000e558829900a0080062f0034f880e4028ec0019e080154306d41c8062786f4000b20800ed10010d480de0be6e00098080223101459082040800335080044900ad09001037df2800aa0803bd701e05c823a09530000ae,
  0x80116f0dda60805a080ff7f00108c800c08001670a7ed48006021318004a0816529000b0c80c408015370115448020a69094003a52a5f80066087c9ff00008480f208018a70179c88018080526d0009e8807e0801efd0e1f5c80540876ac00be98b5d80132046e84005408005f32fae6481220802a970126f8805208000c7085aac80f20801c8d00292082740406c803aa08005add4cd4c8006080b573003518800608052130007e4801855f48c000a08102fd003198801a08003df0ac4cc8090080018d08002a5016d550042023f50008208003375be8ac80022a7b6800340800c110041408056080035f005f3c801c080103d2c3304800c0800025080003d089c4d00e419a694002a08000ef812ec880120831ab900084c81e002fc34018c1c7e2c02ae08001fd08003b901211100f43dad48002c039430001611f454003c08011c50070bc804a01dd88001e2a1fb4026803512400020801fff016808801c,
  0x368dfc002a194010000c0f9e5800b66384bc010c080060d700c5c80380804e4f00f20c80061f1f3800042036d0002c0b3a68d00000880241b377000540805da900ff58863432910000b408042c500bbf88002ade82c001c16227c005c0c6cd0300000480462e9db800380803469008ee8802a080033da4225c8066080248001003574800060800f4708925c802601f25000103885f0008624ee6c006c08008e9002314800c0805d17000b2480c60802987000c58803408030cb00060081340801b470e8cd8802a08069e500059c800c16dda4004c0bccdc00320601d0002846f6e000020804e3700abd480a606861002cc1ce038020402a2b002ee08052c301eab4805a08015f7003b60805208002cf0055bc8084080953900072c801e137b3800180801bf700b718800c5a7170000808002dd0170e0802a0800bdd00a2448016,
  0x8000590c31c8801401b4f0000a080010d016dc48002022ca8004208062ff00094c80045651ac0014040384005e03c6780098080018d02a6e88136077d6c0188148c4c013e0a168001ec0800eb1045988844a07795c005e3d9458004462fc90003a0801dc5001464807809a524000c08005810edf0c80020b1370000a7378a40006142170002c0807a4b0008788028080010729572880180907591000018801408032e9000c70800a080d2e30043ec807e08005db8a7560800e156644000608003c7004e288082086a07900011480a806c2c400740800eb7005a7484ba393b8800320805083026a148006087ed7f000068803c080017f069d608082084ba610000fc80ae02e500000c28ffc8007808012b9007a58803c31f380002a0802ac5006e4c800c08092d500c09c8026080138b0010e88042080406d0005448052080a87d002b208072080068301b89480cc,
  0x80f367000578803a07275c003627799800480800ce57a19488024080071304bf008018698130003608001d304b9b4806808072170054bc80160800527d32b28803208ca9bb00005c809457d4dc00440805f95003fd4814850c0f404c4080015b08001cf09dc3d01ec0856cad00008c800a735870001e06d434000e039ea8003a1d5d04001e25beb800207c25c8006c080017f0b43b08064148488009c0800097080025f0b05b1001408039cd00c1b88024194fc000dc25dfb8000e081d3890015dc8060080061f01cf6c807c0811f2d0011f480ba080059f007740804208bcd9d00003c8068065fe400b4506f9c04fc02d3fc01ec061bcc002608062db02028880349e8f80003808208850004908024100013304e1288042080118d00116c80780800e591d9da4802a08003d112ce008064220968000c1380600038080351d002ad080160800a99439614800627a9380090,
  0x8023f300387c80260a9a005000008801e08006bb02089c8024022834003a02736000c02a1aa0005a06f744009008008ef37f70480a20800239006c48813803a428045e4bb57c00b20808bbb000378802a04383c000e096b0800100800fa1264918802a031fa400305d89dc00089058ac004605e4b80042082474b00008480500807d750040fc80540803ebd000bd480666c1600005408002bd080040900969900d80803ca7000b18820205ae0400920800f250c0f80801c084a38d00031880180690a8002adb89940006080009d01ace8804a1a518c00100800377019e24c002080008301f100801c08009a373a6b8803c08006b902de10807a3831c4006c081614021a0800ab501eab0817c0b52b800b404297003060584a400ca0fd29001460801ca3006d24805208000a7080016f2323e100421ea614000e0807883003380802a080ce5100228480ba,
  0xc5b20000278109c002e08007790123008078057db00398080500300a8a0817408000fb728fa88016080ada50004148030100fa400080806a4000c08e293f00001482620802501000780802c04aa58001c080363b05d270803808004a3003580800a43faac007a0ac82801c6587b4400060871e0002a0800c074c740c803803175c0006080152b00df108088080025f2e9500801208265b5001074800208029750020a8803406f7b001c40800175080017f02478900dc046770009c109de8015812b2a800ee15b64c01b608000290f9600801291cd0400429d6ba8001808195ef000378805a03504c003608b7c950000a8801a13a74c00720847da70000708088080009d03fea0802479a8c8019432bf70006608011470852648126cf9268007c080055154942080020802d9d01d81c8228080130d000e84802e0804bcb02dd50805c08005e7364fe8800a,
  0x27a0002085734500122080620901820c80103e0b5c001e08001610cb070801808011f500de608024087d5c700007880984f7278001e081bfb900034482be08001bb014e908012c28204001e0a0e50002808017e1002340809c046308010408046d50004008154939e5800721dbd1c000c09ae9c0006083c700036080380b01d43c80440800c733056bc80fc0800c8900808c807e5cce4800520801349006eac8032080ed65000160800a7dd06c002a0800a57064f0880261015b401840841c1d00003c80ae0801a2d04561881fa083703d00008c805e083d3cd000198809c285d200104080752500f8988034080057700ac50806c0801a17092ce88258061c3800b608024af000f04801208035d5040768801255eb9c00a6080605300067880ea08328c0038080993d005044805a054910001e0801d1b04f99c800408025f7001d1c800e2d2630004208024fb0831048016,
  0x803749000dc0806608003cb0800737007b4500dc020b14002409e97c00020527b0004015945000720800f074df5d480740e96fc01a208004bd06ee20800c3139c801463f24ec01c008016f907302c82ea4f9738007601c6d4000201ae8800ea0801f4b001e4c8034080065b008124800219982800520f14f40008bbeebc001009b523900000c818ca0272c0006080b3f9007bc08008112c300078080b50100074080d208006df024c948010042a4400080800d1300197c805204b0d8005a06a1dc026610e6f8007e083d84f00005c801c08048cd00054c808a080004f080014b14eb01004a080183b28cff4801c1ed044001a082ca73000200815a80ba1c0116080374500cfe080c60b246c01440804a87013f0c801008012d1003174801e080017f0e8530801434f328000a69d854002a53b6e0004e65ac840068080177711c924805a,
  0xc658bc00240800a8b009fe480cc080570b00039c8036080493d003438802008038ff032ba8803c0800e6b006df08088080001d0f4b0080780803aa500fe10816208392d100005480bcbe2a9c02460800269018b4880d8086ffe9000028812c038cc0003a0800089036f0c80ae03ddd00038b8750000220804c010172ec80300ef40c0062bb6a78019e081be1b00106c80d20868b63000178801e08001d3286afc80fa08035ef004968801208001330281f4801e080043f0046c8804494b220000a08000590f3fe4814a19e5b8003c080017f983880803c0800de504edf8812615266400840804c6100fdbc804a173020000403118800300800c4100bce881ce671604003808d1d5500002c8024031c2401300802e93026cf48092116c6000880800199050af0818e0bd0e4d000004816808026d50098248006026b180004080d2f10036f0800e08005cb01519c80e203045000063d482c0092,
  0x80269f0026dc801a08012df038588805801cab800801deef8026402ae3002fa0c944b5000004801067ff5c003e227c8000300800f47036ce0801c0800bfb005f58800608041cb0004bc8012bd00a8001e0819e0d000144802a2742180018071d780084080035509f150801e02a774003008009d90101648024081c4a500008480060804b6d000f00801e080a0db00cd1480900406d40018080007f03be7480500432a40022223c50001a08040a900e284806608004cd00311080280800ae70d1c4080660801aff02c334809e08009fd11db68800a02c22c000e0800f17004e08800408000e908fd0080d8080007102e890807e0802f450016bc804a080fe4100034082d6a9b884018608038cf001108814e0822b71000ad480369d4a00001e080202d0350dc8038080023b080035900946d001c0e576400b617da300028025860000e62c7ec00100800a13032acc800e080055143ebc880fa,
  0x8003c7204ac0806a0806b9501fb6c80906887940096c857a000da0803307009b84800c05ceb4002e0800c5f01894880548348d00260659210011eb6b65c0164080803f004834804e0801c550141108006083cbf50004dc800a2c5170003c024b880048416dd8008608058ff0005e480a6595dd00050080004f037a50805487d678037e0801c3d020974802a08c59cf0000288076080a7e30002348036081172f000180800c2375e80050080a8d70018588082083f06d000594803c08058f100582c801e08005030a3e90800808000b3595c00846c08175d5001908808a3a4154001e08045af0003788008ced808000c02d2b0003a03c92401040801a3f1712cc801c5c4954000e0b8760005208ba640032080174100261883000815bdb000ec88024080d9570007108016080097100515480cc0800d69006f3c802608037d501ac808006cfcae40082094b9b7000030805a,
  0x8010032f096c805408030ef00334c80ee080075100a41080f00aa9100578076700003a083cdc700048c801a0800dff001fa8801208025cf003e5480ba08005cf005e4080784cb110009c08432310004b880120c2e3b300000480340806c9b004764801208006d39e73a880e67b9394002a081a9ab0001d880041e39c0001a0b84f9d00000480c608058c7008800801c01c36800ae080204d029a0c801e08062650018f0803c4d5488001e674c04003c43df04001202f160000c0801ac902bab8802c07dcf0009a0800d0f006e9480420fe058004208007733bf1cc80320801933009610800604d9a400a008003f5128ff48054043a4c0212080ed95002a9882560809cbf0002ac829c08001d32f35b48142084767d0001b080b408008ef1086d88038080017b08001f701b38900280883c800060a4d54000e0801a4d006d0080185966f0002a080118d002b6c801808004a902f69c80045774f40002,
  0x800a6f4c2e04802a158358000e0800a39065d2c821c0c1984007201e700002a080016100cd64803408011a71c86b480f814ac44015c272f0c001008015412005d48038080030500dbc480160800e9b01cc20802408009eb30655880840810e8b002850801469db38001e080063d0f26fc80580802a010097bc801808006f131f2b480060627c0009608078400860803e81018e1881fe48ce3c014a0800eb743f86881fe0801b6b02243c815c080160f29faa4802a0800cb595ced0803a080027705f604804e080061f8f23e080481000035080003b080bb10078124620000c08024bb072198803e0820d6700089c80400ec394001a080586f000ba880640800167044cd08006081112900030c802c020d5c003a0cca0800560805c4d0002cc800c0cfb5c00700803cf705b71c801229121000480800a21003d2080fcb7da280012036cb400e40800f0d0459fc810e08000c1080035902f3a1001808002391cacd0800e,
  0x800617101674802a6eb108008a0800a8501d30c809c0c4bc15000004809c1117dc00780805d19000dac801c08027b303705c802a080020b009a38808c11c1a0000a080025f08007e1008d55000801ba84001e02a980005e081abe1000234806c034fbc00322b31a800180801c8d02fc98816e1ac7dc000ab281f80054080bc03000fc08102080092f0176f4803e07654005b21122ec0196030a5000480acda0001843b150001a2af09400120800a3d019a9880042e3230003820e16000480802f410039d0800a0ae27c007809a3bc003c080b0e10004ec8026080375d00a8588004419ac0003008010030010e080508c7bc0003a081569100054c8122080038f004478814e03b8ec010e0856a5f0000308002080114701d7c48300080249b009a3481f630e160004208000c1058674800e0801a050009408058166650000c08423a90000d88036,
  0x5447bc00f608005ad309b98802a080139100ed04802a08009a300f11080280396600036279bdc00420800eb701fe3080180814b1900030080ba0575c4003c0510b4001e0c89280080aa32d8019c080008908002a1049ce102b80800829173e508002080dc39006b748088080344500246c800e080929900620080300a9a6000ca08313c30004bc802008d884003aae54a801c808000bf04aa7881ce0804601032064800e112f30002e08024cb001a04802008cc3c00be26395800c0610578001208008c3050694807a3144e0005408616800160298ec005008007613fa0ac8012081b451000248802408030df0117808006026494002a08056ad00b6208006080a4270024648090021f7c001008009a9004d3480500a597c00900b168c00a21b21b0000608010bb00f974802a094316d00001080520802dc501f26c822408001b71ed3fc806a081e5830000908032,
  0x87125700017c82e20809e4700070082526441c400060800a7f01579080040800257080052f00e2c9000c0242d0001202055c002a50dd38001a080d34300067c802820a06c000c197fc400d80808d410005048048074e1400b60acb1000fa08041bd012aa480560802bf900e030807c21a48800060806e89002b14802c0bdc391000004808208026650a84508026080024b07385c802a08046030006d0801008072e3014430800c080051b1eb748804808007c30196388336082d15d00060c8042086ad80126080062b95415c801a080017f0143988430314ad800200371480078080010730fbc8801226266c001e7662080016080872f008484801409866c004e032cc80058080156b00a0c8801218822c00420325e0004a0812fb3000cf481600e964c00500804423001c84812010ed6c00102596a400563dd920001c0800f31006af880600f6d080032,
  0x16eb08000a0814fe700245480780fa5b4001810b384004e094ed802cc08000e9080028701e351001047d45002ee08008dd37f50c804409b72c0006a26c8000160808e7300927c802a080201b008a00803803055000840800337005578803c0800647104c30800a080015100ba54801810de8c001408077f300029c8024080067919c33c803a3fdbd800389e2ad801a20829a2b00014481c80800d691cf68c800c1b4af400f0083f5ff00003c8036082c2930000c0804208272990004ec8030081106b001c14801408040430008748016080dda1007a588036097f44008c0803a03001564801c0869dc002a754b480008080016f08001a3050a39001c0584d000ae080e557001b0c80680803ad50021a481620805d05009bc080841039a8002e08001a3080049301dfc500200ee94c0010080109d007b3c8192087c163000078805c024ca0000c206708004c26f9d0005015db500186,
  0x8004ff00c1808002080189b002f6c803008002dd02151480540800b93010574804e08002a1a33c4880180b4e7cd000008806c080a5a7002db0802e08003cb00ab0c800c08148fd000b7c802066e96c008a03e37800580803059007f98802008026dd002ff8819e08174d30005d480a6080259f000a50804808001b701230080800818af3000a0080181500d000643b3ec8002c0880e7300013080420801e2b06de04800a08174fb0001c88068080201d000f388016067b2400720800ce3189768801202cae4002602541800580900a8000c08004a3cc330080da1668940528cbfb0400100800c41008f7c801e0307e0005008035ef001c0080224d9c64002408004b106f36c80500801c2d000fec80a8081c9c9000bd4801001cc7400562a600800120801d87006d8482100800617010a5480302273a4002e0800175333018801e08003d10081e4805402bd94005a084e415000120805608037f3005194807e,
  0x79680011a2083740020790bf400360577a000408030a0002401ca58005a082444500054c819408003fd080047f005e3d007e84a400040608001f3030c5481740802e0705d174800208593d70002d8801c080001108000490dd13100504df530003c48bae800c611adac003c080fca700028c800cda7dac0028080470f02243480200800925003bcc80dc08067ab000cfc8012080061f0087f080320800281063a24805a0bb37800be080084113d9048018038814001201b708001206750c003608059e3000558802608008e92e420c8012080970d00840881840b3ac0013218e5a400260221b0000c08078250028a880300a9398d000008800607144c003c01bf140024081e27d000214802804760400320802e1f02e588806c69f7c001f608020fb00140483b4170e5c0026080c99d003ca0800cd04548004287856c0018084bc5500010c806a,
  0x72eec001c082223700039c804408000c5013d448028080480b042fcc833208069b500029880040f3ae0001408002a5005a988016080c91700015c8006080025902ae408030040f2000180809e0b00e07083c8035f20006c3c798800460e54640090084ac4700027c800c08001cd0f2ff4801808721c7000084802a08000c108001df01ab810030080e9d700102080740e8c580040080448f038e38802c08033ad001f6080241c4a8800040ffdb0006008007c30024f080920812f2b003e54807e08034010007d0805e0800b519b6394804208013af0528f081c40800d017e2a38811408063eb00404083d8080009d024b9080580800b2d03e76080440800449086fc8804808006df017f98808e08025930073ec8014547e44003a08008e9107bb0802a08005111ed9a4807e05b8c0001e06e04c014608214910005488040080481d00073880060311c4008cccd7cc0022080044500513080063c5ebc001a08058730005f08028,
  0x70bffc003c1ab83c004e04eea0001e0f7644001a48ddb0000408024fb015d08801e1d343c0024080111504e7bc8006724638000807d5b800a6283d9400301434b4003e08020ed152ea0801208000df02195c8136080aac50001b08098080038b01bd6081ae080157f0087e4824e0813c7900038881320800f1701255c83047642bc00120800d2b14953880446e90f0000a08089ff00093c80200801319200ddc800a080080f01222880a4433e2000280807cf700129080aa0ce1ef50000048022080112d04b4c8800c08005570270608020080a49b000620802a080243d0201f480121389e8003a0fdaac0012080205f001c50802a1d51640002080eef10003288100080d88f004de88144080031d018810800208004a9b45c3c815a9058f800180874d130001c8804408007575281c0821c0801ebb0063288102080121d076da481d408013ff2a226c803408008bf08f28c802a040c200002,
  0x1deac052008000ef0800185016ac5003e9abd6000284800003b2407082540a3d6800120801c99049c7c803644f48800289a423800a208087dd00a2cc80069274f800320800fe900125c803408212b3000594801a0a4938007010000fb0503e88062080274d008144804605dee80006080457d0057b480260801d63003950807e08004cf02d34c803c0811f63001ffc801e2c7b0000425f941c000466c84c001a0805bf101fdc080180825f330005b08004080094d0087a8804e2b6d1c0032080028106f7488082080074bbdb154808008029ab00098c807c0bbe6c01100927f402160800097024ec083ea2027cc00ee01b9f0005c03ccf800ae0802c57001ea4802e080044356d06080480804c7300d530805a747b64006c08011ef16308c8018080491f00075c801e080052f0118f8802c24b0c0000a0800035080004f0bf9c5007a4e33380004c63b10007408000ef142aa8800a,
  0x80009d053d00831a0808281000f5c8118080114502651480200804bad003d8480be4042e0000e11e334005208019cf02ac60805c06293800060809e3b00025480228ea868000808007bb3efff8801e447e7400580800c7300645c800e4ef40000420fc86c00040257ac006c08001c90800259012f85005a3221e802ac080455501ef30801a08030c7003fac8012612988003c044a40007805647000242803a8004c0800607006810802c08004bd00b18880120805fc500029c809c080170906a1cc802e2852a00132b4d8cc015c0802e03003d7482be6003d80044020740001e152cbc002811cb74008601ea4800120800f4d60e8848012031ee000880800fa71cafd0803208002390c5744803a082505b0001c8802a0c0aec010205652000aad85854000a08008f5003108805c0871c9f00008080060803d3f003f34809a08024f70009c08092,
  0x8003a108008690054310006029244001421038c01360863d4f000030803e0815e3b0011448426080743901cfb8801e0252f4004c080d2590002dc801804242c000c08037610156cc805608002a513cea0800c0d55f8005803cbb8000c080039703678080fc0f565800745513600016096055900000c804e0803bb90007f880140803833000cd0805406143800220804bf1010dac80020797c0008253370c024e02a26001daa62194001c080576100071480120800fb500555080140801051171f38803c0803b7b06bd50802a01e8a40058032c1c004808540e50002ac80780805a8500501c81a07e0aac000615dea003e40e62a80046080ac610001a480440802c930086bc80240861ec0040367704001a15bc780022b4f9540006080854b001ff880060856adf00003c802004e61c00a8080abc100835480340276cc00240800a9f003b1c8096,
  0x98fd8d00001080600302b000ca0856c6300021c802008009e309443c801e080051b00e5a0806a477b94009c08016c300b93480ba0afaa0000e080335f0248e480b408005ad00430c800a0800c6d2bc4e8874a057e04019808002ef0133d4806008d4d9d000054801e08005c90445388008a18058001208000ef94ef94801824f5e4000608018a701e398801608630f500009c803808094b50004948034085a86900003c8098080009708fbfc802408002a502773c804c1ef264001408ba44000608007cd00d250801271f08c005a080025f2a07e880e801f6f800140805cf9008480800c020ca8000a01bb04007e4863780032458024001e02e4a80060319798000a0800685004e9c804a080010f5d28908004080028d00763880082912d80016880ac400e608002698a9ec08066080188502629481da1cde40006412ccd80032080187100287c817e3989880084,
  0x800713002244808a0800a31023280805c080112d00203880104466e80006082f059000714800e0815295000580803c05b05800b840aa48006004e10800ec08000592e600083e201fb9c0006a0e69000605c7330008a0813ba9000bc4806e3a3a8000a60936b370000248008021014006608049b501fc18804245f344016802b55c004028131c00800804c0700911c80a2088b519000040806a0800ad903cce4806e077830006407f5a80048648858002a50bc8c00e402a564001a143648007c40c470005c02ffc8061c080219500f600800ca89198003206818c00300801a69000c048034080010d080024b09566500620801d711beac8802a5063740070bb5e4c002a0809e17000e70806008048cd00a05080f0080006b02a3f0802acee3a4001a080157d14eaa8804c09a350003808000e9011440801e08b68f3000014802a,
  0xd8a09000040808bfd0006d88018080008b043068800e4c99fc00601afc14004002834400564f8dd0002a0883c40084088ad7300007c80ee08001fd1a902880fc0ebfe000b6080303b000e5c868208006cd0095108030195030001e068814001a08088370052a08030080a9d9006bc0805a36b3ec00280800aed1e36e48060082910100041480060800665021990800613f3bc000808079ab003f448036080063d007b08802404666000162ac9840054174aec00aa027688004e01b8e40010cae114002a080011b12a368804e05079c0050a9360400281f4ea4002c098f14015a08008bf003ab081fa022814009c080824f0021d480e80807d9f00044480b60800dc91c83e881b608185ef000254810c0803acd00272480860df46800e2083851b00030c80207c84fc0052479010001808000a3080048b03db01002c0243b8000a,
  0x80293f00b344800a09b3863000018804a080189d27353c800a18ce10002a0800e4b189d2c8072080032b037ff88006080152b017dcc808c080653f000e9c8016080683900094880240803bf50060c0803c4e84d800920802c5900598c80042a3cfc000c08013c30964ec808410fcbc002a080786100028880300800d8d0019f880440800a93019b40801c0801aa704f1e880543848a0002ad1bac4001208005db148d5880f026ff58003208003b97228ac802e08dfd800021a426c001c0858b4f0000e480840846b8500012c801493cb3c004608189f50000f08026080166d002cbc8028028b3c005a08001070426008002023f8c008408016af00774480e2080057702d090818808001a5251a20827a08008c310661482ae080010d223850803630800c001c084825900008480560802e93001480800a26553c000c080654b00128480bc36caac01060823a6500069080663793a40080027f74005a,
  0xcb99cc008a144c0800100e2638000879bfe80024080059303c2f08034200f58000808177df001138802808088f30004c8800c0c4770001833af2000960806ca101229480740800287227b94804ebad1300018080158f00268080f0080007103bd2081140397a8043c082926f000c0081640801d9503e21880406d225800e6080931f0046348070080433900519c8078080061101aa9c8030078f240084080245f08f0dc801277e530000808000970de080805402a428002845c6d8004e80075400a21866d8004a1e13dc0022054c300008062d400096080220f0bf93c802208000bf01bc3080060877a050000b480024bcdc00048080092fd08a70801c08bcb63000018800289b15c0028087f80b00014480aa0801c190b0c50801808021850009a0800a0d2a44002a080bc1d0049988012808fec00b602aff802a60f025c01c8,
  0x80543b033ba8803ab29974002c1f7fe400ac09d764004e0802fcf004338801e0801d9f102fe480300801459005dfc802a249b28008c7f49300006080b0530009dc80060811a3d001268808808001b1008688805a08008db002d3c803046953c002a3f67e000142eede80064084a1bb0000f0813408005d516641880220863a3f0000848048270cfc00140bab233000004804208005bf0027388432080055d0055c4839434605c000208018430437988024080010d0483708048158060001c080026901a958801801d11800120800fef0075e4813e03f8e800b40251d0003e09e354000c021374003a08038410018d8800c0816145000e70800210ecd400580800fd11bb24480420802f0b005f58803293793c00480cebe4000c31a21c00100e8c14003808011e7003734825ca07304040808190c004a08001610c9320801c080b9630005e88116,
  0x7c3f8002c0802ea5000590802408039bf000578805423bde0003008004ff102d0081a208005ab31b0b480080802ce908482483c05b8cdc000608094e700b2a0802209ed34b00000c8018080008908002930376ed001e2c4e10004e0800805037dac80140eb564001201a678001608000430f281483b0046ebc00e4080549d00d7bc807e082bd930003c8800a0807a1b0021e4803c08024c5010e9c802408043690005f480600500dc006c04a00400560800fd1118ee080a8080031d1bb53080d00800cfb008bb080540b20380140080285100f54881840813a2d000600800604d1cc001406a5140018080114701da94800c0b86340010179094000c080062fae17c480624c187800520800d7903cffc80200800a976da6fc8022080069d06a620804a0802b27050c148436080033b0054608066116ae401fa0d1e600048094f7000be08030fd0169a48014081eb0b000f8c804601ad600014,
  0x5e88b400040801639011d24802609fb6850000088058611e08001e9144fc000e063400001e085fff300003480604e794c003c13f39400820697f800b6080009d080022305462d02c213d5380078091915f000018801808000e30e731880440d6d30019208008518bbafc80280802f4b00072c8062c838b800700822225000eb8803008001f738cd18805403fe1000427e0d74002c0449a4001c0808f150110c4808c25e25401f6b089f80038064f7800e47400800060080136d000ec0800a44f3ac001a18000178978f8806610000135199a481ae01ed500240de04b0002a0800943130e84803c49ec24001ec51b88001e0800af112b664805a0800295b390e880440800751300d70802a0806b8700134c8148080230900071483440b8784002408007c900869c80767f25d0001e083d1390000fc80146e5fac0022080076d0052688030,
  0x80146f00501c802a08004eb04e0c080500f0820001e0801b4100ce2c800428812c0042080d7210044e8802c0823a0d000080802e0800209010374803c081c48d00198c80480b4c5401aa080011b04276881fe0803871000aec8162080017508003a101f219001408bd5f5000020801257b14c003c01ad4c000a0819f6d00249080780800c91062ac08342080644f000d1481da0801a4d057c7880182c3cb8000606a5b4002c0fe8cc000608006df00e318800602348c0006080dae70025d080160800b3f001e6c8012080009d061800804a5b3d84003604870000cc071828003c08012fd000e30806a7e036c004a08001a3145138810608016db0018548182080143300cc3880640802fa5051090801864f980000808002bd0800425013731002e080883d00135c80ae08001bb017b68822e05eb3c00c20800e8702a0e880120879dc50000ec80282663dc001e0800dfd08c44880d2080064d21be4480500dd43402c4,
  0x8051e3000b28800e080b6d700032c8088165ce4001414e01c00c4023ed40044080063d58330c803402a84c012808003f501acfc8046080001f3763b0801208011c50684b480240ae2640038d019840034988164004e14aff0006e08a88a5000064816207241006fc0b4328004e904124005e080064d01f1a080543d29d8005c1822c0005a080926b001504805208006b90eb248801a080059f83d0f4801003725400062f72b8005c086679f00007080580800af301d6a0802a11022c00143b2cb40012a8b600000a08046cf00eb14800e7e5fb0001005a4b0002a4bc504001208005ad7df02880e40800d2108b950828408008bd149c48815015be4804f0080252701d8c8803220080400420801ca51bb300804608416e300005480020805a5b000410800a0800971010be4802008a40b1000074800a08011f50e99e8801a100002f54bc5480a0,
  0x80007f110304807e08004c700afc880180804d1b0005b88012d624bc005601f808002808d1ac10000188036080028707794c83685061c4004e08000ef7d7e60843836e330003008017d516265080048667480012020cac0044080153702056c8016080068380aa50800608001eba1cdb4802c080009d0e59248010080061f0a1c04801e0a1cd0006e7797a4005e08022670384a8803808048e5001e58817202cea40024b0a3b4001e0802b6d048d80800e17092c008e03cf78000c08009ef006cf0802a9647ac003c02cc340320091a24020e63e958002a059e2c001a0842b89000080805a08028df0564f4819e0801b3b000a7081fe23ed8400420a29d000ba080b569000d7c80d008005c92c7294804808512bd0003b4800608005bf945de08012080006b0618e480360d4790003e08018d1004f3c802415458c001c080091d00225c800608002570124c88018,
  0x80259f003918800204400c0012024c10005e02bca4002608104e7003958808a0ce24c001803da0c0016080001f080006d2b9f69002c080344500058080100800a6f103aa0804214eca400020800185183d18800a082efcd000354801a08027a70116508024082d1870005f8804208001cd0c39c48054080a943000214800408023f900777c80380800dd52339cc80422a206000660d58bc002a080003b04f70080c60801dc5146cbc80b29ed9f00018656d600260039aa0001e31a504000a02565000500804255003a1081aa10bc34011a080250100417880fc083cb0004602136c00a222ab2000300800581018a8080323b6dbc0048520214001c080033500f00c81200802419023d0c806c0800305035acc80cc31a3f4004202f520005c08002950deaa882020809b6300024c80144e6a0c0054080008908000ef0cc995000406270c007a080062346fd38800a,
  0x109740002a03e3dc00b44dd99c00780801ce100fd5c81920818e0300231080324c012400ba03ec4800820b11bc00682dfacc006631902803e208084af001fd480c0080071f45e0ac80080809c650010dc804c29e1ac001408008e1090f048012080aa350038c0801c082fbc7000258801813f848006e0800be1541e14801e060ec00010025260000c66e178011472d6e000740800dfd0c8ab881f8256c18002e0804717001aac800e0970d7d00001080cc080089f0232d880100801e490013c880180800eb71585f88056080029302aa9c80100800f290083ac804e08055d90089408012080002908002771f16ad001e2210a00018083730f0001b0807218a23c001a0800dd300489880720329b4013629278803361b752402a008079b701445480c608000d3206d908014080043f072da88028292ae8000e083fe2900004480a850f11400f60800347152ec08064,
  0x8002f91020e8800a5a189c008408018d1027ad48056069ef0000a1a40fc000e1e8b00000a103b540008065cd4002a033de8000c0802d9d00c650803c1aa448005401b050000a08031610262bc82fc0804c2d010ebc830c07570c02b888c2c40004080b6ed00104480120803437000a5080843eed28004208005b300aaac8002dc6400001e0800d85036b3c80160801df502eb188026080083f001cac804608001b7021fc0803608006230045cc800e047f0800640802ae300cc308126a699d4007a9e2030008ac27b9c013e080b8eb002620801608056d5000b948084513b7c00329bc51800a0b94558044c080089b1b2630806408005e726ddf8801a080044500f49c80220800f3101c1d080560216c401020a4440014e08013ed06d284803c0800f0721c0548008211aec002210db38006808000fb027758801608000a7080026506bb5d004e,
  0x5bb7c007608087c500e8808018080c8810076b08012080166f001df480320804eb501ebf8803a92ec4400268e3768002e0236640116509f80007605922c00320ed350008a5177e4031824205c03180800329093efc8052082c3c900013880380800f17261bc8803a080020907ead4804a0561a0002402d0e800520eac54004a08003a90062e0803a253d640042080149f01a3b88056dbe7a400ee0800b7bb10360802a080036d343ac480060800293022ec080261a7974009a0803a1f048fc0801208256130000b4804e0804c9900e700807408003c701be38803a695bbc0014080da0500099480160564300006880f2c008a02979000c00800035080006d142351002a080155f001e6c829656fed0035a0a40e400100352bc000e08065ff00dc408088080102b24d770807208000c718411c80480278c4014a111cd801bc08002a52bc950805c,
  0x808ec70019bc80604420a400080801541000f4c801c08010a30403bc800e3002a8004608000e509d1f480ea4b63a8013a029c140058080023b03366c8302080033708004e100596102340586a800c6080085f02aa3c81ec08d377100002c801808003470476a4802208057c5007f20800c060408000608006116fb634801e08032a70012c08030471360003203eaec00220830280032034c3400660811767000248803a105c2400420803a79001110800c98a64800bc08042e302138080280802a730006f080720805c470020c4804208002ab5d262880ba0800c6d01152c806208051c102de30853202343c001e0800aab112530800c0348d8002636afe40034271fec00a45acebc015403fabc01b80864bc015440bf54005a0800c8300a5a8804ac3c194001001a13c000c08018df147c24802a076cf8001a85efdc0042143db00012,
  0x8001c100a78081300821ea5000420839805dcb0003a089ff9d0000e480500a33c400420768f800041298700044080165507b098804e0807d1b0016b4803c080058100943c801e50681800042d51f0000233e57c0076109380003e596624002812f15c01bc0801f9909c3cc82e83e2fd4001a169708003c080118d00364080180801357000e30801e08001b10d0774801601dfe8002408001cd2b1e20802a080392503147c808008708a90000dc83221bc318003e01ac14010208805cd000058806a0800ac10036e480200800a5733e26c802a080010149f3a0805808003f102c01080360801e3d00eb7481024b4a4000f2080215b003c7c80c438edac004a08009850f0ac0804208003770083cc810269eae80186080715f00bca4807c082626100009c800c08129e5001164800e08008bf430180802e08136c700162c8060080f1d500021c802a0800107047970801242aa7c0030,
  0x80233500362880222636dc0198080067f256f5c803208010a500c2b0800c01b2f8004c08028070033008006156054003c080055102909480aa080224b08877880100827cf7000078801408000530affa0800408132e9001c38824017cf28000c080040728614080740f80d8002a1ca5340072080c7bd00056080420982ac1000014803c2ca5ec0174080cd090001348058080001f0a6c5c80023dcc58001219111c003c0800fef03aafc803608005e7010a8080d8080121d001db0802808226bd00078082fc0803f67000568806a08002933c1644800208004c156c1d080341097280032080713300da74809a09d2300072c81f0c0024080094d0599dc806e2a2d68000c128bd000960a4aec00700805957001584800208225d90003808064080da7b0054788054142050016e08003350b247c81520811ec90000d0808808018f5000d808104539a68002e06d92c00ba7ea4280014,
  0x32120002e10a19c007e080862f00238880260804fa9009374808a08002d7424078805e08000490a7b1480362bfe0000600800119145740804208db99100003c80da1d1608007c08061930059d0811608010510089e481ea100001715da1080f008159cb0000f0812e036544002e0e62c8002008137fb00011880364437f4002e037050003208004eb003944801c082cf59000084801416e05c00600345ec003608017b9001280809a080035502567480d408527ef00028482d00802f83000e6c817801a7fc006c081624000c03887400660800ce30014b880440800e21002530802208000ef0b028c8014cae0ec004c0933b3500003c801408000a308000fb016c25004008208e7000bac80b40811ca700053480560801a7b22aa10807c08008290089e8808a0800d1f159e7c80601644e4003c02585400020801c9902a5f8805208002dd4e2ae4802001af140036d69538004008040250143b88038,
  0x3a4cc0004a0496400b008004811b18ec83ac080496d01679480d80859ec0236b0be6800460846d4100003c80da080834d0003c880160803ae1000ce4800e08007c9001c908028080241909cfc0806808006230f5590807e197114000a082df97000360803c0c7ba8017c0800c610018708036080052748f1948048c840c4001e0845845000118800a08022f71012748018080224f002ff48006052698000e0bf84850000048040096daf100000c8006080015b00f0c0804a0f74440016080022d03a20081100802b4f003fa080d2080139f00115480c4080021d01478482121000043864b30804c127a880096080253d006bdc806024723c01e804f4bc025c064b6c019a080033b12b2f0800c0800a21002048800454d410003c0800fe9007e488014080210d008a108048100900007008040a3019020801e080232700eafc800808049b5000c948144b0e394014a9921280004080cf9b0033308068,
  0x37268002e01e264000834c39c00d887ad24002408f7177000044809c080057700b8c4803a0802345002d4880c8080044f0039c883b808001cd080071f008b3901b8080195b002af8818a035364004e080c03b00019880b021989800c009588630000288048046df8003a08466f30001a4800c0827d7f0002648024080092f0089f4800e0801849001b68806a08073e5001b3c801ab10fb0012608ff775000044806408248f50002f4801e08008e90317a0800c08005f30072d88014085a2830000a080541fb8480078088b9330000388256081de790008048030080019108c85c858e240d20003e029404000a0483900006080043f8b3b8480360800bfba9a028802c080bb6d001940801e0806aa3012b4480f608033ad01c0a88006084cd6300006480220800e2f001098801202f4b400240801f850011dc80b6080003b0aba90801e8916ec005806680400200808923001c0c801208045d90003e0807208271490000bc8024,
  0x2cf500024b31a58007c080013708002690445b100381a15e000400801a7d0061e0803608009ef0064d4803c8c6fac00743a10a40048092be6700001480dc080022d42822c85a208080f500afd880885bf54802400808d71000888801808003970526c8801409905a9000020802a0b0fcc000a4e9468002c0802d8901aa2080120800fa30274e4809c08027b300b3cc80d20a4320009a08006bb241b3c8032080313901fd08801c0805e5701b7b0802a0882eb30000fc800607ec3000320801d0900691c804852b91c000a08001a3603d088086080107b01117c807c0800b6f025e8484f8021264032a080702700aaa08062080877f00437c801008054eb000f54804a0802dd301b0b8805208004a31af07c80320800b5d1226e08072080336702e0dc800408010fd518a84809203f0d00010080007f02c7908012587cdc001ab9e468007e08001374b91b48022060498000e086b6c9000184800a08aa2b10000188050,
  0x8041bd0027fc80121a8b30007a080268102d7dc804008696f100005480565df6d00184080263f038c2880560800e6b00450480341f4f64009602d9d800360808c9f00df2c807208031ed00d1e8801a22502c00100f9dbc002a2e2bd00012080269f0006548014085e7e70000dc808208006fb003a20804e080138b04353c817c33b64400e8080091d00198c81b20324b800dc080006d13aca08042080024b0ec0f4803c08011a701cdf480360803e41036288801a08006bb03910c80821800011080006b146041003c0805437002e68804a08004a305065c805a10fd80002441b4c801ec08007c304f16081d808021dd053df080087bcb60001246993400ac0803f6700660c801a0809ef9000610816c02ee480186080701f00450c81884ef6d4004005c2a4002c1ba334001208001cd00aa008046d940f400aa0800373146720802808004c7005af0803c080001d08000535f38690020064dc80024,
  0xc081b8008a0313f401440800337431abc8030080c0f100049c815c02f204003c255e3c002a08005c900269880180805a0100bf488064080b449001320805a08048a1000fe480120800f17022158807404dae000460800329291e4c80d8085074002408c617300003c80440ec1f4028c08019db00650482760800517006090805c080166f05f0d8806408002d70d029080fc019e4800320773d40006cf30c8001c0803aeb005a30803605da44006e381bd80120058d68019e080f35f00013c8072080008309401880340800959001c20803c0800e572303e8806c08002a10058b080985916e0003c0c46a80016083ca4500015c8008952f7c005a08017950ce33883c0080022354a1788256080725500d92c801a175178009008446d50000f8800ab9e44c000c0727a4001e08000fb031a1080020801421000ecc8016c3d9e000180803d0d00543080660803f3b0512ac8018,
  0x834c2b00064c80122a4838002a08079d900f674801208006830041008078080010109fd30801c08035c30005e8802a080033b0d4c4c80800a69e4006008016af00923c80dc080010108003350178bd00627eb428003408dc600086080011b051574807e045e78005a036dc400060554d800640803b710020d085ee08045a30170dc803208002950082d080480800599009880801608098f9000f9c8006080a93900064880aa082451b0000bc805a0d5dc000ba08006d90045ac805e5959b0002c3f288800640808c5d007f50801e08055ed00d164801a155780003602ed84000608000c1080016721c869001e0800593040ffc80240802a9d001bac805a08000350659b080460b5ac4000808001c9478f1c803006ae8c004017991c001a0312e000b4080d1bd007e68804008004e1080064d005fe900083c5888002a0800c7301e4f480286bf49c00080811ac002808088910085148008c7b104001e,
  0x800089042a9c801656f19000680800f070c2fe08016c7ac7c0026418aa800360809ca3001e04802801f7c4004203d4b8002a08032c90412448002080002b08000a3071651001255f83400180340ac01960800dff16bcf0830e09d5f40358080058100a50c8048038f040026c570b8002208020fb000f24801e438c1800bc1346b0000c2057a8003a0544d4003603ae4800260803dcf00089c8016080030101b3c080262997dc002ad50ce000120803fcd0089ec800c060fd400780826fc300056c806028a17c002808003f5004164803c080f48b005f64800e221bd00028056d00008a08000e3080013704fa3500b6080003508a880827a02f76c05701158b400b4080015b09e8a4800815ea74000c93c8e40004080013d0bc84480060808641001e78806e03be0c000a08003736d7ec8800c08004c10b8e0080020801241039afc8030,
  0x1515540206aa0fd80006081cab3000a6c80be0de0f002e489e778011ec6572400c60801e251ad00080c02665800056047dec00a26384b000288a3fc0004202fdfc007409571c0004080077900dcd480500b7254000a02c6e8006e080a9eb003c34809c08159c1001e5c802210ca40001499192801780802b5502d4f8801808d269d00001880380810321000238803c0fe230005e09f737b00000c80360eb18800a8080062395d7388030080463900a188802c08044c900572080d0a6a7c00480082a23f000cc08044c686080084081c9870003b0801e0d78c400120800d790025d08012083f1a500034c802e15fa5001023a85c4019209604801700800281008978808a0813b3d000dac803c0817cb300152c800c034e640048138e4400220a6290002c07c8b800940953d0005a080a0d9000bf48020,
  0x80076d04b25880500800c2500287880468d57fc00f208d5bf500005880101c4b6800140dcd000046b792ac002444c37c0060d361340048020eec0044080060d79af5480160c3f1800320802f7500406480060f6668005a081807d0002fc80c42aa91400380800139080023900e45d00341375ec000c0800cfb148eb4804e080010d08003d703c271001404e4d801000800a7b14b218814608000b5080031d020fed04b00871db500012481e4080135700423c809008187070012b4801a0b8040002e0ed54c0042080016708c0a0801e0800151080022d01d04d0072080099b0606c080080800779002a50801201c214002208023c9001008804408006a18397408046021dec0026080017f2474f880ca0800295016f7480300cd53c001e080009d080010d032a79002a080164f145ee4800208002390ff62080360802e1f04ac74801e9c369800160864840072080189b001638800e73a9a4002a0808eb10001b8818a,
  0x8022db001dcc804208013bb024ce881d8080144d05d28880e612e7ac00480610ac005e1229d000aa0709ac007050409c003208000e908001850ba7e9000405c5b0001e35543400e02caf44003623c548007e0892a410000f48034327d8c003c0800ed5010284800c6729cc00560800f9502f9c8800a0abd8c02000800cf7003df480fa13fb00008609825402da493bc000906973e0016e1ed014021008004ff0562bc801e086d1e7000048805c0355300010080371b01761080500800a810046f080224918ec004a0856a3d00008880360e9d9400a60617a0001a080119b003694801e080546b002770802e11900400a2080bdcd000150801a21c10c0072080021d06cec8801c0800985016f8081b815a27000ca080782b0029dc813208012df02c05880b0080264b0026d88060146c98020a91441c0318b9df7c002e,
  0x80a7b90084f4802a08025bd000e30801c07642800120a3aac003c0816c450004ec802605b19001aa08001d3879ff4800408003cb7e699c80380807a5f00483480c4081c9190000b480660801525002cd0803c08017f50015a88014061af00132031d2400a203df180004080049d44dc00802454efe8026c08022ed0015e082203784200006d4e9140072035f10008a13a46c00600512dc003608006fb00387080a808047c3002760806c08007e1007278804aa56674000c981f74013608004c1059550806209b052300001c8076100000d412080803e08012b51d812c804e080090700f398800c0836e1d000130800612b75c005e5a6198006602bdac002c65acdc003c676bf40070080c437000474800e01c370007e08001eb0083a48016bcc8c8001208019cf1063148002080017f0a38a0803c0b250750000088046080388f00134482dc2d28bc01f4,
  0x4a0d4001e080ab11001a088006b669ec00420800a1f0031d88016089cbbd00008480660d7e8000a4cd725800160800233019d34817608000bf026fe08100080069d01446081b008002570087c0817416cc9800e61ce2e4041eb650b0003e08c5dc000c08012fd06192480160800e9b00693080300801edd00243080060800dd30011dc80780810c79000714803205093000480f67c0002808175db000c30800c0805ba3000eb881040808db50003d080306111100012047bdc000a080041900898880c8080006b08a7d880160cbbec0054080013708001eb07923d0044080080550cfec808a030958003a0801499023394801403478c001808251db000fa480b208004931dfcb88156080085d2739e480a208009d913f9f8813e2306c400980805d6700031483b4089ff0700001c817a0814bf3000230800432bb48001a08009a348db0480782f90a40004132bc4001a3b68e800a2,
  0xc1b584002e08001af0171c08050082ed5300016080e4080205f033b4881c80f98480220080076101279880a2080163d0035dc80aa23f53000c427efe8026c08415c7000370809a08000e9080047f049d4d00180800301016b24802a08000490800133329359000813e938004008002bd04f9c8805608001a308001b100a54d001808061e1000404802a086442f0000e8802e080075100c864801833cc9c00bc08007c3003cf4801008006d30126cc807414c7bc00f4b880cc003c024ad4000608005bf184860801401ef38005e086ac0f000054802a5eb528008c080001708001cf5d5a7101f609a45cf00000c83960800295589a58841408002c50192f0800e08ebb2f00001c80060810c190014d8801c0800f95011730801208004b1005ba48026020cc0000c256b88002219d334001211c7c00044080aee5000d48802a074d6400060806d93005068807c08002f9007fe0800840e890005a0800b57008b4c8052023b98001a,
  0x8006df0e8cb08008080071f0b98a080280829b81000090806630a5fc01da08022b70604b082a20804091026c448052080015b05b7e88032080cb6300058c8004061014001e0fc840003008006412edd608026080397d004c0480345ab76c008c0bb7b4001e0828ea9000068802a47ee94027c08006d30047548102029768002e0801ad700ad94804441be7400ca0808f9f00bf10802cbd857800a008366dd00013880a20850abb00003c800c0800a3d13e2ac804e080014b00d980828a0804fcf0007e4813608005e7108600815e0805b0f006e14800a08004fd02c1f080200803e570119b080342e09680024081e27d0003c080200803229000e00808a0800b9301219c803a0824b9b0000a8804217403c00ce0809fe50001b8806c2b268000040803f650003d880c8082e2dd000b38801603d68c004e0bc0a0001a081bc3b0010c480caa4d288006c08021e90850808006082ad8b00027c8024a180ec0008,
  0x8019db0186c8801cb18e20001e020f4c00020800137080015b05bea1008edb65ac00f0067e3c0038080032900e86480060e4428020870b018016498d9b000280800097066a80807a080af2b0009f4803408020e3006d14803c080052900d1ac807e080008301ec30800228900400100804ce7002034803e071b10005808001510d0da080c8056bf0000c0806e7b00525880660834cff0002ec800608adae5000020802419e3c80012030ea4006425cb9c00560f9d000252080098f01ceec80960859700186081d63f0007c4800a080766f014c708006080016f080042700fc0d003c08017f300831c803805548c00a60764d0006213b4340006020500002e0800ef900954c806c0863c65000084801e08000ef0135f080380e32a0003c8852c802741c9140010e12b82c00989675f4006008000b50800101153d95001c08056ff00039c8036024b700030,
  0x3c6a840060069fac006a0801c19197f58800e08023bf000cd4803a3bac480024023070001e0801d2312dfbc802c0801885005c5481b008030ef004fb4806c44bf7c00100801645000e1c80020800e5707cd80805e5a86ac0006759d38000c08038650026a080963f2ff4001404109c006a08001cf048ca88072c21edc009c080002f05856c802c0844e0f0001fc80f60f59180132080392900059c8022080013d0a7cd0800c0800581c81798801e080094f00f21c80c6059910031210001e7049614806e2be3d001661583dc007866c39c002408006bb0a343480020802665016f5880040801b8300828080081c67b0008e057ce40026347408002803df08007405d37000360805cdd001304800c3c05e4009402c60400260433280070080015b1e6528800620bfbc005008025d9000a0c80e80d544403cc13314c0026,
  0x1e7aa40072080443f01e2e0809608001fd85d5fc8012080490300037080340805e2b0002888024080025901fb60805008000e308001cd10d18100360e74ac003a08000f1039c60804e2fe65c004a08005db003010800a0898bc008c09736db00001c802a06c790000aa219ec001e81eee00014a814080010080051701231880503cf2f8002a080090700205c82b808ee74500002c80100803103000f6c806c081b63500009c8048080011902b8b480060803775013ce0802a066bc4007e180390043e1ffe0c00620802ec3043ff0804e11a88c005a08003a111eb80802808075fb000c3080080a0b20007c08009a3034d8880ec080391d00aa30802e081aa9b001c2c805a080179f0372c080140805d3d00fec8801c080011bc666608104080169309ce68804619ce84002608000bf02c600803c141bf80046080048b003da4809e080021d8ea5408126088ffc049007632c00a40801f0102cb9c8018,
  0xa7294001c0805117007e3c800c075144009608003b3042c00800615ca5c000c080041b008a24808c080065506b744802a081d4a3000310800a080a3fd009d14801208003f10111a88006066384000c0800edb5433b480a44336fc004608002f9676bc0816808000470800551087bd145820807bef0004bc80ae08ad5000560d0b1c0012080930b00094080062c065c00402a5cac006001a4e4001e040158000e01c32400240ed46c004c08029f30d284c800e0800097080022312d8e1004201b98c001240bda8003a42e0dc0014065414009004bf5c001e9ff500003a353de4006e08009710c3fd0806c01e028004879d3c80046080893900171c803c08004811636d4800838d59c00480c06a4018c0b1704007c080da5d001bb480020800e1d0010f085a039d010004608004fd005e5c8062080911300760080421ad4dc003c,
  0xd0e3c001e0819fbb00130880060801c2705682c8038083bfd70001048018c3e96c000a08101800240800a8b008ca0c02a080c95f00015c80781b0f0c005608003df080043f0073d100d2082dd3f0000ac825e0be630047a08010a5033a0480940802b4b0177e4802c1541bc007019a61c00264a3db000340c5658000608924bf0000b480aa08006470c4f18801c081378d0003f08038083240011e08008bf0026ac80180e7dbc008a03a1400012b99de4000c08005ad45d91480b408026650e166c801a01eff80022080021d1fd6c4800c86b02c00a403bbac00640801f7b02de048014137b0c0004080abbb0012e4802a08000c709a098807e02b494002603eb9001ba0801813021f0c81340800445016e4c8420022b1c0030047aac0030081500b00026c809a08000df011fa080300806fbf008040802008003d100a100803011d56000e408013670059d880ae,
  0xcb0a000600800dff05472080420800db700798c80926a3448003a080032900636c81aa48cdb002ac28cbd8007a08021f5000fdc800c0800a8b001e94804e0800f6b0f28f08004080eab3000768805401ff80003c01b1c800060d1e4400ea0801ac901282880480805c39002b9880b40801bd71b2b50800e0fc8cc007808025f9000ae4802e08003b364efd8803c08009250546f0803603006c005666f9b8005a0812f8f00062c802a5718d0002a042ddc004c0801a2d205e54820a080158f01f890805005501000420c0dced000004801608456fd0001e080860822e170000c4800602307800223622740152958a2000e2403c2c019420410c0168080a9bb00016482ce0800151045ee88014080092b00b0e0801207b70c0046080059f0104d080140eeb08000a3158ac001a0800407032bc0803a340944005a08000e90510d8827808005112a2ca88022,
  0x10fc54002426bcb40004080166900402c800c08017ff236c348096a2b70000fe27a37c0004080a65d003dd4804269e658006c08281b7000060809608009e30144e4801a45c1c000180836bdd000070801247296c005449571c0046090a6a70000488024364e3000b40803059004d58806c3b9310025402270801260802f5100ce9c805208002bd0800455005e39004808000c11ee4788038045bd80034080010d716970804a217f540004051744009602f4a8007e14772c0170080d51f000d5481ec08080770077d4806a0801e4d000d20800c0336180012165abc001e08149c500052880620f875c00e20800191198c608006087d5c000e32dde8006008022210acd7880c6080184d002024807e0805cbd00a67081aa0800b0300689c81029f78e80072080013300cc5c813808005cf30623c800a970cb0004e0543cc0044025fe40016,
  0x7d13c800b2031c2c00da85c6c000dc080359b06e538801808b014300004880c608001c90905c4826a0cde18007e0aa1cc900000c804408044bf000a04802a71d920001e10094c00120a5d400016082004700009c802608123eb000268805208186400145a31e400180802f8300ffd4808e080422300f0f0839808009e31130008102028714002a714a5800f408013f904a940803c0806811009f788074080127900b4a08040b824e0001a3e0c24000a9f5f8800fc0800a13023160801a53e61c003605d100001001d460009202cbc40058080ce2100231c811608056f300686080e824b9d00012080011b08003d10218f500480803dc1010a9480024507480010080051b465348800209c79c00420810607002290808e48a5e4017604c89802f4044d40009a08016cf0063e48024080124706c78c806e08039b30004d88186115db400e4,
  0x29e74001e08133d90000d8801a0801ec5100d9c800408132cb0036cc8012080ca8d0002b8800665e5cc0002531da8005802b93800200800f594f3648800a080029302fd3c80320343f0001c156588000604e0540056080025f03ac008016080095f0b67cc804e127cf8000808b8c8008408002bd008a2080a2080277f00091480a0096a2c009e140aa00064084ccaf000078826c08003b303a0c080521357bc0150080051b1cfd3482cca09c6400289894fc001a0806695002120802a2692e40006080245f001100804008006830c7080800805fc30001c08001c901da18807e08008150029dc80740829f2f000064801e08004a300eee8802808006077454288210b2f848003e2aa09400360230c0001208033410036948012327788008a61742c004023259c018e080e8e5002af880d04a5548001479780000222d4fd40032,
  0x82aef300019080ae843a34003a08036d10007e0800c0371e8000808006a10187a8801208062510003ac808203b790007a082455d0009d4807e08007f737b1a0801008000bf0240008032080110b001c2480960e59f000d0080007f0d533081700800653148610828c08008c38309b8812e0b30fc000467f4340096084528004a01a5ac0034080079d002d84807e21edf000540803853001578804408084830003a08210080306704a600813e0801a17027b54801608005db02c5388044080012504a710800c0804771000578802a0801b3b00158c805208004a92250c0801401a938003a080115f0c468c80324c13c0001c0800083082a288018119808003c080008b0800371030ba10036085a28d00006c80240817429000c84806c152ab40066080e7cd001d58807e087e4c01940fde2c04a4b313bc019208034130007e880040800dab01cad080240803a1f000a38807208000a371b9bc805c08031a90047cc8004,
  0x8000654e4530802c08008e13b9a088006080458f020abc80040800595031c748014080156b049294800a06b4d8000e082a82900031c8006ae66a0004008003b300a9e08006080007108001a50deda5001a080566b001720811a080a69900979c803008008f903d23480660c668001600d7340008a0800cc73b98d48066080149f066ae080066135b400260894217000088800c06e230005a0802db30068ec80ca08e93ff00004880a8203b6802f00800f95239228802408078d30066b0802a0802051000d84813e080035908004fd00ff21017e021624000c0801e711391348006082da930000c0800e152b8400240814bd30001c481360801c45046530805c080015d03b678801e084ad5500024480360800ad901d81081f80800137052be08136377b740018496cd400020800049086c00804c0803a79018b2880200804f6d020cf88016292b6c014409134e9000024818c0dc2cc00fe077360016c080d82f0004f88084080164f002b808128,
  0xc1868000c0801a8700fd00801208426190001f4809608001e70162b08054115f48002208020e7004cd48084080394105e43480c8048f9402505f29bc01284cc25c00400812503001c8c80029c77a80042080074f006acc803a080018d0fef40800c11b908000e12f9ec00d00a38e400020801b370363888004080029500f360807e080696500321c803808177c0066032ab8006c0890ca30000508250085acd900009080b608156d700065c81e402d57c026c08c2f3f00004c804c0801583002f34800808028c10011b4801e080c41f0004c0801608042b500303c801e328fc8000e080b9cb000e3c8070130fec0062081caa5000b0880400899fb50000188002080130d014774801e08006fd09ce9880c69ea434000c5d515c003a0522c000121b17dc00d20800ac101d9e8817a080077901ce8481ee08031910523d8849c0804b430003f0823a0800cb50059348030080c5090019148096,
  0x8cafc40046084f2010000a880120907a7700003c804e09b1780002080366d0090ec807c080341b00f684806805ae84035e1f1b20002a08bcf1500006c801208011e7452fb8804a199b4c00180802f6f001574807c51e19c002a08007cd008928804a0807489016aa4802208003d701a88080da0802f4102aae4803008003552d3e24805ed2b5b0002008385250000d080581000049162b4080200800cf100a5808028080015d0164d0813402a2c8010645da040132154938004a09037c00e2080003d080006110fe01000c08006bb035b088002080586d0008e480120807b17002240802a1a923c0012c1c648004c081e9cb0000908038080543b004ac0803601d20c005408023950496cc805808c424013a025b28001cadc3d000200800dfd064450806403f2880176080d14100702480fa0802911000e28830c4248f000140805e850012c88004081e64d000de080020808495000a1c8042,
  0x80028306cc9c8060081032100459c803c08000e5039fe48066a2fa98002408000b30441008054080d355000378805608378c0034055dac00120771600090080913300e4008006187c8c001e08028d5001b788024028cb0000608048ef0123548018080ef7100636c80740d672c003a082a0d3000108808603b7740316577260003c08006fd06e9b880327813ac00a016841400660803dbb01dd18803c0817e5b0006c0803008000f1054a20802408aad01000018800c0800fb3057a8080aa080433900a604837c080399b002514801e080035f00b8c880089c5f68001e0f033400220804fa50075d8801408045050469c0800451dc080048081dab30000788002ab7cac003a4ff6500036080058109a9ec808a02a750002020abf00022080011501c8e4804a08013d53d9be8802a05ab2400b408001fd08002930175f50082080d8e900013880563b47b40118080002f0800509111ffd03a4,
  0x8000e5012840809001eae0001a081d0810006f4804608002d73a1e20802c08002839aa28880c408004b100d200800208491450000ac802e080011b1175a08038567b9000760cb4fc000c080bb430090cc8078080a463000894835608001616efe90834204d534013208596cf00005880160f60cc001808003d101c1348006080013d5652c080bc1ac8d800b80801aad00424880140803f67000dd080166542dc001a2d16d000707133d0000829fae000660844ced000224802a080092f02adc080100800d79024ae080480811be1000150800615537c004208001010f7980801245041400140801b31154fac801c0341ac003c0804cf300279c802a08001f7922470809802920000c602b4cc00b4080005908003cb0c398d02a60805c8900884084aa08005990da99c8012080142105904880287e8dd8009c0800d8101fd40800205ac940040213894004e14a4e000022a63740028,
  0x8087f70103a480aec67800009c080015d05023883320802d650a396481aa08021c100d0f0800a080003d0503f4805008003d106dfcc80668330b00034b01ac800201086680046146f4c00120406980044432970009a0366fc00ce01afe000f0080022326b100810c08001852feb18809618a8b4001a7ee138008202c46c002c6381a400161c2000004a028a740006252a6000360815ea700011c8042080023b17a07080280800125049b60803c080819b0048a8803208003ad04782480be073ed80014c2a9200016146d84004e0800119080020b08e5a9005a03a85402700802c390017648074080064100436c82880800eb718c2a481ae08a6703000030800c263568000e08005654c83a4804201c68801800800a3d002018806408009ef001bf080382ef900001c028308001e084eac00140823a650004ac802404dbe4002e,
  0x80cc2b000cac800ac090300012107064004e080003b051bd0800e50ed24004e0a78b5b00000880fc080118d16dba0800409fb88300001880481f8d08005a0800cc7001284807a0802a6b0d556080d009aec000f2112c3401ba080061f023178804e086398b00002480268d6f80001c4479180066081dc6b000dd4801e02db40002070e8000048265150014a087cced00004c8196080103d08a1b0838c4dc528000a080148d002514801e097e6a3000018800208030d10017fc80ee080013d11ad38803e08053f5005d348078080069d32a884800a0801319003e5880120574ec00500cbb0c003401b42c0068538b7c007e080006d61fdf080a2080095f00296c81900800d1f00267c803e08018e50097f0801c02c0e8003c0803e230056a08002b74a3c001805eb5c018c5f258c000a080d65500750080300804adb002a60801e3474cc004e1329780036,
  0x8002ab0f78788072080350900618c8018080019101314c8020080735700292c801e05d54800700800e75010368806c06b760000c0806485000a3880560800aed009c1480600aff0c009c080007f080016f01e85d015c08019ab06cbe4837e08000ef0800529016511029a28856c000a080094d0181388014080005308000953909810004080001f0a6968806c080006b02d5a0809009e580000808007f7012a30809408004cf2c7e28802c080002b0800161915f110046080089b02f4fc8012080015b16e9c080b40801db7003648800c10e0c0008a0242040008080430f029144802a1c9ad800240805ea500070080464db734004201e510003022bcf0002008008f900ca7080300a12f0004602a534003c02ae6400980802f75003934813e080094319cf40844e18e7fc00269b58c8001008000950ab49880380800139016168802215b84400505107540004080015d080040900ddc5001e08b7a0001208020b908fc64802c,
  0x80026b251200800a068a9c002a080030534f1b880660813c210039fc80605d915c006c0800347007d04801e549df8000c02832000e0080018d577d6082fe568164002a02a2d0000608008e10089ac801801fb0c00603f7d64000e09c0f6d00000880340800aed05d87080da0805b1902ad0483780c67dc00040800c0b00543c8018080007102906480660800e9b005b68803cbd0150003cdb5718001e0809da500a2e4800e08008050621e08040267660012803247000540803eef015178802a08001614a5de480043deaec00442c444c00060809c67005ea880100969a8006e080034704f304821642afd000c407fc6800120801cc900f48c807a0ef77000e2376734023a058818021e080051500928c801c08028c101c1c4803e2a8608004c08018a701089080380814fad000200804e858a6c001001f1c4003e8a42380190,
  0x777bc00600dd1dc025e0cec0001301501e0005458a538003208065fb00a3c48046889128000608000250613bc806024b33400ae26c3a000cc78ae48039808057010009f88070080156b009d98801e080ecc90002dc80080806785000544800c4a047c000609e7c8001c08005cf04c2908014be40a8000a026dfc001a8915e0007608010c9051bf4806230d090028c08045490004088014080793f0019908048b342e001443451b80174080137b00c710800a62bca4000e08000710a8a00802e13734c0012027780000c080002f08000491e29b9005002e29800460800b8d03d3ec801e84e4000030080010708002b3027a21007a41062c019202ade800d837d8a8004c0474c000688a28f0001001de50004208386410001a4805a0800463022218800e081aa4d00009480120805c47000448804c080003d08000df1a58c10020,
  0x80042d0052e080540802b8d001f38860c0800251148b60803208006cd35238480361431d000240804897018e9880840800aa903eb00805202111400060807c9300ab9080260804025007994802408750c0046080848b0142508012103a7c0038080733d014ef4805a154a0800cc0801a930009d0801c08000fb080028702f05900620ca51fb000004802e08004a9af8ca8811c033d40000a080044f163df4804201a3e800420849f7b00003c805021ed8c022e0804faf01d848800a080042705c5ec807e08000c1012a08803c08028810007e0801804c4700296cf97ac019c08008c3031314803e18cc1000400800bb904afd080540822d09000c48802408002410070e0807206c9240032083e50f0001d88010080121f000d68807804e67800148fb2a00010080001708005810eee0100120800cf1008904800808009c77e3c2c80a20b83b800345a0660006c0803c650003d8801208008150078b4804e06c7080086,
  0x800dff002b28800a080004f080006dd5345d00ae7d1e8800780efaa8003e082ad0100035c804e103db0002802a9600032084434000ca157fc00340741b4003e089850900004080360800409139d8c802a11788000040800fad00a60880e6084ab3300005c80248a3cd4002a0804db1009530801208011ab01a57c804658dd60008c0847d80096029cd4005a080021d378d1884fe080a8fd0025cc802e0801625097ad0800608003a1007b8480140f29a400466c5d90009e080002f080015d05240d00780ccb743000004800a122d3000146aa48800284ea1e800a43735d000580a91a0012e0820ac700007c80762b789800023e1ff400160801d6900805880683e63a8003c1e1060001002b4400032cfbfe4003a0307080006080833f001584802403df440026049e2800160c49d400a4080096b2e957c80fa,
  0x80635f00dabc80820821b0f0001b0800606fb1c002c0806b9500111480460809535009a80801e080b131000e648006080259d0035e880200801fb5002d58803a0805ffb016134813e0800ad901cff8800e083434900036480300d762c0012aa8af801b40800db700a20082520802a5f0009b4813201a23800246ffbd0004a01a56c001c08088510029ac80020e1a600042614284000c4711cc006c1c49cc001608115090024c0807a080829300043c802408059e9000bcc8072081f49f00016080240800fa70014c8801203da6c003404329c002a1560780150030468003e0815ae10001cc800a08015050043f8803608032e900ec94801a02a9b800cc8b6df0002e08043270274d481b608099cd0001f8823608010c1007f54815408098a7007d7c803801ce4400c00722b4025608001330a66f8807208020c3069edc801a01f900007808051cb000410803c080050b115be88018,
  0x8004e10138d881860816ab900090c804208dcd800140551b0002201aa84002009c5bc004c08028d50c7fec80620800241024610803c02a988009008004cd335488801e02b9dc002e1c65c000060da2a400065916180050b3b20800120ccfb59000004802a0800f29001450811808000b50800337085f210072080289700144c8204082ba8f00092481b801e7e400b26e8ce0017619ca9c00ee08341510000788210972708008c08014750011e080520803f0d002ae480201e78bc00820802bfd0012d8800208014bd01d804802208000611d3f7080380812f5b000100803c080214909da1880280ab7c800380800923be71e8819c8ebf30001a01ed0400281fcd64005c08001a3080025f0135750064279a5c002c94111c003a0dbb4003d20803a1f035d548080080f8dd001ed4803c04b32c00ac0858c3d00021c80140f260c010c0829e6100041482cc,
  0x80aeb9002e9080d08f12d00042080098500345c803009af5c001a08002510079588048080cf4d000208801e08377b300008c805408012710109ac800a0804b6d0084f08018080257300084080060801afb0082a4800e0c7eb8003c0808b57005f2080280814395000150804808012b50099c08422b87a340066080022d00ee70800c080033b00df188016167dfc004a08003c70382588006081adc10000f4803608696000040805beb00274880620d3a5400b808f19df00006c839c080260f000d4481927fec48002608009e3145c3c80287aa38400a23ce448002aa6679400440f538400120315f800040265e0001e16aa0c00020831ac50000e0805a0803347041e348042486e0800540802f0b006ec0801c0a27980012080009d0212dc81160456f8007e08064c1001b6481a46a8134002204ce9000180813523000480800c02a678003808009356f902883b8,
  0x80a9870016f080460286d4003c080018d15d5e48006080009506cfc0801229d03c003808003f5012a9c80be0802e3705e6b080260800fd33139b4800a889d10000c08000530800167232de9003208153af0002a4803c03f9ac006c511654013208041f901c0608040024ba001e60de5dc037e080139f015618800c0803e810018c08024047748005c08020470013c0803a08249c10001a4800c03923400020d3d500018a3a680004c0801a4d08980880740800ed51c5700803008002e7005ce0802e0262d400aa0801a6b00b990804c08002dd026958800e05563c005a080227507f70880400337f80024679140006808063770002b0801005c010001e10905c0026156ce800161cc0740096080071f00bbb0818e098b4c00b408001df01c43c83c008a418f0000a4814a0804e190011c880c404bd50001a080ef4d0001e4800a4d8308001e06945c00ce,
  0x80025100848480781546ec002091d7c4002265a5d00036080677900db84800608004cd039d3880208ce178001808500ad00015880060810c5b004c7c8016080076d083190801208150f10000b4802a101f8804083b28a800e40800029080003b077a0100020800e2f0063bc8004095f1a500000c802a0802acd06f7208050080021d009b0080d003a4a0003808006f7008950814808001d30d6e6081400801f99000ee0813604e4a401c4083688700007c800608252e50000a0800408003350345d8800e080111505fc9c8010243a440008020adc00160632a000080800805009610806c0800fb30cf5f8800a088c94d00003c808c1780cc006c0800935007c6480180833f91000094842662601800e40800295010ed0801c080d9eb00106880124aad7400062fa228005408002d7056e20800608003b9013cd4803c080316703303c807404cb1c011a080027700d88081de038e8c00c8080003b08001fd26398d0072,
  0x226fc001c06f7d400180800097080014b028f5d0006080063d05bfe0800245929c0006080e7e900137080a00863751000090800c08000e9014e38801e080007f080020b0c579d000c08043a50040d482760800e2f001bd882000806a07000308830a08003f10913bc80384018f4001608002a50066a88014080071f0114e080640802cb30008e8806ead7dac0054047fe4004c08017bf000b04801e081e7eb0003c0804e080cb05005b14803208018df00bec0807e19c67c00640927acf00002480180eab94002a080399b01a92880080382a80006080042530f18480100803d2d02d03c802c080051b003b3c801e17c068005e08005650029ac80b608011e7012980805e3402840042078b40002026ab00043e08018d7002884816c628d1c007e0800407006930802c4042d8017a080038f0525bc809a08001bb009870803c08006a1009618801e7582a4009e091c0cb00004080a8080953900019080b803df80004e,
  0x22894001e080010708001cf027b79034c2f5a100134321d58046c12897000129cf8340062086cc43000028800a0a367400f808004fd2f78b48046449c58002c3ff0a0005a246efc002a0804eb30044f8806a7883f4000e0808f450006c8801c0802ff900237080020805dad007414805e08003f101a8508090080009d080059501c7d1000808631cf000140801c08070c70008588074040ea000420c7ed40094080b2c7000b3480420800a6f03e970803c2dc978008608058a30023d486d0080472901326c80305e527c008408014a1022d048098038864007c08060bf003384800c080042d62b43480081cf604000a080055d2d1f808024090048002601be6c01960801ab9010440800c0816f6f0026e8802a0802d9d0437ac8026082de4500011880361280740022080c9970003d8801a080075700719c805e0800e21002a18800218000111563dc800a13ad30002c080521900a6288012,
  0x80082105dbdc801808004b109852c80505f3d74000a73de98001e03579c0062080042d39f23880960801079037bf4805e070d400006134cdc002c1af56c000a08039a1002178802c0803ad5070eb08048694f6000400800065a67820815208012cd001394800610c6900034081eabb000168801e04de2c004e08002f9080090700507100140805d0b00135880e2088944013e0de1f801980802f09019c0880020802f51070f048058d0140c016886b35c036008085d500f204808a08000e9028080805a08187750001bc80080802635008714803001fd0c000601ae90003c0825055000098809a08017b30019bc8036080af570005e88014a0dd50008808000290ee500809806e9b0000a0800c070b53748014080023b009b14803c08d47b900001480180801ebb156a048012026e48000a0801f491399ec804402a6ac0030080119b2f89f48028b7d794001e9822c0003e,
  0x80363b007bec802a080035b29f4a0809a0802ce90b2f8c8054072c8400720800581761ca08098d44110018c418318005e06216c00aad6ff28001e5c249c0006080013d0364c080220536f4006e0802ba90828a0801e0800f250e8ed481c20394a00198720430006c19769801441000017b1bb70813c055de8005a0801163000d5c800c23307c0032080e2c90013488082080137b3983f4809603e748003248ab4c001011e23c00660800a39006b58801208150e300024c801e0800ed1001c688018032d780014bf9c5000300803f7d039cb0810c591378000609cdfe900000c81ac47293c00645fb56c00c60800a490387c0803624b91c002603a168004204e22c00840808047001e8c8172038a18020601d87c01c24b5c98000c293c9000400803f65005130803c0996b61000018800e3b017c0028,
  0x1c58c00280800a9f17339480320202d00006122a64003a067fb0000e142c54003ca9e22c0010080110b004f8c802013f13c004607f710000e07b1cc00949ea0240030080968f0010a4812208001b10800305035f49015c0800bdd0120b080f4184c3802420ac774004671b038001808002c51e36188054b8c7a000741e6028013c0801d7d001a40802c080535d0011c880dc08013ff078750803c08036bb025158802c0800db70171a08010a1b5c0002662d55c00109dfbe4013a65636002100800df30015408036b8167400c45bf0a4008c666d7c000a0800313007620802a0800043080010d06f36d00480800bb700132c806208000f104d2188286080009d5742cc837245dd28000c0804325018750801a15a2dc001808005650442e480940801ab100bacc805c088312500004c80100800dd300e8a480480800d7900585c8036d9fb90000e,
  0x812fc1001d8880a45d57b00006080f871000794800cabf1dc001c08173c9001554809641ae88002c0412f00046080276d00932480bc082da7b00010c80244c1c54006a08001330192908044280d38006c05da7002080803ff1000780802040e040056e22c10401041869dc006001c664003408000473ce0c4802c751cac004c1c8b1c00080839d4f0000c4800c0800821003d7c8016090870000c0925c8003607b18c001e029550000608003d708d9248056032708008e03e5d400bc08012b50eef8480704839cc000603c918002c08065ad0025a08034366eb8000e8ad51c002410e1ac0030156e8400461a392801f40800161030d00801c046cf80090080563300361880900a0bd8006e08002590078ec86102fe284004e08602c9000090800c080006119a3e880022b763c0048,
  0x805945000288813e083c1c10000e480245329bc002c1def04002808de6f10000548062080412100b8d880b4060590012a08051a700395480600806cf5004c7480a401ff640078b6823400340801e6d0a14b48012ae29e8000209fbb4003c08f788b000064804e080037700a30080e808000ad2622308170080430f0006d0807e0800fa7002e8482101559540198265a0c001c080028360d194800208081890039588028080640901ef78801e8a96fc0036082b8530003f08068020c00002208004490e76b4805c12985c0042098a80009a08005cb006eac801808012bf35b1948014080c3ad005704800c08175f3000b54800a9526f80044083114d0004c0854a08000fb030bdc81140807d53000264813208001610afb60806e448afc0010080565f003624805408008333316bc806e080b5790027a0809a080130d00654c800e01f4b00024080035513a1b8802a0803341002864801608001eb022bd880a8,
  0x50b4c800780800a13173d38800c08bb849000020803008004d5043e4080580815001001ad0802a08004cd073adc815e53cc80002a0800bb70efb4c802a0801c4b082f58804204e37c000a1000013638940802c5e0708005406e5c0003c085aabd0000f880be080497300876c8024080007f040464810a08120d30003708138089c80025608043cf00099c803c080006708000830e0ed5001808012311e98f480060800e2f02b020802008038410058a0838e4390d4000208004c10041c08040107c40007e03f74400540803e4100096c800627b490006e53be9400820806d9900ab3080ce080014b0527ec801e0800c9d0022d880a00800b1b026fe880f008008832bda18802c0801777008ce0805a0801b6b02e54c801223dd78000a14b32c0008080021d0075948028104c94002c04ce940046080004307e3f0800e77071c02c2053910028a080064d02acac80408619fc001a080fb2d00236880a0,
  0x3b8c5802640883c1d0000d083941aa4c8000c735930006c30d518003208008c3001acc805e08032d1001cc880120801b55034464805001ae0c00101299e4001a0879400154080034700d698800e01aa74002e08131b3000660800801b01000580800409a5762080622833840004080122b000d4480080802cad000dac800408002570de444801a2dc87800660801c7302f6a480420805db900c268802804aef8002c0800af30061f08016201a2c018c080004913941c8012063cd8007a087ba40048083a4590000ec802805e65c009c028b2401080800c9d00381c84b6080007f08001a502f2e10096ab8f7c00fc0849c5b00003c8020678d84000c0800427037aa480965e39280006447bcc000ab13708000eb982a400120810ab7002c488058021f48004a1184fc007e0a8bd8005e080371b003474800e06efc0000c,
  0xcedac8001e306a14002a8fbc68003c02f490009e031cdc0046080063d01c4b8805c080016f00aa50814208713ab0001ec82000803325000c1480220709f800240803f790107408024080118d01501880e4044e5000668abde40002766d60008a080026907d56480280801693000f3c8014b7776c005a1000043208d208040244da00014024e18009608066f5004694800a5c4f78005609b8840040082cd23000084808c080438d00523c80240805f2701726480a20f96380124080041b00966081fa0802c9f002044810cc6f2c4024e0800233090f98803408000b3043ad0809601a4b40126054af800867fba4c00240d4f74019e0800aa9010528801608007f7002904800c0203f4000c080023308002f502eac5008c08709870000ec80060800c5b00c508800c08002d72f20f08010080074f0252f08042081f86700045c80563c12200034087c9f30001088230,
  0x8001bb00d3048036161d5800120806ee3000bb4801e0802b97000778801208f2b2d000014801201fb50001608098fb0013ec804408000b531516c824a08001cd05989882100802bf300100880501506680034080004f031f80806e045b8400120804bbf013580800a08245750002f4809e2c501000400801a93007dd080680813427000860807c0800e7d00808882e251165c000c08000f1080064101f53d007407c10c00360800c9107e788803a0807d390111fc802c025ab40028021684001a0800dab001b08802a0805071013edc8060091e5dd000044807010d66400e0080042500974c80be038238003208001fd02872481800800d8702f26c800608bdab700005882a69ea08c002493c46400160806e0301d808800c236cd000320a4df4003408069470002ac800e1a7488007cda7db0005a080028d011c1c82c67d9630000c0602680054093f99100001080a6080040f31f5e48036,
  0x2f6980004badad0003004ebd00060080048109a8f0800e0800de500109c80640800b9b02c37c8030080012531626c862c0800a67b24594802a737ce0002e089455500009c802a0804d050011d0800e080049300ac3c802e422fe8005c08001f300d10080a00800955005340803c080b31d00073880028e504c001204c42000fc6c27c8004008010af0ad5f880f0080413b020688802c0802683003f10803001ff90006c0f71f8004008000471073288134080064d02c290805e14a14400120833115000150820a08189cb00183c80860da770002a075e5400040954aa700000c80320800269009af080227f9f8c05040800f6707e8f480080800f4d01dd44805e0800065033a08801a25b19c0052380000382dfa0c0023ca18400120d2c2800060809ba1008a2c80662a6f200018080289f002c90802e03186c03360293b801201cf6380014467e40001e,
  0xb85d54001203c26800485ccba80036b5be9c00160b7de000860854383000344804c081f9c000861c4ec01c281e30801aa080025914f96c82340bd11fd00000480901d5f7c004c08025f707e42c80540843aff0004148030080722500030c801e08000a702ba708036080263b00f39c80aa05ca50000608006070243ec801e057058002208540c7000084803008001c98d141c804e0813f490007f8808c842650021008158410000d0809a08029a1001fbc8056080098f0483b080180820c1b0000e0801c0258780018080aec5003f1880060d79c400661b0960000c08472b500004880060800edb03b9ac8048080574d0017dc807e076d1002c00bbab002b0c48c90006e10769c002807496400628e7c20001804aed000ba2937140010080496900fc2481581b5f5c00ea0826ca10004a88172080035b0d24a48080462044001e,
  0x50534007e0802b9906a9a0800a0809e8100af8c805a08885e3000078808602dee400900a297400422aaa68001c08008530b0f1080600800223032670823c0800133589dc8826208354790000b480da080046303cb00801009c06000060ce43c000c061e6c0044082bf81000064801e080d6610006b880be0813fcd0000b481563035d0017c0800755120c88802408045bb007af080b41e39e8000c029db0001c08013910012188084080637f00a9b080980d82e000ac08074390060a880260800d8d0013cc80300803f3b003aac805808000c543e2c4802a09aa88008c03ef80001e0800fe955297c801295c6600028101d3005160805e27000834804a0ae9b0001c170028000808000a70508e8803608095570012dc803a080065b007158805a08005b300992480f0856044007a082c5630002208024080102b0336f8805808003fd0577c88114311c400032080085d2a2edc8078,
  0x5cd70003c08017b902dff88070082cd9d00007880081577680060080a985000748802e08036e907da3c803c08025b1000f3c801208024d7044010805605b64c001c03b91c00780b34b4004e080e4f5003660803208099d70001cc8048080074500c614817840afac00720d1238049e25640400904ceaa40032aaa158001e08038b70012c480160801db3003b10801825aa0000140800cb90049a8803608027550005cc808e02f850017a0800f0d0a1ed481bc2bde2c004410822c005a0804f8503ca78802a67354c004e0803bb7003278801e08005170459d4800c3e69a4001208024d904e340802a08001c1009a5480480811d650001fc802e64aa00003ca010b8003e080040f027d6480de080207d0305f080b408020c501eef8801264145c023801caac00b60801145006ae8818c0800551044470800a080399b009b1c809001a64c0006080148d0032d0801a,
  0x80006b1029e48030889dc4001867e8c40030085d30100003c803079a994002c0804aef035b9480ba0801885004b80802408023d5003ce8833408037c906db30806e08011f5005e04803a159a80004210cbb400542bb03c004e08038cf0019c880486f757801c808006830dc3c8803c082f365000060801801cfb0003808009eb010e80802a01e17c003c08475250000dc80a208018710122b0801c855318005a08006d902e5cc823a08000470555f080321aea14000c08003130800823005f6d008e01fde8001424f0b0001808000491d69208040080095f01ede080c8083b9f9000070853208073610002f48006132ba0021e027254004e080229100b3a880160800e7500d9448018080029303f834802c0308140088957d5c00b45346b4000808156070002fc80244a37ac0016025008004a036cec0058080b2a9002e448026080af8b005a28801e053444004e,
  0x18aaf400a2080080f008a3080120879c49000054829c979474025c08291d90001ec806202fc08000617662c00d208023ad00ff9881f80ae93f100000880769fbab400180caefc006808001f308006d90072a50066038680002808001cd059010806c08018f5016db88158080871d00170880240800883390f20807082c080000e080259d0b3b0480cc083dc150000d48004081880b0025d4802a22dcd00006c168e40036080017517812880304dfb38000c529980002408007270069788078080033d08003fb014029048008d8409000018808c104590001037f8f000200804d5100ded0803c01bb9800b440c090001e06bb8400540804f25001b2c800407a3ac005c97a5f4000c080e3ff000e848184032a3c00fe7b4e1000760801d9f00b3dc80260800f07010ec88126c6d6b400240801b8301bcec801e0802e9d0036888022b5029c000e5f41480016,
  0x802b270153f8819e0802ed30010e480840804d81004a54801869c89c0022080055782d76080240804dfb005b98801a022c24004c09872400300802a890081fc801817138400326cb8480034089fd87000030801e080215903345c801408001f7194fe480100800b2943c68c8048086dc8d000054801208002871f95788036080dc270078548044029f3c00640528fc008a08007db0037c8810e0812521001af4808611534000044974a8021810b338012ccbdd70008a080128f0027bc830c03f3bc007e2d8e2800600864f5d000098800a5c75f40036108dc8001e08004810455648042080f7eb0005888026229ea4017a0805d9500fe38803602aa7c004208065fb01a2e8803a0879840042a2186000080800f67007e50800cd29d78008808003d708004c10044e90030080006b08000c102c6890054021720002a081f00d00159c8018366eac00420933c750000188012,
  0xcb64c00120800199663f308006080d0cd008f7c806208016b50099e08006080007f2b8574802a27754000480800bc3018950806608098c9000bfc8046ae8d18001e080d4590077f48092080b2fd0031d8802a0800fa102e82c801609c17d300001880060876c7f0000b4804401c99c0034080015d1371e4815c0802f8304a7848140080049d005254807008002d70079a4805402a8ac0062080444500596882e659b20c006001ea8c002608019a9110fe080ac67e918013e08070ab000804803e090ab5100005080280800dc7203280806e3cc4cc00480460c400061097d8000c0803059005a508028080038f16f6208062adda640042bf03f8003c01d720006a08000b3183d8c802608001b125d5c0800408005a7005868805ace1324026a080008b0a23f08008858f2000460e7fb400d4190474005a080dd89004808805e0a28ac0036080fd510001508386080b1b300114481b6,
  0x80136907b03c801408a5cd7000034800a02aea0000c080153d001ab880441d4a40002a0800d3d01336c80280802345002f94800e080135d225b80802208029bf00c50480063899d0003605055c00500857d5700002c8040080264b083cdc806201d420002a084bd13000364802a080076d004868802e37655403ec08001fd15c37480d801ab9404c22c39f0000609a6f40036080036d2d50a8805e0809ba7004d3480240306b40006096c18002402df00003c080141b08b9988018080826100e65880d202451c00060836eb7000438803e0802d0707daec8012088e46b000028800c24cf5000060801d7b00463480180e02fc000a01fce000120803373013524808c0808329013394806408000df07d85c8102083cb110000d883bc08001a30105a0801008000b32b3e00803c082247100007880de080008b08000b5207c3d02ae08001cd2aa45081d8080028313fec08080d60cc0000c080006d1b79e8800a,
  0x81116d000334803602ea08002e59093400261133b0000608005e72e6f0c80046ebdf40032023ff8003608020b10007848012080026b0800449013bc9003a080019108001af0e54dd00320d687000242d3d58029e080b28b000b9481f408157c300040c801e080099b7e90b880240811f75000a0080300801bd90f98208090644980002a6e38fc00286a1034023a08079ff0005e8801893d608007a08c1c49000014803008001c902341c8052047f40005008001374421e080ee400494002404089c0170123904001cb3f2a4000824074c0040020e5c00245605740038080015b017e7c80b208051c10059b883c251f55c005ec16f98000e080963b0024c4803a08000e508003a903847900440802ec300a7e0803c080493700da08802808018df013008801a01d884000479d304009209ed7c90000088454080152900ae90802a3f0b7c0068572bf40028,
  0x194f400012084a453000174801e084366f000120809e0802c0f002abc800408006ad03ebec802608fe1000de080075100b06c826a0801ec1000f4080160803fd30003cc801808000c708001f70dcc8d003210a0000004466ff80060059d48000c080022d9d72e0800c0ac098006e08055f301213c801c080166d227acc802a0802e2d00402080060800f310013bc8048d8bb5c0062088b46300004085f2080038b010824803e02be200034076848001e08134350001ec800e08001010b8be0800608e83f100004c80108cafb4004e0831631000108800620748c004a131b2800040a2450000611d96c000eb30ff80052034ac400507006cc005808005951176cc805a3b57a002120803259001e4c810632475001ca04402402bc0802cdb0141b48030080017500e574801212c8a000b4525df800b408018e50012f0800c2b504800a8a3c4e80002,
  0x8022851076c48020030404001c080080f0eefd4800209489800880809e8f00d03880c82caf98000a07212c002c081437b000a0480600c005c007e5800002d0fca6c09601a86400b40e73f4004c0c81cc002007c96c007608000170c97988020040ac8000c080063d0147b080ee229efc00bc72958400fa62a22800320bce1c00d201f40003c40800de7002118805021122800300801b2f0f21f880840adcb000280802a8300072080245c131800260802a65000a0c80040faecc00a80801edd007c74802c0781fc00c60800047080007104b1d10028080e25b00060080a8080e92d0002d0802c080cdd300018881e008006bb1bc398813ec15db4005208015170042d880440800fad009d70801c080134500bbf8806608003b3032acc801e0801e07006150802a0801445051ffc803c048f84001a080092b00dbb08028080061f482a60808a0800a31aa745c8006,
  0x1f42c00660803b450666e8801c080a60d000a20801e45ee7400424ab9e0009e0e4bfc004608017cb2aaf688026453724010e085253100005080360800d2d004aa48036080a699008018809a08024d70f82bc80a8080048114b20c806c080011b2816ac803e08000ef014000805a080044f05d9bc80580803b53001014819280fd180014aa249000181caae0003c0b0c44900000880540800c11003e00814e05387403a80801fb50046ec801e08008832f2f988020080123107fcd880b43a2910000c4b0d78000c65f200001e08131e70000c480041992e400480800c910070bc805008010fd006acc816808023a7008cb4814e08001f73310e0800846a29000c4025de8002cb845f00070080413300081080607cd49001e808103c300074080180800a85046210801008027190bdbd0800e06c9a4003408002f99b097c8018475cbc00600870d17000114841a4e2cb80042,
  0x800ab504593c80020800bcf0ac5c8801c0800761142a10800208005b303f74c80240eafec005e01a2680114061440041401a2f8000e084f4090002ec803c081593b0014e48072080f94f002360802a6167840054080102b01317480040819ad500123c801a08025e1004ca880422f980c004608000171439288062038ccc00660824ef90001d880766334bc004818e97c002c01e77c005e0800ae701762880bc056a4000b20800137080037701478501500800e2101e33c81202c6afc0032080079f0102c8806607fffc004e44383000120602d4002a0bf6c8002808ca480042080067900257480380800bdd0461ec80f001ab3401180803071000bc480fe080046308d5a880901068b800f008000ef017f18804e08008330078dc800a45d00800c60417840006d6e4e000b0200000d1e2bc083be8f6db40006080143b0011e88008036b980042,
  0x800283050a1480480ba56c000a08000fb0906c0800208c67400ae080103d0021e08090080a543001240808e08002e700735c80d808000830617c4802c14989c002408019990027ec813608002a50118c88086021a54001c08051f70002dc80241ab80c00a408001bb02347c802a08058b50032c08006080013d08001cf00bd75033408005d501395c81ee09977001de0800fb508fab4800602d0480014080007f0a2400801033456000140af42350000088028470088000e080009d08001190612ad00640abcf8500000c801a094e705000010801808006bb0191608078080051701f5d0807e144ba400c4080015d44bbb4801e584df0004e3fc15c011008006df04bc44804e063b38001608006fd0310ec80861d4ee0001008000832b5fc08062085270500016c802e086ee000f0080032902c7c081bc0802983011b38801e14bb24003646e96000da081723d0000dc80a0080029319baa4802016ccdc00a0,
  0x5cf910000c916d88004e0803b23008694803c0800cc700231c80020800e7d5986c0801e0802da90033048040080151f04710c801e08002f901f0c8801e080129715186c8042dbe4a80072b7b28c004401a06c000608415750000d080362d3efc002812a9d40012dc1e500078080006b0c42c080323154ac000a082bcf1000258807204a7b400560800f1700ee48801667917c00060800029ba0300808c204d18000c226690001c08001d308002590966a9003e08164710000dc80180f0e8c001c080e879006aec81025a159000020831e0b00021480280800bb70051fc80c61bea900026080205f00090480460800c910042a88002080bacb00233c803a2eb780003c061368016a1bb1ec0016080a31f0003a880126a9bcc00e008be9bd00001c80c6088f1a9000088804e0407a4012a29a37802280800313d93a28830c080045d008ac08012099d1a700000c805c,
  0x8014b104830080442569b8000c86e8e000120abc44001e080005310dc00800c04f808005e0812c1f0027e4803208010b1002768801c0398d0001404d018003425560000088c731000ba83e64c000c080152b0054ec801606f288007a0594bc011ead5f980048080003b04363880500a1b9d50000088010080180700682880d80806e3300040882cc08026810ba6d080a0463a70049a08004076d0714802879b6b4002008024af004eac801608105050002408050080085322c120803c01dde80088080144d003078803601a9c4003e08370c70001f0803a0800269005d3c801e04a280002a08297310006e4800609cea0000c08000a301d3288032030e0c008e0847f830000a880140800b23064e20805808001f3080049d007291016814ac6000ec0825bcb000088800c081cf5b00163080780800043434900804e080154100384480ae03abb8078c08006d32917708040,
  0x4a1a3400a6081a5610010c8809201ae7c00d6081ff1b00022880980815a1f0004d882c483fe6000e20800737002cf482d802378c005a080357b000728801c0800509005640800c12f7080078080548f012f78802008068d1001048802808055b1003d0880121dee84000c0802e3f00068480120805c1d000468800621ecdc001402890c00100814f81002cdc804a08364670002e080220800b2907d69480f0080049308006cd00480d00b6086254b0001f0807c08052090002e8806e08001a5080021d018af5009c085b8c002e08893ab000078800c0807b37000b7080240eb7b8005402676001d470f1e8000c08000e908baa080b608002dd7db97c8004bb521c00141c088c001e100003b080009512ac59005208001b124390c80020802e570356e0804c04e528004a5122f4006404307405283dcfec00e408003e50040748012022cb0002cb4e638003008001cf01f798801e080467f0005b480be,
  0x3cc59c002e181050000208d8ead000034808401ba4c004c08018850df5fc81a40800239080048b00828d00327aa6200016076f2c003208345b9000070803001bdf00054081bd2b000128803c080137b000d108088081aef30003c080a4a4423800fa156aa4004424bc1404b6080031d0f3a9080fa080052700a2b480380801b83000d64805a08002a104d338806c082050f0000e0804210000132a377c802a0803659003638803408006a3005b208012bb290c0030080cf190007a4804808161450006cc800c11d66c001a080139100ff80807055faa0008a08035c300c84c8060037a4c017c08019fd001ed4801008001b701539c80204aaeb40052cbe3b00008025640001208019931f124c8064d6a40c000c085bda70000fc8062073bb80034081eaf7000810806c0808b9300052880080800125080013d034c29004c080033b1cff508014025d68012a02fab4003c041d6c0014,
  0x1627680012080c9bf0002f480ba080103f001020801481a3b800060c268c0004080132d17310c803c080154101014c8030086f39500006c800c0d8e94006e0807edf000248804008017b3220008800c05e380000c081bb5d000a98803208005fb9ad65480100209340024080006d0ff7a480bc08005950a708480120e5600007c35fd480012080d1710052ec802a0801c4b055bf080560800ed11be9b48028053034002a08011c5001740802a1245840024116c6400666d4bf8000c1206c0001201e66c006208007db0023c8805e080206301ca6480060800edb03d590808c08041f900a11880160807fcd006564814009aabc03d60802cb7009ae084aa080107b002f34801803bbd4000608005cb041970805c08045f500e6c8800abe7bd4001408013450425548046080108501f1d0802008034e100827080300801d390857f080124977dc000c080017f06efb4803c29a02c0018,
  0x49ecc00540797c4000ed1b400003c08434c30003b8806408097330008408096086423b00020480085ef4fc001208091990032e0801008019b5002ac0812cc5e698005408015430027c08096080062f195d44803c0736d40068080be21000e0c80100803ca700c834808408005db96e3948018080be7500078c800e080037705457880720812475003664812a0802e190005a081b8080660700b270807008f928d00003080660928fc300000c831a081006f0001f0801e08000d308001070eab2d00540800d1f00c30480460802e7f008b20806c08028d9053b38802a05856c01f42f444c007604b1e001340800ab5008708804618c35400140801d09000e148006080183501c018810e033904002808004630b94cc805a3490f8003002d108002608011050011bc800a08000c108003730789d9001e08025f70007bc80540804601001c74816408009d901061c8234080085100fd6c82760806631008c3883840801cb7006490801c08082f9010a288030,
  0x653da000a20805e9f00071c804608000c19f939080621803dc01921a5a18003a08020c50014f4800e1018e8001012fa38000e08004b134a77c800a22cdb800120fa17c003c0800409034044800e08000c708001df019f91039c0624680352080019900c87c8006080098f004de88006113fdc002a0801391005838804808907250000a8806201e58400704c00d4001804986c000e02b678001c080022d1a829080480800e350408c080300800ec3002ee08122299b7c00184299940006161660001c130ae8002403b460008008005270d9be0815c0803feb045bc8808412b62000940800e570da958806c08020ff0e4720801808000d314f4f0805608000df0800293070f4d0034080025f389514800238586800241edff0004008a5895000030804808002410a5c008018080059f03e31080360801ef7000ccc830e080bff3004fb8842c08288af0002b080120800a1f0026fc8004,
  0xe7ddc009a08004250168c08008939ef0002215ceac001a0674a800900808e010081e8801e0800dbd00e884805808056830020c4800208019b10111b8808a17b2dc0012080ab5b00253082287781e003d20802e03008e1c8028080092500945c8086080253d002ce080220800ac100539480d20800cf1001fc880020723940016b2f788008a08060e900038480860801273008558800a90a53c003014b47c001a0800aab001640803408030e500a758802c0801b41000d00807c0889f802ea073d54000a9ebda000067f1b74005001fa54003a07dd000002079edc0066092edbf000010803c08003730217b8800c01f8a005e6bc23ec00246f0c0c006c0d5eac00560240380024080060d004c40806612993400101fa6dc000c79737c000c08a90b70000cc809c080022d009fcc800c21000c00a20801ecb0074708038,
  0x801b550025d4803608000ad15c588802a080505300ea9c802042b1bc000a0800713028c50806cd027f80008080ef93003aa8802a6d26440076080335f00bf8880720802c350208d4800804202c000a080011b080015b00ee2100080d3d90000408000714c38488002ce22ac009c0960caf0000148022080d09900319881580200d8007e03308c011891e534006c081212b00024c83f208002870200b081de081650500102c8032116e3000a80c7940002217184c00d81ac67c0020d80f7c0052080051b002da8800c3f4f50007e05cae4007208055d900039081080f8b2000a208002810fb25c805c080074f14938c80120800833026fc0801e080038f01eab4801e09515cd000028804e080045d006db480180814ddd00070c8048093eb400f41d4cfc00d41f4dac008408002330a4d14812408077ef00033c804e080096b00891081980800b1b00bf408020080189b015b008006,
  0x80a805000790801008869d50000f08134081505f000998801618441c0072080179b100638801a0801997001414802a02b8700028044dc00050080acab0005e0824c01e7a805d408000fb0800377034561009e0e3f6c001c08021dd0102b480540807dbf0002348026b7ce380012080048100486480060b0e19b0000088030046b3800100c2328001e0801b31006ef4802a08014e700dea8804e038364004a083c3f5000098800a0800a7b02022c800c0800dc9544c2c804e13a7c0001a06a7ec000a08004b131f848804236852c00860819b0d000638804c0800059056910803cb6065800360808da70005c48086554b600016b8d49c007e172938001864d3280026080572300278c804c08047290078fc82fc080044304ecd481326a3aa8042002fd08003003eab800422aadec0016080003b0541c88018080dd170003d880184389a800540815c650002108066,
  0x80009d08004eb01836d008a479bc80072080205f00609c818e080023b01e0c88208d95918008008810f5000038802a599534001c1800007580e9c8098080089f0a9de480840844c3f0000d48048225f3400f6288868001c0809caf0003f080380801327002ae081b6080019908003c701718d00460827c9d0002e8803008000d317bc68804a089edc005e08053f5000858808c08035ef0049608006080090701c4fc801c813b040012059088002085373801ce02d29c000a0809ac30003a8803c080b3110003908038103f60003401c30800609ea498000c0817f510001e0801e08002cf086f4c80180803e29034704804408129dd00133c8058081422700102c83ea23947801e6080093554daf4801a57f51800460800e0904b984801e0533a0001a042734018408028d5003d5c806841a22c000c08000530a7a4c80420800d3d66ca8880460815b23000834808a60670800380807cf7000718803c,
  0x8d464700003c802a0801d2300094880240254d0001e04f80c0032119ab0009c0256a8001c0469200066a6c1040078080008908000957b9cb500361058b8000cb53920015e548d64005a08030a300091081900801efd007ad080080810c8d0004c080280241b0007a0d27940036055a9000ee0858a99000144804231ef9000140801981057d8880400800ddb285b88806649c19400420800617002d788102062724000208031730059b08022086a21f000024835008042cb0013cc80100bae1c005008007ed0029b480a2182d3800662355ac006a080072757fe28802c67ee3000fc080133703195880dc245160016803ce70022208002ef0160448002084b6c1000038802a74b64c005a2cf3000006c1b3bc0052beecf00050086542b000130807008003a10158d0804e080044f00c14480120800175354d50802683b7fc00ac,
  0x800101027280805446e818009008041650232788060101ab800280a555800561e84dc00640212c4000804bfc4006008027190005e480ca0823d770004b080080800a8100fac0800a08039e50004d4804a080ad450085b880760f3e1c001e08002bd02b6b082ba08004a908f6d48168081d7a100087484f80806629000334800a62c2f80008080028d8a13288010080295d0420788036049d94004a080015100c868800a02f6f40006080025f080033d006ca900240800d69001e308014c65d38004008007cd003d08801a0e224c00780d4f3c0058080041904316480068ccec800903bc238000c18753000141f5c68001c0802e7902e530804e08000c50dd9dc803008176b300009c804a089d9cf0000e08264080044302790880d608019790b3cac82840800e350059cc84086b408c00060800757004538800408379730000c0801a08096c004e0ff770000c05cbe80046,
  0x80136d0188908006219d64003ab42a9000062aad4c0090080100f0a30bc800603613801f4080224b000ad08004bd62e8002008800510000288018080556701cca8802461a5d0078c08000975167e880340803cd1001890804e08003a1004fbc80482422bc002c72170c009a080013701108880304892e8001208029e9000d74802c028cfc006008002511613848046080038b00fab0806608000fb05373c8050c52aec001e0cd708007cbf235000720a5471700000c80180210cc001208011810246a88008021b0800060822f5d00083c801c08013d906051c80741edacc0018081a8f90018a48024084a3c30000448022080803f00066080b0080115f007a0080660803daf00652c83401c26fc005a476a00015008116170029a0821840631000b80e67c000d4025328001608003d10ea96c803c08001f319e6cc800209a27000280801307064f208050,
  0x80a6c9005bb080c6081c9c70003848008080292109326c801025404c0014089b5510000bc8082080004f0c0e8880420804c8d0030fc813e08027b90330788038087d8800c427de900122046244026208099fb00043880120802e1f01191c807a111250001808054d100098080280813a6b00015080500bc3b0023a236e340046076ad0005402cb38000e0800c6d753d3c800c0800ec300106c804e04a758003a08abc400300633b4003232d0a00090080134301dbc08006080023b6b340481d20218d001640800b7b002198800a145104000c0875647000054801e08006173ceca0803c0839ba1000228811608004c704872480f42d545402c43cafd401e6a1ee00000c0801565006d3880bc0439d00042083fb5f00032c80180c3563500000480489e409400280812dcf000294800e0801b6b0263c0804c0807f19000ac8804e03f09c003812a0c40096,
  0x800a8b021a9080b45b66880028080040f086c28803001d3580018098424700001880360801c8b02960480b03f984400880800dd500d3a4800208000b3080017b10139900280800b29121338801a4a2b5c0010055a940054080164f01e2ac80201bb50c00e808131c5000e7c80320c44d803fa3f870c001213b570002401f75800440812f9b0004a08060092960002a38002c001257f8f80010082c3dd000648809e023774013c081a0c50000fc827c080124705396481400804c33036b6c80100806b750050dc8026080443f00abd0801e0dc094001e3cea98002a0802b13015c34800c0800eb1013094804608c88000600711c00018051cf0001e0801357000e1c804438ded4004e0801319001b70812608046d501eee4841208009d90084c0807e05ad5c0084069e0400f80800aabb50f7c8028080e5a3005c94802c080406d00067480360883580004,
  0x80f8ff004b3c805c080064d00a2a48006032b30003c086407b0000f8806a024444001a0800dab0081b0809a08003c7250e8482ee080033d03dc80804e08026c3003bdc802a175bf001140808fef0072d8809e08212150000ec81e60800427049c60812c023c98006008015c1001b08805e080121d00993c800e750410009aa269b4001208002b300bfb880500800b1b07f7d8802a06d3b400100d85ac000c0800017080004377e9bd00681701dc0018036a8400ea022be8001608025c00a810f9ec01aa0803565009ac881d60445cc004208007e1055bf880be08016d30a1d6c84e2080030505ebb8800acd35540014127c0c001208b2861000088800a01f014004e08004c73ee248802a0823f9300006c800808166400181364a40042086f3710001908016080586d00086480920466a000b80803821023670804e640e9c006e08021410031888252080e84f0029ec8012,
  0x834dbd00024c804a0800df302ee1081c278e7dc004c0260c4003002c28c03a8080582d0102cc817c080357d00137c80de0804ee902f7b0801c022cc8004204a49c009008333250000cc801819ebc400c80800ffd0252dc8024081268f0041a480349a93a400120d4280006608f73c00aad256e000480805ba3000970800608004d500e3a4802e08223c30000a8801808005cb0253f8801e2cc73c007e01ad00001a599ffc014808000ad0a01dc8056091f70006c0801df90091e88222135d3403cc081737500295480a001c94400120800ed5004518803c01f500000c0583680044081b919000b208070080067f242e808026080069d017bb480a0080039703b8ec80420c42300012026ae400422e4748007e08005b3003d5c80420801c2d064de8804a08039bf0025f48058380a840084080cde70001748008083cf4d00009480f0155744001c,
  0x5ed79c00c60803ea10569b8850a132984015e1c54180024056fc0003008005f314d5e0801c08001611b19f880800818daf000448803408000835f2bc0801817409000aa080017f080019903f525001008007c30431ac80b6080463900823080b2080093501442480480800841118bb48038080149f01e274801e0ef870000c7242280084234fd0000c14439800460802c09025f8c8024080095f014064800250e580034e24998c029a10d09000b808002099f57c08020080041902210080342b58e8004208005f3b6e224803c20a4bc010408010e70a564c80f60809b77002fc8800608046e5015e3c803a0837b23000558800c15bc100030081c73b000270803808064a3000440804e080326f001f8480162e9a58001e16ad54008a04f2a8000c0800871006ed080b00800bb772ad30801c0800eb90ba318803218521c000a080006b59400080604ca1c000128c4474000c,
  0x8076df00fcf4803a080048b39af80809e52133c00525d76e000480809725000330804808004e1005b8080c2085c7c00360aad10001cbf9b68008a01b5dc00b08373d4004208058a9024c2080180800409003830802802106000140375e80004c94c50002a08007093134f4800c08051a7000774801e05dc4800600811bc30000d880560800ceb84827c80ea2149e8002a08001af020e7c81f80800337080078d008235016608006b90079388074080eb5b007070802808001c93d57808036080236b05be2480300802291002e2c804808000c12f92a480a2069a20019e0800c5b07f0a480a4b445dc006408035770098dc80ec0802d61065e9480040819945000b948066080033598bb1880f805a568002e0560c4012e0800265011e408016bbc50c00020802395061270800a11b59c007e0800011080011b1db5010048080036d04cad08008080094fbb576080301cf600004608047050007748048,
  0x29e00000c01ded800283351d80008080f66700039880540800c0704e760806a08012400140800a99001b1c801c080a729000dec805a6ae288019e0800d2d012c8481640cc410d0000048022080425b0414f0805008008690527f0802a7eddb4002808000df025ee4812c470fdc006e0801565001be8819e080051b02d16482e601b210005c10edd800f008051d3003c08807e080d9810004fc802e165b4000187ac37000365c48dc000808012730013c4802808000b508002410f88a50032cfa3a00040277e60007e04d90400b60807d1b00bf7880c608017770ec7d4801c082de1100005481c23485d000380800241013dc0801008001af082320800ea944ec0036080556f00063880346a95f0002a18d914000688f530007a1f2fd401d8080030503f5c4813e08003b9a24590835ca74fb8009a290b5c001408006f10026bc8054080e68100448c8180,
  0x80049d24126c8042080002b08003ad0fa201006247c384004c08002e78ef674805408013430df5b4817c02438c027c080061f9d8fac812608e614100004081d40b6648000a09f024002011fc8c00527b5d6000601f0c20005c35daa800345b8e40002c080011900e6a8800a0810c3d0012b48020080396b02dfdc800c06057401d202ef98002408022ed0bc6d0801e080244d00b394805408002e3004d0480980822645000c94803c0802f510316dc80640803b45001a0480320812d25000e3880040800053231c30802c8ba2a8006a0869d3f0000548012080e1f7003780801e6cc2c40024080c7f9003e04801e3711c0028424f0f800e808000d30f4968821808003f1004fd8800487b55000541361880072095c0f500000c803e08b22a1000088805408001615de500805a08017d500235c808e01ac70026024d6d0009c01f988002e3b69c400140800335161534805a,
  0x800a31004a7080120814f210006b480d46be4840004080acf9009c24800e5f4520001008002ef0bfe80801a0845edb00046c8010035dcc0018dae58400360868809000090803614bf44000208aaa000104d850002060802593009f5c807e0802e85002a38809604befc006a08178a3000168805a432c54001208070ff0085e0800206b92c03d20800097080038f039069405a080020900b5b480ea08002950c6fd080fa08bbd4d0000548080222acc008e08001b704cce08030080175d233e80805a034134001825428c001405da6400226f2d30000609d268100000c800e08c5069000098803408002092288a0805c0800a850401a88082411ec4004808052e501947c80300801aab0149ac802a0807d3f014a60802c080221b000cc8803c080bd61002b30805e31cadc0006365fe8002a08049ab0022ec80120801aff02a8d080f00e2890005a6fb2a4000e0fc2e0002e,
  0x4a44800200556d800ba08017a5021e5c864608cd1c900001880ce0800593c1fbec8004ade8e4006e080836f00096880d008000c702fa4880200347a800122cabfc007808005b306454c800c2dee1c0010878304002c0b4644003a0802969001ad08110159ef00006080bd4f00152c800c053dec002e080035f08005ad00c691001888a76000200800c9d5dae20805ebb87a4002c0854b350001248048562b5c0022080050b03d0f8805c0fadc00070080014bba3ea080a808033fd03bd30801808009ad0031e080a41adc9800640805003000570812e08e8dc066008018eb136904803a0cb340002a487584003c44490c004e080005903310880a4081bfd1001510801008002a107bed0801e0800b8903f78c80f2022a90001c09fd0800302569c80024037c5000500809fe5002fb0801e01b20c0042084170002a08303670003948016,
  0x35b98001420e700002a7041940016037680001eb2f20c001e21ba4800060802635012abc80501cf004000a04c2d800600805045008748803c08001eb0800223011cd10014023b8803c40800841007aa081d00800c77014ec0814204974c0024080035b05fdfc80440800463007964801008296b1000444801808066e30002dc80200800455a1d13c805a08003551378d8800a0800139011b5c806203e05000240800e2f004048804c08009d9021b108200081f9fd0003d0800a40c9a40074038764003c08005a70a886c80821029d8001a03092c003a093deed00003083da080055d01e8bc806420e95c0234080193300327c802a06748800b008002870b3218801e08059b1002c9c80840892f4000a1363e000020800841001d2c800a0887b8002c035590000410000590d0c68800cb8a0d0009627c2940030080004f1f85f480020c9440004c,
  0x8000611da3408010020820005a269a84001a0806dc30096e880240803ec50432b080e80801c130073e080d2080568d00d20c805608001bb54fc7083f601c07c0196a6903800380801c4f00227880423d69f4001608018b90095b8804e0800083080014b0236f500720809a8b0003a882f40802d1f003570805c167e28000a01e5ac00066941b8001e795fe4005403a1dc00020800f4f001970800496ded8002a080048b00a97480080801ca50b103480400807b3b000804802a103950001401a7c800240800c412993c0808a11808400d2080d2a70004b880ea080041909886c80b20800eb907e810800e0800a39001c04809a211080005401ea68015208e33db00006482ca08d508b0000208096081b7bb0004b4803a08004d501f200804e2f100c00320800a2115c70080488f7f700228088067b000020802203d3a4002a05a618001e0807f4b0006cc800e081fc150008308004,
  0x935e800305f2848006c0800ffd001e0080180800ad900ac508006080003d080004926622d00180f2ab4000e0801237002c6880d8169e98004e0801b31004d54800a0814111002a78802a08a2ac002408014b10313bc80800807eeb004e448016080041b02be308018081c055000120800808259d90002b08048031e80004008011ef02f400802a081248b001554800c4fdba4002a08018f5035c40803808002c5005b908040083f1000c2080e84018a08045410066d880083d49d8005808001f701def8c078276c4800d808012531e6f48803608009efb2b60c852e0800071055290802408055630062e8803008027ef011fb8802a8d0c0c0020258fd4008a080004908001f70b734100b4080014b080018d0237090072080b1d30016dc801c0fdbe4006e08016390086e080301c86800040080033700510080c60b06340048083f7ab00006c80c216ee60000c46e448003c08014e70a217080360267ac0012,
  0x8004bd0036408042048d6c003c30cbd4005e080033d0563e880567bbb9400540803ec300d814808e0800a8b02ce9880980255c800660cf7f4013608133f7000270803008033d3006390803e0c3230100000480180806ceb001bec80cc08103490004ac81860812c95000d00801c0d8108000e08064f9009e6c801e08006239a90908046080107b0860dc807e037c08008c080e1b50009b080282f6e800488252470008a080835100040c80100803109001c1480120805219002ad8807e0800281016ac4802a2f39880036031ee4002408035dd00a80c80680839a2d0000d4804208002a10e63c080640800683018df880663152c40006080013902ee60801a15cbcc00580800943105dd480b486693400988e1a7c004208007b50035208118080281b03b97080084d302000701aa9000014b82428001c0800a9902f8e080541ecf18053c081bd9d00058080fcbe3bb80028,
  0x93bc50003a01acf400020800293005708800a98826c00b695c7c800e8080098500efe8803812e73800040807c3100459080aa08083ff0002cc800a08002d70f9eb8806e9dd90c001e08021d70030d080760801aff00087c805028fedc000a3c70500084080064d02d318802c062950008408f198d000028803008024fb01c79881606c8748057201f76c01360803a670018488014603df000580800fbb0b2260810408021dd0079a8804c064980002a2d70bc003e04f73000120805a2900620c800c8e606c00240805b1f00bad48016080006705cd00801429a7e8004e6fe9bc00220801f91003cd8800880022800820a63ec004e055ff8003e080712100116c804e080094f00565081180a770001086e57700060080303b001110807a6e152c00125c4e0800280802beb0006d884920800c07096e7c800c07ba5c0026,
  0x1aa78002c080166d2f1ad0801e080156b00ac848052a6503000261df4c400060800209229ee8801688caac000808010b10020fc80340670d4000c05835c00120450d800cc14436000320802ba900846480dc01a06401ca2deef000ee0800e7d010c5c8002080116f001b10800c38525800060801ec511d9c480121591a8004c08000a30800805025051002408002b30800425014a79008c0520d00004b76dc8005a06a05c003605bea801500227e803a808007db052d28800e04208c001201ba28000a08092b90001d48008080404300e95c80b2080025f0811b08020d4afd00076080078d033864803e080015d0800223023fc9002808b9b4900007880204631180034080045d04581080440800b5100272880e4080014b3d2700800c11cd98001e0b35cc013605d3c000b40800a1f9e2878821e335f2401960801d410020d0830e0838e40012,
  0x6ad2c40352,
]

theorem S0 : RSFrame.seg 52999998000000 52999998998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004415041100100555410454514454404511555554051555510410555414555554554515551555555155555555555555515555550555555555555555555554515555555555555550555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555515455554555555555555555515555555455555551555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999997991808 0x0 D0 7646 = true := by decide +kernel

theorem F : RSFrame.finOK 52999998000000 52999999000000 52999998998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004415041100100555410454514454404511555554051555510410555414555554554515551555555155555555555555515555550555555555555555555554515555555555555550555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555515455554555555555555555515555555455555551555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999998 * 1000000 ≤ n → n < 52999999 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999998000000 52999997991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999998 <= b) (hhi : b < 52999999) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999998 52999999 RSData.cov b hb hlo hhi
