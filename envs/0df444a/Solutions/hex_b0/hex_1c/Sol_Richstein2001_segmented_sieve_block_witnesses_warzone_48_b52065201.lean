-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065201
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:30.791603+00:00
-- url     : https://prove2.me/submissions/398d9094-12a7-4cb1-9d85-637ee8b8aa56

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065201. Every even n in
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
  0x1a0c400241ece7c00ae0801d9501c56080089a74d000a60800fad14cc64800c0800761529e3c823008305fb0001cc800408002f5009b3480180808b09007f8c800e4498d8005a2a674c004e08001b7008bd88012ac5254002e078c18001808023e30101e88098080125304b488819c0b4570021008000c704cb3082fa1879440074081ad11001d2c804209d9f000300824dcf0002f0805808005bf0825008002059d34000cd2929c004008bf6f500002480d4080029500e09c800c1339ac002e080fb1b002178803e080273502af4481260806b2d000b80803c0333c80018032db800220800ac13ebdac801208053ff003cf0802008004c1027310800c0aa5a8000a02d2dc00687ffff40024094da8100001c80ae08001bb23def080420806ceb0064e48018080138100389c802a0800ed50fad48801c03201000144c8fe80096080025103ea3480101d0a6c1632,
  0x8f11c0064080e0450008f480446468c4001232a188002804c36800f6100006559e0ec817a08015c124445882b2080150b00767482d6cb1738009002eae80002087a16500002c8006044f4800040803bad002a00806e0b135c001e08011c301f918800609133400a816307c000c02632c001e08009a3001e28800c0200200048045370003611f0a400100837f7500054c801808011d103897c801a1d332000280328b0000ec717f401ec643f34022608007ed012390800204ba4c00b429045c001cd0dff4004e7700d0025a0718f402760802773000b90803653572c00040802ea501694480380800fd3009d9c801e090b4990000108028080074b1c3d4080300800b570047a080060802b3106338480b608002390f453880480fcd58004608028d50014ac80060800935003b4080600800047080015116b0010006080019108ad2c8018,
  0x960d39000018803c919c500036080052f642c3c83240d955402e206a068000e0800d873fa9dc800a0800d010295c880060850d1300012c807a4a2f4800580805a1f008e08808a08003d700c144828208095cf0003c081080800dc7002d9080540801871002e088002085991500026c803c08007270062d48016080142f01a0a0801408003a1ac5c688012080044301f66c805a0808d01000320802a11f654000645e90000780a4d10001e08007db63c604802a080010f08001e701fb810018044e9000042d085800c8022e28001808000a308002ef065289006602cadc003a21cfa8000c0800b9b05157080440304480034080999b0057c0822a0b0b7c06100352140036b4a0e000085455900010027270003808001c11819c080d21740d400305397a4001e083be15000080804c08f8c8000c0803a5100177080483009c0005c49a788004c08179f50000f08002,
  0x80035b01a5c8803609156c01220809d97001ef88004080022d540bd08372080244d00212480e4d0599c002608003e534f73880368627140004080a2d1000204805cc9d81c0030bf47b40036061820007e5c46ec00480808d91013204809a0ccae000da080169f006ba481f008005a703b784812e01f3100090080006d08001b104d231001808348e9000260802e080188f0334a48012852a200026080009708000df018c7d00183ec834001208000bf02ac40802808015970daeb080120801e4f000a8c808c0801d69072c2c800401dae400180801db3081e64824e0804c2d028c60827c08006532aeee8809c0874cdb000190805a0803f910018ec8046080163d002fd08044086ea0d00008880520800059389ba480140800ae504c9dc800a07c308004e19a21400060869eb700006080d20805053006e3480260e7bf00006080356500a754802a86b690000a4afcf400184ecdec000e080144d117cd080c4,
  0xcc0f8002808001d3008538802008000ef0800607019269000a08027b90043ec803c081141f002754800612a110006601ca640012a934400048124d70029c0805aa3002378800aadf5d401345fe00c04ce08002bd080035b00b621000408094e70007388006080b0b10009b4801a0802b31006668804e032b6c00104c6f140020954fac0070080055701ee34803008115d90005dc801e0800655004920801e26f55c00500809cbf00710c805e0719e8002608516890001648048087d2eb0000f4806a080040900d098804a080080500a24c80240364340040242e8c00a8080332b0018cc8050088315b00001c811e1043d000541ab0c8006c13fa10005c080003d0a4b88808207548c008c0c9b8c00c408ffcc70000548266034498008208042830280ec8026080146f091b68804e046bd4004c1ee07c00789564cc002408000290b0e14806608004eb003120800c,
  0xb668e401cc080ce0b001ca4806e9f0ea8004230413c011401b90400be597ea000500823a65000280804608011ef00549c80ae083f33700004881a4080262904e63080fec8b79c016c5494a4001404fb44001c080007f08000a7150fcd00201ac4c4001008d9da10000248006080025101e0308044d08218006408002810a36e08044095d297000028801609dbb4003828129400420804bd90003288012249d7c023208010af01fb9080361c6b5400fe080062f4ef3f8805a0808fad00019c804c349aac013a080064900a01880428d7e5c001623953800120f974400b00801393000df482d6080025f018808808e080436903f81c80240800305008bbc801e081dcab001998802a080006708000e32b5e1d0054033bdc004408023c907489481b00800515005c2c809c0e79dc002208003e5023808800e080063d01172c811a08075d9000488805e08026d5000774802c0580b40036,
  0x800d3d303d5c80144d8114003a04b6180008080023300942880241c85c0010e0820c45000314823a36305002c40809f05002db8806c08016e1008a7083f008054b300a7b0800a0807cd5000324809008180110001bc80060800c110270f0807249fc440026080191b040880800c080e915000778801c08016cf021b10802c080014b17c3a8801008000831dcfb880ea37bbac00080e365400160800c4112427880600233e8001e08000ef00ede480621d5a48007208018130055f480640800305908a3c814c2a808402da0872e41000090801e43c32c001a08097c30002808052080013905718c827c080153d09bcdc82ac0800185024e7c800608046b104d880803e080001d2286ac801608211b1000318803205fc54002a031760003669cc2c0042081851b00049080120447440012080035b8cf93880400801b6b007ea8809c08001390386d08012bb584c0006080058f0045008092081593b000b2c8210,
  0x2f5568009c080134f0388d085c8038700001a080271700107c801c0449ac0006036888002608008f5c55c94803c0804e4f00272c80102341740054080020b0303fc821e08005f30073c08060080cb6500460080668d500c0052080026b18f870801a0805189001e14802808012b3015aa4800c0436440008080102502eb1c809ac50bb0004e080454902082c802408001b10800287049d650006080098f917dc08044705388003c080085d95b6c0803c1023e8008a0801c2b117c7c8012080118104d5f0800408005a705bf98807808184f9000378802a0800bc3004fa4807e12bad8000c08000610349b081203084f00410080279500181080de0eca44001608039bb00880880b4080041b08fd00803655650c002a3348c0002002420000420458cc00400800053080015d171385001e04a940001e0acdc400060356e8008c080348101bfa0805208076c301890c804e0372600036,
  0x59fad8002c080c8dd000fb08064087a4670000a8801403452000287083f000080379c0003c08005c90125388028080229d13a2388012080383300486c80020910c890000108046080705700398480060a360800244a397000240804177043788804a13700c002408000830800269031a2500b80dca4c01220801bc5029be8802e0802063017e4480c23e810801b40800dd32d3ed0808a0800a1f9931ec8036080059f00453081020800eed34065c8426080315d000a8080802997800012035684005e0860bab000060802a0800d8b0e80a480b0448324005a18c068005e0dcc140032081cc810000f880040241b0004a080160f0901f4803c229f2400d80804b6500178c8004080166f00708c803c26229c02460267480032bc1c5c0042080092f1fdce080581f7a9000384a7640002e7b8d24006608000ad08000ef06b2c900200800293019858800a080b9a7002cf480fe,
  0xcae040066080215900847080ac115d880170933e9800060800aa923cac480160d872001ee080078d048cbc80dc07629c00300812d2d002e8c80020c6ec8000608000f10c5fe4812a188e3800d21560cc00ea080110b076fb080d4109d1800e208004930d841480aa08001f713aa108034080264b002628802a025f8c005603ca28001208004a300fd4c800cad1614004008174c50001bc8032084877f000098808a080850d004e04802837c5b400ba0802f2909c3f080aa0202fc000c0805a17003c8c802a0801727253270809408008c30070f8804808001c901eb88800613abd4007a037c58003c08c3c0005a084575d0001cc825207d0d803fa048dd4001a08d9435000040807008002f9215520801e0821d43000b7c800237e3a0001e29002400420e17a00264452068007803225800160e1c3c002408001e76c8a848066,
  0x2c6e8003679c4ac0014080153702561c801c08011ab001cd4801808003b90368c4801a68f7b8000a06b1fc0012cfcfc0009c080538f00433880081438a800940c9630002c0800d79040d688004248d90002a08009ef0949bc802a0800fb30674e8807805d3a8001a064b7400e801b8dc005a0ec9a0005a080060d00821481f4082068f0002bc818008332fb00004c81c01066ec0024473994008408001cf2ef89c81d63f8b58003c080bf87000730803a0800b9900474c810e09a680003208004d5071bf48028123a14003807571c001219f448001208cca09000014805e562068006c080159b012a80805071e5e00010080047f0357c0801808006530126308030100950000c0800bb71e166880200800a850bd1488022ccbcc4001e08010fd005e0881fa079d2c01c008111a300453c801eaf891800240626a00002,
  0x81e3ef00095880100800bfb12fa38802c0915200048a3e8f00028025f8000c0080006708007bb02e50100fc0803979049f08826a0800edb01206c80740c9ea6900000480d8024224021a114eb8001a082f3030000c480d274ed5000fc6405c80028080013d1ccb1880360c918c00260a907000342d7488003c08000670280b0800603b4fc00ae231eb800d808001df022b788014080139f0de490801c08024dd024528802a0e5b3c00500800c25009a248054d0d3a400060802fdd021bb080340800a3d61d32880628e8b540070080017f04a42480ec08011a501109c8144080008b01b2fc82a0bf9ecc0324026b7c004008002cf006bf480569110300052080048102538c802004553c000c033ae4002808001df66b4fc80ba8fd27001980802ba5004680802a49fee4006209af48000a080ccd1000534800ea239b80070080625f0090488018,
  0x957c9c002a0801c81002b98804408001cf00b8308064080d65d0002b880860b50dc006a080055101567880380825ad1000088803011ed68000a11ff4c001a0802029014150800c23ccd8002808008f5026598802a0816ed700044480f03652d4047c08120830000dc810e08000ad03e6c0805a5fcd140064b9ffdc003c0801ddb00855c806208051f7001ad8801e1bb21c0060080025f0a8e2c800a52a4d800e644a934007e60b71000ea08278cf0001c4801c08000b508000f104215d000c08003556c1a64808aa3ef18009c080006517cf4080183b56b000a20801c13000f848006080083f002940800854d3d00028b89fe001be96eb84042a08001b104443080a40802af1000e78801008177df0003488018aa6208005a0ac7b5900000c8008080470f002014803c025c84003447dffc004a1b91c00004029988004e19dd5400320800fb50010188030,
  0xbcc7f000e605b6c4002204cbc001820800bcb02ec6c804002d4bc033012b5bc0086080046300a6d0800448f04800020aefbc003a0800b47043b308008085a98b000140802a08007db00ffbc806a02062800200b5928001e90112c00780ebba4002ac8c2e801186c1728004208083e700057c8414081a4f100153c800816de24003001a77c0048905efc002a8c96f8006608064750003c4802808001af0b3dfc803805e5ec001c081dd610000fc800e08000e50b156880060801d4b0f79dc8016080008b25a850802a080006108001850315cd001a510028001e01b6ec00c0177e740016080072704356081201b1b600032080057732143c806c065bcc028cb0816400140d1eac0004520e6c005409f451500000c80b008b72400460800b99044dd8814608302030000648238080125f0e12ac819e08004930098708042,
  0x2cbd8005e0808bfd0001d480840801fa50039b48068b9a61c000608188410004b880100801aab0856388032080337f007a6c80220809ea10068a08006219b3400143a9814003615cb0000f40853d250000d8808c080004f0800133acdc0100660c022405f2080458f003210821801e560004c0800067dbee98801202de3400120801ad515504080082236300052180002b133bfc802a040548001a02b97c00822d9000004808118130002d080b40814c81003408800c8b6a700020190f30008a0804cfd0034dc802a3edd88001e0813d0b000c2c804e08021e90098b080343519d800060804a7d00873c801e080a5e3003fc0801e080d59700021c813408001c100b5b4803c080011b0112548016080015104a5388018086db170001f8807e08000470bb56c800c04b4a400a80866c370000b4800e4f6ef80010080042d0223f880800836c470007e880ac08020e30291308084b4487800fc,
  0x8002410295208024086afff000078802c0800065923180805e0d2dec00540803bad0042848014362ec40010080034708004c1006835006841a2b402ce053778004402236002e6080230b0024cc80120800623006570803c4f8d08000c08017c90a73a080020918bc002e0204000032080163d000c64800a08042cb000f1880060745bc004a024a2800660851f250002bc809a0800029a815a88044080139d0879a0805a3df90c006a08000c11a5668806e1d029c0022261e880024081c00100009081460469f4008a0801795010f10803a08005d105b5cc808a08116f30006d880366a725c02a8080013d45144480a808164f500015480be05c940006e01bddc009a057ed000960800d8d0078fc806808023e3049b34818a4042e0000207633c011808009f700483c801a08490150001188070080025f45bfe880b608000ef01459c800a08088f30002888014080058f0150d08054,
  0x8011e7000de880520800a7f018f3c8222b55a2001580472f00012b2514c0022080e131001f0881d40800025080028d0c29a100e4080152b001ab882a2295ebc005a05a2600018233770001608007e101a25c800e35d6c8003618e0e4002e0800fef0055e081acb4c658001e080044f080048b00524d001c0805e070078b4804408328c100014c806a080b903000af88078338a18000e0800d03033d6c803c0800fd1003ae480fa0800679021cc0816808007ed00b85080cc51de78004e08002cf0eedf4802c0800dd30421fc804208019491ddda0812612986c002e31d8c80044080431f0148d0802808010031ce4208002083051500017c804e027bc0013c080002f08000b525969900680235a800b416eeb0029a06350c0010289fec00840dc89c0102080f6050000f080360800e2f06dbe480260801567023b488030063268008a21da84006405f3dc0038083a2850004548316,
  0x80033d0469808134080029300e5888018081ddd30019d88028080e43b000c7880300808cad000198804e0801d9f19d55c802c0bd6d40012080040f04f0a0800c0a8348d000008805a081a2c90000d480d813f36c00cc09dd9c0072308c0802a01955c8009a09633c008a080253d00dfe08020080039708003d7005f6100100800bfb06c0c0801e19ac94004801dab400246dff5c002a08008230ed468802608000e3598444804032718c01980803fbf00486c813a10c05800a02a9138001a08007db01714c802804dd3c00b4038a54002c01d6a400360313e8004806c9f801d80800b6f05341880c80800c83026fa8808e8fdd2c001e0846900008225f4000be15b7b40062100002b2cba0080a0534e400032080017b019a148052080008917b2d880a8611958002c08003f50b66508060080159700113080340f3438000202b8ac016e,
  0x80179b012c5c8060d8edf40006791de800420351ec003408037a9001674802a08e9e630000488012c8d4a4000c6099cc0072080020b125808800209ac03f000014801c088307b0000cc8104266b34002a05c44001120801a1700144c8074080010f0cfb0c80ee080749b00637882dc080010d191220800c0804307014748805a0809e2300a49480320c3bf000fa835134009c08b99ed00006c8252080015108002dd02baa100bc0768b8000a0cafbc0026082e1bf000128805412842000240b4f39d00000880640729f0008c0257f8000c318760001c81f5280014db0580008e046974006e0800779cbec88801208039bf004444805a10da5004420802fab01bec4804802bb9c002a080061f0d0c388024070b00005c080004908000970346e90012c1975c0042085e5850000e080460641940030a6497c00f60802681000b28815e7b1b3401c6,
  0x801ff302b58c8006239900001c02f838002004d6d8003c81a6100058080008b0257a08026080321700204480dc08000bf08002e30285b5003c08ed640012030540000608002ab127d4c80260802513002888800608005cb00790c806608004b1010a90803c1c293800180800b15001b3880e2827bd4003e083ea410003c8808207bb94006c15d52402764709a0019e080017b01662c82a62f11f8027c199260002c03c178001608000ad019e0c801a03c6b8003a22b96c000208000ef9be6f0801276fb1c000a0805a2f006858802008022a3000b68804825029800160801d21004fbc802c3b134c00180800515362d1c80460800355101b088062159b5400720802d650484c0801c080001f07e9d88188080016f015578808a080a58500a7b4835e08174ef00019880060800755035e4480200802135003104800c080296f00499c81d4083dfff00031480ee02ea40021e,
  0x8070870126c48072080020b5e6040802e0858e2f00021c801417cd5c004013f9a400123c4ff8004e0802a13020a6c80b620c8100042080003d03babc804201d88800220801e2b091674804a0688f002dc051508001812c33800426f2614000a17ded0001e0800655061cd4801e05425803800467f80226036aec003009128e5000024805a0804f6300553880360805a29000d148066080422f0016e080180800e9b00a4d08018080305502214080780809ac7002010803e043ccc004e79eb980024c9b690005e0800f0b120a4480121a39700050080a7bf000190800408180a9000888808c043c90003c0e2fa800060802ff900d46c802215af9800240e5ec00008d16a7000480d142001740800d8525e9b8801c037c80001430d7480004080016f04a7f083ba0f8ab4062c9e641400040800371009e7c8038,
  0x273538001e0824151000094802265aaf8003809d991d0000088012bbd75c0060c03f5c000a0804f85003a5080180b028000440801af300c2388190c3bec80072080026b08004bd00c7d5009c080269f0016bc806c116634002a0804f6d0002d0803008028d90009f08038cb5c4001900800049031020803008547510000c081204c950001b08ac2a00048080501b006b10800605ef740048080063d699b94803257097000c4045af800062a90e4000e0801183096a60802a080010122e05c80363f8da00042080014b08004a900cae500480841f4d00005c8010087edc038636b6e000c00800805019ae0813c94c188001a43a89400060801a23010d38804e08095e90003c4833408033f10086ac80320803c0d00134080340812a5b0007f880185ac61800e40840a350000608002080036d01657c802e080003b080043f05cd01000e0803ae500920c803c0800d3f004aa48022080076d05c5688002,
  0x802795007bfc810e080136700fac88008080179f04b7b8807c08011630c4c50805608031db00ff2c80d218de800084027a88000c08020ef00086080100802dc5031440801a1428ec000a080020b00ece88006080a6f1002184808a0815695000198800e526774008416881400466f9c18001208700c000c422b44007e01bf30011a0810ab7004494801234519800cc08000531e9f0080c2069d1c047806026400bc0f6af402620f5730000e745624000a843a20000e30dda400360803c5b000d58801e085b231000074803c080fd9f0008448084067244003094d29c002808077030144b4800808027b305bedc8030810c440034083a9690000b480080800f95002edc803402fd3c00cccd2c3c004e080009508001d30679690006080280701860c803809bb6c0022086f1070001c8801a46078c005e08008f90123a8805c085c6fb0001408054,
  0x519ac0024053a4c0022080004f0b6e98800810002ab04cdd880040964500062082060b000b6c807e0805e07005fb081bc05d628003a136974005a080051502373081ca04efc40112ce8c9801640800ad901e110800c083978001c0811d67000540803e1c703c00661d507800e208005bf28caf4837a994ac0003c6c5ca8002e080177b0023c480440804bd901e8bc802801e75c001203aa70001204d0ac00360cd2600024047778001ea587cc00566d72d000960907e40072523160002a93b3cc003a08170bd0005e8803c080f17b000de0801a0800493195c5c80b8040194011a0802f110045d8802006c39806a202420c00281030ec001408004eb07abfc800a210e5800028155cc009c0802275001c4c808830588c003c080026902ee9c801a080e37d007580803401d4780012,
  0x6832d80054072550002418abc8002808004cf01d628808c080091d001b8083524d15ac000cdb0e4c006208003d785e8008094735378002c080028d00f68080ba0828729000124809a08002e302092880020c38c5f000004809c0816bd300060480543ce554046604c60800083e790800100800337016818806e0800e5d0017bc80220ea6d8003e08012b90060f4801c0b1bc400ec080191b04429c80128fa028000c08001f700c19080040aebb8001806c64800480b2de8008a08021b50b89bc8156089dd1500001881e608009f70c4fa4803e08044d701c240801c0eb2a800080801d69006d28800c0801475004060803008001b1088e80807c0809f530092888038d7ac2800c0080006d4f080881202f8cd800ca080c1bd0023dc837a0801d89000cd080300819d17000c508046089236b000024803c36ca7400022529e8001634122c0002038ea80012,
  0x503ca400880800751021ffc80660800b230731a080427e441c000608032cf026fd08008080357b00db80808e08016390399b48044080108700209c800c033314001005418c008a67203000060811ccb0003b4833c0800ac10769ec8246055380010827c2d00066082aa2d000834802c64b8a400d6082dad300006080424061dc00262067b0009c055d18000c0ce68001540802af10026e880081da3b8009c080033b3e02d080240800e570049e8803c138530004e02c1ec002208008f5054270807a0800e09001f24812021e38401b408247f3000a5c801a01a4e0001c3a9a8800600801625001f988068080177b00392880600a81de5000008808e0813e1f0035ac828208065b90097c8818c08048a1000660805c080009508000df0235790018c01078003c08009891ebc00800a080023908002810292bd00140801a7d05ab448082300000383b840801a028c940022081309f0002b88038,
  0x2227ac00340e06c400f208613bb000088801008000710800269128b09004e080abfd0001d4802c1220e40082028830002abcb94403b0222334003408002330ca29c801408006ad118d0c803605ff8000240da188000a080024b02dd5c801e115878003c110a3000960800c110ed51c80980806d0f0007c4810008006f10f0684800608011a500cf18807408085630015e080700800fbb00ad4080de02771400d80eefd4000808014710139b4800c6e8804000a8e8d98002608021490ab74c80105eb6fc012809a8940522756268004608000c701607480060800115085200802c09c3579000008804c08009f5031dd080360805387002484800e1b7b9800100800821003eb88006083fd990003fc8018023cdc000808022bd07b344822808320710006ec80060815607002440806408010210016f8801e085fe9100012c804e08001250800337034e61004208010e700c9fc800e08043390015808042,
  0x800d2100185080e40246c8025e18845c009a2fa8b8005c08318050001c0802208028130081548074095f3f500002c8012053350002801eea0001e0800d8b02d57c8014522a8400d01f665c002ac7d2980024020100002c08b604700003880580800e9b00700880a2080385300324c802486fe8c0060080188511b5cc801e033e1000540808a6d00028880203c8138009038199800a008b8e73000018801a03abc40070088d4d9000084818658a80802e405d140003a081b3d9000294802a1c3f08001e8ccde400300802b3d0012fc802c01ef74003a06c5d000d808343bd000060810e55aafc02481c44440042c80830001008021a102b830803808155c30006e0801c080384b045e2880502cfba8002e080747b0006b4805a03f91800180a2018002031fd08000a08001a5080021d057685002a080003d0413a08026,
  0x4c69b4000409921c00964923d8003e14ad3c001274dfb800a602703c001e023220005a53f43c005407c73400240800737050d6c80682e40a400e40800dd5011fbc8036080096b008768803a08002dd4815cc800c0800095080026901f5b50042080548f00052880965198340014080550d007bd4805a027ce0000a080766f0191f4802c02ccec001008001b7080046300cbad00140804eaf0005b480900800a131aa28c8046080002510a7008036080005308005e706eb5d032409fb7c01680802b3f0068ac840254b1a8003e08005fbc2f81c80120f51f8002e0ad90400069a78b0005c142fe8008e080006707f86c804a01ee7800180803b890289b880b408014a10404f0807e080026b854854801e085e98004268b36400403a00bc003c165984007403e14c006a080001108000891e7801003208011a500b02c8040089cc970000fc80424ede780374,
  0x80074f002280808008005a72e408080480801e1710669080720817233000224801003552c00120800d03180a9880bc2e6c10039a0803daf001d3480207aadac005e1f1460002a08002cfdabc2c80300806f830009cc80187bd22400120800b5d056388806c51f9c0001e09f78c007a080010703877082520ba854000424cd440032080158f002600808408087c500075880400815349000648817c0847051000080802e28394400bc69cbe4000408003590065c4801a0800b033b2010809c080091d00f0e8806a02ccf400c88dc7dc002a0807ba9018980804c080fd7b0002e880140bccc0000a036ad4009c08017e901f26c800e08002c505a77880f008006df00cb088004020070003e1980140004080227f00cdec80541b576c000c080022d0dcaf480a8080715901689c806e08000c507400081aa02a5ec01c64812600344ca502800d21c6234003c,
  0x97a518002a3a80dc003a08027530a6b30801e0afe9c0008080050923564c80360802593069db880c608297d100008c808208003ad09ffd8829c0dc25001c2248fe40360080135d2bdaec804c0800d0137de8c80540804e670014c4801e08009430bacf08024035718001a08000bf03284c8004088215700006c800c13c20c003e080457d0014d880280808acb00f318809808012472edbb8800a07983c0078080013702496c80447120ac008a080f38f000208801c512760001808004c110d7f0802011755000640ce1480018080007f06e5f8801e08046d500399c80ec0c5b040276080772d009db881aa0dc29402520838e9d0002c0802403aa98001602e5e4006606c600001407f028001c021ae00056b610dc00ba17d88000460804a6b010254809c04716c00300801f97004bfc801809c60c002a034398004270c25400ea,
  0x1810ec005a080003d05fe8080540800c73278898803e080019101c304800c12367c010008003c7019644801a080078b00b0b0821608473c020a080266f0230508040080438d0007b0801a080052901c4bc801c08020e7001434807e08132670018a882ee033ccc012801ec94001e080034700c080801e033e8c005e068d780060c2107800123bd92400500802c41000cf480820800f4d080a00800208003fd1c523c8028081189d001554802c0328e40036080010d05f8d88082082e3b100017480cc09f6c4b00000c803016c3bc002c03abf4031e09e3a8007e37516c02dc0874bbb000064809a0943b7300003080060800293249f3c802604b8a800100800515291078803c08001915d7f8080cc0268f801b0080160f02abe8804e080189d000c5480240843cb700017480060aa988004e080035900aca4802a0815d2b000bb880200800493005f68804208015370022cc802a0807e2b000370803c,
  0x7416b4000c147ef4003608012bf09e478800e08003f593caac80520800035080013706880900146a5680007c08002e325228880f6080703300452480e0080c1db00344c8090085c5a50000c482a408021410076bc801a0800679009ec0809008023a7005b60800abac7ec00cc0841f1100006c80a40391e4030abb2c18000c1a6700001a23695c008e08001910dd31080680877e490000208088080044f015bd08096080052f33d61480300807b2b004e3c80f023c5ec001808001b1cdb3cc801a0800655015800802a0801837028a14816209f6df900000881c8080006d3306f8804067e8b80018080045d007818805012d6e8002e08eac4002608d0e73000020809c080269b000f38811e710f64012c0cadac004a080092b0a330081b003eda000c61c11d400640805363005484802c080006b18862c808814c2a4002a080007f09de9080120802ec1005cc4805602b540002230d2e40024,
  0x142338022aceab2c004e08000b308003d708ea09001c0816bcd000210808408003713d5f1881020802c0f0024b4804a07cb70001c391368006e10aedc01360800d4f0f9c90810e0803aeb02e1948002080d6610001308078035360016008012c13623a080ec0800617116f9880183a82d8005a08055070003a4805e0800841001fc8807e08003cb078aec8030080127111af54807e0800137016ef0800c08006d30084a880c84ea1d80058080c0ef0007c8804a082fa830009f4803a0ab8100050046a5000900800a6f004eb080640537480062474ca4003408002d7035b5c877a90ece8001801a6e80008bec508004608000112bbd44801e0804a890003c0800c0b2758001a0802e85009adc800401c77c000c0816a51001d348014092c167000034803c08099cb004d0c80b20802f45017a9080266bb0fc005226f460000208006ad02824c803a080819b002448803e38680c0040,
  0x4ab45c004c06543c000830ea1400481e701c02b608009fd02a5e8800e31882c004c55e84c00b401fe840144080230900c4ec83ea080364f005be08108081c513000090800603ce4c00140800653008aac802a080a7e300054880123b1a6400227646a00026082436b000224803a08001cd3caaa0802a081be870001ec801e900990001a08017f300493c801e06eea0005e080251300309c807408020ab0086fc80609b34d40078080303b038954802208059890005b8815e0800985035bdc811a08789801b008021490041f883540800823001e1080e23af2b40002084f34b0000e88082090d70d0000248006d0b25800205537780046082c76b0007bc80125c6838001e1450440024094c2c004e668958001e181a04006c379704000808004cd0d682c80463e407800420803fdd01ab2c801a08000e5031c4080f00801085019d208094,
  0x2346c002c62072c00160800295371fb8800208000fb0647ec80d005759401c20800185096f00804a8905dc00402ca5340614080107b00d484809c0801d3f002314800c08004ff00b344801c0813735000834802a08006b9216e28800c1d2dd000080801feb000a408016080534100063c805608008694c4348805e0801bd10354848030080658f000804805c0803821009f048060c3305c001c080025f05a69c804a081a4790002d8802e08023b100762c801808290230000fc803e0ca8800030400ee0006401ff38006e34bd1c01504a1fa4007c0801421007a0486e00f49e400340271ec001a0800c9101b238803008002dd28c498800401bde00032046a7400343b7d44001856fc94004208001a51bc4e0801a0810e890011e480160810a6f001740800c08024df0132a8803001ff9800020803f3b035eac8114080107300350c8034152ae40024031c740038,
  0x801e950f22188438033aa800d82cae48021a0c0354000e0800269007cb8807006a788000e81b2f4001e0800089020b408004092e617000018801e0800f2900402c802a21bc8800380197a8002808000bf08000d30371b9002c8ecf3000fa0816abf00015c8014080144d012484802ea9ff38007a184c2401ba080085d12c390801808000f10800233022c810018080006788569080069e907c0078080059f00701483da0dae600010080d82500078084884a4890003c0857f910000c8800a41ff64001e3a0188001408009ad006b808004080009d01ab388056080289702a044809002633c00040800b6f00230480242897c4001808003a9011154802a080cea500106880120e75340002023e10000a105234002a08f5c150000188012021624007a06acf000c4285018000e0574340016088137700006080260800185080024b01691d002aa1e040000a,
  0x8000efb81ce880660abf54002a028e48003c2bb360001408029a7064e68801c0800f7f0201c0801848f330002608001df00b774801e13433800c40f918000327402cc001008009350be4ac81620804b6500235881a401a9d000b008022b70044f0825808007db5e68a080ba08065f30099ac801cbe7eec00480276b4005409855c002c08003a100695c807c080026903d49480120b7408009604d454013879aa8401161ef640014e08030670104c480620807115001660802a080c85300118c80125ec9d8008208008830130a480320dac80010c1b4d880054080021d0096c0821c080039701b318819a0801a51002eac80ae0806bbd004798802a09fb53900001480304268a400be08156830008b8809669d43400ea086f079000138814023d69800280807a650002e8800c2d1560003008005fb9b868080560804f3f0011148052080035f08c73080a4,
  0x91c40400961b82f800082e49f800b40b93b000a608185ff00024c802ca535a4052008a292900003c8048024a5c001258c758004e08021590e844c80061eb0d0005688750c00900800a6108b97c800a08c1373000030803808000b3022880802a0801ae3003b5c8012862748009a0a70ee900000c82f60805df1000728804808130cf0017d880040817357000510802a080020b1725b48030092ebb50000248006080004f1280108012080015105d3b480241fcd1c006e0246e8004c091bf0002408003f1025a58802a080d91b000264800c080010f12a86c80722fa7c80056081a1d1000b0c8042080671f0179088064984ae00020080033502d9a08052080307100d4f480561a9ff003220800d3d84ede4811008303df0009dc8046080061f09612083b608021e900b564818c0803cf701942480540810ba9001244802e080024100bec8800e0801d390059a48006080011508004a900f7d10018149d400004,
  0x8061ff017658802483c5200008040ed0002e029364001802d66c0018081dca500009c8078315f6c00e40570e4010208662bd0001c881e689cae400260805ffb007cc080fa0800b2d1cd634802a080152500d5d8801e11021400aa1299f8003c08017cb231850807c55c8d800c808074e7000518803608246f7000254809408006fd08378482de08002c50089d8805e6be53c00500293fc001e0800065027680801e0ed334008e6387d8007a0877db900019c81d40ff0dc0256080634f0007e080180800e2f3d8e108020080393d0602b0802e1ba29c00a81b31ec002408032ad000dec804a0af903f00000880e20c546c00a41d0fcc001e0805d17016d2080360c0704008a10000c53eb2a0800425ad18004e08007bb15222c8002080047f00f5188006286e14001808145430014e4800608104a100523080341dd258002412b5800066,
  0x8021130496ac80a2020a80014a080811901311480e40801af308ed54800c080026500b0a4805e08b7263000030802c062248007c080619300060080428f0b5c002a082d061000078802a08003f594f884800608160730001c880aa53a6a4005e080015d072bb8805c080011b00e200804008002e70d998080780b8cb00006080046300a0a480e66e6bb80316080226300090c81a06a627403a0080020b3832ec8020080026b6013b4800c0801d9507a7a4801008526af00005480140800a9f07ca5c805e07623000d2080dcd300054c8012384618008a080520901221c800c081b025000c6c800c1b4ac40014056ce4000a08002c50800373012f79000202836c006c08019cf0022048028b486f400a8089090b00003c81340d37e4009c02b90c0018080e6cb000ac482701968ac00843aad64007e200000538c01881d408019490052908082083775700033c803e080069d00ff508022c310d400d2,
  0x85b4d1000188800c08004b1013d8080220b3a6c00381fb8b4002a080247f0efac8802808010c1094b18806008056f3025db8810e080371b000a74802c08146030001b4800a02fa600026080100f3db634805a01f360001808044fb03edd0801008136c70000f084620804091000b1c8032037058001008009c75aac388042088a64023a08061c9003f90800803154000121c7adc001c0862a3500002480927bfdc00030041f20005801f3b0004e080006508004cd028ca5001e807858000208285c0030080c97d0007dc801e080004708000e30913b90004085a0610000308002080038b00ff7c8018083825d0002148054080164501392480fa08001eb0d8d2080b008000e906250080f61f028c018a08003d1051c0082640800dd305be78808010f9e8000a01b714003e080115f0012e8801e080186719bc5c80220801021001d58803c08012b51685d08044033008002e0808a850001d4807402eebc0090,
  0x800df3081a1480381ada1c0004080808f001ca48002dae9e80018056408000c080059521dae080301018c0000c080259705e768800c100058100e8908060087a7c500007081080806011000bc08012080307d003034802a0801ddb0409a882f4c3dbe002b80800a973066d083d208cd140024080de4100483480842e336c001c04959c0002080005307e2c0801e080015122351c802a08af63300007080060802285000c3480040365040012080006b15da888018d3648800b0080655700fde88016080132d0013a4802ac4e67800720a4694002a08009d902e5908030033510000c08004090a3bd8800c0808ad1001620800208086210006bc80c4121d94000c0804db301a8a480120800095080014b0305e9006c045480000c12e14800a40fb1a004381714d001900800527003c908006080013d0a18ec80780800a7b0886bc803c030f0c0054080025711cd2480780827f2500060c8176,
  0xcbbb2c05280801c8d042a8480a8c23d7c007008c0637000054804208125650011d0801e0800f29006b9480020804ab1001490801211731c00b2080008b08003f5043cc9032c081259f003f70803c1861b8004e051d840006080006d02a37080304b09d000160856d4003621fd08000c080018d00b7c0802c08005fb07dfd8805e136224002401d67c003c03639c002408005170047f4801e0800c7305c9b8800e080024b00a984801c07c5cc00060800b1101c5a88038080187d03b648814e098c9400140af3c40036080151700d858808e08067910056dc8366080083f006780848c0800199039e588024080545f01bba0807e082a6730001a4808c08007cf253ec48030471ba40046080388f000a20803e08002950140148036131428000404b390000203184400120b9458001885c928001c2f292000448da358003c08e668d00002080160801a351659548048,
  0x7bee001ea7e59f40008080c2a7000f8c81860802c2305c3f0832e04a4b400080800e5d00164c808a1f1e90000a0801d7104effc80180804ed10029c4802c080009d30895c802a080019108002870358410016080624b003edc805c035894001c0aa40bb00000c804e15088800629b1d94001e0800277080046300708900100ebf38000808001e7008b28801c080000d501720802a1a4864000601e2400054425a4800b40812341000270840e08001df0a968c8026080076d0393e8804608003e5c02c1c818601995000060800af1001fec801408a0ec0030081e079000094807e080452b000a6080de63fa4c0046447bb8034869c19800840800b6f0045c08012080161b003354802008fd47d00001c801c52344c000c08000350c9f248056087908d0000e08028080026b12a3b0800e087c6f900014c800c080074f094eac804e1f834000487790f0000408002a122eca8803e0800f7f00175c80cc,
  0xd0b0d404060498a8000e658c94000a080002f0a80d8801408004938b9c608024080476f006c28804c06810001380801733013e30800808000290a9880800a08010f10209f480087e47ec0016080cc2b000870802a080021d00c21c8032078278004c01f1a0001466bb4800be3b4edc005c07e43c00401164fc017c23236c00f6080e2ff003520804e04cb640016181668002a08004e100c324801e080049d06019880420800737079134842e1b0cb802f408021c702470080040800eb9001db8803c032b8000b6081dd1300085c802a2ac8c000240800359004318802a3280fc00fa08018b9000a5080320e275c003401ba8c000802176400b803948c000e1140280052080659300227480d202aa80002a021c6c00263e58a0000a12f80400543c023400147b1a4400ee3596a00140,
  0xaec30007e079b84001e068298009c08039b30099c080321f0f04003438bac40002093a1bb0000108006081b08b0006a4800c33d0cc002e0806dcd00aa10805a0804031000cfc80cc627da400f80800d0100d4e4807208022030fe89081140848a75000118800a0804c01000384801808001b100f8048012082899f0000c08042080113901fe54800c0ca65c006c08723d700005480021d972802c8081fe530000a8801e080010f022d04804e08000957da5a0810208004bd0aa28c817608005fb020090819608099cd00114c80d2101ca000140800d21002ac8804c653160001e0270fc0032094b40004c080060d040e48800e0801eef005a7c8036087f54f000020802a083f18500026c802a0800a21006118802a036554004e080ad3f000638801c146a90003e040c9c00580807f6300083480123a42800014335a08001e0802327000e848048235064006408007c900335482c0,
  0x89d6c004e0800761002070801408013eb018328803a2e55f4001e0811f6f0003488050080067942d628800a0a350c00980814ed5001cdc806c080069d00d91c805a08009c79f233884ae237834002c08011c301e9dc80160a59a8002c06191000042d2b68009e7f0db4005a0800a1f00f988802a05b1fc004c080045d00fa2c80243029dc003608098b10043c88042092e8f100000c808c08010212a4604800402309400421f6f50022e3a667400b4c0bbbc00080813b6b0001f4801202b298009608007c9136c3480180949fc0034080028d061fec81680804d9b00054c80e408003350347f4806ec24e00002a08e005900001c80221f717800500800bc3106e3880240821455000080809a7dd38400a4084a9c0372cb972002c40801ac9000ce880600808e15001498804028be58000c085a4000800c5b40001610d0040072,
  0x814e13000798804e080092501746c800c3e784c00f64b4c38007e08032b3003cfc805a0800e21129078806e10001d31b157c811e0801bef007ad0802a0800115035b14801e0814507001f2080380800c07018110802a0804d6b003c14805e080ede50002a0804a080a4ef0007b483cc0800a3107a2c4803a0829a3d0000c080600803833000480802c0800aab003e7881a80801f750761b881d60808f15000b5c8010080154314f39480020a55c8002808699c1000078806e095984003008015170032fc800a982008005a03273c003808005db0eef04800a3c1a70004a08291a100005c801e080296f00f020800c0800f0d094a48803024309800104c13e8005a080214f000dbc807201aa3000420800e173697a48128081604b000d8482c808011471386e481a6080017b82cd8080940801c4f00526881c40227f00078618ca00024080077300255880280805897016968806c080026503a650808614b97c005a02ae300052,
  0x8005cb00647c803a0f0b40007aac156c019608c522700006080aa25561c0114c0a354035208005b311eb00805a08060cd017784801a082ae3900011880468668d4001e7a5350006e08001e705279c800408010f3021bdc801e9efaf000064075a4009e0388e8002e02588400328c7ce80064087b76d000060808a28734c0030080010f0c885c803c080511102a33c80e091ab9c00e40800a9300e134804c86dc3c002a080013d040b00805a0813a570000b4801e0800607341d90801e080ca4b00030c805008003f10ac9cc81ce08145e70013a882a00a6716100000881f2447ae4005808017b900936c802a0803983008b50801ec101f40014159e14000a080082100ea48806e06c824001204a1c8001c0d0140003208021b301bc0480220f70c8009c08002ef0973e0805408196550003d88006080692f006b04807e080079fcaf11080080800125878aa08064,
  0x92b2d40028080086967161c802005cdac005a0801327003730801e085eb0d00004c800608084cd002378802808008c3208398801e080acd90039e48002080293f09da988006118f0c000408002d700a9448026089b33f0000288004617f70001a0803c1f00e524807208072c70165b8805408022bd001850801808123dd00148080841753280300204cb800c403213001221f359400520800d21004a88809e03a1cc001805eb9400820802807000f18806c5e1dc0002008009e3006580800a080a175000324802a08000ef64fe78801201a064001a0800517023ec0803c0800e27003038800c080059900b9f0802246ab7400a817e5fc034e0802f7d01920081aa03918c000e0801efd004d5080280800089211d408018080397d0006f0801418eb18005a02cdc4000ac0d56000e40800083080013718a30900a40813aad0002f080420800e2119229c81443d2e540060a02ddc0048,
  0xf038403ba0ec3d0018e653714024c08000e308005d1030bed00785cf92c004e083f1df0005b0805202808c00d4454c8400604be78c005208008f9027420800208032cb001664800c4c7c84005e284e680018129ca8000c0805c5100054080b401ab68008a0800bb7002bec802408080ad006ccc8002081fc270000c8808a13450400be0801b4119306881f808035dd0010f8816a18c77c0270080970f0006ec80de08085870015b8805408dc673000020806a080230900201c800801e7340078039064006a0800a490020b880120a5d62f00000c80f20eb210001e08011d7000e3c80240b3d9400040801d0900357c806c080025f099c0c80060800d2d0234c080601db200002c8880c80024031de000041f1f88002a084e9610001a48044b3b69400fa19612801aa14a53402e22ceb90004e635a2402ee3262980002,
  0x189e68005808001070660a8804e08004cd07c4f4800e0803e05000ef082765b3334004606ef8800306da538005440a73000060800493a12b2480c00804bf700ed0c8084048cb40060080222b04b47480781fe744000c080ba07001a1c80080805c1d0018748018080458f00046c80900806d25001564803c575b24000c81fd1c001c080894d0009cc804a080621700062880dc0803ebf0006c0828808000bf08003a905811104a40800287009f78807a0806f61012ebc801e02ba48000408011ef0261908044038b2800063c4b34000c2cdddc001802dcec001e46a428001e0cda2c001e0800e3512a1e0800a0869a610000cc80c201d1b8000c08003a10fc0d0801208072d900185c803608000653296e0801c080001708000d3356269002c08000f10105b0800a08184130001ec804e080006130b9a080de08070ed000f9c80800c4152d0000048034147f2400080ae1940046023760004e,
  0x8006df0a5b408036095d8a900000c85e2080103d017070802a0940e3900000c802a9b96b8001a081fd21000244802a6250a001840800f470430f8806c0803127003a80803821cfd0001e080b26900066480041b9fe4004802565c012e0585e0002e42df5c003608002c501438880ec0a6ac000040801e4f002b6880080801e3d01d4e8801817d45800180801d0900c1d8803c08067c101c990801808010bb056120802804ae50001a0301cc007208001a30099c8800c0801a11000e20801e4d6aa4009c0706fc0034029c04001408209cf00011c80de080142f0024a08258080123700c550801c1bd638002a332724002c07cd8c00480803bad0015f4804e0342a000b40800a3d0016b880221927d4008c08064430003dc801c08003c764f8fc80660eb728006206566c00907d557404a20800043060db08012080289f053ed4800608016071080008044,
  0x800e3b0706d48012085efa3000060803c57ce88004808005930c0558802a35d7ec001e0833899000918804208024dd002514808452b5ac008a084b38b000108814a080124700eebc81aa0803ec500ba0081e610000c101b2c4806e08000b50800347040e99003c0801e130344e0800c5d37a8001e05e25c005208000c7011ec880e0080cf4d0028e880960234bc002a08e6d3100002880d6080096b1c4f4c800607599000e601e5b4001204570000160800067080007118ecdd005c11f46400e808006d3022fd4801e0a1d90006c0800eed4b3ca88002198b14003a08000ef080010709a8c101a661b1e4010c022554034408002091d4a6c800c08014d50f4ed48036080f4db004270809c08011270165f880040806553002430808a089034000608019b1000f90801a267fec0006062890016c0800a1f0023e880261b81ec003c249214001036a5e4003898b51c0030080f8050000f480b2,
  0x833d390002d0801e080037300bcac802c25b26c04cc032844011650a7a800d6080074f116ae480fe080007f091970800a06330c00a20808d71004128805471619000e42e38480020084fb43000038802e080052709b6f4803e08010a3007910804c0f0be8000e023fbc003a08040a300f52880080b5b88001608002c50472d4800c1cc0bc000208001cd0aaf30806008002b300bdb0800a02dd5c00e6081dc8d0009108052cd26e4004e080006102b2f0803e0ba404700000480d20803d1f00a2b0822e0ab0f404389a4d7c004e0437c8008e11ab34004a0801b3b0083d88042189ebc002a08001c1011d40807008001af2dd32080060801591034d64801208007db019e3080920800d55228b2c804e13f4f0001c0432d8002a0800059048f9c80129fa740010e080008b08000f1031b3d006c7992fc001e0804b1300a2f0803c08e11ab000048800c080115f183a80801e,
  0x801b2f000a2c8264084521700003c804a088a300036080b915001994801e08007c9002798803422bb40003e0800b230d21fc801e2f3f48005a08011593cfb5c802409f23c003608010e7016520802e02136c000605dfa8000e0811e99000b5c802a086b99b000028801e08001b1036614801808009eb1a983c80422180680012080283d016ce480a2c140300048b22160000a0fceac01140831cd500045c805c080d1b10003ac8016030e4000b60635fc016e08024430006b882e6070f740012810498008c08012470070d08058085e4ff0000c0805c6b5198004813e9e8015008001df008ee8819e080009d7493bc80a808002dd0119a4800c08026830027bc802e08000c5016578800cd76f40002c0800b65009d1880540829b390004c08016320d0c001284ff9000ea3f0fe4002419df4c002a18000058dbd00800c08000ad49dc28806605d6cc0006,
  0x461a2000a0025c20004a0800859028e148064091c7400440c722c005208003cb04de38800213bc140018927dfc001608006f100ff78803c080007f388ec08030100001157a4a0c02a167b1400186be50c0024080004f08004550a6195002a0802f4d0027c0805a082150f000dbc80141e359c00100800c9d07d6c48006080098500496880600800bcf001ba88086521a4c01b408110690026ac813a026c3001c01820100152081663f001e1483c40800ce502fab4806056e08c00320801433006f40809a081ce8b000b9480320801609007e988004087b60d000060801a029e94001215b488006a0800d3d18a8b48024050ff4007802d4d400360801f4b031b30801a0808af50030bc80540804ed700103c802a0800ac11012608004027be80038048418003c080715f0007d080781e67c000460803ae1000bf480e0080326b0005fc80042039ac0240082a3bb0002dc8360,
  0x8001af0ba3d080420872d57000044801c04f41c00060800ac104e978800e05c2cc001608654ad000120803c08134c3003288806c1000011d1577080fc08005d50179e8804e164d6c011a4a73a800627c53c400660a7e1df0000088022082522f0001bc80020801c4b0052308052c2aa4400200a03640024d8e4c40012087fd21000020802834587000ce0800e090d19a480781bd8a403060966380192080f421002ecc81740800935003c7c8052080495500097880060830f8f0000b480480803b5f001fec8012080013d012b8880783969a8007808005030164b8808008005110e2cd880de08007370024f48028080026901b1d4802a2c4dc8007e8b8dbc00241041fc00560800a9f10259880342a3f30002a080017b00b94c80260800449007010802e080d1c300687c808611e61802ee22270401721ad2e8021808023bf000a4880e2a6b30c002607dd880024,
  0x80082704cba88390097fbf900001880b608000c507550c8060932ca4001e08114c1000320801808003350ce230808a080afd500036480340802d61008ff480087b3a3c008a0d27d0000c0803ba5002098804c1b2820009008001eb02790080660f093c0038080012508003fd0406dd013688a2980104159730001c080033b03823880781b58f800060801db302a7bc80aa1467c8001c14fdf001dc6b01b8004c083ce210000c080500800a49017ae08088080039719c17080fc080040f29884880ce080395b0009dc8060080b74700a4148022080480b01eb5880020648d4000404413c0018d72914003c1aaaec00380800c5b04a534824a08001d306dec080bc0805cd1003c88807808013af0ce678804208170530004cc8064081aef300057c80381ac764002202cce8001a70a38c005e233298000e8b1b1c030406ed84039c083c353000054800608013430016808008,
  0x802fa5001de08154c9b808003e01bc4c001608023b1003ff0801e08038d70090cc8008080492b000a3c800c08031f70004cc803a080143b1e0bb88026080b7910067dc806a0979b0f000018801e08000f108003b301bd7500300800e090e508c80f008002399a79ac8030080067908721c804e7aa660004a26f77400a821bc2c005a080768b0106a8800c08001cf053f90807e08005930109e480a02be63c0126453348016802782800aa052c7c013c141f0c01be7752700184080107b0437b88044038a400120a9ec800064080c2930026b880f2080021d02060c801c0801541005724802c0800fa700a2c4802406b8cc00100802d4d03dc448008a95584001c08001371774748020241d24008e10003e500d9c8803c08000c7363b4080bc0ade180012080328d000b2c80040ace0d300000c804208009a93c3b88809051afc8007808325a90000a8815c0800305006930808c02d0980148,
  0x804fdb001db080820809f530001a480660802197000c60803e1a4b3c000a05b8300018080080512df2081b0100000bbeed80802c08054710009f88094080006b08000b32a0c0100326b39fc006a7658e8002c08093d70058d0800c11ee88000608017f500c29c803a08003d7009918803e031114000401d9c4010420500400b208000d301cb7885a60f92ac004a08030cb000508800c080fa25000c708072570b14001e4a4df0001808016b500bda08006029d340022081b52f00105080140fe738001c126ab000120b238c001a2e34680030080f17b005be88016095719500002480080803167000c3480240632d40052180000d135e70814408003d104144880da035504003054fefc0066031aa8002a0800dff001984800408000650676bc803e083f8dd0005f0803408038e1001278800213bc2c0006a0a578001c081b6230011a08110080766901630085d0,
  0x800223032df4806c08000ad08002ef0319350034085b80500009c8038af440400164dd69000c60800097080036d079945003c0800b5700716480020822a2f0002088046545d6c004e0802da9000c00801e264ffc005408052ff0147cc808008011a7129634810e43a800028c0808b57000c78801208002bd00c51c802a01fa70001e101d9c000c080eacb005b44800608012cd024450805004d7b00036b50cf40036020708007008007550206e8853c080c12b0017c0801208037ab000a4c808e08000e50b040080081b7d50004815ed20000408015290019088032147eec00040801fb50215f4800c0800061170034801208036e3064bf0802a080247f10f19480020c80d8003c0800551086e60803c0811be10001888070078b58002c0804ffd0084508036080028708004a301b33500600805b4902780c83e205e1400008080051b29bc1080340800053045ac8800202bf04005e080055d04a9b88038033db80114,
  0x8d06001d6032984038801b54c0048245e8c0048062634000804991c001e0d2c58001e027c04005e08024670075c08042080c4bb00012c806608032a70226b080661e85a400900807baf000e94800208008cb494a8080040801543004e788080080006d083998801e1c2c4c0010080e2ff0059ac817c1a2ff40204849c04015c09597400a6078e28030e080015b06197c8226079d10001405a028001608016d901a3ac80060805f5d0107108006269cf4000808005a712e26480a2396f10001c08004d500c6d8800c08002bd01c1a08014116e7800104583280032080bff300166c800a08000bf0351608062080020b00e26c819e0800419462aa080a0080b50d00072081680b727003260810d930001dc80640d5a44000ecd60600060080c0190048a0801e5de054000c0803bc3019dfc805e08092d50097b0804e038f4c0014,
  0x6db48002a08000c702d48c803031aff400240801511015084800c08004cf25d1cc801205caf0006007b8100050080094d008b9080dc080b71d007cc880120800419003f54803e081309900027882a6080e69500056c80660842233000040803c08001e76f2ca88018081a7d10000b880640807c690054308006080002f57fc54804e08026c909bec8801a7fd5ac009a080055d017640801a080158300613c816c0337ec00e6083729700009882fe08033d3003e34805c052364005408051790008bc80220806e45002208801e1fac64003e0893f000ca0539f40042b91828000608151c006208d0085000088800c17b5d0000a08000d3013c44805a080a129000288806c0f2e50003c31c098000208009c7038fd480460800e09009eb880180802d4300f13880240800a39064b3080a4b20898000c0558700022080187f23646c80320801a7b04a5188010080016101fba881ee0802c9304b59c8046,
  0x8000a70712988042080176300105c8008282b240102080121d1ef370807015a230006608066400620802b3101ada0802e087a25d00014480729c44a000080803139000f5080d208038e1000a6481800800125020e24817a080011b02bd9880dc08000a7051fc08122080017500aafc8078080bbc9003d648006080263b0088008046022be4032c08022e100b39c808e23700000560800337d55a2c80160801ab10ca3c88018080080f0024a88014080a9bb0001f0804eae88540070080017500dd34803608039fb0496c8805416b240000c08022b70068b8800e0800e090372ac8294080187710e4dc804c0801777115efc80d81c27bc000c7fff8c001a0804f490007f0802208000df022e6c81f4080480b01cec4810208001d309182082b201ec1c002a1a66c8001c01e4b00018080033501380080060833ca3000654800c072ffc002a087a8c10000d8802408004630102c08026154ea4004c081564008a,
  0x800f0b019a8880e40245a0006608004bd080052f0031bd0006080011908001391bebf9002608046e503bdd4800c0800a490c542c800a4812f0009e0805fe301ced48016a5f5280030080044301576882f410000ad283fe082eec08cf4002608c4b47000038800a08332bd0001bc80240800bf543af7c800c08006bb0ab2ac80121f56600084080006703e418800c08028c101344080480801b051ea1d08090019e90000e7872a4001012f18c00023d027000120d0edc00fc51610c004001c2cc01b20692b0008496f1b800660804f2500ac0c8048080109d02bab480600d3324001201d7580046081f25b0002348024879dd400e62eef680042080060747e514851c49be54004c08013df000c84801e0800047063b5880c8774448002208033eb049164808408003559c7df4800e080037101a660800403d3980006081bbd50007ec801e13a4300012082fb1900006c8042,
  0x80243d002cc48018080005911cd5480900801ca3068d24800c128e8c000208034a5001ac880640800095080020909d38100440800ae5004678801605180400120ed64800d41d9e00000a6f4e0c003c0800133201e4c804808100f100015c804a0809953000530800408009230487988038100006709cdb8800404d1f00006082d62f0002dc803208004fd0aba6080a60312e4015e080878f00044881f21623dc01fe0800151064f4884d40b5610000679d804001208064c900056080282effb0001e06816c0024206fc4003c0832aa100005480180800da30032ac802068056c00762dfa9800600808fef0066d8801e01e864000c146f0400260800107015c0880224ac904000c01dd0c00600809947001824803608281d500015080ce160d3c000a8d95a0004e0801c2d110bbc803c08024a1009e1c800c0807e730012fc80180819f330015b480c2386680004c,
  0x8145df00035481fe354510001a065104002494c06400180806221010e7c803c198884000a0803121002808800e57b11c004608010af12a0508038080001d0d7b00800a01cac400240439a4001808003fd025f5c804abd5fe0005a160f04001e2c5ff00126040cac003c0800035080018533c20d03a0080037700740480140800529006a7c80520801f99007e60810e01c86c001208001f308003f50088e1001e08001390f657c80322213c000ae0800ab5096c8c80600803fe9004ed48118029d9c01f41bdce4005e080e7910007b08086082735b00082c8040080163900237c8006080024100ec88803e06d3e4001c051bf40032080035b02956080242810480036728b3c000408023090008dc803001cee4006c131e5c0036080010f5e7ac08006081422500258c803e01a1080108082cfb1000608801801cfb8007808008cb1a3fc883cc074ef0029e,
  0x8082b1000d94800a049de801b2080148d0157c481fe0803f7d000d2881ae080089b11b79480086d6c1c000a0808ff9002b98800802969800060420ec002408013f3033824805a080023b080059500aa51006c0802467007538810e080b173005b6c80523e37a800e0081123f000128805e25d73c00ba08001f70285d88102080541900132c804e08000292b9698826a0808e79000954831a0803e3300b620801c0ec298001e0818b9f001c5c805c08040b10039d4801c0804c57002634804a0801d99008588805408022ed005c00800c0865b3d00011880120802f7d00bad4801808044f90072f480fab2122000060b4ffc002a24fcc00032bf1d64008a08004cf10aa8880c06fae28004e080e2f3002974809a921d98002a08032f9002664803801a6bc0148099c0cf00000c800c08000674c5e6480a20800191028d58801a0802ec1000734804871c8ac00360800b4703050880ee0841d0500027c8260c5a1340058,
  0x8007ed004314811608001b10800259093cb1000a08003b900c594806c039984008ca17964000408001c90800355014e8d0014b96474001e0801237005980801608f9ac004a080c4010043c080242677180012074e6c0060080018500c28480720801c4f00f65081420424d4027c0199ec031a401b0000121069fc0132514768003608083a7002474801e080394d00c190805207f17c007408001a30100548016080096b0148c880380802a8305a0e8809a04dc94001233aef000a20801e1700cc84803c06639c003c0800f4301fb0c809e3a4da00012080bf5d00047c805e0de00000140800a57012118806008004c100aec88028311958005a08033cb01d2bc802a080014b03da40808008139690002c080046a2af8003c08000b5079140807e08006790261548090080015b080059500fbdd005a0813531001830806c1016e8012008001190f04f8832a1983e40006080c58000e,
  0x8097cd0106d0801808002e3006c8080a008011c30057c080d804fa10009e9ff3d4033a0800355c4236080f60807939009984804ab600e0000a0861cc005012d5d4001808008bf001a8c802a195988000402eaa00044080024b0800329021069001e01cf3c000a0800b6f00c678806e09e45c000602ca2000160804a5d012c3c80205a3f0400700802cdb0014f4802c71e2d40016080090500be50800e080037300bbcc803a0800427008400802608018550143d480f408b01401680889303000054800608436130000f081e08d47d0000e08042c50008cc85a608371d7000578800a080260500065480b608015b52abbb8804220d81400220801e95001c80803859eeb0003634ae1c0034080552700a5e48014080183b00092c805808020510414cc80ec0806aa3007ad480100b9274000808696c000a1088e8005c9a79300004085877b0000d880143185200022,
  0x80244d0297fc80da08013f9000f08803c08014cb04df60801801cd500058c993c00002080a9130014d4803408000a3163aac80540801cb700f5c4803c356f040002080582d00073080ac1249c800140808425001690800c0800647080078d002e2900ba0804dc90039bc80ccc6eb1c0060080f7730001cc8246133cc001babdb6340158080233503e4ac800a08000a708003c7024c19006602718c00a80800aed02124c800e080373f00ac90804c19b078003804d948004c080016f0bdc90804e080ae2b00417c801e08038ff000f1880066a0d1c003601bf6000ec0800dbd0040e8801202d9d4006a02b3b0001e08000b302ed04810a0d01c00004080023914f538800604f89c0036567cc000720800c91087414800201ba88003c4445e0001c087f3d5000048804e4a6d84000806d6e4000a089596f000018801a05046400420800053080046303eb71001676b86403aa,
  0x8006fb0982b0800e10f9cc00104cda9c002c01e76400240800b031017748076277188002c03bed002820800f0d33dd8480a8c87b2c000a0852d800060e520c00960f1470002a42cf0c004408091f900274480700801d4b000b7c80c61c555800500801b910f0da8803c109c70000408008510095b88060044a1800729cf2f4015c1b7e8402640e39dc01282b6b940042081cdcb0002908024080150b0b2f4880465dcec4000e0802c17009c2080ee080049d008a548092088fa9100002081c64cb384008008008e900607c802a0803ea10068c0801c0826941000528800e08143950001ac807806bfcc005e0800d038cc0408068080031341d01080a60803b2d012ce480a40807c07000fec8016080109d041f70801e0384e4001a01e8c000b409757a100002880b8913ab80198080107302dc48830c08018d1199b608002080277f0011a48268,
  0x802141010d2c80540809aff0009f481d2080038f0068e8811008004c1736d38801c3b5e9001800238b0001a052ed400520220380008050248000c083639d000050803018cf5000240800d79005c98804616efe40008082ba4100010c8094080d48d0005dc806c2af00c041408007610033b480080f56cc000c0fd8dc001e083c3a10002c0801c0823513000078803e01b7fc0006248980002a0805c2f006194800a641838014a0800e7d01f5cc812c0800e0930fa5c8044080109d001514803c9c18ec00ca0800685003048803c0800dd30010e080a20800a85001c4480f6080047f004b30808c0800fd91fa738802a080107300193c802808009230057e480c8c806a4001e080dbeb0005c8801608084f100045c8014080377500389c801c080023b0102fc82000802ecd03c124848a3c9558004a090d9e100001c800c159e74008a08027d109aa788004063c00009e080014b08001f30a1825000a,
  0xf931000060826599000fc480240e1754001c11fa3c0074080e36300013c801603e2b0000205d4540114ce2924003605625800280800905001f0880980805e2d005738809a0fcf3c005422df0401700801613035f8481066bab1000120808ad1007134806208034010017d88034080052fdc1040807808002dda717508008419cc00066080009508000e519364d0154081d72f00021c83c2137ff8006c026cf0002a082b67f0008b4803a036c180002d4219c0016083561b000138803808126f70001b8808e0200ac005604d8c0005ac02c9c01302a3ad4002a161808002c0800ad952b800806408007eb1e06788036080169f0729cc80e6a38d0001ea6bf9dc00f63b5a40000e7c59f40034a83e04003c08013d5008e7480140ac6cc006401cd94006207b950008e0239f4006208047fb0026f0807e,
  0x339c8007c080082901e660819808444890003f0801e04407c05ba62e340001008002952eaa60800e04e20c007e082b307000188803c0553f0000a080eb85000984802c1c250c0004c405b4000c653bec00380832b39000244808443c3fc006608002770297408022080038b04d514803208001b10413a880640691b0002a080429101f4dc802c0800f17000f7c801e0b41780028080229100928880140802b6900d670805e2e60a4000e028e58007e08044650068bc803606caf001980800f310e7b8080788885b001020801e1300a7ec806a0800b2903085880c608002dd01a154804e04c1d000120800241738d748050091fe4001608517990001e080cc080430f000678800e4a55a4000408002e308003b900ad65000208204d900016080545d062800160800a21058b9c800e08759000f622685c00461aecf8015c080061101a34084f20800175023c7c8026,
  0x80335b0421b88024080001f1024d081d8080110514bec0804e08001c90a28648002a68f2000240814b0f0003688016d4f634005a08047c3047a18805cc640c0001c0342d800020e4cc400160ae9a800500800c617510a8802e082fb0f0004ec802c080316103344c8060080024b01007c80a802afdc007208000f101067086001b4a300016080026500c8648026021238000a062eec002a0b379000122ac774009c3c0e0400083ce77400580818c9d0000b4802a080034700ef40809e08006f1009074800c582994008e090ee4b00003080500810a4b003b30800424a968003e08008a5015644808e2b8870000c2ba83800063a4f1c002c046e5c0088088c8df00012c801e0413e80002081d4a3000be48052080100301ede0807261311c00c0080221b003d2c800e0801087001a208018136c90007202ad0400300801f7b0009ec814a,
  0x5c00e401307ad234002c08a0dd10000a4801608000530ec220802a08008f51fa6ac8074089b9c001608002d70057a8800801dfa8004808009050301d880fa08098dd00459c814480ebb4003208043cf001f48800a0800ceb0099cc800898657c00dc2fde7c0056070970003c080078b06509883b202172c000e0802a01000968805e0d2b9400140812be30002cc800a0802e6f00c90080200804d9b017440806c01a768001008011d74a7378813208b7d7f000024823062a6dc005408001070d2734807c094a95500000c80925bbd4000820edc0c0054182c04000608001a3050e08802a5a5fdc000e05af9800069f2b6c001801db04003008ca04500003480660802dd30190d080720815869000a9481ba080db67000168824c0df44002340800a818ca79880505ee9b800340389d0001a0ac6fc0028080189d0044348044cd31cc0006,
  0xfefe80114080078b0092d080242b7208005084f23800040a63e000320801af3003bcc804e6ea8e0004c080008908a1c880e03c4b58000c080010123c330804688659c00140f6c74001008018a7014424801e35bce00026120b840018b68fac006a080760f007b3081562af15c022a01cfd002ca075d1c015692e690007c0581b800182723e800060800e6b002304805aba6e280014054a40007e0800949023dd4800433180c00540800dff06cb6480482117f40002037e800010083cb930001208020cec3e0003a080130701392c8092080c9df002e5881720801a5100144c8030a1163c00020804b25007640803027f860010608002cf04e6b4818e08007db0035d880100a7e080038085aaf7000038809a0801e8f00621c803c0820e2b00090c800e0800be10094608084713b88002417e0d00366,
  0x803d33003d9880385ca05800b40801e950025d08040230f70001808009230025208050065980004208099fb0077e4801e080019103af40800638fe64003c09df6c0030143adc011a051518001608004d523958c80e60828def00065080760637a401ec08005573f8304803e29e0300382cc3f5400140844b0900003480244f6dec00420896d490000b880280534d8008a0800053080018d04bded000808034a5080bc4800a082354f0000f08078499800002c5fc9c8018a107184002008000d332c3b4802a080008bd18400805a0c96def000004803a0801525001ab880b60801ad5004f3c802e1f36b0002caa03f800f608066e3008dbc804c08001fd00d824805a08004c1080069d005581000e08085d300302c804c0d22c401ac0800685037bac801e080fd0d0014d8807008089270010f88056082ffd100008c81ae0803f7d0130b0821e080125f046e6480d008052730034bc8086cfd14800b8,
  0x49c90002a08000e5540a4c803008019b504141c805208014b1007698808a08020a116baa48020080210d00599c804009e4c8d00000c80aa080074b00395080366579f40084042acc0064026bec0078080335b000b7c81920694800032457aec018456133c00480ab654000846c814003c8dd5c400b203d36801dc4003a002263cffcc009c080f257000b048026026530005a26ba44002412d684019678ccd800c816983800120800359004804800611f6680108080632f009d888004080051710449080060808bfd0052ec80200803983017d7c80640800d4f0031ec80140800bcf00b57c8108042a1c001c08132ad00390c809e0801c190958d0805808005290101a080a208018df00297c85840817c5d00056c811a080007f039220806a0800c7705373c8072080405d000498803808004193dcd18804601f7ac006603d3e000960323940066,
  0x84a8e1000198800e080a561000764809415f93c000e03da78001808088210003388028080092b0aae9881b01ac778014a080010101bb348032080ae710032508048082ce870007a081de9f197404220805d19001120801e13d824000c0800409049ad480480800a570091248028167e74000206aca8001e0859340042091b5e9000028803c086c71b00019080168852c400260800e5d001798803c08053fb0247c08048092df4b00001080841117d800d2080652f001a9c8010080020b080060d00b7fd00080800355050eac8004080f8b7000dec806008047e100336c80200211240016080011b02e6e0802008007552931e0817a082791f00009480940800b8d0303cc808a08034af003690809008022db002b5080de0b54c4000e08029750013a88064071c70002c0803209006cc8857a08001df080049d014665000808107db000784804e08000fb08002e70b321900580862437000228805c080be250023f081060800409031dac80061cec180014,
  0x80163d0360e8801008003a10045d8805c087ec190000b0802808003fb012f6083500ebf00003408031a900853882240356b0013e1efcf40156a93d78001e08004c72c9c3c803416fadc007a0e3ed0015418a78800080412d8001c0804a2300b9a08066080605300044480120800455018ab08080080163300137080349a7838003c08001eb10347080080805003000c40801008001f70b6220808a01c1dc000208012af180598807c116550004a080dff10005fc80b40800509002d34803c080538f00974c819008027ef01d4e480560387b0000a080671300fcb4803c049d4c01500806697000e3481260838431000198839e2ab2ac00dc01bdec007405db9c001e20f4400018097b1000243c1b08006608000f11d4e5c800c083c05900004c807cd6d004001e081a5000662a39240096084a167000078804408e34a100001080160b2584004e,
  0x315cb400540bab3400141be23c00160365100008116ae0006413cfc8002401f41000680702400016080069d2af864803608000650268c880b408007cf00c840803c080017b086e68802c08003f50042b0803408006111eb568806204be0c004c082aec30000cc80140461b40046263b68005404971000320802c0900370c800c043f1c000408017330ebefc801212ba48005c048650000a112a9402900425cc00e40805527004f34836c029cec001206903800523a641c00061c59a800300813a3f0006a880d208004270081fc80486bb1c4004e0800313004b4880ec262fc000180800e27007310802a049a84004803a30c001c0821401000384805449c94400420be93801a6080015b08002f901f9350070080048b5b8cfc800608004e1030390805a19152c002a08015bb01fe4880060800137014e8c801a,
  0x5c468005408015cd001bb08046080008308000c1031fbd00240844fcb00021c804e081339100066080060801bc500ac14800822e9d4001c080f44b000e4c80080c1e1c5000004807808039010007b48036080083378b6208076086019d00003c839c0800119080019900ffe5011c6c92b4003c08007731ca1948016080124704db20803c3e1d68000e040b94001c08092830008c480960808c8000814c3c800180a0d08001e0e5a6c001c081b79f000d14803008015052380d4804808030b900243c800608207670003a8800c080f3d70009608086a60634004269bb300052080068300372c801e0800bb94e96f0806c08004271c7028806c080881f0096c080380283f000ae04ad6400240802f750008bc8198080024b00ac7c809c0803b3901c634806008021f502ea4484f223852001420fce4c0008080013901ad4c801c0800c95104d6c800c0229d4003c080109d271dac8048058d3400420800b150baf308042,
  0x15721c000a2f2d70003e080dea700010c806c0803e6304a06c800c175fb40004329f640020038504001608005c900e31080800890eb3000050800a031b3c006e0801511001cc08030067d60004608013c3000c0c805612ba680010083cd3700007880c808016f7000c5880d2224c8c00cc1dcb4c02164d489001ba09f72c011a7723c8012808037c9005a0880a012181800180803f3d0034988014020380001cc04338009e0802f5700103c801e0853653000130801e12fc44006a10000172837408012080116f0ef54480080804bad0033a4802208bba800e002f7e8001604527c0086825c70000612113c004002994c02d8081eea7000074804c0800cfb06b5d481c43b612c00ea08152003b208abf8900003c8030080034700ecac8036080f4030001b0802a023c64002c080401b005314802232f4000044,
  0x802f2904d22c803e278bb800720800c110028e48010080fa0d001a948054a0ff74004208039a700ea188024cc35d000fe0648dc065408051970189f4802408155fb00053c8048c73504001608003d7005448804e080005908002512af27d0066083e20001a0808747014654806408048cd039d14801808002f97089b48060033414003c08025930209f4810e1078e00050080181d212c80801e08122390009c4801c0234fc001e080b8bd000cf0800e09189bd00003480120803775001f90804008030a901b810804e040e5400207fdb4c00286b205c001a0801a69053c5080b80800043080009d8e194100a4611c18006a0803cbf00420c805619e718000a6711b4020a07f77001680800755b3fe8082be056cc402d60dea08000206e4f400069f7dc80010831858007208014b10015fc8020086f8db000154802a0801d3900e570801c02ccb8002c0802e25002aa0813e,
  0x805fa101cd1081380a3f2000144bc96800b808001e7647da8800ed86b24008447c1c400540800c5b001624803cb9e8d4053a04d7d000be07f77c006e333fc8001cd32c00001408000c702bb88803609171f300001c80460460e0005408006f7007d5880427b4854000608008290029b8807253ed7c00c207e640024a0831ead0002f480360802231024b4080f2094c27b000014802802b944003008012d141b1dc80060ada60002c318298000c2c1eb0004804db6000120cf01c00cc037a24020e0800a21004f38801436b9600238181c500230080cc910052708006080006b0257fc80068064e80064080008309141080320f98bc003a08032a7000a08800e0800f0d0129c480d0080510d00819c809e080e6150009e0814458ee4800060f46e4006a6dcc08002408006a31c9530805a08016cf000c6c800c,
  0x800aa9048f18804a09aad4001c080008b01c9bc80029917c8011408002930093b08006ac41f400546b0564010608002b30cd7d082e2092e3ab0000248246080021d03d4a082461a79cc006208001150309d0801c080024108006ad006ac90072081a7470006e4803036e19c002008002e712c38c8048626864000608002650101a8808408004eb02edf0804e141e3c0054021074000a08021f101891880420898f3900003c8026080026908004e100ef990082080403f0004d48020092644000c0802e0d04723c802a08007d331ee78803608020e305e2948040080fd7b0003cc80b0a28fbc009001e5a406b808091f100024c80f208006a1c9d528800607df8c000429a12c003808196bb0002bc8054080010d08001371ac9b5000a080a3d50002b8807208000d32183f4800c58122c008c062624002a0804c010141508010080292308c6d080780b03a0000e16750c0046940fc800620fcd6400b2,
  0x38ab8402b8b56b1c00d26e1368003404f74002840800b7b001708825209debc0070080015d0c086480082c7c7c00100806e4500231c801208005ab0145e080240824ddf00013880481ec64800200801ef7000958813e02b82c000a7735f8004a080485b022564803a0800b9b01b390805c0800821002a6880063cf334000a682ba8003c080006708000fb1d1d21002a029a84001e01c17000260d96ac00344eaf8c007808021f500b28c80060800c830d00e080427851e4007808005ad0040a481e00e96040122080036d017488829401c180015a08006f70c90cc806206cd4800661cfe44003408055ed0002ac803008024dd005c94801808000610378e4804a110570004609f3fc001a0371b000d608000a70800481020c95000c01a52c000218320800240994a00004c9f228005654a5f4001608003290f2d00806c,
  0x81c3af0000b48014312cac0022086c68b0000488032938e7c000412af1400360803b1b000480809c13bf180048080043f2d98588012082aee3000084803c08026ad007ac48050876e6c002808006df18486c80320d535800160801b7f0041dc80b60800dbd007750806c037618014e08028670126fc805004349c015a08001f303a458831405aec000040800fb51282c8801208003fd154cbc801408000c50800223021e6d0012085f045000038800404b540005a083652f000084805c080137b00488c83940b8e84001e389190000c01b108002608003a10141a480d6080f835000660800e0800e3b2ce054804008000ef080011905badd000203d6400054080155f05ed3880220804c7f001c148030034e5400323ab790000c0c1fa8009c094040000c08003558c160880580800ce53516488150080f563004a28808008e89800161d943c00540803463004f5c803c05fea40068,
  0xd7a48005a1ece3400300802831002d5480620342100018080eea3000b60801e0803bf5006b548010080028103366c80780807b19000a14804a01de400042080163901787c8078080188f0034948018085c5430000bc809a32a73800cc0587d00012080003508002690f5c9500669aeae0000608028f70c789c8006080021d009528801e7c689c002456b38c001e72e868002602254403f4081785100189c80de04a988030e0808b0d0014d48006021d9000520805fd50113f480124f8fa800500800853166228800408000e9438c0080440dc1f8006a080189b1722b4809601db3800380b657d9000008804e0803a03033974800a0950d4b00001880ba044454007a08006a10045108084080074bbc538881200802a8b002b48801652ea5c002608001990243b08234080762d0003088540080205f004738801e08c7e8b00003480460855fd9000180801808018370064b0802635294c00a0,
  0x8016b500594880f00800e210053188054082dc79000b008010194d600068080975b0002b08040080d3eb0010508044087c879000028800a452e8c00e6178ec800580810a8011430f81004f2080d2bf0070448008080b5ab00864480220803a5b0008b8800c4ab800002c01a788001e0d883c0036537100002e04c32c001a021fd0003a0ebe3c0044081cb4300008c80706ff024011a024f6001da080415900285c801a7cb128001c08019a300264080380829ba900035080ba155564003a0800955004548803e080254300627480060249a00028080003d07689080441422b8007c062730003e13ebfc05dc01ce64001808002ab00bce4802e08002a1011310800608000df08000e91b15fd000e0800989003b7880060fb11c00e484143c00280800d2b00e37c80720b4720004421bc68006c05534000040c65b80048,
  0x3a41c00a80803fdd03a8b480a208015c100ae6080d4084856b0002d883480800a210030c8808408004430081a0802408000c102a968801c0800287314a60802abfce44002ad4c5680042080c4f1009a5c803e08009c7500528800a08000d3082c44805409d5840030080258d000774801e0800eb9006060802a08014e31399a4803854752c009408402e300005482a22095f0003c032c48003008002ef00c8c880700803f0d00079880080800e17001888805e080baa100480c807e08010e71d01f08012080c1db0026c4802036fe0c001208024cb00837880101d38380320050d2800f608103910000dc8078080d8bf00017c801c01a3f4000e04047800280802e2501b6a880300770880018043ea800b0080076d020e18800a080295d054aec8014080175d036cf480dc08178c90029f480020841b790000e0801254248c003008555e300007c801e01b220003608000c508001512f94bd005813fd1c00fe,
  0x3f5e000280216f0006801c640000c0801ee31314e88028168be8003608019a90042248048020c4c004ad5bf680024081dcf3000a0080180802a4f017b30806c4eb8e8014a080a3970004dc839665cf48008e0a197c001a080016702c188800c0800265015e5080040800cfb00b028805a080021daaaa448030081fed1000c9c8030080d04b000d5c805a08040250005a080a22027c400140800fad01718c801603880800a493994000340801bd10016088072080017f01a97c8024081b69700030c801408177c00401a3e44001e08017d5150498805654590c006c0b72bc0186080033511f0d881fe02b7e400460802bf9017d30800e080b25b003db4802e022ae800cc100002b1d65e0801e2692d4006208010a540646080160818a490000cc802023246c00281250c4002408033cb000a14804e08000a3039180800e0802d65002cbc800a0819759000450804e,
  0x4f45c0112067788003c08000e9042c308054080109100652883185c8fc8003008040b7003168800e3632e40024063a8400400b8ddc009c027bac002401ad8401e8080269b0026bc805a0291b001320800e350483bc81500c75ac00888216940002080470f0057b8800a080018508002f501c6d50066080082900295880140806aa301a6b0802406fa18003a0800745028a348066080015b0aa118800e2d9dac00ba08002a501be18807608051a1024a7480b01beac4005a14835800d0a4f3b8017a080002508004b10a21d5010e080016f04e7c881ec0911a03000030802008010690010708268080028117ef8080c62567340038080616f0007f480120801433015b208012ab7a8400160264f0001a0802a2f003a6c800c02083c0070a93be40056080e2d30048288036081649b0000ac801012642c00200292840478170b1400060802f7d0039308008,
  0x88dd25000128803008325c7000098804627294c00840837dbf000084813408597b900002c8034086244000e080299b0010d881ce081bf23000604813e656e70002a080acf1007abc826a552988021608261c00420800b891b3d58805e02430c0042278bc800b6080064106438480283f66b400b40802987080a84800e08044c9019dd8801e421f34001014742c0018212094005a0800851008898800608035d5003264810e0808819000690806c0861b7900019880960807d75000da480ce08035170013d0813c08001070190c8826c08000e908001cf025301003608006a10696d4807c2a9b7c003e0285a000400800f4f08baa0801805aed0006607b69c00cc08024bb003bac80564f9de0001808062dd0035b0801c0800f4d0d2a9880320b164c001c080d4e1002bd4805c08011f5106f4c80b20807de9001a40809e2712640096112f48002207860c003008007b526613c8014,
  0x801d69005778802a2a85bc003008017770139bc801e056ef8003008011d1004c68805008012d1005de88082080031d004f748342029d0002cc080043f004498800a082b0c900012c804e0805b4901ad7880b0087f8ef000128802408dd1f1000050802a0f799400840212d4001c168c3c015c3e862c001e080ecf50052f8800c080142f073cb0806608019490034148014080157d03a324805a021e18008a061cf4009606836800460800b89005274809e05e4c00090080e917000f2080280801499003a508042080013d0800223048e7d003e0cf2900058d0f7a0000e0803a5b016f7c80120968e0009608005c91fbe8480460dc9980278027238001c03648003122b49c400f008038b701fbcc8078084985500027c80e63d2440001e0501ac00520800d03006ea0800e01e6740078080634101ede4800611d9880028080157f04a088803c0800b6500e100802c,
  0x22eff400641b9b7c005005302c001c0c402c006c08015bb007f74800c0ae63c0018087178500005480f009097b1000024809c0804cfd02450480a40803dc90139cc805408090fd000d3c82401b168400240800e4b006a04847e080006508000891692c1000e03cee40046034b7800300306a80044960230000ac61074008605c5900004acd0b80002080006b08001cf044445000408052ab031794807e0800bdd887e808026080cf9b00601c8046435e88003e081fc990008d48022080bd0d0006a8806c080118d0097b0804e08004551f2da480360810f030003d880304cd208000c08024d70df470802c03c5f8004208005d100691c8046080025100979880146853000300128f00002808011ab175650804e0804f81015e64804e0805ae501eb2880500874cd1000038802e0800b9b0042e4801a080c95f000398807207aa5c0028080279b0028748012765150001409df880028,
  0x3bbb000a2080042501890c815e564050000a080015d2ebe7cc036057db00050026a5000040802e6f00dd28800c0802a890022b080080342400004080046902efc8803244c84c001602e4880036080050b08c04c802408155030001448182080309500bb308016188a0c00b608025f703ce98804e68836c0010080f08f0005c480740800fa315361c81961c5f48019e08000c711e44c800e080013301b6d080100800b2301791080080800ec30c0b008016082f077000354801808cdb67000054805a08021e9016a708042adb8fc00ec3778b4025c0801a0300d434801e64ec6000320830b9f0000d48090d93c3400700367a4001218b808000c08001b71d6a00801e080025f1a499c803297a360001238aa94009c0934cf9000034803c080059900cc04800406477c009202eb2000b40810bb300047882e808031a90008c8809008079f7001c7880160803dbb0018fc8008,
  0x755ce800f808764bf0001b884e4085dbb30001b0800206d214006002d064001e0849ab3000410801c4eb7a8001808032e9003e28800208076f100089c804608a7f8001808009fd00e3b8802c01f93000280821e89000fc08002072cdc000a0859e450001c88072080002908001c928fc750068080472f0006dc802a0807087000860806a0800059035d54804a2c31c805140801b830008108060100001f080003b5fa4b100260800be90fccbc800a080a3790029d080b02bc3f0014e1ddfcc019e08026ad036228801a080011903513480d20ebae0002868a1b00048080017b020580805008004d5a63ba0801e2a78440064081a173001d4c802a032268001e080be7f0032f480140438ec001008001fd08619c801a0800251030310804e08113950014ec83182e04e400ea08002d707de7081e61e4fcc018089c4dc0004a7c30400240965f400740d4bdc008a0831b6100005880c4,
  0x80020b03f16080d62866ec003c0802fa500087c808608170e90012108018029c80005808004ff007ad0800c0800dbd022668806c08002095be9608048080046303fbd080020806b9f00e8f480045999f40042081c7d10006c0802c08002ab022ca8814402642000340800e75003078801a081611d00143c8030081767d00166481927c22c000a2080ae4d0014cc805a1cb18801ec05c450051008ea30001c8f0358005a08081c7015a74803208020b900e18080700800ed10574e080142b59f8004808026830723e8804c080094f0977d0802a23b2fc000c080036d00795c80300545c4004e17f388007e27429c00267ee360000a080009d039b94801a08206f900026880c00296a8004605e34400ae1e21f0001a577024007c0807883006534802c080756b001a5c811e0800175259a10813a080a175001fe481cc080c96b000c3c802c10a3b400281251cc005a,
  0x80013d06192080426787740066081d873001b30832c0878cbf0000e8804e0800c2f99c424c0160e0250000c0557b8000608000c502cb8c8054080069d0038648018087f6c004808020ef00396c8018080046300759c80260b6938002e0800115080028700cd4501f408000c508000df047b7d038a36d5b0005e080139130a4f4800e08639cb00005880100800b57004398802a099e9400d40807b5f01243c800a080013300c4088038476a680028080ff8f000648803e08003cb00a7bc815c08012d11eec3c8178080074501d3dc801e0266e800ba088734005a08006c5002d00802c172b880006082f9e30000dc80be08001cd37e7e0801e0b35740062cd832000844596880004552f900072080f679000174805a2e49280006082eb4009008022e5000e1c8464046dec0060b0fa7400180801ae308c9d48016080008b080014b04321900e00801bd9000c38806a08000ef12c60c80e408003b9003dbc8116,
  0x22e2b0000402eea800184e79c800840810c9f003bd080260800d4f003cf48052028080002c0800ed1025e38801e1406b4000c0665bc005430c97c002808000a303576c804a6e78d800780800d13007bc8803608038e3000784801616aac000300845a0002408a063f000018806eada784003c3d3504001608015432eeca880300d8c1800420800239007824804228a550002c08020510179c880180803037067ec88024080085300d5e083fcd70228028e0fac9c004085f8fc00320801bd1013b38800601afbc00400800dc7004f148048141aec003608001a5045120800c080050b073c08803603ab840026805e7000a0083730003c1bd3f8001a0b8afc002a08005cb029b30803a5b440c000c083917b0004ec805a08004a3005cd080b4554da800480800fa70235988012080045d00bbbc800e0801517000fb8801c,
  0xcc854004207b83800241ce02000549a4c3800661101ac0004589c14003003b61c0008857014000a0800443252ba080500806e9500dfc0805a1226a4012608004a3007b4081e608455cf00006481da0846b350002c0803a1338540006080005346dc408002082ff950000dc80400805243016d3480c6080017b02bfb0822408005bf41f078801eaa5474000a0800e4b0c5c8880320679e4000a08000830800133385c21000e08185d10015d4804208006cd1a3600801c08003d111a49880240800ac127378080ba0801bd90ec25c800e080060d7750f0800a03e51400aa64eba800a607a6ac02760800167371c70808408120a90001388078080dc7b000c48808c0961c0049008031f70005a0804a3bd1c400be8db6d00068080006108007cf03a9c1003c01edd8003408211570001e080080801f1b003410802a082a33b000c94802809890400020c8638000c070e5000f0,
  0x80028d0cb5b080740be628011408002ab0a5280803a08141d30019a4804a080d3fd0017f88016c2c97c003c081ed97000ffc801e041c2800380809c5f0002a8807071a078001203663c003e0a878800162f070c0012080045504b6d8808c14a340006c08029bf004358801602766c0084267ccc005a07f9800108080063d007230802c0801a51105a28821483e53002d8080d67b000bc080100ef1600014279c6800480800167019ac8807624cc9c00240800b6501ed7480240803229000654804a34355800720d1a1401380808353004ed48070b1e97c00120806d73005a0080500807af5008b6080cc2d64e8001c1b5370021c0801e2f12e17881f210ed5c000215cef000c00807d03003ef0805e08006cd88a49c80600801fff010a4c80960801607001c3880a4080712101de0080100806bdb009660800e0266bc00c408007c3008cf48008,
  0x800e9b00c4d480c208188c30000b081c00809e170031b081d4078e5800380803a4b0314088004080008b02ddb08002455f240082677f28003208010a34bd7b4801e7e9a78006c24e3f000480801885107de0804808004bd006290801c175188000e081a9a70002d4800a5ea7d8001a0807219002f44802a6fc22000d80994ce900001081000862ff900003080d2080051111f25c81aa080a6b50002588014080a691005ff08048d9160000763acb5400a202cd9001328dde6c002a7cb258002c080061100e440807808011fb08e61080ba0800be90d1b3c80360801381009430801008009230d8090800e080ff4d000d648006080bee50001b8800408000e30239a08038028e10003c08006490038688030779918005408147310001f0803077fe700142182dcc014c04e1dc03ba08087a10001c0800605947400303fece4003c2425f400160c8d300090,
  0x75aa58003c041be000680802803013ff080220801faf0cc0b480c0080008b029bbc801e080611b0197d0802c0fb8e8000a5c5bb40042080a4230001e0801e0800083069d5c8014028b7c0028080210d018984801e3ede1000080809883001160809c0810327000b98801c08002a1012f30806208002510d064c800a07fb48001209bd6c006008000f10253bc80125333d0002a5ebbdc006008086f50004ec80e6080094f8f2cd0814a0743ec00fc081ab6f00016c801c04016400120807e9d0018a8800c080024102ad5080a20dc524010274f0b800200800b6f01b0688174131ec0005a6d70e400400716dc004202cc28001854a81800380801229094ac88022080058f083f4c8036055368004213500c000e08008694688a8801c08009850079e08066352c74002057de2c0030080030133da6c81c008018e500515480a208005f3302310834e,
  0x8006df75b97480460428a001980806d39002fd0808008004a90c02308022055ca4002a159f18000602448c008c082ba4006423d87c029c08d4cc001008005f30129fc81f40800f31005df4801c08051cb000d74808c080079d01632480060db9d0001846b920000c0311f8001e085cab500002c8024080296509ba648058080040901ae2c8048032d84026608002dd08007c9007c79008808006ad10b288803e6cb1440120080bd59001b1c801208002871bea58800608001cf0800347009245000608017f30153b08028080001f080023b5568610030d6b84000420f795c00545c352c01be079df8036087b138000404c9b0005a0d197c0042327948002002e388001603b0f4006604d9a000b401d4a8001a2385ac003a080113900cc30801e084e3dd000054801808014b7000b6480c6080003b08000ad0f5a7900bc0801d8911c32080fc08901f30000288028,
  0x5ed74c000c8fe744000a0808ba9001668801e080092500303c8066080580f015780802c0280a800dc089c70300003080182a93c000480de630009002079000720804e8500c8f48012619ba8000e02cb4c00580807e6b0030e480802d742c004e08c581500002081c840c0d00064d5139800320c4444001810bc5c006a0800c1101212081ac0d943800280806a7b005bf880020f055c004006972c000608006df2eccf8805a086878f00006c80142a8224003c8acebc000a080026526e8c080ba27090c043a08001f32fa12880de0800f59001534801e080046900efe0802208005930150b480840805c09000294801e0820f0b000078801e0905c400de080205100756080080800c41137590808a0871e730000d481bc080060d06760c81d248db60008c17402800042a930000440800445027628801620430c000c0800dc900b6048044,
  0x80065b0043a080e28ddf74004e0a41c0001a44bafc0006084d3e70002808058080032902ae70803e037424004e721c18003c080031302e94080160801597088cd4801e08001151d5d58800c0c8040004e080006d0dc3d480140809e510011bc80be0800151abc48082b4080260b009a1880a80801ca3008368801674a2dc029602e070001215938c002808005810489848006080051500471080140805579007c18808208026f501e15c814608000a304d138813c0b004001b8080007f0b1a308028085200005c1340c80010575e98001e0800be9004dc48014080015b080023b010c650006083a187000088801c1000013bbb780803040146000980841f5300017080660804a0300096480400800edb1cdb14804a25e430001008002b3006750803c1381380018ba0738001448452000a0672ba0004835121001946a2b4800ae0201a400f008008ad02c42c851c,
  0x1dc4480018080016700a428801e923c1c001a080015b015f08801008002f90075788092080317f00332c803c08004072bf214801e02fc600048052a90003402152800ae244e3c000208021130c8fc88142080d5130001bc83d21800600050d3270002c40802b990a1c3880400497580014125410000a0c0da40026025210002a080138b00173c802e0800139080016f00c0c1001e0801ddb05499c80d83105fc00060412f8001e080065b0034448002379b58004e080b5010003d4802a09cf08009c8a832000e808acf0004e03930c000e0803d0d027d8880940ac710002c084e4bb000038803008002f50118d8805245b634007e18be380026080004927043c800408007f78a243c80140c6f2b30000048016080069d005b50802401a38800900800755008ad8817601a62c0048082912300071c801c12cb4c024008033a3008c04837a,
  0x52d4980018080036d047ae8804c080c37f002e20800e06c57400221c11c00006082e54001428dc54005a073df800283205680192080325908102480ea080013305115081e00800191071fd080240806ff50107e8805c15ae700084080169300dcd8801808109b7000f888004081b67d000270801a6c5614001e0803d2d0100a0818a02cf34002a080300d0007688008080aced0006588030020eb80034271c20006e0800c950024dc8096080083f018a48801e1c0f3c004808006a1024b3c8004c4f974013a080db67001e7080a2080340101816c80ae2643d0027608072ef00070c802e0cc4c8001e080e681001cbc8146968a2000283ad310002a080ecdd00141c800601c65000680800175349ee080b208001f301101c81266bb710033ec884cc0028080152b004494800e0f5ab80070080006b3f61c880681f1d6801080801d3f018c088028,
  0x48723400302df874002a0bb88800280801e2b038b98802682a1dc00340801181114174808c08164930002a4818c21b4340102080554f02d310803c09c0ea90000088034080061f09a0b080c001e57000442e619800040800139025e60810a080556f00166c83f001cc2400900dad6400a004458c003c291414000c031464008a08049ab0006488030080312d0028c8800c080103f000e708042084202b00008480063e62e00042080078b00fce4801261ab38001e080a457003b3480b008addc005409f38c007c0c1b0c001e080015b3d6200800c080b37d0008588014080033700854080e20801e3d06b79c8032b493f800ee080063d011784804a01e2780094080274d0078008188080214900de1086160801a93005d848048a7037c001a08003771e6800801008001b13ffc60806208066f50002cc80120e5088006c08042e30344208028080065b002b508074,
  0x82123f000090801a0f1a84008808000470bf8a4802c0b6fec000405a7ec001e020430000628de74005c89a01c009608001fd4cdec0802a06a51c000608c8851000020800c0804d9b0004888144081ca7d0011c080ba80230c013e11971004800802a5500479081ec9a25780012080648d00b48c81d80800f170183fc800c0800a9f097adc80d2a23228004e0800a210471548042080b7d3000498800204f8bc001808009a902f2fc8010080076d077754800e080016f09bae8800461db50000c080064110c9f88044080cd670012d0800a080ddf500117c803208000a79594b88048080802300273880521fe2dc003e03f898000a42c48c00180809ef90022a4804208036e30072c0812675a764022a05e4e003a808006530218b0801008031ed0080d0804203f8f40048082f5370000cc8006080296f0540f0802408017b3038ef88078cc979800121415dc005c,
  0x7d40e006422a826c0004092e5a500000c804499a2440042080be7f0044f8800a081f2c100054c800e9cb318002e027e04002008003370800779007d3d00180802ac50034ac80ee8b63b000020439dc00280800a3d376dac801202d918005a0800ab58ac774805c0e23fc000402c8d40024080119b00398480080b1fec003c3921d4001c080689900209480200cf88400700803ee1006fe4800e5f06c0005208001c90378848036357db0007808007e103dd40801e0803761002d6c8006084378001e080017f449454805a0cd3980188d7400801ba5e32e40530607cc4001608468fb000378810e0654e40056080044918b0f08028059e20001e12f17400802e399c00040800a5703156c805aab58c80002022084004c0802f750475a4800c085ef2500017480420800ed5020610803608138650024b4800824458c0052,
  0x80543700911c800a0803ee7001380801e0817e4500063c809c0800d2d086c7c800c080016708008ad00ad950084080009d5a9b1c8014080033502359c805a080127d03155080727dc1940036080bc1d004dc0802a3d027c0024057f94006408000ad1231bc810209faf0500001880180332b8001208095b900021c800e718d48007c03621000b0ab8530004e3c2d1c006a17c22004dc0a8d9bf00000883300800259060f888066085485f0000dc800408c92e700002480fe1ff16801800801625000e68802a0800029080008322a5050028080048b028704802608022f70007d880120800a75024f04800a0802ff50082508030154530000246740400409e47d400060801ba7014fa0800e0805f57028c9c802e080113906eb68801838f44800120800029074e2c806608024dd009648804221ab2400960b452800360807c190055bc80ae08000430a4af08096083226f0003e480ce08014a1000e18820808019cf042258802c,
  0x11b4f0001c08a9adb0000a8806c080015d03264080302dc5a000560801aab0cc7b480a608006d938425880d4092c9590000408622019b3c00240a51bc0002029770003a08002814aa7d480020800fd11af518801c29a300000e2e60ac001c86da44000c16babc0092080042d01601080180800593410cc0809408000472ca498803c0800683003a208030080017b04b840805008b62f9000020809a8cd9cc000680256000020279d400a06e139c00b4080563300030c80a40321d4001e08003fd0542f0802408001379ac1f880be08002e70800335026215014c080f97100075481000263ac03e00360ec01cc2e1f9400140800b150139ac801208038ff0359b080640807e7d00a6988060080dbcd003fd880140438800064351c48002408007cd013bf0804422958800067551bc005441815400280802807000c2480fe302608002408002a1331de08006,
  0x80227f000d0880061e42fc002a0800397195ca8827e088eec00f00472540172081e04d000378803608006414eaf2c801403a484002a080f977000ce080a60800cb50835a4801208000659a23f083da08028490a6364804c0800089021b4c8002249fe000240801b6b00ae08801e133874001e0800e1d1776a08010085fe630000c0803008062ad003ba0800208009491a59e480d0080552b00042c804201dc58005c0806e7b005780805402bfb8002264ce3c0024080d01f0014ac80ba0800f4f0326b88072094979d00000c8008752224028202696000f0080576d008500819808002f500eb30825e5b46ec007c03faec00320801b31001508800608003ad7acb048052285e88001e4043f4008008010c904b5ec8016080060d50bfe080187d2dd0007262eca400601eff540042099f4800da6733dc0196080017f95d3d8801208085fd000204801a1fd0500060,
  0x80147103429cc00e083b0cb00013080223ee70400aa0274b801960800727002a84816e0808f23000870823c023128002a0801b0501b8848046080132d03052880323d342c001c5d543c00320b55980028080085d00286880080805dc10248388036080980500122c80d80839e110001f4803c0816ec500017c812a0803f67023f10803208bbef500002c808e080ac5b0004b0806608033f1076fec803208000d3018760806a08076c300291c8056080ca69000b6080300803d7b01f94080fa08034af00114c823c1b8b3c00543e1e3c008e0f4bf0001808025f9001ce08060080048b03e3a080362c39dc00cc0a06f7100000c825a08070a501c68881740800059030080802e0804bd90046bc807a08001df00e65080785e13c00180080101f04dcc0801c08e6ba3000018804e0804b850151448044d5035c000606ca7800128ddacc001c0803199001f2c809601a6d000aa08024dd086614808404c4e40046,
  0x8000c704ca58801a0361b4000aae5c4000081ae030004c0800fb5002ad880728d6d44005c0800dff047284805e989640009c080569b0007f8802c09ca6d500001080e4080094f02bdc881ba087e3130000cc80ce284498028e073ccc00ba04dff800a008491800180800d8b003708800e2c614c000a084c3f9000048802408003df06a1a08086080009508000fb0596850192028cd0009408066e3020ad88014080b893001ca0800440d928000212872c000a026f40004e08004c700368480b0080050303e174802e08001cf104568801e02d75c0008080038f0800481003fc5001c0800b1b039bac8096080289f000d988014080364f002cb082ce085eefb0000cc804a419360005a178d2c001608006f15ceb0080060800a67017cdc802a0cdb6000fc08074ab008c88817a080259f0221f4815c08000170ae6b4802c080b2bd000f1c80240800f4700c09480820807f1900034880680850ee1000058802e,
  0x17ec1401d4080df6900423c80260800d2d077ab080720bb844063c080944b0003d4803c05afdc000a03f5e800360807bfd0027cc80600976bc000e05c020002e02f79c0014080018500d304813e31b9e0000a0800eed074ba4802007c18c004e0dab7000165fbdc400180800a7b0cdb6c804a0d71800034aa476800120803b0300051c80480800c31981b4c803e166c4800662dc664015a08000bf0255a8804e0365ac00180800be95ac5ac801e0806073007c208050a3d9c0002e08070390084b4807e0804d2900b118800e08d6b2900003480520812db700142886244e86a001e6080049d01032c8174080103900137480082cfddc0024139acc001e08013931f976880188f6378004204c4a400120801a6b0019c080160803565004314801a08021b3073fa0801228514c00ba0801da70bdfe8804033f22800505093780010,
  0xc16b400303661f400220801d21005070802608074e700073c801008009c701c5cc8042080891b004bc080da08005032117bc802402942c003c0801ea1000994800c08005d528ae24800430000035160f4c09208013450043a880180ef9a8000a0819c45000bac800e080035f016bb880540803c35011780806a084711d00011480ae4f8f90001a08f18c00420b0948002461c97002440800b89373f988246175c7400981e182c0198080025f0800557007cb501ea053d48002471e5c00020080127100848080de33b7f4003440e8640018c93ce4003e0829b870001908036070a5c007e0800329034238801808031b101428880460800af198f13c80420803e1d0026e8805c080a64b002090802e0405fc0002087cd0003a277e6c0032171c980016080642b02169c8086080095f06262080d6080069d9419c4800e3b6038000c080074f007c00807803daf00046,
  0x1bce34006c0800de501a79c80c0569ba4004a08005810101788054308cf000a620481c00c22615000004080434f0048d8805008055ed000478801c03462000300801a35000cc0802c0ac9a91000008800c15e270006a597504005420a5dc00a40818ba10000d48190080800b000984833e01a41000dc16963800420802f110578f4803c1b4c1400720a65480138084962700007880a2084acad000054806208006a11ac7a0800a08046c7000fb4802a0802aeb01d0e8806208006650789c48048080092f067a14802aa53fb0003c0803be100159880e4194cf0000a109d1c001e080003b0408c080300800b9b0014a08014080002f08000b3087a29005e37ffbc00140802867068f6c804e08178af0012b88060080086900fd58810674f34c0192080045d003af880203dc1a8016c08027af057cf082300901b0f000010834c08001e7080025103fbe900120391d400120801675083af0800e,
  0x800191054520802e12f26400b608a742500008881860805689001174806a8c9ce8001401ba7000065aed64001010d22c003e0801d5300a8c880c40800eb74985a08014084a617000088813c0806a93019a4080bc0841081000158826a081075d0026848216080666100d388811408668710000a08058080011901bcf080540804e8b0004988030067db8002016eda800120800f4f00132480220857ce90002408030082772100006080441d30a800460940c5900003c803c04af4c0140080095f0022c4802a08038350086008010080122b0118e08038244430007c01d748002a08001df65de3481405587b401601d1504001e080085f03e62880b4080009d83c6408024088c5f30000d8803202f2cc003408000f102385c800e08008c308839080cc04ad98027c0800355080042500638100120f674c00100800d8d00f75c809c0ac95c005a128a3000721a97cc005408005ab5875a48030,
  0x80015d72897c800c0808aa3000b648032080017500f740804808039010010308028080914f006f60805608000a308000b502941508fa973f4000660f961400340801ddb04938c80780801565002dcc802a835d580050088abd10000988028080a4e100a188801a0800c0b00e45c801808043f100654480220800ae7096f308042080003508000833773ad00120251b8001a0801fff01f2f4805e0364f800020800c9d00354480060805bf302c2188016080285102b55480201b283c00100804393001b6c811644bff00010081653d0005d080120800427022c5c802a0f65e800083c58d8003495eec0007e0cfa440012738960006e071024002802a2f400480809e5f00030c810408000ad174ecc80ac08130e1002514834a1b971001a88022600042035d6c004ad6c8f8003402bb6000020199fc000c952034004e03c968002e1800007714edc8054080071f01299c8002,
  0x2deccc073e03d2b800d008002ab005b388006080252700e274802006ea640016080279b07782080080800ffd028af08058080042597b66080203f3c2000780800c5b021c50803c08011d10030e88030020428008e0be71c000e23e5e000220800a7b006cb480061739d00006a6d6dc00500804a41006cac8064081bb690001a4800e08003fb328f0080a6be9e0c004a09318510000208010aec900006c0800dc70013088054080148d00f180808c0802fdb001f48822e0803c5300049c805208476e100046887102defd8002808097c30018d8800e056f8c001850885c0016080004f2d528080800800a3d5f3680802408991490000b880640800a1f015a50800608855bf00003c8026622e98003451ab30003e01c06c0010bcbd34001e14a8280066080094f46ca1c80f0169914000e080089b00b7108004080db3b0010f8801e0807a9f0007ec80020801e130036388046,
  0x24e320004602cfc4008a0a5fc000ea3c26f4001a08006f10093688078051278008e0803469066e7c807808005ad02187c804a08024f50126b8813208075eb0001f480940819d050003548032080f35f0044a880060dc54c00d20224a80180075088003c100004715f83080885bbc000036080a3d5000d748036442728005c08843000ba08181250002448004080008b0800359041a550218080139f004f9c80dc040e84002a109d28006c080013308004cf01d6a100140c852800b803526802fc08009f72a6b90819008008f5a48dd08156080089f04b12c8054080cf07000e7c80562257900036080025719ee6c803008242e100046c807052caac001808769c00540821c83000d74801401a4f400063bb0d80036795ae4001002364c00d422da44006c046b6400228a42a8003c0800d2b015210802408000e309d9f8802c5a4250004e,
  0x2086cc0034080ed6500011480ba0897dad000048804a1b1874005a5bb340000c91a9f8004e4dbc6c01fe0802b7b002ab081c24c6a2c025e769e10013808001e70645a081260c106c00040802e2d000e3480480802e8502bb9c8026024bb00100080314b0701108024080124700a0c8801e09c66c000edad6b00046081966f00108c807208081af0003608018080016702bb9080260941655000014808e2a8b38000208029f3014b4c804608008e1024228801e08021c1000774802412a2b4001e1fdcb8003c08001d306324080620803feb00950c8138080019106a39c831008016d9010d7c804e0428700012083f9c500056480960801f9916c380802c08006410e9a6880100804cf10119b8803208004bd06b864802205be60004e09c33c001e0287b8008a0213cc011a08000df9dd940801a044d5c0108080403105b864803a2b9ff80002080b8eb0055348012,
  0x809185001568801e9153ac001e080002508000d31193b1401c26d0480398080568f0004588046106c8c00840802b3d001eb48036081c38d0004988006080009708003730abedd00125e36f8001ebe26b4009883f644003a06e0e80002080050b050f8c80822c29500008080c6b90002e080520626c400143fc9c40048080ac7f0017e4812c08dc4400120801183074d38808e55eef4002608025d9008020801c042ca800208c7a58000a08057ef0076d4807208010c1000e70801a05b3240030080110b09ad548016080083f041730804a082ee1d0001c482920a201800480802e0d012d08802c080bf7b00269080041754e8005a080008944fb8c80d424ae5c004c02e02c0054ad98d4016408000b30800115054ca502260b8218004e0800db700140480600800a610027548012138048001a08000a708003050ae6ed001039f2ac006e080080f0066988018080065300b318802a,
  0x8245890005608030080002f2fbac0803a08001c90b097c801e080309500c87080240802a13003468803009147db00004880020800de741563c80e24dbf20023402f958003208012fd00e7d4801e080e68f004118802403043000043e491800140800d1f001fa0808204adfc0164144d1c017a081eb75000b20808808c93a7000030800e20e22c003c0809a4f005b34800a08002e7183c18800ec3bd14001c85d00400b4080129701881c804a0801e0b003ba88258080052f004eb8806c20df10003089c470001c08005cf0031c880540806217003a5081880804e35000b0081bc081d4f1000188805202790c000c08007f701a55c8006080071f006840800205cf44001e08013670dfe80802208010f33695048006da0d90008408000bf05d018806602061c00c80810993000c7c801c12075c006e3f82580372c28474007e0803f7d000668802808000fb3a135880363c73bc001a,
  0x80043f0f3f488008a6e5d8000c04001000280809805009f6080ea025d94000e082790b000d1080100a3d10001e0821e2900057c801a08001071270a08066080059504ba548034080042d48960c80180813e6d0001148020100011532a17c80d20f327801b608001a51b5bf480be0885d7d000030817c08000c5080013d03fff900640b29b000180800b2306a14080c8080018508002dd00d6f1007008010a500a710801a080025f01ecbc832408003fb0dd9ec80580800fd100474c8030080078b845a6c80022b52c000340806a4b004248806008001151967e880d2080007f049aac80209e2a9c003a0800be18297408008080096b00c3b0802e650b2c001875daf4004808013d50049d480723b8b900176080075100b7c4807808102ad0000f480f66c8dc801960803f3d00227480800804b4900bc4481ba08003d74b9b288032093cfd30000148036080094d4d9ae8800405ea7000a40309b80064080185500a620812c66184801f4,
  0x802b2705e9748012082386700037880660803eef02f34c800e08009d906bf0080060818bad0003a4802e2b4b98002a080dfc30001d4801e243dc8001a0adbac009c08004ff00cfa48046080244d00081082d808029ab033fa0809c04e5d8007c080d53100705080de0800017080037110d0f500c801bd9400a60800b3fa39f0880782bb588013416ccc0018a5ff9040048086ab2900014480380818d1f0008d4801e0800b8d2183b080648d1c38001808190c10010388008382da8000603b5840042324368002208520c004254a6b0002c080222100a298804808001670ab388804e4edd3c000608008a503ce008022255174003e172b4006f40225d8000c618240006e080202d007de4800676d858000a237f8400201697fc000c9102ac001e08019ab21155080820825e01000c3c803e69aa9000042e9f9800427204ec01e6,
  0x7a73c0002080128f000f20802e080f2b9006054800c0804bad00507c808c0821fa900023c802401cc3400840d2f6400de254668000c067d3000600800a9f00889080a009b37001b23b6fe400720814a95000178808808001c100a3f8801208109b70026f480142a28040064086bf1b000054805008039b3006b0c801c0800943a44a5c8048027e7c0098043fdc01809a7aac000c741f94001e1db168000408005fb009cf08060080013906a7708002080134300cf64839a11bd28003802bb3800366e6a4c0004080028701dfac805c0800a7b00a6cc800a0ab978001e0800ae7001eb480488318f4000c08006a310ac1c817a69657000da064e4c00580801edd0119ac82de020ff0001c080202701abf8803203b63c00780800eb7011ddc80fccdbc7c006a08331730001088054066270006227dd8c02d0075e540040,
  0x447fc0014087db490000ec8058080247d002f7c80120829ce10001e08030176340001408077ef008ac880840800c77011cb08112559fd401020b3f28002408000f11c49a0811a02423403540fcdec0062080872b002a80802a80b75c0010089d0c0038617314003c0800b1b1154448040080007188ac64801e08009c7061458804a08016cf003e9c8042080013d6b08d080a208009f701f34c807007d1e401be08012c1047d7080280800107080051101ff210050080085d01d84080360937f400de0820a800400801e0705fa18806608109d5002f948002080271900333880280a0008002a0817b930002f4800e0800373053158809608006ad003b3c807212af5800485eab88004209acb07000014812c2d797c000c080002b080006583be8d008e3e57e8006e44ef5400c4080074b1db10480029b6c90002e0800335bc63c4807e0856e010000d882107af44802a017ca18008a,
  0x156ca8003c078c60005408013f901db088032080398300809c80de44d1a8003405ed10004808002e3a148a0800e0801bd90eede480420808ee7000d00801023c760001e17dc0c000cbd54b40048080067f002eec80540338940042080013302f2508006080275f0039e4802608008f900198880460800b11037a7c801ece1690002a08032ad075684805a08001750324d8802a080089f003294804408001c108001e7079ff5010608000bf01a940813e08002f500899484940800fe91b3d7c8070081451500096c801acac358000c01da70002a0802fc3000ddc802e0800abd0021c08018081544f000390806e31502c000a08019c703f5a080180800fd111de70803c091744f00001880140806c9b0002b0800401a62800080249280084029e9001f2080022d0800295009cf5001894659400941254cc004e0804bcb004f3880840802ba502937080489dcbc0003208004fd0078a48006327ad0009a,
  0x803259000ad480c001d67c002c08009eb0169848084080d0e7005f1480b2080008308002931158d900b4080102b002f70841008022910f9c108070243c9000960d848c0014080280300b234805a031fd80040080175d0009a8805608001cd0d451c802a055a98007e08003c7009aac81ba31f308001808013eb1c61e8804a229c2400529c47d000b60298cc005208001eb008be080264145a4007008184a90010748006080020900bec8800e08007c9086aa48004544b84000e1255a8006008003710068c880540ac7c0001c08005a72a0dc880a401a84000220800e7d0060b484280b546c000c080a41d00d95482b2133af000726e204c0016b050e0001e29b7c40018081187f00015c80300802eb100393c80300801a6b00279c80da28cc4000280800871d8f4b0805c0906c8001e01f5a400540d9f9c0064080618b001e848036080078d106c208024,
  0x802dc7001b208084080c9b5005708803c80516000040800035044f28801a1a65e4000c0801951000b9c807820a6f4000a0809da50001f8825a080002f0800139106c0d02440800f2900540c800e08007b5d156908004081772b000a9880da30c85c004608aa980014080521f00cbc0804e076a24000c08b43c7000064801808075bb0025fc803608005fb4752b080a00dd07000480324600084078978001e0489fc00e416326c013408048b90104ec80100a7f6400380800c7301967c805e08007db02fbe0806c076a28005c09cbc9d000010807e085838d00006484ce08012cd04fd088028080052f055ed880020801273002eac808810001df1db8b480ec080014b024934801231b478003a0bf7fc009608017a5002b98804e701a3c003608005030bdd508042080025f01b804800e0850821000070803c08071050042288064080078b23b710803271ea54001e08000a3025ff080160802287008b2c80e4,
  0x37f08003c08006df0135f0804e0802653000b7c80e608abb5f00002880ae080010d013a5c81480802e3f00737481523345c800120876c5100011c80720803925009ef080240800ceb004a7880360800679006614801608011e7005c7080367c8204000609bda800d2080004f08000598ae5a50012192c30003808057770002c080700806d31002ee082420800fb300299c8408036a4c004606e640006c08022030446e8800c0800853026f7080360807d4d0003e4804e371118003e13d384009c08000c105026c818a08000a3080010110e901001837aa30000208007272faecc805416f96c016c0800b031e006c800e1fcf3000dc25d6280020080232710a968801e080150b03b294808a08011390149a8803c081c39d0002b08076090204036608002a5077628811001b4e8008e01bfb4001a08019a3006ab88028080224f0bf38880fc0800269870c00816a0801697002a8c8042028e38003a0301d400aa,
  0x800d03001ebc800c08001390187f48154a641cc003608000df5523608012024eac008408aace1000024801408060f5000cd4803a080662900139882040887b9b000090800e080059f02f21c8048ac1b3c002408007c3008c1480120298e8000410000674973d0803201e6d4000c269a1400760b938800387b0898001008000351bd33880322ae0fc0022091662100003080d80801ca50b6fa0803c08003fd010278845e0c463c01d8185e74001204f48800062c4bf4000c080083f007d648002a4b070000616e4fc003c07c5d400420d52380330039aa800180800acf00cbd8801e08076b700032c804c21080400a2ba7f8000308bfce0000e24f7f400420800a8101658080705300a0001e081e44500027c8024080cd5b001b9c82f40801d410007a4810808000ef080010129ca550014060664001e08007bb002a40800c0805dc701b0f88070,
  0x8036f7000a5c808c0801105007acc801c080cd9700036c8006080042d0b980880180825c430002b8800695a8f400240294e40012136e000096080119b15780c80240500ac000688a580006008009350585c0802a080006b0491dc800c0811339001ac480180805989004e9c80244d876401aa01c72805d0060f78002c0801e1300be308006080ed1f002624801835e72c006608003e53bbb28800408006d3974e8080381ab5b0005408006cd00aad8802e01fb24006039231c00126df848002408024bb0142e08030080004f07248080842a1398008008005f3004be8801208004c700303480c0d1eae4008408024850273ac80880801b230013ec8008081196b003cac8024080605f005c5c801e030bf8003c080245f00d990800608001bb01106c803a0808cab0007b0800c08006ad08008f5002509008003ee28004c080ad4500138080c6903ccc059c46d4ec005208010af0012488026,
  0x9eb0800bc08007c908007cd002cb100300aff90005a225d84015a706d28057e0811ff9004394807604e360007e0cc594000e0807f430046b8801608003b90537b480080800a9f77871480ae08001b1015a30800a02058c00080314fc00647856f400122620e0000e045c44001c6ab864003202d3e800340800059039000800c080028d0fa1e88062082b1990003148028080274d00168c801e0286c8001a30c89c0010080142f1c98fc80c60b19a80024080325d00ae90802c2dc518001e15cb4400060801bd7047750800602f3cc006c08225ad00022c80240801f1b052334813001f9bc0050125a9403f0091749100001483ea03c5300076aa204400307c578c00381d659c0006080f91d002af8803008018e5004958800a06d62c00020804d6b025df0805a08001d30800251021dcd000a0802ddf045588802603dccc004c,
  0x80132d00270c801e083ba170000d8804e11a45c0002414fc800100804e35000348804a080f14000a080035f26e200800e080058f7a56c48090618ca40016083c24d00004883661ab32c003c09e52c01aa0800a131392008068103430003c06d46800060821df30014b4804e0fe4100046a1475c00a2080064d004ec080267f3dec002a068560008218ec6401a4c46ecc003e084144d0002488024042410004808003e5d0840080480802add05b550800c181d38003c059020000609805110000148016081b3b3001e1880b008009710c40a880b8080661d0012d8842c021480004e35a99c00020bbc60006c12a28800100800647a886888018305bc80002080206505e024805a08012b503e300801605bcec000208021c11176d0807c08089570005b8800208001cf058c3c800c08001fd0d060c80d040e5ac002a2734f801e0,
  0x9fb1c0004802bad0005608025e100295480300faa5c004601a77800ba4c60a4001e0881cf50001088024080282100f5a0803c08073930009d8801e08001d32dc1d480323f99b80244080003b080013d90ba01017c50075800720804c5500419c81d40810f190002a480120800dd5019618800c21fec00046b0e1940042085dccb000030805a0819b79000aec81f4032fbc01b008000e99dd44c801202da300018427d2001000800115010920800c0803ca703de78800c39b7300006080f265001e6c80600803925013764805a033cf0001abd82c402324d20680122080011b08005db01ab7d001c08923cb0000b4802608010394b35b0808e0800e7d00dd7c80b4080046300e04c8080088506d00001c800a2e1b68005c04b2800036080e2d9000634809c0800071692d1480b208001cf826188808c0800ae7006f2081866a31840118a546ec01f808031a90035c480080ff17c0040,
  0x811fd1003184802406f10400c40802d65025c1480fe080042704318081d80801087002fd081b20818325000094810c01aa3c00b601a43800900f7088007808038e300044880be2be99c014c9a09ac0082080158301b6c0800839b3500010bad8f0000809208000101049a0009c96f1f8000608a389d00003c803c0bb13400aa4709f0004808f2c000488d01700126080501d003b54806a01adf003e408009f505d6d880f0080145912fb888012080179f0042fc800608023ad00d4288008ce7b080006024b54005a080328d0018f8800a08037750027848086080204d000aa880301615e8002a0d76e4037801dccc00280806d0d00524480260800e95003e38803c0198d0003636ca94005208000bf1456808006041604003e0802e0d00d2b880d89c2e1801bc080008302e5d0807e0801f4b06238c80b805ddd400d2,
  0x23774000408065b900270c800c286074005a08000bf08001390b2999006813c4d8002e08012fd00fbac801408002f5bf8ff48030177f2c01a201b03000140820e1b000ed8800a5d5fac000c40191c00845b2b94003205b8d00010333ab00014080198103c938804e080552b000fd48022080302900235881560800515442fd4815208005290b1d88824c08007130053c082dc0801d4b009ae8809c0802e9d011e30800c19eb78005e060174004e080011b0146a080200804a57007be0802e0794dc001e080789500025880500800191080028100c1e90052082ea7b00015c8012b398e0008c08004bd38c6d88048087f4ff000098806a080553d00069c801e08002bd029328802c0c6530001c025f0800de08018b9038424802a07c2a800060270240002026a28001c0800017101d00805c02063800dc7c0d70002008007d398dfb080ee0811147000a2c800c080016108003ad04a16d0008,
  0x5e5a8005602927c00180800c3100127480105bdc1c0014b77bbc0010080563902385c800e082f4d70000e88072080184900a934809606561800ea071c740138080189b043e4480120807d770007708076bdcc84004e08000710800107024ca901e601a4e400b00806be1000e7483a6080b21f0001508114080019906ed48801471a20000360801a110087bc8004081d85500009c8110080611b000424804608017f304ea2080264945c400045c3c64002004c28c002e0f8bb00098089573500004080f00803095068720802816f7d000122b68e4006810b91400107f58dc0014080c133000e248004081cd2300060c804208013df0132188020080f11b005ff88064236940006008003010135008054080908500082882181aaa88005a024884007c04d46c007e02ec80007808229e1000c90807408582804a4023b60002e4c8abc0014,
  0x80867d00047880161a99dc001a196bf8001c08012b51497f08050044330005a08002ef07c2348090084c72d000034803416b74400560805b0f00e49882e80819ecd000328830c0802fdd0a6060803a08458690000548056080006131b04080460bc4cc006e6dae8800ac0249000200085fe91000100800c08000e501fcb8801e087f72100002c8010080044908004eb009205001e08128cf000ff0805401fcc8004e080291100519c803808013eb25d4a4800a0a69f800960d317c0038083fa3f0001b480421a1ff80066267acc0024466a9c00040800cc711ec2c801e080e7fb0021f080ce1d091402520800ad92290d0800a026e74045e116c0000580894cfd00003080f0040cb000420835603000054804208000350483788032080796900283c801e654fc80016080068500969c80060800a9910a9108006080094301a55c807e080715f01984880080247a8000a0822ad7000504801e,
  0x80722f00d9f883240802c0f07944080ea08001e7151c8c80c8041224008408120d3000adc80220800ab50c28508060080086918bcd080201723f0000c030a58000a080e3c50074ac800e021de800360eaa34002e0801159089280802c0803a15053f0880480963f801023a3ae40154022794001a7ad47803103c6a080008aa08e800cc08001af0593908096080079d05ec4c806c0816541000734804c112c740014081762f00034480101b5d9c0038392984002a080008b019918812a0800a931d18ac803c08088cf002c4c80aa0813d470003e8800408041f3000720804e0202d400c60800101011508804e0802e3307574482c00800d792f2ae483b802b6a40036240f00002053aac0006408007c98d5478800c1a8fe000020c77ea7000004804603855000aa080290303f52c802208024f70047e8800cbd25e00048080139f005d90801208168890012848002,
  0x80236b0126fc804aae8c00001e126fbc00180802e1f0007dc80482b1f3c004626f6e8009c080021d0198c0800c080037793cfa8801408022bd06df0080120800c6d334474802a080044902b618800c08057e5007f7080360805b4b02da5480049a0a640042361008003e0800ad942bd8c801e08000590d44408034391608002a028374000e0803a79000ce88052080215900d14c83aa0803cbf027230865a12414400185c3c3c002e08004550052b0800602531400620d29e000220957ab300000c800608012df2925f08002081aa5300044c80044e6dd40074080285b02371c803a1cbaf8002a08003d1069384805c0c137b3000004801008018d10047c4803e0800557030980800a080161b220fec803c3b20a40002080029506bcf08052098588700000c801e08740e700009080180800815002fa0805c0f3ef801ae0800d2b010cd481a408081df0002948044084a0a7000314814e08007271498e0806c,
  0x8000c50211b4800a0800d850f1140802a109884000e080b795000a9080a808005b3368d808006704fec0024846c4c001001f3ec005a0800ac11c2438801810e018005001b9f8001808003df4f709880240803e87000a1080600800bf5003a7080ae0801a7d0872a480889a01dc00c609ba703000018800209400c02da0840e5b0001e082280fbaf002a008109db000210809c08005bf0093a8802c080064d014d808054080076d05cfd8800c080a475003d40801e049994002a020ed0002e0801085004d04804208218c50001b080501916b00010024810002c43e008006c08008ef009260800c0a15d8005e080085f87858c80060801a0504338080248496a8000e8a524c00600800c5f001414801e080079d360ce0815401ee880018080015b032f5882660804e1d0092fc829a0804bbb00f638806a08031b102bd04800e7af678001806531801e40801acf0d97a08066,
  0x2f888004c08058f101dc4080082b4410002a08003471e7c9c824c498a0c005e0802b690627d8800c081097f000150805a08673c0030082f9ed000084803e02342000062c18fc00700a10eed00000c80323acc9000760326040162080109d0e62e081020802ddf0435b48012229368026c2b156001c60818ccd0001ec8026059de8001c0800685005730804411f5e8003408000a320706080c60af83c00cc06a0ec01100bae9550000048006081387f000410801e08003ad031e5c80280300fc008602d2980030080608502823880a8080281b004c18810202011c00bea1bcf8005a25ce5403a2a29ed0005c5e283800e80801565007128829408221db00012080fc08d81f1000048801208037a900d08c8032091fb09000020803008003710170c08046080033b0052bc803e16a6f800100d5ee800c208003370679ac804e08004270190788012,
  0x2945b0009a15b1e400742ace44000a08003b3014a6080380536b0004e080109d00165481180851edb00008480540800e21005dcc806c08009e300378c8338088a40100001c810005319c001e35ca780192038934001a0802185063b20803408000590589f8809e07e47c00488e7254005408000e508001e7028485007eb05018007c0f5070001208016cf0af7f4806208003cb0831f88076046cec008626419000060801afb04936c80880800c1102391c8062034c30000a02e2b400f2080b8750002c8801c08009ad04c920806c06e7a8000208004c1005b9c81180804f63008e5c83b608006f701c44880340865b93000180802c0800ad9018598801008005cb0b1f48812802a878045008017e90255e8800a083b13b00006c801404a74400300a406c0042080157f001318800a080038b317454800c7214c4002a0800185057bb8803c08000e3080010703b401002a0aa4fc00aa,
  0x82a8f9000bf480c608030df02d630816e0804f25008f64800e08003a107be188010080f5d1000c188044bf04b001840838eb5000078828a0800713c91774802a080ba170002608034080b6e1000a98806808267530000b8800c080010199e990801c080056500fa38802a0801f4b0079a4801803b91c001e0809efb001998801408000e50f4e1080a06fb3d000081900600024080096b006d28802a08001332b87ac818002653c010808453370002fc8010cdbe3400120800859015a5080120350340002081087d001ee880167a75ac000808008332059dc80340800e5700429c804475af4c00161078b00078045e4000260800641004b2c802e083091900049881b20806b9f003f1c85160280b800720228140004080031d005c04800cb2446c00060802ff9004e488018ce63e8007e080325d02808c80ae0e65b0000808001af08002590422e1002a5d27c400228f050800721c03d4016a,
  0x5673b4000e080006b08000a30b75390006080d481004364804c0801a11001644804404db6c0040a59d140042081ba7f0000a8800608024c50d887c80180800a3d03a47c802a5e0038001ebd87240068acc69400d62462d0046a0801cc9001184800a0800223018a98806603f6240030080035bb68b248036bf96d00002085968900002c80100ddf0400e608285bf0000a0816606c89400fc084166f0000b4803e3bf4a000a0061b60008c13e118002e080067f0035f4802008004433756f480120802c9f007658809c08002ef04ae10801808001391717608052,
]

theorem S0 : RSFrame.seg 52065201000000 52065201997750 0x410504104110545155045154555541414515554515144155141145515555515555115545554555555555555555514515515554555555551515554554555555554514555555515555555545515555155555155555555555555555555554514555554555555555514555555555554555555555555515555554515515554555555515555555555554555555554555555515515555555155515554515555554515555515555555555555555555555555554514555554555555515555555555555515555554555555155555555514555555155555554555555555155555555554555555555555554554555555515555555555555555515555555515555555555554555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555515545555555555555555554555555554555555555555555555555555555515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555554555555555555555555555555555555555554555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065200991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065201000000 52065202000000 52065201997750 0x410504104110545155045154555541414515554515144155141145515555515555115545554555555555555555514515515554555555551515554554555555554514555555515555555545515555155555155555555555555555555554514555554555555555514555555555554555555555555515555554515515554555555515555555555554555555554555555515515555555155515554515555554515555515555555555555555555555555554514555554555555515555555555555515555554555555155555555514555555155555554555555555155555555554555555555555554554555555515555555555555555515555555515555555555554555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555515545555555555555555554555555554555555555555555555555555555515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555554555555555555555555555555555555555554555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065201 * 1000000 ≤ n → n < 52065202 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065201000000 52065200991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065201 <= b) (hhi : b < 52065202) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065201 52065202 RSData.cov b hb hlo hhi
