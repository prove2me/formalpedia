-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999703
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:40.176781+00:00
-- url     : https://prove2.me/submissions/7b29b09a-ba71-4c28-acbe-35ff7e3176e2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999703. Every even n in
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
  0x36e74006c08011c3027c2c803c0a58d400ee8798400366086a80700018c800207da50006c27b87800460a9eb400500eac34003608001c91a8a8080b4080af4f0023d880580800d55005c58805c0cb770003c095348000c095b6000100d4d0000a4080035500ad7880b4060730006a100004704a75480ae5318a0009c08002f502a0a880d4080016101e5c0804e0325b4003c0801b2501ff54805435306c0006081ba7f0004d880120801f3900ab1c800a08002ef00c540800c0ddce8002619b41c00064d4a10004e0800f4f000e8c808851c3240084080c25d00021c805c6cd27c005808003cb023604804a2aafa0004c186f780020080164f0a21b880066f0e44007e0748c0003cbfc1c80006082ef9700024480040801dc5001434803c08012d138e1c480121d4078002acd4ebc006213a2001544,
  0xe9cc0006a2f05bc004818a4c400060e2710007e194e74004225f7100020080bb2d000a70800605596400820801e3d001f8080d80239d004e208008db00d0c481aa080a1ab000f28801204e29c002417b4e400040206f4001a094bbef0000108064081069f00121880180801a690222a8800e28635400ac0847140026331b380060c4afd800fa080123103c18c8050160aa400043d43c4007e0803a63006c008006088a0cb000084801e08055270004c8806008588f5000078804e086c5e90001bc811402cbec04f208143fb0000f08008080422f029840804c081833d002298800e0813195000224804c3becec0044081b91f00029c800a080024100e23880300801709008b38802c081f76f0001608030030140004801a0f000a002c9d0004e08040f9032acc806c08005fb0402548012080890b00073880ce080066500239c801c1c19dc008c,
  0x9110880006ad7534000c02c574005c2d76e4002e0800f95039bd0800c08005a70899b8802608049ab002b9480e2080064701135880060802ac5000c6c805c0db7c400e823dbac003246697000180686c000340807ebb00b38880320800c730519648052080da09000db0804455afc800840887cef000040801c080005303b08880b64761bc000a3c2c5800bc12043001607b60f0013401d12802aa080202d005a6c802408098870004a48024080006db708ac80bc021c74003a080103d007008815208000c7b6269c810e429a1800960a060c000a08041ab023448800602dfcc0036080067f006ba080421d5dc40026563a70003c087181500014880780de1d8001c080166f2d02d0806808001750f812080820825fbb0006e4806208375e500018880104e77e8003c580e0000c0054d800026cec92400b80cedcc0002,
  0x3a0b0003206a5c400286185940048080038f072204800c080cb050002048020172dbc00282213dc001413777c001c0accf3f00000c80423bd18000960806ae700228c800e069c880078c4b8f8002403fe000052080007f0210fc809803f9ec0118484f5c02b809180ed00002481b29fab88038a079994001e083b88001004627800240800059b3b9b08080aae690001008011f50076b0804e1bcfe400382510b4002a26c690004808017c90121a080480801999005110801008004fd00d6b0801408004e10755a8800469b280002608087dd0065ec801c080008b457e3c802609d91000040800823028458803c080001f08001fd0a5f3100744d5118000a029b140038081d5ff00040c804270c4c0044a0920e2f000034814a0800b29004d1880102748d8009009583800420802ec301c6a4800604dd7800c0,
  0x80263f0371b8808c082b12f0002808052080033d0175bc809c08030e50421a4805607a8b800400801159012a0880860c758e900000480841318dc009a05c4f0035c0ab82450000088048080033d00791883cc08055b1003d10806608013f300524c802432c774003408038cf00041480201dab74002ec18108000c0804a39000360801201c2b40036081173b003330809608030fd0005048038911554004808097f70003c4800c094fcc001c2cf3dc001403a834008a080010d08001d3045629004608007c3626484803025140c004a0800b11002d088010083abd70000d88072080016f525da4803c160a340002080135701a768800a158514001208011ef061b6080620804c330102d4803c0842df90003ac83640800679034d7c84e20803bb702c3388022080024105d6cc803008016e10ca7c4802a0800e2100312080300800d0308fe8080e65a72ec0046033c48004a08017b301811c8012b8d5700010,
  0x807a690199e0804208008050115bc801808005b33a6df4801a06afb8017a01e77c00a6080440b028d58801aa18a74009a14379000680801c81004400802a0477d400280804b0701bc9c800cb78ae4001e0801d8700202880140805f27001e20802e061fa4002a089df0001e08111df0002948044439e3400100801931000f5480122bd23800480801aa7006cd8802601abc4000a0975c8d0000188024080d23b004230805c08007512032588090080f8ab003fb880a814ea0800340800ae700c7208240080918500276084b0080006b0ccd80821c371dd8006c080554f001650803c0800ad902cfb8800c0800119034260805408c018d000018801a0800e75001cfc800402904c0018083454000e021d3000060800d01049d9c801802168c00880827bbd000204800c081851b001464800204b8f8000608d0fd500005c800c08027770029cc80120824ba70002008024a946980010,
  0x80e615000894803201e5d8003408047c300ce4080e020df80009a080c3e90004bc803e0f1450009a0bfc7c001852e6b400540804fbb00321c800208001e70ed0408012080817f000d9c809c081f90d0015bc805a01c0f0004c0800de56aea9880240800cb908aed080980c5660028c1040b800ea080685d0066b482a20802ac5010e70802813b7e00042209a0c002008013d901df9c8028080ded7000294805a5948b801f4080029301a630801203db0400240826f3500007c801208013ff0020208016082152100156c80425e2630000c0ff1c80030080616f0046c8807a0800eb90021748016080003d10000950a91b90074670d9000a892e06003f6041cfc00e208015cd004a7080241964b800bc0801c45019e7081d40801d390757d8802834d3e8000c080061f06b220800c0aa388000601e92400180806e77000ccc801e09153000080801ba7002cc08070,
  0x802d6105e1c080720a3db4004606a050009e4ae5ac00660706580138080033d0327e880c60ad62c0156104c2002b00251400038067010002a080085900215c805808014e3007ca480480805c510039e48054080095f2c604c80e406558c00bc081e671000154807c0800059080006b043735005402fcdc000c6f1d6400860cf73000220817c5900018c805c16763c000a4c5900016a2537fc0150080429701ca9c820a080110500840880f0080035508008690050c900160800abd233bd48002080d34b000d18801e08013d52830648010080015b02e4dc80d2081f26d000618804e051d8c0036405a2000660c41ac005608004cf01911880220800d0301e0848062082354f0006a0812c02a598020a08539410000348004081bded000684804829877c001e8cbc20006601b27c0006080226700100880780246480018080b04b00af3880ce08002c500872c8280,
  0x8a7380024080059302fb8081a00800805102ac0818aa5072c00b008031f700067c80400800683006d2c8032080408702990880e20800e0908a1ec803c080060703b39482ee08007730db33080900866cad0001b080260c70eb700000480ac01f344001a0845b3900011880a8080015b028eb8808423ac8000164e83f4001a366f20003c0802089003338805408005d505cb00800a0800ac1013a948056081b8bf0001c08028080005308003130c6631001a080024b08002cf00e5b50022086c2800028cfc44003008004fd18bdc4809a0801a030145e0809240082c05fe81ce40019808001af080026506b8510086080404006a0800125920a90801e080026903260480181ea23c0090767bd4007a08839e90000508012335ad40016080195b008ca080802e6960000608044170005bc80a8bd83840070080d36900018c8018467754000202f5300036080e80f000284804259b78000a00804e9b0021c08080,
  0x599774005804f164002a27fb10002a946b0c00080773840028cccbc4002a0804c2d00ca38800e0babb4000a0764b8002408004c700327080140803d37015e48807e080090500aba48078262fb4004008000ad08001bb25e3b5001808027b3009f0c8020080063d0157fc80b80802e5b0426b4806c08007573e922c808cba74a400661dc6c002b20624c4037830c40400100807f130002f480500800d8b0271cc801008105670007d4810e13cfb000260aaabc00480810fb50001348012080365301c910801c06fb580026080526100aabc800a1ffcc800665dbd6c00360800283021360800673cecc000c080027708002a101c98d003208042050004a880a0ace6d8000c6c6cc000303883e0001a04ac44004c601914003043809c001e0800c250881e8808a71361c002a08003a1053790800c0808e7f0001f8800e080055d00a4d4800a,
  0x800fd13c88a480500800443044cb48034624324001403a4b400460ef5800060080028d00c0c080028c6f2c000a0801949029388802a100009d1f8834800208003290c9f5080041b706800ba08014590a106480900801a7b002e44807e081a3530011b8803611dd8c005c0800d13006f2c8082b5f950041026d1d00118025bc001b203098c00123fe43800a80801cb702cf38805208027c50137dc800803b90c001608000590db558801e02c184006008046df00912c801e080084100ea90804a2040ac00acaea89c00420fb9a000120bf9ac001a0809a4b0008c88090080012500e55880040214200062080015d149dbc8054061e7400120801af3044b9080a8080065b0b4280801cc8c478003e0265340130081cabd00015c8024a009ec00f20807fcf004340814a0aee1402ee01aa700174080108714fc18807c0801e8f0921f080fe,
  0x802ee700814c807c08011fb40b324806c064d04000606ae90005408a899d00001880800c27b801380b7bf8008a0818eab0010cc80d0080170f04d2bc8132148bc00024bb99c80044075830001808000a7087bc0800aae3e1c006608008a560a9e0c054080017f00eb98835608046f9008554801e025db0010008006bb054270807e04032c0006431ef8005a14f1540008080093501045c800ccba8a4001e080164f01f2708052080444b00384c80a80800fb503cb7c820c27c1fc006ccce6e4001e01c3f0006c1b9478001208d59cd00001c800c29a0a40046080035f028f50813a0803dab0005d4840e08024d90d74a0800c0ffae8000a080050306ba548006080018508001bb028939000c08cd3000e621de4c001208043cf00a1e0802204f91400d808015bb06642c802a08e5ead000018801e08000ef080018d15a8fd000608009a34b6b7080208466b0000a,
  0x4fa88003605d5f400060800a81001ef080143ed028003c08085fd0014508046201bc4005008006c501c00c804e08004e112c338802a080a129004bdc80581a3acc014a42da7000567c5eec02d4045e0400cc0819345001a4c832602e5e8007208004c7007cac811e080043f08c9b880de0804b250043bc80200472b400763c6090000c021d38001e6fbf7c001208001af00967880e008053150042e8801013dc88000208044ab034e7480120801039017570803408010f1001c38801e080009d081a5c80241a03dc0006082368d0006a88026080157f00188c800612e9c00084081df4d000a2880f036657800460801a6b0409d481e80800e75002b04826408059e900a424806c0b5eac020a0802a8308ba38802208016931b5034800608000c702983880300974ef5000018804a0cf76c000a08083a7000510807ecafbe4005a08010790b85c08056081976900013c8024,
  0x1aad0002808011d10365a080900800139106680823c08002b3005618816c081c7cf0014d080081ab520005a0806f7d003c5c8184af5c6c00c29fbda0016c84a548000208003fd01142c807c080005308000ef0394bd003c0802c35000c9c80801b62cc007e0800e17007cb88040080015b00eec8803e284e4c001e0d18600018082d9fd000a7080640800e570030188072020c94003895bd44033a08022310013e081140f3a9800260bcd5c00a25d5bd8000c081de130002f0804e081186d0017fc8030081f163000874805e080063d044dd8801208016550282e4808065cbdc000a08000c513e5a08048080add50087f080ae0800259080098f006e1d00aa08001370324a080ae747e9c00a2080106901d60080280802e7904fbf0803c0839c6d00034883540231f00002032e8400120801c73000c2880060800b990907248022d1a01800620806f4d018b8c80180cc3c4001c08028750247448012,
  0x8089d1004634806613c5e8001e08003ad00ddbc803a0c2ec802720801f49045a3c81da082130000c080089f00ba38804c080107b22308080480800115080034702f91100060827157000fcc8060080274d00081c8062080b963007ba0808408012fd005408809a08c23c500006c80540355a400487218e400f00804025056a24806e01def0007e08001bb08003b3020ef500182930140046080024101d3e8801e0802f6f0aac7c8096d8def0006008013d900159080260800f074b93d480163b7c48000c039540001228a49c00cc129dec009607d538039808081af0002c8802e0899ab50000b480500806695006eb480b201cb180020128c9801b6060a6c000667f870002208068c500156c800c08011e7001284800c0800065080012502ae1d00b6039730003a06c99c0020101c5c008202c058001e08000950f1e24804408388bd00046c803a08003d73da7c0802a080020918cffc803e,
  0x5a2a0001245c3fc00383266240004abc0b4002a67d73000080351a0001c08008ef42a338800c08009fd680df08008080006102bac0800c06bf48003a467ae4001808885b90000cc804e03cb8800060800ed500354c802008001d301bb5c80460800241008bb0802a9313ec0012080062b02a1988054080b3030008d0809c12fe58001e0805afd00189c8048065664004e026610005008065710005f0800c080016f05a8f8872408001bb008430807210a8a4005407cd4c000662a8e800062e89840002080da29000428802e080137b0a9fa4805008026c30b314c80040801d75000dec801a88bfb00052a6bf6c00620284a8001805c3f8000a7ea23c0008095ac400180857a9700005c805e080629b001548809207339c00460801981007a888008082e87f000158804c10a2b000a22f3ba4022abb14e8008a,
  0x80006546f55480300f867c0096080636d01a520802613919c00640800329005d8480361d3ca0000608005d50a0e9c803e0a1e1800100821a31000d68801a08027ef00f3f4807e1f50b800180810127000e1880280800fbb31d68880b008013ed003638809008001b101d648803608001af02dc7c839a08201fd00007880de0800b150dfc7481fa20ba7801f00800347011208807808003a93ff2e880740835e31000640801e4307ec0028080007129b1348002079910002a0df964003608e272d000010804008015bb0054308024bedf28000e0801871032e948028025d7c001e08005d101a100806c0803dab01d53880260800c9d0069948004080a0b500024c806c08518e900003c804a5dcf0800100805da90230288026080206900c77c800653785000f602ecfc005433fa9c03ee081672f000780808c39eba802d008001750ae8088234093db31000020806008002bd080045500802100340800d3f011ad8800c,
  0x1dec2c03480804c15006d2c8294515dcc000c06d95c00027445d80006030074002a4805a8005e08009f710308c80680803347003fdc8042088c4a300008880d00801efd006af880920800209015b5c8052b996a0000e131aac0024c7f66400160800265006d50802a1e480c00264c799000662b73a4003c08056400c608000e308002cf026c21003a08000e513527c826c08dfa40126116348022c0820500036083d69700017480ba08047b1005730800e1902dc00360806a87015188804c0801ea10b5a70803808002391fa180809a03e55c00385b5194004014121c00060800c9d012ed080182aace000240be4880008067d3800a20807e7d005f8c80de0b291dd000008825608082b100021c80ae0801cc9000cc0800602862c006e08010934393888138080023b018d18820e0800de500c09c80e00800fd900f1648052080045d005aa8801e,
  0x8002bd08003f100b9150036aeb680013e08022030037c480c008b07c0328049434002608a72800540803cc7003940811e08002f5017a84800806c52c0024083acc900031c802e080e4e9005af08048080085f00e940806008000d3080038f036c0100cc0572280048081e407000948801823f838013217c90400740800a5701e35c801e0812d73001220805a08119a70022c48076080161922c9808014037948009c080014b027b6080220c8dcc000e0878cd3000040805a0800eb709bad4801208001b701f1a8826a2ed49401d8083beab00021c805a08107e70002d080b6080585b00244c8120080bd5f0001f48016080121f0060a88062082983f00026c800a06cc000008089270002a0800eb10f0d0c802a040778004c0803eef042cf0800c0801567021048800c0800f950ce2808074024398006001ad6801d4080250100e5f080d00804165000c3080140800c7303e37880220278340032196dc0009a,
  0x81dbf300008c80186b78540012924338011808012370d051880260802ce10025e4800a103c6800660c5b44005003860c002e08030cb001080805c03653800480801c4f03b6a8804208008cb0dd56c800c0579a400126ac058002a0939d87000014809408026ad00afbc8038081219f00304c8076080094911202080480800761100bf08090080039700489080b669975400ca08010bb002f10801e080038f006dd4806e06578801f608001b70106d481d4080496300077483b4080071f002094800e082387b000740801c08002ef0221e8801a091f01100001c800403057c00061f47c0001e080018d057b7c80320800a215f89a0807e032d1c00120800509004a808010085e865000060800c080055d00859880680a06a800427e0bbc001e08000c103d2e880120375ec00e20803a030056d0819a235e34005474d53c0004080013914b62c800208007eb227a88804e080269b0db6f48030,
  0x1daa4000c12e84c000a1be2380014080087100809080040806a4b008208805408002f90c1e008060040a4000500810399000160800402c95800bc082ca8f0000a0807806509000ca24af740026378d9000400808af100969081d6395bf4046e0805bf300119880400802080002032c8c00640801a87001c1480b4024b04003808077030002bc802a080564d00173080100800dff038370804808009a304a2e0800808032750078b0801e9bd0bc00dc080f5470004bc800208000bf043418800c08000a308000c1125b0100060800e9b01d05c800402afb4003808699410000a4804c0da22c0054087503700015c800c08c2c8900003c805a081b2e90000f0800c01da78000c089340002c088d7800040e0fa0000609e697f00000c80382cceac00be0808c47000f4880b4080130701a5808096080968f002b4481aa085200045e08000ef05e9cc800a0bb7d00002,
  0x2f8440020403b64003a0264c0014c040478040e0f93c4000a0801aff05b038810264aab40014081ad71001e648004080dd23000414800804ebbc0076053ef80002022a54019808008211bf47c8078100006b3c314c80aea204e8004e08003472373d4800690e360003656fb3c004c080078d0096e48018413dfc000859fd1c0034081400900093c80c007670400684ff86400487afc240004300fcc001e0800a6f01b630803008008f9006f30805a080652f000d8c802a08021a1001f38805a032c64002408003e508004c100a3d50078ae9b4c004e080f01f0068a080182fa1b0004e7c29b4050c2905dc01500800133298334800a0800bcf197658802a0825b1300021c803e082f42900008880160800c5f89532c807e080023900f87080080814e750013c0808e08048b90065f4806c0802969000894800c92b0440096145cf80002,
  0x49eb3c00b208000651a5e00802a021f24000c0800e6b001a94804408007cf4472848024085add3000044802808003d794a61c80180801ebb0130d4801201d6a0005a020544001e0802db30110d08008136d6000040643c8007408041b70011f0809a080ff65000e1c803e0800f53007780804cd62798005a0801183006234801808002e343c44c801208003c7003d208044080017f048788802808000e9080051102b459006e06e1f400de0a103000be0521c4009c5178b403d40398bc02680812dcf000dec801203d3e00008d1731000404c6a10001e1ca7e400600812b7b00021c80080951ec003608000ef07658880522f41d400aa080094f505a2080222b6f44001e080004f3b05e080860800dbd1c6afc802a01cb40003c5a4a7800c6088875300004c802e029a60000e0882f8100005c800c0800f0704fc848004080008908000a703e6650002971c600016,
  0x72a140036080010d08710880fc0803215000d20803e0803d9d003d9c80be05a5b8005608000b508fbe4800a0807663000228800e08dab4005850913c00449782e4002a68000028a2a82c08208007e100a44c8068080074f56f5c480d609e28000843f72a8000808078a1019b08802208006d9151af480622685e000d20812eed0012d4800a0800b99235848802c0800f6b0ad210805e0826a8f000f6c8042143670011c2199e80022119b5c02601c1a7402460aa0fd900000881ba0800f47192384808c08005f350f05480100805b97000384806c10efe4005405369400081a3f24001c080700f001bcc8042080597500d3b0802c0463280028080013984a398810a4bab740064082ef3d00042c8068080089b0021c4804814e7cc005a09ff3800780800e5960d8588052080032b005ebc80420802c77076e6080a40814cc90004b88016194034044c0833a8d00005c8198,
  0x80467900048480180e0bac0078080acab0008bc806a08020e7000de0823c080e52500746881240805639001ce0808c052b3801506d46680070080030136553882a203cb3c00180c8c5c00460837009000378803c08a7b630000908066084231900029480140761ec003c8a93140090a6b394012a080025f015ab08030081f2710000f0804ec9fcb4008454ea84001e0800eb10816f080440848cb9000098804619b27c00a20450d8000e342c34002e080009501e5a080500800209080064d0122010066334ef401fe08031c300177880283639d8001a31501400109376d4001811c4cc014033f32c002a36e1b0035e08036e30603b481e20800a97158a70803a2c355c001e0cf060000808011391abb7080c63b579c001608003cb2b9ff88008703ec80046080013d46269c801e0802fc3024e40802408004bd00448880083508780052,
  0x800257064890800e18e6bc001602bf38006c03981000141332f800122c3ef4000a08005930530708014894b08000c1a2c90007604734c0086046df800180f83a800160800eef0c114c80480420fc00440b46f40052080397d00eb2083d20888aa100003c808405291403260e5d48008408000290f4420800c031ce8005a2591fc00c002b06c0004626c94007a6a3a38003608bc640004369e04006e30de68002448b800003c01c8f800281529280014081516d00301080600a5230004601a16c00a20802fed00228080206dcac0002893cd5000321c81c4006001f52c00cc080ae6b00bef4802899de9c0012080005903e040802601e0dc005e08133bd0022f88018b58798003208159ad000a24804256c260006a08129d9000ec480bc,
  0x2c998004e08058270003f4802a081d9c30002f88034080019900ce10802a08000d30800515015ad5007e1a5a4000e00803000006080122903d004808a08015912187e080ea080510d000364805808000f1028a648122295ec8002a0a2c8c03a855223c02a008101a500017c81020af990001808ce0000d8080783d001b70801604257c000c127854005a37beb800440d02500004080007f0331c8803608016f90de18c801a0af838002e08030010047f4802a0807bf10154f88006d21aac00061c5c60003008155b100090080320807877008bcc804805443c0004080158f0064d480060ee24800360800209104a24806009c927700000c8224080015166da9c8534100dbc003c26e2a400a003321c0032338e0000400800065080010f04e18100540808db500c438800c08004d505cac0800e084eadf0002a4802a01bfd000700543900030080143b0fd4d08030,
  0x8037df0009c8800a08004eb00b01c8006080006503b9e8805414ed70010e03cb1c009e9bb58802b8124f48000c1a76b0001c08001b1067ba880140800f2903c6108034080079f0d5a98802608005d16e335c80101e73440006361f50005a0818ffd000564803608008db003c90801808044d7001b608006036f540012080055d004f5080080407e000160813751001e24804205e6b00006375e340006080028d0dcb18800e080010fc8cc8c805a0800bc399df88806a026c640054080fe1d0026c4800608022bd030fc0805a080224f017bec80261b76c00004083046d000948801408005150e8f9080467014b405b208000ad1d6be081740800d2d05a498803e0606a40010080002f5c7984803e089e3a100002080060813561000704802205f3100014301d18000c1c44b00010236a900020080028d021ad08024031888008234ece40024080060707e174801a,
  0x800abd00b9dc805a75c3a800720803a51003f3c81401520bc001c62436c00140544f400120800b15052b70801801a980004e04c22c003009c6bc000a0953d000180801a2f000e40808a0800503007efc804408070c301546480b8081507f0000fc82de08011fb23024880ca2c2c5c0144089dfc023a080d63100091880380e1c5800be221dfc000c080f257001104800202b720004208000e501becc802a17b228003c08075a1017dd0801e3da3d4002a08014bd00790080121f80bc00340aceb3500000c808606fb68002a08001a36d996c802a0805e13006ac080280802e7f0229508014080273709afb8800a08002e70fe70c801a446c00011808234f5001230803c0804d95000d0880780800bdd00dab8803e0d5f5c00160f87c0004808005270076b080aa536fbc0030080392f00046c80520230e8001408205390000b081200a0ef1f00001083cc,
  0x80023b3ec184801e023f10003608b9ae900009c8012519d20001427bfc8002a552ac40048aa53c4001c6c2acc0066d801b00062087c13f00005c81cc0820f5700033c83620800101148f90800a080077325f344801404e9ac005408005f30e7044801e1ccf70004c6b1f780050064b0803245ce7b000a2080030101f15c80280800f5300159c801e080170f028d40801a080011b08002c500e68d005263f4c8006002f0b8001e0804f67000a5c800c080033b489414801e0d83d800a20801db31727f4802a47d3000012044b8c001246f488000c020ca000600532e000840950880030074988000e5a32d4005208107a100355880260c370402c2bbc908002c021a90005208004690d190480140800a75bbcff4801c0800af30014c480d20800b1b115308800c080028d01c3508012080061f004ddc800808002f9530f0c8028,
  0xb04178004e086210500020c806a081ef3d0000a883b00801a23008e78801235d3ec00122829b000040801e6d001878801a02fda40024080b70d00b4bc805a042d48006a080385f000744807226de400060080009508000b508160100260cf19c00240800107080036d01b2fd00906d7bb40060080c01900065c83d0608b1400a808152c9001d64802003c62c000a1204f800020b6a64008212dbc0004208001a301115480842a51fc00440800d7904d974801e1c58b000d608004a9004d7c80120800dab002760803008000612382c0803e14e114000c08011a534f23480660800095022d60823e0f1854018803382400dc08097f7005f6481acb28304000a666e70003c2411280006028b6c002608002e3036520806008015430d982080540803b9b018cc880340800277067ef080140800dd3001528801c0852b490001b080063ffd74000e1b84c8002e,
  0x812a370001b880045f826000386ad6f000582d3540002008005030192808048080094f0039b08094080092f005d48802608011d700214c821c0800a1f005aac80843db814007c08023dd00642c805a031710007e5b640400320389f00108080051787526081201bb26001fc0805f35000348801814da3800560800089021f5c801608002930074a080064c04ac004a08001330199c080123c931c000a2271a801ca2fbd5c002208247f300051083de08000b503a62c80300224ac002a080f5b10006c0801a660524000608001d303cb808042080085f0265ac80ae080032b3249a08100085a2110001e080c80f41f0000a4468bc0002229fd800a8531218004002fd48001e64b12c001408073bd01bafc804e080292101b3f880302b82480078080035b0042b8801c08000fb0191a080740c2bb8001e080becf000634802805c5a40032,
  0x6930c00260c5e48005a101b0400404cef5400660800e17023a18802408000430800119066d51006201e89c00e203277801323dbef4002a038c10005c0800db70175a8801008003fb07d4d8803603666c005608030590136a0800c2033f8001e080007f01c594803c06e91402e2080074b0073f0812a01cf44011008016690ddf548040080094358545c808a0805683015ca88024080359900420081627d5854000208038e1001088800a080586f00041480ba0c3c300044026b480084080017b51c8e0803c2d9da80004c83a60004a0800593085294801e08096650094d080069758cc00220800dd301e180806008054fd00ffc0808a0800ae5051264802a080368f001308806208004ff03f94c801e0801f0f05708880b24aeee402ee5edf5801927202c400624e98f0005405580800b844a0a800720822c4300084c800810967c001e,
  0x800c89007c988044081567f0000d0801c08000710219a880084798b801061c7c94005a03a3680008bace78000a07284c0024080018509edb4806c0feba4005a08008590055b0802a0805a4d00480c80120802e93002c5880d407a4b0014a19f64c000a08054550079f8871a137c7c003809250dd00001c800a0c46b000020524a40046080001708001eb6ef0a100da08016cf002f74800608b0a0002e080078d017dcc8018080206506ed9c803c0377dc0008700574003c9f40c4002a0a0e40003012a2e0004c4771c80024199080001267d154001208002233b13488002732194001c02001c003c0802e5b00369c8090084d44d000354805008840cd00007c8042080193109fc4080826767f40266026f3002b8080002b08000c1bb940100d0080e375003120803e254e3c00341364dc000c0822fc002c081d1fb00047c8034,
  0x8017cb000f7880840800185d7e4d0801a08016d30032a4801009332c700000c803c0803b9b006ef48006061b48008a0805abb00ab6c802c08073030006ec805208001a304c1888032031a8c006a08019790086108072080020b01cfa48018080d03d0006248050080093503bd7480ac083c17500030c801e3bfda8006612b8d4039002aaa403ec6cdbc4000a03c990001e6547d400844df5bc00323d9b6800040a23c0000e0804ded000374801e080107b3d27188006082afb50004948058080f29300101480020805689007718801e0259dc004e0803119000a9080100800a81025d10801408044ad000ec88060080363b00281880d8080ccd10003988016080008304416c807808295990004bc803e080107917438081488c583000201d3c50034ea662c4039c083118d000a1c804e08031030282408006443534002856c9dc00682c191c001e08018a700a0888024080317f002830804c,
  0x80112700f64c803008002ab00f32c80162168b800140812efb0001f08024027038007023c6280080080134f0653d88118090fd8003c2c010000680801147008bd0801205c2b40160020b8c038c7e388c009c08165f70001e481ec6b59cc010608016c329ef988012bcae9400301082dc002a08023bf000b40802c0801afb0034d8801208f083f00002c80160800e71001ff8801e0803d2d00a824801e080063d0e0ee0800e4dbe3401080499cc002e08473f5000048800c08007cf0fca80802a056cf4003e084c8d9000250804c08026650018d8801204fb24003246d3f00018080397901552080d00800e5d0387c0801e081049900021c804403e08c004cb1288c00e02c86dc04d42c53fc03840800b8d19dedc80240801f9900850c801607c680001a08029f3001774800c0a8dcc002a0a81a000340805149016368804e1546440012,
  0x8b8e0b000030801a08029d702d854801009687c008c0382dc0024085bca30000dc8034080017f01bdbc80620500f0002208019c7000e3480380814093002314807208556af000038808a080aee50004dc80580801607000a8c810e08011e702c088812e08008510fea1c82cea34ee0024e080403100062c8034080ca0700615c803801ad8c002e04aeb0000808000890800101174881000c2329280076b3b7340006064cb00038832900000a0827d97000cb4808a312bb8001e081a5f700018c803e2c49e000780c97d000d0842a3000445a7f58001c0890aed000090803c08019491156c8803e0804e0b0027c483ac080093502a24c802c01bba4009c2bc33400fa08016a900b400833c0805f5d000288808c0807759003a10800a0800c0700fa5c800c08000bf0a02e48014197b34004608006b900cd50803637a91c001e08008230072488008080110b09e0c880123081940018,
  0x801727003180805613a61400dec338c801866643e401a23674280242080050b0acbec804608024df015a3880de0801597002904801408008cb0692e4801c08004490046bc805c080a6d500143c801e08083dd0050c880a2080125f003ab480640e4a2c00b63277700024080337f081bc880047acca0003c11c5c8001e080dc6f002c6480ec08005110255bc8066baf788008a0587140016080c14500013880840848a0f0000c0801a08004c101ad4c8054080259300847480b2556200014c28cb6800d8080202d00c2d880e4048430037c067098010808829bb0000d88006081423300012c800808002230d1ddc803408054c500585c801208025430b8440802c0a6dda3000008803a084b1790001a4801e08006492b28e8802008001df43976880300800f3104800880b8080dd0f0055f880a86726d8003e08383810003c4804604bbd000f608000a3586bb4806208009ad0c9be0805a01eb14005e,
  0xbe3540108470f8c00700c0fcc007e080b4c1004308802a080357b008334806208015f7221e10801808016cf03e4a0800405e0f8002408007f70eb4d0803808032630069a08054037c28003a7d0cdc002a28d0d000060394a4004e10000291a23c88048d550e8002c05d2e000360802359002dbc80420800a67002830804e0803d0d00227c80b208001b13b4ed0806e41b784007603aba8006808064210029d880f0080039731ed588132080fe6300037480a6080076111c3e88050084c8f50003088022080263b0d9c14807e08001670381d880f60801bd705f58c80e008012df0661e483600d268c00168f02500054080a5a7002358803c030f9000180802cad0131408020080009501fb80803a1ac1e400b008032f90169648046080ddab00012080080805e0700f530801e171d24000a08009ef279240807808009890030308188080062f58eac0803c0806a910085a8804608d864001e,
  0x8120f5001ccc80100800e7d00f474800c0c609c000208019ab096fe0801808001df018230804252e1dc008202449800080823f770000b8815609f274010208041bf004778802e0815e39000144807a08006d32145588004201e100104087f74b000038800a0802b5502cf0480240b502c008426a7d400a2066a20003077c70000140871f8300006883a80d1e78016e35204c000a080005908001330df399000e080329902b204801608079cf00573080c00803605001d70806c0f5c5800480801ecb0edc488014036dc000162e83fc001e0800971005b08802c0800679027c808046067cec006044df0c001e3bae58002608146e90037e480061df3e000be4e4cd4000608004190cf5b8801a020f44002808007ed00e1b4800892a32c0010080051100b55c8072026b80000e08005a77ebf148046080071f002028803005af7802d23d2bfc0420,
  0xa0d28001e0d7db400080800fa100d2f4803a1a8a88003c080ec1b0028508078081611d0003c08002340b940012080188518d9b8802801c188002c08046c7001f70801c01ae380096080565d022f44801a029a2800cc081a40004208013910174a48156080023b0900b082460800a1300b6548028125cf40128066bcc013006d28400380ba7d79000004800a61e48000240800de71fe858800608001616094ec80320807eeb00c5f8808251174c000220d740000a080052936bdb4805608003c700670080a008001a32b92c0808408040bd00cbe880b40801087003b10800e20a7dc00220806b2d001bf080d208058d302d36c801a0800acf23537881a20884ac00c6084b0d100016880021fa05c005a080efdb000250806643c1cc00360801127005978845c040ee000400cc4e0002a08001af09b7e48048080ac93007d34804e080006108000b34471e100a80801acf008490801a,
  0x81239d000190809a0800125020244802415282c00a22598f0013e08001d300da3480de08030e50267a880240800dc700a29080060802f0500117c8056259c4800361b602c00600800ef90261ec803ca25c2400180e92f4005e0803af3017058800e080092505fffc812c08c4e7900002c822e08006b900d1d8801e1ecbfc005803efc4003c13634400380801843007a8c802420e66c00ee080064d00dc80803c08190fd0010f8806e08149050001fc806405442c000c08030670218f480360800cb50860a08026080b1a9007c6480d80221cc00fa0838a1f000150810a080222b005d148006205fd00034080048b3715c8802a08290ad00006c80120800c7300acb0802a080100f1290848060080040f1dde04806240b60800340800b570013b0806e791f6c021608010f3037388840e080238300110c80100800eef002334800c080010107e57c8012080ef93001050800c0800061080022d04f21900145d73700004,
  0x148f5c00200c25fc004242a1c00090080457d03fc2082b00d674001d0082188900022080ba2e2674005a3e0378001803bb880094080202d01b1e0804e080008b01bfe481b808c37b500001481020800d2d04c6f08010080014b4b1830802c080051b0bf408801804a0c8001c0800e7101437080545f1eb8004a2615fc00480800067061d14800c08002ab08005db0080ed00520b20c8001208054b300330c81880834a6b00061480f008139d50000bc803c91d06c0076086e50006e83003c0082356a30008a32aa8c022a0803dcf04d0c88046080083fb8395c809208024a100c5a8817a2843ec01ea125df0001a03013c0006080d0a30001908046258a14003c082e8b90000b4800e08021c1002390800405d2580060da2968022407d900001e0819df900046c8010084decf0000848024091b3c00e60804a7d000d308006080b38700017c805a,
  0x32245800a408028c10c3f2080fc08000e91c4be8c0ca514f74001a080545f02e3a0805e08018a700c53480125a30c00014080181d005848805408011d1210d7080460802d7109ecc48356080078d017078816c0800fad149fa0815e0804de10013f480ee0800c6d0081d88068080cabb002068803c21e200000413ab38003208004e100308c801608005bf016698801e031524001e744870008a039474003808092cb00a81c81a8080366b03f81c801e0449a00014033d58002a08006a106728c8028080018508001cf01647d0032082daf7000050804e78d77400660801e0700be28808208009fd002f1c8102c4adc003fe086ca4001e0aa488006c4c01f0002e0879fb5000054802c0888f2b0000ec8054d4197c003a0800ad90023a08030081b41500030080ccabc828003008009f5016008800239c91c0024080a0f1002714805e0828e3b000c00809c0800511042948807225f9ec0030,
  0x81dfd1001698808c080d9810020e081800801b23009160813882199000040802c93024678837404e04000160297cc00429bd1b0004e8e1154000c0810f6100021c80180897e4001a0865f170001b8803a2c993400d20803865001b60802c0802c2f0008f8800c0801c2d0060708118a4bec000906bf9a000020ecaa4002a0801cf300236880160800cb30363cc81dc080004904624480640c042c005a0800c61092298801208005170043a4802a080027782b810805a04c734002c14dd2400240e20f4001e08000df03aca0803c080735b0002a8800c0801aff0008908052080275500ae3c804a1f34d800540800aed002410806c0801a3f0bf9c880488b3a3800584e2e38044408004c1105ff080c00f1c5000f608001c1010464802c12c7840030080036dcc42ac8016c31500009e0801af301f574801c080163d005e748026080bdef000740803c080577701f4f88010,
  0x9341802260800883b8b12c806e08042dd00677080660a3834003a08001b7011fd08032b3f3e4008a08008c300b3188016080080511ff1c80180803b110127a480307f329c01040802a650015c48070080006108001c139ef9500fe12a74800707fe3d800ea0c6abc019403070401920248d80018080338306d1a88018080201b13112880221d4c54002a02f0a000720801021008c94807a08177b50000c8821408003f5079aa0814c08030c7006c288030ad2f48001608022e1000fe4804e0802ed30b24a0802a080ceb700276c808a08db215000018804e0800d1f011d3c800e876740003630c434003408280c009608005e76c4440801202034c003c08001bb08001df02b9a50122080013d039a6082d601a52400280804807032e2c800802d74c00820800fd3001650801a08007eb565dcc802208023c50186d880a8408198005048c5d8001208037a30503e480340801d090e0a9c8012,
  0x80178d004f54802408020ef03529c8010080010701550480080466940096082ea2d000358805a080de4d001f1c80e2080652f0009308068158020010033cd2000a80801517002070803801a260027a177b94011408347d10000e4802c25d4140006080020b2981e0801608003052cd2c480680f26ec001808022f70c9844800c92f2ac00300884bb700002c801608000293831f0806805d2c001126c2fac00560800c61001ab08186080263f040b2c80ba472cf001fc25a8680042080d02100168c80243c1284003c28eeac001e080055d045678801e08002230bfc348054080aceb000a448050026774001008010390a83cc802019e87400066f2e88009c082027500031080c608000b502710480be08028d5000c4880f20816e730009bc802e0e107800504b00c8006445d62000120800e71013014800c05489400180b5d7c00c603e3b80008,
  0x800409029184824e080357100fcb883ee0a0027b00000c80741000025518ac480043247d400560d1290001808007db2ef8a0801e0818f1100011c800a080067f063ff080a80806e89001500803e2f03d400a00956c4002c080059f00cf7c80180800595111b8c80b20800aa90018d88018080084138f328800e05ce1c0036080224b0276e080661560dc000a2a054000126fb8bc00420800137041bf8800ca7fd0000fc0827e8005a03a2fc000208112210000d0802408000ef080064901a519003a12204c000e0803533006c0880ee080161301b594817a098093b0000188056775d74014808d9fc009c08e14c049e077cb8006c080003dcb0ee080500800065079e8080040845d6f0000a880fc08002570f0d80800e193d8c000608000a301aca880120b923c001c36ca2c00020804a45004288801c080006b09b640806e084f1c0048080614b0008bc801e0800043080004f222d590006,
  0x808003000cd08004088f9f50000a880384a28380076d729d40032080016f00afa8801e2c882c003408e6d4900003c80480261fc001e082282f000558813e08003b300b25c80364ca1900086080110b003104806a10ca10002c0d8fc800222d32f40008c9a52c00180e7c4400240800119128054808e080082903b19080a208004cf01265481021790b804c20805077000bf480200346b40024080518f000e14807c08018fd000edc802088603c001808001cf014b34804208008bf001970800604423c001e08001cd007fa88012034fb4003c08003ad0a2fd4801008273a900051c803c080007f08005f30328bd007401aaf40004080587b000f6c803805b39c00c004864c0010098997d00000c80322ca3700054032d38004e0800bb901214c80043f6d5c005a08003fd003bd080080802b3d003c208024031e880028640ff8008c0801d4b0009508046,
  0x800be91c1d188042080096b003c548032097fccf000010804208016af006db4806c080abc10002d480102f91cc006e1552d80004899f70000208020e30012f4809024b2b40004083488f00033c805c29711c000608006bb29d8808078080406105acd082a608009f700a4e4800a02b050003e037c6c000408018eb1ae29c8044069de4000a0802fb30017d0803e02020400e2080076136dcb08044081da0d0004a885a00b81080010080038f007ed880440800ec3001960802808001e70800295028bf1000c26cc2800800802443014d8880100825b050007388002080036d04b94c801c05c31c005410b7a4006e080d5b50080d8809608000bf09b264801e406210002807f4a000802350a0002a080052704c24c801c082b0e50004748072129b1000121d48c400800800515037604804678ec4001080805395010170809208002594422448462080067f02538880ee0802ff5006b94806e,
  0xd0e3d40018130d2c00600811e910001dc805e08000e908000ef57bfb9000e803b3c00163a99500030080122b230bb0802408079670042d8821608015b504d58c8062080015b00f668821a096f61900000c816a11d2300018024d40002863ab30001ea0212c00d21cf71000c80ace80005e080018d08001a300a2b5026c02f734003408f940300003c805a801ab0000826dbc000360809ebd0026ec800a08005fb0140408012080299b002bd48008080071f00519480ac08005810540248036082c07b000c78812c5ddc50001a628a54000c08042f100a844803c080dd9b000dc48094080bb6100396c8030331c4400600801b2517ea048062083104b000860802a2bf16c000a0800da3002958801e050a6c006e0803e77004520802211870400840227f4075838593c0064d0a0ac0014080313900571c80b8080125f009e4c805a195e70004409cef430000088028,
  0x8d0d8005a199adc00500820a95000ed4802e0800ab500af9880900801223000eb880142a7660001e0a6d0c004031edbc00780fd7ac007402a0040214406f8c00122b554000540928c8001e09684af00000c80a808289810000b4815c0269dc0060380184000e08001375cecb8802a0d2adc00a80713ec000c08004eb01255c801208011c501d3788042041fbc0100081c445001554803e080346d000d1880a82c12a800402289a800129e709c002a28cd700294080b1310003a8806e39c2740006080444b001cc0800a18e73c0068602f74003a79e6a80014066a4000a20c8114007e03c280013808547ff000130819c0800115080033d03f10900a409ce3f1000010807c0801faf0051788024080139d2b9290805c0aa1b8007608008f503150c819e8d6b10005cc3b3a8003608011fb01c10c8024,
  0x8016eb009ccc8050080a0db0006f48018d463ec0022080040764080080ea50871c00020260f8000a02184c00060856975000258800e222fd4001c08411bf0005348006081dcab000228803c08006070035d080180800cf702d900807a48eef4004ca4e9bc000c08f1e40102080002f19e67880a408003378c68308004d0024800ea0875007000084800608046c7000d08807203588c010e080169f006a9880843491a0000ecf59d4013001c19401ac08000c5022934829e0802969000870800277713c0006164b0000220304ec003e29d04000a001d70000cc08ed07300004880320b7d16700000480480801feb016fe482520813d3300347080040800df300c138804808052130007088008080155f004b98800608ea77500002c80a008084cd000204801e83262000120800bb9008934803808089630001e4806a045d38000808003d7076e98803008025f90144888058,
  0xa265400b658147000cc080199700b768806a080b23f0025bc82240ee5140004a95654001a080003b0872e080340812c1f002aa88036080ca4b00081c81583a2b24046c0803bb9002094801e0800011673068804a080a7d700041c80300817a8b0001fc80de07ff48000408003050090308056080099b00296c80040822c7500015c803e0800f5309cd6080120808951000c7480220800f7f27b23880600200b8023612614c00c4370d34001208032c905f3a080140804fbb010be88022b8cb9c000808000bf01c69c8036065038007608008330084b4801221c528000c322b9000bc080b22d0025a8823a4e596c030608024cb03bb18802e08002d700a5b4805a08079cd000528800e0801421031ab48042638cd8000a0800a9f00ae9c803c0802a650152348018022af4007e08001a5016cb080200802ba9018ef080a20b5e34018c9a8634000c01d71c00307d17840064,
  0x5296e000380800f95001c308078080008b08001eb24f8c1003c08016db001088802208014a1000aec80320800b2d2d2fe0801c0801e2b0082c8804a081bc55000754841ac684e000360801fb500881c8036080281b00069880580801d390eeea8800c08012af05bb00806e080101f03e30c800a081040b0004508092bc5604001e0e5fd000d2128dd400181be9540010095cc2900000c801e080006d08000c7787681003c03e4a80042080037701cbb480440591ac00ac30036c002402897400206201dc003008067e50063ec8012080642b002018808e080062b22509c80440a32bc0034cc6564003c02abac007a06eae0008251a32c01c40802f6f000bec83f008004c11fb5ec81720800cb58433908030080063d1a5590803e08078a10139548042080082907e0708046082c0570000fc801a09d0f0001c0800119bd6588800c0801dd7025ce0801208008c3ce163c800202a098004008000bf091db8801e,
  0x885447000150800205dbfc00880808af1000bf48048037ecc0002091478001802abc800221d85cc00c6080026b08002c50062e900e60821cc02c40801afb00735480b4374134004825d014003c47d4fc00300225dc000a35faf0002008011fb0191908004081af690013f8800e080157f0dfcc4806a08390d90000a880540802e070050108186075ec4000e080597b0117b8802808003f5041cb88006b5aed40036080358f0088808048b980b00018080044f005ac08032080152903dcf481122353c8019a0821ed7000404803a20d4b0003008003710263d080026624d40070080558500473480e44c76c401bc30978c01b20804a03004d3880b4069bc00004c32d18001a0800c6d7e437c800a0800a852ba6d080ea79f3d4002408b8771000054803e2678980018061b88001e02191400e2200000558d5f8803e0836d330000ec8046,
  0x4b44940026bc9f080048086a5c1000038801e9dadf40024098984009c022dcc007608006f7066c3082f010e670005a080094901b94c80300800b23021af4800c080317300205c80220801ef7000d80800c080036d080040f010339001e081b9f7000474807a3d11b8006a0c4e24001a0929cd10000108060183ad00070087085b00009080200832191000130804e08001bb28e0ac806c08009c720ce8480160ff39000620800241080044900f60501a408018ad0057bc823e080092501d5f8803035ed580008213bf8000c08006531a18e08016080062f0028a480c608e92ab00004880780806d25007d88800805d2c8004608006170e3f1c80020804e3d0007e8802808069bb004788808c066bb000300761b0000aa9d1fc00481898ac009c04d5a4003e080025f04f2b8808a0837b01000734806a0e1bd001a0080043f55a0f080040800a990020888032157e64001c080325d01eb1c801e,
  0x2d818c004e080006104e7a0803008001bb02ea00802aa1345c000a0820a3b0001688036080010f08001eb013df5006208008230025d88006b6e1ec023408008510add1c826808004eb00fb1c800e09efa8001c0805a85000ff080140800355792ef880b201e4d4000c0800f7f0ee1c48440080b9ef00746c8016080009d0800115258781005ac04d4c003c084fee900003c80140800f0d00175c80340c1224001402027c00420812cf70005088022080031d008c7c8020086903b0000bc804c082b19900021c803608007ed00237080300bf2b00020080066501d050806c089bb800c4045b1001143ce65800240801271003a20803e1f75b4003a0816999001590802608081bb000bb4800a08006f1056cd0800209946c005a81a858006c0824d630001c0800417146800080803fcd00255880480801e490158188058080006d0800089088f690044080005307a96080400800935203e2082940800e590c2d7882a6083c48b00003c800c,
  0x7e7a00024080101f028208808208004ff01629c802c051d3c0022080b70500aea881b808424802da1b7a7c01a408007eb03090c814604d500001c03c468003242c58c001e08014e308c1c88024080dc3f003560802a07752400460800565255300806e7fb0ac007608000d308002b30496f9000e06115400420800e210117c8800c05b18000460857dc00680469fc00940807dbf0025ec8012081ca5100025880660479f4004415fcd40030ddbc54001637e0d8002a0800d875f24ac80da080052905f69080ae0801169001064801c628f4400c6080041b4913d0806801a000014e1242fc025e0801c4509cb88810a9e82ac01cc09fb64001401a9b4004e080002f1b7b588040da47c8004208014bd028254803c08117130000e480180801f01002ff480020434c8005a08007b5006754804202db900016160b6c0014,
  0x800bf531d0dc80204c618400960814ee50000c88066099216700001c826808002bd080037100bdfd01d0080205f00172c8468dc378c00121ffc780006082bc03000094803060cbfc002a0801091001d48803c080035b009be08028080092b04ed50801e0836be90002ac801e2d3af8005a080aaab000234802c055c0400060800943002c00807c08012fd00169880361cbedc000c01b96c0012080013300dfe0801e4b5b4400080805cf900508c8004080204700432c8060488d840030080094d0018cc804208111730010988012023c3405de08423af00005880040802291000a80800c080352d017ef8804816de68001a080fc790028348006080139f0402e880100806cfd0036d8802602a25c00161c6b0000a40834b310001588006080016102b96c8030083ecc50000bc808808007c3937dac804a10bab80174080109307724080be02169c00362d8c88004e0359c400f00857a430000fc803e,
  0x1b0e38014a08004c700d65480060703a800169c309c005043d0b4005208e4b4100004880ce022aa40004327d7400060800a8147b7b880c0066fa80068080b53f0033588010080b9150003488044080366d0112d08010080007108000a30279f1010808006534a7000801a975bd4006a265098000c080063d09c7e0807808027c501eb708012080029504c644800e0227b000180802fdd01708080a2080003d08000e3359b0d0220080326f016e6c804e08001070728a0867ecd47e400060800115971058800e08008ef00cebc8024077dbc0036610c48004208003b9147224800a34f350001e0808f15000ce4804a0929325000020803c0ef6980012080bd9d00377c80162c00e800380800bdd003a48800c081ce730000b080243db028002e877dc4001a23e448001c086476f0000c0801a081374b000ff480905916c400225d48d80060080c149003fd8805608010a5000fd48004,
  0x1a628020008008db5a01188282204bd4001008005810136ec8014164a4c0018a20614002a0a371b5000008800612bccc002a08087a10094a8801e1701bc004608008538f49c080480ad91000260d84e4002ec91038002a08011590aeaec8086032798026208000e5080032b07f05d004e08000b308000ef6cf439008a082cb1b00030c80a20800065032c1080260808843001acc81065b2ee800420801f970069cc81c8080002f080011b0f19a5017003a21c015a0800a9f02b3b0803808038d5067780803a0801e0700504c80200833b9b0008cc8012080024b042cf8806408027370258608014081ad070000e8800a111f6c000c0804067005a0c8036026d6000380800ab500ca10803c427cb8007e67b754001e080481301220080400800bb900468081820800259098e5480ea255d4801de0816711001b5480e408383590000b48018460734003204dd700004170b0800540800a390142e0817c,
  0xd9674001413d2cc001848c80c0054083305f000274803a096d980026080335b044b548070047acc002a0800d0378c1f8807e08007c92393c4805a154e78000c985bc0000cd753680008080b82d0006b880344842f000920807c3100098c80e80800cf7001e3c806c0500f40098d1518c02dc080031302ebd484a208000830b5fc8801485aab000040d7b98000802ad28001c080008b066fc0805a0811b210004bc80c8080038f684274805408006ad009044800a0db6c00030080109100852080440801d0917af88804c083d8850000c0806c0801675002b68806c40f470002008001e7018c50804808012df002b408024713068001685fcec006224abf800220f116400ba080013908001eb0f8bb10392023e940028824124007208030c7000d68801462d3700082177e04000c080074f00e40c8026087e4800b80800a3103b4d88060,
  0x5805fc03d83d7a3c0026080006b0800611049c61001208111e90000dc801e0805f3300988080126f937c004808014e30060048016083119300006080500802a5500080080280800257050790803e16e95c004c0803c1100812480120805d3100118880480855129000078803e0800059225b84802a9ed058009611135c004608205ed000420800e080032b014e348024080026908002ef02180d005a7799980006030e6c00700a84d4006e08016e504568081900801fff000ba080e6144b5c011e0208980054109c50002008006236110308054467fd800220800dd3546e7c809223a9a00010081d86f00024080d208edf4001890d50c02220800d8d62b818827e092bcc0006da80a0004202d9d40040080110b041844800e032600004c0800d0f06d9688024021060001408026ef06221880600800059080047f0b49390046085edd700012c83920801d7d0008f880420b58ec0004,
  0x8313550001e080ae0801997056754800ea65898005e64269c00140802047038d64802a02cef0001e0814db300013c8024ca565c003408005e7004cec806632581800e408003ad0223b08050084dd000fc08f3a03000038813e9dbd1c013e030ca00030080a4d1003f8080e808005b31f617080260ef98c040814981c0022080031da0d1f0801a08013870011e4800c0810691001e4c800610000957f96e8802e0ee3ec002408007090aec548084691fec00480800a7f3103a48024946fec002a08003770070208024abd668000c0caf80001e03bfc4000c220e6c003201dc78006a03132c007408001eb00ce5c80280802531070d34806c08012fd0126e480300b2c14001e0800da3666f48806203368c00c4080260b05bca4812602df30020a0815a510023dc8026080e6750006d0801809e8600048080015b4ce53080240a78280136,
  0x176850001abf7c4c001608001250800305012b11009e23eec402a0063d6c001e080076d0095388016098fc400300806f0d0033cc800c53d264002a0800dd5020a60801808050d5001fb0803e12992c001c01adb4000c27720c000e0800443743638800483a840005a0800c6d05301c800e080092b1785d0808e0800ab5003aec806807d81c04f2427be00024805598005e06f60c0012091c857000018800c0800851a467608024080016700c378808486b590003c08014750ab1c8800c0803347000c00801408001914e7628822c19b18000969da2ec000808007eb8d0dac804608024850007988014169850000c0800a7f0039f8802a27d78c004c2a555c000e5ef9100078080028108b5808034020fb80170351b180010080d29d007c9882820801ee300396c802a84b4c0000208174e5000cdc8012080224f00cfe881240800f5950835080d8,
  0x18b574004e7d2620003e08000970189c480160818a430015a8805408007570074d0800210480c008e0800a7f2f81708032065174003008005b3ccccd4804eac159000be080071300dd348266080657100030882da0800257048d7481022e9230018888bb0000280800aab04b330803208471c000c0801f0d018304801e0800829004898800a0804ce700174c80ce08000ef01e4d8809403d7a000060800dff02a8ac801408011d1002854803c08012b5028c64802808011c30017948014080e5cf0002b4803a080486d009e8880064d0c7c0038094edc008808001b10a2ef4800e31b520006c08006410600e880d80a710800dc365ee0007208010851867d48170022f24002a080bb61000b78805208c85a300009c804408002bd670bd480103b1dec00b41377e40060117714006e5b6f1802f442545002d008003b31b355080de080055d01906c80580800053080009d377c4d002a,
  0x3ee728009808004a9871388801608000fb0800515011c1d00320c743800a80800dd536eb8880700816da700010880e60c9434700000481ce080013d0721c081eab7414c00b010b13401d4080a00100202480040250ec002a08000a708001a31be2090072080260f0081cc800c277f2c00a808007270d239c804a08001f705559880a204a20c00a608000c10800151077bc900503d605800121016240004083bcdd0000fc80123658080080086a6b1000058802e0885a7d0000e4805a01ec4800621b1514005208020a1037890802c09dc1dd000008805e0c0ccc034a08000c108001af04952900a008006f70129d88018086e38004208047cb003ce480080800269016124802e0801e4900a87880780225180006080300d0a2dec803082433402f0c111340090081bdf10000948090aa163400343f7734001808000df010ecc802a0800cb506a2c0803e9e17e4003a084514f0000f0800808021b30032c08022,
  0x118a1400480800dff07212480100ff174007e2a3450002408006497fae68801e080023908e83c808c0809215003afc800ccc052c001c088582f0000b4805a08021950310b080369eb80c0012080139126c4c0803e080029507459c80460802afb000d68803c6f02400018080d5df0027f0804a08024f500311c8028037d9400c60ab72000120facd40014080151f027f2c800408011ab0305648030080e575000a14803c080d53100030c80a408095ad000184804c133a94002a08001b700a740851e0801f9d08addc8082080047f00cc008318022b9000060df9bc00127eba600020080e1ef000320805e080082100d83c80060771780012271cec0014081ec9b000ae480421f3ec80006d45ef400220800b2d0030188026117dc400120800cf7009b788040080b3c50065e880380adcc8008a2683f4004016d6c400380f7eac00ae08000c10474988010,
  0x3dcb78006e442f04000a70e5e800a8080003d080004703a729002a024b04007a082570900017080400802b7b06fff0802c0808d0b00713883b8419fe800080800be1020cc8802809f064500001880120355d400260802a73009f98803608d23c00704dde04005676c5a0008408034d3000d88836c08011f52558c081c27fd5fc00840802e3300382c800a08e2600072c4758c00063255f0001e0800c770038f48080618484002808538c000c080715901593c802a224dd80006089deaf000084802c2eb94c00160d2d380024080003d0538e080660800f4300683480081bf6d4001e0ad7c80094566e20003c082ef0f00046880242ec860007408023c5002ff8801601c4dc00f0080cf5f00027c801a080ae6b000418802a07bd7c00180801b65001034804017bfd401c4067f8405400800d8d1667fc813e0851533000070808a,
  0x5aec900040080048b3e63d0800e09439400a6102258003003c22800aa0803bff00154c81ae078d6801161635dc00540806bdb0009bc82260a2ee801140800223080023b0096f100d408ad5a3000098809c080038b0fa09080f609aa6c004c080f42b00056480484599fc0014080009d02bf4c801e1146e8002a08031450029e4803083b6cc00600801567001eac800a08003130c1d70800608012b300518480060800ad903c34880440800a210047b0804208c9ea1000034800a0c700800720bb7dc05880c62f401b20800a670236608084046b68008402159000780800359004ca0803c08467ab0000688016082c5d50002ac803c0801aad054ad480121cc3e0002408012310021d8801a08052ab004a6c801808043a500054480bed63248001a598c64001001dd6c00540839821000054807e080014b00b7c0800e983d7c001e0a30585000008802408001c19abe608034,
  0x26ca6000d801ac1000e00ef7d00310080caed002010800808024290008c08034093b88003c094ce0009c5608c800361b1f7400020801ca50cfc08810806c9880034688bc000140af9880018100001d7383e88006082a3bb000cbc80163b5d10002408819ad0000d880920ffa34001008005b30ef04c8062840be00034080389900dae8804a08061c900ba4481a808009a300bae480b6085074f0002f880ca1e492c00d40800bcb157864801ec9c730053808000a708003a103bc41003c08ae38b0000788062080038f08005ad004fdd005402197c00060fe5f00066080017b24a41480160800a810312d8802a417114000602ff58003219567c000408186b300009c806808001cf062a14800a5b11d8004a083112f00007c8064ac737c00443b43a4002a08073f3010c908154027558000c080001d0913b0804a0801633000df480040800d550026048062,
  0xf9244010620dc000270080037123d42080140805a85000c288064080038f0180908006080161b005634801a0a2530008a01aa5c000c080060d8acc1c801e087cad5000028802808007c33d96688002080139d01108480d20a39700016daed04002c08079b7000d7c801e02f4700048055b400012082bae90002fc800c34a77400160800dd5012ac8808c080055d012f4080780cb9b0003401bca800f00800c77002d18808a080467901353c808a58566000f0080006b03f480c0080814f4500017080041d93280074082c70d000880800c08aba39000028802a13f304003c0800727006ddc812cdc6d5400be080f0bf0025c8803208093010006ac800608032590011c8830c08499db00004080de01a6bc00660810f5b001c78801c080868700078080083258b0006618fca4001694e978001208002a506183c80c60309180048080654b009948805c030b800010,
  0x803095005838804e080129708fa84808a03c918010e01e954001808144130031148012082ff950001688026080ab0500043480549f215c012a08006d959d4e0824c671208005c49ecb0001657f9b4000807234400ae13ac38001c08021e900990080260deae40028080009508783480541c73f400140800ce3009ae4805ad0d6e0004209469c019e080928d006f2081980fd0900174a6c4480396084084d0000bc80b2080336700589880120f9714000208005d5015e508004080121f001188803c08002dd04d5b0802c8914e8000408000ef08007ed016b31003008112f90002d0809826bde0004608009f7005a84800611476800a20807d4d010cd4800e081b0b9000d188006080013d17df2c80340806caf0009e4802408005151fc7c4807e0bdb100038037dc0000a238674000c01d19c003e080089b055d0881666575640212032b78010e,
  0x248c800064c2814004608001c108004d5009721001271409c000c0806011000bdc8032080013308fc8080220800a99002154809c17793c0036099fa17000018807a788cb4009a081ba7f000bd0801885a4c000180759f0000c27fac80030475a580030082191300052880183a83a80024a28dc0003007716000748c45180012089fab100002c81840801ec50010a4800c04797c0026040da8007610f6a40002063178054a0800241195c9c8060088191700003c818e08080db004118813c080127d1d95b0803208009f50018948004022f5c002c7dce9c000c045f8c005e080035f36dea8801815f28800020800ae500e26c8022081598f00090080061db704000802cf6c0006023858004602b83c0056a4e7e000403ca5600038081f2130009508054085b9f3000058800651cbe4002407f5440016,
  0x98b17300002080120fdf64003a17cf280008080110500314880f41f2510009e12346400040800cf70023ac8014089054006a080e6b70011d083a21dee6c0186080002508ebc080fe72418c0010023d0c006e080017f048a5880480800d3d004418806a081b03100033c805c08036af007f9480900808e690002ec801857746c000c01d9fc00349c5f94008c08d8d4015a12b130003c088848f0000a880063dd0dc008608000c10fd880802e0804643028e848018080045d00c3e4803e080975d008048801c0800b3f00fe40815e08043a901c274800630878800e408000972658d082805ca93000087869a00034080cb630001c8801a080013dad9ca4804808b5c5b00001480b2378d500024081e2e30001088078080456100fb5883080812cdf0000c8803008002770523d88046080c83900528c800c080023308004e10116ad00c60801e2f001578800c715f2000bc08008290166288078,
  0x21e17002ca26f7c40366081eb1500013080e40802e25005878802e0800161075e3480480246e4001e08000c74778408090080011b02a0608018239370001ec9851400b60b8f8800340800e7502a5a0803c080024b0067c8800c0802fdd05e17080a808007c93b8e00806e0814ea30002ec8030080f58300085c800a080001308007eb0c2d31000238c19401960800049607380800e080026b04b50c80b208001bb012c0080020f66a4005a1bdb28002808055b10098b88042080f65b00063c805a0800b99078240803209a1dd500001c805adae748001608008530d6d1c8014080263501f414802208001a50f97b0805a0829ca100011482664bb0b0000c08001cf1cde78807c080013d102d8082901dbfa0026e862f8c00d208094c300036080440800a6f001b58802a080c9df0011d4801c02952c00182dfd4400560817c75000d708078bb6700000c032048001e7fa174002e080136d000c908038,
  0x9d492f00000c8006086584f000198802c0800083080017f044c8100100800097178620804209aab0b00000c800e08005a700ca40800a0801a2d07bb04805a08003b30108a8807a08034bb00529480360800c110029a88058080066500c2288038083456500006880185242780052082fd2f0004bc800e080078b5bf43880240800071033640800a0805179001e848080080273700313c807832617400e4932f24012691f9b8016e0c047c006608000a70e318082e00800aab358140819a2b6604002808028d50b67b48002a79f68002208013270435fc80da08005e70142c080286c41d0001e103a94002448b484001a08030ef0013a8800401afd00020081bb510007d0802208270a700006c80a459299c010008207590001ec802c73ba6400ca080040f012048800218763401200800653012b24800a080051506c660801405eb28001804db88001e080006d08001851abb450006080602f0002808070080004f0f31e08008,
  0x800a390054fc809002e74c0042038af00038acd380009c127d98003a08031c300066c805030f67c00280800959010fd4803c08078590036e4801e080007f5044b0805a080115f167604826c02145404980801bbf010894803a08021b503cc0080200800f5b052b408046080034700669c801808181010001d4800c0800f0b008b7480441e118c00103f9354009008004c701baec804208007790103e0801a080b11100024480220806403000c488008080e8bd000638805a084f753000394800a080010f00d350803008000ad08008e101ae510030207e1000060811449001c4480360804f8502980880200672c8008acb7db400dc097344000608009ef00cf00803c080022d01bb2880aa03a3dc00781f577c000402cf34000e085820003a320f64001e0e5470000c0ba3480024127e9001080802ac50027008044084e21b0000c887c008b9bed000018808603206c0004,
  0x8006b9006ac880140800a1f007f6081d4080033b4e78f881360800a7501b84c83620816c3900014880060824073000a94804c080045d05ab04800c08005e70b12ac8050035d44000a6929e8000808030df0346e8804603080400960800dd500951080200813a17003410804c68ec3800906933a80026105a0400040fb58c00ae0802635000798824e271acc019c0803631070ecc803c0800fad1a520c800214b288003c080d5670016a0801c01afb8011c080169f1016f083ba0801ec7000a6c801008048ef01842c80120be15800140835ef7000470804c597dc8001a080074f00afc4803a08002cf196d70804201bc54002cc5540c00520800ce30046b080564c7df4007c5b9644018e0378d0017209d1dc005025da7400462b5d8000141a546800124d35dc005802d024000608028bb003708802c080164f07d9e080344101180012,
  0x8010f345a99880a408164a70000d0819e289ffc035208006d9011f70801e0801147042ad4802a0804ac3003840800c1eb3e8003808008510541188052081cfa3001644802029cf74009403ca1400fc0472bc007a0806fd700704080040ad268002408005cb00a350801e0800dc9077784807e10c81800620800641003e148066080017b027e48808408067190008e08060080199903712080181106b0001008003553878d0806008007b500cab080084e5e4003360801091071f2c82400804bbb0004c48052080017f1dd2d0805a080ad65000f9c80324c6018008252ec9c00260802f57001fb880ac1aae10009c0806fe300a818802a080085fc8ad5c80a20801609018c60803051234000204800002c06c9ac0105798a0006045b8e0008601f5c40046080a7590002b88024080031d1c3bc0803613211400540800059082ecc802004a26400360811813001280810002bc80003c,
  0x19614c009c08000a32c577c80501f410400463e62c8004a55697c002e08016eb03b08880540803eef00228083020cb6d4007c08003474d33948024ddf04c0008054fbc000a0800047079728803e08aeba100002c803c10f9ac00189fe9ec0034080038b80d6e4805001defc00b80800641014e5c80fe080427300218080b81c9590032a24582c005c0ccea4000608008c303f68880280802d490a165881b002f478005a08003b995cf34813e080b6db0065b880020b2e64006008056d5013454801e05a50800a608000ada58904800e080065500f9d08018080069d01eb808066080800300036480a828b40c0048106664000a08018eb0b754080bc0800dc70f39c8808e09b5ec300000c8024080008b099e94803e16b808004c828db0000c080151f080688802c08008ad015760802e08005a705c5448026962e88003c0800d790019c08060080a699003b8080c4,
  0x8001cf0155c4801e080001d4b90f080480800a9901fec0801261e2f400061782f000b4080111511b6f88014080176300a700800a066a5c000608204a700042080180801c2d0d77f080140800293008878800acfd2240078093b337000024837a01cab002580330a0002e0dc7f400060803941000528804804bc18005602c30c005e04db80008a0804c01016c7480185d56ac00320800b65001bc88010080071f006d3880200800ae5002d8880240807a7d000310802e97c0bc0036081d8eb001938800c08002510b8fb08002080f403001ce480ac080007108000b5a9560d0060a5a5b400022347d0001208048b90450ec8016080170906e22081140a738800e00808a6d0002d8801e3b86dc002e080049d003360804a08002870cb3448016031020002408002a55a3138803e08013c300650c83b40512d40004067404001a04a85800340268b000020812fe9000b0c8028,
  0x167e2c003c080af5d00015c801242a8180012da4c24000eaf6c580004395d90004a080011b05bd5c803a081e229000078803c0446100068069c2000640a68780150031218056608026c9001e4c801c080035f06d68c806e08088f3000898803a087d00b00005480202d19dc00340816d5300024c800c22004400080822dc300007c802e6fc7380056080067f006bd4807e0800335ab71b080220977a8d00000c80fe0235900084319a48000411130000a808008dd0419d080500800ef90066b08016080103f07d46c804203462000080b155000968dc53c00060801a2310a638808a01b04c002a081345d001150802408007eb48852881ec22331003c008009fd004f30802e09ee8c005c108de4010e08003f50ba5e0800c0800a971536e880fa55629c004e080023999cf78801408145bd000730804e0579ac00d60c7b18001e,
  0x808ba30003b483fe080227500188880124af17c00100803b390223d4800636f1c8001408009076bfd5080580800a97037980800e021f04005808005ad004a4c8180067c74007893ba9c004e0804393002478809c080028103f9f08108100001d422460801ad52bfc002a085e3f7000028801e08011d101412c800c9bdc4c006c2576b400643b5d1c0020081be1b0004948046080232f0089b88092033a340006080052725496880a80227a800280801c33112d88808c08004b10aa99085e808004192f65a080060753140028080137b01a34c802a31df10000ccbed880012083d5fb0001ec803008036f702cd6c8008155d1c00660802f51000a28805e0800e2f04d154800ec4ea60009008000e50ceec081500d9a2001740801a4d06c638802808002c5007788804e01b8f400060813fcd0000c0803c08044c90003a8801211f4e4000208581750002608010080004f144d808036,
  0x8039fb0024f8800614babc000a0803b81005a4880a20800fb301f824802a07b5a00012056d9c00306fcef400540814c81000bdc8006256a88003808007f701f8988082080701900264c80440813fb70000c48390adc0fc002408001c1028ec48022080001708000ef0a5c01004e080008b6518c4803008002a50f1f2c800c11b7ac008c02e6fc00120800685003070803628c94c009c08002b30800557009fed00fc080af0900b63c82a0080eef10002a4805e08007ed628c38803c01eea0001e081f04b000504800e06b578000c080033701495080b8080e81900024080140822ad7000e988016088311100003c80c808002571db4748022030cd8001e0806fbb016c14808c0c73040010080112d025cec814a080039713263080c808007091dba0080ca3443ac0002067cd8001e0804b49041f5c802809d194005408006dfd4040c802c0801c13034f548046080a1fb003db0808a0800bdd3c78b4815869e3a400f4,
  0x3022f4003c08030fd0191e4800a0800fd10037208012b64a8c00380f0b3c0036102be0009c256ca800520800a8b3f807c80c808000e90c34c480762bf7e8003e08000ef0ee19c805a08002e300c2d8803a08009851f94348212cd7d40004c08219f10001388104080077319f16080180948dab0000108006171d640006081d66b0013d8801c080031d0098a0801e08003e5559f5c8036081474f0000d8801e03ab54015608000d3018d50806008039bf003570801e7ede84003c02aabc0012c5f6b80020046bb8001e708fdc001c08546df00026480b6301178007c29e9200024080004f0800e8800e08992b1000034806c08008532791fc82a00801e8900d6b482da08004e1045e108108b46060000c100003b373098803e046ff4013e080041b0be73080340802479001a288026080d9eb000244801c04dd6c002a105090001408007c30030e8801e473614002a,
  0x10007f700931c802a0840a4100003880100803037005238807a080228707e824801e0804ccd000578802a0808771000524801001bce405480801b4f0aae4c821c06aaa4000c2807840010d5c57c00240806d7301083c801e15f570000e6477dc002208002571c5030803c3a51f800d4037a3000ba7a2dbc002801e744004a039358005e11e7940060080009d01e63c80320828d510000e88028080993d003df8805a06c99c0006080f517000168803c08016f700c03080320808639000dac804608005bf1ffe00803c080316100331880480f17b800d20ed39c010208000df0800287016e9102be04854c024041d63c007208006d32a19b0800201de6400904adfd40024ac183c001c02b28400c615cfc0003208005091212048012891118000c08000672832a0808208000bf08003d702a51d002008c885500007481140d4bf400042148240020,
  0x74c3cc00cc0837ec00300800e9500191c82dc01fb2c013e0802467000b38801e51fd0c002e03b190002c080421900a798801601ad6c00ba8c5848007232646c00b412d65c003608009f5009840800e08b05a500001c80ac01e36c00420902b8008a080079d00516c8002082536d0002308034558ee8008008089510003e8802883b698004a08019a30041bc80060818721000c58800c6af840002822b8d0001e080e8690006848008d54814009a083d313000390800608034e107434c801401df2400d22a89d803ba0802c3500377c829e0810f69000648804e08003730a3d1c804e0800443008d90802c10caa8001c0310e0000c1544b8000602135400180b2704009e08005170033d08052080326b000c3c8036080002508004ff07c081018008004a31f1e80804e08000351406f4803e0567b8000608018df00f7b4803636e0b00012,
  0x8a9b24001e0803b39035f18805847b2d800200800b93162e18800608018a70017a4806a0805aa100b86880ae4e006c008402f9f40234080e0f300033c800808017230c0664809601a1700102080c803002b84804e66d7f0007808008ef0077e0802813df700090080699701f110815c080006d051018802c07f9a00058084be110001b080140806a69020bb8804e743b3c00300511cc00821fae08019a100002f147ab481180db954014a08092b9000bd080200862ef9000050800a080106901a5a4800208c15a300009880c008002bd00e69880042e0dd0010e3ff92400de1259580002081e71f000484800cd6f33c00220801b05000cd8800e08005cb11c4dc81380803d21001bac814423a25400d208020ff00afc08010080bcff000c6080080800f290a6570805211fd54002431ecb40002083608f0003e080460802f1103954c80da0dc1e00034080365904a3b88062,
  0x319b10001808018f5000b00808808004b1041910800216fb2c005a1624b8009420e3b0002a080014b99f2c4801e080228700228080982bbc100288057c40002407f5e800402ea8080038084328b00027880700800dc70bf38882f00800b9b1e65f8806001eaa800040806109014880800c95f3b80032080598900d274800a080095f1adff0809e08067450003a480120800647003f7080042027e800300cb35800380801a69016a9880221be934005608002b300d7a8800a0237fc000608042d30036a8804a234b5400b80810f330006fc818c0800bf502b61482f008010b10bc8f481720800139188f5881bc02e2f0010a1b542c000408349eb0000cc800608000253c1158802a180004706047480aa0a148000100801b4f09fa20804a1743ac00060802b99000f4080101342e000140802a4f01f76880540864739000170801e0800329164a94803457a65c00d4,
  0x8000830206f0807208000a308000b52a12ed00d82050c4002e08004c70459c080540adfb8001239372c012208079ab0051b080700821a8d0000908056080004718761c806408003df09a524813a22bba80030083608500024883a8057f68012c026960002e10a27400e40801619002574803e0800a67866740801e04912c007203c620004208e39a1000044801c0800e2f23eb9c80121593c0002a090e040012080778004e0801529000fcc805a080013901daa880720801a93000f5480121d2b30000c08294590000a88098037f48006408166a50002a080380ee070008a080795d00088c8040080079f0552cc8024082825f0000fc801805b5fc001e097c08012c0217b0029c08d068009a92a5c40074080052912668c80940800aab01044c802a34878000202eb4c0003c080ab19000728802e080062300a9bc801e16563001ec0658380014,
  0x6ecee4007022563c004a0800853136c10806ac50d3c0014080092501f39c801208000bf07aff0802aaa459c007c08007cf15f96c8008029f9c002a080015d080024b00e181008a080249b000d9c800a0845f370000d88014718cf00006080395b00059c8022be93200014449ee800dc973800001e0d75a40062080008b08000e9025301006cb2cbc8005e0802e9304ad24804201a0580054080189b0296408488080074f1115b0844808029230190e080145d0038008408000a358a930800442ef8800120299f40002085f3e1000040802202c7e4001a77f2e80004080018d02424080060800d1f7ef30c801a344680003c080006b29ce5880545ad8a000420342c400483ebe14008e1eb490000605ace4001804f1c4001edd5b7800545ccbb0000c0802c3500c648800c0800a610224a0802a08000c1032634806008025810bc304800e,
  0x63616c001008010f10617348050083f799000044800a080254303f3d88056080043fcaea0480ac062a3c0008048094005408024b5012d9c801c52cb8400325bbdc0006008000470743008016080028332c97c80805e40e4009a0853e070002a0841037bc8000480803e410583f080420800223080059f009f75000c0410ec0006080102113fb98802a02ceac001247827000100804061000b70801e08000add0253480183f666c004205bd40007422ba78024c8ee640017408546010001b880480c59f8001608029a105afe480302267ac0006495c300078080003d03fe40801808000d322d550806c08079b10136c88020187f28001e02b52c001008010e70312b48032080174113d798805208014590140dc80a208004ff6fb430807e0aead400320b321007ae080010f01308c8008a5b2cc000605ef5800040434d0002a0e049c002c,
  0x801777004f108016083442300018c808408bf5c00120eecf801aab7903c00021ea000001223d844001008119a500126c804a0800b2d9a81588078287ba806c626e07c011a085bc1900009880100800397c4d808804a082e8af0002fc803a0800083521af08024080281f01618880180899fbf000018802a67fe54002618fd48001c03fc000062080685d00bf5c80cc048a7c00060803f7d001fd880600800f4700123880120959f2500001c80060d53e800160804219020814800c049cd4005a0802291003c30801e0a0724700000c80240807219002afc8006080048b3129608036084c91300006c8042080156701eed0803008246230007b080840800b99001548801e0f777c0012d92f1800240805567004aa080d23fef7c019e0800665164340854c045e28002c1cf7b000240815e5100137880220a397f700000c8020080044502acf4806a0807781000c30801807ab80004a,
  0x4bfd0c00cc81393400ee0807b37000330821c0692880008081db1f0001188018080648500086880585257680002086df40042080006d9ebc4080ca0800779014cdc814025a2cc0052040ed8030c081c8c50018908012080c57500039c8012062688001808062d7007038802608016251ebc14800656a1a0005e9459cc001a0800bf5003df08034080038b6efd488032023b7c00b8627a44005608037f102a058802a05fe3c000658bd4800d6080003b0800125c01efd0080082c7d9000b2c802a0800e09000fe88096161794031c69cce400560211e8001e080038b0110748096cb4c70004608041770027cc80800801f390041d48052b6d9c00014082b3510003688028080009708002cf0238f900a88fbc9800020802ce3004aa480720800d8b013210805a33391c00220b92c8008c0800269009e0080420840cbb0001b48036080121f005210800a08024a100360c8026,
  0x800295080030500cd5100269274fc004608006bb8811188002080cc43003b74803a08059e3002fa0800208001e718c554808a48ab58000c908170002808002690e4de0800e07b53c00a60800593040f38803e080019980dc1c80520d45c800560806631003aac80700801cf901e984803202c9180094080014b0cbe80800e08001c10cac7c802e080a27d006d38821014f148007e747504000608357a10005a0804a080f0ad0002fc80640814f530005ac803208001fd0648e0809a55b744017469dd04003e3d793800ac0c0930030c033b280014080120d01bbb08006cb0fd40054081c8e90000ac80105a3e94000840c5bc003404851c00b62983b8001208011a704d7ec803042bbdc0024094d5c90000348012080452b026c48802a080cd81001724802408302ef00044c804862172400e817e494000602e2c0000c08594650002e8803e0800bb90031e48024,
  0x81e0530001f8800c080082302eaa080b40800b9303232880541920f0006607047c000c080357d029ae480a801b4a400140805a9500413c80364edee80024072b00001ebf719c000c080207700099480060801e950ccca080b46a45b8001843dba8009408002f59c8a60805c0b0d2fd0000088010086dc1f0000a880020a279c008ec83b9800ec0b0150008817190004fe08fc63700002480c6080031301c638802a0f123c0048084a5310000e480a48464640040080f475001d64802008029e9000d048042031fd80030055138001e080d1690003f480ae0800df37e7b70807809213ab000020801e5c79ec004e08433ab0001188064bcc280001813aaf000720800029b0f0ac8038081068b0008a4807c096297d00000c8002080040901c70080ea06de74009a0800a3d0059b88510047628028e08055a901e9e4801a869c180046051a140006,
  0x800dc7193924800a01cb48001a0825859000d04803c02b42c002808008e103572480600800455272e74800e0805fc5000700804201b34c00b20804d2700c5e880080806415005ac880040806d27015300800ea6b64c00060f03c8001008159110008e8813a08010b101948c82ee919058038e08000c50f573c800808028db072b74801208aee7d00002880582f6bf800ea08110bd0011ac801208067c1014190802a08527ed000054801a02b4780118080715900259880140800805d69c3080340813bc10003488050256a98005a087ab3f000064803408e8840062081f4bd0000c88030080125f002de880060800f07001e5c801c0c591c0042080079d02ec80805410edf800120800a6f5fdc3c809e08a3de100003880820837f130001bc808c08030d1049aa4818a0800d3d025248808a04ee9402242efaec0226080a8c1002a608174330e280002086b4c0060080070900578c800c080affd000cbc8052,
  0xacb48004806b2c80066080485b00345c800e08003b3120ec08006025a0c003c3a398400546d567c00420ca130001808a99ff000020804649bc6c005c08001a52591e4803a4b6318003823db4800600800737004718813808009250b89d88078035c98055c080025900fa2080060801bc5014424800c0962f4014a2a16680006063234001e080044f38da20805008000710e13408090098c245000020800613c7b4002208c55130000308008080f7d300154080309026e000281764f0004a7bd684001c08001670134348072080011b0233a08008737a50001c080002b10579880500800e171fc95880a00808f2d0005288314284170021c08263150002d8800a08022210030548084080039733f93c80a20802f450008b881500801d9f0021d88020087f3db00011880220805cd7023db4802608020ab0038d88010082db1b0003d880b04d1b48000448df80004a,
  0x846bcd0001b4806a0ceb0800080fe878005a0801471005204808208000ef0cf900816408001eb01d69881f808012b3003388802e08054eb0006b4801a080003d3cc148808408000c1080017f047c91000a0eed1c00b008154d5002974816c0800d790a4a84809808040bd005fd4801c09b962900000c80660d3050000e2caf5c0004080064d0038948020113734004e080686b004ed08030080001308001370e0831009a080f8d700372c800606243000a81383c0007e0812cdf0000cc802411100c0126080047faa1030817683a01c0228689e9400ae08014b1000e9880309a9508015408001f300873081520a201c003601dc0000040711a8001808000e90733688098038788006a0802597005eec806608012d1000eb8802431c290007810001df02f040801408005bf004988801806d408002808052430121f880621ae85c010208127d300013080220a5bc8b00000c80ba0802af10087d881b0,
  0x8051cb0075e08048080460900b3f0812c453c5804e008476d100003883480801c3d003ec8803475564000121f839c000c6dd31c000844e484000a082598d000060804202642400b008074c00180b69fc002e080194500543080182b8840000c0800067026598802645ece400700809deb004e0c804a08008832bda08801005665800960804e2b000b0480dacc8498000a08000fb0251dc80020807a59001270831008003b98cff7080c6080af330001ec801220760000680b28d00018078d000028080077902c430801e0319a4003e7438580078080315d0849b8805808026290007c88072080db1d00273c832a080049d005b2080c00248a000381847500030a22ef0001802266000880491d000385614a000120846da100013480420889c93000058802a058a840004080220f01043480bc1c15ac004e0847a610001188036,
  0x835f9b0006cc801414f3fc0018085c5ab00004c8166232ef0047c147e680082080011b020ae4803c02c9ac0050080125f0014148046080033700ad70807204a7e400361b06600104128d08019c175b6000320800aed0b325480160677700032080079dc7896480240805e6900086c8010080134f00e724809016c22400200dc67c0048080052f004334803c0865d670000d4801c0210840002268f600178080be7900981080e008261cd0001708082029c1c011411976c0480080067f00c8dc80e60800287014f788052b0d0b4004e0800f4f2e0158806e0802fed0325b4803c080018d21014c802231da600030b028c00038092454d00001080180801a21004360804603855c0038080a1c300016c800405f724006c080069d00747c8014080040900463c800a080011921928880326204940012084d09f00038080282e13d000140f5cd80054,
  0x81cf99000270804e082499500009c806c0800277080051700d05d002608089b90004f0802203f0e4008a080003d080fe880027a9b4c00700816949000174808a04f140006608003fd00d7048042082d70008a0800ce500af74801ab6b208000a08000830f8d9c8014080048b09a41480241f8d9400280800ac012c08020690035ac806c081eb6b0002dc801a0800cb30084b080724e4154005e01ec9000084793c0003403feb800200504f800303965f8000a0867865000114804e283cc801f80901f803385ddfd80018675308005208000a3026a3c80e40801f0d000aa4825a11963800726ab4ac0028b5fbb400720802eeb000e40801e01e684001ad7f510004c0803e7700a7e880080824c3b000068800a0fd4ac0084055524003c64568400504b5a4c00040801c4b0292bc8020d62d2400ae115930002e,
  0x8b8eb500004880360800bb700620481100803c4304723481240800be1002124807e082b9bd000498819a0801b6b20caf480365e713800461564ec000c08003ad004c74c042037aa000260806a7500089c801608000e50272b8806e6981ec001e080016f0acf308012080310903f6d480420801a05009098809c12b150008a080263f03702483c60801dd7001570802e080155f05148c80301369a4004257ddd00012080d5ef0043a480b6080078b7de640803c0880bbb00003880c40747c000d208007cf0053ac80f2080017f04677880061d323c0040080b6e30005f4800208002cf0159b8802ea1e884003e080092f0b2ab0803a08015d7001644804e0800295a50840812c52c3380018080f7730005e8803c09564000bc0a3d18003408518950000608062125ad40078080028323eccc81f80801b37004c3c80ba0800dfd02de3883780819280010098845f00001880440805f77004df08046081b0a100018c802a,
  0x84ee87000050802808153490005a0802608018e503293c8004080033b11f664803c0801d410036cc8006080092f006588800c0adbb000180800053080016761740100680c109000520800e3b1d5ca480b60800191080056500ce61000608041b70012648010bbe71400ba8ed2800054081c94f0001088050407d68040c03fde00090080133700d500802408d34cb00007880840a047000020801c2b009a84800a081d9dd0000a8800e0381dc001e28e8c0000c01bd2800121fe39400885bf0bc01a40eebb4005a71e6f80086080108500889c802a5dc488000a0800d2b02d654806208002ab00aac080060848c0700010c8040222f0c009c1cd46c00aa08e383d00003880060800287023c6c81065bd6100056028544006492783403440318f4001c4c5ce40026083ef4b000050805a08002cf0624bc806426d1bc0014080107b0395e4803c0800d790037dc805e,
  0x27ed0000208020ab00112c80363f982000160816bfb0015cc807801a5a400020802851000880804806b95000240801a93000fc880160801a0500327c804e357960001406ffb80094081d9c3000150808c0870a0b00003880340a90b00012024c5400ba4fc69800260801e710039dc80520800bc38a6918804438600000060a1b4c0028080114503b73c81b2080059300674083e808062db006ab08122080060d00881c81c80809eb3000224808803c72c001408193df001e74804e107b2800ac2338b0000808133e70001608030419b00000a0802b4b0488dc804ec737d0003c08b30630000188042038f34000608008690043f880180800ab500fc48801a28f6540034080007107e54c8012129fa8006688f35c003e01c630006c090c8800880800ffd02a7c880740800aab082040843e08002b30a369c81801ad37c00220800337008b808188,
  0x8000470481c080b2080a1c5003dbc800c069384001230ebe000ae08002230a298480ba0e9cd0005c08031030a386885d40800e570fe070801208000f143fcec8066080038b006a80801206d3bc003e0ac5e000d04a5740008c08002f909a8f8802208030d7049a948042080fc970001e080542adc98002c156be000540a09849000008801e080305b008ecc803c0cc364003c2317f400108437a4000c792b4c002c03c65c00360800067182d5080182eb56000e205a51c007e08002231f76a081d60801fd30c914c8046be4e3800260800463008cec801208002ef02622881540db510038604dc2c0046080285d018eb88060034c98005031d7b800544f8910003450e42800120802653002a0c800827289c000a080008939d50080140726c80022080096b14ec4480441d10a4007e08002bd64e23081900800617007fb08270,
  0x32dbdc00383e02fc001c080c14900320480028507b0001008041bd002850800c080042701db08804208009e3005ed4803e052918001c08001b10dc0e08054a84938001a1e08a4000a15501000140810051001d68804c080ffa7004950806801ae60004c08001f703a8a880300800f4d041d1880267aa724004052e8f400181eed8400780800c5f014814800657ab900042080793f0012fc80020a4bb8004608003b327c174803c0811f630003b4801e01ca2800b40804e0b004140807a91868c00a60801ad7001680835c08018a70296088072080062f017104842008002d706a14480040805f5d00d1f4803608009a301d490800e8d9c74007608016ed0094988032082044d00008c802a080a001002ed0801e058144002a1099a0002e03b1b4008a1b0db000148e4648000a081adeb0000cc802a09b82000080851f9b00007080045f2cc80044,
  0x80cb9f00042c8116486250002a080004f373c5480343ac644001801ef54009208012bf398120803a08003fb1aa6b4808a080106901f428813401ba10003c6bebb800360293a400100fbe2c0038dbff2c0130080d103008f94800e0803fd3006f8080287f839000321642dc002a0800c5f1092888018082e2d30002688036082a109000074803a04d50800ae0803341000ef481f20db64802760828a570002f480ce080006b032120805e2d275400da080260f08c690810c08000b508005570148f9002a01cc8c0020027bd401c00218f4004aa2a27000180800d2d001b408006080ac370004548010af5fb40044040e44001605262000680839f610000b080940800e2f0648188060077928002a04239c000e049dc8000608001c906645480d24485b802340806f6501a4e083fc08017ff0141388046311874004a0805ed9000ec88046,
  0x8044090004188030080002f08001bb2740d9001e0805209002e0c803c0b37ac00d808090b900038c801008001eb1b9d44800e0a04ec9000008802a6b9edc00ae0800d0302fa988208080357d0221b880420814bf10000b4807a08020fb002870804e080249b0e81fc812008020b90a9784809a3f0a80009c080fe57000108811c1d7250019680556c014c08ab9c00120808153010688802e08006ad0cc7d48068206e34006a3a50d80030080fe7b000b88805008018eb00438880780805a67003a78801608007092256cc805a2cb4b8003008008290042a8810408380ad000350825e08420bf0000748154061c2c005608006c5b28e2081124aae1c003808032090554b480040801e9508508c8066080223909f85881e806d3e8015a5dd9d4000607e5b80026080089b003c44800c082e19b00035c801e086e14d000118801c03d71000189971a0003e080111502ca7c800a0d899000b00f48d002aa,
  0x886c4100006c80242f91b4001a0833c9b000050800c9f1bc800a80800d87001ec88048080576d00045880160805f77000c9c8006092400000c0800f0d008448807453270000180800bb700afd0802e08040250014ac806096abfc0044080a49b00046c8064100011502bcec806e087d88b0000688078046288003a080094319887c826408005db02c634801a0d712800343807c00050080055100a460800408003f5005328802c080052f04924080460807a590017c4802030d25c003408003370751bc811a32da0802e2194bbc007e08004fd009a988002081c43300026c804e08e2f8003611089c003034e89c0012808358009c0345b0001c0814b79000228801a080a29500040c8006080116300405880600d2de80078c5ab4800b808025310e6cb88036080112d0394ec805408a311100009c800815c214001287c1100084080064900c2d8802a0687440066,
  0x93277800420802fdd0247d48012080e16d005ac0801a0826d890000a480280802419025284801a037d98007c080b657004350808c33725801360831cf300005483980b52140010080149f04d10c8014080076d070abc801e2266b8001c0805c1d0019e08060080617900846080ce2522540292034560001a0801ca3005ddc802808001c100aecc800e0822ecd000100801608065390080ac806208001af00b17080280800c9102cac08020176d800034242f2800420802fab03d44c80142de53c007c25b414000807d3d400167079280032197ac4000653e1f8004036b1a8001a0814f4700083c816201b0b0018c080179b11eda8858603dddc0024080c2030003cc802a080628d00537080aa09fb8c00040805d1300114c80260801f9710c648804c05d510005a98f1e4002a08002c51a803880140804cfd00e5608022026b8c0006100007f287c108012,
  0x96f9540020080d71100028c8012080048b69fe30800608016c3000ebc8040080962f00270c815ca8b66403f6062a60001e73917c0068080016700d9048024080040f01799c80060806c7700b1808030133460005eaa447400020afe20000408138c7003ac880180806a75000be880260800bc34393c480640800bcf088464800208025b105f8d0807e02ed8401385ae5c40184080051102979c8002708898003006f5f80004080154903177080500804be30002f0801008016f900d950805c08003cb02bb88804608000e901c5fc823c08005cf00718c829a752a80007c08160970000d8804201f2b4000c7151c4003008011a50016ec80fe035e1000060c00b77000004805203732000020870a9b00007c80161669500062a215a401ba08009a30051788158214e3800460801e2f00b76c8050a09724006603e3500070085402f000150801a0801999117f14806a,
  0xccd20c0020a01f1400300bf80400704be55c001e379f20009e083022900098c800a0a3ad0000c080057700406880c6080792b001d1c801208002690147a880369ed78c001a08000c104116880660800dfd001ae4808a973088003a0582e4003c0b0ae4003c749844001e08070ab00c618802a080580f0010a4803c080028d0492b4802a16e288006c08006d3011490800c047aa8001231f7f400121d81d0001808000c11df8e0801208008f9001c5c805c0801d750640c480ee08000fb017868801e08241ed000834821233ec08011a08000b55dfa3c8052086310001408006f70a0538800a08001c9041d9c8018080469d02708480540808c170006248030422fac0066091dd000080777e00004a9039800080802ac506423880662d4ba400d608002f90df1d08188080032b17e940801808070c30033d0803a0383dc0048080003508e1c4824c,
  0x8bb2070000608080080337f025a20804c08028d90020b880020800f2908c9ec80400800f0d001f44803861c31c007808015c100bb9480220800125270720842c09fd2e70000188096c8f99400260fc6700036080406700040c804608047c3040c388096050cc40038080006d693f5c802208e93800541bad10000208565c9000104805a5e9ef8001e080c38500067c808a080261500bfc8808408000670c508080d00800029146520808c1c0f880006080538701153c80cc080036d04fb348022080033d01fce08078080032b3fd890801aabe20c00540803c0d0518e480121c75f0001e2f8d84000c089ca400340d5bf400ae0468a8003e0832b7f00010482e81dae5402acbddc04009640fe08000408005ad5f01008030080109301842080203bb7e0001c080b629006798803c01c89000900a5f3000723f40d4002a532b1800d2083c2ed0000b4800c,
  0x22556404bc08011f50032f4800603246000da08003fd1d5ce48016a507800026057c44002e08001670d37b880728821a4000c0800259c9c174800808044ab001db480480800d2b004c0480120806c7d00929880060811827001a74805e080d6bd0014d0803608002830097bc8030033414004a6862f0003c0803ec3002c48802408004cfdd3bf0800c08050ed0006f8803a080ece90007bc801414db9c019e0800e4b0253c0825e08024670d663c800408076b501a9ac80060800a13093b7080305c1810007a08058270031c480ca0808b0700079883a405f0c000c4081ca8d000348806856841800900800dbd01568880040800fe9058ec0803c08002bd020808800c094290003c180cd800260808eaf000ebc8088080944b0005f4802c2f176c0012194ba0005e080038b0800859004b2500421edf200066080008b080035b0bff950042c81210001ebb1c1c003218a55000040800cb9022c088084,
  0x22918001e428e54005867172400b6094f40001808008277bbe1080ba04918400300802ce300a00c800a0800b9961d268801a08f13400281b528c001e1540680014081942f00074080226bd1d400241439c400ea1c90200038080139d12ecf080ba0821c310014248256a9995000060822b1f00093c80cc0809e17009da4821804811c022201b958000a08003df0d7b448024619914001e081c17b0001e080180800293080048b00ee510012035a54004e081aa370002d080209bf330003a080006504da6c806e01dce0000a030da4004a08f478900003880b208008dd02c97c802a041ac000380800aab00401080223bf124001e03db9000320800c41004bac809c0eb424003c0802947000cbc800a080002b080002f227dd940501a48980016080152502721c8056511d30007808003c70b45c0807c08006bb033858809e080106900c01c8214,
  0xdbcb80070080b56700022880200806ac1000568801805cbb800640c85200074493bb800b208626710000548012081779d0000f080360800151036cb48060ca1c64008a08030d100aa1080028981cc0082080d04b0070f88294027d80005008001b700a820817a0e839c00160210c000b601c85c005a196a20007808016f714209080c4080202900df3880c834ecb8025208045ad007ebc801c08001bb030e1c809008040210007d4802c8cf67400240800a49152a64805e0804f4900c840801e08004cd0050f48006080e159000e58801e09608a700000c80080b6014000a0dea38001a5f094400ac281d9c007a080008308001a3020a29000a080dc8500057c83320801003004f60829e08002690ac29c801e0395580032038374007661fe480018c86a78001ac332540040093114007a835c000082080032b00c3548014080468d007a0c801e,
  0xdad5d0001e1d0d9c00360800c25001f9880a208350b700056482fc7732dc01fe617d700012c1d3cc002a0803661021bc880400cf318005a020a2400180c9a4400ce0804291000c88809658c72c0004102fb400482ec014000e0c65f800400cc258000c0801ae3000cc08090080015d22dfa0808c1eb22800c009693802640800b93004840801c08396df000078801215af1400a219f6e000480ed8700030080008b080078d0246310086083aa1700004c804c0e62bc003014c304005a0800593055008809c102540002c082735b000268800a4a970c0024080146f000c3c80060800b5104ce008054080006b08003fd049a290012080006508001072b8625006c08080f501101c801808001c903146480189686dc0002080055d00b88880dc049d40005058bce0018a09c39f700000c803c08011632883fc80326d3cd0002e14e614006e,
  0x800bb90058b0805a55392c001a02046800180484580024029770000408018c10024a880140845ea10001a0807c080016102d138802a08022910049d48012d7ddb0000e970514003a08016070ea7e08008080257300103081060800595013d1c80f0080004305d3cc8072080015100c78081da080532300cd7480b4285e6403ec0800fa1000f0480780845b0b00047c804c1f0b3c00060800329010938800e081448500056c800c0800a93a34b84801608007c3002658803003c438006c08003590103208006080010d01860c8024080056502bd7c80441283b4001e0800d0100230880d8328558005a275624001808000e92f9fec80520800e35001ef08014129ff8001808025070cae08801e08495370001248162081babd000088815608beac0058939eac001a2757e8002208003ad01133480240d4eec0042142b480080ba2ff80036080561700029c802408002570702dc806a,
  0x80132d010770804a09682401260de7d000d20804ed700497c807e0801ac9007c90827409089a10000188042080010108001df0ee13500200800fa70a8ee4800a31f650000e0800f6b2b421c802e062b380080caf68800ea0e4904013e080883d000a78808a0808bbb0005548034082cad700012c803e249d9000280814e490018c080420806db10009cc802a0808e510052f88030020838003c028890000c1c1538004a083a08500027480be01e22802186879c803b40444b0000c03b1c8005e13173c00180800713002c04807823766c003c080011508002f5041e450036bf599800480654480012080094d34008c8084190ecc0024042b9401208fb374001a080e6f300470080244cb4b8007038d438005a08227b100006c80200883f4001e056378006a08011c3069ce4802c029f6c00040801dc5008694803608000f102d678c00c,
  0xced4800141c8be0001089e98000540855e430000d880420efae401c4112f240078023ec400280800a75045e34800c69bd3c0080b01094008a7f5ca0001ead8b0401800804ea1002b54839608ee680022080028108a5948030086dfc0024084315f000324800608003c700cf008068cec65000460424a400540803ff100066c8012080035fdbcb58804a0801ce1001cb48004080062300b184814604f3100054083968000a0f07ec000c613a6400080d69f400360804b6d00466080942000005c7f998801e0800cb300e75480de0741c0045208000ef01078c801e080388f000ee08022082946b0008c480920801949001fe8800c7022e0000a080560f01406480a2080279d003288804808df90f000018801a08000fb016bac8046080088306448880020800101080013d09ee7d003408008dd0356948006080dd15006cc0810205187c00720800115241fc880e4,
  0x6fe2000ac253fc8008408000b3070200800c036708008010e778007e08008ef002eac804808000a3080013d0d22bd00040800425daff04801a02f9e00070080010d17f7c083d208017b903609c802c0812b7b00019c808208116ad000240833808002390514308016080033700b34c8030080089f07ce3c8036080697100adb880600b28a8000208006171646bc80120801a23001eb080900921e7d0000108046aeabcc0084080097100b28c805602aad0001e0844c7500015480aebbcec800540803f3d00119080f00801f4b00aa308046080fe9f005304802a02a3f0006e0801c09003d5480302ce15c00880800bb72774ac803008056ad007854801422097c04ae127e60000c0800c1123542881a008003a91e62f880c408070cf001f8080181368f0005007885000060497d400280b966400120948f0000c176028001e90d9140030c2ddec0044080382100044c8016,
  0x80065b00245c80220802333003858801e63950400623c80980004081f5b50001b080c20b206400160805c0f005460802008486730000e080646edeb8002a16db14001853df0c00721a43f0003c95c4a8002a08007db9e6afc803006b19c002608000d34be038801c080146f00a5c0800c08001a30800685008b39002a080402b0015b4804424232c007008001e7052af48012283db8001808015f7004b48807201b144006e0803541007478811a0826b37000e9c80a00ff99c0030099e640048086af7300003c802a08097b7008e2080781e0510003808b755100004083ae0803f0b00bb1c800a6f7890000c080050300b0e8801e08665630000e4801e080063d01d34080840810fb5000d08806e06fc4400be0e7ba0009c61c8a8007a1aa39400660800de501a668803c8c0c5000180800265018d40804c59ecf800180dba680072080189b00180c801a,
  0x80341b050ef4802808065ff004bcc80500807e670005ec80240809bb700c904809667ee90020208327eb0003e48008080276b0be4a4801e229a00004c559848004a0c0ca400460804bbb005e68802a2561f4009c080031da15b6c805c0801c99000f5c8028080e6c5001b2480320800445c4dc50801c08bd661000078805c08011ef004960802e080230310364481dc089cbc01a85035a4010401c60401065312b80066089d0c9000054800c073e0c000e053e180046080025f642f54808c36d114001608005cf00aa28801208ed63100006c800608005cb034338804a082107300007c80fc343d8400f40802a1d026f6480320266f001f20805c2f00055c810208077d5003ef8800403b220005613270c00160800a8100ae1880e4080509f000780820c080116900a0488108089796f00003880340800b1b007ad0804a08000d302324c802e080028d024900801802013000a4089b33b0000f88096,
  0x2820c00860803a6d07186080be0800107490794802c0802e7f0005bc80ee080004f4a637080200808c0b000dd08096299cec00520805d550002a080380816b49001810800a080214100b0f48030d025c4002c907934000ababd3000060836040024100000dd0494c806877b40c00a6c67020002608018672782ac806c430d14005a043238001eb578cc00b208000bf4ae9988038db3428001008008f9005e3880201ebfd800520d778402121701d0029208001cd8f89d480b01b575c01600805b1f00495c803e2ecdf0001c080008308002e30250f9000e0232540120685c24002e3398a00182080109d31e6dc804202bb380022de020400901077cc00240802c35006d8c800808993a10000bc801002baf400ae0800b110044a0803c154908008a697e54001e081f55f00007880200800b8d001648802a0701440168,
  0x43be000dc080002f584dd880d40803b1b000580808208434890000e4800604bc30004402c6080130084ac8044c080008b08000a7092dd100300801fb50a3b1080f45f1948006e90dafc00a817edcc001204afd8001ecde52400120802027100e38805201d9ac0044080020b02a58480461455c000660499bc004e3a0788006608001bb05f514803e2703100042089d5c00b4037dcc01120802ba9039780801e0eb734008a0e3df0000801bbe000ac08001250173b8802c1b3b30005a492f3400aedccd60027c15bc480042083651d0000dc8016080052f0755e8802a2970cc00d86f057c000c08053fb00096c8008080f8810015f48034035ea40066074e08004294dacc001e08012290043088048080028138a9d882ee0750fc000603042002721698bc001e080a691004300800a,
  0x80089b00358880420801e2f01218c804e08001c90a0f988026080025101000482100fdcf402a008007f701bf94801c5834f400020317e0002a268c94003c034b8c0186080d375000368815c23fb9000360814fe7000c2c801e035248009a03b1540018080624b005fc48042aa8500000618b25c00240800047080066504d1fd01040800fa10b5bbc800c02e754006408004fd19020c80120d9da0007216745400060800355004dd0800c08369b300031880661136640012080009db95bd8802a08008bd0b6424805616bcc800785a2968005208006110d82f481ac0805093000c1c83f40cd32c00800806fa30020bc8048080a5dd001bac803a0800af10a65908026ce9c14001e0ae158002e080040f02e524805601e640003c08073930005c8803a284bd4001a61ba6000183ce4b0002208003b302e8fc800208024d7033488802e08008a5110e2c80b6,
  0x91bebf000020804c0862ea5000198800c112a100014066238005e185cc40036080006b08001c902c52100cc08017b906c3a8803e08027190e695c809a01b1f80024082d54d0001b0800808000f1080074f01ccc1008221b34c0396080014b021b10805002ae9000220807d1d00b664807e08011470a839080323818b4002208009070038e8801409cfa0000608003d707c574805a080026921ce60802a0a48f4001208000e53d89e8803008005091d84a88054062ce00060080c31300056080ba17a40c0004056604001810da84016a0593e000540800737009e688024068ef000280800c895d0ba0810a09239c005a2b6c180136082662f00021c80862419600012084633d0002fc8046080aa3500a2f0809e2c626c025001e084003e080020b010678801e41698400280706a400e4080067f029a6c8132ab3960002408005a70d85e8800e6d58cc000a,
  0x81fc190010b080240786a800080800be9003248801c0803d3300564080629bbad40024080011b10cdbc804e08035ef01a4e883e808000b5014e688048080016108001c9012d39001a080277300062c803610dd6800c408004a3034ad084640356a800061b6a840016237930001e0e2c8c002608000830468e88022080455503425480080eea8c00820396f00008bd2720002208045ad0007748024080116f047694802601b21800220a944c00200d9f0c0054080077300304c8028305544003608000c101c92080920b933c004208009430096b880227afb1400600bffdc0182781270005208030fb013eb4818ebaf6d003de08001f303c244809a083cef9000180805a0800de5026ab4818e0dda70005808006ad006900800c080026900e4a8800292340400041d97cc00860801c4b0106908028080071f4bf4808032be4bc4000608002c500e1108018,
  0x80062f0388ec8012060030001804f6e00002080006b02e8648076080017b59ff708062080b8850005148046080016f03c96080aa050794011808029210033cc818601db50019832f52001dc119a8800647e6ba00014028138004e2aaf5400100800509571884800e0859c7b0002e081004b28e0002a08034ff0004748020080518f00307c804e0662b0003a08ac84003611f4f00078db10e0000208001850109ac80300800043080013d050d65002a12477800ae04a92400a2654668012c08001df00839081c00956d004ac06e378013e0803ebf006d0c8028080667d00096c803008001cf20b8cc801e2110b0001221315c00140802ba900145c800a08001999d3890800c4479d80072dcf83c0008129b3c005a100f7000241600e800040300000074080037710962880040806073000270804e1938540012,
  0xec4a000b48512180048067e8803be08008830152ac80260800f592442a0802a080386f011404804e080065b00c7f0800c08000a39ae1d88016080074f00dd34802a064cc8001a06aedc00280800dd509fbdc80127780b0007813f9800240a26f0001e608007db003264811a4383000030531f60001208cb56f00002480141d4634002a08009ef01d60080b417b768001819e4a80012080110524c7c48042380b400016044bec007a193fa0001e0417ac000c0fb2c40004060dd400968e4688007e08018b900545480560800581012a7080d608008a500869482600801ec500802c805a08036b901b650800603e71c001e0964e802b201b26c00c00b037400a208014b100ade0806a08338cf00005480360be1a000f214abbc001e080919d001480802408001b70800527019029003a1f3c1400420803d0300d2c08006,
  0x8020a10397b0814a0807bef00128481ec3f4c8c037a080097101631080069a939c0132080472f0064c080d6081280500024c801ebd7db8000c51edc0000c0800e4b0fc2288012318c24006e3459b8001c0802e9d005a90803e776dac004602ec9800201503e800fc0802813014bd0800a28e4a400140c7043100000480120800565025f10809c083f10d00033880e2480f54000e080ef6b000688803408011a70298b0806267783c00f60822ca5000160803c08000e30319d881a40805fe301af6080720804adb00c94481c2ccb4c8011a08053830002e4824608004bd027478801c08012790b4780805408033830005e8808a0807885003d448012081f60001208000e5d24a04802008000b50800239075ea500e8d5e25c004418707c001c08006f70020ac800c03258c00b40800d0f0c26648048101cdc000608d2383000030805a78f684000e0800d871434408006082b81f0000ac802a,
  0x32530007c0806079002fe8803e6697640018090d47300002c801ea9e0b0004c081594d000648800e081127f000e3c803c08008f500a0ac800403656400140803e23008a2c802e08276530000a8803c08001cdad67c0803208059e30026ec80283a296c003c0800fef00381c8146080d021000148819609144e500003c800e066140002409b668003a08004e1006bf4803c09e31c00500806b95005614863c080179f0022e4800a08007570053a0800602dbf400aa080005308000a335d401003a204f840006080ffa9000480801e08004cf00d44c801a1c5430001208026050017248066022e2000a8d9c0900066080010703244c807008003e58571e48006080069d916f388098040df80046081052f0001a48050080be1500049c80ae7c0be000280366300062228794000a080c1ff001fc88014c051b00064132258001e080dd230002c480c0080149f007cbc803c0800ac1009e948042,
  0x800503042808803cc6cfb0001c08006df01144880e4080008b08000b36904b1001452799800183f5b2800360801b3b000b6c800c0803feb04f3948070570b7c007e6bce68006016ef7800b4080663b000570824e0800c07067fb4809c081fb7f0004c4800a0800d552987b88030c2f29800a40800463540b6080100801697000c00802c1f5e08016ebac3bc027c078f4c001008001cf02d03c8026080184d0d424880400806869017c88806e0800a31134974803c2c518400a2084e5f9000070802e12b22c002a7bd6e0002a8ad794002608ff00001e08116bf004324803a6d38f0002c08039ef0417b880409d7f5800ba02b644000605e308002a1391f400243bc55c004808a804005a08015c50162d883740800f25001030804c290fb801f4080035904baf08112080275f0089f4809e66cb3001f6582da4001a01a3b00030,
  0x80003b14b8608342178fbc01161000043545270804208ccb4002212c3a8006202fb34000c310cb400120801349001fb8802208004c7018a8c80181dc8bc002a0934e0003234b14c003001e32c0010089b28d00008481aa2b9c38033c5a14d0003e0ef3bc005410f624001c08a4edf00009c8026080095f00ca58806620b5f4007e184f4000cc0801ea102355881c80800641050498806a080016f021684809e080022300e6a8801c04c5900044114e48001e1052440010174ec4001a3a06d8003a0808351001ee48098080019900eaec80160801319014c2880120800f2523dcb4804408001af93086c8010080094f6bc0ac800898b294007019ec0c009008000a7021d1480fc080109300819c81389fadf4029009aa5c00420800d797ba300818008000a701d80080ca08059ed0047f4817c08046e504b35c8004084e75b00009c8032,
  0xb0fcfc00460e2e0000620fd72400720240f802fa0801afb002d7c803c0330ec02020800e71186dc880140913aa700004080460a00c1d00000c800c100003b16a10c80140808a79010bbc800a080e4af000960800c1068a800aabce5f4001c28968c00b404608c01b8042914017a4f2f70002e080013d080033d02af25005a080070925c6e080360800eed00843c80fc0800199bd063c802a1000017c2695880de046eb400447ce814004c08006df2d138c809075548400da24263802340802275016e7080eaca60dc001e080c02f005d8080400802605007b00803008076c300942080449a401800220801bd700080480f2dd14d0001c08000a308000df803bc9000608054f7003ec4803803a7bc002e0405600036080001d1faf6482b82f054400f208000470d6120800661b8fc0064338094000c080017f04248c807a087453300004080b40802bbd0010e8801c,
  0x8050450076c4803c0862fc0058081e2a100021c80261374b0003c08077350179388018080155f0056788190059748003e08156c700050c800490d44c00320800af3004d2080067da37c0006097afb30000288046b4a6a4000e360d600012022d74001c080018d0b43fc804e115248002c0a6450b00001080483b804000a0080dd6f000d8080ba08006a10128f48026374b40020e0800f1707e7a4827208053150350c081c60811b6f0000cc8204080006108002cf04b385001e08000c1080033d01e0f1002a080008901adb48020240e9c002e020d00003608401e3000354803202d6500046032cdc001a7405900018265b40001c20ba5800301ce288000e069d24003c08fe01700004c806c0805dd300416c808a082ed2700093881d408009f7006f8081d820fc1000260241b40018165be4006408005cb26ac84804830d58400120800ce3006dc88026,
  0x1bcfc000608c0d0001a080c49d0001ac8004080758b000e1c80060803a31001938806c0db270000808003c70daf2080480963100060354730002408017951707e8801e05c26c003008157c100023c803aa23ac800260801391001ed4802a05c738009008009ad73a1e88006080cb3500017c80520802629019f3880980a1ed5300000880d0056aa8024208014750040c4850408005d1009a54805e282330003e0800167080037103fc65000a080013722a6a0802c0800c890017688006028b04005e080009d0374408012ad24dc00260809cd70007308054522e78008208160f100057c806c080872b001d1c800c1d9ff40006080314b004218803e085c0ef00018480100800dd562151c8068070aec00a608080bd000330806e021ac4000425b30c004404b244035e0801c55009348801240d88c000e0b4412500000880d03fdd2803de040e9c0012080014b00e8f88002,
  0x9d2bfc011a080067900c57880ae0bc0bc02820815c790001b88462080052900e2b4804c059b44002ab1d848003608004450155c48024d072bc00300802027152e8c805456481c007405bae4002e01a50800240d9170000c079e1800444d0cb00064080079d0047b8803c0800d2d001b3080140e832800520800185171384801202760000200800cf71264408052200000b1f3734801206a968001ab3e564000a032c70001e0806fcd0089f4800c0800089080051b03c6550018ceec740006694920003208095b10037dc80040c192c00a8083cda90000548074080c197003b6c802201c24800120801cf9000ec4801e1e1428000c08000e308001192c9041000c315e88003007add8001a0805fb3001bd480101023b400360922207000048800c08000110f82508020027cb001a2287ae406120800107080024108a889015c080352d00b670805a,
  0x804e3d002f3483fe080035f0058c080be080c1bd0008348080080d687005b6c80424627c00010080003d08000fb03f2a1017c08007b53e55f8809608c7bc0124080f6670001448050059054000aba6180003c0ebae8002008001a500b46880120800bcf00bf148058080160f0b9d84803013230c005008b572900004c80c008018b3009b8c801801ea9c012004177400a6856b18007a05fce400043ef07c00723196980096042c540480083d3bd0000b480cc08009ef3ba5f4807e08239a5000348802a08006ad002ba480bc08088cf006cac805a0800683003818807812d0b80004080006b0a01a0801408018d1027e38803c080127318be00801208010a3427f4c801c080024ba5eb1480300b0b1400de080003508004ff0809590020084de550003588034689460006208a08530000c48034080026b00a9bc80080800c7300b4a480a2080a283001ba0802e089148f0000b4803c08b1d3d00003c8044dbc2140054,
  0x2cf48800540a3730007e05740c007e080b2ff00084880de0800871003c04800a0800dd502a108806c080013d060db0800206dd74000603dca0001008060f5014e8080300810edd0030608026085f95f00008c809ac0e2e000681cb1d00052a0251c001408001df3b239c800a1ebe50006c342b8801400800a750023a88456c4dfcc00160576c000482c2dd0003e01a6cc0030080f8d70014d48016047418003c38e830001208107c30000fc805a0952f8007eb82e4c005a080052f2bd868803e080f04700224c81fe0803e09037ff08016027a1400060800aed027af880187d17380030080102b003048803e0842e4d00038c801e5ff3900058080025f043f8080200800449004b40800c0822315001078802808018350591a8800e01a2c400160800623042f908036a3c734004214e1a0005a1d35440126080004f08000ad05eda10072,
  0xa3f3ec0024080370100102c8014080864100107c806c0359b400b40805c2900f0c480161979b800da0824b690006c480ac08005cb0b8704801407574c00480474c400100805c050009b480380835b1b0004dc800603671800840de8c001de1373c402fc080065b00a62480640f2f7c0026080f21b0016b8802408005bf0196d0835e04d01c00140d339c003408017ff0255b480240cfa14000e0a5580002e9c0264007e08028df003fa8805604a3bc00580804609006e7c803c08010730676d48020080281306cb9c800a08006d9284100800e0802ab900aa5480300307c400100800a2103330c800c65967c0032050438001e080296501ac8480220801efd0c7ba88086081123900279480a076b87c00b60299f002d00835671000370835e0fea8400060804d0f0023b880480b3e98002a080341b0080dc8048080029508c6ac80360787c80038,
  0x34383400046b285400800804903000314801cd70d0c00140801421014a148004080be5d005ed4803c044eec008a08001bb20f7908066030654004e37090800620801115004114801e3ca7a8006408127bd0003c0806e080d39300404c8292080128f001d40807e08013df36740480420800427004740804a09cd04013006324c004a08004c10e348880dc0800b570a3f808014080006708000e903f809004e5169a400641048d4005a6edfc0004a284f0c006c1cea5401541d5bfc001208002dd0109c8800e08025ab0007fc802e08054c50194108002050b34005839b46c012208068d1004b288186080025908002d7012b9d024408006652072f48030080006708000e313c53d006edd8b8801ae1839fc011008035ef0008d480a8086755b00009480040800449218bec8020677ef400108762ac001e6079f8003c425220000808003b934d810808208002cf193f448024,
  0x800de7192a5080a4635618002a2a3424005808176450000e480b6082c78f0004d8809408000170ebad080ba1e552c007e080016f3f69c080980804bd9000c50813604d664003e080152b0070e8802e83f61c0030030384001a080c065005b78804601c4dc006008000b5144f9c80540800713012eac85f6027c68001e0a7774002a6376e80030566eb80012080a03300190c8130300000371bcec8012080dab3004ec08050080004f1284a080580800305437490800208001c91ff7d480b21bee98001e0333fc00663e4180000264b0ec002a08035650169e88046c2daa4001a0800d3f2466e880541eae40002208023290074dc80540a2f8c700000c803e81bdb801c008182a5000af88060029628002a080037103e3dc802a0800e2f157cb08030099ed0004e03a0440038448c0400d008015c100225c818201f6a002ac0854c670000b8804e,
  0x31d2a4004aa1e660006008003f503cc20803605f4d4005802637c0020080143b0656fc820e0801b3b00cd6880d80800fad000fd8846e0861273000234818c081de1500011480306c063c007a3f2e3000220801b2503a35c8038080745d0011b4804c08002d70a7e2c800e08015290ee97880180805b01015898807e08008e1293bfc8018526244000408350f90005c48026a6fe28002a0801e0b085ce4801208004d5008660800a066e04001e08217210000f0802657de2c00180805aa900523c801e0803653007f28809c0800e5908d7a08006080004908000b3150c1d009402e14c01389118a402c41e7674017a080b4f700078082122457ac01ae08000b308000ef859801003611b98c0008048394000608020110029988006080085100ca24804e08024d7001690800a0800101029094803814446c008847088c00060801ddb010590800e01a30c00540801b05005134800c0836ae100008c8022,
  0x2a609c0036255870005c080cc430013588022080051b04e9fc805c09dc4c000a12eb98000e1750dc004e08014cb0012d0801008003550800445004e91006608004fd05e59c845808d01c02f808041e7000a44806e080f8dd00065880060313c40042c98db80004080013d080061101b39100320285a4002e020c7000182b3080000c08038c50062e88014080115f01234080ee08d79f300006c803e08046c9002a088016085f81f0001bc801ac012e8002825dad8002a059ed4000e080b89300018880ae080020b01f78c802e7ef210000e08001bb105a3c802a080d8730006e080dc080002b0eaee88264081c5d10015608128271e50001e0802e93006f4c807c08006d3008604809608003470543f082060866cad00008c81ea02f2b0006808517db00004080600226000034089f3b90000a8806006f828001a080011b01454c80100801ebb004b3c804e2fd0a800380805fc50005a88022,
  0x802267052afc803a08000dfd6dc10803e0839ea100061c80280a2624001aae9770001e57103c001e081a69f0001588016314fac0090ad3904004e086c5e10001b08006080fc2900050480360801b73001ae880d4080a4ff0002b0801e080790700d684801c031cd40030280000308000b3b03b15001e4e3ae000304d3340005aa2c12c005c080042d03972480b406ad24007004da3c006008007610e277c80020800449012ea8800a080016100b5a4800c02595c006c08013eb00a17c804416773402220675c80126080092f0bd5d4844408007f794be0c801608286a5000108802010c4d800822ff514001418998c0004543834000c080022d080055d0156e50018272754001e88f200005408005cf0088c8802c080024b069700802808001b10b67f0808a08104bd00012c808427da7c0012080375d022470806c090dc8000c1e8e80000237fe140010,
  0x232f800c0080428302b788801e080005308001a5204d15006601cec0001e0805c090155dc8050080413b02f05c84ded3a388000c0800e7500ed90801e080179f02f7cc801208045ef015450804a080fe2f001384809456aa5c00301361f400143752bc005808112eb000b1c81be02ce40015c080011b0b96f880100800a6100283880185b48680014080038b0e4a3080420228ec0010080587300033c800608031450014a0801e1eae9c002a08006fd014070800810cac000340b35f801521c2c44014408751090000f480240800239dc795481260803ee104f958801008006df007e18800c207960001208003a10043bc8054916fbc001a0814b1900122080dc15178800120531cc004a0801ec7005510808a27d18400ea4e33c800b20831b610003e480480801db30415ec801a0800293009560800a0d1de4004e080aaef000150826c079898027c3ba860031e,
  0x801d9f017094801e0bd61806328518c4000c62625400a0086750b00003c80320800805135bc8800a7d670c003e2518880010081fd3b0013f8801e08013f9006bac806613731000fc804e88003208023c50054d4803a1da7e0003609cceb300000c810408072e300f7ac8006082cd110000a080ea08007c3769b7c80460801cb703e04080181e44100014080165501802880160800af300387c801e08005774b348080300800b8d0034e080b00800a7b001840804cd2a57800960803eb9013ca4809ec5cb400228080348b05bc7084bc0807dbd0164988028185aa800022dad140006095038000a0cac74000c025854002a08001c10418f8802c0400c00090063860002a08012c124df0c801208066b901f598806479b660006c08002d7a0bd38802c5d88d00006082a28f000064804006164400960e87e80008080016101a818802815940800a8,
  0x80092b036bd08014084cc800ead7ee64023e08009a3007668800c5570a0004e08124070004a4806c08001610800259078e4d054e080013d0800641017d11000c0800a497e1c8880041d8fb00062087181f00011c802408031db0008ec800a08044650003908020052a30002a080187d0b956c806a3fd1b800381c4818001c08043270258c080c60bd9fc0036080721100df08803601ce3c004a08002951a7da8801208005ad031aec80128eed000034255eb8002c05b3400030080109100aae0804c080238300091880fc119e50027e374b94000a6a4ac0012c0800fa7039d988158080a4d50028e881866d196c00fc0801aa7020714800408000c1080033505b4ad00660800e571a05e0808410000436c8f288020a54a08001e035e54009628b850007e0378ac008208012b901db5080180800191047880807e080017b03b934803e0800821063158804e080475d0020448028080085d00201c800c,
  0x4f12800302b6668003253f204001808000e33b4bd480422ca9d003881adde0008c08022db00e618824499d8c0025e47181c004a0800301290290804c08031ed0023588056080353b005c54800401dd0c00980a481c00040800493005cac802c0809e0b002eac801608021730f29b8801e080032b1d2b6c804a37e3b8006a080037700ede480e407502400563f3d90003c15bb580010081bbd500016882700800259006e58801a127d5c0048080eacb0009a4812a08004690cbac0800e0810ccd00209c82f8032b740108081227b000dbc806808002b307228c8006080801d002668803c0853441000070802a080033500d4bc800a150978004a958d8400120800bc304a110800c0812505004888801c0801d7100132080260800cc705936c80781b218c0016082736b0001f880bc080001f08002e31227810070a1d4e0003209d16cb00001c802e080f035002be080ce08080ab004c3c800a,
  0x802b7b0005cc80b40804859000e8480820e4d98002008c00801a208019c7028554807a0801f7500f880801802299000f40802329000d68801a05e49c003c282c8c00de08001cf1054008082080052f00ea24817408001911e921c80500800b2d015e2c8048080193124ddcc809c08031d50031c4804676ff200072080075165213480360d85100006054294004a080210d01dad0805a04972400d60877f5d000030822801e18001f20800a8500539480504bb35c000c080020908004cd019cad00c40511bc00128ba388001408018d11d1b308006083ce5900004480602d4eac00580806809000aec8002711b50006c081de67000608807208005652476dc80249d2bec017e08052c7002a3080fe09281b300002c800608003ad109f2880180801bd700bd9880421e7864003605ea680028080277302bab8803021c88800300800059080007f71a8b90030030618001a080c827004a0c802e,
  0x8007b50046cc8010080e567000fb4804e0803229033c90803c7addc8007408e9975000010802213692c004a0d89880100080016105a3a883ce0800da331186482f82e8ad4009608001014847a0803e0800167557264802e5a2238001213b594002c080aa1500030480168546a0001807fc50001808000c50b688080509b93e000100800e4b004440800608353fb0000e4800e080d493000928804c1f23000074a83ab801260819ce50007b4805e33f150000213bc94001e0223d0000caab76800a808000c7080027707eab9005254a62c0032034fa000fc4790a80004080259301cc2080a222cd4c005408e9d402f40ae4d400960f88e0002c780ff8006a08c47dd00003c801814142c003804aa740030084884001e040a78000a5507f400f20801d3f01c70080ca0815cd7000204807e3062700086,
  0x14e53400043ab9cc0068080b7cb0006dc81ae080003b080017f059bb100660538bc000e09c68f700000880061697bc00720c5db8000ad637dc00c86d81dc0006072c380078553a780010459048003c34a94000200801d5311c980801208522130001f4800a6aa0b800020e914400124455200078080089b7da730801e080185501672480180800119019f24800608015050236188052036aa4007aaa8760000408002410800425009a090054080121f00ced0800208015d70090dc804c088441f00003c80780810a3300012c80f00e0e5c025a08655ed0000b081fc043d2802c608043b500134c801208191e10007d8802208003b327f6cc80480800083080014b0730450044031c64002a08006bb0826e880180804219009748806a04fddc0008080035b0bf2048012135c40008a0cc5aff000004805e080ec6f000f90801a085fc8100020c804008014e3003c24800826c2e40090,
  0x272ad803200800db7002d88806a0800e1726961c80aa6a6ac000760805ad300035481d6080097103924880300800e9b002198801e0440fc000a08078ad0008e8800c080fabd0017a0802a084522f0000548042080091dbb528880900800199028ba8800e01cc940010147324003205a248006c0df690003c0a4de0500000880106f1c68007808000e9465fa8800c080004956d8d08032080332500051480d6080246b0066c082f6090a5403be6ad8f800180304380044024e20008408007d30c22a880d2a7d2fc00cc151dbc00060800ad92bcd50801836d2a0004008002e7007b60807e36909c0018081fcdb0003cc803c27a88400060800653006b10800c080e39f00133880500802a6b001fb88046080007f08005ad02bc8d408408002f5011f0480bc03f6c40048080011947a79c8052081f4710000d880600800c2500bec8804807c188012c08003c731cbf08546237f0c0020,
  0x844d73000304809c08011a7003d4c8004080cfef0013d48006dad3480060080116303d51880140fe650014808025810015608024266838000608004c70ba6e480660800713bf8800804e086437b00012c8014081b4250004248018c1a93c001c31c8cc00aa0800137115280801079416001d008020e30401c0806c08002a52f85c8800a1af7fc012e329ac803340903813000030814a0934fd100000c80063b11b00032082e501000094800a08049ab038148808c5669200040176ee001d4101e68002c080238300e960807808014a1003cb0804c034ff8000e0248fc000602a350006c095078003408008050f1b308020082cc0b000b30800c08026cb04b8f880240800755002f308004076e4800da080267b026aa48006081d80f000e1880160807e35001c5c80303e946c007a080072700791880b8080009701ea38801a36205400660801aab000a18803c02fb60013c,
  0x79dfc007e0801a8921a288801c08004fd8382c0800608010bb061734808c08000ef08001eb094b45002a230ed8001808000bf109238809a0800e353564b481224513a003885ca7500008116c00003008762610000208018267c10003408001c100f738801e02235c00742ddcb4016601b3a801e2080014b01ec948004080333500d164803c080204d0d3c2c8032080028101a5f0801008010af01923080180805b870182a0806e1fe3a4005403e8e400a6489570003c08047ed000f488044111af0008e01fe24000e080317f000808811803a2d8000c081357d0006908012be21a400568086000006080b1dd00170c801c080008923e5b4801e684d80001406b67801fe080e9e700025c8162a98b08022e0800ce32fbbec800408017f30867b4801e596dd80006080794b00021c801249f3c8001e0802aeb01242c800c080029501136480500d5b740378,
  0x800f4d003b788006783f1c003c264c4400060bd388002408019310680b080360a324c001e080026b0124e8801c080068525d790800602112c00aeb917c8009e0800b6500858480cc08070bb012b8480d8080019900ddcc824626dcc8013805e5280010029748009e080177707d074803402484c0002080085f00bd20802808047bf00303080240bcb0800180800fbb5071088092040064009c080127d04138c80647146240042a57ad00066043dac0002661ee0007608002e300bb74805673e4a8025008038570008e880661e43a40006653910002409d65fd000018806e79254400be08060bf024ed0802408415c7000528805c0802c69000770806408c7919000048807811d64801220800c070154cc80e4080de4d00472c81c6084294d00006080780305d000180800e2f017940805ac11244003ebd1910001c57a6080032,
  0x8033d3001218804e080022d026b5c80121d81e8005c0801e2f042d9080ac0802803000738802608025b105bd8c80101b06b400067ee5e00044080137b1b2a58802a0803e400360800313364b28802208040b702f13c801a094da85000020800a088d985000054805a08003a101f1e882a85afe0805220802149001f3c80ac0812c7100177c8012080040737f9688014361e20003020c9c0002a4307b4001c07524c002608020c5009028804c0801d890064b0800602583c0078080032b08262c80126341d0000ec29a94006408192830000cc802a0daf58000e0810a8f0002b4806a035dd8004a0827d7f00005c806608058ab02190880c0849f28001c080217d006bd0809036e79000180931e0005a080357106210c83c6c69420013208005290d148480360399300132080b68700ab54813e080bf7b000cf0803e08000a30173a4804022b87c001208204fb0000908104,
  0x80091d00f7c4817408002a1179d648570a7085401ec080017508004e1019ebd009c0a40740018c47074001012762c00320800ad9536858800a0d5e1c000c08f54400420800e9b430e78801808ba4850000188012080055700ec7c80128bb300002a0a3584004808031450011dc8042da4bb8000c081f145000780802c0802441000b78800408003b3004b608060b744a00006086647500003c80202487bc000a080e35100240080265d5b240012023710005204095c0068b7170c004c080003d07704c800c08106430034d4800602712000840800bb99981a880aa115ea4005e2a7638008602a53c000608255f50000b0800a100001d08001510bea0500a8083ddf30002dc824234b3b8013e0815bb90003ec8016080076154d9e0805a021d2c003608000470800059800b810092031e5c0334085a3010000b4801e01e438008c080028101e82080401c4520003c,
  0x801c3d03b730821c044c8801145048d0001422094800180d4ee8001e367d5c0096065d70001208002bd0d312c80d00869ac100003c80320462f8001c69ba30001a42a22c00b20800ed101fde880560801eef0026e4800a080dae7001548811008005650049e880162c1fcc003208153490001488082080127d0293048006080029500a638801ed88c4c001494cffc000a08017f5284820803208168bb001f64801e08002692724408138083dce5000370847803e220012608808af0001448192b24df0003c8937a800080845c3d000098800408000c5091da0800626bf2c000e0809203005b5880060831e1700028c803c0316fc00e808001751060bc801208005b32bbe40801a1e9b740012045b980012a81934007808438c100008c8004083782b00036c808601b5c0004808009431dfbf0808e8e1274005c08017a500e3a4804221f9080012,
  0x48561800b20d76f4001e080093502bcc8834208005c9004464807e08000e34bcaf88030080107300eef8801a080011508005db01f7e5028011f03400120800ad9003870801a0c9aab500000480062b145000460802da1002a0c80308da85400aa4285d000060800f31193c24804008014b7061be48008080f377005a1481260801a4d002df8800a08007db0c414c803808010930022c4801832411c005aaafce0006c0afa48005a0802069008204804c0800aa90059048056486a30009ca72538003c55cb20002202a84c008608010f11b8450800c14ad48000c08051a7000c20800c77fae8003a0801e17001f74802008bb2c0006080696b00728880302491780042962c8c003c091dff700003480061061200012080078b00370480185ce8bc000a0803fd30485888014080766300e5f08066278ffc00408a48240020080003d140294800c355d8c035e,
  0x80033b00bb1483b02478c4004c04cc14003e0803a1300a708800415a7d000240801e9503dba8801208002879da1b48006080689901348880380800283079838813e04a17400160800251080064700c4e1001208021c104019481580801087000f2c8006080065b03a100804893067000360801d990029b4801c33ef1c000c0801183017844805408001fd00939c8002080bf89001bf880a2086bf410000948016095a78001a162ac4000a080017b090c9080c67ee7cc00fe,
]

theorem S0 : RSFrame.seg 52999703000000 52999703997946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114004504010411105011540511541114514544114554115155554455515555554514155554515554555555555555554505155515555555555555504115555555514115555554555555514515555555555555555555555555555554514555555555555555555515555545555555555545555554555555555515554515515555555555545555555555554555555555555555555555555555555555555555555555555555555555554555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999702991808 0x0 D0 8062 = true := by decide +kernel

theorem F : RSFrame.finOK 52999703000000 52999704000000 52999703997946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114004504010411105011540511541114514544114554115155554455515555554514155554515554555555555555554505155515555555555555504115555555514115555554555555514515555555555555555555555555555554514555555555555555555515555545555555555545555554555555555515554515515555555555545555555555554555555555555555555555555555555555555555555555555555555555554555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999703 * 1000000 ≤ n → n < 52999704 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999703000000 52999702991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999703 <= b) (hhi : b < 52999704) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999703 52999704 RSData.cov b hb hlo hhi
