-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065490
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:49.855376+00:00
-- url     : https://prove2.me/submissions/8acb49b6-83a8-4fed-a2d3-38a93c6f4d55

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065490. Every even n in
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
  0x9859b3000010800602ff8c00104522bc003008007eb001d648078080098f19b92480620801795000f5080703e8b30015e0800083080030501d715006008004d5076e4c802e08010bb001b78803c13f80000062ae2d400360800fbb1713488024d767c000080353500046080109d27948c8024a791b4008a091ddd30000188060173aa8004208015d700405c801e08226bd0001f8809208071fb017d04844a09689001ce0800c5b00125c803a08016b528da00801808003fb009a50801408006f10092a8801c08053ff01ca70803c0801ee3169c98804a0a162400060536d8003414ead0002008027530041908004b067180032080ea350006ac80520b2f200072081a4c5000594800e08000ad479c20801008002e763318080181e30900024080cfb50033488018b640a8001a9d18dc001208003fd00878081662c6ba40014080060712398c800a019a28000c08001070124e09634,
  0x8066970016f480101108bc000608003b315dae8804245e994000e08de773000038800408017bf02cd00806e08002390554b48154100974004a02e0d801360c390c001220ff5800360805f3b0045e4801a080a88f00b1f88046082023700029480ae0800dd5001a7081d4080188f054d98802657ea04001608034570114f0800269901400babf498800160800be10fad4c807a3b646800541ace90017e080042d00a8fc80360803d21024b28802c08601010000708004080107300dc688014083a85f00068080b2080e5370003fc83b00800d01004a548220086184900006c8032080467b00054880a60800cf10e70e4802c080033502ab9c800a0800655045660803808148f30019d0801eca88cc001c08055f3018f0c8062080569b01c7c8802ac67f7c000a08e324b0000308006080010106b0648006028c98003c080021d46284080680805e0700f85081c80491e0007c57a068013a081ffc300007c81c2,
  0x8f29a700004080480bbfd0022e084a3b10000bc847a08e908100002080a8080010106adf0803408f96e9000018801a0804d65004a9c80460887f3d000078807208052810004a48024080013d11178c81080803209000684807e85f6b000a81a89e000020229fc001c104d6c000e0808a19002db8801090a27800480800a210246a8801e08007cf077d6c80080800c6d183c14801e418670003466712800480805999007c0881c2049224001a384a6000364242c400064e4888001e08009ef2683ac8042080008303e618803602c2ac0084080341306e3d4841408000a708002dd04897503841aaac40010080a1c300029480200802e930014a4801008078fb00084c802a080024120eb30805408009853ce208803008001c900b5988002086223d0002248042089260000a09f63c005458ee94006008015b5003354805a0800a930b0a90803603147c004208010f10030c080200d19000096,
  0xbac84000808016bd018bd48046331278003c03b52000180800185021630801208cabf100003c800208a6615000088802802281800240800277037cb0800c0827fbb000078801e15ef6400c66b45700068aaa94000840801cb500186880404f2d6800320d2e8c002808009490070ec80600800fef0024848092080138703bba0801c0801d4b0627d8818c0800125080013d11289100ba14e7f4037a3f7d9802d40801b59088d408060080007f03ed0080080811de50002b080183b0b40004e08006df00274c80941d574c00960800edb0c0330801e080064966a9bc803201f2d00048acce20001c0803071005a488038031048003608125b9001eac800601c7800058201b70001208096e5000564800e2eb310001808014e7041660806a0800cfb010c148054100016f03c7a480380800209080035f02c355000a088832100006080f60801085022434807804d79c000e0802eb100add88054,
  0x2327d4005a032080002a0800293711b5480902288fc008406070c00940800f17001fec80a208008bf051d388044080a715004a90803c0817203002608809a080074b003bf48002080041b005c6080405e8660000235870c005a07dac800160e3fc40026082bc51000370802a42b87c001e0801c55001d20819c08006b9daef6881a022f1c8017e080735b00096c81980bdd44001253ad98018240db7c0010080074f001fa4803e268f58004e09644110000148030147fac002408114c1003e84802208105050005d080860801241018794804e081689d000118800a08011630453e4800e09d31010000088054186d9000100938d000ae22fe540006069cd80026080064900694c834e08002e7008bc082ca2387d400fa08000e90156188206084b91100010480a8080015d01270480040801e4d087c84800c08226b100008480120836c47000228800208007cf02ae448010,
  0x808207000b1c80620811bc30007d0801c0801391009d38805608002a50c8024800408003a90251dc803e0f1ce800480801e950040b880100890725000108807403c6d0005a080db6b004e0484c008005d5023c94800c08004270164348030080057769db9c800c2785a4006208013c300156880349dd2e0002a080a1a5005a6c80ec08013190109b4804e080dff3000128809608030850292c480d6020040007e04f7c4020c14d88c005a38f398000c1197a000300800655024800801c0800611004f38803008008db0c04f880240815a00018080fd67000210803c15cdf8004209f77400b07ebd14000a071e80006e064b7c012c08009490cd67c809a0801ce110552882b8080028100e538810e0814dcd00092480bc4ec6bc007e080b9dd00068880244ed8b00096772054001c0a704f100000c804a5e8128001e08045ef0026bc804608010fd10f050805a6064bc0014,
  0x18f1c80020080076d002d38800c0800b89052be0801c080435703de488006026e5c001816d72400080801e6d00116c80125f4278000408a868f0000308038a38a000118061fb0001808013bb025920801203a9bc002c080ac4500037480180814077000164802408005810145fc801e99a8d000581050c000ce38158400a238b760021c0800053b7860884cc08000ef02025080380800cf1003d60804c0802c9f001f68806e02006c007064b7bc001208000e50255a8802c081289b0000d0807c596da800681168a80010d940e800600277c80068143a5800a20800b11024e3c8046080005908007c3035b39002c0802329019990801008029ab0006908084080404302de288032040ebc032a33b270010c08003470502f8802a696174005a99279000300801393001b30808608014d506e2ac83c608249c10002088016080220f00251480062bbc000036,
  0x8002a100a5ac80ae0261980148080006d0800a390205f900140817daf00037080340809ba10002e8803e0800d3f00283480640806b0f010a4c808c08008cb004aa480180228f4005e127200001208086e9005ba4814c0879b9700004c802e0c9ca800200805e21001b08802a20c88400a0033a5c02be801ac8006808002ef00e55880be0800a7f23e1348126040500023c0b6fe4b000008803604b50c002e080017514a6c0803c085800d000318801808224870000a88042080973700045c804e080178d00b778806235b90c004e080009d1b657880041028d000620801d41000f64801206e1f8002a080033500b02c805a080d32b000aa083880699f0007451cb3800161907dc002608671a700023080360815eb3000224802208000470a5a8080780801faf0031508020082a7ff0005f0800c0801bd70025d8806608053ff0003dc804e081456f0000d0801e1951e4001c63854403000800223080059f0121d50372,
  0x1da5c4016a08024cb000628801e0803eb9000ca48012081495f0000c8801e08001b1230384802208072b3000e5880060801db3000e4c801802591400900e01e400060ac7a0001e1513440014200f540018080018508005f3009e3d001802c62400820800617054c4880085027d800ae08005c96a315480d045b04c00f80827f1d00008c80ee08010bb002a00802a08000a3066d8c830e0821f53000110846208003df9d8bb480280ba33c004a2a123800161229c40048080155f000c84801208008590e7c48802a08069b501d7fc801a0801cc9002680805a0bdb9dd00000480a08b4b5c000e031cd000120800abd091334807c080b705008394801408031670065b4805a08132830001d8807c372180002a0800071027ccc805418cdbc00b0d3a89c014808019990f5964828a036f800004083ad4700046880380801675050cd8800a0800ed50027e480480455c400d2080b215000b40827e,
  0x389880050a707580010080032b00da8880561f9c4c003608618790001c080961318240016081d869000e8882709e9748022e080037100f63c80d41feddc00300801163003ca4801c63699c004e0800fad1432b0801402d45800540800bcb006500804e77dd64002808026290005dc804a70348002340f1c5802be08525310000dc803c080227302e1e4800ab5d010004e0dd034001e0803f6500f9788038080026b0163d88012086bb15000034801608007370800869002029000e0801b250284548028318dbc0032410048002e080e717000174807e0357f00030095963500003080020d258c003617d580001e884894007613da18007408002651cfff080707a7510007a08042c500289c851a153918002a08076850004ec808c01db3c0004a1cbd4001a0800dab590ec0801c54a0680024080024b02fac080382be490000a,
  0x805683000bbc80a202bb88004808003b908005b300af4901860ce00c02b29a8a780172642bc4000c02ea94001a049a9800f0085866d00002881ec0c41e001740809f610038a88004080064901449080600804453001bf080120487d4000c080007108001cf060f85008608044230287c8800c083db410001908004080038b01cc0880544d3e20003603714c005608025d90028e880b40802a1d0005e080280800af3004410801808cb16700006080423cf42c005062eb140060080d0ff00272c81020802ec102ade88232321744036e4a71480010080016130b6e88024080033d02a4b080121a8f14003c041574023a141e40006008003a900a080802408037a300f3a8800608a80400320813fbd0000c880220801337002064807e808428003c03741000020801855001514804207c19800480800a9701ce58800a0805003004434803608d8e8000608004bd00d32c802a,
  0x802d0705fd84800c37e714004e080046300ae60804e08004c7002e5c8140159a0c018c0d7bfc006485f79400360810d11003a68807408067df000610805e080285d037c2c80202435ec004e5a108800064cd4f400640a2296700000c801851b70c007809dcef900000c802a050190017674b9dc006008001e7012584801827e20c023adac360039408016cf0645788018080017b034548804408022090101c080169e56bc004e0800c41054228801e03bdcc003ed0e040021008006cd00412080be08009eb0339fc800808002699c89fc8016021bb8000619cbcc000c050a3c001201ba200020022f6000a8a448b0008e01dc04000c0241ec000663e3d0000c08000b51698d880ae080028701a19c80300801e3d00107480443ad0cc005a08023bf04024080ee0800e7d05856c80020800427054560805a0e12bc0030,
  0xb3268001808002a5017da88042080634300047480120801279038280802a080020903564c800e03253000120800de722a35480a007b0b40488113044044e08004d5003000809c0800133013998802a1a86bc003e080788b006f08800a0825e53000c248038080060d24663480121976f00006798904001c081d8e7000174803e56a670007208022e1000d2480640803dbb004134808c0bf232d0000048066080091d0019008012080e2c100016c80340801f511787ac80120811aaf0003f0800c08039af056dd8806608003b926b794806c0d1f4c01380802ed30020ac80b00804603000d9c80d60be6f8002a5d921c00380808ee700071c802a31000001de080001d27252c8044d3b3a4003c0f43c400fc0803ee100ac948180766a3c00ae4ea1f000c0155f90002202d7d4003608000e908003550633c100480800295009c90808a08054b30009fc80740802f4d000874815a08221590007808096,
  0x8000715dc780802c080ad5d000cb8807808039fb001268803608126f700013c81d8080014b0a170c825a928568019015ece8003804301800040800f670a39b08008080006b4874c080049a3ea8005638848400161f99e0007e08047fb00fb94807481a994019003782400080d263400160a1be0002c08000e502c488801e03b804006644b9c00076085f237000084806e13dbb80082080003d08002ab04691500140c8644002201d838001e0569ac0006029c4000148ee62800460377c400b40800a670bf9c482c02c925404e41a904c00240801a3f09fdbc806e25cfd800400807b770070988026125434003a10afb8000c080008903a5608012022bb400b60804643021490806c03aef8000a080064d003084804408022db00ff1c80640c1fa4000601be88000e044884005a080e2d9000bf88070,
  0x20900009001d5a000ac19d2c8012c1257f0006808127610003a0803a080024b4eec6480b40805671000cb4803203eea0000659e16c005a1f83a000640802ccb0020888020073a7800460242ac037a08077c50059d880ae080023b6ba8ec80720fa53800362300a400281becdc007408000e503ec5480640802911061c5c801a56ea4800d227f5fc003a080041976116080240848580014021fb000344486f8019802fec800b608019b5023654802a4d44a802140f8d3000b0081279f0009b0804808087a9000700800a080044f01d54480069e286000728b970400020823ecf000d2880be080396b00dc2c80c60802e37003bd0806008015050e007080fe229aec008e0ef05801d4080011b0a7910809e08010e700d804800a080010d01c7a0802c11db7800460814d530023ac8032080857b001f8882020804eb30093b4802a,
  0x82df25000354802c08006df0311e480fa85fd70034a080033d080064900481d002a081013b000388800c0299b0010c080c64f0003d881ec080060d006ba080a408da8800ca0800959226c44802c0b8f0c004e169f100006095ce400528c9e20000808003a904f030800a5d3864003c080132d195c3c81680804879000a44802a2c20e00036080015108003fd00c9b5008c05c5dc009c0279340124321ad401222be568000c412cc0004c358d88008608036370008e4803c14b86400780dd2b401b6080059908006ad002f79010e17bafc021c080c12b00020c801e253b28001c08001e74c4a00803008613c1000060803808000a723b0308006080013d0800151015d9d007c08160330011dc809008000c706d92c802a0951780012071ff4004808014b701ed5c80c00479f40012041be000140bed9802260394a40168080029524660c800208003d1004168800c,
  0x170750005e0833a2b00009c801e83c1780312197634014c1e6fbc006c0805b7901895c80400803d1f000e1c801a080150b01d290822e0803a1f0008b48054082de1b00041c8042080060d2c4ad8802208004090149dc800c0800d87205d3480380800f293651dc80220802a6b000678802c080242903092080280800097080026502e231001808007510343e08030026700003608177b500051c802633e04800240801763014c0080420c9d0d5000004806c080073701535c8024082d9f70002d4804202a928004e205c1c019608003fd067ad0816208012b30f035482ea0801e4f04250880460800757033d8c830e08072c7003a70801e08059f3008354802808002bd374b148012080074f086520805c08044a102e4788046080003b03c6548002d73fd800f00802665000f58801c08001cd08003ad032641001e1b86040008822704001889791c001602a85800420824ac9000834802a08014e7094a4080d40800f0d11ed688088b089980036,
  0x804db10022048004ae5ae400060ac29000180800a610086a08014054928002208005a70e57ac801a0801c4b001c40807cc0eb680006080496d01c8e4801808027b901a58c800c08034c9075144803057977400204816fc002e17e0f8002a08003713b6e2c801e070ba800440800a990015e0801e53677c00040808c530009e4803662fa9000ea08f9c2b000054801a41fa88013c09164cd0000308008080605f000620800637c8d4008208026c903c09080240252780038080008b0f23c8812482be70026408070c700dc3881f8c5623804d4080015103765080384efac0001c080dbc7003078801808001070e01488014019d30006008013490053f0804208109f70010c480222b8318000c3266d0001e080181301296c8002b90e90000c1dd658006c085e4530000e08048046e500012080110b0bf104801608003f1025680801a080426100085c801e,
  0x280ee40072080047f02f7c0803c0846909000318806002800800680800d79002438804608075a700fe1c80020825a7500015880282f6388009e0800f95131aec800c0805ad301a204801008271090001a4800208000ef00f520807e080156b00860c806a080a60d0003908072030edc0036603fc000f68e0ac4004208009d900405081a008004630f36b0822601e74403b008001bb08001d3009e2500ee080175d000df8812c081500b003030801401d4b8000c7cd6b00004080100f11d558803e0800eb1008ad480120800da32371d8802408010250035808054077b8800826e20d4000e0b79980088276a6800060acc32d00000c8086b0de9000220800a670f38ac801e69063000080800509030700803a0800011139f4480d80c7f1400b492b8840030026b8c00801c753c00120fa3d0009c08009a9003e3880240800c9d50c99083cc5240d804c2030aac0018,
  0x8231d700007880aac1064c0022022080001e160014005401a034002c13241c000c01f564004c08055b10008ac803e08a4437000058801e441b7400940801d950011948086080955d009098810ec586c40076080010708001cd0412e1000808191150005f0804e031c9c0006080147105d9b8801808eece50000388070759978003c2176e0006e080314b01b01c801e080004908004450fd1390072323b040030081843f0024bc812c0df4cc003a7bc618000c08022630019208008ac23d00048080019102338082b001a5e000440800d8b00137885f4080360507ba30802a080041b04ad3480122dc428006408451ab000210804272ab0c001821219c00080d1ca4000a080030519edf8802c064c40003c02c6180024088b80001e213004000c1906dc000c083b2c300007480240801d530332d480280801ab9004254803e2ca500002e,
  0x803dab0006c0802608256b7000694801006af8c0038080bcb90001ac80060800f31007a08801e080835300d624801c051c6c002006ed340040080016108004c702c605002c69e9cc002803e004005a19ed98003c8af5100032080032903f5cc801e0a0df004a208013bb35b5848326261a60003608642a900004c81f80a67cc00060cfc98004e8c8f94000a019cc800300800175065dd88018044aa8001a02c894000a5a3750005402a978001808011e7000d088060247c38001808000e3080020b0cc229001a58121c00e24fe750000e080c51b00016c80b208008a54923308020a971b000a6246e0401443a46dc00a40800053080026b04d10501060800f6b009fd881026508a4001a01e950004e080b8750031b480c4080017500e424852208057b50002b8801a0800407104c54802a0818ed5001ea080483e7370000c04e5a80010,
  0x85fd29000150800c3051d8000218fb44002aaee780001233e134001c090b48700003c8026036dd8002a053a340082080007f08002d7090d81001e0931d400f8080150b00f574800c208dd4007c0806e17003b7c80a808002591b68648056080157d0c8788812c3e419001d201974c00c608428b30000c082240697a801560804a5d01af2481181f61f400260800985002b7080640505c8004e035bd4001e2e3ad000960bc8ec003e0800107080021d12a4a90036873e8c0022080077300b4d8800c080003530da40802a265074009c0800335048e64800e0cbd28002414c330000c080564b00d688803ab22f9c008402e824004a01bef80072a588b4027a4f2690038430943801f2080170f04185c80681d1344001c0801b7f000a748014081370f000d6480e4080027707894c8054adf2fc006c2ae1c40016,
  0x8003d700b2a4803c080038f080055700a50d000608004a908006cd006a0900064af5a40012a3e0d8008a080003d08000c7b02b250030080574700081c8018080003b2e8d8c802402d8040096b03310000e9330c40150080139332320c80a008c88c030808074a700276483c682764800280800301a373e8804e0cb67c000e08008bfd9c07080160807bc7001c4480080801885004dcc80060509c8002471ace00028286110007e63153c002a0806b5f001800804808be05d00003080120b0214001208007c9561fa880502077180064b061c000320800a9700341c814208000c702f4d8800c153fc000080802441037390801e0215bc0076893d48000e0800841003f9482220b0158059861a268003c5bc38000320829705000134801c0800ed54b2454800c1e735c00140804c2d001664804608019db175f3880020810ed90002ec80c40d50fc001808000b3053c1c8036,
  0x4102280192035c74001845eb840064abb4240006094a07700003080420a3584026c041c4400ae775aa8034e08286a5000104800c6dd4440034080568900036c801208061cd001ed880ba080065538a99c800c08c85c002a0801c8b00ec888044080015b21e1708030080041902b630804008004e10c59d080120800b653ee0a480780825f6d00012c80120235680042080017b24312c8024080181d18011480180a250400420801231039288806236f8a400ae08015bb01de788070080027719df58807e082cef9000294802602f8d002344444a8008a01da74008a08100a50001c0802808e2cd30000308006080143310e69c8018080276d0034d48056080b6ed002fc8804608007d392100c804e0e59e0003208001b119d53c82b834fc9401e008013eb00208480ca080b46b007b4880866f475400780fd84c00580800a1f00678c8026082c5eb000140801e390f940034,
  0x8004450059e8800e080348102abb48046080026b049aa080b46a14d800320801511000c4c848008649c3000104803a0c786000360a9e6ff00000c801408d2e6b00007c80106cadc4000c08000c108003b901782d0044966844008408735cb0000648058b0c58c002a0843b0d0003c08048080476f003c908038088790d000040804c0806cfd005ef880061dfd6c002002d34c002a081181f0030c88010080010108001cf0371b9002a25a2d4001e0801877037b4881200801bd7019c0880cc12468002300800607007160807e080049313b1548030081b97300115c8052020760005a086f17900012c80fc252d7403c805756c003002cb0c00040801cc90afefc80200811a4f0035248006080031300c17080762d31a4001a4efcd0001003bd3000549fd75800ce0804efb011e7c8028a0d5d4005415149400780802d4d00906c806c0806ee300285c804408000a702e7fc80d63477d80080,
  0x802e5b0223e080064f0dac00060800617006f78809008003fd4fe6a880e0b7eb8803461a84340036b25a5000cc04d77801dc0800d8b1314a0806c0800305006548804208005b300e144804602ae88002a080260b00b5a480125d0b40001408209a500060880467040ac0042a733b8003c31e0f0008c01a288000a148b6c0024031e8400200804b77004ea4813208000e9503f6880400894d8002608114eb000d0c80160800eb95eed80816e09a4be900000c801e0289080180095144b00001880f80800b9b12b49880826a1cc4003008012b3001434818c0810b8b0014c482040809fc1007b0c8266080207700413880363df54c003c28fb94000622f7f800220a4822b00000c8054080298f00d89c800852f2740004080930b002cdc807454cf7c003a04a418002c061880014a0801529000ac481feaa0450002803cf60000c,
  0x801dd7001ec080486dd85000f25df68c040c0e7dbc0042665430006e08096e5001fc4802e08005290234d8806c0c03600056c127ac0060080085d760afc813608002ab54049880721dea7c00c20803bad01a320804201e004001c0abccab00000c802a080474b011010800e09505d500002c80160807e0100052880843ea600003e17f73400461435c80026d27244006608018f5064e20802e058ee40032080151708e760810808129d3000470827027a7b0036008002ab0698f08052019fbc001409539ef00002c8132080e621001040805a08002f903616481264afd40000a08221a10000e4805a080035514f5088030080130d009318805c080058105f2a0802e092812500003c80020800a3d080f00801c04f7b8001e04941c003015558c003c0800ceb003f6c804201d8500006080025108002a1052d65005a08001df09597080120801ddb00579c80202be01c0016,
  0x80263b0b0b80804e080002508000497e51b5003656e1880012bf55cc0054919adc0050080d3a500130c801ea591700076080060707647c8102079860000c3493f8001e6e847c002a04a1a8001e080a18d0092ac801a08007eb003458803a081023b004a7c802c087d0cf000034800c25bddc00a80800b15080744800c0fa2d400460a125000e60801a2f000bd4801e0800aed0015f8800a080079d5eb2648074dae77401b62afb8005400801ca3004700806c08a9865000028802808007b52dc288802a5f6cc4005c11bc4c00ae080a04f000dd081260486dc002813d73c000809923c001e0800fa30020a8801e08006799e0da48034d34a0c0024056814000608064850025b08008080c5a70005808094152ef8001e06b90400c8307b04008e080021d8ef7d0803c0b4408003c08034f1019980800602103c002408022850027b48036,
  0x2f91fc001208001850800209026839001e0800a214253048024cc87b40006082a1450000d8801a0800be904f9ac8046031038001e0874da30000b4800e0852d170000d0802e08185f90021fc802a414840003c29f89800f6080060d22b0cc8006080011b2e37108026080143b04355c801c0800511336a4480300ae0fc000c614acc00d208016f92c23b0805c08043ed02ec7883ac08006fd0115e08296ae394c000a03a1a00014019d680054054bb000f63458e401260362f800820801297051a74800208187f70018b08028080179b0b5e00805c0802beb0053188046bf3ab400320801c1302e9d8803c08030bf000ca08046080b839002c34804208030fb0005d0801e0a64c400068f7d080026080e1e500031c8064080008308004ff024a8d00060800565002a48800621b61c00b0081c6310006f486ca0904e2d000048801e0864c2d0000548068019da400062a019000700830c610008708078,
  0x3d7cc404984c0e3c02a60801a2f0293a0806801997000421c4164000c0804643000424803008005fba0223c80781235bc002a11a3500048080227f0367c080120800c5b00242c80040800107080065500f805000601dcb8008408100000420ddea4000e0805e9f000ee08048304c70002e0802861001dc48036080bd5f0001388008b0ead800280800061056a48803cb4dfb000e608022db008d94820e08004cf022bd882160804fd9002a9c8002415018000608085a9000794801803cf34005a08031f70480e881720807c370004d48042080004908001eb104dc1000c0242b800b408008cb25af40800801a090005a2d5b7c000a0813c990021488008a588e80036085e987000074869c080007f08003fb0262ad006cdb98ec000608001670659b080100800cb50028b0806c08005b301d2f880207df7e8002e1cfa340014080f9410002e4813e2fe5f80016129e040018,
  0x6153c00a8d5cc9c000c0801f4b035ff4805a349080001808a5100048080004f0b3c4081b208455e30002ec8414082d74b00038c8258081dee7000c2c80180c0ebc004e08000df05a9388034023c70001438db9800160809c9700126c8006080199317ee9080120ba744000e0806c730164f0800602906c00ac0800b2d001e3c800c080546d035ea4800608015bb000e5880c04aaa38008a080403100063c8068080006705c4948066cc71180010080018d06f4c8805ac49f14004e0b9d18001e5a702c004a081db3d0015f8805a08013ff0a127c802ebcd168000604b3b40062080116338477880422cb78c00160afb180002532e94005a0800607004490801601d334008a0815787000510803e0800f7f0604ac826a40c52000103a22400060081b90500090080549d3a58000602a09c0006080003d080006513f741001205c7fc0060,
  0x3a1c60003a065694006c0ac1c402eaa958c003c6031ccc01080a429c00f6480d2800045d873000380801619000dc0801c08006f70057788042080033703cb64802402a594002609b37ab00001080340801b9d04210880545ccb200012036a1400062ef5f000560e76d400ee07f8180024085fe0001e5cecbc00660802c0900151880080f46a80036421d4401e6080024b08002ab02d01100700800f7f0028508120080c7bb00015080c24e0ae405708261740006080004908000590bae01000a080090700d8cc801808014e7004f2c803c0b9fac00780800469012a448030b7d92c001208018e500e01080844c3ba8000801998800180823a8f0001a880604382a8010c421bf0003c0800af11eff188074af81f000362f91c400f00805a290017bc811a0800043036970800c2ddf28003a02718c0054,
  0x4f56c004e4f0038001ea9b6cc0012080730d001e188048cdb3d800021140ac0042027e00002401b8d800280801337053a78808a084d9150000548042709f50005005b1f00028043020014008000e50180a080cc08013f9004bf8813e029edc007608cf191000060800608003b3d17e7c804e890268000c080f763001da082a8137b900352080089f00bb5c801417356c004c08005958a12cc80140444440040081c3af001d9480726a7760004889ffd0000208253f30005ec804c0800ed10b57f480324059d000160801ad501b59480022672e0000a0f02dc00263c6f40001630048c001e080139d0475088048080f31900229880540801d390c9120806002d360001e0c11dc0060080018d01c854808a081e8bf001650806008199550001b0801a098179f000014812608554bd000130806ccd436801180b78280014,
  0x5efa40014080cb0500267480220804f750018a880600889c8f00010880c8080041b0208e8800427cff002b407b09801620800e5939afcc82ac0801cb70057ac81c82a7f1c002e0802a6506ca2080020806a8d0065fc801c08070cf009aec803e0b2078003408003cb078cc080180803e2f02277080020804cf3000e74801c113cac002c080074b03229c80700a4f9a900000c801a022448002a08003fd0b5d148010b8b894000e28a3a8001621f84c003c0801b310bfd848008080281b0017a48016033dc8002614776c003a0405d8000c1beee0001e0bf304003008084f100099c801222c020002c01f7a8003408001c90e5b6080da080919d00ba64801c703104000c0801e4f00923480420800101012d3881926479f40158085e3cd00003480240800e09002134851c080606b005e3c82140d87d4001409608c00540fbc440006080042d008fc08016,
  0x80249b039738800808001c101c1f8814e08003d101ff4480023fa678009666acb40072080c3ad000158806a08010af04ee7c8026081188001e082fe2b00004c800c0803f9100ddfc804e03c518001608003ad02b80c803842dfc4005e08016eb1a42a081080d707000021e634c0004096aec010a08003010070d0802a0402d4003a6dcab8008a080010108001bb1bf7d5007a080008b08002330aa5a1000c0804cfd0012088024077f80003408021dd0341e8804808000fb080012503fca90008100003d0e96d88048b4f8d8002e01f67400d40814347002864837208058f9001a00810e0df66c03dc1b3bf400180801349005b8c80145abc74000a087245b0000c0801a08046e5000c94800cb610c4004c0825dc9000a44803273f3a8007e1c072400280801ea1000f54801808004490202bc803608018370176d08044238868009a10524c00180dbf6c002a080019979e2d0819e,
  0x251c4c001e08002230d19a08012086aa4100006c8002033d18004656d4740060092fce900003c804e1852b002ac2a99a8004842e688037e0803ae102a924802c081c5910004fc8028026ed40044087149500008c8018080861700023c801804295c00160f1950000208f77c007036a89c002c08043e70003a4807208161d70028108262080049d003eac806e08144e90001f0802e080d06f001c2c81320803e33000930803871c8c0005ac5a9a40036043e200054392eb8002496ceb0005a0800095080026b04819d003a08016190261188042080cf79001074800c0800335504b648014080007fcfeedc80120805a7f000d608064080189d02de2881440800a1f8b77f0805a6c50f4033603189001686b80e0025e08007cd106f44800e0801fbb130b6880120805a3b000404801c04ba14005c08002b33fdc6480128e549000480767c000062346bc0016,
  0x8015c5001ba8800e02dfa40004039c6c001a287aa0000408007ed0023b8807e08091610001d4801840f1c40432081ee890000d881500800bf5001b7880ce0807907009014803c031094001208014b7047ff0801008017b9197bb0802ab16b4c005c4617c4003a074310025808000c10a8de080aa08016eb0077248058080028302046c8002080230b008cc8801808006fb093ea88012a9a38c00060802ae302bd988034080207d0f17708008033a00009a9e862c001a0800c113393b880160826c0b000a8c80cc083c84700063c82ea080115f00190082580800161269170812a080187f0031bc803c082b60f000a44803c080fa99005ed480360ca7a00038b9b0f000cc08039010101688066087d5970000ac809c0801da50639d4802208020ab0049b0801408112e50001288030080030129f9f8802808000530625088044080221b01f8b0824c137048001e07e40c0082080028101bfd8800608008150120cc8078,
  0x1a2b0008a08118fd00012c81700e00cc021408004ff00e93480440f973400a6b01540004408726d3000068803c03f8c0005201d07c040208001a34bf4388036080005302d96c80060803b2d011b20804408018df001fd88048c6671800047584000056080109d013394801608000c11377a88062080c90500035c80ac0800373004a94807459a1e4000a0802e9d018690801808011a50133e0802a0803db5052f148026080110b0077c0808a08287a70003d480dc08a78c00261c460800223067bc020007832c021008005030053ec80a2029380002408088430016a8821c019a00020a080480b006c1c801e0807589001670808e04c2e400d208040b102ac90801808009fd001740801e080166d0a5dbc8006480c78001e55362c00900800a9f51a0bc8054068bec00b0022e74000a0800463108f008024d7dcd8002c1261600028037890000c,
  0x7ccc20002c08033470007e8802808056ff000558801a080119b4cec9480180800641005ac4803a08068630007e083300800293006fc08056080364d00370c806008168ef0028dc81600801a7d019d4c802a02de40001a0808cdd00691480368dbaa0003a329c340044042824001c0ce30401e03b241c01a0080283d00068c800a050dd800060512ac00d4c9ba8c002406817400964772b0002e0800a75024864803608003131ccd28811c08007bb65e6f084b612fd3c00460a54f8002403669000120a5795100000c800808020630234c48012080d70b001768802212ff9c00320806295005c5080463427bc010a080008b236a50800c101378000408d9300060082f1df00069080d208000170800025429e4d002c0293d4004608007130122e8808a087b1750000fc800c08a1269000084800e0812d25001c60800c080dab30002a880041a2080003808272c5000af08070,
  0x7effc0084080e2fd000dd4804a0801e0b02ca8080187e1790004808000672501c080700801fbb01422080800bebe0004008005152083e0801a2335fc003a0812cdf002fe88020080015b5aed58806c1b086000ae36d424019605f59801760806f1f000bfc80ac0879517000024813ea5ebf8008a0800047080019109e03500140277cc007615c81000320822bef000094806004b5e400180802d8900d6b4807008013bb00120c802a0af188000c0800a9f33cf9080542128080054405cc0003e0809b5900194c80a012105c00fe0f6f5800ae073b9401ec0246d400ae08e9d8002e0802d9d001f7480c2080ebb7003f38846c0800df3067d40800201ad14001008033410207b480ea08004630de1f88024032400001808840e500003080b008007cf20c6b080242983280046bd7e0c0042080004f031d5880140800551693e308016034ee40012,
  0x8006ad00ffe8800c0800035449b70817a080994100461c834819a11400fc080095f10c354810c09c450900000c80201c12cc0028080026b05706c801881990c00a4080026500a714804c081251500060c803c2f792400ae0815265002298805a0800ae5004a648036080574d001b48800c051c9000420ba66c002a08012df01a9b880240800f070083708024080a1c3000198801a257c5400301cd87c00160801df50efad880c00800d7900c108803887a5880046026e2c003c02016c00423753f00018b309a000020807c8b015d248078080546b000e74801e02b570015664b73c0154082585900090c812c080e8af00197480ce0800a970438088108080084107227880580803afd00ceb88054080010d02808080ba08000ad1cb2f4805a027a38005a080024b0d3c5c8032038cc0001608008530032c481200800a570276b48020084c51900019c804604885800ec01d810000a,
  0x800e350ace548008085727100004c80780846711000044807c03de0c00560801a23010970801e0805da902272480040800b6f001f5c802a11d0a8025408012fd0027b082c8081032100012081ec0800359027108800e08020fb00316c802208004eb01b04880141f9540003a2efa7c000807898c0016080011b7e81f0802008638f90001308028080002508000fb06618100024719ec00a6080010101ce308062080090500af04800408001fd0244ec8020080a0790003dc8004081034f0000fc804808000c508001511391c50120080026914df9c8218080029500cf7c816c08002ef174a5c82a00840a1b0001a4800c08008ad16b81c80660484200074080e48f0002f8800a08053fb0198fc803c0806f5300524480b6080004f04c940805a1e9b6c000c058bd4002208099290005d080180805f5d00120080b0304a20000c080120d0d4af8803608003010073f4804e0800b1501ac80811a01e3dc00605aca94001605dba000deab30e4000e,
  0x8379cd000398814809b1f0f0000188018083ee5b0000d88014020e1000240802135114ed88042080657d004474814e102ee802dc0800025080015d418e310018162b4001aa08001a500b4b48104080229f013ed480520cd2c0029a01cb6c009208156010009288010080005308000c708a6d900800801ab90069f8800c024c70001c08010f3013668803c08000a72164808048063e70007808000e530cf00801e080156726a174800e976088001e1a6fa40024080c01900562c808404dd3400a837cd1400b47bde64034c08001c1032bd480680d94d4001001b564002608078dd0074b0805ac0058c004e0813e1f00014080d27eaacc02760239b00048034be0007ec7d69c001008001338ec584804208006fd349680801e02c40c003c0824fbb00111c801e0800223080025702193100840805c4b00d4b8804e5fdb4c000eab72b00108080051b0674c080100800a970cd6208006,
  0x801c8d0032ec80900803059004b94805a08000df08002810139d9000408001fd00ee50806c0800b2d0257888050168a28005e08ebb400a89a1db40006080035512e8e0801eaac1e400660802f4b00598880180803eb90316f882c4080016101d0a0802a0803631040014807e080016f00cb7080ae08038ff02082c81260801cf3029958800c0800b9300735080aa082d84005214b788003210ac8c000c02c1c4001e06f620006a08000350800a130457a500b6080179b000ca0802a082775b000094804c0482c4005a1002c003020800d694c8a24803405be5400129d2510000e0802b9904a4a4801808019b10035b4808e0a0b180026c1e3a4003c526fe4001668deb8009e46078c00ae36d2400168409d50001695cf34000608001eb031218806207d3bc00ea0273e000942d9fd800780800e870451c880443ac400008245e04c0002,
  0x3cee8007822fab803b613579c00100801bef004524806e080403f0056e0800c9c89f8004608014b701d2d480802e183c012608005ab003d30822e2aa8ac002e080055700508880202c2658003011e208005405d410002e68b5cc0024080c6cb0014ac80a4080f6ad00106c80e808013c3003e9480080800d0100fe8c804008017a506056480080de79c0070cd2aa4001242e730000c697a2800a2080119b026f94809c08016af0050dc82003587a40096080089b012fb08214601908001208028f701919480202419ac004c457b6c00500807d030006a4811212eec8004e0800f4700116481dc0810fa300197c800a0255c0009608030010194f48020080166d013d6c803c74089c00280800b290b71ec81401eed44013e034f1001c8080065baeac00801c083461f0000a8807e07b06c0038b8b40400d8080386f000f648090,
  0x1c0a001f8080aa35009250806ad22fdc0006080002b2c6370800c0802737050c28803c29f94000260505b401420801ab1001110807a080156700173c80e208718ed000168800c08029ab076fe08048bc271001161399c4001c080169f0cc45c821c3228b400de080014b464598801a08140dd00055c804808267e500042480726e9050000a0822a0500024c80140bbedc0024080223902371c817202203800900800e093824288008058ce800f60807a2300916c8316084b41900036080d208021e502204481320807d39006138802c08075d9001d80800c044b88000c18f4d0003a0800bf50c3924809824f934008a08008051a4028801c54a7a00002081f741001784802a99ec18001e08032990007248046084e8c50000c0801e080044f07950c805c0be8fab00000480120800209007df8809c08003770150d0807c081328f000108801a2fbde4000c0800de505206c80365626c00064,
  0xd2057c036218d460009a0a953cd00000c80381377440060044f4401260800ffb2669b0800608003470d3ed4804e261968001c0800eb70020d0804808002e30800841005d010024127ea8003201d7ec000a08000e908004930135c100180800ddb0020108020165230001c080808008c0820ce300038080c40301c80002aa7a6c001e080043f39c628807022eee80006a294bc000246df48008208001a5010464800e0800f4f00152880420804e5f0014b480040d995c003619623000ec0801afb04b63880940b70900416080c8390004e482be0dd338013e69721400ba6f73a8002209acbc00060686e8006e0802881004ab480043f79440024074094001ecfbbe000420801d23003174819a0804b2502708880a008009e313d6e88026024254000442ae6c00120801e71008bb0801ebbc434000e01adf8003c,
  0x66f0d00090db61d006ae0800b8903708480ba08000ad08000bf051e0100720801e490015bc80607a487400580800851006fe4801a0817e250004b8803a0800e4b02340c8012a31a60001808003ad01c770808a081aa7300018c809e0800059030b608028079d10001e08005cb03f084801e0800dd5004998800c08012fd005580802a02a3e400380818b27001bbc80160809fdf000570808c08008f91152f8803c08009f516730086ea083a23d0003dc8058080364d00210c804a0800c7335bdd8803a0be95c006008004ff07c0d4801e0838cb9000108802cb2d1e0007e9e34f4001e0ce258006a0804541000f6c801a51d6a0003c0806f9d00084880340803e05000900804808015c500c8d080600388b00104080e5cf0041c880781bd168003ac77a0c00424eb7c0046e080307d04d58c800e380fc8002a0ec59400043504cc0056087de99000040804208000bf08001cf0b8665004603c4b00066,
  0x8003fb0053488012080159700269c801008057d100060c801e3e710800780800e7d1c132880e41c10d0000208022f7003f04807e08018fd058570812408001e70800269023449001a08006ad98b0c48046080022d0159d880540810c690002a080c808044fb00eff0812c0a2f2805d00857aeb000118804608000a70a599c80620492f8000a0d136400320800125080017508b8b10010a4fbb0000808151bd0000e0803a0801eef09018c800e0807ce500b8f0800a1cbb34006e080008908000b314c2a1005e081dff50007148090025b3c000208000950c5900811234e924000c0403bc00500800dfd0162ec80280dfdf4000208312bb000070800a0802a8300c8f4803c47b44c00060800577007f38800c080b4130001e0804e08024fb02910c800c1c0c1400b6b1a900004c0802e5b0009a8804a0800b1101ec2c801c08008dd0047f4808614a6500046080071f03894c80420322800030080044f03e160803608000e928d5148062,
  0x8005ab68f5bc80328ac970001e08033eb00322c80100d9914000608130af000288805027b0a800280808f5900631880124cf1dc001408033f1059b4c800a0801273007e788030033f1800140835b43000050804e034c1c00480801565008fd48004080f4db0001ec805008001eb08b09480e4022b7c006c3a90940028080028101809c8014082490b0000dc819c080078b001f14809e080828100e15080b8019f20001808c490002c185638000c0c6f8000820800aed16f41c816842213c010a083dff10000c8835e08006fb00dfec806c08008e1020454802a09119e30000308096080004914967c80c60de198002608004814d4d64800a2551f80024080cd670001508044082efcf000688803c0800eb907a470802a0800f4730418c809a08e942f000018802c080069d00521080480800a130ee2e0804e0800d4f05b63c8010a095b4002a080028301617080080801f7b000940801e08098c900571480de,
  0x80580d002580835602cffc0004081f8fd0002ac80680809fc10008cc803c29a0740006d7f3c8002e0803f3b00c474801e0800623009960801e08046c7000abc80420800013129120801e0240cc004808085a900066c806e0804783001288808a0801145296b8480ac0359f402dc03e82c0068061004000408000ef080065b025b9d000805558c002a0802911008308801c08007790a4e20802008009a9787a208010091380004a06043400844c4fe404d20801e4901254080d806561000120801d5d06ce048050080083f2a91f48094080038f05247c802c0838c4b00005c800a08092bf003c18802c2cf6e000840803841003ea8802a04bbd400660806193003b48804c3101a0000c01fcc800320801a7b1492ac8048080521500a1fc80540800a7500151c8052da3a180020080008314a868802808013eb0db258802a08003f1590dcc803808004197f513481c038450400c80800b93016e648568,
  0x8e9eab00005c80f601c1a800dc02d630007408178cd0000c882e20ca8d4000a08007eb1573b0801808019fd062be080480e08500096080055d07bc9c81b802430400540817c590002cc817408001fd10ee74808e0707e8002a5374140054081c8830005ac8066080016108001b703c7810002cf478c001009459c0074035f6c003008083b90011cc801c0800089080061f03f1750012a5472800600800e1d034c08806e7d25a4009a17b8d8004204128c015e0800d810179d8815c08002e30a02b0807008028310006f0801208004070800815005305003c080074508008a50020ad000c080683900d5b4801a1f05b8001c0410d000182687400050080033bb037a08060081e7150003a081800e7e2002fe08001d303c66c81dc4117b4000605c6200076080004f03360c80180801a87007524800602e4b8004a03e99c003a08209030000f0801408004c722f3a880541a48600010,
  0x64604009409363c002c08f992b00004c8010097eb6500000c801a0751900040090914b000030803808002a53fe200801808009fd0117508042080068502129c80420ea7b802dc0800133028e7083d20ec37400580801675002ebc8018060fb4003e04b3d00082479f04003204cd180018470c68000c08017d50055a0801c913b7800660853cd500012c808a16ecd8001a0800cf100b56c819818924400522c0940004e080b7ef0048b4808c0801ae31caa74808208073c90137e880122d3d2c002c08048f702e63c801c080002b20415c841c01a8cc005406181c00240804c0f02daac801041ed1c001823fa5401e008002e701380c80180803ee102c6f4802004789c000a0817aef0027d88026080c9b5000554817215dba8000e080051701db54800c047dac0004080138b027ce4802a0800167029a1880aa08019ab0f49ac808e080d0cd001218801a,
  0xa2491c00ae151438021408009590f2970800808002e7080044f0089610006080091d004bc480180801bd9001364812008005db033bbc803036258400100804d27017a3c80547bd38c000c08c80e700003c80c60800c89632ad880186bfb380026544174002a084dfa70002788064396000001a0825b7d00012480240800f31001fe4803613353800880800821001b48804a0800e9b1d6f6c806a02a660031202261404ce0897600032080008983ca3480180812ab70000c4808a0972880064080015d29c79080200894b7d0000d0804004a4f0000e08011ab0099c4803c080102500e80480600800107080015b0109e5009612a2700064080fb750006788068080065b006ef8801c082e4fb0001e0801808002f908003f500fd5100742bb4e800460aafdc0002165fe8004c5e60e0000e026824000c240d3c003c26d84400060818809002198803c69ec90001c08000ef172a58807a,
  0x8000ad0800371015c01006c0805e450016f880660800a3d07ceb48026129170000a0843ab900003c80024770c8006608037f30018bc80b208062ff016038803e080254b02485c80e2621c1800080e67e801360803e23000b6480363e7a200002080cf9d00091c805808094e700018c80782a51b40114080d71100582c8066662448047c0812fd700421080b82e7a6000200807ebb0004a0803c080458f003f28809408000b302b740800c0a0f98006212133400be0801e9509b778801408081df0022c080580800c070d6bf0804a0804c79015164801c2b926c0012080013d0dcaa080660806ddb000f548006089fe800020800599068ccc801208008e1007ca08060209aa0003a080006b04a10c80440805189000604807c0800f670207cc80300810c1f0035c480060801085044880800e080086900b54c805aa67fb0004607e3b4001208028670ac80080e6084b7270001cc81fc29cde400de94ae800206,
  0x805dd3000b1080200279d0000a082344d00042c804402ff0c002e303858001e084d7f700009c800c0800dff6b4c0c803208010f12265a08012465be40016080f21d0004b080f008008ad004dd0815e5093e4003a080092b004980802aabb1fc008c07970c00ea0e2dc00400025740000e082df970000948006028a68003491a19000620220cc0006ca312000401258200006080341b054edc801208003290508b0802a080038f362f34800807ab1c004639c6c0001e080146b0a5ef4806e08d3c550000588084083814f00016080580803b23000e70806e080033701de54803a08000c508003cb0562210116081684d0003748010080092314d30c81267bf108008c080050b002c3080a6080198102387481b80804c5500604482ca2ab42001bc080042d00398880b2080004f055e2480480803847008364800c06ff240014080012508acc4800a08003f1011be0800e081cc810000f48022,
  0xfb514007227e2680002818914006c080010d01757c8016080009708000a3048b4100080812ce50001d0802e087bc31000024804208012b3015ff08288080597b00e94080f80801871000d7080300570b001240f3c7800c004c84800d808002770062b880920cba49500000481b601c8880138495388004e08003df00a5c4803a01a0b8005a08000a708005bf026bed0020080050b01820c800a0748e00008080ed8b000af08034080beb1001c688062080a9fd0001f4807605bf38005408b65cd000030804230426c001a064d68006401e510018e0800f9503c704800a052320032c1163c8011e9132b4000c0599c4001a0897d9f000080848c059e58001e743bc4004e08244d500023080280800017080017b0c15c1003e2c0b9c003008011a50a06f4801606b718003e6c5c240018030734002e0806c2b001ad08012c53ed400060800065222c008018,
  0x801bd714076c8020081265900016c8048080014b60023c801e0802ccf000c10806c0807dd500b0f881326a9de40052081d25d000c308084080098f045d68806e08010210012ec805a0de608001c3960c000303e23e0005c082af2f0002a8814a93835c00de08001372db58880ee080184321e36480024d4a280010171fa8001e087fcc700002481fe083815500006082b208b64fb000054800e08002b3005f6080420800c9d013714804208011ab0060f8805a1813c4006008002a5080075500841d00220800c730019e0800e080071f2208dc80420ad1400006035a3400520ab93000200804801000ef0824a03cb7c001e026e80020608008ef48780480f40359c4001408015b5004124801e16e1480076bc77bc000e080015103452080821c466400600801dc502880c81bc146d6c010a08003350139708084082978013c0ddeb000200800e57065090805a082fce90001cc8058,
  0x14dd1c00060802f4b0043e880400815fa1000dc8809608567c70001148056554630006a0dc4c4004408399710000ec8034080038f4073c4803c02ee3c00b4080010708001370112ed0066491d00004e080003b3a8b1c802653ed4802b208007e1004ce4829401bb2c000c080f4c3001e14800a08013190daca080540801db3001638801e094db5d00000c80b408002cf037be480561247d8010c0800c954a53508020080a4ef0061d0800c0acbce5000008800a080116900282c800c08002f50be4f48054a5c2f40006080199700538880121372440030080031d02493c801e0251e800181fd0e8004e0f291c00020a379d9000008816601e354005a08009a906a78880300801565046cf8800c201210002a0800fad00399c800e080025f07d1a0801808003d70f9eb080fc0800a630020688112080bb970006e481e60803865050e08831a080044925f7a4807008000890f3cb4803004dc1c000208003e51fba30800a,
  0x1fa7e8000408029a70c7aa0800e0a52d400422a2fc000542ae438000a229974000c0800e6b0150cc805c30b50c005a557f00004c0800095056c2880540531c000268c6fa4008a08000fb0108e080e808023ef008250802c08002510258e8800a2021f40050074a3401321c052000b2080003508000b5a239cd00060800943010710801a080219500d6c4802208004a302611881984647a8015c01b5d001c4080011900e428801c080159112e49081b001b15000a23cae3c0234080003b05ff94803208059db00eaa0800c08d45d90000288012083925300022480360802e970019b8800a0800ce5001fd480200c7d61700000480187502a4001e80aa18006608003f500ad0c804e08010690011f08066082b2c0130080072718c654814003ccc400401bf6e4007401f594002433541401a4081411100035c804e080430f001690801608022910044ac8008,
  0xba9d4005a090ed80094470f400036087df99000144807e080019963904880440809c5f00251080640aba98000e0800b1b03141480600802a1d007dbc800abc78b8000c8d360000320800a6328963c807208002390c9cf88004080008b351210801408044590013288070451848015e0843307000064828c08002390322d481100802e25000db482940801efd0121cc812002c7c400580800d2b008a0c80900804a6b001944801208000e301414880060dff8c00180270e40024080007112adc4803e08008bf002968800a0806377000564800805778400ca0351600008080060d0298d080040803ea1002bf8803808018d9000f888060080b50f0016e8801008000ef08003ad0530e9001e08121210010a480320d9af8003a08290830002dc808439c90c01740823ecf0000848650030cbc000a0800b1b0e658080180800e750a87b0805a080152b005d2480aab81008000c06241000180803f65022400800c,
  0x800bb900515c801c517aac001808000bf080016701422d00181a37fc003e2a319000225fd99c002c1cf25c00042725bc002a42c3a8000e0806997000c4c803426ecec001e2f55a800120800943001fec800cb5d40c00c018336c00982a37b4022c080029308002a500998500441f9c64004c10ca64022490876401a4a94a04016e49395802503e7fd8003e080020b08003970125250006080015b11cf00804608007f70022a4801a08003a901c54080063134cc003c0801e070e8c9c800a0836fc1000168803605cfac000608019810e9d90803008000df08000fb0135f10036400cbc00d2250ec0006076c200002008001bb00e240801c084488d000138807a080011508001fd06520d00220800f7f02d3f081fa08001a524f16c837815981400d60800823001bc0803c0b73a8000c10fd7000920808e01000e9c809610001c100eba08040056ca00062,
  0x8000171abbf080207f3870002a0cd6c4006a03da58008c0f179000f008000e508000e97c9911005208040f702c664817c08016af016904802a09cec0003c080467f00b708803408e3d61000060806e080c10100541c8046080220f0043988018080024b0a80d88020b7e8780058d0fc98005a0807d9f00066c802a10527000720802a130029c4803601a28000681c721000dc04ebb80024080008312ebb08200abc2f00052080c2bd003f2480b408099d7003c54806c0800097018204801452caec0022081268b0003608050080017f031540800a08000a70262bc804e3a1cd000f808017ff05b9a0821408173d50000a881400299d8000608d36400342719740026246a88002a8362240064069bf4027e01a6e00090080030508006a1008c8100120800b290179e4803a6c0f18000e0801c130089a4812a0811b37000528820008b603b000038803408064010066f08026,
  0x80025f00bc18805208000d302010c802a01bbd000443afb3801ce472aec003c2737fc0094080026b904c14830e080254b003230809408278cf00025880501000059090da882d00811cff000ed881081c8008009c08012b5003ca0801c08023dd0013688036080083f13794c801a080161905b3a8802a20f9a4000a08000b5150ae0802a025254003c03b514004e08000a7020d788018375a0800140802e6f000920803a080006d04556483682b061c001008158ad000f3c803e0801849002cc08016033cb4004a060f8000640800653007de8800608011c51562ac84e8084017700008c805808008bd0474848072080049daac1d88030080161b0089588008838ec800340811b2d00195080c65b1964002c08003c708ec34802e129750002c08007c300338880301276b800a8080011b39be88800a4a2d9400ba08027530194a080500800d55137f00801ea8cddc001201b1a00088,
  0x8056f30078cc81880837e310003ac80280805bf10003848026080204702a950803408001b1283188802620fca400520800ad900331880540673b0004e4272e4006212601000180802c8705e3a0808a29aa64008a04c4780072205e4c009a27912001ec0244c8003e6daa1c007005174400140de55c004e080553901f088801619203c002c533c2c001008005cb00348c80aaba05b0011e080099bab884481d408008ef0f2f0483b00802b99040f3c8012226e8800284d70d800620800305b63e1c80521fb99000121068fc000608000c5082020802608538bb0000a48058080109d0052448026c95f38005404a770008a08002ab184cb4801e034b2000361931840064080078b02a57c80e4086dd0f000084807e083f3670002e88018080094307ecd8801a08016cf0201bc801e080c2a7000128807e2cbf1c0046090c00002c,
  0x41df001700802bbd02057080a80800287007300807874a95004bc0804e5f002d98814a04c7cc0006086d68002a080100300bfcc803c080002b059114c00412a734009c08000830340448018080047f0031148024084c1c500021c80300808945002de4802a0210c0000276e374000a083508003c08047fb000bd0803c11cfb8000608e674002402b314002433c1ec0030080050b01806c80540615fc000660f0d800720800aed0381cc801e080758b003a68803c08005a70105f080562a4c6c002e08021b5002838805a3717b40060342c54000ca4fa54000208585d700003880060800101080051b010325001c08001b7a361ac801808010a300195c801e04d808002408011f50c732080200800c83007b20809a08007eb0037a4801a081742300129880d008006f700913880540f21f0001a08066b900287c8016080005308000592b6471000204f1d404ba4ca8c8007e,
  0x800dc9304b40806a080edf1004a7c802c08020b1094d3c800c0800745026b9c8066694fd0000a08016091943ac800c0833d810001bc80120800925003420804802a2d000085e3cc0000c905b48003a08011a10094bc8038080491900914c800402472c0012080f82700232880080802417048b188064221c40019a081b2f30000ac80540bc39c00e808005e756c514802c0802287000ca48016080042d04029084406ca670050e0805a670005ac801456bd2c0028d2e85c002a020268001e08005990112d480600230640018395a2400140801159027334801008001cf5b21ec8008038e540010080e02d005db48054081f303000084804ac45e98000a0800e8f0011dc808a5f9e20002c08022bd002c08801802a0880036080448f0006ec801008a004f00009c80367411e00024083c6550002e8802401df700014021aa8003a0828d51000aec80440bf39c005e,
  0x8009d907d8e8806608081c70002b480121ecc3800460800a9f010644801e0815db70011d0801e07bc3c0026083d97b000388807008000f108005fb00f259003c01c4d000260801a0500266c80460804043003768801e100003b069fe48014080ab11000d2480103d3224002408052a5038b44807a06602800e8080e5a50002b88252080013308002dd01335d000e080050301b6f880c008028f7000c28801802add80036080dea10010848028267c3c003203bab800d219178c04ae0807c310003488168079518004a08024dd000bb4801808580bd00007c804208023f90094a0804015df2000060816a6b002e74803c08020ed00930c802c083e2c3000074802208004250126c0801a076e74000c08097f700166c80185e2dfc000a01a790004e54c5340006099d10d00001880a40802f7500cdc0842a080077900d1f480b606428000a2080dbaf00022c833a58daa8008678136c00780810a110009f48006,
  0x8010790039f4805a9e9f7800c008006553fefa880280893665000078801408008cbb41d6080041c168800440878b170000b0806a080392f00c8c4802a0330180098081d81300045880420802923000e8c802208013af0148b0800c798528005608ac8c006608000f10178a080701d424001dc080e4710001b8804008009f500b5f880380da4080076080051b6a044c865a0801051035d78800e0891d150000d480660800593018470805208009fd0eb73480060800b9b0035a080ec1481480024127b40001208009710a41d4802a0665a800041503c000240344b800300a4bf80054a8a1d000ce1adfd4000a44db400002082cea50002bc800a01e7f8002c9b5db0001008bdd000800801cb70024108046081124f00183c82c008001b102a76c8192094a8000d0621ea004fe0800dc901acac802c0800377012fec80222337a80002c1cd0c001e,
  0x86efc000c080010f9329e4804608049e700bbb081dc0801fe1000a4880d89368a8001208028db0005bc805892c73c003c080155f2486dc80b4063b6404fac69d400054d18ec8004008b57800240800139012bd0801485dae8008e080005305d084803616ef60003816b610000408345b9000738815c08084f70029708008087c2490000a08022080013702c4e4803608123cb001dd080a40823e43000068803003a7c800280803cf7002328803e151e64006c09255401080b116c006a0800515005a00805a08262c005435f8740014080077901773480042f5b6c00320800e17015cb0805402a6c8003408000a3233d00800e70bbd401e00803ebf00bd8c844e097158005008004d5991da8800c0801a1704c3d0808486b6e8004208006df6a025c805208024d9003ea08026024f2c00707c7934003c08015110923ac800c080016f08001a506dc45002c,
  0x8024d7001b308098080652f00f560808a0800125879c2c84e40826a190007748200082a025000b4482ca0d1890001005abd0006008001010c2d30802620578c0016084678d000078800e167b04000608008c30634708058080010f0a9f8080022bd6bc002a0761180010080023b080035f025bd9003e03a3cc004644ca000008080092b00b710800a08004b103bb2c80060801237002bb0805a01a2bc000e0806b41020f0080043d3188002a0800fb5012a8c8024080006508000ef084c250018080029305808c8050080260503b00c82f8080035509be8c813a082e0a3000098850e080119b001e6c80809cf464002808003b3059a248078080ae4d007cec80b604a7200016ccb70c00082733ec001e080008908003d103b0a9006c080011b080035f010f91002a01add400120806c97000668800a080003d479244802a0824ac10000908006089726700009c802c0b0f44002e04f170000641d27c000e095978002a,
  0x801273034d7c804e080007f0800137020851008408011e7001668802a2b4dcc0180080047f011d9c80b608000e5199628813e3e027c01500804111010dbc82d6250e40023408143210004288022080043f2a63e4802a080015126214080440c65f8000608031db01b374802e080016103ec1080260800101015fd4801608006231520e880080360580070081961f000168802c0800509028630803008038e3034430801c0800ed12b0368804e080062b015984801a08002390091d880640809da90007e08054080687101b85880721bc504003c08014991054d4806c96eb8c037a080034700c53083720816e2b00010c815408075b5014484800608002e73226c8805cc2ca40002808004cd006bd0802a08038ff016764801a04d40800220805afb01a1cc8002039be000be039804001e081d60b0000a8801a0aa8840016080060d0a29d8803c0884e11000030807a086ef3500007c8024073384002808009f500191480140213a40046,
  0x1c413400d2080078d00910083c408065110004c880263af36c005a0a9388018c091669f00002080ac0800dff4c1aa880144179e000160aab140062a2107000040800a610058c8801202e49400300809995003804803e081bd6f000a58802e081354d002e7480720800a85003df88026085718100008c801e903da000284c509000b601d3cc015c05cf6c001c5b13ac000c02fbd40018080cf6d00011480060800dbd653a6080a22bb294004e180000b080006b1818c140f2080064d00bef4848a6bf92800c6082d04005c080005382a34480460801acf0212e8808a346104003e023318001e06e89c004c02bee40002080003b08001910f7c31004608868e7000054800c0803d1b02e7c4801a080628d019348805408001cd6cc5b080580800a811970a0802608003e563dc9c80780804c7300c0bc802a028b100028080058160210080e408000c5046398802a02fde4003c,
  0x1ca63001ce08552d90001f4807c080156502543480360801a03008850802a08011fb3dbd8c802a0811bc9000228801a1717b4000a080055d05628080b608d8e0300001480360a4438004e0803a1302582c80120803eef0187b8807c111bd0010808af9c1000060801e0801af30051b480aeae8ad804bc080079d00237080e087ddb00022021aa400140c7a5c001e081b2d5000f8880300584f8008a080a5f70006ec805209cf90000208052c3001954801e0801f9d000ad0800c10ce8800420800097100ff480360804429000f6880602a15e8005408014b1000b2080240377a801182f5f08001e13fd94004a0c03f800b2093e6a300000c81aa080001f08000c509c4e100562fdac400180804a8f0024d4802a046e100034099ea2d00001880140800bf50017608070043e00009c219eb8007a064da40058080015b00bff48020080f0bb0011cc80dc086a4fb0000fc8044,
  0x735300084058188006e0503fc000c08010c103dbc4801208000b357cb50802808007f7006180802c0800c5f0060c880780475e8002890c5280006080c0d30020948050081a797000bcc801e0ee70000481af8f000e80803d970035a080125e6df4001408013271b43348006080984100144880b408017b90084e080fc08e8237000028808481ade0024c08248e3000208812001f1d800fc08016bd044570817208001a5904f5c80fe02cff0004e0808c170028c4803a08000bf01ffe0803008001750615c0807837a4900060029f7000380802a6d0006e080120800469176c74804608007cd0580b0802a08025cd002f1c80180801d23000bdc801e08027af0042f0802c0804fd9006538813c080028d0058e081aa1994ac01269e9dc0015c080413f000b28803e12542c008a08028df069e7880dc2c904000bc02fbe800340837c9d0001208002124034000608237650004108030,
  0x19bf3000800800c8900b030821a1249a4052208a1ea9000018807408002090868d080700d017000784a4780009807b5b0002e0800125041064803206b1700016bfbc5c00600805b790085bc80180836f2b0005f480601cbb0400541e0e6400020823ea3000158803a080021d02fb8c801a612020001e8231bc000cd345b4001209758800600b40b8001e0801d5318dce48012347b4800160802dc70213e48036081f13b00123080200758f000360977a400fa1474b00108080033d03ac80882e0964bc004807e8640062399cd00016080102b08eac480568f45f80046080003b08000ef0db9fd000e0871300018080ecdd0030e0800c49e4b80012080017508dc1c80060e5b98001c8a666000240b68f8000e0246a4001c0828840002ada100000c0802c0f0063f880600805123000488801c,
  0x82665d00016c801c049cec00382cfc6c000c08ea221000014801232b6c00010080067f3080a0807e6428dc000c0804d9b00f0cc80c60801763080e80800e08384970000448028da0b5c001208263ad000450806c080070905bba880cc0803e1d000480803208127c900163c800a0800971043b7880302002c8004e05463c000c1fd7e402be01d298000e086cfc1000134801808012b3084a3c805a0820eb5000148804608004e100872480740815ed100012481ba080003b405e7084880e998000160804e1d0002dc80b60802d65001e088042086eddd00017c801608003d1080bc880303d74a800020801297027a648028080d37b00015c80200618c4000a0825949000090800808071590177208010080063d006f00800c0800059159ac8803e5e97ec006a0b12e800740c13d000125912ec006c08319d5000604808208014cb06c1b0802c0801b2f000ba88030083c80500006880300801b9d00c7d880f4,
  0x802a1d0403b0825208036bb0445ec8008080083368f9fc85a4080026904ab44801808025cf01f47c802a051f9000780800a5784b70080080803841037c108054d5dd6800280878580020080b4130003f8802e5997b40062080df5b002f68801808010211217c880784013a8001e21d7bc00060800c83057190804c080015b1b4638802608e8ac001602a2a0005a080205f0fa9d4803608018d70033008032081f2c003c2cee2c001e080e7910015288034080059308005bf003481008c0b4cf8005a1736bc00180801bbf05553480183df954000c0e671c00120939fd30000388036080038f88e9dc800608013450022a08010080004f080006502d181003c080051b006d68803809eb88002a140dc400c0b8bcec0168117af4006c08018e5026aa483480809a5500031c849e081a8b70000b080180800dd5003fe080220402e400063a6590003c0800f07052cc8800c071340000e,
  0x100004f49849880060edfb400200839ba100006480220800737005f88801e0d998c001e4915e0000808005d105fc90802a01b67c00100800c7306b814803c08000a708002dd0d9ecd000c24afd4008411f49c00240800f530026ac803e08b0d4300004080580800af100e5b0806203acf40034080706301abbc80020820e85000a608058091d7000500805afb004790802ab965e400760800be1044070804e022a1c0014036904001e11f4b0006a0802b9906cd5c801808005175a9dd482cc080c2b3000c4c8046084536d000048842e087f28500005c814a5e455800f450dc3000a40801d890373888042046b5c002a08010f30106d08022080040f08e6bc800803153400100820b5b0011ac802a0edeb800080818ce30005988016ab4f8c0068081167d00088c8058080bc5d001134804e2110b000840833131000048805a046c740026080556701da3880ac0247b00060,
  0x79bac8003803755800040805aa30008a08012082ed570003fc8008b2a4f4001619ed80000c1db6080024019fe000240c6a0800720803a15002e448050b211bc00d609ccd800d8080417b00058880d808024af0051a8802c0287f00054081a9510015388066080549d000a0486c0089f8c002ec3c1e000061631640068cc41fc0022044b80000204244c001c080b94700042c807e11ac1800205f91c8009608018fd0136648078037564010601e7e0005a115074000c080004f034074801e86f2c8007808033f100e8c88014080e1310002c0801802a3b000702c097001f808019ab0ab0c0801a08fda4005a01de4800340820f830005d08030080009d080018d01eff10014026a980018080876b00029880361f7524002a10e4d804b40800ed101e8d08356080040f06332c805aa813700004,
  0x80006d023fdc800c0802141003d1480125fb77000086a2f400078099532300001080340800355109938800e09515c001e1000013850ab08010c09450007818600000200800cf17755408046289be4003c08003ad08d65480c8084df0500012481561b1b800150476120004e3c9e8c001608002b3049ea8800c080244109f90080240800e3b434c288006081f5890002ac8038031b8c00ee0801da700b8e080aa0802f6f02690c828077ced402763dd7600036097e77100000c805a080013708002a50978010062080027704342c8036080007104d090800a080c6b30022d4801a0840bbf0001b8800a083343300012c800c08047dd0152c480c608001df080023b0667b1009e08178af0017cc809602480801b0080463d008d68807c45f69000420801a7b05ed1c802c080ac8b00047c815c02c7d4004808016bd012ab481d42b0a2402461d748801a808020b1021ca8800202be9400ee0805c750173588018,
  0x157494001e0b7228000208024bb00eaac801008334d300008480420207c00122080033b213d1c801208197cf0002688028080b11d000198805c08003fb003d30809a080a0ab000dec808605b15000100804d0500327080c212cbbc004217b86800a047b668010a037ef4001c0873c5500006c80ec080092b064afc807e08017f5003ad881140577600210036f40005208002ab04572c802c2365c401002fe89c0048785acc00e672aa9800a6080219513d304800c121ac40108080038f0069cc80240841a8900012c825a08028ed002f38801608037c90041f480140801f4b064984800a084ad47000030804e08001d305c61c8008080139d00af3c80220802f410173a08012080011900ec94801a01de7800040447c0005c039358005a03f56c0094080027701f6d4830228959800060801aad0378bc81c80d193c002202530800660a9d1c0078,
  0x80007104a37c81940677a403400803ee10020c4802608201a10001888048050c38003a0801b3b002c64802a084360001a0801d3f018ca48034080089b012384802408008c3096c24802a084af41000078800e080011b0631cc8022080039700e1d88036080051100a2fc80060801bd1007e3080b008470050003508006080018508002930301250112080107b0150c080080a0f70001e10040c00160767e8001a91427c005867b1d40002066ee002a6117a3c001008dd4400240f9a74000808004eb012dfc80180800829001d548094084f4e700021c800c1095cc01921c3ea80380033d8800280800851627f78803c08007374257c080360807bb300036c807417843c00720800c8906054880fa08274c700006c80b40813aad002a54802625cfa00010020c40002028bb800066032c5c002e03dae8002c08002e70058008024080264b0084b8808808053b90092888042,
  0x801cb501bf5480120802f4d026fd0801a0804e7900219480226ef148008a0801c27006a2c800c04cf14000c08013eb09642c813208003a9135c90808a080080f151af481fe150c60000e08036f7051c948078080012502a844803a0800fbb1d556080cc081df7700178880cc05f13000c00469b0008c08016e501f1f880540ef450006c67b2a800460802501001f448060ad2494000c08044a5003f0c802c0897ac006a08002d7014208802c080187d05c65081b6030ddc019c0801ba700a59c80380813f3f00107c801609fa50013220be3c00a4080085d0458548012ae146004ae08064f900129c8018080085f2168ac80b027f3c4001095a48c00180800a7f2107a48036414d3800024bcf3400360804645003ba8802e0800745405ad48060082166b0000b480440fe42c002a02e6d000780801efd02d0a0801c0800161040a588018142ea80368019cb8005e,
  0x67200002c037cb8003c07d8d00042080d481001784810802437c0090112b7c00160ef5b0004e21bd0c002ac289e00710080630500044080700800b29058f20800e0802e3700a894807e04dc38001c0800f5b00f1b08090080023b05ac9080120d2ec4002608000ad3be180802a08005fb009a4c80c60541600022080337f004b6c80268bcdb0001c3d8168002c1d9d80001c0802b130053e88072080bd61002dcc800e0800277012e4880220808f59006d2c80620643c00094080013702be48810408006bb0029308714080075505133880300c5f98002417a4c00120244d0000461e9b0400120801357004dd0806c08013f300b268801ab1689c000a060c30000e0800b8d03c214802408013bb02049480060800b7b002440800c08bb0800a00965e80050080046907719880702680f8004208027af030f0c800c08000df017f94800c,
  0x80222500611c80a00800a3115b9f480120801ecb016398801e0800eb7008a3c80380800ffd26c90c801cca785c006c675da4001808bbcf9000024804a02ae380022ac044c01022f5da0002c08000e5217838804c0c1e3000c265146c002208001eb749e988020080092505e44880fc0801afb018a3080288a6960001204086c0086080043f51bf90811808005cb035c408080071b4000a208037a900a754811875054c001a021ea8005e0801c8b0045e482360a4fb001cc080046903964882a818afd8001c0806a7b000270803e0805539002134802a0cd900004c080021d029988801e093624002c0810b950007c4802808143630024e4801e080138b1a88d880c00804789001008807e080177b0c9c0c805c107fec001008e575f00002480863ecbb800103f40c8000e080151f003f44801683178000b008004930e83a080d20801b6b00ac6c80184558c400a6,
  0x42150002a01f08c003008057010056ac804811a204000e080065b016570802e08006d925988480c208000670676d0805e24072c00020831aa70000708054266ac8001008009a30860e88060080014b080035b00bb09009602a4a401fe08003a102d960801e081b86500012c802c0831ac3000844801208009d9002188803c02989000c602399c001c08006b9003564852e08000e5010890808c0bab9800580800abd0551888008033248001208008e1007de4801001e324008002a98c0078076ba400d20893971000020806406ac38005a08361310000cc8074080457d005d94804008083290005f480b6273f10013e5b6fac001c0f387c002006f84400063ce6b0005408220c10001588010377a78000c08bbf00012080092301eb34804208002690a5f1880302b8c180062080002b10a89c802a056b9002b80ccb6003e80bc0100002,
  0x800827005618802a08021fb0110b4801c0800cf1002bd4802a08ae875000048800208004bd170cfc80240801fb50008d48022080f605000288813a07eb240066080074b08008410021e90018080e90b00263882220826ba90000dc80580800185014874801803f7bc01b804768400be080025f01b798852a081cfd3001484801c2d6b4c00120800d010117d8801801f63800440806e3b001f1080a808000834d3f00803a0c441c00020801885001018801c080014b08002c505a33100066022440074088887100008c801e080016f00bae080040801d8903e35880741254d000723d85b40004679c8c000c447384001e9163b000180809e5f00d440801e4ca4e4000e04faa8000c080026506833080520807baf00e34c828a08000c718876880f608005ab00590c80040801d3f00251480500b01ac001008017c900249c80240813d510004bc803cbde004020ca2eaec020abc658801ea277eb4002a,
  0x8047a5002980801c080421f0003d8801e01ea2c00621e90880036124874001e1137e0001e63a744003008089110039d4800c0815edb00082c807208070e500f478826e08006831e6b9480260801fd30565a08042080179f00b4c48040044e8c0024081849f00048c80ec08006b90045c483ba85232800d8176768011a03619400d872fa940004aad9b4000c38889c001454adfc0004080067904a004804a0819b25000310804c680e08000c0800bf5320fa0803608208e700027c80240808b070024cc803c0800283080031d03bfc5002a282f6002e203f084004e08003593e9340802a080127907bb4c80087034b40006080191b027250801e0807dd5001514807c06c3fc0264080032900920483d2034050000ed5ff8c004c080366d00042c801e031d40001408038050028a8806008016690060988030080492b0048c8802e0801a4d012b64800e08006791e6080806c,
  0x41c6c00480800035080006b06f945002a080c42d001858801c080022d0c54f080505f28700012291e540016095820003c6d4c58008a0801b05000834800205de5000100830ebd000450803e0801381123cd4803a0810b8b000d808054038598008a0800449135894806c01be640188560dec0190080063d0491c4802c05f83c000a08961bb000030804447d32800640231000084080080f0fde1883a208018770a9e3c83120c0b70006208006a10050548072293b5800100801d69031458800208020fb005474801e08002690587c8803608019ab014ccc801e1296a00012086750b0000448006082c6dd0001708048033fe0001cc769c80114080560b00054080ae33555c003c0803eb90006248020228ecc000c080f4db0000ec801e08002ef0aea18806601bd2400760800a7b00fae0805a08016ed2c499c80080800eb10014b48076080085f1baef0801a18ae44001e,
  0xb5274000408002ef00e8a4801808004cd081744807e0800647216b1080320800685110114801e0961300054080483101afa880060800db713d7bc801608042430093308050cb55700012576bb400040ce0c4004e029ce8002c04def0000608002f9008ee4802208001672cdb408006082aec30008ac802c09a64c0046028ad001e808049e102ab00803004d4e0006cd6caa8005a080481901d5e4802a71ad40001c2c0988000c046410004493c66800b408000c5173d80801e0578fc003408029870466a48008094d5c001802a214015c08003cb01a11c800455d51400b00801837000c1c8126080a6d5006c5083dc080070901c5a8800682a3f4001e09b0100036080698300033c8032081124f002b6080160802ccb00084c800638f478006804af4800c408001c9009ab0820c080017501df78813004efa801c4d9f5d000d2,
  0x8148af0000f080440800b03006b68800402ad80001408126d7000158803a043314002c080247f00388c800a08007bb00325880302e561800200c66e800280800313089b3880a408109330032c0807e07dc2c00b40804549000d5482d68c1a90027007def0005408ca380088080024b25468880120803d7b0009b4804206579000a4080017508e898801007ea38005a0bfb8c000c07b62400780b7ffc00c0051594000c07f11c0036a5a158001e08008ad00941480e008a5c2500002c8034666f6c00920802a1d0346c080360800e1d69cab48028080038b08bd64808c0800fa302d82c809608028610662c0808a081d13b00007c8030080949f0001cc819e191b10000608026ad0b8b64800a080025f00cd50804e0899f4f00008480360801a690136988038080018d0467d880280803c43010008802407e42000900800aa904494086f6080089b00bc3480305432f40038,
  0x7cd58003c080539f009060801e08002e7045dbc803c08016130d46ac803e0801df90052f08012080150b0c38d4805e0800241008a30806898bf0000161c8414001e080069da13ad880442c22d00010034bf0004a05eea400ea4032e8003408283b50000608090138600013a05078c029210b2880266047a4400420805c05007dc8801e023884008e07b9c000320a4e1c0028080d17d00435c80120d7f2800500805dfd0006688070043ae800080757d8004608007b50034bc802608046b1034b80801008004fd1b0360800e08054410018948052080001d0c8fa080300801583001d40803208024cd09ab4480e20810dff000f4880080c4f5803c0080266f004148800604607c002a08005cb0f97b880943aec0000060966d3300000c804a1cafe0005246376400bc08e6d4100004c82fe0802923042d0880420861c1900003c804e10d3e8000c,
  0x89017f00005880dc042a50008003bbf00036057a34003a73c5900098081e64900008080c40800017597e288660077d4801460d8ebc000a08011c309d308802a0d695c0032253460001c080009509cf78801a082048500010c80046d917c0074088b0a300007c800a08006ad373ef080260c04e4003a0782d0000e040a5c003a085cba9000060800c0800a8b09f978801208cac550000248002a59d6000420803383014b548072a7ae7800360800dd501b394807c08000ef2c5cbc80140800f471398dc80b40800a6f00d9cc8052511aa0022e0803a030465cc806e0802635086dc8815c0800cf1035cf0801c01d0b8001408006f7002b9080520800c6102e3ec80020ea898016008069d3002ef88290080004f213f6880640297c00026dabc640028082534500008480360805b87001a5880086faec8007cc09a50033e0bf8b6300000480220e80b0000c,
  0x80606b00111c839c08b35c003801efdc00b208094090004c880388e53f8002211d324002c7f2e3c006c0803a63001d7480c011d464006608078d9013d98804e0800c41813e74801c036114000e0806fe900032880180806cfd02081880067df7a40036080075501d5f0801808001eb00c0208034080157f2cf7a880aa08044ad001e0480cc080088300859c82041031840012080969d000b60801e0804369001de48028033d2c0062080085f006b30802208d95400060bce80000294a33c00060ec050009a04d37c029c08003970089e480ee080166f003f788188080619d0020f881260865a67000194814e0b09d0002a0804bad02da14801811757c000623f460001e05330400fe080032b01f8f880460801ca3001224800e08005ab002d40800a08415430001148042080006d0800125027c790014195e0000186c0eb0003c2af7a800700800eef3303d88098,
  0x8015912d1dac808c085209f0001dc8004272f340080082da090000648012a644a0004008003fb87a02080c0081f1d70002a0801e6dd93400440528ec001c080002f080004706f415008a2a35100006700fd4001a0800bb70016d0800a04b99c003e0800d1f53260081ec205bf8030635677403e4080652f001abc802208000c19021f0809c0801885002a788044c13fd000be048d4400300a422c000c08057ef0003b4800c08020a1001d3480185ca114001e080491f0013c8805a0800fef002d54806e01c19800040803e3301ac4080320800e2f2084a4802a042368001802b628004602396400140808b5d000764802e1a6ad800bc0770f000461c068c001e08267e500049880809072e8002a08301db0003a4802e0802cef003cd8800e86032c00be080006b0381c080a86dffb000620809e51000e8c816c08017f500636c80de0800b474bfc7880ba,
  0x8008bf002088804e8b269c00e43e9e1400620800c07002f60801608257db0000b480508be994000411ab64001e08009ef2f6550800e0211dc00460800b7b4cefa88018057fd8000c080854f0007e0804a15761c013002205c00381cbab400f0082f683000634802e08007730abb408006080430f02196c80121ad8700048080006d0645008396080020b008f1c83180800527008cdc808c08504050001cc807c80b37400860806187004748800408000591f3980800c080015102f0b8804228350c00180801d6907377c800e90ca58002408028d5000a10801e080229d01763c804e29769800f60828ead0000748028103e6c000e3b036000702d72c0001a080035b10a0548156080010d08002ef016fa105440801b6b029478807a6e847400a60668b80084080046900af5080142ee4d800dc08000e308002930110d1002a081410d0014948048b5ac1c001a080a1a5002eb8803a,
  0x83dfff00043c8028080632f00c54c826c055d8c005810359c001801aa0c006816424c001e0800b8d0caba0808208044170050c4800c02592c0036080103d00646880180d9a880002080025f251c3c8030080091d2e153c8028024a74045c17f85c02a803b93c002408117710002bc802808086d70007448002080003d03db708012080122b03a3048022051fa800388b1bb800901423480072080017f0800223036fbd0046080433900db78801e080025f00b13c802a080289700a668803260ac0c003c036a4c00280f48e4006208437870002d8800c0800ffd030f70802810000050800115c6ffc10032019e74001e03b4200012043cf4003408067e500e22c807808013451786bc80c608000c5933768808c0800335009800821c08024c50f8fd883f60802c87001a148174080101f000e2c80d808125db00157c800a0e5dd000140804261002d288028080079f044d18800e620234000a,
  0x9c48ac002a06cba8001e074c74001e052e70009c0805a4d0185f8800608058ab00487c802208004b100e928802008085ff00af28800a45a70400440800de50542bc813603d20000a208017c9070ecc803225fe68026a11606c0192080292306b620824c0802975008fd8829a0802b27000584803a08006cd0266a0801208000f1013e0c805c080a4ef0003f4800a0f0e7000061638cc00320325c0003c13809800040f7140003c020568000c08001d364cef0803608000c50ea38480180815c7d0007a48030089fcad0000b4805cd3de3c005894d43c000c154f7400060803f3d007398801e134bd4003809d12c002e0801b9d001fe080968e7b14000c08004a9b52e64801408015f7001d14804c08003fd03a2548066080125f000c30803c3ca57800783321d80014080023337384081023f92d4002a02ef180052361dc400c8,
  0x84249d00019880321f315c00c4080038b00c5348122115bc804ba080810d00753c8024081ca0300056480c0080100f0013a4807802fcdc006e081bfe30008e0801e08000e927d94c801e2c9788000a080045503569480440387ac0072071488006408003b302d72080740863ecb00002880180800cf1001f488010081ed3f00007880361a439c000e08029ab0d2ee0810e56f1dc0042080007108000d306c2c1002e0803f0b005ba4800e0802f83000d788018729e78004c1c53000008082a673000070801c02adc80036ad2164004a09d81d70000088024081538f001790801049e030002c082d8450003b8802201dbbc00a2bd1b90002a463a4c013205abe803ba0b3dfc04080a0e09100000c800e1edf88002a06052c0004080008b08003291009d5010a08001bb00cc88801c0800b57b85990803602a84c0002080025105da008082080d4dd0003548030080762d014f348080,
  0x27cfc003c080d43b001e6c80267a1f9800041965f00018080079f0035a0802c44d028001c0368d000200f2e30003427b0b800140401c00040b08d400020175480001e080008b01bb0c803c665bfc003c080427303bd94801c08000e901f9a4800e26aa0000420be26e700000481e0090d45b00001c803408000bf0174e4801408068bd00024480540801e010010ac823e109608009808008f50c7448810e03230c019e05e580009008019ed002ba080a60809f7300044480300803f41004eb4802608000bf080020901db79004608001194ba2e480c608119ad0036f080de064d34001808008510105fc80120800fa3005340804420ff08000a080673101002c8030080141b05c22c80560802fe700ad38801c080742d0004e080320280e400cabc5d58006027c79800a40811f6f0014e080a00a44600050038380003c3f9f280054905fe00064,
  0xd88ef800300807019011748808a080015103fbc4802a82f6200008080068501c1b0807cb27658006c080215f002dc0835a931c1405e4533a4c005a14afb0006408008cb002ad8800c0800ae754f51080542ad3c800140818221000ca080240d4fa8003a0800c91021ef4804a08036070010d0806608004077ac53c800a083430004e080188502ef44806203a750003008029c302d7f0806a2e04c4005422a5bc0024080bcd5000174800808101590001b480244d1ddc000c5be67c003001a3a4004208355a30002d8800608007d39e5e448028084027d00003c809808158ed00019c807082f20c007e08000fb05f73082dc04330806f64dca6c000e080102104175080222e4de40026084c7990000a0801207de84000403828c000806160c005a452db0003c022498004608003d701613480080800a75013f048024abbf84001c,
  0x37e6800fc0801d95000cd081d4081714100015884480f44580090080ea6d00097880421c9e6c001e08238090003d8804408004ff0cb8d081cc1db5480012064104001e080016f00b0b8800808010bb0025d8804204da74001c07fd7c0006080078b0216c0801e08015490faee4800e0803d790337b8800c0dd570000408111a3002208803237c384002a08003590c8d708052080121d001c14805c08012530013f4847a08000170aab4081f80810c79000ad080f0030f10004c08074ab000ca88036080031d08003cb00b85d0054b287140002149ec0000439d9c8006c0801345000ea0802a080116f187d94801208001cd00ce58804e08004d5003804811a68b5480074080298f005650802a08016bd0009c48036080122b0196708018045a4000180803d1900a0d08030adb010001c04ecd80002078f6400700800167032acc8026c27fb8004e3b68c40046081a32d000720809c,
  0x80010d0800265067f5d00020801e8f00da30804c533ad8002c080050300ff80806c04689800040809c49006120800e094a2400a00203f4002a08064f702265080fca0b0d8004209ac4401440801bc5000e3481140806c5900024c810e0a4028009c01d250006008313c30000f0802c0800b8d0035788022080017b04c1c480323ba5900042080058f054274801e08020770182f08030023110004607a61c02c40802a1300a88482be080009d050400801465729800121fcbc4006c03452c0054081bc85000fd4811e0800f29001e4881280802ce90100a8802208013eb00b844809809f610b00001480a0084f3970000b48036080020b01b708801a01fa2c00040806a870076ec800eca5830009008001f31b967080d20641d4000601f96000104dfdc0001a08004c707b0ac80163323a00066080157d05ea94806209ad3d1000010803a083c8f300003c80622704a80078,
  0xd4c8c002e080037310bab080060bd3e4005c0802bf90005cc84801a1a5400d015aac4000808006111ed5ac800a08000df115f08805a7c37c4004853dce4001e58cff8001201efb4006c0800035080014b14c25d402a17a13800206f1c280058375258004a01b9c400047e1794008617b940003c034e88003402cee0017c0800f47026218805808214cd000ee88048053298000808037d5009f08816e085747f000094803c027c94010602a378015c080031d050b808048080170f00ef108284080b6d70061d8824a0800b5d26fbec809e080043f0800455004c89000608003f10d5724800a01aaa8001208416890003cc80088f573c00c6022dc8008402c3300052045654009c2bd9f40060080094f002c64801208005ad0040508002080bef30038b4801c08008ad006204803c293a6c026008002dd00e45c81fe08019970037008046,
  0x800d2b243b80802e080010796b5a4802008b087b000034806a08035a100711080d208001a30e526c8018129f5400300857a5b00003c8012270108007408075d1010c30807c8b7e0800840c2b5000300485100068080201b0012a0807e083dae10000d4822208011631dcba08046080029508003f5023845053a080c3b50011a0807e080035b004ddc800633a368001a430634001c94e2ac00060802b3d017fa0802608000ef014b3c8016080582d000a98800e08adaf100003480160801855003660800e08006bb35f35c808a0218b0008808014bd0579608230045b80002a3b18d4001e080022d1658508064028de800180751380014d9073001480800e7102a2408032080260b00201480703c579c00a40808413001244808402e25c028208157030015c8801e08007db02f93c829a03fe38000a3008ac001e258018000601b9b4002408019c003c2fc6640008,
  0x8b75870000948046080085d08bb60802008005e7008860809008412a9000040819209fd3d100001480340800e2f001d6480020800aed155470801cbb82b8002a4bb364003c82b8940042080002f1aa5b8802a2b7124002608002c500c2d8803a08005fb1aeaac8024024f8400741017ec004e747de800720801c55000824807021f3e40024583a7c00440c22dc02dc0801e490013c4800a18328805be1782fc000e4aacb0002e080007f080022d0cf60d0044081ab8b0016348082584e08001e0a626c000e0802ed300db5080162db1fc006e0800a6109d1d8801c834990006e1697740024080567500092c8052072588004447ff00000c3ecc68003603bc8c003a08014330033a8801226d324004408f99eb00001c808208017cb085518803602e944001a432c28003414b5900018084d19b000060801a09ee940036,
  0x1c49ac001e0800dd50218d0817a0806ae10025bc8036083d57f000270801a2ebb0c003402e32c000608000431580e88054b120a00032083827300010c810e0801c2d0492e0810e49f6ac003408080ad001ee481d602183000600ac030000a080854b0153248014080bf4d0006a4801608000e5025b788024080096b1e0d80800e45f3ac000604ac38002408005ad179d70806003acf0014a0805ebb0028b4847e08000c57f74c080360800d1f003b94807e080032b006798813808608710001388002081423700041c80422ebda0001e0807baf0046dc804605bd8800125ab0340014080006b3b7dfc804c08003f10310a4809c08000c704b30c800e08011a710292080580800709012db0805a0471fc002002429c004c080277f029784803e07acc800240801b250018e0807c08003c7632e688074638480013039816000300801b7f0021c085cc01d46801000801e13029298803e,
  0x4a28c401307a44ec045608004634dd27080684fae400034083a4d100043880320801db7130664805a607fc0008e08025b100e27480020ab7600018064d50008eba7ee4004e0961573000018800208003cb08627c801e02ec480016b828340096080046900dce0802608003b3006964800a080004308000610a9ec1007808066cd0002d0802601c61c008e080003508001a309256900969d1bec008c4f15dc000c0697f4031e086cd2d00019080a008005d11277d080e6033d24015607dd3801f20803565019dd4801e08018d9001b08801c08027e303f3c0803608023d50035c48002083fccb0000b08238080fe9f000660801a08002330f362c809a0806e8100640880324d6cbc003a08000c7080031304dee1001e223f44003c08008ad1299cc8044080077339d124801605f3e8002a08223150008c4802a080024b08007d30088b1009c080004308004c105c7d903b605116c005a174968000c0800dbd007ea0800a,
  0x8001bb2aa1e8804410dfe0002e080095f00306c80540801ba70263dc803e08001a30807a0807208046cf002494801c0408840038023c8400840f30ac035e1000013d6f1d0803c0804207000798804408011050108b0804689b41c00441ce70400520469380054036f90000e080020b01ae6c8006314eb8001003c258004e08002ab007d4c801e02bb9000840821bc3000ca88008033db8000c0800409005e6080e869ab3003860802303001e94805a080022d0369108252080042500708480180f5e0c00060802c09003ad08046080051108f58c80b6080139f364958808408048ef002230804608b559100006c8042080025105f52080fc08003d101e8e880d4639740001e0863049000184801e0ab2d550000088034080142f01ab20803c0543780006086b69900012c80d20815f6b0025f8801e0800061086394804aad8378001c08002f50075f080d4080432500036880ba263c5c003c,
  0xb86b4004e0808675000b50806a038a840024179ae40012081014b0012f08048084c6000140813ee5000a28801c90bd000036a0fdf4032a03c0c00258084c181000030840ebec7c4001479cb4c000408002651d2fec80140800059080010d27e8950004350fdc005ad06c2000020812d2500094c805208092b9005bc880020946dc0022d109d000206ce530001e086165d0001f4800c081235b0004fc801008001af0142d4801e08004cf0217808068036770008808001d3456ea080b06dd140005456432801420bc3f4028801d4e400140816669001c64804008ba7eb00005480262f3f50006416a8c80002080001d08001af1a10dd406c37de94003a609b8800020801229116df4805a08006f1003ac080ca0800c9d0179f4803e08234370001d080240dbf3801da0818253001cb483ac080006508ed1c80560800bb900b590800408006114ea8d88060,
  0x80151f000bc4801a08013ff000f5880c40803c71000e10800e0807057001d148042080006b085cf0815c6e1418006ac5af9c015e08028d900d6a881c608009a9019bfc827c08008ef0049ec806c08005d5002c7c801e080bd950035d080260cedc4003c051a7c007c0858b40054080420500ee74800e0805a850116f080480801ff306ce208060080055d0154a0801202f2e4000a081d11d000af880a2080011516bffc802a08004c77b5e50802608000ef01339480340c44ac001416343c00d2081a6c9000130807e0d8574009c0879bd300003487388fc18c00240801d75054d04806413b69c000c080006b0800167044cdd0002080028301e94080104a5da000180279f0005a77333400320801a4d0110c8801008077ad002628805609550c000a441d38007e080002f439464811610e430002a4e59e40016080061703a1d0805c080015108001cf041e2900fac2f3f40072080005933d2c0807a,
  0x5e5d800440807c7300d180804008001850327008006066c54000e08286930001a880480800b4704cbb8809c0a9150024612a30c00ac061bcc00720803d9d000a388024080004f06ba0080185720d000420800b891cbe948006665940002ca686380022080763d000bdc803608024b5014a48801a082a2890002a4800408036af0046bc8012080015106d6c880861be134010c0806b5700cc84823c080ea35001924804616d2b0005a0800517b0c10c80180a912ff00000c802a79fe78005a08006a30164f4802003a7fc001c08000a307b444806e08002e74817f080ac09eb49d00001880f89bc2d8023e08001f3195c9c81280800167080035b00aab5003403345c002a08023ad0022e0801a164824001e08005e700f55080b8080e753005940801821369000aa01b754005a0a7607f000008807e0855115000164823a03d4380010080095f1d4228803c0800e27317b80806e02bad4001c,
  0x800d031cfee480262acb68001e2f8094005a1a2418019601ed8c00ce09d300000408002590317288030083124100085880662e3af4004e0801d0914d210809e08268870002e480ae080026b01ef38804c9ace000008430790002a065c5c001c02cf6400322c2f00007c02c1480098080025706b10880120295e4007808016eb001454802a080e1830001f0802408001d303306880fc08032e906407080dc08002dd00b178848e0800a7b00d4a4804025f374005a52bc48000c6b8830000e0b2f4c003405256c004803c60c00208d040c001842e86400280800647017eec802c0413bc013808004190088dc80420807f79000b908192091ef4011e22a7f00018080085f3b17e0809c0a9488003808935090000e8802402107000403dec90002c0fce08012c08002ef1f244080a25dc3d400fa,
  0x3eff7801444d0ea000f608006df0039ec801608020c30730c8804a3906a405a415605400060800fad01d820808008000a7080011904d7e1002e0805ddd01a904809205d620001804e230003c0800067027d18805a739ad4003408514bd0000b4800ec51280002e0808023001af4800c080002f0800065123ce5013e0814c390011d08054155e68004223d2dc010e0800095022b78805408004091b0ba08014408748004658ab14001a08015b5003c28808a0e3104002a0264d000480810645001dc083b822c6b001d05351900016080036d215fac804a0803d0d000a10803608013c3002bb4806a03cdb000380800287018ec080ea01d924001219af38002a082cf7500014c80120821ed70001108084248458006a080018d0704f4803036cad40018083504b00009c8024289c5c00c20375f8000a290844005a0e9c100024abe3880642,
  0xa877c001208004c100fc50822e040d6c018680ae0804740839b290000a0800c080d82b0015988016080cd570037ec80ae547ec000ea0800bfb03fc6c80ba0e650800380366080012080b82b007ba480424f456000040800fd3001188800603e964002c5282d4000c0802f4b00056c802e08000610e7900801211145c002a2ab598006608015d7004eb4813412940400c008870b500002c80340a6e8400120800a7f010e18801208001b10088a480960803ebd00322882dc1797c002c6080421f0006448196019998000c101850001408004d5004538800408004a3171cc0802c0807ebb003748804009e10e7000018802408003a9015660801a080045504778c8028080007103576c8006190d7000502ba4d0001623a6fc00560800de503e368801e080072710dabc8084080ce7b000244807c08135c5000114800e0800ad900b9c0804008002a1072540807808111170015308074,
  0x3724c003a4850d000e4178ae800561844b400420804a7d000988801c080022d025d408042080384b00108c80140be6ac000a080002f063c008080085751b0001008024081e1210011d88072080370101adac808208bb92d00009080660524dc006808566d10000348052024630003c1450c8050408000bf01335083960b84f400060803dc9021108803e0800ffd00148c802a0f2128003c080094f122290801c08012410ca4b8805001a4c8000a1e16440086072c8800063d3b8c002206cc4800a4080005303b800804608025d90019ec802c62e484004e0802629022d8080043642d8000608066c500030c8032080003b080064d04e689001e1162b40054080268301099c80120f97000046024b34000808009490386e4803c9f205400187226b4000a01b408000e77a42400040812247000e1c8062033f4000180808153001e10801e,
  0x801ad70025f88020b77508006cd107400096cb0e9400823bd5d0001e196a04003670c96800120800bcb00feac800608129dd000be8801a707684026a0804223017ad0801008008510b94f0805605a40c00c6025cb8028c252b4001e8092cb000960801d530022b480340815ce50005f48024083e5e100003c8026080009505d0c8802e8e20e40056080025f04754080c6259094007c0803bad00987c80c6080565f00069080122202e400c202fae800a25610ec005418566c000a29905800180204a8001eb0fb1400c0080830b00e7fc80120801d6902164880b002ed18049606dd0401a00a1a1c004c3edccc002c080364d02665c80c0d8b0bc003c0800ce5001324805a080031d073e10800408d918001e7cdd0c0030080afcf0018cc8080080c6cd00620c80704b49ec000c0b2a040008,
  0x823f8d000200801810a930001e37e854003608067ab0002d88030847e98003415b5e000500c73c00048061eb00004112518009217261c00060807703000398805818f4c800de0800e754383848260080302904a20c803401d84400620800371006920802208003a10c47f48020080076d00914c8060045c2c019c75ff3c003e080321d002c08818a080163903171c80503bae3c00a208024cd00d570804015beb000d80800d0102c8808126080a793000c548026085752700003880122759d4001c08000bf080052702118d000219a9d8007002272800f230bbf4005802244c00020445100018d24c600064080611b0011b8803e02254c004008098a7002e448068089ae4900004c83ea082245d000118803408002a538acf0802a08005a7008904807e08008f90300c080f008003d100492080620800fb5002924827c16469c005e39f6780048,
  0x8009070d63e0802c080169f10b3e8804608087f7003abc80740808da7004cb4801e08006490f8858806a080076d0032dc8002080031d00c68082d60b6a2c02dcdbfd6c006c51a5ac002e1d79a80050080006b0851f88022298e3c002a080013d00eb508030615e70000e20435c008e08007c907ca588074175bb0007206920c0076080107313f3e082d80861a9f000050803a0834efd0000fc80480d5714000c0806d3900231c8014077cb4004608fdf5b0000608014080084100f548800c05476000b8080855100837083a20225540144abc56400b008000ad03babc803c0810d110035e4800a37027800144ab9300006571cf400a0083447100027c80260805f47026f38804808014cb00c5788090038d9800060800be1042cf4802e08016130079e0802c0804919001cb8809a8c9094000609a9afd00001880260802047150ba4801208000e50800409039419001e082315f0001cc80ae,
  0x3800003887cf4c0320ae610008808015f7001260803601ed4400720800f7f01e1b08038080413500a3a0807e081893d00032c800a080857b00297080380800d1f005e608034092028005c080028304478080040800329b4562880420803a6d019d1c80420b865000480800fe902c3a0804403dec8004607335c00a2026148001e0eaaa4006e0961fff0000108024080017f2e5208801e3008b40124158fc4014a080003d6171f0864e639324002c080875b006c04800c08003a90de4cc80120bf3e0000a6dffbc00d808058a900330c8012080014b0800151030b5900420804df900294c80320801a7b001370802a0895b6d0000dc8058080071f5f2ee4800e12b0f0005a10b424007e082f0ff000440802208006236df26c801e08002d7016a4080020c67e79000004804e038ce0002a08011a1006244803c02c19400420804207000b908048080042500c140803c45e758001e057cbc0016,
  0x9199e7000030812008003d132b3508282080073700230480060813919000f00803e341bdc004c080340103f024801a01cf18000602f044005a080091d002198803a05bbb40018080051546fa1c80806322fc000c080abf500019480067dfe70003c5f95480022ca1604000c0442bc013413c91c00120822b8f00023080280800095a1dd8080da6adcd404265c2d8000720816c03001364800a082a3c100013880560f0d0c005e596220008a0800db700b40c80440800ceb09f2a4808e52bd3800320810bbf0002cc800ca3ea240072082a83f0000888004080038f034500801e2a2cdc00060800f5b001c68801e0b684400240ab0e4005a052c80006e099b6c002208017230184e08066080062f89d1a48002080aabf00065080e2080528100813c825a4d8b6802ee21b45c02160800dbd007bd0801837e4600022080087102aeac8024,
  0x80a5c50093cc8066080029308009c7006121010808003e57ced5080de98dd5c0054080030101a4cc800610000c70fea6080020c705510000048094080c13300021c8162203c10000e07f76c00340806bbd0175d4802c0800989006d7c803c08006ad094ff4806008027c100da5c807c2c76fc010a1337b000dc01a92800a4080883d009e9080280800065080021d0d95010044121fa80088080138b073b788338080f87b0019e881aa08004a307fd548112057d80000808192b50011308094080cf6d0007c8803604a33400380854b9900003480180855b530000448046084549f000210802a085df0b00006c804e08054550005408012080051701089c80860800eb700cfb0802808006df009b40802404a448001421a1b0003a08295d300009c802aa0dc28008c08011630f68b080d008067e5000750804a089cab100001c808a080051525073880300800679009788800c0804945002ad0803c0800445d8f0b8802808005b305d2288446140d440046,
  0x8a03800040800377c38a008008080006b080009d90d8510004033d08001a055bf400160800407080f2880082e0dd8001e05102c00400b0a24004449475c01ba0dd4c0013e082c68300026480320800fbb001660813e01d18c03a62b80d8001a080a9d9001e14801e13850800660800e75002b24812008024cb00166c805808199af00026480e0085448b0001b4802808000b508000e51d10250038122c5c001001b834007e36a470003018d0b0001808020fb000e40802a026ae40024058e6c0036080067f21a3988056057f1c023408010a50bd4e481300802a13001e84806824fb3c004e080001d272608802a0800a31001da48030080f047003d5480cc1d731c00c408000590800083084c9d006e7f76c800040801c3300f4e0807e08000a307bd2c817c083e6650003ac81c20803d430008488094140e80007202d6b4000208014b1089338804c080700002a,
  0x82b9bd000210800650b794006c0800abd014bbc809209db49b000008802831d988062c0800509011ce08138080132d003c50800a7e99240002248af80028088b6a9000108802a0800dfd027bac801a08022f7003d408028080021d8e7f10804e0803ff100075c80380805beb00367c802e08006d90053e8803e0806139017984800c01a5dc00100803533003e1c801222aaf000780801d99041f40800608160b1000174803c29c0dc006c559c5c00de7f8c48002406d560001e080801500083480361647a8003c0801511067ec080080477500016080161326c43c802608003fd033b1880700dfd280018080177b01fe18803c0807a1b003870807404a1e8022c080005312d770821e0800805446c9c82c201f4d0000c13b9d8006c08000df02a9c0811c100002568f318801008018350c9078802008276830000c880220a8414001a3743300018080673701808080a61ef5640116,
  0xaf7f1c001e1c7550015c08137c90006a8801a1e8d4c0042089f3550000a08066aecdcc015c08001750281a480ca3a69c802000800b9b008b2881e03d96a800120800eb70922b4804608239ef00028880a81152d800180800a7f4ba5a880361f17540006080020907a460800e080246700351480ca08083210002d08032cdeb8c000c2b2d64021c78bf2400e208120d70011b8800c0850200032286e6400f403df8c00720800397038070811a10395c017a0800ffd02d4c8807219dab4005a0800ed5192e108008080094f015d60807208df86500002c804204b84802f2082901100024c80804be08c001e08008c35e76d8801c080025f0bf9a0806802cc5000905976b000040800f4f000ee880260d7fb40018080c9c002e080003d288750800e761bf4003a08007bb009fc080aa08000a30800425052b9500420800883019b08816808009fd0016288064,
  0x1e836800b208f5909000024827808278570002bc80d20800c41001810805e0808495000c848024080ab0500378c8096648a20003c08000e908000fb014119000c335850001201b68400b4080172301098c801e02bdb8003c093f30004a141724006c0801993002a0480060801c550155a8802e87cccc00f808420cb00034481ec043cdc009608026d50096b880040809b5900558080060c3f540032029a700040221310002a6d5c540036b9bb9000260800a67026b7c801608004cf828cd880680800259023a9881bc080cdd30085f080f60808c89000a24808e0802a9700cfa8800c08000e302a27083440865191000058804203f2cc0036081082f0002d8804801c4a80066667fac0070037a4c00124c0c68001208000a308b59c808a0800e1d0347a0800674228400500800a570292548004081bec90001bc802a072b28005408135e900027080d24a4d8c0060,
  0x8002f9c7aafc80260805a2f000e50803c05f248008820917801383c7c3801eec2ef24003604ddd00138080b62900014080f40836cbb0002b88024176b5000141344f80036303854001202fac8009c9627e0001808024d90382f08016c97eb40036080040702830882000809287000b688118721b1800a80800107080014b1ced09005c2d7ee00172081692b0023648314748cac004008001eb08001fd00abb500120800a610a1310800c0801dd7000df8808008003c705c378800c08fb51b0000408016547ca40086061778003608044ad00079c801210e898004834211800940807f4b0003c0804a06af4c0046167d60008601f4a4002211eb90003c0800a3101a7d8823c08073ab000f2081267d350402a0080010d0a2c4c80360800a8b01b658801e86e4240018080032900783480223afa280078080453100199880060800373011484807a,
  0x1a43c01a608002830062388046080019108001d30483fd01a00658cc00221e1098005c08002e300ba50827008000c1080031d01b9b1025208002bd06cac4813e08054910045b08108080199900c8e08024045e9800460807d090029f480362880600038366190001626de3400240802875002f6480020802bbd03cc58802208000611000d480120a84b0002061e01000040649080024242880000e2feaec01565bfce8005e0805d0b0002f48030080028d6d148480d808048b9000f24811a0800a93098c88854e08001670c287c803c081fcaf00136480188bfa6c00880827f5f00018c805a08002d70800329015331006e067a3c005202ad50000208000fba4e1e480120800871008db8803008003fd1b2548800401d5e0003c0805e3900028880a20808e7f00fbdc80380800c73003e44805201a910006c0800a13117a388120081522d0026b8802c02f560000c37c4480028053208001e,
  0x8029bf016428800e71cda4007e0803bc3000710802208020ff06017480480800161012a8c806c095d51d000024801208040f90010e0808c052e6800227320b400f6080031300f70880b60f52640412085a78b000198800e0809b510010c48010448884001e0804f7b00e5508050c9bff000780473c0002e30636c000e080094f00380880405d6618007a08002e3094084801e03ce3800160800b930dc0a4807a080892700ff8882526de064006a08001a304e780806c0a05d8003208172b7000854805808017ff000b7c80140800a8b001504805a08006551e5348800cd0ea6002320801f85044c0483ba0a6a5800205e1258006c0d7630002804f260001e3f900c00146666a40016080235900069080180804bb5002be080064071e400360802bf908947880140807121016000804c43ac880008036db80046080004308000711eb6c5002023bf040064,
  0x824d910001d48092080048b13cc1080400bd030002c083a0330000f881205ea3f8007008008710028688188080c22100842880820803dbb006c54809012f0b40176c9aa980042469bc4006a08008ad037f208072080031309dbcc80500e2f64001e081e7610000e0801008000c5017c40801e0800de70016d480360a15c8000e08085ff000824803a0800101068bc88002081d0bd0000bc80b20800049080059305fbe100720813d05000804802c2831b4005e08077e10012a8801a08061b5005bfc805e0230b8005a081a6a10001ec803801fa5c01860802e7f001df883905426f800900803383068f68800a03bacc0038030afc00340978b40012baca9800966d92b4003e2333b0004caf9de8002a096bf4010217dde0000c04c158001e083a67f0003fc804e06e1f0002c0800c9126e1a8802e08352930004bc80a42462e401780a7821300000c801e,
  0x80003b08001b157b91d02be08000c102509880120800cf719d91c80020800bcf0a9120804e08004eb02b4e4801e084c4950000c8801e08008590080fc801e080037700a55080540803995001258804c03fb100012080055d02baf480180223140014235e94006a1972800032080110b0020d4801808009710dc72c806c16db7c0108080cca7008b0c80180818b3f001d8c807e09e858004c082cb97000b40802a08000f101afc4803013d81400021e33e8000608006df09a714803617dbb0002402bec8004202a754001208066eb0150a080be177c84003c03fe7c002608603730000a0801e08005f3382124822e01eda8017e613884007208015170013988018080c757000f18806042d5480024934b3000180800dab0d8c00807402f6980016151f2c0038410edc00ae0800ce3004be08016080f5d10012b480900800e174b49a4802c08036e9071bcc813808d5e69000034816c,
  0x3948800100c2268004e5f4564001e2ace100060669390000608006d900d2b480800b1de40006080139d0049a8802e0800443019dac800e080763f000220802408000470ce4c880400418c8006285544c007803537400582f7dbc006c0803703000a44803612ea9000d40800aed08951880104d60e8002c105f1000120803c5b00203c8276080011b03b5c083fa0c5db4005404d664003208978050000408010080017f08005bf00d021008008008712bf3a0806008046810044e0805a0801f7b00fecc804c080069d002634801e08027730143e8800c084e53500024080b008006b92675208040081bf290016208092026e4c007c06927c00480364bc015e06c3f8012c099903f0000208004080028100892880840800049080006730b3d1002a08001eb0c492c8044080075120263c803011a0dc002a0819b0d000a00801c08052c90015d8800e408194025608015b5000f0081fe,
  0x80aa1500025c804c09429c00420801a87009978805001ceb80040476568000e11c08400e80d3a1c001470799c0004080011509c69c80060801e71001980800e0411640028156d2c006e03e6080268083bd9d00004885e4080d2fd001c60808a0800e17010144800a331d280026080041b00fa34807c2c0a0c003808778cf0001348004027a8c004208022b71110a880380fbd9800107475e800a4080fa43000b2080f0080135d00a48080a8087780f000070800608907400040897c3300009c801e087a509000120801ebb42bc000c0807c1b00048c804420458c001235bf60000408008e90073388068080e09500215880105a2dd8000608005577e37a4806c0810d63000594805408080c9002e4488d202d848002a0806607001d1480162f1b2800080842bd70000888058272dd8000e081e90d0003748010d689cc004408000e30160fc8006,
  0x95b50001e03555c0044bf810c003406e15400d2080009d08001513782a100780805135002850803e0805747001624807041190c005a0804f8500c06080aa08007cf140ffc80300709dc001c13bdd4008c080010d015004801608000a702bf5080060315e400021630a0003608001a5053864803a019f8000f010506002782b163000100800cf1014730805c080099b00d8388010080004f043638801a08016bd00eabc80221b6e400078a93bf0002a0807d33000bf48002080098f003608800c081f18d000da08072a27d2c00040ee26c0044161d7c04b0080044918608c8112080023301a628805a0800581065394800e03bac8000c08004a9047900802a08001df080044301e02d00ac8559cc007e0800de70902b8800c08002dd08003c7015841003001ed2000681d5250006405ba280012080036d0421a480e404518c00140801b73006c3481ea08000610a64a0803e,
  0x80829300c48080600809deb0002408060080015d08001df08f1010030080043f066ba0801a0802a4f0306ac80a2080e339000488814a082ebd10009c48082080e8930008708014080a099000d488058080016715faf8803e5a0b2c018608002d727155081b628711c0018080122337700c804208df531000010803c0832abf0000688082b867ac00020cfdf002f20801c8d001c8c8018080b3ed0007ec808c0806f0d0013e480340800d8b013d1c8018080202901b1bc80c278d0d8008e0c420c008619f36000540800e950426b8803408313c90002d080a80800c0725b9c0801480f918002208018df001bcc80aa04ee00001c2cd82800320800595060a0480340800337c6a53c801e8e9bc000e40800e3b055938800c0800097128ca0801e580344007e0ddd48015008014bd000d6881be11083c00a8091627900001c802e0803d3f000c608042081fe5900120c803c080033b1122cc802c04b7dc007c082450b0004d48192,
  0x80014b071584808a0800a3900161083240e8868001c0384f00014076408002a44d1340028080552b017c4c80121078e000a808000fb089f10804808000c540434080840801b4f069978800c060c60003c080038f04975880e6110cbc00ee08006b900240080b044de60027c08019450313d8802e08044c900a08c80180802b6f00057c805a0202f8002416f62000500570800018080fc650018d0804c083f797000168803e24ca3c0042237fb8000408006a1058b908078163ec0009610ed8c0390caf7640026080325d02d818802402c0e0003c0413f800481cad6800040802c17000f9080ce0f4e3400ca048f60018802933000c402479801f808005c9107448801e080026b0157ec80260726b0002408003d15c0b28807808021f500cd88800601aa34002201b7c8000263a6dc0072093e23300002080d0,
  0x1f382801922ca5ec0054036644003c32b244002e0804a03009ee880020800e9b0023cc802a30ba8002b608000c1087144802a0801ca51110c080320800c7703a9e4801c10f95c000c0803a1f02367c800c05fb4400064c4dd8006e143324000608057e500040080540808065000328802408000c102f470801c0800b9906505881c4114fd002e004cd1000f00800029125430808c080c7cf0014c8801c0810edd0002a08060080161b0434a0800608000b50800593034b850008084c9030002cc804c03d7f400b002344c00720800d2b009028814808079cd003f7880b608002b3080057700554d005e080457f038d3080f01815900050815d70001004bed0000808007b5603a408016080092b0044c4806c08007cf0079148002080398b000fe8800a08067790002dc80380459d400a20a539f9000010811826454001c80a00b001dc08001cd0091e880040800745006d5080aa3a2b0c00fc,
  0x80062b6a9bc882e60800925018c3c836c080010d01647c80b408000e90a125c805461053c004a080035b05876080d8080f521001250801e08004b108006ad00628d0030033e5400460800a930c2028800c051690003207495c003a02a88800260588a4001e08011c50bced0801e08005ad0937c4801c0806b7500024c803c01f35c001808020e701857c802608009f5016828803c08000a305087080120577dc00400807db70022d4806e08329000240513b800f60800de571fbb485ce080009508001d30706210156080099b002c7c800808001cf080026900d5d5002804473c003e080b6e30058b880960c532400a011ce1400380f83ec004668ead0003e0b9a6400820806859005910802a081344700057c80382c33a4000411ffc4000808005db03c0dc801e08ffaf9000028800c021400017e3c1e5400ea5b953000140803f7d014fa880d2081d575001384823e08028d90068e88038,
  0x803ff10076e0801202ea1c00920e538802a004d8780046072c540012042cd8002a01d93400b60800239036118800a082a9e900009c80202d9a3c007cd0bb7c000c08014330fdb248032082bbd9000be080940340c8002034b688062a1feb840010c93d5c001208038ff0689a0803201a72c000a081cf01000588802ad465a4000e0858fff000088802220e7c4001e01fe48002a02676c006c379a64000c08004191446fc803208008531a3ef080240800dc9023c0881921a79f400c60803e230022d880220ddc9400603522e400320d057000180862e97000040802e0800b230158c4804a52e6b00058082a3430000608002433994003c0801387004acc800a0804a3901bff080300803fdd02d630805603c14c00040891eb900006c804201cc0800d86f35b800e4028f80004299be8c004a,
  0xf262800660fdf8c001208052810044b880080800a7b01eb18803608009d909395c806010066c016c55653c01267f093800cc03ace00032080e92d000314804618b0d000da081bfb9000104802264c368022e479394027617ae10004808177df00012080320200240018086ca5d00002c802804b144005008060c001e08030b902e8e0806008002b302f1e0806c0800a1f560b88800c0801d41012eb0800602040400581608cc002c0802405000bfc802e0801b4700084082ac08001e703dc3880080801d7d00caa8805408003e502c2d08036338414002a080074b00b090800a08cdc0700003c80440573d4003608007cf06c3c8801c080028d00cd50806e125d7c002a0807e9b00a100847a080be5b000184811231db08015e0801f91001e1c803408036e9009174803c17001c00080800527028f7c80060805ea500c290800a095b5e500000c800c02538c0072,
  0x75a2f0001408012c100d0d8878a0800239038214806e0811bc300017880120479cc002e8ca1080014080497300419080540802581001238807e0801ad70029fc8006066f40004008091610006c0800625fbb4001a14aa00010608014e70b0a9c800808001510f73dc8034080944f009a2c80240a551c0018080215f10842c802a01fdd0002408000ad0599e8800c0d0050008c988b88002808047e1000318803c6e0a300006081fbd30008c480187fde4400080802ddf00152c803c0801c45003a84817a080b65700161881681fafd802160485ec0246080da0f00013081c808000bf08001a30b5d6100542f5d180004080006502a810800c08023c90035e880de0dd8bc006008511430000e480380b73bc00102bd43c000c38beb4008408002a15fa684801802fc34000e6690200058141bd0000e0c9878d000004804c08003b30293c4802a080034706bc2880f0,
  0x2c7cc001404c16c00040801b7312696c801408003710049dc803a080001d28dbf8809c376290001a4ff9240058083401b00006c805c0806c5b000ac480240808663001f04806608c8c39000020800a0807bd30161dc8032092af8003a0803871021264800c080348103f8dc803018d1ac003608001f30b6190803608005a700978c801e531be800f6088662900002480120800ae500a2d8802a0800d2b26a024801e080696b0123a88008080160f0109888010755fb80074080183702809080d20800d3d0085b48576080020b01cc608142100002bbe2924801e08012af002160802c288758003652a86c00760800b57019b90803c080025f2bdfb880fc337ec0003008000f1025620808a05b74c008c080033b00712480541d4934000a0821eb90000a8803e0801613012a648006a9943000780802231000c808004084d5790003a8802c08010c90018a0806a087abc007417d70c000a70c2900090,
  0x80114705e6208036080444b00101480621dd8f00084080ec21000248800c94af5000280a4a00008c0815b2900323880ee85260c010a1ab0b8008808006550d4e088032080038f19b7b4806a29b53000680812faf001a2086b80723f00042080b111001f2c802c080f1d50002cc802e08001190413e8800851c69800100800ab54e68e8800e080365900325c80c00802605000adc801e08006f10081108070b562f0007412a1180042080c7bb000364801c6a2504002608009890019a080481882f0000c118048002e0de684000c0800e092a1cd4804e080141b0e878880660521c400020b227ad00000880a605292c0008d1eb34012c08020b900140c82be08006df1a8b28857c06f8f000460808617000534802449848c004e080908b0009c08018086b50f000150800c08004bd198a688072080032b019fbc8050080050960a0848042080009d02731080287336200006,
  0x8007eb136e24800808951e30000ac805a080116f37a770800a080068304d9c4800e080b5990001a080a008002874a4120818845a6d0004606fd8c062c43a3bc003c02fd9400400800d3d13359c803e04017800160804ee90086dc803c34871400080806b0f00346c8012080a4630001a08082175bcc005a0830a5d0000d8819401eac0001c0803623000438802a0810b4001e08019452214a8800208016970055348046080064d01702880260d1264001e080de4f003da0800cbfdae8002e19170c0020080775d003a7c800c0803bc30009d480608fdc34006408a348300003c8270019d0400f00f12cc068a080193100c708801a0800b110017448018b097dc000c0ff794000c0807225002f0c80100a9d88700000c80b60803d330059d8801e08038ff00592480340807859000c3c80260817e4f000758808208010f11017248066080028d2432e880143e27f0003008013670525d08058,
  0x800fad44f17c809a080ef1b00024080240800fd303d0c8805408014b120559080ce028bc4003a082481d0000c0801e080185500b6f4810a92c3f000b8a55b8002c608004eb00a4cc81240fc39c02ae0217f00030da7e5000342bfdb8002612d00c002a16c0d8001c0bc370010a1203dc003c798214002e0800ce35b3c6880c80906691000028803a0800ae76c360c8060081330f000114805a0879f0001e55d7fc00060801bef11dd9880500801bc500971880d0060e580050080179b002098801008021e9000d3880800b3b48004e19dfd40078080cd0900015482ee9cb260038e080006508000df934735009e0f0c2800065393fc0022216228002a28b144001e8943d800320804df900076c80040802c2301074c805008002e700ac0480be1b966000bc03ec68002e2d83ac00aa082d3410001a880220802e390068f48030,
  0x1dfacc0038080585501030c80ae0803263002b58803488dc40000cbd78a80002020d0400220800f4f4f33e081da0812671001c1482a80800e1700670480101363a4001a029d68000a080009d06f4bc80560d383800127fee6c00ba080036d038ed0804611deac018c08000290800047168d5d02fa2c1dc800443313f0001c080351d0006d8803883e8f800180804ded0024f8802e080224b06f96c802408083330013ec8008332f440018081315300338c802a080006d08000d30326010036a29c740022080085d017af08062061544001202df5800a0080032b0c8dd8804a22a75c008404626400ae0800175026a10806a079d7c02760802cb7098f70806209febc030a08005959386b8800e04c3fc009a080014b05aa68801431fee0004c0539b8001a080489700ddcc801e0229e8006c03934000de080fbb1005ce480a20230c00066,
  0x2336e8003808129c70026488004068be0002c08044a1001c28801830071800646a5c300096bcac54009e058e5801da853fdc002802b55400720800185036a80802008012d1121240802a08003a105f9a480344b87fc007ea4e458004e758214003e080336b005c3082080800e872639a0801e080008308002bd0499bd004a52a630004c08001a3080035900fac900720800dab004b6c80f008ad30500006c804e0826aeb000b28803c080e6ad0035a0803e0800175156764802e24d99800d2bd135c000c08000b30700d48008080169302a56c802209c3bb500001880e00800d8d014e48804808000e31a4e3880220807a65001a3480e0080051701370c805a0805b490011908220080e1fd00027082000a2dd000100afd7000960800e2f0038f4800e240c58001c0803c3502169080440806965004088800a0800d792db52c805a970e0000860804cf100e324801208000a382ca50801c083aadb0003488012,
  0xd1d1a800a20800053a2916c81e0bc0854052c0888295000024805003edec001c08011d711f2148012970fe0007808018d700b4f080084cc5e0002e080df1f00048c80140801fb5002ec480360800e1d0b5970800ad4514c00060803085046830804209414c008a3b7d6800145c1cb0002a08103e100116c802a08026f50137c8801c0728d0004e0807c3700bba4834e08074b900b628802c970e2000a2080823f00035c8004130d7c000897501c0006080f4af001ef8800c080010d0150e0803adbc3b4004201fdb8003293c70c00283a950c00308e50cc001e083e917000048801a02107400060806d2b01c328807c086b20000c0800071046848800804f91800a249dd4c0072ce7c7002d43ae70801d00854bbf00003882220337b400e2033c0000320433fc0046075270003808008db76dae08004,
  0x853d89000098804201a644003a0801f7b019020807809aef000ba0aea8c019e08009f501c50080200d4bc0003694621400360802f4b002548801008006c596d2d8801408b044d00002080180800209078650801e02d6c4002808002b302c70c801a08001e72f11908028080017b8ae160829a08001a30087b4849a218498000682ccac00220802e9d000a38807a389dd40018257d5c00580806e7500429c803e0248a8007c08004cd889f20800201f41400783cd55c000a0800c9d70c8a8808c080023901234080220812649000c84801808002f58226e48048080b993007e54802c080006b0648ec809a08011e7009270801a36a0cc00a80801c8b1964ec802e02055000187cdca0002008022bd0007a0801e08013f300cc4480240813bc0030087b240016080002b1295d0803e0895a0d0000bc800c0612f400e2080f223000708806c0cbd60002c082c2801c8,
  0x803ffd041280802c080095f414fb88036080398b00b8dc8028084aa8b000144802403bea40008269d4400660807f190020188064080011b012180806c1c8f48003c1003925001170800885cd2000cc0804fd900141880d60813b11001a1c826408003350081248012078db000aa6db8cc00540861d3f0001e4801c03573c0162080051b023e98822e08165410000fc809c08000e52ec11c81ec0800ae500c2c4800c4681bc0032080c395004990805a0821fb300013c800c080017f09ae1c8004080032b080040900e335000e088a04700002080280770d000ba08000c110bfb480320364a80006080092325471c800a020d48001a0800463482d44805a0800e17101990805a0805c89006acc801e0800043080008977a101001e41b41402aa0800b5d0038d0849251f12c001a099c08004208004fd02abec8006085b0eb000028809a080006b2816f48050147f04006a08011634cfc2080140800d2b4433d8806408005e7002fd0802c,
  0x80341300047c80105b2234001808022bd0ce8a48036097efe500001880300720d801927084d400c6ca1e08000208002e3005674818c0265c4007c085a040230080033504b50c824a0a0ad0006e08632400702ba64c00143e164c0070080109137c2b480660814be70000c0805608000f1050adc8048080be9f00119c8030070e7c00a2084ab070000e0801c080005325bf48804a08004cf05716c801c3532bc0056080071f0024708028080041b269a6080b409f01801040a116e50000108180090a497000010805808000650281408078396570003083df30005a080045d0046a480ec083072700004c840009aad0f00000c80fc6c05ac000208058f10057b8803a0802fdb043ddc800c273ce4000608009c7298530800c0800c0b0027d880360803e1d00eacc80b44d3bd400560da098001e02c5c400167eab900024080591b00ba78806e0803bff02fa5c8016,
  0x4a6f800dc0800b57079800800e0803bd1021be4800a8a2a300056080064107675c80360800cb5004028803a5cad1400d2080011b0d61a080f24a7c4c030008035a1072164840e355fa0001004d88000260815a4b000a04801208000f102035080401dcd90001859e920000201b1340046080406d000a50800808017331681c08028087e875000030804808000fb01752080660801d6902b71c8006022ab800660800025080011915e76d0030cd9f5c00680800da3095494801c43adb4007a080183b1b6c208084171298013c08000df080028d0148210030141600000e5db884007e08001cd1138d8802209d08c017a45ed9000c8169ea0009608dcd450000648528084630d00026c816008005770a3d34803e08056ad00c538802e080016f080017f014d0d00264da4c0001808002a5129bb0805a0dfb9400240800cf10375948016080020901a748801e034fbc002a4195c8001a,
  0x7008c0344080102500279484aea870680006025d34002c02536c003c521f2c002e9750600006021eac000836307c0096066b18001c080010f01ed20801808c1e4f000030800e08019fd003484801e01f448001005d01800ec022ba0003426d0d8000801a608003ab313240074080c13300775c800a59be48001a080aa4d001054805a08016d300a2d080120800223080026b012b5d007208005ad065558825e0801709003e548046080006108000ad02f881000c083d1e7000078802c08298610003b080940801b47119538808c083b97b000070801e080103d00128c800c08088eb0017bc800a0800e712e8228807408004191fa68081da7b687402740802db3023a6c81381b2c94009008006fb045b04800c13f95c0062080011b092b18800c08006f71244e0800a08004430043bc803e0b9470001c0aa7a800322190bc00181c2644002e331ff800f8,
  0x3be3000401efc90000c08211e1000258805408001b1080020904b7b101bc08014bd002fe881e608009597dbb0c8024080d21700012c8014078424001e36e2000022080882100ea548008081405d000bfc802a081d951000998802e080098500738c804a1fc9d800d667fcd401c808231d70001d482660800cb30140608010019bc0004413c088004201fcdc004849465c0018030e0c0054080011b08001850544050010031b54001a186c08003c0d43000052080119b002e5c8002080028110fac8800a08034af01248c80060ad86801709da6380354081141f004d30807008021af002bb0802608090df0030ac800434dd5400180802f7500a3148006080f9a30008408024ba8178000e088f1c00d6c4e5700060172c5000269dc87c001208003fb014000801601edbc0008080228501bf94801808294dd0004b48018080e1bb0058e4801e09d34a70000088136,
  0x801639074478800c01a610001a5821dc000a08008c30052c8804a0803d8500a5c480e208000834a3f1081c40e2a6800460804fbb000c6c807282b0d8006c08031ed058ec08026080983b004e5c807666e958057c02ab1000300856b0003608009057962e480566470a8003626975c0046048720005a08001850800281057115000e9be2700010080006b02e650806208369df000074800c0829a83000bd480360f90f800060829d070000ec800488d2bc00b608000a3080019906b82900460803d1903807c80485ce0bc0044080015b01e3ac80dc0874ec00907a64cc000e0a511000408db5b000d40b9e280012b3fe54001e021418006a036f8400a40220f4001e189590045c029ee8001e88ef4c0024c62e7c0054040fe4000408001f701e35480b608059b100050880062e1b840016080026b013da08098,
  0x1bf1400f6200558000c0802ac5000d40806a0800257a7eb248024098c040006037758004408059570167908024080016100d2f88004080631d000fc08036080026900e5a4801e255b8800381b4fe800640802c9f00e520800c,
]

theorem S0 : RSFrame.seg 52065490000000 52065490997030 0x410400000110500114000114100000414410014410104104000000110004010414514004514414504504514504451554510551555515515551415554555551515555555555555555555515555451555555555555554555555515555555555455555555555555555554555555555555555555555555555555551555554555555555555555555555555555555555455555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065489991808 0x0 D0 7658 = true := by decide +kernel

theorem F : RSFrame.finOK 52065490000000 52065491000000 52065490997030 0x410400000110500114000114100000414410014410104104000000110004010414514004514414504504514504451554510551555515515551415554555551515555555555555555555515555451555555555555554555555515555555555455555555555555555554555555555555555555555555555555551555554555555555555555555555555555555555455555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065490 * 1000000 ≤ n → n < 52065491 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065490000000 52065489991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065490 <= b) (hhi : b < 52065491) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065490 52065491 RSData.cov b hb hlo hhi
