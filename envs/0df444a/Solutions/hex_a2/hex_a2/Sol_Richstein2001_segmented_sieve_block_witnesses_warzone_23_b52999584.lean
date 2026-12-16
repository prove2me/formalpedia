-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999584
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:51.943562+00:00
-- url     : https://prove2.me/submissions/90f77558-d69a-4501-94fd-4b9e046fa02b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999584. Every even n in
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
  0x800c5f0129d8805c03b2d000781d57000210034360036cc80198011e0803341000cb4805a08019810923e8800e080e9b90019348066021a70000a080016103663c808a261888001404e620002a08005b3a92be4807808149c50002bc802a080045501fd08801c080024102a3f0808c080001d080003d09a8f900280800d69001e78805408011d726c7008054667db8001e08066b50127a4809c08051c103660c806c0800c9500a7c48128080038f005534800408074a7001c74803008114070043bc8050064564005adbce00001c0759a8001e0803cf10014ac800c08001cd080028d01d5ed00ae026ce8002c9047c0000c1badc8008e028e3c00622a6ef800dc080059f185b50803c080079f00b928801202d0cc004ac712a000121343cc00484875bc0016080289f002a008006080045516ee64803230a570000c080486d000698804c1633e0006e0800a491ef5e49606,
  0x807a6500078082a00800b5d01f1408014080016f01f948802a0808dc50010248072137320002a6e7364003608000531ed2208010021c0000bc080012502a448814a080f50b0021ec81aa2541e0006a08068b10035ac8032080033703ad188016080169701803c800608e27a500003080240804df90061c8803008000ad08001c90452890008081881b000e388018aaf1f80004019ec00036643a7c01e2081afcf000d10800a080042d00357c80380800049080009d1bf09500120d75a8004225799c0042663aa0008e080005302ed6480ba0800097050c7081b00496b0009690987c00860801db3180208829e0a39a4021c32985c00ba0800abd2645d080020800653015f8c800a1767d800c8341a68001e48935c008808e4bb900005480180821deb00018c800808cf8c009408002d704a6048038027f44003a080028d40275080141aa5f800240800b1106a9608028b010f00054,
  0x800d010132a8803e08125d70002e4800a08125e7000d9880080805d65010da8805a0ce0f8b0000048040036f3c007a1e6d9003420818c170013dc8016138c600044391628002e1c7f7c00248f2d340014080085109400c8004080025f1dd54c80060a7b98000c08033c10128a080380800d69002a70800c0800fad01673880120800301a8a054807c30a164004208043c700b0288050040288003438649000d208005172cb44c808c0802ae3001a54819e084070500021880640b5830001a024eb400400800b155f39c48024080008b0800a13019e25002a01ab2001167510fc02d00802077000b54812a0abc0001f83aa3d0001a077b84004204eed8003a080122b003a448002087a0450000208046087cb40030dc410c0014080413500073c806c0815240022029f7000240803dbb03d24880c202f0ec005a072a9001ea08005a70093b4816e,
  0x4cfb14001833a06c00120800281006a1880220804a5d00051c803008010f10024e480080c1da400ae1dfcd80276080330700cc64804c67fdf4011a022ad003e00800de500107081f22721a40046080ef93000120800c0808bd9000768800808173870002188034080015b04eff0802c08002e3026be88036082a8450008a48042080123100422880180800bfb001f58804e19a884003a0f2f2800360ea384008a8f67180032080043f00968c801650bf3800300850e55000078803012bd4800601b649800e408005a7002b50802610c17401921bb4400034081739b0029888032024f4c00300808c9900c79480e865f5ec00182b8b7c006608000ef00f708803009a1b0300001880240801b3b018a20801e080040f0055ec801a08002e708039083dc080281f0058f8819204af4c00687ec4dc005e8ec5a8001a2c5904000a08152c90003008054,
  0x2da7bc0040080051700bdb4807e08000a3027a3880500800b0304b89880300801337004078812460aef003aa1eb0fc01fe08035e703302081e60800133080059300b9cd002e0802485000ac8805a0394a4001808000e5026a6c8036312b28005c080015d2e53108078080013d00c8008022396a14001408002bd006314800a080025905ec80801a083bf87000334800a08001fd02e2488048080002908006d9091f39003c0808f150008d08078047dc000bc3d0d38000c08002ab079f108064080136900e5f880142906c00120081878d001b808016080050935409c80420803a4b02bf5080504b763001720801da508b88486ae0807993001e3080360802d0700854480240800827ba9c84803808019ed000c74802e080048b01fef08002085094d00034480100495b4006604a880001e080082300e934800e08217810002488096080156b000b24803c080035968ed0c80463ee5d8000e02b49c00240252040012080378d01d9908042,
  0x80e4e900577083e8615960004e3424d4023a080074500cb7080680682c00036080033b015704805419b4ac0024409454000c3443ec005808016ed06216c8060080017505ce44801e08000dfb4a4a0803c1a389800080802f410702f8801c08000a75465a08066080885100723c8080080028715836c80ee0812503000798805c0b6f8000463bf1b4000e27b998016e080532302de74808a532238054608005810800823002d35002808000e31070c4807208824d700010880a2b1a8240078080941300045c800e4f6fb8000a0801acf06450c804a01ec100016081862500024c801e5ff4780042039b3401b027939c00120805d7900ec40803e0914bc3000044802e080014b09ae18802470c020000ea15804004608025970150d8802c080443b00112080300812079000140800408012c1012ee8804e08032b301a58c803e08000c7019ba0802e28574400a40b6ffc0024,
  0x4894a000580244b000b4080021d023808843a08002816b266480040840e6700009c802c0800c9100c4ac805a066340008e08362f50000b480365f34d8004408002dd007e50800a08001012ac0548008085c04100010480180636c40028080d50b00039c800e083e1000b808261a700108080501a1460000c8468c8001208003fd003af480300cf47c0192080298f000a6080820801d690031d4802a0801ff3031f98801a0800269026e6c80a008d6eaf00003c8084080111501a0c48026080003b08000612a710101120803a510213b4815c078cb4034e08000c7080016708182901145c6a60023a0a5ba6f00000c8054082946b00045c8036291318002608400f70000648004060fb4001a2cba5000280800a3d002d00800808008ad9ba3d0800c08004bd8cefd88090c06a780012078e2c00660dcfa8005a4ea954014e264e28002a080da59000e4c80aa62a7f0006685d81c014a,
  0x1f6c800020800e3b0014fc842c25138c001e083a50001e039674006c08005ad283304801208035d5001288801850e568006a3fcccc0002080326300433080a03c5730012c31f7b8004a028e6400040813e8f0000e4801e0226e000b6da05ac0004082353d0001ec800e19255000a20801c8b01ea64806c0848b510001348046abe238003c01b0f000020858e610000dc80163d95c000268039b4000a0813b610001e0812017ec2000144005b8019008007550048d8800e08000bf0800373026e05006c4ddb54009008b60c000a081270009c08014cb1bfa08801408006f1023410804808172b7000d40801c084278d000258808c080116f000cd0805e097e4ab00000c8038b8c25c001e082d8d70001b8801e24cfd400840810e1700110c803a0801f9100483080960801fb504347c80a4080033b07abe481f0149f4c00840a83fc01ca,
  0x8006070800709004f4d00b4236edc0058139014001a08009ef00922081c2234fac0094874a0400060805abb000c1881945000002b93c84c02e08006410e3a0c8014080c763007a1480062ca9b000042f78e800a2d9f0bc003c0808c17003bc4805a080bed9000168801208003a10047dc80020804f81007c10801c0804cf3000a98800c0b478000180382b000420800cb501db8c8096997e6000320964af5000014800a0800083062e0880e6054c04014e0800469106ec0808c080650b0065c880300f27080288082220b0000c8813813eb0800f0080021d0093b881f003c738000208009050a63c48016cef26800420802d7100330c814408080d70019bc8024ca8e7c003807576c00222ec95000140804c07003bc8801809b3780058080010d08002bd0235c900362715fc00564ea25000ca01f29c009e58fca000ac0800f5301cf088030bc89c802a0,
  0x49d8a40012080a4c5001e188006080bf890004d4804a6189e800285fe1b8017c082df8b0006d0806c4661080012080179503b89c8088080137b07064480360877680050080991700023880280800ad9001ea8800e0803a2b0010c4804e0802f6f00c85080c652b914007e555038000408008e119a880801819623000120882d3500003c804e080044908006fb003f91005c088798004002c958006c5c778004984346100032a3f6cc004008003470076ec800c080810d0074948014ba1f4c003c080327b000e5c80a80801b9d00246480d00c0954028208000a70cffc08026080205100e77c800c0800acf03646480480b90cc00a00802ae3001cec802408a128700003c80443d690c005e6c7b0000060f867c0024126e6400c29e62a8001e0323bc00220877380002080006b040f64804c08044db0024cc802608002f51243c082700802b6d037ee0835a,
  0x22758000208e1f53000014807808002a5008d2c805a080062b7b8c20808e0805d3d0090b480201e15c40006ce8448005e08001af0b2824810aae4e580036082123f0000ec80600800445644e0c80fac4f6f80264080586f000c00805604f30c01ce1428280090050e78003c045b2000be12fe7c02180802d9d000b2c801c021834001408003fda12bd4806a080005922e6c080360808cb10017c480321141f0004633bb2c001ead9838000208505f900008c8022519420003c0804f6d0034c8800e08040eb0110cc8024c0654400f62839580082080031d05067c809e080021d00c93880d8087b0af0000588196084d6a100003c801e08001b708004ff015541001e01be7c003603bec8000603d89c01ac08012b90372c483ba08008a51415c080160802197019164800608002230800581009fd900120b0304005c080020903ec9c800a03c70800300800f9501a988807e,
  0x8074b700c9c4803c081806700010c80362cf930004e080227306782c800c081db070001e48096d8115000b208008e161326c81ce0ccbd0039008005ab009750802cbc0fd800240776900028147420000e08033250015ec8048080098502590480b29b6850002408c4997000018802614f17400283a392c0014073534007e08017b900846880520c795c004408013f3007214807c023964003008d59cd00003c805a08210b90000f0800e080868700908c80a8080116f001c64803005783c0078093e8a50000148030bf81d4011802940c0032080008b0a6660800608071cb0004ac802e02e7e8005c130640019207751c003aaedde8010a08006d300bef4841e083a2b50000d8801e036a1400260800d2b0e91b0801852ece000100800cb3004380805a29c19c001408a201d0000648046080017f08001a5069619006c060e40002a67c17c0012,
  0x8006c501da8c801e402ed800520802ce9000abc818608000fb31f6f8832a17709c053a08005810043e0802008cd1cb00002080062a7cf4002a0802629092300801e6c793c006044789c00420855c39000080800408002650be33880361ba20c001a080591b0005188046081804100084c8038080064d02b4cc803a18000070800067488dd90012294b040002023d400012411fa4000a08005d1005b68802001c52800a808008ef3665c880d60800025080026b0b0a2500144021cc005acee9d000ba082a70f0002e4828208004430f6848815008000ef234f68803c2070e0000a08c48370000548048121704022e080078d0f3f6080060b4804037808031210155c480026f6c200058d75ad00006080361102c6c480020801da70008208084b8ef58003a1860b4002608023dd00203880163e1f0c002a08028750307f88050086e449000158802e08af98700002480020802beb015a188012,
  0x1b0cc003810a1a40046080025700f768801a6ac5ec00e208002d700cb70803c08018431604b882280801d710aa68880500cfad800121aff54004e08027c5040918800c24a130000a08002b304824c800208130270029c8800c080ad3f00020080060808d4100f76c804819d4d4004208078350012a0800408018490103f88008b67268002a0801feb04ba04808208000431ec870801408015d7076d38806a07e9e4025a0b5cc00496025fa4001a08005bf013f6080fa08110b1001374801e08000e515eaf0801202112c000c3cbcac004446cc6c002a080064731ad08801208003b301ae0480460801223001398805c236db000280800397077e20803e080051b1f0744801c08000c705033480120803ed70218e880c2080476f00166480a808020ed001c0c806c080089f7b65cc80360800e271b6f10801c051888002c08003f50c24e0805a086b95d00011c802e080026b42ecd08018098a600026,
  0x81a0e1000310801e0806ac9015164807c0801139001c8c801a04f8b800725714b4001e0d6298002e345bf40024080042519aab4808c0800bc390211c80481c600c000a07eac8009c9b5cb0003c0354d80014080c3830087d082940809b170074c880060800fb3150c148262b5b6d8010a080007114dd0481480806947000e04801a08087bb001ba0802e0fa1f4001208007ed011460801e080011b099ec4800203296000480be2700048041240000613f04c0030081423d00089c8034179b5c00c80801039272d4c8018178184010216466801180814a6d0027788062080014b13180c80280800dc7055794808acdca700006080058f02f0c480080d7e6400583a4f1c000c08023ef00153c80380396c4000c080267b0010f4808e0803c850004f88354081289b0017a081e008007bb023b208108d27590001a071b04000608005930048d08016,
  0x80cfd10006ac80340999b40068188e940100080032900528c801aaaba18000a08003df0bb56c801208b2837000090800208020e700312480a0b7b754001e070cb000681083e0010e18979c02c2080074f298b008048045c30000805d52000221665b4001a771c0800520c375c00d208045f700612081a60809f7700188c8010080031319959c825a080366b07b68082400801db3115900802e97d184001e8d8aa800240800dfd146d608098080095f001df0803a73d3f40090052fd40012080005908000c54db789006608044bf03f2ac802c02770c002208011d10140d080020806493000e548060080010d01183c8084cd8d34003a2101b000c00801cf9059f70809e9ffbb4008a083b077000040807ebfba3c001c080bb27003e4c81e8080ff2f00017c80480668440052089dd7b00001882e80800a930214688216080016f05223c80e4165d14004a,
  0x80ffd90000ec80120870a6500017080b203690c03d408008dd0049fc801c2defdc0002080009d020e18803a0803ffd007c2c800e039f98001208005fb02d244809a046da0000e08093d7000eb481a4071374014a0800c5f0017d8802808059030002888036034a7c0030b1dcbc000c08d6111000054800ca9b09c003cac2b340026086ceed0001d8801e3042040042085b271000088803c031ee0007008000971818c080489eb6b0008c0800277024a8880d003103800120803df3054da48078080010d012d74801a080d42f00017080040b83380002080763f00026c80541026bc023a0800dc900578881080d650801ea5a2c34026c0805f350140cc8042bc091800c40800133080021d02184100f008002653e3be0803602040c00560810ab700246880220863c7f00015c80184b0eac003608e78cb00001880126225b4000e08071c900d1f8806c1dcb70001e,
  0x80092b02db40804e081a8c3000a5c800208052930004608048081cf690002b08048217180000a080411504d94c8036080279d017100803e0800af3020c9c8018dd4aac009004c51c000a080028d039420819a11c83407ae6f44d00018080191b001aa0802a0801223064c44802608006f7051940803408002ab08005570082c9002c08019b103410080180804ded00e9b080c00805567006d1080180801849199be080c4d69908003c02f760000c08d56f50000188008082708002808028bb01e438800e2a187400a03549e4000803526c00160c65d00014080015b0355d880240406a000700330c0026a083824b00012c8014089d2410000dc80d00800c610949d480960800647b18aa884bc080000d46578080360801a6900144c801a0800cc7009e208016a505ac00145f813c001e08002952a7db080c408611bf0000488056080010701bc6480180aadec00064bade0007e030c8c0018,
  0x80f0bf000218805e08000c701448480c60802d71001fe0808c08002f5203d988004a4f280004472be78009408005ad00c030800c9cce8800240800f4f0174f0801a080015b036c14810e080e4cd0007a081da080578900137c820e080101f127a10824208031ed00511481ae08003df005df080300813d1d00177080440804133001268801001eaf8005a09beafd00000c801e02359800560815869000604803c3d2fac000a08002dd09f24080484f72b00032080064d2962cc814208f310300001880120999540020082124d000074801c84d23c0026095920007c58c0680036081b5bd000dbc805608004e101ac30831042813003020893e401cc45fbac00240964a400060800239ae09c0805cb0eda8004e1e4de400b808018710095f48006028230003008043a9024e708006080ae2b00204c80440809b1d0103b48082151098007808000350b497880c813e5c8001c,
  0x7e27c00681da3340016080063d01c8908078028aa0003008013d503be8082900803ee7002ea081f2259cc404e40ee46400aa08006bb1640608042085695300008c804807fcb40012a2aa0800220800b03213f6c8014041b24001002fcc4006224f4880034385950004e8eb8ac001e0ab318002008017f3003728801c0f6120000c080230b0109c8800ccfe79000060801525261b94803e45459800ac080268f00e850805a01aba4006c08003b973ef9c807ad82630010c07d4d8069274bd240070081970f0007ec800804262c000a08087590155d0805c1d66f8001e238384003a03dfc800140361c00010257ee00014080d58b000bd8800608089d1000c6480ba06c598000418acb00078080005308001f32c3a01001e083784f00005480427056c0008c080760f001658801601b7d4010a,
  0x8775c003e4dfeb803f00b0e8801a808250630004f8821202324c002a08004c70a3ae08022093f24001815a68c001ad6308800420801e8f0065148018081576d0016848016080067f0144d88030043ed80098363e1800a00800115080019113b4390020080139f0024f880300805c7d000898805805f74800ba5b3f8c008006281c00164f327800544b2d9000060890c4001208000f1417180803c080062f0028f88026080064708008690036ed0004030294009c3bf9ac008c09784170000148142080189b000ea0815630621c029c03886c01960a9b9000140ba9680006084df2f0000f4803c0800527013624808208009890991e080240835ae9000348808a23fa9c01440800a670227948030080483d03f3cc8030080024b00b94c80140801381013bbc802449268c0006265700000a0b4fb40014097633300001480361b73180046,
  0x800599036294800c5516ac001a080005907c808800a63969c000c082c3c9000084806208911690000c8801e0d802c0012080d6430004e881920801a2100251c807002e0d4000608030b9047b98800e02c8fc000c0800e6b00757c8010080026901604480d40802861001ef4807608001dfbc55c0805004f6a0014e08008f50053048014080188f058544803c0802717008c5c807eadca28003c0bae50000c08016f7003b98800c08afad100004080240800d6927b7088166080151f004adc80903e6ae400020808a5f000808808835f2c8023c01ed00001c080028d6ced788062b13dc4000c10b1fc00c60800509a118e0811e08102bf002c7c810408003770095b480240800f4d013574806608002c50cac5880661d8a140064081758d000114802c0ec24c01920852d170001188154034710003008011ef045930803c0802ea5018e588006104994000808063c100e7c480060805e2b0294b08046,
  0x80326f0016e0802a0800fa10d884c80302a8fac0036359dc0000c080011500d158804208000e9014c9482d2080e90f000100826a3668d4000c08007511ca1948006c465880004c14400001208008c301278c802608009f7004bb0800608006ad00264480042af63c00ba080863f000888803c06f21000724d50a40090c4fc14008c1534dc00160685f800180821db70000a880541c5630006c08001b708004c10250f90012274224000c08003c70080ac8036a5795000380800a9700a780801c046a8800487b4788002a0800a93011d0c801e0f3588001ad6b38c00101185cc000608008e13045a8809059ad68005408001d3642000800608016130217bc813e080013d0199c8824608069490002dc829a08060cd00ade881ce080adff0043ec80388dfe74000c0803c97000424804e488df8005a0801f67000b1480060b63d8006c08117f70020608046,
  0x8001eb0798d880180800aa9004d8880f00d57080078080159112eef8808a08006c5002d6c80080800d4f082fb4813e08018df000ff8802e080d2bf00162c802408002a10102fc80320800043100270810e099b2400583cd08c000608035990165488032080061f002894802e080a0390017e880448f117001361a94b40524080c7cf009284804e1d71a000de080a02100acfc802408645c00a210a728000608114dd000afc8022080215f04f428828a080125f00d57480660805c47001288802479522000280800089032cd0800208000ef07b3ec801c08000bf059b8c800c09aed8700000c803008006d302a0e48002080013908008e900d2f9001608b1a79000054801e0454b0001e0eb554008a08003f53679208048080027702b9b0801802442000543b5638001e0822e9100122480420802e2d002a1880029afd6c03fc081187f00161c808208041e7039af88026d392a40010051aec00120800c4102a9488024,
  0x8005d1002c94808ac3b76001fa025054007c021dbc00260800083026228807608024f70424ec811c2b4b9c01a208000b5067980803e12386c00704894ec0014084a9510002b4802e0801525003a208062080536300a1e4802208012290b0e38800208008695b3f54803a080083f0060608038080027709701080d608000c70eaa5c807e17902804ecb0f1f0003e0209a400040a24ec003608000bf08005ad02a54100500800949a9fbe0803cb3c858002a080006d144ac4c0120800907003f5080e20800c95049d4c8014038c54001e0e7e3800c6027e5400345f4cfc02e419dc6c00180801c13010b64800c145c9400460bbf08002a08077350006b4808a080061f350430802a08050c900054c815e039e8001e6080014bddcca4807e5fe04800d03e62980008214aa8000a080051500a8fc80260c6f38011a0c0634001e080050901d76880a0,
  0x80032b0055bc8008080078d43e694800aa7e248000c0814c65000c60809208005d125b9dc804c0801ae3000c5480260489280060a512b800061da19c0010080050907dfdc80804e6134002408037c9001e4c803607ea28000c080009701b26080b2c532740164087db3300010c800409ba98500000c80c20800fb3034a68864604d78401881134740030080033d00b564804008012bf1bda0480120809161000348801208080e100020480146710bc0022080a2b30002288002080023b0357c4804c08004eb00335480f80802b27007d84803408007c301aff4804e0feb0800485d36a8001e0805471002f94805a548418002008fc68006a08006a1099ce4800c080958f001a0480027385f800605a8428002408c6b000180831ec10007c08070432060006e0c5b840052082ee7900006080800f47e000c008000532a2e60834e08012310026bc8042080285d0082408046,
  0x800be9084738802a2cc4e4000891a104001803b62c01aa0800101080030505b8b100a2080030101eefc80c40804159001314803c41577c0006be3bc0004408bc515000068806c0800b652bcd20840e77a28400e8195ce400207716340064080048174363480a23656e80026080232f001f0c804608000b32226f0805c083d8ef0002d880300204c80016080007f0c5acc8006080041b00bb80808a0800a85222a74800608aae000960800c311c953c80260728c80024125ea0000a0523ec00b6084661b0000a0805e08013810035f4825e0803e33045678805a080110b025ddc80081316d4002e637a28003201d054005a03e4b002fe02f9f403d2080010f00ea90c068081bfa7000200802e0800e3b001404801808085ff0008c48008080227501679c800c30e84c000c02c62c006408008ef0067a4801a08002ab0a1428800c082cf8700022080240802921001588805e,
  0x8b6b0d00002c8016bf89e0000e080079d0b6b54809a3c273000a2080230b00249c80f8081637500016c815a08069c1000b588110080082700ec1881ae0809f8f000c6c800cb6903400e6080464500d5688034b17b6002c008ec1070000208090080082100718080160b1744003033cd5c0020080fef5005c5c80102c86d40012021e7000480801d6904c860800e8d8d040036037928003c5cf360006a08103f90009848072080c3e9003258814a88a22c000208ad4dd00005080d608c844002c1444b4001808335ab000134801208006f70029188130080031d06b6b8839e0807ea70001f4812422ec6c01aa080038f03900080180800b9b0ff030804e080006103a7dc80320802e5b00f370805a0800a7f0fe614808440644400160825f8100037880060804be90056048002ae4df800420801ec10201f4804205a5b001000c05d000d244cf6400263cf2e00034,
  0x80067902d8108030114e1000a80800d4f4dd000801e099624008007406c00520745e0000c080463d029688805008024dd0021b88088103b180002080018d8e6fac801c084b6410003e480e608011810074b0824601a7340016d4be78004808956e30000a880620801fd30042d4801c0fae9c002a1e3f180096182a6c003205a218006007fac80522080130700119c80ac92460c008c4c4624006a01e1e0000e08005cb009cc4803a0804d9b004050802a0802221001e84803808003c703f6748030189d84002e08004c7005d9080a8031080000887929001420800e090017c4803022c89c00020800a8b1260988094080147501f4a0812008006bb21cea080de08001b100a9ec80c20800a810041e0822c080017b24f108803c4537b0005408ec8af00004880540b484000201aba8000365514f4004e0a1cd97000008807008024670194288026,
  0x80a729002974805e080078d0266b8805608294c700010c80361ad020002e083083f0000548006069e8800200801d4102327880700dd6e8056408030a9022a7082c60800dfd002fcc8054c7ebbc005279e258000c0822d770003608042080095509e0c480c0080038f029694800e19900000b408004fd0bc07880306697880006080010701c84c8040375714001408009c700ac04801259eca00034598f98007808035510086e88006080119b003e648074349774001894904c002e0803c0d001368804208026ad001644800c0d9e24009e0f07d0019808021fb000b80803c0811ba5001f588174091be000c609dd44000c08010c10392ec805408073e70009bc80101ee13c00c20920b0002e08b958b00003c808a0219c0012208a520b0000ac82f40580cc00044aa3cc00860800397006e80804679ebac00060801159009a68807e4f26cc001e,
  0x800c6d004d6c803609a3600006db2b6c003a79686001e20817aa3000334805a081a05f0002a8802a022a2c007805c53400342142840012080576100a3088038b138d8000a0800ce500ca7480180801843080b8c807e08010c90122e880020801df500ca1c835e0d8ac802c6080012501580c806c0800b8d3e7d94802822068c003c080003b0c9144800e08006f7873620801e023d640112b0640001aa08002f91451dc804208036e900cdc8808417b320003808041cb01a150808408aae800300803a310081588036080d513000b0c80581011fc003001ccec00a20800dc702a8288260082b80b00017880a2370e4c013609d87801762772640010080010701476c800e078790007c212fb80002080922100d0fc802a0435a0006a0252cc000c6fbd3c005c03c31c001e0801345000ec08058080094f00eb5080d409e130f000008811a,
  0x28812c00300f75e4003204eea802c40805f47000430811a080f637001d748018087044100007c810c99996c00421979d0000c080008917f3b8805c071ba0013ea45024037e13f1d8008a08017ff0011b4808208006c52da770801208053ab008cdc800c08004a300e304800c0ac6ec004e0802665000720803e13b314000408e2019000024803c617364003c08afe1d0000548042080047f010128803008046d5007278804836e658002c080667d0005e0804c080478300f948806e06328c021a08001df007758807e0800851012b34803808001f70232fc803a1753c8003202cbe40016080107901e6d880140bc4e0001277b9fc0028080076d00915c80625b1c3800a008049b50007f881344fb940002e080834d013ee480f651b32803424db4340044341e6400e4080026b37eca4800c0800e1d07befc80d00803be3036ccc803e43cdb00012,
  0x80c07f0028a082ee086ac8d000064802a08000ef011290804ccb0538000e035d34000a0852f25000378801208008bd04275c803608003050133c88114d85a9001040800641023fc880480ad4e6500000880309cadd8002a7c651c008e080080f3fbc588012d37f64003e0f6b980004031b6001080b3250000204d1a4008802d5dc0054082fdc100060c803c0269dc00ba080cb050053e880680801fbb027aa880640801d8909e190803c0800b03007c68802623c2e4007e08097eb001c108220080055d0070508050024d90035e9e3a0c02c004f414000c0880ad7000064803c74c41c003607247800240822291000190804610a70c006e02f78800340817d2b00036080080545b0002808019a309d440803008020e301d3a08018080009d0418b08002c3c9ec006a081f4ad00007880c00815e3b0001c8803005a1680068080150b0915b88076,
  0x8039cd000520809c08013bb0292a880a03bcb9800540303000098065b90001cda0dd8006203d41402c4082c06b00005c80b40f76dc00ba8bd75000ba0808eff0001cc8022223428001e08029a7001a64803808006d300b0cc807c06d9ec006c08b608100009c808a17e2d800321c13e4037e0800377419848801c08018070050d0801e0802a1d00806480062593c80056081a70500230c804c0700bc00320800c91038860801c09803cd000018800c08039a10011d0805a080012512d89c80ae08003971ad0c0824801a930002a08019310200e48016080001f0ae570802408034ff021588803e080010712049480360cd7000022080094d38bee4805438727c002ab3afc000066d1154001e080179f1b73f880366c569400088758f4014208894f100013881d606169c01c2080b61b000298800a080010f0cf564801a0806fb5002300803408095b10002b880bc,
  0x80015b2712b880e408000611810008030082140f000260800a91f7ac001a4d4cc800040800a3d1dcd3080ae025f2c00320806a690181d0801c08044a5009948800e10583c001e080047f0ed700827c0804f3f000de882280801369009d2880dc0a020000120d88c4002a54b4a800440834a89000500803a0800745030b348204ccaf2c003c0d9f14020c08124ab00136480d601f728000c035910008008110b1000fd0808a0800aa94891e4802a080058f00a288800a0800ceb00309c80f20801da50058d0803c08019ed154a0880240800f53038810801c08140db0005b8800e08004cf69234480e808010930081e48170080cb6300025c81de1473f000e69d4734006c3d32c400520806bef016e1880e40801f4b125dc083a4062e58003409e9700096080ac5b001d048012080006d7d514080780801a11019d70806608004431718c480020802fb300d7808018080004f04fe10800ac635c4000e,
  0x39c28019c0800d3f037830803c080096b003168801a080098f0095ec802230a1a000680a34caf00001081740a1e28048c081381d00011080280800bc3053d008014080247904f3b880cc080a4c50004c08040080007f08000d37e024100a8080026b022650803008018eb01e7b0801e2a30cc00480802f05016a94801e538d88002c2191f0000616b2b40076080c9790007688042092904003008002e70060e4801a08007273184a0808ec51f8400081de754001608003c7007788800c08008db00b790802a08885c1000024805413215c002c09ac9c00160801d751501508060032af0004808002e303e2e0808016ca6000b20834b5500017481080486cc02be09873002061a792c003a080007f080016f21a89100440b7418007c159d5000d8080221b0006c08036a54b54002045c4fc00a808029d5009734808a0271f0001e17f85400ae06d97800a8,
  0x818dc90000a4808e0802051011220839c030498001444050005be0800c6d02710480709d308c0012080102132f580801a080035502e4cc801c41e92c0012080d9d3001ef080020800a7f251e34806a08083350001f88054080013d012c908002050c24002408004cf018ed480120800125032c00809c06386800100801f9d00bfb880180817275000b2880180801acf032ec8803c7c7790002c0581080012082d4c700062c806cb7bec4000a080050b002d1880240828115000060800e080ec0b00041c8016864318002c4f8880001e086397300010c819801f22c014810b4a4037409649ab00001c80a8080364d01647480e20800b15038fe880c098d348005c0800da34bf0b080be0b71d4008cd4be4c003a08011a7002f58803608000252f0154801208483c50002b8802a0800aa9040ecc800e08000a7080023b06f5c9000a080052f009d2c801408009230026cc807e060250005a081b05900041c808a,
  0x800e1701ad74809008022e50051bc801808be2af000044801025f0d4002c08034a502b5dc809a08003b9028fe080480800aab6ec3108060085e4530000f0803c080205f01d628804410c7b00036b41ef4003c03a81c000c080691700079c806408d00c000e3e0410001808015250208c08256080397900fbf48158519ea401020800047046360804c938ef800ce08001c908002cf058cad02f40800ac13e419480f005d41c001608021d700109880840805803025b30805620c984003611f1280064047070006208006fd020e84800c0b8cc400c408006f10b0ff480020803c650289588028438318004e080f865000f3c8008083cc1d00004480102456f40006080028100d5c08048100000b772fb0c0124f994400020a1f0a10000088052080193109e274801e08004fd0d7568801808001cd012978801e115c140006a7115000180801069001b00803608004b102190c805a08012d110afa08032,
  0x3fa830044c4a3d08000c0800017af79e080280809d9f0002d0804408010a5001378800a080266f00b9048002026ed004bc02ef78006a05367c001a1848d00012064ebc00160800065026820803209a5ac002801f9bc0036080299b0c29408018081e5b1000570802601d1dc00f40a98240044085fe6700018480307c660400040811cb900122480060830a5d0001e0801e0800959cfc6b4806ed759d8005a080008305367481d43ef984004c02a72c009601de08000612690c0048080cf6500033c8012381cd800185bc698006008116fb000ac8808a0611940104080795d0006dc811e08005ab005e2081be70ee8c001804c77400240c0904003406b1240014545c14011e08ba2a1000060814659fe3c00040802b1309a104802a5368080030080586d0004c8821608fef8100005481ce2fcc70001a,
  0x80010700dc80802ab7e12400ea080a8a9009138816208015c1001a94810a0b0f8003f433259800de080033b00659480ce0c4240002e05b3140038267424007c51f69c001e09f54000262bce7c001e08003fd26483880120801a93002bfc802a0806f2f000940800618569c002208e4d0000208016130182bc801c323b2c010a08008290045e08136065304000e029a98000a08072110169bc802608158050001b880ac080c6a9000360808008009eb0083e08070b36880000c0845db1000048801e08004e111d1d480260da96000649a1f580012080ca9300012c8210080439300a2548372033090002c1e50a8003a2770440012636f00000e0bb31c003c0808c390007c4801e08007cd0167908010080139d000e108044080cef5000278800c08a7f0001e01e94c001e13f0d8000c1927a00034a14e580054,
  0x2aeec8008c3d3d80003c083bbf100011880040800097b9940080aa05a8cc00300806cc700e4c4802480a2740016131c58003c6d84e000180809463004d7080c60843c09000114800c0802303001944804405a3bc00c408001071927a4c0fc20385c01380809a1b001b84804e081012d0008e8805c02eac0001c6f7db800080801a3f024968805a027874006083653c0082021f0001be24511c008411af8c035a08009350890f880e4080ddfb00580080180805df10211d0803008005bf5962d0800c50fba8001643a0640006080b1110005a0800c08029e9000a38809c521190000e08029a700e8b480e2091c39300003080b610023400540573d400240c1f84005ab6c560007c0347b80014495bc000b23396e4000602fcd0000c0ad2c8000296a68400a202141001480803235090d2080f0,
  0x80e311001018808a080018d08001eb0233e5000c11c68c001c02a05400180c44f40020179c2c005e0a195801b21d212c021c0299e4030a0800269008778804a08002090b8f848024083537d000064801e08004ff04ba00800409cea630000188078a82ec800180803835007a88806608019a9003f0c80480304d4021212411800660800e2f7a465c803a11ac18001e0683c40002071678001c05aea0002617780c0058088adc002a08003b9008d908062094184001804238c008a5771c8006c08003cb00cdd0840c17d588015e491e9c005e08000c70800347021d210024080003508000490cf1690026c406fc006608226df000380803647858c00647f2edc000c303b94008a0803b59034920802a05373c004a08006d90a5328800a11c91c0068032bb40078080531500565c8034080e25700038480cc0812aff00063c81e6,
  0x1ee14002e08009ad2403a8800e2cc584003a0804219003408806e0ca72400d2b9df9800b20800287019f2c802a08001250ac170812203302c019c080775f001bfc80de1666c8004a080101f001714801e0800b650ecaf88048bf0e7800300802e33031c5884a871f1d8007808000c10a2918800c080048b5c280080562e0bdc00040f177c00aa08014450012c880060800089052dcc8006293c6000180803d7b0141d080161bbe44007a5d50b0002e08f004000c13ba8c006202dab804125d9abc000c0800a570077ac80da49cf28005809b29800180800223037f98800208069df00829c803a2a35d000b60802467000f348028042e4c003015a1040062081b9190007d0801649d6dc001e080507700391880e608000c5080015d13eb6d0066350f3000420800b3f0070e4802208034a5059598809c23a87000f008000ad01bf30817c,
  0x30f98000408008db0381c08068080908b000970801608532c0186033d38008a0803a1502595c80488238cc003c862fa400440801c4f00affc8060080017b08001d30373cd0022080c4eb002a90804808000fb0800293028501042682c37402c60ffb48001e0bc84a900000480160802531005340800608067030003fc802c0801d6903149c8006080025903e710803c0821deb0005788018034cb8003c080366104a7508030080a4ff000710802a01a90c008801dc7c00020806b0500d73880280806f79000288802608036050057bc80724a73e8009a0800b6f20712c80060802947006258804211691c00540356f400ce0989e00190c678c001bc08080f50051d88360080044f0186a880a208020a1127b5480144d482400cc0acbf401127709a0002a05b5cc00840800bf55f1624802014587c00120805ced002ae0802808271000020800a6703c22c80640800d811051d48008,
  0x346e80012047dbc00a654e71800a408628df00022080060800223006f8c80ee08066cd0002e88060080033b051fa880e008002090c8c18806008001c1245b28c03c21e3c0005e07ead4003c0b123402b41d1d6c03b2070bc000540803a6d0064f8808c091b80004e1c83d400123a2dc00034647a48000c0800a750143408042080018d1a3ed480146b222c0064594e1c009e0c9a70000a0c3aa4002a080a76f002aa8804a0562dc0010082694d00012c803e48fdb800f008592f100003881ea080039714dd8c825a080031d08004930080310012080648d00796480282dbb14001a258b38003c1d72b000d208001b10090ac829a080763f0180e881440800c73233db08046080020bb948c4801826cd9c00140d9b4c0082080b179004b48802a89a8ac004a9f2b4000160802983001e3c803e080dccf005108803a080010f08001c904ade5006e,
  0x54f64013c080145928ea448144029034007a070f5801360830a0d00012c845e7b9d7000e80805383013ec080ea7d48ac00a40b4184003608009fd1ea5e8800c08000a701d1208006338e8400700800fd300857480081fe514000405c13c00080800f5b00179c800a080019100d0c8803c0800d0107470080c82f5c70002a0636a40006080023b00aeb0800c0801ad700ce388006080d1810003a48034664b6c001208ac721000060803e0812e41002ddc81f2080010d049a00816e02243c0036086ac6d0001d8825e08000d3561ed4805e080009d1056c080182c8a10002608257230000648034071ff4006e080027700928083f0168820000ad5e2740098080042500a8dc8028081c26d000114803c3036cc0030080064717eddc805a051180000c08098a700d24880240800059070f2080781230f0006001c5900012ad373c005a08125cb0001988080,
  0x5cd20001c08001d305605880bc0f0730008201e474004a08003fd007628808aa9ec9400fa08011f501ddf082241856780072083ef810000bc8028722e4400360806c1901273880421eed3c005408196750003cc81a6cc4cf001ae080af2b003b4c805c15ffc4005a08109930000e88012020c74001c080069d006d44800608000c50800281018001005008032ad0005e08028d48c50004a04fce40034664d4c000201db70021c0801a89034b688262080148d0162cc81b8080565d009424816e080358100347880040800b7ba59cc0802a66891c004e030bd00006088ccbd0000248060080055d41d81c801804f4c400f608028f7027198808c0805d55004ff0814e08025010153fc800c08002a5006dec802608040db035f90800a0a164c001a058808000a080003d08007db065155002c080074508b1cc800c0852a1d00008c80040874d7d0000848042080001308000b57378c900201018b80006,
  0x2e97b4007812a14400120bb160007608790870000b4810e9643f800e01f63180226080023b1771bc809208008dd1eea88806c01fc30007e3124840054083c3470006648004107d24015008001390104ac800e081f80d001028809408000c11c818080e60dbd1c000a080005953e9e0822a4fafe4001208002bd08005170094190046080434f04ca34801e0873921000060802408141d9001f08800e0800095044564806408004070112d48014081c853000394806a0800d4f0023e8800608000c501ed74800e0bff30005a080046300c44c80f402211c0296083fbb30001d8802208006f73f219c802008004ff75685480d607ef4802a60f3c240030080153d000a8c805c085d0ef0000ac804810e964002e0291a800a8080019909ff188078080267b002ce8800e08008f997c9b480780889363000094802408006fdae3b7480100800ed14ca73c80da0386e00030670700001809f85690000108078,
  0x8000b302a46881162c933c002a29925800be37a1540014565c340018081cb19001814800a08011c3002790801aaff58c001e08002bd0071208082211614009e0800f53220c608006890aa400e208044d700b8b0803e0801afb000cc480a208006fd0033d08010080058167e990819a080cdd3000dfc83240249940088d14b4c000208586990000e0804608e23c005008053f3001544803439e0640026501c80000c08002ef008ed88022080188f0023ac80840801ee308ae948108438c24004e080187f0e859080080802573000aa08040d14ea0001208023dd00293480b60beb5000d8080483d00226081bc08048b9002df88166293f94004e0800065398640801e08349c90006cc803c0801c4f034ddc804e52e870012c6324d8003608010b151006c8128133444006a0800985847278802c0261d00004080413b020d1880120800d1300648c8002080974900ce008066,
  0x8cd5d000381efd40007e063e5c009a080993b007050800601a16c0030062eec00ba0819e2f00111080fe567fec00720801e6d089e1080ee080064100549c813a0800191524f8084060800425003c548026080008308000a709d3d9000c164fb0001e04da6400b8080094f0342cc804875e25c012242b1700030080007f08000c71c955100be08028db0008dc80c207c69000060c343c00280804bdd00066c800c0800e9504fac4800c0eb0d4004413c8ec00820800101042a68802c0800cb5004340802808005990558f0802c36c728001e01de9c0010c5561400060800337020490803c2c1d98005008000c508004d50476a900f408007f7006390808088c4f0011408021c10100a881e408056f3000cc082b8081a0a1000090801a18490400fa08014b1012918815c08125090001508012081a2810006cc803e080b5df001fd080100801319007d70803808004a9036640809c08002591ddc388028,
  0x8944f800aa9d9514005a616c4000580805eb70013b0801818ac20004a080235900190c80280807e7d01710c80060802e7f005f10805a2d161400120800cc70187c880800fedf8022008028970af6c880e0092d28005e0411e4007a02963802b81c707800d208005f329b79c804e01a34800ba5132d401c208002a1008440800408000bf0645a88036080060701ec54800618fb40001e025c44000c080179500f21c800204656800c6cffa1c0046022dd0001e11ced400624b77500034b0a3d8001e080051700da348026080017b0211a080045c9868005a081ea450004bc81f4c5cbf40082a94268009e13289c028c2a38640104687134001c080b609000294800807a0cc008402b69c0028085910100012c80300bd42c000208028d9004a38802808003b97a9ec8805008008e16613b8801c,
  0x8002d70d5244800a759df800785ae0b800980807079011f0880b808010b10eabb880600c145803681199a804cc08002830d98f08048069fc0003c0804b85001b4880260801d75001784800a088e86100007880022826dc000603dc7800220800067662cac8056031f2800241b736000040854d79000318803c0801997058c2080060888b400260802fd100b9d88088085770d0001388056081731700028480900804e5f02971c811a08ee680154080042d210cf080a8024fc0006808355370000b0802a2a82ac006c07967c00160826ccf0005b8801802b218001e095505300000c8072153d38002a4dce4400082ba9cc003a13c590002c105ff8011408001af08002cf043f31027402a708001a08514400a80800d2b03c3f4831208e660020a0800551052db4808208000650800097504859005a080098f00864c8044081a0cf001774800443f8cc001e,
  0x8001a30a443c801a751c70000a08da99b0000548054084ae5d000054800225f49000660585640190083e813000444806e27a8b800e4080078b194ba081540800107019ed880cc273de0003621a1dc04c408019ed0ec95c80420220b8000408010af365b20800e03a2740028aad32400d41843840006080006d058c008022184fa4003008002c500ffe480de080092321f720802411bcc80014090290003408024cb007ae8800805cdc800040313b0005a0802d4902dfcc80080803229004d148012475658005a0801093008c3c80a86f9a1c01baaf1c700152080822500022480100a8a29d00000c806e0800dff0641f0802449e50803100801421001668804e0aaff4011a032328006888082800060800de7002084801808006d919487c802a0800e6b01cc78801eb5d89400700800cf1004c148020081156300038c804208019a3002698804e,
  0x2cfa9800ba081cdcb001634800408004cf008d9c80420800bb94e7098800e080071300b7a4807e08003b30abbf0805401df480066197e5400d0092e2c003c0f2e8c00a49564f400c022277c00a87e39ec001c081365b0024cc803c3c82140012080317f0012a880681a9068033c080008b3c1450800408006174c69f88260080522700cd888006a4438c003606b1b0000a2d7824003e0800bcf85a8c0808a080059f0035b4827c9b5624000a0800529026b20801a0809355002c148004376b84000c089724003c080004728bedc800c08130af00023480240380940078c62ea400184d469c016a05a580031602787c0008021844001c080052f710e44802a080007f08001af0a7b69000608050fb000684806e4f0550000a080011b0a16048006218010003208024850009148022080088300cfd8805c0806b75000f50803cd13a58003a,
  0x80450500043c8010256194000202a8c800e40828ba700092080184769b000160800355006954801a1aea50004808001bb193280801c1a43480020025e88000a080ec69001014803e08004930214d8804c0802bf30032a080c60633cc011492de4c002c0f37f4002208003df006e7080083f1d800198031d90046684495c004204380001f894095000c8080028d080044f00d2810006080018508004550165bd0012d8f050003c0540b80004080007108005950260110002602e040010c2e50c003c69ec7c000e08001d307efe88006080032b00ca1c80300800b2300a55c8082080025f08002bd007f39005a080026b7660bc810e080485b009eb880660800b7b2e3614808c0853a19000104809408001d30151a4805408034a5000d74847c7fc98401d47952ec005208002871933e080480800083144f30800608d8a5b0000848002145640000c28c168003a08007c901953c8026,
  0xa128730000148040bb51bc0006080033d0774c080aa57097c00660332600078880070001e1068f4001608001cd0e07a8801e0805441024894801e079110000e0802089046024804cbc73b4000808044530327dc8034080005908000df29c54501860800827008ec88008020848004225541c0052057c60001e0800269024f54805c0fb9d400460800ad9015de08020080605301a320812641308c009c0800e6b01d294809a08006f7005718804203c51c005a0800eb101c17080e61df37400ea080356f0006d0828c091cf80002080009d0844fc801e0812365001058803a080010104aed4803c03ed3c00a20808885001b18808ccd80b0001e08000ad016a0c8096100988004213b0d400a602e3f800d8080002b080040911f239023a081315d00056480ae0804393017b088018038508000235fb9c001e94ee18000c0eff500082080074f0136748050,
  0xdd884002ab876a8002808044650368588020aa7e78001e0bcf2400be14f8e000140802441001858808808015670122b88020091e583000028801e08000c10d988c808208c89801b81af60804720806be10008f4804208021dd0097b0801aac0864001c56ee6c006608000c10a8a9880320807877000244805a0800ab52074c0814a9e45e401120821eb9000408813408075bb0007a08058080064d6a86f0800808005bf1614208028080543b004e3080025aa3fc002a7c1338000c080c8ef0002e0808804c59001260803463002cdc804a08003710475308010080095f07dd30800808068ed002200803a0263f400720804c570220c880360a6ca4000e1a6920000c4aed0800f008006415a18c8801e67138400180803661022d3c80f074ec5404f608603e3000030821c030198000e0801a8715df648006199c10001003beb000747107c8001e,
  0x804c2d0011e4803c08054f700616c80220612300042490f5c008006ac54001808013870ee43c8016134cd00030080364d02d510800808051b902bfc0805a0800269060b4480044c4e440012080612d00b6a0806c2776f800301dd888005a080010701305c803203aaf0000a08005ad0088ec8072080083300349880242ac2d0002c0c8d38004259952400100807efb0098048038080072700a99c808a080154100383080180816ba90009e08034087191500004880242e9230005405eea800b008051a3005c0880221fca94005adacf1005640383280144080116300bbe080320e7d540016080009508000e304623100660808233000e94803808009f5058e7480f60800aa907c01880243e81e000120891f2b00011c8040887d3c00262827100036206924001c0800a8b0582fc80aa8bd948001c08000110800049555001001808025810b6c70802c0807907007898801e,
  0x800925002468802835e0f8002c3051800060080352d0017c0800a0fcc2400360804e4f0144c080300800e1d0deba080380802c410015508016027ccc003c08002a55600f48018082d040024080266500a2e4802a09b1000044453b9800162ad86c00240800be101f83c80b608012b90a4b28801672eff40012188148003e17235400ba08003737dd4e884e404c9500012023afc002a0801e0100b92880080809b77004138800c0803b2100415080660803a1301d48c80be1c23a8005008095bd01026880460800239718d7c810e080e39f0002a080664bff0c001a43bf200078080040f011990808e08002a10800481006d8d00440803095001e64802a05dde8003c5000002d765cac01c0800ed500a75880ea0801ebb00126c803209c050001808015172457e0808809239b500003080242cc298004408009eb009f8086b4486b7801b6439384001027fc3c0020,
  0x406f4001c080114719571480c6080611b011b988014081209500014080720802861006b54805e08001fd0bb920807403ff3800040c5af001a608014bd0a182481124e5dc00024052a580002102904003a0806e95017e80802c08000e30add9880180b0bd8001e2503840054054944000c080b32d0029ec80ba080438b02f73880cc641b70039c40836800ea08007cd00504480120238c0001c01bc48007e087354000608006d9030480800c7240f8001e08006fd00aecc801a053b280006089b795000034804e08000ef08001a501033100960806d400761d80f8005a01a694003069c564007214ae4003fe08418cd0000bc822e081834100086880a00803367003b28803c080006708001eb031f51003008002dd02319080320801efd0031c480642000011189b4c8080080062b623d0481aa082fbd500013080220a8005700000c80b40800599006024802a080011b2efd108014,
  0x8038330047c480a8080028306b1fc801e43fad0008a608afc000208025930aa07880220822d110004a480080806d73000664819601ec780296080684500035c826a37748800a0080143b004de880540b9670000608085f900a4f48020087b4c700008c80120823b15000d4080600806e17000b00800a12909c0054517b6c00ae080007f080011b02c119002ab632d4006edc7308001c024480001e30d794000c08565af000324806c17c964017008001c10baf0480a2030a90006a01c5e4005aba00a8000e034a54001608005db00ace0803008000c7080037706b40100060451a4000c0800115a19ba48012085eff70002b8803659c13c00986d3504004213e81801de08088d3000894801402b0cc00100800cc7075d5c8024080045d44bbb4802a080025700f8b8804247eddc02e83cd3bc01a4084462700051c80242e1b8c003882763c003c,
  0x58840002a080625f018afc8028729b7c002408108df0005048042048e700024080004921220880de0c6c0c002a0800503003498802c08015b5004360802e0d72a403ba15bf100498080a4ef0016208014db3b7800580800c0b00b508806208012af0021ac801e080e995000938807208522d100037c805a080aef50004f08012080364f00057480880800f2500489c801457fe14000a08003ad069540801810000c1408510805008058ab003230802e139e3c000606b898001e080093500233480f808017e9006d7c8006080025907c250805a08a469300004c809a08004bd003378815c080023300cf30806610ccbc01ec0806b9500588c80b0b78324002205c7a8002601fb7400d20801145002578822608006d900417c80480806c59002fc480140800b1104ad34806a08002814edfe0815208001157ecd0c8034080d0cd004e0c80d40601cc00dc0800fd9001a9480020800dcd008e908036080bdbb00016c8004,
  0x817807001144803c08007d30cd7e480120800f310752088034d4e680004e083e3390001d48446080d51f00027882dc486320002e31bce4001e0800139283818806c08002b3036db080020801147361654803a0800595092208800e0296840088ac701c000c0802add0abc8480080783ec000c05af14000408014e3008b4480120807b5f00066080080800a630126108040084c1ff00021080620800fe9006b0c817208007cd00a068801a0be87c006038135c00d80aaadc0046450b28003001a5c800d80a6b78001802e638000c0800b8d006ea0808a0802dd3000abc801e0800f1702613080240807edf0068e880301cacb80102a1ee2401880e0e0403a818738401e6080326b000868805a40c35400300b25bc0076080008b080009d33f019003c10000293582c0802009dd8000586a5bd00002080141b0035cc801e080091d002570801e03f35c008a,
  0x807883003c74804c1fc38c005cc6055c0004080012503cf0c800808001d3101cfc8016088d33b00006080c6081cd6f000984806c031d94011a0800ec3003be8801e102aa4000c08021af0a9bcc80120800481005250808a0800137564e4c803e0809e5f002600806a08006f101689c801e0800a850039f0802a085b9d30002948032049a98003c080005308a5c0805a053a5c000c0809d5b0081dc801c08004253f942c809608000a308000c50b26b100aa329b3c04140800ce501f87c800a080010762b8008036080092b043af480420800fa10028b0804402192800480800125080020b091359001c0246c000980bd49002160801b3101333c811a0800133080013703011100120809fb300085481620b62b8000aa98d2c006c7f94dc0066080011bc83490806002c9d0000208382eb0001cc80165ae160000c08000b32d66188054080014b06e2208006079a640060080111501e6cc804e08abd81000018804289397c0038,
  0xf2ee800762393dc00022cd548001808008dd2197488042080151f1c11bc805a1c42900028080353b017f40806e370c6407663fd1e8001a08004d501dfd480f40801a7d00cf84801808016930031a4807e08004c7046c50802c0800b5d025888803a43a5bc00442ff57c005a08003ad07f808800a0f8094003608000b508003b90212b90030569e38000208070a500a8448016080013d0267a88026be9a8c008e0800a57006c90801a0803db50057bc8034080705700951c8014149da4004e088e0ed000050806606be1c000a080062301d6d0802a7afd0c005a0802c9300208880c608001f701182c80260800293064550800408000470364f880300800b29002ec8810a042c4c061e080078b01a288807208145210034ac809a2929e000480801f4b002370803c08000fb02911880425009c400149750f4007001bc0c002a0db8b8002408001a31ef0f0800e0214fc0030,
  0x92cb5100000c816408080e1000a7c824c76249400d0080016108001bb0228e5039202f158013e08012c103c37c80640ac1c4002601c138003a0812d730011648018080017507b63c80020801ac90018208010100000b080014b49d40100360834d330001448012aaf67000080804dcf00afa0805e080009505f40c80c81082ec002408000b3023104801c094a50300000c80782063ac000c080097109621c803e0801505007a5080420802aeb00059c81cc0803707007164841a111e4000140734c8039a08001cf007b0c801402f74c00340801933000f548048081f59d0010748008592d440046080084103517880144433800006b17acc003485f4940062199b0800180441b8008ab4fbcc008e09610800262f056c003608013c3022af0800a08007db0030548006080144529ef50801e43aea400bc0800595942af4800c08073c9000244802806e424007810647c000e,
  0x80201d000870805a0839a250000b4805012aa84007009ae9c048005a42c03560805c4700443080720800f29001f84802a080b8f9006b1880420811c0f00071c80967b0c280016dc122c002a2f9e68000e08095c001608000a32d58208062080adc0028080050b08005fb00813d002c080167503c78480100818c400de08002330138a8800e0ba8d19000004801c080a2430067148008373994000a0809a570010e0803c0802ec30007f880b60a9eec032228747800c80800377007f88802e6b5b84004e08002f90093f082823391a403c008099d700783c802c08003a90cd11480300800c5b002624803008052eb00fdfc801e5c00a8000c080045d006a008010080028d007f20800e0392a400060800119080035501dd99008208004d50d179c801e196368001e083c9e50006b4801a16b848002208008bd0025d48024080bc230027cc800808007eb011cfc803a080742d003e58805008000710654c880ee,
  0x8003c70df938801412253000240800d13594658805e402bc4036608105830013e0800240c7fc007246532800280a555800f8080370101b7a880dcdaea40003c0822325000c4880260807e5500224c8012081d2d90001e880040802ccb01fbf080060287ac0036042b2800260801cf90689fc80180815c190003f4803008003c70137fc84440800aed0396f48072080003508000490445d1005e37cb9c02e408356570000bc801ed53a70001008007e1003ff0802c08079b100774881060800805003abc80420236b800542c05e00050078b80002e0472d4001218480000c008038e100528080540802b5502a3d8800608103990024cc806e08007090043d0802a206524001010cdc4004805cf94001e080080f38e410804a1aca2c0006080076d0131f08018080028708004a30073610004080029308002e300b419003c0f42600074080f1d5000328800a0803103003cfc803205b7000088,
  0x8001c1080020901212d04880800fd10c6be480884f3cec003008000fb32ba1c800e095e3e70000108034b570b8003808000c108000d33060890046080003b08004070470f500140801ec702128c801208d61470000208064080078b180e5880569d98d4004c0aff8c00360811317000588804208022bd05463c800e1d32e80018570b080004080079f1d2830806c02bea8003e0244540052080016f08001bb0506e900500803a4b00a238806c0804c57001a20804c26e6f800e608099530057dc814e08001b107faa0801205c7240020080023b4d50c4812a10000137adac881c4080061f38e42082a00a5160002808487000ea0a07dc01fa080be210031a880460800097064c148026090e57500001080126497cc004615054000140801877002be880586145f80014080045503b8c0805e0816a4100165c8006082c4d3000648805002fcf800aca8f480030c08009fd06655880440800b2304e9e0805208001fd01eb7c8012,
  0x8006410bf48c80540bda02f00000480b2080050908bab880500836a4f0007d88058080018503c528800c0800a8ba2186080380802da1009a3080425d8534000a083f0c10005b8801808011a7004ba880c80815ddf000788802a085b94f0001cc803402c55c001a08017090012f880a208eb43b000014822804ee0c01c808d3cf300002c81aa080edc50006d080280560a000560801f910015f4816639d5180066080037739db54800e3772c0002e22662c002a08006410034b0801a468194000a080260f0133c88054080059f1ccda080b6a3e8bc01000761c40018080032b0180e48006080161304d8c8805408003fd006390800e08175f90007ac8022096ab0004e080031da52364801808014a1002de480241ae3d4004a08070ed012328801201f04c000a0bfb5000420ec49c004a08045110120f880ba3a0e5c02be164f680058080074b167118801808000d304a41880b40805a950009c0802a,
  0x802ddf016eec8024113f3c001608026c903d62080140525380066080062f2030a4803a0d2be80020102ad80018c717980024043e8000f00800443007a6080780802d49060f1080f6081053d0002bc80180c8d140076b4b028000c08816ad000150800608abed500003c804408b196700002c802a089292700002885e0032d7801b20fe474008e048378003e0d17440028080150b0028a480081ff1e40030271ef4003c4095bc000a5abe20001a05deb40028080a2830030b48006080035b0046508030080b3ed007d10803e18d5940004080121f42a6ec801807d3f400240801993007c44800e0804ed7007208803408002690a983080ea08030df022f5c81700827a270000ec804c080991700041480b6455b78007640ecfc0108083a7c50003b4806216c62800640808c0b000c3082d20800a3d00f93480de943f70006409b3599000018801a,
  0x83ec0800660800883004d7c80320830077000058803405358000060b4ec40090080e1b500107480bc3afdec0082163788000c08006a3003540801a08020890045c480180282c400302b0294000a0821a4b0000a88006080402500bcf4806825d3e400100896c4002c8b07bc00a808cf140054081d9b300013c8004a43c7c000e6b01280028083c0670000d8815c0fed300050b50e5006ba341eac00660f9550002808080ad00c240801451ffc80018078b08001022b7680042080016f08002b300c33d000e1dee28004c080970d0004b080200f10f0002408001df28931880a22b177c01720800b5703c5a080183f89d00054723498002c0800a570307308066025dbc0006080138125abe88016af631400260800d4f2c34e0803435af180002a98fc400d20742f00010080594d000e10800e,
  0x801ea10bd25c806c08010fd132754813608002231c0d58801e080050369975c8096080035f00ec70802402ab88000c08005ad00fa5080cc25b64800089f1d780088099d6f30000188024065610000e0803e09002a7c800405cebc001e081a0f3000090800801a5400030080111503ab20804008019db1a35e08020080281f0916a080a808004b1005b708100080030100711080782ab46001b20804bf100102480643afbfc041008bda9d00005c829a9ddc6000700802a2f014a00802a0208ec000c6c8814003c020f4c003002247c0062080025700b3388034046950000cd201f8002c08c4e0000c08004190dc9888072080457d0007b480240802b97004ccc801c080046336e4fc802a08028df02c97080800d5b3001aa0c81ac000a0807991000dc8802c0800b7b5a06b080400a3dd00002080015d012134801e083392900007086640ec478000c0808c5d001470806c,
  0x1bb50002208016db00da4c804e01cc500026078e8400100be1c4001a02b9d001b6080035945349c819e37f4f800940800377b29440803036f96000240800e5d153e28818209cd9c010ccebf5c002c080101f05db44804c080224b0f2c1c80b60800d2b1f2ca0804608f55c005c08042290135bc80167a799000bc0811cbd0046e880ca593f4c001208003b901c380803e08004cd015cec802208001cf08002930351c101580800af1209210803c04cdc8003a1551e40012080a5a9000c00802a08019311fd0c4806e0800a8b02dcd08058151f20005611bdd4027008006fb02a55c83e408955400242bba4c001cde201c0006080398b0051c0807206ae0c00367eb43000320801c330067e480060e2480000a08011050013a4807e4da1500030080be0700063080303074100020080103d034b10801001dbb0009c2da3f8006e,
  0x800e874f07e880380800a391b52588034080138b00a9b080540800a8b00dba8806e0801bc519caec80c405d8f40120080d17100018c834e0834dcb00004881262407a4001e05e6e0006808005c908006b9005531002a081a95d0002248060080673700f49c804808002efa6cf6c804808003f105df44801cb1fe4c000608008ef13eaf8805c08001c9012ca08016b43f3c009208003b901cc10814e08074ab011f648104080033d039dcc800c0801ca3005bb4803c01ea54010008005570955ec800808197bd0001c4804c080269b0022d480b003544401c208006d300253082da089298f0000b4802a0806449013968806c09849001940807393000c6880308ded08003402088000540804ad5000318800ecb0e7c0016da7f90003016c11000240822a750002e8805c09a5b001ea07047c0036255690011631779400f6029968011a4131ec000a08007cd008070806202fcd4001e,
  0x815d730002f08360083334f0000b082c20803fd30120e480060ae840004401f1c80028d73f58006208000ef303acc800a080746b0002d080140555c80018080830b000fb8800402acf0000c0802c800180800107010f3880a8021b28006608b7c8300005480420803383008fe8804e08007cd57c71481920800fb55dc8e8810810a3e8002c0d29a00054047308000c2dcf2000ba0846ea900024486e40812b3f000574804229cb60005202e0bc0056bc3dd0004c032a480018034218000c1ee1f00012080161902460c8018080c9110011f4801a488fd8008e080004f03519c806e8edff0001664b72c0038076a2c0018080793900254c808a080e96900019080640800089080008b50d04900b4080065b06afe08032081268f000334803408000c102c16c80c002232c000e01aa9800c404deb000c602b5540002080001d0e97e0801c,
  0x804d830274b080125a81b4006c0801b7f00120c803c0814b0f001fa4802a38a5e800320807ed3000f1c81de080015d01a0b880f272c0d401981360dc0018080022d077044803a080f0670006f080080418c00046045f9c004e0ba348001808012371598b880240800e3b00f7e08020080026512e2608022080013902ec4480b00800527123a7c801e216b00004008006d302208080540804c1503ba78802401c0b0007204713c014c05774c00a24ad97002400801eef04d9f08064349c3800020878fc005208005110639608012080d70b001374802a080067f10b858803e0ca572f00000480040805957000a2c802c084cdc00a208007d3130aa880be02a3cc001408016af0013fc806402946c007806c14400140800e870c77b4801208016f71d33e0801c080074b0121388036080048b01230c80420802f81000ac8803008006bb0051488002bb178c005208001f712dfb080b0,
  0x230430001208122110001a4807204597800ea4007ac000c08006bb249b7c81f2080a70f0005b88122080137b017f24818a08002cf01fce080024e629c00220802063159b288020080127d3ec8a880d21a42bc00540342a4001c0d821c006008001152a47f4800c08047dd00e1b4803eb25940006408052bb001a28807a0837a6f00028480d64ce7980048080727f000258801808155f300028880120804c33000f548024080404500b4248038073234001c0234b40026080010f4f1de8808e5e8c5400321cd758004e0815625002d648052026e9800b6080096b04747c81aa0866d030001b881f8080049339f45882e803dcb8014a19a68c005e08002dd9794e88042080685900561c8020080eec90041b4800a08000f1080013d0310b1000c0800db701315880481397e8002408001513579608002a8814c0028140994003008009230d5354805c236d44011e0800e71005e988024,
  0x8026d500c7c080460801ec70bc94c801a606680000607178c000c0801b651e433c80a00807f61003b1c80260848e8700005080cc0b23d8014e12b60400a213882800320804339028a3c82ca08001bb012fa0809c6abff8003601d474001e03d580003c140b2800040800283014d008018080035503ff9080600800529007a7080b40807beb0014b8804808018e5004e4880a208003d10392ac8008086f7e700006480be0800359021048805408170bf0002a080300800e090abfc0800c080008b025f68802c116230001808008052833a080a81a85b0004e2c182c02ee080083f51965881ce07952c0186dd4eb0001608555710000e480482f09c4009208000c112d6d081800815f670003508006a21da4000a0809d31005af0802c0800241007f188030c9e2b8001c140dc00030080089f03fea08006080086900336c804208004eb468570801808fdb5300006080900800737529b008018,
  0x81790f0018688018080260b006028804242f164007e0811a1d0005c88046080079d17d14480e6083c7cf00005081da084553900023c80ba0800581003bd881c0023688008c080091d055450802204c17c006622e7e000785fdb70012808011d74bf32081f20801e95019bec8040080037100e8a4801a02b8c800460806ff100054c800e08008bd0054a0802a46cff4007ea097900004418068006208011690759c480240801147021e5c800a08015b504fc088054080015b0800455015241005a0efff40008080013736ba8c800c0802fed000814815a0d46100018031500000608198cb00023480540f7a7c003c02696400660800e1d0032b883c0729d0802f4894ae000501e7d00000c08002570198f8800cc4e8300058037f20005ac724bc03ae073830002c7c4af8000c08068390024e0801e0810ec1003d7c800409aa7c00080ae61c0006,
  0x801cc9011c288080080cd9f000988807c4c0c50001809f1e0024604419c001e053ef80008082616b0006c880042586c000080805b3d000eb0808408000ad076028801646e714002c08109750004b480b4291fa40016081635b0000f08014b2d338008e0800b110e26d483ae08000fb165750800e08157c100031c80a208004a90055f08048086f800012128aa40022080eb9d001818802c2d32c0001608180130014648020083212f000484808808167cf0000cc802a0388b0006208000b3080085901f99501927c166800de0800a97039acc82da08005650077b880020803e41003de4803a080045d0040e0802608001b71194648036837de8001c080012502bb90800c080329f0024488012044b44006c36d8b400120800e590a2048804a86f264001c067b24028e108570011408033fd009498806612bff40048080262700977480180834493000594800e0bce400084,
  0x84ee05000264807a08051f5000d88800408004bd0083a080060801c1300ba8480140c7a8c001c080047f041a0c805c110f2400644a7b0402160802197000fd883ce02143c002e080665b005a90807a0801b050e8f1c801e0204e0003a0803991009b348036083be330000c08020080110b002b0081540c3648012008021730f9be8807a08000c508001390790dd000a080a8290010b0801407e988003a08000891d7b34801aa60b400024ce31b8006c080af4300a7e0801c080002fa1e0c880260807e05000934812608016e50022308012081a7f5000ab4802808004e1006dec8102088008019a191b04003c1f951c005473736c00d00800e6b59a18c80c8024ff4002a7dbc0000b208001e701449c80e608001b106aa90818608043f100661c81de080084116d8f880564633c400b27f7dd80002080189b01078c804605efc800d2081bd9900026480ce080db17004718800c836a500064,
  0x8570b5000048805c03c670003a0800cf704530c806611f1f000a408b34c1000098802808662570000a8800251c214003c08416a50001048004080136902ba7c804a08001b1160a00802e01c6bc000808054e9000a6c80100808cdd0002f4802a076f20004a7db27c0030082e3a50002a4800a096eb8002a0800a933390e480240801993002274803e080179500470082d0080385f0585a080d0080009501fa4080e67a44b4004e0800043a355788064239550005c0266d8005a08146690003348436080606b0005b880602df858000e068b0c002e100980001419dd88000a3ac9d4009017202c0014080d6550035a48022083c4d90000d8802a256bfc005a08285c1000c90801203e7cc0014080007f080037105fb1d004601c3980014080676f001c3080460256bc007e031d88006e09d5c4007008001010e11a4814c07a4ac02b80e7a6c0004,
  0x6d19c004e0804efb01ac188010080011b01ab688002092330d000014804008007db004adc801208054a90004208096833e14001202f850000808000e9080014b077cc1004ca72ed80024080753d0009608030065d00054ccd75c804523986cc002803c6cc002001d84c002a08001cd0800223026061001008001e701a040800e597f94003a029f10004ebd9d2c000c452e740098022714004058d574003e0800b0308c050801e045a24004802f41c00100545dc002a080103d0ee6b0804a21d2c40036d74c1000426c30440004080dac300071480865e0258004e5adafc00280802bbd03ac8c801e080004908001510db331003245e1ec005808082bd00ae0c800c0801837001c5c80629765e0007c026d7803e67cc9640046080102101e0f080300808e69005790802c0aa6c804360438b4009e080eea30019708004,
  0x80089b0043548054100003bbfc35c80060a1788001003e8c801d411ee300020080020904c1308054088fd8003c030dd000d80800125ce1bc0802a080358104da8c800c3165c4001008000f10600cc812c082961d0000b4805c08212cf0000d4808816ebac038a081bded000480829a0802e7f01064480120801a6b0226f880144800002977602c00a0aac7d300000c80140806f53008114801003eafc007418bb0400940758f4006806802c007e080065508006ad00231900240801607003f80800608003b93f5354801208020e30049f0803c08052b10023f880340b8fb0001279b5f40002025d7800040803c970006c080ce028154005e15c52800320800859150434810e0803a5b00ad088442034ac4015e0801669003ce8825c080011500e850803e82c184006603b3c800dc080119b004170802008008a5002bf08018084a00000426fda8003233d9540048,
  0x80730300082881b60a9e84030008000ef04a97c80020d9dc8002a08072170037e480120f6b30009408dc37900001880140807a0f010e408006080062f8840248010024dec000e080127303c87880ae0a651c001044c3f4000602cf1000080c57e0007e0808ab300379c80d0ccf0b40426169e4800d287be5c004426d95c0082085c8850002b880260713cc001291b548000a0800fa706bba4800e0853e57000038803c0800aab196030804807232000180804d59003850800c08045e3000578800a0805093005d0c80680566ec00420841a7f0000508030080be93004ed080240805d670232e8808a08083210003a4800a080004f080063d046ce10030080184d166d4080363b82fc00da2109e003e80803029068af0821c08131b3001d5880020800ab5008e3480908edaac000a0800ec30380a0800e08255010006dc80300e002400820800115010c20803c0800859009678800e,
  0x31c2c02c60800e6b0e6b4080a20800a7f003e3c801e0819400010080277708ffa080500800047080025f047c010036080819b002af480068b06b8001008d7777000048806204cc04006c08010f33c62d48096080013d0f082082ac080119b002f48801007a5f8004808005cb005358807e080024120b8b4807e3583e0000e08b05d500001c8010b287740018179f640002351fb0019c6af728018809df13b000008838808001cf065d788006c80a6c001a08005f3028d98801e0966b2f00001480300831d2300004c8006609670006c0800029a08d2880c40800119042b10800c0898e4b00007880fc04488000381a2190001008001cd3069f0806c383c88001208001df08005b301881d003e0800599008ab88024170210000a080142123271c80325d2dc8000c0f8660007c080d9250001f88014050d80004c066af800f2080486d00db8c83b8080234501bffc80360c81d80018,
  0x80016706894c80068870a0005008008330082c0803c26d368001008125d100016880364b6ec40036022350000c076278000808003b303e018802e0891240032163498007608001070415d4806c28cb84005a08016550359d080480800313160e60811a080010d05475c801208d67800ce3527cc02ca0808d5b00044883b40870349000050804e080005908000b5a3cad50016532c0800982ac29800f608323c3000484800a2c96b8000c0801e89000d20800c080008311fc58801408003ad004660800a08000adb38e0c8002080329900c98880540800883002ce0801608004ff419d6c805a0801369002580802a080039706dc44812204ab18001e080b34500032c801c354d14006c0815d490008f4802408035990049bc802403bf4c004808f0de100005480060800c3100ec10806608005570126248048102e7c00300989f40062064670005e0808821011d2482d60806b950100c880de,
  0x141e54006c517eec001208000e57b9c388040081fa5d00028880720832a61000354803e080035905d54880580546180066080490d0039e4803008c8baf000024805c080cf9b000424805e0800d13020d4880125ef554005046db3400120845b81000050802843b2a0001e080d7570040ec8086080046901121880581a11c8027c08009770024f081226d804c04609bdd740180080080f00c9848014130bf4001608094e1004008804a0fe30c008e08066010226c8800e087e91d00004c80240db4fc000c082152100013c801636c3c0007e08003a9004ca4800208002d7075ac08030080f60d0055a0801208024850bcb3c806408375b50003b4802c083a68b0001848016080460901f4108140cb9dd000061de0340052858b40011a561dd40068080364d00386c80903b82bc02b023cc4c003208193a500101882760800061047e6481680295f40004080bd71004bfc8054,
  0x80cf07002724805a080009d08000df02238100202cddc0000a7d2ee400620815749001018803a02427c01ec08001850800257091f1501ac25721c001e080413b00158880101589280044091d499000020803001ce80023208000a308003050a095d00f207df68011e39795c01581204b40100080076124ff5480680807ba900d394801c098b19700002480381869ac002e08000b5080020b01b889002c08001b73473e080d208013df003d84804031fa1c00080800c2f00a15480340848dd300017480262c3a5800040258300078732b40002608000712366b4805201abb004644b39e803900a9808001c024cf0000e0e2ce400160800cb9003768801238ab040012080062b077e2080fc0800c9d07f3f8800c33c7b000180816f0f0007e0800c082265b000078800c0814f210006f0800629835c00240802eb10026c480120800097080015b05a469003c0800c5f0069c08038082672b000d308006,
  0x80594b0006c88076081cb2500008480740ba21d900000480340800b11001a04807aadc7b8001208001850d451c84b40809fc7000e648180080115900479480e60800115080013304a9b100a2080025104a7f4819c05f6640044dccd140036080aee3005cc0806c0330f800062edc3c0028083d5610000fc800c0801ab104d88c8030023bd40042080189b002b50807e0800083029874802c08abb4007c699a8c000c22761c003e0802905001750801e11458c01aa083247d000860839a0800f6b00918c801208080c9002178800c08037d50004b08014029d38000a04e3cc000262cc900010080097100789080380eb4e000ee0801fe701340484a6034178007e0998140010080432700042c80180804091025a0480480811f5900092480620800d4f001fa880246b99b00040081643f0001b080500a449cf000010802a03dbbc0036c38f900046028fec00061b055800d2,
  0x80074502668880088e7168005408002a508003f50123d100e20803509005574837e0821d85000e70804808111a3002340801e080089b2194d480420800047080004f17958100660803bd10084b4802a0e20200078393f90004a026bf400b4090a0c00540806d9300086c8096080b4c1000d60803408028df019218800e5145ec00042b1ae40074080229d0061ac802a0801af300a528800cd26bc00070d86660004404f438006c0269800030242f6000360801337000fc480240a3234000c080152b00ef9c803692dcc8005408008bf03d940833a08011fb35d1a480b40800d2d00923480600826d2f0007bc80aa0800167012070818a08014cb001164804208000c530b268801e083387700029480320803e810017488040080055d1300c8801208005d1150bc480080800c7700152c801208007cd00574080160800a3d003da480025d5f90007e087fa2300002c809a080013308003470145e10098080024b09f2508004341e380038,
  0x4369800320800cc7012e44801ecfa378002a08023bf00d12c8028a3269c00429d9650000e070b4400120800ffb3fc73080b8080051b033600801a08118c700085c80221abb18007408013d9037820827a2a49440038081d3110000dc801608003377fb090807408001af00ffe8806a08001eb0253a480d8080015b0236f4802c0801fb5005c0c8046085ddd90000c080140801bd1009638801209b1c7500001c800c0374b400065cf710001e3c1e8c00160800edb17e24881c231f8fc006e023738001c08001e7080060700e5b1017a0800bcf443c64810868303400b411b59c02e208004cf011ee0810e080004f4a1564810e080001d0800071bb74490044080222500d9a0801e083008f000754804c080024b60dc5c8068033c04000c080023303ebac803c080139113a9fc80188146ac002409a7979000014801e14f528003c080004316f300802a0829f1100020c802a04bdb8005e11fafc002a,
  0x4cd80803d8031ae8043e08013f307cefc802c08012bf0022fc8024db22fc00120f0658000c08001f7019190801608006f10026048020aca9d40018d37dbc0054089b54001008003a9005bd4807808038d7008f1c80145a05d40016619e78006803c8180060dc0618001e0a06b7b000014802233dc38006008002ab14bc98803c0806b5f00564081f260d58400b6080295d05c0308030080327b058e10801808009715147e0801208001fd0256ac800c0ecabc00160804f09001fc88006080046900f5dc800808067e50002ec80528976780050080f529000758802808003710406c8802608214b500119c812401b0e4003e101d5802ec080279d091aa0800e0803cb502128480120800fb51078a080580801a89002fd0808044279000401703d0016e0800101080011b050725000e080149f030d48808e08185ef0000cc80320802f7d00d018843c080035b04c080803808011f50152f0804c,
  0x51a2c0176080e4eb0017e082580804a39003370803a05928c00060801a2f0009908024080045d1d548880147ac5000072080061119ec1c801008327e30000e4817a027e5800660802e0100354c8036080116909c570801e169e9c007808000c148a52480028359a0001c0800a97005a48806e08061130005cc801e09132750000108004083a195000048802a514ac40060080143b01962c806e517b880300080016f013b38807c080128f048ba0807e0802f0b0004bc818808099fb0030d481f629d9a800a2071b44002c02fad4000a0800301004f08801e7e867c000caf5b7c0026080031300a1f8801007eb28000608018b302ddd4804e059550000208004cf8d89fc8066ae7880000687820c003c370fcc000c84eb1c00040803e05037dc4803017ee9c00840adeec014a08014a112b5e0803208001f309755c800a0800043080010d9f6649009208001cf058e448046,
  0x82d90500006480580809539004adc800e082ff65000158802a084d9210000ec80400517a400eac0f96000260800fad0074a48012080021d197b3080340802af10129a880440802a2500158087f02abca0003e11d6ec002a081b01f00079080540b49b80016085b7bf00003c803003156c00020809da90019288030081ab370003088018cc3b18001002ca780024060120001a08337b50004c4803402bf740020610dcc003a28b4b000c60801ec10ea4d4805a0b1210000808000111c0000802a080a57700350c80d208003a1016e688022046254001a08005bf04afb0800a070e54006c08000c5090144805403feac0012080b0cf00241880020800853011884804e100002f58e418803a08014b70098c4802c0803b5301885480460802a5500516082420800bb700e36c805a94ef580004080ecf50056a0801408007cd7342488076b93b5c008408021c700096c820608de080076,
  0x2fce6400602a259c0048134bdc01a29a24c800a8080039700fa3880060800de70586a48038080063d6c785c80589cac74033604a790009e0803143002b7c80420809d2700289080cc087ead3000098811a1edcdc00662088c800340aeb700006764b5c00180800599012654806e0859b2500029880280820155001278808c08052930035f0819802930000a80dff70001e02e50400220802047036c30804a6f4d6c0016080229f06027080ae08006fd99c87c80329d6bd0004c08000ef08001194501c9004801fc680030560838041a08000ad02cc04832c05e864000a08079cf00d93880500569f8000a080f8e70002dc8024080089b02210480420801dd700283880080a1084100000881f208053f5000e9c80303e968c000a0800e8717b2608020080240b01dba0801808009890026f08004039a98005a08100ab0013bc80660801a5105a0788018080009702ce688092,
  0x915a3300003c800e08000fb0514c080240803581002a58801c0801d5d0978c080f007fe60003808ed4f1000010806c378bc800240a12f0001e0286e4000c01e94c001208d2e7b00003880b80800359009bb8801a0cfd1c00840800a6f094bc48112080abbb000c78800e080076d006c648004d79cc40060081dc4b0002ac818c17a21c02c008010fd047ac48034b0133c00960800137040218801235219400426a89f000445b0f8800420800f5b00294480480811ff90018c4801c0a478400740f6f34004007368c002001c78c001e080dfc30002f880729136640042290630003c185df8003401eed0016e09ba0c00fe029ac800c008002ab08003d701a909000a080dd9b006a4480068d3df8002a0801127341b8c800c081b331000a2c80380802add001784805e08000c10126c08012294354002001bcf4006a08024d90fceb8800e,
  0xda75f0000a08006110033548044080108501229c80c40801b3700d644800e080033d009df08072090d3e700004c81841e61bc01340800503184fe4800608007c9011290805e08209dd0000fc802082850c001e0805399004e98801208145e700229480044db29c003e080541900065080d60805e13027bc4800208011270114e080d638ce74008c08052ff0033ac80ba26e28801902d976800982f91b8001e0f491c0006056e7000160800a21065d24800c87bbd4005c7a61940090080607300516480d602071801880807e55015b988006080312d002fbc80460804f3f00ea6080440e2b38000a080016744c97c803c08011d707baa480320b133810000088040080010fceecc8807e9e676c0234080025116733480204fa5cc02802e43640008080033d006ee4807008b04fd0000248060080dab30006cc817c0d85cc002208038c90089b88038aa0438003008013490083388016,
  0x8005db002eb08026081707b0002bc8034050ebc0008afa83400363135a0005403ebb80034080004906a5908002026774008a0802c2f00f0288022080040f01be1c801e0815d850005b8811c39f8c00462080048b0fbe3c8022080358d0038588030cfe6e8012e5d43fc006028ee5c004008015bb09e3948018080023b91c344801808129070003e48042080098f00190880d8080dbc70004c880260805a01011ee4807608006f702b2f0822807e1e0006008fa22f0000608020080023b9cb26080180a3ab00024080268f000668800a0802a25001f2c804a0800b6f030880800a08032f3058c74809ca2bbec0002090063900001081ba2d5b14000e0820b9700092080240c32d8008a080568d004d14804e08185f90002f880e404046000700800ce3002d0080082bced000220800e210011ac80d208065a100f3d8809e030df401f60801c45000ae0834e08005ad0063548072038be00008,
  0xd1e2f0000e6efecc000a08014210015c0804ed1f1e400fc08011a1145a4c870e0800167033450803608116ab000c9c809008087f70024e4800cbe51a40050033f04004808016550018a4805808023330013ec806e0800cfb03e7b08012080f175000784800c08015f7002b0c800c5a167c0028080008306882c801a0a549510000088010701ad8009c08003fb06c480801819b2d0005608008cb07bcdc80300836f8f0001fc806408399dd00009c8020080010d06ea64808423d61400580800c6d062cdc80b4084bef900003c8098345ed400100800ad90097148068080f92500099480700e81dc04560dfdd000920800a8508cdd4800c9bd98c003a020940012c08005bfb14248801e0801d090060cc804a080ed65000ae8800a7db584001a08000df080021d024311001c15dd88000208051cb00178480ea08e3e2d000040802e0825dc90004ec802601b0b800880814c1d0010f880860807f1300b65480d6,
  0x4b5a0c00020828dab0002a8803c08000ef08005db014781000a08c76c00260875dd50001608024080494500221880421fa234000a2763c0001e085afd100003c8096080022306ef28814407e330000e5065ac00dcc65b14000204076800043bdc3000440801871001238800a46a2ec00380ea78400100809517009744801e0830d5700067880500801279090668802e069f3c001229c178007e080e07100069c812cd376f403000800f5904e3e483f80802285001334821c08455d500031c800608043f900cf20801e21f244002e156198001212b994001a081be6900049080400801c09003f30802ab0967c001408109f70001f480463a91e80008080027708004c10164d900280808b21002658800c0629d000200800e9b63f8f0808201c734001e44595000984d87c001020801fbb0012c4815008081b30007248004080cd51001ca4800c096e1c0006,
  0x8462190000448046429600000c4212d8003c08054fd0002d0800ea5dff400361949a8004202b3e4000608096fb0003e88048120208007e2951d4000a08018df044508803208000fb014f5c800a082a16f0000c0802a08011ab34614c8020080f40900145c8094080d1b10007bc827008002cf01074c80bc080337f006cc480b4aaf32c051a3d9a700138250620001e0800269021ffc80146672f40028c04914001808016c30b1fb4800e080cfcd00422080360831ac300082c801e083580700012880240498d00042434b84003c9c16dc00042a1cbc005c08000a303bac4805e1df598005a0804f91003dd480122522a0006220f60c0138410a44002808005ab11945480b04cc52c001801daa400f6091ef4b000020800462902800c012f738005417de1000020800acf003584872433998400920209c00022,
  0x6372a0001008003fd0057c0800c08004cf01a83880201733480076080069d08721c806618d89000120459fc0018080a603001344806809dde400f034461400c00800a9900eefc800c080102b31426c84720800097734f10800e1bfdfc002e9f0b2800120a029c001e08a29af000018803c08036b9002520803603d76400420802b690010b0801e080ecdd00075c82d20cdcd000dc0800527004998804808174550003788014148d20007603195c003208007730030708084080742d000248801608084f7002b44811c0800137080074f014ded00521269c000020a239400100800359009fe4802008000c7321a548036306e30002202343c003c0802c2f0bfe4480424bb91001a41d90b8010a08004b1004d448012080008308006bb022c110082080025f14b83c828e087e27700015084040ac0580094080002b080015b4c2d21000c192dc8001e0800841747da480442057e4003c,
  0x80a83b00a24c802a0800223058598816c08003d1006ab080ba0801de10010a48008260f74007e46ef50001e08160b10002cc805e025f38016e0800cb30134c4800ebc5b80060a080011901c224802402673c00487d108400200803335001204800608007cf49892880300c3b48002a08002937191d480360801073001fe8807c0b8d100074473d380022197cf40038021f1400042f7abc000c08010910183e4806e080122b403288805e08008210057b4803c01ab1400ce5093f80120086efd10000388018080291100ba388082b65a04001ec1651800080832e910000c880220800a31002a9c82305136ec00040fe36405d808067790085b4803029eb34003c01fc7c002852eccc00328e83e0002e080141b0062dc803c4e98f4001a2adfa8002e086b2a900003c802a067398003c8715f00032830b9c0096,
  0x132170003accb8ec001a0800ae70380488060080357701167880c4080011508004c7016261002008086990002608132565e3400703909cc00780809991008afc825a082ab53000098800a08004074962fc804e20ccb8002008015f7041e78802408982a50000408004080021d0fb508801a2c0f140034080011908001610240cd00260801607040af0807808043e7003e20801008013d906eac08056080051bb0c2dc801809cba4004c030ad400a22529a8000c0e74b000684307e0006408000e30961c883e001dee80030080066501163880240801795013130805e0b448c000660445800080b9fa8000a080baf1002c34810a1ba07000e80299a0028a08209ff00100480340804cfd0022d4802a0ddd30014a0400bc000e080050b10282080360867dc000c1918fc002e080002b080003d13fec10030072c60001807c7d0005c58d878001808005270144288096,
  0x800ac12436f880640fcfc0003846ea10025c080038f065bc880b00941e4d00002880341f7a300012270e3400a2080022d0a1cb88048170838003808002e7080059300f9390004080047f0064e0800602cde400268d08f8008269d1340056080023905aba8805a036bd4005e1648f80018159af80074078d900070080068509e7f081e0080004709cf9080bc04d04800400804ffd007398801e08000e905edf4801e0231c000420802441004044811c3d9a74001c08003590308048170448de40144080253d00fc7483160f4428000806c09800300801d63009608800c539710001e08d0721000064805408006a33f899c805801b3e400080800923015f7c80340489240024080199915de24800e0804f0900a9c08048080730d000250808208288af00060c80b406fdbc00140683cc004008191b9000cfc81fe080009502142082b8080118d01f7108050,
  0x16909c004297cc58001e0800b1b286e7c803a47b9f8001a0802f450292c480480817a3700024480465dd7e80050082aacf0003988090080b58002408085cd000c8080f4336d3800c80806d7b013468802408005090094c0805e08065ff01941c802cca63fc00a6b6eda0006808002f5020bd080400800c7301e5d0801208007bb09e0348030080020b008ff4805a160ae80084080050301c2f082a6b85f0c001808005cb01a8bc805008017b90350e4828081326401a60908d800d80807dcb0003e8800c08000f104076080281db6b000a21bb3940086a508000186153acc0010080073737e50480269b5a480058080016102fb98806c0800011080003b49170102a2080025902cec4806a08a37e9000018809003b1a80006080101f003b1c800c08000c50aebdc8018084ffcd00005480060874380026080be150005a4806a4dbc68001430e72000602aac6002ac,
  0x803c53025170801409c068002208822eb00002480189d3644007a60c980013e624de40016080008b0fc828800c08227b9000840805acd4f7c00020e3ba800d63eff64007e1ada2002b210d0f400500802027086bf4801008009f712627c801e065400000825d09000d80804937009640829a08003f1aa2fe481f80205ac009a08000a303b2f8802a0800101078b0480142ae234000a08011d10c4f688050946fd800f019d5e8000a094072300003c8078080088300210c80020821db7000110804e25d6cc00ac080189b00165c80f68d97b0011a080658f014d0c800e08010a3001420805a02824c003001a86c004e022150000c041b58009608021dd01c16c804608010b11b19e0803e08044fb010804805e0768a8001816b258012c06156000c608001850984cc81b608005db00d57882fc048d3000c6037f64006c,
  0x2d228c001a0801319003fd080040bec38000208001370266e4802408001390a526c801c1903a401c40838cad00008c81b6c26b10001e03a03c002a6055400040147cc00050095a537000020800a08003b9008d0c8018080023b17f3dc801e080070900d920805668ecf40058041a8400f06a86fc003208007ed453400815408031d502f77880e6081223900499480a6080016700a2c084aa47bf2c008a08001cd08002570094990048705ee800420808a7700063c80500546ec00347991f40050056b9400040800f17007b3c803c08029230043d48086122ef0005408745610000988024080011b011920817e3ba5c400209e0a1c001208304af000140801e1c7014003c08000e529ca5c801804b31c004e080823300ed4080161e527400e608033c105e25884aa01c30c00785655340054082141900031c8030080db91000154808e2b46a000a8,
  0x800da335b46c806a8478a800da462bec000a08a6300002080095f3b8db4803a0869cd9000138801a08027a7069554809404c26c00a808333c100012c81222078f8003007ca1800544e3800002a080cd1f00078480820872a7f00013880c8078d28002e0803145000744803e08003f511c540801cd081f800c2081b4250001dc8010080c8b700092481b00276fc00020800a1f0353008012082a64f0001e4804c088e9c0110081855300015482e808001390397cc800a0390c001340279f80142080752500f45c8140080016108001e702a9bd0036124cb8002a0801ac9096e24801c01f1640098080d721002954808e080517901fb908078209ee000321e83e400066b85b000223856ec000608bb829000060800208010bb0280b4809a626f2800d8080002f13a35882ba0800dc755b3448024511484005e080051700dc8080f20459d401ae0801ecb02904080de,
  0x780c40012a74d1000540891bb5000038800672b08c000a08056e7000ca880800815d450002c8800c080018d00aa5080180801b59007f4080220803b590107648032100b98002a769ae400120800ac10017e0801008006d9111600802608006f70ee16c8006045cf8000a0dfd4c00b0229abc001009987c01980746c40336080946300d188802c2fc36000120827b45000cec804e0280a0001e08005d1080063d002d8d0030082f67700048480480801f67006464803c08008292d0b2c8012080082314c368800a0684cc005408005e700b6dc802a08000170b0ad8803808000b50770d8809008023c900e18880b4083adab00013080d61184ac012808039b300910c800a03918000600800c1116f4408014080022d012f9880a82ba0c80046080028320fc04807208002e3080030102f17901ac080118d23c080804608000b50428c4808c080052f01e62c80120804c1b02c84880de0800e9b044cb481180805f5d00029480e0,
  0x8002dd0054408036154e2c00100801b470192cc800606f888000c04761000501000100084030358003a81df5c003808038a700083c800c1148740034080083f00708c80620800035080038f048bc1000a080250701a874803e2ebd10008e080089f002bec801e033ee8007403737001920822d6b00011c8592483a9800380800185660fc8806008003a1160058806677a194001c080294700c86480180800c07005c4c80560816375000398805a08002230aa884809a0800a3905caf0807808004550129c08038080002908001f7071391000a0800dc716173c8026dc9210003c072488000a3b5824009008007f72c5cbc800c080089b009f3c801a01a4c8001c04ecc0002005e100003a1ac424002c088754008808016e50021cc820a08071690004b083180801517014220806e082f7af00011c822c01a034000c0800a99168e4c801401f70c00ac80187c0050,
  0x80094d00dde080520800209008a24803e0801f4b00ff40802408059f30021e8803c12e80000760860b1d00009c80020e19100012081b9650000a48066d76ea0005a080125304b24480160800281006b408014080065302f7f8803008004a92400b8801c08006cd01368080c008013930f2d00832a072b6400360ca8c00032080b39b00029c801801f6240046080649f0002a0809cbd9df8008008042c5036e3880062642140022084aefd000378804208006f10e520c8006080d631003ca8801405b4200006035d7c005406bb2401900801a2f051a8c826008046790006d4801e0ea1d0001e080083300873480160800d2b0cdc68809008092a1000b588060080004914fb38804203582c004e0d0f0800ce0806d7301fe4480180800b515a019481a80290dc043e3939f0005a08007cd00444c802c55e8fc003a080108510dd308008080187103f380801e080138100fa5480402c2cbc0002,
  0x88d22d000040802408001b7008f48807c08005d102dc00807e0803611003f84801435b93401360b17b0001808034810849c0809c0800a976b3f28804e0800d0f001f5c80c808025f90064e4802a08839330000288004080069d052980808c080ce4d0032388022082ce6f0000848006150948004e08000e53278c48032082e7a10000988058097608003c3a10100084080018d0258d8821e0840c402e015345c008408189a1000aa4801a0800da30026f080100806367009cf0801e080100300ff5480240832a310005dc80020804d05003988803408018df002fa0803802d910005e11c94c000608005cf01eca8802c038a1000a808001cd08007090086c100ac1549f8008c081466b001cf0822c0807e35002aa8816a0811c1d0001ac803c091cff50000448058029d24000e08055070081a08076025a04004e08000ef02e9c883aa3f6f8c0042035180005e02a47400724aece000620ab004001e,
  0x80127900b010801838d1e0001e08001a300e16c806608012df019de880a2d7bc7400020800ddb0505d0810808004e10064408132080066505daf4815003003400a0080019102619c817c0800cfb009704804e01c648007e160154008208371410001988104177f20009408002f50400c881d6c6f6a40048142984002e90e8e00018080002f0a5f30806208007cd05830c8052090738001e080015d08002f9016555002c03f7f4001e01cbc80048080139100ea3880782e1f080052080493d0057cc800c161ae40042080013901a56881200362e802f4036b700036022b6c000208096c100046080522a87fc010208001e7018c18804408039dd004a5080040802753003f788038080f077000e7880240584b000361e83ec0348080060700bfec819e0fcf68008408044590010d08010518b50001e03c4740018080dfc300011480065c4798002c,
  0x80004f0800151206fa1033e4ac1a403d8080313902c4ec8046297a38001807141800065d7374000217270800302ef2380004be1d000020080002b055340800a08006f1013794804e020970001e08024400241880c4002005ede40034146f4c000c08040f70003cc8056081dff3000460809a0839a4b00005480c208017cb018e68803c080568300053081121e240c013808023ef0188c4826a085df31000198804e5b889400263707e000423f8e040024082bff300017c80220800985002d30804283b4f4008c28ecf4007c080033702f52c83d80ee914000e08004c709163080e40848b1d0000c8806408000ad023be080981088b0002408038d70005988006158af40010080068311961c8018324b1c005008819df00007c803c037d8c0012168e500166080dcd300189c80c8080075502899c81a203b37001080805b8702ad208048,
  0x803f7d01329c8018080009508004c706d285004e08004251388a0801e0803dc100b0f4800c0801eef0554048048037f2c05b208007131403b881280dd198004c080035f1118d0801a080b8850001548048a86904004814c23400360800755014290802a963d04005208051e3002868803e08000df0800167064bbd004001c2e4009c08145df002bbc801219c1a0020a110b2c00bc0800da30015d4802a50000027bd0b2c02e0302dc00a40226c4000408006fb19d22c8032095b300006080253104dda4800a08008f50f7dd08068080025913c10080a0321b40024e2816ec00d87653ac008808008e1264abc82062f4ea800100aeb58002c0802c7700fa60805e0804c1b00039c8014027c64000c030dc40006110c3800840800347b5bf5080b20800115080013304da6d002a0ec418002a0802ff90946d4804e539d1800260800d3f00268480640800bc3a15c5c8158080c3bf0026ec8082,
  0xa8444002a8077500452aa66cc0108044384004e080183b0055a0805808012bf019dd080185d0cc0002606ac0c007c100001708000ad53c2a5005a0807d9f0076688026b169040088080438b001b0c800e0800a39097e70801e0804945000c5c8034090156d00002481f212cd38008053a90802440800ac1006540803608002a1006ef4801440dd44001c01d004001e080136d002e08800c788be00008081db090000d0803008013bb010a90804e0800e570014bc802a50bf4005940806859000638800608008050985048004081208b0021b4803c080031d0391148056c022a00030080a04f000b008096080275f0d1fe4807008054110002f48036c4b228002c0801fe1001f10816e03259401620b5870006a6c7ecc001e3aba80002c08025130be5e880520800a7b00582c801a2a75b000282bd400005a080283d00099c800c08019990046ec80026558d00022,
  0x8005ad0086c4802c05fbdc000a04df2800ccb6a900009638723400b60997280016080138700357c81140804639015204804a0800dc7028e80801005c460000e0824b6900013c802ac2df5004f6080058f007c4480860802cb7004e5880060802ed3029474803a0394c8004208003a9b04d2c80ba080028d080079f008881001a0490fc004e310030000420b33800480800a130041588030021cd80092080101f00130c81122fbef001d6080059906142480ba0a069bf00001080181ec52000300808a49000dc0800a080009784833480120806343010d588038081ecb3000238804c0dae8000300d482000a4080738100ac8880a207c19c044202aff0002c080cf9d0001588024080010f080035904837100100b1d500018082f8790004e0805614f44c005e083598002c12e1a0002a0800f070108c4801c0801993065f64801e08263800068d4fa40024,
  0x80002508000651429690012374b44002a08000e308003f50102c10002080178d046b14803008096a70024f480360ad870000a08006fb002a3c8096b721f00038080ec1b00014080900243e0008254c7a40038258974004608004450800617004921003c080267b0010688096a536240020025514000a080655f0008b880060802159003d44800e03b900006c214be8003c080e4a90014f0801c0801511040ab880740800107080022d02b19100820a5252f00000c80c6080c3e900060082ea0805bd5004b34809c080744100043c804ca60fa402f6080097103913080ca5331e400440e8b64001808024f5011adc802e063d38001a40ea1c0042433ff0002265129400320800af10ca2e8804e1d1fbc001e0801ec70164308052080077306ede48032585c88005a0800ffd00438480401a6f6400d8080d811001f748030dc8edc009c36687c00240851e5900006c8014268184004c,
  0x800f4d58401080060800ffb0018b48092080005908000e9073281001c0800bb704fb48803604476c001e0801a03002be080480801ce1017df080920801ebb011594809608016c30616c080ee05b8fc028208000294ca5e08002dbeeb4007824a42c00120800d2d026138802207a8bc0032080020908002e700b6e10004080765500fd68800608a97b900009c803806ece4006c0d38dc005a0802f0500e7b0806a08011050012cc851e189500002e0621240014080788301877c80121c60e8004c4791c0001a0805e31027cf48022d15158005a08008bf0736ec800eaba228007c08000470800185568081001a0a77bc00720805e9f00321881140a0f4002082f2d70009cbc0748000608005cf00f29480080801db30109e4804838872c000a01bdc8001e080d48d0001a4800e0800a99050c60800a081813d0002648026080164f00368080608c8940019608000c13331d4839e080156b0980f88190,
  0x82987500012c80020800a81096fe8806608005cf00352c802e3865800096080017f149cf480720800779029a3080300800da300d1d081040ce19800d0080ef800260801a51059e1c800a0802d6500058880aa176be4005a0818283000100807802eff0026e036c54000e080112700473880400803a31004818805c08004cf004e208082080045d00632480fe0814e5d0018a080c41f132802f008011590a54e8801c1640400030080010d037c20800683be9c000e0a2aeaf0000088084957770004e53057c002a08349d300014080f4080f8b70002b880180801625000dc8802c31a2f002621955ac026a081292f000e8880020cbe54000608483800461421c4003658f3b0008c080332b08f468800c080018d45b38080240cb408003a092244001e081468d001c388002081719d0012d4801e0802d43009d58802a080454901716483be2cf538006208497810000448082,
  0x807a2d00359480aa45aaf800060802c5900394c8006082ef03000050803ccf7f88004e08002a15744d4812408003d75e9f5c80a808001fd3fb5a4800208000711fc5208018083260b000170801e16386403be08065fb00ea18801e08008cb00306c80383a0cc4000a080daf500028880600801795008298804408001b704201083186ca88000180802921016ed0803607f5c401e60800eb10153c88016080134900bb448036080003524a380801801f530005a8eff14003e0696e000040801e1700d008803c01d52000ce080006d4f2644803a020370000c080782b00034880187885c80128c924580022082a6fb0002ac80061e55c800a20808eeb00fad480260845b6300011880300803e87010e88802a080020b023744803c01a054019c033e94024208005570057d081124a1bdc011686e9a000e208004cf00e3648014427b04004653d5e800b00802221000ea8802e,
  0x80834d00034880c8080024b04b93882ac0811abf00419081b60800d2d0047b4804c08018eb013f14801e080044509d6b080180ca0200038080022d016910800608ac74006a080006108001f737e6f10054080040900d3c880860ce7f7900000480de080075597a0e0801c070278001808068e101543880120858d6f0002948012dd54d000060ca1f4006e847a68004008068c5001de880f008049450351a8801a0801a1700511481c8080118100292c804051a74c000e033038001603fe1c00180804dd702c97c8038045e0c004008014210926dc800609ef700062c7d6b40022082c13500028880780816513001218801e920c7c032a080051b0579d8809608fb440006080156b06f570804a030b2c009427872400140f83cc00360308200090080040f0037408006080658f0006bc80100800eed00191480cc080049d04d994828a8be92800407ae488000c08004c113bc30808a,
  0x80345701b484800c6a62ac004676f1e800b404b75000380526c00012091970500001c80460804eb5018090803c0808d850010f88038080456100116880180801271001f48800608006df621f7c8018ca12f4005408002dd45280c80100ff4a40038082a03d0000bc806402e80c01e01229f400da7632c8006c08000470771508054028978001e0889fbf0000f480360807c8b0010a080ba3e3074003608087b30025c080f602c06c00780b7434002808245390002ac80cc85a4fc00ce0a5d60004608017bf013c7481f40800101011a8c802e6e0190008c26522800a80800b890456f88016080059508c2bc8066080d8fb0027f0805a5707a4003c08d1959000054801a08004c70ff3d0800c08001c10297988004321330000e0800d87043cac80660801ddb0af898804815b9f804920800823259e5c8058cd878c00260800be900734880040659d0006c,
  0xa8b10005424e328006204a58400060800c9500855880040800eef1d577080260801567007bac80221d00a00108080008937b1b08014602b18000c02b750007008286070000908038080013d7be480801e08008e9002804807008002830119f480140800a7fceec9480480809f37001864807608003a1022ec083d20d3b840032080007f033b6881380800815197f088120028cd8020a0217640072878cb00078075920002e080042d02466c803c0ddf7c006208397e10001588018080071f00375880280800125080052f01e1390066080c1370015b480260803ebd0066b0803a08001eb0800239053fad00121b9ca800180899a990000a8800625aed40096080486d011e508060082d2a500093082d606587401b801d4d400221a091000183d6fe0030608628c015015981c0056216208002833bc58004a08e72e700001c80060801e4d04299880460a0bbef00000c8008,
  0x14b9d00016081ab6f0000b4802008005270046c48030a20bd4005e043fc8000808006fb0035f8804208514bb0001e481904ef42c01bc01a48402280280bc01f2161dd800020d13ec00400ff8dc004a23473000120801b4f004574800c0756a4003a08000e90800581025bc1001e1c7b2c0162080b43500024081201c6c800080080283f0368808040080187d06e700805608063c50088f4801208075fb000590803c023f98000c1171a0000c0c8128006015a67801260214fc006c08245c50002e48090083e49d00016c80220805ca7000840801401bb78015008001150b6138802e080167501fc5c809ea9382000360800a670334cc8094081f2bf001194832a08000e3962238817aaa3ab4001e100548000e080100f018494801051591c008c2bc8a400d2080b08d000d9080c005e51001668e3d1c000c08000c5089f1c801e,
  0x80007f01ffc88024089d4a5000030802c0e04f8000a080102b0264cc800c8853b4018e03c71003340ab678034a0807f3100089c8024080317f089e04801c085cb4b00027c802a080045501e000801808047dd03b070817a080312100b9c481dc06be34002208001390102608002081406f0000c4800a094338004208001cd015e64803eb6de48007608f28c0026081f7000540800d5502b7d8800608024430027d4802a01da3800040801085002b8080300805261003960801a0800a3d006adc80281ac814003c1fa73c00ec499714004608001cf13bfc08050054ca0009c2828c801e418af20011c019e68009c081485b001990823405fe48017403dae001800805b190006a08064063a98008c080035500a5808022080096b0667d4801e042c00003c0800f4f005808801808002510669d88008080042d0a98f88022089490f00009c803c080026500ca14800e,
  0x48ee68002c21c100001e2368f4000a08004fd00a3508002080ca4b00620c801808029870b8eec802e080016178ee20802a093714001408000a711f0a4802e882768000c0800ceb0181508014405e98030408019a300ab00802408002230577c8811a7e2c64011a0801b9d0050d0804e08011052516c4803e0805a2f013e088016080495500ce34808034d5340012080052f009128801c0800be17161908092120c4c003c0801c8b0b2c0c8358080033d0c92348012cf4140003c072378003e0307b400c0081451300072482d646e0200078088730004c05422800384855a8002a0801583004afc80e40557bc00dc22b99c00020be130001603794400265536a800340802173020af0801a381db4001e733c00006608116a5002ec4801208073930156d080160813ddb00024c803c324ec400240800a1f00f06c800c0c9c84002a,
  0x6584400300803c01002784800602dcd800862ed0b4006408002f91b506480440801421012df481bc081da4d0005bc81da080c8810026608534928948007860ede800281ec7380012081e335000f9c804808004eb0065f4805a0802b1303651080021b63ac00104dad5c002c080bee70002d48064080012507f104800c08002d704e8ac801a2e964000d20800f4d0a904c800402cb5c0044486cc400340a0ea5d00000c801e0800a63059dd88012080067f14361c80960802ce9000f18800602e074008408000a701898480360801073009eb8801208000b30585e48030080010789c9ac80320801ad50cc1f0807206c6dc00463903c000780800d8551be50804a08002e301405c802a08000ef080018d0184490022080061f3f85bc8006080016708001a30a9d59007208000c71a829c80620ce170003c085639b00008880066bd4b4005e08000a708000b502edd100120814ed500021c80aa080640900507884c201ec2c002e,
  0xcf315c00980803e09003ca480d0084b0590000fc8456080e125000a388132089ed83000084810a0801d2300710080100802417004560804e0ff89400200800e870098bc8036082e0150006c8807222d39c003c3bd0ac003c04240c001608037f7057828802a6bfd5400d40a7494006036e494000a02e8d8003c080042d123f90802c655ca8002e08012d1185d6c803c01edd400181041fc002c01fcdc00360800db700fa90804e09d032d000014802208565000a4080cbd5002518803c6e23d000180fdd20006c0815ec5000488802808439570003488336878ba4025a491908005a0802e0103f62c8012090b69100004080280fc8d0002604039400840866a0900025480160801fff048450800e0ac8bc003692ac880010080003d0a1508800c080098f00717080480b00a000140805ea5003848802e0800347248094801e0353a00006,
  0xd1403c0020301564005a651e50001201d594001e29f470003a1aa0cc001808229c100017480869844c0000c0bd3f80028183cd800800a361802fe02ecbc006e023600003a080083f00cb94800610668000562c2244006a434400007a07ee2c00ac32ad1401280800d79242ffc828e1c62f80076082998100075c804408007cf025ea481380800dab00181c8058080067900b0f4806c0801f9905aa74801a08007cd00ad6880220f63b4000208174290000a0801e3d106c000c1041ec008208c8a0b0000188012080008319fb548032080ae49001180803a0811a950000cc80ce323770001c08011ef01090880a2079ecc00140800e1700c68c80b80800c95034074801a6bdab8007c0800449324d5080ae0804919000cb480481fec3c001e08011ab00e5f8804208000892c04fc8002026780003a080735b00387c800c,
  0x221d0003208dd7cd00001c800a2b9068002602ae14002e080357b000810805a173cc4000e0802821002b408096080217d003fdc81c80c697c0106024978009828e0c8003a08085a9000c6c804406a39400c408098150008dc80120802629000ea086de0812a37000474800e0800251108688801c08042230027f0801e080055100318c801a032b60000c08008e9001a18801c122430000e1d138c001008259cd000dec80205eabb40036d1ef28002e0fc7ec004411dcd40010085f64700006c80800804f75001b5c807008075d90198b480140801795003be4804602d930002c080169f00c4a8802a6cf32c002208054530101a081f42f16f8020214c67c000e080267b0618f880de0841c4d0002cc80240882bbf000064809a08a96000ea0e89ec028e0a39b001e20800c3100199c803612fa00000c080139f18edb88046083bd1f00030c800c,
  0x25ce00012081859500020480602643840060080041b00a164819a36b338000a08003550094bc8080026c0c00880804a1d00a8b4800e87a298004e495df400960a49c002166da10402680802d1f03708c80c008047710004d480ec350d44008e080035b0c70b0801408275ef0000c880400800295580a88804a08003131d45e4800a080116f0039008048127b9000020803fcd007504804e0800065080070902e63100580800c11381420803e16df14003408004c102a50482ba0370780022087875b00006c80603750b400481df52c001a0800e712f9f00800c08004cf00af2880b4080006d0f1b80802a080089b0ce4d48006042f20002808000a3080045d01c3510078487f20003c0811b55001ff881a408a21d300006084e84fc91000120e6aac001e059890000a2b019400120806f8f01eca880a40807a2d0005b0803c3886b800244c757000280a8a200018,
  0x8adeb800225bbe4c001a032f800214b77b1805ea0beaddb000004804007965c0042481f800008c413b0002e023454000e08048f70012888006155cbc001667e6c0006e08001b14ae69c801608028c10650888042ad9d0c003e028618001608003a90113348200080146f00f20c80121867780042080122300aeac800a08004190104d080240811255001f08804408000d338c600801e08045e300a664805a09346090000108010055530002c08003c7077ff8804c048c00003c0800a8b00a5a880501277c8003408000f108002d701f6810020cd2140000a086c9c5000114802627a7e0001201e19c0024080009d08000c7696f950042020d5003460800fef00869483e0083c4a30005b4809a0800c2f002cd0804a08203090000ec800a08021f10018188072581d24000c08185f5000dbc80260832119000080801e080191b02d73c801e0826777000878802a080032b069904800a,
  0x8007e100888c81340800595036a6c80fc08086750011fc84d808009070553ec806e9b4800000a0979dc700000c800608006b9032fa080200234a0001208277eb0000648016080654b0146d080060b864400420803aa50072c080aa07b664000a02fdd8006808001d307ec8880340800f4d127320804408024a100344880700801db70165a8809e3558ec002202d6d800aa084816700003480240822cc90006dc82440800fd3108edc8066074658004e0800493c3647480380816a2d000194809c0802fb3015194800408001fd0800419027a150026080f8a1000970806402476804da081dd9b00009c810a080671f000aa0800a0800acf002544806208002950ae6f880606536a800a0080112d011da8803008002e701a8c8805c08008710457308024080006704a038800a08027d103186c806804ceec017803afd4002608007d302f12880180a6815100000880240834de9000610803402938800301eaf6800601e69480068,
  0x800b650618c480b80801613000bdc815c080051b8fe9a48044080269f03d10c8018626c5c00581000067379efc806e080009d08003350214d1002808012fd0585c080080960b9100001080360808ee7001bc4803a75fb7000d2320c9400140800955024004803008010fd0c44d480c0171164003c08002e700b7d4803408017a501425c8078091092d000024807a08000c108000e90320e100240412a8007808005fb027e9880ea0b82ac00760802dc5002dd88008080003b0f9da8812c0800c4119d480801c098050f00001880660c7ac4003cb7df2c002c08011694b560c811808047390005f4838c08d32c700001c81aa17b3900006032a44005808009fd07ae5c80240414b400060800bf501ad00803c26bf0800381001091003db880e8051e88003008057e500052880fc914cd000147f19d801567da9bc000a08003e5089ef8801e01e7a4000e08061910004f0800a08040df0014f4800c0800e4b17ddec80cc,
  0x82cec300007482f808470050000cc80740855559000214802205ffe8003c0818cdf000180805608007135484c4802208000e30215d08008080388f030980801e021aac006c0804c0d00d54c805e0ca7d00024aaa5e8000c080acd9002a3080b407c8a8011a0803b21001d94804e08008cb04e4f8805c01c9a0002e0801183002a8480681c027400a8080630d012ebc8064080037100dfd480141d8814000c0800449093e7480a82228ec00640800265019b54807208014e7221ca082540625e80034080040906447082b812132000900801da50ffcc080020b792cd000004801e08004a919c900805408037ab0053c88006bddd84002408000c108000ef0154b50054052d84001e6773e00010953d00001e080055781e46c805c08021c10007fc800c022dd4000608f27801e408045ef000ba080e00839cc10002e0800c0802573079a18802a0fd9f4003a6d2180010808b64e3000090813a,
  0x80036d080079f005b15003205c0d80064076050002408e308001eb3de9400ba08004930fd368804a0800ad944356c80880e3904000c729aa400480800d0f002a248012066228003c08001e706f2d080060cae0c001a0800b57004bb08028080064700702080380800e2f041690803a558384002a0803aa901d5388050038c48000433ed000134081ee5300114882107735a802700297b800360776ec0016cae90000e408003d144c688801888db68004809523800320811ca50003c48094080886100a11c802a82bc18005a10b354007808004cf00357c8096080ca01000be88018085ed77000048810a15a98401500839b40018026d14002831c8b400360800a8500a0988078d5a578003609d92fd00000c80320803dbb008eb88066343c54000404c4ac00500815c2300028c80040805873021d8c801a057f8803ba,
  0x97c66c00d0080149f000b7c803e080058f0a4dc880340800161b145608054485748015808003d1016c7880a80d3108012c08002231f2020801e08003e500e9d4800a0800fd900fff0804808000b50800139033e41006c080169f002e6880300f76680006080201112d4c4801e19fec00062463cf4001e0f19c0002e08089ff000324800c0821ca700021c802a080800f0001c8803c08006a100600080d208065f302586c80320849f5d00018880b225e93c003004659c000e0a04c8000a0800047080022d0625bd003208000ad016d6080420802773014234845611fe10027008afd0001c0807bfd000348804a080125301ee54801c1016c4000c0a3e5400540802a4f000d2c800e045d70002e08026ad00426c802a0800097051900800c0800427006ac88042085c6cb000054800e0800151012b7880ee1a2df4001e082c13b0002d0808a1499f400680bf42af00000480b408ed24019202bdc00022,
  0x80132700141c806e080358d0013408058275310018810fd0001f8acd6f0014a08137e10001b4823e08001eb069c0080060829bff0001748042080794b002370806c0800277009dc8809e08d174900008c800417ee0c006803305c0034080009504b384807a1b566800340801763016d40812c1bafc8002c080093503e6f080f608001cd0237c480820800ec30505208060081f3490001e0805c4348a8024408002870b8da080480801bd703b610801a08097eb0059ec80e85b93ec00060800d210022808050080202d008ba080600801d9f12a22080220a19f0b00000c800c0802bfd01188c8192080817d0038a083e4021288002a08001b10a698c800e0ae728001c67ccb0002008004092db150801008000e560d8308068080917b002600800a0802441005214809e5f405000120aaa8c00300801f7b002a5c80d208011e70135c883ea08017bf00652c800c8ce9dc001c08006f76fd70480120800cbb573cc0800e,
  0x977cfc0060081096700011c81f603f7c8000e0438d400040804e050309fc8002138df00078081d143001cc0800a08034570833c4800c15297c00a84ed824001e0eb668001408978950000a0803a0eb29c00c20604b8018c122030006440753800180800527011ec88026080033d006c5c80840803e650004dc80fa080003b06fcf0806c02956800620ba2a51000004806a08001c103cf608338280c700064093d680078021078001a041b4c002e08005510044e880140800b1b002e4080ac09d603b000018802601b88c000403f84c005a08148af0001208008251cb0027c0b6348700000880fc089fbdd0000a080b408c9d800040802947002130807208020290077dc805a080340f022638803e0802e330383ec802219495800d80802185012d688018080065324a00880060258b40032092b5800a803de880006b26c0c0028,
  0x800eb700363880160800a1f081dec80020801051002c98802e0801d4100acbc8068080152500329c809a124b78003826d21800d00808405003bb880e408082430005a08188081f34b0006d081a201a694006c0375cc00900849ccf0002ac804e08025010043f88048082021b00166880920ffa54000c436cb400fa2ddf9800362a15b4026a5fc3880102406c4400320801c55009290803008226250001d0800c2a73a800180802fd1014158801008004a303f318800e081172f00014c80425e2bf8004e0982f4004c080223900a3448008512144001244228000300801faf013960801e0808fab008aa4800a080374f00ddd080ba57a61401b20806ceb00d79880d282165c00e861eedc02068884d80006080064901765c807eafa690000a080125302d384801e6639600026079ad40028080174102fb2c804808003fbbd7a7c80120486300266,
  0x800f7f01932080120800ffb010ca480720800e576596e88294083ac6700015080f8083e1fd00014082101bde20018008001332ecd2080100800025080059f10fb010002099d92300001480780816ba900026c804e08058ff00427080840801849003db8800a08a421b0000b4802a06c60000a208a924007208002f901e8b88018083c8b9000048800c0cc210001420b9b80004080011b171120800e080078d00401c8058079fa40002341ab0007e31b89c006a7b744000428f226c0054083358d0001d482f62053d8006a9cb3f400600aa19c01bc08000bf64410c826c0c437c000408053e900044480ba02323800ae080015d052eb4807408932f30000c480700800d6900a5b4808c08006d90278bc803c91873c003603d078003c023590004e08020ab00406c804608008dd103ff8802604865c01a8083ddcb00063c81ee080acf90056b080420800d2d003704800611af80003c,
  0xc6e5c0016080019108001e7013ab90062083b5b10000d481a43a3e4c01ea080229f0188e882281012c801a076586800300803ec302f608800a01e354003e1bf508002808002a1024f18803e0809d550007dc8006080022d08003b902c711006008932cf000070801008001d300fc3080f001b99001b836b320000a08250870000b4800e085ee670000d080300837d030006b0806a0acfd4003c082feb7000684802c2938cc012c04f26400be0800a8b728448803e0f13ac0040197964003807f54c00a001eb64012203b7c80186080cfef00025c80e4080159105635c82aa0800d0101d5808024080008b057af8806c08001e70550e0805c03a1d8001204ac74000a021c3000184803c00026071c140016080133717317880f20911a6700001c803a26c7f000600801a3f151e30814405d0a80042081924002c04ffcc00480802e1900584c802e,
  0x80025100be5080140800347080039701ca99000c0800a13011dd080240804253017d58802e08000e32348c48416407fe00172031fec00260801cb70ddad080040815bff0016c880300800cbb008a48800e0b858c005ab28ad8006403ba9000264eeac4006c0800043abda2481ec080eb81001594806608085fd006cc88082081108100054c80124607400030085f20000e080103d090244803659c37800fa08090c100168c80843740c4008408007cd0ed444836808000a3518b3481b408000e9b4864c80320802b3d0069c8805808f4480002020a94001e904a4800b82ebfd8006c626e800012080096b009aec803c0800a13070fbc80122cba40000e69ee54002e01cc9800f0148308013202307c001e080164f000f48800e080007108002231fcb7d0054819154002a12125000820804297001674801e0588f000080810345000220807e0854dc700004c8018,
  0xae057c045e4003a8000408000653b1240801e08019ed0012cc8008c7c5740048081912d0004fc808808ccf7300003c800e126cf80154080005908000e9b42191000e04eba40028080080500b37c8056083e2190001488144057b50002408004493d1848806a31a4fc005408043c700552c8026080036d06f3e0802e080283100bbec80060806745003a088038053638007c0800d1f0b5230809c04f998012e19dd14005a0e26d80100080074501d89881a00800b8900431881b40801bd903a3e082648bf098007e08025d90ff5f4801423b9f4002e0800125080013d00ea79003008001cdcae2b8801a080ceb700039480727219a000584b31b000262d5374004813892c001808001b700c4ac8018080149f1847a48066278468001216831401ea080b37700015081080828aa10001208002080011b0120a480460808c8f0003f0800e080032b05cc54810608003d7030a988014080263b0053c08028,
  0x808735000b488004080015d042f3080260339dc001e08004ff021f98805408014450023e08028081f74500021080e60808ac7000374801c08005cb03252c8078080015b0d052480f02546dc000620f730000e080262900c3c4800623e19800040ccfc00080080055701f7c080160a76dc008c081569100013c800608000654a5cd08010083270b0008d0808c1f6538005e1916ac007a908eb80028080919d00025880081487980180080358100d2f8801208001a5361ce4819808019fd02999c83fc08009e3002c1480f401cdc400120f2490001e0dd9dc0014ba859c000a082033b00034880120806f1101f2b4807a0800b11002bc0802208005f30a61c4800650721000680c1c600030080a9370056c0802e1112f4001808007e10878dc806c080018d514d34804a080b66f001a488024080004726c780801e16079c01ae0520f8009642363c004eb50920028e,
  0x2a92ac003c080928d00f294801e0a0488007a3e071c06240798ac003608358a500008080240ca358002e0820e1900029480489d782c0026108b00003c032348000a080026508253c8030080bbf7000f0c802057784400640801f9d011094802a08117310007c8801e08000c5080034701689d003010df4c0012080dab30003a88092080a44d009f1c8112080011b080027702ac3101e224d3e401380470fc017203b1d8001e0802e6f0934ec803cb71c140048080cff70004a482c60800e570019e8810c615ed0001a0ceccc0028080085306a9ec800c643c140002078f10001c080033703b448802630a2ac003c0800a131180c4800a7ea500012808013eb294c1080ae0872fc0036071a58002e13f944000c26523c00e66416f800940808891001380800c0800e7d039738806e9c7c3c00d6407e2005a00c3de000a4,
  0x800083080015d0ea30d01042d25340088083cd3700029480cc01b0cc012208055c90002e084740815b47000928806003d978000c3006200030080357b011e40803a080040901812c801a048d180022080fb2d0019d4803c223b3c00068c5e300026080051101636c803c046ae4001206c638003a087d935000174806608002810b0748800c080021d024ab08030080a1870033908018080001f0fc480806c080002f08000c5bfc089008a047f7c008c0fd534003a080460101d65885224b82440026208988005221fd14001a0804417000860800a28cefc000e09e5c0b000010806408342130008888062080044f004f4c81600805461000954803c080066501c8e480080803517035f84803007172c000a080358d0136f8804847a3d80026080184301031c811e36c5d000e00408b000160801d3f00af8c8050080135d06890c80720f1060007208029bf02339c80660668f0000a,
  0x7698c000e1ba1f0000a11f57400da08019b112b4988030081bd6f0007e880482dbb5800c61e110c000c1421d40004080247d023ff4801a2a30c80046100001f433bcc806c160cd400aa09b600005a0659fc016e08024dd018c50843e080b087005c6c807c0978cc003c04542c0036085ce250000a880483cccd800660804db3000d148074083603100022c80c478489c000669924000120803cd101b66c805a080e98f000e28807808003010636d8804a080112700da74801c0e8b0c005a08001e7017d18805408049d3028a1080180800a67006420802c08007e106e8288066080006d080009d02a1c50046a75e30003803f20000a83c727000e8080002b05fbe0800c27226800c00913c5900001880300801223001cc8804e0802cdb0b43fc804a101818000408003df0adfd0800c0a6ab8002a5a74dc001a08000ad043970803c42188800e2,
  0x8001f7047f40803008002b3028b60800607f8fc004208053b90013b0800e07453c0036080364d0019488010081e6fd0000a8801208046c900162c802a080029517391080062a01d400c608038e30010f880e0081780700009881aa0803db5003164829e1e1db8007a080020b010c0c80481a806c002e080014b0176e8800c08157c30031b08012173fc40074080013d00babc803c2d473c001c081124f0008dc80bc42287c025203cec800f6080116f00b75c80120a2758003408016d30e97008036080d28300069c801802a39c00a408081bb000c7c802e08001c10c3e40800e080004f080040f09634d40580e0fc40044080266900118c81d808208210010a4803e049c400052d49c94003c080e2af004c1485000da0ec00220824a33000120800c0df458000c2956b0001a08774770000bc800c080417b04f36c807008002c5011484800609fa0800de080094f2f0f1c801434b23c0094,
  0x29e2480024080006504344080440801181007d4880160816e71002b5c80320804307000578805408000591ef080804c08003a904a178804a75842c00180801525000b14803c036154008208017d5010db8800c080016706bfd0800c080dc99001b78805c0899641000040805e08000b567b0fc80020802737000a0080820802a830320dc808a0801ebb00de48800c080047f099b108078ba2ca000800802b4b004ee0831841d890003c080037102ac38808204815c00183f813c00bc0ff61400520967c800429abc6c006208072b301d4a082220a9a3c001c0807edf0067a48006082513f0004f8803c0800e1701b96080540800469435b58803e0802e0300232480780801e4f00082481260801ea1003a4080c00800dcd031240808e9628bc0060080010f08001f30594cd001a25b1f00010080777101b3f08054137868004e0b15ac03500800e09163b2c801807e08c002208003f50a5828803224f93400ca,
  0x1e4f20003209d174001e083186b000080804c66cdc8006c080009d024ff080c0080091d080790803c0807d3b001308805009e7d650000088004082818f00093080560801bbf17df14807e028348004008043f9000e2880da08951170000ac819c6d7ba404140d93a401bc04be64001402113400060801b8302acf88016081e5b1000384803e08031db000b208006038d3400700800be9492384800e08061c7000d88801808000a708002e3025e99005408004eb500200804c05a82800328d118c00c00800125080018d012d7d003033ddd40070080010d74cb74802008008f9090d7c806c080010f02966c8016080a7ed000300800632fa540038080281b000dc480b4080159700efa4800609691000129045bc00060826d25000260804252e0f401fe32726003be04881c03f808e16230000348022097a1000840b4d9800120801025004b6c80320804eb3007d20802e0805dd3005d9c801e,
  0x952f0005a08058150038e480460801eef0454b080020b963c00040261b4003211ab600006b9ef940010091659900003c80260800071d59fb8800c0834f5700037080480c6bc00010,
]

theorem S0 : RSFrame.seg 52999584000000 52999584997772 0x410400000110500114000114510000414414014551555504015455515555555554514555555555555554514515555555555555555554515555555514554555555555555555555555554415515555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999583991808 0x0 D0 7607 = true := by decide +kernel

theorem F : RSFrame.finOK 52999584000000 52999585000000 52999584997772 0x410400000110500114000114510000414414014551555504015455515555555554514555555555555554514515555555555555555554515555555514554555555555555555555555554415515555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999584 * 1000000 ≤ n → n < 52999585 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999584000000 52999583991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999584 <= b) (hhi : b < 52999585) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999584 52999585 RSData.cov b hb hlo hhi
