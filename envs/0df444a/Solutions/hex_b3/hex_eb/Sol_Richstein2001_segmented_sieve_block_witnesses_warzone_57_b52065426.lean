-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065426
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:48.982715+00:00
-- url     : https://prove2.me/submissions/ecfbc6e1-a1f4-4f91-a5c4-d32b77e8b156

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065426. Every even n in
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
  0x87327900007880362447ac007408027c50327bc805a08059f5012ac0805201d4cc0002080097111f9c8804c080187f1fe000800e08370b5000304801e791e480046080028d005b8c80ea080074f0024d880021db47400d601b16800260800b5d13af0c80a83d6bd4005820c1fc004a089818000a08014cb027e0480200800853001ba48024094a5c005a0808ecf000a7880160806943007524835408e50c05220802653005c1080489027c0003c080148d0412f88008082bcd3000098800a080033507161c80860802a25006fc8803a6f1b0c0020cdd824002a840890002402fa58000a0800a7b5283fc803c02f79c003e08e6edb000040804e95796400360802467009c88801c080009d08001c1228481001a080096b16117c8090080023b0201f4806608ef6cf00002080180800ddb018410800a0824c1700015c800260ba58000c070a000042631534000a080063d0529c89638,
  0x8135e50005f080c60800ceb0047b480e20803fe9000840801a08000b308000e901cc3d002803ff84001e080099b0384008014080d56500093880dc0801795033360802608127a90003448334080098500273c8002033838003604519400060b5090007c08076db0014588056048bd40070198cfc000808030cb00088480a008131c5003264806c0805da9000e0481820647c0005a13e40401668f0640010215203400fc0802fd100e61c808a08002573eb2f08020be3fd0003404207800e408000350621c0812208023ef000e4481f2080a0f1000cf8801cca7520000208074890081c480182c30d400240727cc002a082c143000170808856e800000c0afcf8001495c2c000be4ce03c000213dcc0001c0800b1b3f4968800c08002e318e2b08084798d38000e080d7b1000aac800608005cb74f4408004080006507ecd882a82d563805ce126da40042,
  0x80328d00247087e0090e62f00001080ba0805a5b00a7fc803a084f1800388a3f2800188111f80012080173300995c804004acdc001a084a959000190806c0eea1800160800da307c61480440831ec70001ac80280805d05014004800e028cb80010075768001e080353b01cfa4800e0808dd9003b80800a44475c0032080060d0559e88046080073735c3648032080049d03bc488010083b380006080009701ad0c8018104afc0018081541f00011481d46180b400a20801357032520815c757308003e0801a69071b3484de0800d0f05a570803c080039700c888802a080082383b8b4805471b2b4006e0808be100602080187478f001080874b87000020801008001fd02b500800e08063e900091480600801bd9000a24801e3037d8000c159050003c1c89c80028180000508000359037f900200fd798006c0266b00012569bdc0036080035f0186e080121c13bc0096,
  0x42e70034e0800c9115e2ec808a0768600014934618000c080876b0033a0809c08468fb0004d88012045c1c01260404a800120e98040016082f14100040880780f9b5800620801ab10016e48028080006b067ee480140805b010015a4806c08001c96c5eac80160fc648004408006fd2e0b708018080001d949600801c055848001272a9ec008403654c0032207b78006c19d620020408011ef022018810008003ad05a16880aa0802b5500c6ac832e53cbf802120800611009b4480541dd124001639e310002c080a187000268807608005ad2facfc801404ced4002e01d1d8002c08005950031d080340800be118ecb88006080074b5790cc808a061ed8000208004813301e480360800b233668d88046080091d003f6c806c0800e8f00342c809e02226800940655b0004808002e70189c0802ab59c5c00140b99bc00060433480054,
  0x804bf70067a08042080249b00116c80041bb4b400720805afb000db0810a5d0d940144080075700405481da08029d7002aa08010080058f00b940806e08052a500b89480364d8048009c08000a302d7c0805a080a8fd001b4c804c09e8f9900000c801e938f8800060800eef011db481f8487df401f2080dea10059b88048080026501f0f88054080c7e1007e6080500840595000200800a0325740066080006d08000b502c2e1005008002cf01748080584a45d0011c08444590001a8815a08027d1000aa4825a08128a5000cd0801c0800223030558805025dff8000608107ef0008ec807e0800a7b118c308034088d0170000a8800234e80c003605c4c800660baacc001e0800d2d35a89080180801147000f40804008013c300324080e00800d8554d00081d4080195b000c5880044e4230008a9ac53c001a0800c5b12903880cc08049e500233080dc08087710068e880122903c4001e0802ecd0007f880b41ade700210,
  0x31ed8005008009c700e66880f6a8d6f40046080015d27e7c0806c6b155800080502a800340df71000420844740096082af01000cc0803880e5b001860717ac033008001f702a7c48192080241900074080ac08010690159d8801808030c7001e18802a0805a11005604800835f07400160206e800680808215000238801c08008f901d8e0802a095ff4005602de6000b20368ac0054084d6170001d48062086d4bd000050810c08109d50002288272086f83f0000c4803a38d960000811d91000183805a00024100000d080006b3bbbb9000407d5b0038a11943c0108052be40032050d380006543ea4001c0800a9303f4a480021c2a00003c080790100089880340800b150f642080060802ec300759c80fc08001d3257664804408006f704888480220809d6100495080e41a083802760800119080070901674d00d40b85ac001e026d88000c,
  0x802eeb004afc801c23ffc4000608225c5000120804a08013bb0798948042231ea803ac25cb90000c48442800b60c8eb40012024d880076082c8c000e0800ab505e30080be01aed4024e0800b03001aa88264081bab1000c208028264c300024081d341001ba88030080276b0023588020080011b053548801e0800c8900526c804e09c17d700001080100415b0001228311c00440801a1700517c800a08001f780d81080080351e0001e0866fc009a2db37004ce0424a400061633680024518ac0003205707c005801d64c0096081a4e3001080802a03fd140012080022d017e3880c60800265d4450480147daba4005408091f1001eac80e2080021d81d5a8804e0805e2d000504801a08038330016b88096080357d058b5c8028080056502a8ac804e01d400001a37cd2c001e034510002a058cb4008a08021af092a088028,
  0x802ba9013a0c8012080094d1e39808096080080548646c81260808803001da885ec080398304af108050c2c77000280fb7c000088d53900034080014b035ef8800e01e194005408021e90064f48010080d591000414801a08007d300d430803437a32800ba080e9d70036cc801822074c000637a8c8009c0800bb900e8e0802608038c9002894805a080016f1d012080ca0626640074087f82b000064801201f0c000220828a8d0004d4800208009e3021128809c038cc0001861f33000120245bc006a0fde480074080065b01ed10802208002870314c482b808012c13a0d4c801a25334800124f94a40018735dc40030be201c0340080de5b00051c809c080011b05280c800e085a4a50001c0801c080169302a0a88054080008308000b52d0121010a080001d195e2480a003cd5c009608000610578a08020080089b300760806ab6a18c0014233be4003601b3e8002a,
  0x11c84000460801a350086f48014084656d0003a4808a080064d009b0880480800527011038803a0802e3300140480740805437001e1c80881359b4036e2410a0008e0777e400082b1a2c00468bcdb8003c3af35000020801bc5002294800444e644001e0800ab5005418806e08003012cc7bc80040802359017d6c80f808001a50087dc801c0899b7100009c8074080010f01a08480ee1e26b801b0078c18021c044dc0002c08008330a68288022bdec340012080003b3c4380801e0804819002b5c8008066b540018084f58900004c8012113320004609342c00660800065124758806208055e7010f54804e08053b9000ef8800c49769000460807973000bf480c20800ae70cef00809c05d54800400800b290059b8800e187b8c003409414c000817b66c001818fe3c001e16bf38003008000df0b6f08801807b398007217a8bc0018,
  0x809de700bcdc80180801af30008f480bc08028f702dd34801e167060005a4839ec0016080090500e1c08030882de0001209f7a3d00000c8050081a61d0000bc80242bf42c00a6080467b000f78801408000ef33c7a08072081fe59000b5c806a0251e8006c085bf0004808001b705ba40803e19e0d4026208086d1007b0080c80813435000890800a08081050002348032bdf2f8003c021b8000c603dd74046c7866b4009e059f600072083589d0001e48078080144d0131d48040952b3c00240f491400060800ceb0028c88008080032bdb6b788036ae845c00461ac550002008001f70465b080460800a490e89ec80120800ac1bc2ec08048080023901e8d0800e2d0e2c000a0800049033a80803c080715d01ae3883a4080029304aec0801c080ded10001f880380818c170010d8800a253d94005496ea84000e080079f011cc08076080a2470014dc801e080046900d638802c,
  0x80065301037482240800ae71700bc8060080594d0010348006c05dc8004009ed4f500001880140800b2d001a60800a47f8a400f0080035919e864807208aeab10000488024080042703b7c080740800eef004088800a0817f9f0000b48002080ff850004c08012091cc4b00001480340800239018b948014080f80b0001c4800c25629400f003373c004001c5e40450030504012e08009770017c880640208b000140862e13000088803a26cc040014081b86500018480d0022bb400a802dd8c01bc85a694001406d74400662a4150007208115f100020c80103592a4000e08048cd0004d080060bf12e9000004804e080269b007f18811406064000d20801025011d0480480800a6177e9e48016473b20004208016cf00e0f480720805261003eb8800812cc080004080569b00dce0801e2bfe2406fe175eb8009a71d6cc001a02f240001e080080f004e948040,
  0x8581c5000140805818657000b4080064772d9988014083775f000200802ea49784004a873d700064023ad80122a6d9bc00160803c2904d328802a080b4f700069c81380800397033d2c804a080b7cb00928080240800ae506fc588004071550004802efe000268b8104003c08590cb0000d4806a01ce18000e0800a750016f480648e69a400b60474c80210080bd19002d38829801b10800020805dd700088c8040050d3c0002b14ea0001c2fcfb8001a08011a500142480060800c77456118800a08000e5036a74804a080115901fc40815a0c1e6c0432080114505fd78806c08005db77f2b0803008002510ebb908008049820002809158ad000030800209569350000148018191614005e08d4afb00006080601d8f2000740802d71000578801c1bd4400002177f64001e08005d17f9900807c019b48001a03efe400904601d4004c,
  0x1bdb8000d0080008b08000e30596a1003c080002b080009d06c8b90036081741900084c808027064c00b2080004304bac880180800d3d00988884c4087ef55000020809a08097430007d4800c08631cf00003c804e44479800060bee3c00240292d4005002092c000408114eb00015c807e08000e5282300802c040c28000a04ce8400380803f0b00e68c80360800679079b88800428bc3000727cb72c0084bdbacc0012ced120004e07a4cc002a0637b0001e0823fc900014480389090440078282c8c00c005d30400365b5898003a75e844001abf5d80000c0800e0928d45880226d41840054081afc500036c802c497bdc008a080206500307084e401c12801703e49c80022042534001a098cb0005a0805e8b0016e480ca08003df0f4cf8802408016390760e080500871027000040803c0b1bc8002e08018fd012edc8056,
  0x8008cb0110e88020741878029e0861d4700003c837420e24401722542b0020c01fe68007801cd08000636c7b4001c7c9b3c005a0802e5b000ab080249396d8002c0d0d300006d2c5d40028707454000c0800e57008dcc808a08006f1059dd8800e677af40070080023362d21c8014080155f0047ec807e078e38003c064910012001b1f0007c08001af01aad8850c0818f37000bc082701a7e200142080019903fad4800c0818587001e0c804408011d71d7b448004080067f007dac801825c854002a081581d0000f0801e080073700c15c800e089bad90000f880120abb7400240800f4f04dc0c80405e87d400842cb34400680332ec0066042928001608062d70104348020021424004e02f140003aa259f4003c6d8d8c003208000b308003a1023e11005801f7400020080112700cd0080580804f670014108068,
  0x8017f30053c0803a0800277061dac80860801981031b40802808009250038d08030080018d123810817c082ad9f00039883a2097694007008019790020ac803c0816b170000fc803e08003fd133b80806082e4c0001c080073700586880500800fad0136d880d8972898013e0802d4d0005a4800a2eca2800240800e59090c60801a04c7540036045dc000160805b2b012e1c8008082b8710006ec8018622afc01060ba7c8004e08127fd000324809c080189b00ed84801808009d90034148024080075500405c803c0801edd000c2482f4080014b31047c84702e54b401f6080116f184bf080bc0285c800363d3274009a0800be9001548800e0825a8700007c801c08000613ae0e480140800c0702be1c803c08010af01d27c800a08005b36ad79080140476a8001c08009c70088508056221894003a0279900044080026b0a2f5880183404d800100800869018c18807808001b10215e88020080006b0ade488088,
  0x5b0990002808003d700684080180800a31275c10801a083c7a500004c8022080795d000858807e1a4624001e080082306c3608006080017f00fa148014080f9a900454c80520833e990000d8807806e1a80006019be4006008000c1018d5c8030080005904737c802a03e92800b008013d515b7888106020b14001403f5ec001e080adc300312883960805efd000f64806408006b903ac14805a081aa290005a08026080c8ef00781c805208018b90020d080180800d81149e8080300800137029be082000805c4b000fe08118080264b0005d080140800b1b037688805e04a07c006e0800959022930802e082250500024c800e3fb7f8002e12057c003864891c003008025f702fcd48318080015d080036d01e2bd008a023e78008808018a7001758801208004490baabc8024362f1c002a13d9b801d4484fb000421994c4005403a7ac000e080048108d3b8c01e080c77300067480ba05fb88000c,
  0x80092f042d8080b008002e319aea0804602a36c005c0813d9b0003d4805e0dc3e0033e28876c01c20801c3301e9e0807e02c18c00124fb200004c0803aa901e97880120a9f94700000c802a05c6d0003603b1fc002a0803215000690800c144d38000c8cb800004e0826ccb0004a4801a08003fb15c370800a47f13c001a1feff80162283d44034808000df0fec8480220b6cd00012080002905b98c800804f71400340800c770a7a6c801421c49c00040800305068f1c807808058730023048018be2ce4002a080023b1167f0800c080032b004668803856aa88000410000972c0580802a080071f007b54809e17e430001c0800b89634ae88008089312b000038802e081f9630011ac8036c971a000240c4128007e0800493a94034801e0800dfd70dfa0817c080c6650007a8825208012b903d3fc812c16f7d4021608061910016c080522ab2140086,
  0x800eb900271c80340800a99017afc80e40800c07001e2480aa51080800160800265080028d00d05d002c2eb8cc00400800e4b0172bc82c012448c02a647a1a8001c080130700f090800e080103f5405448142026310003c080b7f50038e88206080076d0fb8fc80e820a624005408002d7710c7c80540801ce105c28c805c1217840010080002b0759cc802a08001af07b8a080600800175012d20801403f20800644d3130003c01c068000660e9f4000e080166d294a30801e02d764002a080041b00be00800aadb52400809467d4001eb3855000780800fa70022c0801e7c302400dc080100f00282c8138080161900120c81700ef29c007c0807e01005ea4806008006493aa16c807a6d6190028008002e7016e9080141282e8003c04d8f0000a031ac4006e0854ec9000140803001a5a000540800d3d00f8388024080085f018e3080880845a00030,
  0x80157f2d903c80b00800b6f00ef3c805a0babf0000402d738000e07b704002803e55c0042080078b2052a88038080099b0024f8811e0288fc006c087581b000024805608002a5007bc883dc066db0004808001bb02cf4080c6080039700c804811a0801763012180802602053c001e1eec08004e08bbceb000014800a09fb28000c080217d01599080380801c190029c0800a08131b3002afc80060805d790010208146080a2bb00c724824c0801c2b000be4807208023c9000f588214080026b0164d080560800a3d001acc80ac081ac290001ec802608008f5082fa0802802de100020342130003c08002a1051de88028080974900019880d208005db980e448008082446300017c808a0b890001b401d0b800ae20b07400d20922f800365517b400b4080184d015834801e0806593002748800c0801e07061b30801837b9c000022bf1ec001e0dac00000a080368b04ca048008,
  0xb5287c000c08000890558e480380c7bced000004802eab730800600802e3300b92880cc395f40000608001b700a104818e08081430019188006080551b02ff24802808002e3005c3480146987d400a00b55b4032a08001d300858082c008500000640807d75001d288018be68a80078538ae8004408006d32e1ad080163eb44c000208017f5117d60801e080319f0030bc803c080269b00278c809a080061f0027a8803e0870e6b00015480d20800101080023904116900840a58500028040800006603ff3c002608000ad08001d307548900601ac378001e080201b02800c805e04d370006e1984cc016021ff3c045688bca800e00aa1c801240807f39005be0807a0b4e44000a080002b875a488032080804b009f9480300803d0d0006a48028080224f0cde9c800e0465f8008808000b30c4428813a033b14004e0803d37004478801203451c00700800043054e048060,
  0x30ef3c007c01f104006608017e90052b08018080001f0afd40803208018490101d4802808018a708dad480320801127016fd8802e08009c7b25d8c80a8081325b0002f480501329440046087870100003080805004b0012ab03b2c00b0234c4c013e1cdd200186d77acc01ea4e42c002d0080109d13ed20801208af0c00800e7fd400480808bdb00420480220d76580030080037700aea8800218fcec0028080079f61149c801a080074f1093c0804608013ed3a848c800c7d44bc00200802309003d648054080f8f9004f5480780864d630000348010080064d002e14800e0800aab2c36a880be08032cb05e20c81ee27a7f0014808007d302fb20829c02b9b80276080c2a700189480600803c4300cd9480d808375c00782d184c000408007790073d48012039cf000420983ac001e0226b0003608016ed032a2480140800b030136fc809608000651efe30803a,
  0x607e1400a208006114cb3a0800408007eb0089b880245c0fd00002080462700091c807e6e3a100010080028d08003a100fd510006021f840044080020907433c80221f3d2800242e02f0019208002c503186c846a02c678012a08f2f09000054826402108400027ba6b80012080037308003d700431d00480f24ac000c01d3b4005e01c7d0009808020290ee480800a081fbaf000b04800c080398306faec800237ab30003c0800be90223e88010635358002ab67b0400020835e250000e08058080087101cd70801a0b8fcfb00000480242fd7ac001e08008050119088030353cd800460800f952c0c3480440801f9904c39c80183208e4001c08085d5000264813808136ab000504818c7d687402b4080244d02232480240ecb0c006008072fd002b9c80b40800ed100590c81f2080062f097d688064080c64f000570807805f6a001ac0860d5700011880220431940068,
  0x800065080017b14752d004e080040f225128801c08089630001b0809c12ba48000e09b3a40022043d8800303d5d38008408013c3052d1080f2080a39f0048dc803c0c76447000004807e08028ed001798804608001f78dc96c80a42593f4041408a3aab00001c81d20800ef9015eb8801808220c30000a880b6317d7400523b91a800801652d8005808000e902d0d880c0088c98002007c3b8004e0802db5003a0c808a230608000a080528101704c8084080634100191480b4080016108006cd00dfd50096096258003208001b7080026b00c79d005a330c7000180800191102d008018d7c690002810a280002c2fa35801d40807dfb010b8082b0080052f0211e0803c0c7db8002a080c6f1000294801208022bd008730846408088a5001dc8801001a238003601fc14002a080dcd3006a38801427d4200006080505300521c810608016af024a38800c024750006208086d700025c8024,
  0x906cc0014041b64002a08067030118288054c79c90003010115000309faab000120806cfd00787c8006080cf4d001de0802407f558000c5ebe00002a10f4bc004e080064d6d5170801e0fecbc001263d2b00016c30ad4008a0802209066990802c26cba801120800d8704278c80240828b8f0000fc80140800c910d822c80400800b15004c7480360842e4d00013880a8080083f0028c88008080353b0395688018080bcab0010e8809c08010bb00f310801e08020b10b3bc480d82e5cf4003a08457ab00015080260ba5a40004080028100fbac809c0b700c00b60810a0f000478866a080224b012dbc8140074d140072062e400066080036d06df248034a61a240006b37600000208001cd25b5fc803c0801c3300634c80160801cf9069798803e08003734bf6148010080357d0321cc800e080504700e360800404b0d8007a0200bc00b20807e61011340800e,
  0x345fc0010808018430fea908018081d8390009008024693678000e08001a3050cb480340272dc005a080429d001c80800e08030cb0026bc8042080a5290054a08006080122b000eec802a0800e9b3aee80801e5697c400120800b93002120803c0b8a3800180800611195b0880b80800abd18c58881be0c9404039608016c31dae6082a6080152b00242c8012036710003408038c50759188014080ebab001ae0804e080576d01fa8c80180800a9902bf9480160824e330000a8802c080082104d890801008000bf021c9080380801bd7000c80801651164400a80804643000a1480200802be70026ec80580802e5b00201c800c851094006c08031f70970a4806c0da61c001814057400240800061038de480480f95c400182e81ec0008080bd61000494802ea26fd800d2034194018c080a17d00078c80920800cf709864880d06bbf080006084e27100015c874a01e25800720803a6303063c8018,
  0xe013c001e83ddf800180800cb9002568801a2faa940028082f40d00012c815817114c003a080f547000120803e0811bdf00068c8004080047f08685c800206e708002803c8e8000c08103cd000150801a0801d990021dc80240606ac00220800b11459810807e0848b710001d4806001db8c0072080371b0005d080300801021003e10800820aee0001608003df040adc80060809a1b002ec8800e353434004eb0e690005208002bd00a2b480a80800a976ccc6c804e07e1e0027608298750000848162080a795006e70841a080df730045cc809e0800025080014b1adb010054080bfad0007b880240800a810915508036080059304492c801e0853f530000388072080ebdf0016f48024ae6bd4000610eb9000400d71f0002425c998005408002e70054c0806e0344e4003c05a6d400306710cc00580800a8b0c482480121d19480098080e7d70002088096561ae4014e,
  0xa1450800100800623830fb8802c080025f011bf0809a021294005008020630013e480160aa73000020b37c4010e0800c910019708030080142f07d0f0803611ca4400602bf8f4008408319e10002ec801e329c800028085350002408038dd002c28802008007b502f6988106080518f00255c8020080532300439c8508666abc018c08098c90007d480e006ddcc000a01bf600038098db000be08001a500ccb4801404c544006a0800b47232ed88006080005919fe24800259cd2800102b32a8003208001cf00938c800c0800d3d05e40c800c08039a7000404801621a668000e08003df003c4c8042085bc5b00018880b4080025905a68080061d02cc00163eb3c800020800b8d0142fc80a608037c90007f881e20809ebd00919c801e08026b3001af8855808d658001e080055789e5a4801608008690089a080060b9b8c00061043b8004e7e963c015c,
  0xca7c3d000004801008000bf09e034800c0842cdd00045c804e080002b0fb0b8803008002a504fa58810a019acc00ae080298f0392788136040bcc01b8252cac000c5792d400f4080393d00f2f4801a01ddf8003c18a100001e0631dc00220815c41000180802c0800277080044300db690372864fac00b4029324000408004bd00fe7c807e08006a1296508800c0800287094a4080421ba98c001e080021d13e000800e0801ca300b434805208050ef0216c080720e643c00060896df300003080780802f0b0029a080544900680038294e7800300802875000f5880b48b6880006643d2cc0028622bfc0014080051108008ef00352d00102af33c0036080016f1e5fd081a008000c708002ab06545101a203bd9c058e08008e90042908020025a500016080033d0149ac800875089c001608368bf00046880320800cc702732c801803fc4c001e13c8f8009a0802f0501506c803e,
  0x4a4e0003c0272980010080025f015258800e0e67dc004c06c84c002c0a93dc00ae0802e9d00c8e0802a084f39100004480760800515053760804208019fd0079bc81f80909ae900005482be4b1b9000080801bc5055de0804893a3d001ea0802ae3004df4803c05dbac002c081b3ad0001c480a281e7280012097b0400400808f2d00162c801208000e9017ca0802a08344470000fc802608000a724b6c0802a021c0400d84115b4003c080021d03db4c802208019ed02fa008014085b19f000218800c080023b080047f0089c100360800ed10d813c80600463c40006476a580096080705700166c8036191cb00010080563300483080c80801e1716fe408270090b023000020819808000610a21f080300805b79003610801808053ff007ae0802e08001b702de4c807805184c001208001a3060930803e080051701fb44801e08020ff018e98801c080223900eac0801a080dfc3000314808808000c1096ce48068,
  0x8031ff01f37880ba08012df0ab93480a80806493005764803a080356f00159080c808001f3080044901202100040800eef136ba88018087f48004a085831900013c802a0800b2302bf0080be0805db902b794810801e11400a470d9a4003a0bc778023a01c854024c0800a5700777c81fa08258650009c8804e080067900500c802e0800199080028d00c9c1002008000b5080043f035981001e083dbc50001048040080009701f53c800804b50c002a0837cab0007a0803a080036d02073c80080800aed03514c803c38758400522f8a40000806f950000408006fb00c0488096083263f000144809e01f9c0008a080378d033dc4821a08114d3002ce8801a080d65d00130480047344e400ba0801a2100cb88803c080246700165080188818200014080042d1f2238801009aa2800aa030d9c00f65a926801301e184801dc080049301270080dc32fd48003c064b900096055974005a1b05d00008,
  0x593b00058080116f0032a080660a4058f00000c8032080036d3bc4b0815a08001e7080023b008d3d004a20c468008a149b3c001c0b7fb400062def7000140821080024081c7330000a0806408009a30147a8805409f1b000246b5f08001803f16800140236b00082080153d003bf4800e08567d1000130804008002cf08259080021c538c005e080034715ed3080f2058ebc00de0800185d2a4f08160dba05003bc0858b8015c0800c310258e08088bd873000260f6cec0034981e7c002608007f7036f5081680819d05001580803a08008ad7680cc804a14dfc8003a2f32a4003c08013af00147c800607cc80001a08002ef03898480040803e05028d1c802402549400360932721000030807807cf20006808019930091d0805a11d65c0052780cd80038273e18005e21d17c004e080187109963080c6d539b4009e,
  0xac590002c080f9b9005a6880780807dd5000698806608a0f1500008c800c08068d10034fc800c541d8c002270ced8007e121ddc02c401e414037203de6000420857ee300003c80660801e8f008d3080420bdc6c00140809e2d0013f4806074ae5c001208007c96f7cc0815a0800b2d00753c80ea06d9380012085218700003c80300802f1100876c800ca5f744003eb4dba0004c15bb3800b0080b69b0005388012976484003c08024fb00b7a48030039314005a01c138004e080ce7d00034480240800cb58ce24c801e082ae2f00047880966acbbc003041ab9c000a080004f080005914f62900384d0c08002a20c254000a03dfe0000208007457f125480602210ec005a080020b3c5408809a08020e70ac164800243361000ae091c3c00d208003df09f85085c8080006b02cbe0803c058a88000e359e4c001c08000e307f65c8002,
  0x8157a50007c880060804ed7001d648036080195b0fe1c0802001d8000046082825f000aa4804208005d50069f080c80800f4324bda0805205d5dc002608005cfc69350803a080352d05f7b4800c685704001e4298e8003c08028db00843080200800e09008f308082046914005a01a2c800144440b00010080004908000534895110068080fa990001a0802e08075a10019d4805c1be11c000a080e2190044e8806208003a90146ec802a080006748b7a080585e143000ea05cebc013808026ef01aebc84922c0c2801f802a8e8000cc9fcc000a408010030e9308800408001d35ac570807472e8d80012080018d042f4c805a01d8700006080357d0005d48048793ed4000c080c3ad000164803a080205f110aa8800e2abdec004008062530179dc808c8d9454000c08004691dc4648012080143b238148802a02eff40018081cde70010e480403e52fc002c2283ec0016,
  0x8023bf0015c4800402d00c0038080033511a3ac804c0538ec0006088d75100007880b62a5edc003417ed04000608019c70c15488002080eeab000254800c06b70401980801e0108f89482461000007a6ded080823c4c1400360801b2f034b0080540800dc90072a8801e08012790041ac809cd3419c0054080220f000abc804208011c3050748800c08000136cf2a0801818d830005a0802ce3008d9c801e080ed590001808030020be00008025670000c560ca80052080181313586481080802ed300642c809c080079d09a71c804441669c004c095b5c003608002d7142680809804d690015a5d521400200800cf100fbe4801c10b86400447a104400220801c3d000b88801e080289f01c16480d237e348004408044db000410806c090e180070818508006e9332e4001c0804963000dec8254081362100028c8378d17f9401b00814323001cdc803a,
  0x80546d00d84c803408023290126b4801419d02400c4183c9c0044028cc4000608016b5001d98801e0801a6b00169c804c0801d7503bb14804e0803e2f00397880420805fd5001404805a0801039027e40818214ac1c0154080036d00cd8c80021d47d0004c081b9eb0000d8803c0800ab506168080fe030ae40006d16e580034522c9000a20845a85000054808a02c26801ec149ee000c0c42720015805f63000460801a35000dbc80981af57c00180c6a3cb000004800603e1980018745778001e080263500151480f6021520007203f694007605337000424e46440294080d1710006fc80fc0804261001d4c80f8080058f236f5c801e064840002808010790abcf0800c281ce8000e0801ad500a9f4801e046c00004e03d9340024080098f7d924c800a0807b0100268880cc034050025a12ebc4005a08022390011388162,
  0x54ba600014020a6800340800905002a9080d2080465d006bc4808c01e34c019815c9140292080004f05640080cc0803b9b045798802c0ffa300054aa96980030bcca2800180624e800460339cc0044036ae400420800259019cc080100284a00012080fa1300018c80240800eb1004d3480381760cc0004080f69b000444805008cf18d00002c8174349874036624a88800ee0800cb90117b4803c080988700183c807407445c024c7812a40066083038300009880283b0dd800500800779b471c8c022ac62240024080c905001b9c8140032a0400640801fd300126c802408001cd01b8dc805cc892dc001019866c003821dfc40010368f9400360863a6d0000488044081d4730000e0800a05a42c0080046d840028021e9400ae0818d73001aa0803c08e32130000188164080059300686083e8080044f007350803e,
  0x83afbd000058805ac7545401500800c5b2c9ffc837e07595800040904b0000e08001fd0800265016e4d005a0800841293020803c08090df00d658804608296c300015c8032040f18003a08029f30007448018080015b032cf481580805d13000904806408002e301a544801a08349eb00017880580800c73144f788012080fd2b0007bc81f8198c54006c0801cb7003e0480060a1ac0002a04572c0084af5bdc01e20270a0008a69ce14004e080727700073080a0080067905997080d4177b4800a208014712b4bb480362b70f800c00801ff3015838816c0804c57017d00800808035d5072d10803c0806b95002818800a08007cf0066b48092893840000c080042513788880f008a81800d0629988001a1a9c9c002e08027af0126d880840849f3d00003080085000002c8ea60c01c080b141000588804211172c008a080244d002b50824e08006830363c4801208005510048d08004085309f00004880e4,
  0x1200a4034008006f701944c8032730f78005a02e0f400121bcc7000280800035080015b0ecbe10002080010f51f5a4800a082b2890007f88032080d98b001d248040c84f0c001a2e103001f2080d6d90046e4825808035510064c4825208007510033c8801c080001708000e912da41001208003fb012e34800e0804e85000e008052092f8ed00000c800608602210000f080a80800071024000806008002e31c0a4080261c4464006a08006a102eaa08024080ee67000498800e1d59f400a639b8b0001a080010d47569480301c004c00400800ceb019d4c80020802029001588803ac548ac000c080302300494480147905bc00941c4afc008401e324002608001df08c818803a08000bf22eda4801208001eb00d77080060d9554005608008050033688066080d21700567481de0804eb5005eb0803208005f300422c809a0803b4506751880e4080210d005310806008001f701a730803608034bb0034d4803c082054500069c8002,
  0x81635b0001c8803e069154003c082a185000b5480360d9c780010661f98006c08195830001b08048080004f080036d0875a100144aa538002a01b524005a0ecad000480802543000b60801220728c00240800d5503128c8016b734c8009608001eb0af8fc8096277590009008001fd02d8d0824e08004cd00b56c80060800407007058801808be2790000588018ac8da80052080132d0477848054086762100005480060800fb30037508078654f00002a0800649078bac801a0807e6b00063881f80f90e800ee0800295046794808608b05a5000020805a298084038e0800655003150812804088000460ad994003c08001677f899c800c55be1c000c15a65c004408037f30007cc80520bc7600026bb575400dc082509700060c804e08002410499808008080279507615080480800bb90285a0801c0370380024206ee0006275a80400460801efd01d9d08092,
  0xe5c68000e0b47fc00546cdbdc00461285080060049698001e0800445009384800808027b9071014800608021b502c210800608025bd0554bc8094080017f009e4c803c080051707e6fc80300ce70c001808028bd0006b480560d671800fc08003fb06f43080522b163400140800ce3289604806a846570002c02b4c8003a084294d00011480480df02c00625a1c30020e07a52c033e6bfc9802705612a800cad084bc0024080020939b214802c494a6400e20802e39000d20802a0b712c0020335e1c001c080112d01a13c8030081f46f0014dc801e9fd6980020080326f007e98800a0804f850016d480080800b93651f44804e080d21f003058805adabcfc005208000a708001c90b45a1001e083469100012c8008080026bcade6c802a0800119015e008052122db4001e1800007080010144892101ce0800c1141c07c81680802c8101529484c81377b4010e,
  0x5ba1c004e08032a7001ae88006032bd4005c08056b1000c94809005dde400540d0bdc009c08364d30000f48018080116f000f04800a0803c29054ff0801e080010106105c802a0804e05000d20801e080c707000654801e19f398000caff0b0001e0800bb7001614801a05e820003401ebb800c608014b100b76c838403600c0432269340007434a66800b40803ad5016190802a08000c10216c480340802b4f010a6480080802c0f08b31c8040080c4570019448012080015b578d00802a0806f3d001f14805a0800de5001098808c0803445022d20800602a274007c638c7c000e08001c9172040802a2000005a01f3c80340801a1708e05c80020581000006080079f022c7c808e0801ae303553880080801da50007a880280800511048828803608036370033e480960800251700f20808c0a275800d216561403000803eff00073482fa4b4810011226f4fc002a47f38800f0,
  0x216fc003813865c0046977778002008005d1002668803c0979b7b000010801603b73c0012947c400048105b10001278eb2c003c0809ca30008dc801a4eec200262106014069c08005998343fc802c0804c1b004cb4800408000599e8c2c808408010c1003444802c08072cb00235c8024685c04000c8758f400340d1c34000e6350c000a20579a400360800737009410804e46895c000aa3c0e0003c0600d800b603478400540800fa307447c80281fe6e4000601dc88003c08001370800239046e010030080269b0047a0807a0310840036080021d080038f007541006027f580000405dd080072bc99940026080166907fa0880d2083e36f0002bc869cc70cdc0120080880300c2748030080f70900028c80281d016c001e3ad4c00002080748d0085fc803008027e30079fc809a0802fb3001e1880067b657c0024,
  0x80af6d0065f0802295eadc000c0808891000a8c805c01ab04001c080251300111c803208001c102864080360667b4000605f70800181c4b18012008022e1074fd881ae080002b080003d06eb7504ca0b6c680042081746b0023548006080037396ec1880280800337097d88807801cbd8003208001990100f4804008009eb00c534804a78f6a0001e2152f400420802173003c20801e080042700577c80284989cc0012080004f304bf08042056b2c000c0800d2b01b60c80e008000bf06b9e4803c4a45bc00a0080912701053c804a232d4801ae1ec1ec007e080098f0c45308042082bad7000294802001eea403cc0d08c4021601b2f80174037b40002a030664003c0800d030023d480520800397177750800e03be3c00180c7724001006c9cc007422b28c0028b549ac00300806a3701503c8042024a98000c08006230c6ed08036,
  0x804b1f01f51c803a351150000e91a1940010080013738dccc804e0800d55027e88802a9ee0bc002a0800e2106525080061b170402c602f2a8011a0803dcf01fedc8016080020b523c9880380838a8f000478801e082accd000b0c815a080b573005c288018080e507005ad88024080164f0017a080060800fad13b29480660801163003d988006021ce400180801855001c2c8002100168007c08003df009030803204645c005208001a502122882702d97f801620800ceb086afc803c08007c9006384803c0800f0b1f7f9480389eb8d40030041d040012082417300028080300800fb3005720817e0f0a1404228573e0002e08051f502d57c806e430fe80010081bd010009d8809e0801349001094800a1c9488000e0800f0d11323c80425fefe800248016d000be0800b03a89aa4810202d810001a03557c009c039d9400f4080e56d003f9c8126d430d00020,
  0x403e400400498e400860304b8004c0804f870010b08036c45b04005a094350000c080040708004cf005209008a03c75c000608004bd8ae4a8801808008158b8d98806e08000d305306c80060925a35000020806c0803379003988805259727c00540806c73006b64802a080582b0218b88036080722500b13c80ea1a3b9801220800989003a648046080473901bd68800e0278a400240800d3f0015748006945e18002e080e13100012c803c02583c010e0800bcf27b20880300868b9d0002288020211178002a080154301099c80160801475006f4883c00801f7504fae8807208010f1348e1c810a01eca001d20e559c00680e076400f408018371b4254807e0800e17001d28801a0f364c000c081cbaf0000a480120810a7500075880ea08002a1134c0c803008005815a317c802807617c009c0801a8915ae0c8006080122b00d2308024028fc8008003fe78002a08002f519445c8408,
  0x487a000f4136f9803740801c730045d08034083e95d0001f880180800925001f9880421c9d04006053316c00188494ec0012028620005c080ef93003c88801e080093500223c80ea1c2e18005e075b4c016a0801a2d0039e8801e08498d30000bc81a226f628008c080491f0011b0805a0806983002644804608053e9011bb080c0080f23b0001b0801802e140000c080049d080094d00313900ae14b1ac00c8672c640042080144500d59880464a1d5c000808002a108005db00a73d00ba080175d0636388024082c68f0000a080040808f15001a8880440391f000580800a310b50e0800e05aacc01c208084af000200801c08003e5003b28806e370c9c046808005ad003d04804008093550102b4821824fa5400341d3244004208004430df080803608032cb00342c80480810967000144800811378c00340812ac10002c48032c3abc8002e08002e30726b4801e08000c7023cd0806e,
  0x34478002a0f2a1c0040085d73900018c8012080013301a7008002026a7c00420801c8d075c88805e12f954002408000950e13848050123a7c007c509ba4003008858400c6080059f07a2b080500800de700163081120506c4003c08002b308002ef0082ed005a080001d09b400804e08097c30015fc801a15ec500090080014b0231d08124080029364d838815e0a59d4009c0817fd10001f483fa867f600014080060711d4b880160bb9a40002081e229000268806c08004430061308064081306900304880fcc53d9000020800ac15afdb480040541ec00500803121001f648034080582700a8848030039edc002c19725400240800a57318e44801009c0b4001e1ff980001e08164e700168c801a08089d1000410805402dd5800d60803cd100581481e2a3aa9801cc08030df0702608026080b6a5006c7c8018370d740042080be8d00416080540aba78000c,
  0x8064850019b480d00801b6b0bb9448020086db1f0001cc802831086c000c0800359004d3480488df03c004a6cc5b0001808043a5017300824c08003e500750881b008002f9008ab880668ff5040592136b18001e298a4c00085713b400229983e8002613d594000c5f9e6c0094080033d00648c802a080543b01f66880420803f91013224803c080067f011e14804204e618001208000ad0fc92480060807c8b00dff8800e08018d100d7fc8012045cb800360bfc59f00000480100803775000ec480023327f8001e08006a1018adc8028099120d0000248008080118330e83c807008029ed0b07cc805a080050904f2a8830e3194a40594080120d1b9dac800603ed380018080049d004888801634dea4005a08004eb0960a88018080510b00046880cc06cf3000300d06b000200d0c30002a05c7ac003a080161b004c388006080aee300243c801805c964001a,
  0x800161028638802c0906b2b00001080340831f130005e8800e449d4c001e0801dd70012b082a4037128001a0a12ac000a080000708000ad87000100180825c6700045080f80b7aa001a2019a64026a1d6238003c0801eef0415b080182401e0006608101f5002e8c802406b9f400c20807d3300035880360800eed0b0864800a08003d1426e8880660800097c8e4ac8066053f100056080acf900059c800c35a05c0106081ce730002a080f808001d3d91cf0802a6e72cc003002a83c006408260f5000d5c8002062b90005a080151f2f0a5c80300240a4012014bed406fa6b06880014080f925001c408004379ba8003c07dc4000240800d810013088006080003b0800443064105003e080012502bb5080060802737006d1c80180800067044b548052080c665003990802c98fa280088080501b005e08804e2c7924004201ac880018057f18001e0806bff0155c48080,
  0x8018d90073c881a41766a000540801c8b0010f8802c13492000460800409030c54802c081f47100149c801608052610018f0801208002dd0968dc800c3cf18c002c020ccc00cc049e64017424f5d400ae27b120005a08055e7001bc480a0081a85700015c80960802ba500c9008212080052f4f62ac801608001990395d0808608383400be0800095031ff8800e1cd6ec00360809581000ce081d48bd5a8005e0800b51008e148068081827100288480160e40c000540802d490ac24880180807d63017448803c0805e2b028ef0800eafe91400a00312fc003008001751a2d7c800c0ddbec00aa068248003a0800493865bb481ee0801163003da881da080d44b002564800407233c00420802e2d05a678802a3f96fc0036080069d01f7588036039d5c001e08001674133108002080b8c100058c801208008690f108880dc08001c16d7b50814c08022310459e880301589080028,
  0x800773001f5c8062032c3000e80800b030441c080301000025753960c05408004d5003c18800808866b100009880300809167000988800c080a0e5002dd0802a03ce8c008809ad9400e4084b2e300006c80fc0800761080076d0031ed00e0084a9b900023c813e531910014808094c30003c08014080170f002e18803605039c00101e6504048c12d9d40054081bfd90000e48050080413b0021f4806a5193a800261353d4003c080022300eabc8010255054002a0afe60003c0fdea8009e3f824c000608054490002e080d89a82b0010608003b3810dec80600615b401be01aa8800300800d1f01472880f00811b2d000598822e06fcac020818789c00a40800737023fa4808a087e91d00002080be088a0850000248006019f9800360802a830009548014080041b1a086c80160800fa7007c68800608004ff003e94808a2340180006086178700006c801a8846180028,
  0x8059210149a0802a0850f5d00030c8036080100f0259208012080035f008ab4801a080366d017588800a1372ec003608cae0d00001881140803275001aa0807e0802a89042c6c80063c1158001e08030d700120c806c11778c02d20800c2f00eba0803a08003e5a9b444814c0803d4300051480523e4ed0002a0800bc316149c81220be38801c20fe3d4004c080325d04518c80aa08002870058e8803408000d314784080020802149001d8c801896cbcc002a23a988001e08512dd000334809422a8a400543af074008c9a03b4000a08157b7002280800c0803581001b7880380800c110a9e9881d80802681004e1883da05757400160c7218000e080240b10cfcc803001b3ec001608091db00c24080180800a492295908014086ceef00009880161d0fc400720810f7b003df880802af068024c6523400066083d4bf0000ec800a08205ab0002a080e4086a303000168803e080045d69a8948064,
  0x8002cf02e28481340383cc00280800ffd001bfc807a08003290077d8822e1d495c0144080521b0002b480f60801b231b9988800aa1853c000c080d3750001a4801808005a700d3ec800608020b1037500803608003a10058ec80180800ae50cd86c80720800a7507ed80803c415ff8001a08005cb0053748064ba5cf4001a85e8f800187528180066080d2890002bc801c0b86d4003e080059900c2d8811208006475f14a48018083a87300008480ea1b7200003208b75c008408078fb00038c800608000350800083b9e809002208001f74beafc801a088186500005084fe08014e3002234805a312a60018c085a5ef000098802401ae00003a081716d00294c800608061e1007680800607e84c001808001a3193e54803c080c9bf002f3480080586ac024c0801c8b017674800c081259f0006d4806cadf444000c4daca400244fd114002208018f5007590801e0bd6fc00244ce5040096,
  0x804efb0018ac80821066500042496b3c024c07712400020808ce9000370808e28dd0c00320815175002a7080100cfdb0002c0801b0500b5488016060dd40006080006d69f5a0806c25f66803f678566401b608016130046508062080044308006a300658d00540ca2993000004801c08fec4100003c809008393df0000548092447f28003c12cf50002a080003d19f53480ac08384350002f4800608096fd009df88026080a37b00056c80a2429118001808009556c44c880760801faf003a8c801a08013ff0b2b0880340809b17006bd0803c03bda8002008085a90005088064089991f0000308008177c8000180663b00024397a38002a51e66c000c03bdac00c613f910002a09750cd00001c80121d5978004808011050a1398802202c3f400aa08629f5000070801808ac40005808004b19a8030802c080ba29002fd8809c0235000096c3f10402f8,
  0xd53810005a0800599008c648002080041b036cf8801208007d30056cc800a08016db000d20800c09f22800020806965012c74805452519c00a608002a5011550819808000111517a08486036ccc0090080c18b0008dc80b4080136902add480bc0801b4f000b14801609ef9730000188054080064100d2c080d241f5d4003e7336600030080227500ea40808ecfa7c4002c0774440006080955d0044c080847811c8002a01aa4c00120801693243ac0803c0800dfd03de68808a112664001c08078dd00c78c800e08004ff0b83608042083a7ab00047c800a118368002a0800e8700407480140801625009f74808a79d608006408026c3000b10814a08010a5003b3484102196bc00ba080eac5004d9880f00805d4f003a28800a078b3400b0b07b7400641abecc0012037b78000c08018fd103a108020080078b081490800a0d2e1c000c9f3c3c0056022ee80072,
  0x802a6500a7c880100803ae503a6988002a6f9b4006c0214c4000608007ed02e300802211f1240020b068b400b80802ed3001b0c8086092800004c0800185241488800608006830039e48002080a9b100bac8803a08d66c00f2c5230000420803f3b0530cc82280fc38c00ae08b1b00082080060708ed1c80da7053f8003a01980c003c080017f080060d012da5003c069fb4018608dc4800fe08024d90012bc82f2087730b0000d880140800287025de0805a0803533002fd4800a08011a726a018800208007f702a47c8036080074b0800773002c1900a80807b3b007108801008059b3017bf88168100014b0eff58821e0b04dc005a022538001c08002d75caf00802c1f75b8004275f7fc006a6a3d1000060581c4002c1cf42c00400800e2700d704810abcdd580060080ac63001bf8802803ee68000208867af000044802408002b3a266ac80040800175035e148012,
  0x800c6d003718809c0cd990012a08889630000cc800808554c300010480300800de7004d2c801016fdac001808002ab026574800c080067f00819c801839750c000e0f21c8007e1d80840030080103f26a80c804604df10004808578d5000120802408047c3005028804e0c0f9c004a4b7df8000a09a38c00c008131630001bc802c080b119003e5480c402082c07a601c5c8003a0861b950000b480500800fd10240f480360802fab00c4e8801c0800f5911d6f080383a2a4000460937add000024801408077b900799c807c54e49c0026069a78000c080148d0272b080585db8800054080efc5004a28801408008e1004b108022027ad400200800a570015f48018080efe90000f4803a08015050098e8803008094450007f8800c080008b080009d036091002a8c3514008c0805afb00775c801e2bdf0800b408018ad0b6600858008001b721db00816e0801999021924800c08262c0002,
  0x80026b01f980804204050c00021f69b8000c08021950321a0802e9f48fc00500c094dd0000048018080b6ed007304806608000b5080011b03ffb90010080028d033c48800c9734d000442a933800720bf1d4007c080f5f9000444800c02afe4002a0811f4b000ba0803e08024af00aafc801022f07400c008000490882e4870e08000b308003a905ffe9003608000899b1cb48006080790000c09472800020824c4f0000bc801211bbb000120803995001a5c801e08061c901e170804001c0b000061ae41c0072bad7a0004e0b9a3c000c0800aab001f5c809c08028670065dc8038080595700ae7c804e2f6f38003455cec000440806661018c9880340b56b0001e0a743c300000c80d803adf4001403893c001e08006f73b4980802a3c41bc00f67bf64002b805977003c008009ad009cb080b2089a513000024802008003b30272e4801c0801a890fa50c8056,
  0x801327008c3880280fa42800441b8e00004608008830b71448012081594d0020d0803608052c900075c8024056e8c01ce0800029c82b008026080170905a1548012080555b0216d0805e12ff5400023fa810000a186b1c0068080044574533c801808063c100ad8c80fa4cdb0800420b6b740096080085d037d58811c08016750b71a0831202f4ac02dc086ee370001cc80722c67a00042b38e7c007c08032b30006b48006159e8800180bca1800440806869014620807e35713c00523512400030080058f062820805c0800b29001dd880040810079002ca080a8080002f08007ed074911000202e1a40024080232f01598c803a08024d905ee30800c080191b090b288008309d8800a0086d54f0000d8805a08072fd00033c809c05e38c00e03dd1bc01e452419c009c9e9d24002c0800277009d8480e808002c52cc09482060814ffb00062883e4080050301df008040,
  0x3c7f8000c08002f50cb49080060e565c00020808ba90068608022478a3400140800ed5098dc4801860f37c00a00800d5500192c800e080fca7001208801603e91c00420801bc50676388020080c03b0004288046080004f08000830409450006100010d0107a080425c139c0042080006709c018800c0885c000666046740006080d1410018d8803c01ae500018046a40007e03611401fe0800761194cb8843808000bf1d7798819202bc740002081ffab000170807808004cfd2df4080400800175473940805a088353f00015c805cac0864008408021b30083d4805801be04003c0eab640062080026b0309e0800a08057d100096c8038080226705f3a4805403c56c001807a324002a08093dd003d308058080085900b580800804aa10009408031390027a8803201993401720800d2d020700801a093c1c003c0807a570007fc80e2046b9001d60257240306,
  0x8001f702f79c801e56e230001e08000ad254e8c800e0811c9b0006f88054025f70000a1575cc00022e9208002808000611c9f088180371958009e08057770002b486d20815d49000aa880460fd0440014509e7c008288dbb0000212c424005227fc78002408003a10172808078080005308001e709fff100a20d965c000208026290e5438801e222a84001008079f700ca8c803e08009857191708064028938001408005cf3ee18080c6080074b0d70ec802a07efe0002202c8d4000608010c9004fb080141e5078000a0804333036f9c8050165cec00120800a932c4d70802221f9fc001e0e42100026063e5c001e08145f30023788054023a20009c0802a8b02d758806c02e250016e030e9c02ac05d83c046e083761b000080812c40af7800240800b99015a608006080356f05219c800a34d4c0007e08004ebd5cbf4801e,
  0x63e08001c0b6f70007a0481cc004cb7b40c00500807dd50002e482bc6b3ba4009e08f9dbb00001080400800481012f30803035bfb0009808000b301f000804808007db86653080120eddac019c08001cf01fbcc8056080399b001388804e080556f00342480be08001330247b08192638454013e089885b000030802a0804283000654811a0613f800482c5cc8000808052c70007b8800608000c717015c80c0bf584c0126080a4210003508172029d3c000802174c001e26a6800028083eb0002a081023d0052ec803207ab28001c08001f71f5e4080bc024b0801e008006b900642880b20b11bc00ae5c0ef8001aaec7c400729dbaf00046080461300075c8048074a24019409f19401900800577152ab481e20800cf100386880360d1374003a02e368002a0801645001a6480e6080089b04dcc880180811b0d000bc88016,
  0xd1230004e8332f4003002f6cc004c06567c000e7cb860005a080b6b1000934801804fe8c002408680401386e783c019c540654002aa251d8005404cb90000c0802c390165a880260804a3901f9248054080150b19faec8066080081500dcb880d8080107900d408802a0804e8b0024ec8006968f08002a080e45300229c80222b50300080090c6a9000010803c08010030027b8827c069160007c036978007e08003ad6986dc813845c75c018e08002810111a0824604ec64002a5c4bc0006c080986b0039f8800c5a953000a608014710412ec807e20fe08004e02c424007a0817423000ab880060802b6900058c801203eac8000a0941b3b00000c802a08001e70c4c20808408004a300eec88318080015107e0d8800808163f7000268801c09ff600050080018d009ec0802210dc6400722e951800181fa1780020,
  0x808f4b002a2c806001b23c016e0800191138688804008473c3000048802a01cc14009e080214f0f8d88800408001b7086c70800c08000fb0661c880740783700070077c10002a080443b001dac801844283c00b40806485006bac80181ab3740008080159b0190dc805e098732b000018803c04677000500800c891b7cf0810ca2634801d40310b001440294a80008a8a98800a68e8444015e0a4869f000010807c7f7b68018e08008dbb2ef4480a20d3558001005fbf8003e29dca4005a0800199080022d028b69000408001b10f10208018081c6ed0001b0802007d5f0002201c9ec006e070010002808009853d2540802c1c1c9800421936fc01c00804dc900579c825e08001f30184c881a6984e140052080073700940880480f5238001a08d844f000014809a045cc000365c114400fc080024b0576fc819e08dde00008,
  0x2689c0394080046903210c813a08c76e500008080160816d33000aec801e080028d005c88806c051fc0003008025e10ff5a0800c080c7bd004a28801aad8dcc00161afce8004e084139f0000548020080004703749c80180800c0b059b5480060c53f000b408038b7000c5880fa08031d50017ac84b80c89b750000048016180000db14d8880200634b8000c08212f9000100801c0817f5f00031880244dad8000020818d0900079480a2a2141801aa0278ec007c08036d100104481a40800b2900ce4c8020080010f19525480220802e8501bd20802a7d2314003208002a500980880180b610a3000008805e342edc000c08008690d014c800208428c5000220805a08012c002a119818003a51d134003e080bf87000f38803006b5b80028080015d3799c880203855f800120c41cd3000004801e08015970d9688824a117f0c00e008584a500009480deb5a4e8027008006df0661a88072,
  0x89098500001c806447cb140044abe564015c0805aa3000ae480400801da50aa28c800c1648bc000e2de170001605427c000e08006bb0bbf788004084a54b00012080fc0861e65000168802008010af035d588120080f3d1000118800408228bb000120800e08032cf00275c804c3c5a54007812584400b029953c002884c09c005a0800a49020b98805408007f700c51081c8ae47a0001e080050b00909c85fc08000b50800107058e7d000a081e3ad0011b8801a08554db00002c80060809f23000c38809c04a420001ca85d480092945c0400be0802bbd0086e88036080095f2ef32c80600806be100b6ac800806e5cc00060802615020b008064c5b428006808023510c6bc880060800281094d3c805208015411208b8806609aae6b00000c80026694580006228634007608009f50a4df08176080008b64195c803434a73c00fec9c3a000720800283132064825e08002510098008072,
  0x1dd1c0030080a8c700130c8052080055d91ce18802cb68ee001360ec90400600aca9400140387d400120dc138005208000e50800259044bed00021a8b40001e065bb4000c021454001ecb905000d00800653008f10807e080c57500116480d874d3840014081ef17000f44804c82986c012e0807a15007bf88076080183b05cae480a2b2a5c802ea2dfd9c005e0a6db8014a0808b0d000534829015d24400180807c490004b4802a13fe50001e08037a9000e6c801e02184800d0080042d00496880fc9f9540001801d4f0005c08077f3015608805e0746ac000e08037a306ed80803c0524780024804dc0004645d1f400384382e4003a08e47000740a711d70000088028081c891001a88800608009d9001734802c08032c90844fc804c080038f005ba480ae080028704f4408032080bce1000dc482d608842750000508282,
  0x80199702ad588126424774000c127064003a01998000140801a230344a8800a4f2ce400aa060bb0001e0be0e1f00000480ac080427d01dfc4800e283b4000780205f0016c10f87800020800185099d04801c080eabb005b748020035a34004e08616490001a0801808150610012d0801c2a2808008c08002e700d660802a08116ad00349c80a6081bae70006c081381d727002a20801aad00e65c801e080353304acf080b4080c109000908807e2026dc019e8995f0012008006a3017dd0808208018d900384c80240401ac000603670801340800e5d02dbb080ee086798b00003c80840802527078e64803c05e4c4005a084a7010003608008080071305203080180801b4700ffe0800a9b11ec002c21f3ec0018dba66c001608121af002898804e023b8c003803421400241f6da400d008331b50001bc802a04521001e608006a10077c482e4,
  0x80285d000a1880700979eab000018808008015c1001f48801208006b901b2748076080b5fd0009788002080187f089e54809408000f1134c34804a0820831000a88802a080032b033ebc800a081a1a9000810818008013ff06309083e0080085105681080dc08280ab000d98804463211000284fb60000365162f4001e03bbf800780801391001b7880482a4f0800ec080046908008f9003201016c326808003008028bd050fe8800c08002332043908042a8bde4002008062a50129d4802a041108003008011d11d7208800a0800f31001a34804e08000c104e138800216fc64001e0800b5d34341880060589cc00a2280000548e018c2fa080db1100023c8094345d8c006602edd0003808059450156a0804c0a9968012608000b5014fc481102d959c01cc08007617bdc5c81e007d064007216d520005a08009a9004584800e084bbab0000d0801e0800e8f0024dc80180f614c00100c44040056,
  0xb07e7c000e081d86f000310803a08014cb0083f480500800e4b002ddc80f408001c192f0dc8024080071301368c875808c4f3f000014801608001bb00fed080c604374c00440809af30001e4800a01b2580050080032b96537880180dbe38000c080059f00a22080240c22180018bc9c080030080011900cfb8807e725a7c005a01ddc800ac08244d30003c0803c08005ad03b9e880540800dfd001b60800808019ed003cd0803a08000b501944c804e0806e15005d00800e080045500a9fc802e080064919c3f8802a080006b0b3574803e08010fd09d118804e08000e306efb480220800fad00fa38803208011c5000e8c80a808031c704807c801c080180700396c80142f3a8c00360803835000dd8804e08002591271ec8412033138018639de3c01b608011ef0f31e0801208001cd1bcbdc800e072d6000720803fbf015e5c81c601eb10008c0800ac10032688048103258000401ecc0002a080092332c4548002,
  0x413880002574b2c00600c047c002a0e8a50001c0c00a8003cc4a40000de073af40044082f9030001f4822e07f060002e080ddcf00303c8042080036d84288083a43c1538021c0c3b0000d008000590800371075c61001e080049300369c804a08005770431b08004080a4750003188006080055102e59c80b4a0b264004a08001f305eb80800a0233c401260437a000780800ddb002130801e0803139017b5c800c080124102073c8008080097100bf8c801008052a502562c80380802a250095bc800608034d30234b08018080137b00580080540d0b0801f6080101f000ec486260801607006320802408014750021e880127a2724001e080cf9b0056f8805202529c00cc82a4fc009e248500001006a3200072098cc410000248024080cc8900381c80920802b13008530801c045e28001a4c79ec00241021f4001c085065d000114800221d5a0009a,
  0x600ef4006201dbf000ac01a088013e12762c008008005a7002d34805202b728013e1a961c016a081c79f000668826e5470ec01b63b6fa0003692fc04002c05971400240938c7d00001c8006bb2cb80022080fa6d000bc480240310ec000e08009a905bb2080780800095080010d02f8d100600e55100004080145906d60880ec145cd000040808b5d000af88032072db40054733edc003c0800f590011a4815a081c645000f3080cc0807225017fb8825808dfd800f6080434f001e0c800e0b03c0001e0263bc000c081afe7000c44802a08044c9010118804e0800565006dc4805242d24803480800449013398801a030dac00ea08065e3001c408048354470002e08467ff00012c80c00803a8701bbf4802602a0f800180800871001af88054080179f00097080060801f49000d54803c080438b001cf480540812b6b000aac80288fe7940036,
  0x9c5be00072080535d000f5480c0080cb59001a7c8080285af4000a0801079021ac8801808015f700da5880f008e844100004880120808c3b0009248002049df000280801ca50028e080023ea4b400420a539800480803b23014ff8806408001b108001e701f741002678062c00d20504100036080236b0a15ac808a6f6d100010080078b002c70800208d22ef00008c802a059eb8002e08011a107619480240800b1b0b53d48206080062b0800851002d090030032e880550284da80030057438001a0b83c29000004806a0800bcf18d440800c0828133000a08805608007ed00467c802203a24800141669f00028083659b00054080028f7cf40036080089f0209f0800408021b3065cb8800c0801b83088350800e08001152561a480880822c7500018c802c1b1f3c00280805fbd021a8c802a08059f502a4688032022c04001c4e39e400240800059080006b6a34c5006808028810011fc80d294a330005e,
  0x80154901ed20800e2850a40072080064100a2a0800a080ddcb000e1c802a38be1800960805c3301e474801208005570305b8802c10bf50007e0808f2d000b9c80280800287024e4c803e08005cf0118788012080042d586a5c8024080111500b26c8006080f503000370804615b9f403b046e6c4018c080015d08001af026f85012030037400220207a8008a08125ad003b4c806208fec4b00001080220826f35000084803c04d75400cebebda801440804639000a30803008000592587d08070080253d000c90808a0834255000384805008005d101b56c802a08003df0049d8803c5d82d0002e26eca400240ccbac009c0d050c004e080a98b0017b88006081780d00057c8062080047f01502880100801ead00b118801a28e92c004208003c7908710801201aa9400161cd220006616b75c015c080004f08001758677d501340811ca500043c84f20196f0006a08058bd002814804e0803ae1000ba08060,
  0x80179501f164801408018e5065fd48010080034700648c801805a36c0018085acef0002dc800eace718001c09beb0001e080ec6f000a14801e081982b0003488020080006708000a308b6b9000c080319900d3a0804208001a308002ab009d6d00ca0800b8d0030788386033e54002e080092b0b05e080aa08002ef07f9f480040802fab081a5c838a01c110004e3da73c0066056568006808004bd2a66b88042020954003a080006b029a00801408054d101a4f880060800eb7001754807e0f7a30005208022630006e480440261740030c6559c006008001eb08005ad00f285003a4f53f001f4080035f2498688034144e40002408021d70156a880080805a850009288006080024b00a31c8040278a0c00140e80b400641a2dac00cc069054016809c864023008059db026c2c840608024410277c880380801d870029a880784d0c980010b035f80012080a83b00057c80800809185002b0c800a,
  0x8059b3021ffc81220806d250129f8805a08008cb002b84800c0800ddb0f87ec800a294be8000c06dda0005a0801b23001d9480080802ea3000a948172064cc8001e02873401be080169f05e0c0807e17215c035a3d637002a60833f8500006480460a4da8003601d514001e080112d016770801a08019a900141480220803275004b4880128f3e4400980801ddb0ff23c805a094be7f0000108042afa5b40022269d4800780800101018bb8803608003df02e7c4800c080158f00201c8014080017503657480582655b4002a01dcb8003c0800907040a108018080020b3a9e00800806977000063d1374006a080b1650001508072a25a0c00f208058f100f988822ea333840504d79c6c001e080028d026d588010080082718c7088018ba967800060808cad000a74802401d2ec00380800cb30019b4803a08001af00f8a0824e1b055c003408555710001a48018,
  0x15cf6c0014080062304cc1c801e0800ed52d142080120803aa900940480fc08002870122cc806433eb74006c0916140048066a1400121620f0017a4681ec002a0808341014d1880b02d63c800ca08a811300003c80140801db30025e4802a042c080046080009d08003b9043e25020a080130d1d4d0880f60803c4f000564821c08016f904707c802c0800709407074804c08003970f14dc8212080326b000820802a0807e0500040480342eafc4001a9cdf1000160801115000f84803208018370090e0800c080015d01ae588022096da4000203110000ae213a9c00dc084e46300039c8036ae5e80015e082f6170000a48400134e8c00fc0800f0d3c090c80740800b1b0391ac80165b66f8001e08010fd05a75c801203aae8002a3e87f400300802cef0214bc802a0800151080042d00c27100020555a401080800509060d7c801008013bb00ca8c803203c81800183d53680016,
  0x85e039000038801e49d134003c0800fad013fe48100080ba0700129c801415c194000c3b2784005a08003970800727006ef1001808032b3009620808808003d708004270103b10008080281f003c8080ba080867d00030487f2080393d003608800608008410355f48012080082702fee880c4090d41f000030803e080045d36b79480160800ad905e848800608006ad5bf3d4804a081ad17000358801c0800095055410805a080020907685480305eb7ec0014081192300121c809003aa54006401eeac004e0800bdd164130806608007b5001fd48012080c1370012c08018091470003c080044f481fc8802c08005d177fe40801602466c0044cf23d4004608002690d6800801e080099b09b78480de08cc5d7000078800c08006bb00fdb0802014e0f00222051a7c00126604d8047e08d09c002408002a1c9765c805a051e1000260d34a40028082daf30000548062080067900fb90801c0800ddb009108806e08012b308051c804c,
  0x9698e9000018801a1794bc0066080b9ad000de880b809b35800e008009eb007978805408b732f000020805a8f287401181c248c0102b91018013a08016cf00181c80f4576dd403d8c4ec0c008c05a1c4002a3236c000220802737004d6480660800653071610801803c900001a082644d0008fc80040802e3f015984805004aeb400880807e4300021c8026080042723d038800c08222d30002308102019ed400780442cc00060810213000dd080580800b5107d700800604908c004203ef70001e08001cf02b89c808008011a54dd73c801c0800b3f0016448192218cb80102037dac05ca0299400060143880004a08086b700bbf4803a3a9b48004a33efd4006a213bd0006e080151f001054801e0800dc740d91880402bbe28001492f530001c0851ddb000048803002f50800082010680010080051b3026e88008,
  0x80092f0053f48018080157f2077bc80564d1bf8005205814c00f008000716a011c8174081605b000174807e23232000ae0803f41002f7c80564298a8016c15b64001402b24c002b8b79790011208002e70497348084080089f004914801aa22470002246ccd40038080013d080016f06df9d00048123ac001a053c0000160236c4000c093834300000c80300330e4001208001cd2e25e8804408d9100070080009701f1d0800e23e2c4023a0802f51000c40810008004e1021840802a0800be1002e8c809c09a554005c081bb590002bc800c08293c0282205ea000c6158224015c1eefec00ca080121f12e7488060080009d027be8c07e09435c00060806d390003c080180880e390000308008080076d05d4008034422ad80086099869d00001c806602cec00034080002f080007135c77900146e2cf000700803d79000450803208050b7000bec803a,
  0x3ff340022081104d003738803c082b5b50008a0803c080344501de6880060806b39000f3c80e40811d0d000414805008661f100007c805429fdac0006082258500058081ec06560803280890b800680ba50800d2083285b0001b4814a08011c3284f30804c0800b230756188036ae18e400e42fe0a40134080043f08b7b4803408006070de33c801e0801127008e08800227a0e4004c08031b10051848048a2d17c002a0c6588001408020ed010330802405cac800ca080135704b1a480320832b69000050800408001df0e5698805078ab080090080035f01eab8809a01c02c00b61bb3d800b201da5404b80832e4b00033481b02d227c0006209078005a4aa4f400400800a8b0031a4804e0251e800f001bfa8007a1b62ec00b408028310bc924802e035280005a84407400602ce98c00140c34b40012080059f005240802e,
  0x1800005ac32008002bd217c002e4882200054098448003cb6868000c002550001460a31ec01e40516fc00302330dc000c12abe4004208021b50006908044080b25b00023880782c2c180042082a17b00089c809610b478020802890802ba080075748157480241e9854002801f1dc006e08052c30008b0800c0802c9f001fb8801274d7b40022080316d087c908012080062b14319c803e03d7b000a2047e4c002208002590193c88014082ed53000740802208051f500105c800c080009d04263c8032022a0000220252fc002a4c5018000c080157d077d9080060fb814002a080001f2acc9080440fd6e800346f900001bc080058f003378821606de9c006e0805c09026c8080e808001f700ba908302084036f000104804e0800b6f01dcf0800606299c006a0806113001950801431e2c8001c082d6650007b0807a,
  0x8056ad01d3a8800c06b4a000126ded5400222b06c8000805a598000a0473ac00600811ba90000fc80920484d0000602f42c00be5fd9a8000c1cd790009c08075770087a8805a05016c03f85576a40054c4b1dc00040a38fc001e1874b80006080348b017c3481e6085cb001be08569c00e4251cbc008e221730004808176ad0006c080300838a430001e08080524b60000c0805bfd0085e8801e08001fd6d57cc80040806d0f0037a4800601e348000e0238b4005e0800ad902b920803602cb74001a892780019e0912a8900003481922c012000040800b29002fb8807818e2f800140800377308c00848c080ffa7004dd880ac597c30001a0593e4004608002bd021390804a044e34001c02daa4001e080120d015618800808011450d5598805e080018502220c801e0489c00060,
  0xa2554001c08000713249fc800c0800aa90024b480020870b23000038804c04b2d0000c0800989002ef8804e0804229028974803c2c6c1c002a1f7d30009e1e0064001c02cbbc000e054220001c19bb5800200800fa7006128807613ccd400de0800035214e0080aa0802e9d04696c802e14ae70001408083cb010ac8804808031d5019e88816c0801ab90f084084520800199b5b6d481fc08047ed000f8480d4294064001c081ab81000bdc80420f804000c60403a4002a0800d2d6ec2e0804e09e6340032080b5a3000e208034080010f0103f8800e0800347015b3c801808024b501402c801c0804c21000564802c0801999049b64801c085ceaf000054803c08127bb0007a480380800db702ce3c8072059cd800580800727005e38807a080119b02d6d481662277480084088f2db000120821808007e10029f084060801feb0024248086061028000c080025f0061c080100800161080026502e0e10014,
  0x4e32400fed98fb0007208010af0052ac800a033cd8001208002ab5d2d84803e569b2800a8080496900039880644642e0008c01ef2800ee06d11c007e2a5f10001a1000035a1a9148118594a5c0410149efc00522d1de800246a5e40008608000f1080055d0123ed00c6090cb8001670cfd40012080018d018678808a2ed34c016208000ef082f808188080bcd1001ed0802808069010002a080423b174400a409af7c00060a8728002a08a6ac000c0801369002d448012026758001008000c702305880d4188f300030080524b0007f080182efd200058080014b5158b08018056880008a08009d9001e2482000dc46c009c08011ef3e033c81c00b8974006e0807b4f00e798833a1e37d4002c7300cc008408019c701113480b20800ae7017fa080780ce730001e08002e300a674800274e730002a,
  0x80002b8f16c0809e089f8950000dc801808c40a3000034808a081da7d0001c08066080587b02f7dc800a0800125047b20802c045b1800040800ed5018180800c08c3d51000048802611101c002e080bc5d000840802c06f1880082081824d00051c8048082a22d0001bc85546185440078184bdc000403351c0008b3a704004e08011fb005f0881ae20e6a401942f36bc0006080763f018098803408012bf0933f0800c0803c8902e878801212a9bc003608379730005e880540fda40014c0832e6d0001b88018053cd800047385d000541b1578004e1201ec001801a45400060807a15000a50804a084ad9d000034803c080959f00282482082b2dec018208017090018b080a209b3b400340800025080005308c16d00060800115660dc8803c08c820015831c3f00274af1238003208061910002cc800a080314b000ab080381f262000360c71ec0034,
  0x3b87c004e498548004e083fa9900008c80360808c9f0001f0805a12a8d4000a08008ef044c8880261e353c0016869850007208016f912b8d480860805fd500f340802e0800c5b054da4801a0dde1000960898e0100002c80303633bc026241c820005601f5ec0034080004708000a3230d0d017c080328d051eb4812cae5d44048a08065a10027a8801a21a76c00100800da303a2548014080258108ed448058081324100098480260804a1d030a70800a25083c005c08000b508001e71d1ee50034080016f08002870181bd006802af2c001608000ad08001c101cd410018305fd000260247dc001c7cd88c000c0393cc00301ed3a4005a08155fb002ee08008c6f49000789c8a20001e3dfe440018081aac001216553004a8080207d010f808134099db800ee0802753042aec806e040460000a04dfac004808003ad1ee8bc80f0080020b3df46481ce,
  0xacdbcc004008cd3c00143d6b2c001c08033c10059f4803208003f10136d88028020a78000208124bd0001dc803008092710027bc800c080018d08005270101fd009c947f3c0012230a20000602b1540028080c5fb00039c803c057ce4015008000f12027f4833c034614042e47e3b8007c080341b01eea080260800925032cbc803008006df002efc80481a1c7400528d24c0003809e7d0001e08000ef0135a4801803b71400121ad4c0001e0800883297ebc806608003e568a988806a08010af01f9a4801a0283f0002808000b5099c6080120803cdd00303c803c1ba3ec01e20800301176900806a19b054002c0801bbf0010348040087c7690000fc8156657138001844230800ec021160004608007cf02a8dc803e2cd6280058080ad5f0019c8806608008ad02a4ec847a08043f10421c8801e7a496c000c08002d71c776c808c0a6aa40054,
  0x839dec002208b3c69000018801a28b08c000408006070056dc8002080153d000ae8802402fda0000431bee8001a05495c000a05aff0004a01a2dc02ce08002b30067e0807808017cb0163b08026080fef5001f54802a0800e27001a308078ca1da0002a080366100be948022080015102581880740467e0008808d630006c066ee80086033e0c00480800ddb0475ac8010833a9c000818913c00ba8aa838004e1c1aa401e0080543700b92c829e063a20001a0e01c4001008003f11a6a0c801e08000ad6a14f0c02c0fb848000a08024df035de480660801bef00133880184e94f8003c98421000568f654c038802ab640054080802300096c80020806b75001298801c08003cb742950800e08002f5012c0480d00801b4f001b6c803cc31284000c21c1d4002a024d500014930b180012584f2c006c,
  0xcbf7001889630e0040806097002ec03c1f8001408154d50020b08012080005908002e302e965003406e40c0048082384f0000cc80ae084d6e700004880480800ddb00a1b88068155768006a082d2c30006cc80080803307000f3480820800cbb014310807208004933d26b4801a0823d370001d8800c0800623080063d005aa1009a080245f001a34801a08004631e0c58805e03e4e40092080abf1000398805208007f7001fd4804208db50f00003080380800a93192e0080240d2b68001e3c58fc039a12c7c801e60826e5700039c805608015cd0010708010aebcd000b408004c101015880020807aed004dd480a236bb00005a01ecd4003608007d30041e0800c081f769000578803a509cdc0036940c68001a0573d40024189c4400600a1324000c01ee14005205175001aa08068b10029f481bc2a62940276695778000e080955d0008cc806608022910069508012,
  0x80a5e30016bc801296cff0001e2b39ec002a01d100001e0824c1f00065480260abbdeb000008802e08016c300d9a480b001c78c00280289ec003e08002d7427e50806c036e4800360802221003b84801e080011b126f50805a05609c003008372eb00005c80120802543049f4880520804643025584803c080741500075c807e01e8a0012c08120d30003a880c8080531d0145b88196080496900e2bc80122869f8002608006530090ec8142080b0ed007188806c0801f91133bc0835c0e4fe8003608019cf003704805477e98400060a0148000418582000500d2ec002dc08010250322588082083f7c002a0800373005d30815c080146f0073c8806e9abeec003401f134006e02b388003008080ad001b088064080a289000870800808000970246a080220802f830155ac803808004ff10c16c802e182d30002c080007f0aabd880cc02b4e0002e081fe59000e04802a,
  0x800bf5003684801e021f9000020a51f4002a6390f8004c080201110d5e080a40804337000538801636d104007808da98100002480feb27980000623f54c00280800c7328ba8c800e045db800103a1478047c08000efd18af0808e08125030000fc800e08040610073b880600800347007bc8801c0804bb3006b40803008012c101fc20800c08000d337d17880322cc264002a342610001e2bc90c033a08005bf1f752080980800d550031d080300800599007210803c0425680016ce51f4001e080676f010a1080024e8b4c005e0553b0001808000a7080013307248100b09e48e000e2038a0c00080804bad006a6c80ac0899a99000024803202335000361744240034095b1400360670500030080e1cb000b70800808000350489e080c6085e1dd00002c804075b16c0398080061f024d3c826a18dd50037e4052ec0004081037f00024c800c,
  0x800a8b33f6dc800a080a65d0002a080440800e4b01f0d8801254d9f40036082e83b000ab880301733980042080229d0070348004080658d000bdc85160801979046e90811601a0240420375ae40004080204d02f9948030091f140036085e5410001b08050081663700031080040803fe900c6a8802430d200002c080277f0236c880180199180046031f440024080013708003cb02748d001a0804cfd000d308012088736d00002c804c08886bd000024801a0800685007180801e1308d400101d031c002a0802f4d01a010807e0801ca5047d6c807407577c0042080033723ceb880dc087164b0000f08582080116f0354e480ea0800883004e78813e080032902e5248020a0018c003c1597540054b8a57c005a0804a89000c38803601981c0012080100301cc78805e019d64009012e0f400c808000f102eb34800c097decb000014800408000fb080042504a67d00140806c7d001744800608018e502ef188076,
  0x80155f03664c804c0818640012b13288004808009ad09df9881b8080574d02265883c0c5b5c8009408000c171f22080740805a3b000878800408028ed0321f0802a01f8fc005008114a700013c80580495b40042080e6570004c881041622c000163d647c00140e9a34016c0807b4f0009fc8068130e1c002e03f7380006029acc004a183d58005e08029c30242f4817696106000ac022458000e0800c61002edc84c8425c9c001c02925c003c08658870000b4807a08022bd01e0e8802a1e9b24002e080042dc1423880447270c00046020f4c009008052c702214c807a0800f470ab3a0816e08001154d70ec801c08003fb0359ac800c080187101a5a4803608247970001388036081bf7300020480aa01f8980010080059379ea9880360938b650000248024030fb40042080fff1003930806e080e29d0003d480460801cf3015f1880305f7ee8001a,
  0x69900003c8699e8007407be60001203752c00ee080000d080004313bd21410202345401dc249d94004c08000c708001fd1ab92d00140805c2f023e4c8018080a301000bb4805408000c50800119018465000608094b50040408004028b78001e68e824001a080013d154178800a08000df08002e305385d00260a6f41900000881c0080011900d9f8800e0884f2500007480360800a810454a080520801877000ce48012082e48000208001bb13c414857605bd68000a23f55c00986f57340046080002909f858800e87a114004c188634000c0806f4d008f6480a8202074012202fe180072080ff9d000ea4801c11e95c0012080067f0d9e18800c080015100d9e0801208008835959d4800e08001d305b1e08046549fe4006c11f94c00060297f0003c08007cd007668809c139ec00006046b54000208023a700179080160f1854007e08010210b2368802c08029470072d08036,
  0x6b4e68006c05a730005808005a70103e080720800287080061f00cda5011608042b5000af0803a08000c510a1b4800c0800119106cec823049ad2c0138080071f483494800ca2208400100800ed109ff9c800805cb7c00360800f0d01abc0801008001850a03e0803c080550d004278855e0e65440026790360007c08069650102d8800e0db5cc001e0800cb3028010801e0a74ac0036080010d080022d01f5290088bfdb5801380423d80020080645d000518800c0384b0003608002f9028684805e2ea68801c2080086902f31c80f20fb8c0002408021c100165880186704c8006a11bee4004a0803ad501f760804c080017f00b1a88026097e940042080457d024d48804608005510b75dc80420800107080023b0106090200080478300ab388172080368b00129c833c98295c0050878944000a0800d1f001ba8801222884c002c0b84540010080010d00f90c8014019e94000a,
  0x9ca3400248da814003c0825fd9000e5c81a8080007108001e70cdf5d006e080356f0134b0801208012791c2e24801c0800bcf19fa4c8002080327b056f908022080215f008b5c803808497c008e0273c0005c721538024c051eb0004c080055d01a868800608177b5000a5c810a0acaf80168080064901e488803408002cf2dea00803c04b198000c1879b0008008000e501ff7080120715ac0022059fb80026089c1c90000ec80280384840056038b4000520214bc001e08089fb00636080cc0866aa90000a88338082ad8b000098816008029e9039378801e377db4000808002ef00d0e4804608020471029c0816208008e95b119c80b6080006d0800097183371435806a4a0002c08006d9004688802808004c7007c98802634b014004c029c9400065ef8d80024080006b1abf80805c2bc46800300fe6c800165610cc006e376820002a58222c0012,
  0x8133cd00140080580800337004ef0800608017410c18fc8014080058100847c80b2024ca8001e0eeb5400500b3dd4001c08005fb005ba480620803d79014ea0811208012df085b3c8092080235101bf6880040800cb55a7830815c0de198003c0800b8900c120862c082e88f0000c8801e03f494002208061390004f8803202972c000a04a91000140b4b780030043f48000639d6b4000c697cc40028080015b023604803e0a595801b004b058000608ce5af0000648012092672d000038802e08008ef00615c8078080178d0904148056163e1000540800d7939a2e8807c0801aff00def080900461d0007808054fd0019e08012080016101faf48072329e680012086943100009c800808009ef15a6948090472b3400360806cb3010348844e369da400ae08016f7003f60813e03bb2c004208034c9001320803c08006a3005b3880660807063000924803039f32401d0,
  0x83861b0001a080a0080025f0606608012080038f00c2c480721abf38006e080a5df005dc480400801607000f0c80b608017d50009b08048080052920e10080480a6390003a01f68c00a8082106d000e4c80a407639c01fe084e8f3000308811e087e6c70000b48018080063d00a3ec80d208105490024488038ac820801ce08013271680d4811e2b6d70001e080011b0a6df4800205a9b000900808eab0008b08088080125300492080f00800be10236408080051d40006a080038b917d24800e0800eb15840f0804c08007ed00b7d880ec107020002808003f1003ed0800808001e708002e302ec0100465d873c0002084b74300005080700801a2d0020708012088bb9700003c800e6b7f70009ada0334009c6a2dbc013a21a3d005ce096187f00000c8014d9f574008a0800ce5002528800c67dd80001c2220a8006605e284006e0805df1001d2080e4080157d000d78801c0806217015ea08050,
  0x8000a302f25080240800241c8aa98800e080125300a4d4803c08083e7002e64800608024af02c738800406d6e0001408124690016288022047c04007e2d544802f40fd5300260149a5000a63ea72c0086c0cbf8002408031b1000f1080160802635007cec800c08019a3007644808002c18c0076085518300018080020edf9400586ae864008402aabc002a0966d9b000030804207bd44000608010e705f76081403e32a000542f63f8002a080013d038af4803608006ad013d68816208f404012445d7c4030e0800013684370800abdbd24009208004192a2738804808007b57ec368808a08699ad00016480040802e25022fd480840805d3d000324807208006a1005400802a0800359009894817c08016ed0f7a6c805808002bd010b0c803801c6f400240234ec001c106ee4001e545928002a08001a5080064701683d0002314d8000c601a6e4002a,
  0x1b2200072189d4c004e0b80600036080097100191c80287d856c00180864199000024803608018eb000a68808408194a700030080960829a910005ac80080802b310018d480c4080416b002a5483b608008050800853002151002208013f900228c80321f418800c608000e9018c7c80221fada8000802d9f8017a080074b0178cc82800c759c00a2080430f011730801e07b48c00206cd954005e054be8005c44b7e000120c42e91000004805e030e400026145fdc008e0578b8008c080022d0245c0800c081095b0000e8805a0802e3700b834802e0640c800360800edb04e5dc801a03c57800340800eb7172770800c080006d0800089029d4902f4080023b0156308080083466700053080360804919004bac807895bbd404920e3f90001608004fd008f1c8024080055101f7ac809808061870002a480e40807db7000ba480be1a1eb8000834abb8005eb12c640006,
  0x80057733412480060801d69001f188160080b50d0011e8803808000fb01739880244d578000043dd208001a5c1844000a08006bb05f6d0816e080acf90004ec819839225c068a08029a7003630804e5b5c0c000c0627e400320e8ec8001e03bc8400160800b3f0029d080080800af10dc480800608004ff00f70c801604c7e80018960d3800b00800cb9055898802208021950020dc80384aef84001802a824000a3048c0010a084153d0002e4800c0800e7d03573480f052223c000c37b7b400540804c57000b0c80100587040050080399b000784801e8b1e78002806bda800c610000df1d64e4815c10011c003c080001f6b088c80a474a85c03d208266450001008058cd27b001020804a4100045c82b81ca36400380800d8b0044d4801c90191400020800083080015144d13100161aa5340062144c40001e0809fc70013248012,
  0x9a824002c080157f253de4800a08001b10e4738804208003a10c29c4804aa7d710002408002871a313880280800b890070988026080147101378c806008006b90036bc811a08000bf080011905f8e9012c08001f301036081b008c23fb00004080fc21ca4800ea040a84007e06afa8037855d0c800100800c0b001a5880062764a4006808697810000ec801e0514d0001601e0b4000c3ba594001a080013d6d7d688064c390f000140800329012a88803408073c90034808030087e7c3000120800607baa4005a0801c270008a08030060300001e026ab400660829221000c488050080eab30004a880c40800025080018d06ced1027850c360018406b9b8000e08002770eb01c82da08014e3202818814410f080002c0802275007e58801e0c4899d000004803008009a301b7c4800a080299b00340880320800b8938dc2c80120800f4d0ab7d0800a0807d5300318c8054080018d011a84805a08005bf01e180803e,
  0x806ddb018c4c80241b88840090618d7c002e080055d03c780800e0800f0b00325c81020807c67001c60803a18179403a28f95f801bc080e3270009308014080067907ffe8801c0801655047cd0800808004b1030ac0803c08006230031888070385578004808035770766f88032068c9c003c603994006a0615a800140800ac1593800803a081b6a900048c800644028000385a25d0007208d3c8100001c801c0800cf114cc7c808c080028705bc94806017fb0c002a0827c790000c88070024738003e0800a6700172c820401bb0c01fc7e61bc058e05271000121d1fcc0002067fe8000408023510301e0808c234ec8000a0a3b54004201e870002008005c90030508028188a60002a0802abb0218dc80780f2ed400141e7fac00280843027000204801a16ed10000c081034f0010888048228b6800120b407c00e8,
  0x806dc30007088294080071f11de108168100001d7553a0800e0794ec01de2645e80066080570700441c806e1af8a00006049bc4002a08015c505c48080960815bff00037c80101658f4000606d2d80012080015104c3a4801a080b7d3003350807808007cf0093a0805416c618004e09a2f400520203e800785f2458001a08063c100149c800c1f0c84001e080075562db808018059b70006420a1f80210114be8011601c69c00120802cb3019da88082080005902b2e48002080470f007990806c0abdb8001802865801fe54141401d808370db0000fc81fa08028bb0ac64880404a54b8004e1b25d4002a0801ec702d738804208000df069834803008082610028bc803201a390005a080008302b1a480161319100066255834009c0249fc000e083ab000763f0174001208025f9050760824ebd2c2c0060,
  0x802351015fd480786226b400160800fa10095b8800809dad6900000880e20932f4004a069da0001008013d5003540801a0803e57000e84804208005c9002cd8801e0199c4004e17deb0001608003b900b34c80aa069eb0005207d574001e0801b550fe07080d80801b3700dc2080b40819f39000468808483793002a0041bb0001a080120d13222480960800943008b7080d608008db00342c811608003017643c8831e08989a10000f480280256ec0018080013d080027700eb2d00740883fc001608000d3012048803e2b9dec00be1a8170002a0e25e400508e9c9c002218d188002a080758b001194802003c094001608003357f6f088008080017f078f88807608001253d935c802c39827c00120801aab001100801c080092501d1788020080139f0650c880d808001df011e78800402a39000240f802800680805683000cb8803002af580048039de80238,
  0x814d85000d0080c6080064102a6ac8070080503f0038c4810a3b0c800010052fe000ba08003b300927c80360800e09001380802c121b98000c08003cb0ed53080160800125bf931c802435e44c0060080c2e300237c801a09017b900002881120c5bec00b009421d1000014813608021a10271c880c8525238008208000a70814d481341b4904000a080c02900943880320801445008594800c0801e4d01e1f48052079b1800ec08018490920f08480ce94b000042f9d78001806c0a8001a0acf4c001c080f02b003eac801408cf9c006a01e990000208101ff0000dc80660803a13001640802e02e074001e033eb8001408030fd0005808034d3dbc8000e080da7d00147481180809043006d4480180a8b81b00000c80061b1530001204422c0026080207d057ee080122643a400400803a6300063c81c208002dd00838880080820b6f000de885a40802d1f01c320809e,
  0xd4820007e1fe0fc011407035c011c06a33c020e0802405001098804203438c004e08003fd007038802a39608400200e8144003008e6e25000064800a175980009e0648ec0034037f1400180800779ca0a3480265f066001c2096ee9500001c8282080143b10e8f8801c08006d9003d2080441199c8009604d65c002818c6e4000808012c104418c80240f2104000a08001af06aa10801e080204d03d1648018067e9c000c0801ddb11925c805a71c0280044025d9000640800595090708814408009ad0f11a0802a1a667c006e083fb0022c08004a9003e58809603b6dc002c97a8cc008a09320000462ba2bc005a0519c0002a080135700114c80720800d8d0575b88284080015d03148082b808041ef052010800c08270310004d8800408000c708001a5018e11001a080215f000dac806c08082090003948040081ea970000848032,
  0x4e5158001c08000610667b080500410500046180894013409d4ec00a208065a5002648807c08020a1004e008038080026501abd080cc021568022208016e50eebc4800a01c3e00530139940001829c150002e0e4b940006026538002410001f711ca60800c08012410018a880140800edb001520804e080040931d33c801c0800e9b040e54804a080017b08001eb01b4e9000a0800b47009ad48012136c80000225ce64006c08311e900008c8028080013303b13c804e2aebc800660471e4002c0800eb745af1c809408147a1000dec80780326dc00060682b0003c03355800cc0804d8d00eca080da080f6dd001bbc803a2f4dc8001a17776400240a18bf1000014801c32001c00920802a730048e081a808a8100056cf352c00960800b23200ae88054a4c2f0004c05abe800084dd778001c2a2b50003ccce0e8000c,
  0x5f44ec0054080644f0005ac807e02253000a20445d400e01ed9fc027a0800db72ab088825808056ad00181882a2080288104b454800a1299300050080fe050003b0804e08001cf6738748022d45410005008e31fd000010803606a97c000c080035995cc0c802808012af044e44801e0805723017340801201df1c007a08006c55a6928801e0801f67001acc80d00800d8b1f7964801a081534300077880c4643e3000140d6c18008e08016d901c55480440592f4001616aa4800a808008f51330f8800220395400940803cdf02b764800e089f56b00008081da08037f700136482d4084655900005480840aab74027c0858ba70000b48002098860002a08010c14307148006054ec0003c023d98005e080045d042e1c805083a2bc00ee5892f0000c08ec68002c080f82100052080280800bc3327450802a0800cc70043448014094b4c0028ca5d8c003e,
  0x82a4d30008a4801208009d90360e8802a0800f4700e57c80c408003f5012444831a0815f0b00018881e008007ed00396882ac04e8500162162c8c005805c6ac0012272ad8001e4086e400c8081d5910003748022080001f084948800208003b9017bdc80b808033830064448038080015b172eac80be080585b000648804a08018b9004964800608054fd0276e8802208cd3eb0000248024080ae2b000144805408082fd00d95c8024943fec00120800161084768801e0802f4102dedc80060804db3005760804a08021b501e7ac802e402a50002428f0f8000e08052930028cc802803a7c401a647f09000040801d75033bb880e691d18c0210d5dc7c02d66c5e90000c036448004608007bb0023dc800e09487e300001080580800377096360805a08075770004bc800c0800049080031d03920500080c2613f000004808404bcf4007e3de280004608000891f451480083b31640022080009d0570608006,
  0x800137133bfc80863aebc801c60800bb707a664800e08000a708004070381410030085c7c10000a080180800d030202f08058080156702d600801ec5193c008c14176c000682e8e000040839b09000138801293d974006209fa921000010800a0807d9f00420c803c0801b6b03f7a4803208010210c064080041101180026081b1ff0002bc805ec4599000f60800aab00495c819e022f98070e7ac664000c0cdb8400bc0805f3300404c800473ab5c00141498cc001e1bce90002eb4db24005a080076d18cae0800208009ef00199c8006082cbf90001f0801e79fdfc007c0a90a0700000c805030dab400607e3b54006005a494005a08044ab002ca8803c080015d0799d080060800167ccccd480225f8f80001e0800f250012248008afab9c0070080048b1d532c80125df81000080804e1900d160804008171bb0008a080143e939800062295d40018,
  0x802363001a0480a2dc0bd800c808003d70e2f28800639404c000a0800cf100469880e6082fbfd00029c804081735c004202c118005c08000490540108130087c21700009084c8916260012c08557570001388050080608501edb8807e099f04004208001fd02cb78801e08084a90002e4802a032e48006608011050032848018023aa40006d893d00010308c70003c01a658001801d478000e2d3b3c00ae128ad000586af0e00072080038f00540c8108080064d007a34816e0800b8d024b108006118d34001e084d33b0002588002080008908000c5021225000608038330124b88018020798007e01b6bc00ac02a33c015e061418000c083ec2d000260801c081b6a300052880080803e0900ea5880a608000ef080017b0229a5007e08014e321d950813a870584013e0e9ea0038e0a4919100000c801a045410004c08023dd000fa8802c10f1e00016,
  0x51110004e08001df02f1ec80a00754ec00060207a80002080044f02cbdc806603192800c6458134000a0803ec90135d880aa2d869c0046080006508000df1ff6f900780801349000bb8802c08001bb0800469013fd1001c080118d0913c880420802c1700252c801e08030bf062d7880380ad1549000008805a080395b0005a4804c96b16c012e080300d059180806a10d52c0002080001f6a9e888004021c6000440800bf5004b5880c008002d700602880060b956400220800a85032c8880900803fdd0054a8800208018b3020d6484cc08006bb00a52482de08040b7003290807608004b101bf6c8020080a1ad00293c80100864d15000084804208000250800277693001000e0de76c00060735b800300801039012b18806409514e9000030806039e7300018080033d00b1c08012080005903807c804e080044929d30080140800551007d48803408008690091508036080099b04461c800608000b508001cd0305e90008163e2800223d2a2c006c,
  0x4ed43800220633b4001a0c022000820800af3003b7c8014080997d00226c802a08001a308008db0096a100640800355005898800e080052902ece48012080440b0022788030087db0300002881ce0faf9400120816c87000118800a92a504004e88c6c8007289375400140800af100df6c80101a7e04002a0800eb1031038802c0800eed0017f0809a16827c01880801e070281a483220802bf3005418818c081c7e300009080140800e9b020ee8800408022630064e080a2107184008c7ebf14003a080040f11a4b0808c080007f08006490270990078346d4800e80803a7900307881580807d090004a880540802c5900106080643af66800505e0c280010080195100f1f88014274d5000180805b790003808006409a6c0036690638000c0ce8300028126d20001ea5366c010804a0dc002a41a00000f008000e903c1e082000805f95004be082100800c6158ca0081f8,
  0x801837057b8c801c75b1fc005a0842599000180801a0800eb1006f8c8162080004fce0bd8827c2f11d00222080102100b17c8040080ddf500078c80f2083a6a9000208803484c480001e026f94000c0800f4d047f64803c0b8d0400260800623bd2728813e0801609003afc807808027e30055b4801617cc1000060824abb00051c80d20800647018960800e06cdb400280800133080016f0ca015001e080003d040638800603b304002a080031da77d0880c00803d3300064880060800d7910f05c8036087303d000060801e081f5fd00162c802a082218f000330801a04d3b400180c712f5000004800408000ef051c54802a080b2b70002d0803e08001f701c0b4806c0802cb303c5148054080038f0dda8c805844b97400ba08002c500fcf080ae098574002a0805045012300830008000c1080023b08e50104980237f000060800269361f74801a0401f0001ccd9938003e0802e07017cb4802a08036bb0005688042181e040096,
  0x8001af03c67c801c08000d30234e480361704c0000208004c700743c801e080399100ea80800a0f861c009208007130099988058106938005401b090001408017f3090aa8800c03f550001008001a5025350800e0800e4b018acc8010234114002002287c0016080048b02dc78808a0800455016af48038080a3970077cc81380cd85c02f2199d70003062e6b00008080002b080009dc207e1007c080413b000be8807e344cac03ea5d8ef800600bf538000e325fcc006c08020b1011404801c1661ac006808016250739b48060cf04c400040802441000804806201b710000c1034c800520800d8b004974804a07cfc0004206f01c005808186b30002348102080152b28af28826a08000b5080011514681500202b3d74000c3efcbc0016b11cb0003808000e306d9c0802206e964000e1c9f600042080016716750c801c040794005c,
  0x57ef40012080ebdf005df080240800b5d00b7188012a82de4003020475c00d208011a1234d80809e48688c0028615aa40006080f607000f488044563c20007808a410000a093e40100000c815c08039a1001fa4802c8ea35400b4069db40040b88804006608001cf00caf8858408006476982d080ba0bd11c00282978ac00860800101017b408012024784008a01d4b80010565098006e62a25400460807faf00720080724b52ec00560806809008470807819f58000060801a2118068c808e3a459800a8c27c48008c33e9b00016080094d23af2480b408047ed002bbc804808003e502c88c805a4d614800421800007c34d94c08c0800851026ee4805815fc6c04ee0800dff01513080460b7ad40138528da4002a0802a0108a720803213b5e40018080bdeb0009148010087e3d900006c803c085d7f10002048308,
  0x8002390f730080120800b2d00956c8016101c10000c0801ad7005e9880740800251173230802a23bff400ea08006530148d8803c04fed0001c5f76180006080127d379bcc800e1f127002282b1360001c03994800d40801c450018808060083cb6b00014086120804c010024ec801c15aac4003e56dfe80010080016108001c90318a900369ac9d40008090f1c00102999f400ba081aa730002e880800800115362a8880b2080730d000474800c080065301fee48012525648000c08004252a480080800806571009100800a0800397014334806e080029305cad0805a080555b0217dc8118080769f00021c804808002f502313c8024080134900207c802006c764003002954c0162035c90003c694c28046808000e3080013901a1f9020808016e50009d8802637502c001e08098f5001cf08010080006708002bd02bb9100380801223028780803c0803bb70011a880d0021678001a080059500595c8010,
  0x800af303d0bc80d409a78c02d00847c7100005c821a8ef7e800084c2868000a6597e4004a08383e10006b080044092a800420839cb90001d4801a08187c3000410805e0a43f4000e0254f8000c08005c901f0408022020514002409a4ac012e0803d0d00251881543e6010028a0800f07037c5480121a8358003608086e900028c802203be080024080030566ca80802408074a7002c88803c0802f29007bc0808a08022e500135c802a779fe8003608002a50ace3c801a0803c430064288012095870700001c800c663f64003c019fb40016081028f0008588080080102100c968803008115ff002a28803411823002b41f226802c8080298f0042788290ad5b38002808007eb007ff88020632498000c57a5b000244faee8011a080098f85945c80ee080035901f42880f0308388006c0807885000cc08018080008908001010396910006080a3af0002c48002,
  0x2abadc03940801c450061bc80480fcc84000608004b1031d28805a08013c3001e548018080af330002048030080158325c524800e08005290077f880cc1598000040937680003e08dbbf900002c801c11d0e4000c081068d0040bc8056080db31001a6880a2080c71b000824813c062fdc018803f214007c9334bc004a02af10003c08026ef02034880342e3290002a08b37c500009c801a232e280010080158f004cf8806c0bbdd00008080121d00e74082c808074890050d0805c905818002408000d308004630309d101ea08009713bbf1481c4114b14003a08003a9022560802a02958c001a081f72d0010488046080093515c20480fe01d630000605cf2400d20810a00144bacf2800580801b23009948803c08003c704e5708048083a5e9000060807e07494c00c20284e0022c08242ef000e5880380b459800040800cf7024ff08002b408d40034,
  0x94d60006408279b5000378808a0801b9d000d5c843a080035b10f2b080c60802da90005b4804008013bb00159c80380800377014bcc80220313b00018168360003608006c500b66480ce0818bd5000248815a17dbdc001a0b86f0000c080384b0107d88006d4e1cc009c08020a100643481120800cb52858108156080119b00648c81bc080004908001af03cb6500325eba4800224c5ad400ba080157d03eb5080120bf82c0050083a47500005c804208149a70001e880540803a4b05b34080c60806d390006f480b2080005907b210817608003a10c5b7c808e3a8168004e081825d000abc8096080025f00cd80803c08003df0057788032bbadec00960800b5d4b8eb881382ae578003c416ab00006080075115ebcc80b80801ab10046a48074080b26d0001cc80de08013eb086110803a775434006208089270059f8802a081bd2b0017d480580c4254000c08021b5069fb4806e3497c0009a0806d7300956482a8,
  0x801159006f18800e08043a900d10c83b212adb8006c0800161154dd080060800dbd062db4800608005f3008598800808128e300017881081fd88800302a3e38004e0814c8d00091c800a0614880024281fa000b40991baf000018804e080006d0c72b4800808003290055dc8036082dc9b0003e0806003d720012008000d302fce080a22113e400ee13cd40003e08b90ed000014827092e5c4032a08136490000d0800a0800cbb90a11c803c080226303363c8006080016f08002e301a569004a0800269038eac801c08003d19a75ec803c08001af00d7ac801e5ec69800d20801da7043b54800608000a7049a28809811e6a8000401977000540314b8003e05143c0040081133b00090c8026080049d4add60806a0810e8b0001148014092e471000034805e1892e8003c01b2d00012c1b6b400fc72321c0044080023b2e930c8016080914f009120802408002e7b44458803c08000bf04fc2080e0,
  0xa6adbb00000c82c00803c850067e4802402154401a40800133080028701783d027c593d8c00fc0327d4002e08017c90101e8805408000ad08000ef027751000ca9ca88000e7bbffc004003579c000c039924000857b09c000c0802b3d00202c8088080006108001010c3c6d0108080092b0bfa6c800e0803419009aa080a608004e1090b0480320801139010b10806a01d844002c5bb6f4002208000e5018fc080ae08bb9c006e080c5ef0001588046080052f22272c80120836959000258809e081616500068c80dc08009ad0236c4837a15ca90043c13c908003008022870412f8805c40e62000de080063d004b2c807c0801a930404f4800c0800287008b74804a0803f67009500801e080066500787c808805e59c000e0811b67000368803a024f0c001a024c50000c068ee8000c024140003c20cbb8003a28bb94004e0800a490066d8805402db7000ba3cf8dc002a,
  0x90fbd3000020806c080008308004550864c9006c080137b0031108070080169f1d9370800821dcc000286d1eb000320802c6900fab4801e08018ad04655080cac2be3c008a08003ad5476f8803c0800b57a05e10800807d4a000900535000192080ce4d00197c83ac0801e3d0032c4803808011a1053584800a495c000030080258100072080680a9850001c08506110000788030d635780050081316f001d78805a1014940006080eb3f0004a8804008f5b19000018805408000e571e59081be080bd590006d4800a0800281064020801e08007db00f27c80ae080328002a0827d4f00075c8036080d5590012a880540801693043020802608035d5001784805a080a8fd002260801c5023f8004a37d554000a080055d0117c08032067844002e08199f9000180809205ea8c005851ba3c0030022074000808003fb2f264c801e080fe93002c008046060e04018808001fd08004450086ed00b26fd50000f6,
  0xb2de4008e08044bf001608805c08001150190c080a80800443afa870808208001991eb70c80308728bc0024080c6550006b48050019edc004c080a0b70033cc801407ffe4001e084903700011880540800a1f56e6008028035c10003633cd14003c09f14400ba0f283801b809e1280130080091d14fe688138080357100e71882780a9708001240252c008a5237b0003c119e880028080260500feb88002024fa400ca08090c1001dd0801403af18009c129d70000c09d3280004060cf0006e080048b32d31c805e08195a30005e8804a070a8c0190428a3c005c09123400580800067080009d0c5c6500320803a3100d49880deb717ec001c03b2d4009c0803e6300566482f409df9f300000c810802757c011a0934e0000866e710002208000f101c2cc801a4efe78004208002dd0230d480460c58080014,
  0x1ac5c035208003590d6830802a1a718c000208131990005a880181a3ae80024080154900a8a082c4080334102efd8801c0804627000d20800c080035f07cc98806608071210003b4800e0265a0000438dbb80006080157d30fb1c802c080014b08009ad00ae05005208007bb038a308212080189b007fb480420800329464998816804193800ea08021b500070c801c189e04000c0800d010b1654801e0c9a3800a8080007102614880062163b4002a08225fd000f78803003b4d800660b07840096072510002015cfd0008808020ff0635a080680800641013cf0801008038b70006f080060c9c54005a080bb270001b080180800f4d00300080de02ef2c000805bf0c00a0cceed401d00c686c00a80ba34c0004074cdc00500b8511d00000480221ad528005a0802c2f003e348050b03d7c00dc080925700123c802a0800cf7163398814c0812d550003e08006,
  0x8af1ed0000a8802008066b900024880b208003fd40341c80b40b4ccc010e08001b708d390803234f18c004808008bf010d6c803a3c1db8011059b318005808e6f8002a08034ff000b3480180800833001f44801408016db04021c803c081e4b7000124802a08001eb008a208004080025901bc78806008338d1000168801e0800dab2d003c802605c8d00024081ed8100008880060800f0d181564804e0800e21001c608042c5e4fc002e0800b2304ac4082645910d801e2081857d00022c82b608051a3005f58816a08001d33bb2bc804e08004cd080051b008759007808002b30087b8800408004c11bbfa0809608011812bb78c804208072f5002430803c0680580020029ab8001c080df4b0069c08002c3312400300820a110001b4804608095ad000390808c0801cc9001b2880186baea800ee08007510b8e0c803608009710d3140802c08018df000b98802203210c00ce655a0800409aefa800c6d7b20c0014,
  0x801bf706029480840807fb5000234808a08002590e3b50802a1ef054000ea5a84000180800fd9022cf0802a0deed400040267cc0056080317f02ada880060807e9d00067c801c7f12bc004a080023308627081003970500068080115f08932086480806065018290810e08005cb6802cc808208107d10000f080180806c31004980807e0800a75026dcc8012080017f08002090b3b21002c082a9830007e88024072bc0000a08032630951e48014080071311e60480660bee88001208183bb001d2c80d608036d1000498803c0800d03003810801a083d6270003dc80100414fc001a080031301b9b88052328f8c0006080138103d2a88024080142f004d708036080025903105c8024293f040068084fd1d0001c480160802383041dc0800e4ca2e40018086650f0001b480165b0068001208001b701d8d48018080026b0ca11c803ccdb27c008c06d3b400d00675fc01e832b5940232267c3001ec,
  0x8027d1007cdc824438b98c00320800481007e0880820802f81013d048024397b8400060800709d89b40801402f288000a082b14d00012c803ed26508010c08007b50040b08008080084102b960801e08046e50003a4801004c23c004e02f388024208013df05bff48414058a54004e08cba0006408012b907f158800c08009ef0f09c08014cd13680010079e7800aa2b20dc003c0800cc70012d48028ac5f6c002008001c900c1cc80a00835c770002048006089370001e0805a3b0043d4800c08032b3002e2c805c08003f506e4048016134f580032359b64002e08043bd003c78806c080116f001f80800c083fb8001e08069b300120c803608002d703d8c0803cab9108036608032b7000534815e08376030004c082d6029edc00347f575c00600813b2b0002ac801e08019db001fb0801a08ff12b0000348022157e18001a080250101604c80041d67b40018,
  0x800b03001fd4803c0e80ec001808004a901727480a8081b671000b7c800c3b8cd40024cea684000e021508001c080007f022290805026d590023408449bf00009881aa087a6b3000104800408001f77a3e14804208006d902c628809e06fd640028080002f083994805a08588dd000048800c087a50002a73ce24013407dce4001c0247a4000c20c75400c60837e130002288042080009d1e011480a417c8e4000a0800e8f0193f8802a339294010e080118d03694880200391b800480808e690003c880b22a57540084080014b06bbec80bc1298cc009c0c3473700000480f408047fb014a24822e0803445050b68803208000250e24b480b8196ca400c80810d810001948012cbfdb0000c03804800420800679010c8480120801ac900d1f080340800ab50093a8822e496dc4001a080a8c10005d8802408008bfda27308048080910300da80807667d0040008,
  0x59890023438dae801b00f66f800c00dc19800301801280034080048b020460800c0802b4f0012788072031d7c006630aea800185efc98002405f4600090080035f05fc4080b049282001ba04b24c025a080096b1a6bd880060a30340028083cb9300003c804e08001f30113408006080366105e0d48036080d49500646880480800ffd005b68806c03906000200d2320001c98d498000e0801c2d158c448078047e6c00240800035235de4803408001af02952c801e08003350795908008080a5610005e08022024444000c1592ac018c05c90400266473600496080038f004ddc8078080087105ccf480240800869008a24800208003b9003d18801c30648000ce0804723003fa4804e508a3801e6080102118c8a4800c0800949001e1480de08015b5003298811a0431bc00420587f00004080004f08002dd0662b9005608002c52aa9cc80d0,
  0x129be8002c08003b900b4108010061e900084080155f0014b8803c08011690024f0803208015f70a14ac813608dc8ef00006080f2265b340012899ff8008a08026dd0aeac4801e08003f1163e888078485878012a0860e8900015c80fe74012801cc0805117000f90810a02743c0064080664700224480206b838400160800167024d98803008000a708000ef155299001e0801115003a5c804a36f15800940804f85024330809c14efc8006e5d1f34006a0803e05001b488014080010f0a504080123e0a040088c0ce7c000610000c1016c80802c081e4310000e88006529bf400461ba7d00126080a14100906c81a60801c4502c2188136080001d0c56348020080ac9d000184800c02543c0028072744009e08046d3002f1880280805b67001728806c080009708000c55d8b810138080f35b0003308048083373300018080a43961b8005a080570b0006c48192080092b004ba0801608001615208e48002,
  0x8572d10001e88030080008308002090e6ed900048a50a0004201d13c001809999cd00000c80080a522c00640807af500333c80740800e71004594805a080010f1f70f8801008073850001f880266ec80c003008006c58dbb0c8004080ee73002ff4803c72d824000e0807f3100d010808e021714001e08007e100dbd88098ad95b8002e08039010011f480fe08018c100a9f08232080f6cb0025d482b2075f4801ca995ddc010e0800ab51c6688800a080011508001a5086a6d0006080028301ffc8805608000e303fefc808208007b51ac35880ec08001c103a390805205589c00260800fa1080de0801208a705900001c800a08036cd033b2880140803eef000ac0800a12792c00720e18b8018e33d0240090080028308cf5c800608000bfc75b00804607380c015208009490048b08286080049d0619ec81201d325c0056065a38007cca08600066c25f4400ea080003b08000430bf4c100aa08008e10628248142,
  0x41514c004215c0180024024c900032080021d08003f5009afd001c0b7e4c00300800493013e0c80120c0510001e086c640024080161b11c064803608002e317508080140800aed0021b880d2080094f001814804c0518ac00cc080959b00cf9c83260556280262082932700036c81f8083a4410001bc800e0801d7b00c448800608075fb012d9480100804783001b54806015cd2c003e080562300f1008012080008307df3c8096569410001c04c7b800b030705800240800d1300a910802a03ed1c00100801f510d0fec805608521870002b0804e9dd4140012082384f00023080300808be100593080700800233021930810e1881fc00841375bc0050080801d000e2c8046068ee0007433516800d608016e52275d480a20305b80218084e85f00020883b8b32098009208005cb480e9c809a76323000020875c530000448024080cc890001cc80a827bb0c0036,
  0x8005a70bc1188074080020ba10230800a0806ef3003edc800604425000180800c7301ad00801e6158c4004a1499f000400807b9b0054f080e608035c3029bcc802a081237100079084c006441000080a4200002e08c2efd0000548026564a88008409deba3000010805e0a838400f008018c104acac81c26338100032080bd6b006124800602b1c0002801bcf000a403f758004808009c702fb488028080160705b338802008000e917fba8801ec7bb6c00482e918400603fccbc0052792ee8005a08002bd041e148084082cc57000414801223dcd800260c2c2c032e0800fb5162750805408001b108001cd0a4c29002c083233300071080700cd83000e008007f7037d9080d2077f4400c44e87cc003808024b5000e2480de08006bb05c308828204b38c005a25a3e000640f8a78000e324d3c0066080927d00f9b08070851610005a,
  0x71c508000e0310fc00dc080d40f003684802a080276b02e560804a1461f400288bf41c01ce080038f005fa084bc080b8550021188030b79648005c2c8f7000240eaec800880418f80012080b2f900024c808a22344000b60a5c4c002a08003d707d600806002d140006601ab5400120234b0005a1b4dec00540d97e400040800b2dbaee14801a08023f90059a8807c0800119036fc0800e08000e928db548046dabab8007e08029030685bc807a08009a308fcc880701251a800c008001fd55cc98801e08001f300b6ac8212028ec8024a080464500189c824e020cd800181175c800363311e4005e08511a90000608008080029502b57080c00850d000be2033dc00aa029d80001c080025f0b902880e005c498000a081277900072c800e1029680078a2e398004602f76c00a20801a6b2024e88030,
  0x29bbec003408005d1624024806c3feacc004208021c102ae8880a201e5dc00180818b3f000c0c800e12e2b800162253e401d401c6bc000c080103f07847480020803577001da8801e413abc0016080002908004090b82f100303c4d100024032448002408009d9002a608026a1678c001c01acac00120950281000018805a0821157000084806808132a1001ed48076032d4804760f53bc01ec01d98c01504ef14c012008297b900032c80060803ae1036a28805a080121f00ceec801003ea6c001e0806a2b0104288090125928000608001b79fdfbc80020424b800100806fd70009a8803803f128000a080120d00339c8012080161500edf0801e080063d417c8480020802cff00329080580800e6b0087608006b04a5c000c08018d90077c4801e08005f3105cc0800208093550008ec80160556b000120dc61400660800e7d00f2a08008080d2e3000a1080c4,
  0x3fea1400120800959017b108004080025905f9b8801e233a54000e0ee03001420800eb700b00480203e230c02500807e7100060c849a084e4801ba0783e402840817d9700020c800a08003f503943880182ae6e800021ec19400285a624c0012080017509b76080020825ef50010b4803008005930bd6d4800a0800aed00de188006080062301014c801e080238f02c220800205740400363eee10003c084dd800b408183b90003d080880801393005280802c69bbe800580800a6300cb288042080014b080017b037b85005691a9c80018080010701aa98809c08008bf6bff6081f801d2d0033020b190001808000e509e1a0804c5130a8008a089cf250000e480b008179b90008748040336aa4000c0826891000204804e225360003e086b4df00009480781d872c001c0800fb30035c480480800089080023b0319bd00061d3ee0001816d670005608007370134848084,
  0x23ef14000c0f30e40090228bf4011a0801c13004380801808003d101e7508024021c78006e10c6c4000c0800949004e9482100800d031c7e4c80d008004a90033e4803c08014b700b184801e0f3ea0002408009a30070c880120800745b367fc833e2fd23800640849cb5000030801a04fe040010200964000808015170013948006080051b02618080a60c7194001a0806db100a000800a3170f400320803e870025a8805408014b1045b2080f40857593000048801408001916c78d0801e06b46400d6036648017c084aff30000d0836c0801e49000f9882464984b4001208249f1000308801608005bf004f74800c0800053080018d02b7950078080d3fd00150c80501c3a14003408016ed000aa480120800853002bf88030080059f0988c88030490b78001a09efb4001208003fd4740b080520201b40044080089f00b4ac80be0807f63000a08800c0801d63000cf080244dc178007a,
  0x322e4000c3dc9cc003c23656c00520800a6f0031c8821003e3880014516340000a023f4c006c08013bb0026ac801201d2500056717f740118080078d0e4e6480cc0279e400200826b85000bcc803c2cd6d4001c0824fd3000aa480140802e570037c4817e08112250007f8800e57ad740012081cde7000a58807608011e70a2fe4800808030b9004f348054080564b0027d483b8080673f002ed48170080597b00082c80640fe8ec00ba0800a210019f880e09bfb780048092b2800f00a5c980090085c1fb000098800a8c1ffc00b4080300d00ba24804803d98c000c0940dfd00000c801a0837e110000b080040326e8009e080016f4fb44c803a0824a3300031881802eb6a801e80806409006f6881380801bf704b5d8805a080743f00041c80160803be303e3e880141366d0007808201770012a080f60807b01004c0480125cfe700010080013968fc708102,
  0x82dd150006e4801e0800ddb004ab8805408030a30016e080120802327031ac48032080030505afc880720802b31005cb4810c0c57cc0006d7f010007e06e484006c05df54000802ba5c00840af5f4011e08081af001a88809c5d297001f808000e302d480800219ae9c002a08004a300b58880583310f800bc021a00025235068c00d28e13f8004e725b640172376518000c0800b89b5986081040992d800060800d69028724802e080015d028cb080122519dc005a0802c9300238880240e8950003e08030fd00076c808a080012508002ef04f3010160080013308001af0b8ec101260dd5440072080ce4d00021080868b8b24008a080163d156a3080580c87c0002a0803f5900ac44805a08019db033f18801401f6d0004e080083f04b19c80960801a51000db88052080024100747c823008023630048bc81600808cad00114c813e08003d7006e288084996c000062,
  0x8000711408e880165a939c001e02e9e00050080a40001c080273700df9880aa08000df2ebbfc80340adeec01226fbf180190080006b0222a8803e0816bd30005bc800609aba000ca080d99f004194800608000f101c440802a082f683000744801e0bf130004808043c70095a0808a080085d00d9bc803e08012710b4f10802401d13802c223c1cc024c08083b100c93c8014059b7c00480800251381f4c809c0801b3700350c800408064c100242480560714f8000c0804369000c50803a0804d510030fc800e0808b0d000da0800a5656740042080db230007f8824204a314016202608000e8080008918a530800e0c391c000c0802383008e1c8016072b7000120244140012475818001808011f50013c8807a0809af3004f6c80220800301a1e3e081fa080094d00798481aa03b12800221ac07c018e080008b0198b880dc0207c00026083c7d90001cc8058,
  0x87dfb100002c80520818f4900069081c20800abd8373cc815c02eb2400200db13c002a2e1ea0004208003a10ab704800a094a11500001880181b6528006e0808ad1000434804c027624000e0800edb0033e8801e080009d104444808201da18001e08183cd0008648002535da8003608068bd0024748042623138009608bda402920f211802f60829569000d84801608a70b90000308026114eb40018084aea9000074809408008f9017a6c806e01e9d0000a3e4b340038b8f6840022080254f0f9888803207675c00f01c276400781dbf340228575a7400100a7d3c00180800529022104801e031ba8002c3ec84000100800be99079e0804a08003fb00a054802208716b1000108802a12c7ec00b41b52a4009e2850d003be041ab4022a080052f0047808010c6a3e000080800665b040b08028190800005c,
  0x80017500ba64828c08077e1001734802c884e3c005a050ea8001837cb08000a0d41e400240f6924004208012cd0166988044a55e40002a11c45c001808a07690000d4801005f49c00aa725c6800fc0e2ed00010080037147c6d0807e0801c4b06a224804e06b1180014080146f0062b0801c0800b9b4c6f0880260801105078c5c80640800517003abc80ce0a5f98000605911400640805da300128480da12a580043c08002392a5b0882940801a7b00a1a080065f3db400021bf350000a247df4003208b17800180801d99001148803c1816300010225ab0006271fec400cc021e2c003a080094f04e0c0804e0dc224003e08004a930ad688138083d3bd000218800c4cea60004c259f68032011a698002808009fd00b1a8803208014d5074cd48064763e3c0026cc7a80000a0803d7b014cf4826c,
  0x80a0c9001038800201b904008403134c001e080001d1c6120802e48660c00c008035510049d48090084c32b00018c8050080674500c0648742037bc000080800cbb006e50802808001b10479a0802c01ca68001e0ecf840024080307d0159148012066b6000400803659006f6080085da7500022080346d000a5c801401e4cc003601b68800180d1ab8003a08006d323bdc48018400854002602f8a8001208003a1081a9c801e080055702bef8802a0808261015d7c808a08001fd1801f08046085fe250000b48008b32ce4008e08198830008e88026080016f01c84c8042080063d0028588060606b4800229136bc009611f958000e300ff4009c1ab94c0082219f00007236e52c03860800397005d708022435c0c002c080055d503c9c803408000710651e4800208111710002c8801607160400060801a51013650805a02790c0350,
  0x5cf5140164080134f0146bc80a0080a4e1007fd4801a0800ad90495b0817a41f13402a0075f4c03060cfc70009608000bf87cfec800c08006f701d90c800a08001e7010608801408a2083000050802808006d906dec08012056dfc000608eb300024081b9c1000168804808022030031c88012080238f0412bc80781f0af40050662eac000407c2b4003649c35000980800b99046d20806608000a70401ec802808058d301404c808a0800259018330804401faa80196d4d6e400e68082d0031027d7d00002082dd67000b5480901f5b54002437a0b40078034db40252080266f002bf0803608123cb000a0c805ea01e380032055a6c00be0896c250000a880300803e1d010f68801408008bd01db00803605687c008811844c00300802a5f0006b480b409eb2c00500810a7b0004ac8004080049d07f53c801e314178008c0800d01001640804c,
  0x80201b0dbd3080d60b615400c8080020b03f644843e08001510142a88022120a2c0006922bd800541263c00024080023b0af758803008017d5006b28802409c210005a0274bc00ae0800b7b002dc0807a06629c000c0470fc0028080a3870007a480024fc460001c0801cf31c5d08805c96d73000d60421a4001e996798006008000d30800755017b690006080098f13ffec804e0800565017be0807408fbf3f00003880060f394400a008272e100030c80c808b95bd0000148036080015b1183f081c00801aab0f213081dc01b7780036400784006a358938018c01ae20027e09378400c608030d7014ed8802208003d700813c80120fb0d000240802bbd00112880060800335236cf4805636aab0002a081851700257c80e2080026500b8c8805c023d20001e08001750800407009efd001e0800d3f0011a8801c0829065000750800656c004000601d6280066,
  0x800dab061ef4800a08533f3000348804a029c2404ec08029a1048d7c82d005da6c007212bd8800f60800e59180eec80d808022a307e6bc801608132f1000900800c08022250024a8804208017330f6324800cd86c6c00063117c0001408035650017a880780816711000878808408e4e00004080139f121b18801208005d113dfc48024080e16100392480240839a7900032480d20801db31b354080300800b233512a0800208074e70072bc8010080019900d50c806e77222000fc0f71080046a13004025846c10401aa0801147001878830808003cb00887881b608000e50769fc802808006530328a480080800c9100b4dc8082c156d8001408006d30fe650801c0916c80038080510b02c6d8801c9a8cf000080822273000be0800a18de540062640468000c08055ed0009b080220800dd300591c800616c92000ea075894004a081003f0002c8806608000e916f4a480a808068ef000b6c8156,
  0x80025f08003b900f03d000805b73c00a008b11c01dc080006d0375ec806a04c2c000260846f3d00028c80040800a8109f57c8030080026b532794800e99f73000d6ba623400180801997005b74803208012df0016f0800a09de53b00000c80244739f40066434748002642f1c401008738dc015c611754007e03562800900800cf123c2f880200765680022aa9d3c00027e23e0002a080017f464a44801e080244d000c50835a2aac9c03be4a53e0003208092410002a4801620c9700080309cd0000c080152b040bc8802811776800361288bc000e0804333007e20801808053ef00067080523884dc0102080c28900022880bc0803be30005f0800c080015d00f308800a03234c0008080085d002684800c08011f5307f54801c08001cd081dbc800208007cf0037c08042052d84007c080281b0f108c80a80816fff0007bc80125c47500002,
  0x29ee0001e70f50c004208006ad00276080187d16f0006c29a0a800500801f0f0010a880121109a400521704f0003e0802bcd0038848042080012508001d300e291015408240d900007880540800347074ca080920822a2f00026c81380815cad000bd4853a0802ff90007a88004076050000857200000a6080b4b5000e04802a0801bbf0d1e208090080127918abc0802c081911700261880040800a7500b460802008023830007a0803a36a5e4001e08011fb008f10800c0805a3b0031c8802c080006540fb8080e208001cf0c1e0c800808007c91ba02480420875ae5000058804c06567000c608007bb0029ac81460800b23aa61988040151ba80030019de80018080024b0fb628801a08098fb0022248064806934007a45a6d800880841fcf0002e8801408011e70ce5c0802e1c39bc003208003b901d48083b40d9e9800700805e8500c3488290b42be800280c2f88004403a4c00052,
  0x803ae50096cc801a0819993001928802a7e22e40010080078b00dfbc806e08006fd07f29880542f39e0004803d43000a80800e170185008210080006d0669e0829e3bbb54003c08000890a5ce480c005808c00569e5f00001608192bb000b0480f20800da300383082e0080524500cb10813a0804813009004801e0ca480001c07b6d8001408032350008208030aaabc0005a6fb4ac000a21cdc8003617829c00080800d1f00f3ac804e08019450e76e080049218e80066080030501d214800e09c2e89000010802808008bd005a6081040800b1b2e3348804008000bf22702880b00858aa5000268808208763c001a1000101050680802e6a68b40054080068569b274807e4be880000808beb0015a080121f110784803008bd4c0230081d9c30015dc84680800dbd6a86dc808e090b95f0000308012080044f03177c80c2230f18001208004bd190cdc80460804ac5004c38800c,
  0x8451f10000cc800608009f70dbd0880320f75440076080f9a9004518826608032e9020d7c8046081a6050010b080c80802a6b001240801c0363a8000c0801b7f095eb080aa0800b47050bdc82c49b689c00ee0e06580194081830b000110805808008690d5660800808a6500118080005903972080200801607004a60802808000e904c7708008038c00002e0809fb30003cc80560b4a78001608da6cb00006c8062080246b00def8800a080011526ab4c802a3f94200012af40c40026080017b53f330805e08000e3015a448062c50350001c02c148005cc44140002a080176300622c8100346524024669ae60033602d42c02f408003f50099e4803e080d5b9000190800a7af2ec004804c77c00080800925072c7c80044db8e400120802209005070800802f4e0001c080015d53b9c8805002615800ca086723500003c800e1a3c78001e59fa640028,
  0x8079b7000d9c85460824ecf000f40800a0807fcd0032f480240800c410b712c801e08035e70051d8804e06d644003208002bd01dc78801c080038f08004bd00591100500800a9f0873708070080013300ce10808047d5b0009a16f254010a0802f830076e882dc0ba010000614c19400360800815002608803a080163926190c801e0804c2d000348801e080020b32d804803609b5e000680806f830016108022080cf9d004d34804808014bd0010bc806e03a4200006062584004608094e7000bb8802a2d4eb4003208000ef03365080d2d57444004c01a04c001e08044a1000558805a08e2d8900006c803e080024b09797880160371c4001a081eaf7000548803408019cf00db6080320801367052454807c,
]

theorem S0 : RSFrame.seg 52065426000000 52065426998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014551440004455054511555555411451551555551455555511555555455555415515551455555551450554455555555555555555555451551555555554555551555455555551555555555515555555554555455455555555555455555551555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555515555555555551555515555551554555515555551555555554555555551555555555555550555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065425991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52065426000000 52065427000000 52065426998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014551440004455054511555555411451551555551455555511555555455555415515551455555551450554455555555555555555555451551555555554555551555455555551555555555515555555554555455455555555555455555551555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555515555555555551555515555551554555515555551555555554555555551555555555555550555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065426 * 1000000 ≤ n → n < 52065427 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065426000000 52065425991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065426 <= b) (hhi : b < 52065427) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065426 52065427 RSData.cov b hb hlo hhi
