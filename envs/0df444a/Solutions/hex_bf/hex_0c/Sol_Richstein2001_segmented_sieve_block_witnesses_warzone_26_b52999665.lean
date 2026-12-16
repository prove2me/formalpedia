-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999665
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:48.91799+00:00
-- url     : https://prove2.me/submissions/d17e00b3-395c-448a-b5bf-d00a7c8bd523

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999665. Every even n in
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
  0xd5ae8001c08000c10800295125911008608000e508005ad0224ed001608008279ee8a880125e03ec0066331c0800620f1e94005a0800f310016108006080008906797c80840b58c40016080017501a5b080024a19d4004e08002ab00bf30800a080413302390480920801b65024ad88004c18210002608000fb01a39c801c28d6ac0036080139f05e2c0801e0809cbb00c39c800803889c0082081ba09000690800c12c1f80116080230302623c86e401d69c02384f38fc00060801d530185b8803209bf0c008e082570f0008e8800801ffa800340802ff90282308032080035f01ec94801e944210000c091cd8001c080ef4d000780803e04a3fc0010081589f000234802408022e5000dbc800e01cb80005448b7e80034c5fe50003c083a523000228800e0c0fa9b000004800c22720c00280800ef95ff7e4804808002330ac074806c08003b302538c802014539c162a,
  0x38a80001c080026b21b26880440806e95000340800c080092f0ce6a8803a08fe2c003c0e6d6c0032447f680004080189b1789b080140329f8001c02ab7000186a7dc0001e13844400083a465400520800eef0280b08018089ca00020082119d0000a0800496c408009c0801e950d4b208054080149f02da08806e63e62c00181faaac00401405bc001ab59e98046c0808369002760801e04f61403ce0dca98001c0800c11002bb0802008000c704543080420800dab008584810c08008699a8b648020073c94001c0800f6b00177c8002089738002a0825e430004dc8034030564006808f47c0018080427d00bdbc808208001c90180188008084a21b000118808e080012504d244804e083ad650000f080021fb8740024bfec0c0022375f60008c082279900105880167a595c005433f03c049208043af0003f08494,
  0x64cd700060693b100012083398500054c80540f3c540038080274d0023d4800608f16800124a2e74008a08f4d0003010001e700c3708040b68cb000080800b5103c460801c03b8680084aecae001027f36740042080062f0763f881be01e53c00a20a353800423a9a5c00340648fc00200803f3b0033ec8046b1ee200074084538005223c634002601b3f800461867d400980d5d5404960801f490062a0802c0800bcb0046e8801e02a1dc0022080d67b0007c880920803d9700145c80720a4d40001e08093b30018dc8028080017b08003df02c7b5007e08029bf00d698802a93579c008402bcd400120808867000618800808001756b6fc8802808086f5001cc880b608009ad85e38c80dc4f57a4008c7fc3e40004080b27b0002c48008d361a4003c08136c9002194802a08033ad000658816e0800139010cac876e,
  0x804ecd00905c803403a5fc002008002e7009ae4801c080028d01269c804a0804ded00a1c0834e760d2c0022083f58300036080560800da3104b7c8004462b940030255834001208b3c9900007880080808d790032f8800c30368000160800d1f277584803008036d106695480200917540024bdb2c4001608001c918f9c080140802c93006bf88076501a7400b40802669001404807408004190131a482ee080163d00ac00813c1af1a8006c43ea5000cc0932cf50000188104080016f01057080420800b473ca0348028c5f31c019a080045569a19880040800095051f00802002f540004e34279c001e3e9ae800ee0800d3d18e7b48018080050b140e5c804408006a100b99c806408004b104a334801e0825bcd000990809c080014b026538800c1b5d0000020800d810d92a4808a02b048005e032acc00740800a390016e483fa05c1f001be0800f0d06dd5c80243c4894005e,
  0x8088930003b8801809bee8006a7f46340054253ca400066cc480003e01ac0c0108019f84004c06e154006807660406de0db5500030bee830002213d034000e08023ad005cf080601398b00004080035f03b50880660802a89000654804808001eb1843d480f608025e1003000802a0807859004f74806e658d30000a0800df305a564801e08030d10430808048080028d00b43080a8080013900cc60809816da100012080006b026ad48012085bbf70001d8801e255e7400ac080364d038c34805c081190b00011c804c55f2fc02ea18b930005e46db44019a05678000420699a4004208034a503e0f8803003e40800400365280056c31a6c002e1379700044081fc87000838800a0537e4004e0808ad100025880c808000970312b8804021055800bc0800af300cd10833a3e433c000e0265400006,
  0x80e5850030c880420d6afc0004080033b0725f4801a080015108002e70405090084020300002808000a302c7908008d13e600048a0fff0003c080024b0a01688036098a1e300001c800a0800a4900d87880e040e968027008006550226e88028080353b003f1881c8083db3b0000d881ec08010c101eb408020080020937d08080ac0800d2d001ff880080800f0b006f58803455d190005a080264b0008948050080293f007f4c8004093ed9100000c800208000490e4c50805e0800089036d14802668c5880034055920000808007550a19308006085e44500007c80420385c0002e022ac4012208097330006e080941440780164081e9250001308312aa6324028c05864400440432c4000a0800cc700412880440823a89000e50802804f200005608ed2db00004c806a08000650800259066a81017c130ad8004608008150da19c8002434dc8001013e0a800189c3c780012080175d0143ac8026,
  0x826a79000060800c08015490028c880020806109000344802e505a88007408c8f89000040801c080006b03e3b88012088546500003c8020080453100055c800a0809145001cb0802a02f31c000808128e10001248034100f1400628c0e00001c0820d2b0003488018023e08004a08030d70183f480ba080058f0e16b080ea17638402040803d21005c8483ca08001d30164a080181f64d0001a080de97000734807e0807be900eec081a4023cf8003c08000350800313111701000c3dbcf8000c080155f001fd0802409fcb800941f9c20000c086fc550000788018080ede50010088024080033d0861f080180800a61012f608050080067f002e008100080000d080008b249001004804aa30001e23648400ba0800907002ac081a40800a8500919880c201c4d4005202f55001440801d7503d96884340806c77001b208058080d12f001bf0806c080007f08003010e3d79002608351d70001ac8022085f51300013881143abd20002c,
  0x84653100003c8008081cafb00007c80400627e40042032d180176340e34005a080e62900023880ac0b715000060803745030c3c85ae6889480006080004f4db7b4800a0bb0080036080a9eb008ea4801835466c000c08002575604b48080080392f0132c480be0800b93061158802a13248c0050080116f025454808208000ad080044502ec2100ea0800b230137c4802c08017270014fc80240800757004b748118080016f0582e480140800ac11c5be4804e262918005a0576bc00de08004cf02e708800a08006d30b355c800e01cfd80004529dd0000808000716688c0805e0800b2d078c5480380a65a400d2291c10001c163e480036286df4016403778c002802a65406ba08026290297c0805409e2f0500001880240808d0d002670804a05a7cc000a113e080006283b24004808936130000cc80240a98fc001a085b10b0000b080b203ad340006,
  0x804adb02b5b88178bfc4a800540809497000360808664daec005e080c18b000f1880660800bb70bf67c80a40801ad7000bb481d20800101021120803008003fb19620080e402adc8003e08024290067e480660292300004081b27b0011b8803808009fd018ec8806c87aca00064b03ec8001e27a92c00f8082bafb0006a480a2080092303aa08806006d13800f0d781980034080014b08003df01482100180416d0001e08013810023f48014a7a75400d8374b6401660806193003a50817cb81c9800160800971010eb4801e0800977061710801eaef7a4002a0396600350080132d02134081f659481c001212f1b000a808068bd0017a0814008011ab0615e0804808020a100dcf08054085176f00018880821f472400080824415000694806671d77800822a6864002631f01800780801a3f233038801eca1b6c001c080eea3001194803208006bb24b990800a,
  0x8003a10cd1148052160530001202b11c000e082aa150001f0800603a2a4001e0866221000098802a08f18a3000064803c0a075e3000014803c6de7dc0034adff7c00080373ac00044e3534001a0802135006c70805433bdb800761afdcc002a084494100004880180a1268003e762bcc01b02751d400e20800d131ffcf8801a26f9a400180207a400960806c8f00f6e8800408002c5098be08012080011b080015d0282e50048080241704c9bc806c0800301409854815e080095918fa8880180804369004108802408011a10082a082460801b47207fd482a6080654b0004d8801608210df00044480500f34ac0064084c3c00080801ce10c385c802a40c25000881b0000001a08009770da9b480100824ead0005dc80480891cc00300ea45c00120800b8d014cb8802a0804e1d00120c80e0a4fc5c00460802dc7052ba8805a225edc00780f0354006e,
  0x29e92000544c1028001e081164500042c803208001e7009928806c080157f01e8c080660804a45003784801608001198205a8801a41981c00403ee83c007e08001b11532b8802a080662900678c807e06f828000c08008210b7b10808406c588001e08053fb006b04801401ac4400106ff2f4006e08025f70066c8829a3cfc74055e17cdb8001e0800cb5010de4804001df040078080100f001f44800c0b325c00365bbd380054080110500150080620814741003a84803a242d780018080179500c3d8803c91e960000c08005db8ba3e8801e08018b9002994802c26f7ac0018376c3c000a080269b0452d08050347930005a07e4cc000c08000bf01fe44804e1dbbf8001608013d51f4a9c807e0800a9f5613008030080002f080017506f961003808030c701b790801008018eb1131908084150b88018c01e3f002ca2a8f7c0114099fb40410,
  0x800dab007ddc804408000970c3bbc804c080094f00180c804e0804b3b00a608803c5692b000b40bc0b8000c080a2f700093080e44b0c7802fa082297900011480ea080f02f002b80807e080b40b0069cc837e08e44c9000048804208007b50040a48014070aec001804f64c000c03ec9c005a020620003c09645c3000028807208016f909706480245e211c004e01b2e0000408000b36421f8c01e0804f91007adc80202feccc001808048b900083c80961aa4c000460805afb000b1c802008010395793ec8016084a9b90001f8806e1cd1c40198080f82d001acc81443e2b1c00780e5da4010c096c41700000c805a0801b25002268801ad798240016c1fae80018080058f00c0d880326eabbc00c64abe68021c4976c000460800761008064803c3f8f64006e10f8e00156080f7bb0006bc811e27d3c8001e08009ef4f55c48080807b5c01ae,
  0x25e018000201f37c004e08d0b8003c08607f3000230811816b660000e2a223c002808058ff0005048006086b4c50000788030080377500532880325da14400460d64b8000e34a59c0028080017b093aa4800808015250b3fec801e08005ad8049e080720802ea3003b2c80ae080015d032ba0806606c8a400ea082e2d300010081020803e090007f480161bfc30001899e520032c08026ad0079b88016c7de44042e08023c9002b40807e0897fe100004480100800295006a14803008212d500053480d814a2dc000c080016131886480620d5d78001803ab980034b651a000ba395f1c003054d464003c0800dd33542ac80c290ead0002a08002e310793c803a080004f080009d210a0900323b1a9c002808009894bc09c802a82db80001ecf740400140806641011eb4800408099310014348114b258c400a4025994002879ce0c0048,
  0x615eb400ae08021fb048cb8804608046a900042c801801eb4c00264fd21000cc0a4b33300000880120b918c000a080005308001c9183de10024077d78025409ff99d00001082160800c1195221c82a002e61c002a0801b65078c70804c4244580006080b9e7001a6480060802d71043800802a080063d00615c8084098124004a03e5f000040805989001cf880260803a6d05a10480180800ddb1808b4800a2ca7f8008a046a0400300801f9d0389648062023d400054158db80136094b0c00a20803071014538804e08000977b59c4800615654000780800bdd0c1ad080020803c4f02f2c4800a080253d0f6f18804408016ed0072d080060b236c00a608002dd017fe8805a08003df02f814800c6ed99c0246044a0001e00801b9d007d4082d60801fe104c98c802c080009d08000e902a0d5008a08003df01d06880b40801877010e40800c0801e2502eb888078022d18005e06c6cc002a,
  0x47de000d20610f4031205da2801023f124c002a0800aa944af40803a080001fb47494801208012b90d95a8801e14b89c001808055fd013df4812c22d004004e0801a030477d88026738cdc003a0802513001a88808608ce81900004c80a8a2cca40016080002b080017b39ab01000c051678000693ef7c002a08000f1491958802640def4002213afe800261274a40078045be4004e080ba0d00032081ae0801079001f2c8138082b0ab00053480600fdeb404bc05a03c0050080247f000974800415ec040014080819d00474480120800cbb012d488060080017f0412d8801808006cd307eb88012080d2fb00042480300801a4d00f3a48018c0dd6c000c05322400100b6ea4008608000b308003f1017bc100360802a6d03a8c4809a01fe6000fc0807a05000be880560802813000a64807cd5023401340874a4700010c8010080d81100039c803e08000a701f4008036,
  0xd1f9b4004008003a107c7348006170988001a080153d038af4801e0800abd0089f88064b131e0002612a4fc000a080649f004bc0800cc165d8001e0806401004524804402f9e40142080006b0376e08048297f30001424d238001603bd9c0014080cbd7006584801e0800fa7002d688004085d445000030807a080cae5000e24803c1836340058080406100728480ba0800f7f00288080780801a23007bf084ac0800bdd01ae288018b319c8005a12ad74029208115f10025b080240809ebf0001f880421a98bc004208004d504bd208026114b0c00365fed18003a38c8a4006608007ed047f88809808031db004798804c08000f111e860802c23e0480064080003b100006d07e001003808021c10afaf08012476414001e080015b38b070800402080800140349000066080062f0690ec8024aa67ac006408053e9000a14801eb558880026022d0c001e,
  0x9e3ce400420801e4f0510e08366081d3f5000ba480f00f60f40028086fc4000c08224a50003e4801e08001af3dbff0800611ed34002408068c500027c80440800edb2adc34802a090be0000a0fc2ac0024080121d027aec802a080003b3ed9f0808a08036b900b1e48032080433700da988280080061f0b69b8800e2a8cec00280803491001fd4803005ac84002408001190e6a6c800c08dca9300003c80c608025bd04a7c0810a080253d00430c80120a3d91f00000880ee0367a40002080113913af08802808aa9690000d880b6080986b000fbc816608001f3400f208002080006d053c9c80f00801ba706a1848130081e2630000cc803608018fd0036f08066080005908000b30580a5000e080017503efc88036080096b002834801c0801181002a6c80c608003fd013ba8801a082aa9d000374803008000bf08001a502824d001c08052450111848014094dcc002a08134d7000b508034036918012c01eb100242039074050208041ef0008588032,
  0x800833001b2480207c649c00cc080e471004bec80580a27bc00120800653011238800c08245c3000420803c2cc778001a174b14001645ba78003e080567500551c80240802ce90005748078080010101801c804c0803173007be480540804aef00075c814408027ef00bd548164047bf402f468185400580f38c40026130ba0000c0841c270000988034080158f0056a081ca08a659b000074804e14c030006426b6c80014080d4dd005500802808005d1014af080080800d1f1ec820808e0c33fc002605cf18009c0812000028c73ef00158083a21d000100801008376570003608006080043f005d0c801e080b0e9000708808c08155fb00028081900800061029d60803008000bf08002a102a6010018170d30001e08009a900309c802608002e7163ac8807c0800239683610800e59795c00ca085f0350001e0810204ca1c002c02b36c014a23dc700222080003b08004bd0f2d950024,
  0x8001f703eca0804a03b7dc002e0263d0001808000a309a680800e080032b00aafc8016aa9d48000e60b44c000408056f3002664801e03f918001e5b6bb400240a33140006032c2800a4048a000042443df405fe0800ae7006480801808001b7a71510800616ca04001a065ed0001808049df0255a0803c08004c102f2a8800c799690004608005ab08387480980803c8501adbc801c13527c0062080550d00305880220e70b400420800fb500a4d080660b6e2c0158080bd8b0053e4802e73318800680815677000328805408004d5064580801608002e700f99c8044081ab2d0017b4801e366f10000ad14c84002c081b09d001f3c83f00802db30032b4834807e644003a080e33b0009c08050afcf60000a080a1a50047648006083a7e300018080da080043f06ddcc802e0839f9b000150801808008dd00204080aa456fd400160800679beaf4080ae,
  0x12046c05ca08000c708000d33217590012080163d0026848046080f827000618800209e09c001c08143950000b4802a027f78000608003fb01758c8024081577b00075c802408000c501edd4802008466400060801d1b0007f0801608024f700864c80360806fd7001e18801e080a2130097d4803209e612700000880408256a8007a0800239295e6480820801e17075120801235afb40006290eb000120804f670006b4800698bf80003608014e300294c801e2fbc3800a80805aa100f528803c080139f0294f0801e32139c002cc4f11400760830409000390800c08184c3002928800608017b904f1dc801e0803c1f003750807a38c614001e0af900000c086a5490001888042081861f0003ac8528056eb400e4a9564c015634c7e00016080052900333c805c08004eb0c415c80b435227402102c8234002e040728002a2d003c00127f5d200036063a2c002a,
  0x4f6ee00196081573d002f34804808142b1002d3c802643bc08009a1a307c02ea2209d00028080048108aa808014081d6e7000c888006024274008a080016f0108e8801c080112d020d008026063bbc000a080463900606080900801d210f3a8080060406d4002a0800233006ae08032095f011000014802a21cff8001ec6ace4003a15925800502044280004cb3f70020c022bb8007802cb1800fa0802ea30b5404801e080dcf90001f88632b754ac0010080109302295c807a1268600010698f400006080ef2700072c80240800985002544802c2912140022080087100ff908002189fd4002a041098002e07101c00ae08000bf089f4080081fef50000c0800e6b001408801e0806c2b00e80c80b208007c9004b7880363d800c008008002bd27790c80820268c8008c109a30005a080179507009c804208010fd01a1388336,
  0xa3957b00000c80720803659001cc8805a56af84003856ae9c0096080e52500032880040801a8902f4f08006d4607c001808011d73c8cac80c808006d90080ec80a8030d5400040ac32c006c326454009608003e500d578801a507f2c00ca159d200044d63e88000a083a8070001d4803e243b78002a05b3dc0060080039700c1b48124080144d11e5cc80021aabd805d00806c670050c8809408170e90006608002080241700a38480229f44b80086a1af8c0046080029314e08080187e519000248b9a2800ae047fc4002a3e98c800900800527008fb8800212d234000a080060d0122a0800e080006709896c8046080a295009fa8802408105bb002c10805a08086b3000a14800e0945fed000020802408022b700066880e808142db0001f8801a087509100004480f60801fa5005c78829208091330008f4804e08446800120800f5b00d11c8086063118012c,
  0xe535c00860287200022080022d01f884800208052db0063f8800a080073702eecc80740803e2900f35c8046100003561a490802c01f618002e540894009808210350001948166080079d00c1208098082153f0000b083948ddea80054080001f1064a0c06e0800aa9005dbc801006c8ac000c08017410ced2480660800101027f0082100804b43000d2080de0800d8501242c814a8e5ab000604ee07000140801aad0030b8801ed255c4000c0802f45027164805a1f1c60001c5a15d80002080377f0120d4801c09114c000c1e882c00262b7ae8005a18de5c0070080028324df74801408370b50001548030055fcc0010080e8eb000aa4802604ff4000960801021002d748082049410007e0800f0d036684801aa2f9a0001e08007ed01498c81ea0f99f000e602cf8c01ae080690d005868844c424a9000100809d0000e080576d01526c8004,
  0x1eaf0007c08017f3160a88802c090b72500004080640807a59001db8801a15fae40060357e240120221c8c0072080de6d000560807e41cfb400a00603cc02e803ff2400121392f0000208039a10295e4810c032f64013808016bd0c488480a2082223700012081d608979c700004480c408004090a7bd480c20620d800221ad6e4000601c008002c13d98000221a51040038080b20100374c8048080041b88714c803a0800d2b00814880b60868f6900008c801808024c5016c348018100007127ff04804614c070003e3e380c002a08009fd4ac2a0806a0e8644007ac23a580136030ffc028a08009eb0aa438838e08001c900f30c807a080b4dd0018c8805208b6740008127d9c003c1613b4000a209e3800d808005ad004518802a08008f5001af4800801fd2c0054473324004e0800653003c50800c0900e80016,
  0x80032b005df08008ce8e20002208016d300333c80fe0802c930231a0858e080bb0900107c801c4213a40084080078d008cdc800e0800dcd00dca8801203926c0066080028114991880a60800b11003a5c80c2080a651002ab8801c0bfbb00008080183b0b572080340801091183d98802425bd500006080a35500018c8012080065b300a80804261f23c0098080cbff000424803a080800f012cd8803657f26400560800b1b001840822848305000841a7f68013608043f104c224802008338b900005c81b40800e5d189ffc80c88a3acc013e0471980064080017519c2008018080384700171080025c64dc001008005d115a11c800c08000653f11f4802a8ae04000780804025015ff080da021e9c002e08003fb021b40806002ad80029c18ce4801d40802ea3037fa081c001a5200014ac4dc800b819a538002a0de0cc00600800a61002184801e08008e118d4b88014,
  0x8082d50014dc80320849b530002308084224ab80016080b729006b4c8030044c9400420801c4b000eb8800c080001d0800265093a81003008b9e3f0000608020081dca5000820800a08606b30000b48026083d8c5000080802a05943400580aaae4002a80b21800e408106eb0028e0802008053f301856080480800287015fb0800a08004b100d0bc809c01b564005604a2880012b7cbe400120800f29004b50808e0942e3d0000248006080049d08004eb0031f900541ccf8000060f2784000e038098004e08302dd000514814e078ba000620804a6b014c24800c080065500307480b802f04c037405e274015a278bf801320800dab0048cc80bc286b4c00640af3440038161a8c006665c9a80034116c70000c8b91b80008093e480012080024b006784800a0800119267c30806e08058ab000c4480660722c8004c1361d0006808001bb325b808028,
  0x2eab7400360a46e8000c08009c700366080620814099000ac480e2080139d1f459880ec0800dfd36d5808016080023b080044901143d002008002ab030f64807e12c2080004026790003c080011900ed18803602240400ce0c1b5001fc1da64801521b3ab401200800b1103452c80ac03b75400ea0801433001638809c080bd710020d080680801069001780808a08005b3567754805a0800c9109e338804c133860005c081a1310000c8808408010f100bb608010438540005a0246fc001e0fc27000320804f25000a4c819e080b40b001490801c0778f8006c08039290004e0801e08302650000cc803c080006d1a9094800e080003b0800419073bb1004e02c1dc00180a451c0004427284001e080010d080020b013d41001a0f2c8c001e098b7770000108010080538700fff0808a1fbb4c003e2feea00078080045502ec7080220803991000b34844001f6cc02aad7f7480042,
  0x8002f9024024808602140000120931aef000014800a08004ff1d56c8801805c1d8002610c78400ac4c9464009e5da9d803700903c330000188066081da17001b8480f81e4c24017e080042d2a3060813e08007570031a48006081a9030001c880060b2b84003008003732dd8e480780802a1304e0e4810e08030fd0007e080380805e0d00adb0800c7af69800a01c6b78000e1c2524003608139d5000110804218b86400a608011a5001e0081040800239163b68806c0878be10000e080600c30e0002e08010b1006f54800c0802e7902b35c803c48f2f4005026147c009c0824b4700007c800a26d40800d4047ea000de080014b0e146483a0500424010e08004810fe718803008024cd00298880020801a3f00445c801c0bff94000ea71b3002a60800713003bec801c2d4f5c000602a480002c08016d3001f48802e0801c3d000cb4809c080012500f03c8018,
  0x86a94300012c80f8081bc9100022480040801c8b0ed12c80060805f47000300801a08000ad115a8480820800da301a4a882ac1cf170007ebe443c0074084872d000424805808074e1019a04803803766c002e080002906ced08012080004f080015b1168ed00960808f450042c080200a2f800012155fe4002a083a351000208808a080390100191c803c0800137029ac48054a86c8c000a08000b5113c40806608011d10063e480080804b1f00032c80300800cb300148c80220225c000740803ae5004f8880660805147032f2481b003803c004208009a3002f0883fc11f8f003f6029bcc001c039ce4001a08009fd004318800408003fb108930800c1acce8000602e824001208009070091088006219564000e1247200028080062b0077d080140240380046131c34001837dacc002604fa6000041aee18003006415800740802803008f30801004cb900072,
  0x6d4c000168f285400060806cfd004c388024080001f471cc0801a08001e705871480580365ac00600809b45000abc8026697af000eea2222c03740b895400040aaffeb00000c80ae0800abd0aaa1880060307bc001e080080f0101a0807819a130003608052db00093c801e0801edd0290e880122c246400b4080013919cfbc8002385ca800349d0890001a02dab4006608049b500241083d20e900c00660cc22000100803401074ac0800c438168002608088eb001714802810b39c003807d5cc002208003df50dd988024037650003006d4d0001a084d2a30000448052080020b216a3880020a85ec001e3c4ec8000c08001a508002590299810018c0a570001008040a3030510806c0803491082ab88006ce4ef400240b14d4002c0ddca400d608046010027008012170b7404be080df870010608010080018524c0c0801e,
  0x81e407000384801e0268e0011c09980804360446dc014c230ad4001808004e13828bc804c0aceb4001e02946000260beacc008208000f157f4b08290bc5a90003c042b6800240800517006350800a58ab2c008044c47c002403bdac00220800e3b002af0803204bd94001c4c85c4000e69cc08005808004930da5c8804808049df0009788008718d680070058608000808003290083788030080199919a8e8800a080004f0dd874801e03a27800b4080ab010003c080901cc020008c4a4328011e33ce1c03a45d0b54000a08003c7248070801e08209cf00009c80300a790400080800191032594804243264000280800a970044d08044080078b0024088016080cfa900066c80aa0a74380028080538f0012d880ce08004090076ac80668c37d0017a0801e4d03850481d4142f9c00160806fcb0067988014,
  0x8fb00300003c808604e290014808000df55f20082ee082b5c100018c820ac6ef10024808383b70000808028179130001470b298003c0804ffd022cf0802a2faecc001e0801271119e0080401b768000380800b3f00d25080662e456c001004fecc0048a08ad4006c039f9c000e08014bd00196080120804b77016454802808001a38431a4800208000d314d5d880603dfcd800b402840000520dea4400c208002692bad98842c7d4680003a3ddfc40012080020b05d58880426457740008080101f0544dc801c099cb4004a08005cb6ff0e880e426734002103107e000de7db96c001028956c000c0801b25011ae48054562bfc003033e7b40002080ed79000560800a080176322fb0c8060021534006c0802159073a9480200800f0b56398480b4615bfc00700af83c00140803929002c8c804608006b9009348804e,
  0x42428000a032c9400267427a8001e080433700052480100800407007a7c82fc08385cd00004c805e08004a900b59880500801f99004d78803a08002ef08004d50051cd005008003cb0de8b4807690b238008c40b8000024804998001c022c80004408002f98b40488016080034700d5b480200c17467000004805a08000ef08001250177f90018c8fbe800540800e5d001d0080308c46a000369145f400820800c6d0396f08036045744001821b55c005a080064902b560813e0802a9d06cd2c802008009490022b4800622ee7805f40800a3d1d28d0801c0800059080013306cc79002041aff800e2080078d00273c809803f2140054b5db240126080800b0004d0802e04884c003808259ff0006f48076080080501d748802490fbd000600800f5b001ef08048080bb6d000480805caca6c80004080016103f9c0801a08005bf03680c801858b71c00540800c0b0029d480460811ccb00013880c6,
  0x2124f0003607695c004801e12c003e3740c80034080210d0909f08122080b96300aa44800a142a8800a408acb0010602bb9c006855024c014401fce40040089a5190000548038280c0c00660802a7300433080460800239080026b00837d005008eb34000c084f14001208011a70b45c880124ac95c000a08002c512513080c208029e30775cc80c0042484013c1954740198043464030e0800f4f035db880220808cad00596480140800ae70021ec810008057e501ded480360802a97000f30801808000a7500040800208006ad04ca54803a0801ead0011e8808606da3c006401ab8c02d60803103029c8880020801951006f04801201cea00010114c000008080147102bf10801e03c73c00600f4e94003407b80400680807f33015e84801e621b800006080427d002bac81420802b3f0123f0820a2eb72c03c604cb300014,
  0x8038050013e48078080630d00154481964c31280332167bfc00849a273400180800e8f0c3a4c801ca166dc00260459e800402f08f8002c08088f3000b808004080010d032958808a080010101faf4803002d3e401d608057d3001148807208009ad057a0c8096080c8dd001318801625ca640036365250001808000e5025680c11a06d08c00a40804273010844816c080014b019404808c080006d0459948070addad4013208000d39e6f108068080013d080014b231d01004e4a413c004c023cf400b60811fa50006e080820431340044080098f3d5de4801009f7a9b00000c80068fd4c8004808024d7004a2880380801f0f095b8880540802807005b00808a64ecf400ae0800c41005bd0803008e9d003961f3a74022008001910156cc8012080062b0038a08030080018d3cfb40803c0804d83035688800e05696c002806d0a401220201f8004c0800a99082c808018,
  0x81fe8b000078803e02722400103554ac0002081930f000118800c103c300010080020b260c10803e082e96d0003ac80b4052864000c080c7e1000fc480be080201d00a998818c02178000ce08002a107a1148022030ea0002008026ef014960807c093ac801dc082f9a5000050800a08000a308000df0efa25000c080159b00186c808c0801a3500a98480c64ff6a00036080d8f500833c802e02fb980086082f03b000074800a080c1c30013f88024080001f2e86f0802608143270002b482864fc39800ae08021af0047ac80b0080251300dde480060801d230014f08052036e1c00660ffde001640449f80064247a70004a0368a4007c08001b71d787c808c90e7340024080469d00088c80827ea020008c08005cf0ae938802e03b9ac00020829afd000098808a080152b0073dc80460802f7d003048803010e0d8009628a6c401940880bf900005c81245c4b64017c,
  0x806f7d00448080ae08518db00002c801608005510db34880420800bcf002bd48018080648501ed1480ec2b834c01da7caea801a808007f72272c88060080062b98dcd880ba64f2e40224080020b17f6e48034080062f01926c80861a2078009608089f5000304804e080007102de90801c04e8b800720806803021fe4800e081197500125880280512b800383fcdd800360813621000c2c814a9bb538006a080004708000bf24afed002608070f9002e58801608011fb02694c80540802c7703420c801e0801d89004ed880a41f79c0013208cb8b700001c818c0801ec502f86c80ee0800059172ab8821002adc800660803c97000534806008003c700a05c801e080003b08001eb04020100180800301a556d0806601abec001a08024cb01d510803601eafc0148257334011008008334e9af4804008023530033fc813a023bc0000c080027700c83880cc1e043000100800d0169d410800e181a6c004c18f7ec01aa,
  0x80019908001d303bc41005c08000c7ad6be880240800c5f041bc080360546a400de0800bdd011cf880820800ab517c124831e08000d302b30880380801835003c98803608011ab02ae0c804e4040200066b64ac4003a08000953eec20815e080f0c017203a98000de0226bc012208004cd8447808066080118d1150f480120801a6b0110508006040d2400043348e400126f38580014080142f002ad0800c084ea8002e104b74000e1381a0003008002bda4d1c0806601e074001e08009a3001c28810203203c0028080043f7b933c803208005db00668080cc0818683000308804c0801a3f01707080182d43e002ca0800fbb0b6ff4818c080193308ccac810a1914a0000a08039e501200c803234c71800121475cc003408000b3080016701539d00260800ce516c25080180c7760005a1974ec003c0c93e530000048066080059320c64881a20800bcb026cc4806c02f4540026,
  0x8014b72cfdf8801e080f2650002e480961b067000fa0803cf101395c851c1ef51c003c0a3a93700000c813808006f70398648014080033d0256348012081f0b50001d080ae080069d028c0c801c08145c00124d55d8000e5525fc0042413ee8000a0818f61000f8480200a44ac00dc7d346c002c0801e49019814806008000710253b4804e08046cf00b8a880060c4d14003c1429e4004e6588c80016084709b0002dc803208221b7000478803a0802383007fa48002082e345000890801e0cbf8710000048064080005906a3bc814a0803e77000888802608130b7000dc4830a0802e790170e88666080107910a5d4801a080af130001e8803c080524b000da080280809c35001a1080140da2e80012082cb070000c48006217bc8000608019931ed6ac802861ef3c000604d2b0000801b50000480c4450001c0800f4f00ff1880140800101012ef0801e081c7ef0005e480340802e0d000f3c8096,
  0x2f04f4002a0825895000590800a1ee6040044080bf5d0010f48036261c38002e0801b6b04ceb4800c080023914f5d4808435094c001a08025010087c880342b887000bc081e0490000c8800c0800dbd028c0080482022b0001c0803991007cc8800813274800ac07ddf000780800683066ba08008111110001c080055d0037f8803e08018f500616c813608002a100555080a80800101375720803eb14d7401240800b89002c1c85e815ba840050080328d0040dc80d2080044906bdb8801c2f0250001e020d84002408001b708001df021055002c080e2d90006d4800604ddb800360ddbfc0016667a70003810ca200054490478005408029d5019bd0800a026ae400740a7a8c00b207e0f000500801c330ce03080dc080051707f90880aa0800f4716cf34806c13bd0c00220963045000018803608027b301023c805435efd4006c0800d0105c10c8032,
  0x465008003a0800925bc352c803c080eedf000d5c80660800e9b1b15008008080010f0c733080041d5068001a5bd4d400b20803d21000f90815e2a447401440259ac04c20261380046080001f0f387c80546ef6c4001a080137b004060809008000df01600081183ee050001e080092f206904802408000c108001251af52d00140800af102ad64800a08000e5011a30800c0816493000198801e080016f08002090a473d00260801e71034210801608004c70e3e5c800245aac0004c08544f1000078802acc5b2c00662483b8000e0c9ccff0000048016080007f0d8540802a080ca0100089481748d01d401760809469000a48801808009550488488010024b280014080ca7f000160803408112a500034880120835cad0001ec8084084279f0000b48032072da8000a08044f902259c803c11b2b4003008010030089c4820c085a1850002a484624125e000fa080033b079d94801a03a2c8005808003f102e6c88002,
  0xcd81fc03b22c3ee000260800e21001d3c802405f1dc004e080c0bb00641080281e4320003c08001b12bdd18800601dc4c001403ab64008208673df0002108042023acc0006428a6000a409e8d80042084a6590001cc80040b751c001e08055670015f0803608191dd001a948018080043f005acc80140813283000194800a0808b070024488020083814f000148801c082f993000300801a57f1dc002a08000d306d08880180800bf503bd8883ca0800101080019118687d003886e9e4002a09e050002e03c54c00240a304d900000c8036265ce0004a33577c003c05cd94006cb02c3c004808007f72461dc81422834b8031208005812f6dcc8188080fb3f0044a480340800fd100636c8036084220b000120801a082c01100046c8010080112d50e61480324d98880052080742d001f74801e68b188003c0803701003b70803e03e1ec000a0800de52efd408044,
  0x800025080002b06f62500683dcf04001c086878900003c806e080099b9992d8800a080366d0080ac801238436000480800059080007f58b6f1002008010c90740b0807e081ea4006a32ebc000f002e320006e080181302275c8072080cc1d000c2080240803ee100c45880640804c57000630802c035fd8023e0834fc02061600d00066290344013c080011b08002090a8edd02040800c07045b04808c09abc4018a080033b005e08800e082d55d0001e48028044a9c004e0808d9b000e1080020801dd70071bc807808001330e6c9c80960800a670b38f08010080083f21b67080560809ebd0037ac802e080156b01c278800e0861f9d0000348022080023b010ed8804a081542b0016dc801e259e68001608ae4c000e081234d000790808e04511400205839fc004e080154101a42880460801159019104803006b42400b42afcfc003e1a3fd801540802755000f008078080035b0069f081a6080a60d001aec82a0,
  0x8080030005a080664f265400246a2504003607c0e000381ed19000482ed7e0001c080ba53001ae8803e08001b192bbac80b4080d829000154801608003df026718804e08135d70029f4804a1edbf800640817c75000120805a055e540158080179f0251bc819e0801ec50caf0083ea080119b114f8c806004342c001c080010f08003a901041d00241a793c00268475a002400802fa50008e08016080073796cd1480120804faf002d90801e08002c51ec96c800c081736f0004748032060068003c0800df34dcf60812c08183410001b880ae044edc006a080045508004930043f940c014434801a00801843000e48802a085d8350000648022084cc0001e4fdb44001aaa4d30001610bbdc00840272dc00a8249864006c3c74040018086c7bb00018c80cc6732b400960d5f0000aa0205c4018a080045d0213d8830268461c002a08006d30088c08022,
  0x2ebca0006602943400a85f956c000a08000fb014c708008cae860001c0ae5b8003e08008bf4ea19c802a02a53800a04a4a380092080fdf3004eec80fa27090000240802063000e2880a815af9800b008ec50f00006883a2050bfc00a008003f10126848020721dd402500da10c00023ad96000040808ba9007e78800c080004f08002b3058981001208d922f000024802c080044f1135fc804c080924100a76480020800185010e2880700850f110001f880fc0832b000620d76bc000a023d78001408178790004f0807011abd00170042370003c0802fdd00128880a00806037002208801e089c16900009c8026080abaf0002308022198cfc00240211ec000e08a5ed1000038802817a1080024080377f04f65080f2080467b036bcc800a08253610001c8804408008590142d0806403d42804be0280e4008a0800b15c7f88880b2080001d54beec805a,
  0x2959c00060a791800280801e0b00769880ae08086a7003ce4800611c2e0000c22ffc8003808138650006588004138bd000962522c400a80801381000ec4809e1ccb58000c08001eb0800257054b0100d65255f400c80ddbf401c6081f633000df8802c149da000160b571c00c608051a300853881460814ffb00226484300800a6f357384814a083565d000078800e402a34001830dda4001808005fb00335c80460a6e60000608000d308001f7024e7d00020803517030c508096080120d0095ec801608d46f900001880780530b8000c080094f02a6f0805008007b5007130807c0837d1d00019880022aa184002adc7ec000ca0800f6b00d2cc808002096c004e180000d630b50812a0800dd322b87c83380ff8740274080fa2500641480180896f4000e0a209ff000008800a0805003000eac8042835c80000815e090007e0809c01006c1480ca02dd200020,
  0x8033fd0629e480e40800115080016f019965000a08010fd00d8d880480804e8b005b68800c66fd20000608b2840090500664004e080010f86d378803608007cf01f6d4802c08004c106343c801062385c0096082b2d1000678804e676554000c754cec0008466a8c00300798ec001c0f186c00921acd58013e0bbf3c002e0aeb10000608070c300552c800805ccd4002e080003b1b3a088002045434001cafcd3400d208014b1003ee880b4109b3000ba080018505763c80a8080289f002e5c80420800a130029588068185258006c080004f0f5b4081260550e400460ce62800241301a001027269fc000c0814539002274805a081e5cb000870804e0800e2f2463cc801808013df0023ac802a1c72b000cc08962800a25c655c000292b450003a08361c004a4ff4c801d49af8e0004808e3700276,
  0x80072736bbf0802e0302c400d223421000267c525c004c08049df003b7c802a061e18004801edf80044080041b49f660800c01e178000a0a27b9f00000c80b604f738000a0804a7d005bd4800ebf3758008208033a3013f5c80180801039005ebc807e0801549003738814a5ab7b40072080018500c570800801d56000c058a26001480800c9502af3081ac0d5e68009a0adfc4030202f140000c2ba758001808c104f000038800a0800923004a6480021160200030080a5dd001a008018256cd000d20807f3d01015c80120292e800180350f8001e08095f9005b0c80581d1d74002a08000d301135880180800e21004bd8806008005291a2518807254b82c017caf0f9c00f60cea2000100803419001a40802028a180004c2749680002cd8d7c00040802b5502c604806c0d37dc00140800fb500259c851c,
  0x8002e7004ee0803a089084100003c80440ebe9400c0a7ef7c00580801cb5020de480f60da988006ea20754004c046d3402c04d5b94006a0800cbb0ef88080680278b00018732c8000461a3e74000c49b4d400500800337012304811208117ef001ea8806c08010a3000fc0800c0801ec500961881320803f7d02001c80a408012c10012f4827c08065b900157c8028910a6400540979b55000024801208000a70a96f880060f3b3400140803edb00cbb4804810ad7400300819ecb0002548046084039f0000d880c20841d3700019c80c6037e8800520802cdb02b08c81ca08001332f91d08064080006d08d2e8808008001b7caa5b8802a080089f1125ec818a080c719001740807808013912065b0804a02721400460802c9f05a450801e0295ec00780e2a1c000c085305f00003c803c0800eef2b659c80c20800773007d908180055150019e0803455013064800a08028670097208038,
  0x81b6af0000ac80b2080035b88231882b20a72ec02e808003d75a432c800e080041b0065788016082235b000b0480021db8c800280800e8f0bf7a8803c095d90002007e370004c086319d000078800209b64c900001c80d80800b5700266c80840bf66c019008299e900021c802008001e702710c8136020190001a5aaf1c004685b7b0007a08021350073b480de1656a00010080ed6b000180806008005a700b340804e0d980c00382e2c1c000c2333cc00cc040504000a084fd1d000150809008000b503267082ae4e2be4036009cc81900001c800c02614c00405bcd64004a08007b503f848802e282c6c005a422f28004e08006f1137fc4803009eebc00620800083141908802e08013d900d404801e080746b0004e0801e08157b70002f4803608004eb032418801e08002b3ae891c802a080004708000e3067f9900a8080059f008148801e0cc87c0086026bd00078,
  0x800ddb0057248296080022d0183588034c148b0064a080083f34b87480120801a87001888803008009ad9c5398803616a7d4005227b9b800360800b8d001ecc80020801ef700246880660802fb30241ac8042080161300774880700800c9d0026e8801e0800b89004d1c80ae15e0d0000e080266f0058dc800a080003d0978c0801a70b8bc002e08000bf0199b08002080044901b04c801c1e387c000c14937c001e082738900042080080800097043f3080d00a0cb0005408d14b9000048841c0e50f001a20802ecd009ce480f20801c73000f6881a2421efc00ba08040db00ca50800c05f6b8003c080072700d7a0804e3fac44001830cedc002a7d0b8000421b9e6400440f9df40034080076d4b279c8068771e5400300802b3f00b774804808002dd0133048006080472f004240803c1d77e800841588400042232c1c000c08e653d0000148058080079f07a694802c,
  0x8047b100eb74800e089e779000020800c080384105958880820809cfd00099c81b00800af3263244809e0871d5b0001b8829808020e3069a0881d4080009d2fa81080ec02c9d801623a37bc002402ef4c00040804c730144fc804208054f70002a0810a056ac4006448d7dc0018080202703d1f480600ba864001406433c001004f59c0050c203bc000a080148d051f18803c08000a308000c5a1f5e1017008027c5000800800c2e6c8802ac0801e4d0ca6d083780804ce700fe20802e030c0c001e080224b0017288074dd5a2000720a2f7c00282247e4002a08003f1af2be8803c0800139012660803208035d5008a5c802812fffc00729d5fd8004208009051a3c04802a08030d101041080300801fe1181b90804e5d1fd4000208058c1007c108090b633b00036084f28f0001dc80060800709003968801203be7c00300800233bae08c801208123dd0001f0800c0800133040e98803a,
  0x815b890003f0811403f10800660804855003ffc800c08094a5001b848014493ffc00300801ab901a5f480660804e1d0005b0801c18000058be6d881da08263b1000c3c8072080107301f560800208051b90085ac80360c7db000a808007791a0aa0801208066f500995c804613e75000bc0803f79000b0880240800c9d026b70801c94cd88007a0802c4100112c802e08020b10169688122080006715a2348052080050337bc0083aa1e7cc4000c0802987011d7c806a0e37c0001e3bed3400060802f050032b8803c08005db01d70080ba0ba5f4002001f5c4001c0d4814003e0263f80012080012508001e7093545002a08033f1035f60802808124130024f0802607ec5c0036022ce801f8086254b0001288054042c80022e0807091000e9c800423c6f4002675e390002e0800053080040f0c8ff5000e08006b96586588010080a1ed007338800c0800277a57260801208029bf0059ac805a08006bb33cd988006,
  0x8119390003c8801e0800c110ac50480c01ae0cc00d2133048017a080044300a1e4818c0801625199154809c08034af001c4c812a0c8a9000060628d4001e080058f0c2f28800608008dd002d248018080013908001751f45d500247131cc005a35cd90004405fbe8044a0818d7300017c8046080142f150e28802a080096b97bdec806003ee8c008601a75800100800c952a3e58806e08186a3000ca4802208016ed008508817a080166d003bc4803e0852ccf0000588030080130700881880180800f430026788072897c8c0010080069d003bdc81340b9395900000480c06e58440060c8431c00180d30e4004008401dd00005480960804483002be080720802fdb002dcc806e0eb2a000ca0801e0b00a6d480500bce5ed00000480463e26e0006e27cb0c000a08034370017d080300853c2100003080780800f170c24608488c5dbf001245e4d4800b00804783023e88806c190b700040,
  0x8081bb00258c801e0800097093a98805c122f6000400801ab90008a0802450e2a8006c0800481267c0080920874e09000034803c0245740096080565d0058188034080f3d10040b080320c496400406396fc000608011150358e0800c08040250006a8808a08010f3042edc8066d4c4a8012008016b50010688348081dfd700034880022904a4002429482c0066c10c00003408522f70000d88038080199905dd788034080001f08003fb0d0d41002a0fb5ec005c0805b2b00158c8006080babf0002a880580800dab0030d88018080006145dab8802406858002e80326d002120de5a4001208007d321a4f8804e460a54004c2876c400140a9e2c009c087fd89000064801e08011d701fa68801877e4180058080015d0305b8806c080872f005460810e080018d09dcec803c03e4cc005c05467c00fa08030cb041d6080aa03db5c00a6080006d11ca00801e0b5494000e,
  0x8000470d52dc809e1560a00006080025108005cf00af050112080e4b50047d0806e080492b0015ac801e1ad238001608001eb029ff4805c10dc8c0052b2fb900032080121f0021f480221032a8008c08c83000a2085a5c900026c80940810a410010ec83fc3908c400c2065d58001e080489b026a94800a08002ef1c9728800609ea1dd00000c802a0800259d0bc18803208001c900b5048034158bd4006c08004d500d1c48066080008908000a30f0c7900bc08cb0ab0000508054906c98004602dd8c000e083e1ef0002c0804208001c102ea74816e1bf9e00108d661b00024087260b00002880284a9a48000c0d416000e408007cd0eb93881ac08007db4bc880803c080433900cdb8807208039dd00657481b0089d03900002c827c020e7c001608063f500072080080b0f9000044e1a5800426e571c004e08127630003188018195a08002a17d45c006008338690004ec8048,
  0x72a00002e059ab4002a0801b73001950804e0819ab10001ec805403198c001e271290011a0282540062081082f000158803a08004a300ecf480180dc3bc00e408b62c001435e0b400a8080080f001d9c80720845b390004708190080b015000990813e08004bd043eb4802605cf080028080032b087708801208001eb05e50c803808011d10046fc8196113d48006e3f7eec01c208000ad090b7881b61a041c00540529c400c60803ec9000b188070080044f32ca788008080071f0026488034abc240004803e130001e080148d00285c817036a8c4001e42b81800ca0acf7400ae0826599000d3880c237dfe4001629adc80092173b6c002a087221100004080160806d5d0012cc804eb6eb48036608013370b03dc81320831a4b000138807a66d83400ae080010d02c6d8810008107ab000438801e08053b9007a1c809e080470f01c9008052,
  0x8007797cb8cc802e0801327100ae8805a08033eb01cf2c804a04cfc0000c08000590a78788022082892d00060c801208078fb000fc0801e25bfb400500b8a461000004805aab4c90003a080095900a62c803608004bd02e230801a06e12c002a0374480094ddb2600008037f30000a56d96c0074081cf9f0000ec80d22bd71000a808010b1003fa0811e04dcdc019a0638f001060801163016a1c810e08001af016c38800c0800a3962163080566f2efc026e0800a930047b880360549cc02b80591b4008408026ef07df9480b401f35c00020620f8001244d0d4000608049690425f8802828cae80020082d8fb000a28801e100001332f62c80280802ff900a71c800208008ef1027b8803c136d90001608017a502867480320c0dc0012004eb800244165d6800442b90d0002a0aa1640078136a24002a0800595002938806c,
  0x8000b508001190e07190032024dc4017208015830203a080025fb62400286e5a0400020800133010bc880420800557006644810602fce802541304300088080025972ed00846e08028130045e480b487d35c002008013430244dc801c0824abb00054c801a08002518027b08006081254b000424801608583e10000a8805008004bd03bc38801608d09c0038080d71500026c800c0822d0f000994800c833fe4003a0808563000d688002080181d003dfc807e08017e102447880ea05590c007ecf40b80004792060006c080008b080040701ab3900380800e09569e78802e080027700a8cc80b0080008b0a2544802208000fb021888805608bbe0700001480e408773110000bc80480801da704cc0c801207cc70005e33249c00305acd8c005405c76c00503ece0400105989a400980801df900763c802a03e9a8000a867654064a08d700028008000ad06300080080836bc90000708006,
  0x88764d00007880120800d3d00129c80507308dc026208004c100d4a081dc21b57800302f3498006c0785f00018081a69b001100819e08029a7002e34803c03494c008e088260d0000f08012024dd40098080d94f0006048084180001f237644803c29060c003008000951930fc801c08256ab00026480f6224c88005a080ee810035f4801a0808551000f50803408003b9013ea8804208006fd003834803e03e738001e19265c00362e61600010080031dcd974080182647500026082a9c01909fc51c001e08000f1080035b0658c9017014520804186b1fa80060080004708002e323b84940f608008f900300c801208010a50a1a4880d4071f200048080a4ff003df080102816100018103680005c4a9d5800d6080048b36a3a4801808048f701de448056067b40000c0807ebb001a188004048ae0001408ff08003009f4b8003c080cfb5000520801c,
  0x4ae69401a480e28c00fa080004f0612008312080030512474c82d8080296f000664802808001750834548014082930f0000748040045c9c00420a8b70002c75d658003c08000950398e080c60801999036a4c8022ca8930000808003a9005200801c08000650324d880020800d136ec284800a0876c31000030809e080015d570f44805266d2f0003e087d1c0022080e791000ab08048071e80000c0802fab000cd88012384dd4010802f76c00da080083f05a6808082113b74008a0800c8950ea8880140800ec30c74c0804e044b54006606b3c8008e080042d02d51c8212080b28b001628810c66cd80022e080109123d8dc8018080015b01341c8012083b4ef0002d08008080033b0049408006087c82500005c800a02c220007e0809d310001a48050153bb400220801c1901a34080960ad154000eba2018008408007b5047ef0801c08008a501a5c88014080006708001391496310034,
  0x48138026a080602300180c803e1a541800ae4ff00c00280800335011154803e08186950000a08030b72680002821b25001f807164000d2139e3c00080801c13000c448022080cd49003dc880123dffbc00060803b590353e8801a03f0ec00720800827032200814e0e67fc0030080024b0638948050080011b080023302a0bd0018080b07d007f7c807260b0f001420e694c01d4080139f0052d481aa0800f670010b0803652e4d4002a27c270001808006fd63fa20800e08013eb000d4c803c0805d470003648006080062b06c4c0800a17c79c001a0804e2b008ae8806c27ef60007e0759dc00300c6f14001c0803e8100335480980803d7b0006ac802a0801b312097c88036505544002a84ea68004e4f92bc007803c57400521a69b8000e08000490e3b3c801e0801511001dc081080802ff90048508078a1d8c000040838827000108803e,
  0x800529011e00804c0ca758001413d0c0005e24decc004a01fed000100800977008370800c080043f00ccd8804a03919c005408150c100186480c05b569401c218a71801ec0806ef900b6e0805808000c51e9330805a2c3bd4004e21fc60000629a63c001e080202d00faf8802c0801307012d0080c4080066516423882360991be7000014805a37ddb80012868e4c00164018980018d9ba38006c0803517012f00802a49e984009008032f30086048114a8f4d4004e0800cb905848880208c13e8001c080191b18bf7080d402d7d800b20813d9300048c80740474ec0010080010f31416c801a080047f5e03a8801c08353e10001b080201f4a50006620752c003a084210023c0804429045e3882380803e1d0090d8808601ac44001c08001cd109ee4801a1f9010000608003d703376c8004083744b0002ac803e16b7a00004,
  0x2b7b8000920806521000244803a0800283028458806e0804f85001e948016100008b1cff2080300800b23003a80807a0517840004327b4c002406f504001e174300002608002093fe46480100801e4d000e94800608008690a9b7880da080380b0015648016080077300b1a8800c0949b0002008006ad0506b080283972000074028d48005408861000360800295080094d00691d000408007db0401f4804408015250018748034080089b19ef548012049638004808009e3005538808a08000c708005030221dd046a080025102d550801208098f500077c839c7bd79c003a08000e90140a0800c0801849171408807408003df267ca080ca18126c002c0803f0b001ebc802808003590b9afc802408005951ec3b4802610bd1000100668d00006080207d01b9cc8008080076116162c8018845af4007e02c8e80064362b200002080059f3aba4c801603411000060820d710000e4802a01a4f00008,
  0x80271701f77080800803bb700db5080780800c9d0075e080b80af77001640801f670012388270157ce8002a08001f303c184800a08016ed127fe0804201e474003008001af0bbadc8020080037700b0cc807c0800277006fe480066eaf78000e08004b1003b3c807613c830024e080010d03f9f481f0225aa40084368bd4003008003d100a83c802a080cc430008e8801e093914d00003c80080807877000214809a0956b800ce0800fa701456c80e2380058001a08009e30caf6c802208000bf02dde0808c0806d7b006e48818a05916c003e0477e8001208006d30211b4807205deb000820d473c005008013ff05f0848042019fa8002208257b3000084801e0803aa5064d88803c0297f000142f59a8006a0800e4b05ecbc8024082af590000cc80a4a2b4f4055201b620002212a6a4010a0807ca30002f8809008003350071188054099c80003603d24c00ca,
  0x81bf3d0001848040080067902c1cc809e10ce0800180800e350086f880580800481005bf8801a09dff4000a080bef300a830800c03f228004e01c6a40060539bbc0224080385300c04c800608050ed002588801e0876af50000ac80a608000e33ddee0801218cc3c0014080085301bf6483d02c72dc00740802c0f089b6480221daa6800020800551005294800c02d4ac00a6080322900e0a080180813607000ab0802a0800e9b0ca9ec805a08006490e9da8800e01e4fc027c44f9ec006a07224000e0536c80004649f29c00b01bbad4011808009771756748090078e94000e080406700ae68808401a0e00052538c2c008c4d636c0046675768001208000ad0549fc805490d50c01940809e5f00892c81420800c7700e2e08072080747b0182ac80ec080003d08000e909ff4d019e0a01a4f0000088004921660000c08001f727b118800c08002830f7a108030,
  0x100002b480090801e22a58c007e08008bd13de9881dc0800089108be080460c3174005408000c702c904800e08027e300467080c6080065b02bbc480dc0800577188cc480129a4d78002a08008ef001cd4804e0802d0703a3f88020080080f006388803a09288f700000c809c0814d8500041480c20b7fc800c0080acd90002f8801c080a56d001710811008014a10630b0810c083cd5d000048801aaebd7c000a0800139070f50809602700c002c08e180500004c80660809283003ac0807c687ac8015e080013303cf4c818008002ab0209e4800422de14006608000df250f68800608055b100030c8044080c707005c54802208000a3080051104e1e1005608058a900216481f00800cf700501c8050080035f00537480e20800059077f1083a401bfb80024094504f0000208024b52f38005884f25800661d1114003014022c001e0801a7d019980806e0800fad004b2c800c0800b7b0049dc8126080003d08000490947c100225094b40074,
  0x8004bd0c7a9880540a92b0001c080031309a8a88084dc01d0005a33080400084d8f3c00ae08446d500049080d2081c1ef00009480f6080079f3c6b8080342c3658006c0808225009240802c08074b900ca1881c80628b800660801e4f0eb544806a4f2288001a0ff7b4001c0212f400123388f8000c08019ed002010807808002e706582080140836689000058801004cea800b408000a7569a90803208029830005bc80ca0c4ba80278080026500b438812401ecc0004466d0b8005884b1d800120800971001a648050142804003408001fd137f7c81c4080e68f004c1c8078024d6c033c08004490036c4801638ed40003e1a874400880805ffb001194803608002a503b6588006080b3ed00030c80361a17500038113e60000c034588018c080015b017170806434b2e8004203fa2c00721d598000020304940016,
  0x801a3f00bf7c80c608008ef026ec885fa21c48c006e0a595800ac0f32a0005008170e70017c080360d3da40072080020b08003d700701100240a08ce1000008801008001a3080025f00a1b900020aa19400640803e87000ef4801a08bd4e100003880105b1748003608000f106105c800208004c16516e8804e0809ca300178c8048031a2400041067640170080169311eed480069862d80052038bbc003c53d50400260803b8100eef080220576b4001a8df98800600822a05000a5880040801b37001c508072410fac00421d9b0800060802a83009084804e081015900372082400cc660011a080008b023424818e08000df080035908fe710070080501d015f90831a054a84000a0802947001728801808abe80056080141b2337ac8010081f3490008ac800e0800821004db0805e0802b55030684804a080155f004840800c5268e8003c746d10001c4b6d98005c02f8400054,
  0x81051900031886b008018f5006f68808e08c324500006c802402313c006008007454bf39c803c08003b94a993480066bdd20009802117000640c7878008a02ca2400184639a400140876c5b00002c802408000f108001cf039405001808013571676a480460800191009a98801e368d9c00141388e400a02d656400260327b8003c28b6b00012027c040070081731100024c80c60d818000320934201000014801208106430002d88034080138140083080aec34a04003c0800cc774de7c80a4080f1150001948154080dac9006da480f22541f8001c01bc30034a0800b89006464819c166e2401dc080d74500278c80100290ac003208001bb019da8801008000fb083ec88020080121f002df88082080085900d1f48024080011b08002a500cffd00380800f170076c480301e33c4001c080184901abbc801e0e0e98005c080025f053300805aafe7dc00120c5eb8000a,
  0x801a7b000974802804697400320803bd700ffc8801c0800fd33001808054080025f12c2288024afadf00194083f09500009880780800ed115dc28837004dbc80044080130d005e10803051d9d000900a41357000010804e08052b101d0ec802a08008cb0020e080160a03bc0038080051b44cadc80220801d5d0018c08006395bd4005408018c70058bc80c6164e80008008000b30a52808052094b46f00000c804e080510b000b408026a0581401ce080062b002828818608001070fbaa4815c080122923888c801e08002d7421f18804851b55800160a946d700000c8042143da8003218ae440010080cc2300366c8050063224009408005810052ec80300f6dec00480800cbb009354804871193c0026038f000016262824003c1aec2c000e081b1b7000ec0801651cd2c005a08000df075c6080a8080032902b7108018080103d00282080b405b278001ad0688c01ae,
  0x80020900f5948006080d32b00039080728710bc003e154ff0007204319c00780c8584002408009ad00d91c800a08001b12caba0802008006410b2720803a0800b230150cc80180803cdf02157c803c101604004408001f700890c80a07e0aec007e0b10000090080ad5f006c60808c08047290088e880b2082678b000654801408049df01c08480124dc618000a2ee774007808017cb29b4c48480081986500182482a0080396b000c9c8006080115f050a18804208010f3050994805a15d950002c2833e80006072c9400240800097042554802a4db5d0001c0805683001338803e091cd2f00002c808202eb48000208006853f38448054080074b00a4b48070080796700021c806e5980d0001e048314001e021c2800182700b80010154b18002653f98c019cc5bdf40044781dfc00e208c922100004880680801c4b00b31881aa08004cf103cdc8024,
  0x85b3750002ec803008120df000b3c809c08074a700b78c804208000e50108e0800a0800d1f002fc48044080264b03e2b4800608005fb003d28809a0828df500006c8060080f3c100680480060ff04800240800815006f9080189ff840000608e135900003c801e03d158005c0802047006c40809408016db004308808a502dc40366080174125ada883ce3b1e54011830000030800061a48de500120800edb0c1f988026080024b0bd8a48052146fb800083068c8005e080085301065c8044080017508001d3009ac5005e080c775008b68805608002a1010cfc80660800abd85fe70802401f4980004080022d3d668080620828dd500071c806c0825ab30007ac80400804b0700033c802a0633900060080025700ed30800e0800ab50028548024080514900f0dc809a08001d30098b88090080a7ab0001f8804808002410ce74883e001dd88023a08002930433048394024dbc001a05abd8000a080022d039f84802c8b64e4000622a8000022,
  0xc65a1c01f60920b800f2080763f00034c824a2c89b0002a0802eb10111fc803c9ee47c000208000b5080011547d941003008624970000a0804e2bf58c000a080032b004b9080248b303800800f3d88002a1ec064006a01b6c0002a0f432c003c09a045b00000c8134095d1c0066080cbff0001c080700c21600030080011b0f0a80802001a8c000640ac0380074080015103ff7082466a9e8c03821e870000d2080007f04fefc80300cd14c000c0800101011364805c2b939400160813feb000600801e0800abd02eddc807e4396f8005402a66000421f5b1c0026080110b008350804c3782b8005008008f902ace8805808013f3000be8800c77b470002c04d9c8007e080148d00a904819819b5b40016080011502d7208030080120d0ddc408006080030101ed448038081d2d9000cf480820800071065dc080b40801f99000738806e,
  0x80739f00c4c88038080b7d300033880f408026c90008a0803e081fbeb0002fc8054030c7c002a0808759000488804e20efe40088086057b0001ec801808086d700045c80b0083d47b00004c809a0804d9b0010c88042aef0fc0050133dbc003c29896c002e44ef8000265d0554000c9e913400ee080004706ad4080242b1d480014103630001c082c6cf000678800c90bb8000382165b0003608004071cbb5c8054099334002a2881d802b00800053080005904bb5902546556a0004603449400860801cf90111f88042080047f03610c809c080019113e4e4807c0657e400746109f4003603d000008a080dab3001ebc802a40f05800ee080dcd3001ddc802011652401800436cc0034080055101d8448044080c27d001924805e07e930001a2cfc140004080033d01503c803c10f1c4001203e32800ae08000f108000fb014c4d0194,
  0x8036bb021ee080d01f45800042a46994000e080019904a360802e080659300033c81800dd45402460e4b28006205131c003a08011052d7440804408000f1c979488006107c24002401ea3c0084080aea7002384803008005110041b480fa0772680020080329f000538801c034530004ed0407c001a08024d9000d40803c495da8007c0881067000030803e0807f15001e6482e6036108029c080cd090036b0808a15776c018a21dc68008008019b1002b48800c08002570abf708010080016715b790803295bf4c0016080074b00b5e08018080e6e9003330803803dcc0003c080010108002e30b30d901480818c2300010880b60802f090751ac800a08001bb13099880620803aa9001e04801608050e30009d8803608d676b000024800e08003fb212e40805a0804be901f604806a08ca8f700001881a41eb2b004342535c8000a215afc007a081d27b001a8080525c75f40012,
  0x9b640c0026080157d0018108028022ec0000c552678000208380fb000584801e2a59080072081dcab000b84809a068cd000260820557000bcc807c08487c0006080a6bb000f008062473f5c00400807ba10009cc8012034b48009e08001a500f7ac8040022e9c01700809bb700017c817e080007f228c00819a0c8434f00000483b409004c01900802fdb00189c81347daa94003622f750001e3ce51c0010080163d003f9c802008b75400127dc9f0001008f868900003080140800b47003158801c08022210014d080062ce77c0048050c94008a0808cc5000480802a085723f00003c801e08005094a3c10803008003710aeb7080321c96cc005473cf3c004c08026ef000b348056036dc00090080058f4837a08010080594501440081b20800e351f689481187fcc1400384bc86c001c08009c7001ee4801208001f3013ce081860800029093f6c813a,
  0x83750b00026480f21bb2f00034082dd3f00037880c008bf0800ba08015b5004e8480b4080142f049d048078083e48300038482000928bdb00003480060800b1b111190804613c08c006e115a78001e08004cf006c1c804007ca3400080807507000dac80040801931012834803608003f1088b188144080857b012ae0825808000df0319b081d6adfcbc002e0804409002808800e08019a3040e4c801c082f1f50004ec80c00815175000ef480ce0800dc9116398802401b5f00096037c240022478c800060080035b009840802c08017f300b2a8801e1aa04c001608007bb00e1008044080878f0002388078161998001e080119b01b6748036224aa001d8135030004210001a5013344807208000a704405882a202f3e4007208011a10043a08304080015101ba6881b8a38218000401b6600018051cf0001406da78000c032ab0001c03eb680092080015108002cf00bda5007c,
  0x802141007c80809219b88c0036085f3db000070812c0803b1100095881064bd56c004a07d7b8011203971400306a898400184f5444003608001c1031ff880380804a6b039a788028b5d148008c0800685146000822e01e0a403e8d56e4c006208085db0136f0803402a438003251d7bc005808010e700efc48012081ed310003f080200730f0007c02fec8004a0801eef002efc8016080698900bb0880a40813f250001f08072080060d176324800c049b4c00d60800c912deb68804453a100007602178c0048088492b0000cc804208002a501dd0082c00671800042da6bcc000a09d8b3d0000188020080108501b968800a08001f303843c804e083383f00082880b619768400e40800623005b34820a2e9870011a08005d10cc85480f608026b30125f0802a080074b0fe7a48034080050b00a524800c080b827002cdc8078349bfc00aa1653b80022,
  0x208ac400380801163010ba4802e01ea08001e08000532b4b74801208002bd011568802608b11bd000064812a0510d8002c08002b300cdd080ca08001a30284648008093c1c0016082d2e7000720803808004c15e35d0804001d490004252dd84002c0b16ec0046080b57300a518801a5b165c02024d457000c23b27540024082738b00005c8064080888500039c808c3909ac00585fce8c001e169f08006208000c137b87480661ad838001e0815061000874802407b72400460800d0100c4f882ee080417b030c9c80020800745004808801808005655cdef880be08a6819000024806c0803dc90046bc808a045ba0001e2a65ac035a080025933fc3080140e1a18000608003730076b480b40802a8900aebc808a080076d14bd80800673777c0042772d90003c08210dd00030880c401a6d000b61cc1e400123f1e200064080e72f000168800c,
  0xad9a80046080062f18324c800c035e5c004e0246a8008606417401f00802cb7004e84801238ba28004808003fd08006650045d9002a47c1b40008080c76300097480129049400018187490000a0843f310000e48006084a5610000308066080d0c100012c801e0809ca30063d8805014480803840305c000481c6fd0006608004a30119248090080056500548c80100fec9400ba080013706c57080cc08008f50abd0880180cd548004808035b700f078800802b7f8002220f574009c08005a700342c801403d8f40078080299b002e0c8168080136d00292481c603160800b008143fb000338804002f088000607b024007408000ef092c9c81000801f99005c9484e0080460300d65c801a0800e1d0b6110800655feec001845e9740058029154003e51cc38006002ab9800280800e9501ccc8803c021660004408071e10092c883e2,
  0x8009ef57051c80180fd8b4012009e8a0d00000c81c404e4cc0436080074b00b790803e0801e4f00746c805803e5ec0012169fe000300d3740003608003b90162b4801e08017bf00271880500ba4d8001008000d302572880140fd330005202b49400de0816f1f000330817a08195a3001af4801e08010af0a15e0802c16bc880036080038b004c84801008024c50dbbf48074ae43cc006608004a3003ec880d20800a7561e06481d408000ef05ba5483a0061aac007402ece400a60aec18004e219804003805f4a40004081dda7000da480240802acd001fec804208080e1000348802c15da9000100800bdd5d8c708014090b0d700002880b208b6c2d000024806e0bd1a8005408aad010000208046080bc6f0096cc806e08012fd000bc8842608013df0d7f44801e1629b00072080011b080018d00cfa5014e080bcd1001d7081ca0638e4002205ac78002c2690c0000c,
  0x9eb9d40002080438d00df4080640800097022a588006080071f0024e4806e084a3e30001708244058ab801dc5d3e3000962e351c0010080bd4f005064801e495c78004e650f940042044b680012080b59900084c8026b7e0a800120800209007004800a0805761001380800c0710e800680fc95800300b3be550000088010c688c8001e74820c01140800b1104dc7c8026080103d1e57b880ac1ee25000500381700154081715f0001c881e801c0a8044a0852a1d0000dc806c929d94007e02c4b0000a08092bf000cb4801e54d740008ccb73b8007603f86400b0080759700835c81380800469006dc480160a3ec000060800265012bf4800e0800b6f2de8488010581238006003049800181ba068001e0802ce1000bac8018d64e5c003e68ba20004e0802f27006dfc802408005810318c480040ab1ec0030,
  0x31601c02b80800f3102e1e4802acaa150002e0b36f4002421d16400240800bb9003da480320800edb2cb78080780801b830824b0803a0fe004002a08034bb001338800214d1b4005208002f90b37608012080094901035c801a05fe580022080224f003b1c80c8089e34000a080018502d8a080120807b370125ac80260803f7d0004f080400800095026eb080fc080006108000f103bb69004e0ea05400321be40800ca08032cf0004d481c207452002103aa4c002d00526e00024080002f91ad18804208000e303cf0c80080c4ad4001208011a5039ee08072080050b01e50c802408002f5006644800a080467b003a20801408d198700002880120847fff000074802417ceb400a6080023370da00803208016d9001b4480580878f4900009c804a0a715800340538b0002608854c0012080007108000c512688100e4080033b1ec028853408006530034d08004080ab050070688008146168003a,
  0x8021130a64cc80245aaf6400360804633000a8880e208009c70e17bc803e080d1d50026a8804e8b84f400040a07f4008011446c0034086d9c003c2e4d9c002402952c002c082fbc70006c4809a080682d005040800c0800067080008303ce8900628b51c4005465411c013e8e3b4001bc7c5b4800ae43076c0150822adc00b49afd24040c0800cf7001a7c80840808293002244801e0802ba90c1b48801e06d2240026023c800046080092500ff3c801808156a90005f4807e080051b005a78803e12b6d400a004af040006080089f2fac00801a16906c002208003df2bf8d88042089be19000024806c11bdc4002a0e08c800301aff280062081e03b000dfc803a0b6040001401f898004848ef68011a080066506aeac810c080388f00461480da0801e0b00126881260e2e5c004c08006793c2574805c08018b315b86482ac,
  0x801d750235f0803c080004330b1c8801c080024100d4408042052c8c0008080e09f001474809c0beb14000408000fb080010101ffd500120f26e8001e025ecc000c90741c003284be90000a04691400021ed1f8001c0808ba3005f40809e08014330220c480660809073001a38800a02fd9c00ec08004190045dc807008000e905033480020808edb00f718806a0ebd1c00502ccb7c0024083705b0006d480240800c9d77eb74802a080ddab000950801607db5c003816d71c00400800067027d8c8012060b10002a081a8f900057c80f0080169f04ba2c81be08000b502a3a0819c082550100031880920800bb7001a848034650f7c003c081fc190003fc8512049f40001e0802a1d058b5c8082080263f08f5808036080107b0c6f6c804203c81000540802b4f016c98801401f6c0002a0800ae708f834801e0804c2100241080120801a0500163c802a081bd310000b8804c08000fb054f60804a,
  0x80001d080018d0fd801008a0801633001a04803c08e3dad00003c806805dd9400e20800013080013d185a6100960800dd50026ac8002022370001c08010b1017c2880480801bd7023b98802003abc80054443f0000b44ef15800340802dd307161080360800115080040f028a1d00121970a0006e08009eb03f2e4802e01efa8007a021dcc003608dfc8001c080009d275550803e1383040028082209f000594808aa1ee30001ea44d5c00e431cfa4017a08173d70002b886ae08194c3001764800e166b80006a085965700024c80500205340004080007f06cd5c8030047a5400140800f0705936c801210f6280028080110b009f78804a352994003a0800b99003c00800c080bf890004c88042870504000e080676f00225880d03879a8000ed38b54001e08072fd00031080280ca500006e080099b04dc0c81d205f28001941c85480028024858068c,
  0x6d290c008c050ca40024082089f000454801608001f78e7d30803e08003e5782dac803a31f740005405ed8801c228bc2404160800d85004808801c736bf0000605654400120800049080007103ee810060080138100d1408078042c9001a608000b308000e50ff49d00b26854a0002a8addc40012044dd8000e0801ddb091304802a081dcb1000188801008231d3000078800e042c2c004608009eb046b308036029a6c005044a7c400dc337efc001a080085d6b81c8804e081943b000fbc802e0800257076680802a0800dc7377544800e08005d1002dd0804e08040210024d482a6080002908000a308d47900d6197ff400f8737f2c00a64089c0008c10b29805401f6898002e90a224001e0498f0000c253b180018084f9370000a880120cec940026080174115cf98801808007cf2c1d7880465e3674001e01a8e0000e0285d40022,
  0x80060700bdb080789759a0001c1d401800b408435e50000c0806603b5ec002a153c60017a916eb4008a0b29c8016208002f900a0d480de03af0800ea083408b000144801e080042701f938803208c2af500004c80160ceec800200802c930044c880300801ba7067fe8803a081fae9000084802c0803fad00086c802a0811989002098809016a1f804c0c96f18003662e2840014081708d0004cc80422b3d000012080127102428c80305baa040030081821500110c800a080028d00a9f8803631efb4003e08013d909782083120802665002684815608007790a08b0802808007eb1b9c00801e56f85c0012080062fa7bf208096082fa1f0006cc804a3a3de000940809d270012d8809e0800d21001acc802a08000ad08002ef02fe49000a08031c3000bc480323ddf50005208082d500423c80080824fb5000394801054582c0002080092500287880220800257080051b00939d00500800c5f849e24801c,
  0x804e1d035b488022088ca4003808000d308000ef26f89d002808002f50108cc802c080a4750020fc80340803f8b028b0c807208001f7080075100c781007a083143f000244805a0804efb0022d88034080008908000e50364b1005a083e40100015c8002511c1802c40801acf005b7081d42386d8000a080b9b700030c802c351e2400e20a0cf80018096d380024080010f016620802a08af381000024801208000b3080069d017fe901c4afdae0014208010f100b46c82a25cef8800d80803029055a488010081bf23000348800c975f30001e07ad24002610989800484bae980070080008301f0f8805a0800ce30028a4801a4cde7001a434e42800be02315400fe0800955003af08010082b87d000690800e24f26c001c2f8734000601e21000180840f3f00006080560a589c00fa03b7c00090080939700cba080960807e35000ef480b60808cad0037e8807805cc48000a08c97c001a,
  0x8005fb02312c80781a368c0022082bcb5000108800e080acaf009dc48084c9f43c001c0810f030001bc80180801541008274800608001eb100da08020575620000c24a4a8001e0811d25000c7480ee080046926ccd081986b69400336377454001809e31c008008008bf2754a4813c0802cb3000b4c83a20803bad002ce8802c0a92d0004c4f8888002a280b5400263a8188002a3798440012117ee0002202fbec004408013df00481c80540f87ec00460801837010f20801409dc86300000880580397f8000808045d900b24880280823b7b000bb88008080f209002ed88088080052f00d998804408183b3000e00804803a670018c09396a9000028811208018711966748012468090003e0424c400780802659000aac81204c544c00fc0801d7b0333dc845444f61c00065ff5980018080246b00082880420e0ff4002a08157990024908044,
  0x16651c005a08001190d24e8803608005cf0510c4803a0420180086070b7c00460543f0009c080059f0036d880188041c80012054b0400783f90fc001e080098901090880025575f40006afa2a8001c0807b2b0023d0804205109c00aa08003d105e5f880280923be3000048803c0832a890007b0810a0566bc00940801df900a1c4803839b41401a4081e99b0001dc810e04bce003e426a4a8000401d31000420851d130000b480123abe28003201eff400160800481009ee8801208003770d30d480720802665003e108006135564003e08008ef0c82a880dc0800199080095900a7d1001e320ba400300804847003d14801a0802897035f80808a08028bb00157480600800a9735e3cc82980800443008c34802a082345f00019880240817843000d20800e0803dbb01292c801808017ff0181048064200fdc001e080011b08002cf00f5710054080013d03f0a880486217080056,
  0x82a5a100087c800601a38800540800089024c9080120800a81028a04800262b5080064526260001808077f900b67080d2080084100f90c80207704d4003a152b68001898a0d8006eb584f40084084a70100007c804c01ea1401c20801d890009d88582188f94010208009072b8f60801a0ab88c007e0800abd6657b0805a3c9de400120854f61000148800441e2f0001a080c18d0008e48004080ed59000b64805008019b500449c8030080101f00669480340801faf000ccc8084081422500093c8012080006508000e91fce01005a085eb890000e480120800ce38e2678802605087c000c080195b0010f480542a3004001e08031ff0234e0802e080099b67cbcc807a05aa90002821c6c0005a0800d2100f68480da0d185800481f24b800f008039a10018f8811415fdc002280804d9502e81081d467bb6800ca081077d00549c80de0801bef019a5880740ee990014a,
  0x69d3800ba48687c001810000490f6abc8014080031d023a0480103c35ac0030238bb40092080090778a5e884f23a4044005a0802653000c80800a080025f01020c803608036f700480080183cb2b00002080a463007b3480e8119e2c0074080016108002d7039ebd00d60820f09000108806208061e1001c8480480807af90002a4801cc420fc003609489cd00003080140801d5d004e388022080c3b5000684804a8a94f00046097deb100000c8006082f08002a06d0ec000208003470ec780801c325578008408022bd00ef408138080173300e7f08014082ca9500032880d208032b700785c88463ec2a80088045b880048080091d90c3d8800808010914cefe880040336c0001e0800f7f0093cc802a081a0ff000b108018cadd0000140802d710a2218800a030774001e01b438003e0801ee319d4bc81a40b0144001824cca400120802113160150800a0803ad50047c4800c,
  0x8092f300356c801cb3186400027ab8c8004008055f30002e8809008025cd0010c8827e08000ef0290a480d2797db801ec101dd00058080003508000df0783c1003c080d75700025880369b18f4001808cb8c9000054804a080031d04ec6881780811357001818800c0807a27006f90800c08012c10859c8801a0e3fcc025c04ddcc000c231d1400c6081285d001218803808007cf0196d880060801cf301f55c80245db6b4003c02993c00facfb4a800200801f6708ad2881320800d21005f5c8304082a13700021c802a0800097080015101882900080801d710e95e8801606cfe40050081735f00037c806c080003d0d5494801e08001b101b00880280804091000618803608025130a9af48006276780000808001d3019610803cd27b2800343018300242080129727089c801e0f3290006008006fb132c5080a00800f0b00a590803cb773c80092084f8e50000dc802808073e7000ec4808c02b19c0022,
  0x84259b000134800645bf300042258b44002e080bb5b0066308026081ebe100172c8040715194001e20da38009c0802c930ba750800c080015d135b288072081129100024c8080080087150626c802808038c50012b4800206d580001008105f50032a0812c0813c15000ac882e8159498038480feb0004406bb8800a608009fd005ea480f2087f8530000288054080019906d0908082080552b025b548014080a2230003c4801e080abf50052e88004306720001a0802e1f022f1c80460f99600026080aee5008a2c800609eff1f0000088052080064d71163c800808074b900c59c801808dbcbb000034806a07c9b000500a3421500001080160800a9305643c80b40809b630007bc8080179324000cc5b8f40016083d51700004880320809a0f0001b4801c080092303242480021ace480046099141300000c801a080019105f7b8813008054e9000c78815e080062b1da8b4806c0822440130080074f023b5c8050,
  0x800eed004a8480240801115010bd4800608000b3ad2a008004b7d5a8000e08065b902398480b8080335b002f7c81040a048c00700674ac001801c9a4009626776800f604d15400240803a1f00272485ea080015b02b4e0803608089cf001bc4801658d478002c0803b5301caf080103a1790000e723064007e0800329012a48806408019970103b0803208000fb08003a903fdcd0004af83b40024b1f4a400660cf4b0002608002d7335b1c802a83e39000dc06721800b408005cb0d68f0800c080026b039d388024023cd000620803df30051c48054090db7f0000348006080007f049b68801808030590129e8802e0800199108504801ac2b49800126b34bc00284d115c004407b4940214165e1c01704692a4026e4b36a800c8080016102be68809c4462f001383a55c00012053f2400060806be10103f0802e080004905508c805c,
  0x803d75017e148030051c0c003608001070311e88024080230303507080a8c87f0000ae6183b4019801ca34039c0816c3900050481f408014b123958480121e341000303b6a500016080397d02787c802608023f3002648801c2093a0005a080060d0025d4802a08005111da9488054080003b10d4308038940c0000404768800036232b9c0066081165f000ac88050335ba8008a3504f4000614ffd8002e2b3b6c004a080e7910006e8802408000f15f5e10801808040df02752080369e37ec003610d488013c0808f9900045081a60800b51476c24833608020b916757882b00291a8000802ab7800400800d1307a0e8806608051c1000aec804e219840002608199e5001784801806bec400060804e1901c2c88012102784013001e0e400600252e4000c080065544927480080808ba3010714802e1288500006c620dc0008,
  0x128418004868bae8014413d9d0007201d76c0060251cc4005419d5a4007a0ad630006c082a2270005f8801e1f324c00280801b9d05136c844c062e4c007e08001d301962881da028264000c0d9214002e080080f0040b0808c086efb3000028801c08027350049e080420a920c00a40803ca700046480040430a4001e08000e308000e5028ad100081de0c000040800293007ab8802608000df1719a4804e08003370df070801e080417700161c8280119c34002a2eb9c0000c080028703c948803003f558007808485b90000a88066080030509399c80d20800097047598805a080f96d00447c8018161d84003c73806c02d2080a4cb000f28808a080016f01af3c818608119530002d8809a08001670800377026e7500e6081ddd7000f68804208000e5040ff48078080094f7f453c8022080134f3e8770800c0488e8004216ea2c00020802c09002870800c0810645000878803a,
  0x80010f184a44801c08001193e6a848012080410b002d48800c089417b0000f0801e637824003c0800ffb007a9480440805e57011c84800408a6f51000084801239e0b80030019f98004a080048101172c80d024ec1c0048080092300860481160805215000cf880180d2d5800280805315011868804a08009a300443c8010080701900069c8018534f24006008000ef03b4248104080079d00514c80240800b15b6abd480e404060c0018096f4a500001c801c080025f2068a4802acaef60000c081524700019880062cac5400c2080529d001c1880360dd45c05fa0da9d8021c0801c8b001060801608017331704e4800c08103f90025a4805c45aedc0012080026b060140801e20017c001008053f3000cb4801801a664005c08015bb22f5448040083387700015c800c096834001862ca8400120642f0006e080d68700016c800aafff20001402e7680010555c480018,
  0x807cd5000204804426f59401986846ec031e08002571f65e884bc080204d000eb0800408017f5006af88018080249b011b38802a0807d77016b0c804e020e9800180819f7b0001f8802a052d4c002c038a340028080011b08769c801e0975600024080085f0539288038084418003c0817d2300023080220807a11000b1c80080801e13038c24805828aab40018080351701acdc804208006d30119b8802a0802e93001ee4802038b8bc006c08001af026834802a0b23405000008801028e0d8004e3b58fc0006065070009c01f608004a0809cbb001f0c809a0808c53005c10802a0800b9907577482ac4bfe7c00080819a6f00031c87080800d810046f480281d6b140008080103f088f0480160834bfd0001388006027b040072100001308000c753b279008a0801279000dd480200a370c003c0bae03d00000480243bfe3c007807adf40052080021d061bc08026080de830003648018,
  0xaa15c0010080217d0007bc80081461ac002208004ff32a060804e5304e4001408019a3002cec808206fe28006608000d309999c835a0800565002aa8803c080067f00d7a080b4080058f07d028804e08019b1011d0c80ea0805e45000318805c07eaf0010e1c42e400b4080060d08632c801001efb40188035b1c002a1ad6380040080006508872880481777f8008c4d8960001e08a22d10000dc811a0dbbb0002a0801e3d00214c8022151d58000e08056ff02188c800a080686b00e238800608002cf00e2ec8002080147101493880b80801241004f988026bf90a404c0d36dc4004a0800985046658804654fef400bc080337900319c8004080242902204480060d287000440800593119f48805208000954253c480e00800fa33eed3c80045ce4940002080094901ec08800a080079f0973ec803608005ab002ec8803282366c006a0589800014082bab9000988805e,
  0x6a0f800b4080052f00fd5080fe080562f006bd485dc08008ad2970dc800661baf0002e080028700c68480a8083bf090002f4800e080268f03fb9880280803ae10149e880020805cf900c02c811478c224014408026dd0067b4804e08006fd016478801c101a30000c0800a75004338802a080376105301c800608019a90e28d880a409e7d00006534134000c080283100375480820800511012168808a08055c9008304801e06db78000c0816bf1000120802408002f90078a880060801237265d948030080fe270003cc806c01ac3400840a5def700000c81200800137080021d10d5ed009002559c0008081d059000acc809499e1fc019208064c70132f0817c08000b5080021d0f1cb901e6036f4400520e65c8004a01adac001c11c85c00020804d050250e8800a53400c00620801ba7030580810e51436c01e6080259303038880d80801a89000dd8807c662af0005a40a3f4005c08004a90032148018,
  0x2fdbc006c1ada4c0094080042700a674801a080010d08001c902d3410010062ca0000215d19c0006080b07d000170800c0399b800660f769c00ee5798100080072130001608023ef032154802a08010fd004cb0807a080e8ed000394807c0806989001e6c80d487143c005a093db8d000028800c080404300bc5081480802d43001c20805c08a3a470000e88456083450b00016c834008001b70229ec80120801343000d38806608002b300897c8006080004915cc00807803def0003061f1d0000ed5538c000c080008b08004070adcd5006a080062f039af88014080863f0002808036db36140010080121d00477c80aa081a5e7001720809008000a35d4480801c08001eb22b5e880260802c87005744800a08008510be668800e0803a5b001bdc8028152ba4003002573400300801b23010cd4803c031e0c00500807051000b2c8046080187f0d5b8880484b31c80030098508000e4e7504000a,
  0x800d8b0189f880a80826eed00057884f80e56a8001208002570b0a04801e28af78000c08004eb0048208048080b9b700b5f081185b4b2000060b2d7c00302fba4c000c08002f921ef1c80a808003f52ec44c802a08099ad00034881343ef89001140a641f30000088010080006b03a9f8801409646000464234d400500801d7b0024a4800a080028d05e9208032080becf0001cc8054775094000a9fc6c000120800e09035694808c1c225c001008020a100081c805a08036e90019b0801e08006ad002ba4801e0808cdd000b888036080da1500636c801e08008bd015990803c2bee5800660832bb70001ec804208000e9bdeb3880502900180012080317300bf8c8052108420008a0805a8500c93c802a08355df00007880724115c4001404527401543782c4051c70527c029a027a9801140801115066ff0800608001e7192d8c806c07fadc002a20e1580002,
  0x812c6b0000d8802a061d1c001808000c701aed4802c0803b71009acc800a16a62800380223780052079a04002a218dc00002cdb724001c0d00ec000c080377500bb2c8012c67788001a080ee4f000554805ac8dc20014254e73c022841646c00e403c30c002a0808735000bd080c6080032925c1dc8048395c3402d0ca25dc01c8080c3830024e4801408027170275cc8040080052900bfac803e080428500068080400d530000320809e87001094800ca302dc005a080463d03a930803601f18c000607041800040800f5900bd9080320677240010569dfc000c1019ac000208eb58b000010805ea9d28c0038080100f001ae480128444e0003008002ab02d500805a080310902204c822e07883001f60800e4b00396c80120800511023760801430e9380004307470004408006ad00417880040f6f600044,
  0x800097507a688008043088000c08011394b3830807e0a184c001e0800611002648803a614c7c00560800a67cc91e8804c0800035080007f05a001004e04b90c002403240c001e080032b0152a080740aa1b800a208009fd011834802e0a4dd8000e01cc1c00100b0f9400d205a7c801280800047080035b05e25900e463a5e001d208619c00fc0800083c971c4850c08ecb79000044809408b15b900003c801208169df00042080200807ba900bae0800c080077903b0488016103014002c081ca15000fa480709b2fbc001408002bd0a371480364ca15000300804369000dd0800a73707c00c812e074003008b889500001480160800061416880808402e818009008000ef02d49880320807e790004b4823a100002950228080a008005fb1e96c082180805615000a90820427e4f802ac081e973000bf0803c038de80024080e0f90043d0800a1e32dc009037ce3c0012,
  0x3108800960815451000244829e4d328002340801073095bf8807e0806cfd00a26c8026cfec30002a04757c003c0809a4f00db4c801c2171c4000e025c3000ac3f6f48002c0801e13004400807c080177b19ce4880b60803afd01b35c81de081c54f00072080ecb55968002808006795f0478808c0800acf021c20800c0800a4900e038801c080121d14bfb0803ec64364000c080c401009cc480341f7f040092039e90009a08000a305154c813208126710007f880687f8ae800be08007c9116b5c8120021f3c030208015b5001dc8800c0c88f0001c0a993800660801093000f6c824c042eac00960800ab501a9b8805c0b73d0004e08040db0019e4808a08002390170c080640c5058003008005950407588002449954005810a28c00200800443014e24803c08079a30074a480ea080151f00995880180804faf007018800aa04724003e08002b30157488040,
  0xdccd400320803533000a588042080a2d100449c8006149a2800040859dd900003080420ee9d4001a080325901dfd881f808103a300125881de0802a83064a4c808c0e203c002e02662801280824a800c40803a63026e8081160801ba70df54c8174081b5bd0007e481fc08004b1164094804a09d420000a5cd27c005a038c58006608a1af50000848008080049300e8f480a0204f840032200b7800060801bc5003e8c800a08000a308001151172e9000e08047e10006bc803c05d4640012080103908084080640800293291dc883b40807dd5015ff080780812b3b000de0801444faf800160803ca701bb34808a0805dd7007458801408073c90008f080700801efd00663080da311ac4036a160848001e3c291c00560809bbd00134080426c5abc000a0800dc900ae188008065218004608003d1024c5480205d739400460803c5b0053408092090979f0000148018081177100056c8042,
  0x800c9d0da164809c080307100714483d20800d790096b8800c042bb000240800529002e18807c08018070eded0804e0651cc000c0806e77004ecc803208001af08004a900a149001c08004b124aec08042080419300ee8c800c1dd60c002a080038f004170803c04c668006001ab380132081b16300041480ae3eb0c8001a082354f00029c806a08000f1080016105d57100027ec31400240804c5703bc2480340ac65c004e08001eb6c0780807a083e13100017c800c77ef94001e080009708002690476c9000c045b600096099caed00001c8046080008b0bf80881e608034190030fc83480ccbdc01b60801c73001260801ecc894c00380800dd30117a4806010001373b171c803a049bc0001aaae5ac00542f4fdc001e0ee708004004e0780026034954001208000ef06729880a0080062f01db988038166cd8000a080931100129c80740cb96c000c4d701c000cc53e340058,
  0x125b40036408dcc6100001880300800c110206e88026082b981000634804c35157c00720801b7f0451b0800608009efbbacac813a0800c6100289080341800013283bd880c8307528002807e10800261f803400280800449016f7480180802195004f4480320408b800300800161017ea8804001c038000eca9834003c45ac9c007c0a44e0d00000c80080a15587000014809408002510089f48050080024b00a4d4802a080046300c9408144080059504ece88226044cc4000e704dd000280803b71045480832008028c101a0c081cc080405d0387d880a40ed4a0013e08005571cb754802a1160900010080122303b130801406dd48007003928800480806d27014868800c1a36400006021ffc006c02dc540018080001d0800107177cb50096080014b01f080815c02785800083dacc80006080496900059c80dc27b964009065583c00920808ef70068508036,
  0x8004b1028b1880a8080161b17cbc8800c0b3d30003e0803e5703ea2c801c08006490050dc801208002dd01db088038083f92f000068802408026dd0208a080b82ad470001a053a3400a8080021d1dd6dc80360805071000d00809c033028001e052114002a6ff1a800160800e4b002f64804808011270112148006080003b0b7390807208000b5080010d267e350074080329f00206c8046080199902c358802a02a69c00380219dc00180530e40166080006519507880ae30c8f402a61d7570028208003df06263480181f922400684d774c004e08003a10181f0801602d42c00ce3401a800900803fcd00153881d208001f71a9214802a0235500026080201100158c80a00f318c000e081a5610004788016080006d0316748050142c6400dc081b27d0002c480260800cfb063a4880821c74840008082465500008c821a0805449000390804a112abc006a0800e1716a1d88164,
  0x94ea210000208138080125f007130815a080005306c534806208079ff007cb8808278cbf400cc087c4290000248038080de4d00023c80240801cb5002fd4801862c7d400ba08d140007281e8b400240800d813a673c802e080b8a500061880080fe3d800401475e80006080092308298c807209b7d80062080015d0185ec808e02800802c4083ce350002d080080802ce30415c080400801a3f0408c083bc0806427010628800c0266b000de08003b3080052f0087350024086d49900004c80d8591d6c009a79cb4800020800e7511d4c4800408026cb0672848036080011b1416f080aa06ae74000a080037302bed8804208000e9017e7480800bd711300000480520801ec10027c0805a08007bb0286ec809608010c903bee08008098f0b9000010800c3904a80030157358007808024dd037b9880100800301009af8810a63573402380800ce56017dc802678c32804544c31d0002c0844a4f00018880d0,
  0x801bd100701c8034080040f003894802008098cf00112c801c0b472c000619827000ae371a3c0002082d5e7000070809a01bd44002c08008f513f78c800a0c79b0007ea061c400a228b8100008080044303e6608160082ec1f000960819808005db09381080185cbc80017a0800c5f01395c80e01089940004080648d0004d4806e080b0ed006898801e029224007c0819d290003cc809e0800287472fe880fc0801d69020180839608382bd00008c8028080032b13ba8c8036023aa8006201a3d40070080064d03be8c80320801615001510807c07ce780096094294300000c809213622800780801da500d5f880c6080052901a294800a080ac8b00079880240801e4907abb08002b008c4001808034bb02318c8018216554000459019c011a08013ff002970806c1bfee800600800359309d98810e08054fd0005348240080011b17795480b4080744100a2fc81864916580044,
  0x8006f70423b4801408051a70027dc80060756800084080402b0004d8803c029900000a08017c900693c800e0da450006401d118000608002e30057e4805c0bbf9e9000004801c0645b400300800655015f3c80ec06f074013c08020c500ff3c80a408a78402bc08027b305bc8c81ee080260b0013c0828c0874a730000788120a8c5b8000e081e38b0005e4802e08002390deed080cc08004e199d0c880141cb8f000127d493400700801aa70014948050bc53dc001608a3991000060801e12a38c000e05ea18001004b97800bc421750000c0806fe90005f8805e04c794006857c7640030080276b00fe9c803c106f6c003a21a08001d008055a90007a082aab2029c004a0400a800a27f6b74003a0800397008940805008978e90000208054080010108003f5024fe901d40802ce9022c9081d45f48780004080028d3f22208044032cf8001e,
  0x1de44000e080032b13c3a8802408000e908001cd050561001008000030800005800001000216ff9c004e08030cb01a3608004238e48004e0800a1311e47c80560800089024550809c0848637000038801c08001c9146a6080120800595573f3c805008006790206fc8442080bf5d0019c8818e08002f5040c6c814404d9fc003408044170284ac80a81093ec005c12cd04013008005ab00afa480063fded80008080521f001f58804256482400100516cc00ea08011271399b0803ecfbf84004608002395bc81880120875ac005a0bd030003808009a3004400803c080341b031598803077ea6800ca0827f9100006c804205b770003e0805dd700272c806a100001f0b814082ae0802c9f0058b4805808025bd00a1dc838030cc5c022c0804b49012edc801808013af20be3c805c061e04001ecca858002808001a30252d8805a080005306f7d4801eaac8c8003c080075522b780800e0498ac0058,
  0xba8cb000460800c9100476480062114b8001808000d346d2f8803225a9740016080032b02fc88808008002bd0fe3c88048085aa9f000028803a080035900b634800608001f7080035b00b0e90006211bb400080854f8b00010c84921698b8049608185810021e4805c080b3870001b480225ad4a000180800c9d01c770802a08001c102a2f480180803491000894802a08000290d6f3880323f2f140016886a28007e8de01c000e0801393040a50801208011453441bc8052088dc7d0000a880147e6e00000c081842700012880060628040004086d6c10000fc807e0800071080014b73eee9005a082f6650000b4801208001f308004bd00d801003213a53c005408176cb0005fc806c08002870b7b7480d0b8bc0c039225f178002e1272fc0066080e969004bf08008080386f000fe081ae080049396d6bc83440800e2f07bf74800608068d7010e50800c0800737005048804272aabc00226750f0005c4e6778000a,
  0x8094c30002648050080026901b9c4805a0800757851048802a084644d0000f48022080327b00aa40805c08016390f0848805a0b7124004008000a321638480542a3dec003e08721ab000050808a175c9c00340811a4d00092480141695a4004608001af225d8080200801a5100164080121aadc4007808083dd0078dc8004184e9c0092080078d005000801c084fc010001c880200802c7709f9e8804855f378008a173a2c07620800d1f006d608066080f653002ffc800608000890dd7b8802e0800d2116bd44805408006c560539480482d8a84001208007130f8a90800e08001610163ac800c09dbf400180a0db4009608015b52c7500801e9cf24400041d0c1c001e080166901de80801a0213bc00160839e0b0001e0815808001eb08005510081710040180b70004808005fb0513608012083264b000534800208003050179f880521572cc000608052ff003be8802c619d5000520872d1b000024800e,
  0x80258d000a348142169f50004a081075d002cd4805e080055d054a20819a1d5c3c002408111b3000ddc802a0758f0003c08044a5000c08808ed69164007e0b7a80000c75091800aa25f544000414069400086cecd40172025de80308026c68014419ef8000280cd890000694bb7c000208011c30082a08004690318007e2fe55400140808fc90008d480044b96e40024080116f001f2c801248528000aeb0580c00b655e4d8027008000a3032c4880ca080074b00576c806205fd800004080002b0c3c48801e08070870018fc803c08029870030cc800c04c95c0030096bac000201b478004c0800f4f00e1f08054080457d00ea1880363e0afc002c08070c3000c7c806a080059900e9d0805452f81800f250a0c404a20800407c54ea0812e8c499401ae0801a21003948800c08024dd0a03508012,
  0x5fd50008a0801c81012fd481e405b62c004a050fc000046bd9a80026080011505e90c801c08036af002acc801a0800599488b0080303d79600172095822b000024805cd221dc003c3feedc01bc081129900248c831808c9e7500008c803408020a100b7cc80064c7490006008001d300d35081b2081479d000134807070740c000ca5d8b400022ffc9000f407b8880024728be0005434c788001e1f4f4c0002080c9530008488048021aa80028080455503fa6880140802e79000a90804e08007d30698fc81c60922f800a40801433000bc0800a08000fb080024b00f06d0048080037700990c825a08005290d3588803a18ad94002a0804faf023d60801a083896300004c8042a5ce08000a08056890002ac803c277d340014530bf40076081638b000b888080084e85300011884ba0214bc00363ac7e80032068fd4001c08009ad707244808c,
  0x9b908001c16edb000500ccf1000a0081ba010004b080080800b89008ce08130085305d0000c0814cda2fe8021c08007eb4aa2f084380800d2d1f9a8080540801c45128c788034080e68d006bd080305b38f0000e080077317266c803a0b0b800018080033b0082b0808c01e4e800122308940034290424003c0801625000bdc804408158ed000c748006093320001e1443ec003c04313c000a0810b13000138803c404fa000780424b0001e080357b0029348054080014b0800199014c7d001e928b30006008004430800551006d51009c08001b13657d8805008057050090f8801c08002cf01ff80801e83795400aa08001f708007c30082d1039408001070bc5c88192080af6d0002948008080008b03095c809c0807d770059fc813c17792400d2080024102814080120802353001b24800e01be0000780803d6f00a510800a08025f900f51c8042044058002c08078bf009ee0803c0858d71000068803c,
  0xac1a14005a0800119070c5880ee08f3b8f00003c8062080036d562d3880c008002f52114488058024498016404292001f2087dabb0000ac80120855e8017e08025e10072fc801e08000c5080010f0336610050080017f019f40804205482400101a0b2c005a080401b00ca38807801ff3800d82c5a8800f203a60c026a0655900040082a0d3000ab0803c1456f8001208000e90800101015ad500a808000f106c2dc80140801ba710bd64801208002e308003f500774900247e11b0001801f8e0012c75eaf8004c082a6d300051081c20800fef1dff1c80fe081fae30003b0808208293390004bc80a236be38000208001c1667964803c081ac5f0000ec800a080092f01f6c8806e360bd4000a080089f0027a882ee02f70c004e060db0000cd676b80092023ee40024042634002e08006fd006f90809009543c700003080261cda34006408033ad000c3c802408020470291fc8086,
  0x8a396100001c807c04119c003208e9ffb000068818c02e3f0003047b090004e2ecf0c000a2725e0002a01e57c04f40540c4020a039d900006080c5c001608083d700f9d8800207729c00c409858c00421c2f48001e088e0790000248060067c8c0002080c080060020db800040800d0110efc0806c07d988004804e738003e1449640040080013d27f60c802c0800c3100232c801608029a70d4178805408010e70065108066526d7c00780807a6500030c801e1d3c88001438ced000549730280046076224008a0b7f78001e080d1590005ac803e0dbcb002e0080005312ce10802a080041b0aaf4c801a0808eaf0015f880420805b4b0006ac80220800841991f808140080bcab0002008130041ca0002a0816a590002f4809008647f5000024800c8ff82c005c080263500560c8016080008309fff08062,
  0x803341007080800808000470800209133c91004c080742d013428800e087e869000044802808172f10012e480a289ec98000e0bf66470000048018083e8bb00013480040800aab00509480487466dc005405e494002a21b62800180802da1000eb8809c300000360a0e0c0a208059ff02e974802a05e668006204bee400062df5f8005401a2f0004e1e763400167a62380038080277300a9488028a6d988001808007c9008fb8807e0d451400e687547000debf5504001c08001330fcbc4809c16e5c400500b01a402a408002935517fc8138080472f00ef948038076c1c00640805e73004a0480b6083ec750000c8802202f9640024080089f0c7c2c80080801d1b000b3c807004b47400201249fc0024d37d1c039a2454f000204c8410003008029e301847081480800043069cc08096080c11900656480060e43a800240800aa94ccd40800e,
  0x476fc004c01a07c005001b5bc0102080ae5900026080663a09e4001c08001f706bed48066080015d0728d080080800329004d00806608000ad196ff48052080409100cf9080262820bc002a08016091da130802808892002a0428be0012008005a70061e084b00b0dc0000269389c003a08013ed0a12c8801a0cbb2f9000004806008051e3000efc80040808ac1007494802c0801357092efc80d86595ac001080427c008a0801ab10d0dd080120800c2502bd0480aa0826b93000b68802a08009a95024248016086ee9f0000d880322afe5c0006022ad8000c08043930188b08048080211300ca00807207357c0046080013715a41080b62649a4005a1bb8900058734940002a0801a87004e8480084adeec021609841000a00800ed508229086200800a97ac15708030080f80500059080400a7f7000020807e4700755c801c8b34ac00200800e3b01fdbc806a,
  0x9e11400100b34e400725974f8023a080291100ef348002184de0001808001df00bff0801e080004708002690c6d65403008153e50008ec802408001af02dfc4801899c434002a023128001008019451a9b68801e080392f0422348066048f6000480841b0001a5cf6d4000a3c96780044097c40001e080a649001a5c806608db08005a76b95c005a090bea10000508016080955700ed848002080db250001a0806a08000c520682c808a159f18048802a538002a0803821012bec800428928400d201b6a8001a08cb29f0000648034080cb5300338481860e0d000030080006114b8608050080a535004600801e080163d17d20c800a08009eb02b8908008138e60003c08006650ffb9880180e03c8006659e0cc00120801c0914bfe880b20800d85003714835a08118510003f0820c073f88007e080475100252480040202bc00122dcf30004a,
  0x1fe840011a080082729d6fc80264e95c000701333e0006808f21170000108016093ef4000e080074f52b358801806468800a2080dd150003d480840800bfb001f2481720802bcd006ac88008201368008208424c00a806210c04980683c4000e1386880070080e369001f688012080018d2fa414801408345eb00005c804c080c4c90019bc803808044170443cc8046038568004e01f13400500801b4702707c80660801fa5023870800450bea80014035cc0009c080015108001b108f5e900a80800d85006058800608015370dc9cc800a078d68002429f6d00054080246700fb58803620e83c0014395df4008e080020b842ad88050068e48004e0896e930000948042925c78004208003b3026174802a080097100ba2080a80802e9d001310800c0803a2b0010d8801c0800a3d7cfec0800e33aad4004c0805cc9007224804e21c570053408673370000788116,
  0xd68ab0001408043e7011ee880180802d4d06fed88046dc6cbc00140801c550045948018daab540010081611d001cbc802c080045d2e52a4801008077c5000fcc801421a70c00b80812a870002f4802a081d159000e708006d40f1c0018080067f01133480122807100012dbf9fc00261975c0001808000a308001a5228251000c08006f7048728806c080e97b0006a0808463f298059e084f27f00009c809e08001cf04b460800ad86774000808bdcc00060cb7b0002e08006a300837c808607aed80012080164f002d2c800a080035901e9f080da0815d69000ab4803a535938000608011a7008424804e0809221000480800c1cdc88001e0805fbd000324806808020890ad024800c080013900d084821a08781f100003081324165ec009c093ac9300003c80320806d27010c70801e08c744001208085a90001f081a808357d3000720822208002f900da7c801408002e70151fc80240801a4d0012748076,
  0xc1c0400102f6214002612d52800100800d0100f0d8803c0803071021ae0807204a43c002a08020470008e8803c0478b0003e1ea45c000a082c3a5000360842008307f1000060801e086953f0000cc80420800119162720802608038a703ece4801e774b78008406863000ea0bf024004208060bf00b61883dc0c2d0000b4080023302deb8800c08001d3013980801a08033b90710848012080105119a8b8804208001910475c480060944a800040800371293a308014082270b0001d8803604058c002a18a80800820815bb100012c808051a02400367fcb68000c03a120000a328134003cc2142c00180819f8500017480069f5d48001e0a5eac00689f81440016080009738496080081d6110000c0816e5b0020a88514036510047c0436b8002e082c0d5000054801e08006fd060e40803c080578901627880120800e9b07494c802a,
  0x802bf301a22c8054051ef4002413a30400920894bc50000f880a6080124700fbf48050080d5230012d483dc08015110046bc80380800859002464800408001d3067914801408033a302cec4802a080042d00fd70813e088bec036a08000b54949a0800805ba9000220d511400240800d550031748014851ac4000a08000f1086bc8805402736000060800463023e748008026a14015608008db01326880a20839cc000a080230b0153c0801208003732f15ac802c20fbf400600896fc000a02af30001e0800025091adc8048061254003c1ded34006009e85c008c1fa8b4001e1153b802a009256b300002881081cdd58004633441c00b4080065b0092ac80fe08001eb08008dd008919037e1aae5c00345384940018080010713dc048024080038f022a348012abfd68001a12b78c00280953c40020180fec00160ffee80002,
  0x8005d104a1d8802608005ab04f934803c663bcc001e07230800de08005db0800815002f5d07c8202f64001e0801ad7098480801c197a18002a0808ce300c504801814bbfc000208022ed0076c08022100007f04401c8062635fc8001c08004cf029b80801e0800a67052a9480480f8bd4000209290a900001080280800097034fe0805032e0c000245dae58005208020c501985480ba09096000180800b2900a290801a082db650000c480820800e5d01e2288024080d0c10029d0808a0805a95004fd480260840f4b0000508028080002f08000a3cf3001021e0803f8b00461c81140800283317bf48118080775d018474844608006bb95b160806a1686b40018aa3844005605149000060800dfd2dc1cc80420316a0001608002b300d4f48012030930001416f5f800041ba7a00056b09dac00043653f4001a01ede80030319fb8001617fb74008c080bf7b00017c801c,
  0x13d47c05768a89480054080119b07b7c0801c34be580018080025900cd38803c0800aabb9d4e08026080eb3f00028c804e08005950737a8800a0800017080003b1d3e2d001e080032900a2a8806c0b19f000140843e470000f8800a2cb0bc00060802a5f0065e8803208001af226cac804246082000a208063b3001f1c80840819aef001afc802e0800dff054498800cddc220008a0800067080026b03d82500300800fd104c9d4803ccaaf04004a080085d0156e080c0161ae000a612f624064401b494003a0802f45058e18801ed2e5a4000866821c001c080176300aaac802c080149f02a8cc802e0887f8300006080240808edb0028f880920c14bc003a44e6800018080008380e050802608000e302cfec80040805c75006fe4800e0800067080013d2fad61006408008217bfaf8800e851eb4003420aeac0030080037700b5d48026080014b00c5f880227929cc000808612d7000134802a08000c7084740801c,
  0xc42f84003264fe380054321550001e31074400121b1ff0002e0803835005d54805c3bd56c000a080287504e1388026d9364c00220315a80044365e7000460803701000d5c81880800a570072a480763de078001ea813bc00020803853001a38808208007732ad56c801e0809bbd001ea8800676086c003803a6e4006c081c67500151c80b20800db70258f082420800eed001ebc83de0803121000490813008000e31bfb108014080900d0010e880120820f83000adc80040812d190000e4804ed7dae000500302c000760803fdd00038480320803cdd0023f08082080254301188c813e0f4c500018080096b052d40803e080227f003a9c8030080079d02ec1c80a860ab44001603a6f8000204c60c00b401f534001c03b724006e080094d0027b8801c080059f395670801e0800035852fb48008d8da5400a2080025900bc2080fa080eeab000924826c,
  0xa6848002c08006d3009c20802a1381c4005a08181f9000128810c27bd0000e408002695a75a880d23f177c0008454bac0024080021d080083300692d004608001670104108194047488002e080d20d00237c804e399c900014080b5790019b880065c78b400101000043244f7480ce080093557c9208064080166d26e5a8812e0800607cf338c81860914ca300001082d0177a30004e0801b73008534801802e6fc00120bb960000c019e28010e08135e500039480880800a7f0116ac803c0cc81c008a04c470004226418c007e08000a78ea85080620816e830000c4802807cd64001a080226300087880220803fd3019fd4801e0379f8001403ec2000a24ec4c40016080a493000ab08078080013304a940827c080008b1e7fc883e008270800cc471830000a080013339dfd4807e080064d01ffe080180d8c3000fe08006530ac12c804808026830010f48064,
  0x8458a100030880404c069800240801f7b077040801a0ed224000a201c78009e0800b89001a8c80780ebf0c00a2090c6801746b372004623a45fc00280802f27001bb48006080102b06ea00801e081e769000654804a01c7b000100780f0001e080004f0a77248054080605f0010148012080010f019b488008080510b0152488046089715900003c817c080f791000dac8046183cd800360b7054008008bc92900001c811a080b1a9004bf8803c0a321000a8080161500928080280805903000b70817c04bd58001c080010d080038b06db01002008413d1000040802408024800340800277080042501df1100541f9c38000e0800eb7013e64800a080138100616880540800c2f001fb080e40800841d84b188144080009d1cb6c0819e0817b9900045c8276080ca9f0004c88068051118000c08004c10f5770802e08001611073048014080061700b4dc80cc8713b40018080047f013b1c80b413b3ec0082,
  0x5796400340236f4002604052800520803e1d000c6c804a164ba000280bddb000240801241025c3880ae75ae0c0036a35e4002ca080046302ea4c80148f407c00420806521003b00807020d960005a080074b00729c800e080010f080052f01a411000602a314000a267ff00230083433d0000508040466350009c9f2a18022a081047b00068c80ee020a4800147072c00016080050b15110480143b03fc007c0829f2f000c24800208007cf005b90800ac6690c002c93d5d40090081a16b000df480cc0802bbd01531c814addf378005808000430800097575059026c03d630000408002930b4108801408001e702b60080420f8d0400280802cef001af4806c08003c700b0dc81e2080092305ce90800c36ba68002808002c5080046901096900e408023450f726080bc08012df00894882da08012790478d4800608009050042d88032080a6cd000de4800a08005650237f08014,
  0x404568003808097eb001628801e0800199080038f00c1b500046ab83400500800b2300874c802e01cfc800180803d0d0127f880200800d3d0901488042080443b0010f4803a03e16002480a6f78b000010804e0dcec4004e616948000ad1097c007ad09f30005a8db42c007c082e5110000e4810e0fcf18001405e5e000127b447400582ade2400d4080023b612f0481fc080064100a44c800e08055e70089f08042c21514007c080332500231c817c08645cb0000bc8168395cbc00040a782c0050080abf5000f948046080799100bc88803208000e50114dc8036080da5d00314880349c7c2000441e594800240482f0004c0809809000af8801ea58d9c0068080bbf900052c803c080281f01567c800408007370541a480060842e57000060800c080009508002dd03829900620801445010c2480420801051021940843c34b948014053538800100b40d8000e,
  0x51090000267ab474001808009c700d48c807e4485380004035580001a41327c00160800bdd004560803c08001af0838388002021be4000cbb384c004208002a10c23088016ae8dcc00b408058ab01adb480142355c407000801f4b038ae480121fdc8800480801d99007c98802c080092f020840800608025b1000afc8030302d2c006008732790001dc80060e48c8000a0800aed00276c8008052c1c00fc0388f400043931ec003608004ff045b8880ec077de00010086e800056081d9530019b480702b7904006e02ceb80066077b24002808005030224f4809c08009eb136bcc80ea0804c0f0006308072080035fb8a16c80020806b59017cc880040800469074a00804a05443c000612f4a000280800f6b3461d080aace7ed4010c3c5ebc036608093430018788242063704003a130b60003e08001f30088cc8016,
  0x2f030000c01d36800d208002a5006ddc803c08000ad7f483c805a02625800162a34d40050080f6370027ac80045d96b4003608033c1004458801208018f5000924806c028164005608000290b6e0080580804b6d0332d0802a0804445007b548018080386f074a0c806e080bc03001550801e34568c0196102d9801fe080577d00141c80b0062e1c03ca020d78000e086e4fd000044803a04e6780020044c980018082db05000068804620dabc0090080243d046dc4809608000890ef7c080d808020c500213080d80801e6d1232a080060802b1308e65c8020632d1c0012083598900005080220311ac002c0488d4000c4231dc00460801537010b3081b808002c57e52c08048bf9770007e080cb3b0012c481aa05f26002fe19b9b4003c0be97400080aca54002208000e908000ef0a6819005c080569b0003a080d0082a41f0006c0802a151a0400f6,
  0x8016cf1a10e480140800745db16048052081c4630011b880567fd29c0010c513fc00b4519fcc001ec44178005608000a32d931c80220515e800080800f4d003398806008000b503e4e8802a0691040034aefdec01ce080062b0c09c0801e9eaef4003809bad8d00001480e4080db23007a3c8016080076104aa608018080e4af006f3080fe2678bc003634b478003008000c1014bb8801c080024100a3b0800e0804c2100434c800c02899400120802335000d2880420f73540004034e0c027e08001d3044a70811a0801a7d0069c482f802f9dc0272081032b00209880b408042dd0093a0803c2e04d800163235d4003c080595d00e40c808a673e30004808003296f82e080120800dbd463374806808008f9cfa6b48024080e68d00376c801034cc4400423d950000180815f430007b080140810f61000998803a04394400b681ddf800a63dcaac01d6,
  0x803cf70055a8801e08009a300484c8088094379d00000c817401a4b4000e08033b900f1a88006080ab5b000d0c80301f415c007c080358f015984800c09f41400120686b8005c44efa0001c080e161000a38800202ff140036105908008e03168c0012080052900c67880180800095092c8880a808000e555e2b8804e030e340326080136d00c010803a08005ad12db9c84b608d510005c0809b510002a8803c08007739958408052029fac002a3fd3f800120b65a4003e0315c800420448f4007804996c001c08000df03d95c8020080004f0db8e4802a0811a4d0004b880420892bcf00001c802a08000b302c6f08036081e2ef00083c802e5a84a80018034158001e08345b3000054800e08001cd271f40802e5f26a400180800cf7022d7c80ce09617800e208010c9098634803608001a50800283038779003c0553b000144b8c980178080044500895883a2,
  0x8033a300438881621d021c02f4c117dc001002de4c004e2388c0000c08006bb0b533880aa06ab440016080283d00064880240801fb5001260801e08016250013448036395ce8003c081e36d0000c0806c01e8e800a43a7b60004e0f6bec003076253c01de08000fb019c9880242390a0003803593000b4056e78006c0800a4941ca70800a386f34003c416154009c0f5184009c080160f04d18483c20802a970021b0808808001c101d8e081bc08016b500109880120f774c000e2177d800121b6344001204b6e0005e0803bf503d56c802c08000fb023f0c802e08005cf0133b0800e0800bb7010f3480400800b6f13deec8002532570006a05db4c004a03483800b808000f1045ac88128080353b00086881f02fc178012608009e30026f4801e0800e090093c080e039778000a25dec2400c0080738d00023c823a,
  0x80aceb009904802808002ef010c8c800608036ad0088b0806ea0577c0010045c240078081ad770001748036100006703ea7880180f2358001208000c1080018d0199ed0002380200001608011f522b8f4800808005d537072c802a509810001c080035f026ec882a03c88080162080db1d00440485220801093001ad0801a0209d4000608123fb00275080060801f4b00f8fc80400b5d3400060837ddd000078800219cbf4001e7df648001c01de20006262968c00c408018d9012eac801809b188300000c80b64b67e8003608026b302aacc80060818ca1001040802a0802cff001264803c2f476c007008110c5000144800e0d7ab800f6082d8c90006ac802e086d3000300807e910008108002080065b63577c803c08476c500015480580805f47023ebc80de080a5fb00025881e80800e870f8828806608020ab00f5148018080062b338f3c803c08016070027bc800a184b30010806468000ec,
  0x8f569300003080bc08007c90020f8801c080094900ada0800e147ee40046080136d07dbc8801a020e6c003c080a6510034ac800c0a085d90000148004030d8c00143ab5440036080c0910003f88016031b3c00a436b284005a08008330084b0800a08074dd000eac801a08004a3025aa8801214f68c000a01cf50003672bafc006608700e10001088302080026b008a0485e20302f0002240139400780c83640078c5a66c003608020a100912080200c70600016080002f05afe48014081f3cf000a1c8076055e600002029a34002e057fc00078113850001408025cd08ec58801608000e303b0c4800c0809ebd0027cc8014080d82f006ab480480805fd5000f1c801c093894000204b9d000580836c350000c08014086bc690000f88034951270001e3bc18400a80846e0d00039c80428477a000185684d0001213bb040020,
  0x76378006008043370052e880180801d6305544880180809af3003028802a1273540022048ba0003e080078d007f94801608073570098b880380800f471f5c6881c20801337000e8c84aa1471100102084549f000064822808053fb000ed4800a0800223016608802a068034004e08161e700013880240800047080035b049e91005a5259240018080983b00018c80440800527005fb4801c05cacc00180832a2900051c80420fb448000607ef3c008a0807c310146e8809203517c002e07651800ec082fbfd000140807c174258000e31d3ec0004080026b0ea69c800c081718b0022d48014b4cd5400e40800191047a5c80e208003e5005fe8803608015490082ec801a089818000408012311537b0801a08007bb07b3ec8118080249b001b3c800608001a501d64086123762e40158080614b00625480d80800f074575948042d1b3d80010948d38004401e1700034111e58000c,
  0x80016100a66881b208002f52382a480964b65d800069adbfc000c080b8bd001664801e2069c800120800329080043f00dbed00160800185080019909f4f9002408075e5003d50805c0801f01000d488018081863d000098810c3c3e70001e0800a63001adc804e0801faf0010688014080161300b450800a0840a410000b480121c4448007408001c100ef3080040800aed00718880d2137154002c080080f008c6c80b402bbac000a08019971ba6b0879e09209400661461480008080479900d498804681d284001e07c710000c0800f0701b8b8803288d4740004081f4dd000414800e082d0a70006b0804e0801c4b19939480180818bf300032c802808005e77b5d3c80060611e8003231522c001208000b5080010f1f0521001038c8800044322fb8001e0800f2901b964800c08387fb00055480420f0320002a04efc4001001f26c00380669d400360800d130255108006290d2c0036,
  0x80047f2218c8c018080016705c83880c60802ec101755c8030080a585000aa480060809cd70001b08080268d500016080824501131c800e0817c030014a8800408049b5005ee0803c05d798004208002f508003b3011e5d01ec080059901638c802c36e9a4001c0e5b5400060803631005970801ab4d21c0022039978000e0771ec001e0803ec90013a0808a081a0b9000154806405e2cc002a058ef000f00804229000e7080660800f95004b54804215d740062008011d1064300800c08d388000c08060f5000bb0801608005bf10d51480082676140006080258d03f9b8800c08017d50151d08040080fd85000d50806c01edf800622063cc002a0833ae10008008006087066900007c8022080071f7d553080064b50ac000e08000b50a4dc88016049a94004e08008bd04c440801a0856d1900027482b208003c723cba880c401a160008a08019fd000d4480ba0805dad000a6880780ead680318,
  0x80244100092c80fc0397cc002e100004728fb90810808002a1481bc08092080183502acec812c17a3a40198080ff9d00252481c2080f709000a308228038cc0006412cd98001e08ac52900003c806659ead0005a080132d16a0ac80060800abd01ebd080060802beb01c34480080803551026aa4800a0806a93019980800c0535c80024513420005a02969400b40802831071fac80480800fe906f18c804825d00400bc080009d017114801615ec40001a080037702b37c8028080038b01ba44803e0802d1d05264080160800d2d00291c801208cd90000c03d8780240080e455000348800c080004f08000531c6a410030080048b004ce08002080118143142c801c081eff70004748008080136914924c80481bcc2c007028737c014008000a301d66c8048111b840358080177b06444c80a404cfac02340323ec009c0808215000a4c800ac6514800c60216cc00320bec880010,
  0xd1440800121a7864000c0801b3b04437c800c08b5f2100002480380a60c4006a080013d00dda0804208001cf1a976c8176080016f00bc508054080a4c300104881b0080013303d9788126080142f00a5ec8072080031d008bb88060442c88002e286c5c0048230964000c4a3154000608003550bf388804e08000c70205ec8060585eac00800801073010624801e02437000120f09c40016080052930dd408024082b6fd000228800c08000355bf4a0803e080002f4101ac844e08135590006a88074b9776000480206b000a6080b43d00036c80ce1509b802ac823c300010080035f004a70800e0801e0700377c80040668c40050083f3c002e028170003608700370000548020081d00300019c80b208000951077c0801e1b567c006004b6840014060bd4006008002cf6a2544802808b6de3000024804e080259d017910801e12b2bc000608219bb000d6880c2,
  0x8054b300077c802ec7984800ec080f86f001a0080b4080050b0230d8803a0814cdd00018c80800800cb303526480840800aa97f6e3480ca0800161080016f00baa900e403a8c0000808000ef171f10810c08b486f000018848808083dd0001e880060a9ae40028110e5c00140803f3d00089c80d041834400060801549002ec8802a0813feb0031ec81680392c40050081e0790002448094081997b00152480020812641000208804801e80800420808bd5001bec806a0800b9b003d80804408004bd014e5880520bff94010a08000bf080011905294100720804d2f001544807e080002906cb60c0b2193af4001a0abfd8900000880d608001c90bcd0c80602f9c7c00e40800c2f00158480aa080fc3700044081f208001b13d76ec80520c81a800da080e94b001d9c813e020f680064035dc0001e01c82400cc080b1a9000144810ac4e35801ec050f000004118d280042080003d080005911f9f5000e08cb5490000388010,
  0x204cc000c0800773121a34800c4b276c005a0800a1f064e0080ba0802c2f033edc8030d126ec00aaaed94800220396e4003c0803167000e7c801401edcc00c02977f4005a0806cc7016540809c0802417000848800a08113ad00065480a88b4e2c0018080a939000174800c02625c003041e02c001208016d30b74088090080120d0d9128802c080014b08004c7022ea1003c080103f06aa988016080003d080009704644d40301bed6c0108080608500044480560800bb9009320801803b23000a803caa000ca08baba5000024804e7307d0001404e638001e0af6cc00c0083fe9f00013c80e804bc3c02ca5979a801380802ce9008d1880200806553007b8880102a23280018aaa3d8005c0803c43021a308030080470501aa10804208011273d865c801608000e917106080500805ea50058c0804001b9c00006080047f0f34bc81088a8ea40092080296f0433008066,
  0x18ab4000187844900024150d58001c080074b0042f080480800b15003180803c08001cf0437588014080637f00752080065d884c007208072e3015fb08060698390002a080298700e2ac801e08003b909a960806c07aa5800be18944403c8080148d03a1fc827c02c264021c0eaf5c0022080076d056268803e576c1400940832bc004802196c0008c243d400960801a6b002228800408010030018f0802008003cb0101508036af6e7c003408004b100387c800eda52e0001c0800745004a58802412c420008408000df0679f8802a08003730ff63c803cc4578c000c08f4b77000054801e08021130054188038116e580064080020b1278c08014c5e29800040800c6d1ffa1080068dd524005402136c0006021b10001204f11c001808018f50111b481283a32f4023402749c026425026403608a043400ac,
  0x8014d5081268800a350e440012230010009608001190188f480cc04afdc0006057f60001a08004fd0770548060658bdc075c0a6c7c003608409d300009880220a1758f00000c801e0289680060196308000e0834da100005c806608003e5009220801005d0c0002a0a302c001aa875e8002208a18c001206ecd0009e073fc400700a9e8400e015e594005a08028ed00074080280800c5f04cf5080089ead60000cac00480022081b883000e7c800e023fd8001c0803ffd000c3080b61a22bc00b20813b1f0001e0802a0800fef0025ec801208003b91ce28880123d1604000c080663b000dd4801e080013d0800185058111003c08000bf04c42880721d6f9400e4080026501853482c626be4005da0801aad04fd9480de080cec90010b080420800c830e871c80420803ca700259880080802e0d0016d8807608011f531c5cc801808b05a5000024806e,
  0x2081800006074fa40004082466b000174804a0e4c88004c08090fd002340802c0808065001a088046670074001a63579800903bd2f800643471c0011008000d30149608526708eac02040800f5313fcec802c0baf55f000004800408408c7000234801a0eab48001e73f6840046087228300003080026071ec0036023200002808e7d0007e08000f1080010d42e335004a08049e10003a080960800b1105383c805ac785c000f602d8fc00181f6b94003a080014b01ef30801a0566b4002e03e2e0002608059e3000cd4803c27e51c00520806ffd0005888012080cc59006a8c801e0510a8004e1a45dc01080476c403f22a4048021c0411d000ae0802b8d06b86c80221c57b0006c39b7780012080b3ed00014480480811d0d000384803c0804f19005154800808000a70699dc802a1347c8002a080428500726480c6,
  0x817b9100030c802a080038b04faa080500812f350001c08012084b5f3000064809a083336b000798812830a5e8010601fb3c04980845f9500009c805001d834001ec079000010045de0001e08001f312a8e480320800ffb030dc0802808052e5007fb0804a1c76740048080c27b00035c80ac080236b07a52c80320801d87102350805a0800a99001aec801201a3d8000408008bd07e930801e0805c0500887480420800e710078f0808421322800020621940076542e38003809e008015627e0d4004608000e90186f080e60801dc5003e6c84fe0802b550063f882e6080756b009894803c0aee34001ed5dab800300815cad002bc88006082f5eb000144803608001b1024cf0800c080715900034880020a7974002a080cbb900704080040311b8000c3742e00002bdbf24000a2759b80048081cd9300037880565cf9cc007608006796d64a080020844b0900008c80ae,
  0x81707700138c8162b5b0f00020029590005aae4bec0058080dff30001bc81146e3d3c016e025b4801200491280146080b40b00083c80360800b150015708048080008b09fec080480fbad0009c47d598000a1e45cc000e35819800460800ffd01a7b480081f6b5c004e339d9000dc08023090d8708803e08000250800043111035003c0809bb100067c80460c1db8006208042e3051fdc8042080224b011bd0800adafd9c004e08eb6001880801039005db0804c0710e80018241bd8005aa97154014003c9940010,
]

theorem S0 : RSFrame.seg 52999665000000 52999665997630 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404114514004544144555410555554400515505105154055555410104554515154515155550145515510455554155544505544554005455514104514544545114545554554515505555554415155515555554541114511055154505155115515514145545514114550515555115555554545515515545554515515515554114555554414545504515115514155554515155515545554515545515515554554555515554554551555515105554555515515555554555555514515555555554515155554555555555554555555555515555555555555555155555555555545555555555555555555154555555555555555555555515555555555545555555555555555555555555555155555555555545555515555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999664991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52999665000000 52999666000000 52999665997630 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404114514004544144555410555554400515505105154055555410104554515154515155550145515510455554155544505544554005455514104514544545114545554554515505555554415155515555554541114511055154505155115515514145545514114550515555115555554545515515545554515515515554114555554414545504515115514155554515155515545554515545515515554554555515554554551555515105554555515515555554555555514515555555554515155554555555555554555555555515555555555555555155555555555545555555555555555555154555555555555555555555515555555555545555555555555555555555555555155555555555545555515555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999665 * 1000000 ≤ n → n < 52999666 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999665000000 52999664991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999665 <= b) (hhi : b < 52999666) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999665 52999666 RSData.cov b hb hlo hhi
