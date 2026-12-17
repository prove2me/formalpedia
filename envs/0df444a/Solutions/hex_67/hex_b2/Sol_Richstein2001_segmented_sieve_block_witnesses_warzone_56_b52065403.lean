-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065403
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:46.676483+00:00
-- url     : https://prove2.me/submissions/1d8aecb3-313f-4069-95b8-e5b8f8c2c7f1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065403. Every even n in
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
  0x801feb002ff4800e9edf98000a08913f100011480248230a4000203e0f8001206455c000c08040df0036ec802a08cfdc1000068801c0ca2600050080556300c080808e0de9b4018208002590132a08004080e0950001f8802608049e700170c805e080101f0269708006080c371001d4c807208018eb16bba080d21745c4003008017cb1b899486de080005908002a5078961001808001011e5bb0807408005ab027088800401fc80000eb1e25400360a2ad8000a105dbc009208006ad045440803605173c0016080068500745880140d4b0000940800287023e988006cc8acc00420806ae7000828800ed58dd400409fb5d4000808089230002bc805217c358004811134800920815f91000514802a080028100991080242a3368007c08c6f290000308012080289f04e62480260802581019c408066080062b01cf84806c0807735008bf480460c48900068080148d0608c095e4,
  0x8004690109e08006080017b0b5efc81dc080005907c9848064085b0f300003c80b63d05e800d80809bb1001a4880dc10db8001642014e8037008001d308002f5020959007e67d52c005a0800949003048803c0800e8f1175108048080049322afa0800c4f2af800680730a80042082fc9f00029c80280801e4900dc2c806805f554000c08019510101e480540801c8b01acbc80105566bc00c208009f5008450812c052ce8003a080085d8b6b9c80201b9034001008000c108002e3037a650002083367d000100805808108ad003750802003c2f000880747000006278f7c002c080037309be0c80280803b5900bfac805c080033d0337848118462bac011008202c7000fbc8064081bc910001ec828a081509b0001d880d8081132700030880163e4aa4016808008ad015cfc80300800a67785e14804ab7251802c80804d0f0011b8805a495dbc0030080904f0041948002209020005804fb900006,
  0x8000ef0626a08018b55c90008c0800dd301c55884840836ed1000450802608035ef0128d480c412b76c001e08b1aff0000c0806801ca90000a02145c0026080629b000b908018080222500166080400802a0101dd60806694fc8c001208000590cd2908060080215b0814b080604bf2d0004a080001d08001bb14ddfd00100802afb008d548174080e995005e8c8024166b6c000e036590000a0800ac10361448038a11fd4000603a4e000e408008710c5e88806a0810895003c9c800e0800f4f0159b8826a08043f1002e048028086627b00003c80f866eddc0204080353b0005d482080389f40176082bf210000b080ae1876dc00100800f3103f77480780803b0303c234800c080385f002634801216f368002008048790006b8805a080085901c174805a1b01c00016157434003008006a1a05a8c813e2d60d8001e15fe4c00ae080177b00d2608008100002908000ad0bda1100280236400030,
  0x4c7b4000a0802cb700165080aa09fb0c010c98b10400561856f800ac078f00008c08029d70a2a58802227d6a4000e080040908004fd005369008208131290007d4800c568e0c001e0801d69078c3080ea0c40ec002c080bb43005e3480b80828a0300009c804e0d7f280002080033b1ba8c480424fcb70005a081e9df00179c80fc392d4400b8080217d00258c80e613b7b801b4029d60028844e2f00024080010d00fa988008080092f10c7a880160801da708a684800e08000c7035d70809c9d68e80024080040fa62bb0806c08002411eddf8808401d150007c08025d9027738800808014a10ae5988042080521300151c8022080ede50009c081dc075b78000426dd80002a08012370ce0dc801e0da910004a080246700491c80e81ae2e40104080052f04685c828008001190d841480020e8480000c234248003003155800120800083080016f3ab3bd0022,
  0x80033b011370802a13e66c0060088a7c0050121cf4002201ad4800244b2fd00014081d0810003e8807008054530008b880600800ab5005d78805604e2cc00d62e7df000200594700096733a8401360ac1e803ea02d72c0092080032917d0a080a00e9a6000de080b83900074480b601deb8000c0800935016960802208061790018548024080041917991c801e0806971000378800e080f257000c64807c08017f5003eac808001c03400de0829299000ab8803408011470f80a0813e0800dc90034a48098513dcc00100801f1b00300c80080b5b4c0036080a09d000368801067b8880020021ea8021c08018b3007d0080a80800c4147ea9085220800377058724802e080003b0d01d08018b5dbe0001208006d905984480480530c4002a08b5c97000018802c080017b325e8080160802ba30220ec800202801000100805a5b0025b08036081ee4d000ccc8020,
  0x89227b0000d8802c79e79000580801cf3001e0080140801f3906e2a88018819e98011e16290c00980800761123fac838406cb44001c2dd9bc002a2a1d280012100000d82ddcc804a0e74d0003a08030c702a8f4801a080399b00e88880180830b4b0000688046028e0c00b602ebe000100800443008700800e082abff000074805a03c9d000221aee0c027c048654001e0806cb30010c8803801c2c80046080008925a634800e2e5620001008004194fd58080fc02b4e8000c080d4e70011708018080c4b700054080020825aef00017c806416308c002a97b7e00008028c300108080efc500020081b6080128f080434806608004ff516a288088080076101312881b603600c023a080665b0011b8819a080154311dafc807e052fb80024030ca000280800427004650801235d44400140813ee50000ec80600b80cc00180809c9d00326c8022,
  0x8004070087fc822408347d100006480a00802a6d04214485a22f3b8800580806caf003228801808e218003679c61400b6be78f00004080065b08b2a880261df0bc008e08010730030608032d598fc00060223d0001c117378000208060df0017848028080c20300443480120808885001b008056081f50100010c803a08001250115e0803c02296800140b8fc000167ef6b4000808007cf252884802a02fb900096080289f00e08c80300f42d4007601a478006829b16800780800d790088d880641829d000142ab58800400803fe904696882e80800b5153b278808c0803cdd0006a081ae0804b130008c4834e0800a9fbfa918807208017b9019ddc801208035dd01bc60800e08060cd0019848024086397300026c80180800d850958cc80182f99a4005a080307d002ba8800a080011900df2c80922bdd7000423331dc002209cf46500001883381017580118,
  0x89500c003c080058100e3a4804608012230251b8808c0804e910003d08012080025f00efa48118080fbb1000f6c802008d635500007c8046080427d002910806e86f4dc001c18bff40062080029500f0c88004080038b0062d0808a080b659002784800808164e9001fcc8078c64ae4004608b650008a3c5cf4001e08000594bdec080547e66a800b4086699d000090803008002a119d61080f22223d404420afe480024087425100006080240805917002028806802ae78005e080496d002a24802a025a280036080030100fef4804a3e0db8007635cc9400bc3413bc00360b490800581602d8000e0800a4901ed1c804c0800b5d002814801e087c675000078800e08195790004ac8058080031300a32c8024080087100267c803c080046985de5c80020800239174f588028abff18001e3363b400500803373011b8480460d7dc000020ac45c004208079d90003c88112,
  0x80240b0017d08002080028700f67c801e080007108000b50568110012080020b00b0fc809a080440b000c1880d40b5e10004609f6c2700000c80540821ae500051c800208030d1011918805e0a13c5300000c828a02c46800240801d7103b60080400800eed001980802c041738000c2b2410001608005bf00d7ac8002080011b00d2e08054091358017233990c03da0800b3f148be080ee091632f000024803276a8a000a6208a3400140802ee70025dc8064c044ac00ba2396d0001a68978c003c093c4c002232c4c00008080a423001150804210378c004809c15b100001480400809f43005a84801e3965a0001a08017f50049ac8012051e18000c0802867006d1080761528d4001808002dd00636c803008001195eed2c800802cb340010080011b09bed4802408003cb0dacdc80720801fa50941e882060800397007994831c0800623937fbc82f0c03334001608178610000a8803e,
  0x7d458002402963000167f896c00503815740016080e567000288801e0496d4000806a7bc0058743754015e1e46a0014a1000029080005316d26d003c08009a9001c8480debb7608000a92e2b400480283a4002408001af1a5d4c80960839d0d0003c0809008019a9001920828ecb1a2c006e08001df22cc28802a1260c4000a08084770012c0806c0800b9300235882b80808fef0002b8800e039a0c00160809feb0028508008080227500eda0801808000e33dee90807e06fe5c009c0807c930006d4820e09d26000140804f07017188802808000830c514880182af6a800b00a74b8000a08001610204cc80542222f40050486b4400880800c070cf0e480fc05187c03cc7a3f7c000608001f308003a9031bf10008604180003c080224f0cfc68801e091e7c0156026b6000640a9e48004a080346d0096ac807219b0a00028,
  0x388a400020800167080018500dc61001e080bb5b003b148036082072f0016788042080df99001d8c806403c7a402ea080a3730002a880220866c4003825518400c608b1dcf000098802e341eec002c02c4c4001e080961f001f58800ac62d3c004a24ad80002e080134300237c803c08639f1000054803803709400dc087384f00002480aa10e1700046080c15b00015c80c20801a510123a0834e0bde9c001c08009c7006ffc803c04311c000808003a9821c8480041acf1c002c35176c000c08008e900d304808e0800be10019b08012ace2ac007208004a31a63e8806206a85c002805082c001e08009490019388030080cd97002e6880d4077e1004840807e790001f8801808070ed00409880307780f8002616243c000c019c1c00b208000ad022f50802008006d3255670801e0801ab1002594801c0ab627d00000c80c8080716900b7bc82620712080128,
  0x8ee3cf0000208012080098f0073dc85260800101044b50801a23aebc007228a4b800100800d81014cb8806087c198000c1b816000660802e0d06f9fc801a0802d4301a4a0801604fc5c00a23d5d50003017bcb000200f2510004c94f548002a01b20400202e89140012022dc00012080392f000fdc80188b0da4005a0388a8027015f9b800f008014751e27f8802a080356f0009c480040800eb1013dac801e10272000260c01c4002e084a951000108802a81063c001808002090e41148012081037f0054f080f608014990eddd480201cba9c0034080cd49000204809e0803db5009740801e08006ad00b2fc800a080112700f2d080d2080040f08005bf007135021e080280d078b3080880800049080016f0f648100d80fe55004c208038d700537c81e00252fc002008008cb00c9348024823c3c00220ad7c000420806857001af48002cb4428000a,
  0x800679003994808424fd1c0010080016f02bbe4802a080010f01aa908054080139d005c88800608091270008ac810e08000a77418a080680802653003e5081da08069710091cc8018080095900551c80b205a25800c0183f480026080091d0085ac803677d7d000be0806d0f009c3c801e0800ffd09be088042054d44004e08048a1010008803c5a9fc0001e080384102430c80b0080187d02f9ec82a608003fb005af8828825140800960808f4b007954808a08022a3006fc880221308840102080025708006230111c10012031c74000c08003f502538c80620800a6f3904c08004080526d02959880500800175058fd880120a472c005e13ced800aa0854e530000a480b4080a54300075480580800d5503edcc803015750c000e080019910db3080040805f9900b5c88036019944002402550c002a08083d5013740804e3f41f4002a08022f70af230806212174400a00802b6f00104483020802ed30093b88054,
  0x800d3d026a988030080024102daa8800a0b0c64000c08000df04e69c8078041d84004a0805e1300914880400800347005148807402f8d000647969c801da08023950040a480ec221a04001202d868002404507000220800577613af48002080153d0084888042080181323664480840bb232100000480a212d348000408f8069000030807a083861b00008c808e080a17d000600809e50dd7c004609bd48024c08aec2f000060830c0800ddb1ecd68803204209400103520ec006e7e732800120801bd919d5cc800a084a03500003080420872c9700002483ea0800a8b694b78803008013673401b880380882c800120853f8f00029c80160420d800080800dd5100e58803c0b1d700048080f107000760801808121f7001ab08010081003f001230800808054c5000d00802a08024b500b5fc800a080130d10c0c880a4080281f001a30801608003e501c764805009525401da09d3700312,
  0x805e1b001690802e100000d08000ad498a2d0026081c4270014a8800a114594002013be7400640897b3b0000b4804a73f828003a080336b001a348032290300000c08d40870000888006023adc000a08006532d034880c208012b90013ac851a0ad7f0000c01d38801ec08004d5db9ba080140800355112e38802e08000e9021ffc80140801e2f00948480120801faf0c9dd080ba0885be900007c805a08f15800eacd6bac0010080010d02109c800ebbce6800360b788c00f03d4efc004c18f384007e0800a7b391d288012083c0890001748012080046907689080140802bfd000668800a08017bf00ba54807808d956d00003c80500800cc712f7dc80767cefd800fe08000590f59bc82046f1324014e0800ed500b3b8817408001a30b8050833c04ffc800da0806cb30003d48036374e58003c0805ea5009460803a08154f10002dc801e080059f42813080240800a310140e8801e08b156300009c8002,
  0xd1e338004408a1c8f0000e080a60268d403ea080020908008cb007081000ed0ef64001c0733a4001a0802a7300083880b4032c90000c08000e5023578803c029e00002208014710a980c806808003d700e7dc80727e13a800300800655081358809a5fe6bc00e408275d500024c80662870a00006080008b075ef481d420b7ac007a0800fa11cc3488072095bd2900001c8010035e44008c09aa5f5000014805e426720001a1c9bac0054080037718d78c850e08001e7007d8881da08021c108e8cc801408205130005e480247ab9dc00060801e4d032b788036296174004c124344004208010f100753080440b63180018080023b063fb88028362e38003e0802ec300a5048010080018d04da6c80320da2280004af90e0001e08004ff0d69748006070f0800448e56d00042080028d00fdc4805a80cd6800780802405092b488024080247d0030208018,
  0x8007db00207880180873eb900006880220c389400b008005fb121a5c807008000a7031c2c800c0814233002f3480020800de7022f4880240800c5f002990803608063eb0008ec801281c260001208659f900006480be08000354936808098045e50001239d74400160234000048080157f00e13080360802b4f00a67480420802089002b8080300804dc9000c608080080009502a62081980801a0300347081bacd79f4004a080013d3734c88012c8a7b4007608001070125e88030080044903bb38804208000650800943028b0d028a0801ea1148ee080e20801ab9015c0c800e03b500004e08018c100a0ac800a0804285001890804823304001b208050290121348178653fac006c18849c001a0970573000020803408000b5025878804839a458005c0885500004044358004a08000c7014da48064080223903270c805c0a2d6c00280220d4006208076c300088080100800293016ce0803c080110b2f47088060,
  0x3b984003c044f5c00160de588000608145f900011480204e7924005a034be8001e0a2ae4001e0802353000be0805a0797d4002208029bf004098808a03e604013407a5e4033c0802e3f06ed7c81b0dba48400de080003b08004cd052dd900a0080010f08001b10470e9005a080032b0088ec8032022f4001200800dff0011808046080015d0ef04c801208002bd00acb0800e0d23bc002808000a7080026502553d002a08005ab003510803c232ed8004e080fae70000fc8006081df810005d080540809c9d000b88803061087800445a4a20009008000b30a57c080ca04236c003c080025105883c801408015f7002a4c8082080232700139883560e938400f608018070a9570838e080138701cfa480546e5b3c000c265674001e0805c330009d8808c080004f080009705c6c1000c067258002407e56000280224d00048053700006608003b9036174807e0802fb3007f988038,
  0x8003d105737880ae2fdd440044174cd4004270d83000660561bc005a0800dcd015b3080126ec14c004c08047ed0003b48090080d21f002334801a0801f85043fa0800a037a1c002c08423f700052c80607f45b400120801b730f0fb08034082aab5000108803c080033d008c70802608023c502a05c806a1b8f10003641178c000c1118dc001a08afe6b00002880a206b26c0028730cec004802337c007e08007cf032e38808c5370a000402622600366081e3b500017483c8084be270000a480308e3b2c003c0800f4706304c80520800a97001638807e0f6624001408b5f4009c0d37240012446d98003a4784ac006e080015d717848800a02fd3c002028048400a845e624004608002570797e880322a830c00180fb44c00060805c6f0061a88052623db400244f6ca4001e0680400002,
  0x81b2a70007a4802a2b3c0800c208781ed0000ac805e9dd268005608096c1000bec80460802cdb07b9f0801e48bc7c00020203f00022b44b24000e0802027009bb08048081bd0d0000a080ee0b24340002d5368000b80b61f00398b8f9a0009408000899160f881bec7460c002a0801079006f688036503edc0018730354003c0800301c066dc80520801eef05b770802a0800c830e20ec806654da700008442d00003053d0e000b208005f34c8f3c800208c2acd000028802808000530800445038659006e02047c003c7727fc0202085f97100003080c80800269047000802808014330bac90801a0800d850059748046099b100008087ce91000020800a082f5c000c0800acf00189c806e0854bab00020880cc6701c0004208004d5015004803a3f0b58001e0800071c790a48098455164035e61aca0025a137f9c000687e9200064,
  0x800dc70af52480420800dcd0b2d58800208118ed00017c804e0800b51060ef88088080055d05a918801a080043f1b5abc800a08188410001e081f408002652934e8848a058ca4001208004e1118500804a3eddc4007c080004906c27c8078a5ec4c007437a9bc001208004190092c8802808080ad00175880240806bdb001e60803c09f16ab000018800e01989400dc080018d04a67c8038080074500c284805a08003e506cd10807802548000c4081de810000d88018af5648001a08165c00120800d4f015e308198080800b00064081da080074f004d2c809a0802f81004b488018c341e8006e0bd1f402ce08007f7010770803c08009e301d9e8804e2f631c001e08517bd000120804808019451c4490801e080480700a7948020080006b2bd29c80ee9860e800500800c9d06a1a880cca4f540001c078b5800b608029210308e48036bfb55001080801381001120810c0823da9000258812c080084151f9f0802a,
  0x6324c003c080049d00543c80260801df50011f88004298d40009208002ef080040701ba950028080010f080038f019bcd005022dbac003a50d0180252081e4a300123c800810f7fc003608005cb00f4e880220277ec002a080006d08001e71059010086288d340208081686d00051c818e0804555003508803a08003c7005fdc8030088544700008480200800223008d048036084229b000038812a080094900489c806c2dacbc002a08008bf0667f88264234300004a1f2c1c000610a6e0002402a508002212525c0038080051b004ccc801201dd40001e039a640064080011502316c8056038350053a0844e81000124800a0364f800084814a80048121c28001c02643000780800115038f4080c60800dd5011c3480144f01d4015008001f33545ec8028080071f0a8d448044044c6c01ce69c908000a6f2c1c0024080044300cf6c8072041868004e,
  0x5a75c006c0800b990013bc801e05aea000ba0a83e400180808963014124801e1baa4000a808000c508004cd01b7b10012080080f087aec81fa1ad658012601b61c0006180e8000a608003591ed944813e12181800c20800ad9001e04802408051f701aabc81da0819a890006e881ec6fcb20003c0800161011e7880100533b8017608041b700040c802e0800bf5173b80800c080621d000d388008095fd80054a0f790001c08035bd02bcf88048080187d013f688008080063d4a05b880343c0b7000960806fd30025a4800802bd74000a08103db000f60800c080030102644880f05cb4e800a80f43c8000203663400364122c8001608023590512ac81ac0802329005cb4822c24b67c01da08002ef006348802401a7900024080013d2ab868804442c040001008005cf08b9e081b8047d7001f21cae0400420801b371b61b88024081cab7001780803a,
  0x80015b099ad88052080023b006c9c802c0a2b8c00f002338c016807393400826bba580014755890008205f2d4002008000df080030503fdf500f408025cf00870c8054065e44000208030cb04b2a880360bb654003a59aa68010a1369b4002e08008410020b8801e07c8fc0030080e6d500018c801e023490001208e5b3500003c8032231838005e08002830800685008ff500ec081e84015622626800160831fa300018c802405f94c00680890d4006a0804e670269d0810801bc00002c4e8818005208007c900300c80c808016f70893b482ac08093b300a61c816e43d8c000365054a4014408222830000c4804605c3400054080043f007d58800c46b300001e0802afb036684808a0800c31002430802a0da13c000e0801253009640801002d72001a008003c702f12080820837ead0001a4801408c77b1000064802ad5ea200016,
  0x5fda3c004008045e3000f9c8002063f100066080acaf009adc8132081276d00022082aa4db05c00c608009e306af808054080028d0800293035da90002080064901eb1480180dfeec004808001672298a48066212798001c0802b270cc6f080f808000c508001f70d06a1017e61f0bc013a080016f016370805e08453400920802fb30196d08004083639d0004c880d40290e000160369b4001e080074b0355c880060bef5c0038085932d000034806001e5b4007201a07800420800a3d129a6c805209b490035c0b39f8003408007eb00b550800e1de6e400a616dfb800304d6fb80042121f14001e04e9480036080010d08006a100e37d00242e6d4c003c23a23400660800e0900e790803217915c004008000ef854a84804a0918c80096080008b08001bb06d995000a08d52a100004880780800b7b6d105880b6080011500e074802a08036f701eab8812a08000b3080023901da2501a6,
  0x8001d3cfb3e08034a1da98003e69c89c0006080326f000910802275dc8c0032080cfd10009c88018080c775001f4880463f9f2400060800071021540800e080189b0db61c802e3ed1f800260802ab90011fc804601a250000c0800fa100f19880e6172214002408025730009c4801808002bd0264d4801e080038f04e7588018080127900146880900806989018aa880ba1f4b1c001602c8080576055c2c02b21ee7a8002006c72800ac08009eb048000801241b20c00140801b730822bc8090080892d011be4803c02026400a03cb82c00184d87c400200820d2b000ab4806608006cd018760803021fd4000120810b61000f9480060823c2d000590800409dbf1f00001880b00a9958001004dc8800086ba4e8000c059ce0000a08001fd08002870077c500500800f6700139c801801d5f40022080050b0d2a08805656a71c002e04ecf0000e,
  0xd4b60040c0800853001db881d00802af10059c880b4080009529f0008174080092b001858801e08144910000c4800aa3a628004e08054b3015b648078023ebc002408001af01aa848006027d680012080398300b67c801e0da5f8000807e748002808026d504d05880120800593007284802003ebac0078b04dfc006608000e97d83d8801c41a0f000360878e4d00005480420286e0008c0803e2f0005c8831e5a21ec0492565d180016080074b910e9c801e0801a9302760080180802d43001470801413700800820e9d6c0012080aca9001080801e08314e10009e48008080015d00f6048004031e9c0038080085300319c80588b3164000e2c801000a603e6940006036108008608000a70437e4807e0800d5544a790805a1bd874001e892660009a08093a700374480182b359c02e202cda802fa1a936402c408000b30376a4806e,
  0xb366c0001608005f300279c805a0800053080006b05b861005cd0f3580012a7614c004630211800027cbe6c0010421a4c000e080efb3000908801e14f2ac002808130e100192c8092084fc0300035880484fa858003c0c508000360800407017824806c09d114002a080c46f000178805a3ae6dc00180c0df3b000004804802ce0c008e18ce580122082d07900009480a808037c90005b481f20803c97004ea08444080137b0051688004bde2b000180801aad00b160806008003f1007020809c08003e5016788802a04ae140078084127300024c801403d88c0058087532f00003c809e22373000960806c7700095c802e031968001e0800a7b00647480360800e595a2460802c0805a67001d48800a09a29c005aa82e80009c080031301efa880241260000018080245f0da3d0802c097f58003c01f30000a20818679000aac801008005a70aa7e4803e,
  0x80040f1dfdfc809c080818900ad948036083626500027080540ab8e8002a080a5110001bc805408021970017dc8006080023907626080142dd64800180808563001da880d608002dd0bb2e48014098dd4001e39e288007e086290900003482d00801159001a4485a46d7e5c00aa40d180001e2c044400168ff80800a8080f22300010880664a6b44001e0800065562440804406e978001e08175e100010c80160781b0001409d806f000008801e039d9c0040080683b009ec4805a08003370076f8800e4aad4c005a080011928c9488012081fc4001208014bd01e5208028080064900c4508078080296900cea08042029e44006e080700f012580800a01b21c0006080018d01fc20808608297670001dc802808036e901b2ac80360808ef70008b8845c181ce0015010e3c000e4577e180252420e1c000c0800175011c7c805008007551fe01c8072040f78003c,
  0x8023a70639e48018c15204000608021e5002a60800e0969bc002a08019ed005d7080fa27f27c004e2fd420002c07ba18002e080055d4c54bc803c84816c00a2080044f083a90809804a20001c20806faf000284816e01b9200052346764002a08026f50007388012b9517c00180805c0f0006e4820608bb8c70000388034080071f409fe0803808000bf0590b0801208003fd01ed648474081ac4700091c8004082b6e100009c80022f0b2800040808c0b00039080900800fad0bd9f08044080096b00e21880180e77a800b2080059901457480300801c2703582c801287a890000c08018ad001518802c0811953000220805e9f69b4005410c6bc000c03f8dc045c6300240050033e3c004e0800a75006dd080d809bb000012080489b01f1ec8066080074f002fb08030019b10001c080ad3f008c28802a11e764003e0c4b38002408be200076,
  0x10cba00030373a00006c08007cf0d6088805202f70c000208079cd008f8080100800449071ca08066080004908000651c160500080809c2f00d17482f208011a70043e0801408001a51a25b88036080095901ca148052080010f0144d88002cfe884009404923c004a0800a1300ba98800a243594006202329001360803cdd00252c80200809a25000394804261b520007804ff1003e213812c005006bd5c003686cb60005208047cb000384802c081141f0001dc807e02e6a8001e09e85400040800bcf08450480ae30145800780817fdd000c4880200800337026728800a085a34003e01bea8003a0800c0b00da34801e0802dc50007f8805c08122530001a0807008000e502a3c0806c0e48e8001205c79c00d4080891b00641c82a6022e7000dc08000fb077268816a08011c5046f04801e080002b059198800c0800ce3004fd0806004001000ea08016ed028e048280,
  0x3db84c055a0803109049028804664884c0038080011b1ebfb48018024104005aa07d38001c0811a4d0023a0800e01efd4007c082a0fb00015c800c048e7c002a08039ef006ba080620533a4000a0801c8d024f18803085ffc8000c0800dd300cb708048082bb9b000180804412aef80018033e48009c0800805002b70804801c00000c0089482f00008080120e87bc002a0806fcb005a58809a5107bc018c05e1ac003807178c00be061ad001380801aab01aa60806c08002b32cc928803c08003470199b080f0080009d08002f5032eb1008a46b21c001a8a6418041e081e0a9000684805001dda4007e0800d2d00d970801808b0c7d0000208024058f88007e10eb540036080599f013d90802416a6480030080122300258880241fd3c000100800737033720802c080035b092318804208000f1461a04803008000b3080037101ef2d0004079854003e,
  0x81de510006848060080009d15e13c80f003f504000608040f901384880501340f8004c1e0000008008001fd04210081143b8e9801c601c46400c261170800521afe44002c7d316400821eed7801be091762500002c801c08039410015e4805602b508001613a6640012080020b0206b880aa09cb8400cc02e49c0052080125f001038802403ad40000218b93c004c03a2cc00840800dbd0029f4804e080a6df000300802a0f9d4400a80817735001e6c81b8083c62f0002ec82bc080246702228480fe0fab58004208641c00ba951b80004c0800409063678800c1588b00030294a5000120820665000a5c803e02ea9000700800943007fb080080814afb0028a0812628da74000a01f980003808019fd07ab70800a0800257533964800201ded8003c60d180001ea48934017808142870036fc8054,
  0x25a8e00024082cab9000b588014080009502f590806c88973800a2070b44009008003050b04bc801608007ed34195880d40801feb00d2e08376183aec00720f4b90000803ee40000a0800e5d01d22c80320827e690002f8801e03e1d4007008006df0c825c802608030fd03a520824c0800cf700513880040249c0005a0219b4000206575800a00803e11000a088182080058f00422cc0fc0623d4001c080009d0800551037e2500140800de500841c80dc0800d87001cd4804a080009d1c23a08018080052900515080160800a7f7f78448072c40da0001208007f7005ea483840c86ac0020080075707c69480401b3b1c00380802c87002ffc800a080002b08002bd3d82110114080011908004c100e71900c00800fef15ce888170080f75500039880be0a0f8c015e0800abd02779081200800ae71c799080060801edd062fec80880800b5704af4c801e105d38008c0800841005500803c0835135000208804e080416b001b048004,
  0x774450007401a6f8002a085ed1500007c80e4080035f0866148016080386f003f0080300fc4e0003c882e5800c6080069d02240481080802eb70021b4836ca3cd7c003e08011c30020a8808e08065ad01b0848012080006b080031d10975900860801f0d00c82c82b01642bc006208000c50648988030311908003445ba00002c08063b3000568802408109c9000e608082080004907182c802cad707c000a080006b08000e502e1710044080102b018ce8803a08000ad080010f07e9b500125efd70003c06fe8800861455ec0076080029551f72080627d114c03e20e26c8012c080064905238080aa080050b8c318c803c2c5da4000c080047f00319480640800aed012c54813a0800251188ce0802403cfb80006073dfc000a1be928000e0800a977e6554808808025430b241c802603c58000b808001cd0a107080206a0d90004060861000b058b41000f401d6e800b4,
  0x807f310108f4801ead61f800180800bb92d2228802a0803c0d028294801c08001e73941ac8066080029308002bd02bb61002608011d7000f34809a039960001201aacc002608006410aa290800c08079af00084880d208001b703820c800408511430000cc801a0887f0b000118800c080289f02392080a00fff60009608251e9000ad4800208007db00c4f08010080491f00195080a40802b3d000f8880b80805323001b1880aa05b5bc000a0760b0008491fc08001866df6800180800cfb0524e88048080048b0fb388801e080018504077c80500803fdd0041b482d00801a0507ffe481bc53702c02a60a59f8004c08df600084080597b00061880140834b19000050804008000970ced30801802bf8000a40802fdb095bb8802409d6d00052b0ebcc004e08006650029708066080049d00fb04801e0831573000078801e0800a81006d74804e084e583000030801a08006fb02438c80e205d7c8003c054ba00018,
  0x865b1f00009480288f7c24001a080c4570004188018085fcf50000b8803a0800199029bbc80660801511007e488026080062f2ba7648052082d551000378803c080041900f30081ec080221b0020b8807808001b7d832e880600e66b8002c148e2000a0080291106daa0801a01abe400640fa3d40008043e1c00240802aeb000814801814b79c004806c994003608002ef0882a0807c080058f039df880360801b410a248c818c08014bd0012cc810ab9f1d0001e08016d305da7c812003d28c0154080133700264c809e080c547001bd080be08023c9002c4c82f00c006400e224db30005404dec80012079f2c000208001d3008d8080280800eb1049fb0801a0804bdf004d8c802a080089b00f848800c080011912a190804c08019fd04efa880185c49a8001e0800685963b1c80202cc0bc00062c86c0001c2cee78002408005775a00c0804a080c82900048480dc89519404e8,
  0x802d610009e480740299ec014a0bb20800ae2fe4a402c40806c2b01870480d00ec8d4004a08009c7004ae0806c08363c500020881360805fc500189c826c0800059094f0c801e080015d541f2880be0800175080029507f74d001847d054009c08067130008ac8012223140001e25aa24003208003c70060a0800408002650973f8800204edc4001e0800b1b02db78804608016e515c5f480620d15e8001c08021af000e10800c040188007e080158f031a7c80ae0802a6d047e20825e0800dcd060a7480f005537400245f808c001208078d90033d88026117074000408017bf002124803c08003050154748008080206505f5f4802ec5ece00098023690005a023e4c006c0640c4026808053f50020f4805008009f53b08dc803c08001991a57248004671694000e0802543002528803c0a77a00490080013d014dc080180ef850000e08018131e331c80841432dc0048,
  0x80035902f79c80663ff3d80032039104002eb87898000c0800007227400800c08003a9008cb8802a080032b033d8c802408143e100021c800808459bf0000c4801e0801b4100bf008004024d680042080017b0b811c800c083ea430001a480142c2c34005439d72c0042041618005203f1a40092094cc000ae0800bb9001f9481ec08000bf2645b4802e3862b0003605f73c00600800ac101edd48030081950700027c80ae0886ee500004880300857d1500007880fc080be25002970853a08005c9104604800e080051500dea080600434e000400b2320004457ffb8001605a78c002653ed20002802aff0005c0800e955043888076080ed590004d481c282f698000c08012df00fcf0801e07beac0006080011b36d4b8803ea5dc040042080024b02f2e8805adaa6dc00181c6b940052080009708000e905e2c1008c08084610092c880060800fad00e0ec8034,
  0x1d6dc0036081a7ad000300803008a3727000060801e0800ec301fbcc80bc053584009a100010f01066880360213fc004a08000e5050f38801c08053f301068080620662d400220804f810003a880600801567048f18800608001eb0bfa6c802608000a31b01a08030082dabd000a008064055848018804110801000afba80002080a05b001054816208008bf14cb6081de082aacf0007a4832671d5780034c9ad100012089c2d100002480500801c810dfc6c801002273400301722b4007e08001c162829080b6a22c2c00040808885001d34802c0801ce10027348016080039799abd880081b2b480060080341b004148804220a4f40064080008302225480020800095080009712bcc90046128f4c000c1fd4540026c13198004cdb381002720839997000044801e24841007308ee6f000260a996c002a08025cf008710807e0800a7b035f5c80040801fd3011f7c8024,
  0x800b93006500804008009430085808018795ed000c008000fb0800481013771004a08008710595dc806648d1900096100003d08d89c80726c5f600004080166d000d0880ae080062f0028a48038333dc4014a1c47c80118057078003608f37bb00002480f63133b000c26cfa04010079e45c004292194800060aea740026080008308000c70321b1002a080096b00184c8054959bb400100801cf306ccb4803c08056ff01631480500801aff029aa4801e0801f9d0236e0809a081bd250001148146a970e002a0080023300bc60802e05f6ac00c80800f43006a34809cb1c884010c0805fd5002004800609caf2900001880200802a1d01cc78805408005111fb6b0802e08004cd004524803e295af8004c080037700570080020802a2f033be48036081413d000430800a0820671000804804e9aeea00060080244d02b56080c0443d6000ea08017771ae67481ac08006fd4ba1fc816e162ab80016,
  0x58aac0020080337f003a4c804c0322a40086080021d080035500e69101140810693000598801818e8d8053a08000e9080026b01e62d001e6ccb18003401bf0000060807e6b0045fc800e08004810500188006087b42d00010c8010080dfc3000a7480cc19f464002003c08c004008025cd0157ec801a143020003a1aff94001e082feaf00033080cc0817b0f002178800c0800f434c9a40801e08095bd00bea48018080283d002754804a0800713009f40800c4fb6c8002821ee08001208008410b3cac80fc0807eb9001164807e291e40000c089f03b00001880b4074c4000f0080f7ff00066084a60800b47006754812a0b43c000b6082aef30000ac801e248468002a3a4f8400d808b121b00001480ea565240004c0800d5555a028808008070c3003608805e0800fa7056ea480120804729033108801404a7e00022080008b01f8b4803608022db001830800604607400080df324002a,
  0x780440088080009708002cf01ec8502062c059000580800067046140803e08087dd00547c801008011810cb57480061b079800f601c7dc005408216c1000114803c019fa40026083313d0004408028080011508002a109a7110038081363f001580806610b97c0028080c911000bf4808001aca4038457213401600800ce50016448026225e300010d6f77000140305c8006a0801e6d00704480541b4b9c002c05efcc00ba081a4a70004c08022079fbc00021dcba8004820510802e0080055105c298809208005ab1eb17c801c0c87fc012c08010390304ec80f60819b8f0000d880200800185325d48803c0243b0000a0802159007cec80860821cc10009d0808a080cd57004c4c804887574c00100802f0b000a1480f85ef0f400b808005650072cc80600801867001bfc805c70a1ac00dc0805ed90008ac8168080037302a15c81d0080134501cf6480242996a40028,
  0x802e57027f5c809c380be400e8080ea4d0036cc801e0801c550008d0806203904401b6c70f40003c0800e8700261881e0042f3801d8080a6d5001ba8812c01ab8000c218251c002208005db05da0880360fccfc0032080a699000b08801c08002cf07a2b08030080079da07310806046e87000500801d23015f7081960800c31121a4c800223c5c0002e08006df00b604800e2176d8009408258170001e0801e0e2eb400263e412800a21106d400b21957b00188080010d080017f012521020a0d1f0c001e9debf0000a080503f0046ec800c0d89fc0036080013301d058801e093a2c0090065b8c004e08000b3834f008270080025f00c360810208001c14f74fc801a080177b002f18801e11ed84000607ea60008a081806700009480c6080032b080033b01a901000c08a0dff0000e88094117240001413de1800a8071558001608128bf0020948008,
  0x836408006c22495000e2083488b0000fc80d801cd64001408008050a6894801e0826d89000f88801c08038dd0078c0801208260090006cc802c0802cad0006c48076090e1e1000018813214af6c00f0028be4014608002091924d880724150e400a6097c57b000018803c5a966000f608054f701e0b4800e2d1c780180081a8ff0001e880240808cb100421080460843add00039c801876209c0032038170002a61de240022065e08000e0803d2d02bfe480063bc0b0004608018130049ec808a08000650e2530807a08089db000c7c83b208000e503bf8880fc08045a3011f40815086c3a001b208050a100340c800c0388f4007208015290196c0800608000e920a104800a01ae20000e0811fff000b5c802201df40004e081117100012c8134090124002e0d46a000544ce5e8007a8fb204002808004810418d480620951bdf0000108060325970001e,
  0x814513002c0c80283804e4004411687c00ac081cdad000aa4802608000e5080016f02f8290022080316700e8d4801408000f108001df02a0d500280292440012080641500da88801a01e0c40006ba25d80078084320d000218801c080044575bd008074021bf8002e0802dc70158f480368703f0015808001f300c6e0803c082e1ef00077883b4840bc0037808000e507213080220c717c00c808027af0513448076080970d000e1080a435dd78000a2ff334002465deac000808005cb6264f4802a01d768002201fc8c00240800593004344809e01d4400022080019901088480120800da300e2688012082d98b0002648048084cffd00021c803c08063c100369c80120806c590022c8801a807304009c0851ee700008c800a080001f2134c88012081fa6b000ad4801859fbd40096080003d03ae48810408117a90018808184082200900007880020801cb5000a04804801cf6c00040e5794001a,
  0x1e04cc00307510fc00180812dd50005bc808208006bb002520812c097f3800080800043214258806c085d6c70000a080960802bcd0076fc802a08003b32dbd20801608012370decfc804a080025700a66080040833a730000a8804408002a505e3d0800c080455300515880061382bc00103f5bd400380800ab509176c8022080042700ac6880c8586b98005e22146c01a6080094f091dc081ce04721c01d208011a50cb40080aa5c5b6400540804ad50058cc822201afc00040080146f001740801208003ad00f744802608034af006df080160801a5100549c803267cdc0000403e5c8001a90de7c0028080044905c63480180800f1701fdf4800e038b8800040833b450002a0802a08006fb39a2cc80bc071924012a17f34002340800dab01ff38840e2a1f8c003278f41800580801ae30f36d88012cf1a640038080aae900601c801e080281b0e08d88024080030107e3108066,
  0x2c8d7c001a537f6800600730580006080187d0036c4800c54fc5c004c099ce4007e080062b75ca2080240b19180048215ad80012080158f002364801408100730000dc805208003c7028ba8802a0804b2500564c805437913400aa0731480130083dc87000108815c080003b1b34b0846a09d7c6d00001480849c749c006abe6d40003601d70c00080806265008cb4802808005fb012444809e2a2e280018104c68007e0806785000a94806a08010b10cd4e880c222698400240803df30005848012080096b020248805213973400540800b1b0040bc8066080e7dd0002d080783b7cc0002a05ca5400084f3c9c003443c64400ce080325d000538800a05be9c00060800c61005838806e0c1a8c00120802afb0068c88010ba62b801500e8ea8022e08000f101c13483360d3f5000540a5c48002a08093b300102c8020,
  0x8030b90568d480060800d2b0018d88080085a0f1000068805228035c0008080cd1f008c84807c0801f1b000d448012080a56100025880c00807bb3015fa8806c0800191018e7081040b50b801c601dbbc007409fefad0000148702080116f4011108006080011908006f70169f5000a09dad000120826c47000a448002088d19300002880580800d8b130398802a080774b00ca4480082501a400340808be1004524800823b30c000a08011c50a11d880780d52e8002a0dcb540018080556302bddc803608009e30f94f8802c94c310010c0800fbb39ad28800c31cda000302a6c000026081052f0043ac801608009fd0028c8804a08029a10307cc80d608002c555bac8802c03ec5000fc081895b00012880820c237c02ae080c99700039883960f8bb4011a244d480036069cdc00be02f130001e0819db900024c80060800de7276f78805a29dc5400203a3a5c0028080032b012a44803c,
  0x8a8748011c3c088000300803857001ee080340800059080018d4ad319007e02fdb40078354864001204a5c80018080b1d30016c88006a8222c004808002e3260214807a08000f1080010f01a439018c080173304fc708114080013762df58802808001a3026e98800603915c00020b5e16f000008803c0364f0000a27966c00e605c5f0003a0805dc7007b0c8012036e58001eaf650c00207bc49c02a001b5fc049e06ca6000d00821157000fc08002080018509b0fc8004039b1c000c08013ff01e03c800c0845d9700042c8002080010f18aa80804c28000056b8488801e08000b304c464804e0801e4d01011080066c3d44001208045610055e0802408010850174788006040e54001e2b2090001a0801591008df48012089f7bb000058801608000ad7adfb4806c026664000208002690093d08078065900001c1b184800600c79380042080232f04464c8090,
  0x8000e508001c901f2c1002a0800161a106ac806e0800239939dd080b40bea680010c90ac800fe172954004c0801a69000c5482c00804ea1000b3c801208007b5003f708052080020b00a2fc804e08006fd0033908032080004f080009d19b02d002201b9d800da9126f40042151c300006080075154448c80400935abd00000c80a2080016120fee08062080215f020974800c0800d0300463c8012080169300502080240f8b4800460807e9b00c14480620210b8021a17415c0168080030501145480486a49f4016814f5d4017c184394009c08044c9005774800c080009701acfc800c08046e5014ecc80b2080010d021660c03e080a1110011a4802a039ef000280800035080017f899101001208042f1005a6c802a0805c4d0002b8806808029650019e8803c0800577008a40807e01a5dc0004a4ecec002a6ede580048c98208001a2452dc053e081396900016880200805eaf0003f8800c45ff70004c,
  0x31059c00681f2fec037e0800d87002fb081b05339f000540806f11000878826a10dffc013208003714f7b70802a0f295400160800eed08b230801a0ba210d00000480102f918400060800e271c8270801e0802b8d073c44800e08149b10002d880221b4ddc001a088489900016080600800a31d38920800a0804be900cd8c80300be7dc0078082324b00072c803e08015372b2500803408196b10000a8803008013ed261588808a080263b07f86c802a080044911481080a40800a3d003d7880640800851032040803ccef2c80018080227f01e558805408008415005b083a408000b308002f901dcc901d2080a9fd00290480fc06d29c0050158e9c043e08012310019108016080034710bc9c805c05bafc0042080826f007d18800408000ad080014b38fa01000626912400021fc7500012222034007008f5bfd00003c8002083c98b0000f8803c0800233010430803a6e472c000808002f50cd27c800c082285b0012ac800a,
  0x6b90f003480801181003140803a23388c00260ded000054080881b00d0a8804206c034000a08f34000123d28dc003c08001fd088fec8048080e2af0015cc8002080044500f9d0802a064d9c000a0898bd500004880080801aab0086a8803a0809a5700099c801808000710428ac808a05eaa000120de2c400d2051f1800ae18489c001208000ad1cd4d88066082202d000fcc8092d10b78004008006ad006768801e080056503a74c80da4650b8006404413006fc080142f0025f880320803ee7002b0c801c0801c8d0008c4800e6b0740007808011a503a450801e081d3c300011c80a6080f5db00073880360837b6500036c80483eb97400683ca2740022712f0801020800edb00371480089884e4005401cbbc000c0803037002d1c80040801ca303d2cc800208000ef084d7880180800ceb010b38801e08000475534fc801025614c001208025b100ab788066,
  0x80005308002cf0724d5001e08016ed001e00800e32e004002e02a198002604d8840004080abc5004fd4800c36837c004a024f38004608002ef007a7c805440cc74005a6b55600024080051500f138802a1b2ed40018345ce4009e0875ed70000b8837808002830737a885f23e67240012186960000e0ebebc0004080064100c3e4801e08007db02754080240805cf901522880148665d000460a81140008080254f0032bc804e023ca800280800cb90062e8801e08314c300029480180800067027d8c802608061b5000df080167bd92c00547ecbf4000c080fb8f002454800c0dec6c00265d0ac00004036d68004a031f0c00060822f9f0000e88010042108002008018fd00d508801e5f35cc000c160d5c00c40d3eb400ea0800ed10043688162083b4df000084802c083806f00070c81e63a32a001b008016d300e24081f8,
  0x83c7510002c4801a08008db655400801844203000dc2ed3e8000e7c64d4001008082f100c8348062080011b013e588030080047fb13b68800a080043f04293c800e080029500cec88024080005905fb4080843cf7d800944708b0015e0b020c006408017f3209a5480e4080469d001f5c830808ed74001008058f902673c822868d7140006081a95300031880020805cbf0019b4801e080163d02f7388028080012502a738806e08002e300b89c802a0332380024080637f00c310807c03f978001a0801ba700e0e4809a0801a7b0039908050080079f04c370805202052c006c080802300048c802a0c5520024208191cb0017ec82fa0834adb00080881c208013d512cc34806a08008a5011670802a1f48a400620d3ec8008a6d42fc001e54e6f800460924fc000e020780004e296d140028849c8400320800b0301b170807604b69c002408050ed037e0c8060,
  0x80121d001378801028435800202450c8003c0805b97001790802a0305bc00101061ac00441ea28c0040577e9c00024fa7b0001806ad20008201a67c001a0800125080038b05c129005e0805945023a9c80480803c01018e34801e03a020012e18f49c020e08568af00004883ea0800161352f8c83061ad1380014108020000a23c6dc00143639440004039f540038082d4ff00013c8010080011b05652c80a8080164f03bea480143f809c00a270c790001c08003b9007f38805c08001df4c1620801e01ba6c000a02eef00020080531d003410806c08151450006688034074eb0001a080fa97000a8480d81b2eb4021a01be58001a080855d00f944816008022b709386483601556dc013a1c1450011e09850c300000c8026081acb7001d088012cffbd4001e0817cdd0002088016c748bc005a08006d31f12f8802a,
  0x803ba5001950801e083eabb00003c80502aa7ec0012080095f009170802429c608005a0800be10014a4807e048c8800fc962d80029a0800d030ec1ec805e04c17001467f793c000c086a6330000dc80720845df70002d8802e08009350023dc802c2dbd64005408024c5001f84800c03280c0016080006d08001f3029d19002408008bd0130e0824608001f708003f1018b65008a080207709dc80801410000830f1a08800a9eb37400481132bc004e5d226800a404e2300012080091d0d988c82b6080d82f0008408158080243d012770834c080017b105df88024326250002c0e8048000c0fa4c000040800ab508aac8802c0801115001c60800c239f080006082f1f1000064800c083c7e50004848094081f627000474819a0871635000028817e08006a108008a5002f7d0012080013308001fd02d0790002080101f0989fc801008f82150000548018080d459004be4801402f7f4004e3832900112c8fe5c0122,
  0x80c4a5000738803e15a7fc00163b0820011a5d477c003208038c500dfb880c40990c00014080474b001388824608151b5000ebc801c080c27d0008ac80085d6e6c00160802cef001248801408026d5000eb080160802cff000d2c80482c65ec00a817412c0074345e8400ae4c8be0016e0cf28c0180080970d006fc482460833a2d00077880a60803a3101755c80122f59980066861bf400508e6cb4003051e2ac000416db4400420800e8f005130800c0802185020b98800c080003505874080c0931bc00030080040900e520801e0519240020b6f6e4001008000ad080017b19dcdd00122876a0002a0800dcd00fc6c800ca1315400200321bc000a061f20005408001910553088498080f48b0001f880260bde395000004802e080020b1df8e080060809b1d00084c801a0806079000e60801601d7b40048dbe8bc0056025a080064,
  0x8141af003b1c803838dd64004608010af01485081320968f4002c3416bc000c0473ec000a03e9b80008087e04900003880460a53b40014081458b0000f48082080002f0800071a1fa6100020803347006cac800c035cfc00241311d400a62bf71000f608ea57b00003c84581e8314020e0319c8005c080224f028dc0807816c510000c0800d87035d28805a63ce84004208003b9440e00802a05dfd400120c9308000a085166b00009c8002374290009a080077300aee4802608f6e110000108016360c24004208001e708007f7008341000c080f2a70013f8801a1966fc0034021ffc016222f1b80330080008b08003b306c13901b008038e30074e8804e080c1790003fc803e5a6f700024080dabd000178800c6e62700040080326f00d2908008080037701d8008012080615b00139c8054356f540064758bec003808085d300896c801e0a3840001c,
  0xa54b880024204800006a704f7c002a08013c3001728801a080055d47558c8004080151f0039cc8032080472f00a678802a09b32400540ad92400420832a490001e880c60804ed10066c481904bffcc0546025980006208013ed3cfe24801c2832e4003632e63800262c54d4008a080655f0142e88018080002908003cb18ce1900060cb97e700000480281969ec005008008dd176234804c08647b900002480360800fb5026cb8803208052c7001c648004031bcc00b0210884002408001df1dc434800a1315200038080010115d510802a080280d03be04802e0426c0007843dbb000f60802db300f6e480d208308cb0000c080440833ae100005881780801241440478814c08002777b7a50823e0dcfd403508ae5cc00460841ac5000108809e0830d610007e4805a08fc78003608005ad41bebc801c080043f003d5c80064dd0180060080d58b0014b880300800853052ea8801e,
  0x801e8f002058800c05490000800800133020800803a3db444002059c7d4000a01add8004408007f701c0108016613e9c02100aa2daf00000c819403cc04006c2fb35401b6551678003c9e6f800022160efc004e08001bb1852e080800801b2f01d720801808024d7005b10802808001a5cbc6a080440801625020b4880040295b00054883788004a06844402620802f570018f080480800d79251d00802c0800edb001d78800c08eadb5000050802808032a70120c08068080220f013b10808a1f9c6400760804b13035610802a080041b039f2480120800c9d05e21880ae08390dd00008480240801cb706741c8432067050012c0d2018004e0800e211efeac807408000e9011a4c800c080521b0027c48016d58fd0001a080020902432c8064080337900c8048036711108003821fc88001808107fb00042880ba080253d0021a480e208002cf148530806c0807f430002888038,
  0xd66f2000ec3242380070028668000c1eb7f0001e080830b000ad4803c08633430000e4805c0807a270003c4801e0940ca1000038802e63144c00620803d03002b58809c08090730006d080780801c730304a08010080004908000612ee001002a52efe4012002a33c005c080d49300014c801605fc8800083552b800e8080567100049880bc10f03002c40801693048aa881d408021e90010008132d634bc00f625945000640d85b8003008003476d86a880180807aa10042d8808003897800640800409004650800c344cb80030080e92d0029b8806c0800a7f002040801408017b9000e18813808005270f944880044641600006080110b000e4c80540817e39000c848062263ca80010080035b010c68800c07053000301b33f000360820a0100023480420800e7d0eaae083ae03717c000208b5df500004080300802773001360801c7a506800200a27d80028,
  0x43d0400424f34280072080c0d3001d94803c080038f1beb14802001c66c0196080022d00816080f0080c0050012c08014768298003603353c0064080428900a4f48026080146f0a5248801e14fe64000c08007f7a61e34804c02f9f401c405b3e4040c08027d1015a8c81d60801085003ee0805e0226ec00020856b6300022080280800577235c508012722454002a845fb800060674940026078e80000c092c6d300002880220800eed0016748030080011508006410155dd001a09935000ea08021fb04dd5c81fe0808867001e40800a08002832f2fa480086e83f400342b0b0c00260d635800640800a9f0041a080722e19c4004e0800013080035956e4a100c808000d3080017b019c9101ec437b18024c08012c10a462080d0096f0000122a91a4001e08009ad2786a0804a0800355008b7c820a01c9d8003a6d733400240b06ac00140800463013ef4809a,
  0x82717500021c805402f37c000812cd24002e08016091324f880720a10ac003e0805d0b001988801002b368004e0800d2d09855c802a080089b2677f8804e0803ae1015ccc806014583c001a0e7ec80004080071f04fa7080121a1b0402000800b7b01153480eebcdb7000f008010a307d6d0802a026004001805a33c002008009e3281dc4801c0801cb500174c8038082d5150005cc804208013af080660809408019db02d2e880c208065a1024334801c156d8c005408014e30f9c0c805608018b300c4b8805a038d4c0054030a9c002e08001070e1ff0816808008830a95608020083a7510000e080488874500028083c9c10005408018482a90004a065ee401320813451000e6884d208009d90079bc81ca882160001e080010799f55c802a08003c73f9250801608035e7068cac804208002ef0079e0800c0800989186588800c0fddd000744020b8004e97cf540040,
  0xd2bc8400360800aed0033b080421ee34400461c7460006e080205f002314803a02cdf00038080016703a5a0801c080004908000673978790020080098f0233a8801808003c7233678809c0800095021f40832e12e67c001408009d98355648064dbeed4000608001f70086b880324c8004002e08003f510d178802abc85240002084db150000b0800a4b129c00680879fc100007c802e081d80f000270813e03120c004209ab9003e4025f68002c088150000608001a508001cf0100250072080035508003ad00620100600800dbd0a46c0804608010e7128d6c800e0802a5f000d18804c07d400002608029030023fc8088086ba11000084803208006cd008740806a0a7afc006e01bf10008867bd800050080276d0aaaa0804603deb40116092cb6900003880f0614d680036634724001c01b954000208003970044e084560803ae500551c8210029284001e3006880046,
  0x8000a70541b4800a08047dd012cf0802a531ffc0050a6f01c000a025218007e75b70c00ec0800e2f0010348018326c3c000c32187400340807c1901038c809c080535d0170dc81b00800257917bd480f803b44c009c6dde6401b42808fc006e0801139059ec080540801ab9045db88234080727f0002f080102acdb0001a08f9cf5000014803a0217f800360806f0d007e0c803208011690402c8803c022d60003a028cbc001e08000fb271b90802a13524c004451b4f4003a10f6e000685dbb100030081273900019080c608006fb7c56d480d2080413f0007c0802a08006f7004204802208008330935b8806c08014e7002250815c080074f05944882660c3cfb7000004800409d868b00000c803e080004f08001d3045f39000408003f10f1140804e0209c400120800c61003480800c575ec801ec0800db70035d0802c0800dcd09e738820e041484003008005f30e1e348170,
  0x802405016b10800c0800511005e888028080035900a758804a08ab9d9000074803093a7d400063ff08800640800b15c47220804808003b30b5770803208014e7010fcc81d808007d3120594807a080149f010988800a080233303684c808a0614a0038a081e77900084c83bc080024108002f500982500060805e2d000ed8801c08000ef0209708032080048101e584800a2846880024080268f0268b0806c3f2e980074a727b00006080033d008104807628ba080012a2b9940050081a10100017c801608009550025c8802a02393400620804819007510802408043eb01df6880349380a0012209b937f00001480a2081328300015880700803ad5000eb880ae0802821098214823001c274053809fdec002408001b700acbc801e0800607004a8880024ab09c002a08000c708004cd01a9b1009a387594001408000710966d480a208016d9013d30801c8f1dc8000c080c9cb007440803e06b234002808b4a130000248008,
  0x8002e701f488802c1749a0004808017e1002390806a080004f080017b03e095001803de6c00060802327000f00800208003a108005c900824d0028084edc000208000a70155a884681320e8004c080d0a3004bc0800c080125f01d088807808000a701cbd88008080263f0969e8811e1c4c64002609580cf0000208028084addd0002108048068f400038080292300eab0816c080017b2b6fc880bc081ba1500080081740802bf3012508801c082aa3d00006080b0080032b21f280804615cb1c0018080016105b17c8006028218000227edf40052c3b91000560804a8f0008e4802208002bd08008510059a1000696fe64007a3cb360005201d03400660801727023d90800e12d24c0046088bdff0000a88036080016f04533c81040885ffd000034806a08020c50039c0823a08a885f00009c83f607c0200012080082100201c8020af1b4c006ca819fc00180801835001484802e08026f500e628801208002d722f2848032,
  0xb6f68000602d8b400340e2824001401b40400900804a4500031c802408016f90023b4801e080042501c4f8804608625c10000b4800808142e100016c810825090c01b00806869015c7c80f014c054001008006c52dca44803c03512400147f312c00f016916c005808032d1092814800208004cf9bae38802ad2284c0046081f1d70015788024080194500fcf0801e0804a2300791480020a21700034081d5e50002888030080037700412880540802c77037e008036080aa8300195c802a0803ec500c6c08356bad034025e82070803280938109000018802a08076330028148002080715900bd508030080f529000910801622ac64000c08010f100573c801208004d502b24880143a84c000480c875000c405a078000229d62c001628120800420800b8d01926c802a08015050b412080320876640076be41f00018dace20002608059b3002464802e,
  0x8000b3030c488098080cf7d001478801208023a704ad7c80ba080025f08002a101b611000a0801bef00347480120804be90049f8806c983fa0000c08001d300c0488038084d56100003880700801aab065838809608015bb00927c801e08001c1080026b0429f101440801feb002178803c2380b000780801c19006d208218080118100889082c8410520000c0800557003be8805a08028130bde7c803002c4b40032080092f01d7708096080015d0425448076080f1a5000bb8800c08039cd0343e08062080a855000154818a05ff88018c0801229003390813808095b90078c080141a5508002a08121af00070c8006088b331000028802a080016708002a101459500ac080031326a654801a2e11e8000c5a9f40006401e648006638ebe4004e50157000a2080033d00e87480324482b8008a579974002a0824e7b0006808054054cf800240c133000060245cc008209c18001ce025d04025a0a03f0006c,
  0x1988cc00120807e67000fd08052080260f076fd4815e0f163001f2081cbc7000ecc80d608018a707380080265bb1ac000a0802683001860804e08000c108003370603e5001a08a4d730000d0804c080035b01f6f8800c08001f3016b60807a02a884025c08c2d7700005482d603ea480078057708006e080cb290072348010080226300e7cc8008080035b0142c4803609042c3000020801008001cd099e408002109744003a0800095080009d059599002a08072ef0005dc8068080112700fee4805822a43c0134080044900966480840873a3b00002c810208000711fa18080a008001850a794082fc294308040e8fc68c00480a99c400100802c4100099c80360801183009f9080380623e00004080051bd37628801a0599d4004608053630108d8806cc70200000c0807385012318802c0800a39007af0803604549c009a01bab0000670e1140018080529d001b3c800623c268002a0ada84004e,
  0x8005b3051d74805c08433f70002cc800c08012d10025dc80060800a21003070810604b89401a6080075502aea8800408015f701e2108038224cc0003a374d0c002602dc80002815ddd0005008191ad0018b08034848fe800060809343000bc4805c07376c00360808939008708805408e683f00001080b40801b59001a3881d208f2e6f00002480bc01c1d4046c0801a87012a2c801e0800851012a688030c7f668000657ec040002080073703ebe8800c037090004c080615700c4088024080010d21ad70805609cc92d0000148048054e540088080085f264294802a05361000f8341a4000660251d4001608006d9029718804201fcec00923800600042080254f0258dc801603d6b002421705ac02205f05ec0104863a34007ed672480028080f233000f7880620882dd10000bc801008015d71e431480240800b7b00882c8080080013d079474800c,
  0x4bd14c001e08026350294f080980801acf00160080300801aff0ecea08022080076d00ac8c803c0800251007d1c801a0809dc30082f0801657e814001e08020690161b8803e0c4a8c001811c374005e27a0e00032081490f001dfc80be080008304ad0082e28203d4004e025f2005ac08055d900e268807a03056c001e0800241009e68801641810400320859fe100003880060800409005474800c0bb514000606b1f80024097f3a7000010803a08005d500543c805c08001f3050774803c2f843c001821e26c0006272f50000a0870b2300009c80386af7fc001e08028df029ef0802a080760f0162348094723bac0012080cdc1000cf080420834e8f00087c826608017e9000f80804208003ad01d8ac80220869f770001c880020b72b400584675ec001e1f96c80038035108004e67e26c000a08021dd0694f88396080002b21fd2c8302036ad80046,
  0x479740006080051b003a10801c5cbf380006080357d01ecfc80ba20d498004a080316d0416b4804608dfba30000488024220770001e074c04001e080da51004c988054338730003c08004ff029ef8828408013ed001f308486691d24004eca3318008e0819331000474800e2467f0002e080001f0800049159a15001e025c3800540800d13003ab080180800599a5c3c080421396a400ba08069d3002aa8804408016750064408040082252b0002408032080017525546c809c08133cd000bfc805eb0f208001e08005d1014a6c803c0809167000624800808e7240048080004708000f10eed3d01b49b385c0408b3874c021208006b903e5588078081afbf0007588048080a30900b198800a08002390c86dc801a073b10001e494c540024091710d00004c80043c0da4001a08000ef01447080545721680048080623b023c0880040809cfd002010808a42bc0400ec69946c00ac,
  0x80093500f320804608201350005dc80b417eddc00081c5d1c0040c35b8c005c01cb44000a1116f000685642c0002a08119cb00196485820198e801b01902c80048081d9ef000388801e07449400a008715c7000084803c0802b6f003ccc809c08032b3000c6c80120800de711aee88054a2bd00004e080e3c5004074801e147378004408000bf1493e080040809b590001f8801a4892cc004603be08002a167e5c0048033e7c00921eb0500066097e489000014804eacbc58012c08045ad0229d086cc02f51800180818253002438801c080a1ad004bf0804a08004452dd10c811ea51a4000540800aab00a7b880120b05bc000203b0f000220802fb30007d48060037df4006e06269000f0d389b0000a0801e4904370480544357bc00240814c39000f248006020b200032535d2c00220800a8b0206b8800e,
  0x3f7580298081b8a70004c880021b2dac00b803d38c003208a0f9900004080a207cc5400fc01a4bc01f257dfa00046a1f9dc003c4d5044004a0800f6b0091a88028154128003269601c007c080010f016bcc802c0802851004a2c803a080051587af5080140803805048e68809a080632f004b9c805a40aa00005608008f5029644803408000d3b695ec8006071e20004208000bf0800647023695003c0800f4d016d948012083f48b0000c0805c0c4dc8001c08042550003f0800c08001e7327ac8804eabc93c00320802c770008f8801008031c700208880ba8686ec00c8021664029208ae085000030804e081cc2500102c801e081eff100007880361e5cac016e1c5b1002a0088ee61000030802019a570000408088cf0127f88048080d01f0053e8802603db1400ae18e7700048bde500012008000fb4c7cc0802801ad9000060800abd0856a48002,
  0x8057d3012eb081c81560e0001eb7b97400240806d0d0085ac802a0800be1540b08804e0341fc002813f59c0068080031d0473bc81c60804b85001b0080140866d80048094a98000c0801105002c90803a052ecc00482ad9bc002a0807507004548804e080009d0853d4806c0958440012199d4000b4080007f0482b882be51480c04a6080009d08000c7067391009608009fd00fa64801878b5940012100002f30b230802404abd8002208022210008c4805a02a5700044080047f080063d0035990058c099a8006e08060d900eef480661c61f000120daa040006d3b8c000047e8e38005008004a9392db8805e13b1440024080815f0003cc803e119158000c0810651000b00806a081808b000414804208007e104810880120803ab7008cac800809973c00160803a67000b58802a03e16c00320d7630001c2b7958003c080041900f06082cc,
  0x80038b1e5770806a0802969015ef48036080062f006f30801208011ef006c84802a08013870026588006080019101e0cc809870fd1400720800fd100b1b8800408001a5080029305a751000c080b5df0016f8801e06b97c0032088dd8001e77699c00040800ceb0f0ef48074045b3c002202f2680030370ae80008080009703b2b8801608000e322e4d4818608000290800083067e6100969b5134016a066220016e08aaec300008c82c80801d7d00321c80929c1130005a08016e10059e4802e080004391080080ae080110b008fdc8084080006b080006d0f3cb5002a1c6398003c7e5df0016e8e338c00380801b9d0009048036029de8007e44b0b400960800e57005510800608092cb00026c805a0800445005b90805e097c01d00000c800629d85800080805bf3001738803408003ad38a810804a08023530ca8ec82560cf27002400800dc70c3450803810006fb0b9240801e601d2c004601ad7800a4,
  0x71b8c00080801db3027d248006b0ea600046243c24008408003e51e21fc8026a505c00004020e08003c08136210005408026080011502ec34804e22bda8000c080006109524080360930c401c2672d9002f408015bb0531388016aefe7c001208000710d1cb8806c020340003e080091d0a756c801e32e8580034080006108001cf04b4e1004204196400240836a250000cc804408047e10007b4802e0805209007b3080c0080009708e71080020800445170984845c0804eaf0275e480040800049901e8480060804cf3000720801808b7509000030804e1cef6c005a0805abb00b9a080320806f79016864801203cc8800700828093000168800c082d493000060800c0800dd300e118803c080281b0027308018052320004a041df4000a0800a81003678801208001b10189fc8026032998007c1000059244470c00608a5ef5000024808601cf7800461a0904004814eb540026,
  0x808acb00804c800c1f9794006e080039705f4888040439bd8004ebe551c0048083ab6b00005480060807621003390804a0804f630186ec80064c83d0002808000fb1ca8e0804a055bdc00a6080527301f680802608080d700b6a4802a080001f08001c9738161003603fecc0076080245f0a63688012065f7c004a0803085007c70800a0688ec00e41e1a1c0294086432b00009c81567ff7a000a80801ebb00129080240804a0f0003a88066080e14300300c803c7bc7bc01fe01e61801ce275964011a080008905b968800e02c58400480786f4001808001330754b4800408062650187ec80aa080463301b640801807ea10001002c4900002080029503bdbc804821d0e40006080275300437080060800259008914801e04646800240215c0001e080033d79606c804608095810018d8802006f2c80120074018037c0802263000d80809e03ae440004,
  0x303d400360a2ba80064734fd0000c081debd000318800e020f740010080100f0821dc802c3c4bc4003402c13c0002ca0d38006ac015e40092080015b0800565012501005a080029300c074800608176d7000140800a080bf4d000924807a0801ab10028b887e4080008311511080081851a0004819867000100800125036210801408001bb00e82880220801639036564802a083783b000390816e080006702798480080800b570840048006321f88007e0800ec300431c800a3eb098006208360d9000284802208003050cc2a0802608123dd000334801e01b418002208021c1012e4c807208286e1000270800c01b648002a0802ff500743480020800241012bc080e422c0d800d20813bbf00397c8366121be8027c0460300312168ca400220800269176c58800c080092500c210803c080147100f5288020080044900a328800a0f3c5400060809b95001f388006080d4e30001748018,
  0x806bbf000744803208001af019ff0805a0598e4001c076c44001808004450aead4801e70d388007a080203300073c801e0804f0900f95881263853f400e208151cd0000a88194d741d00016030bc400620813811000920800418c498015602346c011c081330f000184802e895cf8004ec0129c00260800bb7029270803a08526c000e27b620008a043184026e0804a5d007dd0808c15c178000a025104001a4eb5f000040e3f2801040802231050180801008001af027de0800e038f6c002e0804e8b0011e8800608086990080948018080035b0fb2a480cc0806dcd000594804429156c005a080034706b0f88096080061f01d27c800408014cb001794817ad42d7002e4055058006ab329ec003c080052901b804805002ab6c012c02519c03c4040d34004208058150012188056080481300037c803a084694b0000a8801a,
  0x697224004e08000df3614d08038080047f08006b9005a81000ab16abc0072083dde90000d881b008006cd0144d880c2080a39f00e294800608029110187b8808a7b9b540042080187f078400801c0800fe908e8a8808008006df016378801c08005a7005010809c032088001a08072fd000604805e08003df00970880380af02800220808c8100089480320822913000e3080540801079004fa8808e90fdbc0102080f227005cb8837a08016d9039ee4812c0bdd7370000048040060e340024080122913f194811c080826f00045480ee0800e590d21e0802c0830c0700005880a002fec8000e0bf254008e3174f0001808007cf00606080600800d8700762080180f3ff0002c5e6e980180161378000c080006b3d0600801e08003772809ac80220803df30019808032307bd40010024e3401f20879f730000a880c008be4590000188014081eeff0000d0801204341400c008006bb6ade9483c40878dc10000548048,
  0x51bac004292b44000200811b6f000200804e0800e9500aeec80183068ec007608003cb06c1988030081032b0035e8800e081d33b00023c801008050e30038f480bc1ecde400360800b110037b8807e0ef59400d610ede00020080a88f008720801008000b301cd4080447e4448002403c5300054080008308000bf2777a902687018f8000808008ad1f6b8880280b7ee80006026e140020559c0400720804c1500de688078035a88001c1d8140001e0806493003d4480126136e000fe08002f9020a8c806a08005770031b080800241100054041f08010608018d10185ac812c08007c900ebbc80a43bf35400541d3114001e08072070003b8806408001c104fef0801e03e4b401c808007f70052a480140a0e44004802eb44004e0815f3500149080d20231dc025c083680b0001ec8218021ff4000a612210003648618c006c,
  0x814e2d0000cc802a08001850556e0801235d24c005028097c00460827ee900021080920800c2500289c805808000b30355448038084e9370000a481080850bfd00003481fe080470f00bf0081ce0800527058ec480909f15ac000a0800a1f2b5c3080141627d80016257754001e028e60008684670400600800b4716f33c800c080097116ef64802808005db00a1c480065d21600036163e840048080050900ed0c81bc433d9402ac0818b59000a2c805a083d71d0000608030080183b00f780801e080486d001be480020d1a40001650cfc4006808100510023d4806a08005b30279308330080161914d750812c08002ef241ff8800c245160004408000714d415880360b281c006cb7e18c004c08004cd013eb4800272b2a8002a041ee4002a0811fed0001f0806c8498f8006c0801b9d05db608022080103f000f54802c08044fb00316c80f6107c1803c4080246b02a6308006,
  0x2df5c001008046a900954c801e5c5710001e080071f06e7e48134092430d0000448156080010f0152c080c6086e55100007c8022080048b0f183082ba84920c00b20801dd701771880740803c97002470804205e0c400700fd70400840800b151601048240083b30f000654806208012d102f480804208353dd00056c801013b0b4000e8719c0000608001190c1534802205dd50004e0800abd027a2c801e08000b50265f880e6080597b001a44809408001a30800313014c95003005421c005a080015b047b5080141dd0c800240801c4b0030e0804008014e700102080b0026e400024080782b00039880120815c79000124802e08028610588d88018080036d0043c880d808000c7020808802605167400480817aa3000284825805257c0226080082901d1c0809e047f2402bc0a1548b00000c800c08032c90009cc801a4a77c0000a17495400444425ac0016a09b7800140800c6100d9d080ee,
  0x18f0a800ce0805171016b5c803a0802ed300e688807208030ef0014ac818c08783c700002483d40800c6d105b2c82b6081494b000b88806208015431717cc804e1256a8000c08002ab02cbf0803008c270001e05d6a4002208022750051308044477f980004080658f0023408012084790900035480800800cf700116c801c0746f400720cd68000145ea45800e8084f1e90000a88026a35bcc002a08141070006e8800a0804bd90416dc8030080089b0045fc801a080cdd30004c080180804393012950801c7fc7b800260835e790006c4800c03c53c0228080539f00284c814a0801d21000a10806c0801a870020f883f40800233014970800c01bd08001240e924000c324e94004a0800239007958801608000970800683021ad5011ac6f19800e61a8da4001608008db1365308018080079f028ce0803c14ea5800140800ae50023c08036080166f0027f480a00805d13001efc80bc08186b30001548018,
  0x26a010000c08001e70ab2a880100801a2f0008e880500802173000e3880487dea180012080004921981480540807bef00793c802408514c10002bc800a0801003000f0080140815043003638802808016f703fc788116745bc4001608001390fdc5080b40800611031128804e7b6fe400200801f6700c274804e1186d000105c829000140800e8f002ee8804e080d7d100101c8048d4419c007e08002515f46a0805e16d454048e08002c50418e8817e092f12500000c8212080046901497880d008000c1022a8880140801af3008020802208000e50233f480680801d4b03a574801e083da8f0004f0802a025bac002a03eb58002e0800293007fd480200805ddd0003d480300801c55038434804608006b9086fa08006080017b08004ff016df5000e08022e1087d8880103e2c0800560816bdf002ddc803457804c00c618000070800029889ed90036393b9400ae08077e10051f0803815cc800010080005912282080bc0801bd91b35d88010,
  0x48ff8000c080050b252b20801609aa3e900000c801403112400181a7a7c00360c84d00084347818001c0eccd0001e47fc64002a9d1fa0002408000e3016ff8804e080383301310480240541a4001a1cc3c00070b9c82000f20800ae50047fc80280800bc301e2ac805a09870af000018800803a028008a082264500010480220809cd7001a1080500ab17000600805bc900073081a808021dd0350a0808c080b2bd003a2880040802cb3000cc0807e080aea700593481640801a8913108c8016088ad0010406ed6800fc03b5d000d208001a3054bec809a113aa8013a080120d1b116c813c3ef9c4005ac17f88000c354e400002080c289000434804c425fac000c07209c001e08006790588908030080fa130018908002080095500f17c806c02a68c017404063c00ac098f7c043845bdcc00080801e2500f7e480a2,
  0x80974900567c8036082496b000bd080740808bdb000938814a10bbd4022e020ae8007e293d8c020e0804aed001680804829f850004e35988c0018237edc00060803481000ca8800e3f010c0040080067901074c806608002b30b9cd080a808550030002a0803c620a18002c081b5150001f0805a08130190004dc80100fde8400024f5998001c100009d59a780823a0800d79003894827c12cb94013e0845a670000a88002080959f00a43c809a0858600020080283f079360804e0cc97c003c08027730099a48034080033d086d6c802006559c002ac3fcb000361036fc000a08fd3000b008036ad02743080a80800f5902f560804c34d8080014169ca004127eaa7c000e08004cd0411a0800608002e33e4d24809a0825a87000c6080420a9074000e0801087003d00802e0802d490b5194804808017d5008fdc838a08011c30ae90081a01a5c400024,
  0x8011ef00373881520802a1d05e72c8016090258005c021b00002e1b185400260801faf00bfd880905a69980076080004952047c80200801e1710a9bc80eeb1ee50001406beb8001c0805d410062d0803e01fa2c00a20801da5001eb08016080236305964c80e607cbe8005e08015bb00234c802a0800949691e78806e694c040076080008307a7c0811c0e5388010208003d103cf6480040801e0b00302480304a2524002a080b91d0002288024080043f03c000809808033d301dd708028710b8000663c46d400600ea45c02d80b92f87000004838a080003d30d6708046080238f0036cc806002aabc002a3af530000c03bb68001e0811e6f0000e4800801ebd4006a08022390150a8802008055510099e8803008025810032d8801808213a300017880b42bb6200118082bd7d0005d080060800fbb0d1cc4801e080121f00c678805a7c2a8c0002086c90000a,
  0x1335ac00640a6021300000c81a0d6e944028e0801021034c788030aa2c780016080096bcff5c48018080046905dce4802408002ef0088d4800e08008ad009d488106080035503708c803e07fdb0003c198e48006a08004810ad10c8036080199700565882360800b111688cc8156080019109cb80808201b2c4013802e77c004208016d90ebcc8802c080041b063610801c080102b03a278826a080ce0b0052d480cc01c1ac003c080007f08005bf02b61500f60802635010908801419340000284dd510007415ced8004c08048b9022bf080501248500054080125f01ad98803089ef78002a4368c4003a058ec00026c96cec004e0a1479900000880400801459026a18826c0836c2b0005808190cf612000622474bc00180df184006c080d62d0005d480280ba06c00062a2ef80020080075101e398805a1d473c000a080025700b6d08170080049d00d99081e4,
  0x8abea8001c112e300038068660006008034e1005fe08004c12228000e26671400480807edf0002248042080004907631880340aa04000260807f7900062c80aed4fa280030431978006064a278000c0803a870015e08172073b54003e0800175080033b03f401015008129b5001ca081c6081cf4b0000cc80aa2d3080015a43b81c0024080ede300018c82ea0804799006b30802262cf94002408003a9041ba4801e0801a11001ab88008a600e8001e08036af001fc4802202494800bc0819dff0000a0800a67f764004ad52d280054094e93f000010802208006831052dc80b608014a1085b20806015d2e0002a080015d04b454800a081cb430007988138080286700145880ce09052401c2081889f000938808408008531098a080fa40d5d4001a52e98800ca08008dd015dec801208001c9080022d038341001e0805cd1000714800208001191c7000801c3202c80056,
  0x8016e10fb000804208080f5007214802e6655e0002401d71800801434c8002a080078b7b32d4805e080044f054c48823018a658013647b8240242080079d0149c8800c080058113a9e0811e080af1300acbc803008004275f718c800c0477fc005a01f0680062162d4c000c045254000a08008f501bbe8801208043eb0023c4800c067d0402309918440072080673700db6880c60325240052081b3950007388042080241703b75480e608031b1003ae8800a0801fe100074480327601b0000a08000e908006230209f5004e080147516e6608122046624004004a184004409946c003c468bec002a0800bf577a1b8805208000290efacc808a0802f830016b0804808002572ecc80801a2a22540022c8e578002c080d7b3000d10809a08000ef08005cf01e95501d403a14c00c60802fc302a49882b20800233012bf4800c082238700012c805467bc3c001a12e0300054,
  0x3644c00a602a78000da08029bf000f1c804608001b1aa7240805604f1240004080252701257c801a081888d0001a8800c0812d870008c0800a086127300012c801408036cd024a04801608a70590000d880020800ed101bd9c80d0080023b014ebc8102080115f10563081b0080080f7508708012080134f003d2c800c0800a570045848020579b8400c40802f5702ce5c803608e17cf00006080262ba09c007e082a3df000508819c0800061a5762084da0801d870007d48002160528000626bd6c006c4528040004080103d00fe1c8020080114732bf3c805a0803c11000d1880060800f7f61b6ec803c08bc6c500001480540800529010d4481ae08000d3080059501f141002c08005cb003de8801808002d726e208801e04b40c004e01bb20000a083f95900003c80086eec4c001e080d033007100801006c720002607717c00582af1d4005408002a1006f3c801a080018d080031300ec69004608008838643cc803c03438c0002,
  0x80004711ce00802802d750003e02b1cc001e0c4c58001213604c003a0f0960001808000ad3ce9d08018100002f31c8008002080416b0024f480486aef5c002e08ed06d000030805608026ad00a9648564080059f4de834813e080211300c52080c60803aa9000d348294080722500c79c800a0800425008868801208094a500df7480140802ae301970c800404cb54005642269800220804de1004af480440812f710009ec80120800905ae8578804c02dbd0005a08038ff0018e4802c080013902441c800a4d50b00036080006711331c80620800bc36f7e808048080ce990006d0802808001fd0167a08006293ae4002a02cc40003c22a718010e0800359583dc48018080254f020d8481aa0802a650007f8804e080074f13e30c800608025e10235808012201ef400260978b000120802e6f013bbc80be080098908c070800c2698c801340707f00186080036d42ef9c81ba08010bb005cd08152,
  0x8027370161f480541bc5f4000223bf600010080144d02aa80800c08143630004f8808a634944005a08010f100a32081341114e800cc080025101c72080160802351092ebc800802afd400ac081b1ff001494802c080742d006674800a809820002008000a7355a2080160ac148b00000c8006be6968001e2296a4008408006df900b6480360801ad501b04880960806ddb0008c4803c0801567000b4c80c80456440012080467b000fe0802808002d7009870803208087a900113c80160809bb70002408038460cd001d8080022d0725a081c2080359900719482ae08000950259c08168039d7000060954ea300002c8036098e58000a1c0b6c000c0800191043044804e61c050003201d93c0010080019901bbf48042080162502c268802a0801e890ff4bc8336080013d4f4b98801408f1400006080061f002774804808046330008cc801c047b44002604052000880800133080015b0513310008,
  0x800d21012afc80466bdd98003208098090003d480ea0800133014e00807608082930007a4805022bd7c0030080baaf00026c808a1b730000240800bdd0016d8804c2c9ca0003c080001f08004430f688900300800b9b03016881a408000e9044a0081560801169005ab480d4425dbc00580b796c01f80800bb70c636c8414042dd4003e0808a4f003278801e08008f510a234801e08006fb3ac370800c0a7a28001629f21400420800455034d2880080847dfd000448803408192110000f0800814b76000180f20f0002a080032b04fbd48072080013303a238802a080dfd50001048012080080f0020c0801808004fd0030d0801e9dc76c016e08046270007e8800a080ca7f0001448090495984003c08002bd02274c812201a36800de08003d762de24813e0806ef900fcb0805808007511681e0800c080077900538880b0315f58005e08000f108001cd06b13d001a0802027001148845653c9fc005a080c6850017088046,
  0x8011c30083cc800c32686c0028035c9400120801d7d0065b8802c0277300028080006108003fd05f521011407f1e8063008003d7c379c8820c105980001e0801ec500384480240800067029954800644e0d0000c471fe8002805a1380044080033d05e100801c08001a30963d8803e0393dc0018082090b000f1c80280208bc001a03ea58001206326c000c08006a3014f3c8052080015d080017f0193390020496f780012b4c6bc00b20850e130000f0803601b1740080080242909f244808808000d312921c803e3000e8003004e7e800040807781006510807e08015f7300c6c810808e821d00002481560827e410003a882c40805cf900057084040b3768003608005bfd3814c804e080152b01abc08006080553900313c806088f2140004024b4c0036080188f0c7e00803216ba54000a0800fb3020b68800c08012fd37b69080422e4a3c00020800185009c288012,
  0xa1d9c000080d31b00060193b70005e7c15a401640be811b0000048060be542406ca0800125080023b037ae900060ba63c002c0800935897dfc80160800a97005d48805c08004c7617c50801208007d3007ef48064befe24003ed3a558000608004cd411efc808808047cb000a2c801254a248002408008510026a0800c080022d00e448800e08053ef000b74801008002b32f100c80660835da30000c0805c085ac8001e084dd5900003480642cd8c4008c08025ab002d2c8030197644003ca47df400120280f00030091c041000010800a081fc4f00045c80480841b2100021c81026d7e08016282dd3c04160806803001af8822c080003d080012506d0e10116b833c400460801f7b009f48801408fb67d000040802e080f2930000fc80140834d6f00004c80042990940012080017500f2d0802a02ec7400742039bc00160800d3d045d088062040edc001e08001b7024a78802a,
  0x804e4f000ff0800808000b3089500804c09fc48002c05bfd0000608015c5001424802e0809e4700106880140801ec1046280801208046450003f4802e100000776dd008092080c1e100035c8004b663c404a60800f0d064f4880f4033f60001a080098903780480600238ac00160800089042a80803008008cb05da20800801cc30000c0949c5d000028800a084401d0001a480500a891c00120825200052b9e3bc00028c4b08001c080003d08000ad5184c1006201d7bc004208018eb00c24880a80b5dc8002a1905ec00060811645001658803c828250005208345a700006c807a08003a1120e68839c0802089155b008004030618004e0207240030953afc002a0827b2100007881043b5060005801ff50006e03d33c00220b7c30004e7c176c00480802b4f04afdc802608002f568d3c88094032fd0006808008dd003d608010062c4000c0,
  0x838c09000048803c0851319000030803e08c9fc0024089d5a10000648012084b35300003880640801169000e408122080be210039f4812406ce94000e01d968001e080645d0007dc80781e6b84011408006f1006694801c029274005c0804d050117ec803a08000353eece0805c1407080046080285d04b8ac811c052e34014a3a22f0034606e4e40026080160701b05880160801bc506e73c80740808ff90094048010035094001a0802add002710802a021b2c000abaf2b800080801307014938803659887c00240498f4009408019cf0cdc14801e434a00000203a55c003a080285b0041e8800608000c7034f2c803c0801a2300153c8072a8ac2005160803b5f000474802a0810327000c60806e081191b00034480ee0800407006888801208008596c363c801a080833f000a70800608013df001ff48022080076100f0c08008080006102557080302b34f0008e313c5c03d2,
  0x8027a70c81548072064ae8000808005c9019448803c0800f67003e5080100439b0003e0847d0d0000dc809a136ec0002c6c5828007ea0b01c040c0815161002f1c806e03dd38000c08029ed034fa0801608005bf74e32c802c02e1240040080586d012f5481f409771b700002c803c08018ad0221cc81202b6394006c0800b9b391204800437bd2c00840807b170049a480063ad38800360b484c003c5d03b400061eceb8003c082f15b0005a08062080357707903480b85f9d8401980803dab002904802c08006f7019ffc800a08000b5055b30800e084fd6300007c802abd01a001180800fef012cf08134a2e938032208399cb0005dc801e08003359af03880a4080a283000c4080042f2ab800ce035fbc003a08d532f000018802aa5cf9c00180801565030dbc8002080364f003020802a080a80b000214805208005770c952881080546a8000e03169c000a,
  0xa2a2c000203c9380034080bd8f00327081a60821ad50005d480783a705c0012041f90002408003f113e578802a0802c9300706c806c08085d5000ea4815a080178d003618801808181f700010880201c61780090075ab8004c3d1ee002b4058bc8038220a7740014080169f01732c8076af5c600024247068007408004cf07ee508016429f8400a2080096b056280801e080135d01b924803208004a3013be080180420b0002e05a9540060080099b6a81148008b844d400420811333000800814e076e24014c080142117294c8054090a6c00100279fc00c838444c00be082e723000078800e080080f00ae1c803c094cbb500001c806008002e30a3a0c82e60801afb1ddd38802008000ad025748806408021a113e510801e0834b19000804803008005270052ec800608069e3000288802c0800a8b10fd508034019f98006008002952314c8805a080a129002454803c,
  0xaae5a3000008807e5f7fdc000c4b0b2c003408189dd000234803e13d3c0006408008337384688006a1034c0026080253d00f3a0800401d988002008339850003b880060802e0101e80c804e03ab50001e3e7adc0052021390006808057a1006d00800aad73b403de027db0014a0959c402880817eff0000cc805a6171d8001a0bb9240034080457f005514805c08004a300d40c800c0989e4003c080095f0a68bc80042a066c000201ffb8006411b02000bc0800469126a588016b8ffec00440813f2b0005fc801e080085900be88800c06d7e000fc064088004e0805c1d00a604808408009f516a00c800c0800a67043e5c80c608165050004a082a0080025f0a5b2081ea080038f050a0c80300496d400a20298f80102315414015e0b435ef000008808a0800f0b002ef4800a380f4000e4080086946c398800c0800025080008b0634210012,
  0x8020ff0018988006096a8e700002c8012080014b061a1880280800bb7006648803008129e3003b88816842eb6804e008007c300277882720c3314002e08000fb0c65e8800c0a60800026080232f07696c803a056340002008003a1003e80800c0f9b08001e0803d1f00df94800c080161b001cc48064031584008c5fd4dc003c0810979000cf480421e1888000a12c9240002041ae000a6080b0e900582c80021800007b47030c0180803379002c2080040800445043b7880fc080017b2b1e20806656b764001408051e3005c0c803c0906ab900001c80820800115182550803e03779c043c080224f012dbc800c0800257037e2484c40800283053cb4801282a60800180800dff0026d880120809f950018c4800c0865e5b0000f4804e0347b000703e4510001208019fd182a54800e06cb50005e9980dc00320221300004080002b059e38c0020804681002084809408040430004a48122,
  0x80d567003570809814f06000240323a80010029cb8001e080aced0056c480780804819005fac814a20a04801bc028080049e043ddc00c034e4a400a225fc800068080089b528d10801608008271bd35c801408cd94f000014801e22bfa00030081d0f90004c0805408025310be088800a130c5c0098d59bbc00187ad4fc0048080021d106454801e10b05800180803cdf008308804202f0e40004080215900f5c4804a02dff800060812d0d0000bc8010676fec00fc0801a05002cac80600803109001bb4800e0807d1b0018c882be1a12e4044a606e480028080017b08006f700eb6900420809c230002c48024080ddbf0001ec80da080092b3de368801c08000bf075b7080301ed230009801e82000369af1cc001ca309ec003c059a6c0026070aa80012080394100091c800a08052930006c0801e080036d00426c80d2080202d0074a0808c,
  0x80570700114c8026080002f080016104f101003c080266f001568840e9baecc03f6080119b0753808010080363706fd20801a08adff5000034800a30ad88006208c6e4001cb87ff400bc0837f6700004c802e0803ee700127880180805f110132a880782dee08000e080c8a100190c80105d78e400540801f510a2edc808008030fb0011bc809408018c119bc24800e2fdd00003c08005bf0087b880160804f870038dc807e08001d3333060807a76ec9400240806b8700cfec807008662ff0001a480260800191011d5881ba0819a270000b48018080153d03f24c801404439c002209c77f70000188074053e000364081f66d000af8806601da6c015c0804c7f00041481fa0800b2d01c7c080841cb12800f40dcd1000180800bcf002ca0800e1028e4001c2e74e400a4082425f0003c48022441840002008001332bfe80805208024cb000a44803e08019fd010960806c029c78000c080cae50021d08010,
  0x800e21001298800408ab8db00006080420805f5d007b0c80300fb304000e08016db0016a0801c0803383058ae880905357e800240801b41017e808084090f1800140812d730000d0803401dc88003c563c10001e08044ab00c7bc805a08080a500cd808014ad8b98009602adc400282decac001408092e70019548040083a24d0001ec80680800a990065bc800c080332b00086c802e08496d50000f08044366068002808000e9124cf88006097229b0000248026080e3d10002c080ac080094900532881080cfe2802f408c763300003080fe08007790241c4824a1b2760013e080add100024c80a87869b400120800de71eb610803665ec8c002004b18400300800257036adc800c080a021001e94803c065e04000a08016150624c08032088aa3f0000a4803610a2d000169aa40c00620800aa9027080802412890800220a6f3b900000c800e11b628002a08000c708000e506be25001c,
  0x8003a11d76bc803c08004c72ed61480789a50ec005230a530001a085c05f00016c8066040790006c02d0580060081f1ff0003c8801e03b26c004c044b7400320802ee700bc20804686adbc007206b250001a705bfc000c0a36e4006432c0c400bc4a24b400be080031d00bb0881a60cd0131000004856e080179500b4c0813e0802c0f00288c800c080004706477c800203e18800180ef578002408096a10037d0800605c314000c0810c0300046c803008001b10592f48016080065302e80080660800751611874800e2b4c4800420817cad0002d4803a08000b31ce420807e0aa5b8700000c8014039514011408afec007c082d5f90002ac801a7541480004080476f01a6a0800e08c2c2f00001c801e080061f009988801ccc91b00012080119b0336fc803c08000f102979c80565fc81801aa08004cf00d99486c008f0a6d0000448040080b61b009d148026,
  0x4bfcd8002c08000ef08000f1010ff10048087680001c080015b039df8817008006a15bf748834603ac74000e08666fb000040809604b73c017406998c00a001eda400bc5dad840034080001d68be0c8026083a7650004c0801c0800185009fd8805408000490e9820801472597800e20808d410069b480020949c29000010802e0801499001a1c801408014d500180480241565cc003c080384b001f64804215bc38000a07317c0086080022300aad88028080baa10025c880320801cf900cc1480040288540084080955f0015cc800e05d6e800100800107028a2881200800f4f003798821608793c05dc0800599043a04801a08a33c9000070805202fd3c002a08006792107388030dbb4d8005c0648a000660800241080047f011b6d00248a3f2c003c0800d0f407fcc800a080011bb6d7808018079e9000360800b470045cc802c0f26a4005a080a855002668801e087c49f0000c48030,
  0x800301015cd880480803df300dae8800c082e873000210800808123d90019a08048080b66f000e9080640800e09453768808a0802dc701917c8318084888900045c81dc1537fc048a0802f81012e58800c0ecb20002408210670003d880060800a852a879c801415e33c003008062a50007ac801e07d9680034cb1960000e080017f080025f04fa55003408025ab055a648080081b98f00091c804808000c50b0f2c800a080132d009768800e0800bfb01e63480240818a5d0000dc803087532c002e051be8002608001190ab434803a080013d02afa8806e08464770003ac830c0ce82401e4080092b04d2bc803803370c003a3a1aa80042081c11d00048c802c049b2c0034092c3cd00003c809606a158000c2cd9f000a20a6074006866b71c01ce08024cd0805c0817208021a10e18ac80260803eff04b79080ac0836323000078800e054424001e0805147002720806408000670f07988012066a2c0006,
  0x1dd92c004e08000670800089074a990028588c180006080d83700033c800608001b108003ad03d3b1002608b1d3d00004c8016027948001e12375c000e08016ed001580802e0805ea5002b5c800e035a38004008008330773b8802c0801c4b0e3050801206be0400d608025730289e080061b2c7c0012080035f0060f08006080020b8dbf4c804a594a30006a0a4b74000e01d6e0001e080024b06922c80900e571400ba08019330365f08042080283d0029fc83120803fdd02b2c8860608013d9000bbc802801ffbc002a120f18008c0852e000060800f2902911c804608009350081d8805c080079d00d730803a0801e2501d574800c08004c10b550c802603afe8001808003c707fda88018082dbed000b48804029c2f80006097633b000024805a0800b57a0a658802a2449ec003608ff6a300001880240812649003750805a0801ba7005ba480660800cf10042f08066081babd000d8c80260698f80010,
  0x802b7b0329e4802e08008e90048308066084160500006c821024a374006e08000bfbb68b88004076ce000080804aed03b7b0803c08001eb0981288028080103d037ff880069b8d34001a57de58006a081b4e700029480cc26ed340038081a8b70006f48172080085f776028804e0800cfb014d54802c19c70c024608ef35f00003880100809725001c98806c08007cd0244b080367cc074002404fbcc003e0801b3704f6a0802a0824ba7000bd482fa082630300104881e4b09d9001ee0308e40012081b569000370801c246a38001e33b0ac0020ab1db40022025398000ec6eda4001608004c100b3108018075ea0004a0847bab0000f480163ca3200036103cd40056154f7800340a2ea000069b2dac001a0b2ae0005e0801885015594820c0800167015fd481eaae3b88003c080067f0131408236144bbc045a08134510001208026,
  0x5b120000d2080074b005e1c809c08000fb08005cb0130fd01f008000df014664823008008dd02e6cc801c440874001408009050022648042048a00008e080cee3001dc4800e08003fd12e67880880808c6f0018d88078082b94500025880c81956b80064080010f030570802008001df017d70801008d771d0000308042080179f001ddc80300239640186405ea000922a86b401c80fa22c000a104d18007e080009708000df0556a5003e1e8ae000f608061e1009d648232084b5090002d081a608030d10032bc80605eb7b4009c080041b01afe4807c19ffbc00200cdc6c004008000670c71c4801e0802db3006d08804e080139f002ab4800208012bf0ef1688022025a64003e08003a100d1388046248f4c005405100c003c0800da30200dc807e08002597b6e70808416a53801ce08014710a5d2c810a0800cf114b92880cc080001d0fa400803c292c88018a08024cd002b8c804ad80260002a,
  0x800b99ab790c80d00800e7107cd9480f80800107080065301c94d001808004c10252148012045a88009a080036d3c273c80540a3cbc00c23429f80028039678000609438c300000c803808001b709aff480a608068030013b080a4080079d0082e881445c99c000040800aed009078801e0800427080085f003fb5000c2eae5c037e6cc558027208020a110837c806a080095908c730803208007cf00512c80c60800e95189dc0801e08011ef01e944803c08025d900076480162dae60001819df100042080a9a300a3d4804a080078dc0e918801c02b9e000a2080142f0e6bec804208008c3035ef880c2080da1d000274805a1b52a0001808025f9000770805e0803b39000dbc806664a3b8001823062800f2061c9c0012080d8f500035080dc080dfd500574880180801357006a38801249a46c0002080031d3485e0803c0a5fc4300000880280800b510028988030080004f08008050382990020126a48003a08001cd07c2548002,
  0xf8e240028080010709f7d4800601b558005008004c1113a2880280811eab00034880ae2ce77c001a993bf80022694ddc0008022f7c000a080e55700015080560807c7300452c809c081cf5b0003bc820e0bb53001c40804c8d029168828c080033b08004270051f100e0078070000a080c3a70082bc805407e36c0024034ee4000699420000244a6118007a089df401c20857f6100004081180a3950002a08095750002dc808608007d3051af0800a03e75400ce080024b054400801208086870011cc801cad1ccc0032b1cec0005a0263a4001654b76000ce08080db000cf480061d49b8004c038d600026301bf4013004e84c004e3704880008083883900017880be080009718957c80ba0199c801460800191034abc839a03d488001a080a1410001948048d9c8bc00be0852f3100007880860360640030,
  0x802d49017824801e080b3870006e8800c0804807003bf080dc6ee8480042275a24009008005ad059ff4804a080fd55000380809c0803ffd007d98826a22fce402e2080009d396e308054080046360c538800a08012cd017d24803c243fb40042080a0f300052880180822319000828800608000f10348b4800e08028610431e0801c0c688800300361c8040440bd00009c06ce38007e080127d00233c803a08030d700d93880060800355066a8c801208055510003d8800224c3ac00040839a4f0004a4800e080047fdb1600801c100001f0d9a58804e08051d300489c80065df3600062085db210000ac801608037a3005c70805a08009e302a2ac8060080247d09fa7480bc0807ea7007a7480dc0801a7d0084b482f00800125080026b013d45001603438000240800d0f020088800e06470c00841c84c4002408044fb001cfc803c080018500f17c804008003472ed994808a08002a518a8c081345c7038008e082012b00093c81c4,
  0x8034f1017750801608562630002f480ce01bf28002229268c001abb0790004233797c000a0a7d1800081cade8006c0802b97039df080ea32c3e40090081c54900061c830c93cf5c00400b04e402d8080062b25b4e4805e08001f308003b300c409002603237400845a9554004c01fd4c0048145d4c00600802ea3001ecc803609f27000020bb39c000608000130e074080460803127003ad4801208000b5168db0809c308e68004408005e707b5908046080312100fc54804201e240004804e75000020800455ab323c802e0876927000090804805eec00078120570001e1d3a6c00c61bc4f800ec142ab0001c0800595b08548804499a9d00030217c9000340a3cc8000e02fad4001008000a302cb14806c100003b042a148126313c9801e80800dcd16a73880e8589ae8001221e3640020,
  0x80022d033440806a08000b5031a94805608002b30143c080a00800061080006d0f1e0101022aaaac011c080059f036f5c8024c7795c00160800115212eb08054859cc80054c31800008c0870b8b0000e881b00801df90462f880586e5e78013a0205fc01d40687a400a00324240176080a693004c30802e08000170f7fbc80540ad8bc0012964c980062080051bb14acc807208000df0658c08028043830006c080001f08000e309caf900660804b5900efdc80380913ac00122e9f5800160801e0b00b70c80121164d8001e081702d000234808608025e1049f60820e080021d016e0c85060acad800180801f7b162f688066080132d2271bc819c01ac6400300800283068cf4802020328400423972a0001002a6000038083e6a1000370801604e15c001e01d928004852f5d8001a020c7400040807d1d000dec801a0e0f38002a083554f0000a48012,
  0x80153d066b6c8030080040901ff0480764e808800b00b1b59300000881c208c9e1b00007c82a6c0470801c06cc2580036102ef4000e564d30003c080d9450008d880423c88ac002808003b95e20848056088c2d9000028800a899ff4006e0aad9800be08009a3004e0c800208005110421b8820461d9000040086600100018080a2539ed400429d4bf801380815e1b0012a88078080004f08002ab0e18b9003899cb48000c08157d3002d50801c080220f002ce880060800649048edc800ea91590004801f360014e08016f9002b2c80e00800de500109c820e090fb41000018801a3285ac003a08005772328c080320dec7c002828de2c006e080b91d00a3108048263360005a04cc84007608003590dd10080420811f330000e4801208eb2d30000188020051c38005e0801d7d00741c803604161000600852399000090804808000c7024ea0803e0a70fc0132,
  0x656bb0008c0833f801c609d6cb300000c80fc09ee44001e080387d012d6880d498ee10001608001d3009744801a080fdf300055080a83cbe40002a2ae3ec001e16ab70003c1f9f2801da080867d0043cc82ce5cb5780014c8c840002e7cdc64000c1c794c0030ac9e5400920b5cd8000607621400e8080129700a614832608020e703fc2080180922300016080174100561c8042080051b007bc0801208017a50012248138080035f0156e4806808009d9001d5c804c2f58b40002080015108001670d2c41003c080467f002ba880f60af5a402da0831ac50001f881622dbf3400840812487001f5c8030bc3f9400080800cbb012bec803a08113510018a88020080194506c68880820800329196dc48098d6c78c01900800db702c334801279af40009808008e101bb308030080025707f67080541000083062df8802246c2b4002c080834d001a5c803c,
  0x83d52900060c809608026690c577880602c14c801440801d410201f0858408022210015c880100803ad5001248804408092d5000260805a08014b70018f4801832d9ac004c08d54c000608a5bf50000188054080033b11aa50805602565400880364d400201101ec004e708ed8001c080028700a020804208003fd00612c8078080215b008b44800808016af0014fc80660800b5d055bb080606d5970010203c65c0028080af9f002f34805408021730074648062080a2f7000190800a05af3c00e431fe6c00f02bd4cc003818ace40178080469d003c3c811a62040001dc080c4f10016d88018080023b022688804e052c240022080035b1b6618803808745df00002880481e87f8008a0878b2d0000dc803c08069b5000cbc801c080c9df000ffc803e08006a33e00f8802a5b7fb4001608061e1009be8804208013490198fc802c080089f205c7c80760b673000960206f4020a,
  0x6f3ff8005a088cbed00002c800a0800fd917c4f0805c01df680022107904000c0620ac001e080061700cc60801208227050009e480aa080892d0011788048080116f1e593880040806053002cd0801e01b69c001a080fc9b0029e0802296081c006e0823a2b000c4080880802acd00195081e2080462500359c8064041c34005a0802be7004710802a05ddec00aed31c40004a2411bc00887e2a9c00ea081741900055880320df6640274033c0c029c06df8401000801b650d57a4801e939858002602f8fc000a08c6dc9000018802008078e5000328804008032f3090228805008208250000b8802a09d5351000014804e08006230127188052080266f00c3b481560800d3f4492f880320f7dfc001e09cd48000c03497000281bc780001408031430004e88004080032b1a5c50810e0800c91003fb4801e0244f8006e0800db70047fc80423fdeb8012a,
  0x80136d00d854828222cf50016a08003710367648148044784008c125b6400300805a13029c5c8294080f42b00215c807008008ef002e448006080013d129d208014080de9700012880101b1d28004a080085f932404801008004d503293480301020e400080800577002864801c029124000ebbd5600070080006b080049d0252010026a4a63400100803fd3008c7c82f40800853d400f48116632780003c24daf800240826ddf0001c08286080e6cb0001bc805445f53400500800ae7038fd4803c05680c00280800557004b2481a060196c0006080199708d568809a08000650265a480540804be90009b4802461212c001e1f8198001a0e5e3400ee0813d930005b8803c080015b11f5b0801a0812f790012a481b6080214f0643f080781ab6600058080003d08001510f9c910048080002f080028106f2a1004e08003a1309684800233eb00005803093000800802b7b0096b0847a0458fc01f2,
  0x80099b154adc80fe08003970de2c0800a0807807000d14804408178d5001cc48030080085336b12c80960803071012b38814204a5a4003808066d1006ba4801601ace80018032aa8007408005091216a08040081329700102080440802e2d000878804e0800a5706124c8040da4e340072a859b8005008fa9d900005881440821f650005908060619b10002a044444004608003c7004dd0807208062ad023afc802c14b724000a8dd2c001b00804db300f96080eab572a4021c08071ef000c9c83623fcb9000580800757002d60806e05784400480e3e7c0022070110001a080cb170067fc8034080f55100609c802a080399b03954080b020d4600018080016708004a301a4b1004008006f10387f080680805c0f001a20800617e664000a02e740000c080052f307578800808004690594b880540801e2b0013d08078080b6e300998080060808b570014d4800a0800097080067f01a161002c08001f37598f8803a,
  0x80286100154c801c4824fc000e080012508001cf054ae90148026718003c3ff3f00012085230900003c805403513c002c798f2c00ca087055f000078824e08050d500157c80a0085659700003c808641795001304606b0009001d070005c080356f01fd7880dc04674000860391dc00462f4a0800540800859c0f9008200196f0000302b13200010080011b016c8080b6084ba15000064801c095be6f00000c805c080098f0196548018080010f0800305015d6d000a0800cb31145a080260817deb00011c8028080277f060c6c80742cad7c00a66c34b0018c08000536e890880660806a4b000a5c818c08067e5001b3c80c20a4590001202b0fc00a80d1da4003c080017b0132bc805208000979768008174b622780006855114010a0800107051d18803a09140402d2367e2000361dd37c00060805c1d000748803a1e6894010a0806a3701baa08052,
  0xe6c0c000a080006715ed90802a08000e9080021d0c042d0002081205f000e4880245e2cd000ca9468e401ca0800c91019238861808001e7214bf88160100003b45e95880300800925001db88032081a6ff00029c802421c74c0012185d98000a0804f91003c0c807a0800119080037304dae1003c08104a1000b98805808000e30f3a6880300803c01005118800e08028d9000d9c8006083187d00005080180572800004080062b04ab38803c758100003c08001c1229ba8803c08002f5004d70802c0acb380070d843c8015c0801ddb0031e0807e08008236579fc8092933e0001e40800d8770279881be14bd84004c081a47f00012c8068080650b0017548040389964007a080018d080028104d621008a0322cc007e7239b0006408003cb00c978801808005ad00f468801e08051a7000a5c80060800481122fd0806808022670010c08084080032900c41881a40c085000040813dc500292880447773a00034080040f0063188026,
  0x74a740002a082766b000d84802806bae400aa08649570000c88036058e74004c01bbac004a06a5b0003c08000ef05baf8800a088dfaf000024807e080013d08003b302f05900da29b664002e090198009608402970000fc800e08000ad08001d317f47101140801a69001348801ca97f10006608055b700135c80620801a3f049720803008006fd07670080a2100008b0ab154801008b0f290000848024095bfd700000c80060800067c07d58804808001750456d8800c08005812c5b6080aa085b9810002248010080085900e6648068081467b0007ac86160802add021810805608036ad0030f480100801ad50056ac80360800fd300f1f880720800b5105277c829c0f12d400120816bf10001a88052083ba9d00003c800808022bd07c33480284a060400249b57ac0014083cf07000074801c0696840012080038b0044e880208afd280094080007f080022303f481002c15eab8003008011a1303fc88016082520d00024c80c20801d09015598805a,
  0x2947c000a0f2928005c0800df30ea290800c080327b0012f880060ac15400100807f8d00048c80d8080061f1a0e1480c6080316106c7b0807403bcd8011208008ad008b5c8006b1d45800742155700070080136d2fe1708030080cd81000ff0801801f6e0000e0816097000a94805408012af066c44800c26912c00a8073f5401020800209008b1082340a20517000008804008126a7002748801802f9e800c0080224f028ab8804a01adbc00100a842c002c068f44004008002097c647c80de08003592cf8b08008292d00000c50cc78006a0800313080034700bd2500200805347000efc802808000e9036804826c08652f900004c842408001a300999c800c08001b71a8b6c80061a1e40001808016130bded0801e08068630005948062080491f02cc30802a04794400600807b3b00e61480280ed77400540800443888804805a08089cf00057080da08034bb00ca9c80464d84d00128,
  0x9ef260001c080be7f00016880080801cf9002a98805e01de14001a080007104b83880100828d8001208026590017c480260bf798006c08005f331eb808082084342f0000548096055fb0000201a91400e808019510042e4811025d13400c6080041b108fd0803a2bccbc000808017d5005b9c8016080010d0f10e08002080cbd7000b9c801c0801aa7178194803cab18b405f037231402467c9a0000160ba474003c0804d270251dc801e08002ef00d860802c0800089063d8880040802ea501704080601000011b01c00804a0811f7d0003148034ad3d6c001e3afd88001841b848003c080002b0b166080020800281028b7c800408012973e651480140eec54009608003cb050a40801008002333616e0802a02a834000c08372dd000114800634a9b8009608022910077c481700808a4f00090484600809c9d000b64802c2fa844002875a01400840bbd040068,
  0x8058c7006a18803a080824500090c800c080051701a25c8036bb4f7000444c98b8002a4e638c007603745800d232b95c008008018e51166ec801802af34001208014e704381080064bcaf400103a4ab4015c12ec94007a05a2c800421672540082080017fbaeeb080eac9b1b400fe080c3c700238080a20800f4d143c1480b808001eb08001fd021b1d0260040e7c013c1e960c00c80805d4f010814804608013d5001038807e06533400862e4a10002e036b4c0128d40d14001808059db000a9c80063e0698000aa35444003282b8b0005a08275630000dc800aa97658002c0801f9d01451080760800b7b00b28c827c08155b90002ac80fe081731b000d9080100c4d700018080631700c54080308b056000d4080577d01ea18802827c7c80116081717700010482d4085ce1f0000e4826698ef58002e080007f07f9ec8026,
  0x4e42c001e685aa0009c9b38680086b4eb840006080062f009a1080720803941000be4800a08203090000a88014080078db293d081f207fe1400d032616c00440803ffd01706c802e9712c80060b4c82800300806d4f0053b8801a0820a2900013c802408004a3021d04807008010f140a01c80f0c78e3400300839dc029c080763f00c95c81ce1e6c9800b203d344013a08004c102e060806a08003a901214480060853777000180802c08346870000b8802a08026ad00152c8040034e9c003208447f10004f0803c080024b029b88802e080933d000b7c807a080065b03ab0880420c174400160f3048001e01f374020a5ad428013408002f9045c4080ae0808ecf001a9c809a0805399013cb0800c0803103007c38806605f0340026080015d08001bb03d9010280080007108000c1b784010270083e6bf0002a0815c08019ab09a908803e080221b0017a4803008023f9000c6480060806ff5005680800c,
  0x8006b9012d008010080f4bd001b60800c080083faab6f880200e20480076080df3d00030c803008008f5029e2c8074080094900259c81660ecf28002a080035b5da47c8012080f4a30014d08008080071f003700803a08027af00063c805008004cf006b0c80be05e23000f60801237009fb48074081ad490017fc812a086da530001988114080ba530011a0802c0802467030448801e081bf2f000e84805a08036cd01f0a880ba08021c104079c80e2080093571bce080a2095a0c007808003372ffb44820608000e513cae081380a04900066938ddc01484b2e8c005a08003e50074a08038abd67000780802b6f0006808022080444b0009b4801e0afe00000c080038f060c7880d20801381161db4801a08001f3094070808204151400180803b890136ec8008081066d00031c807807a324010003264c024ecf6140001808005ab032650800a0801639003b34801e01bcc00030705c60030e0800985003e2c8034,
  0x801cf3000b2080822e33ec002c1b624400dc08004271cbd7480300801e2f07b174801408028750014b48022082b2d1000240801230bdcc0200080576d00075480a008002570570b4815e080501d01732081e402b5a8007201e9cc005008018c1000fd4801c08014210955ec805a08008e90b6058801e08085fd000f3c805408083ed00a134804202a300011a01da84017a0d59a8000e25fce400460800b112b56f08044159d8800120804c8d0032b4803608003a1487688808a080017b00b404805208001e70d0860801a1401f400d0085d59b0001bc801e05f2b0003e08191890012d4807001b78c0050080568d00b5ac807e7f6148008e080049d0265d48230149c2c000a08017c9001428804a080021d47528c805e08009fd004f9880320803d1f020bb48024080055160b32c807e181af0000a080425b00e6dc8008396334011e080042d9a755080140800617005158833c0735100168,
  0x70af400547c683c00b00800ffb0085548010022bb403e60800083080018504bec1009092d7a0024608025270517c480300d49b400640803401001a64805608648b90001c08004098b08004808af36f000018809608000ef0800119038ba500600802b970049d4801e08008c3033180800207526c002808000e90213b4804e6038d000080801b8309b68080160807603001e3c804808419e90000fc808c0801da700a5ec804208006a11fdc78800a08014bd08135480380800aa9054b2c802808082b5000cfc80ce080085306d94882dc08010e709d40081de080189b01485c80680806b11017144801c0800ab504260c801a3ff4e80084024e000016081a8c0062774890003c080015d016e68801c0335a0000c72dd2800682e3f7801da0cd864b000004801608000a301e168803c080001d490f20805017cc8000460801369007fbc8012080ac45000930801e080184d00258c801808012cd000d8c807416e99402ee,
  0x6699005720517f4003015617c00160520e0002c236468003615bdac0006115b5000160800527175aac8008085782f000044803c6072ac00061997f000780801837254de08004080043f0040f8804a1d55f4000a081db000300800137029e5080200802bf90010d080ca0ba81c01da29a3780038080545f01df48807202797c002807f7f400ea9c6450002a0808249006114804a0c11680022513834003e08009e3031228803a8792c40260aaede40096022c18010808001f702580882440802e5700135080da096762100001c80060801a9307d930800a11d0cc001e08000e3b2f560802c2be268001c08f9d001b8080019100a5a0805a5936d40022080092500817880e40800095023ee0803c181338003e02949400580a545c001e0bd7800002080223903cecc804e87dbe00016,
  0x20272403f60800b030036d080160802ccb00219c801203dce0007e08023f30032c4801817e97400080830bb10002e4802208046d50004e0802c0802065019478800c37fc30004e0f69d4003c080009d080019905f54d000a08f19cf0000488024080122300bd00800608006d328125c80442ce9ac002226de580074083fea70001c0802e080481303dc7480440814e2d000b3c80a80801f970012ac80b808000e302652c828e0801fd300b280813a1532e400be080b9f90074d0808a08022f70f756c806808019fd0d74ac806c0801615000f3482100811fa500085c800a080d141001c2080980596b001060800f47529764804aa97f50000a0213e40048024e6400b440d2ec000c196b9c00380800a9f0c0a0c80222535d8002a321dbc001a080029508002ab03c19100cc080092301fe88815a08006f74f22ac81da29c370003627e76c003808007b5262a548090080033706a45c804c08169030014948006,
  0x9c7dd30000148064080059f9cdd94819a080143b0019a08022080038b9e685c81f8167cdc00ba0edd980012083470500084c804e1d5a88012e08027c50302e4802408059f30022ac801ecdeb48000cc2c18000c649f2d40016023208000231405400280358d401521c1fb003ca100004f098634804808008a50029dc802608002d76d6d20808a1b2084000c08006c530091c800408009a303bb2c805a080397d00a308804a080051b03cbd480424de82000460805413001104810808b9c0f000084837403998c0016080094313db50800e08047b100067480480b354c0004080230900072c8008692d2c00100814731000714800e080135d0239f0806a0801a230009fc805608006df0b6ff080580815b0b00138080080800097065b30802208001df1a52e480388d5734005208527e30000a8809c080042d7641608032080025900b7ec801608004090200d0800803cbc000a005b5000032,
  0x6d36780030080070900705880120800d8100258480045ee90c00420800b11007578801409a21ff000020801608005b31403ac800c3f167400020457e8001c094ce0002008001751f6460806c0a547800122061c400300800355009ea4808408009ef068ca4800a0802273002148801408000a73df04080480870a150000d0801c0800fef03dab8804a1634cc00ee08107a500286884d0080118303c2188256650ae4009808002c59b3aec800a6bde580080080044300e78880605f32b8006407bab00060080adf5001e30800642fb1c00140800cb97eae14801c09506ef00000c80020808a190071c080840804e3500b1e880580800269a4e098803c080406d004830802a03060c00260c67f0001e07600c001208006831b3f70800a08000d30526ec80240801c4f003ce4802617bac800123edcbc011208014450031e0829c082d5d5000418803034cb28005208011f5014a6c8044,
  0x23a50001e1c375c0016093cefd000018804423014002765286f4001610b798000608001f305565c807e0368a000140800da30b25c88018780c98005a093b740040080075701f32c849a08018c1001ea0817a08011a100171480222beca800242893200050305140001008009d9018de08030086209f000240800c0811bf10009788086029d1c002e08006851b6b40801408015bb0368c8804c17a480003c080b66f009498802c1a48f0004c0722b80072080059508dec48030080288103d32c80b00805e490003f4807008001cd0488dc8008083219100068c802812641400fe060728000c0805227024f208042080136d00529480224303f8000809027970000388012080004708587c80d2080b599002080808e0b83a4038a02b17001c80829a2b000840835adbb4e4005041eaa4005a0801f6700893880706eeea8001a29557c0066,
  0x801025007f5c81b019e20402c4071f1c000208d081f0000508036027d34007e03617800540803637015ac080460800527005ebc8050080009503ee0c803602b49800640810ff7000720800e081231f00380c80c0044a440012c92e60005a0802f5103dccc804c08b044003608002dd0081a88002080fe8f000e44807e60d1c80034046e000012080763d00a104815e08051f500406080dc0cb3b800f20800259037ae48142080006551ab00803208058270002a4834245c5c800060803b11027a94802808009490049748086080091d1fa5708034287d78002a035dfc001e04a7a8001e2aa80c008a0a46280054d48bc000080801471002d70802a3051dc0064080bc45001ac4803008018f507af7c81041b3134006058ede400705f373c0252080310900b178806e15b114001008001bb01e1a4802c08372d700031c809a54d1a00098,
  0x703b4401fe0e5e0800f401c2c000180800af1009990800c426408007e139d7c00080800cc70024ac8028028a7c001e08007612983e0800c080098577a768801e029a5400663588c00014063de8002e950e4400c208000b308000d31d12c9001e12f2d401900807217007dac81f40f8344003408021a100c1148044080285b00765480840db0140058080016f08003c701d58d00200a1adc0046080059338c8808008056e70001608035710037ec80a8080009d08002bd019bfd04a40800d8b001c5c800808036f702659c80103b65a4002602ad300016022674002c0801d9f06797c800603dee0001e08b15d700001c8006293678006c48bc80000a083721100009c802408066b50010d48008079ba4008a080041b00410080660806d99011174808a08008695819208058080b3e3009f3081327dc1b401c80800685004524802016db3c00ba08009250076b88046,
  0x800d85004b84818208025430006e880f408005b3044d60802403e358000e0b38dc005a0f7bb800160806dc300864c80a4080183b0023848090080088300fa7c81c21148f000781424800016080019903e72480721a7a50006c07216800320813607003fec803c08d1b5100003481de080006b15f90082000802581032900801c080044900f348806e02321c003412bcdc00d8098b057000024807a0801bd70d93a081c008a420001a0ab3bc0046080c0f10007e0806008011f50230a080663c5f1c00024782700006083563500049c801c08003710105fc805a080427303f43880180e1588004e08001330aab2c80206bba440070d22f0401460803f3b00046080c6051e5400be08002a5037968803c028860001a1c417c003a9c22380066081cb8b000144801a356b78003a0803b5900597c807a08000c5097e508108080274d07b100812c0808cdd006f2881c2,
  0x802a130145d4807a080069d002db08094103c9800480845dd3000288804208008270169a4802a080007f7bbdc0801208b2fb70000b481c4086d3c30001648076525198006e0434cc003c94c7bc00d213d5d00040dae77000140d538801b408000bf1a4960830c082688d000438804e080013700d88480e60767600018080db67002630801608005ad02403c80a80648540008328ffc000a080010f0149108014b50ec8004e08039af023aec8130080019908004a30194f500445b893400e8080026902fa548002081b451000310802202514c00060800301045f0080080b8910006a080927100044480fe08007f787bc60806c0800199043b988084ac024000600800493043180800401e978018e080116f049bec85640804c93030034804008011630723fc80ba080cbdd0001e0800c033078000c08020ab008730803008001df03aef0801205715c0002038db80012048ea4001c,
  0x802861009a6480d275a1e000c408007452146f88014025190001cda2d58001a08002410788b4802a7fa8f0003c08009e3d44d888226080043f0446c4805aa9bbb8001208083cb0014ac802a0800167025bc08014080169708720880580806c9700064884be9cf88400065851a00064080061f01a208809609e3ac001e02bd10000e0800f7f01f1d48204080090706292c804004754400300800fb503d11c809e08000290db8b080060802773005b4c804008001cd01341c8042046c20005a0f204c00a808003d1007eb4802a4b61c800241656c00018310530001808003a920c9a0801e0854c7900020480140564bc0010b1de0c001a08282430001b8801e19ec040396044bc00420102a0000300763a0006a26c40c005408070ed000234800c09a752900000c8074088e19500008c803410f1ac000660f7b0000203dbbc0034,
  0x80351d0134b48036658360004002322000087b40d0001e080128f0010048018834724007e2cf94800cc293d10037876ae6000640fbbc800ce0806c0500158c80460812f17000150806e0802077118eac8354081f66d00026c80580b9694000c080102102196c803208000c74bfdc0804008051f7000540800e080033d8d062c80526a42800044080346d005f6880be08013bb02f55c80060800be100e3708018062dc00006022c440056080be21000c0880f40496e000121eadf400020283d801900800679072738810808012230032b8819e08006f117ce2c80025216a8003008004cf0082e8819608075bb007b54800e0c33a0001c01c9f80126080422f0005ac82f4cb59bc00120f73b000680801645004000804e083af690002e4802a03cfb0004c08006a108008530031f90036581e4400e608004ff2cfbc080520807e41002d548008080215f0052fc8024,
  0x1b6f10033a040e9c002408023d50025bc80028f89d0003c080815f0005388012096f8890000148666b227280040456798004886b0380018030fa8002a34dba4002a0454e0002a19a40c000e21edd0003642a744001219e560001c0800977ccbbc8802c0800d1f001870802e08066eb00033c80243b3ed40024020364004450f15c004291af68000605ec0400280801367003d2c805cb32cf400c008ffd3300001c80a61532b802600800b57001c88801e0222ac005208019b1002b98805a04ee1c03de080800f001ab882520809e8700045c8044082ccb10004dc808808211090000e4803608000d3036300800808079cd00145080120246ec000408001912c03dc80082c2414000c080032900a7d480be650e20000c091e21f0000188036083cbad0000cc8038ba11ec0078816ee4000408000a322875c8074,
  0x6f41ac0012875d000012080025f3a1754802a08000fb0c0e888006080006511db948050080041b00ab44806a080131900e7d88164300d4000ae39e4bc0198c36a4c001c08000c53e3d848030b4e4b4001a029198001c080023310cbf08030080972b0039308012080175d008db48050081591300064c80a2080151f00746883f00800d870029d8827c0805a850032308012b6aa3c003408024cd019eb4806c08001b708001e70ae1a5002408003f5062064800e8e3da8001c94a07000900978900042082f5a50000b4804e654330000c08000b307d3e880a8080026900b4a8809001e288008a4ccee400b4a6c0d4001e080003508001372b17910026080922100d6ac803c080004908000bf052065002a08003a104a2b8801c0cf360001a05b10c0004083dc2b0000cc800c039bac000e0800b23002c3080880800223080051501a2210020080ac270019608010080016f29e440801a08066b900086c8004074f9400aa,
  0x8001990249c081a0042200012608009890e7a6c821410b114007e08945eb0000f0811644a01400be116538002c0818f610000d08246080b6db001a2480100804b1303645c8012028ec0002408000a7080011504117900127ced14001a08a3be50000208018122e30002408054e9001048804c0800e4b0fae90804e08b5c9f00009c804e18d3c8003e48e09c001234ece8019e080060d0039148088080036d0b598c81ee497c5001180563a0006cc95a7800060502ec000e0802fdb05dc208082081c9c70002ac801204f5d800ea06c84c00120285c0004818ac50003808003592a29c0806637bb54001208003c708003d10057d1003a08026ef0386f4819a0452d8049608016d3000ccc800204c8f80042081d31100139c80524e64b00002db28fc004c080102b01683c806e23e7680004081f46f0001b0806008000e508a930800e08078d300037c8028,
  0x53943801aa0800bb703910c848a36dd70000808000430800281056541008408257530000f88006084d78b0000ec804c08008a53fa83c8006080250702cbc8801e08279f5000ce480360812ec90008a08054126378000c080049d00c4e08012098964002c0804e3d0356b480a60805491005448801a29b424003a03ec70000608004450079d4803ed27af8001808036110027c880ae0800ae500149c80a6080c3bf000270837a0809e9500030482700b15ec004c080017b00c9e4805408390d90000e4804804f70400324df648002a023cec0052046590005a080ec6f00018c80081bda2c0172095e3800620800fad1bb3a48012080002f0be340802208003b9008bbc80140bd6f4003c4994ec0058080011b01343480206c5f440016080891b0051c08006177c6c00200800d557dca14801c08010af00819c805a0800065080014b033a6900302ecd88003820868800d06065e8012c,
  0x2c324001e028f70001e79971400240807ba10135a4807e08001b1080052700e69100900a3de5f00001080a208119a7001144824c080033b019db480040801b9d00087c800c08000df08001250b823d00740800823044e94800a080003508002510530e90020054e78000a08476b300005480e4080059300308480302bd5ec0048023dfc0062041c1800b40803d7901d32081ba080410b00ae24808c0800089048ecc80fa04a6a0023c08075b5001df8800608173a700225480405083d4023014557c00100fe8ec004aa86208000c080d37b001250801c8c37d8000604a94c0024043e24008a08044f9000f908060080268100abf0801e08101c9000eac801e0800089023fb88056080c4d3000274802808004194811dc800e0801609012a008024b662180040099e88000c08003d70c8be0808a08007578ae034804291837800b4321d20000e080078b56f8dc8042795280002808002b320c370817c,
  0x8aa10029a15c40400d0035b44002a194fb800428ce524000209ee4000460816ba100023480d2080264b000810801208010e7018f9c809e08528250000d08106082b1ad00056480cc6b336402c0138d9c004c0801d390010ec802409417df00003c800c080044902c2ec80120817ca10002d080140800599004538802a08086ef000964801c0320dc004a0807e0100045880100800125a7adc8800808276fb000328804c1037a001081b3150005608003cb0b2cf480d20809ebd001f00806c1ba3e8002a781c7c00d80805f470003348052156180011a08016190389ac8014080d5590002a480be1a42b802045ef560012e08042b500238480060822b47000548801e0800fbb1da3348004024f6c0030080107b03fbc4800268b9d0004c08016ed065238805631c0b400220801231000eb8800608009d94c0e2481dc080a3af0002448388080029306ae0c800612c168003e,
  0x828ed9000950806008047830011f0807e080208900132480700829d070000fc80803fa994025008005a700428480ce346648010e5cbc1c0022080121d000e2880740801cb7004c708028106d40001a0876f090000d48058080546b00a404802016bc9400220803eef000b888072080032b0082448006080b50f0009a8801a01d64400602d107c002a0800c7300446081fc08262510004388110cc5228002834a4d8006229f57c00040812d9d0000fc80ec01c69c0076055ab8000648165c0012065058001e0b037c00665dd71000060800cb306f1bc821208016070b89c080f4080018d08004e1009019000808001fd0dc77881c00614b8004a01be5c007608073df00022880260800469003f34801801bf7c003a08000c7080041b02f8990044080303b01ff9082160e40a4003017b34c012c08005770101fc8016080062300ef408012321b04004e08001c90807008008,
  0x8041bf01562080280814687001dd08008259cc00036080063da93c3c800a08044fb006e40801a08004a901e35c804e375e50018608c3b401560b35d800220817e970019a4803c4060ec003008001670f669c800c08223d90003cc805a145ef0003608013d50012b4806608007b503928880c608825400d80ac13f500000c801a0802c2300368880120801025002f5c81260807b7100c7488184080033d01db5080688e1ae000240800c6d06d9e880f0133558001c083819500018080a22fa594000e08005db7179e0802408001153f3c98805209138c003c080425500048c815e0800295080044500a4010382091501300003c82e2100001159155880361b1e0c000c0800679022f2c801204d310001a0800b4703bd4c801e112ea0006091396000240804729001d38801c080078b0025e080ce9f4dec0088080229d06570c81ac04696c000c09135810000148022b05f80005008001150122208018,
  0x2b374024603ba600014080178d0013888094279ff0000e0ce434002a0810c1f0004a0816609588c014a08000b308006f7013f81000c08012371b0a988072050f94003208000c108000fb022ea1002e081bc71000084803208003ad007ba0804e082c06b000464800c07148c0006080015b080085300cee1005e086bba90001748032029780001c0800955002ef881b81e11d800520800f6b0030cc8026b9c6f800de063b2c02e8080132d11ba8c81300822a5d00015c804e0800aa9bb45e08020,
]

theorem S0 : RSFrame.seg 52065403000000 52065403998106 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414504514514544540455504045150510505514415514545555415515545545555141155514545551554515155455114555545554505545455515555155155545115154545555515554555015554515155151554504545555550554555554115155545155445155554545545555154541555554555555455515514545554554154555515555554555555555555555555515555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555545515555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065402991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52065403000000 52065404000000 52065403998106 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414504514514544540455504045150510505514415514545555415515545545555141155514545551554515155455114555545554505545455515555155155545115154545555515554555015554515155151554504545555550554555554115155545155445155554545545555154541555554555555455515514545554554154555515555554555555555555555555515555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555545515555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065403 * 1000000 ≤ n → n < 52065404 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065403000000 52065402991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065403 <= b) (hhi : b < 52065404) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065403 52065404 RSData.cov b hb hlo hhi
