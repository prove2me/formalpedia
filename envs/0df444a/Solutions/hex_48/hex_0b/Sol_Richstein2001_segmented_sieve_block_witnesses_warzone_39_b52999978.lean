-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999978
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:00.525619+00:00
-- url     : https://prove2.me/submissions/84bb65d0-9d90-4c4d-8f81-60f93f672116

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999978. Every even n in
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
  0xbdb710001c080aef5000408807e15825c00065b0e90002c02fb5800161ddb3400540800b9b01c7f4807e0815f7f0002588020080445900206880e86447a80006080011b0122dc801e0bb350000e084a1c1000034801008008f500c0e4804408015b50268ac8048167d94001208d286f000058802e080434f00aa4c80c64ae050009605c16c003c0801181080604806e080214f00077083b48424e8035a080475100055c801e08001b103b22880d60800dfd009f6c80b006454c000a2e0278000eb79ca4001e0635c00078080138b003010802a08089b9001abc8046080b3ed00027080080230e0002a11b2a4001c0800d130f4794806601dd78001a277414002806faa4001e080015da0174880484b1bd8000603003c0048dbe214000c0833c1d00023480480800eef3714cc808a0803b2d0275a0805008001510800779010dc1008222ffa41562,
  0x80f5f90000fc806203abf801e608001cf0905d480ae080260b0b8ac08016087a7400380801a3f21dcac800a0ae8d000182ca660000e027bec000c23d3a4002a0764d800820c69cc00a2080036d0109b0801209c42ff00000c80620800257080045d007cd900c608303a30000ac804808014e30413848018080983b003a9c802803ec6400420c7c68005408059bd0021608024de21780158047f0801620800827003cac805208016e1009d80802a04a964003c3aae74002408d60b10000848084080013702349c813a9b6b10000a6cd74c000e0803e0500164080c00802add0053c0802808004cd04a3d081403b2e500064080009708004fd02f5f9013808a5b4b00001880143af8b00012080006508003cb03488d005e080c857001fb0801409c2d2b00000880b8080016708003f10176e9001479bf50015a50f4fc0554081e67100073480104e6e4c0014080293f06e2ac801808038cf013bd480f6,
  0x800335016bc080080628f00004144258001e0ed54c005005791c008408910d900012480f40994f2d00000c801e0650a0000e08001cf010604800608169b10030088070cb5ae8000c0800185009900802a081eab500054c804206d99800080814927000148803408001190773d0803208ae8db000064800a3ea738008c081b917000320805e4dfe7400620800a570daaa080120c4a5400be1aa90001380801981005f1085780804f09001c60801608005db005c64809c04fe0c00c86126dc00180e866c0058080f4af00033c80380261140048365a4c000a08006a35c8668800817ffd80096088f30300004c802e080183711eaa0801408cb70d0000888024080023b03bab0800a058c1400120800a631f840880320801fb5001d0c802a128540000a08001b1031524804a0c2528002408036e30005f0807c0802a9d038238812008fd169000018815201edac01e4,
  0x998b4000601b3e80024080016f89af70801008010f13acb9080360242c4002c080b5fd003a3c8006288e20006408043e70104e8801a042824001c78a32c000e04c3f000469a3164003802909c002a0804a2301f1808102080b867006efc82a4081d95300024c8018080dae700041480540a15ec00f603df50024808000b33195a08138082e127000790802408018eb003868801e0440d401800801367000ca480a6080055d01da60801408018fd08a0e880400801aab008ce8801811d6d80018080de5900010880080801541092e2880340865e000020806a7501441c8028086c76f000054803604386000383447d000062ca1b4000a08002f500a410808a7587240084862d4c000c3734f4001203ed78006c08024cb05fd608018200a900032a811bc01020807b3500656880280802d890007f8804a6b3f6c076601e018000c,
  0x800eed006bdc80200800e2f001cfc804824ad0c00483ec26400360805d1900d2f88024082c40500040080d28e1c84001008016391136048036167fd0003c0821a4b0000a8805a7b32940030096a72300000c8006085b867000198801808009ef52bdc8809c0800ceb1a5050817408004b1a63e48846408275710000e08010080042d0609008008c58bd00072089a5e900007c80520803341001128806c0896725000090801a08005cb0078d480880800097ddb80c806c080085d003c9c8024080006708000b506489d00fc1738ec003208010910a5b9080ac7ccf08007a08002590721ac8004a61f340056080298f00b03080060809e47000ba48004025eb400140800e5d000fac802808000c707be6480081592ec003c0800b29042494806a0800dd5001ff8807208032b7035e7480ba0803e630063f081440211f80204160200036215238c001002d0b40026080078d0b3710800c08004c7002fa8801c031980000e,
  0x4ea8c003608019db000fa88050080074f003938813c080abfb00072080ce7c3fc4056e364b1800f633363c001408002090998a48022036a500068080503502368080f6b5fa0c005a9311200010080025f0ff3c0803c080080550278880307605d80060086f5210000a8800e0818ebf000a9c800a0808ac100022880b6080010f03bca4801c0576b40020055c1c001c080d50b00063c8090083afbd000114809853f5e4001206594800120800ac100161c808e089482f0000d8803013e2280008399e4800820439ec001808002b32059ec800805d034005e0811861000198809c0800071028c80801408129430000c88070476838016e084add30001ec82a80802ce1000a248246080001f08000ef286f41009609310c5000014805815621c000e0927f6300003880580800fd900f7f880140806b000340800de7008b0880320c9ed4001c08009eb028e9c80020815aed000128806a,
  0x566e000300f8840000a08012791a0e148012040578001e24d5b4005c36ffec002808e840300003c8018088e29b0000fc8072080277f00a1d080a208015d702088c8018bfa774001a08099e50001b880300825345000808802e08476d1000054802c01d1ec00fc0806c590003ac80360800ddb060d30801893e7a0009c1576b8009c17cc30000408006bb006168805a097b86100000c801e01a7a8000e0c805400721102a800281d3bf80002020e6c00540802ab90089b480de1750c003ac08092b90009d88072458a9c010a080dbad001090806613385c001c0800469004524809008da44001208019ed1ed218813808054a900046880320712fc003608000fb010d688088080055d003eb880dace78e4000a1899f0000614244c000208003cb00a280801c097770700001880140800821ccb2a0807e0808ec700785c800416ce54003c,
  0x8001910259e8803a082089d00012c800c080644900fbdc80442ebf44005849f8e4006e0803fe9011f788010080d523000d68801e0a311e700000c8060033f54001e080004704c2c0805a08004d50a53fc801205a2b8001e080b9e700026480426f8b680018d1e1b8002c08008272d8420801e0fecbc000c6eb1b400e2d9a058005a080038b0c6e9480300810e65001fec804808000b51883648066080004708001a50e0d1904b002fb38002608bf8490000148012080046341f198803408001af1fcf2080d40801cb500171881d2231e0400de5ce338000e0800a3d003544805a3355880054080040f079d20803c29e378001008002510bd8b8807402ada0002a08103e1000394808a395968001c0801d53000fc08056080094d2ba8fc800a0800233447a80805a09c36c012808034bb001a548036061af000300250f0003a08002f50182f4805a0800c9100aed883ea01f92c028a,
  0x8016d307be10802606c63400663923c800ba041dd40072082a45d0002c0806c032be8007e0d1c840010d639d4006208371870003b88184073c8001561c0d1c00200a4b7c003c0ffebc0010322314002a080178d007c98802006a558007c047f1000ba3f4d7c018e0800e6b0144e0804e5527c403d602d828003c0800517012ae0803808016eb002bd0801e819d94007205ce300006080a32b000464801620ccb80030080010100e988800608004c70030cc8062265b98001208001fd007864806c064144009c3507bc01c0080091d06924c80800800329043a6c800aaae560003e0805c4b00154c806a08001d308001fd0080d1004821d680024208030cb0004f48072da3f3800280297d8000c0884353000030804408001750b4f98804208035d5006584815604f358020a031414009406534c0002,
  0x376260006e08001150540dc800a036b7000380800cb900af0080040c89e80042240fcc00ea9e5560000e0800af300db1c802e080011908ca4880a409c7a000cc04296801f2c32224000402892c001a10ec580046081f46f000b7c803c080815900021c812e022748030a7b6c54003031c53c00d40833ab7000604802815abe4003e0814413000ca0800618000132282bc8006080010d11cd888028135f4800a8080068501423880de981a2c00e0082a23f00095c80220726a8002a08000f101a1fc8044080899b00064c80120801e13000b188028080066500fac8807a4ea3ac00700800d1f00135c826a08001751f11908038082c891000100807cbfd52802601a583800ac0824c3d00105080bc08020b9000898801808029690cf128801e0800dd3004ab4802803dadc00380e232400040800b570d215c80420800139258b4080840e45b80084,
  0x1e6f4014408007cf179e2481c2204850002e021e94000c08092c50004bc800c0febbc005411fcdc003608522e5000150802a0800469d5ba84802c0806e29002a74800403a5b4004e08031210389a080aa08003df6ebff4800422d3f400785735f4000e08000bf080010d26e9a900040857829000030803001db50008616d114008808000b30149c482840885c7500001c837608005038b704080540801a7b005c28800e08f98c0064080011b010494800609453db000018801a7f2074001e27e09800ca0803373000e04802a5dcb70000e34964c0052080007f01eff08012080008b08000b3c0e5ed0014059384001e3782a8002208018c7008de48030145a6400140802b4b00062c803408118b5003eac8002792d70000addf73c00d208459a30000d880625d4ed400160c75780014322b80004e09eb5400d209e240004203c5cc002e,
  0x800133055be480d40249dc004804814c0046080d013002dc08026932bdc001c080fbc3004dc4801a08489bb0000e8803c0fdb7000281245c0004408038e300099880c408018490016b080d4080006d28fe88800a08006c51418c483ea0226e000f6070adc001a0800095029f0080820802c59012a448042024f1800967654bc0258021ffc0036673e90006203feb4002a0800c070061d880a60f00b400020c0808002a08044bd01456c801226fef0003c0801a030008d8802e52e384000e0428e0004601a99400142cd94c00422a411800246b0860001e0c4af9b000004809c03212c00360fb800001008017d5009060802008061b50003a0834802897000100288f00018055ec0000c08008290545e88062080051b13b86c80462dff180060025f68012e05648c01ae0f18600122,
  0xa0a80c001609fc427000018802632dbec0046189b10002608377a100009480480800b5700a6f48016084fd590000d8800208c2f40054080024b00d3dc800c67163c002839489c03ec080457700173c82682696ac002a14398800060800833008c04805608005d1011d408018080afab002d7080e822a4c0021e08051350007c4803c084fd400700801a11003aa4805408468b300009c801a0a30f0000a069da40036cd3530000e03ddd4000a0338a0001a08137a1001774816808002651582b4800a3dc9c801760802add01939c819008201550000fc8020325b5c00060800d2b013790803c08000c16de458801c0d2a80001e080751f000aa4804a275570006c08000bf08000ef04b8490078599ae8003c0e65f0005e0806cfd01b9248068084433900010c802808000df228e948018086907100011480560800b6501d3d8817e08009a3002634806e2b5b6000ee,
  0x804fa5012d90801e59769400300314cc005a08075eb0030a080de3d97bc003a084ff0007e070c14005a080032ba2a20080ec0800301c1a7c882ee08063430058ac85ee8fa3b0001008000ad0800269118ef100500800bfb01ae1080220807a9f002b8c800e0e9ab0000c5c37c80006b5edfc0034087880f00002480140ed46c001c08275d100056480120839b2d0000c080540816411000378800c080009d08003e509b88100ce083d27900051480161cdd180030106968002a08007cf030a8c80023b3900001c74c568001e22b9e40020080081501c84c80720800a13ba98f880f40800abd0d8a80809826b3f0010284bb94062808000ad080036d08e05d012608055790007b080122e67c400020800cb500311880a208017b902896c801011e89c00141e8d04000a080002b7b8bf88030057a380006ce6d540014081dec1000124801c02250c002405697c0020,
  0x6991800fe080064d813c948208080320902b35c8038a38844001013e87c0086080063d52559080100a0d700072080115f09f92482180801e0b08546c81e4080317f03d5b4802445c14400b60801dd7004ae0802803c3f0003e0b8d5a7000004805a08083ed0009208040080009d5bb720805008179450004c080400660c0001a08001f70077cc800408027a70aa844801a08058bd000a1080480800115080035f031241000a0805b1f000654803201d128008211637c001e08001d378dbd880e008131c5000128824a08010e7001374803c081ed73000ec48192080052709ff7884b00800199cb0a18803206431c00120800ab567b970808aa7b25c000c08ad29900008c800416a5740038247b74001608004a9037620801a0800d3f0144048064080db3b001b0c802401dbec0018080a0b50005c4809809905c00040810e1d00090c80246dbb04005c8f837c00240802f83019f8480460f7e600098,
  0x812c710022bc800208004490086c0801e52281400285db43c00060818ae1000618803008006fb0237d8805a1cbda4000208011450ac5d0800a080366b013c2c809008001eb0101ac80300800c5b00edb4802a08007730058c880080802275003238807008ad2d90000188006053afc0072b9413800440800ce51948c080f6082c43100005c8028af48ec000c080017b061a1c808c05baa400180802e07000a3482880812d9d0000f4801008006410051848002080012502d7308058a10340007208002650276e48012080af990056b8802099b938012a08009892e65e48192080002908000530675010110080c6a9005260809a12fcfc002c080107b13718c8076080013700c0a8800c08009ad149f7080bc2942080022080684b00a14c80600ea4d40018080571f000aec805056817400360801633010058801e01ca6c00c474466c000e08096650054c880180b52b80010022968000e08031190008ec80ca,
  0x8069e5021a1080965a5bc400880375b4002c4586cc007e0818bcb000820801608159070004d4801e1fe46800623330c400040393fc00bc0bcfb4005a05c00001cc08000fb492b58804408016d3000aa080be68165400c808000c73bfc2c80b208001bb56541081880f9ce00076026604000e0b61ca900000880a673a64c00a40800a7f005c848094082957f0001a4801e080b11f0014a0808a0f11c400361021e000020eb034000416401c00025cf3f0000c0a75d5f000008803a080146b163dac802a0801319013d7080980b7f4001260800ac1001e9482700800c6d001aec80060804ac3001d4880420800cb5001d6c8022221c40028a08006df168b5c8228083097900035c800a080033b009a3880721851cc00083b627c000a08004cd0075c080325587ac00100263ac0050019fcc002e75fcc0009008000c701902080ae,
  0x567bdc00420805cd7000978802409d17000f0080089f009ab0801e080d3550010a4803208003f5145730808a050f0c0174080021d0617ec84ce0213b8023445cd30004e0807ced0007fc800aafa940000208f254f00004c80040443c4004a080007108000fb10d121000a2d6e7c00200836c23000224801c092864700000c8032080969d000cb080106179d0000c0ce1a80050080069d08cca8802208174970002048090080102b1dc85c802408000e508001df080d9d00547f3bfc004839a3140080094011100002c8052168ff0002c0801a23035cd8807e09b01b5000014803a08010790dcf68800e08010e700d58c80760802f57000780803c24b05800123f82a4004a08000efc7cd5080e2080b33f000864805a0800cb5001a88801e19bda402d699657001da0821bb300006c805c2445dc00302d5e64007c050934003c080035b4edf5c801a023480006a08008510a2f84815e,
  0x8030a3025658818a08019b1028224813408001390e6e2480fc080044557a69c82be08049e50006e8802e073104003068001c001408052a500092c80160710e8000c033e4000140805e8b00a5f8804e05afdc005e080013d0171c0800808013d9101c5080d808021f5008680804c08134ef0003d880360808aa3000d2c815002000403f80801ab900b4dc8052080058f08005b3006a990038080077300f3588010080293f00a6388062080064d2f1d6c801c0801445036e34802c0800517009ff480460800dd5004668800608000670800101137a55000e0800af302c630806008036ad00c8f080180803cf70011c0809a10f014002a0814f530028c8802abd95940026080006d08003c70389c9000431b630015008068d1018e7080d2382a340032080c8e30007a880821838dc0032080146f05bb8080044f825800080800e1700c868802402aaa000180512f0003a04b03c000e73c0a000b408078a1009b18802e0891c4300003c8030,
  0x81384300067881460803af30012f4805e0801e07002a908032ae56e403ea080008908003f101c869029e0805b4b00945c800206d468003a080287501eb048008d6be2c009a05b38000206032c000f60800463402e3c801c0802e3700978c801a0800397086c78801213c2ec00641000469007464801a0e40880070021d6800a8080098f55da78800c080035b785280800c080079f08104880ba048a8c007e08001f7022d28800616d85c00e608011ab074ae0809409984e500001880a40804c01000830825610002e3008dcc81f808042d300cdec805a684d2000420800eb100120c801e89bf20002a627a5c005c08009050d0bd4807808068570031e4801e04556801123185c400200852757000104800a150bd00072094947700000c805008022ed002ccc800601b76000fa080151f0012848026024da00060478d20000a080095f003924802608156f5000100802a033bd400ea,
  0x586f20007a044e9400120809ba700116880f60538ac000a080006bb31ee880780ad05800540801279001890804808000ef0b32e08044081605b000bf8807008007c31e71e88018080103f008fb8800e08010fd038984806408006d3181fec802a080009701fef08020095d86100001080703bddb0006808747a30000208004080a6030003d88008885428000a1bd2e4005a1000017080005926e80100fc08000f1080011b036469009220860c01b4080d951003114800e08000c5080018d0d32a10054099358008a08032cf001b1c805a0800f25003890807815d60001180800a49004290836602c7cc002608078d300177880040a10d00014b6f708001c080c145007710802c0841e63000188805a08723790000d480240801aa7001e14801e08015c521a840804e080561500d7a4802208005d50071a0802408009d9930d0880540800b5d003ab080fc080022d0733f880260800b1b0199e48028080007f2744dc8032083527f0005a880f00800095066cc88010,
  0x112a3c001c08034d300963c813a134180002e01c32c001e0800053034ff8802008037df001e88800cb18750003607b014002a0800905004790800a0800047038f04803608023450201f0802cc281c80016080018d0eca5480300803c8900117c80200be924000c03f9f4002e09b598000c08013670b7660800872dc300018080036d04a4a0800c39f208004c08003c72b4670803c0902b8000e0ebc04001e08156830001a08010080095f0d2b408002080276d00184480c0083096d0000a48010088e0b100012c801e08179f50005a08008080016f080019100e69100ca03c384006246c9d800c419f3b000263202fc000cb00744001e149d10002e4ec6540012080d4050039f08066117d44020a029d9000440875a45000028808a081929d00197c802a080007fc79c00802a08102bf00021480520802f6f0121c883c8080032b0800425004a99003010000290b2228801c,
  0x71f80000a0832d130005f480504ae14400660801609005c00801008000c505ad20803e080151f0204d480fa080b8750099308024080016f02f8088024d14420006008002e777286080021d9c6c0006095ef0004c08141ad000be8800e0803aa902345c8036080aac9006dd082a60809da9000adc851c0800827001b64806608005171626a080b40800e87030e08801c603900001401fe6800169774e4000c0809d3d00cedc802a0802e57017640801e02aa2c00120803983003ba0802a097794004e0801dc5004710800c080035f00aa58809e0808f69005f0c80280814a2900399c80240803e5700171c8024033e7c00120bdd98000808003e508004d500ee4900360802a5f002bf4802202c928002a07cefc002a08047fb006ab0801e0e486400ce01ce380004080d6bd00021080300800209080024b020491002008024d9046bd08034076248008c0801cb50082308280080ab0500027085d608005e700420c802c,
  0x8072e300042480ca23ade0000208001bb01cbac805a9c72e800068493ec0076024510003e0a2442f000014809608019ed02c6788016080078d0079ec804e05f28000b60bd6740376251cb80356080484700745c801e08006f7177bc0802a33581c000402973c0038080152b0127cc800a0382e000d2963e040068082cd2300007481360ece80005433ce28001e7be07c000208aaa8001eca3144001c09506400080327bc00460523c800142afda00046a1dc5400320800fb311e6d0800a02414400184a2b8400500ab9ec0064254904004e0801f7b0bb248803e034bec00600f187400ac04629c00960800971007c6880f801af68018608086410004c481ae08000b508000e906699102faa7ec14015cdba3bc005003139400401a5b3c0014033764004e,
  0x2df7b8001e080026902017c802808005ad009324802608002ef6ec810802a2fc12c00107db98c0018370824000608021e501c5c0805c0800ed1011f4880be4995cc0020080034707f2f48010080007f08008bd0215ad000808000ef08001372b42e500a2080052902bf4880480fd108003419a9a0001e1432ec0218380dc400b808004cd03f7bc80ba08038b7001d1080140800a6f8232c8801e08e9cc00640801f85004614806e080812f01187881842c760000fe080568d011f848118969054001a2f16e0006608000c513928c80462ae8380008080080f005a68802a08003290a463c804048e01c00e02c10ac009a13857001d4080030108003d1004c6900fc08001b107ec30801a0801a2303515c801808caed700002c80240800b7b26b2dc810e08405b90001e882860833f4001408066f500992c800401a82c0066080001f08000b3497a01002608029870005a48070080035b0283d48036337248001a,
  0x8015bb00eee8803a94a27400de334938000c1770c000440afc580076080b947004b9c805c057d3c001c0d14b40048030e94000e080067955a1d080060807d5900727480760775c8002408008c300363080ec0800bb900b5188156080015d501974842c0800e4b0054c48058080007f0869f4800208842b10000a0804002592000ba08006dfd404548044080161b0050fc80fa0800029080006713edb100980803e63000dc08078080051b24be9080220f0f54002c0568cc003408026d5000d5c805a0a2288004a080768b0079b480223ec7c000206f950000180800f0d0bf11080280804c210046808072d1b92c002c024c8c008208058c1001ec08078031530000818754000a834cf9001420800551c0849c831e0620d001fe8380bc002c0801c8d0084ac80a80806ca100060480341d32a40020080169f14cf8c801e080edbb0008c8808a0f4db40066,
  0xcac70001a4057d180028080001708005cf0c6f79000e080d39700016c80a604fe00035c2d807803120802f1101009c80ba19ed30000a08021c1008e44800c0805ddd02012480d80800b110567e4802c01b1f4001008000470fce1c8018c9fa74001208002a110993880620802773004edc807c080092f00393c808c08001cd16e0bc80288848a40066045708001808058d300055880200800c8301916880281da2b80048080009708002ab09c259007a081ee930003448042083450000a0800083080014b050fdd000e0930200004122b98001808005294e457880240dd76000660c669c00a869a31401a6080074500b4c8803602737c007e0813b8f0029908046080172304c2fc8162080048101788083ce2e26440052065f400080379340014208000fb0c7bb4801e0800061037c80806c0804ee9000408803204c44400640806b89005ea4800c173694000e080bf930078388060,
  0x8005950555fc80660ccfd8000c084dbf9000240801208009d90034bc800c1f569c000603ade8001e0801c33004e3c80204f903400280801a69001be4802a080011503e628800213d4c400127f84d00058080016f032a00802c0e9bb8003002345800c00802149002e28800a01be4c00060994f8000e08131a1001684802e026d90002a080094d08009ad00183d006c080010d05123486e008012b31ad6dc80520575a0003c2013a80042080ff49000354802c082e44d0005fc8006087354f000040800a12e24400600800d870e52b4800e086ed0008208001e70af89c81b244f0d8003c01c630000c0806a370005d88024080055700c17080164a2c14000808000b3080010702236d00a888d924000407662c000c0804bbb000a74801850d6fc002a0801edd008160800202f1ec00a608199bb00021080023965fc00048f414400a4025a8c001e,
  0x8003130206708018080061f74a4e0809c08011a1002d78802c8544b0005a08043bd0004e48018080023b006ee4800422d28c0050080015b01c8c4804801ab8400240807e430181dc8072353a28005a085acc00940800209bd0e1c80840886a40026275e28000c080035b012d008090080016f029a2080a058d8e00236084653500025480d2045070005e08002ab019d9480cc08015430145ec804e217aa0016a080043f00eef4819014e2b400bc0210ac000408003a1148c44806e1043b0000a08038ff0708848080cd97ec001c7de254002002a99400780800edb004bec806a080048b9ebe00801e08cff3100002480320801ad7006f20837212f7b4002208222250006d88032080752500040c801e3292a80028038a4800149642a00118080011b03555080e4068a7800e608005fb008f6c8246080617900049080a0080299b002310802c32c9a8000a,
  0x80f1ed000d44803c0804aef0024fc804808002a1080033d015aa50002025840003008398cb0000a0801c0a0d5800b0088371f00003883525c2464006208025cd01be2080ac0566b8016e07d51403de0800f31005eb0803cb4f8e8003c0800cbb0061808014027d5800722464ac0018282c64000407644c001408004c12ecef4806009fb0c002a0800089722e008022085059700014480080862ad1000184800a949638001e08d5d9d0000848012048738000e02edcc004c0800a8b585ffc80200975c4000c081e74007602ebc0003e0e0b24007680a1c8001a07364c0036082155300096880dc08100b7002b80826a597324000e1d54f0012a08005db754bcc808008118610001048052083674900022880d208001f7080067f00b6dd02dc0800b9900cb7c8026a0d270003c080707500adc8801608001fd0803c4801a0800241026f98803c080009d1634608028,
  0x8002a519c49080caae0b34000213e14800280800251006528803808000a7089cd8800c081c6bb0000e0801c080c8950010688012539a3c00aa08001330c9e90806a085914012808007eb03262c806608001eb015c8080ca0829a4004a29b5280016080010f01caac806c0817a37000174806e0811d4f0002c8807e089dbc00fa1c19b8001a080290500094c803c080bee500085c832e1a268000bc640f1800486b4c38001c1b56400012080010d01278c80720296e80036080355100045c82540ad744014408001c9080035500b8f500060818c970000b080420801b25008534803408001af08003c70374ad0014089284000a08006fb036d6880603990a8000e11a20c005a0802ba50012f8801e080571f003014803c0800a390202e4802e983e08000608077030015b48018080e6f300026480b63de820000409c618000604518c004e082e109000090803e0805c750007948094,
  0x803373018da08114080022d042b9880040574b00336161064029008001bb04d1348096080289704cb5880040801fb50a1850801816410000480804e5300ef1080fe17570c001003be5c003c0809397001eb4801821f63c00b408001910748148044048f14001e080016f034480800608033eb000c64805223c850000e080f0f10012948076493e4800020b6cfc004c39597c0084080007f02c52c8074080030104505c818627c8f0009008018b305333082be7a3d04006a041640000c080023b011298803c0307b000620793c4000424b0dc0024049fd40032080022302762880ea0803497005e94806a08711670000f081563fe6f4004808a0ef5000084826608000d302b9888070080002908000831123f9001e0806a6900201c801408131c004008002c514835c8014588a6c003008066b5002834804209ff1f500000882503423a800e01200080024,
  0x8002e70e3e38807e8d6e64008a08717850000a880f8be40d8008221a3a40012080074b15ebb0801e080006103c71480f60cfe88001808b131d00004880320800b5d00eb4c801e0a69fbd0000088118027b58003e080050b019514808e08002cf019ad0801e08001c10bf9348060080619d0040a4804a080cea5002740801e08053b90004f4806a08002a5116550807247ae7c00085e414c00900801c55001a5c804c08445850000b480120802821038760800e33e38c002e050448005603441400240860053000154816c09bae9700000c80500358dc02340801e13001b4c80d8080082300da9c80cc081061f0042ac80c008111fd00035c818008090c100d72c800608002872fb84080b2080a837000444806608026ef00159080320e360c00160801af3009180801203a8540020080422f004d54806402c6c400423026700078081131d000360801aaef6040076080021d03d74080300801d7b019e608020,
  0xa0361c00f608014b1001a08805e08016690024b48024080094f009804802408008290738848062081505f00074880540801df90018e082f40b6c4fd000008806a080044f15d32c800e080051555316880042800003dca080803c08023c9000738802608016f902074c80660801093100210802e080014b08001df04260d00844f9674002a05509800569fd5ac00042a01ec0020082f6d700004c80423baec000542e32f8009a024e7c010e08252af00031883382f53a800060801b3b18175c800449f13400200aae9400060803ffd03db58800a08d75c005c5ecf4c03f002d5b4008a0802185001e888052cd698c00680bef7130000048060080501d000dac802208008db07e9c080060813fb7000294801e080021d0316c88018080006d62470880140801f51003fa0801e8578c4000a0fd3b0001808000df08000e9455461003e083e6a5000104806c3153d4038413dd7c004008006790283bc8006,
  0x8000b30193f8817008002bd4e248880700816abf001938802a08043e100183c8018aa74ec000c080017561f1ac80020409d80058042798000c0207900026053d7c001c08003d1a4067c80660801b730012c080620802e79003274801e080170f148dc0802408000ad41fc1880d208931fd00001c808201cd7000140802fdb003508804c08006172b02f082481044800484074658010408009eb485530801e8f1d6c003479c0bc002a1b15a8001ed9104c001a6703b8003a080257301debc800208001cd014d708028080010d03cb408002020614001208456530000c880400831e490000a8803602d444000208048ef03ed28800408022b71412a0806e0487f4001201cc60003008019b5001f40804e02ecc40036021a1800a0168a080008080006b08001c93b62590028082dd67000ac8804e0800dbd00645c8038080023301c67c815a4848d8020c0800af10b9540819e,
  0x828c4b00029c80240807415005bfc8064080065b5b5894801a0800e574bb0e0809a62445c03f6080020b25c080806e84247400181bd1bc001208fe8c700005080520802273000f848050080e84f000824803c1461ac003a0800a134291e0801408003adbef618806608099cd0006ac800608016db0301a0803403c438002008049970051088088029148033808018b9022e088012080033dba0bbc800a080025701be4080660800e95001a4c801417ab5c00c0027e8c002803819c0006024450000e1a1e0c00060805747003ae8800a081a759001fa4800c302724001e6c4c20002002a16000244699e8001604ed14001e0a8030002408000df080014b0ee5790098023fc80138197db801c826a66801ce0800b0300512c801c08004c705d75c804203b460003008000d3061140815e080051500fbd4818608005030fca28801019b9d8001a082f1790003948076,
  0x26ebb8042408002d7013080800e0802f2900147480600ae9740010740c1c00180802629010e248084080a2f7001af4804e080009d08000c1018571000208717d90001048066ab18e0000c2044a8000a080be070045fc800608000611e34f880480803c4f002208802a080503f00042c80300802a2f00222c806c673c5c000e5aa97000462905ec001208000c7080020902f041009608001cf074bec802a99ce40011c080ecd7000c3883163859bc021c081fdb3000e34800208002950164e0802a08052bb004da4800639914000360c7bb6700000480881ceb4c001a23f330002e0805453000834803c2d5604006e431b60016208061b5010604811204cfc8001808424f300055880201a2c18008208011ab26d4ec8024080010f031b3c801409756ff0000148036087778001008006a3066eb8805ac0777c0014080bbc900314c802a08009a901e598805208000970533dc80560296080012,
  0x801d63009f78806626e884009c08022bd0122dc808a0800e7100f0c080021577140016080004f03eeb0809e080062f0043e48016080790700ea18803e0800185046ffc805e9d3530003e08001070161848096080044300b608801808128d500054880220800557009fe4801814378400266c4a08002a3c2f84016646d3b8024cde222000060e3214000e08043330126988072732e4400240c557b5000004801808024df0914d48082080109d038148833608b5ee3000024806e0b9330000606cd54000c026044001e0803347022630800a021f9c0020081cedd001c648042080003b05ccd880180ada6800ee0809a1300150c80fc0aa094005a0691200042094944002c934714006039df6400842d1e7c00340600e400c2080010f09b110806608001670bb7ecc0160803167066df880300806d2700b7488110080439302a44880fc0801639010d2080cc,
  0x7e10ec00480800bc30f560480e603be4802dc0802bf302d52083960ba5cc0028084b3a100003c8026080711500405880280a855800781ff72800a291c47c00ae3b0f28000803d9480006080baaf00111480229932b8002a0807db70005c480240d230c002a31dc580030d39488002a080049d797d24800631663800960806a4b00084c8002080051b011918801ec6811c001608000ad06e130807a533e0c001207c508003473f590000608217ab0000b4808010879c008208001af325680809c20f65803d80fbc280066080035506c624830003d29c00600800b572f9fdc8056080551b00a820800c01e4e8001ca278300062339af4001808062db0038e480123fed280018167b58006c08001150532d0804802222000182968300010080025715efd0804e08bc21300006c80260a20f800e8,
  0x800c110244fc805e03ef880138028de801e047c3b8001408008051eb1d0802a1433fc005a0805b67003068800c228910001e080032b53585c80460810217001ff8800e08073f3016754800c02119c0030059d74000a0801f9d00cba0805608043a90053e4805e080327b002208808617caa4005239322800420800443077484802a086342100009080da0801b5517e33c803c527aec006c082077d00064480ba01bbf80166080201b004ddc85e8110cf400082175340010080149f03cd8c8002c36388001c0803cf70014708018080310300750080081dc3b00004082662300058880da080013d00b3cc805a0bb1800046ce40840032080016f080036d012951000c872678001214f314003c080356f06855480060d7150003c080071f0109d8802810ab380048080be6f001f68805c8877400030691d6000340800e4b0d9368800208029d50018f48040,
  0x1e8c4c00380800e8700323c80780800f2902227c8030080232f0023cc8004080203300dcd4808c08087f700744480580826a4003e0800f0d00d4c080100800097049ce0800c0878647000078800216703c008e08411670000a8803003c738008a0800dc900a08c800c36aaac0024080931f00048c807408006b9113ac4802e080007f08004b103ac51008a08007f7010c2c805608345b9000650803a0804423002c04804e0808dcb00d2008098bf6ff00132044884014408033cb0033ec8118081f73300023483f80803b7b01693c80dc0bd1d400f006ec64002429f934004a080629f000f10800c0800ad96a39e8801c080007f0800191370b01000e08842e900001c803a0835f5d0000f0804408012cd0192b88010080079d7fd9b8802603b6bc000c0801d9f05dff480240961f4000a0805a67003e58808c08001190243b08022897a4400320800ef90113d88088083003500007880cc080020b1354e083c03b652000629b00cc000c,
  0x8000d3080011906a2c1004e0801b730016d480420800565048360803808405e300037080ee2ba5440036480258005c0802be7005810824a08003370279848026080159b18f5308090080660100043084e00800269035e3080040801609003c1880603641880066085074001e312a2000065c2e54002c0ae794000a35dca800740a234000420800fe90053248022080009d08000b53868f900cc3bd7200014027c380012048db4004608149c50036d8804e080267b04b72c80143cad3c001608009f50072d8800e134914007c0801a6900267c80060805aa30089e8801808004c70148c8803808003df19d1f88042081e7430000dc8034b2a52c00320800c910aaa38801c080189b063ab08084150168009e08152650034948022085349500028880805041880010274b78000e1c5a9400280800d8702ed648062085c357000028803a08549170000cc8296a90f88034208014990812d48244,
  0x83761b0000fc805a08002590223988024080157f020fa080b4080015108001eb017e39000e163ccc00280a3ecc00d808005e723a594801a087fc2b00011880f408001151b0000822e0800ed50df1348132151140007208000bf01545c8008080202900e614802835343c002a1799e8001e943e54006e080486b018d9080a808023ad0431c080580832b69000150804208008e92715548062080040f067bb8803a0f0e4c002c437474018c08012312a083c8072080611b000980803c04f7d8004608010851bec4c800e08001d3096f20811498f7c802700fbd280034c868b000087bd06000240800239075f88808201ad0c00ce1d15c8019c0809bcf008c408030166f2000182c8d70003801e640001833c0b0002803e040002602384c003a48be80001e080035f2d8bec809608028bb05cf58808c080661d00190080180484700076080108701272c8012,
  0x7a938004e0651dc016808014a138ca7c81c80801ebb0009f4831c8dd13400302305ec000c08293bd00018c801e2a66c0008c08061870169d88112075f3c00480803071032f64801e0bd1c8001e087ac3f0000b48050094714003a083633b000378802a080422f0076d4802605789800060803d85015fac8024c5a044005840feb40054080083f0036b48048023454000e0805cc9022fd0800609483cd00002c80d6064098007aa4fe3401e067f6c404800ba99010000048016080b70d0049c8800608039e500891c8072600af800321539a40012080051705cba08034080586f001998806e0801543001bdc801202ccc8003c44920000468757240066040cf800ce04cc8400043a0a1c001801ad540084080654d01845c80a20824c170005b88006080015d00b3f48060767874002c0800ad9001fac800608006ad0037a8805e,
  0x802c8709381c802c085fc690002148022d9cb6000440800ffd007f588096080aceb0002bc806408005270050dc822e080015d273e88800240c5f400360800f2954e578812c04f580003c10b758002e5fd0fc0098723e6c008408005ab0035cc800608083650015688016080d991000f0c81641feea400409ca3440026080354101079880280801f4b0084a8800c08421f90000c080140802735001118801635eadc00a81fdcac052e080028d006840816209fe7c001e08002a10060c0805c069fe8000a924cfc004a0800f47061a608024080266f00dcb88036080753b00187c8028193b54000208523790002a8802a08006b9873ed480300800c0b06115c80480800c5f1e3d4c808208009f722aaf0803e257924000a0800139080013d02dc010054080002f056268801408006a3013610804c08020c50e2038801e086dbc1000024808c0802b1300fa7c802e2b405800a40803635000920801c0242880020,
  0xa1f58c000c08024410bf7848110081c03700029c82c413577c02be0800ae5253738803c08008e10120b08046155a9c0026080022d0f5348801808464b10000e88010080095f002328803008081c7000228800c0800fd90026708090036d50004e12552c00300803b2d000a14805408a49fb000024804e444bd0002a08007c900843c805640f6f0000a080019108001b101172500780800241027eac80445aad2c01da026150009c033d1800282226d80054080298301aa00801a09c31c000a080658f0033a8802a0806c7d00245480300e0c1c00020401000028082bef50000f080360371ac002682844800f00b2798001250eb8c000ab888a0004808010c10721b0805a60d3ec00423e35680078080042d876b2880060826a95000f84807e08015050f3660808a0bd8dc0054081cb0d00039c8030080013905867480320800017080003b151b210034080007f0786d882be,
  0x8007c324846c80320800ae70211e880f60800503b3671c802a0657c8000a0803b1b00d56c80240802bfd013044805405496c0008080052f35834c802a021d00006a080ea4d0017c4803608001910126c081286dbc7001d25eff2c00da2eecb8001c0800683003de08030080006b188280805008016132b8ee08016ba624c00ae336018001a463e940516057d48003a08006bb08be0c800c08064210128ac800808016af01c19c8064100001370a1fc802a0800f0b0ae3c08002bd957400400801e0100b2448014080a24d001cb480480805f770069dc803a08002b308003a10209710020456cd000d6088a02900005480920800c737d5780810272875c00660803f0b0013108162087e3d900004480400800a670069548014080008b42d07c80349694d4001808047a50004bc8054080031da898c48014024e44002208001cd0172688006080277702ffc48002066c38007008001fd1c62488006027a5c003c,
  0x237ff40060080013323900c8036080028d007d80802a324d04001c16d73c009208028070017f081ae08e51770000548074d34cec02b008226df00023481e665e020005008001df0c8e408016080188f03c8348050020ef40046080018d04cd88800802ae9800a208dede5000014801e080215900eb78809609bf317000014800408000e5010b9c80067d7a08001487bf90009a080026b007644800608007e102d0f0802608037f1004ba480164f3968002a0811f7d0000fc80800801db30009ec80465a151800c8080062b011c38803008955570000f8805a02201c0112430950000c3e7b5800a8cd8e2800a80800071080048105c419024208000e3080015b00fddd007204faf00010d38690000208009590099d4803c0cc1dc003a08015b501f9e080f20840165000104819804367c01aa0443d8007e080003508004eb0e48a50034080076d0896f480500803f7d05553480160805f3b00ac38801e,
  0x800da305e69c812c08008cb00956c8076082ec1f00042080745825980070080088300a75880200801a2f02360880de10a44c00100800aa90e63ac808a082ca2500019880e0080067f0728c88060080038f0d4e2880c0aa4088026a0958640162769cf0003c08013f903fe9880463e8a7c003022545c0048080007107a5ec800c02a84c00923bcfe0002a01ccfc006c1baef4002208f310005a08018c7001ecc8024287454006608060bf002b6880ba0801025125a6c80ae1f207800120867bb900003c805c80a8ec003a02dca8000c0801a690073b080380d8080000c0a0c5800a80801d950125f8801e47b39c00ca0802921021b8880aa083c8400829aaf10027e08da933000044805eae2b6800600808baf010de8801e340674004208189ef001cc8810a230f14005208000610f42008002080032b08008690068550058bfea4c0050,
  0x212a4016c08007610116dc825402f584036c466fcc003a0813d470003f0802008069df0038908046080043f0039e480ea1942b000140800f5302bce880400800049065ad880204ed0180016080fe9f001134805a02bb48004e08007cf005f64802004f82c000a06bf2800b0080d559008938800c08000e90109a0805e0809c97000e1c805a080048100afb080180203400078090e3530000308020181690004808365f9000080801208525d900006483b405c9bc006608041b7056ab880760827031000ef480aa032b5800100804a0301bf488056081cd9b00017c801cd3c5e400927f4bc0000a2a6fcc00360c8c4000381fe61000760a42e9700000c82ee0320b800480807c67000678800611fbd4001e080461300b1308012080c28900177c801415bad40048080768500067c80222b7a30000e31274c00a6546e580036061a3400ec,
  0x80118300ca44806208040df009c28803c1651d0000614b10c0004082ae2f00011480680804fd9001e2c8030085ff7100006480160839d4f00006080120b50a4007a1dc708004c08001df01995080382ef100000a08001b1091a048014082a9e90000a4804208112cf00014080340620b800b6120ecc00641987ec004a032f30005401d96802043b22a003ae8a75dc00e408071ef0014248084958a6c001e33a92800160801915018834800818fd94001608005d500b3d080a808000f1049d40809004b060003608609dd0001d4811c0800397077cb4804c044484002402acb4004e08000e909ed008020081cc810004c0808a2bc5d40016080078b4a688080240800029cd4e9880366dfbcc00380800fef00a06480280812f8f00396c802a080062f4b4188805a08008597dff7c803808003d7081b54805207c0b0005408018070521b88036080181d00bae480b0,
  0x800a3d00f088800c0465400028080075100c9308024080017b2019a88018a39818000e270c5c00e209b296300001880302fc23800c808002e3009878801c02553000fe0800f3109cf4480181624b4054608125090000e88282080146b01403c809608008c3003278801e0800ce306fbbc803a039408001e08105bb004f8c800608003b90a4d9080240525a8000e08000b33537f4803a390768000602481c002a08032b3036858803608005c900dc44804a08039b305e988800659254c0004440bbc007e0806faf01dc88805008005bf0152388054080076d02c80080460800239080026503423d000c060fcc006e8cb180000c029d28001cd8b0d0003e0802f51007cf480880800a8b00618c80365a3ca800960803d190009e480963a392000e406457802880803d97006708828a30f28400420911f0002e0801fd3002f1c80b6080cec90038088058080003b1176788096,
  0x80044519a6c8811e081b9dd00191480200808dcb001d3c826808006f700ca8c803e26bba0001602dd140020056b04004009c03c100000c8024063fb4006252278800240800167d64ea08034080017f42a248801808036af04ccc8801e08d3cc0036290520005408754ab0001c881384ffe78021608071c3000d2c824e04798000180800e8f0fac10800c08000e5046c788076168e9400780f1314000c030594000e0b80b8000c021070000a08408830000b48018080008308002cf040c150044080033770732c806087ee94006002492c032e08006112d8fb883b001b928000a0aeaa400660817671001b188014881b00001808013af0025108018080221b0096e08058080079d01e2d080180805281007ec0801e08001cd3c9864800e0809557009f68801e08147b3001d54803608000e50efb408016071484003c0e0634004a0b9e4800165aad340002,
  0x82dee90002e4801e08026c9084f58800c080016f0436f0804ea27b8c004008038dd00f51c8042080668b009c90803e080187f01a56481de0805cd1000618808a080bdcd00071481320808843007b60804a0800b7b057e24800608228e30013c0803c08b2380072080406d000824803c01ec34012408016f909d74c8068080b1a900769480060981243000028801e01b6ac0040080819d0143c4800e0804a57002db0818626bf6c00ae080392501c44881320b218c000a2dcb10003e081244b0001048004082e3c004e0801549001b90828208058a300c99c80080802f0b00074c8028080019900de84801401c1b4006408035a103d5fc803c0804297009cb480440804df9001cfc800a08006cd6e5938802a089640d00006c80a80804a5d02540482c6042658014a0240f4003a0800c4102e230800e080a585005464802e0802881088548802464863000560805f650015048004080244d001b9c810454ddec00120807b8b0003b08084,
  0x1dcd7400960f5de8005e02c0ac005407ed8c000c0853ae900003c801e22c590001408000c1a73cf8800c5fd590001217e4cc0072081ca71000128801cacfd7000121181f400143b1a3c00660800aed00320880580801e950008e8805008030e502f69880180804e8b001868802e0805507000dd4800e0b6560004e093d7c000a0d7d900242080222108f23c85b2080047f1bcd8880460802089000bc4800608136c9003810801a0800e3b099cdc8046050550001208003f500498c8020661bc400580e613c00020c6b380066091089d00003480520801ea1001cf8802c1cd0f000240800b11379b988004080033b01d580806e648814002408006170073fc805805f61c00c008258170005ac809e08004a91cd5f080a608007570e0bd480483611f4012608001c101dfb880ea0800089042bdc804a0813e6d0000e0803a11027401ec718dac0008,
  0x40378004208100ab0003448030bed704003a080187f012390811a096e3670000248030594f0c001e3af5c0005408009592c3e388044ace430000608329e300083c8064570894000c080161b00317480480b138401f40a4b5406ae08016eb012370803a08030670029f4800c0808f4500033c805a0938d0001246cf4400127d9d480002025f6c005a08402e30005f080584adea000785c0d3000500802e250057b0800a080037304cdac800c080bed9008b7480504427e400042b8e04000ebc7160000c01f568003c080008b40f970804613dbd400a208009fd12330081460800f0b180334803608a86e5000088804e08007ed428074817a08003b307be38831c08089570027c080620802e33079f9c8010080915100627c8054080015d00f4bc806601f4e8002c08021af009eb080ca40dbd4012e08000893e722080a6504a440018080042d33519c8008,
  0x800107380cf48006080ddab000840801408bac470000688054083a213000170802a08039ef06715c8024080076d048bfc807c028b6c003c0823e2b0000e480e00801d21006e7480be060eb80050081317b001f7880160800425095a9c80300800161958e6c807a0800e9520e1a881540800025080023336696105580328b0003274234c0052049bd8002c5a55d0005e08003e50070d480a20285f000500824acf0002308018080002b080015b91e50100300800fb5005120801098fb80001a090d7c00540d0a14004208011ef03032080300227c0008803ad10004a7537ac00601da3dc00180804d4100b36c80160800d8d00120080120800a93001df4801e77bda0009c080a7c9003a68802028bf6801440803335000b2081c8080121d01a1d083ba08009e30017b4804e081577b001600803447c4d800120800277005bec8012080039761d91080300802405001c5080060a6281f00000c8068086184f0002748096,
  0x909bbf00003c8068c6e3d40064080457f00282c800e080d8d700017880180860a85000038804608011ef178df48050042e9c01d24b4428002c37d74001143127d8002208228d90006fc808c081217500014c80d20709a80030080040995bbb8813616f29c001208c6d1f000048802025424800220430ec00120800a9700378080384337f002da0800a9f0030b48056080623b000ad0800a081ae9d0000e4807e0831c850001e082300800dab065a40829e080046300e754804a0802e3f0018d0800621ea94000a61ebd00008081814f001dc0802e21a2e40008074cec002a0801a6903f58080360a2c94002a08054410097408034081378001210af7c00d40a1b04004608000832541008020080505301204081a20802225000c2480ec078d24003c08005e7049f6c802e08006f11788908044080db550001d880344eeca000425d807c001208001cd6cf3488036,
  0x805f950164dc80080800ed102b7b48250080018d01e00c8110080232f00241c802e59ab28003002daf8000c0268e000c8080089b02bed08034082cf87000888805a3fffb4004e0de19800663228fc0030080b413004efc80262318e000420800557005c0c80c60801e7100d0f0804c0bfda8020a08000f10b115c800209ca6000240df0a80004080b963000150802627ffec011874d5c400320802209004970833c08019fd031ac88054186830004e1b92840012080c8db000350800c080079d00cff88082080035b0100a480cc080151100786c808001c48c00de20dee0001ccf7068007a080cd4000a08035e7028620803210bacc00ee95832000605191200048034e90001402ef18008a04bfc4000a08022f7001500804ad16e94006a080335f000fa881e008000c102d5e880ba08005f32d18fc80b0080986f005e9c80dc,
  0xae0e400745c9a04001201f4f800660800161291d64818020214401147bf37c046803689c00340800e590bdb6480f8080169f01147480f40802b3d018a8c800644caa8004a0800c2f010ba4803408322cf00066c8006080009508001a308f1610018404850000808db125000020803006a400005227f924006c048d1400360802897003eb8801808004a90076c8801408559eb000040800a080950500126c800208040bd002008804602e464003e080429100296080340800d8500121880121d3b2c00f808005030bbea4804008002c501563c81163b298800ac162ea0015e08015c50097c480400beb8400fe080c25d0001d8818608363590003bc81c8083a18f00025c807e0800529527d70803a0800829519414803c7412f400780d4b8c004e080033d0cf378801e038e8c006e0800115080046300d341001e087192300008c801e080763d000398807c08025bd0018f0804a0806ebd0061f4807c,
  0x1081bc0122083131900038080100801d1b081ae0807408026f5011d68803c459100001808251210003b0804208018eb10d264807e0c8ff0005408007cf00a688803c0800089028930805e080015101b66c800c08000e3028e9c802a08002573b9928801a327c2c00040b20ec007e0800f31034b30804858d040007a0800d8536830c803a080a0df000438800e0800443011fcc8012081c88001c0808a410001e080541d82a800260c2ea6d00000480280800977014b148002186068010e08080e100c8cc801806379c008e080078d23fcd08050026b1000280800b151fb6c0803e71e92406ca080018599e67080e4051438004a0802c81024fd4800689af98000a0612e4000c0816d170001a4802ca7ecc40012080049d004820800c02c5e80028081cde700028880c608056e700033c801a309728004001db98003e09499a500002c80820800509425a4880320b2e040028,
  0x80078d05ec28800a626ae400680800c831c1f0c800a080013d42b6a0800824eff00016080015d02a0fc8048080051702eddc803c0921e53000024801845267c000c646af400440804f87000fbc800c117e84000416b60c001a03a0480012333154002e080003d080008b10846900620802a1d00415c80240800e571954f480220800e0907cc988024080002b1b68a0804a08005d195c41c80840384bc00420813b4900028081d808aa6ff000030809c30cb28005c58e3a000b408002570482d8842c08201fd0000e0802e6f87840014080c88f001484801e08008bd0084a080300ee10000340802abb0bc3888014130b700022081692b00015c80906f2cc400420899aeb0000d8803808023030013a8802e080018d19b66c80022e02f8003a0804e8b038d248008081b1210005cc800a068460004a05902c004617a000015c79f248001402e5e0035e649b2402d0,
  0x8018fd0010c8811a080050b004d94812e0267b8002401d3b000360847d1700012480100810e77000ad480022506c000180809da9000b30802408eba51000028805e08013690190bc804e01e7b00332080577d00085c81b0080091d9aa5b4800a6193c8006c02ae4000181de5900044080009d253658801e08021e900bbc480240933d1d00002c812c08000fb0210bc8178080406700174c8014080110b02189c801c0800dbd0030cc806c02c40c002c0801a2d1fbf3480221308780078a561680036080296501824c80660802b130573c080060801727001a04805a097e00001e05eefc003e1d84f800ca08028510255b4803608005a700f79880b056fc6801d227b3ac0102080015d00ffc0818c1aa7c8009e08042050244048012106dc8007208029690025cc80121271c003fa0801d4b020904804403133c001e30ec78004008001bb08001f70087d900260321a40012,
  0x806b2d019ee8806a0a5dbc00328525b000160802cdb02187c80d4081e39b0006c4802a6b2478009a06eebc007208062d5002130801406d68801360800043db6d74809e08011a7005960800a08001d308002c506cb4d00e0c28da4009c03a354037e082865700009880900411580004b47890002a786ec400240802ae3015d74801e1f8fd801041c03900046080260b007404800819485400e809a254000208013bb00436080340fb328000608006bb01cee480a8115f8c014c05e5c40070bf06f4000c08d92400720800e35001548803c0204f0003c073d88002001c1d8003a195b9400480801dd70f4c2c80540806a8702109c800e4476b0000a089b28d0000e480021ce058000456da500012081c4fb000ef480240800287487f14805008000e98e9bd4809a08017b3091590809c080139f21ba7881440801b7312c5108114,
  0x7ceb000340800f6700dff8804a0a76a4006608010e700a708824408000e9af3200811a0811ccf00027c8006ae1bc000c8080e525000d908018085f72f000200803c0803b710013e8801c146130003c080f5f90008e880261a0cb4002208029470009a8802a08000b51731cc8018689ba40560080a2f700019c80060801a031ecff8801608cd5130000248006041c40006005f400002c08092d7005068800c1350b0002a01e61c007e04e8c0001e08021130d5b14806a08011d101de50801201bcfc010406691c004608002d7ad872882ae0807ed300056c80280805c330009cc80748cfc740196043b48000809339b1000038807c08006b99fdc50800805f1e000340288d8006e080b2130001dc81326c5d58015408002f9033ff0807405286800223340d4002c07839400520c54d800d8080008b0226c8801808059b3001848804a02f7140126,
  0x800a9301492080e22d219c01620803daf0003d882c6114f8c007e08011690325708010080022d0543308080cbdb90002208007ed19bbdc8012853c980002080134903e08c8010360f0c000e08602bf000068804808020c300fa5880040804e1901893080427923240038a0db9c003c07c75403604dc71c008a095ac51000010803a3b09ac003c080568300030c801408219970000dc8004080e6290001bc800e08012af004528802e08af94b000024801208017a500ab4880f2046cfc045c08ad76700008c803c0809bdd00080c800a080002f4e6ab080483beb00002a0801c8b000f248018080058f1dad8c8006d3a070000e080644300181c80462bdb38005acedf84002405a84c002c080a1b700022c846e080319f000f5880420800481ab42ec8004080715f01026c80061e6300002408001d301acb88032080b3e100016c801067ef6c008a080062b0085e080380513d00030,
  0x9af91c00460b2c0800200803a15000958807e738fac0082081cfe50007088050080a0f1004628806c0802ed3000610801875c4a000240800529d0b14880960ce8dc00160e178001b6080cad90023c480144454a400361f6480000607902400220802b970319b0802025b190003c0e25e8007e01ff7c005408300830000ac802e0465780366073bcc02100800a3d29be8480600bb2fc00e408001cd28398c801a5271b0002409d048300000881aa4c868c0072110a50002e0800d0f06c804808a3550e00086081aa11000ca4804208006231174d080060ada8c005a08151750002f0802808006fd006b40802608049df003f7c80480cf76c004603f348002c029380007206f1f400a8080134303918481442ca20c00d027a6bc006c0801e0b01539c80720806fcb003108801e0821455000bac8036080279d0354c08050,
  0x804d8d006cf08018093b4000020248740082273cd80002295ed4004e080614b011cd88022080821f0063848104080037301259c804c08036bb019e2480fe1d28c804181f7b08038a3bb3bc001a08000ad080079f016241004e2320240058080020b01683c802c08599ab000094801c08002a1010b2480080804021001aa4802a056500004205e0fc000c080013718d454803418fabc000608038d5002550802a08001fd033b9480021e57e800700825159000378803208061f10255ac80040800419006ce480723e64180084080160f017d6080142dbf98001c0ffc00005c0814a1700044880040246c0000e0800989521e3480ba080eb6f0001308048080060d005d2080dc04765800621942840048cf3a3c004e0802afb03a0788244089e8a50000308060080038f063f9082a2085a3ad0002b48172086a1fb000138800608044d700411c804e0801d5301902080c00804751009a208026,
  0x8007ed0034708006368cfc00700800f6b001dc48002080f5fb000c40804c03505800b0080007f15bd3883c40aa940001a0cfa340022081ca47000408800c080024b01275080d20800a610e8a9480bc087af4014a1d068000180a5fc4300001080460acd040008080008301bf1c8022080346902e170802465dee8005c1b79d0014808038410023a08098095b3000a601aa3c0014080568d028c4c80040808021009a1480060801fe70040988056080eec90027dc80280805cdd003a7480960ea900048c08014bd001ae880542ce440003e08116ad000374802423dd7c000c2fea8c00101e9f3c000c57eff400800f857c00fa02a4f8009008003ad020ad8804408079c9000230801e07711400360b3d38003c0871d0001008009eb05e290800e0850a2f000344808a01b7a000840761f80058080f0a9000f1880c8cb47e80034,
  0x800be900152880400800065074da88162080560f000b4c804e021c78009e059e24000a0802159081e28800213432c00540864bc10000c4806c21121c005a080035b007ac08024cb499800782ccfa8011e07806c018c0801d7b04d6ac8282a91f1000300829c150000f081040801039001838800408115430015c08024080005308002810542b900080a2ac5f000008802466c460001070cb000026080015d080079f011715000a080eac7000720809205cce400782be7640040081de21000f6c801a02bec8002e0800397158e5c80b60fd5d0000c04515800720c6776d00000480420800c410f44f0800608017f500634c801608009f700bf8880d40800161077bd0804208011d7003e6c8090135f2c001208013d9062b188024190ae00028083df2500033082c60a870c0006080332f00630880300808119015218801c08353ff0001e0803608006b900ca2c8182080085da624d080220800175032cf4809e,
  0x800283007d048048080043f04c6bc804a08000e302f1e0807e0800c89068b3c801210474000649f829800480801367048648830681114c045c0742d4000e2df0380012a822640010080092b63b7b480200800959376a54800408360610004448054080a5a30002f4801e1147080056181c7c00422523f8005a080035f00c4cc814a0452e0000a08028ed033324806608001a5075cc08014080015104d1b88016080a53b00e36480143a457c0006084b480004080051b0bbdd080080803cbf0023608088080099b3b6c708014081ba39000148817e1094c4030019b5dc003e0845415000190804009f0f0005a080247d00171c80b413893c0050080f1fd000b0c8036658c2800780800ddb001da88060080468d031a6880d01cbf180210080044f0fecb8808c0804a8f02f6c0803608bfc5f00005c80220800f4720f1f0800e080102507f214803c0800e2f00854c800c345fd4001e,
  0x80079fb74a9480fc081823900105c83960801bf7002580803e1ff3f400300801697018e5c805208137b90006008050035120009c080427d01cb288136136c2c000eb39ce0006008001e707a1e08004080a26b00469880300904980020080049d1e7ef8803408035c3000ed080320801eef00218c800a08000491fa2c88128043288001608076330006848120080b2a9001d4c80ea5b2e280074743f6000484f19300066084830d00004c80109d6584001294e3c0002c0801d5d13dae880a294c1fc0030080103d000e2c833ac4ed500002080098500bdec80f404134c006076256400480eeeb4001a9000e0003408006d307a8c8802054f7a8004808045d900ca788004080012508004a903ace1007212b2bc009808000b50800277069d55016808006d9008c848090080691700449c80e258f758006008007c900f9d8800808001bb0204f88024080065b0925c08006080da1d00053c8058,
  0xa10298000c0800161080016f196d71003801dbc0002a080020908002cf00f60501180800ce30021fc8026080130d025c30801008077590008108060080004f080013d0d755100140909afb0000288018bce68800424a1bcc002a01b460000c0803fe9007588801e0efd5c004c080151f1787ac802a0809c4d0055e08044080329903f4a8800c0800233031000803a0852d59000384812649dc4004be080048b55b1dc81c80801e9500268c81a4080239500707c80120960b8001e06308c0010080075705574c80540cacd40012665b20001e08a2c1300003c8050080138704a3bc800406252c0026048d3000a809c5e0000a080003d08004a90b3b15003612f8a00018080161b0389d080c00867900008080704f00f92080460804681009174807e01f9380026d4aeb40084080166d008bfc800604314800fc08008ad0c7a008048080187f004630814805d12001c208aa0e300005481220bcb48003a,
  0x802a65002aa8801e080004f19ba2c8080080051101afe4831c08011a703e034803608001bb034218800c08003972e13a0800208005938724bc806616457001840825415000c78838c821b300028080113918ace0802a08016330c1464802008010730262348030084e517000074804e08000e32bd3b0803008291590000b0806a080009d05d5f4802c0807303000e5c802462b19c00240800137296d648052095ee0f000030803808000f10112a0800c080061f004088800401c140001e04728c003811e70c010e08007c3019898800ab6b32c005c08012cd035654801c08265850001a4817a080002b078c0080565341e400be0806fcd00067880144dac70001208013070033ec8042272948001608002ab2737ec804a0342f800100425b801342b75c005c292dad4008413b9cc000645b5c800442e84a00048080022d015130801c0814080006d22c940038085337b000064800a,
  0x8006bb17e3f8801a184a84008e14c68800020bd2e400d0080ae8f000204804e0813129000528802a06c9fc014c080021d07e77c813e0812acd0023908114080005903138880280800a93002ad8803e080927500922c80fa08001f30d1cb880a4080071305a1a080f60962055000014807c0800bdd0018fc80180802eb106a884800e0d9e500070080085d0324f08006080008308004a3062125000805da6c001e02e4080096060a4c001890978400ca869538001a02fcec051c14bd5c0046081a1770016b0803201d854000a09398e9000018804208002ef007a04804208009c7002fd0800c1f6188007a49a9d4002408026ad026ee4802a01b77802220809bcb00a34c80d80800f6b080d4c800a084131d000060804260d16400480513b40042038718002cafa7b0003a0800a1300396c802c080e7c500059c8028340cd40012123b7000440885d030000288028,
  0x21c4f40046cf79e00036966dd4008004273400160803853001848808c080011b8bd9f081d408003c708003d1005ed902a00801da50012688016035f4c0038081ea9d00008c808e080395b0196b0801e080046900ae0c80420800b1b01cf508060080387100057080b0080009d6d8a3081620f80bc0006281860008e0800557002a3c800c06c60c001e08080f50002708008b269a0001e04f46c003014f83400300803c010095d4801008005fb6cf24c803c0802acd03c18c80b408010fd008094806c0f02f400020771f8002e0800bfb001b6c800c080d825000d44803c080af570035dc80a80b46cc04bc08013df03c504801a03f0a0006a093de6900002480ba0480a80072481e540240080041b1f5edc802c6aad640060080019908003d700dc65003608393dd000130801c08000e508001af09592900320724cc000a032b80004ec90054000e08003fd0ee3d88024263180007c,
  0xcb6d40006161c00002a0807aed001fe4804e0275b0003008061e1001d908066058a5c000c0800119080020900fa9501d498248404ea141c30008cb049e80040080040f048318800635b53c00060801ad501e420801ea9b9b4008a043890003c080102502b0688044081b49700019080300802b130139d0802208017ff05e38c803c0800035080003b05202d000608060e900763880060806dc3000abc801e08009f500bfa0803008021e9002880803808012c1007c70803c0803c970053688042080a3e100e3fc8042080178d0294508066032a1c00420800641102140806008002a50096808088080022342261080680800f176855e081980a3db00460642930001a490244023a1c57e80004075000001e0804d8300042c800608082d5001bd8802c09412000780802a25085790801c080021d0215e88018080570102c3e8802408055270038408078174b7000b408008cb1e2aa8800e13949c0090,
  0x803835000a80801a0800449010f548004050bbc006e05568804000801645146148803c08006ad13a07080326b87d4002a61d1680028080c8f90017e8805c237470000a0c82a4005c0739fc000436600c0042582a38005008011fb367ca8801851c7a800b80803401010e1880320802c2f00524c80a808003ad15564480b8080094301cdac806008000df080033b0129e5035c8d1c9c0016080092b004350800c08024fb0672a880140b6410001c08015bb04ebe880aa358eac006025d414002e08008bf0a21f8806010001cf16cb7882be081d14010a08015c10091d8803c0800233029f608022802314000c08093ef00207c804208012790bc340803e08109f70026cc803a1b3a50000e080651100329c80060817087001a68806c1be050003c080100f0022b88006212c2400d616c4a000320555c40082080018d111258800631023c004e080015d08a5108002,
  0x366774024c0852fc001408004251f90048076080017f08003a9030b11000814c5a0001eb8db4c00840800709479c6c801608015d701bed080145520b8000a47ca9c00c609c9780020153db80006148a2400360803167003670803408000490316f88024081553f001a40800e08011ef000efc813208d0400084052408029264779c00c6080650b00055880320800853002dd480700800b7b01a25c80d41748fc03c60822f070000b080280820efd0005408006080023b089e8c807e7c1e380008080028300b2b8807e0801b6b09e734801c26d33c0096080020b124ae880200800d0f0048688006080b3e3007e2c801c07d64c0006080006b08001b10a3a8900860800e6b00271480600801e13085ce480100800ddb09bdfc801208011270014888054080041b1e8b8080740800683007c78802a299834003a3f4c50019404d6c8011a0800c9500244c805808012b30ea29480080800b2900cbfc809a,
  0x852cc00f6080856d0018c0822a36a0dc002e023bb0003008badfd00009080321ae7d4001e923770000c066118001008008dd09fb2880360808ba30045548008080c577002e4c8106020bb000180800d85002a60800e080011901581480060803c350227488052080092b13f9d48002034d300028043980003004326001920802923001b84807e166800011c080f2db00083881321a71e4007c0800517006b048008100054004e0856b25000040807c080101f0071288098184988002208be60f0000248104025e44002a0801ee30007a880640801c27002670809608135a90016bc8110084828100013c81cc1d297400480800acf039024802c080026500f01c805a08000c51770708048034c60008205fd84000c13143c0098083466f00016c801e080486b0071d88088039558011a01cbb4003e0802a8b0005a8804208001fd0a9c0480b2080000d08002955d51f101aa,
  0x8008150b2e98824408303df00024081882365d0002e08009252b076480180802e570067448044a4e67c000c11cfe4004e18291801380c9bc8003c2aa480004617aec40038082789b00008c81260802ee700375881b40800119060bd08050083a8e3000190801c0436c80056038e1c00fa080018500d788801a080671f00f71c801605275800bc08001330d868080760801d89000f0c814004fe4400840c54f400520800fd131b0d8802401a8e0009c0970f801f4080018d00a60080b20800209983004806003ec04002c01a3d400de0c31480024201e80003a0895dd10000548054d6e1d400b653f6980006080033b00c9f480580803c430008c4800608d8d0002c0800199022c28801e0807dd500181c807e0803b2d0122e080d20300a404720801fb5086b08803008401f9000078800c4ba4a0001e08208790000e4803808036070010348064,
  0x8257630000848048da5c1400180720b4000e080089f1b80b08048080289f0024e08198080327b003470806a416c4c02c0080096b01aa5c82680d96bc00e401d4b40098080030100d1fc80360817333000368811408001c1952840802e0803d19001c5c801e04f3080008041f68000c080d811000500801803e6b0001c01e4980078080667d001ae8801208432bb00030c80144e5944000a0800a6100a6688050080a5290085488078080042700db8880b8446208070e08170e90000b4802006019c0142080011b010fc880083652a8001602f2d4002608227990009a0801e098dac002808022db0015fc802608649800180fef480088024108004841c38800060800265009f6c805a08028c1000d0880021547440034ccbdb400200234dc0024842a4c00282a7d9400140800647007a6c800c08010fd004d548010080052702d7ec8086,
  0x31fe90001eb4f18c0030088bf0d00003c80c008005c91e57b48050820f540012081c1ef0002308228112520017208174c5001314820a04f188000e9f61fc0024080a14100903480ea02a2f0000401d50800120e282400aa080078bd46e3080946ede88018808004450da278801207d2540042b166d0000408001e700a3688006bf193c0024080317308a534804a091d6b900002080640802197005ec8800876877800760800b23187f2c804e0800c250039c0800208014b700134c80960ff230002875bac0002c073f58009c0806023001c7080543e0518010ea03dfc02041ab77402500834fe10002c4809e099db8010208007e1002794800c08001b1042e3c800a0804ac500499880aa0813c0d001bbc800c1f287400be1299300002080169f1fab9c807cc615e400361702f80012080103d13b294802a08006c50499b08042,
  0x806c3100080c80120801e89065e48832408006a3011ff0818c0807b1700021882702401b8025e1407d400040a5efcb00000c8006080009708001cd0ad7a90002178d24000409ff1e100000c80120846cf7000378802a1a724c00249dcd1c00540800a630a47e4801e08df46500004880aa080024b8bad74800a01ad30002c0818737000098809c2202a0000626726c0016080004f0e7f788078351c48001e08977170000fc800c08016390030b4807807c4f40054be068c00a20730c80048080018500d218805008be1b900006880e408005650505f0800408004430042d8804a40297c004c08000a70800949017ae500560801d23016990803a899274023cb8ad1c035210000136700208152080b8f900031c80541d98640012944ad000281e5be000081b149000364e7f84001608060df000798809c080281303c3c0802a1390a4003e44ecf0009076b7100040,
  0x804a6b00ff8480089ed4e4002a050d8800720805387001e5c8040080049d02e68c80260830180012124c34009092527400244f4efc002a0800199589f58806408045ad000d20800c08007611edcf880ba0aca37300000c801a037d60001e52d05c008a0800af300d51080100727b0007a08040f903fb7480ac080195b00093c8042080762d002160803e0800a97340774801e0834c730000c8806601b40c005aabcce800a60971f402581dc3f404aa08000b3039c7880120800469347a9c800e0249e800120803497015dfc806608009a31936a8802208221e300020480321d51c00004091b38d00001880980374780094080016708006ad00b0a100020800a9300194c802e0813b2b000f00803c08003a11c3518805a04158c003c02001c0054d4f82c0044080229100406c80120800329125c78802a29eb44006c08000890800a2101ab1d0030da01dc00b40807be9002d94800c,
  0x2e8460006a080078b03a41c803e080028707de7080520ad9dc001808014990020dc803c08001cf00d70480187d0364000c08187d900084c801202ea2800604ee5c8000c04f74000180e38b00024080122b01c1888048080e717000138808008789800c00238880178080048b015768804a122414025e0806c970081c880540baaf0000c0ad7b4100000880360ef924004209f658001c0800a8103cf908008081bbef00028080401ae80000600802333004740801208003e500a83c80240800bcf0076bc801808006170cff0c800c080011506930c802a08003dfd37f28801e080095f03534c8008089af7500008c800a03d33800120801acf001b3c8042024210005a080f233000abc8042024a6800de08005ab09b12480302089ec022a0800071080049306140905560804e1900f03c800825b274002e080023900b43080ba5c3604000e2c3ae00028cd9ad0005a,
  0xca1110004e1071f400ac4e9b3400e608051b900a5508082080183500ede4820608001f7012c20819642f24c00120804f2500c4b080080802d4d0b1580806408252f7001068801e0801655000dd480021c2a58000c0feea0001e08263b1000454805a0803661000a30801008004c18371b08036db30cc006822770404062c0898005a0342b4000e0863eab000248805805c9b8003c110670011c0815f670008f880d20807dbf004edc803063f824004608003ad035928805a68055c00dad78ca00078080194500253080760801c27007e6c805a3193b00006b8cc8c000608001cf00a2a880aa0832909000064801248b2c000fc16e6080064080003d080017f3f5701009608000df03672c80bc0413b400d81267ac044a1b0f8800600263a80004085e900006080c997000c0c8048080003d7d62d4802a0800bcb0fb2e0801e024a140002,
  0x800f0700572480e608039fb0072e88004080048b0144308276c6d1c4009208000a701ce408034080684d01ff68801e0800089677c94806e0802dc5004c40805407e54800ba01c354002a0802d89014b70801c08018fd1a85d88014c95270002a08b654002a0801bd1000ba88082080480b027294807808001a306aac482a808016db11e6848238080179b00654c80da1e9920000a080dc5100102c802ca9d114004e5ae098004c0800c1103ce40802408005c916051880da0a1cb400ca5cf31000440800b5d05df28804e08087c70002448076080023900a0e0803e8b3e2c0028080065b68f13c809008000bf013c74805408012b3029ed480142c84ec00180f5e0c001c02547c000c614e2c0024100003b1c0be480f29337a800fc33b9c000100802aeb00072081b2080020900dc54800a08001990de588800c045b10005a321f240024081474f00198c80140805093004754801e,
  0xd835400d402f2e400640dc11c00fe0807fb5001be88034069a50002a31e384008a6d5498003e0801af3004694826a080c203004a388028080003b0fc558809602e7ac007808002b3682cd480666d5d2001d40800c256f916881d012401800a6080061707e48c80121964e800960807a9b003f248050080341904b274805412af64001008000e32872a48036080005302e1b8801a0804a8f0046f480180800bf50144a48028080134320f82c80509dcdfc003008260a10000dc8036ad4ad800409196080006085e22500006c801a77f1c8008a08029ed0c2df4801008006470c8544808a080095900f1808038b662700046025cbc004ad50410024c01a60801f632d09c003c1a73fc01380800409004e9c8006080072700c46880860801127002654801201b4d800480802b6d012568805e01df1c00380fe06c001e0b749000d6,
  0x80713300c2ec80840800083080008b0251bd008a080e97b0015408036080746b00032c81f0ddf7840020228164000625a07800be080249b0b445c80aa1d89e8025c08000f1113220801208002a108003f500f8350008087c3630000348016080115f4d88c0805c1591e8009662ea5c00a8080189d000bcc80ac08159ad0002f4804408035bf029d748030d8a594000c0804639001504804808034630378c4801e09d4d80024080043f2d6160800a0802c87003d148084049d7c00b4081990d0001a4803008001b1080035900e58d000608123dd0007b080f008016bd002b5080ea08000e9012f9c800ea3e0e0008e43212c000602d708008408006a1003bd0805c08007f776dfc881200bdb48024608182350001b481fe08005172936b0812008003d104237080b40ba9080030045ad8000a01eec40014081ace100015480166942c0003c4d0748003808047ed011c48803402ab70004e085a08f0000548018,
  0x1fea6405a414bc74007e08000b508005170259e1000205037400160800d8b0114f080187d30400054080275f08efc880480658980104d91d8001f00801aff033360802a81945c00120800be10078788008245e18001808006070063e8805808096a7001e7880080219b800224cec5400020800c25006760803c085a7130000688060080017508002f50476f90018bdc59800100f0d98001e0801d410101948014080031d0e26e480969d2e980064177f0000a4080ab4d000f88807e86ed2c01ae08008150ac620802a0800209080023b007bcd016e080100f0011708108080028d11dc608002081362700010c803608178c90002b0806684407c00ac45b7fc02be08001bb075750822e0366e40014080022300721c8030049b74001e0800551013ab0800a08000c1080022d012c3d001208017630319f88036da02440042387948001402fe6000180801ddb110dd08048080b0fb000a608042,
  0x225b5400400724ec0032080cee3004118802408047710007708018896f800046080624b00734480d40966d4035a080116900b25880640800e2700f21083a808007550e1a80801a080b6e30061ac8010080025708002cf036f9d006208394750000988010080a6b5002a48806c0801ad70abb1080140412180006042a3400a2080035901218880662518e40010025254005a08018c10023e88060081b9a70002e8800e0811a1f0036448010080013300d4dc801a08000bf03a0e880827980240008762f34000c020c9c00a0080003b049b24802a08076c3001548803008010a3004d58805a080faed000bf4801e08007ed0034f8800807ae7800640807ced0101408002aaf384006c0b80f4008e76f548015e080010f0d0cdc804804e62c00420802ccf00c9c880043f22500050486cb0000608098150011748042080ef450001c0805ed19e74005a1487d0000e08008151097fc80a8,
  0x80020904c1b8801a01f04c0024080008b073db48010915a8c009e09e630003418049800b457648000800800a3102f480807e0805a3b000494838e48c40800564fc93c02fa0802d43011bd8806c36f0b000f008002ddb44ab0800c0505180016dd349c0008080188f0165dc805202ed280044250750001c1ebfb800660a3f74001e08005ab3085b080320800d4f001a5c804c0802383039ffc8006080187f289938808a042aec001208018d708b0b0803e6f40fc000c08055fd00037c80460812cf700051081220803c4f039acc801008004e1004ca481c408055c90003748178080042d014cdc839809053ef00001c8070080043f0ddff480020845361000200800a5e479c009e0800151026e30800a054894004a078748002e080029399a85480120804423006e8880c008149e90018d8802acc291c00744a3ad400043d4d3c003e0800049080017f91b7d90036,
  0x5ee560006c08010fd186a28805a78cfbc000c0800101080011501b935003c09abe3700001c80ba025ff00010118c50013e4b4f14001208004933981908014d7fed8003cbbbf7000d233abbc006438c91c001408160690003348012080026971af28804208013c301213c80240801f390012ac801808000c111e4bc801008000bf0a779c802a9a7d78001e080004705da1480560801085002860803608b0767000034801c08057a9000294801e100002f4c0680803e84cd5400f037edf400a8080359b03b7048018080c0910002fc804095643c014c08119050003d482a006f48402e2080013701e848817408091f9005fe0801c080047f00859880080806d3f006b1880400805281011e088024080064701dc70801e080d6850001bc8018086bc11000024801a35fdb000462a08f40048080011b0148d4800c08007450cce64801e080ec7b001080800608000e5053b2c800204e4d00028080067f00ee2080fc,
  0x22a54010e08000b5ccab708058088c5450000c0808a92016c01ec0a923c000808030bf007ea480308155dc001e080259702d968804c080475d001c508032080ff1d000254803616c840000c01b1e8007c0804a8f0131d080060804577001a04803e081e143000b08806608045610015bc81b60800a39001c90804c01f78801dc0e0f20004c080030500985880789006780062083a9af0001ac807c01b204034e080844100234080ba0800f5300255c80084042c400120800dff0016a8800a17109c00020800517004f008060080001f080002522bf41001e08089110053548036080beb1000ab8803002f2d800040800443025410804a09996c100001c80220849b35000468803c2b60e000206101600042080138b02ed2480660510500006080086900c3c48096a5da7800400452e8004e2aaa1c00a20800283006918825e466b9c018608043330003f0820401e8580044,
  0x8001bb080031d0170ad002608003df00d8588034080154903dd10801408014bd001d3880280802afb0065b88018073e48001e842994001e1875f00092080067f006d4c80280e5344001e1e61800716081c675000214801e043ce800460a833c0072085668005a100001f31b0cc8050025d0c0096080276b0021c88052080033d0056f48018082d6970005ac80a80800dd30024fc80080800a3d0028648048171f2c00302cc89c00303754b4000a2f4930000c0800ef9015e2880086609e800362acfac003408045ef000984801408002f900a8ec8022680b6800ec18607000b80808c5d008fa0800c0825eb5000e8880482735b801a41b1ad002d6096f6c90000248002080044f05b040801e08aafab00008c800a03d770000e5a35cc00a8083dfb7000044801c1545b4000edc745000180800f950124008054449158005808000e308000f10512e9000e,
  0x6881800303d6d78000c080091d006af0802802d9c0002008031390056008018080059f034870803c080109109cf9880a60280ec0044611bf4003427309c00060800b238b15508044d424680048080259d065338806c0800e170027e0808e080406d002274804ad2ab700042381404000c0800f4f1ba52c80128f6650001608052b100321c8048080172322a8a4801a022240005a080004308005290cc9d50256a3eae0005610b19c002804ae2c001208003b308003fb0081c1001a0801e0105ff848048170b4c027a01b16801dc080042d00433080e8080007f08000bf84900100568e7c0c00162271a800720a518c00060801e2b03acc8802c0811c9b000ce08024080022300b2488108085ef630000888004a7ce80000c0800a8b2107c8801806a218008c2388a000120800a63017c84801e0412c0010023b140000c080263b006e28808c080259301da108046,
  0x80019101efa8801e0803c53011e74806008ae34001a0801c1300cd188042080206900076c80123de8800004080c2890033d8801e09a62ed00000c80120800be90038b8804a78394c00a821013400ac080075109714c82a2b561f8007c080015d00d9e08060019f20009008000170dd340814ca7cbe80040080018502dd388024358e6000301cbc0000c8080233301615080820800223080028306bba500f205669800f40801db700b7608042033c3c00080800f6b00220480a6082455d0000c08032080100f0905bc800608043250040d08024080084104de1880e4537bc000f408059f3000978809808040db03c8d8804208001eb0d0fac80820427200066138da400621777300022080008901ad54801e0b74b0006808052ab002ec0804008339950006c0849e9a1ff40072081365b003960801401d54800de23dee4005808041f303d80c800e080074b0ddd70806c080018d0626388048,
  0x47469c000608026690f5c2880020805003001c84804006ea240032080048b00e0e0801814fd100054182a280012080018d0ec7d480a008002dd6f36b480680800959085e148120099cac00420803d1b00425080520802d49006414800c0803cb500609c8182ce10b000ac0800ffd0d0638805c080033d03e600807008001b70964e0805483710801746696300078082b06d0001e0800e04f4cc004c0c2f4c006208000e96ea35880840bafe00076112f5c02960800a97013358816002d1f80026083865700026c803c0281a4000c080064d012c74802e085640d000030801408086ef0004e8804012ae78003837037800f443eb700002031ea401660803d73030cc0803861d710004608ce63b00002481c40244b400820813847001068800e0801085056d2c80044c34dc00980800e4b00913c80700808927009ec4806c070a1c0020021284000a,
  0x800133080023900f2590002025fcc00426409a00004070818004408006d3220ab080cc086831b0000e88046a02dbc00e401de8c00480800b65004824803808004a900f17c803a0818e450018f0812803b660021c0801a05000a18800a05b2e4003805e574013e080031d00fb78803c0312500004080a985008718801225998c00200800595002b5480be0800b15001638801a0800d4f00859c802e08004250568088038046e3802da080064d0374c4800801ae6c023e080efc5003018800608009f59e5b5480b4080531d000c24800c084e1130000b480120840c2d0000d88054085cf9300021080200cc4d0005e38466c0072080080500453080060800c4100681c819e08001150184c88024080008b1f3980802c0800d79001538804c0800407005f10803e05bf040036037fb800420820155000104801208001b10c100080840f7fa8008a080362304a30c809a0800071027750809e080052f002c748070,
  0x1d5b801b4080052701ee4080380800eb700a450805a15661c0022c592c8001e4140b400240802441009bf4802602a36800244491400040081f34b0000c0800c468708010eb62b84001408000a352aee4802e1f26d800261f630c00600b2754005eab5ac0002408001df06c3d88134080388f07421081d80800f430515a0820c0801c2d000ec883060876a0b0000ac8058175ee400320804f3f001478800a080567500e0c48036080019900b7d8801e2c4ef4006c080220304902c804e0442c8004eb762dc001a08a7f69000068800605a5b4006408081df0003848084080082914a72c8008107ad4004e863060004808009f50315b0800c08049d3002228803a04ac0400149456ec005e03d26000ea08009a368951481460248c001900464a000182831d0000e0800a1f01a984803408002b351ae2480360800ae700a800800c,
  0x8005bf00658c80880f9ccc004a080006b164620806086a1a0004003396000120801a0500ba6c8008391ebc008408022b7001304802803b0ac009c07b03c001e08008a500a7a0807e3b415c00da080b3f900853083dc0800b290090d8801418c9500036a86bec0022081205b0019e080022622bc0036955250009a3b2d0401d60801e2b09fd9080ae087cc5500002c8094be35fc004a38034800821801bc0026080017f415bf88048048ae800be062eec00120801b25001458802608002a5045b3c802208002950db1988024086e6750001e080b64865e4001608053830036488036080240503dd0480b61c4b7001240805d6500439883e00d9b68006408003471416608060041fa0000c01f698005a23873400b0b50d8c0054074d14001c0de0e400087f1ac40006080fccd0007e88042080005950b0cc8066,
  0x8004c70120fc82640345fc003808001cf00a31c81540800d8700a22480b623b74800340800bfb07a73080300800d3f0bc7f08144080008b02bc3880060801949230f64804a3e02280018072838001610b864001408001df41d03480120803d970005e0801e01fec4002a0801a4d0126b0800c0aacc800a2218f3c001e6bc5b8003c62d800010008000677f260080f8080003b506230825c0800b1102308880742f5c90005228788c009003549c006009faec00b40800b15031524802c58edcc007208066f5002048802477270000120a6204000c08049e100820c80280873cc007807b6b4000608001850236b88014ca4630001c080028d0fa068822a080bc770001c4817e0802fed005e08820601b1cc015a08019fd076e488032052a240066080035b080ea880040800f1700f570803c0808f3f0015d880240809a55003ed0805a0823f9900012c802c,
  0x802573000eec800a5b9c08046a085e32d000064801602e6c8000808000d308002b307c359001e335b1c0040da55e4001208a5cd30000a88006195c840060093aba900000c800e08001cd080022d0252d100060800a7b0da6d4801004437c002004904c029e1a4c78009210f03c00460801387002358806e0846175000314801608133010000f0813a69693400782d4d3c00f60b9c800040080000b1000013ad400101f426c4b8003a080460100bf6480a8080001f55da84805495720400624b068800d0080341b014d48802a080254f007c14801202f2b000266b3a7400ac080001d08001378c373d0050080205f0267dc801e080055d0093d0802a08010e7000e848082019f38000c080259d0a9260803c0800053080010116c6f900c20803fcd00ccac80c4073554025e080062f67f3e0802008001f707a7a0803008000ad059600801203d5d4000c0800679004f9c803a08000430800067042a510020080280d00fd708046,
  0xd17e9400b40803055002dfc814686ae480124080023b0bae10809e0499e4010608000473055f8801208dda1f00003c800246bd40000c08050ef005fd8803608187c30000c4805a099ce8002804a98800d23e2e6c002a0803805070bc0808c53a8180054453680001008003fb043da08062080328d005edc80b417162c004208008052d3290801808004e1022180818ca3a49800887cbbb800f20801df50109ac81a20800841001d108224151538011e5351dc00243bc61c00188a5e8c00300b4bac00ba08020c3000f6080ec08010c9015bc880a0278a18001e024ad400560fabe0004608006f1006aa480020813a3f000590801208559c10001548030080cfa90007cc809c5d65b4005a08118c9002c2080460822391000144801a1b9c2000b4118d48001e080968f00346c800a10b3780054080009708002410cc6c1003c519a080056,
  0x8019c70075e480120f2dd800ea081016b0002c48042080004704ae80800c08000610f8a48807208091f900027c800e084471f000068801008000d3090d38800e0800043080004914ff75007008000a3080013d1865dd003c2f58b400260800acf0091e88084080037108004a9005c81000c0860bab0001d8806c02e1300028024cc0000c0a3e780026097c8bd00001480a8080dfb70001fc8384080b82d0006dc810004e51c001a02bbb00030516650002a0805eaf0003ac80940802f6f01a81480860807a1500102880c408018d10cdce0800602d1bc002408bc81f00003c801205578800b075734801020800ffb0b272c81748496c400105a00b4001826aa14001e0876d0f0001b080380800a8b06bda080344000003a8f768c01208010030176c480300804a0302d114801e08782330001388006085dcfd00008480240800e170035ac800237ebe00006080044f007a8c808210779000905d0c9000bc35f22801c6,
  0x3a93c0048022c84004e39da4800460807ed300162c80302cea34002ca1630c032408006470b2dec805ac60a18000a080085300465c800208002c51a2e8080345285e8000803f278001637df04000601e2700068080049da5250083360b9ac4015c080195b04682c801002328c005a08495d3000378801e0531e40054d700ac002a1eced0009c08013bb01e6188066086a8af0000cc80260381800046071e44003208007613ad1d080480807d8f001a00801c027678004a02bd1400b2185df0000608003f11196ac80144731a400540808d5b00aa6c80304c345c000ada0e8000480800db7023310803c18fca8000c2cdae0000808020ff00133080100800a7f009db0806804d660017408264d7000478850a08bdc3500001c8076067d58000601cac40020242aac0106080044900e1608012,
  0x80158300b154803c1a48dc003808002e30157548006097310002210d61c00120801537066e58800c08002a50057f08026080098f001e2c8048080134f000f448058080535d00156c806c081e44500056480140827e510002e4800ca98604001e0800455549a308016c9d764001e023658015c0800bdd01cef08024080004304dfe8850c09911000160423e40038b606a4001809b5fc00dc21633c001408165ef0002cc80520c92400096abbf7c002608002a508003fd00ab990066083eb21000044816c08032b7001aac8032083d5290000408022044574000805459c000a629aa8000e081a6e7000efc810805356c002e08079cf00d050803c0ba918000e88fc04000a0802d1d070de8802a08003710cc3e4800e0801e8f0055b8807c0800011080023b5088c101e603432c00bc33d81402082f4ef4012e0800293030f1080be0fea3c00067c5ee80002,
  0x80637100c1988048080be750002288050047438003096cf58002808022030061f8801e080015b00c3b4801e08001e71091408026035cbc0054082827d00059c80fc080940100088c802456db3c00cc080a44d00156484b0082e75900075481ea08001150285c080360802d3b0075fc80020800409cfa210801c0800827033a38803e0800dd5001d9c805808002ef0307448146d788a000060e7dc4000a2943c0000c83fc58000c08078ad000390800817e48000340801c8101f278807408015d7000d70803c32ac5800225c6c7c002c0806e9f00178c80d81827a400060800ef900d8e0803c08002953c462880227e79d4003c08021fb036cb480b01000071872f6c80168eed20007e5752a401080968d0900000c84e8080079f00fd248082080049301f440820005cbc0001c08021d7001548801e08022910046bc802408003050328bc8024080007f0404ac801e080017bcaff8080262f683c0028,
  0x3ab600008080675b0004d0801ec7453c000a0363c00038086450009c0801af3057d78803401b4b000660802635099bf480360cbb6800024e460c000402a2ac004208932800900843bf5000288800e027d34002a064f28000a136974002a1b5cd000840802e250031688050080009d080023301dc990046035e8c0042080079d0b7318806e08008ad6d220c807294dea8001c080261508544080121cc79400180a104c001e0804dc9007f5080bc08008696bc46880a6080d9a5000144802408005cb00cce4801208036bb001b00802608000b508001a503eabd02e6024648054208004a31fb694801e0d76f8002edad56400509883f4004206b0f80004178b60006e01c2f40022082642f0001808054085d6e50001088006080017b00e42480020801ec10a8818801c085c2c700015080500800e4b0de6b0806a08000b31b8364801e089906d0000608024,
  0x8005bf06b714800c07d8fc001e01d6c8001669a47c00a802da8c000819123c002209d509900001880245324d0001a02431400460801807000f9080120800f0d126ce480260802f09000fa0804e02ce04000c0803ba702e52c813072eab4001217b728001e0803b7b0003e4804e08012df00483080140810c810002f8807633279c007e080312107fe0080683960d001ae08012d100d1ac82c0080a0210015ac810608002b303e0e880060ff5dc00bc9eba2c002408e18c006a2dab18006808001754db388801c91896000200826ecd0001a08018080060dae6850804c08035bd019c988008466988000606472400220813ad70007c8800208bcb9d00004c80360cb3a8001009d96e10000188006080048b05454c800c03435c006208243af00014080c00801741002cc084f8080033700b5f0803a08006fb161724828a0800aed0037e8801606396c007e,
  0x9e394001408139c900335c80169f8a1800187ecd9800420ba804001a08076c3001b8080c008000b50a2700808445ad6800940801645296010812e08009233f6c64805e0808e150049c8807a0f961400040abcd6300000c80380d316c001c9e8c74000e0c317800647ead700038059540037e0800a8500670482e2080024bbef00080960968f2b000014801e157e58001c037260000c0e18e8001e05e59c002608000ef98df40807008010f30196e08096068574002a08009257f7fa08008085b4d100005080180801e95072760807c04aaa8000608002a5005d3c807e63a56000680800e6b255110812c237088000ad41384001e1725480050080332500f3588022020b4400362a8928005a08044a500347480960800c3139e5c880240800e713265b081740805b8701eac8822a080090527788c81e0080980b00029c809a0800049080017f115e010122,
  0x8127a9000bf4802a159510008a080019900ac44803e080044f7fb38080a2080469d02bc1c80c60801cf9002150800c1fdba8002842dfc80036079d04003e08010c90056e0800408003ad07d8688158519368051a080421f04e03c80320222d0001c132168003e09ea1c0046080020b5f8f5080540801f3901bb88803201ff9c00160813523000438800e0800cbb022694804c08045d900038480c28c1820001008000c1019140801e08000710800107164bbd008a0814afb001a70807408218690000b8802e0681b400f20806fd30019d880841b62c00010047d60007a68240c001c08003df10dc7c80662199d80008080236b0589a88058235d2800029eed1400ea0800dcd0021b080dc080049d03ab78802c097f0000820800be10a1724843a817dd80214a9dfa0001a1e9e14009a081b7d900013880060843fc0002cce81800040800043070aa08012,
  0x80c32500163c805e089208f000060806008005db205b60810a11464404ba08031030052f8800e08006f700235c80280800089087e7c8044260924001c90557400c208034f100f95880780b38e8001808000590a245880c050aa2800a80d25380084385e500016035fc400060800115027888800208003f50db394800a10f860003c0800bc3009678805a0801475014c9480801051040028080546b0053c4806605f5c8000c1f2d8000d20801003117324804e0800d2d0012c080140d99b8008a9f39ec02702c3b6c002825d28c0012080fee90000f0803e08011c5001364804c080012505bd6480180800dd501785c80480a2818100000c802609a17fd000010801608017ff01b2048006080002908000e50aed09015632694c0008080076d0b479482261385d001c2080028307eb1c8026027280004c080c6eb0004f8801abd8cec000c094e0d900002c800a080183716fb788012,
  0xb60b000420d798c001004bc6c00544f54a4008008583eb000124803a05bb30000208010391e9284801683fd000030a3d6a00012080491f0005648020080034725344480420803a0300c2488006533a4c00a608000893ca6e080a4030c98007808097f700b85883600807b55000a4881928ef4a400461beb08000208014b7004ef4802a06abe0002e08000e508001d3062e45000c08001151c4c04813208002595e8168817c0800577002c3081440838147000088801008007370345d8801820eae8001e0800b6f003fb4802a081761d00010880602800007cfda28803c0db33000080558a00022080004f07d43c80060801b3b0134108114080045d00a5188014080149f00b6c0803a11b26c00380810b2f0053e4800a080121d004188802a43542c00121aaa5000600800409007a7080062359ec004e0800b2d010cf8800c3c04b0002c3bfa28004c08001010c44a080c2,
  0x26b8c000c029d9c00260f6d18007c080029500a8f08024080a2af00e1a88018080316103b328805c080741b009be082e80800b1112d03080ca3a4db40212095e6cb000028803c08c24df0000a08054080576d01afd880460805afd000b348014080011908007db014585002e6fe4d8004a0800137029654802e080005304acb8806c29136001822bf15401a283fd48001402983000a608641ad00006c802408000d308001611076ad00145bfc240012244b50002808019fd097140803008017770010e080680800a67029330806a08000df038acc806820dc640042080319f03b6c880f008178ed00011880d205547400124205c0000a08083a7000d7480020800ed1221b18803c026750003605ab6c0022022080001e0dd91c0006080059f26d3a880860802b7b0a3c3480223eae8801f2080012508006c500cb35022838e4dc016a095375500002080360800fa1002cbc81ae0802f83094fc88014,
  0x8006a1099390800c09d0c800140811ccb0024d0800a080099b04dc1c8012080289f0290b8806ebc2f3c0034080001d0800481127be5002008002811e2ce480060961b8000a080052f053994803e1b47f8001c09f060004e7100f4000e08001c10159b8803c08021dd01eb30803c2a0ce8003008030d1000cf8803408005fb0049b08056066b2c03420ed680002408000c108000c50216f90018045d88006608038cf0016ac805e08010b1015d80800c0801ecb04585880121ea9d4000c080a87d007ecc801e08001076c0b10800c02512800665906c402420800125010b28826a0800b1b053fd4804008002511cf224806008012b9012da480320801d5d0156d080167b561c006e080f2230005488052055a04000e0e4de8000a1fe5ac0086080296f0005f880060804165000d24807c5c95d4004e08270bb00016880481744080314087ef55000050802a0254e4006a08010f10420a8801e,
  0x7e62c00180817429001bac80280800871001cbc80200811083000d0c805808eca40018082e8f70001148146080037300629080ca08015d70727a48152095258000ac8b6a400ba18d9b002ca36f65403ba08039cd0103c8802a080064109ad4c800e08915a3000058800408835000200683f000040b458800061599840008080509f00293c800ca7f624001e048958001c08000ad153c6080920bbfdc00de03db8000223439d4003215d6a8001c0827587000120809266e924002a08000c5080024b013df9005408a1fe9000080801e0c451cf0000048036080636d0058788066081f5370003d4800ca994ec0076080029520acd8818e08061f10006ec8010080279b016a7c87620808d0b0006a880120804cf30022448020c7f354006c623584002a3d8fe8001e0c50f11000004801840604c0006083007700040080460647c4000809a75b300001c803a,
  0x41ff0003002cf30005e080782500024c80924668d0001604f77c000e0b72980018080bd41008c488034080b17f0064508266080026b08002e700675503340807e910005ac818008116770003b480140820bab000ae480161aab5800022ce72400a0080eab900536480600800f59007f2c800616f7e8003c08149f3000120800e086a78100011c80360802fed0024e8808e0933cc019a222548001e9e1094007c0800281011a3c80020800013080065316ee51002a1f616c002413f534006a08041bd01abe08006080002907d85c805c135ddc000c3277fc00ba080128f0016d0806408307ed000078834a0f6ee40052084a3a100003082d61f575c00028b9ea000420951d7b00001c800a34f8480078081aec1000288800c0809ba1001e008050d116e0004857c910002e1e4c14001e05b93800b643a33c00960c12a0005e100000d76d97cc014,
  0x1ad1cc001e2091e8007005ea5800083392780012082742700008c80340803d2d02067c8002652d9800220a4784005408021e9000edc80440803dc1000ba4801e02816800ea08131710002148030080184302a6bc8024080020b0a847c8004080130d0063fc801e084b52f000138809e08b41e700001480ae0818985000100805408015d706aeb880400811f5900010880060800581138b7c8066022b00003c03496800683d8838001c0800f67020e808008080115f01b49080124b631c003408000c50bc55c80da022df000845762c80022025374016e0806a4b019c0880022e17a400a21b91c001680840df50000d0820e210084006c034af402ae066fa00082080007f034f2c818e028a800010815d6000200800649026660801644400c002608001b1010018801209421c00220800049035c4080420802a4f0061d480aa087f9d3000038800c,
  0x80f4030002d080121113e4000e0556f0002808000530800097317701008a080518f0033cc81c4081b4af0007ac81d20800dff07d1c0800c0801fbb04e9a880500831b89000118805e0c576c001406aa44000a0452d0005604aaec00044c50fc01046b0b0400c608a26cd000038802e08002e310779c81fa35f918013c0800013080001d619e01011a080628d02124c8032080152900ddc880100d12c8002a08002950157d4808c080bacb00751c804e420940019602771401ca0a29800034024f78008c086eecf000100801e0ddbcc00100809f89000474806c08084950007ec801e1a9fd000aac3abbc001e080118300ce00800608112cf000b14803a08006f1018180805608000ad37291480460800d87012be8800c0800623cf4770808a69ec3400ea0802b55003af88378080006b023c58817a080e32700045c8002080010f042fe080b402cd580004080ea35006e70801804584000fe,
  0x802e1f01ea0c800408006c500251480540800313005b8c801428a5f4001c0800aed0105cc800e080015112661080040b8bd800020f305c003a08045bb001b90803e3a0624002a08003df03c380804c072a08003e08001eb22969c80a206d828006a0800ce50b880c80a2080091d5fcc10807a0801bef009ea482bc089b4a700006c808c08048b9008b54849e0b387000120a7e1c0046085867300006080060800d8d041e2c8078080684b000a5c800609baa800143e54b0001808000f1011d4080060803f3d05b774801c08132cd000f9c801208001a50641b8802607868c00180bd2fc005202605800a8080013d0966788102080048100765c813804ffd40006274fc800200800083d74ad8801c277230000c11e24800300a82b800500855b0700008883e8081357d002cb88002d6bd840012080017b12ab2080600800b6f2259a08010080006b1e078080720ac2840006,
  0x800fad0488ac801a03ddd8003c08e80ff000050807608001f70ad15480420808acb00c420806208003c79b8cc48066081d49b0000d0802e080020901f7ac802618c598005a080017b08001a50136ad000a0808f1500912080860ef67400fc080052f0494ec825e06c7a002ec0cbe98001a01c594004c0800b2d0b11d4809e08000970800655027681002208fde4004e0801d7d0d9260807a080246b066be480700878fc500015c80741b9f04000a21999000d2b1c024005c7de64c003abce800006c0801c2707c1b8803208045f501a83c8034080254f00e04c8036080085fb33bb0801a080427d00125c803a0262f8001a7bab7c0040072144020433b994051c02904c00da080017f02cce0800ac6618c00c2080bafd001e38803a0802b9700063c806e08002a108008dd006d79001c075a80000e080aac50003448046081d3f50003a8801208002cf8ef26c80260801aa700c1e8802a176144000c,
  0x3224c015405efbc000608095bd001d28801408000830496c0800c1faa6800524a6bec003c080002b0a1d0c80260800053033f4080de08329c50003c4802e080020b37ace8805420dd80006285177c049c03f714005c09b8a8900001c8058080051500576c800e08000c10800265049a01001c0801ca5000948805c08024670141508006082b5ef00006480340803d43000594801e081e79300012080c608001d308005e7013a4d00800802ba90064e4802a449a80000a080022d208b54819a0800a570046788004062d30002c06ff8800ca090009100003c80186337d4001407c80400220800c31002298802c273130006422df28005021ad380442081d861000f54819808026f500099c80320803d21062a70808a069ee400420822c85000b98803c03cbc00024080166900b428800c0811d250002208058080023b08006d3007cb10072051fe402240800347520b7c810c081a797000f3c800c03390c000c,
  0x800bb913945880080205e800d2083a25b00004c800c0800b650015f4802a080c49900107880483fce78004208000e5080061701750d000a0800cfb001860801e080005308001370ba5050014080202d14e204800a080050300b298804408002dd01706080ba04fbf40166080173315cae0807e06f27c001a0800449008630806c0fb828007808088eb001d18813208026c300859480a20ad200016c08013f308e608804a1c957c0016080163d0ea1c88002065954000c045f1400360d3ca0000a080480b002784802a080025701ba08810e01db14019e08001df25566080ae9bc3c400a23c8e8000f008389bf0001e08048080037737eb70803808930d10000e080183a829000100801c2d000c9080200800a3109ff10800c11ab18005a0806917018cc480060551c800ac0801b7f001c2080c20802605023ad480c4025a1c010e08001f30804a881b247680400788ed414008a080052f005030805a,
  0x50e898003a08003a1069834801808030b9042654805002e54c000a080112d0ebbc0812617874c000c0800f3118b1548002086ff230000888066409d4400426a47580270080195b022f288306036a3c00600804177053ccc800408000b305b4ac802008006bb51d5c480040692dc00a8080026b016f5c80a22c0fb8003008055f3001bd880061f07dc001e0800773013cb08072080db3b0002348006080038b183ba0803e098d60100001480f40803ba50047ac80061785900018079d40004e0268d400440226dc0076b1789001b206949400c44020fc001e1ceb880020103ad800820d848c00140804f070021d4803c0376cc0048080013700f7c480d8081013300059c827a1908f001e008021d7006ed080c00800097480c9080541121b8000c0801d9908ddb0802c4ef4b8010e082779300028c801e0811cff0019c0803608005ab0647548016,
  0x8047b1002648801c08001371aacf0803c1b7ae8002a3ccb3400260803d7902f6d881a82f6838003023692800140804e2b0017c0801808017b32ae1b0803a08023510230c4801a72398800520804d8d00164480080a1014008e797688002608016d30ffc3480100949daf00000c80240c402c02ac08103ed0001148146080003b080027705cf8102e64f6e3c007a30b6c00006259d740048090928b00002c800a0801e130016508030080028100dc50801208005a7b792f4803803c254004c5959d400c002616c002002b72c001e08006cd01c148801808092bf001a08805e212934002aa713780090080392f0155e8805008018d1009ce88024092fb9b00004080cc406f1802f20803c5b013af4812206e68001fc39c1c8002604c3840034084a1a900029480aa080404302dc8080ca3b86bc00120802f4b037938800e08002e700923c805e081201d0029d0802c,
  0x4015780040298fc8008a0801c33001bb4802401a8d400840479dc000c09e874001465473400b2080127300d5c08032073ba4005e08291c700036081620802fdb0028bc808408001a323fba4805a08000112eb120801401d1c8003426df30007a10c88c000a080033d018018802c25af50031008004494cde5080aa08053870085b4803a080ef800680942580018040d78002e532d1c003861c984004e0801aff010a20800a72e8bc003e080011b080035b039a3100525578ec000208008bd013c28800a080c4f1000d8c809001a934004a0800f590b5b208070080374f02118080180800191049dd0805c01d99800721775a4006a080ac09000960807a0d947402560802947006cc0845e52dac4000a081c32b000090803208a49b70000ac80960af9a0005208015bb004fec801408091bb0029cc8054043cf40036384800000c,
  0xee47c0084080ca0700452480e6080063d39f85080720801e25001394807c05fae4004a0803ee1007b80804e06601c00180800b7b001afc802e2cdbe8001208000e97cb39c809c06dfd400da0801183038588817e023f340044d41cac05948c65f4001e083abf7000460803c38ff68000a080d9ff004d1c80b408001393d0a04800e505c7000040803481016cf8801a0800d3f003fc480040869509000024800667dd00001e02ce740012080013321aaa080d2244404002a01fb18007488dec0000c1fb178000aaf7c9400740800d696f5ad481ba9980b8018e086412d0001fc8160080009dc32db480360dcef000140802ce9000ad8805a08156070002b4806a080003b080015d140dc1002c74ed08002810be88037a1eb4a40102080045d003d60801632b9bc0006ca2588002a0e8464000801e9ec00180381dc0006,
  0x82328d000650800a19f38c007a08013ff01bc38800408000f11e8400808a0809841007cd4819874d2f40296398590020e0a14fc01100808a490038a4800c08352e500012480a24c76180012080326f00086c80108aa11c001e296e0800860b44dc009408000b501629c806c080452b00be2c80184decbc005c080351d001d5480601426840030080013379f40c80a2c585a000300801499003740803c0801885003d78804c0d09500036099afad000024800c02027400800802239006fc48088080b66300024c803c212c0400305a30e400200800dd53bb7748072080090700dbe0808208739090000cc811403405c02e40811a3d0001348288a2143c003408172bb0012b48050062d64000ab9a900000801f790002e080040f027234801e082d32b00037880a408007eb011c9080240800bfb052088801608000c508d75c8014080438d0006f4804096906c0018,
  0x8049e500119080a01537b000480bc580007e0994bc01a40808c5d0004ec812c0804e530012848126080007114cf2883c008956ab0000a880600800259080030100f7f9006e74ce6c0066520b10001e4d7ecc000a2aea600008393370003603386c00240e4aac001e3e1f2000480802be7014ab080520802fdd003b648026080a0b70012e080fc029378006a0812a370013ec8014098be87000014803016cf3c0040533f3400320803be3040168800a493974006009c1d5b00000c81320b58f003f808000ad080010f192081018a0803b9b00276c815e080ada10001f081000804717004290801202dffc000e080022d08003fb00a4f1000a080112d000f24800208060bb000308803a08003f1c29c34806202c92000721758d40018080269f00077c80220805171012798801a0801f99008204807e8e8cb8004e0279dc003a080005312b178803233c37c005e0806bff010038802c,
  0x20e6c8004e08053990054b4809608000b5080035b060b71003e3ecf6c003c080c9bf000b2481003d14cc007a08011c3002c488012080107304f9ac80480801505000f4c80344f3f2c0012166e78006c080927d00537080301e6d500038a757c0002482f2f8003608506ff00022c8042080024108004e101b0f9004e6e0ee400360f0380001008006f70421e080180802923000db08024a7bb7804a00862ebb0001a88438436dc800100eb728001819bfd800120fd494004a080233508fa108012a2aa9c00060806f65003e008028080029500ae908084080035901bcd8805408002871de8008032080472f0152bc80100369fc001e59fc40002c738c38003c0436900022b77c5c000c080605f000ec4802a0a7040000c081b0e50000d8800e0800f59039c948004082f591000894805c084881700003480043a332c00421a76c000ba4d4b94003e,
  0x805a4d013dd0800808001752c3e608072080184900a55c80664a2b700012080009d0800107017bdd0006982700007008002ef59d8a081020815f40164080422f01ae3480420259900028052f80001408023ad01119880360866851000034804608001511ecf60800e080b52d0041d480243fb22400901f12f4051408028ed09b934800208016d3009fb0800c5ea4b8001008036cd004398804a08003b300a2c480060a67d800342a70b0000c0800e09004ea88026c96904001c275bbc002c0801c8b04dc84803c01f8dc000ca4b10c00220819e8b000108802a08211a50000b4803e88eb78008a080107b01f34c80461cccf8007a08011d7005cec800a0ae3900062032b7c005a029a6800040800a970470d080cc18d308003208305fb00004c801608000b508001cf0407b90110090db8000a080017f049a4c806c49032c008047905403ee08003e502f0a081a4,
  0x80015d6b562c801e080055d0d722080320803f5f018d5480160292500008080f04f00058080782e6eb00042086550f00025480481e292c001601b690001a0c381400960800af1039d70800406a008007a0c51ceb000004805e210e28004a08060e900043c803005da84005a453c10000a0800a7b016a94803e327700004ea50d34003a25cd7004e603ddac012208048130011e0806c0806053009128808e2dba6c00440fc56c000a0800049067a708054080483d025e788032080049d084344803c08018712621e4804c7dabf40176083e4430004b880064d3bcc003602ed900012081b7c1000d6c804e3b60f000a808001b1008a4080a0080a18d001380805a455acc002a46def80186080673100a44c81d0176084025c0804c550034d4803c080094f002b7480480851fcd0000b4804e3a7bb000200802903008b108094088788000c,
  0x800b110c99ec801c037cbc003e0803d0300fc10800c080924100f6288042c2950c00660801039035128804e3a2c44007008549010001bc8002143d5800407ed0f800140801a2d0d5da0800c03ebe80012080024b05bde480360201c80016081473d0001d48326080006b0238c0800a080025f31b3fc8090113274014603728000dc25bf4800f20801105009c8c81b008011a1004244805808008c3b3111480b0084b17900016c800a068160000609263400120873ee900003080120582b400080ac474004c08010e700483c8026886d0800a6080139d006a8c80a4080bb4300119c80d2080019900d2e0800c06dd48003c24df30007e071b24009a0813447000ea0801201b2ac0024086df4f0000fc804808030404e02724fc0084cb91fc000e01e34000f648fcec00640800313016134825808000650800593023335008608634bd0000d0803a,
  0x8924cb00004c80280801b050e4654802a08139270005408030080032b013b608014050f18001c021c00002cb84d880298029358042801b4e800b4080cd57002240801c1aa8880036a9b90c009c08008410021848018080078b02577c802c01bdcc00420c0f2800600a2418003a53298c006e09d951f0000088040080690d0049388030080017f00b5688012399114004208000bf01f7408056080634101c71480120800a6f0066b0803c08168e3001558800408003cbcdd310800211971c002e08031a90465f0809e01cd2400042409cc00500801ca500f61c80ee08001afa09290827008000ef7b56d081aa26d5f400a2080244d0059e8837208dfa5d0000548014081acc001c080013da137248006889218000c0804cfd03e2b0800e3e9c6c006c08010a321bc7480060229d0005408050290169d8802834d658002608066b5001fcc8036080b107000740804e,
  0x6d112400380801949207d3480360d62b000462ff28c00721b75c000661b2f94001a0801915001cc0801c240b28000c0800151080016f0926d100260804807004534806a08006d3073a10801a10000359f5eac80480803001006944800a53d9480030061e1800140809527008cf0803c0bd80800460800095028bcc80120807be9000c18802a08021e901fa0480326532900034080364f022f68801408000bf012e00802408003e524ed38804208089b30005bc803608004bd24413880de080064d00b05486e808006110fd254803205d1780034080003b0f5370800e0803c01002f9c806a080040f0d278080980e5f90008a0800ad9004e34800a080edd90029b880300800a311764a880200800233013628c03c0426d0002a082899f00014c800608001f3434ed0802808000a301f020802a080cae5001be4800c080187f09744c80143b9e3400160826d67000ba080060800599062cdc80301637f400067e3a080062,
  0x8000fb0b7590801608003fdc0768c8008080125326990c804239683000424e311c006c8ec1ec00c4080016f03150c807420f224004e08000f10bb89880ac08001cd0674d0805c06ee18001c080017b08001bb03bc41006e080377f001504804008000e511e47c82c40b01240314216574003669f6f80118080062f0412c8804a02640400722c90e000dc0803029043728801e043d4c0008080016f08001a303eddd0004080138b2e563c802401e6cc005c85126c000c30e8e4001008779b90000b4806c12af14000c082ee71000b04800e0803481018310801e0801db3002cbc803c080006b08001c1082755004e833c00003c08000c5017cf8802a08330c10005e4801208004d53bddd08106080005308003a913071d00420800da316e18082fc244d68049c08005b30fd9b0804a22709c001e199280001808795430000d080160800bcb2d084c80140880add0000448010080010d04185c806612f3300042,
  0x80cca700030c803673341000320807aa1001484804008065c5003cfc80c85fff4400220536580042080112d3949d4801e08007e10021788018080041930eda8803808005e71018d880480809dc3009038801c080026500603080d808234d10006c0816422bc08011208092bf00ab24813453fac4004201e098018008260330001e8814a08016f901be24811a0214a00058080303b00183080060ac7f400d43fd4140066377810003a0801dd713338c806c0500f4000c4e690c000e8bc87000060831f2b00080c80220868e0004e1c8f3c0024080115f0014ac80ce08a6f390000208058039ff00258080664101134083e6d259ec009494d88c000e080792b000250806608005f30053748030a8df1c0006056d58007808098a70037e8803c18b150001807b460001c084d64b000078805401d700001208010250037a4801e01aee00038,
  0x8001eb03101c80660800d79016108824c027320001005d7800006080011501941c803c08008410264fc80422c53f80008046198000a08004190d7fc4801e2edaa8001e08003050070ec831a12762800be28d3dc0020080404500970c805e05049000140c8878006a0c0714005a080201d015480800e0a98dc003473611c00300806f1700138c80ea038f88003c0811f6f00027082c4080031d02eba8812002ef0800668f4a440014080f077000104803c08028ed0105a4803617d89000780b42c00022080044502b02c802a0800821010e788014180100001c9a894800aa084c98b00011c8004080193100404483b6080001f100003d560601000a7f610400145cefac000c080048b0da554801e01fe1000400275d0005001a050007808152b7001420800c08114c100363881ce088f24f0000bc821415fe1c001ab35f10000a,
  0x10e0e000060810efb00292c801608034ff01f7b8800806191800280d135800140800295013060802808000b30289b0800201cf640012080108700b4c88106081d61d000b34805615179000420655b4001c0f3684003e08057c5016a488150080082900368880840b3c30003008005b3225fb08220080018d3123308096099896100000c8006080008b08000e98b1c59001808110830001f88054080012508e92080481c89f0001e0421bc0078080649300210c80084b943c00060800d1305bb38802e672384005c080051b00464c80e21df370015e13d72c00de0800c738094b880f41180b0005408005c90727c880240817143000120804e0fff84004e1fa0b8004a17a614001208041bd01e470801c0c1db8010e060c0c00200805a7f000364802aa734c80010080095fb842c880a20802e0700081c803008004550928ec805c08009770046cc806c29d2a40318,
  0x45d71000d40803b59001c18800c080155f000bf0805808000435ca0008020062140003a08002c510deec804e0801faf0069f0800e07e0d40012028330001e081dcab000254807e0800ffd2f2c58821c142f0005b607d154002a20394000488b215000060800833008bec80260868c7d000058802a080f7a50020bc801608cbc80014080d187002b10800a02334c000808034190038cc8076457f2000023fef6c000c0cc3289000004803c4e185c0028080082901317c803c080501d02f5d48032080043f050da080165c97e4001803ffb400502175c4009008007bb00c3a480420f3640000c1bb8b8006c60233001180800d2b00216083a8084c68b000030833c0800aab125f28803e020524001c7806e4003e0801e6d008918807e0800dbd0036ec8096080004759f600800a0801979011cc480086f01dc0016355e30002a080275f0d0bb4803e,
  0x80775d000334839c08017e1001534801e1da020000606dccc00641800007802bcc803607cc20008c05780803300273f800a2035abc00340804a0300129c80060804a1d0004b08002d63a0c001001f584002a080041b006108803c6d5d80009608004d5010cd48012080016f08002a100e0d1003e0851eb30001f48022080008b141ff0807808003df5a49808036080fe750031bc805c0800d0300fb2c80223f07f800240ae6f000a80800ed1006780832a087398700002480561f3780001e07abb400220800d7900ae0080320e1814003627091000460b01fc0032080010d013b4080102695e0003808041e7001490812a080065b00410481e60802db3000e70804a04cdfc00340851ad3000054801a08001f3276be0802a08016eb0874ac802499a5ec00600807d75000e148054065c3c001e08004c7026c20805a4f7cbc001038bb2400e4021594008a,
  0x4e3b44004e080078b13c8d080e208003fd004734827c34e504008a080025914d1e0805c0800b232159a8803024f5a800780800c890102b880226810540140075854006008003c708004270067950240c81e240040038e2c0048130ca4009eb56348002e0212ac00140789dc005408011a1047954800c0800a63009254805a0800b8d001bd0800c080153700b788803402415000080837f930002c0803a0876cc00261406800010b381a0022a178fe4011808021b3005724812870bab4003a09397290000188048080088300571880547d202003b02e7780005a9c1fc4000c080008308001191f68450004086ce3300009c8002079ec80070075b58004e0800f29002c4c8036080f87b0006c0801e0801a170165fc807e10000290a5168804408043cf003d00802e270d2c00500800287006a648030080103f008bfc8042120ce00010080013900db008056,
  0x8023e30011f0801c1222f80072088c1cd000024811608001191d1f38838a86e7a400a09a803c0024080074502fbec807e08004494a21d0801208003e5005ae480ba046278004441fcf0011a083c82d0002fc807c11f8bc004208001eb008b80806808025cd000ad080361cd97400421180400024026468001808432110000e8807c11f070003c083a53100028880060807057011c94802403fc0c00f60802b3f013f38811c5c67e0005408074fb00047880be48a77c00741c53ac0154433194027683d6c0002c08f6a3d0000588036038e7c007608003ad702150831ab01a3c003608011810b5f3080240801297002ba8804667d7cc001a0b55680058081f07f0000a880540b295000260836b0b00058c80340d16340038237704004008006f700381c803c0ac6bc005008014b1006c2c803a08001af010860802c080f89f0047c8807e,
  0x8000b501ac648078a0bc54009893bc8c003a77b2c000a209b58c000c08003fd037c748024080fb3f000bdc80245d2db40018080696b003dbc80aa0f1f3000162fa864000803d1b4007002504400c0097d3c50000248122055a900336080051b1987ac81e41fe0840066080021d018330802c03dd08002e08001f71d694c801808003970c68c4801a174e68002208008290c0e948006080094303f7c8808002a1880084080144d000c80805a080037701ce9480d60851d4300006080722abc7c00500804a0f00739c80069edd70006008008e900a7308034028ba8006608296870001bc800821b01400c6094c0001a244c7fc001a080174105d7d8801e08007bb00280c802408033cb01acfc8018080a4ff0010c4806c2cc76401385c0144001c086154003c080079f0faa7c811008185cb0027a48046077910002408002cf07ea68805c,
  0xff4240016079ed800200a32d81000008807203628c004808005d10033f48076080006b047d48804a026e34000634536800821f5dd40024407afc0018027714001808088a50001bc8042080298700ae78800e08107e70000f4802408009ef00b54c801601f7e800bc053380001e08516b900023c805208020e7032fa0800e13bc8c00060802f830336088034076b90001a08b0540018aafef400d801a3a4013201dab800040800409005a908042080365300557480300801cf300f9cc8096105780006644fbbc05060802bf9058868818008004bd9a9018802e0800ed10074f480124623a8003608029750101f48006190bf00042323d84008001c8bc004e3a90d000400508500080080438d044330802a1340e4003608023630a147080280801b73092a00801a081d4710009bc800adbf6a8005a0800d1300522c8018,
  0x4c20e8008e0807c4900354c8060080037700903c80022e4f7800360800b65063b0c80240802dd3081ed4800408021dd001ddc806c2af5ac006c0848c67000294806208003f175a2688024080035b13dd108004080092365cbf880140808ecf00020080ca2056d401da080d603005c8880d808011f50204188044590f800064087489d000198807e41273402180802417089c24821008003f53b01d48016080034700b7c0802a080035912b6f480129368b8002a080020985e084800c08009550079ec8060080181d0a38cc800e16ca80005e080095f3f164480ae03184800500a24d11000008800cd289f0009c022bc8000c0805ae50246e0806a7045d4002c04da7400160800ffd1b0438803c080179f001d70800e092ee7b000044805a08000490d0b40803408006412a77b88096083c40900003c81761bfc40058008024af000cc0804208039910009b480980807dad000604802a97562800465e41540044,
  0x1e86ac004808003ad1d4ad4805c0b8041f000004805a0802777000b308010034230000c022f3800500817239001298800a01c0d40002080062f0082c0806402047800844285500026077414004808092750019e480060804a0300b798801c240b1000ea08139db0031bc800c08024b5004b0c8042080a17d0027608012021a2c005c08108cd0014b480840801777004064818408001070800115055d35003c0258b401a6091e3df000010812408007bb178ed880a408005f301d26080b808029a7002f10828808000c7113be080626a1b04002421463c001c8d2ab4006e080024b015d0080061bb614002404347400d80803dab000d8480280bb404000c0848ac00121f23900032080051b8f69d4804608004272d25808014cd02f8004e083188900004c80a00800a4900375c805487723c04b6057438027208002e70099148024a69dd4001e4b6400003c,
  0x8014e709f25480301de05400360854c490000708052080092300c9fc804a08c1e8002a6811f4003608e2303000038809a08075b5000594801411e7bc00d8081bf910004f4802e080063d00fe10803230d0f4013607cec0003e0800ef90ea214805a0801fd3000ef0808206fc9c003c0704940042080110b02d090828a08433f900050c81c60800119018e10802a08013f3000f8481ee1585c0011408117f70023f88010022a88005416b7b0000608003d700b16c8032080166f003020803008003011b4a808018081224d0048b0808208045490294248066082498b000d8080c60801d63011ebc808c0803d9700545c803008018d9002a94801808007cf0be2ec805e08005290064b0806624fc0c005008002bd02a29c8046080014b079068803008030d1009ac880180822705000d3880a80804f0900322880f0080018da16f58802c023680047a1f6d14016808037df04022c80f03ae6ac003a0800161015348801e,
  0x86c5c001008297400a20800047082638801a25d32400480800949b6f74c8058679adc003608001f700c7f88008917d280072080165502e4a480580800f4700147c802608073bd000ed8801678282c027c0826dd7000204809208013450714a081120621b403e4407eec002c0808eeb005134802a08006838d3628803c099d9000900d28b0001c57874800260800611021d7c805485610c00220417c00020024680001e081359b00080c800a0220b00002066674001e39e410003aa32b04016808007bb4a478c803c0804adb025c74800c0edccc00d401a47c004e0800581362e48800c0823f990007c080cc080015d082378810eb7e95c00ac080075701dd6c81b0080125319da3c82d6027108000209570400040800125028a34801808036f700462c801403b0cc0006081727f002d88804208009fd0e269480120800161319fd0802a,
  0x276e800060819eb300045480060810aff002b608018031190002a0d61b40016080032b51f99080c0080408704ee10800e01c6f4009a0bf8e000fc0d26a8047401a7000044080ffc7000d58835ac96bd4000c9fde9400100800b6502abdc8006080d26500018080540802da906c4c8800670d9f400440955f4000613e658004208011a50071248058084a7d900006c80260802fe701b148800c1461a0000c0804d65000a8880040253800036080017b00d104807408001cd28016c80640209c4000c08ffac000eb56390004e0807f63000434801008003a1004a7c803e0c2ee80058033d9800ae080062f1b633c80320804fd9000b78805a70963403a008003df092e148398107ee40028080001308001b722e535003c0800455208e9c80680ed4ac001e080096b191930801cadd6d80002080016f08002ab037e5d00040808f8300465c801808033a301a4548020,
  0x8002a501b360801e70f79400840265d40012069228002a030f0c0012c0228000240863a690000a88060080247d013038820c527de000181db5100022080be790002ac8042bafe8802a80931b801500802be7000998813e1879cc001cdb82ec012004a96400420800dfd3984008056080153d00175c81800bdf82b00000480060805723003ef880220811093000354801e8353c8002c0803f65000bb080400800f3100a170800c4d4a0800246452d000260802383002b64802808147a10002f4800e0800295112f48804c080997d00024080c80802e6f0009d0805e0d755c0188080071f0021f482920800d1f084b40802a17d27c004a0800d2b0d3b38811808a16800e608013df29d1cc81cc090a44002a08000430800185564ff100f0080001f080009d0d02f1005c08003b917fff880660806697000e54800624bf80001c08017e9001728804a5aa4d4001008082f900036c800e,
  0x80281301221c80140800af310e91480a04f614c014a08000e501ad00840e0805a3b02187c800e08003011a64f880a87e8458026408026c3000e50807e080031d04874c80182748ac004030000039bafec80020803f91009100803408000950998288060080098526faa88006081c45f000114804208005110143e88012080269b00066c803c080017b00d17c80202ac66400480807c69003c2c800c085058100019c802208027af003a80803203ca0400160806d0f0002d081d60a85fc00a0080062bd5fbc480321f54a0000c0803037024f88802ea8a7ac000c0802bf300ddf4800e09c23ef000008801236797c002e2ac7080024100000b080008325641100440fe5e800be64e92402c608002390e3d208282080055d00326c80ba14796801863e759c004e082c345000080803c0801337165ea8805e080227f001ca48006022a40004808002f50579908008195ca000640800233059208800e080025f025124802e,
  0x191ef000acb69d78002608003cb008c1481f2470c080088080683b00f108800e08003b900a5f48040c505140044036074003a08005c90031e0800c092b08000202afa4000a130ef000140800f0d00b3f88024b95540000a01c44c00540800089080017f0593c5002a0801e2f0203708120080422901bf90803c08001c10bd22880320801edd04f6ac80decb3db8003c081d2010000e080120ff0ec003411cea40054dba5cc002008042e30034e4824402556c026a0802b8d008af0828a08002e3010ab4801608298d50000f080720801e4901be94801a081eeef0000c8800c081a551000da0802e08324a90000548038080f635001634800a07e24000500800371060a60800a080243d0eba048024081205f0026ac800e080163d00a1c8805a0803ec3010544801cbc0b44005c02aff40096580898002408006ad008570800c08147c7001cb880164ec0e400540804c990292748054,
  0x8068990028908078130580000c08039cd005e888036a1b6b400e20801871007a58802c0809e270008e0802e0800097283aac808408c96400120801e170007f8803008b2837000048803208005f300c82c802e1ef888003c0800a49069fc0813e086172d00009c82b80681fc002a08000a704e48082a008007db032f40812e078c8c00d60ab0780036080273705792480380284d40034085554300003c8044059194001e0907d000fa17f58c00140347440028080069d01d97c8020080061717866c802a4a50f0000c03eb18001802e738000c01d0b0001c347bf8005a8e47cc002421e33400060803bff0103b08066080804b000b4c803e0688b8019e084d45b000074807e08014e7009b9083940848361000078807808043e1017598802ac8e4dc00200992cc001c0215f4008c080166f02fa5c80ca080004709558080360800511007efc8002,
  0xa3ed2c00240808f4b0006e4806008167810006b4805a080286100147080180800ac1004c20802a393c6c003c08006adb4db24801802bb3c000613db98003c0844e00002206b54003a0272b8009697395c00620801d7d157f28803c080019904d3808046080006d1168ec812c3cf60c02580801343141534849e081792d0000f08054518f28000e0384f400480584e4009402012400147c148c00040803109018e9480020815dff000100804e06b8f400649a8c5400380801a87006b8480480800b570013c4801201f8e8000c08078d90056e08036bc714c000a0803401002a60801e08000ad01491c80740805fbd01b40480703502bc0026082ba8f00023080d20800d213068bc802a42dac8002808005cf008718801a081d6401d80800a970562d483020803fd303dae0821c01e02800fc7bbc500028acc0e0003207aa340006,
  0x4dcd4002e0ebab8006c01ff500014080079d005e2880782a8e480016be095c011c081dc350001e483e80800af30bada4801a0802d3b00a33082b20811db500076480060800df3007b20800a08001fd5d6894806c08000c1597fe48048080058f05b464803e09ed080078d3b9f8002816e49800741e92c0000a09bd3c00180808f8d004d0480240801a11005f1c809808000956baddc804008101bd00581480603b667c000808054370066f4801e5f9d38005208665f500003c802aa01a00002a080098f13b62480080841f8f00004c80160a58d0008c0801021004f4880d00b5188000c0800fd90e25608614081f3130002f8805a04b49c005408003fb00478480ba08011d1039c388034082b3510009c08056135e6c002a21c140003c08008db03ced880040800c7700144080a4080011908005270216c9003c080118d047800802e08029ab000804803008000d304e81c8012d2cc60002a,
  0x5c9efc001c1ec7bc00440844a650001f48028054ccc0012080028104bea08014080a3db0018688040080e35f003e88802a2b9b6c00e62fc638001e1052bc0022081f9d30012d881c8975a980140080024108df9880820807c3100078c8038080640901a14480341b320400da02618800460803c5300099c80621dfb1800842e9fa0005a18000135b6f6c824c0b1ff400ba348b200132081028f000b2c8084080970d0002ec8016081bbb7000108805462be60000c0800427005028802c028bb000101637d000660800293044874802639e2e8001c0800257007200805a0cc144016a0801da7008a988054080025f017b70819e080383500089c81f004b1140062080283100353080580e40c000a43768e8019e080345500e7d4809a0d9f38005a13e27c00660801843000f1880720800397004044801a1b3c70003008000f10175908006,
  0x28c2140030029d140016080081500934880386782980022080007f04a16c8092021700003012d960042001efe0004008020c5001020802a09f36c003c080467f00d6ec803605a13800320800fa70028ac803c10cabc000408169fd00039c801a09e9a0f0000108010a430d0003008001751207b08006080c595000264815e031298010203cca4004608000ad080064101a17900420800b7b00d2fc806608002a10b740880f8080010d118ce8801e080715900b44480fc0826d2f0003ac803408009f5159324807e080121d1b0de0800e3c287c004808006b9002dd480221af1f0001408001b70a50388024536180001c0fb418000c02b410004e0800e5d020e4480020800c837997b08006d32a84000a030390004808026cb006c608102080253102592c8012080002b221778805a0d563c003e080875b00b6f884f0181128007e080260b003f84800c08222bf00024c8020,
  0x8002591176848018080faab0005348032103ce8001ebd73e4007208024f7017ff8801e0824641000254804c0467dc00c2b21b7000100f67500032705fac00049fd7f40032080065b0034608042080098f02825c809008003c7068e6480460819ce5000450800808a520003a8e0d1c000e0da030008408041f900b378801208051230010e4802a080075700a0d080120f79e400460808fab0002a080560b1e24002a0800b7b0074e0801608008a50b514c806608010c903325880300800593002d1880200809a2500e4f88024100004f0e4d4080780d057000d60803aa500497480444639dc02bc08037070550bc81be084998008208004693244ec800c080007f0c669c8030080259f016734803803643c00420373e800122a6244000c0800d8101f84c80280804a2301ffa480e0080139f16b69480e4b1be6401f0102e64000c080160700846c804a080160f0210b8805a,
  0x4e53e0002a0470b400160f38a0001a0463ac002247f208004e10b87c001a309fc800280801505047538803612396c0066080a79300021080080800a63002600801008000a30f7ce08066080040f17f7b4802a05db40008002ecc0004e26629c007c0802f11071d3c810e0801343142a10801248725401f2500fe803180806ccb002238805408004cf19c9b08006093984900003c801e0806f8f000348809e08005654ee7f4807c0806fd70002ac807a2b60c000a6083e681000654802005e3f4001008002cf01008c80980800259080049d00977d003a4e2d900048085f1cb0001e0801e08000e30408e4802608148010001d8801808001d300e8e8800608014330f8d34804808018eb001b1c8012061bc8001e7e712c00106dcf74000608000fb0744008078080a5770020d0800e079274001808042cb00068c80ea08174bb00029080ac08233802100800617094c0883ae,
  0x80224f000d74804a0800bb70013a0806a323f4c009803587c001e080015b03a6608040080cab50022e08042080076d007cec812e0800419007880806408004e10036488152080062f9970648054080a0d900bc74803c0801f8501c04c803a0801ecb03ac80806e160b2c00160568f8008a08004b1032364823602e20802640318d0018aa4ca0c004a080214900b5e8807e0800e7d00103c801c07b90c001a0800cf716f9a0801008017770021008006083dd3b00003c8012080421f00387080541c88b800603661f8005c080bb4b003110800a721c4400020c9b7800527e536400aa08004b10086e0804e0800095080033501a1d5001e080052700f298804c08007b5cb9250801a063c34038e0953a00018080008b08000c5715f51006046209000a80800f430eece0803208478eb0000bc84f20803173053888800c085753300014080180800259010e10802e0da55c00482a0e4c00449ad044001e,
  0xacbc001e8081a1d10016108088080020b00a5608006087e49d00003c8036039678000608011c5048f6c80143e65fc006c02fe3c004c0804d510088448018027c3c0002d19cf0007c08265330000a8801a0806a4b01a89c8012080007f04a2c080900800101080014b1bd6a1002e0804dfb00087c82be08298b70005288072593f04011c02803400060807ca300dd208024080011b26d6f88018083fb9900003880460800397007914803c0834979000084801808004a34de9bc8038080135d00982480120990675000020806c09d6e80058080033d057258800208001b1735ba4805e0801d1b0008288042080416b001a7c800808051df00183480de17fea80070080243d012b28801a10cea4010e1f25780040080a5fb0033d8807e08000ef2709b483bc0802f2702071481f2080194504b4c0816663522c000c08089d10002ac800808000e501de0c800408000e3080016f01a93500365036b8002a8cde94008a0224d0001e,
  0x80030512dd58827608003a900d7948006080059500366080082b4dd0001843a7a0009c076918000c084957d00037080160802a25099f24801408021f5000c748010082263f00009c8020080108500268480a808031a90083e48042029fd800a0345f48000808046e500258880de368824021a555fa8018808000610fd2b8808808065c50030488188bb21a800c40808eb1000990800221bbb40004080195104f944800610000470d4b988014070df0001e07a044001e297098003408001850aa9d080420716ac028a0a0c28000608003d700703c800602ef4000660802ce10004f480ca080721100c36080f00800e2f0dfc80807e080021d18f63c811c02a91c001e0803db5019bd0800608a46c003a080149901e6f081142454180114,
]

theorem S0 : RSFrame.seg 52999978000000 52999978997200 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410114514504414515505515545515151015555554514554115145145555551515555155555555555555545555555555555555555515555555145555555545555545555145145555555555555155555555555545555555555555555555555555155555555555555555555555555155155555555555555555155545555555155555555555555555555555555155555555555555545555545554555545555555155554554555555555555555555155555555545555554555545555555545515555555555555555555555555555555555555555555555555555555555555555545555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999977991808 0x0 D0 8078 = true := by decide +kernel

theorem F : RSFrame.finOK 52999978000000 52999979000000 52999978997200 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410114514504414515505515545515151015555554514554115145145555551515555155555555555555545555555555555555555515555555145555555545555545555145145555555555555155555555555545555555555555555555555555155555555555555555555555555155155555555555555555155545555555155555555555555555555555555155555555555555545555545554555545555555155554554555555555555555555155555555545555554555545555555545515555555555555555555555555555555555555555555555555555555555555555545555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999978 * 1000000 ≤ n → n < 52999979 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999978000000 52999977991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999978 <= b) (hhi : b < 52999979) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999978 52999979 RSData.cov b hb hlo hhi
