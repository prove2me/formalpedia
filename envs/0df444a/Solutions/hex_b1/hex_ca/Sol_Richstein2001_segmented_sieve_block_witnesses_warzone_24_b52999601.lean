-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999601
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:11.923258+00:00
-- url     : https://prove2.me/submissions/aa12534b-010d-49a6-8436-3f48e3abc764

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999601. Every even n in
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
  0x5fad8003c0804aef024570805a0bd2940024080079d18cb94800c2396ac003c31e81c0038080378d00253c80ea03c22000100836e1d000540800203ca64003608002cf09c0d0804c52a148003265c14c007c98fb44000e08bcc0001e08002bd007984801808014710033748058172adc004408078850005bc807e080480b003ce0873e1ab87c0078085c5190000348010b053d400060800455048eb8805c0804c210044b0804c0801b5502a978805c080033b0af0008058080232903ff308024091f4d3000048801a08151b50001f480040800b7b03354c801e769dd0001a080363b00422c807008005290141e480020837a35000538801c0800fef001140804e0800d8d0955ec804a0800e7d0528d0801c0801093011ad8804208003a14e91ec80681b296c0028080055700357c80144df78c002e05ceb0003e133b5c000a080534b006ae0800e41989c0064080068508735495e2,
  0xf643000241364f800641c1fa0000e0805c890004dc801804e1e400100813a5900044480ba0801d09030600800e161b54008408000e9080013907222d013008002cf007254803809506af000014803404d124006e080139f1221388048080006b050d88810808002dd0644f880a0295c6801320803ec50004bc83c60fd18801ce09a14c0174080166900de3c800e113a98001e0801d390a1984804834bafc00460812505002d00802c0828015000458809408012bf001980801a17c90c002208003d10e086880606987d8001a0804937011f0c80cc1b6e5c000a01b408001a01e23c001808032c902933c802a081919b0009108018086519500008080f6100003b45518c808e856f68005c998ec001e0081ea0d000e008544172608000608130e10000e4801e08001df085ad0801408035dd0010888010037f080074081959d000a00806c071e2800be080017f60375c8042,
  0x6543c00140800577005d3480280801b9100a53c803255c828000a08adb5500003c80660547f80080080094f31701880300307d8001608002f9012da480120802ea300b448801a0805d9500315480120803707002a20800631dfb4003c0800c73006a34810608001670318308134832bf8034e08001af014084836c0802f7509112c802a081cd29000260803402df1800249338700020080204711af10808a03e0bc003a0803ee1000eb880500800293076c488022073fec004e4340b8000e4d96d4003008ca99700004c805a0e8048001c08003a9c3b04080980800fad004ed0802e0800a31003e04803e081f5230001b8801c101100002a0812cdf002d3c803608810110000c080b40802f09000cd8801e08020b10285548180cd895403720281b804a6080103f06d4fc8082080d5c1000348802a099024000208085a3000530801c43114800420801d99012c9c8020023bcc0012,
  0x8002b307e810801e080069d002634801408006df00260c801c08027d1058efc80b6080040f01f4c880162e23b4000c08030a30126e480307d4084003c080064d012a44803e08005ad61475080300d4e70000c080021d01c9b880420803bad028ce4805e117a98004a12e5b40006084e631000098801c0800d87001aa0801260228c002005d3d4002e0805363000360802008007551c142080042725c8000608098c30022ec80120802a65004f6880020871eab000104801202284000a601d334002c080900d00372480cc41d5ec006c08072b30015a48094024aec0098bd87c40118db8364011c080244d000e6c805a080083f0258888388080373f007e78800c087a500044080ae61000698804808000e3080010f0a13d9017a104c14000a0388500050043c7000224fbf8402060808c8900028080160e052c004e0802051000ac88084068670005a080a5dd001b54806c,
  0x80069d01c0248010083114d00006c805640d030001e0335cc00340800f31002c348078092e86f000024801408001610d9a0c801c071034003c06767400da09ea92100001080e20806a2b00ef9480069b1540001e081ec7f00029480266df5c800400979d8b00001880240800115080016101b4b1005a080b875007104800e0802db3009b60803c086c38001c4636b0026a08024b501ecb482b80507b4027c080da3f0003fc808a0818b93000a20806008012c1001260801a08000e30f7544801203fec80054110860001c048dc8000ed7b37c001e08003470901d080240804bf701038880308518880028b6a7f800c008000ef05a438802c0805dd7000380803a08673690001bc804e0f6f9000260a6f3c005e0807c81002358809c08000130c4110801a943da4005e0809aeb008f40802008000530dbb00802808001c9246d5080e4196b1801dc092390d00001085740800185080019900e8f9003c,
  0x3fb40006c08004fd0047b881389701e800bc02a58000122da6c40034085362700012c800e08002590ceaf8807640a4e400440b0af400120808131005540800a0800c25794bbc801a080229f000b9880180875a8009a08003df020b74800608058b50059b880240849c00012083ad470000fc801e02f22000800801e1710afe08076775d7c005416455c042c080045504a8bc82a6090798015008277b50003d8804225e5f40008080684d002b1c80040829d4006006915c00062c71e000bc3455d8004e0801b3111b354800a0801b6b0009d8802c080062f0398e080180825cf9000d308070080ab0d0051908054423d98000e080044900d054802a081a8a5001a18801ed4998c002aa79ea80048019f8800120826b370000ec802a05eca0003003820000d20801faf001b14812c086297500010c847a08039eb006b5080f60ad2c40054,
  0x800409004098814465af3000180800b2924ee8080080888633000050806c04475800540800a3d0058f0803008113570027b0803a08003d7025f5c80b60504100082080109d00111c803208001750800427013bc901240802b9900c90081c823187000389d9300001003af20007a1cd95c006c0baa040126080020b02916880d8170e580220691a58017008137e30037e88184080008b270e70801e1105bc005c042a0c0010171fb40020c3701c00481c7b9c000a08053e9009828804416b43001d4067d3800160800397138d8c802a01d148000616527c0014085eda7000194802844e62c0068080095908dc148028023bec00300803f5900cef480bc08000b508000e5147665007e080a2950060108022aac67c008408006c501773c85e4646d14019e08000291e8780802eb65284000608007eb02671880060800fb3053afc802c0817d9700022c803a,
  0xad03400260820d2b0000e08006020554005ec827e8003201ff8400aeb39cd800101690980002189b9c002a08001e700ce208028046ef0003808f556f0000208028100001f08000d30b18110048080012508002390eb8c1003e11702c008208006c53b5440804808037d5003ab081828367740040080d549000114801a94cf78006404803001d60801e2500ed4481f24ade60006629e58c003a6aa8200098080ce51001e5082dc02cdb800e40801d87007030803008012730017f08004080a98b005c88806204ba3c0076086118000618371400140224b400220810f57003f60806606f0cc001e085cc80018138d680024059a6000181d8b30000e0800be12f9c9c800a9f3540002c08012970108e882f40800061085a8080ae0804973000cf4801c0800295097af4808a02a3d800180800373ba9678805a080320901e45c80de,
  0x66a08005a01abbc053414d36c00060215a0001a030be4004008008a5002754802a0e49a800180808cc50004088092080585b00268480480800abd003f1c8012086b185000050800c08074b10005d880ac44ece00008080ff0d004670800a08001bb08002f90088750008081cdc50000dc800a08007275f6ce88020da4748005a080327500874480060ea748001e0f9304000c08004450042f48004082598d0000e48042053688003608019150016a4804a16d948000621ecfc00be07041000140afb88001e080c70d00953c802808001f30636e481b2127ad800ae08928e100012480420fc2c80090052e58001008011c5002358810a0800c5b06c964805e08003710042488056080049d03da448040081a6b90000e480421b2238004a08006d386e6b48010091b84006208011150032808060d529c0019c85d478028208003c700429c83e408004690035dc8048,
  0x99fb7f00000c801208007ed2101c88012105054005408017d50c2d0c800e080041b12da50802808070bb0062a080381212100018508c40003604d2b4003c560b5400a810e9ec003608092e70048a080060b1cc4003c39830c0018085694000a08003d701054880540806ee901f050801e0805f650086ac805a089e9ed0000c080200803aeb028780801812d1f00004080010f00ece8845c442e9002340800b110015a882acc08c70001a080b7d10027ac802a08138230002f8801808008270be7188078704168003a0ebbb4001e08008ef00d6688048080559700feb880081b5bb8001e080470500050c8058080070927f81c801408073c1000bcc801e042ec80004087c47d00018080140b279800060a0a1400640fc6840026a727a800461a3db400020c6ae8006c098e30b00001080540801e0706ae9880840800fbb01bfa08102059d7c030a,
  0x1204b000207f50d0004e080016f01a6548006030b78002208017330fb7b4801e08159e3000228805c08027c50088908028080091d01bc6080200800f3100c32080ca036bf401ca08042830074a884a8083afe70002e880a801ed08005a0800a9f00330c8012080006108001370f12c1003608002e301e864801a0804333003b60803c9ccfe8001c083fd0000c0800e5d004d58800202bef4015608079f3003158809a151ac400ec0bc6e400222d9018002c08013ff01f7808012bbd88400180f9b74003a01c968001a05fa1c001e088678003c05dbf000340558480044024620007c0802cff001698801e080ddc500093c803c0bc1fc013e08005090143e885467bf804048216f498004008019b5054ac8803e080006d080007107c7a500180801d9f002c2c800a1cfd280008a6bc98003008003d1005e88803c05f0000016080821f0010bc800c,
  0x80457701df3480b00d495400481d9a7c00fa024b2802d20f040c01541cb2c4010e38df9000ec08006ad1abd78810c0222000048081f99f0004b0800208a2e050000bc802808001a308001e702e70500327a9a980030172e3800d60800f29040b24807e080b0bf00bc70804a080226700f69480420882e2f0000288052080025901256480027868500006bd478c0028060054005001ccdc004608001751c8018803e081f5dd0001c4804c3fbdb4007a08001eb0501e081fe08005510100f48154080421f00065484800800dbd003c0c8050020dd4009402e6bc00320801d09001e50801e08009c70083cc8046a7eba8002008030290061d8801008024cb034d888042095ba4d00000c80a808026d500224480a84808dc0020080035b0397fc80580b71740026084ae8b0001488016080050b01188c8084705a8c0032a017b00028080098501fe6081b80800a1f17c3f08010,
  0x2cb940006080038f01e1008034080047f00c918808411bb9002542f102800060802abb01d32c806a413688005a0a521c00ae08c2c8002603935c006408112cf003e4c8024080056504a46c804a0acef800660800d0f0305bc80c4080004f1d6fdc801408002c5910474800a08260f50008e8808a01ba8c007a08033c10217f0812a5b859401681f7db4004aa268a8000c0801f5102f020807ed5b20401360803dbb00061881a6045994035a05cb4800a208006a1008b1c802861350c003c08038410035dc805c0808bff001c1c803a08002dd4ef9008078080a15300e610801208017bf0e97b4803c04c02c001403f6c400940801d950008f480540809319001ee48042165b2800660800eb901aa548002816f38000c08005cf87c6d0804007fdd00020080028d82f690804803d4c0000c0800a852274b8810c320fd0000c08032b7014dd8801e,
  0x1d119c00241e62240042339b6800280800de7028fc8804413ef100034cdc6980098703c7800d2080038f0d473480940800a970075e4801415d7a400640808e1f000fb480bcca274c04ba01e7b0011010000c1025850806402f238002c0675500030325f7000a20800c250014e4806c2fb3fc0012080040fa8d2708004080128f041f88807e06bcc400181608cc005a08333c1000858800617db1c00080809a9d00fe6c805e084b9e9000030805c883e68004c08000d3a7e2c0816207259400360677d0001e0801aff032afc800e02015800763ab2f4000213091800340fdda00024333d0800020ce87c004e45242801300839eb100022883f208005090201c4804e08003010800305012849001202150c001208200f500031080ca080337900477c801406dccc004e04f748002808488150000d8800e,
  0x27eb4001601bd50000e08df1bd00002c809c01e6f400480809deb0001dc803a080009703b9e8801e08000670376a4805a08051a3000438802a58083c0012080049d006f9080180b3580006c08016d9006d08803c2585d000484c9560004e0800fa7001fbc80060fe2380006080008901b96c800e0800ddb0082308028080035b357d8080324b40f4009602ea50004208000e3089194800a08092ad000c48801a0951f0100001480e8080078d0768fc82900899481000044801e0a1ece100000880cc08037f3030320805208003d7003bac80247b7c44005a080002908004a30936c104fe08008f5088ee4802a08023bf00fff080260800337017b848006bc7328004208024cb0922ac801c08067ab0193a480240812eed002b8c80500801bd700172c801c082d5bd00066c800833da74004008004b10195cc805008011ab0020ec80ba080013d0141b880220816169000114807808014e3256794802661b5d80028274338001a,
  0x801c09000dc88026080046366188c8012ba7f480012080028700ac0480640807ded00735c804a40f618001009f918000c0800f31005eb0806808002f5cf6b2080d008000352e3980808a0b9a3c000e08744bf0000b08394080025902776884a61d342c0040b7d26c006808307ab0000ac80280f01140002085c8490002a880700800c5b165bb880321fde1c0058080a40f0017ac80120801727006a20801408005956eb7688010080091d002bf88056080008901a0cc803608019db002140802208070c700ccb480423b5f9800800c01d801cc3b74e000f8083d043000370803609731c0004080757700357c800222f538005e08014b700239480ae080771b001b6080062fbd4c000e081188d000388800408011e7002b50801203a0d4006c08016eb009a8c808c0c8a7c000659723000189918a002ca0805e4900028c843e08044f901c630800a080f79d00084c800602cbb0004a,
  0x8067cd004efc800c50d95400480819db300018c801a086601300002880180807415000448810008003e520c9e8810e0800f5919079485520800eef1cc15880b60a177c001208029d7002798801c121920022e0623dc00020801f9700c9408054080329f087db880b205cff4004e0800f95206e0880020233a400160899ccb0000a880260802f45000bd480880e193c00500800e6b00b294800a0814515000be8803c08127bb001920802008009f70024e08078080039700c71080121771940060082d4af0007dc80120307b800b4080064d2b8ec0803408001197c89488012080277300087c80080800059061904804e3c03280054044c6000d008008f50cd8c0800e04816c013e0800fa132d7d8855c893e5001460801525001ff4818ac9543000ae047e44003807442c002214f7c0005a080064d3c243c802a9c4668003e0aca14003441a7d4000e0cf0e80010,
  0xde2938006c080685901cee080062eebfc00de08001a500da4880160801607120654804808000a702634c8014080214900fea48058081529500057c801403e504006007227400640803659000dec80b6943a68003c85679000300800dc70044f08010b5f890006208fdadb00001c801c0800067540984803607957800120800f472953a480b00d2304002208025bd07fc8080b416e3a800a8080007107ce488026801154000a08001f340c2a883d4027040006a0fe07c04100800139011da48028080229d016ee4801e081205f002dc0802c085678002a0800ec318392c800c0ec5e4003463849c001808058ff00264c800202c7e00004524e08001a08237430003d480d608023f90a64588092080043fa96a14806608068b10004288034102960000885d330000c02f1f8002e08000c501287c803c0800bb718b85c801e083105d000078802c0812a99003170802e,
  0x23c50001c5a6d080002030d24008a064ac000460802a2f05d66c801a080109310840080340803aa90081d880ae0800e8f005c64801a031498006403a5c000320803143045ac4802a089fdbb00006880120817acd0024a4800acc24f0006201e47c00220800653007f6880261726540172080122900aed88014080b2c700109080a2bb7ec40424080029301b56482120808fef0023c080060801d531000e4802436306400040803d7b00d89c802a080001d22713080de15a1c400609c894c00381df32c00600c9acc005e080649f0006a880300edf480006080077302bbfc801a08013c33246e8812a0837ffd0000cc80604e0d5c005002cb6c0064088b3c0042080032b004bd88044067900003c08773230000388184441d8004b81bbc300006a2f4fc007c20a90c006816c7b400160898a3d000030808008240ad000590800c,
  0x802bfd071dcc80c61bcf48003c025500000c021d68004a08089090032248024436e4400165c5020002408002d72174b8802ccaa8c000ee89cf4c02f008005cb04a8548294240a1c00a0c48fe400080e644c003c08000b50ee19c822e0800115017ac880fc268cc0007802c330007609cd04b00000c800c0800ed50049d48044daf5e40046080fc9b0033a88024071af0001808004bd24a8c08054084cd93000108809673fbfc000603ebe00002095024000a080039708004cd00778900180888b9d000138807e080044300558c804e0817e250021008014080648d00104880721a5da40006081a0ff000638807c080a543001ad0803e629234005e080f08f0003a881560801885007ddc801e080002f04cb308026080017b00c9c48088098754008a080358105d72085ac0cfa98006ecd31d4003a0801ff3018bb8801402cb700070080696b0007b08050,
  0x802a8901df1c80f6080cf650005b881b008007cd126678801408000c1039350806c08005ab0c73b880060b8fdc003003e17c000a09a70d100001880b00f0aa800065af50c0046083c2a70000608008100001339451080960809589000b8c80760261d8024208020c30c8b6c819c080123119c92c8258080013d783b4c80204e5054002e0804c4b00f510805c080020b026ae8803c080035f02bfc0801e3f361c00306f8e7c0084203f3c0016d017f00002085f77700002c806a08743ef00007880080dab58002808046c7006a38802c01fe20000a08003290088ec80fc50e8b4001801fdf4007811442c0176133fe802d0080adc300054880c008008e112be78817a22313c00a20ca63000400b11b0002a080074b011f1c80e6081794b000550800a02c574000c93ef340056a1e3a8008e0806073000e4c805a080124700b748804e080a17d0006848084,
  0x801471000c488030080337f06eb98813e080091d003444805a048468004e08017b9288b1c81641586e403baa5e96001680800be16cca1080040801169017028801a080050b00383c8040a1c7e4006c080014b0cc7a4803c034e54002a08008e100f0908006080134301260c802008003a900f1cc80340f45e400060803f59008e508048080006126d360800808005bf05b93080662256dc000c0803d6f01cae4802e08003d11f51b080b008d478b00007080220866c85000144800c080766901098c80143bbc1c00b8080011b01e81c802432dffc003008077b901614c805c080032900b4dc80fc081ab090000f480b20e448000360330b4024c080042707e1a48204080258100060c82b2514290000221c794004002c33400560802b6d04e7a080185e4770004e4b9bec001e081d2850000b8801c0800cb50014a0803e08d4cc004e0800a750030e8800a02619c0044080cc410001dc8004,
  0x3f70c031c080df33000e4c8368080013d023fec800608001011812888016080827b000fb48014080041b006e8c80a002a2c4001808001f32d9bac81027aa270001a0648dc0040083899300015c803c0801c0902118c801a080023308a470802e0803095000e94801a08001af3aa840801606279c0008c167cc00300805c0f0084dc800a510e1000780806c8f0002a0803c01b798002c62c150001c084f5910001688030181998003c055ec0002402b15803aa0e0e9400c62447a803f0080ba290009c880842b38100048080051b0800737003621004e08046d50119a480220808eb10009c080300800a210634e08032080388f0069bc8030081e8a50002448076080b11900a590802a025314002a080035500eb68801408008f502696080a207e7dc000a080418006019bf18002a080018d013c5c807e6efd180006711dd4000e080201d00713080221a9ea400a2,
  0xb316000480814ced00075080bc030e48001008006d904bd688006080aee3002f4c806c0801a510012cc800297bd70006a9e3acc003c080013708e9a4802cc7e274000608006470843a080160802303012bac801e080085f6536888078b16fa80002252bd4001c32ab6400483aaf1c000e2a4460002a0b2e44000c0804045001c4c80ac080222506a7c48032080678101ef0880360821c070003bc8016080af270001e0836017a7200024080061701024880680b1de8022c080005308000650618f1037808059b3001bc080547ca928002a0800ed114e44c801408009437c8d24801809d12c006a08000a70800277046ea9001a08000a31a60e480486bea0c001008001855135dc8056080b963000178806c174650008a2d5294000c05962c00e20801583000e40802c0579f800dc0800a6728d910801208000830e45ac80a8080088302efbc8002080165507bae88162080008308001af05bcc500b4,
  0x8016cf00b40c801208005f31fdd3080260c257c000a0509d0001a08000fb01ab4c803a080017f1beb9880260800119038e6480160821b9b00009080f24932040006080018d307960800a085746100003c801239a1b800ba02b3ec00180dd79c003e080095505e628812008079010009e880346ceee000b604951c00e208000b308000b5b995510290038830002816ae8000900800d1f41aa20801408003d10079a880064e5b04014e19305003aea13e5c002608c0e23000038800a28319400420986d000380c85a000a0025620004a08021b507a3ec802802aad4002c080a5f7005f84805e65ee4800323e5f9c001c080006b0950c4803e080109d010150804816ff0000060f328c001c02b17c0050c11f0c0078080169300319480c00929d1f00001481a809424dd00000c81b209d31a3000008843208004b101d14c805805768400a2,
  0x3693c0078080204d00273c800606c588004a4b88ac001c08a8f4004e100001f6e454080d417a63803a008028f70013988042037d94000e8726a8001802c288001608088ed00027c801408003a100fa4c804e7761280012be79cc0072080a855002650803629153c05400802d9d001354803c1ede04002a081321f0002d8801e0801b2f0013f480100869e7500012c801e01a040000c08020c50c8aa880060bfc94005a0e7a08002408000df07a2208024302898006c08002a524ca80801a080298307870c800412630c0002ba5a40000c0804f2d01a638808aa443f4004608019ed0009d8802a2b11540012080efe9000c3080981ee0e0016e0800745008cec804208000e9099c8087ec0a3f9ef000008802e0804b070009fc800c080064d1406f480264ee978001008001250152888044080006d080016713dcc1001627693c00240800f470052bc800c,
  0x800fe90029448036afc9a8002e6c297c008a080021d11b248806608002dd02bf148042080dbcd0001688008080042d76f058820a22b424000a080031301d5b080140a29b800465c6cdc000208005cb07e3b88028496398002a1dc0dc003006576c002404ffbc001e04a130000c08dad29000078800c0801655022fe0807a211bd400406d203c000c08520cf00003c80120229b000740d418800280af3c8007208058f1001884800603529800360802443017f648096571590006805fce0002e44d71400540801d950135cc804e0803ad50142808080abda80005a08023350029bc823e08002c50df29080140804fd90012688064080006d021d208110080002f08000b30da74102865fbfa402486fee840012671780002e2423940002080010100f4608058081e64d000090802a080b8eb0024548072029718001a082903300017c8070,
  0x1bde6000086835f0007074865000a4080034706509885507ce438000e0a97b4000c40b514000a0800cbb0bd240804a07d08400580e01cc001a0800ab5004f7880240801acf00218080100320a000020800871002ec4805808032a700137480207eaa44002495726c005407015400281511f4000208021970012f880a0021f18006808009352095e8840c08001512db700804408ef92300003880a6075a2c02900819b9100059c812a0e8d8800380842a97000038801808018c11fdc4880460802af10025a480140c1c15f000004808e845778000808024dd0065c8807e080017f00d3e4802a20ec48005412fec000120800fa70b49bc801655e8700042300000383d63c8050085decf000064800a089b9800300802b4b0018a8805a080ccd10019d4800e0801871000e18802408011a70087408028082b6f30009f082a24c6de4040e158a1000ae,
  0x213fc006e0800dcd003170804c2ed778001a0801b4f039fbc80164a3988001a0804789000784810008009a30e4b94805a060cf0001a080402b000424804eda94a0005a305b1c006408001b111019c802408005ad008cc4807e0800a493cc1208018080052903be508042080366100297c803608000e5080026b014f41001822ac7000500808cad0013f0804208003df084c8c80180800b990c35bc8478089b14002453d20400060800dff45f9d8800e0883ee5000034801e080064d019de0811e080332f004ee483c0082cd8b00078c801a0800ad905bf908028080608501c7a0803c686c58000c0804b650362d080c6080016112bed4803e0acef4f000008802450a68000100304200008583d900066224cbc002e08008db0177788018094d8800a837ae68001208000df08280c817602fc1800060dd20c00363fa8a000ee08008bd018f3c815202dbe000220a1d6c007e,
  0x81b4f100011481a60997000028080739f000ff0801e4a577c00680a2d9c002208011690e50e0802a07155c00ae020d30004a08004a901e9d480dc3c674400961397e800c26f574c001c08000a307b96c80260800fb30053f0805a08003050ddb3480487d8fac0012188048002207844400420814e2d00060080c2ddb0dc02280ee1bc004c73b32401d6080ef630004d8821a080aa8300bd6c808c12a6dc0066b434d0000a1f0b6c00080802ba900dcf480400e55e40014080028399becc80640803277000a74801e08004c1594000801476ebc8007602d654004e03f4b0000e46c9c400ba080d7fb0037c0806a10581c0042082170d0009d881081b02280030048018005a0400a400d4080904f001ffc80f008002870f0afc8486080a64b005ab082640804ad500a948800608004cd065194801caf8684003c,
  0xc47b000f60802fdb0026b480163858d8006c2997c0003c08050a10002e88014083070d0002e0802808028070425708068be2c80002808000711d5cb0803c08003c70479e880060805903000b9480060801aad0520e0801e223434000611a91800d2093cf7300003c800e08009f70345c8800408005fb4611f080aa0d1cec000a0800eb112ae48806008006470169f8816208003ad01173c81a6080055103edc881120c855c0026133e5800300bf9780406037a64000e0836b2f000560807c08016cf005ad8807e0800eb70aaf04802611b3a0000a02832c007a9469b80006079e1400120da3980034081eff7000780805c0cf5980060023c1800060855dc00900812983000134804c0916740006080afa3000708808408076730013508026080125f06f52c808a3a213000823f432c001e080006508eb30807208049d3009444801414ce0c031c,
  0x85d49700004880600806e3b00e8f8800e2f78fc00060802e6f001bd0800a08000c523123480180800db70940ec8032082c9fb000698803c143f3000462305740024b9a83400320811d830001b88036080059f4a3e9c81502874040192080358d018208801c40e930007a0800d4f003de4806412378c002a084b8d1000060802402bcc8000208003e5097f8480ac0802141001224810a8e80c800cc7848b003e8080dfa3006000801e08004090046a480120804261000660801e08330fb00060c8048100000d08000b555b2c500380800bb9001e14801c0cb9f4005008019b10948ac8048088dec0334020724000c05fbec00020c95a8001808a06c30000e88028475038002c080132d001a2080340800acf005238806808021c7001d788022080076d00b3048020081fb0100055c807664ba98002608f8f87000064802808004a3b2247481760800371025570807808017631874808040080028d00f6008068,
  0x80017577bac4801e0271f80042080420500039c80360800cc70044b8805c0800a7b0c90b080040296b8007a0827b95000064800a0f1e00004e7adcfc00500800c7301bd54805a091db00016080238f1059b4812c185fc4001e6d8990024e081fce7000514814e28cae8007408013370dc69081ec44a7a800f608024790113bc804c01d28c005008028750289dc8054080821500037c80540612ac00e242d7a0007208ba421000024806c080be5b005514808027060400f60801343007b6880100800095080015d24358900480800fb3002c58806608050770058a48162188778025a6d135c001608036bb0004f8802a080138b007d4c80240803263092a548054310ddc001e16f9f8005008073f3001a4880061ac5ac00343712140030a25e2c01ac083e83900004c832e08207df00111080746febe800161005cc00da080269f0033f8800608090af00181c8082,
  0x80032900db24801408003d73a8fa4800a08009ef0044e88026080028781665c8024080b2c3000724801808219650000c48064080076104053c802008024c502a92c8030c71abc007e0800683030f80805801e270005c06891800420e2b1c0036c7688800dc084c3cd000150812c022ff801c811d43800e60805c7700538485ee401c2000161ce684004e0e0ce80002080003d080049304225d0012063cb0000407402800140904305000040803c046e2800240800e2700a100804209be94005e4d4240000c0219a800320802d6102626480665648080064468990001e0800c6d00165c800c0801591006264801a08024df000758803c08002dd0262f080041bcaf800e608091f9000434804e02f74002a408758810000a882182a503803dc080015d08004bd00c331000208083b10006748012403f180030080684501dfd8803c08111bf000f5080280806c9101c5c08066,
  0x4ab854000208007eb026c00804e080b17300032c80604b93c4006408001750a27bc809c0547a401da0803bd1013710810ea1ea3400ec13575401a80ac73ef00000c806c41a3cc000201b290006c08009e30145b8801208004a3003afc8018080007f08000d30255f5001e08002dd02db08803627893c000a05608800680edda800780a22ab5000008815a080060d008a3c80c208007f72d3a30805a0800c110f40e4800623bb50003c0a481c5000008805a4cc95400461c1c88006e0801cc90343c48006109df0006a2472b400120800b5d024f48802c0237400016080059503129c804201f1d00036080079f04ea7482e22d402002280aad9000060b47bc0134080bb3d006d3480160803be301c6b0802626e474000a033930004a080d8ad0003dc807001fcbc030608006fb008010809608012230082bc805c0800c072346dc80120c38c80052,
  0x8000e5402fa085a60ace5c00ae0800d13005218801c080002f0800223099c01001e09207c003c021e9400e020fe3c00780800949001b5c81260314b0002adbb08c002208008a554c22880363d98b40018353ba400482da644008a1e0c780020080b2810002d8800408001a30a0470800c08014b10064c8804e05528400060b18d0001e080022d080029501dd2500180800dd5003384803c080175d02525480541febc400260800133080098900c5f90172182d9c02480803ae50010c4818c10de0c000a080002f16762880180804c79008b6880600796f801b808007cf00d2c8809404de5000720c816c001a08001c908002e3034179000408000c51b207080d8088e74d000060800c0800aed046ed8800e080064100567480300c6937f0000048012080001d42c868800408062a5003f608014080008b03ec98805838e42800ce0852f690001ac822608086cf0002a08014080083f0099f8805208c103700003c80a8,
  0x835ce70000f0800208616d300022c801e34d6b0009603a42c003403eafc00725a7cf800060979a4000813abf4007605703000306827d0000208002ab09f1b4803412998400120800d0141eec0806e0801591004a248082080003d080049d0f23a1003208005f308006df003945003a0802a97006588800c0800f67071d9080d208003a1a2939c801e5c6d900090035af000da0800b89005f5c808e0c41a0001a08007d329c4948016080263b05e8c080782125b0003c219168062002109800460800edb068ed4804e219ed000920ae2e4002802ad740014324ea400c4248e5c00260800199021580804030d5000014033da8001201ed0c001c0a31d5500000c8036116a30000808003ad00c8008004b85048001808145d900010880e008b59f10000688010080568004808002cf03cbb88002081485d00103480ee08002d71037b8814c,
  0x57e04002008035c30014ec806008007c300d33c811804db740098084a21b00008c809a0800a6706766880e0080c18b005f98800c080009d01a09080fc080079d55bd488058080130701402880fc08009350056708114080154116b19880022735e400305a298c003408001750c795c802602e85000a001d0d000480800047080010d265f2100666e3c7c00fc081171d00134480124f63680030080037710aa1880b40800dcd55d7f08116080b1e50020a480901348fc010e7610480174108fa00180082882b000b208078080006705c1b08024270b980064da6b200128080567500041081ba0677ac000227c538003a024b0400301ae6a4008a036bd0001808001a301404080801fc840006408253d50001688054083a1c3000450815808003773b0c60849616599c001208044d7014eb0805a083c2ef0000b480140807fc300634c800c080144d003184805a17fc48001c,
  0x8028df03792880100849ccf0001f8801a3c2ddc001e080086910f978800a0800409030264827e06b16803424feb44013c25ddb4006e0634f0000c0802c2300c5a8802808001cd08ba88800e0805633002f5c8006368bc0001c4490e8003285ac0c0084028a1400540800f4d015394802803063c0072080055d0060c0805c080373f010108801e13bab4004608086ef005dc080120805fcf00051c80600823cb10004a4800608023c9129030805022b910001808004250ee9008004080096b001db8802a0c240c003c08003fb01d664808cb3b99c00160801849024f788120080e3390055c881980800d213567a8802a093f6c000208027b30738a0806c973358014808006d313ae6881aa0801475005b44827e08003a90385a880460801ec700a32c801a1833e8002406ffa00010ce5a4000080827343000170800c0803995000ed880a8a8da780046080419300afec80c0,
  0x83a169000048807a01d2640042080bc83000140801c0361680098d274180048080177b0051c880306ca59800960802a2500071c8046162c9000144153e8000a054c5400b60801c3d00198880ba1ed0c401d8076fd400f00dbc54004e0829909000648805608000f10444c480040288e4004208000890471f080500402700162080015b08009a300be3500964084a0027a082af91000054826c09ad8c000608594bf000178804c0802b130010b0800e66152c0036021e48000a45d80c004816041c0062080d2fb0005c08030128fe00028b6cb50003608dbac0044035dec0084020be4000a08017f5029580803c08458b90003788030080017f053b08804205b23c009608001250c4398814a080a8550031d4812608001992b1328800803da6800780819f21000a78804008014e30311e8801408040450015d0803c08030ef0025b88018,
  0x1e1510000c9b322800701bb0b80062100007f01e4c4808204d8500014048ff8001c2048700036aeb18400389797d400280b39f4002a0805bb100d4d0800e0663c4001c080096b00d6a480660800233080032900c091015c08004c100475882d86f510802c40cb3c0005a0800db76b353480060800d21032680800a7cdf7c008603242000349bd138002008fd459000038801c0f6180002a08000610d6b2480020804e050017788010082a52f000078800e08078350010dc803608240cd0000808162138e14002a034a98002e0809ce3007ecc802008019cf002a8c802e0800f070590d0800608017ff000b4c8096087738009608080db002d6c81f20835e79000138840805d888021c0a5de0002c0800f5b0023188036075df4002a38a368001c080007f080029312b55100120800b51010dc480500803703000fdc80840701bc002accb4d0001c,
  0x803029000f18809c08001a3030db080e0092523900001080524ba104003e0800ec3089e1080660801b7300172c807825aa14000608006bb00d138809a080429d00afa480120810903000bd08048131ca0007e0801ff30b5fa482ca10ccb000aab2f1b4006a06df380048080817f0021788128457fd8004608034c900048c8002080628301c228809408024d90db2d0803e172f64000a5f91000126080fa97000ccc807e080004908001bb065839000eb8c894024408170d50004a48006080019129af18805c084bdc9000110800c08b576f000058801e0803145027dac808a5e1a08000a0800d3f05d54c800c0802a89006924800e08002c5410660803c806198004825622803f6080a4ff000acc81aa09dc8800b208001bb0189b4801e09bd180048d741c800cc152eb00006049f5c008c0ef5240034107a3c003208000b3335d2080060df81400280813bc1002f6480aa,
  0xb06ee40232bbeae0000808001dfc61450802205d984000608674bf000180800e080021d00721c8048080065b00d1848012207530001e080be8d003e1480880804c55008f648090080222100075c803e0a59c85000008805a081aa71000194800a0804b85000600803c88f78800620800a9700248c835e01ef4801141a89200030baa0800038bf189003e808001bb06b64080c608007375804dc8020080727100882480400c1824001e6d3548003c080052700fe40805c0803335062b88805a089222b000064803c08008ad00b5048018080410b001ab480060800abd4971e0804008019c708a120809c081f30300007880e0023cc80022086119900009c801a080015118c25080180800d1301e20080be5ead240042081f547000c00801ab1880c001e23249000180800049080009d1704a1002208001c101bf0c81dc14403400300831e6d00005c8016080a5a90015d88008081ee230003f880061bfdcc000a,
  0x5065400b2082cf2f000858800c04e2a0000c08038d702be4880800d8f68004608041bf041424802a07a5680008080ab01005078804608002a500990c802a01c518005a40f8b4008a08006411a973081440800199b9407880600800265034ff8802a08001e703459c806e090afc9000038801c0800011080003dbd7e01002a03dca4003c0816b490000cc82909dcbc40220085533f000054824201a9500034081fe3b001308803008851800200800ed158d1c88064134580001e25d934002608002ef0329d8805408046270029308018020ea0000634ef140022027ed0001e0802f0502d0fc806e4f77380018361ef80070264bb8000e8624cc02e606aa4000720804021018954803c04e1a4000e080c8d500143880c001f0b800040800af3175ec08006083d34500030c80ae085b0f30000d880140801c1301001080641486c8001e0800af10134c48374,
  0x803b8900352880600800ab500226880540311d000022d9acc00b808043ed032e4480600258cc00420804505041e38802c2b112000be98dc3c012601ce48003608002b36d5f848044080006b04f27c809608d338001608185cb0012248042053268004802ff580320080686b00066880b4180000574497080481411c000280800fbb01cb3080060a97b3b00000c8042065b2000420800503012ad4800e064e40000a0643bc0014080940100095c804208000a7043d00803c0800b032e0f18800c200870000a0e8cd4001401b51401060800dcd33ce2883bc20f35003d21880a400420822b2b000778801c29db100098155f2000302836c0001c3b1078000c11e0b00002081022900073c80040ac95c0054098fc3d00000c80140292cc0076082cac500016880324073ec003c1f10e4006618cb000012,
  0x80d12d00326c802e02ce80000c08048cd04819880020806e75002a74803408023a7004884805014220403f0080036d009c7480b2663528000c08005030876008008084170002280006400241ac73c00f2080055d005d80802402067801aa080151f01cd248088088563900003c8072a1bd700068085dde7000220802203e1b400603065f4002a080181d010158801208002a10080f4802ad2e5b00072c6ed0c0036080247d002a00802c0db118006408114f5000660801a0ecb9c000a0808617000d08802008051c100fc58807203d78c014a08002591238e08220c284a0004a08008dd0031fc8114a5cf2c0078081097f00094482a00800a85267f64807008018c70720e480da0428600030081b2950004c0809613b134005e01e198001e047574004e08016e1045600802a08004091c3bcc8066080062f00e5e080260675bc00581847640066,
  0x80040700cbd8801e130a14000608000950183d08016080016106fd44804275fa20005c08559800186fd6a800d2080247f05d5bc80420870771000190800aadfafc001802b9a400b0080bdbb0024f4800a083c409000078803e08029ab0a39fc803c87b17c004607a5c8010a030974013c0859cd700009c828a174f68025608046c90177fc82240800d85001784801208e8951000020805e0802ccb016014804201aca0001e080103f0e0514803619d298004208037a300081c80d80535ec003c1ba32c00080fb294003c08000bf0ce18c800c0e94740040082b0c0078080064d0269dc801e0807d33006780807a19ec2c003c073c1c001c04e54c000c080035f4c1724802608093a700f87880421df24c00600620840076080350900a6c880cc39b13001ac302ac801120775bc00900803c4f0003e480380805f57000c7c80e4,
  0x14af3c000c08009710017f4806677d69000260801741007e1c8058085079b00003c80500803c8900a154807207703000ba0800b930029cc800408001010155348032022cd00042080043f405de4803a02afd8001a08006790023fc8028080d01500018c801e38c9e80006080008373a67c8054045f54003208003cb3c21e0804c160c380066081b08b000e04802008007792ef00c802e0a60e005fc08001c93613d8811e40fa94006e86eb50001008000670eee90806e0808bdb00fe84801c08009fd5bafc4800208ad9410000b880042a7050005c08001e7104ca8803cd7cda000d008000bf080011b046801010a0c247c00420806661000ed880ae5d391c0010080033d04932c80360805e2b004080800803fbf00016080068574f10c8012202da000120291e40030080161300aecc8108080025702b47c80c608000f13e850080a82a0a50040a0830af900007c8088083092f0008dc801a,
  0x803f3701751482583c37d4040a35dbd8003a08010f3007404800e08008271a2ee8801208007cf1e893c8042d24700007e773f74003c080438d0003ec8046081727500270080722c47ec00600803ba5003d148008088fc9900002c80340807ba1003054800808ee9cd00001c806011593c002a08000139a4fc0804008022730027c0804e8e068c003808169e1000134800a080b2c30004e08048080062304d0d0806e7e8b6402d00800925003b7481380656d400660214280040042ac80006080a98b0001bc8024080082905a03c800e0dec98003a0828057000cb48008080023b05279c80360822bf70000b8815c373f4004bc08002a50059988010089ef3b0000788030080062f02dd38800208020ef04db0c802808036e30024548012086f601000030807208002ef0c3ccc802a080038f15e868800667b9fc00085ae9ec004608002bd0800409005c110036080d2a30088ec806008000895b1acc803e08115cf000208800a,
  0x800b6f020acc803e07fe4002e2033d54018002d46c006428623c002a080067fdc97a0805606aedc00dc7de3bc003001c3bc00489c75fc000c5453640002751eb0002e0de3b4004e0801c4f0082688050080018d07d4688004039330000c0942aef000018800e077e040018080139d27c3ac803a0800259071d188018080aabf0001988030080adf5000798800c08005cf3cb010800608441ef0000b4806c08011c301c38c800201e84800460802849007ddc82fa027c4800f208008f901f81c82801ce3fc01b251182000042da728004401ed70002a08a454300002c80940800b23004164806e08009590b19b880b8080629b002268809008009250028f880503771880042080088300214480180a9414000c08028df00634c80720803139025a78803a08012af0737ac805a08000b30800815019b31000808001cd0800269011c61006608019a3084ee480d008120e900288c815c,
  0x8003c748d89083e4080060d053628809c08292330002d080e467b4c800d801c0c8003801e66800f0080002b133468802a08005bf0069c4805a1db160000c114d48009a09e391d00000c80a20800503004470826a080049300cbc480020800061080013904b849001227c5fc000aab6d800024089b57500001880740818f6b0002308012083a55f0002ec804808017bf0260fc80343ed9e4035410ca1c003c080010f018c3c80260d3228001c0803d43002df080440800be1101a6880723e308400c0070a8c0030044464001604510800866e3fcc0034065694001e0d46e80032031f4c00780b3f24001c088808d00006c805c0498a4005a080049301a3b0802a08031ff00316c80280801bc500678c8050806df40102080fb2f0051b882e20828085000134800a0805945003450802a080491f000b04802c0801f4b1199d4809c0a927c000cc07b04004c,
  0x80150503c30c81e218000250865788244b38c80042211c0ec003404dbbc00621f6d5000120801b2f1639f4801602c4c0000e99b00c00723a43c00040080657d0027c0801e3d5f3c00560ef37800220ff3e4002416230c00ec02a87400128f9870002a080427300106480103f8cac00300948ca900002480320b353ef000008808402e6d00058080c487003720808404297800620c120910000048100084189700018c8332080013300eb3081660800a990339b481020801cf3031320807a08b94730000148048080179b000d3c802a058558010207fc6c013e12e73800820801f75011e2c805c0a52d400060b8340003408c20cf00007880020800709017794800608137530000b8806a080328d026514801401aaec001008064f100272480a208015f703f198803c08006110025b08050096fa27000010805a7eb3fc001208001af04f4988184,
  0x80e96900029c801e049c880004080178d007fe080320347fc009c69f32c0078031e94000a0805873000300800e346784000c0d7294001e315970007c115a28002c0d9cc000608cff80000605b3c4001c0804ccd00b304800e09c520004c08027370376c88014ab4de00006081cbc700083c801e080adff0003c880780ad308004c080011507b93080320800bf51ca6748082020f58000204186c00e851c6fc046a046d800096082c3db00077c83be0816249002ce88014074e1000420895c5f0000948016080111500d20080363d3ee4000e080010f02f6f8802207ef0c00140598cc00c001d284002864ac3400680802063031b9480040800e870202d4801e08017c91299a8807eb265b400f0689ba4002c0801a6b03f17c80160801f970c55388026080373f0192c4802e08021af008b2080188177d00012,
  0x804c99000cf480e8080dd5f000dbc801a03773000960800101080024b0124e5000a0807efb002a30810e08161710012fc8036087bb6b0000d8800e5a694c0052081989100052880120815233000c9c801407d66c001e071ea0001e080035942bd1c80043f972c002027484c003c01a4c4000a08003cb0a971080aa0949c6900002c8058080028d01466480120800b51202998803e23d88c037808054f7006b6c8102082afd70000e884080b0ba8016608015250193ec801819c35c006c08005d5004a4c8014082894b000064800c28a00c00120800d2110ed70808a37338400160379b000203a5670002e080aa3b002eec805a080a6cf0059a0800e08003f506a664800a08a8e7d00009080482ff2e00030063f000074074a98002e12939c01f8080332f02121c80cc62b50c00200800209008edc866408000b30800737020b5d002a08027b9048f78800c0800377c479408006080a7ab001fa48068,
  0x87f35700002c80460e6f70003808bd71b000020838408581f50000388036080132700574c802a46b0b8003008eee8000a0800199080c4c80a4081c53b000a9480340675e4005008887590000ac805e10753800060973959000024804e0ea570000c0809b930064f880060800c731a74bc80360801a69002220803802599003822ce31401dc3f1dfc0118c26b140018188f4c0056080021d974eb8801208517df0001e4803a082827d0000f0819a13d42c006c0c0fe5b000004803c082ba09000074804608051f7006000801808023a7081d50805a08002f5d23c24808c13cd8400d824baec0028080064101c4ac80660800c6d15862880120806ac100186c8006129f78000e984f8c00541dc7a4010c08004250ee854804e0c993002d00803463022f508290076370001802b2e0002a0800067080021d03113d00040801e8f00a2b4804408003cb0201bc800a270d68037a,
  0x8000e5640ec0808c08014a10452a883b8028ba800ba080012526415c8078080059505b464800c080010708002d701c045005c73a41c001805980c000c16141c0028080305500a53c801e08422590000f0809804a3000034393a08000e0800139080017f19e5850022080015d2c6c8880200580a8016e0801c8d000d84837236a02800a0d2a8780002089fc4d0000ec818009fafc000a3c9c6000061b474c003c1a4d14011c080208900147481260800859004168806c0802b3f02f80081e008013af002bc08004054d38002401b210000c080210d03fca88030080377f05aac8800e0802c77000e6c801002d99c00365dd290000836734000e208024cb000b4c803c0800191061c4480b435322c00060324f0002608009711c68348078080179f05b6c480a008028f7005bec838407db8c01380800be90017c480503d274c0006080327b000550802a14426c0060,
  0x90780001a0800c0700287c80100800371180a2c80367602c00002080055d0145dc8048025e5c019c05a72c012808004a300b84c803a199cb0001e0819eeb001f4480480801003146f7c806e1d0a88001c01a1f0008c0810d230017a88060054a2800100818c49001248806c08001cd06078080360806ff100a4ac81e2312d70009c137f18001608000710d557c806e0816493000530803a6443940014022ed4016c03bd9c0008adf7a4024c080340f02ad3c80de4734b800d8505568018a43e8040006080017f020ad8800209fed400041bb4540018080124105d20480ce4b08f0001e1c90cc00a60e5d580104527b00000a0800fd3003ffc80e4080039701d64c8140032f0c013208136c70001c0802e0803ae100b784800e02a1d80006201c8c00760810549000390801e08041b700105c803e0812b350000c880ac,
  0x32aa80001808024af055a708060080018d00f030825e254afc0036024fa80072152b44000208010e70ba880806c8082280048020188001826d9e800280801b6b0310c8802c07bec0008e5f138400500875f4300005c80cc08127d300073c82fe08e2877000030801a02f33c00180291640082080026b05b81880600c9108001e809db4000c357b1c000808000a70d564c803c08000efb4698c802a0801051066d18812a0801b65001be480144d56ac0030778fb400104dd024003608008276500d0800c04c60800c61489d40200087ec5900006480180807a5700083c805825c5b4000808016190b6c24800a080009503b35880020eb5ec001608599c9000048802408000652ed5b080e60846d4003ca71dcc00400802051048174808a09e628023c0800dc701d6c0831602aa74003808004c100878c801c08003ad0b56748036,
  0x11e79c0048082e511000164816c063c9c013a17aa90017a08688750001f48070081558900053484eecbc0800028924330001494e128005a41ea140058080a6f1009d2c800c0804ad500b46c800808032d101a4f4803440ac640038080139d02849c80400ad34c00261fa468001c080e005005820804aadc84c0088080010f049d7c8020cc6ac4009606935000b40802c09001258800a0800d010014ac819208001cd011970800601dfc400320318800046093a4400a20698d000a808012710023a08264080094d04d3b883000802ee70016088078080146f0214f8800e135c6400783ac7b400060805d1900a0f0803622d53401140be12c0036049c900060cfaa30005e14988c003293707000300802f81000830800601b974001e1a8e88005e099be9900000c8182080d15900251880280809517000e58803c,
  0x80122306fdec801e080001d08001df4dfd010086080ad3f000d5480060802e850006b8807c23b2f00074023938006c2a8030014e08f15a700006c81040923840186161180009c080253102fd8882ee08017b9003c4480287fdcf4007ebd7da0004e408b040078080085d188c9480a808000437a5fbc804a0800a630039b080969462ec002206594000200800083213e00803409d4e8006c080404501fa4080480c4d7000260800bcb13674480040801357002e748014084939d0000ac839c5bbb8c01c60801ba70030f0804e0800107940d0480080e74240022306c0000625fa5b4000a0319980018033618001208022e104b1148030083c4810004748020080c64f005354802e0803e410008b8800c0800977104640801802a15000120b4c84000c0800b03002f0480720800f43047550809c08004eb0058c8802408008f55e911080c253a61c0006056720002a,
  0x6133000220801efd064a4c805a0800a8b005808811a0800355237b3480260806bbd00383880720802267007c54801e168ce801a42dd1900088081810d000a80802a045d44005a08007c3012b88800e081d4ad00025c8018266dc4001608003b39c900081380801c130cda7085b4080655f004f48804802ae78007e0800cb909eaac801883c104000a08008ef77ede8801a082c52d00035c801e0848a81000398803a080022d02ae1c807e08002f587aab8805a3c530400120800dbd0058e080480800de7001cb080c8c93b800028212fd0000e0822d4100055c8022083565f000750807ab2ed34014a08004c102412881960802f4b000f3c800808000974cd7d480341083e4002a08016b510cd108066080004f08000530ae1a506ae080030101a98880083c8488002e0800ae5003474800255b068001608001990093fc80022b55f8002e03a6740032080120d059128801208010391022a480164c2138001e,
  0x16b09400a6080187f021f78801a329aac003a032b80001e08384c50002f480020801f7b00ff40803c0800bb900fbf8803008000a71572f8809c5ec6700036080fc01000934808a080006710be9084aa0802e0d0176d480900800c89059d34800a06b17800660804087001464803204f0880004080079f55ab508036080050b01eb34801a137ff000400ce670003e08006fd002fe480040259ec00cc0800cf100a194808406417c006208002ab0bd39880b8080082933343882780809da50025b8804008000970f4d28800208008cb07bb7480160be368004e0808be10004748078080016f00a974800c101f64003e030088009607585c00060800a4900488080520607bc00ce8a424000ac1b8a7803560803095000c04805ed71a8000d4080266f002cd8803008012c100dd08803408007376d56f080f8080051b4e082080462246dc00200809a4b0026fc800c200000725dd448066,
  0x81e515000550801c98a5880006080230b00705c802408004450388ec8062081be7b000080808e41517c0032080004f08000ef099201008e18233400480890e5900002480080803c65027b4480ca46179000142ffae8010e08003c713fea481003c218401340800d3d0a0b74801ea7eca80028080c0470003a8803608818a5000024836239c81800349b47e00050080025f43b34081d80e4db0001e31cc2c00320c2ad00010618f90000c04cab800cc0802653009a2080ba0803335013c2c80260576e000242cac08007208009a3007a1480720801183207430803a08014d50169a481c402aab400ee0821b81000078801804dbf8001408c0c5500002080a8081c843001190801c080004308003f103af99006e081d3ab0000dc80a0081a2f3001e3c83c008000950aad848126081f3b10002708014037358000a03e5140030080a4930001d48032095928d000010800c08116950012088012,
  0x1a46a80014051c8000d0080221b03a3e080140800f4d005de8817254c414002a08001eb0800445011e81004e1380e4003c08e796500003c8018080003d08493c80ba12b448009e113fcc001808005bf021f4c8016080760f0126f0802c086db803ae169e6401980638ec017e08004ff857eb08026080fef5001444800402253c0024080245f00bde480180809f7700966c808c4b63140042080fb7d002f9881d8080c88f003228800e0801ea100160c80040809bdd00cfcc804a08003051f898080340801093008ad8803285edcc001c5173ec007e08000892b3f8080420800a8b00162c805aacfbd801401bb24802c40800b9b0845c0802808059f3013230809c07ba38013a19295c03129b1be00004089cb0b000018800276408400c608010f30014f8800a081191b00314480121178d0006606ee8c0048080690d000804803608000352a72a880182898d80044,
  0x800d2b0055bc802401e56400b4ce14a40066420690018808006850034008030080016702ae608016062cac002680c9f800100800bfb0028f880021f447403401aaaec03a8080a5fb00045c80141c85d4005e0801aab00d47080121926fc0002027e38006c080028302acb0801805cd20001c5703a80056080521b0046ac800410c80c000c080a1ed00381c800608019a9002c1080181a7ae00044080074b04bba88214058590008c077ea800040801ff30147f0805408027950085688008084a7790003e8800c0efd40001e10000d3172f1c8060080083f001bec800a0b9490000612506400e623a4780006102df4001808038e1007b948018081544f0000d4809c119bcc029e03fe8802f60801c99066674803008012cd01f2ac806608155150000e0806c4712d800340809521000660800621a6d4002c0805e0701126c800a,
  0x80026b00ae0c806870ff34002a08001750858e0821c374c180412417b64003c01b3e400140824ecb00019c801208001cd022d80800c06d32800340800017a68c0080f0080549d0043e0805a0800a3100351c80360839d43000300803c0800f6b00c13880361cffbc000c080082300309c80800800c25358454801026dabc00500a3f1c00100801ce10056c4804e080030101e0d8808c0800f0d00a450801c080015170e79880300946a8500001880141a1c7000e2c64c14006815d3f4008e01e00000088f2d500090080040982673080340801a7b004cc8801a1ce0bc005a1646800022080269f00d5cc809c10584c000846199c05640819c25001f9c81502855fc00ea0801159010e88800a06cb7c00240803cd1001164802605551000780811237001d20800a08388fd00063c80420248e8001808040f702e1888024080157d0057f0800c07a2380036,
  0x800b574da16c82b20805abb00a010816801a2600006098aec000401aa24009c40a27400060a1448001e08e8fc0036195de0003c08000470408488204118260003008029a703dbc080383cd550002a080040f0dd4148096ac69300136080232f00740480367770a8009008052810003188036045714001a14e0b800060830eb30000f4805412682c007c0231b40024698a3c00e008001f301ed04806a08003d7069510803c959c58000e01ae6c003a15b148001e08005ad10a4b480a808002c528398c8384080049d215f1c801406256c001e045d90007c0807f19002b6880ce01daa400e8080001721bde480a4350e0401d208028810027608018dade70000652f6d400720801d7503ce40805640568c0076140b98000208711eb00008c8012cd2100000c0800ce5006bf880720e282c00a0,
  0x5234a40006063088000c0227600010084e44f0000c080740dabb80012083bdc000a0800a492561a0801a01f03c0036080fe7500040080640800851004788801e0800985001bfc8080080009d030afc807008006d993218483023bde0800e25a753c02ca08006d301b840801a99d3cc004c0802077029eec803cb18ae4001426be2c004208a5bf5000050804608003d70231cc800c080312100078c8050080070929c5c4806608020b1041bc080300800185025ea08028080d48d0008d0804208013430387548002291058001e0804e5301fc848036080efe10042a080cc0801777000f588004537240007e08014a1002ba481506d0d34003805efc4001202dc5000960446840118ae1c2c01fa08002813aa9c0803c08001910103788006080006703d9b480480803ba500548c806c38a734002208000430e6a90802c08020ed0017c8801008022ed001278801a08010c10027c48048,
  0x88a5000100824ff1000e70802c136f1800124edf54014e080026b00b898801802da68001e08002ab006114807806be1401040804f9100050c82860801e49001e48801808046cf01cc688054023b5000780589e0001203da04000e6bbb20001c1c12980098082b8e30000e8826a08030290008a4824c080097103a35480181ff304002408002ab8ddccc805a8361200046a27b3c002a0806dcf00c48080d80338d0006608038c502bf5c80620ba1c000360801af304b9f4808e3cebf8006e0808f4500dc6c801872c85c000a0649680054081034f00021080260806e3301ed348082082345f0001e0801874f67003c00264f00108081b9190003608036076bb4001e0f8c580038022be800b40800101080074b012da100480801c73061f3080a808003a10071808142316f8c0008080259f00b26c80240581bc009a2070300236,
  0x803c350075a4800608006fd3372a08084483bf800820801675004f148048305eec00ba080f017000c30803e043c3400580817fa500297c800e01a1b8004e0b974c004c02b344007e919458009608010c10f59048014100b2c001c082bba3000084801e089e2d5000090804e0803925005064801e0800043780ac8807807bf4800782305c802f60800d4f001454805e0f4d100012087ce4000c6cf744001a04e2800040082a451000300808c081eeb1000f08838a26dd3c01143a682c003c0800d1f0151fc800a02fa60005402a0d8006e080010d0c685c800a03f4c8003c0f50700048080631d0007808086080045d115b7c80944914e4000808002f900940c83100808f1d00ab6c80080802fed062a94805a04e8a800280800e870017b8800207db0c003c08238370006948018080004f07405c808e08000710396c0803c02b638005c,
  0x800b298afea0808c039368001008008bf002aa8808a0800c1101014c81040991fc00660800151a3e08080646ac5480242080fa2100043c80c00ca6fc014a08001af0127a0812cd935c8003c080011900d9d0800c035f68001c08005fb0069008066089903d000024807a5543c0000a035544000608000fb06f36080180713d0002408004630760988138081480100010880020802e93010a84802e0838fbf000438808008040b100585880340800b890013b0808acf3dec01b017b86c0054644a6c010e080078d05920885d80291f8000c08024cd023b1080420805eb7000314801804befc004608033b9002250802602600c001e7574480066048cdc001c080044369acbc800c0800fb5002e5c8044320cbc000a456690003cb25a98000230067c001e0824ab50000e8800a0367d4003008000ef080013710b33d00da08003d108005b3003e9100f00800fd3008d708042,
  0x62c3a40024080c4bb0061f480a6080bd19000180803808069bb01199080289bdfc000860800a8b0dc07c804c08001f3465a148044080103f00f94480340801a7b00099c80a80996a2100000c8006080008b0800097243211002694e4ac0262080783d00f9c0817a0801bd7002814817a080099b18b088836c080023b144300801803e310007a08000e901787c8022080e42b003cd8801465b93000180801c81001340804808c3b4b000050801208087cb00333480d80815b230018448054082c340036236378002a08024f70016cc801c0812505000114802608166a50009b080540809bc5007838802e0807fb5015c0c802066078400340810ca9004ecc801408006f12cbbd4801803215c00de029810003c08808330001188004069810000e080444b004354810803d62400e208063d90080408336080043fd9f404807a2415a000a203626c000608008830076708054024ad8001c083b76100009080420968640006,
  0x81f03700058084e608019ed01618c80040801a6b0a8a2c801456245400303d6cc400840818bf3001e048076025ad00018080016f074700802408003e5027fd880362d3a14000edb88900010078ab0005408006798606b88018080097700355880060c753c000e01c5100010080018d0831f08006047a3c000801c2ec00fa076260006c0802d9d0218b8801e0e2b6c001e13d670003608000a30a3e0c8042080006b080007f0479a100020819aef00019c80a001bc0c0006093f8550000308054080032b007758805a623c0400260800d1f1c0fe8810c080f2b3004590800e08001eb010b34800c02a734002431fb14000401cbfc002c080115f01ee8c829e0801a3f00208881805e3cc801920806917014a248314080619d000a6c80120801bef0e5ee8801c08001370223b08020080051700ae10801608005651f3b2480840fea0c004a083048019208001e708002a10098e50048,
  0x802d8902866c80304156fc000aac62180012086244f0000b4803c0818d31000b7c8026310d60008408006bb05d818800c08000e9038000802804cc50001e7c2d140002083a3730003b08024a1583800ae0803a15002e1c802e429e10001809b1c000f020b4a00042080094d14661c801808001f30c3ffc80420800067080007f029ec900e40800de7018ea0808401afb80174080c91100633083c8083e4110000a083e8064b9000d20edbac003208009eb01e2f880360882e550000bc800a019ff8003006fe8800561190140010081a65f0018fc801808005515711ac802001be2c001808030df033ebc8012082545f000388801208183a900044c8012551390001632616c003e08007610553188048130c78002e0800cbb0d814480720ab2b8006808000ad080019131ecb9002e08007552bb8ac805608008ad54740081440220a802b8080127117e9b8805208001f707a2bc80f2,
  0x3fc85c00a0080260b0057e4801848d3bc004a080b8270073a8807208246b500023c804c56dc9c002c08011c500a23480301c1f24002844af8400d20800083020df080140801d89005398811208000c101ffd4801409ab1c002207c098002a62064c00481a6d840122080033508006170082d1020808004c10c6f6083fc080f7550022c8809c146eb00020019eb000341345c800743be9a000363e9f3c003a080bb0900a14080260cf644002408066d100118c8042081a639001888800408000e9023d6080800808a5b00472080125d910c0072081f1390001d8804c0800d3d074b80805a10000612b553480120801583020b6880420c66fc0042747660002c080006108000a306020900220801f9703b184809008004e10a4874821e0b295bd000008820408002a509416080a8d0d4b000c4080052700562883622676f4013008009ad0030b480060814ffb00043880020810c79004a5c800c,
  0x802e6f00254080060800ac124fb0c8072080017f0800241019c110048083a9ed00004080964967bc001208058f1000a7080060816d27001e74800602a8d80018080069d06854880060803ebd000e4480060800089046cd0800c0849d3f000088803a0a9614001e080356f0072d881c2081ce7f00012c81e00d02b400321d8c60000a080078d0035ac800204fc2800060801cb70fc0dc802a1e50c800ae069b6c02800a79ac004a0214480286080247f0a01dc80320801a691e167880420343b4002a4deff0001c080029312c9d8804a080357b008f24807624bbf80020080023900a2b880ba08060bf0004c4805202fe200050080021d0c64c0800a080080500687c80200801f9901103c80f405a3240162081fda500024080082758d0005a080149f001b9480303e39e4007c080057702e92c806e18dc58012a1b07ec02000862a9700011c820811e014005c080545300730c80d8,
  0x82082100140c800a05f8e000ce0b4b7401680fd1540178314cdc0200080049d0e6c84804e0804d1b0002f880120c1ba93000004800c0824d6d00008c8028c700ec0008087e4610000a480040800a7570e96c8002080007f039b00801ca6f7b8006608000e508001750f291d009c0800e35004c2c80320800359034ee080581adbd0005603a58c0010080e8750007bc80200805293002b3c8046679218004235561402b201f110027c08011c5001e18832a1550640042080099b006360801408003010800455007cd9000c02132000a8d3c07000540c43b80046080acf900044480380807edf00143c803a0f7f3800480800e270bede880260800a6f01306480340808b91000474802a0805a29000a208014080023b006e18800c08404770000e0805a022c3400300814a1d000554801c080313901ea14800e0808b07007448801003d518003c080004908000a32c6821005a08017e900e1b4802c07f994008a,
  0x2ab700048d595400008029b30003008000ad0800653015f1100244886d8012a10598401ec08001b701844481580439640022081ca2100082882a60800d2b027ccc803e2a8660000a0800f4f002afc800208411af0001d8804208062fb000794803608001250800617024279012c08004a908ecc0806a2f376c000e72e150001208024170006ac801e103c70002408010210011c88040021fa8001e01e84c001208000a30334c880f80803ae50019e881d20ef034025e08004fd01cea8819242a9ec0002774370003c01fdf80042080080f002e04801e0855b41000118803a0c2964002c08035d50100e4800a01b5b8000c0800e75030060800633c714001408024df00116c80300801ff302287c80f00802e7f003e5480a6086a1b300006080f0080017b0156008038080393d0009b08018080003b08001af10c061001201b604004802da7c03b203e23801c2118c440008,
  0x81fb6d00125c80040396cc0032081e407001300807e081ec4700026c801e0bf88800947b9a20005a08068bd001fbc8056b6dac0003a08011a71992248026080329901478080220c1b54001811573400aa0f92d802040800107055ab081da080333500e7d4836c01d5e40022080011b011220802a080087115bd3c803c0800a8b1219d4800c0999fc0026036a10001c08013eb10684880140800d3d1586b0800a0800581016b24800208000ef1596b88046080029301019480b60800ed13a2ac080100dd0a000020802351000e24807868f7a40208080008b0249b480480804577000f0c800c2cc6640072080036d0041d0809c08000e301b7f880f07c73b801b8080e4af004748805a080d82f00014c8028023c4c007408002a102d2bc802a08001f301ad28819c0807a6900033081b20803749002a4c8136515ac0000620f55c001a080cad9000280806c08001fdda3ac8800a31467c00a2,
  0x803d19004ae88006081cb2500009c801a08033ad07bad8804608000a308652c80540800fef02403c81861587d800062cd26400180800a6709b5d480504aa0940016020c10005008032590081b080525d7dc400e46c519c058e079e1801c208003ad0b7b0480507bbedc001e01bb78000c10000259723d0c018438b60002408001f701748880181fafd8000608002b300a324801e080046303fbe0814a1892fc007c0b979c006608015910016f8801e089051700003c805c0800139650d34803c11263400060803079017bd0807c08002331a2a8880424ab02c00420811e990044d08068081c46300124080348f2578006e08065ff000b2c803008e5740070080098f20f1fc80900802405023c7c806e080acbd0052c08030080051100d7e084cc08045bb00124882000800d4f12291880dc08002ef165450800808059b100280080dc0800907004b78802c067190003a08013df097b548008,
  0x80048102d804805c08028490ca2748076090b835000018804a2a9704004e48eba8003c673f9000c006a7b002fe0459cc010e08016450033a880ea080050b0584f48020029e0c002e47ca48000204b194006c08023ad030b9c804e08002c5014d1080280e41e000600800d2b0029a0813ebe51d40002080035b00c320803012004000a00bc880010e05475c01521e7940000a0800493176c7c80f808009f70a10ec81ec081574036a50a9300018080004908001d319e961005608413fb0002cc801ea62bc8001e1bac6c0030080378d03a784801c08047cb005c1c803c0e4534011c0888f4012008021e5000fa4801208003f50228d0806c081ec3d001a08801e06517c001008003fb01d004804e080041938d6c0800c08013bb006138801e2e9cd40054080392900b5d4801a209ff0003a080022d324c8480063afb300018080e5450002a080b4,
  0x66998006a21afd4002c080085d0105c4803006031400300611fc005a2ab1380160089748000c0800653004410802608007f74d9804800608007db0066c8809603c5e40006299560000468c11800b013b4a800180e4e18010806ddd8001e7e81d403c65ee1900048080009d0406a080d0080041b078180806e080b43500046c80220a5ba0009c02e578003c02b47000c008005f3003ed080b40421f8005c0f78100084080f731000308805e080103d58020c801e7a811000b608500ed00006480720807fb500034081f00800761d9d0a0801e0801edd0d8cfc800e08001c1080022d016e89004006fc78002008003b3003db8816008303c100013880c608000432cf4fc80c2080010700e488801e740a5c0004080040900795c805606d288001808263ff000a5880720800ab500162480240800a7f01addc8046497ee000060800f0d00113480cc,
  0x80305900217c801e0205d8004608006f7002ebc808408003b3018114801816409400ba08018eb0212a08078212af0003c0800905022f38801208007bb0142ec808619a6a8004c08001cf15825080a284240c00201afd1400160804601001440804e080246b0adc7c800c080118d009da4800e0802ed307d99080246bd45800d83da8d8007cc8388000ea32efd401560800a6330750080e60800b1105bdec804608006d900d27880cc22c8900024080010f00f7f880320800223016db480d608004e10aa6e883f6080689f00f9fc800c08004d51ecb34803e0800427051508802e4dd5ac00243a550400a408000df560654800604ba40005e08001bb8ffc7c800201bf80009608c1a4000c080015d1576fc804e0800bc32a076080180845809000110804e04219c002e081268f0008888060081f37b0000d8800ebe106c0024a414fc003c080015b02ca948030647eac002a,
  0x862fbf00009480549b39d4001e080524b010ac0801c080900d0017e8800808007f7ac54d8800408000672664308014080a295004d68803408ccd33000060803008001d3229500801a08010a300162480a0080089b01518c8038320254017808009f700d05c8020080018508003590362bd004608240d700042080021849f40076080775900225080b09eb6d0020435331801bc080008b1b9230823e08004b1018abc8050081a309000224804c080fa9900036c81c808046e5002cdc802c08063f500a8f4802a08077f3015fe080280814b7b00087080180807a5f00192080960801541001c2c80b45c73fc0044080028108004a3007965017808010e7050784803c04d214006808002cf0aa0d480064a674000060801de100212c80460816211000ee88024080323500db6080080a1468b000010800c080002f080009d101a0900ea080c5510006ac81f00801c550017ac802a083942b00009080140801c1319ec98812002c58801b0080051b038db88076080166f00236480da22b3f8005a,
  0x8055b101c664800a0dd77800260845bc900005c80a0083c9710001d4807804ebf4006e0811183001f0080420b2c1c000a7609380056b50174004c05ad5c0054026a3c006c34c08c01aa0800e3b029d90804a08000df080019102591d017e08008f500bdc08042022a4c04a608e6fab0000508028081b383000d20808a096879f00000c8020080030500c92c800c99f13c000c0806d73009a64804e08848030000808114083e36f000368804008a97f3000018801415be300028080004307992080981829b0001e08001371a1964804c08078bf014064801208001390142c88074082278f000070802808002392022008008080d5b50001f0808408002590855388054080011908001b70699410060080521b00148082440800409250428829c08027b90011c08028564510004e080a0df0013748008072b540004080031d082fec802618cd1000485e12a0011e1d02bc00ba0800773001e9080680915e0001e,
  0x2652c002c05807c0004080046900f62480426ade50005a04c23c002a080d18002ab1aee4009203761000700810d2d0002d080864be74c0046082f12b000108808a8da7f4012806b5c403e20a1f10003008000496a1c10802608018b9037fac80840807d75000f64800ab6f9b8002c0804c33013d90804e0212fc002868850c002008c5a3700001c80a6c92e08007206e1b4001e080092b012258807e6d69ec00f0080582d0013ec8192080340f0050b880564e4c94007c038d3c003808023a7039ebc8006c48518003c080148d0040008004080035f1c1928801408002d701601080180802e5b0162e0815c03126801b0080030500cc6880c60889dc027a080768b0040c8801e0800301008ab4803008011a107b2948044095865d000014803c0800049063a24801c2794d40092049550002808086c3005340800e080080f002adc809c,
  0xe9a5c00360809f950021a08018080469d00ceb0805e080065b00561c8078210b1c011a281490004a0836c47000784807e62f74000c408000fb01dcb8800e08077c5000d6480cc52060401060919380584250610005a0800b51030664800a0807d530017288024279c6000720801ec5017e5c807ea7cd0000360800199206754806208001f301e7d080fabb9eb4011a080465d000dc880061440e4004a4a357800120800d8d2b87ac808a1f285000100800abd00f030802c02760800dc3181e000380729b001d20800175014ab4800c080159701230c801a08cbca100004080224d56ec001e0d1940002408000b308001a30f175900b617569c01ce08001f77f745081560843edd000074821c0800a3900262c802803675c00540775d400e6080721700056881ccb0f55000c2166cfc001c080348b0687cc8002080ace7004ff0805808009591f73408036,
  0x6d8a8800120800d2b08893c80280829773000834800e08003fb09ace8806008001bb1ea8e8800c118f70011a0847e1f000034801008003b9722874802a0801b2f0773b881eca36d70045c0800251009b28819406efb0000602c344001e080a81d000208800c0805bd5004f7080340965971000018809c08005d508006a1003b1100120801bbf00cedc8002024f6800960807441001964806c0800409003e0c804c08840070000e480b008002ab00fd0c803a71b2a8003e08007091d798c80163035700048057360000e024df4009085661c001208004b1bfa680805408016a906423880f006c5d8002808cdf21000018803c12b2b00056081e8dd0002e480ea073b70058608065fb000d14801e08004a9003bb8802c082ac250008308034080d099003ac88068a05818004c085e7b100024080500220a000225b5654000208385c10007a8808a23228c007008004c1112ac4801e0807fed001d88806e,
  0x80051705333880160802bf3003e9480780800abd013b3c8032bd927800ca1dbaac003008007c9007d64803e081ecbf001358806408000bf06b19080380801727241780801638429400320801c19001810804608008f90050648030080504703047480320802b3300e2a080848d5e7800340800151029610801a08052bb000364802a080375d02a2d8818a080025f010dac806c08018f500deb4810208012af04af88802608006119b6014826e083861d0000f08018080103f05fd608090035940006e0f98a400460389e8002a1293b40008080266f00064c804807df3c0036587368065831630800020801df901999c800c0c737c001c080ca09003534800c5b3a0400260499d0002a08002690598f480520800985023bc8802408000530a6d10804408014e7019fa8800a04ee04002457d374005a0802d43053988801a08000c105927c8016021e880012080045500c15c82100cc384000e,
  0x805f0900045c801a7f9fd000840695c80054080268f04da40801008001670230a0804404ff2800b8523608004808954e50000a8801e01ee94000e08009f50386c0802a0817d2b001fcc8054080962f00c46c8004080aabf00018c815808014331d3534800c08006ad00980c809c1e6004018082f18c027603295000ee099e7c00b039b644003c08045f500046c8018080065512c1ac80d003ad7c0012080033708005a7007f6900200801391011dc88016514aac001a080044f00e368804c144690001e0802659002f4c80080804bb5007ec4801c0809ac7001be4812cb8536c006c082bc03000264812605139000440f0488000c083bbcf000110804c17a288032a062964032c08227f500017c8054072a0c001e7a52f8001803d2080006518774005a16809800641463d000562814640018254ad4002208012fd02c0708014,
  0x803dbb014f18809c088bee900014080d205acbc01ba0803ee7002ef880aa080184d0c199c806402c9f400121fcf980030199428006802459800d008001c1026ef88120080050300db18805a080980b004284803243dec000040be99800200803c89001178801039cfd8005006489803d6227cc4000c08051c101a6ac802c1b7d9c0060362ee40024082a5b9000ab4800a080095f003c0080540980a0900001880240800ab50020d0801e08079ab01a0f4808a4cecc00084be0938004a108f640018d959d401000802c77005a84809e0800577059ac880a6080524b003bdc806008006bb027e0480620811aef000638804e0800aa900bb1c800c41e1a400660800cbb1cfbe88042080003b3024c4808a06a49000dc08000a3ba48d881a49cd2300402023214005486619c00840808cab000384806e080050300f8c0805233b5ec003804eb840004,
  0x80017f01f1d4813c08019fd1701b48032080703300bbe88036130514002a08067df007078803042947800421636840006048668004c057f300012251a24002a7ee4d80012080092300360c8042085d757000030802401ba08005c08011f506bb90800608017410220e480ba0803653001490800a0809283003ef480a4373d8c00f410bffc057648000037f01c0828e0800f6b26ab7c8026080c0f100288880be034ac400085fb0cc000a0800be13c06188014080277f021610805a080014b41837c8016066ab0004408e81bd000028800a0805053012f8480200e07dc002453dbec002a080006599a318800c082f1d10003a0803418d3380018081d3510009a8807433f46000f60800683002b3480300826f5100005c80c408024fb008b2c80bc08403d9000074800c03341c000608010a5002ad080360801a4d01627c811408013bb07c2f480a008010790840e480c2080114502fd6880f0,
  0x8010af4cc4b08082043704002c0c51a6f00000480300800c3104aefc807c0801a890a98cc801e08000fb040f2080ae0c7e540066080015b107ef88020099358004208008270df024800a95112000060801c73192d2c8132080279b00069080500838e6d000050805808113810002a080720800823037df4800c2cdffc0320116504004202d46000b4080013758a138802a080082106b554808e080010702f6888044080286700314080a2080204d0abf7480060800ed10239b081560800bfb0014848238080103f0013ec80840391140048081780d00072c80420800e1d00ade8801e29da740012790a58003c03e6a000ce08010510276f4802408002510327bc803c74e154003a0826c81000210801a0800e35087fec803a34bf78008c080541101cf1080d803272001e408000ad080055d023629027e080045d0585ac802a0802c170018b8801c08013ed00555080140802e33013268802808046450026e8803011902802a2,
  0x298574002a08001fd0dc9a080100537c000b4458dd8001e080abfb00912c801a24b5280064646f2000cc457a28016a08002ab016fe48046080014b0febc8804a080003556339c804c080006b080008b02592d002a17dca80026029b1c009497cca400b07742a40184034d9401280956e51000034809c9c3f2c00360332f8001011c77800421b7ca4030e081878007839d648000c080003b080017b056d7100280804327034a40803802c51000ac1bc108000c0738600008081daf70015d08058080220905da2080e002f420012a12ede40012080006b08000a70680890062080332f0025048010080220f0c85ec80f604d058027e0826add000fa4802a08216b900057880127dde2c02200813e770000cc813e080008305f2f88032080e84b000ab4800a4416f000200812cd90000d08006513e24000c1000017a0e9ac805a080f827005b1880e4,
  0xc97b000b408146a10002888014038e60002201d8ec00b408054130374f4802a0800b1b00222080382e2250005a098958f000014813e3e4740021c155df8025e024164002808002dd10923c80ae2dcd20000e0800ffb0520dc81563e7238000408000a308000e34fe9f10002080085f01dc2c802808001150f3534802029a1ac00b208009710699d8800c080049309e4c081dc0a5aa3d000008802445cdc000040800e7d4441388006080106900264c80502252b4006a080a6df001f68802a031ee4013208000b3094800837210692c00ea08019b10828d8801e0800e7507751480443d47c4004628021800740578b001c80800b9378cb80800616a0bc00181ae42c001808c7ff300007c800408010fd01823480de79fcb0002c0818f2f000b9880600800761012ad880b808005db0895c88006080649300096c830808001335c0a448028080594d015e64800208011ab0079288012,
  0x20d84000c26ec7400200916ff500001c8084080107900bb3c822e0801051001150819608003771170e4816e34e2b8021008623cf0000d8804e0800137080025100b7fd000e0802e9706ed5080a00801bc5005bb080da0801855001f84802479369c004804b9c4002829d2f400140a931c000ad083d8003202bda40046080011b01b46880120800bf50022a4809602683800d829a438009e375664004e0805b9700037080360822a0500007480a8080352d006b54802e230e6801b80856e61000068802e080671f000774802606c320009c081320b001a08810e080d86700088c828008000fb08001d3026c7d00d40829e09000154800c082183900047c809c08018ad0355cc802408001cf080028d02509d0010191964001e080059fa0f5f0801e0678540044081450300055c80b808002650149dc80d208004550063a882008e3d08008808003df1bb598812ec9658400580800067092784801e080012508f34080a8,
  0xc1422c012e7a0cd802020800251137994803260e800000ac0749400060800089080008b0203a100780800ad9078a5080a4086ca8d0000b88060059ee80016091f5c010a056788000605ba2400280a4362f00000c800e0af090001008000430362d080420809ce90001a48014080013703ebfc80040801a2f00138c801804ccbc00786435cc000e0800e7d03b720806008077ef000b2080a202fbac014e08000c7013980818001ea8003d408a109900005881c808001eb080030500ddc900100800335017c28803c080016701f77080140562e800180703e800280501d800da080c0bb00013c806a08042c5020b808002080082128150480288a035400081368bc00400800b2313f7dc800253864800423192640046c720180032055e74000a72c09001621000443005c4c80120ddb98004e0800301064dac8096c00120000208001e708002e3021be50088,
  0x8038cf000d4480201c968400be0801d8910f3b0826408007097e1d88803e5abb3c00224ee8980068080597b000418800608e56fd00004480042abcac001a0b3d500004080004908000a33db3a900260802ab900067c801c08032b300141c804a082d22f0006b08136042c6c00b61d74a8015a074ff404400831a810001ac80420802813004cc080180801c8b0019708028080300101b3c080668479d4000c04a694001201b0a8000c08003b9014220808050816000960801931056be4803627482800d0023688001408031b100c6408078080074f002ef0800c02ed4800be03699c000638f4f0005c0807bf10019a880f60829a070004dc8004082746f0000cc80240800445003f3c810a0800277010bc8803008207590000e880d2182c14038e0800a6708ae8880260800a3d01fe6480668daf70004660d80c000c085c2b1000054807e080667d002df080262291b400a0,
  0x8000472eb3a08018110870001c08024cd00b9888008080a7b1000208808208010e7003ffc80840c6864004416907c0018081830700047c804201d1a000dc452dd800ae0800593050f4c809ede01d005b224502c0072081d0930004e8800a048114001a080103f0422c0801803f730009a08052150036fc80243fe3ac001a0393a0012401d148001408078530040d0815c297818006408447b30000f080e4adf3880014083dff10000808004089ef15000018801214e3bc004e93b6580068080510b002998800ac4578c005c0800bcb0a978480d6c2ecb0000c08001b700f8e8802c0cfb00001c47a91800c008003e501327882400804e53000618832c08000bf0800167067f110012080006508001bb02a27500340801b8301026c8042bc11e000060806db10013a4805608028030a3a48803408023c50009c0807402bad8002a080031d0bf6bc80160805e390146288006,
  0x21d900046081c11d0000b480623cd8a00072323dec008e08007eb05b620823a03bebc01700801223010e4480300a62340084080125f02db14802a0d2c70047a080cb65004934801819530400600800d0f002fbc803a0808fc90001c8803665e284002476701c0014080064721de7480340806d3100a5b48068024b8400040801583000b4c808407bb4c005c5d48ec0024049324001e081400b0037e8804008002f51e67c880301d29c80032080169f00871480580b871c0006427cf8004a06be0c00226d80c00188944050000411cf5800f005cad8040a082cbf30002a4804608063e90045a8801e08004c70b69ac800803e47c004e08001af08001f300bec1017e08004bd20e02c813a0602900166083790d00027c8008d7b69400120822553000610809a0585cc000c080043f00d44c8050080549d00b1348004080049d1cb06c803e,
  0x801d7d0008e080642b0d88008c5d038000160c6b4c00e608004bd05174883540895db900002082e20807d6301106c8018080039700c1cc804008081050095048066080038b3de1e08054080132d1518488062096477700001c80460800a7b400b18804202e0bc003c02dc0c00140ca7a49000004807808005e71d0fcc803c081436f000374800a08556eb0001f8817606a67c001c08068ef010a0480720800223059a00810a08020c5007c4c801e403b70002a169d54000a080258d001488802408af00003608002f9024a8c80780807033000324810e1c447805fc08000b5080048b02d5910004046d280002093bfc00280800acf00d764807a0292400006086f44000604f0480030080007108001250714b9003407b12000c2022f7c000a0804f9100ac9880060cc87c00380b129c00220870f0f000048808003b3d8000a1000025634eb4802a0800cbb07c3e080180806b11003b708020,
  0x80055104128080300800a63002be080380822b110002f0803a080289f005d54811a081faab0001f8802c0846cb50001f0806008006a300a090801208008a5003574806c080006b106abc82aa080065506bfa0803c0fe5680026080283d0049ac803a01e1980014088b4230000408018105610003a080015d00ce0480aa031358005a0806e95004dbc805e080128f033e58803008003fb0bf628801e08002ab08004490108cd0050082fe402b2080226700081881560803191003ab48054080060d0033d480523a3a400026080059507189c803c0b9a9400360802c570015b080160802e6f006864801e327d980072080016104f5848090080023b00cbf4804838814c003c4c96ec009c043bfc02240828b0d00021480b809f9b8300000c806008000df25959c804a1f3058000c0816e2b0002c080c4080220f00115880182fdc4800244680c00032080d67b0003d48076058470003641963400605d1c8c0032,
  0x802a83002fb480720800301080038b00b00100c002698000b808003379279f0801858e960004808000fb62fbb08134b2daf801da799d4400ee080083f1e7e1880024675fc001e13c3180064a25d3000120800b1b06acd4803202b408000a08000590abc0c800209b3847000010808808a585f000060805422df28014056351802da16743c0020039b4400360b0ed800100800301c810788038080152b002468801c0d0590011408065f301cb48801a0800665019d0c801c08327d70005c4802008016550110e480340801b7300147c80322782d0004c0801529007458801808021410fd2d880980802c9f036fc880dc08000974d700081e00800067080015144394100e0455a800016080320908eb0c809002c52c000808017e913a50c81ec023dc4000403b87402a00de2c4000208001c9266000800a08211af0002f4804424ded400900801159002d1c802e0d612800b4,
  0x802da1000624801a2db680000a0801f4b0464c4800c0801c2d0032c4800808010791a6abc801604c4b8001208002e300558c8012087450003c0b4558000c080035b017ac080200800e5d05ae008190080d9f70031e08062080017f08008dd00ce2d02fa0803259009a7880120800139098a948022080013d104f40800e41f5c4000a042750000c39c3a8001e43dab4003008001b73f75e4804208161030000a8801205a9cc00560809b930104d880160803e87000b7c80fc080189d0c302480c808047bf0013f4808a08038c900e9c08028100040f0568b0802a08008f56f347480500801609029e1c824608065ff01ead0816e2bba4c00280d5174005405bbcc0018080007108005290206c5001a743c78011e651fe400ae60a3e0001844b7d0035c08015d72ea3188016080d217006504803e0802629002b3080124f720c0034080b17f00237c804e0800dc9040c68803c0803aeb0004b0803208003b30504c48054,
  0x80625f002cd080683f094000a00804bb3006c008096080908b000ef4802401c55400084ec7fc00280802f4b007b54800204c3180012624764009c0806d0d0047ec80060d34c000229c3564001e214a40002008002cf041000808224686400fc080429d0005948128433054010808120950013cc82b8084664033a0456c0001eae9ce4001e08000352be258809208017cb0015048004081d9ab0004a4814402ca3c003807555c007e0303b8001c03be50002a02d21c003e08001a300bf2080060804e530015dc80ba0854b170000e0800a0804c150025ec804208018a710213880126fc06c005a05bad0000208010bb0014b4801c1ac5a4001e08004b101636880180871f800440f0a000076538a4c007a0808447002c60822e0800b03005d148222080010112f68084a42e607800240801acf003b3080a0080021d00a2f0807e,
  0x80077901a068800a086e07500003c800c0a7a0a500000c800808dfe3d00001480520ba258002ab9df9c0012048ed0004808010253945c08012483954001414c08c0048072904000a0800101013f5080184dece0007408002e708003b300a64900300806a80058080109d029568803608000d302f60480380274840052157c3800322b1c6c0034080321d0011dc801426fadc00120801a8703aaf0803408bd5d100004880f01aeb48007e084de030001a481da080074f019338806008003590128b881ee08017f50116248096080266901b4d0802e0828ec700083480200697dc00460800493007c9881b008000b308002ef03dae90230233d98008a464c7400de080094d010d6880366a369c001808017271e2d4c800a0e58d8006002ecc8000e0230fc00064caf00005e0807d75008c04800c08072fd005ed4808c08123470003648028219804000e0817281000338804c,
  0x5182b4006a0800b9337af288102077d9c0002080676f00c260802a080028302e33c805812c8340014795af4008a373ea001ce08c77c500008c8102058c40000608018d7012b44800675474800301c30d80046095b7400481824b4002a080000b90c408805a080064700629480ce02b92803241addc001960805c4d0004bc800c09c75c008a158568005408086a5008f4080b408003b90484f880b40801951009db0801408562a30001d8801c3376b00036080127111f4fc802408070cf000dd4801464f94c005815cfe400061f9698000602efa400aa0814a6d001ce8800414bb90002c06a438001008024a104156880620809e47004d8c80c008026f5040874805a20dce0002418f718000a08024df0ee5848032101da000b40802bf300b97881a4080037726e99086f60802f4d0685e4802e080110b002268801801aef80008,
  0x8135f5000b80801c080377f000ee8801e07316400300802abb04d5448008934de40052020aa8007208052e501c83c80860800509063688803408000fb2149e0803c2bf9f80012a7d444002a0802ba3001b30803008004690fcc90806622aa24004813f50c008c08042d300045480580800a7f0a7b5c8068029d1c009412024c00300800b990022ec80089c94ac0024040acc003c08072d9001f3c806a128e50003c080a4e1000e88823a0295a401ec7c494c041a902598004808000c50800265024d09005408137c300030080020274fc001608f01000d4080066522ce58802e0800047080007f03da7d0014180000b76738480127fbc800004080047f00d998805008034ff000d5880305101a8000c01ed600016bce23c00080812e4700049480421333600036256b2c00120800101170e30808a7688a4007c08001cfc3d92c807e08001b18254688146,
  0x80b3a5002b748020080086900445c8012133678000a08003c700564c800e0800d8d46049880340808617000240805a08015c10018e4801a638fa80046080143b01b9548168038acc001402482400520807ead013710817a01b60c02de2f89000196082351300137481c42b56a4005a0801d951328188058080232f010ab8803208002cf074edc8054021ca4005808000c704533c803008024850383c48026035180001898de30000c0803c29003f38801c4566000006080004908000e3246115005a314640001a0801459066d4c80063fa7000040080636d002e80805409c723d00001880aa082906b00034c81740826b9d000244800c026f14005a1fb7d0007e080011510d82486fa080014b0b78a080381e8930006c18237800e20800bcb00dcec80261ca248002a2e522400043fe22c00020552f8003408001f72c85c08002027fd40012080274d000bf8800c,
  0xbff67c0060066ffc00de080050318d3c8801408004b12b83b0800c081e241000718800c08006fd7ab040800a083ea410001bc8038080074f08008bd00265d005401b26c008a718d0000120801c2b027344806c081f76f000164801008024c511dfe480aa08004eb0061908006160bd400041af58c00320801e2f00e098816e460e4c01800899ec0102191dc8008808000b308000e303fdc9000e080049d040e4c8034032184035608004456567988016080082103c92480300800abd2fab048006080006509bca0808008054910009e08064080b813000318807e0809a91009414805a080004f032a48805a099c591000024800c082bc7f0005dc80cc0803a1f02ce2c80068d88f8003c080013900ff00800c0d7388003e080078d558c2c800408003010090b48042c4f6e000ce02d1f4025808122350003ac80a008023ad00e84480800800fa700f22c80160800a93040218800e8ef714003c04331c013008062fb000324803c,
  0x7e69740058080afb7008ebc801408010a50d4a94801204eff8002408033cb002c9081da0809395006ed4823e080128f001ec08020021e00001c07b4c8001208135fd0019148078080e90b0003fc80722fefb0000812814000d00802f29023fa0805a080018500a9ec803218d508000c08104b3001b10804226c2b4002e080022d007d10800808023a7031c00804c9267a800d2080eb6f006c3c81101709e4021008013ff005b9c829a082105900013081bc08018d914379880521d75f4000e0802cb3000508800a6a1b74001829049c002a048a8000123b6e440006040b30006208005510036a480780881dcf0000ac8088a269fc00060de18000060c1d7c006809f1f4000a08046390009f08024033798001402896000d008001af349c80819e0800337097b0c844a01db5000fe95d914004066f9e400480cc54c0048,
  0xc687bc00341658dc002618267800a29618ec005e08003b3005b3880120800a9f002a24800253738000120805d05003454804e23bf4001c00815b690018c081080845ecb00021080082978e00048080016700d090802409a6a80028a89768013a0e32ac003a08000d31941f08008080050b00440080220817eaf0000cc8080080556f004f4c8252da9068023a0800115080020b02d9ad00e20801bd1033ea0800c0a30f800083e96080030820b280018080033d1459e880520facd40050131e3c004003f1a4000e05db1800820543cc00020807af50002c080402fcdc000180806c2b00021080322bf784003a3facc8001408020770bb5d0801c08462d9000048805a01d9c4004203ae600062080179f2c3054802e08001b10ba00080a408068090056d880460800761701634810a0802881001a0880460800be104ad5482f40802a1303335480f8,
  0x80206501599480ee02bd4002f6080236b000efc80b8080035901bc84810e0800853002718801408000fb06b2a080de0202e40030080214901063c80240800e5702ad54802a08002951f8628803a0801ad501065c80060802069003b58807208024430110dc803801fd3c00be0800e950048d88030407f8800e43c177000080b82a000246fde58005a2a058c012c0b356406220a474800e6137a3400a008005a70d59fc802c086457f00004c801e08018fd009568800408000830896a0805a08021f503237c8006080b2bd000360803c0801d8904cb48803808000b508003c704af09001802b2b8003c08fc755000010803c080191b0026688046451734001408007f72089b4801812d1b40010032b74007a1045a000120947c5300001c807e081ba130001c08058051b700078080138700ac2080484a7570049a3d18040082080159700e8c8818c0826d110000c08020080116f0011808012,
  0x82e4680036083fe9b0000fc8038080016f00b5ac809a0545e8001e08004fd01a274839c09f504003802a8d400d232a2f0002a451d84005e080023b0153c08008080075199235080f6080321d0008a4823a0800cb50171d080100935b4500003080440dacf80012082acf50003d4805e0857287000108804208000fb1b716481e86d03f400221d90d000140802db3007da8801c02d2d00032081340500035c801c080215f004f44802a090420005005bf400040082003900054080360800a390bbf74811c0b8ad4033c080cd1f0082dc800c08069c50014fc804e257a10003a10000179d943480320295280022080f37300036c8006027228005c08005b308006470032f100040800907961788804e080152502ac5480f2055378002805ad38004e0b64e400420800f250ebb48801a081e17b000b44809cca925c00fa1000013080006d3b7c4902840893ce3000070805e08016af1c0be4802c,
  0x8105670001408054081c3430000e880a0060f7800ec202100075a58fcd40014103db400ac080094f02c9dc8026435b80002a7fefdc009a080116f001a58803e0283fc0054080098505818c804c08001d30157d4802acde34800249628e0007808011f5008af0801e084bdf3000054800c082d8c9000564800e01dbc0001c022ba8000208012fd00628c80103df284009e085948003408005e708008e10030c1001208173f3000174803608009f7003b7080425a500400180d09a4005c81fd4c00100800abd00d584802a081e9c700027080200801b230ea730806c08005d5035578820a08002c567cd7481d2080011b1be400802608022b7000ebc8024080015b0130fc8010a524540032080092305ddb881420859c750000fc806008083650002dc800c08e9a40012080067f02b308805605dc44001c1af6ac015c065694000237f3a8004e0802653005d348022,
  0x80067fbeaab480261da550000a080098f127bfc8048080107304365c802a080069d011898800c08009234c4400800635fcdc0020080120d2b60b480062acd880040080eaeb000fa8801219e36c006c082132b0001ec80541a0cdc008409d7ceb00000c8006082fc9f0000f0801808000290800043341c41004226dcfc00180803fd3014a54805a080089f0658c8803208003a9091cac8028080139f00a9bc806c05f8bc000608088910036c080ea34da0c017c39033400240869b9900002c8016080000d080001319c8010026223f0400e20436b0006c50e2a8022e08034370040ec837808001c908004bd00dd9500960800f0b0c072080380840b0001c08004eb0455b88026591a64002a08008f9002de8801212410c0034080cf550030cc80020800a49015c88802808107db0017b8808003570800a20830f830006c4800418a6ec00140802b9700930480100800a810049bc803208002770b8180802e0821d330000b48032,
  0x801ef708ade08026080067f4f24ac801011dfcc00082a1d8c005208018d7016c8080060800b15018f9c8012080440900c270881608001c00840b5af40002969aa8001201ea64005e080631d004338808008006072c45a880ca129dbc003003fa44000202b6c00010198de000260f84040060020a040018080947b00019c800c08a27d5000064802a080019108002a1008ff90024a16690005a9a2ddc006a0803b450591d8808013f328005208174c50000cc80380807aa100b5cc803c080f49900076c8052080150b047a7880a8080008902a0a8800e0838b400040824697000b3480020800b51010900800c0807e2f0046b8800c6b92900096081580f00209c8030080016f080085300de2d03c60807eb900038883e4720c50001819d9c000521ee57400363b1ab000c60801bc50dcee48062080004908001154b3f21002a0800eb1001ebc803c11ee4400060804f670054988016,
  0x6a49e0003a080169f003e1c804e0801e3d0008d08056359f3c007c031764021e1a383000340800977021798803c08982430000308008080011948f94081a82e5ed0008c5d878800b80806d4f000f48814a08058c101db74809c080011501adb480442f3a3400461988e80056574244011a0815d370015b88192080e789003074804208710b900010080040c4c08001206d77c00780795cc00720a9500005047a020034e40a2f4000a076a70008a130584003c080157f025b6c80560807e050032988042d53cac00c629def80072080013d1d041c80c6080046906e6188030c73d68002e0803941025584800608000ad3725d0802a4fc8fc0030080020b23904c80a2071c58003208003cb00437c80588af69c0044096b8c003408a108d00003c802a24cba0004808050030003f0809cd50138000c08001f33456008030,
  0x8c4979000014808a0af816500000880420801c81000bb48028080067f00dc5c809c08016f7082f1480bc08a524b000044812404acf4004808005e703dd348008080013d1a8aecc0184c0094006408004c10800515006e4d003808002f901d2548496ca9bd80042080dc270010a480780801b5905c2ec809854b89c00484abc34015a0800209080026b008f710120080153704edb080180801d1b0318c080061ae6140042080e593000450801a2eb79c001808078770008cc80181d3194005403d6640012038b3000a0080029350e4708036080051100636c8042082aa0002c0864f5d00008881900800e2100139882ae0833ec00520802dc5001f38802a0804d83006e0481160805597025b58817408f240025243f5ac00360376d0007608011ab0616d480120800dd56403e080c8085fbaf000070802a051964007006f17400600802363024024800c6d1dfc0030080cfef00420c80aa028a300018,
  0xe9ebc008c08021730080d4818a08061b50006a885e4080071f015f108028080193100ca20803c0806949003fd8804808000710c1f08810e1dca84004a08c919d00003880220a0f4400060e6fb8001a2823f4003a0762900030080092f010950803e19333c00ba087755d0000e08034080028d0215e8802c3189200004080059f003258809c080010703c2a080680830ae70001f080060800419019b64804208008db0c800080700803b590049e0801a01d4f4000410e50400620aa5a00030080549d000f40800641886400588256e4011608107f90001188274080085100f390809c938fb801e608006c516eedc82c419fcd400ea0536d00044de01e8003005019800461a29a4004808079d900272480660bfac0002002b180000612c4c400180801c55003064801e0b5328003008004cf0d5b18807e06ce0c009c1cfb1c0024,
  0x6249f4010c29060400060800065080007f0e86810014080269b003f68803a08072d700048c802a08003b302e4d0806896494000163bbdac00183ce49c000808891c7000124802a385d0000060372940082080013704e75080d208005ad074874806e0800223007a3080160ab87c0032835760000614a4fc008402acec0426080c3b5001e80824c64f4d8013e096f4c00a60802a83035e20803c124f98002c03c3b000244d0408003c0802e6f001f10801005efb000442f0368006418c120002408010b1090438808c088b40000a08047ed0201e480180806a8d000ef4805608068ed00df30800a08001f3065934800608001cd02c3d08018060a80001a164aa4002a8bfe080028267f180002080260f018af4805ec89f580006080804b000eac80420360d8001208012470064448024395c34000608001c1015ea0801e,
  0x80033b080046300d56d000c0804adb0151bc802c0710a4000a0816a59000378802c080077328e370806002c41000580a02c00008bfc1b0001c080107b0187c8800c23da200012d29da400d4080873500aa3c801e44a1d800300804e4f0047d8809a08094e70008c48014a35c2c00160d21b002c037097002fe08057af01a67c835a02ed400066028c2c000e084a00f00005880349849f000020800ae706815c80160802a55055d40802408963eb000078800e02684c006008cf4a500001480180802cff007a2c803a0817407000138804847f2080038107c7800760800a1f00393c803e0800b47001bd08004081cc25000d68806e34ca5c000605f96000180800617031fd0802e0802f4d043e54805c080048b00679c801c080f3770066e483cc08224a10001ec826c08004a903abdc805a080c42d002600800c0808f4b000bf880063eed7400645477ac01b6080032b31b8888002,
  0x800061080006503360d002a080bef9000258802c080a8b50001c08022054bc4003e080020b2b4a80802a38216c00100230c400060815841000900801208000fb00fe64804801ac7c0024080028d016cec808a080043f5b70108416491b0c02b005b07400240802cdb0032c48002080050902ba988016a69a34000808003470045748028080b7130015cc80e60864789000140801e17e90400281e567c000c01fe6c000c1a892c001e9eb608001a080046901384480ac0938ce500000c80bc4e7a3c00d6080003d620b98806e7ec43c0012080317f0105f88024077d50000408011ab1a1e88803c0800a67082b3080240800565003cd8806604f86c002caebf6c0018266a04000c095575f0000148036080010d010d30872404fcf8000c0265b00042cc3e040062565e6800062e18540040080c7d50004a48006080903b0062d0802408031ed068f88804e,
  0x77de04003c0829ef30000b4806e20d7a8019820a5d800180800175055198837213af84001008104bf002274804a78fd3001ae080214904d75481e841dde400a24dc000004211568400400887f0b0000e480120980b8002008054a9002038802208005fb0288248018080582700d7348012230a00006c080ff5b0007c88096097516b00000c801a08260ad000b9881081da92800f00872e8d00003880360802921000aac801008000b5022644800c0811a4f00012c801e08004ff54fdf8800e097c040090080003b08001250ac35507bc080b22d00b2948006027898003a1627ec008008020e705af8c800a041cd00048860ee000060800d0f00654c803c08086f50106d4800e11528000100802be700072080200800aab0051e0807099b7c0002a0803a6d00690c807e080563f03057080500803c5b00b950800c9dbde800100803d97000a68802a1c6e84004e026bf8001e,
  0x36e70016a080045517ed6c80421450b8005a153784002208000130d80008044039788003608003ad03d79c803c0801f51004e4c800601a5b8004e0802db3003e0c804c01ce3c00060802cb30262c8803208020fb077d44804008a778b0000cc81da0801ae302451080f2072c2c0130037d4c004203a9f8000e0825d35000184800408000df08001b707950d00720812b3f002160816e08016eb01053c80e00801d71000f94824c08300a3000104817e022e900020080089b0132b080120b9e0570000048030080556300058c80900801f4b0a2b748006080133704e5c080c008038570007c0802817be3000660aa73c029408a467500006c8038081d5d50001cc8028080060d01476c801405d6c4006408012cd1c4544802c080b2f900197c8064082751d00018c803c01e1d4002408001990694ec804a0b0785500000880d0a9fbd8001a46d60c007e0dbd48002e080006b08000a398c755004e08002ef005f70802a,
  0x2798800660804bb5006a54804e082b3c3000080800a08001510555548074080368b001b4c804e075098000c08039230218f08010080f107000c30803c08023e303f22880480802a5f000e2880600801ddb007c98800c08025bd0a05f0802608009f500f134801e0356c8002e0827b29000c3c80080800fbb005344801cd96944003c2419a40014080109100341c800406ff840050749b94003c1c5e740090048ac401da075910030a9c131400da08000b501aeb8804c0812d2d001230802408003d10800481012a99001e0840b1f0000b4802a08005510e3fe8811a08ccac0014080bb61005524801828c87c004033bebc01b008032cb001adc8198054ad4005004522400120852187000118800c0d1a20001222e05c00640801127018e34803608be2430000188012080024b08ab64806e0816d2f000278820452b80000602bcc400060061a80002829c7f000f0,
  0x81073f0047108014a9b688001c0800b5d25c3b080267dee34000a0800043080006d3f14710008080136d000c20804c08011d7003ca880cc08c4900020083ba73000230800a080065b326b448014080357b06a9dc80180803f8b002494800608018f5017d68803608035ef001f3c807ca09914037e10048804bc459c6000860801871002eb4800473902c001e10000ad142470800808147830008c080720839aaf000224803c081106b00544480120803029005740801231ff9c001e08077b9000aa0803a080024b05f28c800ed54ff000160a3344002c09b8a7700001c805a2b66b80040ce9688000c01aa00002c080047f0071f8804231e88400f00b477c00040800c5f454e24800e8d5c60001003c300000ca779480098081988002e174e6401bc01a1b4010223e560009e08030bf001264809c1fcabc02da03f0a8004a080068507d4a4801e,
  0x803b1b00604c800612366800468ddc740056080006d0800095130431006a037dac005a084fa8002a051984000c08005950580ec801208003cb04e6188006023db40098d2f06400be2ef8600078080189b00249080080d06a0000a2946fc005c11eb4400ee497508056a0803f59001a6481b29f724000060835a95000184800404d16c003e10000290ad5708028241da0003202d44c00a20841c9500009880780875e650000388046080463900381c802608083b10005f0803c08005b33dda38803008002c5006b988078080022d0273988022091704003c9caee4007e16bc3000a408057a1021c58808401fa2002980806d93001350804217e9d4003008016e5000cfc805c0802b4b02280480100adc64007a0800dd51e9bc08366029f3c0160081c53b0012e480f6d4f148000e080031d038c2c80940800301009da4802412e3f40006,
  0x22b3d000060800989002504802408006856faf7c80120800737d9c828805405db50002864e180003c2326f801c40800e8f007e80808a08017f50e1c14804c100010d2476a48020080384100c8b4802a08388870001c0801e080a1b700025c80420800c07006380811e11498400a8080060700daf4800808036af0058fc800c5051ec00822c6058002a04b87c0438353a3c025e081e20f0007f8803e9f66ec001e100002b5af0b0801008010b1002430803808000f1080023b05900100040834d80098080026b175138801e080ddcb00035c804008009e30058ec80aa04b8f8001e77b454004c08005cf1388dc8066080f8e7001ae8808c08002f905da00800c05e168001c0800dab005c10800608040df01560c806e1699d8014e0dc7ac015222cb080594025f60009c0809589000718800a08020890753e4802603887800a0b8180800320264ec003a02fc10003e,
  0x698280084080051500717080180805441001320801a49ff8400b4082cdf5000064801e0801cb50780c881a2080010f679d7c825a08040db00ebf080040800815004b1880142bbe60002208792d7000144802a080018d52b7c880080800265098338800c08085a3000be0803c0801c4b07b1d8801c08002f5080042d007f5100360802af10015e48182081b7cd00088081ae08039a102a264822208001cf118c208078089a33d00003080540374580020218018003608163c7002284800641f7d0000a0801aff0a2bac80360801003003f90802c08003590049b8805aa8813401240806c31012bc4812e080cff1006a60801003b6400054080002b06da288042039024010a0804bd9029300802e100004f5c754c8036080007f063b88800e0635a4001008004251b978c80120800503006258800808009a3242908803008346a30002788040079ed8005c13e0500172080021d0a4ae48276aad420014408503801c208057a901a91c8032,
  0x7970c008a61c078002a08659c001c0800853006c24803208003e50248a88016080003b0735b480e0041d2c033a08860801ee0800c9100177482e00800e5d0286a48002024688000a0a5211b00000c802a9a9b00001208003b301173c8050027584007e0801cf900b840800a080612d00225c8006080183b28cfe080327b803c006c080112710f94c804634df58000cd932c00026080474d000ddc800a0dcda0003e39efd4002209de60005c080041901b4b88012028d9c00541e7b4c00ee46e9c000a4080047f1647888288db6728038a538abc01fe08b82f10000b881263f241c012c46e2d40034085b4950001448006b007c0000c080038b0391388008063b78001c080010d4daa2080601d56e00008080888500025080100802ce30137d08002437c54000a0805a110234d880840800f17627270802a0802ce10118448072,
  0x801f0d02edf4805a0800fd9003c30805408074b90003d88014080079f13bf2081187506f000140221d800460570b401cac69aa804d80805a5b0016f8802608013f3240f1c806a080030108004b100724900060801e0b050ba4800e347710005a1ea724008a5819c8004608000c5094e8480260802d0700235080ee0805f27002fc481aa0806a2b013020803808002950a7b708072081c9ab000d54800a08002f9036ac8800e0800043d23934803c17675c00280807217002b44805008047a500043c8022082beef0000908032080220f0768c4801023388c003e09b7d000ca0a98fc062c08007c995198c80100913d1300002480c80818ae100097c801e08156250002c8800a0831751000054802c2ee8cc0010081eab10007ec80181e10d4000c080b5bb001494802c51c13c0046080040f00f42080e69f0904002208e4f95000030801a058904004006d50c009c08000c101ef9c8042080061700a9e0801a,
  0xc0c1c026a1d3df800100802c59008fb880560a4a2c00040403d40024080048104feb4805a13cea80006080003508000e316a2ed000c080059901cecc8042080a40f009960801a0a437400b2111888001e0a33ec006c59937c00e408111e900267c80c06f444c006e080b01b00307080340305280014081103b000100806403b83800920800c83001db480cc0aae7c011e080229f002640805076b4a00064243d980036083cb8f0002ac80120801d1b014d4880321d601400482cf29c00f60800c2f06f758829a0b8474021c0802225007b4c80ba080038b00ed08808a080e27900151c804cbc5b84001208008e98ec248803008010910048a880500800cb56d03588052080022303d044804e0805d19020b9880d2022ca4002a0800d4f010c8080300800529004ce08048080ae23005b50802001ae90006a3188dc0012083c88003e07f01c001c,
  0x24240007e08363400026b2240000c059b1800280803b9b0005e880d408028ed0052f0802e442d34005419b2dc00320802b2700081880f4083db5900006080fc082dd330000788032080257300736480480bf607d00000480120801faf0007d080188d2ae00060080006b080015111b8e1008a081f4350018bc80c40231b400e0080064118a50480f408030bf0084cc81e6080010f0163b082ae0800e6b005bc4800a08083d500036080f8572590004e77644c002801f2fc002c0c2f0c00121d90c8000c097bedd000010802e6d905c00180801607039c84808c12cf4400123f3ff8004610ba2c007a080628d024208806409cf60007808007db045810801e0800265148c2c802c094b7c000a0801105011cb8800e08007bb00b7048060c5a67c0070080015159838c81c448b1d401d4080045506becc800a03d7e800081c74f80156af2cc40270,
  0x27dbc0006e03abc40048080010708201c804c062484005401f4c4000ca1bd0400620790a8035e08040db006834816808023830016a4801405123c002e0801c9900133880680806b5f00479880c697abf40010080812f00a76480ba371958024c056820004208eab03000024800c02d5dc00aa5983f00030087d9000241967c800220800167043cbc801e080030101a4a8800eda1ee4006406927c003208169e10019c0804c08007eb105d988002080285b013c0480ae0806227000448800608211a5000e9c801c058cec003803317c0060084de7500008c8148193b0c004a080076d07acf080481618a0005a05014400ee08002e742cd5080e608021dd000cac81e07f2dfc03a2036040001209973c00820365880018080017500b058803008d7f89000018801210cee4003c29c304014408010692bbc6c8012,
  0x8002e30070a0806a08000353b496c8084b0199c00506de0ec003402d264001208010e7087dc88012080013d32562c800c01e414001408485f50000ac80240801c2d01eb84807008001af016a1c802a08012d102aa68804408001850cf710801e0800aab00229c814e0800373080042d0040990008171fc8001ecfd73c008a0800c830627c884321c39fc04a40896d730000d4800a0e4558001208004090047f4801e08000c70800593035b390062080f0cb000184805a619a60001008001a508002330130810006084069300003c802a080018516a2e0800c09c2151000018801e3e9e5c001a93be58001620d54c001221784800a8165168002ab7357c00020dc7e000060bff84006a7131c00018080017b7522b08084039af80026210fdc002a08017bf006ec880700411a8002408000610800089042241006608000114a3b5c80143532ac001c1016dc000607e3180024,
  0x8297830000ac802a031f100022765834000e080047f0321b0804608006a102ea1c802a043cb000200803901008f908042022c0c0028028bfc043208001cd08001e7009dc904200866151000108809c0804a6b033ba08024286068008a081881b00018c80021a680000120b6e34001e08043270051a080540819f9d000238809c086172f000040806a08014a100207c80600801da51b9504803e0802e01004df0802a3be4d400060800923005410800a080004930078c800e6206e0001c080045d023f58803c080b501005e50802008014bd1da7f0800608016a9017f84800c13f8ac003008001c105c2c4801208d476100003880100800b114704d8806c083cd00002181e8c008a0800463006ad880480800b3f673708800a2dd29c0054080206906762c8296080095517ed00808e2901fc015e0806785018cf88508080135d00b1a8802c770b400030064ba00030080e6b7000a00800c0812d610008188084,
  0x1c5cc00a43cac5400820364e000a408005290059a880a0080013308001c10263e9036e080035b01933480d2083acdb0000c8816c02c280006832c470001e89a5fc00ca080b6a50079e080fe081c0c300040c8004224de401260ad190001e080fc6d000414800c095ca6f00000c800608000bf14451080660800bc30150fc803cb1cbac005608003a1003ec08022084040300036c801a083d529000178800a080443b031cbc805a21e70000020203b4006c2dac7c004018945c001e0df9c8001409071bb000040803c0a06e01000008804208005650083848312026aa006464211ac00320800e9b064af080340810f57000b28800c08571000081f3a2000120202c4003a0800cf7003d988006080070902a62480144ce89c00580800cb30bc87480425747a000240800107080040f00ffa90026080065302267c800a05479800d2080095500243c803008095f900be8c8008,
  0x2788e400280809c110004d48056229ca00054080490d01d33880fa0299ac01709aede400fa08079ff000ab080980801a69006880800612dacc000c0800c830039dc8034082e3d9000abc80140800e1d012a6c805e04b1b0003608013190088bc80320804be500d9c0801c08003cb08006470082c9001e230a3c00320800065080015d05afc90018c45e68016c2d22e0002008132f100046080e40801db3009e38823a0800fd912f4dc82e84b191c000a9aef000012080521900d674800c21018c006204a6000030a90360009a0a2b4c004eaab3b0003c080006167306880020805083019e64804c083f07100009c80cc0e8dc4003208002390254c0811ea9a8a4010a109070000408064ab00c9488054080249b00534080b6665fd400128e4b9000102e803000200811bfd000cd08028080015100ca80803008012790119a0802a09f4d4004e9164700042,
  0x8010e7019adc803c0aaba400a408011fb00764c802e080029503aa7080020208ac002e080103d04cd70800e0703fc00de08001f30633b88022080b4170057fc802008015910cddd480180806539001cb480420800061572560807c080aa390019088008030518008aad8d9c012a01d73002a2b3ca14001e096cb0004c080006705bb48800e0c5b94021c16928c02ec080010d026bec802a08023a70095b88008a25828004e04d68c004c91b9cc00140aea7c001008b40e500003c8008627e2c011e0800dbd0ad640802408000c51016e8802a080fabd000354801a0a1e8ab00001080780800223029d808040080268f00900080061dff7c0054080049d0800679006ef5003e08071ad00065080420d4b34000c037d9c005a9fd1800006063644007808e22c002a08079ab0003708016080068305a86480fc080061104272c841a0813c970006d88132024a2c002c,
  0x80006d0800083044341000c08045a3006d98809ed0bb14001e062cf00018129e00006a98862c003c080229f00120c802608242e90000b8804208000ef03a27c802409a75401023dc918000408014750020108050780b30002a02cc74000a080023b00cdf8805408237e500036081224ac32c0100080fbf30009548224069dcc005a1b53e0006c08087b30005c8802808001bb457338800c93c96000660804cf300276c80c20ce99001180ab66003b0063080003a0806e81001eb480620e7788002a08744c0012097b769000010800406c7f8000c0850ddf00009080360de8c40002059740026a0800779002df480a63f576000260805cd1012b5c801008014cb06687c80ba08009e301974080380800083080015101cb11000408061090050e880900a94580002080829300193c8028049b9c006c080f7ff0063848218094f9c03be0801cf90044d08012,
  0x804e5f0081ec801806c40c00240800199bcca14803c086500f000244805e9d1658001208010c1002b448038082f953000314802208005cb18acb0801e361284003e08005a7003a18801e0804fff003f4c807ca30a4c0056229bb8001c494c40001a0804219006d54814a080049d060008812639fff401560800c834b4480839609c70401d408001a50228bc8016040680005614cc440036080009508004490774f9002e080236b00f264802a08009d9169158803c080010704e0c0806c0801b9102a07880180a7c28005a0476f4000601ef1800140800a13155750800408025f900e5c880440801039001040802256457c00240899f4001408014bd0842ec8004554c6400500a1d640046080069d05cbf8809c3953a000480837c430003f080c8442480001008015cd0019e08078081096700015080d80654c00510080872b0041a08036080011500d7f48014080138b000d6c80a6,
  0x80016f08002830959c500440801c73196f9c802a125b48004663684c00120804bdd001458800c080094903120080540806ee3000af8801a08dcde900003481c613246800ba080097700651c803827955c00be080033511dac880020800d8b218e24803c65af1c004689aff0016a0870d1d0000a48118080015d7054bc80f608022e501374083ba0801279024864803043bc0c001401ac54001e0800139a67bb880845ddd00000608342910001cc801210c850000a023ebc000c0800b6f00963c802c08007c902cabc805822d60400024ef038009c08dfe000520802ccf00d65c8002080b6b10009588030083e81f000418803c080033b1aa3a080a20805d5b0128b4803c28de0c001208002b3046d0080100802a9d0737a08092bb021c00121d0ab800100801f9d000978805c0801525008d4080225eba2c068a041a4800025ef984006413707c00f003a9bc0014,
  0x8007db17195c8004095a40300000c809612dd58008c06b45000b208006df3e0a84809e0801ab90aac30800a0806d4f00eb8c804e08010e7002e8080a20801a891d9e448086080ef63000170808208009a306000c80cc08002b303bb5c80d40800acf0068ec807698f40000200800c0b0026c080f00804549001720801e38e744000402598c001208002e3080042d007ab90426149e44009028ce24000e38eed0000a08011ab021564803208001c108001f30cafe9002a51b1640004080124109c56480aa080006d08003cb06d3490016080034700d0d4806c0801d99175f74804a08081bb0014308084080086917d038802e08032ad0015cc800201f7f80024080fe03001a80804808006df02dcd0800c081abe5001ad88174080d709000590831e080028101378c80120803cc7019e108004080330701d298800641ad5c0008b012a4000a0800cbb3ac81881380800a5700c8288066080044901c74c81e8080dd6f0001cc8264084344002408009232a9fec804c,
  0x80026b05c274800c08000b30340d4802019169c004608012bf039c008044b969a800825f2bcc00b00800d1f0ad324802a0800a2169ab40805e080444500ef1c80140801445005404810c0800dab075294828a284f3001320da914004c0518dc003c0800ab50618e4801808019a90047ac803c66f0b400020806b9f000b90800408000c506a48880440801d6300440080e808042230093f080086151a0003408d94ab0000188012081d9f5000aa4800c690b94004208011c501ef7880301b1e4800065f016c0032049108003c080866300047080044c8318000e080064d57473c804c080013901e08480420a6b9000cc0800ce501f7b8819a19a92c00ba14ba30012c34c0b8001008114c1001608800c08015670227a0802a0bf3f400180800b6500a8e4807808083ed001b3c802a080020b007ff880f0080061f05566880180810cb7000df880300800d3d0014b8800c08000e589a930801a,
  0x84b03500005c80700800529094914806e046a48001206a424029a080028705a47080b406129801d208357b30000548146086929b000028808434b550004c03376800020802e3f02533c8016100a58000c3421b0004208644b10000b480680905d40004090db6d00002480a476dd14006a08458a70000488092080c5410003bc8094080cab500195c8032082697d0002d8806405baa0009e0b9f3c000a081011100087080c803df400036b11db4002422b8fc0046080037707d28080360bf4fc00a880346c02c408002f908c9c4836e0800ae700e0e08028085370b000030801e3c2934000e05e6e8000a0af38c0056080c2cf0039688016081152d0002948030080326b031f8c805c02b69c002208000f102079080080e4e60004608031d5000c9c803c080010108004eb02a90d0134080044307f724811a8f974000d8080a2d10004f0800c1088f8000a,
  0x83edb3000224804e182840027c0c3d78003c08008c39de490805208030e5013ca48050080108500673480400819df90004d4805a080fda90001c880680800aed20e448804602f214003608001330cf4b080480dc2000126085fc8100027c801e08005110112088006080d9f10005f4805608002e701a54080d20805beb001c8481a209628ef000018803209c37c00060fd718002e08009f505d35480720804c3300aa88801a0f922c0030738f4c001608000490416b881701184780018731ea8002a0800e8f02c8cc802e06b8c8001808007ed0bafd88006080027701334480120800b1500a3f8804808050b700043881440800017080023b3c66910222080069d05bc5c83b0026bfc00d023edf4002a080492b002fb880180a9ae800a40f542000120800ceb03477480126e79c8000c0800a750f26c0802a26c56c000c1a96bc00b209483000a808000f107f9e0801e08002e314e86c8020,
  0x80615b0154ac80284b8b1400a40658dc004808000a708000b546af8d034c5cd6b4034809d4db500000c8006080001f0b7480802c080518f004658804e08000bf05bd5c8070026eec0008080aa1700acb48042253fd8001e080c4a5005d0480060800833043510806c0848493000268801c08009050083408044080a8050002188040083e33f000198803c08000fb171b4081380800509016b908054080205f0bed888020c4e20800dc485df0007a947fd4011a3f6ef8007c02c850046e14bf74018c08040a3028d4c802c080025f28f5ec800a0990f0004e080016f02baac80180804d9b00045c803201ac80005408054190216588006080d6d90008ec80042dcd7400060801b05001788803808001e701e0c8801c080110b002d9080c808007e1460d8080360803cdf00ea6481480802173031fec8188b8f2ec0172c7a7f000200a67f8500001080ee36a8fc007a8735800010080002b1b1f2080c2,
  0x10000ef0314008012080503f03bb3483ae080156b01f48080043456d8007a06b044001c0cfc3c000e021ef000420807d4d00273480160804dcf032280803e08006fd003194801608003a101a2f880080cfd5800460513e40024054174000c080035b08006830048e5006c080057700915c801806d314004e0803059001248800c17e7a0000c6b40d8009c1ea9b00002334fe4016805aa34047a0803ad5004cd880f6080064702014480280802e5b003a2c80a808006b90be65c800c0aade4f00000c804e2efc38000603051c001e4d8080000c036498001e08a1edf00003c800e0800ed5005ab0801c199c080006800b44007a0809041000fc880782ab638001e082758f0002e48016ccd38000260816d330024f481240801d710007d480a20dbdc80024085511b0001e080141aef78005808000b5d54e48804808000ad08002a5076189000c0912600002,
  0x912d0001f2134dac01424774f801f47aa670044e27e9c40044080019908001f3009b8d00ae7f9ed000180800f67001600800a10a67c001a0801d7b000ea8801c08002f508bc80803c54aed80050080096b0063f880120246440022066c000006080585b0015cc80360806ae100217880960bcb8c00aa081672700017880c60800e2f0251cc85c402b4d40006080a079007e08802e030534003608000490dea2080c6080396b00042c809c080af270002c480486b4edc000e079cf0002208042e3000c3c802008007610b5d248034119afc004808008f9264ffc806005fc1c0012058e9000c2080abfb00032c808408002519d325c80240ce57c001c0814801000f6c805007054c009a08000b5bf5650801e080b119008b8c801208006a332c670802a04515c002456661c0006080d2bf00094880080996c801980bde4803160804e3d00254480fe,
  0x80003b08000df10f2fd00024a23e8007e08292b500052c824402265c02a298f270002a181004002e08002c50277e08008080057713ced0800608001c100cc2c804208000bf11864080225eba5c00146a4674005445fc7400041d2e6c004208013ff003ae08018081330f00129080748cc1b8001612ef94005a27af38002a08007271ae7f4805c080390100f77c807c08005cf15387c82480824f070000a48262194eb0007a6721fc00d6080046901911082b801ca4000600800011375f00803e080366d00146c80460800d2b1f4ce8800c08225fd00012080380802d890030708072052ce4004019dfdc0014080006d08000bf0311e5000c0837d0b0004c4805a08044450087288034081d6e7000390801a086d0610000448084080824f001d7480540c4f2c900000480103a9bfc00140765ac000a08002332053508014d4370800460801bef19c38c80120802a6b001a88806608003595d474c80e6,
  0x803b0300ba18814c08693a9000040801c0868b9d00007880bc08001bb052f70802a080258d00141481dabbaab80094180003b0cf96082781055f00046687bac008a084c165000270806e08409bd00007c8034087ada700008480a8080018d046a9482d22b31480004607d10001e0808f830009cc802008004453c99ac807c08a95eb000054801a080026b15380880d0750d9800380808851002678800404ed500048b50a40000e0801d63009494802408011c50377bc8004080008905fc04803c0e5af40018080016703caec80a41e55cc00fc0558bc0012174538050a699a040082080a30100e5508302046b8c00160800095686d00803c0807907000b58803217345c0060024dc4003a08201550014d0802008014b10013108070030330000c0281280018080013d044538802a08001850197948014074374000a08093e5000ca8803608008e13160a480060801247043f8080d2,
  0x8022bd0014ec820e0ed7b00168080064d80ac008314080024b022708800a60167400204d579c001201e020000c2c639800040800047080008321834100120b6ed4001208018d7036c1880721563fc00725e9fb0003e0800359c71a8c80340806ddb007ac4802608660000dc072948000208007610a982c80061c8d58000a08000ad2f289c8038080261500ae2c803c080052f00568c81aa318c88028202f0fc0480080333500124480e41695940010124cbc000c08003970088a4806e45f0380046d3d6640054cbf3ac0024085b2c70000b4803c3c1194003c0625d40002080025705c5d88028072a9800060800dff519d8c8090080a11b00063c801a08c7bad000058801e060e9c00ac080109112bc04805408009fd050cac805a080075501960880120800c6d00acec8006198b58003807dc1800d60d683c0024080028100f1bc8006,
  0x8038b700f198801408003c7095ff08096059d64005a09ce2b9000010806a08781c02540e09bc01fc321c9c00507bbfb4009c080a309003d1c80483189f400c031993c00acdccc1400360800209222030800247e334000aa10ce800482ba6b800385ef168004808009437fea18801c0800623592170800207457c002a08009c7002158811e217404006022170c014608009850cfad0810c080045518a0c882e40202f0022808003f100b0e0802801f1d00014059fd8001c08256c7000810800208040bd03b09c80540801f49008c6c801208019ed0022a0802e080474d00045c80540a966c900000c8060afbc5400549f1704007a08026f504184080d00782a00084212b0800d80807d8d0007f88066251064002008001bb08003f500d0b50166080ca6900153080980827fcd00016080240803923000d4880760800b9b01e95480200479b40180,
  0x809c2f001694801637c4100060091830003804fee0001e0a89f4001c08050e300858c802a08cf880030080483d0013c880da05558c00280aef9c004e0800827007ae8817408003d700a41080962e674c00186c104400360800fe9012078803eaf5d0c000a0bcd18008c210ac000180800ec30a063080240800cfb7ab22880181440e80006080175d008a3480760812e270013e08014080179512ccc8803c08001b1845f00802808003f108004cd0043b1005608001fd22be0c8042248d80000408249950001f88038080136d00e6c880b270c7dc0182087cc87000020805e08002f507e83484a6039298003616bf2c001608001990b1c0080920801f4b00f5b4801c0801dd70032ac800e0276f8001c08002a500bc7082b208058b500111c803249dab8005a080015b2c158c802808017092299bc800c081938b0002648024080022d0d24bcc00e558968000607ebcc0022,
  0x808d910092f481febadce000260804eaf009224800a08031670024008032038e8400040800c73075b1c800c0808d0d00312c80620860a7300009880160800b579e6ae48018080de590003b4800208047c300089880480803b1100437883f40801645021d2080620bcabc00b230847800c206c04c007e08089fb00039880d208375c005e0800bb95d430880e00800b9300f9988034083130002c09a288002208004b1018e4c801822a82c00ba080123103549080020759a4022e8b2bb0001e08042890010dc8004080076d0033b4806c080055d003e1c8018080bf93000174800e08088370008c885a608022f70021f48082087f69900004880181b08e800b6,
]

theorem S0 : RSFrame.seg 52999601000000 52999601997874 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510100014514514511105515554515555515515554515555515545554514555555555554555545155555555555555555555555555145555555515555515555555545115555515515545555555555555154155555555555515555555555555515554555555555554555555545555555555555515545555555555545554515555555555515514555555555555555555555515555555555555155554555555555555555155555555515555555555555515555555555555515555515555555555545555555555515555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555545555555555545555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999600991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52999601000000 52999602000000 52999601997874 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510100014514514511105515554515555515515554515555515545554514555555555554555545155555555555555555555555555145555555515555515555555545115555515515545555555555555154155555555555515555555555555515554555555555554555555545555555555555515545555555555545554515555555555515514555555555555555555555515555555555555155554555555555555555155555555515555555555555515555555555555515555515555555555545555555555515555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555545555555555545555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999601 * 1000000 ≤ n → n < 52999602 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999601000000 52999600991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999601 <= b) (hhi : b < 52999602) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999601 52999602 RSData.cov b hb hlo hhi
