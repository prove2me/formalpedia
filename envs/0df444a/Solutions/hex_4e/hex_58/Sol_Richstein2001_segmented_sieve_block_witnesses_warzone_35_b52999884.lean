-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999884
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:52.362899+00:00
-- url     : https://prove2.me/submissions/3d814024-f40d-4430-b6a4-9114029a823c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999884. Every even n in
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
  0x2fc3e800120f099c00260800a991183b88072a13eb4006001b05c000c08ca8c00e4080035bcb67ac8010082998300018c801a08a05fb0000508052b2b6cc000608003a9329640807419f558003c0a74a000543e62480010080026b00ad5880a43491b000100e379000900eded000320801c09001c7c82c20800c910063788594123f000038184e7000223c50c400324602e8006008011c50027f8802a0804f910167ec801808000ef2bbc8c804e0803aa50005d8800608005f3d3ef1c8016a888b0006c3b4948003807ec88002e03708c004e08005a71875f0800240289c004edb941000246b0ee8000608026f500062c803c2b8464003a06e1300042080fcb50000e480d806d434000e5cf4200006086e4530000dc80342264340008080065b23c56c801e080052702a760806608003ad4c3a1495ee,
  0xaecb400260800089189b9082b8080095f002fc082400800a6f001940804c8bde680054080518900588080062577cc00c008c8f8900009c801261c830005408002d7010e48800e4cb6c400221bcb88009c0820a5b0016b0802a08011c50bee24803e08001c1009d40800a0803d03007f2c80e6c3ade000c6080052f007c24818008006f706ccf4808a0808bf7000ac0803408003c7011c2880720a59f2b00000c80540204fc03b40818a3100021c801207eb40001e0827175000084800608003130accf8802608007cf0c715c804208000e51b38d881d808001a31bebf88066811734000c0801ac9012114801a10f5e0002208010c10e60f480560fca30000c415ee8003008008cb003f988030080060700a778803c0408e0000601c8ec003a26e4a003000805f7b00fd2084580800de54dd290801607b51c002c080630d00f404801e0d1e3000180e1080003c0e36680028,
  0x5d7038003808045d9003e3880ae051df4001e08fb7000460802ce9090774803e08044a10003e8800a080021d028e9c812203f2f0000a03d89c004e080013d0b22c08090080010702baa0800608003473f16bc8002080013908004ff00bef10048080221b06a880800603dfdc003415a02c012e24b590007815a940015c022a3803000b77d80222148b1401500800e35000fdc80220807ef1000a20801208035330005c480140800fa1002d3480340804165022374801e0800293007770803c080007f080026904d539001409179d3000010803a0805c4b000ffc8084080099b0028bc807209c7b000181e18c0000824dd3000227c90a4007e056e50002a080101f0943ec801e0801e17000de080bc39f4180018080152b0016e8800a109af400182324ac00360801565035dd8801408151c30002e080e808010f300bf1080e088073000100803991006e70801a100003b412d3c8040,
  0x1a5a00026e0800709154d94809210400000e808019ab1d9df0803008004cf516990803c08000fb07f5a88134080386500077080180dd240003a0801ad706ee74800e080015b080031d036c11001c0801a7b1379b8802008097870019d8801c08069b300138080ce593c3c02fa3004d00216080276d023ef4805a08254f5000590804608061930182c4800611e9c800aa0806c5f01fdec80960882bfb0000288004080011530f8708024080002b08001197a7859003e13fd14008808007270024fc81bc16ff140140155ffc00700804c21003e348018d519ec001808023bf0008f48038ab077c00040800e71004cd4801a08abf8000a08002c50ac9d4828a08019db18007084f0080016f08002a108a691003e080006d0b9c9c8024080187d00786480480805395001214803a08005c905c7d880026af64c0082080040f0b11e0802a08122ad0000cc80081c84e40028080326f0173ac800615f4e0009c080064d1926a880ec06bf30001c,
  0x8005ab4198f8803008020b9001d28803c50aed0005606a53400781b9dcc00402e7ff4000208053db003110802a79526c001c08021e9132aa48012084c519000300805c0818c35000488801c080566b022770802c14b3e80012086984008e0311b8004e08000530b8f74802603439000100800d4f04afd0806001c2f002ee24c08400540800c6d0033b48078116394005427f384000c080158f026d54803c03267c01c409f19c02ec0875f5b00003c816a08000c1041d108006081d84b00023c805403a064004c4ca46c001e0a52b8002c08057d300ba10804e0237bc004e024e48000c083e1af000320801608023d50061d480620809a0f00bb30801e4b4f4c003a080010d08004ff01b90101401deb8000f6d98dc40202080207d03bdf08060080492b0445508006080069d0d5ad4806c9a67f40090080eac50004bc8062397c180084,
  0x258300066081dd3d000b4c80440800b9b00191c8024c7025c007808bca71000044802208012791dbbc0806e0804b31000584814208016db06b820823a926f04023002d6ac00180509540072080038f00833880460975d3f00000c80240800d0336618c801e0801d1b150c78804204e774013a2478d000340800a970028c88078080012508617880b651b54c002e05e23000020800209052184802808008510ba2ac8002098678005a04b32c00283b9844010e08006f7002b08800806bcd800b209dfb1b00000c801e066c78005615047c003c080015b080042d01071501a4080038b03fbbc80d036293405b208023e30dea08801813060800ae0d52040098aaee5c001e0800b5101fcc08018080b9ad003670806a16b5340002080396b00cbd88012080041b05ac4480040801bd71bf03c8036082aa07000ae08084080388f072858804a0805d4700127c80180832e6900088c8016,
  0x800dd30042cc801208010c90c98d0802a488d8400980800313013d3c8078083aa030000ac807814cf8c000c0b770c00101db104001eb32158001e0331bc00b620f9f00006ad0e0c00be08030df000828800c08143210000f08440351a90001ea6096c01600800ab500684c80360ac4e80050095cc8013e08010c100988c801608000e90800641028081001e1840ec006e08f8d79000038801208168d10000ec80e20801df9002880801a0339440244100a3400180426fc003663fa0800021d71c4000a074970004202e554008411de94001418b4bc00700818d150009b482a2054e18006608009553a9cc481ec0803e57000a4c80a29289d0029a0800101080044f02ed750004080a529002484801e08350dd00013880064185fc00140803dc9066e54803408000e315681c8024080b37700492c80180266ac001201ffe00048,
  0x800c774bf5688078036758018a086219100008480de084b757000168820a08000ef1be79c811408029e3072da4803202fca800181a0fa80060878f18002e2a92f40024076e6c002c083e4a100005c803008000f103a51c801c081071500021c810408005a79a3d8c805a01d7b80030080a00100ddf8803408001c100bc70804a8d04c4009a038c5801d0080358f00159883343fdda000263953b401fc083c1e100048c802008001cf11a63480186bd394004c0203dc001e0aa028003c08000c103dfe080260a013c002808ef2fd00006c805c295874005a326ba8018608333fd00067c821002d4fc000602afe0001c0464b8017cbae8f0003a080136903341480d208002f511aeb8803645cd5c00bc08044590007ac802829742c00983afc1c01e40859fe100006c803c0820ac7001164803e0800a3100b3d880040801f670858f0807e,
  0x800f071cd0a080c2b70184004c080116f00e3ac80cc08115e70003b480fe2e523001de080009d08001750f70450030080028d006ad4805408010790157ec80080800133080016f25e0a5013e05936000a20806aa300067c81740f3344006004de3c004658e978003c2dafb000060c255c005401f7640032085cb81000038800416f2f0002a093f7e9000024800607edb000300800977ddb29080b4080004f03ab1880900800d030100c880aace9e1c003008daad7000014808a080275304a680801808024cb00179082f408290bf0003088016080153706f75c801e080010701ef00806c0803707001908820c28ceb0011408000df0cdfe88088080029308005cf007db9006c08001a50cde0082b808000490d3cb08050136ab000040aecd8002a080023b080035b007465005608038e300084880462f5b840030ac0c2c00060802eb7000d5080081610e0001208369b300008c80460800dff39b430800e08004930063a4801e,
  0x8022750051f08044bc0548001e0d93b4003a080018501a358801e0afd1c006e08007eb002e608072080492b019ccc802a083b86100056880120263e4004e047d880028b3b57800200804df9002318800a01e4d4003e08002770761f8801c1043d00006080101f07db8c8032533c6000d8068bd0009a08005db055434802c7c970c0024d16a5c0006a4ee50002e53046c004a080bee5000d60853808007c31279b0801408fbd8003a0942cb100002480980802c17009394805a081dae30014f080120803095003464800c088ed3b000064800443497c00441c11d4001c0b601c01d008013df00145c8012080481d005f08802e08008711e1f74800e08003b92f7fd08058080000d56d9c08062023efc0010080018d02418c8072389238000202ac7400520800c5b01e9f0802a08311fb00015c80da080169301b17880c6525cc400c65548f00088,
  0xdca8ec01460388c00046049074005608015110036388034085fc47000060804e0801f97031ca4803c0810f3f000a1480140800b65073b7c803c080d48300076c80125cae3800100800eef003d38805a08004b1427824805008029d70035b480301124ec000c080089b003514809c08415430003ac821c09905c012c09c05bf0000148052080b4c700417080482fb260000e25b374002a080037336d67081a408026290ac46880400800c310488e880a4058720005e080184001a03a5d0007c08007b5009558801a08006d33d3a6c8054080564d007fdc801c08001510f2814801803930c000608085cd0007f880360275ac009208047b104c748817e087b7df00009c802a080307d00055880685a9cc801420800c5f10575c801e0df36800300800599713e68804a081023b003fc480fa08032f9000f30824c0304f800443261b00042092f840078080a1fb00365c8010bd37ec0336,
  0x491a9400161414b0008c27ab88000608843c003601f5a0003a0815eb7001c148014083bb4002a5a92f0002e0800b29210ffc801408022310006f4800a08019510071e88078236658000e0cb33c00300c118c023819a1cc012e01cea002140809521000d3882760800f0b0c618c8080962b94008a8a7118003a0318b400141ea5d40006146350004c0287580026080236b05b9fc802e08020470d8c908014019f48001e26674c00061ceda000ae6f236c002e08bf249000078802008182b7000328807008030d7001f9880082379280024d924f0000401da18003c0809841000390802608000c1080031305d0d50004236a84009e192160002e08097d300b574804a2fb730003a08463d50003fc802008197830000f4815032e30403ca080002f07e9d8820c080027701cd50817808001d3016380805a,
  0x8276ad00056480c808001b70786a4800c08034a5005bb48078080524300a3dc802a36aae0002409a8f8005208071950003cc8024129da4003e08010f300f7d0824408000490800287150c4901ac080136d00119080280801aad1adb408014087f8800ba080137b002eac80060800dab00e5d88054ad065000240805b1f0287a8803408224a100024080981934b001d408011a7004fe8801c08006414dd690801408001cd08002bd007fa9002a08f02c001c08003fb2617a480ae0442e00068080fe0500199080420807d53001c4c801c080d15d000b34803c08006110085bc80ba0b221800fc080392f00069080800494b000780813d47000440801030000035599e0801204230c0020a3fa6c00040512f400a402a7f400700809e8f00ecdc816408013f90251d484380819d2100071c80dc065c3400c64428f000060801871011e4480aa544af00018083346300008080460831c43000114802a080018d080028100ee210002,
  0x80b0510003548012653ad800720aa90c500000c800e08100e10000f883ac0800f47002100803e03fc6400ac080120d0049ec806608d361b00006080da2a698c000c0800095085a8c801c0658bc003208046b1000388806602922403480805f090200ec801ccdd81401b81c009c003a080002f42b5808008022bd00016cb8cd400180805f35000b64800e030f3800106d8fd800b006cf9802be3572ec013e0809343005c80800a0807f6300abcc8018080e16d006d8c803c54e784001a0802d1d0046f080b208613f3000054803608010c11de740801208018350655a480361b993000062b131c000826098c0006080044f0797a8801262869c009408193e700021c804e0e57a000c208001f701e9d480340891abd00006c81ca09141cd00002082080802c9f05409080420801a0310f41c803802d88c0012080c93d000808803408021e90c4a10801e1094dc0024,
  0xce2e80058aff9c80050995e8800162b2d5c001e0800269089940800e02e9cc004603efb8001a01ef14003408054b3003a2c80f8082bc9d0002e4801c6b3934002a08004ebd1e200804e3ca464011c08008710035ec80523ffdc8012c0800355014610808c9746c800300545c801660800b11008124827e080062b004310802a914d1c000408000b304530c8012062730004209660c00c808125210005bc80b408005db020dec804227401000060855c4f000064814809848400a20345300008080042d01f480811e074e2c00140ce25400f6080186700d6108130081568b0003308032083931f00007c800405d0b4003c0993385000024803808000f108001fd0824e5012604dd1001ba0800a8b069c6c805c0837cf900004c80343f2f1c00360800565044a90805408001fd07d77880620a1fa400b20800f430019e080507359400022,
  0x64b75c00120800a130094f8803608002770800647006355004813065c00380802a6b004c04800402f96400142b7b9c00041af184001e1a2c6800360800305124a04801ad57648009a35eee4003c08018b906aefc800c0800097080025910c43500a8080332b02ed1c810a0805f650004d080a0084dfed000030831849b9c000c208a241b0000ac80064f9070006410aa1800bc080092b1a34d08010080011b010530813e08154f100105c803e08247670001488024080018505fa5080480800cb3245980801208024f7059c2c806631aad0001c2bb2b800e484a5f000560802f090115cc801c3692f40044080077913af248022047fa002060801bd9001564807808302e30000f4823a080b38100295082c48d8f38001e122a8c001e72e39001183f80400018040e3000300ea2d0000c0230e80018128e980048b420580096080093501b864819a,
  0x6ba6c0002033958001e0353bc013c0804b1f03549c80560828df5000158803a2b17e400f26046d000d293ff7c03d2080366d008af880de09aad8700001c810259b7980100080020b076f0880184ec10800b46d66b0004408dec80016080767300cb04805002a85c00342362a40012038370000c083e7cb0001988068106c780088080078b10c15880440923e9500001080340d1f58001e0801615001b84801830c93c014aa1f6b800f20809589001e8c8016023ad800440800c110077b080780808b9100320082c4080033535f0c881b018c29800900813f27000158830c080013d02492080900441400066080229f11ee8c800a08001bb008160802a0805abb00aac4800c2d732c005a08002950ac8c0804a08008bf00b68c805408000490563fc805808008f9038e1480b4080099b01e9248002bf807800100800469013c98801808003c704bbe8804e,
  0x80002b080012505c2e100380811cb900047080240803ebf015e08805a08d1fc003608008510084c8805eadaec400140800ce5001684834608002810109c8805a12f71401023044a003f8080cc2b000fb0803c0800ab50b8048800a1e2a9c001208144730000c0802a3946d40012080006508000c541158900d453dee0001c0813843000eb8802606412c001e0809a1300046080180c28f00004081a1cd000f18800c080031d014af08008080033b05c780805a0802485000d54804002ae4c009608cbcc900006080b4080444500073880604191d80066082f1eb00029480320a91c800784d32580030038048002a08cd7e100001480640808f6500cef486ea080eb09005e38813e080ce6500357c80206f9bcc003609ba0ab0000208018190750000c0801b4f1ce32880040800bcf27fc30805ab601e4000e0800c07001640807008005170655e080120802afb007b6c80200800161013a74802208011390caf388006,
  0x80259308590881d4080017500f24082180800305009e9080042eb9a8003e0a11d87000014801e08001e7007d508030019f70001e29ad1c0022953d300048038fa000f604743c0162080d6310074708120081f4c9000090812e08026f5063cac8030a56c1400102718cc001401ea2400360800f07007780801608136e50000e48146275038012a16b684000c084c38b0000b4805a01bdc8004a35146c007c0800443101afc802a03595800080e49c800540800b035fd59080240823a890002d8801e0801df5007c54801e1ac33003400800ec30ff0f0802c105da800d208004190637ac807c0d6be401140834efd00017481dc080102b025c24800a087dc27000078800808048e5000568802e0836649000054807e080175d03e58080180c4ad0011c2c7718005499e630003c211f180052027864002c08043bd01ccfc804608005270894308108,
  0x800eb902b80480760800cfb472668801e08249d1000444801a0b4808003c08000a30800295016a5100040509e8001a080082103a60480600800a812014e480460804c15000438806e080038f00d5d4800a3ebea8005a072024000e8aefd8004001ccf801a40802b6d0011408342231294001a0624680040021af800240805d190009c0815e0801147002dc480a60ba5e803480800463009a6880a808008e120b4b8800802a1e8001808004bd01c0788024080ac150073f0802a080153d01594c803a080faed004128800e08011830034dc803c55c114000a08028810019208012080002f65054480087fd12c000a08005db00ab18803218b17c00cc17121400e24105c8012208a05c037c080103f02be0c806e081c8c50004c080b2080151119277480a419219400060e97c80004062400004e6c2cc40044072f4c00780803533007184807817e6fc000a,
  0x40ccbc0038467c8c0040036c2400fc08c8d4008c08018ad000b2c8244080035b1374b480b60803eef00d9d8805a08005270766e480060801bf70e2828802ea2e274006c424fec005008010693c5b1c803c0800ffb0155b480a80802683057b5c81620c4b2801d44b61600006a6440400161c699801380806511000558800670b144009c08346cd000534800eb70268005e080aac5001e8480020800175016c7880580801f9d006b28800c03cb1000300801c33001890801eb93dfc001e080310304960880060806e93000f0c801a0800b3f02d71880a8120448001e0808215001094805a0a3603500000880780800eed00171880a0080f4bd0003a8821c080032b098af0814a08003c700b8bc80c0b7702c01580b9317b00000483520800f2521b7a8802008000b313d828800c0803ee100067080280800b150f32408044080c4eb0043588012080746b011b7c806610f838007c317bb00056,
  0x800ab50037a4800678be500098048ce0006c080006b38c098803a080109d000d74801e25dcb800320515840022080011b07b870801e0800be9003bdc8048081b91f0016d4805035c5e400120802da10300e0800a0397a4000c080715900ae3c8038081a69b00008c801c080002f08000fb1ccf4500062e4f4000260804c0100c16c80100666b4000e0e10e8001008001bb0e04a8804a0802ea303b74c803c08038e3010eec801e29693000280f810000920801025013b7c80340802a2f00756c80b6081ba190017c882b069bec8021e4336c400280808ee7000aec842208003fd33a3d8803c04d4e000220acbe5500000c80240808d8500b5a48014080553d000e9c800405991c0014085a6c00a02ca234001408a96b7000044809c8134cc003a080364d0015a880ce08026c9009634800a5784a8001a0800167010b44800a06ff90002a08a62d1000054801e0e88600042,
  0x30038019008004b1579a988084080009501e4b080aa080001d0eb0dc802212ee080044083170012c0806085017708803a080127d0718a4801e08007cd7cc6f88048060b28007a0818f6b00034c808a09cc1b700001080163aff14000e0800e8726639880a00a3218002c03ca10003008003df055af08036080011907a4dc80281ec54c008c34c0dc000a08813a100004880240801af30d2f0087a608131e7000494804004944c0042085fbdf000090801a0801ac900be9c800a0801849003d0880148e4e4000900802e97000d60800439a66800840cd950008c02f428001c03fb40000833bd50012a0406ec001e0f5b20002408008f9004a2880380800a3d065c988036315e54003603afd00016080120d016a1c80301e036c0056080079d04d588805a6fd67c00b423de740046080018d017fd081d071d550016e0801979001d2c858c,
  0x4e8d0003808d86000ac403998002608000e502f6fc8126274c9000720807879003d24802a0802fc3018f388070081a5df00049880741749b000284c3b60008c065938023e54cb64007401d194000a0224d0000217285c00640815be10008ac80301dedac00060804bd9016db8806c128a00000c0805c090004c88030080071f020bc8801408002d70063e0801e20a5a4003a080a39f0006908072080012506ee4480b40842fb50000fc816e080078ba92e28811a0957e400aa029c0002e2238afc001e0ef600007611d42c0020080044906278c80520800d550014d0800208213830012448028080631d002b1480f00801345038214807230025800500457a80028252f48004a080d37b0014e4801e08001af7819588028082fc950000a8802008004eb3dcbf88022080018d07f3ec80fc0597540072080085100c318817c080041940b35082ac,
  0x805197006e88800e04b5bc0028d880ac00180859e730000cc816e08008690e3f7080740263080454080001d080064908d60101fe21272400de9203e800aa1947ec0024ce37f400a008001af00d5fc80020800bb70013788070080065b05a318800e0806d9900119c806408007cd00a8cc80c00c231c003c438e4c000e13e0d00024d5aef8000404a7c0002c1e0808002808028bb00b328800640c29c003808088910001cc80289b02bc00185824d4010adcdd68008a06f7640036768ae80024057a400036a643cc008a47cfc0012c057f5800fc0e3a10003c01b6b800ac154c2000aa0b5ba40126080289f022280811419139802ee0806d610029b481a218136800604ce2b8002a0806ca100245480120800355c540008054030ac80014034ff0001633858c005a,
  0x6375800e808004c10034688684455250003c080039706118880a8399978005cdc0df0003a0801d75002274802028900c006c0800581009ac4800a2b2c30001208359e3000054804a0800851011308801e08001b7053efc805a08001c91d915880300801343004448801eaab6e4000a08000b5080015b0aed09004e05691c000208005ad015ec8801202f254000408018b32190b4802608de000072080017501997c802808039a70006848086080064d043dc080be01f25400786e3f94008c082b1ad0004f4824401af9401280803e7702fdd480ae2be398003c0e863001900800b0301e27081280caa60028808009a30fbbf080484862800006080169307a13480220802419006210802c45e91800702583480026080307108e20480ca0800d8502abe880120800043131c64801808010bb0aa75480120807907010c20800202891c003a08000710e440880145000002b6aab2c07c,
  0x2be6c0050198f3400401338e400260a01f8004608094690001d481ca656d28021a44f69400140800b650380ec801808003550042d48010967f8c00cc0800fa104bf6c803c0800cb90017f48006384f60006808003f157a87080120802f7d032dd480788f49f400ca080aa35000a9880660803bf5004af4801485e154001071cc9400c824285400480808ec7002b1c800a0b6fa0002a080538700072c80322e8ce8040e01e32c00ee08000ad016e9080aa2c324c018004e31c0114052a44001c03158400180801ead023cdc801a0804ac5000b08805403ce3000708a1e3000ae046cd400540801e0700b31c801208004eb0035e88030080006d02f838805a0805eb70077ac801a08125150013a0801e0ad0ec002278b460002c11d8c80006a64eb400d20800a31004dc8805e5efdac013808001e708002390404650062,
  0x800be1005568805ab6b3140014d6bd9400120807a65000c08800a01b24c001e080008303a9f8805c080003b080014b8871d1005213f32c0068466f9c00220800a61019d88806008007ed0108788114080016102475080ae0810f610003548150088e9c0026c93c08001e09f17c000a1185d80012080006baac274802c7587f4001008348970000b4803e08024d9025ba0816e08045f500214483ae5ae6c801b62e8d5400060800565338890806a08f82c002a08005113ba8b880507f3ec8020a01c5f4000a0e3f40004e08002f53a803c800601e7c80032033b8c002e3e2968001209069c00240810a110020c4801e080025908005030074d1000627765c0024023fdc010201c0c8002003b5d8035a142de4009c6ec0a4001c0aa7fc00380823df5000b748070a62ad4001e2f8578001820a4080042,
  0x24d34000caab24c0028033864007e08000b5300e5880a20800a1f004f5c805c08053fb005cfc803607b3a002e0080006d30b9a083660811a7900015c81fe0801f1b04efa880e4080033b00a2f080200213500024080319f01565880ee5658cc001a01b6c800120dfab4001e1677e8006408007b5018210805c0800125bf9698804617fc340012080d495000d688006811f44000267ac78002a03851c000c08128cf0000f4800695786000a20813f690001ac80482b255c010ca94d0c003c0cfb7c009230b7580264080259f0007d080701491300032c815bc001e0800c0700a8d0803a080010d093954800c102cfc0008080159700472c801832c05c000408034630484ec800e08027b3009ee0802ebcb2e4000e0808c1d00026880100800e4b0a8108809c16881002540803347001108804e0824539000274835208017330201a88018,
  0x8b7295000024804e0800a3900537080087619e00018080623b003ef08070081686d00021080f00800425006e1082de08051d3005a5c802208041f902979080ba080786100024c800c0a170c008605d6e8000a093769500000c80500800493005254801e08049e70008f880540800a8b03e200818a08d87c00b408074150010bc801a080016101e110805408027a701b8a8807808000ad0bb8f8804e3a4a9400b2080050900ad88803c080043f0429c0812c08000e50ee60880180332880050080023900e638808a4bbd4c00e8ac841403b40801f4901dd6c805051449c00725d26d8007208016130d4b6c800c97fbbc0004081917100197480d205a420003c0800823904d58800e080191b000c8c8028080398b000fe4802c2ed9ec001208000ef080030102a941004e2466140046080565f000648805601b73400220649f8001a080017502c8c4801208000c708006a101c85100604c0a3000540808231000688801e,
  0x800e7500117c803603c408006e080011508003a10428e5004e45709000366c529400180808a79000d3c80f0b0b9dc02200800b93003a1481b0481e3c009e0487b800484669580018049bb80034904e300012080cdbb004bcc80420801c190d24f880620a826c00a80800dcd02146c8102033a10004608002d702420480200819cc900058c805e02deb800da080e3230052f4804208002dd0b1770803608070190005d4801c0800419016cec80321ca8180028198c780096085438300030c80262c5280001002c0a0004208181c00c04a180401280bf45c02a4060f6c0398080064d0060ac800608000c5019028801c08003010105f080320802fdb00a86480221d35c800a8080136908da68807a08015c50016dc8030057fbc00360801f99003b98801c3ab66000780491d0000808626ed0000a080361262d40010080119b0b79e48084,
  0x5bd8800126a7394009001d4240062082bc3d0007308058080326b010920801e080009708005e7040ecd00020800233080028302d461005a909a34001256fd680018080cf1900317883c0b53118002802b398006605a6fc00080896a9f00001c80300806b9300079480a00803167015c84828a08025b1002a58821c08091f100398080160802185001854800c036edc001a0800eb10049e8806c08059b10135d080400800293015ab0804e0814aa9000ec4805accfba0006e08013eb0b4154801c438a2c001808001c10472ec8048022c7400aa08013910017a8801e0610b400226ad238006e0801d7b0013b4823e089be0012208012310016848042085d38007e63ddfc001e5ec7e000100ae9c000540801607068d1880780df00800180dd538009008000ef0105d88020317ed8018a04f9bc013208000c5080019902a061001e074cf4001471939c0004,
  0x53e68002008009eb01e93880180800d010ba418803a1916dc002608001eb00e0388034060e70000608edf4002a08000df0980d0801e86220c00183c090c001a080438b000410818a08002231a6eec86e60276500004080078d030c188062081f65700098c805acbccb00046089203f00006c80147ecc2c0030102fd400160801795081450803e0988f400180814e5d000d6c805408023d50094cc80663ba430000407ec7800e00800a7501503880100805261033fd880420cd2b4004a049f10000a0800a39009ad4800208195170014c8800a182bbc002008003051f82bc800c0800209514e14804e6243700058080247d03642081a6080010f08003f5021a7d047a23fb6002340898d8002a08002e70292c480b20803bff00fe40802a08005bf00a32c80380d61b400a017cd84000c15de240002081b9eb0003e080100802719071e80806c080003b08000ad0c28990048,
  0x99362b00001480640800f07011d3c80ae15b370008608807cb0000bc8060045b74001052920c001408036d105ee5c81f8080076100fb8c819808a03010000448396080019102c29080728b5ebc00a608006f100d2008090080040f0469e0801458929800227255a4002a080153701806080440857a8000c01e280000c05e658003008000b5080021d02e74900160279540012080742d004b78802c82d4e000042b42f8006008002ab2c8ed8804e2fb7ac0006080178d050df080b408017ff07e378800c7233f0002a086f64001e45792000a8024db0000c08000c7080015b3fd2a9009e08223c3000154801c0808341002f3482e83362ac051e0800de7010b888046080142102e1f4800c080002b0800089056ea5004a032ec000280800823017b508014080078b7b57688034080215f003a2080080809c49000e50801e0822ca50002d480240803659005824808a0777c800d81365f800a0,
  0x82affb00019080480800b65b52500801c08000c508002e30352c9000e31b404003008002ab00a2ac80d20800c9d001438818408000492266e080a4275f68076c08009ad058380803208189a10012ec801220a5d800060809b35003c34804008ae59f0000248006080159b02a5a080020800f6702407c80ac0800241053a9c800202a50000100800b6f027ba0800c24b028006e0a8c0400165682c0006836e3b0003c03e22800422c2f9400100800581016c7480180801b410141e4804208177b30001e080320f2314003608005fb002c508018080c03700812080642e77d8001e08009e30018e48042080ae6100481883385587a8014a08003e501c97c80dcb1c4a4017c3783bc007e080245f0012b8802808003a1075978804a450194008818b0ac00060805f3300f168803c0802f290827d0804e081f64f00018c802408003130059dc80360801b31038be08018080038b629550800c08005290ce7d88092,
  0x825573000744813808066e300bde4803c08018351b91d480260859f0f00014081babd34d400ec0b69ec00280801669009f5480ba080881f00ddd080960ab4bc01224cec4003100800a812b9f2080380209b0000a0802a1d0229a480260800869006050801602381400180834a8d00011480540c9c3c001a036278002808004eb08abe8802c054af0002a080fbc3000c5c80880800955009114802c0222ec016206d0f0000c080003b0c488880642db8b0008a0903a2700005481b008070ff0013748032080b66f006298800a08002ab04338c8002099c24f0000208010080061fa38d8082d607ce6c03ba08227b100012080382e3810004c080bf71002d78802caaed00005e082b12100069c800608084a90010f880240800097032eb080800801625005db0804c08009896c0a38802602c974003008064150015a4804e458270001e0801e3d0c4514802472c56c0004057a14007a,
  0x80013307bed08026083754d0000f4802e08008ad01a3b8801a0826fd100008c80229de39000d20802287005f948012080076d006c788012080035b080037700e40d002c3ad0bc014e19eff0002a080000b080028d1f16ad000e095bc0000aa8b514007408079930002bc800acf07b00014080618b001b08805e08000970df4c48086bd5d4003060b6cb4037c092c4a900000c80c808017e10183dc802e0800293082d70801440c1a80018080881b0022b88012080b91d000724802e55e1f800483469f800121c796400480807e910010a4807208021af01cd10803c020538007e08022390c13a48014022de400167ac2f8006208136130001048030080058100555480403c036c0008080368f00076c801e2f93d8005403adb0005808230530000c080325a1984001001a5d400360c1a1000980c8060003a8afd5c001a6423e8007ecf4c7c00c4,
  0x274bb4005c0804be3004814800a08002a11060b0800e04b59c000417a984001e08012d10193508020121e50000a0807dcb015c3c80ba2aefb80314080292104288082fa0801a05000c44819e5380f0002208005db12405c80480ee41c0048080045500b6048032278728000c08f3b00004081d41300139880240953a000a40e6d68002e92b764009c080041b0051cc802a8a11d0004e08002c5469bb4802a066000000c037f68004208000492678ac802c0bc12c002e189930001254ee2c003c8acf9c00b60800b93003598808a36b84c01da08059570039a0836c6197780208290598007808010c1003678806e01b41c002a0824ee9000de8801608225b9000624802402d4d4002a08030c700069080140885d7500002880160805a85005f7c803008002a500e22c801201fa28003e08081530143fc80040a4af7300000c8042,
  0x49a268003e0800313038fb480cc096b96500002c804c6d904401220d2ab8014e08003fb062db4820004d1ac0022080277f007f988036081061f00294c80fe08000a308001e7090d41000608021c100e864806a3e322000440801cb7000b48801e045b6c0048518044000a08026ad003888804a09126c900001c80706cd374000e08001bb022708802e0801b6b02996480682d0aac006c0800cc701882c80520caec0006c0800233007038807408446e9000080807202395c00d80800d3d0410cc80b808008bd013a04824e16fa20004208519a700014c80280591fc00ba828f7800e40372f003022f7b240244032c4c00e40291e4003608000431b0e70808c08040a90392088060080069d02780880120251cc003c08007eb0172cc804ca58ff40026081fac5000098806608382e50000d480300745c4006c0297ac011a0801b2500ce80810c08039cd0496388066,
  0x1fffac0192080018d00f7a8809a080dbf70008f480560800f070df778801e0807fcf000a3c8058080038b2c5e24801a080042d3685888178209dd8028225fe9c008406ebd4004e33d2c000506722200064b6f478000608075d900033c807e080dcc700051080060809bbd00201c80260a9d55d00000880240800257011090808a07131402920815d37000bb880800d9a48019614db940038c33944007208008e9007708803a08007cd001dac80623c3d4000ea4735dc028608013eb06cde080da04d2fc004808473c3000104808e0800e9500f1808056088ee6500010c801608006d9002f58807808009ad45ae488030a467d800020800209038aa4800403d7f4003802740c003a04afe8006e0803055028ad48034028f8c005a9678f0003e024604025615001800de2b10f400b603b960001c080e8db002718801a5c34dc005e,
  0xd99f640028080008b01a8d480060306180038028ce800280824c830000a8807e608f4c006608039e50019b0809807ee60003a081c96d00057c80b008126410000f4803609aa20010e080c6cb00055c801008002bd00999c80020e9b60008e0800329080038f02550d0062549e8000160801f9700488480603c969c001a0804561002ce0800a0b486400e408012b3004764803c080029301785c813e08026290039308126080089f014afc84280800527027eec80221b069000ba172a94002a0804285000528803e0612a400649966fc003e033bc80040d9e738003808093e5000ea8801e06bd1c00420800097032cf8801e095e0c00820d1ad80002386e6c004c01f62c003603e790002627a98400460803481001248805008009d981035880160800dbd093cb4802008000678c7de4804c01b0e40062080006b0800347090351016c8f713800ce,
  0x8a330001a08069d30118e4800618000172c4c1080100d11f0004808216b30000c0802a0800371a1bd3480ea12862800b0417bf800100808a7900214880c808004eb00453880520802be701838480d208007c961e24080c8081370f002b1084a40d847800b80819ecb000f4881b214ac74005492915c000601c720000408024cd01852880440803e29003610803a08004eb00cf0c801a1e7f28004e0e5b4c002e0800329076cb0800608125650009cc803c08002cf00b2a4803006c5f4001401d5cc00480cd61a90000048046037038001208001cf0087e4803e0801edd00083880a6154884000e0eb6000004080417b0013f880c008000f10537788134080683b0004d081d8080018d08001fd0178e1022a022624004e080399b03e75080480800239288a60801c1000047099078801e080b1a9009174801a024538002e13c08c01349fc9d4004c08004a915ff8482c618217000ae,
  0x84392b0001bc802a080002908000430decd9006c080026b1302c0803c081c14b0007c880b00b67ff300000880e4c0232000be0800ddb007f74805c0cd5dd500000480061162a0000a09b49c00083e2ec40066080013d12ff70809608005ab0048bc80a00267b402d2bf7a60011e0803e0f0061a4804a9437500160029670003008003c70a923080a81ca52000188c085000120803cd1003dec8002a4694800c40803d33003fc0803e0bfc6c000ca09634006a02ccb80078c9e7a8008038b86800180c68d8001c08002398fe800803c355bd80050658c1800e405f1a000d6080f19300036c805650beb800c02e9708047236defc026c080a44d0001fc800608009715ed380800a0803d430004bc8068080f60d0002cc804208008230ffc98810c10500000080806947001e5080666eb24c0070080f79f000594807e08020b10ac788800c,
  0x804b0b000348803c0801b23000e10801e08032e900111c80840845f4000254ca58001818d76800400c97f80014080064100b71083f40895d7f0000a8800e08498bb00047c811e0846f00008080078b04972080700800fa728e4808144a8a0f80042078c8400140800d8b27134c801c0815203000144807a080109103c520800408056f300031880720b1fb4002408000b504b87c807a96642800400806b87004c988132150cfc01761ad068003008002bd08006d9006999001c081c0e1000ff08030453f9000240802443001548800e0804165003c1c8018790c3c002e08003fb8d00c0800e123f74007e0800f4d0015f8801e8d3cd40018082ccd50000ac807e5fa2c00450080070906ce208280080b2d3000de080500e4f80005a080e61d000224800c0806fcd0004848058080123700decc8012c5436000360802b5500a7dc801e6a0fc8002c14152000b445cc880046,
  0x8094e1000308808e061d9400300811b21000504803008007b501fbe4806803a7e400463ed03000080810b13000a40801e0335d4000a03be50000c0800e090075788012080092303756c80260848361000118809a09902403980802f0501342c812c121214002e08024fb004fb080a4acb178000a7f8d440024080077900756c80ae01c0b0000e0800f1700da44803626336800be0826d53000894810a080028101cc4880dc27408000ea2565540020080109301027480a8089eb5700001c801c08000135dd464808402661c001424297400160380880042445c14003208016752ba02080c608001b702b81c820a0801de107b70084140815401000d88800608225770009c480040800623a25034800e080069d00f8f8802208056890029c4801201cd4000960804091013c2c801207f2f00218ae01400036088a8bf00004c8034080098f1e5ba4800c03aecc00c6,
  0x80013304215c80260761c8017a3a2104050818e874000e0284a800100800107159048802a08004a30d032c807208025ab03ba90809610bda400141500ec004c080051b03d98c800208000df047ce082b0080028d656d00801e02b58400720800097058aa08044080b98d000638802a04983400100802c8700378c8020c8722c001c0802eeb0422ac8008030f94000a19aef8004802a648000e0800a57714d8480cc08de1f1000034809a05e890009617ad4400120804fa5002580808c6b4338001808000a308003a102d0e9007c080059300f84081da08001750101ac81fa08004cd0078088022083192b00042c802a08001a308001bb02130100784309b000327a5acc0010236bbc002013da74007e0b701005f46fd838001604d244001e4df400000e0803571000db4800c0c5e7c001801fa74001c0af824000c07767c0062,
  0x801b6b0090d481085358ec0118080738100036c81c80808fab00c1bc802a02c08800c8080012508d47880580800af125d178801a062eac00d80801c2d10ef6483240ba7bcf0000048040306c0c00060262e0002c08245890000e880186585e8000a06fd8c01b8073b14005808002d700657c80260807f430032d880160811c9b003bc48002080ff4d000bf8803002eec8006464b5400014084bd310002a880287dde58002c01e8f00022314bd400c008000290e4f84806c081929b0023ac814c037604026e817920003c0800fe906ecb8803c024b10002408000e5695748824808003f501c0888334a6bff0002a08005fb0041c4800e6f68c000220808a19000c9c801e08103370006c080200891c2700008080401f11000002181a8c0064080059515aaf4800e16e878000408fc10001a185054001e050de000060804d59001edc8040,
  0x801ad70014e8803c0801ead02b9e080860c46f4d000004802a08075f501c1008058089bb0009808009550cd5e081a2080003d08652c8050257d640016080089b017b50801e08ea0401ee08f2a80204080132d0074b081840f4bd8006036bb3800201ba468000c08039fb0550308034020ce8003c08001ebb5c950801e01a3940026323f3800165b6944001802de940162080095f015d9882120b1a640060bb09240034080011b064f8c8090080006d089fdc804e59f0400014080021d00c068801c020ee001880bb75003b4080078b0e96d8801c945d500002081b4a30002bc803a080011b2b5f78805c0800abd007d00801604faac00240969cc0078da0f7c003c3bbbe4000254aba0003008024cd002d4080880800fd30b1450800e08016db007e1c80461859b80084133800000c05f508005008011f50ff4b88006,
  0x8006b901c174810206b128018c08005e7053b7080e408000c50254c8828608e2b4000c37f17c0008b5385c001e08034630087e8800a080009d019ddc80780802777003144803c03bbd4002a08a048002a2c654401c4080037300ef3c80d20800b5709d868801008009f77500a880540804fff00efa0805a081aef300096c808a0d3758003c0801a2f00372080ec081e30d00105880a2b367940016266f2800740800fa7003490811808004550800649005ac1002c08000650236d88042080040f7bc65c807e50574802b808005c90098a880e4ba4e7000100800823006330801e0806f1701b474801208025430033f0801e08009e31707248056080023908006fb006fc9000a16a76c0006025c98003617e344021e080127301888083060806409001c1c800a4bbe20004e71d21c003008c998b00003c8054081480f001ecc800808068ff00cfa4800c03f824000404f4f400360802fab000ba08024,
  0x8006fd0af050800c08008f5002e98806c129e4000e03970000112060dd400182fc19c007e03e6d0030613e83400080804eaf0008d480c617ed38000c080009704411081ba0802d710015848008d0096c00820800d3d0480a8804e0803d1f016704802a02dd980008080139100288880164ff614004a365248001c08005db65ab108098080002b354ac0813c02686802600834b550000588016080067f006edc8002ae03880024091430001808012af0025608088080043f0060f0804a02767400b21800011134fe8806644d3b401e8021994003c08039bf0285648076a359d8003210dbe4004c8c994c00180800ddb746a548024080118d2ce734806e074ac800be0208a4004e0cea30006c08018d70016088168adc5c80108aa3c58002677a65c003c17e9e40024175e0400fa2301a800b6,
  0x801d350955c481a808044170207e480e6086fca10001d88036080bed90056ec80880286ec009201cf48003603c38c004008041110128dc803e08002cf01144080220800565243ad4803808005f31986ec806608000c50221c0801c0817eff000258801408000e302c42080fad65c54003208000c703ee188028085e27f0000788026d2a7b400041bebd400244c0854001e0e8fe000060806fe9001fec809c08004c7013ac4814018bc6c00a20801e2f00c26881d40c4810022e08031f7001fdc80ac0809fb3008bec800c08178f1001c1480240d0434001e09282000481adab0001214eb9c00c811c8ac0270071594008a08016a90106a88090087c280004080020b056100802a229fd40048080110b003e7c801401cd4400164e24a8001208061ff00042c801241b6800008081bd0d0012d080101e86d000c608004a300960c80780843a1d00009c8012,
  0x8631450000e0801ea9076c000a080004f2550f0805c082bc75000ae8803c0289a000120802485000d048070080416b02aad4800e7c3040000c08009771c0408808a69146c00c0080011b02fa9480785b0d74017208001a5080041b021fc101fe08027ef00210c801298f5e00606408e7c00360803095002478800e04ea3c0034080004f080005320e4dd0008070244000a033f0000241eb6b8008cc64660003008de24d00004080120c21dc00c00d2d9c000c08990c700001c80188c5624001e031958002a0703b4003c0800cf719a5b4801205eca80018087bb05000148801605973c001208383590000a8803e080089b25e5d4805e08005812474708036974e2c000612343800740813dc90001108030021290006008001a50101b08090dc7ff00064080020b1f4628809802a24802560b60c401220888e4f00008880ac08075a10065108056,
  0x5366400780800a75cd9404801e08000c149812080080800761006b30804608cfdc0026100d18001602eb6c03ea08006d3007e78823c3146c0003008015250058a0800a1f90ec007e08d15e5000030800c7c8af80030040488006e080356f00055c800c5ecf7c002a08020ed00449080a01bedf0004e83a8c40002b23610001c03ce8800440ca330010e08000df272b0c8070d1fa9c005cd50e7400d808010870ce24c8064080076d08cbbc802c026ca4000a0801d6300865881ec080020935af0081c206171c000e08017ff14b2a080060857b8300016480061a8f88003488e120006608008f5491a8481140803f0d00c68481f808001a501842c828e0801a690280e080f609ee70100000c800e02a9f800060823de50002d4800624cac0003a372924008c0803b810003f4807e08009590627f8800608001f7017cb480460805921016da08020,
  0x2b5780060c7d958017c0a4b1ef0000108046c0dfd401260801faf0ced1880121c3824009e174ce80016080039706af2c809004beac008a080a04f0032e8804e0800335693e94807a03a2f8000c05279000460802b7b015204801e080146f052b78820c08190850002f08064106368000278b4dc006c0801ae3000bfc80ae820390009401bdc8006e08d1a7d000064840008006b951f56480440804ecd00a04c80a20804031023c20806a08775f300003c803008013eb0035f480061fc860000808048b900053080c01264d000120d2944000a084155b0000a8800c0800011080005969300100240800161014d4880849782d000a807eae0000c096eb8002008002a50064d8801008002813c1f68800e08022a30dea34801c1d5fd40080096604001608af90f00001880e47b6420004e080276d0f89f4807a2b52f001b00800b29001610811e23d33c0054,
  0x8003f151fb7c807e0802987003fc0803c0fb9280188080815f001bb88402082acc70003ec819e0800d8d00dcb8801c080001f10eb40806c7353180048149808002a080092f041cac801e0340c80006073dc4001a2b0468000a02841c0018080018500a944800e0209f8012a08001b1884b2c803c080599901e12c806e08000670800139213401006c100008b1f0438805a0b88dc001e857288007e0801eef013f54807802d46400a6080015b0a0500809808002e3080079d008171018408003d1099b88806c032bb0003608053ef036144808c091d13300001c806c0802333010cac816608140f3002ce8805c0a7030016c46594801400800dc90082e8804cb794e0003208415490000648210082ffe7000074800a0e9658000e080205f01880c8016081133b000840803208001d30229cc80283bb7dc001a0802e6f056e2880720565dc005e6127f800780806f850003d880861180c400fa,
  0x465078003607fbe400ba0d1bc8002c038ab0003c0800fa70030b881fc08065e30080a081ce08a40e1000054802612008800120800f0d0079f4812c080be75000884800c0802353000a1c802a03a73000be08061cd00540c800e080c2b30004b88022c685ec00800800101080027707cc55003614ab980022038d0c00f6bb1148003008004a349e1f880428e0bb4005008004c163304c80dc03198c000e10010002ec08002bd06f10880d40802327001580804c068f280020d79948000a03438c006e08b662900002880161b3ffc0048085168b00014481a001e1f403d20800c7787c808807008065710037c8803c08030bf0021c0802c05dab8002e0800083c20b14800e0801a170015d0800408092710040f88006c1773c00500c794f700000480126d9b0800a03d58e80024cae750002408013d9046ea880262682ec0148080f9cd00021c8018,
  0xab876700000c80662ef02000080947af7000010806c080eea30014c88004080c3ad004b908072126b040020080064d7934fc8046031b000008026ab0000c08000df53685880369a41f400a808045e302221c810608018e50034b0800e080ad5300059c80180800fef01cdec8060a36cfc002a08005cf009f1080d00806d7f000f30826408001b71435988008027c880034acd73000c608010c10b439c80fc0800eef00369c800e130750004c07a328013808006f1224bf882821351440032631c4000228afccc008c0814f8f0002d4801008004d508006f7002eed004a247d30000c08046c703630880120800dd524916c80f608002772a7348803c06f7f0001c0800dbd2a6fd88056080a27d001e74804608003290abf60803208013f3162884803c2cfddc007e62a0880120344578031c08016190752d080140810001000e488010131fb80038080046907cbc88018090141f0000388010,
  0x8003ad020c948002080648d00071080220800833002994803808017e90009d4803a1ec048007aa4780c001c18438c000c0800d55015ec480360801b6b013b18808c05e580004c374fb8003208556df0000d4804008001b7012bf480141683a4009003292c02b202805801f008000e3015408800614e5fc010a080016189217880480800fa11ffd68827c08147e30015b0813808779590000a0800c080021d00d85880104786f8001a0800869005684800608004e1d0c4388046080733d00038480180d8ffc000801c954007608002ab0211b0809608002870800515007d65000c42eed4004208ec98000675c2dc004e476c400026080001f080022308465d0046033a6800c6197e7400de080067f00d02082ca101d24001808004cf0136a480f0ab6dbc00028a45580018080a5d9000b38810c08022bd01e1b082dc080024b0090188080080110b0042f880060803fbf0594948040,
  0x4c9f4c0060080221b008fd4803409558b70000248024080115f0027cc800e094831b000010824ccdaf7800c6b3cd8c0036101c0000303ad3600012629584004603ad1000420809ab70013a4806c080067f179b2c802a02c940003c3e2d280018080045508004eb00c2b9003e08000bf080020b023925019e37922001ae04a1e4017a080035f55d19080de32046c002c01abb40004964734003e080768b0017f880580800dc9003348816a08070750107b4824c024f6400487ae8dc002808039af000594802676b67000480816a5f002ea080a00800cb55abfa0804208009350022748062080067f80429880040800d3f00e6d080420805f35018ffc8050020a6400040806a7500df74801e08001c1008268808008003add68f58818601ca5c030a08010f3008c8881560800c41005e74803c0800fb3026cdc8036088d0dd000048801a080061f006c34801c08012df04a784809c0592d40030,
  0x800347c1ecb4802022ffb4000608002b300b1d0802808001fd0396c0800c08000e5089f8880140800a3100568080069b0cec0066080179f025648804604c98c0012087e52300004880540805d790014708002080274d0017e48006080024100c440803a08006530038c4803c0800af1001a1c801a080074f07072080403bee60040808008290235508008080035f010d80812604a06c002a0800d8b0010a080580800061080017f027c310050086845f00007080c604e46c001e08268330000c88018b6a8380006061f1c0022082298b00064880c8086e46b00006881180806187002a4880a8080700f0010c8802419521000e011df70004c0801a4d00e238801a05976400120281c0006a1988dc004808032ed04b924800208005c9002ac8803a07e41400445914b400640801c3d01fb5485ac0800a3157932480800d83f40010092d6c006807f924003402108400860802f6f0013e8801e,
  0x41608001e080a8fd0006948006026740003008010a33e88a080423c91e4002a2aaaf8003c0817cb30005f0801c0801073016f688020022d080022d4624400360800c410013f8800209f137b00001480f00803565001acc802a08009ef30e63080a6080019100c1a4801a080229d0048b0802e1a65bc026c470cd401fe08535af00028080461a2a3400840804d29006c6c802402703c011a0800277080029300d4d100c202bcac005e4aca30015e08023090c88dc816219b8300010c2f3700006080018508001c902000500300807f4b0136d4808032927c0048340804000c080481d027fdc80283f144c000e080259303181080104237b0002c08000890bda488034040bf0001e22d36400a208019b100a7708050080c03100473084363364a400260ee43804de08004eb0073bc805a077058007251099c002099e24c0012080385300b8a08022,
  0xb4f0a8004408018850273d08054631a68006401a580001e11490c001808020510060248042080298f066b10809c0800a8504b16880667b71c402540aeab40016080118d003228803608002dd4ea9d480384b9d1c00720803cdf00c628800a03411c0014ab4d1402220976c5d00002880a01aec08008c0800af32c8c6083ea1e81bc00340abc1dd00000c80080819f250002ec8010082ec2d00015c801a044d80001e08018c100773c801eb939c8004c082085d0004b08014080089f40ee08801e080467b033194802208006a1005238803004c96800121b114c003c08078dd000474800c1780ec0006057258005408002c58fa600814a080947b0008f483cc080017500a0a4800e059798008408005d50ada708082028c44006c08962050000cc802c080041b0047248016084daaf000030802c0815a4b000b98804c01cc200032080017f00ba4481543d63740266,
  0x4e08c005208006cd015540801408015f70023c88030080048b0129688052080016708001e707038d00785024f400180833485000054805a080017558c5c081aa08001bb352b54815e3e1d90014a0b548c005804ce9c0092ce1098002e080125f008afc82843847fc0006a1894800160e169c003e084af05000290809008397190006708004080fe63000138800611d51c001a0800515016bf88010080116f005a78808c0b83d000580628200020080059f71af208016080002b08003d1123ce5005a08007512f15408020084a0001c008012df091980802008000c532da408010080276d0014a0821004e600055e149b44003e0801f0d000bc8803cbf7cd0000a05cfc40036029af00002082e3450000dc80160803d37001ce0804410a51800a80800a9f57c028804608000bf08002c504260d0020174bfc005408071690129ac800a080001f08000a729e2c1008008005090683c0800c080265903bca88058,
  0x80003b08003f50f2d8d00040803b9f007944800608004a927a12880540801a05015030801e0248940056080031d007b9880de05decc0066080bf0b002aa0807214315c000650845000064e580400527d38800210080051b055e60838408002ab013e48833c080d1570004208036028224000c080006d04971c800e08019510022c08010a75fe0003817e210001235f9d4001e09c970000c01e0c8005e080010708001eb06bafd0026312dd000120847b0100008c8052ada888000c080026b036bd0801408047ed002608801e248104003a081c30d0000d8800c0844fd1000060802c080277f0006e8800c080102502bf708048818360013c08001e708003f100f37900020ef68c00f0461a2c026a0a2c7e9000010819e03d64c03fc08013c33481b480765b67100030081800d0015f0803804c6c000040800599004a2880421c3fec003c03ab6c001e080002508002930a7101000e,
  0x32ce38001a05adcc002409b1dc004c0a4cf401986c1dac00360445c800ec0801e2f00c7c080640804bb50030d880060800a3d009414805a0874249000048800e0801e1305858c80962a51b000520800aab166d7c813a086cc801680817f21001ef881a40826fb3000340800a080206303e49c8018080007f0800277040c1500680e555c006c0806779003a84805218615000440a5d48006608201fd0000c482a60800b93005f508028080011b69dd40800210decc002a08017e11df618804c3f3bd0002a080044913218c801e083af210005408030900f60000c08c6c5b0000488062080036d03418481ae08004d5005f2880a80800cb502ecc883d4d282d000665722f400b20800f0d00a8008006080038f5291348008d197c40006080335b0899f8800a06d32c004202f640001a945994007808060df001144808e045300009210169c002a30a4f8001e,
  0x66fa08028a080570b00c83c823e080164f00aff8802c0527c000060800137011fcc800a0800a7b01506080120800043437f94801e0627c0003c0800c830fcd38803c01daf0000c337218013e02b0bc0062087db1f00011880180aa858003c07421000040553380018080ff0d0007388012083acc004e0800d0100ab78801401cf300010030db0000808002dd08007c3007701000a0d2324005a0800edb0037088042080016707b21c802c2cff0c00c007816c009c11fb84003c0800ab500c13480d2037f7803b8080e55700418881dc0402a001c81537d0004c080004308001e7108769000c08515290002a08012100020b0839648068846cf40012080059f08d8488082aac91c003212ee6000160268bc00300cbf1c00ba0801343018de08066dbe3f40054081415b00261c8044118e6400fa09f990006e081df5f0000c48046,
  0x2101c800ea08019cf04c1348012028b90001e0802275009ccc801e080097700241880360804f3f0023f48074d19174000a2a3c3000540803103002628801e09921c00065ae880005408001c90192788024080010d026250803e0800463006064800a0800265006c00800208014d5004aa48028034adc00120c2598024c02cd30004405b358012684ea8c006a0811563002718802a080098f002bd480300804601002bbc806808017bf0025c4801208040670208a0832808023c902025080148f373802ac0800a4901e530801c080229d048648800c080002591f380807805e350003208097b100ed0480420285e8005a28fd74006063953c0042080013d05df70804608019db02171480800eb34c00100e13cc000608c5b8d00007880541883d000180802e010226e08018024150004e0a1f0400180ed9240008037a54013e080038f21734882f8,
  0x2035a4000c081a231000bac801e7c75080032080139d00eaf48028d81aac000608000c50800427047ce90012730b8400389e1f9400040821cc100015c800c0a6af40066052cc8003e5d1d2402760804e5f004930811262268c00780929c4003601fe30001e10ade400300821c2b00012c804408038ff00256480100800fbb35e7ac801a08076f10002f88022a40a3c0042036ab00018080009589982080c608012290f7be4803e0801fbb0d28d88006080018d12668c804617d18002a2435764007808067370006d480cc1ced6c0124025fbc00300800aa90885e480b6081bfb5001220839c0800c770011d881026ade3c002808001cf05bb0c802ad167c0001801f650001e0802353012a1480480800119010824802a08000675af2708038080002b055c00801e080ed110006c4800a080008303b91080063e364c001a93afd0001c084dcd50003d88078,
  0x80079f040680801a080a12f006ff480b2080913d0086e880501ac038018c5f33f006fa080011b0a2bac801e08000e904b000804e0800f17136554802a0802441001b30803c08013370423d8802a080004f03cb9480387102e4001003545400360854dd90001f8801e01c29c0086080003d064c00802a089191b000044801c080bf5f000c84800801d02400645cf6ac00140800f950011e480225f13f000082055200030080014b34e7c0801e11d44c019e08020ed00fd88805a08034d30004e4806c080327b000b24801008742c00325bd8e8004808004cf24105881561cc55c03b4ade60c00c0064dec004e080121f015d88806608008ef016c3481c202783800be1162bc007a0800463030de88018454b58002a0801bd901c6c4802808000a7080014b13851d0012080f175000fc0803c1f417800a21b2b14001204656000c0080319f0005a08014569c080016,
  0x803e1d002d1880060800119080017b01b8dd003e063800001202402c00120834b13000068806608002b306908c8022083d0d9000048801a08e79c002808030850148d480020a3f60003a080e1ef001e3c804a080024130044880300a50501000008808a08c040d00008c800a08098f5000e10803208026400280392c4008659b630003a080094d1a88cc80122fb9f8002c0800d810aeaa0805a080e593001dfc80c4080062f04b30c8018061674003c11b2e4060008000530800199069b05006208058df000ef88106026a0c023c055714005a083215f0002008012087e7400181cb25c001808006cd0768c4800a0853735000048800c080024b02931080180811317000120803808018d71a2bb08058094800003c08003d109e32880420859a4d0001d4804a080264b005390800c08040b10348288016084c50d0004148012081bd9d000168803208045bb001504808a08152c9000d10802808002e7017f408020ae4c000040,
  0x1343a4002aa962a0004803397000405cfbb0002408ad8b50000a88012039f540080af508c007c0801a89174a7480a8080035f00bcdc81520800ac100e8588166080260508c8a48020036934001c0e16e402666e9f18003a19925400500800f4300143c8034080075741f75480e66f26e0007008016b50dc080811c080107b53f168815408031f70038a080200800b7b001ea080fa09a3440008444e3c002408010850481cc800608d2f97000028805806d698003e1125ec001c09b59f500000c803c063bf4002a08383c3000528812c08002ab1b8280805a080bb0900021c806e080112d005a50804e1f444400040e502c02ae0d78d000b865e68000980800ffb061f9080f40ec178004208012fd01833c800e01d40801080801d1b0038388070038508001808027af01de38800e07abdc00461fce0002460482940276,
  0x2f638000ee0873c190001148006478ab80056087017700005c80040f422400a28d4320000c090b979000018816e874b840078084e6770002c480de080001308000291de201003ca6aa1800441d3900002408019fd0043e8803c038740000609145dd000014803409300c0014aad3dc003408091db0068ac800e0800a135144e080ba0202e401660a61a0004808002cf323d3080a8ca0b0000ce08045af0005ec809a030e70001e0804d51001b548084082116d00018c80620805a29004648801608001e7017574809e18c340008a080017f03efe4809a08004c105b578801e047094004401cfdc0052080089f4dfd30804a0824c370003c4800c080018508003d1016ef500300a579c00a6427de804a4080042d1d805080c008000bf064dd0800808009a30219e08030049e80003c083d88004e0a39b40016080a24d009240805a08009850bd72c802009767fb00001c806c,
  0x52f6801ca080017b08002bd04fa55000c1233ac01c003ad4c00384946e40070083339d0000b48002322e88008e157b6c0012020268002408000170ccc00803c0812515000648805608000e3080045d01d11d006008035ef00751c80160800b15462f90800808001670e7220801208296dd0004f480400809acf0050c480c608020470f13b0832c364fd80006080004f080025707a89501c608000b508cf40803018d9e000140800eb9006ab880040800f31139b90807408334210000c8809452f92001827928d401de061f20007a02e60400f6080120d014780802a189254000608070270102a08018080811d000e5080241961180064022620005408023a7009a08806c3b196000660813643002f4c802a082666b0000c0809c085de4500007880728672dc03ce080121d002a38802e0800a6f004fd48008034e340010242b5c002c2badc4000a08001a301137080f20bd5b40096,
  0x8220df000860800a21884400140803b39005d04800cd64b2400180804d400181e583c00360b8840008a0388c4004e080042d00385080160d596c0012080006702b440801e08003d16a1d84801a08083002b6642b6403423c1b60007a031bac001016d7e4000208de48008408073df00184080100800c6100aaa08048085ffa1000030800c08001cd0ef928801a080169f009f4c80302b562c001808013190020b4801e09fea3d000008800c0626200060035020000c0800aa900beb8802a0827f5f000c2c804c3c344402e207aef8001a05f36c001817c9d4005e0800a13025de8801e1d414400a208008831922b880da080ce150003dc810603109802ba080055d03f3d48012344c20003a08028bb0008f4803803efb4000a08006cd06afc8803608016eb007fa4801a0801147005b28801e440af4000605ff00007c,
  0x80092b0066a8800e092cc83000044816273af38000a0228cc00184bec4c001e243d9800440803e41023960802861e630003620ba9400247e8de4005c08100e10025f484180803bd100cef480e408daaa100002483ce0807ead001430807e3a7efc00100332dc000e097af800660800e2700bf2c803408018b900885c801204efc0003c0809535000bb8805416a22000a8112c500008080010f089440802a9bfffc002808062ff000e94802a0807c7300a0988036083a46f00033c805c080078b87e8e4802207656000e00800d8d3195e0802408081bb001eb880460816f9f000ffc808c0838bf100077c804208001610194b080665725e40016d3a6e8035c1be000003a058e3c004e080015b023af080b408002a101669883cc0701d001aa08367990000848006080013906591080420810c4f000744808ca76df400300802ce9000cc48040080085f016ac4801a,
  0x495164004849b07400700840af500005480600803e290132e480380811eed00020c8076a7c2b0004803d9e0005408027d1001368839208044ab0046e4822608000d308003fb0133c9021808033eb0027c88084075cb00120094401d000010806006f3d00010d46d900036080124100159c802c233614004801d7a4002208004550317288038080ca5b0002a88046a305fc0012080619d007938800c080018513a2e0809608036b900210c801e8df108003e0807d4d00493c803008f0de10000148012080011b18dac880d20717bc00dc0803367031fd48056054530027c0849b8021a0babac018208653db00008080280a92f0001a081f0f300094c800c188654016e0805d3d00c66880a008013af029aa88006080015b50b62c80600802c0902b0d4800e2592a0011208000e908001cf0271d5000c85839c000c07ddb4001a0806f2f000fe8801608001b10335048086047260004c,
  0x800685426aec8006080240b0341e8804a12d64c001c97f5b4003c03f21c006c08011270b0b44800c11b0740030084ed2b00003c807808001fd9d713c800c0806fd70009e48002080134508c818801c080164f20ef80801a05cdf4000c0800e570034e4801602707800843dce00003801ccf0000a0801ca3003534805c0454f400b20800d0310d6a08168611250013426c8b802d60800833001bf480060808da700041080040822cc90000a88054080036d040a40803c0c7db8003207e73c0016080072706e028811008750c500005882883c48f8001c146f70005c080855100386880120830aeb0008a4804208006115213f08006081b4b70000dc80462f2d5800788a33d800540800265055bc080540a54f80024071a30005662d824004606961800a208115010010bc807e0801e0101cab8803802fe480004045ea000060a08d9f00000c802c,
  0x8f618401500800281066ec4832a08129c7000180849a080b5870003948024181c6400420800a9f007b80808a080057703664c801c3df734005485e39c003643536000840808fd50042188086164614002e0800dd500573080a23646bc002003fa64001e081be2d000110801c0803341001488801208038b700756c8014029144003c08002e3278e54800cb3417c003c1761d400243b681c00520801d9f000f788030869ec8000c080078b9411008018081e4db0012f080320800f5b03c31c804008004190130bc802a080015b73f848800802c348003408075070018608012c3788400500800fd9002c5c80420850bc10000b8806a084728100003c80780800065890cc480260851ded000338802203faa400d208003a903eca0804e08002a1080044300c51d000221f2c0006408006111476d8806c1004a000621cc84c03f6c7649003f00800bcf02e0908018080786d018ca080be,
  0x52a88008008005110050c880de0510ec046808001cd01156c82b01d0ab40006080cb3b0024f0800608f329300003c800e0801c330265888036085d14000a080ae5900b7a8802a0801ef700eed4803c0802513008304800208056890026388006080026b08005fb00a395007016c344007808001c908002bd00b7850080206c4400600800bfb3f51148022418b78004808023030007f8804a08038d50006c4801c0800025080062f0af435015c08000a330053480de03c2e8002008000a7063f688018121528000c0801777051fe0808e0800a630380dc8032171aa0056a026f1401d8098f1c00123f4fc8005c080041b004600803c080035b004ee8801e080206905c65c8046080003d269940808608a8fad00001c800a080d53100342080268d0ab4006a080465d000a80803c1a1a68006e08013ed06f424802e08008bd02acf0804408043330146f8800a0800dff777444800c2be87c002c08432df0000c4801e0800e9b005218800a,
  0x5d76400a0080011501863c801e02f0d0002604b14c0064c76d1c002c01c66c003c34e73c00461e8e200006080037103ec1c804208afad500009080a8080031d2fafc080080800cfb01f810801c08008c34eccd88032080e1590001348046ae80e8000c1f7070001e082f6770001a4806e02ac38009a080abf1000c8480c6081474f0011b887463e665400300405f4006c08012df020ddc8004080047f0198e480240800017080028d33c00d4030039aa4004a0801faf0083f0804e0a936c0022080016f023130802c0800347434df8803c0801025014b60802408009771bbe488010080018500b838804408005cf270f708010080060d2f2050802408023ef0067988084080b11f000d808024080035b08003f5004339005c080005920e180800443bf78000e022c4c00460551d000322e9414002208005d500505880388f45c8001e05255c000c57234400480801d350020148226,
  0x82503700113480600802173021444800c5a90540102b32ba8015808046b10006588018080183b000b7881a408956b7000110804c1881d8006e08032b300481485460805921002cf08222080a42300026c8036081ce8b001300800a17bc8c003608016d300d380800c080ca930008e8800804a84800286e6778003625367400420800097018348801e2ebe4c0006cc8f1000a808000bf024a80801ebdd4c40026027ad800480800a3901f808801c0876d150000f0805008001a30ce090803a8bbe1c000c0800281022c2c8084080017500d37480e65cc1d0001e0821b17000fa4803a08002e72d1680804808026dd047c108038351b8000348c14c800140802add0056908034077d480024080f0a9000240805c0c717800524ce0fc009626d6780012081d3e70000b4836e0823bf1000878841a0c2f8cf000004809011d88c004e0844bb70001b880042accc0001a,
  0x812b7b000218801e04c60c004208057d1004748804643014c053a08ee7f300001882f00806fcb00026880100801ae3001248806219231c00520800d3d03b100802c01cd78009c3612d000520801a8701ac0480200800b470079ac8004c00b6400b6080143b003fe8804e080576100068c804808031c3007f94801c083e31500009c802408018c1003b64800e08010b101ac5080040800071191b98800206506c0018593aac002a9b7940000a19ff14000e03e090006412037800e408000b3126c008440080f7bd00118081de0811b63004044802c0819421001b8c80484d6c5c003c0800ef900133c80585be0fc0014625364007608000e508001b1011761005a0809a75003e1c8054181254001a08ca50014a0800e715e10b4803012cbfc001e046de0002a02a1fc00520286980032036adc002a080511100ed10800a0887e3900009c800601b3f000ae,
  0x8115f1001068800e0329b400040809ac3000a5c805ab60d3000a443b088004c174a5000660817a8f00012c802a03ff900002080091d6a50bc80642093ac004a29e430002201e57c0012082caef0006188012080993d00066c80020800125335900803a080122308d0848066080577d0012c08054081acef0000d8800e1400cc014208011391b8e388264080024b025fb0842e0805dc7000434800687fbf80004041040005c3891c800420600f40016080a0b50004988012080064d1d3bd4812e080006d02903880100800373b585b8801a496b5c00067f1b88005a08001b70d7104800a0807853001d1080a206eb8c003c1394dc005a04a64000420800bb95f8b3c802a080003d0d49b8800c75303000b62ebf2c004e14574800be0800c0b01251c804e08003d100fff080120a9644000e6de290000a0803e110034d48002080020b08005cf0082b90018,
  0x169320004208000e902b16480603e588400da080221b0b0dc88078091569f000038803408016450097b0806c08002cf6e54e880081d03a8003c08011d100a0f08102080042503603485520803571000e388004069840005637b69400340ccfb400de0800e216a0a708018080041b04c5c0809008008290903608038086570000a0803d3f038dcc800608013270238b080120803605046ac4803c0804bb501ea448006080005304ca28807808173f3000378800e01aef4003a08006f1077ad880481f540800300800d211ceeb880c2080045db918bc800608021d70cb098808e081a49700069c802008016cf0619dc800a025e4800620800c91232d248024080233509101c80e80801edd02c664819a2345d8066c0800a7b264eb080940800943008e98802a0e7dbc00301284e400060800653035388806e08096650001dc800c083504004092b11c0062094e0c3000010800c0d41f800780358e80010,
  0x8004eb00b6d0802c08236d5000188809a087134d0000fc80d208011633912c082f4080071f037158854602310c000608028df092f408032080016717b7a4800408092c3007a7c800608017f3005a78805c08004090062908016a5af4400142e4e7c005e08011e71be1008032036cdc00900800d790016cc800c01c094003c0823c0500082c80ba802e8800124acb8400041c34c4003e60b51000580800c6d20ece0808a0904d9700003c80143acc1c021c0801087000f64829e08002a5069c3083fe2b1c74007608000e90ac0088012d5abe4004a08600290000d080240804df90025188022079b3c005a08009e31c1e50801a08041210028948048080016f2980c4818408098bf00018c802010183c00040802359012e7c8012080085f518868800644f34c000ed88f30000a08006650c735c80140840f4b0000a4808e080177b021af880860800d0f003d94803c080860f005eb4806a08122470001808030,
  0x86e74c009608002f92e2ee8805a24f00c003e0806fd7001e28801c080002f08001f364f921004a0201f4007698c2e0002a0340140074065654009c080079d00502480a6163e60004a4b5e84005e03ab9000020287e4014808010af00a7c4801a08001df011798802408001fd015040801808058f1004c7080900860091000130802a08010b100a0dc8004435dec002c080429d0003ec80360559d00034092d18007e1daccc00d4080fde5000a24805258fc20003c2d1968034408020e705a0a083829e3de401c49e93b400400827f2b0000e4801820f6f4000e056cc80006087718b00005c80700f1644008007a234000627a570001c1694880032080058f00476c803a4b03c000261a7e8400280b9e8c000e08026830017a880100809a7f00fa98802c0800871003e90803aaa9844004e0819ab70004808048,
  0x5365801220800dff0037848292024ed001e808178e70015e08018081c763000670804603d38c00180a5d7400060b3a78008674c4ec007c0a815c008c080d0690031cc80c40805ae5009b94801a0a246ef000010804e0801931001ba4800608003ad006118805e08761230000848024080039708006d900780d00200801cb7106814805a084d12b00005081b001c69000c602ce8400be08053870007088090138a98011c2c9b70011e2dfa5c02060a87a470000088016080d7450009e4801e37af4000902f8f2000020800985199ccc80280800e4b01872c80202eb764003a0800fd9003b8880a8080013900bcb8801a08001154d5144808824732c000e20b568007e08f7e4100001480c6069ce0002e080132d00d4dc802c02057c00e8259af4019a0800d3f00732882bc0800a63023cd0813e6c207c0156080fa1300016880081a4f680004080bd59000330807e,
  0x81afe70000a080340800191080040900a9f9001a084a7890003448052092220005c0801d5300a4c88006081eac900012480180863bab000034802e08001af0093f0803e18e69c0036068fc8003626761c00100800043048d2c801a0807655005e88801e0816bcd00143c803453a93c005603060800e82800005b16f4885480800e4b026bb8809609a694006c2799bc00165f18e800380800c61246d8880060aabfc00060ad0c00022080316d0006b4805a080bef90003d8800802b5b80028083c239000048822e0802773002c4c80b405e9d40002cd346000125ad91c001e08033ad0035c08022053ab40012100003b397f98806e0802c3504b5a4800c161104001c080036d008844804440d044003a080042d3ce25080b0080795d0103308012048e14003a0800d1f049908803e3fbe1c004608018d100297080920804c1b00046480220803aeb00fd3880500800679130a9880e8,
  0x575e800014080064d04c4a8800a080af2b00066c80060800ceb05f688801a197c0c0088c79df401380800a7b0148ec833206e960004e080124702a874801808d6531000034802e02fec8000e082ed3b00007480641b096c017c0a65dc025e08830a700002080060879f2500004c8022356430002403f4c80024080013300ca808026036f7c00528759100002af556c001c0800185080033d010825005a039120002608003cb04c294800a0800029064440803e0812c71002e04800a080065b01ec3080de05d954003c021edc0008080f79d00015480460802ba9003de080180858a3b000270806c08000df31d598818c3abfc000b40b1d98001a0805117010e3480c60251d800dc2a3c600624080c1db0009788014218890004e88846c002a08919c7000080807c080017f05209880200803f8b000b68806c387df0000c0812a5b001b58802220742c001a,
  0x888bd90000b8807029374800b0b48db805220b0eac003a08006fb279780803015c2a0008408005e74189c8800608118610001448072c5c688001a080013938812480241d8b7c004e0802519001c90804e16b7b4003009bdbc018008000c1080032b01613d01920875b00022cc5ea4001e08004fd038af0804207d0f400900800241035964807242b9e80146080150b019da480220444d8003042e6b8005c0805461006d00802e080476f0023ac80900801eef007434807e0803ab7001578812c08021f500327080b4a4b878014c08000e3011030806c027dd80046080629f005e44803635e7a0003c0b96580062035a34001c06f1a4002c020a1400240800a99143ddc805a7c83f801b008007e10023c880b20806ff50195e480ce020048010008000590309a880fe02fc3c00facd14a8008c83b5b00030080029300c6508028,
  0x4e21000380806673004f60802a0801db307c8c4802e08081c7005a308020024c70001205ab4400180800ad9036e2c802a0801741098e48800608004bd0326cc800c068144001670d808001a080076d013bdc80a01ae4c4003213fba0004629c0340026080051700f8188046080010d031dc4806e07e320007806a3f00060080071f003fb0805408044bf000718804006d45800325ca794001c08049e1003da4835635b04002080e98b0001e2fb1f402d808003df30ed04802a05a79000106fe3700044080021d02d868800408137110000c080060801d53003564800e0800469007718800c30370000060c31cc00900800329083e848060153c040036080c4b70088a88004bf382000200c3320002a57b62c001e0edd70002a080e3ff00050c805a0801003023c98803008008e10021b8800a07fefc001208000c10dbab0805c,
  0x3d0a5c01a2080107b0b6b98817c080163d098990800a0800241044d54802a0800125080071f013e190024081f477000120807ad494dc000a079c98003e05bf9c002408001b119f634800608005e776d84880a008007e101cd88807208002870091a480f20800481029680804e06d6e40018091b4c00162987e8001413db60002e0803c890347c4808c0817eb500010481020b7667500000880c4033960021208126ad002ac482084e7254004e02e1700008080051185d18080a80800d550cd7b0806a0800f6b001cec8086b071d0002447e3a8002e098ea4003e0801297017510802e024474001a2dfca000540e79e8001608008f500ba54800c36000c0026080043f072808805a01c91c00521033b000aa04cde4000c38f594000ad23db0003001e51000b4022a28040e14562c01bc01b9b4015c9fe9dc0156,
  0x8257a7000488806408046270121b0800c0814539000468813208974e9000054802c080036d47d64c807e0804d2700034080100635a0000e0807901000724802a0818c9b0019f0803408001bb080050b00da89006c03fcf000320800fd9120b9c8052080010f019f9880980803a03000d5880e405a6b0026a040a9c00dc02943c001e0802263144df8837408000c514bb4080e408025f900bf98820a754594001c080298f0006e4800c080116f29c43c80080622e4000ad23f9000380829baf0001008004080017f13bd388006081e9d7000114801e080098f002b508050081f5b50006b080040806c05000888801e12dbfc003808007096c9b6c800aa3cf38002408002b3098700808a08004c704b51c8024080181d00105c8128080be8d00223c8028081eae5000084809c0dc8fc000e02ad9000720830deb00016482642466d4003a0816bb9000150802a08000ad076a34805401f3bc001e0800301004f9880f008095270001988116,
  0x8000c115dfe8804638660400140802a550006dc80720801ff3004d908052080e5cf0076ec8014080055d0065bc800a0ae39000360802cb300491480b0096d9c010c08003290d1e8c80240800067052a048450080062f013a6480780858dad000264808c4a131400060800ec31fe670807e080095f618e5480101a520c00120b181000aa02cb54002a08051a100b2e8800432cbe0000808027ef03d5708024451588004608006f70279b4800e0800da30036e0806a02ea940156077e20000e08012d1026b3480060802a8300c8c8800a08214870001a4806e1608c800841e6dc0002408005cf1f86e880de080083f022f9c80180800293132ab48028080a1a500018c809c0800bf522787484640806ae1003eec835a08055390215f8800a085907d0001bc801e080010d02110880060810d9b002f04801e080062b009e10800c903dc80036713b14003c0826ecd00014480120801115003d508020418b70009c,
  0x2eed400bac9bb30000a11d90c002008000bf08002390bd22d005e34ce0000740803f37003638800408040f7030ab08012491c940002071c48004e0338bc0096096eb5f000020806a08010a5038214839e0801c8d00eff0849c38b9f80042080136d00be8c8066041da8004408033cb0050008034024df80030032b68005a5b647c0032080229d0303e080040852cc30000488042d03af4002008007cf005944803c0803139001f64801e0800b2d0321a080b206d704000e0809c2b001120800401daa8001a2afd6c007210660000429a547c00541aac1c00040801b37091e0c833e0803127000fd08166ddf3c4001e050b680078080013700b8388068056d2801ae0abc3df00000c804428bf4c00a00ec04c0066052ab8025e080e48f0005648014080018d2bad04801208038570006708006080025100624480280a4c79700000c8086,
  0x86a4ef0000288016320304001e0800c958de400800c03f918004408019a9006b6080ba48946c00220acb1800300800065666138802c0302b000040801e2500460880900809b2f0001f880bc032410005a0843ae100006480220cd128004208003fd035d54801408000c108000df01471d021408000bf027fe4827c08058ab0040d4810e080446500075080ec080065bd292c880b808001192d7728804a08000ef050254801c08001154407b48018080016108001af02f575001e0802303001dd080622d361c003a0a264800d20801e9500f4ec800e08015970040e8804e0800b930027448042036388002a9d2f7400040837c0700078c806808002bd00a844804c15aecc007e080013d0219a88068080044f0056a8859a1da07c02bc08008154807bc804208010c91eb9888006080443f03078c805aa7b638006e093a77d000014804608000e308000fb011c1100320804ccd00481c80160800f6b003060802a890424002608112550001c0801e,
  0x4be678007008001d311d198816427e4b000fa080b501004eb48270030b1c003010368c0044bcfa6401302d5ebc0030085791900003c80845b3b8400260801ab11915408030136f60002a0805617013c54801e6c22d00064080015136af3880260803a2b001ba4802e0868daf0000608204042a6800020807957004744804e080015d0800529012a49005808029ed001848807a110a44004e2ab9c8005ac9426400960806343015cb8817808005fb78dc98801411e600000a0e8aac000808007450066ec80c01f615400403b6fac0230080139d0ca76c804c094e89700000c802408089ff012174802c0850eed000044801c0825c6d000174800608009252e9e008020830a40015c08007cf5afbd88520085548001870e1c800300835eeb000048802446a9700020cc565000cc0f7dd8001c080836901302080140801f390565288078080041b0138388030,
  0x239260006406193800300804b3b001f9880320817e4300040c80280801091001884808008072710003d4806409539401680800d6901a8748066db996000b0181240006408004cf004cf880200802441029a68803601bfac0012080004f08000590f126900a20865f400100800059080006b03f0fd007a0802b69014c5080be09cc67300000c80982be944001e056ff8008a41dbe4001c08b9ebb00003c8050428fec000c0ba2b2100000484ba0806253004e3080660869c4008c199c6c002423ede4001e080010f7a9c98802a162f7c006408187d9000f9c802408189a100126c80060801a350d078880560800277013de4807008577c00620800b1b01d58880be1bd53c00ae01a4300086902a4c0066082f1170003e88016c3e0dc003008013270015cc800246fcb800b20bbddc01760a97c6d00000880e208009ad127d34811010c064004608374930001388008,
  0x488b2000720809f9100110480cc01e06c00080d959400184ad28c00220800b1b7d1060819a08090e90002cc8196025ec0000e08011810089548006080bae30008d8803a08004275b7a9c807a097150900001080301e78700048080010f01034080220800bf501cd64804804d79c00cc08002a5014d9c81040801931001c1c80e42c1de402100ff1540154042fcc00260800425011870800a0e073c007208006230800859002a4900f2080470f034ed480d0080033500488480ce08003df014198816c0800aab002b80803e98d4cc000408ea34007e080003b08003a90b2e0100600c60c000a204e0b400200563bc002e08000e5015360801401e578010c08060d90002a0813209915c000e08009239e21608006b6c00c007e279778007208040210071548166043cc80074080006b029b0080700c62a0026448691800e4082fac7000a50802ca15b68012c,
  0xfbeac00f6082ea5f00015881f84fad2802dc10000135a9a608040b87b2000140801697011038801e087aaeb00004c804e09b9e0001c16e88800304ba968006608183250008ac804e08008e10125a0802a95abdc003208034ff01db288052080243d01da6c80620803fcd02918080040448380030080064903e2c88030cec3b800f007f2d80062080ebc1001724816224e7b000640800d870033488198080079d004b78814c9312400118080107b0bad50807e084018f00009c80920800c8908b690807c08043330004988278035bd800dc039b70000850da40002246580400120863535000168802a267c24001a0806f5300157080040800b1509ead8801a082984f00012480de080018d00d9a880040ee65000b408198170000d88050068518001e0831b890005cc808208001bb22c6c8800e080bf5f00351481fe02d1d00016080026b04662c802a08926bd0000908228,
  0x81a43d0000c08012286b24001e0801c2b006f6080321c4a04003a08000130800185d037e900180297180030708798000c0800f471f926080bc235b9800a22728fc0006057aa8007808001d32c6bb880a81acc38004208002dd005a9480100b36dc00c82bcdd402805f489402245e4c0c00700808f99005064801808001850809dc80260812c8f002b00800ccb055800d80820bc70000c880ca1fd52c00a808001a30c2fc480f8052dcc007e0802dd3000a1881480803571017ad8802a0a8ae6700000c80eccfa88c008207c6c8006c74f85000d20800277007d1c805c080022d018c2c803a08000470800371114001000e0800dff0154c4800c0801c9900113c8004082bed300039c804208003b9004a4081f808096350014d0812808001a5047b008006080179b0c556c802809cedc000c08000fb015e1c8030080022308004fd01a4b50014283da4005408007f7059ffc804e08029c3021f408006,
  0x1172f8002a080631d000784809c0800509002fbc8102080079d006ef88342094889d00003480a8094124003a080003504b4e0805a01d1e4002a0800517518538802a1b075c0024082c3e3000054801e080021d080030100b101000c438f780062c7a0b4002808967810000e480d41572140076080116903aec0807a2f132c037e0b4fd00018080334703bf20801608001917f218c80360800175080062b0149e90060052a58002a0409ec000608d06e500004880240801d09025e6080260811ccb001f34800a080ae9b0048c080bc0dd5b8021c0801bd90560908004c8d5880012a298f400300d89b400300806f1f000edc806008016cf0048b4831a08010a5003f508004081a0ff000138801e082e86d00006c800c0800b8d09672c800621d248000c08153d1000e7080980c54800012081454300155c803c08593f50002cc80461e7578007808016d9122c2880e4080184d047220813408003a106e018813c,
  0x677580042080017f08031c804a840e3000600800527007430813c080680900c55880a20801bf700defc80bc080bcd50075448012026678002a0800971d0ecec80a8080484703e36c802e64e52800e6080002914afac80d202e5f8003c080024b021ef0836a14c874001426225c000408000590b74d4800c08025cf00078c810aae4840002a01d74c00c6080028d0213e080820802615002ea480180807a9f014e448018080abd300c45c805c0c0f4401ba08016bd002370813208021b30410348068080010707598c8078083f96500005c812a0802d430007088044021d30000a08002ef026d9c801407f13c000a080010797a1008072b6166c004408082fd0032b480580802e6f05403c801a080682d010ed081d405b9e801ea01d55c006c0800b570c42fc8008080c4cf000c34804c1237ec0078097fbb100002480f602aaf800aa0862cc000c029774003a080006b2a7a888020,
  0x1f3a7c0146080215b009290805e0801f7b032484807e080067f0425b881445bb1b000380802821002e408030170e60000608024290446e480a808034910009d480240f301c05f40807393012754800a6437400012080079f01764c803633ebb00006196b6c003603c7c800600800b514fdc88804a464a640028080762d00105c802408035650078b480e0080012523df1c802802576400242682fc0032080e77f00401080a01337100018505c200014156188000601a2fc00280838189000384802a01a3b8002a08035d500216c8006082105900016880b4100001f08000c7244c8100020800b2300319480643772a40092080033d0198d080d60800cfb51c36c807a3da7d0044808003f108006ad0041a100300809d3d00120080320c364400e28234b80024080895700d4d0802c1d03c80012c6445c0016080016f05a3a88104080081500d6a0801c06c1680150,
  0xafd8c00640800c83308f4c803208005db1f7cf8800a08023ef0181a4802a069ff0001808039dd0563a0811608086a500c2bc802e1f9068007e08031d500d64480802a892c001c0802987006cfc801208005fb010740800620e5b40072565a70002c0c16e8010e27b7dc000c08019a3000a24803a0ab3f0003c735b58002a0984d7b00000c803034ec6c0080104e9c00720800565003a408096133ad4005808001755200ec800c026f04002471127c004e0800e59038a7880b008022db0062a8825208a4d0b00002c814a08047390004d0831c0817e8b0009a880121573ec00240800a3d0017dc802008012970233d4802a08000e502ff98800a0802519116f0481380554ac0044750284001e082fd49000a108028953880005a0e7bdc00320800a7f007798808e08002230473948006026ac00068080098f0024d08004030b58007a15485c007c,
  0x8002bd10dbec80180804fd900063c800c1c1f0401642800005ab709c80360871d070001288088542fb80044b18840000a447aec00500801e4d083a44801008000b3b6ca8480260800cbb00fce0801008201770009008066080134500585c800804ff94002a08016930dd59080220800aab5631fc8090080943f0002c480320804c2100b8e881184426f801800800a5718d3f880b017ef78044e080006708004bd08abc500440807e9d003f2c8054080227500088c801007422c01c2a5a098001a080900d007d74806c02575c00420345680066082b89700017c800a08017b30b9208804a080118d064d6c80dc08281890002ac8054080c3490036e4800608091bb003a38801e0ca44c006808008e908e81c8096066fe0000c025418003c0802a2f00aff080a2c807ac0010080108702706c80603317f4010a551c4800283414a8000e08266590001b481fe080268f00305083000800035080008310c99101e6,
  0x80082103f1308018080006708002e3083381002e080e9ef00341480ae080144d06ccd8803203c4b400220e4720001a08023f9005224803c111ac400221a4b100012200000737a424800208035410093b88024260bc0001e0802239082dec802208002090b9ac08030080017b0367e08002080f5990001fc8064080362300915c810e080107900ab78823c080763300628082340806f65003e1882fa080067f8f78d481f28867c00016080001f17037c803e0f42f8000a21b7b4005c090aac0010080026503d20c8036080c8dd00024080560801bd7001f5480640ae36c000c248604000810124c005e1202e8006e0807ba90009bc802e201b10001e0801613057c24800c285d14001a080e22b00240880100807187000828801a1a6c240040082f73100006c87c40627ac000a88f7b8001a1ab4240016141d3800080802bbd008d28802805a378009c4baec00036,
  0x800a630ba45c80120806f1100021080a8080010f08001d3074401013a7b0064014808b41c023c0728240076081459d0019f8843a0801ba703be6480120836b21000700806408001b1014088800c0436e0000e1a90d40048081f7ab00017c80cc080062301b86c8024080007f080025f032b7d004008003a103f1148078124bb4001a0499d0000a238944000e03d240000a08021a105f7fc803208004fd04b5a880226a87ec005c08019b10038a48018081d13100021480300aa5cc001c080004f03645c80442317540028089651d000024808608009f7024b608010085b01b000180803e071584004008014e300881480780bc25c003c08021f1006c3c80080801807000ed4806007850c003c08010e7007dbc803604ce98059e0800c116e35d482f0080085f030f7c8016acf560000e0800a970044bc8022080035f0141c0802007658000300801cb7004be080460801bd102805c8020d6003c00d2,
  0xc362400020801c4f019c58803604c1fc000408004c1008c04806e08005d500b63880180805dd30003c8802a080010712274c80120401800048080006508000710369d10028080044300eee0801e1206fc0044080083f103c94802a08008ef068c48805e0380640014088d7c900012480101011cc001a08033b90057d0805808000e9080013d0d9c210050cb410000a6080034701173c803808004cf2a461c86a2080545f00ca00808408016d90011f880301f5c0800100d843800320223f40078080bc3b0022648046cfe3b80030083886d000048803e080141b004b1c800606c610000a0803d1f0014dc800e0803bff002180803c081c62d0001d8803a0817ea9001e5480f02c802c00200801e1300c0748006080049d004358801c0adcd0001808001eb0132008020180dc0001c0800f47006be880c61f7afc0062030068001e12b56c0034080009d0800115080c65000e0a77075000008801e0803367000b9c8064,
  0x8bed5d00006c805c084cd570001048018081debd000d9480040234cc005408008f939ebd48008080093521677c80e403156400243f8b7c004e08548a5000098814a397c4c001e08048130003588010083ebc700010880060938fd70000248026080280300176080d808009a9003a10808202b1040344080749b00eb54823402ca94023a065ca80004080cb590006c080420a85c4000610bdb00018080059f34f380800244104c003c0803373056e3c804e0800ab500d85880040800e2f00f7e0800608014a12ff004804808056d50017ac800c080771d00042c80260801387009560800c081fbeb000878804c576db0001808005817b498080307d1ae0000c0803b5f001bd880203b6278006c1db390002e03aac4042041b8cc02348045f4000e0800b930041908024a112680010b37678001a080391d00337c80f4d11324018e536cb000dc08005950344e8807e,
  0x2d20400020800a6f00901080ae097b8c004c04ec3c000214c7080034177d50002603b144001008003730066b4800e68e9e8001e105efc0058080038b8ec3bc81860801aa70efb508030080e3c9001ad0802c0293a8008208015d709644483b60805243007e38800c0a7ab001c664d634002c2c938c002e04c7d0000e08174370002ec801c3c7a1c002c080016fd0033482348c1974011208002cf0056e880140a082b5000010801e07bfa4007801fd1400c61fff18001c0800239007e0080140806f170013a880160d947c00660802267127f20804202e9d400180237b40024131f9400c208000b333d52081060800ffd009b04804a037fc001080809ebf000a10800c0801b05004c8880d0080410903910880c603a85402160800035080009d0771c1037408084950003388004080368f00b970817408000c530a84880120276240024,
  0x8002a50071b480100800aed007e24801a0800cb30b2c00803403898800064b18e401d60803a1302f5a081f681eb7401b097bc84005c232f7c005e08052b1000a20805a0800a6f1cbe7c80860800043080047f0bbca1002431ff48007008009eb00a0c881bc08001b708001f3065941015e050e6c0046080095901d47880080806d4f007138806a271b84002c03290c00880800da300138c803207da0800460800f5b0049a480381fd38c001edb3e50004c0ec1a8004a4d1cac00120c93400078d5a37000fc080866300081883ac0816a89000600801e01b4d40024136104002a0801a2f00baa880920802e5b09bc74801eb7ef38005a67660c001e0800c5f00153880101603f80090082d7750000d88230cefe8800d808a853500005880580800025080015d0620890048083eca5000048806008000b308000fb01ba0900260800e7d19d46480de06ec800160081b4b70009c08006,
  0x80e791003028811e080032b00705c83c834931c01660800425031ce0800c08006b90eab58804e080c3c700056480a4090892900001c80100802da906543c802608038050197488022421fd4003e0200380018080625300e40880400800a39851d1880260800f4d005a8c80fc082d809000b6c81ae080023b75ad8880f2081adef00169c801e082dcf50001d8801c0815f85001fb08008080285d07b200800408092a10068b880320804bb30008e48010062d5400440800aab05e21480789c955c00283a4ed4002a08004cd694f3880321280cc0046080215f00f9d88008617158001001cab8007e08003ad0800427009895005006e26c00dc083bd2f00047484ce080005308001fd168f7901260812eef0001148014080015d96ae1480ae08005ad09165881240800e7d075b7080980801f91022a0080e4c3980800660802f0500328480282dc0fc00060811d25000d50802008000c722d210806609b65c004e0803d79058c7880700863b8001a,
  0x4b340000c07cbf8006a05c1840018080028100900c8012097380004e05265c00360800d8b46ff388012080045d085524808a0802345139d4082a20302540096080247d006d70800a01b96c00360802e0d0118b0800e08021e5001d14804608013930229f8802408045410143a0800208000c1012d54804808028210010e4800a0803e650034688056080080530304c809a0818e290026b8804221e64c002a0800955655e008018080046304df10805a0803b110013448056566e90002828ef6000120806bff0014f4802a080026b006e28801e74bcec006c0801df90010bc80182786c4002a3317700006080195b001b6c804e33b2680054080006b08003710e874100420800a7f0fa9bc800c3eb32c0018267804001e05f178002c0800b5d050f20801876931000a6064dc400d8787644013a0806a8700a7c0801002082000e4292ba8009c08004fd2c26e08014,
  0x8024410010308022170c4c00320800e75002258801006dc380036bc156400120381a8000c080095f6bece080620875dcf000104804e049880000408001014b5fb880300ae0d800ccdb648004d45d400800720bfb2c00ae084f7890002e88006080033d02031c811608020ef0009e080120800305a35aac801c08018df01e4bc8074080a6ff00674c805a080259301da5881c021a8d8010457fca0002410c6e8001e083c08b0000ac800c08006d3008624804608001cf24eb6880622bf16c000c08b2a4001e080aabf000320801c080044f1657f880606d3218008a0802e9d00aaf4807a1e6a6002f808008dd00abf0800606ed0c0084085309900006c80060d80f0001a03ba8c00460472b0001a0801d8702fd14803c0801f6702013482a6064d38027034158800100805d5b00040880249a077000260802a97003184815608000b508000f1024c29006c,
  0x802329002bf8807408040db003a70804008008151d91f081341e141800a608004550064d48014033d54000a468780002008004e105b7c0800a0800883080b748002080363103d208802e35cd54002c052fcc00ac0c85ec011409207c0140205f1c030008009f50081bc80040e41440038080c64100014c800608006410089508010080002f080006723c2b1009002019001940a1b0e1000008813004b8b800320b79f69000004800c03038c00405e9e9c00487fe2ac00023f219801e6080024b08003a903074d00101b1f74001a08a4cab000028802a0806593001a9c826a080fe4b000f5080040803f910006d8802408003d7080071f003c0100120801b230babc4829408018c702274c81a00804b770448b481000808981014ab480140804d33001964801e2124b0012008300d10001f0807c08000f11d5e7880300804bcb0017e8800803eed8005e41a6e4009e0e9e3000cc080096b36ddd88144,
  0x74146800141ed93000044f810800e008000a7104698805a223a74007c14cebc00200811659004d8c804c047c34004a086c0cb0000b0816608bfb8d000024813208070e500144080f0080032908005950053a1036c03f0d80300414918000808000e3080011902942900540800101080010d02e73100360805b4900028c800408003a908004eb006205003e080aefd008c2080240800f291b4a68800c080027700ae8080240802b270273888052c090540002080026900e050801e1b00d4001208018fd0761b080300800b47007ab08022080017b00bb2c8050282fa40028080052900ef948084080040724c8ac80260a79ac1000008807008018e5002b38810a4bab04001e080016f009e98805a082028100033481480800c8966179482ae09e8580004085f281000030801e080075702496c807e01fd5800a41a033000464ec0fc005408001af00b76c806e087560500002080a89918d0001e0800a3152cd6c80b249c890018c,
  0x37b84004a03b188004e0800e210dd144802a0801a0502a4588060080269f0839a88010096346b000018801e0430a4006001b594014009a27c0096080007108002cf07d411012614edd4022c0800815001e3c800c0807b5f00660c801a019ea0002208053db0002ac800808019ed01273c82285ed94401aa080c8e70001a8802e08006b94313c480540848a9d0000fc819a0805e0d00133080781543000016084273700003c8030082644002a4237e0001e08414bb0001a480481352ac008008012b919990c804008063670002ac800608d3421000078800c080ae610037b0800808024cd01c8e080e8084e6170002708030080016f201cf0804a0800095021a3c809a08005b3b0d61880741a68c0023e0800665005ea480181e42b4006208002f511fcb083e817e0800018080058f264ed080260a820c021c0801c4500772c80300313e4001e198a7000580800dd502c280800208002690162c48082,
  0x80011508002a10501a9024c08205ed000930809808052130007a080220a1e740084080037103a49480080800c91067bdc81ba01ac70019409a0e80268068ad8006c18348000180802f41000c908012080179b0151bc808c0ef9d4006604d9f800be080074f0098f4800208587710000888006b235a4003c080109101ed34801c648c8400180801f49032ea4801408d7bd300002c808a1032e0025c080806500aae8802c0eedb000a009a8f0000273346c00722ab858002e08007b5253794804e389610004a02064401a2b4142802ca95f43c009c0800025557634804ec8115000480826e00030066fc001bc08116410017b8800206487400180800a8500683c801048750c00ba08001b7108600800c0800a21343cc88002080041b0e3b94805a04b1f000a8080334103a1e08016076044008a0803b9b008820801a08099850003ec8028,
  0x80077953e2f880fa100b24000c080835d00308480ae0800cb301ef608036080006d08001850ff7a500568a704800b8604f0800a208006cd2c7edc80020a73b000e208011c540a28c8126083463d000180822e093002100003c80fc05c70c014664076002f4080082303228880060800fa7003c8c8004080122900c18c80260801093001ad88016080994700dddc8044032dc4004c08002590679ec80186900e40008089914900008c803007e3dc002408003e506a71480220802e37000c608050a15840009a0800f310053f4805c1b3e6c023408022a300644c802a0800047080006d053549015c2b8f20007812a4900088ab8520001e0802ba9000c84804e8866380084089100004e0472a4005a056850003e03345400043df68c000c04b0b4003e080028714238880700d2378001a080010d4dd2e480400807133001584804a0800151025b508052080022d08003050312550072,
  0x1aa2c002a0801cf9001238807056947800500419c802a4080001d0800059338c41006c3000003a36a688002080475d000bcc8028082b021000b7c801e01fba8005c080dd35000220805a08000490375ec804608024bb000a20821252003c021408002b300b034803c1f152c00241501bc00301674540002080c911001130805808001fd099240808c082503900080880100804d950003d88038042d88001208006f703304c80e8d7aa8c001e0fade8004e08031190034a4801805a33c011a1e0df80008b636c8001202501c002a080c6f10078e0805208000e3080017b07418501146c25140102031d70013208043c7007a6480142fc8b405460803847001f58812608248d50000f4802a025b98000c09dfc0002e0ff96c004a08001e70d975080160821bad0003cc807e40db980014080006b08001af4f2b81000a07bc3c000e1a2a90002e0800e4b1b4c5c8116,
  0x8280fd0000d0809a081039f000534811012e31405040c1edc0018080179f003334809a020eb0002a0814137001314802c0888ae900002c807208007cf0072a082080888307000030802ac4884c003c130fd400f6175098000e0a48540030080370100059c800608004c738ff50800c0800727002c388030080a5c1000448804052d6e8001215d59c002a080361100126080ec0af928001e080558500032c804808003710058ac81240838d05000054836208011a71c86b080540a30f750000088012d15cf400820800175016620805c1063d800de0b6a1400060800641703d20804808260290005308030080009d0517708036080188f002d7c803a3c045000480807a4b019440803c08189bf0002b880560800557004de48012080416500710883a65a1674000608006d317eaa0800c2aea18001e4b6b1c00120800419080050b003fd900020c7dbc002832d444004e0800977002088812e,
  0x83aebf0000c4801004dd0c000e08044510008e0803a081f9c0044080eac010e0804613018d4883a6080096b0019bc801e48c000005a1973c4010e080e4f50001508012042324000e486310006a04ae5c001482c97c00840402c4000a1fc2d8000808001e7918ef880722570b402bc087b35500006c819e07fa7000860257a400167e4d280008325ec8005a2f2f6c00a8080243d066ecc804808097250014e480a001d3ac00e40f3c3c000805890400be080266900264082f43759a80008081257d0005a8800c0800047068210804208005994dbd5480360800eb1005bc0803a0886b250000fc8048083f62f00018c8074080035901eadc8016080016701087880800800b293557c8806410ed20000e3017e400100800b03659ab4801217f58000200802ab90008c0803c08002d7049958806c08032d10097d080100801c8b0f88508050,
  0x360c40058080229d01299c827201b578001c08000e9018c0081a60800fb503601481b4080085118e28c800208016f9001358803408108a700102080080809faf00b5d0801203e47c007608016bd006b4080200803a51000c808124080008308000adcc7ea9015202759c004607cf380012080139f006744803c080883700231c800e0803463050330800c59975800460803e87025df48056080003b08000bf0c940100040c427800605362680140080039700de088216275a7c00c657d100024c295928001609633ab00000c800c08011fb0018b480a42054ec002465a434020408013af0010048198039b3c000408186290004a4801e2ca3d8003c08004c100306080aa08017bf00790c801693eb2000060801ddb014dfc800c03273c0042475f0800060802a6b004e3c803c080031d00516c80800804111001154810208000c1080017b04277100640800101619338801e0487ec000c0803d7b023934817c,
  0x8004b10903c48024080013339496c801c036c24000807042c00300803bad00220c800404ea14006e593f90012a02ddd40096080003504cb30811acbc88c0050080036d051974800c080059907e3048024080875900a3ac83101a50ec0326080032b2cb19080160802ff903027c803008f77b700003c80322310e0001c083f5800320727b400060804337042cf88030158d28001662b35c0012080037307ba08805008526e100021881aa0802077111e2c808e080138701cea881ee02f54c00220801837007de8800e11a58c004c08026830cb1e4803c2e2114001a0805c39006ad880c6080052900b12c82a068e3fc000608002b300b0e080461bd014003c08001a5008d548020080184902ab6c80344548840056080975d0007588028052788009808003b900ffb8807608209cf000564802a0802501020778804208017f3002e74801e03ae480006084310900036c8038,
  0x804c67013ef480fa21a2a800681bf3680184055050005008000b5080023311e4f100665ba13402f808071ad000b1c800c08019ed001d94802c031fb4004682e468006e845ca400060800685432770805408064db00c09880840801b59005e6081080876e5f0000708268080021d00b7c0807a0800869a47e7480641b6bac000c080080f3dfe0c800e0820af100025080489138400004086b809000198803608069a3000d7480023ce3a8006c09df9ad00001080280800ad90428a0802a05f3ac00120800c6d012168802c0dd5f000162936c40126080374f054eb880ea052d1c001208003ad045f60803208012bf0015f4805a06cd18002a02629c004208005950625d080fc0825895000938804e3465dc036a0800fb500298880d2bd2634000c03174c00260800a67341a80802a248e0400760ac8c0003801df50013c08016390b2218801e080025f22be04802c,
  0x800b9b0230448016080944f000b40800808016ed17f8708066083750b0001f48450bfade40022080132d012a8080960800bf5002f3480242933c400aa237068000608001a508001f70541b500b208011e735c6288096099be9900000c804878288c000808029a1000a0c803c08003e51a0a5c8004591b9400380800175336e3c804235db3800c408008a5026e8080d211a594004a0800653002b18802e0811f39001dc48036024a8000804556800492a834c401980803a1506e17c801e080002f63c590804608002830f4a4c80265c29d80048411ba8003c083d37f000190801608030590028d4807e080ddc50002e8801e03c84c003608003471c3bc0801e080193100771c8042099a800024080224f000f48828a30817c005408e769100002c8066080035901c0708028080040fa61ee080a2400e3c00b4081db150006b48002dc32d0001808025cd000680801605562c00484c84ec0074,
  0x32483800423c2a8c0022080240b010c50801e08003a107f764805a080020b1120808048083267d00069080200800db701ebf081ae08009eb1847ac809e676bc80192028bc4000c0fcd0c002e142f80002008002e703374082460801cf300502c805e08001d302a4f88038082d27d0000f88010080022377c1a8802a0805345004d4c809c080976f0012b4800c08002d7784e0c800208005ab2729c0802e080cbd100020480020800be190e2a0817250517c01ee0301a0002e08002e31750d4800802e6c4005e1b5d4801e69134c4024806c10c00100800fd9002bbc8002b0b648009a08101230037ec80081341a4001c08003370077c481e80bf4b170000048028080355106ec4c8048084d2030000b481440b06340026080042d00b8b8801c06b1c00032080e567003764804e37b8c0002208037d500042c80960800dab1cc71081e80444800036080011508002690515d500223c2d300032,
  0x44febc00cc2849f401d008030ef001954815a0800ce50089b881d422950000d21d86a400620800355036178807c41f3a0000e7850d40034080991f00029481526e29e800823cad7c0018136ac400120801183238020803e027b6c001c10a0f4007a037868001208004a9019fb4800a0800c9d01b6c080a208009ad6ebb0c800c020a540072080012521b70080b6080474d00dfac828867058c00600800f7f02fa14817a44acb000c00806e29007a50802e08002ef004e84800228399000280804561000ea0806e08005d1008b04803008002330a66e4800a35e170005411e278004e08044a502721c809e17ef30007008003b34a5890801401cdd801f2080032b1785a4802a1615d0001c080139f0209b8803c080013902c2e080ae0801ac901f59c80a408029a7008d94802e01cce003ec0833485000058811834de080006085baa1000084804a,
  0x545dec00360821e2d000838800c08616fd0001c0800408003b3093d98800c0800833002b20800c434f28003c0801a2d01c9b0806c041028003c08002a10065408158684c70018a0ae4bc03d810ce9c00240ca3bc00560800cb30030c8802209885c001408008db8c8774804605d4200092080428501e614800a08006832e228880d803d42800200687280030080582d002fa8803639e8940136088500004408000fb022238808e098011500000c801a01d0d800047f572000e00809c110040a082520800cc70034c482760c809000d81d82a000641664b8004810000fb030408801483bb2000220803661000804801a0805dad000758801c08089f50001b0811a04f1dc002a04fff80030042c4800500810cd5004bc8805a79005400e4080535d00175480160804291000b4080540800e95001de8800e0800191024cdc80040287640030,
  0x80219513efb0802a08005d101d2fc80780800397027d04806005954c000a08013670528788008d5e12800ca08014b7000b04811a080010129724081b02d3c600062080033518a2d4800c22876c005402f46400823117d8001407bfb0004208004a9394b74806a02c628002c080271902600080240804f49002828801808003fd069dd8804e176dec003010a11c00540800ae505b15483280bb07401b6075468002c162550007611ec8c0012080060d015540807208012530193bc802408008bfc64b84800e0801fb50a5a18802e5f337c00140800c91002684800c467114000a08001eb217b48808036fcb803962625bc005405ff2402c4616624000a3413b80030ce12e8003c0848f0700018080540838557000318805608014e30b747c80544d1d2400580800f5327888c803c0804d0f00639c80c036ea9c005c0ac2f40270,
  0x80008908000950353d100840800295d1e9688018082b2a7000288805c083464b0000a080580800b6f04a130802008013193aab10803a08004bd019eb482de0800623002fc0804801ac50000a0818ebd000324800e0227000034080698300070880ae0c306c001e08000f1077700807e0800049051edc8050640eec00040308ac006e08000ef83918080e498dec8037c08022db07e9c080d83619b0002645a3240046080139316bc48803c0801085048cc0803805b8700010098a3000200800161010010802e17952c013a080004f0c3b60808a0b8ed4006c082b01900047c8010024bf400c808d0ac006008003d704cc8480cc0800d2b09b81c804c1b1584000208013270f26b08030084eeb30000508040080262700273080c801ea60004e45a01c004c083ce9f000264850a05f8c800660800a6f1a64cc800c029c6400120800c95016ad08036081490500057c806e2c4bc8006c,
  0x8007ed815868801a080089f001bbc83720800337036a408052080116f0741cc8080a4fdec00ca08059e90102d8800e0771bc00101b960c004a3e9bd800040800f4d02775080140803f6501da9880160800955001d348006080013d00ef10800c080263b01bac88092a02f5c00a2080c1490070d080840d35f8021aab8f4c000c0800a133b03dc803e0249800004080632f0106c880020800d3f04f484804e0800dc901f0d8802208102df00017480b00802ba904b43c804608001cf080020b00c0d900ce08326d700014c803c4fd8ac007c13f1ac005a1b05e8002a0800f0b2059a483c20437f00106080ae9d00015c803c0255540014425bf4003a0800cb9091710803811218000480800e5d007030801e080f51700355c803424c2f400481868c4003608003d10245708002080123706dd6c80160806ac100d260844c080095500f728802408c653f000040801e08038d5003af4807e08004cf0df5b8801c,
  0x3fc0c002608826e1000088802e08006f107f85480569ecb10000a0810a2d00024c800610001390269d0803008010b103e910804808020e3035520800cc7d4d80008080037700e12880a07a55a80014170a7000360800a99066f7c801002bb24000e080077900e6a880a00602b800080507e80168080c767000268829e0825eeb00009c8062080c2770013d8801c080793f000810809c080794b0022c8809e080259700072484240801b7f00ed3c805a0814783000120800625950c00320800fd900185080f660c04c003a1582500008022d80000a08000710800509040d1d00320800d877a2bc880360810b890007048024080079f041ec480120800a3900d1508010099150001420c818007e0851ecf00010480400804b13001ee480083a7954004c02994c000208007b504aec0800a07991400320edb9800fa08007cf00fa8c821208004fd023230801e0800e8f0295cc803608026350006588118,
  0x45fd80098080035b02b148802a88c3b400c49fac2c005a080df730004388050170138000a080006502c13c800e080061f038ee8803a04a61c0014d9c8dc0012121c180048080ac09001138804c235fe00006047eec005677639800ae14ad94004208033c102c5d880ee080010d080011515429d002a33970801a605c744042402ad2c002a0800dd30037b080080251e000a810da100030080019102c4b080a009506af000030800e080e6210067c480062a818800ac1e60900012081903d0004a481f408008f5003c44802e080170f0010c88008080085d00231880240808699011ab080180800fe9017740801c049728002651b99c01ba08001af080023304021900145d32200016080011503252c80120b1d5000260801d690025548082080078b00288080020800fad024b6c852203e4e8005822720802060800061080015111b0ad01560e31d00106,
  0x805a7f00e1ec834e0803d3f01487080cc0802581010c88807808007cd002848802e080108703e9f4802008005cb5b56148028080146f040df4801e0805315000540802608184450006f4804001e84c00248c0f64000c08efae3000024802adda840000e08001eb0208e4808808296c30000cc8090065ba4003e08009710210e880780800b895083188082080002508001b708bf75013e080055d00505881fe0801369002fac81fa080889300023883960806253000814803a0801a2f00868880803c2578000a98669400b628ee9800220821d01000f9c800608007d307b6d880020811a4d00050c808a20bd90003a080546100b91c804802a594008c08015110120348028080541900030c80620c7360000ca57f5800340858459000060801a080080f00480480060802209000e20809a080549d00093c803e0216b00052085a26f00005480de080035f08004bd013cb1059c082911300048881cc08001df00b04080a2049e9c00080809e950029cc800a,
  0x1638cc0020080064127deac81d432d6bc003408041e70573fc80561606480106116094000808002a116aecc80b80559d40024805f5c0168080da230065f483d40802f4d04225c801206b2580010051a38005408001cf0800509007d71001e08051890004d4801acb30c0001808006a30669d08028080098f0276c0808c02d2c800dc038df003188325c000542768880014080a8970003508060080006708003a108c0f10022057114004a080e2ff000968801e080c98f006aac806004dccc0012d139d800e204c1dc001808079390008c4801a0850e55000070802e08020b907c1f48024080d96d00576c80080c004c00600fd2a4005e080004f0800065ce376100b67fa9cc009a4b48c0039208decc00060802a13022d9080120816a950009f4800603bda00016080396b000ec4800e0800a6300dd98800ac0fbdc003c55fa4c0026080403f0073c0811a,
  0x80059f01a2988018080013d084078801208aaa400241abe0c000c08003a10c9f548008079e0400520dfa7000662dc204000c6c3dbc0018038f34003c08079ab004ddc8006041e6800560399a401440807267000bec800408006fd00b85c80320800da3001558801608291830000b4803c0800e5d73f88480540214d400f6080011b06a0e0807a08002e7047ef480d00800eb702781c80485dc00c013e08009a3001e00804e08075b5001dac84ca05b4900006083e4830003ac802a0803dc90007f080340818451001ed880440d7f80006008006d90074c0800401d298002055f3b8000a89019c00920c1fc0001213198c02160222b0012a08006a3003174805007498c005a0803a2b001ce8801c08f2b000380800557003b20800a08a3b1d0000548054914e8c00c0080003d08001cf07146d000808002e3b2199c80280ca89c004209af80004e,
  0x80a9c1000a34801618ebe0001208760c0026080030500c8f08058080098907e240801404dfd800160800a390d5ad4805a8b2a680044082619b000070808408003d1036a8882880892869000088801802999801fe080e84b002344804c0805e75007b6c80420f36300054a63fc80060052d88000e0805ffb0027d4800408005171616ac8002070dc0001c023568004e08112ed0007bc80087b0c2c00600800b93005d1c8076080023b008fd0803e080060d12add4802808003d121321c80c808090df001774826a08abb59000080803408004b125291880b00965d5b000028812c082ba5d000aa084a49ada88003408057ef030ed080300bf970002a2b21a40036021e1000300802c1708c1f0803e68650c001208044d7000a30800c1c93a8003c051b00001007d460000c0a5e580006083466f0001ec803c08022090006e4800c506cac001401dd940046,
  0x8020ef00235880a80800f290255a880080800c5b5bd28880041ab47000080803e0900a3c08034080012501c6c88042515574007808007615211e4819e09283570000188024080ea2f0008a0806e08001bb0e710c808897074c009e081d98d00017880b408016e10f6f70802a04c6c4003c04571c00040800101077334807a080013d0199d880340800089080047f03c7e1006240557401241c9eb4044078382c00be08000f1029928816a1e130c0066198b08001804c7d8007c080021d01e45080960806e3300b13c800812cba4003a08083d7001e60804a0652e4008e08007d33a6230800e01a4f400522480100032bee95c0052b1f3a8000206b50c009408027a700c0cc806e3a91e0001603240c0006129cd8003c08000650800089026251001808137470000c0800e051a3400660800095302c0880b2081a94d0007a4835c080015103ad24800401db440014,
  0x8c3d0002a0802c9309cf5480d4087a10b00007480700800fd300152482c008003a901aa1480341cbdbc00a206faf8013808a9d801f40d02b000120801855035b04804c0800c61003fcc801e0807e47000918803cb7d200004801a4f0021c2e7b3800145b1350003a189fcc00140800445007a5c800c3a0cdc003a08000e9011e0880140800b9b011cc0800c08050710003e8803608006bb00442480280801ecb000e7c803606bb80005c0800277056ba880640800fad000f0082c008055e7005f808324231f380042080634100063480100b8e0c00201d158400425ad910002208121730000cc804208004c70042a880ba080014b0dc9bc80bc0c16c7100000482f8085bb1100006c8020088365900011c801c08005db0027fc802a5092200018584430002c0abda070000088010121e780024080074b1e2eb080120800c8388970480c001c3d4000e080040f0290b0807c,
  0x80128f03842480560a41e000101d4f000042080263b0b0a54803008019a900219c80a40804a0f0168d4839a045de0005a5efc8c00080801367000df480123d3fd800180d1a08005401a1a00036080161900266c8012080d51f005e10803a080006721decc801a080021d2f82b88148033558000622fc8c003e01e910016001d7f00120023af000141b8758002808008db97204881100800e7d0069b8800a0801b9d15300c82220800eb70146a082fa476ae40044080013300bccc800617cf3800422aa364003609fe295000008806a0804ed10030fc8002080205115b110801608002cf00a3bc800e02b6180046080166f00aee48014081276d0014a48042080555b00151080420800af100d354801e080079d041c3080040800cf100ae78800e0804e050075648060148834015c150de4000c080027700bbb4807201bb68002e08095cf001f74809608187070003f08090,
  0x8024a10047b4802e08008dd052278800608012470281ac80740804067013d44803485c47c0020026e84000408012b502802c80ec36cf7400242fc984003408010733ea0b4815c0800167080021d0132cd02b20800cb508ee9084740c0198007a0320cc000a080e071000180801a0800a1fca7b1c809608c82bb00002080180800199498970804c080260f0909d88038075d8800120837561000044801c08068e1010cd480083b786c002a08545ed0002f8801208017a52a572c80360801607004798808e03095400f8026d140042027c38009608100c100451c809608043f9000490804c08004d5094a58805002b928003a080008302d36c80200803c290014448042095ec0016808295030009b0801c0800815039bb8804a1bd41400c447c8d4003c67e9b4000e084ccc90000f8803c7525900058057c60002609800c00fc1ed12403e2080006b05518880ba6bc664000c,
  0x8113b700216c801e080775d009120800e57d22c00160827c070001f88014083669d0000d0802e0943c7500003c803c080028300fb04805428011c004a08009a3624020816008001c90f906080c2080116900e83c81fe083acab000560809c0aee4802762182fc00be038b80003e08068b1001f4c804608060d9000948800608002ef016074806008c544001208020c3005688800808001b114b56880964a791400a00800c9d14d9e4821c0800a970502bc80201b2834000a0800ceb002e8080240801d1b000d6880500808be10008f8801e080d4f9004b1c8040084b7c00560803bb9000dd0808208951df00009c803208089d10061488004081d5d500054080d207b99c02240801231007d148322080008b080009507cd71003c0956635000018803e274d8c001e06b56000461bb724000e080fe630003088016a8663c003e15d8500016802eb4006e080578002403c140012040aa800036,
  0x871264004c0c372c012808013450014ec8010080069d093c24803c086253f0000b4805008002ab0a783c802a08005cf0041308028080103d007f20804e02540401bc0ef3f403420800a75046d88801e0f39fc002a0800043080009d0915790002045a6c00841c3ec400240802d4d001cfc80824defe0000c080130d073008810e080152505919c81e808e4d9d000014801808021b3000de480300669dc000a66fc7800023fb39c0010090844f00003c803c080003508000b306f1bd00a40801445020df480220802d9d003810806e081352f002614802e0803ab7005dd88128080035f01fe28814e4f829401bc095a5bf000024802c0742cc001208a5fcb00002880480807d3f00d2e880c6081d9ab0012d480fc083c1bb00031c807808004279dfc94801c03c654000c08003cb093da4803cc0029400620809a4f001a68804812d148022c35c580025a023a64002a080068321bea880280ba0780006,
  0x236ad80024080107b5111408018862a1000323c6b74005ed3b51000440801a21009cb8805a080051500d3048018021c34001e0808ff9010088802e0446c4000808cd9c700001c80062bb530004008016970884108068080d415008300801608010b137f83c8056a0f89800cc08003472c645080760814237000e7c8044063b3c00d2020788007201dd140028080012538739c80603ff8f40008080131900aafc805208011ab3169b080329bbc0c00be088c4850000f080660804e8503567c805632b6b805460800ec331a29c830c08010f306056c802e028c380072050b44001808003ad00b604800201dc20001008158ed0012c0809e0800e7516bd3c802a0800b5d94f1b0801e08004c7080061f0055b50040080a45900e9dc803608071210003a88024080008308000bf01d1c10024080143b0042188012080100f008ba48006080065b021f788024080187711328080502c0ce000780866500066,
  0x800b93735578801c0801b23001f50807a0291bc001202f308001e0801a7d002924800c3e290c001201a080001819261000100854f41000030812c50344803120802a55002ff482a634c758005a08001a5080022d04233d00980a3c2400120803a7900ee60801211123c00120849abf000038808e080010f04833c80621a9ae80036080050300e7c4801c0800d5506c96c80681c03fc005e0846847000048801e080035b01e51c803808006791087b480b4081e76f0010ac80360800f43008b58800c0800a750131f080280801997019e60802a08001010126e480200800713002f5c8018085b3f90000d480540800083080024b02764d002a08020ed0216e08058069930003c9e6868000208003ad02b36c803008000670800397048b15001e0901f9b00003880a820a9b800341713600050082a1e70002c0802e143b5c010408007796606c4808808141f50000fc833c7add2c05580809acf00021c80204b02ec002e,
  0x80dcf9000ecc80cc0430f4002802847c00242bf734004e3646680042082270500045c80a2080074f26304080080800cb30e31b0806a0800e6b05301c80300800509006eac805a025a2800140b7560018408017e103d8d8801408000b308001b1033951001605a3cc003e03de380018020638004c12ea00001208211c100006c812c124b9c005008028db001d148160080083301d0f4812802bc3c008ad247c0005e01e624001e08067c1011f88801e080038b06351c802608012bf34ef40804e0809ebf000e0c809a08001750800335014df1005008011fb0051d080fa080085116995c815c080002b08000d3066b3501bc2b1cc400360800f2900354080c208008ad0299bc80120801e49046708803c219b20013009e4c0008c08005e70033588012080125f0ef06c806c2c7a040040080032900617480061919a0000e20b20400760803605039858814a08092a10073bc807e0a30080020,
  0x17596400540800c5f002f9c8034ac41b400aa38c90001260e8a3c00460306480036081041b0006e4805008002ab08002cf00b4350010084cb310002dc8038080150b016f4c80a041838c003808010c921f67482ca3ba838054a080018503629480500861db7000034801e080bd9b005b2880040800aab002730801e62493c001e080236b01c758800c06e3400056082aa6f0000648028080f01f000294805c4eb31400d8080275300b44c8034080c5c300083480900268d40014081bc9b0006d4805808005fb01be9480060ac290000e08d814002a4ad100004e3d096c00528382c0009c4ed068003697ce3c000e0800d3d0be600806a3a0824004e0e865000660a0cec00ae0f6eb8014c115fd000ea01a06c042a0aa20801b8080055d01c4f8801c0804207025e008006094a19d000024800e08006df002278800c0802e9300fdc08036,
  0x1d6b800420482ac0026080f65b00015880120803509001acc800a044d9000025a3f4400d008018c700dd0480f8081f2a100018480de080036d01f900837ecd4f6c02c40b8659300000480120804e9100057880223c660c00300800737002d6c8048080a6bb00a4648036066a38005a06aa34005032b02400528910c000360804eaf000f54801208000c70279f08062a02b0c00180802af10c3ff4811e080032b028500800208a6dc000c0579bc0064080a561004044801808023c50019ec80ae0801297013170803c0800751b148a880a806be6800660807bf100fbac803e0801ef70033808018024a3000b40801ae3001df88100099750900001880ae08003f509bc04811a09ec2800b62a8e6c009c08188a700040c82f20801b6b086df08110080043f014630806c0803659000658803a1061ac00126981c000185d0d50001a34606400340224340008,
  0x801307020bfc80a808284e10000ac803c08003cb0321dc80340804b3b000ce480080801b7f02d14c8022080353b0230d08008080d4a5000320804e0800d4f00691c833a34f23000120804aed001044803e0803661033850801e0813d1d0007f48060af693c003c163d84002a08001a3010f7881b01e1508016601c7f40026124d500004284898000e08007eb148b7c80ae0801a03033550806608017770530ec8028077d3c001208002b3033b10801e204e4c00060809185005688803e0afb2c001c25f58400240801709250284803811ed9c034808000657219c4834208039dd003e388132092514d0000148022038e80004e0803ae101455c80320d3d80001021b9a000480801d6305cc1080c80a3340007c08001d301e19880620800137014f5c800a08026650035d0803008059d10040b08096080008b3fb5ec802a1d3130002a0800977364434801e3d6e00004e05a1d40006,
  0x80062303bb8c80440790fc0090085e0ed00004c80066c0b98000608027a70030ec800a08307450001f88060080567500d818800c081564f000480800619899c001e14d3a8000e5b12ac015a27ebc8007408001df009f8080ea08001c11498dc85cad928f8014a1ecb0c00940a617c00065da47000066366cc00b40805245000654802c85e1b4002808035bd0072cc804202b4d0000c082a8e70002888008094d05b000028803608003b900877c801c080e417003aec800604da18005c0202600054135ec8000a08046a9002844800e036aa8011e082e43500009c801a0818b9300228880045a6c900036082525300045c802a080c349000a5080080816843000800805e0801a230059dc815c1f9d3400fc6e6ba403a8095d78f00000c80b4080102b009e64800e0d634000300c5620001614043c00240800713004c5c800208000fb3a72a8805a,
  0x4f84d800de1280a400a80809fc0070080013904be4c803608003b9210db0800e080041b003a4c800c11303c003c080085902ec0c800aa3cf50009808023ef0045e084bc0800407079da8809c08001610faff0805e080055db3d2dc80900de5ac01d605f0f800b808001010208388024495b700018866e8000247ddfd8005008256b500041880227ac6f4008004c39c001837f094001c08001910102e4802608004d54a7fe0801ca26fd800a4504520001218e14c0048080092b001d44802e08018a7001fb08060180cf0001a080618b001edc807c14144404a608185ff0000b883168619cc002c08079930001e4801608004197020d8801e20862c001807c3ec004a080abbb009aa8802e0935c4001e08001b78a567080260a53f40012080051507a26080041707a800c808003130224d880049c5e8000140353f80016,
  0xa9bdec002a06900000260b8ad81000004816808018c7000d24812408000430b39ac824c03fe4c000c08ecdfd00003c800c0800a67004fbc8050080230b002d5c8082080035b00c630802a080085d0047dc800608005c96dc590803c08082fd000ac8800e05efdc00181e6d0400663f8cc000706683a000da080089f02973480dc08000830b0e14807a1c8700028c0e2b4800620800be9013834801608127130001c8803006f28800080808a4f000a28806408b740001e08002870076d480c216dc00001e0221ec01a20800dc701c38082d00810bf500486080f80302f0001c02713801629d3a94001a080006b2a494080480810bbf001bd080300805e2b025cf0800c080152902a8c88078080259d007468801808d48750000388088098d7800c61ef80400543adf94015608007c300682880725b8dd4001404190c00100840a570002f480060800dab0200d08044,
  0xd1b70006006011000040801f7508ddf8801e4a12c4004e080043f04bc3080482a1aa0002a0803cc7052a7c80620abb65300000881787d3a1800900800bb700892880d8245ef8000e3d091c002acd79c80042083054000c08238b5000a9c804c08008e9045ad4803e080071f29f6a8814409a2a001a40800e595831d8817a33e06c000a0a1190004e07cac400d208013bb0492f0803008e0b0007e06abfc003808062db01b3648058,
]

theorem S0 : RSFrame.seg 52999884000000 52999884997772 0x410400000110500114000114551440415551554515545515550041555455015455155555555414511055551445555454554555455515551451551555555551514551540455455554555555515551514555555551455155551555555551555551555555555451151455555451555551555555555555555551555555555411455515451555551555555455555551451515455055555555555555455555555555555555555555555455515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555551555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999883991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52999884000000 52999885000000 52999884997772 0x410400000110500114000114551440415551554515545515550041555455015455155555555414511055551445555454554555455515551451551555555551514551540455455554555555515551514555555551455155551555555551555551555555555451151455555451555551555555555555555551555555555411455515451555551555555455555551451515455055555555555555455555555555555555555555555455515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555551555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999884 * 1000000 ≤ n → n < 52999885 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999884000000 52999883991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999884 <= b) (hhi : b < 52999885) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999884 52999885 RSData.cov b hb hlo hhi
