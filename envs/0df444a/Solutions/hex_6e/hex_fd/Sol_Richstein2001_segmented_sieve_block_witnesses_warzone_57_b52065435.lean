-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065435
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:34.827351+00:00
-- url     : https://prove2.me/submissions/8fb6a00f-e6df-4cd2-b64c-9720859c32e5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065435. Every even n in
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
  0x819817000768800e0806f7901daf480160800eb165a0f080302add1000060800e87054b4c804208329ed0000c080060224340126080028701be58808c1d1c1000d802dfa0004801abf0001627b3f4000808074b101af44802e9679f8001891fe18003e080060d08c024804c080336b06b01c805a40dd00003e08026f5002444801208079af00046087d40800fb500158880580a960800780802065003bb88074a9ec1000186032000070082d3230002a0804417d14800640812eb1000150800c085bd21000108801208000ad0d84d4800855ca440094874a64002a080160700bbf880140814017000fa0801c346998000e01a26c00103445140024080004f08001f30425ad003601ad18000c08002b303c9608066c2076c003202e2100006301864000609bfa0f00000880043bf8b00060080001729ca3080440805c87000358803a0aaba4160e,
  0x21f60015603b51400d80801163035bec80f237606000940f15180090080017f080022d04d3b9000e9d297c001e080018d026bc08064589038012e080015b4a725c801208016b502ff68806a08006f10b547c8038123d24001809207404320805f63001be0816c865fc8001a08000e303b23480960800ef900e618802e080003d0800107871df5004a080d3c9000328801608040bd00047480ae08004450037b08006074e14002008f2a7f00001c80580803c5301cb248036080024b00766880120800c2f00141c80062396e8001a0800977060574801217338001b6080055126519c80b4315e5c00a202bf7800341000083080400803ca061e80006080065300b7fc802a03bbf8001202808c000e1d77d80090063ec8002e0808c4700897c80061ae3200018081c8d9000090803608f88c000c0805dc700855c8068a72d5c0670024f9c00266caf70001c,
  0x20e98003c0800761003000803252432c016e47614004d204d25c003e149f200012080051101cccc801c08030910614f4806608007edcfe268804e0e301c0048acdf34002a02f4a80140081d527000c6881d40e89f00010b86a70009608007db27e0dc802408001af00c444800e08002810075e0800401a5f8001e08036e307458c801a08001a508003e500a13900462d0e94001a022738001c080062302d8d0801e08018710115ec8042173a30003208092c300031c804626850000840800eed10b738804805f0b8004ebb36a4003c080d0210030fc802cd340a4001205e438002a080566b0035e4802e08009f50133f88012089a427000024801806ab240006080009727ecb88132085b2350000cc81a408001eb00dd34839e0800e87050960803004f28000520800355210084801208002930ac578801a028bec006a08015970645f0802ac44ae4001e,
  0x6edbac0032080033b0201c880463363fc001e0803497016ef080380800ffb0035c080040830b4d00037880423f6c5400d271421000547da3180024080383500f96080020805afb015dcc801e02fce0002808cd67500003081c802eb00005008006550153a0801608f3f400147b3004000c2aedf40024834cdc0024a9febc009a08bbe3d0000908042109f5c0044811de4010e08203db0000988424080098f1992c0804208002e708b2848002394bf80166087e48100002480380801a930067f48006080019902e45080a8080121d4642a083243116c8000a0801f4b00246c8056026858000a9b919c000c08003a908da2c803c08004e1a53c3c801e3509580044125a50004c5d3cd800080814ab30002688030034c88000c300a30001c0800209a6c0988018080266f08dca8808a3cf48c00201c045400d05ec53c001e,
  0x26f36c0010081f4710003cc801a0800059080065306c711001e05173c000618a448000408050a100c240806093eb80002c0801c09058948804208000a308000e90fbbe500181ea90c005e4cbca8002008036d1022498805a0817a0100067c813608004ff36d878811a08043370447fc835a2a981002ac0800e87021468804406af30007e23c7f4006013a1040004261c9c000e0828c25000610801008f1f0001a0806d3f00fd54801e0800a93120320802e06039c004e08003a104225880141dfc0001e4080183b067578807e01cc44000e848ce000242f8798002208478e5000174801a0804f670002e081120ec1cc001ebc4c000002080006d080007f0e5c35007c0c33240066030228000e164884016e08009712281c08570029420001c0804b3b000618803e0255ac002e08000e9076a108018080038f017b208048080036d014c70800645e6c40054,
  0x80b5e7008f10801202b14c000808064c901481c8004082678b0006248056022138009a1cc494006e08018b9026d38802a081bfd9000344801208004fd005c00823a0afdb405ac096cdc0030080074f010de48028076f44004e082243f000258800e55fb44005808002a1197c1c8038080016734b34c806608008231ec260804e0802c410025cc804608041bf0058f8805404b7b00030080f4db0000f08036025d4c0018080008bb9af9c800208007610025308022032f34000e0800e2f3bc5d0803440acb8001e097194004e2437500020070d500082085cd1d00003c81ce08059f5001a1080ec0803c01034d48852c0800239082020807e01fa6400065d2568003608024f7087d748038c505dc00540800a57002b24804608004a3005148800c08002591b189080022cc494001c02cc0400180e3574003c1350cc00e408085cd00e5bc80144e92fc003c,
  0x355dac0114a2642c003e089378000c020870002a080cfa900289c802e08000470cf8a08012218e740086084b6fd0002b08046c124bc000c56f4e400260804fb70099808142080dd350005ac838a0800d6901afb8800c084dd5b000150802008086f5004430825208005ad013a8c81a4080438d0242cc80d2aff7000018080035b5ed2d080a00800e3b061b90802a080038f8c825480bc080148d000e84803a1faa90004e0807057001a94800e08c366500003880425a7b2c000a0800047080064904c801001a10536400420800d871b79e8802808026c30046c8800c084add30001208024244f98000c868080003c080130d0012488014080003504c5e08064080004f10993880020801de1005fe482d6080042d49ae28832261fb0c02001e217c002808012b908aef480260800907001888805e0270e40024048954003208001850510e08052a127040066080035f05d090811611918c000a,
  0x8004c1004998801e40b12c00303e45ac0024080142f00bfac800e0297680034ca6d4000c605cfc4015e0802cdb00105880a2080027780be348078092f54001608131e3000dc8800c080080504368080b080926000040825d2f0004f880743142f0005208661c001a01a1c800ea0e8294006008337df0005a481b021be34003408001bb0464f480380800c6d0052048004080035917934c804224e400001a082b1050001e48330080103f01d27c807008040f9005454802a080954b00049880060ce52c0066631ce0000617eee4002a04fb00019e67edbc01f208045130424e08050c305c000b208000c70faadc803e039b6000a604262400a405f2f4005a08018770d4c18800c080061f033a00816e08071db000424804e08004d50086688096080021d009d3c802808039410008948006080a4750039008006020f940122080aa710030708052,
  0x9d46cb00000c82f005272c04f608000892476688024080625100bf40802c06837800ee080f121006a1480441ba0e4002812708c002c08faa6500002c801c04bcb4006e080e8e500713880120291bc005e080792b0194b88008cf1f58005a08009a9004774802811cff40006080046388e018801a080694f0095d4805e8dd06800420a1b44f00000c80c82d920c0132950420006408006d900e2688002499294002a08012472fa5c08040080062302b2c0804208005ad07635c80780800443c16fa480180d25340054831dd4003293c4f0001c308658006c0e5080000c15b8c800bc0804f6d000f70800a81354c000c0800b890f6d74805a08013af03e0d08008080181d003d0080161c5f84003002a5c4001e195318003c080025100aec081940800fad013a18808a2741ec04b4080036d00bb5c800e995800003c5b76a80070,
  0xd7858002208001b709015c80800da9e400b408002e7080030100611d00ea080d8f5006208801c080002b080018d0df2c1000c08000b3015cd88062034e8c0070080824500750c80540806811006714804202b1b8007406f4f0001808002f5052cc080820b865c009c082a81500012c80b66cc568002897513800422e9314009c08029ed03d404802c06724c0612129370027c1ca2b8003c01bf200028311d30001a834e5c00960811093000250801c08005030804d880060800151045f6c8006080ff070013e0801e0800b23001f8c802608093110001d8806608009ad00b29480180800ed10883fc80100859363000114803025a6940048adcbec00c82397dc002408037a3007ae4805e0800925373b1880124a99f40024080240500f414804208005090135188042ab444c0018052e3c00a8144504003008000c7080014b039b350012082becd00090081bc91dec8005a,
  0x800f6b088af4802a08061930214e080b6080078b444a9c8004080353304713c802c0808da700e2648012080707500037080f0173f90004e09214f50000348036081c6310001e88028022758002608fc013000014807808034f100391c8040208f5c009208002ab500bb8800a08043a5018894806230418000420fd664001e080037161bf408004319848005a087fd5300008480320800409018320874801ecf000e60801c45006974803c08000f101550c802e080036d03d2f0805a2c82e4004a08023f900d80880243ae920009ccf8608008209a673500000c8032080733d009340806a1318d4000e0800dbd006a70808808015c50f47408002483614004e0800cb95799a08064390af800140800b2d0567708018080017f204e8080044aa738005a06f3e4009208eaa3f00002080c408001af080064d00c0a90020080641500216880b20808b090013ec827e033b4801060827adf00012c8296255c400024,
  0x802ae3000eb88054b442f00002080102100643c803408015c11253648008080020904179480400800d8b0aeb7c801a0803f650096a0802808004cf00cb708036080038b01989c8012080006d080008903f601002a03defc004a47153800520800f290289ec815601ba3801020431ac00a43ddd7401ea7da85800c208018b90034c48136d33ea8003e0e55ec00ee08004b104ff20820008002936159e0810e0806bbd00139c8066084bc800120811b6700080c803c08007556d211c800a6c496800020802fab000b84802e08000c7049338800c0800089080008b02067100300800199080040f0145b1004204c3d401c2712548000894e44800120800445124a4480360563a8001c745dd0002a080074b022a34802c07c634012403f78c003c1b9b1c0098080296f002a7481de1c72f8049e0800cfb04c4048026080015103a570801601c5cc002a05d6f0003808001750a6cc08046,
  0x8001bb00fd4c800a100004f10a7788008750e68001208214910009bc8028080991f001c74801a08095bd000530800408000d3080028d074da9002a08006171e9024802c08104ad00025c816608007b500bb50801220c7cc021ebfdc50003a0800bcf001d4c804e0802807001b60803245e72c00483e93ec000a08011810012488044720230014abbeddc01300805d9500a65c816a01c1a800ee08042290005ac81c2659688008c0800133080021d10fe110030473bf000280804031020b20808008000ef02bd20800414959800068fa4ec0042080143303ae18801e3a110c007408f4bc000a080025f04ffb0808a3828e402186cae8c001e03745000a60802c090251ac803c120bc4006e08006a300451080c008015bb00a090803008030c7000eb08028081b569000780800e080594501178c804608001cd0800265020ad900440800ae506e1b082b80c4160025808048970072d080ba080468100119c8082,
  0x802ff506699480be08005b301d34082ae03bf8c00b4682c4c02700e0a340006080010f88aab0801008005290541508050080089b035110809408002e705e45880247601a000564f180c000a08021c103dfe080500800c2527010080d20804429008d0480040802e1f00156c80540802a890037bc800208085eb0001b88046029d9c003c080a22f00990c801284e28000180800da3392850804e0282e400203dc394002e080010f0800223066c19009c08004e11f3620810a08b565100001480ca058218018e26ff0c0016080710501b6f080ec0803f0b009d2880160800191011454802a0e6ce800142f3470004e0244b4000a080085d1433408534472308004e1b80dc003e055ac0008a02489c002a0822937000268801c080090701cb60801208003b3006b64802a08003fdc451f880080800f290a9b08801008005db007578805a48ce1c00420808ebd000b4080b40806d3f0009d8803e,
  0x80bb1f0002ec80180827a57000524803409e3f4100000c800801cf94000c7fd0e40024080139f00fd84801e0926e9500002880640801ae30013b0806e399c5c00400801591009aa4800805a724006c08e1c25000014803a05149800480800097212208802a08c0c400260806b2d0004d8803409c7e0005a038a6c00980867e7700023c801e01ee8000105542e000445082b8000c08013c30a3ac0832e5fc7fc054e0801319004cd880581c1f880032080738500706c805a0800eed007d0080160800b6509fec4805a089316f0000608020087e6f1000020804e059b1c0028080474b002b74800213247000424a707c00b208000e5018888805405df60002006dd20001801b230002e0800f5b01d30480140800053051c4c802e01dd30001403f4a8002808000bf0949f8804e0808a7900237c802c02a0ec004c08018710e018480fe0800a1f1a6fb081aa,
  0x855c9f0001dc826a0801517006310803a080032b7d6fdc8054077a3c00560820d8006a04d0c4003607be28007e09cc49b00000c808a0319f80014080a0d90008f0804831e580008835a75000200819033001210802a0c48d40196080251302d0f0805c258b7800a8082a3fd0000c8802808005272334a8810e08038210004ec812c255d8c042208092000fc0800fb5006e78801e080065b0807dc801836587c000608760ab000050801693fb1c000c16b77400420add180062080698901447c80d60800305029d7880060801f9d01851c80240800f25374cdc802c08020c30016648024080016f00b9a480060804819003868801604fd0400660803ba7010b00801e020304002c477cf400720800a8526e2c880780f9d180064293bb002a80800de717218080160223a40720083070d00009c8078081c2650003e4800208000619b42e0800a03429c0008,
  0x65852400027b39e80034080025f0aa010801208006cd00309c80080803af30067fc803408064c70003548008080030162f5fc804608001070b3088802608018d7003d848042080062b0961e880fa27759c00ae95a64800c80e7268003c0e8790000c0800d1302de38807c1c3800022e08012bf4212b480200803cdd00c584802e08005b3009b288050a5e6780034080003d044a00800c688998002408011050565e080140800599009ad8816053d6180468080161916ec488054080026bc0cfc0809e0806251020a64805a08122e70001f0803a08087c5000f3c80020a2038003c0810b790014e080c4081300f003378801e080ab07000ef4800e08750910000808006083a8d7000164801e085f045000068800c0805bf100032080464e384c0068aa410401c605b1b801dc12068000b4036f280064080dcb5002c70806e0801d39002eb4801c080094f002eec80440800f4d00c0bc80220afc500026,
  0x80e833003740800608006cd3f083c80840800043080024b0371a50046afdca0022a0650ec0484aae43401760823bb70010d8801c080048103e820800c1bade8003808013f9007f588016080055700933c801408012af146bf4804c080050b04ae74805a081dd770003d8804203cb4c00427f80f0008031d570000a48e57400aa0800971028808800408006113f0900801a0a75540024072224002408008db029c5c80ae082b0190003a080100bff400014517598000417fb500068084834700004080e82681d0005c083bb9f000698811e0a7f7c03a2082d88005c080050b2bd900802247280c00080887f4300002c802a0f80d800180a3b080016080070901e744802008105d90007dc80420800a5700b16880ba01b37c030c0829b4b000bb48010247a34000e02371000fa033f24001a2e736800d00800d03007f3880242721600042,
  0xae45c00128382f0000610000a7248b5c808a0800647003c90800c4720c8003c08017a50047a080500335c0007e2a916c003c04cd240004080006b029064802c0829b5b00070c801e08002ef039e3080281a2260000e01e134000c2b2b8c001e080b4e300035080720801b3706bcbc805e0f9c300014034da800d2080f79d0035bc804202a4000006197a4c001c08008f500f48c80560b27b00088ca0e00003c08002dd0215288540335f5801e208119750000dc8012af2fe0002a095fd39000014805e08041ab007dd0803202c47400360805d31004540804808000e3015b30807c080021d0c3a38806e0806b11000e0c801c087b655000024801a0ffbf00046080315d07311c80540400bc0080080005937c094800a0800779b7e14880020a9e4c0048087f51300004c80c408ab11f00003c8126080028300dec0801208000ad2fadd4802408274490002f4804a,
  0x8036e300b3b4801e08021b300b8708108080007f0c9940803c2159680016a541640030054504001a080078b0039c8805e0800b5d0e7d14803c080050900455480420802a1d002070802408003d12c1bb8800c08005171fe570801408044bf01f628802e122544007e12909002c009bef1500001085880805fb300662081780801fb500e1f0802a419e14002a0b6da800180800d69003bb8803c084d561000120800e0801855000e3c8006080c6230054f8801806ea08004603587400200604cc003008028f700313c800a08b309b000018801e08001d35cc7fc801a080091d002c1880e801aec800320800a7b007c24803406843c002008eeec00461dc850008c0808c7b001e68801e0b00e4002808000a30e2434802c0267d40016d36d280048082a28f000798800c0811d4f0028e0803803e9900012080594d0029748046ba45c000540800a8100c97884ec452c400486,
  0x13d7fc000608003fb08929880b603e47c00160801085001980804208009771cfd34806e0800191212020801e092a05100001c805e0e45b8005a080e9030019bc801a080df090001c0813633e214048008000e30b04b481e813ba0c00364a96c8001c080033d051ae0815c08d768001a028864001c080a5110050c480025982b8000605cb0c000c0810d63000124806c080564b0002bc8082080463d001ab88054086ab7900003080140800935007c288006080179b1c83c4800409a05c0030080032b01ed7480740802bbd0028548088082c6b7000144814a08078ad000408803206ab74005a0bd1d000241d12f8005e080038b0acb5483c808008158e8ee481f20800dcd00a43881b07626e8002a0800115080034701c51500100806c97001194807808149db0001a4800e0808b91000a488010080004909d2d8806608098870050948006383a0000780802a5502e29080c80802fdb000f8080ac08000950fb388800e,
  0x1334f000ae04945c00160800b9b00bec88002084b64d00003480120802f11006a4080b805aed001a40800067080016102b15900a42a40c004fc0f85c8025e305cdc001295ed880032080c4f7002dac802408000b562338c80220802dd300745880727846bc007824e2740014082387b0000a480120803109001d38806608002bd4a70bc801008013d900177c800e080004f03c490801e01fd84000c082483b00077c800a8ad5a80014080dccf0050c08036148f6400460e9298003c0802f51010470804a08013bb017c5c80120800239080023b008ae9002a0801f91034ffc808a1bcf10010c08018b91063688114085549f00003080740802beb000c08849608037f105c8a4816208012bf01ada8802021e738009408011810163b0800e080b14d00036480283bac0c00f202a86000125f26dc005a080085f0f40a8804602a48c003e01d90000400801d750bb980802c08002230098788082,
  0x80184d001a7c82460800641023d90806208069f70024a480d60800a61051fc0806c08004190054a8800220efac0004058dac0050ba19fc0060080028d142f34817819008c012e080c8db001d9080a2d0b4b4009c080677900c5bc80340801e6d008d8480140802c2f00e22480302da76c000401c08c001e0800029080032b057c01004a25b59c0006811d6000a60808e9100099c804e0d9a280038082fce9000088803a08008690240e480743c2114003cd92eec01da08000a7080021d197381004c1137d802704998d8019808000b3041d48826a08007612c44a480c00800fa7016a1c80144f8404005e080074f12876080c8080e16d001cd08022082550b000e04802a08075d9006888801408000a3015e50801628d0dc002a0807c8100141080380805579000820800433d60800c60820a950007148032080c7390001e880120f0cbc00120836e000343234a8006856bc18003c,
  0x80123100ab2c803c0800f0d00323c802260889800080800eef087c988046080019100b28c80320801d890007d880944a9430000c081f5d3001098804e08014bd0030fc8002026bb80010ae1b48000e082dac900011c800c080af1300a73c811e082481b000528803c0800eb7036510803c081fb5f000348802a3d4d3c005a03ed9000067d20d400600800dff00c69c81520ac0000078080444b003b5083fa023ab4000c080001108002834343ad0006086b2b700010880200801a0301d3f88004080058f038af0801e0800f0b009f5480320802e3f02b8d0803c6439d8000a080060700a5248006427908003220e34c0082080041b00b130802a59d93c005a01efa8007e08002dd0083dc80383e378c0012080020b02eaf8801e0805c090130b4801e0c1d0000c008007f700f380804208003771d63848078384dfc001e08088f3003610800414e6080042080022300d14c80a203540002e2,
  0x2cd30000c080269b0040c8809cd71fc0000c085f35d000168801e35bc2c000e08000bf312bf08028a3ff800078019d100024151d28003609be5c000608006d9673ef080b4080457f048648800208000c1058e5c80c4080adf5000624801a16e87800220800071425e2c805a082cb7f00063080240627d8001a0804c33002594805e08035a1006af8806001d9e800120804b0b0038ac8002080771b018fb0800a54e8a4001808043e100ad1c80ae8c535003ae08003df4ca34c802608007db00db0880180804091000878801c08000ad0800101030de100684b7d90003a10b7a4000608006b9007bf0802c0c77c8001c080007f08000df0aaa0100180800e1709ddd080ea55365c00380545d40018080141b0040cc802a0ba83800400801a7b024e588086080da23000af48232080205f1560a880680805dfd001dc8847a080079f002cec802208003f50655b0801808017f5002160807e0801fe703ff248128,
  0x8071c30001f080580800251013d4080120800761062214800e0800b6f00850081a26faa64017c51b02c000a022e3000264ea91c00045675f400260805db90072d0801cb61c78003c5e812000140800b8d00791880281e22380026081250500142c804c045e4c0042080026b3955808078080b1110002d080080802cef02338082040201b803a09facc801be081336900032c81aa066f980028b30658006c0f66c0008c04c628002808011c300c108800808001fd0144388078197a08006428dbb000182c59e000361f45d40002083f9af00019080280628e00032080387d002864805e6bf400004205ae4c001e01e3c00008bd0b30004034089001400c7850004e08005652b6c04800a08001a3601f80800e0801dc500e714839c0c43de9000004836cd4276c00ba43a8a0001e08010a500baf4800a,
  0x8016a9023ba480664bab3000f236154c006c0800ab50116cc803c080026500e4c48016080040f20c8508008080050b3a1720803c0b3a5800760bbc74002c080fbc50001c4801010118400c03030e4015c08032f3003cb4808c0be8d4001209048d500001080f4769f38002a080003563daf48074360a4c00282ae43c000e76c04000241bb45800120a0cdc0088091a4c0302284e400100080c577000b40811a042f3c015e081f271000890800c0809b9300a0e8803c0803b5f044240812a08038dd016d4c82780222940004028c5c003c08003df4589c4800618d7d0003604433400060819e77002298800601ebf40054080139d0020c48038184a5c001e0804847004cb880166ee3d400aa080320900176880a806678801c0080005305920883ec022690004808104090005608010080033b00b7c0802616bc440042,
  0x80116909f27c802608018eb03d268802815c16800425dbacc00140d148c00600800a6f015f7c80fa08044a5004038810808a73fb0000a8809c45cea002c4081b03b0002b880180800e21001e4881680802db3026ce8801a0cba2c0036080139d002a9880060800cf7001f1c80360fb440000a04d8bc03f8080079f08485c806008006792e4ef4800608001071431b080840537f8002a0891385000044803a0800b8d033420800c04dfb80116166864000c09123cf00002c809c02650c00220860cfd000228800603b13c005a080277f0057a8803e9bb8d400165c22600060120660002008001df0446e080661f3c6c001e0805f0901872880d808004cd072f3880d00800b110040c8801810ac58005c08001c1d84b20814e0800eb7059bbc80067d5d5800080801acf11f4f88034080010705a9008036a8bacc00e60ca6880028040e1801f40d8af0039a,
  0x8043a90005648008080f5f9002744801808231d7000664802e3e1ee800180800e5d00a998800808085e1003868801602e3bc0014088b7c002808050d500494480120800593005cd08008080010d08001b1025a01002a1c00fc001e08001e7049610808a01adbc002292da6800da08000671277bc800a080078d082b90804ad2e674001c08058f100492c80260745b800cc0e96200028081d785000510807e080018d04520480181851cc00e40852aed00006c80da08054df0160a8866c021170004ec649fc003c0808ce3007c94801c05bc5c00266f5008006a1a1294000603d15800723cff0c0030da1dd400480808ac700033c801a078af000402b0f50001408030550020c880180325a8008801c5a800565b65bc00d208006a3008728807608014b7003ce4800608003b34e66608030153e40003808000d302c3b08004d85d480012,
  0x3dd0ec00b408090c1000514809a0802ccb061560800e08af04002408001a3008b348004084387700009c80c0080566b00c15c803e0827a99000f58801208056ad00823c80de0801ea10ac94883fc116720013208018ad0018948202467b08000c31ec60001408058a3000f08801c084320d0003008030080001d08000670956a100d401eab8001c0576c0002c080125f0b7988800a0a470c004e324e580066080476f000e1c804a273d5800be080015d0fab9c802a0803f590008e8807208002696c71ac811c080062f09c74c806452a214003808013f33228348004061704002c80441c0012021e3000283f372000360814ef70003cc805a084beb900024080140837793000298800401cf50004a304a9c00c60304d0000408000c707cc3881bc0800685002af0806e01ecdc04842856fc018c08864401a6082af010000f8800c08074fb002110802408046810012e8800a,
  0x800581009a74801e4afcb8005a08007c9624abc8014080040900ee0c8030a9606c00660801b5516fa30800c097708000c0595a0001e08005ad04e92c8030084392b0000ec8006213328008402a350001e02c81c003a02e740018cabcdf805540800cfb039400818c082dbed0004e8800a08007bb0091d480320237b0004c0802029079ba8803c08001a502e860802001aaa00030080f65300104080700802263139ce080020e40440022067d5800142f3a7000040800fd900af08800608137a1001b8480780a3ddc004a0403180078080470f00f54880de0800be91ecc2c804e080ced700053080641825c800e40805585010e0084922ae07c006c080352d0014f4802405906400c6082ff7d000510806008261b90001508018784440001428aa6800340f0d5000680802d1f00052080400802c410101a0802036422000e4380fc8004e,
  0x578540006080063d0068b080520813c97000e64802a9b0508003608303df0000cc809c08059170098c48036174ee800360800241115734811ac0b148003801bff8049c080ea6d000f00804e0801f0f015594807e0800049107328817c02c5d0013c0224e8007a0726ec005a0805c6f001bb08010046cb0006608002c5027f248026617ac800840596500058069a2000a208001eb04176c800e08001a515ac0080a603db6c001808003fb46e7d4800e08001e7015ed88004080088301a520801a0801c8d00151c80c008047710008fc801e094cf000120800713004804804616efc000780807ea70025b080aa0808f5900d4a4807e19af80013c080206501f338832c080ed6b000ef0818408001cd0080e880540808f2d001800806c08011f50010c88030080eadf000168800c05655001142456e8014408004eb037200815008000a308001910e5321000209511f5000014801ed0eee00046,
  0x80009d04d6e080160800125128004802c0812fcd000134800a08055070289c8800e0cd964002e08047dd0042f080620e34d40046467700001a2c32b40006080188f0217c0804c05386800bc08036e3000c7080820805b4b003c9c842e3a4b100156080007f257bb4828e0800dd334a728808a02d7b40060278d440034080a10f000474803c01b774000e0805f35027f288006080321501b79c80040662f40026080950500033880b210000711c3914804808001850f7eb4806005db1c003c422094002c080069d09b774811a0ec7a00040080002f12f5a0800615540c001a03aa2001422fec2c04ac07da94011e080701f001a5880a808374cf0000488026080006d0281cc80e44f186c00240805b1f000a84803002ae6c0024080b867000d9c80340801ee3000f3c8062080517101601880180c962800521394c4004a08016750113e0802863c8d0001a,
  0x800199902ac0808c05f428000a08033a3001ddc803e375cf8000a080094d0021fc803623dd98000e0800b7b010afc805408106610048148088080619300108c8084080e8af000564812209b48800b80813e1f0005e883927a8e2c003408023e302d6cc80440800f95001b64800601cd980010080a5a3000bb8801831870800081deca8007808098b100071882760cfcbc008e080109d0cabf08012083746900057c81520956c800d689346c000e080a5110024808042be9e44005878e64c0038080238300b1ac805208000494bd098805a049d7c00302a431401d0089aec00061075180034ccf51000fe01c49c007c0800cb90017948272080055701ecc8819808160f100272880a008046010004688038119dc8006a0810fd9000d748012019b6002d008000434df4c0802408095350060d88002028c94007635dd08000c08001fd129f308008,
  0x52b5e0002e0806b890056dc800e08014210224088016b577fc009007c02c005002533400880801e89014ebc80140884d610000a4803a042b1000f2086f91f00003481f20806c73000248800605f48c000c080214901d34481e4080281b0056c483b008041e7004bd480a6080582b0018f0808a8a768c0038024ca40016043f8000980801e6d02663080c40819d87000828800c025ad0004a05285c001c08000d309defc804e08063f5018d0880149db520004e08006df3836cc80041003d4005c0ae5bc007c08018a700123c800e2059d0001608011450b1ce480720800ddb0236a080f60802f450a5264808c02440401f0420b94021e08009ad04bf80828c232ba801040806ccb0002e0810201db1c0064021ccc000803be84001208000b308000e3038021001e0800305004f6c803c2c54bc00460801877005ca080360800071032784801208019510762f080a8,
  0x8008f900f0e880cc080872b01459081d2087e1c00360800089529b00808c0800a31007c78800c0b92d000820800da30016bc81e8082083100047c803c0800257010dcc8360c4e40c00a8080004308003cb04e94500280809737010f2c800c5fae7c0008080055d022c7c80a008003130069b4808008007ed3405dc8064080017500c7d4803609bb0800240977400074117ed8001c08007bb028fe080120435e400fc0801807001e84801a0800851a7393080540602d80058080010d0a2828801e0d99a4013e080078d03b640801e59517c00b03d514c014408000c7080033d058ec5007e0808923000e2080cc080cd3d003e18831008028f700253883a2080194501b3e4801e63b0e8000625d4e4000608023a702bf50801a0fc97c00900819b6b001864806095a4340022044328008c081b27b000160800609013c0004080037766fdd4804a08020270052488048097a68004e08000490da12cc036,
  0x800af300312080601b786000804471a0001e0804b0d0004dc801c080792b00111c800e0812e690012b0801008000f10cee50808408002656343088020144398021009171802880804f19005bb8804826e888001c08006b9126c90802a2486c40078019c2c0002472d38001c08047710139b0802a0805227000ccc8038073384003405f0940050080486b004c6480120842f0b00028080400800c11002400800608003770878ac801e08002bd01fe78802c3076a0004608961bb00005480063586f800a80800c7754ded8804a071ce40094306bdc02a2080135d009188813c0800017080017f16f801026008012230031c080400832f59000540809ecb89dc005a4e22d000be0be9740030030dd4002c085ab75000254804c0abc6c0024080017b0154a4804e08001e7026b20805008000251a7580806a037a94001e09639db00003080680c2d2000760802b6f00972c8086,
  0x4fdd2c00360811237000d9080ba08000350945ec80240801ae300334480360806467004c78802a08014a100283c803c11edec00840825d3f000764802a4bc6a0003c01ab8800cc080125f004270802a080258d00085c804e565a6000282a117000020800d4f002e54803007def400240800617383fe480040a38fc002465e9a400300804a0f00cb7c801a08002dd044780801806e3f000be327b1c01861c9668004808006cd0456a8819408079910010f0802e0847f6900006c801408160970000a4801008009f5924a8c803e56717000120800137017764802a0c3ae8010208026f500772480940473dc0056080007f08002f5073ee10010080000d4ce780801ec7be4c004a0620f000306f1ff0008a0802ccf0005b484720809d31005748803e08c6c11000014801c13b5ac003c0805cc9007dc4813a0735b8015472cab002900802ba9029fb080180927400010,
  0x825fbd000154803c08025010270ec809606aa68005812151800784fe198002c6adb700010080001d0800043223111002a0802eb1000b7c8050a6f41400480eb78c002a0802f0501fe8880040800ec30269708002057814002a0e5f58000c0800d8b001d20802e07263c0020102e74002e07a44800180802c69005e9880082cbac800be21df2c009e1267d00028080044f01d5e0800c0804f090035e8806632af54001a080026908002ab00fae9000a1b339c003c2e151400202e95dc00400fc4d400324cb4e800360802abb000664809c080055d00897480060ccad800303e3878002219eec4005c1df224002408032ed0015a48012027fe0003c0801fbb000bd881c60808c170002dc816e08006c53c0c0082f4080021d08002a500b3290038037708003c08006791256b0801eb66444000a180000da47ae0804408089fb0028e8801e,
  0x8010730295ec8042080690100025880140801b23062980800c0800517018458801e0802f0b004e1480480806be10017a48004080041b11526c81380800c9d006aa4806208097490025a080700800b030034808072080357b020214802c1e2f5400060a5ba8003c0801583001340804c189a98008c08001ebbe0870814e080238f007c4480140800cfb02bc6c8168af6e4405aa0801253097398800e080699701501c806607abc0000c07deb800100942a80024080006d08003730f87c1000e02a194001e44d0980048080029523ebc8800a080015b1e62ac804808001a308002c50088d5008a080035b0100e0803e03076c00d08fd0cc002a08029ab012e1080320800c73001e448088080640100240c80200f5e240160080097101ff44801a085791900006880044122000012b33f9400020801f4912f8d8802e0845d2d000264858e0800251006ae0805a081467b0000b482760800025080010764dac100080800c9d7fc750809608051a100047c800c,
  0x8516470000b8812a08010f3096bf4813a12cee0016c5decb80488ab84880016088813b0000b4801e08000b302ba70801408505a30003988094046080017408054f701240880020efa8c003c059624004e01fb800004080187f002778800608001eb01728c8002403b28000c08006c50b7cd0807875cca0000a0bbd4c0038130fc400048aad940054080c46f00165c801e3d1b5000960805b25002c048038081edd50007cc804e07511800e208002cf063bf4801e0802897008a78800208008ef2db5f48018080017f0e2e4c80d26777a0001e031d740036858c2801c611972401820807af9002d68840c1445d00014080215f001be8809a0a81d4000208010791aea50800a02b76400542cfdcc005608000592195a88018080abb90003b8805a1a06d4002408002390a648c8028080364d003354800e0920103000010806a08007c32421248018,
  0x10b36c002008009770090ec80040e58fc007208002ef05f5e0803e0c3424002a080a5d300dc30800c084a4e5000088802e2a1c8c003e08936790000208024051ef80006105b9c011e0ea51000fc65d5e800c8080b8d500074881b608001fd00b5f4805a0bc22800a20800d8704159480e408000c70134d481a82bb2c4004a08b248d0000988072d064bc00420f845000700801dc50b3790811c081f6570000e880040e3eb0002408c77800560d2b540046080142f09849081620801541004adc804a0803143003c988004607b90008c08112a5003c5882382800005440088c3d801aad80044217a30000608002e3080038b0186c50028080ea2f006ef480aa080082900b26080160811339000b7c8066080f409002da8804222a82c001a0808e630003b08036a9eefc004c019b3c000e89c990002405a2180006097f33f000014801e08015f7159500800c,
  0x2c56ac0060080009712db1c80480800e4b043084800a0221d000320586b4001027c4d400480800d7900a26c809802293c00100b4dbc001a2300f80036080179b0164bc80160804e3700654082e4080035900935880523a4784003804414400040803dbb000f54800234aa8800220800da300582c804838502c006c08065e30046bc8002080007f6db48880a803c45804e606a3fc0192080543b000458803a0807e61001494801e085ab3900013880b00804e95030e78808e08048cd02eb6c802c5ff78c004202aee000640807fb50008e880180800bcb3e341880fe0801381008f9c800a0800c5f981438802a08038b700e484801233c5a000967ee22c000e1e09e800120809581001324800a08002a1006ea0805008017e1001540804e080089f00755c8010080dfb700186c806e08034e1015268815408001cd071280822403ee28006a4295c402e80273540024,
  0x2bda1400540800083115a84801219ece0000a0800581051aa4803c05a21c002006042400104e3204009651ab480020c340d8002a08006cd03421c80060800db706c898802201abd40014080384100088c802a0818101000128800a081be110002c4809e10395800640956af900003081400844de900017080b2083784f00012c802a6f7d58008c036040000a0806c83000804809c08010af043a04802414147400440a23d4027608552802689b731800240213600072080146f01f35c803208000bf0800557023ea900220818a310003b4800808001bb0bbae48054080f079000914803a01e1c8002436e46001fa0ce4f40010081330f002274803606e760003008041090282c0803e7a6c9c001808004e1005044800471df840104087d7b900002c8084221e84000a0845880242080934300d84483be069438004460e7200006,
  0x800b9906ed10804204336c00ea9287c8009c032a40004c080019103595880300800ae595194880c22248e4024c08002590149ec805a0801f7b01484884daaf18f40010642f3c002a08000a70447f0800c37bac800d241970c00484ba1ac00360807fed000558802c08003d7033140801e080b24900ae8c806a17739000141cf02800340806e9f011ee0803c95ebd8000e785044007e0f659000540808da700b37880040800cc700a7a08036080c5c300045c801e08006bb5096b88012c5bdf40012020130000c080025113d238802c0800edb06200080962b86f400c6096ff8008408015cd04e640801806d210002a02092c00a80c7d24043808091bb0061cc854c171304000a0ced9000300d1c700060080025f005fd08054080111524acf8800c2c6a90001a0e4214003c080160701214c80220800067060480804a,
  0x221628001e080bedb00018c801e080319f00060080a40801c990032f880ac08028c10352e0863c08002a5049098805002b228001208009430088b480168d592800320804a39000b5480de231cb8001e07280c001608000c70aa610802c0800dd3006118801608a8daf00003c806603b8e000264c4bcc002a08052c701c180804c08ea2ad000018801a09fcdc001008008bd27ca2c8018080366b01443c801a0842ec9000050801808001f7011c00806008016bd0053c08084030448007e02c644000a080070911d678806e03a2a400a2582e38013608467950001a48192b17ba8029a0ea21c048c084e340066080042d0cc2a0804201d4fc003e08003a108005d10096e1001e08001c104505c801208039a70005008040080085d002b80805a55b63c0006080018d0378c080080800f1700b51080400803b5f016d10801a08011d731912c802e080001708000832c92e1000e85388c002a0806a3d01e3708030,
  0x2c0124002c05b66401186908f4002c09829401360801b730791b8801a031d3c004601f36800b620b64c0004079aac02a80bfb36300000480b80c689401be0f4ca8001e031e1c001c08000e3080015d16b6b5004451d204000446eb1c004a080068300766080240803821001d18801008000fb0163c8803208067e50042f48030080028708002d7009aad000c0800617006644810e0800e5704984080ea080006d0236e4810cdbab84001e9904680030850278005a5d816c00c008000bf0bea04801214a1e0001208002230a7d8480140800fd102cfa4801626ef080014064640039a97cc5c0122d13ee800d80b5d4800de08001cf02240c804e08137350004408016cf8dfc00660978363000018804208006552ba7e4804aa4a950001c920fb8001e08003fd643a34805acff0a80032080294700107c80ea3c71f0016c,
  0x8001cd01d448800c0801253266610803808053db02ba80839c0800943003e3880102a7ba8000e08274f90005e480a608005cb0072c0800c080b435000348802008004b1003148808408004250116e081480882ccd0000908020078b500030d4e510001c02e518000c9fdce000c6080062f0defe4805a1564e00026033d6400d2080061f012d7080101d51d0020408017d50009d8802a432d5c006c0800e17001284800202d92800482c47d800460800511007fa4802c1ad17c00160805383003f48826408137b90006308348750ba0009e191284006c9055b4002808012b309990c80ec080011900fc1480240811eab0044fc804605cdf0003c091cf8002c0801003004b8080c610280c004808007ed014d4c800a01c9500038080006733d420800c08002e303e9a880b209267f700003c8072080115f004c80800808514670000d0808408005d500bee8809a08000530356f48060,
  0x153bd0001824e4c0006008b800000e137a1c003004225c001c0800a136879e4807a3b4598006408052eb00393080a808000a308001cd019d4101588c47d0062a0808d9b01230480223ebc98004a1e88dc003408004815a6b1c808a08005e70029e8803e08002efc20ccc8036080011903aa00809c0eacb8006cb136b0000605dbfc00100807321001644800810634c0010080036d021edc80188c4b7c002013354400520800647aa178080060829341000204807a0808db5002a80808a08002a508006a300af55001e2d067000286f2460001801eab000060805563017db4802408027af00095481140890e690000b4807a0803b03047840803ac72144006e080214f1125b08034107d48042e048a6400fa0809793004098801e0820ba500006c800808008210a26ac8028080380b04de2c8014082ca89000064808a08000890261e08070080001f137b808026080071302747c8016,
  0xdb076801a60802afb00a1e48046d06e00008c753cc80060080cabb002d0882d43cc180000c0f9dc800929a6654001c032afc0002032c080004029700001ad7a44c00540a725400060800eed01b1e8803408574af000030817a08001eb00b3c48062133f48002805434800180964f9b000018804e0800773005ab480500800f0b57f47c800404cc7400bc0805701000994802e080f21d0002a0807a080078d0106e480120801d3f002e288142081eb150001a48084023304057e08010b1007cc0805a0804fbb0028fc80160800c8962cfa0802c08004cfa5b6d88012bc917c00783054a4006a08002ab0424e0804a0350cc004208036ad019858803c0f6410000a1343c400200800c5f009394800a0800d874d1318800819e92800720801d41000dc480420800095063ad0802208000f101e6e4800cc50d24004208000e30c0b70802c0800827004a988004,
  0x802195000c54811a03b6a000440813d1d002e4881120800bcb002bbc804201afd0000c1993f8001e080814300b61c80480802d890626dc801e080cd15001d7080306c5f700002080028122c06c800603542000a2080024b0373848054080033726317c803008003fd02d25c81140807d7700609480045290bc0024050a9c012e02314000be0800d8b22c7ac802a0854d09000150800c080035b0110888054085190d000030801a11249c0190080015106210c80140d7404000a03a6e00044a7efa8000a08027d103315c803c08044a100e0ac82049b6c64021e0807883000b68805a468fac00363bf6a80130056208025408026b30005e080a80843b0000a08005e740701c804e08118e50001e0801408078d3000848800a80bf740002d961200052088fec001408001b7274a54804201f4f0005ea7b02c0012080002508001c15fee310048080fef50015608024,
  0x800565007f0083780cd4300094262de80090080227f000f48800e080cedd00815c80160e9e80002a0f34a400060800cb3037fe0800601a6ac0018080264b00cc0c806e080c24d003ab8801e02af8c002e085409500003080a404a15800d808001eb103b888132c5056c001608168dd002b388048081461500382880c8027c08001ec26f6c0028098be9900000c8012080022d0138d8800c04c50000a80800d5570a4308150080161b0537908084080020908003010075a900481d641800e6271fe4002408175130000ec80a2239f6000ac0805cc30026888038080041b00eac880820802a83000d74807e08002775cf2f8801e0804c0d0303e4803610599001384851c0001e080089b0074048086080023b87b1b8823a08141af0010ac8024022a9c004e0803055001c60806408005653fbef8801a0805b67001c7c80120234800060080064d020ec080b405cc78018c08007d32cdc4082b6,
  0x80084100a47c806e080075110183080660800c9575251c80ea019810000a0c4794002a047a18005c0928647000010806c08011a10bbd7881f8085b4f9000068801e08033d300504480300801183010bec804c080fe4b0001ec800e08596b30001a880240800fd3001b10805a51551c00160801bc5139e3080480800ec31081e0801e0801c1902f1b480660801445023e08801817326800c80800c830023f8836a080253d017bd48066080006d02c568817a0701dc046a0328d0001c08023a70e38c8801e0813195000294801202e4b8005c0800dd30762a0803c080094946d5488072515fd400100800757005154802640f98800224e06fc0008080003517221c803a26eb9000900277b0003805254000668b9afc003003c614006a2c304000800800b5700d24080240270e8004217d9f4001e0816727000e6881aa05344401a808008ad05eee48068080b0b100299c8222,
  0x3d05f8003c031cc0001208296dd00044c80cc1a26ac006008000d3080014b176e0d000a4fe570005c08148ff00326880848fb27000940800683007ed8806211bb4c029e08002410b5c98804e0822477000804801e0803ebf0580508014080042504ab1880be08735cb00005480180810c33002fdc803008e339f00003c800e080238f038f208202080038f00686481c81f36bc003c08018eb0025ec80081fc43c003a080139f0197d08044038ae8008e0b241c00a20800043036978814c0802ba50013308090080191b0011f08018305740002a08014750232dc801e0b0e70031c08011d13f07c880180bef38003c0803e630126f0800808000530b9240809c0b56207000008800408000d32ec0808024080298300e568800208015c509c2fc802808000c7067d7c805c03cc5c00fa15d788002a0882e9b0000e480500dc22c0028080a1290003cc840e08008530339d88146080fc4300340c80189b4fdc0028,
  0x8013370513988012080508302a904804805f5c4001608001cf08003fb01684900365cea94005cce203400760800175058c68801e0800a6106d1f480b6209db0003a0c450c000c08017f302504480183aedec002c085738f00009480240805b1900029c8154080026509303c8042081fb6d000ac8803601a8bc008a080205f019f3884f40802da10005008030080ae230008e0800a9271a40084030e1c003208002e708006f7008b6101ec0800c2f038188814208055f302427c80360c0ee800020800a7f0f49fc801c08004a3003a14802a08002ef2201288020084c24900008880882aa9f800140bea900028080007f07f20080020800af122dbfc8030091bd400102b73c400e603eed0002e080188f01ded4808c2a7a74008408016331a1a64800a18bb200006ca0b6c001e08394670006488024080020911edd0833c09b8680218585988000c0800e0901c750800a1bffe40002,
  0x8009eb9ce1c4800a1f84c80008080013708002f503fc89000a5e7454000c01fb0c000e0807d45015170802a08007e1002ef4803608035dd001b1080281ecae0005a614cc4000629aae000a8080011b1dea1080ba08005b321a7ac83bc08004cd00349481d408150a70003bc805208012d1032f28801e08001613364a480900847b45000204802430fe1c002aa3092000020800abd02e124803c08148c30005448012023c0000ac083150d0002b88050038b88001208001b1080028d02196501b608016d90021e88054c1df5000e209d92c000c08f7501000054803e08002e30fd798803c0881cd9000100801008180670005a0805a0809c9700021c80ae0bebf00018080175d1c81e0802408211b10001f8800608001c101181481705fa89c01140e566c007c0808b13001a4c837a080150b045aa8804c080193304c440805608064db00033480700807e41001aac81820a06d0000a2118fc0042084bb030003d88008,
  0x6a7a000560805e27007a14800a0801b231dece08032a906e400040831c510002dc800808001f308003f100c90500a80807d0300fd94803409f72c0012429dc8002c2113f000b201b6fc003c301434015c0800c5f003b94830e0cb98003a050904000840800239ba8cb8802c90c2e0001c2120b800d2080065b01e894804207398000c0152700003208a052f00008c8048080a459006c4c808804122c00060803c1f0010b080f6080024163720c800e080013d10f858803a0800493031284802a08079cf0002a0800e0800fad01777c80180803d4303621480101ad504005608594cd00003880181629080024292c3000780669a001fc251388001a04c724072a0800755004c2080380801f39071ff0801e0c25c45000004807008006c500fa8c8032337f70001c08003a116f3088018080051700907880260c7b140036d69330000aa2fd440050,
  0x506fb800120c56dc00023e71a00016055a7c00c608051c1008a4880f207879c001e01d2a8003003441800460808405001464802a4aee480020098cf800040801e2b000cc0803e08001e708002e7013bdd001cbf567400c00581c4017010852c00c4081485d00287482b2080006508005fb047341003c0815dbd0003a88114080993b000d2080140801b9103b5888058091af7300001881f49eed200016080007108002570ac5e5004808032cf017c9480f2b84ec0003c2727b800b8079d28004a020b3c001208009f5003f20802872fab002000bbe7000065f09bc00180c6c4c0064080ade700773480b608016e100e4a08078080477d0014b081aa1458ac023e08085d300a620804208c334000c0e768400080968d40030ae30dc014a080016f0a7600805a6f931c001022812c001209dfb750000188008d51e9800ac,
  0x8009f5009288801a02d49c001c39ca2c003608022310efa90801e0800125019dc48002063b30004e0dd59c002a35204001540801aad003a6884520802abb09301c8004325ee4005a0805d5500079880080800dd5075818803a25e6e4007808001cd00f7bc80620800209008f80804c080bc6f00a00880d8d2bec801800804165003af8801a297584002a08000fb0ebf10802a20cad40012081e9df0001a8800622778c0024036e6c0036113968001e67f8dc0036080012501e970803408000c7052e488050080063d002ab880906bc7280004cc6ba0001a01f484000a0801ec700dd58805c583ea0001608360370000548006051a08009808078ad004498803008107db0001e88096035c0c00a2080bb4b000c08871202b6ec001e03fa98007a1739e4004608f0193000048804233b46c00865fab98002a08049b501f4bc802e,
  0x800e3500bd6080d4087968003008a3db900002880948fbef000140800c730b0f08804c01c590007831d880012c058308005414ce8000aa08120df00043481e608006110aa3e080300801f7b05ba008066080980900208480e40811593003314802a2f1b7800040800b2d007950805a4fbf6c005008010f3210a7c800443d6dc001208009a9c249308018080eaf5001f208012084b83f000054818c081e83b0001ec804207d2e000446c981800300800a930089f8802808007d305bd8880360801c450f7434800e0811501000b60802a08008dba6348482ce081bc370001b08086080682d000314811e01ffc8000c0800b23001950801e047cac004ea200d80002080015119616c800a08548db0001e0801e0493a4012608029ed0490388222791c4c01e80839a1f00007c803c6b6f54000608014b701eb80802408051f5011288802aa985ec001c08012c10fc24c802c0bfb640046,
  0x1a79401b406fb4c00660822fbb00007880fc089d415000030813e080008b080009d0ae6b50432081cfe50004508080080011b08c65080be13db140008049dcc0012a7df40002408000670445d8801c8bf5c000080800ce5010090809617e8dc002806462c001408f4685000014800c08038e1003a1c8006712c1800400f5b0800440809f77000820800c0808a0b001a08803c0800503021370804608114a70008f4806c0807835001be4809e0690b0011870890002160d4f04004ed8727800e408624c7000030805aa49c9405be080014b0147c080060804a5d004fd480246e490c00080b01c4000c0800fa14e113c8018080031d13b614803632411800064e2534007808040430003dc80060800fad01d920800c08159b3000268800603031c007008093dd00c51c800e0801ec10a5b00802408001992867988030081520500117880700801d8003e080f3d70008ec82ce,
  0x8026530024a4812a0800f25004c50807201ca94001208098cf0106f8802a080801d00036c8002082d5930000b080be080690d000774804408012af0034ac809c081a50f0000bc80ba3b0d20009a09431ef00000c807201df5802d053e6f8001407c7c0001c3e90b8000e581e6c0046080020b27eee0803008074e100060080440653d8006601e4b4003a02a55800200801a890b4058804eb7b90c001c0e2224032c0350d40186080eed500014080de367154008a08004cd0ed6708082c56a840096d34640000804b1f000226db984000808006c51160fc80ae790700005a0800dc9073aec81440c6e74000a08001d303c570800c0d090800f8080420704764880040800e2108466080480800bf5005970807e083e14000c083d375000054802008008690fa8bc802208f6e150000188066080b867009894803608003a10192c0805a080be750054848008,
  0x32014005409ba31300001c80122c3258007008008330113b880240303900036090abc00a490f14c0090085323d0000ec810e083cbd5000620831608000c7012fb48044080033b004b64806422275c003e080478300b8e8809408000110800059618001009808003d71747d080280800e5d22d8808008080175d02b25080040801a2d0f8ec880b4080018d08c100820c083da2f000248819c080549100bc70803e080014bad5dbc806a24f060000603bcdc000e0dee780034372d500032080052702989c8058080b213000414803e0323c000120e8afc00160c20100096080007f0c885c80783fe724044c0808fad00033480402560ec004408008bf007c1c806414d54c005a1f21080012af5384002617cff80004024fc000440800d0302f3c8801c2e7880004a08038cf000f1c800c08010c90028e4801c0802605007074807408001c90a8a4c80460800c2f01081882d2,
  0x8011a500170480601e3edc00e0081c06f0000bc8174093aef300001481240d42d402c4103e0c00262ada180010080229d0015d880243466b000840806d0f007a8880201faf98002e0894c750000b4801808058d30034148008080410b015f34801e0805a2f001cf0801e0803acd003ed480940bf004004408080db0057ec80828a09c0003e100003d31fbdc80dc0800aab01f3ec816808002510d90bc8152acb51801ec12df40049c08003d710588880200879669000178805a08f33c001608011c50438188008081f25b0012b8800a080033b1c29e48062035980005208289ff00066c802a0811d4d000798802c82bfd0003630cc140046085f5670001c8804808819190000a8803c08007d33b85f08006079dc400088f57e4000c080283f0047cc80040803c2900314480329bb7b0005e03077402c608010391de478800a0834dcb0000e4805c022fc4001e3d61c0001e,
  0x63472801b0084a4f50000488254048d70006008002d7080031302a47100c408003f11312f8801808397db0005888026034acc000a2b804800380803a8701b1a8801608026dd0885548050080e4af00463c801601b8d00032068444000c0801e250e1c7c802e12ce880020080096b021e6880a808001917997f880220803dc903a8e4840a08001010bf990803408001bb00b0b8802c0939153000010801c08001f7080024b029bc90006080d6550001d4802a026a48000217dc140058d6aa9c00861800011634bf881b4080060d002490800c0511980014080037302aef0804c09187800b46eb23001760800a7f001774808813efcc014c08098b90006f4804e08b2e9b000020800a02019c0042080050b0063788026080030503a4d480480802eeb001864807209b6a80016080b50f000654803c08003f500a8fc803c08000ef01c1c4800e08001b74f5fd0804c0453a800480800d2121db78800c06663000ea,
  0x55755c00e008019b1000cac808e0802291000d20819a08006a122bd0c82020801d99022d28801e0801ec7002874808a102af8005a0800d2d3d6494801408005c90050fc808e08000531691a081b20e8e4c0412413fe8000e0849efb00009480220802d1f002dd8801a45e54c0010080e2ab001eb4800e08009852fdfb8803c14f3f0000a080045d462e1c8054154bb4001e0896e630000a8802c08a50cb000080804e0801855002e5480041e7bcc0030083daa700006c802008012cd0052fc8010080015d55779c8048080611b008f6480267619c0000a021a5c00200a0b6400c421105c015e080138107b608802e08003cb024da480d2161ad8001a2b7b7c000439cbf4006e0802fdb05e5d0803008030fd07b410813201fdb401cc0842a4b0002dc80d2d9f830007a080f44500125c80640803b11006aa4800c08026cb026cc4808c0a91e4003c040ba400e4080b3c50023148046,
  0x40239000de418d7c008614f9c8009408086390009c0801a080681700397c80488783cc0078080030105279c80221ed2d80060080008b08004e1028de9006802c248000a3dfa64006e081c6870006e88036080266901e454800a19a77800f2080099b00268481620800e4b06136080b408044fb0026a881200800e1700ffe882c4057530010e0800fef00503c82e804a57c00107acf4c000c093d38f00000c8048080035901d8d4802c08006d90c8704801608000c50800223025b49001e1b5ae4001405c7ec006413c11c001208025f90126488024083ae4d000060802403cac80012098068f00000c80364ef28800065a9edc007a080694700da48802850a8e80072080094931a6ac801e1000043203748806e04527400c40d1b8c0002080074f001f70801608053ff0009fc801e0801b4104c548808c0805cd7010ed080100801b47001590808a09768c003c245d0c0024,
  0x20a8c002e208165e500017c80360800c95009e50802208001077478ac8002bed098000408001cf0327c0802451d7b8006c10eea000422aeba4001a080006508005810246f9000c0eec3000940217c80096080006d05df0c84e60800151316110817a087e15100006c803c03aeb40002180000b447040801e080178d01c4a4801874249c0004080128f011784802608003cb0b248080180fe170003a0800f59016dac803008005f30187a480800809e2300a63c800433261c006208022b7000cd0801e080064d00d4e4803a421e00005004d360001008002e70840c080aa0800d0f0391648072b7b578007c02d330006e392d7c055c0800017b632ec815c97edbc01500aa7fc000608077a701276880240b51d00008080a1c3000f40801e0c8b1c00f608013ff35b5f88006080747b016bd48078080035f00687480280802363000744801404a3bc002a0d7ab00010,
  0x3e3eb0004e08052eb021504803647d5b8002a08001d30114e48012085a10002a0897445000054801e08013f30034e0801294f95c000c1100040072080080500360080c008006a1006180800c08000470800125141d99009c11d03000660801c5501d48480122d444000240808fb70013c88018080086974593880202c9098001e25a0bc00300834c9900005c8010080059f0051b48006080004f08000f103e1c1006c02e96802a8050cd800165acef400a807b2c400d40800acf01366480b40801b41000adc805e08002810bf0d0805a080acab0002dc8024617b8c0084074e74000808009f7005c6c805a01dfd8006c0825763000f1081264a8b0401fc0808fb9004164800c36e40c005c08000ef08009a9010305002e0815bd10003c0803208004497d6a2c805e4d92e000440803c29003668800c080016f011380806408014bd00b53880320820b910002fc8010080195b16aae4801808011630b51348062,
  0x81762d0029d88100020ef8010a04694c00760800dc738ac7880a20832dcd0001a480180800f2900153c80a433c4f4001802aab4001008007c30586a480240aec6c00560814009000118804608003e5063f9c805408008db01038c80ce38d128017209836400180870a6300018c803272c460042001dba0008408013070cd198801660acbc000e20921000103605d0002c080124700cc6880641abb90004808004cd022b00800c08029470146e880a808018770f3c788110080144d01f588807808055fd02c0488114096fe0000a04dacc00543baec4001457f7b400820801ba700ed4880240800083074910800c0812eed00016880b42f463001700803b9b000d9080480800065025e40800ad58cac003e0857a510001108052080013d1157ac80240800257576d2c802a0990300042a4d21c002a01bcd8003e03c7fc0024080d43b000dc48052,
  0x31bf0000c5f7f780020b3f4f8001e08200c30001ac803c23bfc400420c292000820800e3b01197c81940800cfb06988c80540800e57152324803601b1a0004203e2b400ca68f9e800d203cf3c0432080060d0039c082e40804ed7002c98803a1d850c001a0802a2506c13080242ff99800400801a89098f288060080ce650011e880084496a80058080022d04f2188002ae085c002e08025810d3a5880600804a89000498801408000b3053cc0802408010f100192880580838d770002e88014032b60004613d40c009008000b3080010d029fad001e08010c147a46880480802965028b4880800582e80340080204700c6a8802c080032b0c9550801e0800be900281c8018026c74004e0e544804260312ac003a08001854caa1880180542e8000e070784002863a41c000608d5e410000608024080002f18b2f8803c0a032000300805527013140808c,
  0x811b6f0030f080d8080094dd2b6a0807208009550195e4836e0803d3300dca0809a04be7c009c04a13c0002089548300007080340801e89001278800611a33c004a0802441015f088120036b380006033a24001805275c001607b000000608029c30215ac802644f0d800840800493cb2820825208098f500054480ea080fe9b003068802a08b6bfd000014800a0c954000360800209a89894808a0807e9d009b40801408c73510000688150068638000c0c85a0000a0800287005ab4801e0a6ef0001408006f70436488004080043f355aa080240801a3f00c0a8800208006fd13eb6c80be080167501828883543b847000140826add0006388028084ea2d0001c8824c08b6e0022e365a24001808169cf0000cc81020cc210001a080004f117cd4804605b4d0002a080094302a8dc808c194614002a0808d41008d50804808002dd08e0408060080001d080002f34a3010018134e900010,
  0x8001d301860480243738c400b80805461000dbc80260800edb00abe0806c0808641000518808e961fa4016808b76bb00003c812c080074f00783c8080057e8400360ff508015c08027d1001ea0838e0800059080007198f18500ae42a908004a08010e700304480060806dcf0009c8803a08057890008c480423f1b90005a0812eb1000414801808002dd15f09c802001b85c005e0802a9700bc1080b00800b4700305080e409476801026a679c00120801999001ba080540800f4f0038c8806a080169f1c7d24806010797c001e0802f4d002b38803226db2c00229dd880005c08208210002f880580f0b5800020802e1f004bdc809408025b100228c80ec0806d93002d7480900805a1f0004b481b008003734710bc80ac051b7c01ac0800fa700391c80220800cf717fb2080ea08006d900b73c800e080480b014950805808002cf0e2e0080080800a1f00b5f080160802eeb04554c802a08423b90003308002080683f00133480ee,
  0x80cbc3007674805008007610057ac804003882c0038081033900011c801c0816a1b00147c805008003710810ac800602a9500016080003dbbdeec80201f3ea4006a02d510001e080003b282e6481ec0803b9b014c948062080090507a43880780801421005cd881d80800c0b18b5c8811619ec44005a0acdd80018080ad3f0006e880060bafea90000048052080003d080024b05f2f900f2080017b0d1564808e0803b5f0003d8806e08133c300021480a6654a5001d40801567021d988126c8b5fc001e0800d010287408020144580002408160c9000ed8800c0801a2102c86080240812619001d98802a08037df04333c801608000e30266b8806e318ab4001226a3b80004080005907cd708012080072715602481920800f310a6098830c78bfd000cc0800949002d48809608002a103e6c4804a01e41800f0080033702153880280800a3903ab1880384e7a38000c080329f009560807c080aa4700d2d88038476878002a,
  0x2193e0003a0aba5d300000c8014021424001008028d90b5254803c08005bf09605480920801f7b008eb8803aa47f9c001e01b318001e08008bd10965c803cc4596c00120800dcd0168008030081ffcf0004e0805029c300006608682d3000104806c1e435401da0801fb5078778804c080082127e3d083a808011ef00d7408042080fc9b0003848018444bf4006e0800a39424df080360814e1300013c80d60800acf13b018834e080016700f2ac800c01971c0012080a4b900ccc080147711d8003c080358100d1e0804836d2b0002a080a9b100926c8028080015124ba0c8078083cbed0002048084b1144c00260ee708000c08020b90017f0807c079b48009808002ab0126388228866c68031808000c5080017502a579002e08038ff0317f48050b7b02400340f1b3c00a8031ca40050080144d01609482560ae8b8000e08008e9157e04801c3ffb4c00e4aa4ffc0024,
  0xa1df8000c08000290e03808048c7ea30002808002771f33e0806602ddec00500800dcd0031fc8018063ab4002208005d5004bc0810a0801025003d3c81f6080070902f94084400800a61010dc0803c026c98000a099d4f500000c801e0800fd9009c78800eba7d0c00580800c8300ee5c80c808b65790000148076080063d9ea81080564d13940036060178012608128bf00012480ac0804dc9000864807e0819939000528809e0eeef4002e080096b264ba080125f115c000c080727f0046d480120fe280001e287ba4000208052eb000ac0802808003a9027a50802621ec44000a0885a47000090821808004a90dc72083f60804bf701e10c807008016eb005a54821808119ed000104808e08063b30037f8802008003f11115a880040f27000038080016f009cd0800408db42b000018808608009eb003cd4804c08044db028b84803825522c005e080f931000d68803c080004705b140804208005090964a4806e,
  0x1fd5e00026080049324cd04808a080007105c000801061ff20002c4ebe28007e35b4bc0090544a6c00181b6ed40066040eb003a0080007f1ce7508008080532300262080220800257080078b009a2d0012080348b00a4b8804246e87c005a0811f39000180800c5e3f08004a0812f490010dc804c08013d5018dbc80e608028bd0005f0803408006bb016338805606247c0034762a14002026b57c003408036b9002004802c0c3034004608011153d9d8881d64757b4009a08575930001988006080335b05a54c800208074b9019c58810eb173940018080ef930003648004080195100b9ac80380a082c00be04cf08034e0800eb705eb3c81980802dd309ef6480600fdd64001a19d72800f0080036d03b2b88052080768b018864806e083da7d0002688012080fccd0001cc80ae081c8fd000c28801e47c88400400280ec00660456f0002c0801ad51375a88090,
  0x8000bf342d40800626087c000a0808d9100186080444c00d8002e16f074005008004cf03da448330080dfb7002e7c80ea080d933000148800a1676940012080083f13a8b080120807e6b012c3c80140800e5d002a94805e3f0978009e7227740340262cec008c080051719ddd48054080018dc97454802e075ff0003808046790019a0813808000fb00fdd0802e14ee2400320817e43000d108010080da590001b080060844a4002c1e153400420800e71039788805e08002390271d4802408000e50800137051edd000c08027530007a4801e1a97f000300800b154ce6908020117e50001c08008c326f68880780804561002c8880b4080028d08002a500b5e101ce0802a6d0c7bcc80c605f4d80044486af000100801639031530803206b35c00ae08139bd000530804008002650fd710803008007c95d5250802c08016250044f881ae40937402f60802135004fd0801024723000900675300078,
  0x80164f008d8080369c001c002a16cf40001e080092f0026cc8046081b37f0012d880c814130801b6088b82900001c80ee084120004404afa8001008621190000a8803801ed4800b8083fc670004f880080810817000808802a06802c000a08022b70061e0801808017ff006c30806e0807fcd0002148052080007f080008b0608110012738fb4001869c03c004e08004e107f0808066d1724c0066080063da3d44880ce08144ad0000dc801e080fd0d001450809a080102157a344800808301a900083c81020c4c480022080592100c57c81e8023a3401420802b27004cb0803817c8c0000a66ec34002c0d8b14000408008f50049bc80140804f2d00752c80848cd214003c0802fa5033374801808148d5000a4c806c0c7e7c03d6080001f080041b2c74b10030080017fd9ec30801a08017770440a4806408064670004148090080067f00921c80326aac3000280821be10006c0806003090001a0,
  0x21d760000a0800e092384648056080188f0598a080220801b730032ac807879aa24004407790c001296058000100800c2f390720805403d5a800200899ef900002882200bbbd8002417c1900738080043f022f80800ebc515c002a18f0d0004008005cf082e3080060801981001a64801a08004eb446650806c0800fa300fe48800410e99000da08025cd0de3dc800c01c9ac00580801885004e84801402c614003a080253d0011b8802c08046d5004900801e080020ba9e7ac8048086f3850000bc80183763f400523a4b20001415060800129c7bbc000a038100006633822c0002080098f00847080660bd02c0082029520000e0800a7b009adc802402d854008a08006fb0034d8804e0800a1f560554803008046810061b4807c0c963c000808278510001cc807603613803f807cbb800c408003730ead808054760e78002c,
  0x2e7c80012080348b000b2c802a08008ef01295080160807ebb001164808a0800ed10132f080b6080015102059c800408d6fc00360802bf3001110801a0801a89000e6c806003914c012608030b900625080d850ba800082080127d018c248270130cec002a080021d006c48800208016ed15debc801c0806193011274805008001bb08389c803a0bb518033621627c00c8080092b0341fc80dc0c1d040126080b28b000198803009a350d00001880780402d800800806ca9014de8800403726000080959f000c0080074f08008e90020910078080071302cae0801e2fdc74001e080015b00a868803601f86400180803b21002d44805801c5fc00020901880070417f48033208018710018ac826a1039c00094080114501483880380800edb0030f8800608012af004a7480480804d81014c9c810208001c1013948805808002510800481008389000608003476544a48062043808005208010870d9dac8062,
  0x80001d08000250cdbc10030082d56b00006080bc8fa458001c08000e951069080240808cc50003d880ba02f814003e82cd480034c95cd00104080b21500021880ae2aaad40004023ea4006202e220003408000f102be48822e08a0adb0000b4802c24d564001e080040f0132e8801008012c113de68800c08000ad05b23080aa02d22c008a030e0801c2080098f00a92482b6080018d461ef880180803b2d00934880600826c93000558805608000bf37cb34809408000c525cd64805608008dd00bf78804205385400160805689001de8812e084e0d30000c481ae0810e8b00072080080a0bb6b000010800608024d900211c800a0810c4b000b108020d147f000043b69e80036080a223009f6c8020a8d25c004e08001854298e080a21d153c01e40ae444013a0800f7f04e8208022682c44004208010f12dd5d8809689c7fc014a08a0d77000018803205309c000608006bb0135088030,
  0x9e5378000a4a4114000e08004bd331718800a08139670009fc802408002c501608c80600c6aec0024080d43300099c809805be7400580802195000834801823007c009008000bf080010f2a396d0014624b9c023401d80c00ca0863b8d000030801a08040db0017848022084b9e90000d88006062994006e0800e35010a9081d80802cef00864083360a1b14d00000c811c080019107310c80fa080008305cf88808c54d63000488df400001608644b10000fc803e53ee38000467a0d0005401ae38003208007e1011a7c80a808000973da9b480c001d89c00a80801ec118dd14808e0803cf10015d8801e0830b3f00006c802a51b388002401ee10003609847a700000c8018044e8c004a50dd00007008004bdb90a60801408002bd071e1880240253f006ba081b0dd000494801c52f6d400720801169002fa0807217e9d4002c080489b000d64803cd70a5c0016,
  0x8013450b98f880060800de5046254801a080ad0500c7d8803a08001cf062094805a025b300018080013d0800257040e610020620da0001e2a66940012021f400052080187100285c80ba0800ac10d93c8805c080883d0009d0816e080184302180c80041dc9ac01be026e10028e080ee4900013c801e08007090047f8807e04cbf4004c080027734170c8024080d4ab0004ec801e0800f5b05c3a0801208041bf0072cc804a0800d01003898802e02ff7c0156028e60009008078d900084080300801b250034e0808a08002e73e38d4810e0817abf0000f0800c080e9510002b8807e0855c3d000084802a080059f080069d003d690032080107b00b14480ee0803341007cc8805601d6240036050f30002215b49c002a0920e65000018801a080017b99cc44800a080048b15dbf0805008032b3003e3080ca08033f10423b4806e08011c5002c808168be3cd000de9bd3c401da080c2ff000ac08318083bd000580591600014,
  0x811f750003d0806cc28af8005408762170000b0808a0844ce90000348024080bb40018080169709bbac808401c384000a3f1098003c309c9001020800737034fa4801205e998006e60f3ec003a080015b01d0e8806e1eb35c05ec34f64401800800d8d38154c80720800be10073e08014169508001c0811cf90003c0800810001d39b0350801002f7f0003601a5bc00b00801f750014a48022036f00000c080007108001e7073cf9007a08061390011ec804e080067900c3c88018080ecf500032880069dfef4015408007b500972c80440805411001844800a922578002008074fb0004d880720804d2f00087481f808009ef0a213c8174080ecdd0033f4813e0800d3f00232083180803bad00109081bc0237380010052d28004808002330084488030270a38002a0801145001e9c804e021138006c109f20005408156470000a8801e1171d4002a329dd80018,
  0x80224f00576080060804d0f00087c804a02cf00008408017410bd8a880780baba8000c834ef00034080089b01c03880e48eb9c0000c080c51d000b588042080026b014244801408009fd2904dc802808031ed020cc4802a29a3a800660801a51001b9c80ba080103d1ed27880d2311ab40158185a9405e030b33400660b57e80002080049369ee9c802a20ab60002e0bd024003201c2a0003c08000495c7bc88078080003508000a7101a090028472728001232682c000e082411b0002d88030092fe1b00002880f408007570214208032084530500005c80280800a1f011d9c80080763b4004e0800bb7016580804608009e3058c14815c19bf3c0096080005302d5d080023bf81c062201ee880008080059f015238800c0b3920001208262510001348088089c51700009c80682458f40052080072706862880840800c8902d9908006148f44003c0800e7d003a2c800e,
  0x821dbb00026c801c04298400ec080133700442480a808001e7080038f02c2e50102080074b004240802208490bd0000e4820c152cfc00063acb2800300843b190000f88010063888000e100022d0ec254800a0800175017418803c0803e090056d0805a100006b22353c80c8d82c5c01845ed63400c00808cad01311c81508552c40246db5808004a0ed734000a0704d0003c0803277000d6880960b1204001e18fb7000320810c3d00088c803c08003cb005aac801804ec2c001e04b598004c0804799002c7080320809e6f000464802408006491e8d2c8012080161b00218080d82243300190378ff000060800ce512ad7c810e0824db7000078812e23163400480bca64004e856300035a323bc400de080004f033170802e08008dd0185ac804a2252600082080062f237d2c8008026bc4001808095890028cc8018081ef17000acc80340803275000b048012,
  0x23f3401ce0800425164a18811a080010708001cd02811d00024fcb10009a85650c001419bc940022081bce3000270802a088781500006c80740809eb300588480300800ab501cd448028080091d0cf3fc803208045490014c080dc0800b8d88237880c20afea4009c71380c020a0a4c6801cc082358b0001e080780801aa7000e1080ae08015cd00ee2c80c80800191012b44807e080009d151d78800a08000fb080020b05283d001e85a4a80030c6b478003e080011908003fb03f03500120804a5701d5b880604af9f8004c019e60017408005570646f880c00800c410aed98802c08004094f4620804008085f9000c6080200800c5f2a10a0807c211d88000e0c3ff4000602998000600800c61010940802408004bd3aed7880760c7a6403d4cedddc00e8080050b61452c803c083792b0001a4806e53df40005404b428002e0802327001d4c800218c75800060d1dc4005e8082900026,
  0x804b6d0137648108626b7400f02f9cdc0110082ad9f0008b48006197da000125a1f1c000a118ae80060649c080008a4b228000608025ab00335c807e0ce6f0000407aad800b4080099b0f6ba0806608045f7002724801e039af80062080023b099e9c803608009a90253d8804e034184002a01b2c806283e272800488c11f8004a05efdc0006080010708001a3094ef900960a60cc005207c188017c5a7070003c0f9b38000c080b1f50009a0801e080abc1001f3c800a4ca610007436deb80016114e7c0012080065b010338802c5b4fc0002e5195640030080004908000ad03a08d002a0808b13001770802a04c68c000808004090cf4048034085b1470001d4809c0817ad300009c809238c018042a08001af091f1480020cba10001c080263b023e388054b46c30003013011000b4087c7d70000488042,
  0x8002650074608006bce4a40028080017508001990114550002080004908000c119ee81001c1231f8000808b666300003880480820bc10000c88028080030500a0c8801e080144d06480c8002085eed7000098808e080177b080544805408033b9053fc4800c08199a50002948108080003d0b3ba480180806d0f000eac809c23556c0128075cc4026208006d957b7f0817c070558009a08067bd008b14801208004cf0083a080480800871009f308068081523300010080544240880010080069d003078802a084a62f00003c8212080062f0d7b408234019da80004cebb30006ebf684c000c08014d503d5a48022d90fc8001408000971999908006083d90d00026c8018080004908000bf6c6d8500220800af309843080a203537c01080823ffb000354813208004a90624a8810442d1f002da1bed24000e4a9da00004080a87d0002e88038076b08001cc3e8b00026310ed4000c08dab4006a08017c9025bd8801e,
  0x82093f0004f88588095d78000e083254000a30b95800020800329252074803c0800bfb38642c800c4b77840016083d62500004880300805705002fb8807a046de4001c0800757011e74806e080006b028fc080100800185080051b0095a10050033380001e08006fbc5050c802e08001012535d880241eee20009e415664002e10801800080851d750002c88006080022316750c8010094387f00000c80926a515800de5217c4017e08000ad928350816207421406c808f66c003a09f4c8000808003c7028f2880766c471c001a080ab19000ae880180fcab8002208003ad006bc4801a082513f0006108006266a8c001068829c00360829cab000b8880185c50c8000c16dcd0001405acf8000a25f29c003c08004d500c864801808273b900042c80240812e050001a48084080016f01026c804e469920001e0800989042dec808008108eb00169c8042,
  0x8018b906d6c88276080035908003ad010d4d00080801c330155d48004164a84002a0850dcd000090800e03dbf40024083017f00005c80d830505c025245b5580130083ba490006488002080007f080062b04c0cd00460d7898005408001fd063c00803c0801591006048805a0a022400260a797f7000008804c0800fa306ad7080140368d800880800f4f30ad88802603043c00660801b2300c6a0800603af34002808000a308000df6d02550084d44384031e0800017080008b14a001034a0bcca400be08005d103d230822e7d8c8c007208c7a0f000030804a08087850003ec80060bec100042080128f01160c800c022294002e0801933001c38800c080010108004bd022b0100120262d4003201ad9800240801807000fd0801c08037750006a88008acc67800300812d0d00053880541071200048096e300078085dc970000e080229d63bc007e080028700a7a0804402e198004e09d7ceb000014812a,
  0x804e190092a8804001fb180012081f7690004ec800cc6eb7400620801ab907a1e88666080063d1025ec820e04b090005448cd980050080d10300150880369b803c005208008cb2454a880069c88bc000c080059f00801c802a0d3320008602261c004005ee6c0032080142f000f708010080244d0d3e30800e0803e1100659c802a080279d0e9920808808005bf14e650801208034910005948002080f20f000ed88028080015b03bad8801408000e5080022d010f910078080035b0b0180809a08854d100005483aa179c48001c08006ad049d40801810b8d0000e2cf0b40106028488003e024ea4014208002f900ec8880143aa74000220801f7b016434801e08ae40001a1b2f3c010008000e508002d70b601d000e0802011001d50806061a3f0001608020c5094c748060d435d4003e0e5cb800660801a7d0e37ac800a0801bd7029ef8805a355dc4021e0822f070003588268,
  0x210b70002a086ccd100003c803003ebec000e0800e4b00a840801e042974000608000c70173d880100804789000738806206cf1c0082080169708e0b082d808436910000a080a20818b9f00101c81560841a6d0002b080100345300032080015d08001c9015c5d0018083884001c1f2a8c001e028d58001a081ea3900061480640ec2bc030637c8c000263133b400400807d9f00908480740802615009d9480040792e400442a1d84000c0844c2900011c805e080006d0b77f88074141640004016dc40000608088eb000b4c803823102c0058080018d012b94840a08001c908002e703b781011a0281b400a0082de3b000aec80060800119080017b01fe01000263a994001c0800b290c7704806801bc34007808018eb00158c8010062e440080080036d05108c80520800cf101af40800c3051a800480800107235308800e0199dc007c0881733000054803815365c001e,
  0x1f017000243de678009001ae980002076cdc00520804e2b0003008056046964007c080063d008b8c800c08001d301e864803c08318410007d4803c08188a5001cbc80060801fb50007088012404a9c001408127330001fc80a00816c03001b24802c080766f00386c815c08008ad010b1c81de080160701e270839808017b30025c0800c080078d9bb5b8800a0801f7507065c801228f2f0000c08a35b9000078801e080007fd71504802c08006a100c5d4802e0803805005e3880300933669000018803602f3f4001e08000470478e08024078b2800749bb49000dc841398021008002bd2227f88002080049303f1f4801e48434800120f716c004e08009ad15c3b8801808066290025d8803c080195b003130801c417078005c08033c10082c0805a08046790039f480180800fa700269c8142056bf800c0032ce802960800b150107b480f43f0384002a0809743001770800e08072550096ec8022,
  0x804b0b0099e4800e080038b02f7b8800c080079d00b630808a0cb654002e08005cf142e00801e08011ef01cfbc801ab7665000b40801b55182a68853a080a8a900b9548040089a0c00960801e0701be28800809459800340800137021e1080020896733000034801c3fadc40002081aeb500089080460f21e4001a0800529026930805208002a53e77d480121dd64800840800295170f4080c805191000de03874c01900800751013674800e08067c1002498802e080059f00275480c60813ecb0014108008080007108001b706e3c1000a0fb2d4001e08037df000a508026204a3c000a08164650015f0803c162d3805a60b328c00060800959b19540804a36e464007e08000ef08001390108b100ca0821c6d00020480420805e8b004068803202d91c00420802b6f001c908028021060009257821c00400801f1b001a64806008140db00012c809808000610271f4804208267790002388096080aca900031c8046,
  0x736d70005408b3ecd000018804208bca71000024801e080188502047880140802029075280806018f4c00048080006b080028716a831000a9b834400240807211016254802a034080001e0804d29008124800ca8eeec004808024d701a7cc801e08001a316cb60801206a32c00b42a497400120800b99007e9085b80804609000540833c08036cd0021d8800c080047f4a8d1080622d4cb4001008006b920db648072466e48000c2c16f0001808400f30000608014308228000608000890401ec805836192c003e6473c0004e042854005a080397d00f0b0803c08006fd065a8880300800f53521ae8800c0809b45001c00803c1286680028080b1050031c880380801127036a2880280800c31009cd880060802fdd00195c80141dee040028080c091007e248008080a5c5008e0480420ab02000420800f6711bb1c816c186e940020080a2b30003d4805e30076800e408004a900444081ce,
  0xf26dc005a080009733f0a8802047cbd8000c5ecdf000fa080092f0287c483c6082ff5700009085f4082b4e30000a8800c080c56f000b10801a080417b057134801e103f60008408000e502f49880060ecd94001008003d700e67c801a089b4800484876d800100cdc68000208002870274fc800a08001c9080051700a051001e080008b0be01480020bd9b00012082a7250000dc8004088811b00006c80c8a098dc00900808d850004cc802a0803a2b000a00803a0802c5700087c800c0800371734ed4800809505c003c06bd1c0018033de4001e67ac80001e0862bc70001ac802e06d9380042080059500845480560e78d800182bc3b800c608084f100f1dc81860806a870056308678080208904a300801e226a84002408005290164e4801e7daf400018057f100060029570004008a73ef000030800c0800295b83698800c0806fe30002a0802008032350729e08028,
  0x24a884005008005d547d854802a5c0f8001a40229e8001808043a9009ba880280c2958003008001373c80b88024b25bd000063aab8c001e0800bc30c44b88038ada098001608006fb67b7148024094771900000c806e0a42280042022f3c003a0805107000d508060063ff000ea6733bc003017fe4400480f0b1c009c69995400c2b9e5d0047a08020470045bc810e08001f70091c081ce08001c9009b8c8058083bb990004a480b61cf5e8012608030a9000664801c48a26c000603b50800540805897001290801e092a9f900000c8024080152b00750c802c727d54002a1318a0001008015490dae8080180800101599670801a0825dc90001048016080cd5b009210801e080006b084a74807808006cd002cf480200378f4002817f34c00321994900012080440b0056bc80340800dcd51b9ac801e02a6180006086d47b00003c8030,
  0x8002abce5dd88034bb51e0009c080207d038058802c02b0f00042b28a3c006608000ef08001b10f7e410022100c44002c08003f5003e748088080038f0fe874801e0278e80068667c5800e808020ff00421880e6080031300c54480be080062f004470802c84b33800064787a402b6080366d04512081be0801367001d74800446a7cc000e0801c2d00610080340807f3d000258801408010a304d8f08096aa404c000cda2f3400060807ef1001120805201b42c004e08ba82100006080140234f8016c0262e0008a90d134000e09ef300060d43a50002208006df4d148c80965d648000120822e7300045c8008116b240052083008f0007988078739548006e080d9a500121c83664bf5b0007008006ad0d3cb0840408104bd000238806c08002778f921080160abe04003039213c0012080006d044820803c115a28003808022db0338788022,
  0x4f00300054b02dd8005408005d100c040801e5bef5c001c080094d0205bc8080075f74002e01bbd001ca02a76c0034532854000e080321d078ad88004080260b01b6f0804e080002b08003970691a5005a25260000080801849162130803c083b68f000068835e0880d0b00003c803c08133f7002a6c804e08095b70032588024080006d080022d0245a1020408052db0029b8800802afc8000a081e5b100032480500f35bc004208003cb0091708040064890002a0a107c0014159d3400040800287024e7c800801c56400120801bbf0e0d58807287fde401dab2f1c0003608129470041cc800c08000a7080017501e5d5012a089f69d0000a881dc080017f336250832e02c64c000c103e5400ce2420200022333414001e0803d9d00ebe08062042034000c1b589c00040806c3100045c802a1b76c8003e04219c01c008000c73843fc801e08000171f67108014,
  0x112db00018025ae0001e0804fb7001dd4806a088c68f0000908042036054001208058ab02815880140889fbf000040801c46147800aa08002771073a480dc08000470a8e1c8014080093500a30c80820800301080041b017d9100cc653298001408002651c3b70800a435624000e3b7da000426bcb4c003c082f615000554841e08000e914380881ce08001150a3674800210cca800761cc3d400a292014800f208070c300038c80cc04e62c00840802e5b07411c80520800773212010803808016e1012ec08066080529700251c801617e4280008046c58001805e658002e080008318d7c480ea0801e0b031cc8801a0800df3012034805403fde40012080143b2eb098804c0804f7b01c2c0807459a00800ee080064701c5cc81aa0372780308089a16300008881c60b3694007220d04800300800955003c78801ea8c294002017630c00c0080016f1aed24801e,
  0x7aad4001008007ed03da04800e0800ffb002098800a0818af700105c805a0f0c60001808003b90baed08002267794001c288ce4002c0804c0f000634803a082d6250007f8802c0ebfd004fed12394000a21e7c004d608010fd011404801c22bf0c00060309f000240803be102b2788014082116d0003208028080007f01eff080121b02dc002a08112ed000bb88012080b99300051c801401f19c006a0805aa3009e8880080809467000638803a08004073adc3480320a66300028080001108007270db241002a0806809006aec801401b16c004c2a9abc0018080154103df74800c1de734001a0800059068fb0801e0826cc002808006830a10048098064274003a0800f29001680805418322800126f021c030e08000c10800347038bd9000a080153d0021cc80060801d9f0b38f8800808001cd01e808802e02c454001409c2ec0316080082106c798831e0800347060ce48056,
  0x804b1f0062f4800e08c6d8009a62ec44005a01a850000c3dd2f8003802f96800b201b5ac001401f6640004080353b01ffec800c080360507071c803608072d9004710800c1ad2b8001808000c70d7f88801a091b7c0018732784018c02ed7402a6041420001003d8c00006074f04001e053fe8000c01c9200030677280002008004553f40c08100a12ec000420900cc7000054803c0337a400546037d4001aabe518002808002330dc8a88012080135d007e9c804819ce9c004e0800ceb87aff880a808000fb08001f301e259001208008ef002a0c80b4080298300072c809c080173303597c801a080336b03778080160817a0b0000cc803c036294000208026f5002ba8803612a1bc008224abd8003608014d500d044806608028ed03e9108032038e1c001e3c3530006a6c555c0002080c5090014f8802a,
  0x28c05001460885d0300001c800a080025715543080060801ff3134064800e0cefc8002a0804bb502380c801608006df010f3880140800c950df720800c08cf061000038808801d44800a20800b290029c4811a0801567001bc080740813b290030e8804e261f140036080036d4cf99080100b8950001a084e9a90002ec806a055c08002007dee8005a35f77400c06bcfd4001c3099b4002a084df8001808003d70050e88006080376100726c802445feac003e080fbf3002a98803a080010703f4bc802a0805e1b0059a08050024140007e080a387000344805e0805d3d00fd08802008006f1158938813e03c224001008065110011648674080008b080014b667a25400a5338b0001e2c90ac004e080023900b3b8800e02f624001608035bd002b50803008001b1098b5080300800c072809b0802c08742010001888022080368b0477cc80781cc95c002062a9440054080684b00038c8064,
  0x80015d00c08080f0062de0001c0802351003348805c7ffc10001808080ad0035808024097d3804001fe73800b40801d71006a50801a08045610018ec803608032e900e1b080040227e8000c08002a1012390804803678000fc0259c8003c083f637000390808ca7d65800601c4378002808001a51ae0c8802c07f750001208039fb01127c8006092494b0000208040080199905d360803029bf80027e0800edb0011a48036193928006c03ee40002a080acf700016c80460801a170031e0811624c3a4011a1d500000e408000b3462e68835e13f2b40048083648b000054801a080962f0002f88040080007f08000c11b92b90014019b700076080107b000da4804208006173260a080420802ec000e313c00000434bd080020055fe8001c6b0e80005a02bd1c001405b30c00340800eb707002c80380800e4b00b2ac80300800f25024cdc850e,
  0x8053ff00048c8014080f175000bfc80a2080055d00ba408064080224b00142881ee84418c033008044170014b48046110a30023c06767801f2734bdc00640800a93148d7c800c082179d0005048008080138b2c996c804e080049d008308800c08020470f0b90808208010a320bee480449b05f4002e0ad658003603272400240806ca100addc803203f41000280817e39002a608078294cf000900801bc5012c9080c208e25c009408050d500218480a40801723001ea4807c2b2aec00061a00280032048ac403fa300a8000960803c1100a764806e08026b3001078803aaceb1c027661a05800320cb444000c080404500bfd480660800a6104435080a80800137015c80806408106450006d880420802203001ddc80364f46580014c3e660002a022d8400420804fdb000e38801202db14000c0800ac167901c801e080046300c49081306be8300038,
  0x802fdb0709d480620804643020d50807808001190bf68080340800b234a6b08842e5d8d6402e608016af05949080240837bcd000258801208001cd65c22c801808079cd005754804e08005ad00403880023137a4000ac11520005c0abc7830000088046081a75b00138c8006080358f004fb0801e080a907000924802a1da6c00002092744000458995c00740800abd004ea480361f7aa00024083ba9b0000588024069af0001e080602f00c9f480b4081f49900008c807c08013ff008a54809c080058f04ea5c842c0800679004bfc805c0800af14874fc83f63c7000001e08322810003048022280980003e0ea5240054080025700743c8040c62c340002080391d0239d8800408000ef7349108042080008b08001f707cfed003cb99ed40044db0044001813c80400822719f800080e0fd80034420420000608011a500108c803808155b90000bc802427a54c002208003f11a46d88036,
  0x8237830009ac80fa082c8070007e082d008018490100808110034ca0003a5bec24002a5075b80056b78a2c004608382090001e0800825e9d000480800047080024b244641002208309410000cc806008000e904aed4807808002a10067d48090081412f0027b4801a085d7db0000288064080006d08000c702a3f1007a08037f300a45c803a325a2800082ad2e800660800e8f00706c806c17551c00ac08002570b5284813415138400160800745002148808c081396700037080cc0802ea500cab880220800be91f167c809608fd78017679bde4017a2375a8019009d968005a080008909db84805437806c003c080004f06201c80c808bebc005ea704a800500a4b1800907931f800280835fad000318808c023d400052085a0400540802b1303e25c81103ccd6400c0080006d08003c7026255004c08009550f32f480780566ac0032cbb888006a080098536cda48030,
  0x802ce306df188018062128005a0801d7b0208e480a814781400400807ef1005ea4800e3fcf5800483ce998006408007e1d4643080489617a0006c08006cd06e8988036026e14008a0800b650dd268821c080064d0025b0817a06f39c0102090413500001880060a67f400aa439b98005e080138b02d234801e080215f001b0080740808cb1000328804e0857f550000c4801e080003d0884c0806a0805c29000aec82fa46af28000e080f25f00202c807c0acbcc00b6080085f293768801c2ae1c00050080039703a5e080340800443003a98806e98ddac0270020be400120817ea9000f68803a19323c0032080291100140080e4080a12f00074880a23eacec003a576a80003c11eea800420846e8f0001d48006089960700007880180800e21060c18806008000591d1e88804e0291540066080188508cfa0800869be9000182c912000ca080204700aecc829c,
  0x31200001a054b540042080009508003130ebe89005e080a4f300089480560800277011620802208004bd0094bc806c34a7b4002005043401f208027b90005e086c0080026b02422080ae07013c00420472c000a2c504dc003a737d7800440800151441d008006080597b0007248012d0051000100801e07009390801e170ff4000c08061b5003d2c800c08004e14184648020080646700c95c8058062db4000c02271c00900808eeb00033c8006080062b4182308006d3f6bc00300ecf4c00421bdda0003c6c841801460816f37000604807c22b45c00c8080201d00140c80580861a2900009c821e080cf4d001528817808001df00ef8882600800cb500684881e60952c400100800dbd2c741480a4080af6d000b0c801008249070000b48050080016108001bb00f4c50022be05c000360805989001c2c806e0d61d8002e0801d63006294805a0546d8004ea5948c001a,
  0x8009710026c4800c149fc4003e080026b397af8802e080001713f1f4801e1acb50001801d52000a238634c00120801d3900283880300ed73800180899c710000488008081d1590000888076080015d08002e7015c0d0012080cb800180801fa502b128801e08003590a1604800c2dea54000613f218006c0800133326b20800e0800d0f00a88c808404178c004e0ad4e00030080016100f640801808008290086f08010a1f1300018080018547394080805fc5c0002a0284b400049f8ebc004208129730020a0807e08191d7000384809008b4d4f000024803807c57400589a233c00d808004d5005904802c0800b8d0014d4806a0805da3007c68800602f1fc034a08002930a5e0881320800b11a94a4483ba18b39000c05b09d00082080017f00a944800610cd40000e0a80a400b8080015d09d1c4802c4404ac000a0803551006918800608004a9004af4801e,
  0x315d8000208000ef01292c8010080024b0c4f5c8002083acf10000508022080260f00d71c80120800d1335ed88800c52dc1000306e5830001a08b53bd000034802a48f238000a05706c00780c777c022a06613001da21d9f4046608e18dd000030807208017e9008fdc8024286cbc002c09d7bc000cc55c2400282356a400124f51e0010e0805c89004d6480240820c1b00078c8006080392f000a50804a0e4f7c002e01a40000120801c4b00336c8068028da400120801b59030778801c08001bb2d567080020b785400580800f7f01d45480200803eb900116c8172080094d00502880a2081f2bf00072c8020d54c0c004608032f3000b288092080591b02240c800c084dfc0028a5f714004e080754d00b9a0801849d3d00104403f280042080017b0a8cdc86cc3ddf24005208006790169c880200809007001598807c5d3690005a,
  0x80037301db088050080018d04be48c0103699a8000816c0780082363e94000c60ae3c000808016ed0871fc8018080098f00b044802e20f8e0007a080074f271c94802a080045500fef8804e080015d08001a5019b2d002a4e21f8012a8ceefc004428a264009c08165bf001b74801208c950013608011a12d7b54834803246c02602b424c011208b4d000600805dc7024090801802c7600050081e107000080802208012c103a9a480720803f370004c880302879b8003007ff98004a6e3b34003008000a7039f4480a20800e8700b7e0805212cd8c001a031ee80036080011902a2bc806cc76c0c0064080a8b5000204801a893af8003c0328f0007e08000970a692480ae08026690af82881500800a3d3ba66880820868a8500014484e2b302d000b42963f801fc01b3300008080388f014e6080484260b000100800cb300d0b0800c,
  0x64c5c00c0080009701bd7480da0805a7f00218080e8465570033c13bd68001a0801025004124807e1b1b2800060809a5700233c801e0802a6d000640805401cdd800288137680056b6b0ac001e0814287000460805a08212770011bc803408024d70af8248038080622700061c800a82eb40000607986c0006080144d000e88807a0803b2d00149c8058080011b00d94480620f65c00640080011b2b164080d4081a9ed0002a880160494c401aa04cc38000202dab40022080009708000d305a7510026080580d00301c80127e176000700800dd30f40808038130c10000a081e51700084c8014080795d00ea34802e080040f03ac98809e0810805003514802402792c000608254690004a8803c084768900025080248d768800780800089080032b02dc59004015c3780006d2693c000c07fe6c020008038210054d4819608009ebb23d888036080141b00a4048342159a9801c8,
  0x579fa4001204c7e0000615788c0042080008301ecd0801e082b7dd00008c800c3238840066244db0006c064738008a08008ad2f5fe483b80801387160674802046aee4005e08013eb006f488042080f265005fc48026080045d8f43e8802e05b8fc00ec0801d8900443c800a0800cb90d44c0801a0804b1f0134d4804e080d2b30063d0802201fd7c0006232ce000b0080009508000d313e7c1007c01a08800b008044a5004f78801e3d34a400049e6f04002008008bd002b348022080207d005ca080240800133b704f8808cc81f400184672dc8018808000ad02c85881020807e550046ac823203bc40002c080df850043d8805a1feb7400760320b8023a08a087900005480660819be90002288062080560f000584806008002090852c480461002a8000c08000d3da26e0806208fc95500001c805a06b9d8002408033d305d920801208021e90008cc801608005bf004a70804e,
  0x802c8100c798808c080474d03b86080420e2d8c001008c79c0006080007f143bb080a20802b3d01092c80447f62dc00043e7b7c00a408006c508fc9c800c081b8a7001784806408011470318e480500801a0300f9c480b80800d4f15c924804a0975f9100001084fc081acef0015d883020800eb7034d44805e714588004808036530354a88008080281f06791880047767f0004408040a9005438807008007ed026448803c08028db0032d080080802d1f004d80805aad9b34005a38c7280034080c0650008d080081f7f2000340802c1708b18880420800443003a7480240873ceb000054801403392c001c0801b250016d4801405063c0010080035f08005f300897d0002080341b0044c080280dde50001808006c50984c0809c080048b0fbb08817a080050906dbe4811a080002f0754e0814408018b901426881da08c04a500005480389a8acc002e153ee8004e08034630011c480147b50bc000c08cff55000014803c,
  0x29cd4400dc08000e50d6644809008001b11e31bc80ce08046f901617881e4aaa09000480802b6907f8608320a85320000608001a502293480e4cd08c4003c0379fc000a085da630001808054080358003ea1859400900800abd0ee8d48018080496301235c803408001bb38f544800608003555e40e880320800aed002f44801e080012511f0a8805e081181b000414805a0801a170ea318803636b6ac0084080e45300012c80c8d4c5240474082872900017c80040801ca502e9bc800e0a1643d00000880060802d65000b6c80240804d810069dc80466bfaa8001208002a100bf1c804a08006cd031d2081d40806241001478834208068170038fc800a031da0004e03480c008ad962f000020800071022b9480342e05fc001e080088300709880360800f0b02a1a4805a08004c10074888006088146d00006c80240801c99051c8480188247240072081330f0000c080060800a570168248006025ff80138,
  0x856cdd000054800608003590ca60880ae0800acf0019d480022e85d8000c080004303e9f0800c02e688001c07932000246471a80042bcf094001e99aa28003802a0f800d00ca3f800060803cbf00884480080cb9840048019b4c00040800e3b252444805c08115a90002bc80d00e4bac022a0b5598004c4765b000140820663000148805405c740000603ce3c004c09372c0044019a44007e0801f0f017798805283a84c002c10e49400a808000c708000f102dc7d0250080020b4b0bac827e06061000120801e0b00080c801e080545f000910803061cd90010008003290cea3080420800071492f3c802608018ad00f9a0804608004b100b94c800c0800239b4dee4802608008f9609fd0802892a5a00024539a780054080254f0bb7d0807a0baa5400b20803cf701c8a8802449e150001a09fbea7000014808e026d00010a,
  0x8005b3346e4c808208007d30025c8803c08024f700129080084758a0006c08009a319c8c8800a1795bc000e0b1c14d000008807808001333f37d881980800427015a88804c0812c71000ae0805402f448005a080012503f774801a08004810de230801608002b304bf3c801e1af5680002b5102400d008426370000b481e8080a05b00bd9481ba08018eb0c51c081e2080e05300023c80483a214c00a60800443042ea0802a0801aab012d148092080718700035880cc18ae10004c080042d004668800c0804807028320800c08016090042a8801a82b604002212e7f0001208011d748a5e480680c89cc002808022870007148026042dc000342b7238001208062db0014c480120801e950546f0801403c02800400d0ab8023001d9f8029408022210027a0807208005cf05c27c8048d5eabc020808003290ebadc830208ff8b700002880340d0470000608045ad000dec8024048c840054,
  0x80058101fb08808208001bb150a2c81ee0829c2d00033881660f03b4000c15b0ac000e03456800040d6c200030080319100078080a408001d3015808801c80e200008019cd0000701265a00038a45cd0000c2248b8000408002a58c8bf0801406788800d8080a3d500219881240803f9100ae308008080016f430760806408017a508f688800e080028d067f64810c081f55b00024c81dc08054490232f480840808aa3012afc8058089246d00002480380800883b640ac80420801b9d17a2008004aed158000679fe3c007a948aa8001608002c500eba4803208ce3050000388132ce0554011a080010d1f99d081180804783002220813e14e1dc00180728f4006008047bf000a148078080130d00198c808054e63c007209b39af000020805201c71c018cc6017401940f2cbc02e808006f766350c80360801741059bc0800a1c48d4001a01fcd80006,
  0x27f3c009c080032909af8c805408176b900060c81141025dc02060800935004f70806608006a3234e2c803c01d08c005e08287fb000b70803846d8c0001c087e353000048801a08392ff000734816007614c0096080006d0219a882a008001c1080ce880480800e35001ff88050080080f036cf880d00800bcba2fe2880084719b8001608000ad021dbc80ce4b2c00000a654e94003e08000977f67f0807208006bb0041bc803c08292030004fc801008003f5017cdc800c08c62bd00006c808c08047350003a4807608057d30005288026080259d0b7424800c08027c50036ec805a0760c0001e0fd7b40342080003d25600080a00802fd1004140806e03f6bc00120801127056140807601c944003e08002ef408688826e01b5ac01c2257208004a08daed300002c80a20335e0003401cc08001e08000e5136fec8008082491f000f1480823ef238002a087355b000054801208034550898508014,
  0x27810c008a08005b37fb7808078080006b2524b0801e0801357002dfc802a08000d308000f1598801012c0802e25024d3883de5b0914026a080b0b100019881c28aea0c0024031be40030080130711d5f48008080033d108a2480300803f7d006d84800a08001df03421880380803e570020988018080103d0079a880ba058dfc00dc080e9b9002e7480084915640048080004f0352e48006080074f593210800408047b1002ad88008044ca8004c0800e8710e9c0805c08461b700039880040800089080018d20ef8100740d44680030080a585004438801e8d7154002a08008833f2398808438f620003408020c30305b88266080beb10001e480fa080282100136880a4564cb00030214990053e08017d50547748008081b4a500035c800c283664000a0800d6935a6488002080010d0800239046f35000408005a739c41480021bbcc800160800ef900b6c4803808810e30000c480ae0373d0003c01bea8004607b0cc0024,
  0x4f314001811886c003e14477800540801279006cd080600421f001ae09bb74008a0800aed0121e083c653f6dc00e6652d0803600940d8000a081f1dd0003b4805a130a40003c080044f9224b88044080008304b140801e9f3b5c000c0802d9d000c34802a087941d00006880222920ec002a02670000083025d00042080033500b7a48004b59c74001a050450001e08003cb04ff0c8036080b4490002988018080871d00f518807611fb5c0086045160001e080085f04d914800a2e9530008c0500480046080856d0042b480c808181030013cc80060905c67000050803c01cd680004080003d0a4cd0801a19e22c002a0800d8b00d7a880100801fe70fe568803e08441f50002e4805e080006d0268b08024081c60f000258801828bd9800a40852b13000110801668a7a400180272dc0044ccbaec000c08002d700911c8010,
  0x367d4006c6c9e0400c608051d3011d18802c0804c93000310804c031db800240800a810139b080360807b2b0004d4804a08001255075b080520856eed0000fc80260297a0002402b71800060be7cc012a08004cf0920e881100890e6f00005880ba09e0fc00e808028670005ac81f42bf18c00520803b53004db880240a17c0003208002d71cb22c80ee081a95700150080ba0800f5b0037d482f4080006d080013735721d00440804223004bec809008011f52aaa9c802408003fb067ed4805a06170000240801f990c3a88801c096480003008140830010e0800c0803a03003cd8801e9cd2b400440defbc0030075a240046037968003205e76c036619c2b8002402d02000a807ca90020a080548f00068c8042080a3c7002f0880040803001007b3080181707c0000216a7ec00460804faf006090800208011ab0f47448046080028103d7a0803008000ef673a40804e,
  0x6fca800301dc1a8000c0eea100044080ba170001b88082021e940026080517900033880220800eb70058a4800208001a30522d08018095f80004049fb0001d6a8fa54010c0801183000f3c80da8e1e4803240805cc3005440802408048a100042880103d270800360805441000c24800602b3200006087121b0000b480364f3f680056080020b01250c815c03c78400dc3784ec02ae13c61000240831589000118803c0800e1d02549080be0801279038e14807208095b1009450801808001158200e080240801feb03ad588006080010d0cfef4800e0805f27003a10803a0836d630000e48006599df000720801f1b0453fc805c09316c001e97e71800100a91280014080038b022150801663b0c4002608000fb00fa78807003ff1801280990f80070dc2648021e749284023808001a301aa5481ac08000bf01dfd480d20800df303baa0809a,
  0x32ce800664773cc0008080aaab00ced480820805afb001548807a080062f003dcc8022088d06700003080320800133080057701738d00100800a3d00a1048012080cca3002ef8801401ab4000d2080142f00299c800c2e85ec00ae618db801308b7598025a081bdf10001f48030bec354003408092cb00dd7c805a0800b7b0ab4c8805c080f0f7000ee0804623d954002a0807c37000a80802c080094f018e08807c0a00b000f208033ad002e9c80c44b5334028ed2352800ec08048e5000410809a081235b000144800e0800a99060c80808205db7c003c11cf1c00388522a4000607389800c68d8ee4036a08019450876a8803e08201bf0011cc8022082c009000198803872b8d8006c03d160008e05055c001805becc002008008dd0512fc800a0802b330025808138048ff0008c080028d1352d882401383b8019c08006830a8840806808009770034708094,
  0x80017b080026b01850500da080107322d1708028080002b080004f1ca341004e08018ad001344804801da9c001208221e3000090802cd65488000c080615b0005808010899d60004417d088001e03d4ec002a08c484f0000288066035fb4001008002cf00f93c800c6c5f3400080801d3907a08c801e08023f3004b38806415fff00084087168015603471c01ac92b24c012a58689002a01f1df00078a0b7200078080002f3e69d081560800907ab12b48008080013308004e101b18500301e1b34000c062a34000c1f1a64000a08002bd00b01080120803a5b0004ec8036080518f002640806e08002cf00596c801c080456100225c808c080763f007d6c800622d9c80060081d2fd0002d88060037f280040c7e768000805f638002a080003504399c802e57d848033c08017410021f0808c08025f909c0c880a60800e6b0016d4820608009ad2006e0831808008a5001fd08004,
  0x80073701d6fc804c08062170013d481a0044b4c00cc08011d1002ffc80e408067ab004b3483ae08005cf00f5a88006086f521000064801608004c721cab080020fd4a4000408385c000c7ae11c00bc0802ff5001034806a0800f4f00e040801e08000610800599039d2d006c0804705024fe48002045028004c1ec7b0006c084df5f0002b8806608000f1192ef4802a083a463000138802a0808b0d0125f480ae226ba8000c17ead0002666fb7400d602bed8000c08002410062408086081289b001d44800a06b4600066080a3af00201c800c080058f002dfc806208011f506c2788034d8ed30003c08089db007cc8805a0801981021e4c80269065c8000a081190b001d4c80180800e5d00fc0c8036cca728005c080010100f41080780803cb503cdc0802873a910001ed90b84008a9b18a0001402bd3801ba0803cd100198c8248719bf4002401dc54037e08011ab19ae708076,
  0x45cbf8007208003e50af6b4801e08127f7000508806c08000490466f0804c0cf67803440802a73008170801c5140f801d411c97000180800923002a008054075438007a1d3a1c0022080004f1f332080900800fbb00b700804a0f69a400121af8d800905b697800061a5aa4008408018d10371b480600837a6f00032c819c2000005ade08c800c0ad094003210ade0002e08006ad02e71c800e08009c7003ed8800a1fa5440044080ed5b0022c480220b5b18003c080240b000f30801a0800e71015d4c80641cc974044053a5cc02aa0cf3000120080406700084080b40849d8000608066e3001d048024080035f0586748014116d0400184abe040018066e9c00640803ebf0164c4802a377760002c0805e2d00db088060023fc8003608457ab0000ec80e41b9ed400d8b1229c00548f26b40046ae1710001a,
  0x800233039c9c83c808005a70c8aec83cc03acb40016080030510e94880260802807001004805402ce54003a0ce0d0005a08006c501e9cc806cb1213c007a6ff710001e0800acf05cee480309687140036080bd71004618800ad7f82c003c5e9fa400561166b0000a84b46c002a0801a35029238811a08075e5000eac801204a0d00060053730000c513678023c080e66f0001c0814208000c7134a9c8036023670000c3cc918008002769800600d710800c408002a12d465082c6080020b0579f482141464fc005a080a18d0006788014080224f007360800c0562a8002e0800c6101110c806608021350030608026090e9850000148058126714001408005d10175c480188b156c001202f648000c0a9c7000d00801c270aa91081c208002f508004ff010b6d001808235f700072c80500200240060080b24900017c802a0803d430004488030,
  0x8084050004a8802e0725f4002a0803bad00796880680800e1d0042e8801c080d1170007b08020042470001808036610010c08034739b7800180861aa10000d880ec0800dd500d570803a0802911001e9c803c080621d00d80c826c080cbb9000d6480063a5b80005808000df02241080380800653041ea080160b5eb400480a0c5c003e21f148001e2887fc004201f1f800780811eed0002f8804640000038033ec820c04210c014e0a3b18004808012971a88a882f6080591700325480a64c7af000322e630c00428c8e5800220803f41008db480aa705470002e075c9c002a0803d0d0009c0801e0a2309300000c805c0806139000c5c80d0081d93300014480a203a0f80026081d9b7000a7c803c044e3400a023ea1c00202922ac001c093c8400ec0ba0dc000a08072a3000600800274386c00460801867001d10803c08000530e1bb8c096,
  0x237ec025603426001583c3d70003c185318000a04b144001208004fd025500802a08002570bd9b4803608002c50057c0808c082091b000e98800a0802d070135fc8074081ede10000f4803a173178001408fc113000010802e08359dd00044480020c96d005760800a1f004504803c9563e400284cd79c002017168c001208257090007d880343671d0004e883b6c002008156f10015f4802205d510006c08cb29f00001881be75325c00220800cbb162a08801208026810032dc8026317f480004080444b018480808008017ff183f80803c02bfe80004080803f008100801e959c34007208001c1a706a0803c080148d277c08802c08a95000060c3f7c001e069f8800ca089f56b00003c806e42240801e408009550063f080320802e0d040834856e088de6b000030803c08007db01dfb8803c080026b0083a0803608016ed000f9c800208001a308002c5016c110084,
  0x80283f00165c80b0144c34001001e3fc021e6727e803b8080696b00da5880960d671c00e00804c3300083c80220800cb9004158801e04575c00800875eff0000dc80282cf4fc006602feb000386fe98000343a2d9800aa082ae0f00015481ba08002930128708042080023b0194f4803e02c0b0001608032ad05aa74803e0876141000068802e03ebd400080809b4500446c800408004e1b1b2ec80420246f0007e05028c002608003b3014a08800a0800925003894803801c6fc01141a16bc01a2033d68020a0800c95002a548068713b34000a37218000560800c770016cc8054cab5ec007008017d501b06c8482080003b06a9d8801c0803b23020b5080323daa44006a080055d038868800611fd6c005a0804d6b0040c8805608009a900f604801e08002390764308052602ab4002001d99c004008005ad00273c8018404f7c00c8,
  0x8024d7003c08828c2e3290014a08005110a04c4823c0800649059644810005216400140800aa90053448006080a2bb00a070802829e020006e023e1c00a00805a010040d4804e0800bdd00a9f8803e05bfe40006052c60002a40a00c00824a6f58001a0808b2100ffd480c0080007f0800185022f9d00340804bf1001a3480969651c00020080024b2de180806c0649a80064080d4ab0004e080240805c6f0009a880f26ffc5c017e080016718d1b883b47c94d001f4080052f005b1881f614af2400b6080098f075130802408a590d0000c8802a05405c00160800f1710bd68800e080c6a9000394801e08013ff0075b0800408000c14cb2b8800208059e90028348088080153708c1cc801208043ed00c93080060f825c0014ab34f4000608000a7838010801e6e5eec0066a9c3a800340b1900001a5f120c0022028d880038939ab8001e080289f02c7f4801c,
  0x800665320640828a0800af308e6848012db9f58002208019b1000edc8042596040001a17d73c003c0827ac300007c80a80803c53000a9480462446080008019708008e0804bf70138b48026080006752c4c0c0dc075a080138276a6801e00802c41048a38822808008bd0cc708822a08004ff0087bc803608012b5002708804809b0d8002e0870f8700003c805a4e71b800020832d9b00013c808208004d5011a6080020802029010024800a062f88002c0946cd5000010802403bd98003c0ff4f00022080009d01760482000816bd3002044801808001bb1dcb4c803c080184d002c14803c0c01640042a16468000a08003df003a5c801e880ba8004a37e19400720801a030246408028080c3cb000b70800e01b7ac000c094e55500001c801e22328000240800907001ec880480800ec3342c2880ca080cad90002dc8042080006708000b5c06391001e01fc5c013e080434f00289880c8,
  0x8012b51d25b4807e0800529021660804a080313900d33481b60801db709706080be080031d1efdec8024085ee7700006c800e0712c000300c18e000280800cb3029c70803c080028306583882b20852ea100003c81f8080103d00a29c819e08000ef05da08c01a03046400100312540030083d54007a0800125080051b01d421006625586c009608005d5006bd8806c386530002a17cedc004c032de40050796664001008000350cf2648074081a85700049c80ae3a8760000608005bf05adfc8096aafe88001e080c2e300215c801244fb48000c3f6f10001e05adac004805d22c004202366000403230a00066024c54018608174d1000978826c230ed0006409dc08003205027c00043f147c006e08105bb0019608028512d3000020808ecf005fb480340829c7b0005048050039cd4013c08194890023c480027525d80064,
  0x80c8f9000274801c08047990009b4829a2f18a00098080170f006d108004027828002408043e1009ba08030080202901e0c0803206f65c00d80a0cb401bc03ea0400cc181784015406b8d4000608002cf05d6a8802c080b7470002f08010086be51000030804a0800757019e5c806a0479b8008422ce0000a205415c003809eef40018080abc500556c81d403ddec004008053450016a480ba080031d0ee980820608062fb014ad480ca080c8270001e080aa062d7c01a208012df04105880500808a2300fba880060800e2f1e2c3c801e01cee00006080353b00364c8022044c70003c080838f000af8803608001cd0d239c808c027bcc004c0859a400322eb90800b8080029308899881629759e4007808002a10417b48278026dec01b637a558006c080089b00c1c0803c0807a6900066880160f92640012145ed80008080286107b48880a6,
  0x2d1724027c82dc6c00480e09fc00b80af28400141100ec0018080040f005cb4800c8d697c00220804639000558805408000b3187f8080242993b8003008029ab011778805a0eb50c003e2272880088032a780002080745d00a41483de502868003a0c38ac008a059cd000061345ec00064846080066345f84001a08027c100302880100340c8003808666a300011880341ee040004842435000c60800bf50090b481c41486f400720f8248006008008ad02390880a0080a993002ce880300800e2f00316880ec080090509f080800603199c0094080683f00a07482060215c002f808000fb7b4cb0802a0234cc002407578c001404000c00100f2a9c005407d3c4008c08000e93fbc8c805a04041800100ecf280014080010d08003010139910028080068300642080360804adb0011dc8074,
  0x5544000cc0803541050fb8802005c0a80004080048b03ea608018084c17d000030800e080da1d000cd4806c34b55c00161b2e50000c37cab8005020f7980018080e915000518801008b1809000018800608007b5003e94805c0808bbb0001fc8118224b2c02cc64b164000aa1875800740800e71047f8080100800bcf003a2080500800d01020bc080d26d5d94001276871800280801e49112ed88176080107316cd9c80beb175c000aa09353b300002c805a0800e7d0019d8803c0800e8f05d940803408016d309f7988014057c700010082745d000c30806c08008db2652a8800208014d502ea548016085a0d900004880080808b0d0115588022301be400b0d9ad8c007c07035c01020801a03104cb880c8080601100e88883be04824c005030d5a4003c080708d0146548012080049d006cb0805a08000b5055f84802808008690c8ea4802a24916800182c776800da,
  0x80036d0954f081820a61a4021a080f3fb0060d8843408011390087d08004d04fe8006c080c1e1005af0802a080e4f5000e64804e0d9f80000802843000340800493084af880025d7d740042080240b00068080060805fe3017c2480940800fbb00458480082d9254000441aaec005608009ad1bdd488078081d203000ed880a0084e227000078818002e09801f465b25001360802ba5002ed481e81f68ec003066c3bc000c0800493044ddc800a554388000208001cd018d54801813080400100800d0f0dda0c800e18bd08001e0802bf3000b148010080634102604c8038080052f00961480300813e8b003a24802208004cd7dec38804e05283c006608030df0022208074080e76b0026188028953c28004a08884ad000124802830f7ec01b81accec00be0804bdf00397880ec080280700aa808072c8ac7c010c075b3404a00802a01003f1c800a080004904da908078,
  0x3378003ec05add802f408509e9000040803c0fab08004e0800059080044f0376b5000609018d300002081aa5bfc640006081a4b3000140800a082409d0001a480c041dd14005a080080f019a58800c5596e0001e0823b730001ec80e4080664d00084c800803beac007c080309100fdbc802c649fe40010095271f00000c803c30cfcc0006080010101e168805408004c101aaf08036080005305badc8032080ea5f003be080420800557006a6c803a0800f6712c5888020082adf10002c882b808001672f483881ea2c0b14027e066b680342182974000c04b01c00040804ed100ca5c802a01d970003608010a50b1804805008018490112dc800603e91800580803d7b0024d8801e049d4c00068edee00042080017b0260ac802a08000430800071124ba900841800011240f008014427eb8001e0800137080022d0ab3f5001e0800ffd015020803a08005ab027a1480141ecd0400349cdc740036,
  0x81e0e9000d74801a08019db05bbf8817e08777400320803ba50126c88066081e5cf00016c801202508800100803c1f0676c880322b8ee4004c0815f9b0018b4800e20beb000700801393033090805002bd9000360801021010f2480280bc6dc0054080139f001d048024080064907647c800e08007cf14ff98802e082b469000144806c080344500fcb4802408028bb0668f4804272577800680dccd802b24e145403ae08021fb00101880220854dc002413770c00840833bdb0001bc80da0802afb060590804608031610778bc80300800d3f003fb4804a07c5d000240801079000ea8805408013ed000e00804608074a700078c800c1bc9e400060800907009e7080301623f00048080445302dd20801e0f666c0018022dc400d208052ab008670806c17746800082a7b28001c08000615d58b08018080007108001c10ab3010014041d68000c033140005808001370f83d08048,
  0x885e37000020803a84212400bc024c3400460800a93889938813a0c90bc00103280d4000c080041ba39914800808010a5028dfc80280198fc003008004091969a4802a08016c310f9c8809808002e3032df8804c080cb350052e080660801a230d06ec80861845f80010080221b00a84880143a3040004e0800c610074bc800c0812c530001cc80e80803e410021b480f21be858047208007570303e480741c9b7400dc082f9ad0000e4807808003fd006024806652cf38004808004bd2795b880620559c4002208015910196808054081374d0023b8804a3e690c000a01f4d0006601dc34001a040f10006406a7e800080819d17000aa88004080004f15db3080de089a3ab0000cc800e08005150049888036080051718e27c80c6080c691000c80801e0bb454003c0307b4000c1a362c00421130b00100021f90056c03174800dc24a320002a,
  0x14f690000a08016af00aadc80722fd3d8039c120540006008001077957808044080059900d5b8808a0331e4001c02cacc00681afe1c00648d7464001a08001af389ce0801004f8c00014341a8800280801df9071da8800e1d633c028e0855b2f0002f081ea0803ec50008f4809e0802bcd0014008012038834001e087e0fd000020800c08005fb15d628808e08b494000c0800b5d3eb0448042cdd0700018080019100e220809205323c005a08003c7156878804e5ebc8c00ba076b580262080116946bf6c8054083455b0007ec801404442c0070080e2cd0008ac808a081ca0b000e7080565af704034c0804a0f000f0c82b40806e33004b64808e99e20800120a76ac005c171ba400285091840014027a34000c0801505095d648010080194500e9ac8020080247906481480421174a8004808092bf0017488028081a82b000708802c,
  0x51594005a08000670800095cb6749005615661c004e08002f9014fb08006080f21d000184801e1a4a4800528b6cbc004a3590b0000402c4d8000eaca6cc00ac082462900042c80320533b000cc158c480180080756b0057c88070081500d00037880180830f830000a8800c080181300e010802c048b18005e08294bf00072c807a080023306416885a0089198b000028807008024290a27988006080af330031d480060802303002790803c0800fa73db2b880320bb924000a48e820004e080c6cb000c9c804e01eac800620ce87c001008073f300024c80aa076790013208031db0024a4803051736c005208006410174a88054d4baa00096490254001e0805441012bb8806e100a0c00120800dab005fd8800a080160930240c802003a13c00c4080007103e4548120080096b22bc24802c0801c09002d2c81a20800e2f006cc081ac6a33d8002e510ec400ce,
  0x818aff00058c80fc0800199170ccc800a2869080098050c38000408020ff05dc30802a0800a9f002f94802a084c23b0000a88042080030102df84807208001b7009d20804e01a0f4004415fc6400360e01b0005801ed20000e080010d080013d02465d002e0801231002b9880c85c4a1804d20fcd2c002425efcc003c28f884000e101c1800060801ad50e162c8028a650cc00a20802881004bd8801a181e44005e426f78002a1b171c00180802831002c1c801a080134f023770810c3424680282300294002c080a28b0008bc802a0265480036080033b0619c4805e0803e090006608032674da400060800e7d012dd08010050190006202f32c00d60269a0021c187218021801f59800820b916c000e08000bf03003880100ecf58006808f258005808001b7028c08802c01e2e0000a028df40090,
  0x840ba9000038805a080031300d43c8066080b14d000d48805808003cb018138803615b7b40008083a5af000514805a08001f705dae8801e084786d00008c806c0804c5502ee94802a08000c5071b6081180827be30004b08032086920b00006480ca33514800aa05066c017e0848cad0000d8830601f86c000c8d68dc002c0800923002d4c8046412ce0006808082430001f0800610532c00ae10000710d8328827a0805723000ccc808a08003c701392080300d308000a408000df01d848807008688d90000a8800e02507c003408020510afb54805a080139f07eae080322f7fec001c0a386c0066080008b080011b177169012608000b308004c101c86d004a0801ae3003388802a08010730fcbd48048523904005a295ac0022809425e50000108342080077903ad148016053340000c086bcd5000048805c0800851019df080580651c000200801d21015c80802e086a30d00003c80540803277000a448014080a5d9001a6c8150,
  0x800d79021738802c0800449092e9081201b6bb000120807735002c8c800a0f7338000e08034630046fc801e1290e000281685d000800800241006a908070080085d00e19081ce2dc534002c12ed5c002a08b53802800805e1b0009d88248080bb1f0005988012080c6b900907c80421d79b0004603ac5c003c081d5c0096080258d003d80803c0800241037bd8801442eda000780809fdf000a10802a0802ce90b43ac800a0800dc701d358812201ff04003404c01401460800b0306b4b080041d32c80074083a7950000e0800608177c7002804802e76ac2800020805d1300596c80068fffd800220803ab70278c4805c08001c90391cc810c08031990005f480de08011c51de99880a8091b117000018840eabc1ec022e01f0b000540800eb111ae888098080020b0162f8801e080e42300079c80060ebcd00022d94db4003c13946400060805d4101ebb88080,
  0x8026050013a080043c21a8003036eb3800360800557057aa4804e0c11d0000208003cb003b2c801e0801f7b08add0803c08015250268588012080b32d0015dc800a026580001a080044f11f5b480c008a0ec100008c8310af16dc000e080283f022c1080225c9094002648da00003a08034a5006a4481d6346ae000f6111a4c0028080374900cb4c81a0046fdc000a3934b0005c0e8b68001608001b70800827009e65001a0820e15000b6880640800d0f6d49d080481da4e0003e44996c01da0808351010870801608004c14509fc808008000e308001750207dd004208018d90880008094091261b000018821c07b720005c303e480022080813100f6b4800e2b5128004e33e3d40190080013d35120481520f9de801b4080098f01e6c080cc283de80068080089b0387b8802408008ef05abf080720806689000bec809608003a101d30080460f420c004e08003ad0800529005a7900a8,
  0x8018ad00909c800e569018003c08003a9046b80807603c0e4001e45790800500bc498006a116964001a08006df0071b0801e0800b03001424800a0801d7d00eee0802c080044901e548807208015f729f7ec801627151800d208a132f00009c805a05ee60000e08015d700b2f480dc080017b0317c481400802fe70031dc807205b268001c08000591a60d0800c1f6458001208002f501abbc836808020e704c64c80d807918401aa0805f5d005ea080be0800f0d0039b480b0080c6130024048028080083f00e66480180800595012aec802c24a604002e042f300036080184d11976c800c080d52300477c80084531e4002e1a526001340f224800580d48c800322c854401a20d82a0003c03f0a8026439bca0002c0199e8009c080006b08000df168cd1011ac8c43401183f12fc02d248f988002201b384002408770b7000024800e,
  0x811a730002d8801e08003770587cc802806dc74000e081a8d90001c0800c82b09800120825037000b74802a080175d1b221080180800469154c008060141bc0001c0573a8004808018e51c4f28804a086dac00240804a39002c3c803c0802dc50045ac8006080125f07dac880cc08006ad003b80801e08020ed003f14802e08019ed02b09880680800eef021d8880ae1d6bb4042a08527d10002e8803203a7ec00362c78f80036c8964400066070a0000c0b1418000a39de9c02960593c8025808006bb002158803a080457d00675c801208000c101ea808032082e8af00009480067caa700010405330006605079c0006080c9d9001e18801a4c92f4001c2241cc002a0f32e800620800b1b00613c813e08e2b2f00002882a608016f902a22c805e080366d00dcb0801204c9140036218280001808559a5000030803c08130990001f881640809a57005bf082fe,
  0x800833006270800e08024cd0007c4804c080009701f554803604887000180800a6f7c1d008038080003b08004fd05a89100183443e0014208d579d00003c801e0800751140820802a08085d3000bdc800608008f578b340811475ed78005408005ad07a4f08038080006b08006d9047c01022c3f0e5800081219d8038a0814d73000d3c80b208000471034a081708023c00066c04aec004e0800065080033703789900ae01c2ec000a083083f0000a880260209e4001c08037d5026fac801401e5b4005208005a700d1588006093be0500002480780806bef0005948006080840500cc3080869776a4002204a340004407a468007098764800020522dc001c0247740024080066502b20c80d8086b22b0000248024080dc310004ec8390aa78c405a0bf21ac00200e251c00060daa70001608a269100006c800604d6b8000e08039ef0084148016107af00080021bf00024,
  0x80040903c960802c080281f04c768806cb521f0006408000df573918807a0423f400a8080008b080016103358501002345f400de056a18000c080004308000a303567102900803f5f00ac1080100852681000150801a1000059080008904ff4d007c021bf4023a3b8b9001da081cc33001a6480060b247000a4080052f0672b8805e08382eb00009c8074c02674002a04f3d0002a08003e512c73c80120820780054203350001e0446e400047aba9400540285cc004e081600f000168800e2d3ab400040333fc0002a4a2e000d602a714003658f7e8009801b878060c080819b001280817408116db0003988034080033d0081f080d408016b50d9e58804268da1c007008000530800101096595003007218c005c080148d003c4c801c08082df000384803c36fc54000e01ad40003a0815c950002dc8014081082300031c80c41196c40050080661d017cec8016,
  0x9cd224005002e4d4000608693b500006880660808bd5008c1480f00800d0100dcb480221400e800ae080302305118c800e08037a300764080460803a5b0048cc807a0800a6101594080060800f2501b044802a02bba0008808059b3000930802c080441700045880166030840008d5e434002a08010a31d4928813e38285c003008007611499fc8532682068003208007c900bb94801c08012b537bbdc801e0800623005a308074a92b68003c080016107eb5080180a51c00028020c7000ce693e3c0010032eec004a0801df50179e080065676ec005a08dfe0001c08013f30043c8800e01d71c006a080015d8fc508800c02bb60007a08001991330ac80420800737018398800408001510c5820802a081d36900008480a4714034000a1d8890004808002f5569820805008002f904a2408078022d30003a080232700ab848014080013708005d500bced00640bad8c0066,
  0x800167d60280824008049df01910080062ac1fc000a367f2000360809f8f0002ac80de0cd1b8001e0801e9514ac6c854630000037bf930c03c08000df0151f88020070c18004208010f10a9784801009f1d40120,
]

theorem S0 : RSFrame.seg 52065435000000 52065435997892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410455540514515555551514515455514551455551545515555550155455510415514510555154545455554555451455550515555555411551451555554514455545555554515555455455515454555555555451445155515550541555455554555555451451515055515555555154555551555555555451450555555454411555051554555555115511554555551554555554514555551555555551451451555555554554555515555515555450454455551555555555551555555551415555455555554515551454441515555555555551455551555554455555511555555555555551555451555555555455555555555555555551555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065434991808 0x0 D0 7608 = true := by decide +kernel

theorem F : RSFrame.finOK 52065435000000 52065436000000 52065435997892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410455540514515555551514515455514551455551545515555550155455510415514510555154545455554555451455550515555555411551451555554514455545555554515555455455515454555555555451445155515550541555455554555555451451515055515555555154555551555555555451450555555454411555051554555555115511554555551554555554514555551555555551451451555555554554555515555515555450454455551555555555551555555551415555455555554515551454441515555555555551455551555554455555511555555555555551555451555555555455555555555555555551555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065435 * 1000000 ≤ n → n < 52065436 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065435000000 52065434991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065435 <= b) (hhi : b < 52065436) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065435 52065436 RSData.cov b hb hlo hhi
