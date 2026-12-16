-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999722
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:07.55692+00:00
-- url     : https://prove2.me/submissions/d4e1a98f-0811-450e-bd50-2122b16a0481

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999722. Every even n in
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
  0xdac5800b042d928006c0808e7500278080460ad483700000c805c0395540042080475d02c85880a008001af115a58802a092886d00000c806e08005cb00ccf8800c080127d0272b0802408062650006b88034bc8f8000740810d2d0036f8800c100001708000a72fcd8100a05b194000c010dac001d4080009506d7b880d2080051700909c801208006d98952308588081ca7b0018c0803605871c000e08dbe3f0000688052d977fc00500800a133111ac802406ecbc00406c7c14000e08004c10583f080240800cc711f99880221b40d4003802992c008a082702300008080427d9e7c00421b84e800540896b0007829bea000040806187007188804808008150273d88036233934003e081c3df000fa080941951c800420809e95000b1c803808124b50005b4802a73c63000245f0b480054081b6010002008010080004708001070355e10032080504700104c800c1643741636,
  0x8029ec00200805ddd009a64800608069df006230803c0e5388000c02e7c000700a87e0001a0e140c000608055c90165a080180800b7b007d90808e0c8a3c00a40d51e4034807abcc02a6080a3f1008590800c08004250057e88018c73ce80004080247908202080440800b6f00ca5880040803c1f044cd080960838c03000054801279b000000617b29c008408000e3080012508ae9500360803e87050b8080a410e9580010c91338005a080a24300018c8006081eeb1000078800808001a30098d8805408011fb0020e0802408017e1003398800c0ccc4002ec08018710c59e8809008065a1001548800c08013af00b190829408002090800355007db90078bbcc38000e080de29007b4480220800035080003d094669003205c55400640891043000114805008012cd011fa481c003008401e08dafa4000808007db00aebc801e5458a00022c07c7400442a51ac004e080028711f24880a0,
  0x45f000090966a20003e080006107f01c80b20800c1125f20080fe6bfb9c02142f21ac00d80c7efc043808b723900003c81341fe0f4000c15e9ec00340ba0e40014080015d01f2c480300801a3f003a0c801808128bf00016c809601c130000a08007b500a0bc8092808478001616b45c00060842d85000180800c01ab08003e1b2b9400c4a9d994034a207010001611d6b4001a08000ef02eaf0800a04ed5c004208408d30001c88018ac8c18002a277fa4000808006b900329c80365e5508004802de480022184b84022a0395900460080010f015030802a094cde500000c801201ca5800200e5c88001c0800265007e00801a0803a2b002624807208420550003b8801c080024b080028d00e5b100a8187f20000e08001914d99e48048080329f0494ec8024080141b00850c803ac945a803a808029d7001d588006,
  0x26064001e080022d011eb080120800b1b00e6f48014080db2500550c801e08021c1000fe880520800b6513ca1c801a0800805007850801e0804a0f000d84806405355c007a1dd848008a034094001e030548001e09b71c000a080438b0016088054080958900027080244ff2180078080002b2a7d58802a080004308001676a914d005608333170008d8800c080009708000b501dce1001c0b6658000621246c002408001fd08003a100da35002c053144007803ddfc02a62c6680028208419f500036483be080001d0800061435601004e081966f001554800c080ceed002fdc80120f90d8002c525c5000220800a3111f19c809c0670140014080120d37f09c8024080097703cd0c8048555914001c516c24004ad1e3d80024080005308001cd03ebc1004605373c006e0800cfb007fa8805e0807f7901587c804208046c700151880120771e4003608115090004c88014cde620004ea7a5440022,
  0x91635d000030805609f84a3000014801e080597b000578803a080544903423c80200802f570044d4803608006a119c028803008003cb032d3885700801421031aa8813e080aee50001ac81d401ce94001c0800dbd02c99480184ee1240038aaecac0088614f1c007208976e50000188002080040902029c800a078000000e080169309b86c80220801b2507f0e0800c6b37a8000c1c77f0006608004c70d5b048054093da400362ca930005608001fda2b29c800a0601500002026cb4008208a37ef00007880180806f9d00d9388006080031d0095c4809608132410001e0803c080064136058880300808c39000fd8802008001bb00fc58800a08013ed010cd480480809e2300194480300801f670044ac800c55ce9c00080839b6f000514804604b2d000129a8414002a3f1a8800502594c8010208030df049a5483940778740356066d60000408127210015a88042080063d0084848024,
  0x801f9101f5d880aa2eddac00dc080014b08001b113c38d01020caab801ac08001190bd790800a08000e30205bc80148c01f40028162c54001e3f0f4800440833dc70000808018051dd000ee0800aab003a5c816a2737a0024c08008bd0b024880182328e800360833f2900010c8028080c2ff00015c807e0800277086220804208028d5001fa48084087462f0000cc800801e53c009a0482700074021458007650322c000c0ac92c00020804a2302e2e0804208caa40024080787700022c802e08c142f00007882be08111a300054c82760802e97000d5080d4080061f01064881960260ac00fe0800293016000811208015490026f4804804860c00360800059080006502e9e10006080085d0053348020cb7d54000c3b9c0c006c0808ecf001864808a0e93900048180200002e0800a63001d6480fc081711300210c801441b52c0054082fd590000ec800a080c6eb000138803c,
  0x39cb50002810ab80001e0800f5900551480260802089006b68803417a1b000020801885035074801c08c50ef00003c8012146df0000287701c000a1bedd8000c080015101dd00803208006d918947c801208133d30000c88066087afc00107b10bc004208080ab00079880f608000e501be048020080006b02b87480061d42b0000c08c34800040800b1b0043b0802c0b0348d000008800a08012b30018fc80608b649401ee1df5a800d209d1b401c8080055779b70c8204080151f01573480cc2ce294030c086e02700016c800408005bf0058bc800608091db002e38800645aca4001e03ba60001801d73000360800ed10012cc800206f04000c08fb040001e08011830064348016540af8003008001c1048048802408011c3010c50806033f6f000180800d01019ec080600801a8907398080300806b570008a080f6035b8c002a080017504cc208054,
  0x24fda00010080457f000b4080140320c8000a08895c700003c801201c860006849f790002479a64800f00832e6d0000f8806a080059f04bd448018080276d0fde3c804a080023b038f3080460ad3dc0008080d26100060480661598f8001c03741000083b70a000de08001b102c5c4803c080044301c44480460268e0004a185e9c0604acbe040350a3d954002a080049d02009080123a9b1c00460adee0001e2c697c0006080b449000df8800201e35c000c9f9574000a08002411dd168805a11c16c00e42ea1e400780800d2b056964802608f41b7000010803408219a70007f8808c080124115c250800c0800b2d02ccd8801c080002506342080620dc96c005e080036d004b608092249b8c0052080005908000671ad3a900e008ab1c7000038832a0dae640238081c47d00042c859c08498c00100800a9700b55c8054080843b0003cc8002,
  0x8000e50696b8807624a31401eed51e50002a08002dd01067c80247de13c001c0703ec00062b84b000c256a0c4000608077c5006920802809438e7000030802408001af08004cd01cdb900320824b9f00100480182de7340004a00fbc00f226de78003408eaf9b000060829c0804e05003d1881600800e5d06e0e8800807da28001e080042d005294801c0802ea502f3ac803808009ad144a1c80b817b46402e80818cdf00221481920e4c9000600800407301bf0803c0800527002c88800c080001f08003d70c8d010044527a88001e6397dc000c4c2934001e08000c50cdfe8805a077974002a1097e000d2080008901f30c80180800dc70741a4802a8713d8001811fc4800040809d2700c18080380735b0006a08000950cacec8014080170900303480d00843e830000548264080146f00201c84e01eacec000c08033d3001644800e081c0800be08010e7002394806e,
  0x8153fd000bd8800a0fc1440048100000d7b249c80480800b9300fd4480aa7e4940003408614800c60800bb7005c7c81400897d6300001c81cc95019c016e0fb238002c7ae8800046828c9c02ba080041b0264808028081293b0000f0800808018df015920801608004d53df7348026727238002edac7540074278864024408028bb00765c8110b2443400240800aa958fa44801e0421e80048032848002201a2a400c82c3f5c0018261b2c0040080668b0045e48006080005307e648807408027a70014b0809c02870800768f7c3c00423b0f580176080153d00b1ac801e0807f43002fe080ca104ab4005a0804787002d7880083444e801c64f541400fc080e80f0031a482400800d0f035a848002032c00007e18878c00060bcc18004008002cf017028808c0800a630341e080100800ad90036c08072080d240002,
  0x1b9780000829987000160933f09000024802a0800095080045d02a0f100360853fd10002048006027af8004a0800ac10024dc80221459200008082249b000230802206a2e400360800239016920800c14d6d800320801bf701348480040801b25084024800e084a8810001c0802e01de440044080089b143ac480ba083219d0004e880526aa1e4004806e094014a0802a6d0046e080bc080025908007f7007d79009408000b303bb80802a0801a21000ec4803008046010035c4800e08004e1638f5080300807b710009b080a0080023b8eadf080621c29440412092478006c08061c701d190801a080067f00495480401e4ee4001a08064390215a880040802b3d00b520806e6b627c00160335b80084137eb000c8b82d4000fc05586803d80804e4f002018800a594a74003203fc20007008024670065408002cc227c002e0806a8d000720801e880c140050080232903dd84801e,
  0x80485500b584804208013490023a8803602297c00480201bc005e08000590a5d5080420ac171500000c801a5b7278002874dfd8002a080e66300048c800c345ce4007e08003b3283f208036080618b005a848014080eadf00031c80060802e2d0017c08016782b8c00080800935001d74803604b508004e0dbd2402da080dc3f004368848008005b300682882340800e87018720801e08012af1e13d480360800cb995716880060800409167fac800c08011fb00693c80800c0524000c082521100017c800c06d354001214e4c0006c080f0cb002528803608002a50905e4800a080050300613880800819ecd0013d880549aae40002404ad0800040805e270175b0800e17539c00460803c29001cf880320315bc006008016d300b434803c08040db003b8c800608538a30000a0803c080092b0c24e88028081cc31000348833804bf0805b80c78c80046420a44002058befc0016,
  0x48933c016a0c6b48007e080397d01d524801ca00be4002a080015b0a50f08044080074b021578801808002330280a880e85780b800e40289e004583767900190d55c1000260816c6300019c800a0e061000b63655b4004e08660eb0000988082081683b0000fc801e08020fb024e88801a01b52c00280792b400020800a75005320801806e890006a05058c008a06a488000e350a14001670548000120f093c003c030ec4000c080086901041c80360802ea3001260800e081231f000a9c8042080c56b000bc08090080078b003fe0800caa67680004080031d00f480800205d5fc0016080220f005850801a0800cb90c674c808e04fb00000202e0340006b1dc900082c88e9c003e036970004808009d9005720805a08018b900096483be408d50065ca3ddf80004cf83d0001e080010d036f548014,
  0x34cc5c00420800ec308206880c60229a4003805d8fc00420805beb002c688004080007108000bf306121008604fc6c007632fe3800984eb25800240800ef90044f0802a02c1dc000a0888b9d000078802a01beac005a080580d02598081020800871034134828a112c18021a080132d004aac81be01d458005e3f84540042086d4800085a02780084080091d2f4ce08012080e3ff0001b48034080074b00351c8014080510d0004cc80d60817e15000300800e080b31100ae7c803403ef4c003c0848d850001bc800e4b632800240889b5d00002080b808178d5000210806608000c504bce480c0156d740012080028706c84080800806fcb0002c080a208013f3002134837e32828000c408031270070f8802666df84002208002e3009528804e0800d8501127480f20804e8b005d5880760826d29000f3c800c08006230baa448080083576b00085c802808001d3024cfc80680800b51001ec4801c,
  0x8001070800119059201000608122470000dc80544a0cd400241a548c000a080d8910020d080440812dd3001c88801e08317750006ac80c0066d3c00b208007c9017ce88042633d44002608002dd008a6881b4252270034a01a0cc03a01b435c0098080259f0035fc802a08106930033e880160800925916ca48036095d60004202fcf4000e08cf54700008080540854380070080002f206448804a258a7c00165adae8000801c3780006c5a35c005a0c9188001c145cb0003c0813bd1000888807e080665b02172c80d408005516ffa04811802fb5c011c0802275047894844803a6ec005a080006b14a528805c080ce93000f1080169748a400384248d4001c081b5ef001e6c801409529400100813d150009e4815234ce5001d21e01ec0002064078002a080a0010075c480300802531014b0480781f1314000a08094130037508012,
  0x86a5df0000a4801033d134001e106f38000e08005272a61e4804c08001a382f95c80240800bdd0036248002d15d38001c080037705d39080500805441012430801608f4fc00d80816723001254801475ffa4001e940490003403a458004e0801e710fff9c802003212c037808001f7011534840c0803ffd0014f480140a30540064032acc003c1228a4004e9921600008301c90005808003d7026ee08014055eb80042361714006a0800083080018d2bdd61004402d08800a20804bbb000b548012027250000a26fab4000c0806179001c5c8054080004f0a527c80c6337650001405ee8801de23bb6c01760800c5f78b50084f01ba3e0003c0805413006588802408008bd002e20811416e798006687ddc40014390c5c00061960e8000a080293f0063fc800208001750208a08048080b1b9000b5080460802e7f000c848002,
  0x834f090003c08054352068009008074e701789881380800ce52b71188030080010130bd18800e6dde9401860891800010105ba000660800b2d18c6e480260f28a800b8080401b00814882307bd8f8004601a1b400845d534c00320812515000380805e080020b0800709009e4d000e460ee80010174f1800240801a23191ac0803c080058f301d8880f01afe0800aa0b41b4001c0b0c1c00380800293008a948004080056501fb0c80260800af30049488018330b6802ec039390001a080041b013e648096080013d74b370805a0361fc0028880d7c006e1f1dd000a20802a97070ef4804e080139f3266508006080f155003d848028172ca40086074db8039a08003b309b6f4804a0800fd3037e40805408015b519fe98804c038d0000360803db500293480de032d480036080003b0aaafc80060b8560006e225d6c0016a77618001a,
  0x80206301a7d48076235770000608000e308002e3081f6d0074033f2c005e081f6910000c0801e0a2c54000e0802c69000818801810f7f80094080174102fc1084b01b8eb0003c080010d04d0588180080052f0228188012080089b00c3e4802608000e904de188046082f38f0000b480481670ac001a08004e10432588004080013308001392176b1005002a25000060403c4001e0849cdb000448800608175730015ec80060801bd905f690803608001755cc08c801e080040f0728c8803603ed44001805d40c00060800509004160805205fdfc0044080ed65000b6c80f011acf400ae0955180172080345500096c80b406bbec009e04367003060806b5900069480ea080136700571080340800be9002c88803c080023900d89080120309cc002a19cb48008c628ae00054080577d0040e8800a080030108007eb0071dd000e0800059080006b16d999007e080134f252bbc800405bd34008c0b4a240016,
  0x800713442928808808011630a435881100dce2800280e05f80026080234502191c80301b815c007234e4d8003c0800d2d00e30080e20808af100147c819408011c500133c81ae080061f0534d880800902b0f00002881181f1f58004e0548ac000276068800307712c800160bb29c000e2a1040009c31a8a8000c08354af000650802e8d4fbc001801dcdc005a06ad7001c2081919b001dac812e40e370000639bc3c005a08029830875f0801c080011919f038803e55c1d402ac043a2c04fe04bc68003434ec600032080f9fd00011c800a0801cc9006b88801208040b100050480300801471016044800c08c601d00005480440809c4d00c38c8004080095915720c803c0b541c001208021b50613e080140800d4f014678801c2a120001084833f00044083ae6b000068802e0ab5f7700000c8002082fa310000c8801e08020ab00b7d48078,
  0x80892d005b44807208018ad1456b080de080955d000e64833e0807baf0007e882f2081b7ed000c2481bc08080770001bc8020bb26bc00120800fad177d288010080226300e02880500ff808001608001cf080023901683d00bc62bdb4000a0b40c000020801169002d648018023074004c200814000cc5571c0050080377500041c811e41a600002a0edef4007208190d30003188086080c731000ddc81ce0800d3d05e420804e0846b2900007480a6087af9b00013881b8088333b000098804c082283b0011d083b6830f54000c3b7224001c08002a510ef3c80320800b9b0153b0801808000ef0aeb6080d627fce4001801bfcc000c074c0400441eef3c00107fbfe401320801ec70be9e08072081034f004f14802a0800125890e68802c0802afb001a508058082832d0001208276080181301032c802406b3c4002a44b038002c0e42c000600800745008c008136082d87100030c8086,
  0x8008e90f01bc80c27979b0001ed5e0a400c40802653001704803607956000020800175080024101c45d0058080975d00f15c826c46b29c00c003b33c002250cb50019e0800f310030548092b57830016204916c00340a3e3c001208000b512b520800808003550fae10803a080469d0153cc80366a0fb0000c08013bb0379f8809c0800053064e60808c080006105282880b808001df10a53880180992943000018803609aa3d700000c8038655b7c00220824c370003d880f824b8280372197264004c0801ef700d884805433063c00500803b450004b4808a08002d7311780804014e50000140800a93021ff881aa081708f000a3c801609c3477000018801a300c2c000a88eed0000e083ad030001c4801666f108007215399c0036172bd80030080f607003a98803608014591bd9bc800801e7fc0076080065b79d010802a07194c000248ba280022,
  0x8001af042d88800a0804bad0048e4805a059f1000aa087b50900008c800c0b8a8ef00000480460a8fd802a0081aef30005b88164080007f08001070226f100760800223015d2c807a080092f15b030802a4de7ec00a6080c365008eb080f09188d0001802b86000b4080229f03c2b88012080050b00c594803206d5b0003009c041d000010806a080815f00183c8044108c4c014a0803607006e60812c0279c80010090ca800360809f050087fc803e0802c2f0248008132080025102dc44800a055578004a080aefd000364804c08050c9002cc4804a237a88020808055a900172881b8347f08014e080f731000eac80ce09f19930000108060051d10003408023330917e880241f6860001e0ce36400560801aa700119880762680440012136b1800a803f0a800741551700132050e9c0012080087110cd9880dc0800175569310804a0e2aec009408001b12e2cb48030,
  0xa0bd80072927b94000c01a99400bc0809505011b7c812a080004913fb00835a08001b7023de4830c2e6e24005607c8c800280801583002b6880060802fc301c7dc803208008db00e4e8800408000470aee40803805d61000520806c31001ac4803211ace800302347b800fc08028310184308060080319f019f90801006ce1000802ead70003c5b1548001e08003b302fe6c80700802fd100fdec80240801faf0032dc8050080118341dfac80787dd05c0028024234007a08020e3033b60817208004c135568c833208052270004d8825619acc40020080003d0aee0c80460800fad076b60803c0807211002aa8800c0802225040d1080083fc500000a0a06a400440800bcf008b3c808e2c74c8003208065ff00e72c807008017e1075654803e0529a8008a08058df0006ac800c6f0bec00ba080281f001c48800c03fcb0001ec1450400105e638c003e,
  0x24adc800300800761120278800cd2d97000120f05b400840800b3f03fed48006027ed80072080280d03a16c80e264eb100038080011508004690336e10256337ac400264428e8003a88f7c4001808fb7b30000248032352a20001c08006bb0046c8805c0679f0001c08000d308004e10201490054045090001a72fd6c001c0803ca700048c802c082980300025c80a6066d8001c4020788055e0907bcf00003480e2080a6f10019c880ae080122900768c802c081a4f100054480a2ac7d80005a0803c43003aac80760804513022860801808008511234b080504a311000160863fb300006c801e08085fd0159488036b5a94c00a40ab3140010d0491c000e080095900d2e880160b463c005a08001af04096880180cc198001a087aac0030032a34002808007730072848012081548d0001e0801e3b5ca400080800119027a0c8036506af80010,
  0x80c773005558806408001df01c92080147903b8012a08001153669e4802608b178040008059f3005418802489a030003e62f77c000c082fc090001b4802e08009d9a34b208018080003d06633080d808066eb0021c080183c4f50000e09209c002e080181300493880260751dc0178ca14540302080150b010058806a080729500087c801e0800049080016f114b2900420800c5b78dc14801e0800d0f006b58800c806370004408002a5009c6880040800bdd00306080321a6644001e0889c0006008002dd00ed8082140802b690624d880c617693400e4081bfe5000a4480ea081413d0003f0803e097174004208014bd006e50800ca0adf8001ed332ec0042189e78000c080153725d3c0802248f6e4002c08068690002fc8018080335b0007fc805806930c001e08001a36b2d5880bc080065b01ed3080e20800907001a94830608002690069c081ce0802a2f016b0c802c083cc3b0000d48012,
  0x8008410347dc80f0c0251400060804919006f7880660826c7b000384808c080947b00643c80340800fad4996bc81640355c4007c08007d30d7c4c80240804c730042b481a61ee6c803ba02099c00547f9dfc00280d4d24007808002cf1992248068b29e8c00100a101c00fe01b020001e618bb40016052998003c1d6940001e666b1c005008000e9015d3c802208000ad1e07e08006081c0010001148012070830014a7f0d040012d88628001eaa0a3c002002ce4c0052475b78001808416050000a8807a0810ec0118080004903519c81e05582dc009e080043f00ee58817208007cd00cfcc802c4eef2c00f62c342002801463a0001e0d161c000e08018d90eb498800a3c3aec002a0801105002ca080920777f400228dfcd800360f375c002408001f361e30c801a0817f830007308054,
  0xc9a7e8014c0801ea1000bb080160800029067bcc805008000c1022bf4800408001390211d4879a08007cf2f7278800a08e4671000054802608028c10050f880580e2338000c08029a10018c0804808001fd02e83080261861fc005a33f5f000ac3ca338003208c14ed00001c800401fd040050081db6f0001348034c71d0c00780903a6300003c803245f830007c45d4580024afd7f00084146f58004e0800b8d0023dc80540c80ac001808007bb28deec802c0b7bf07000004806c0862f15000064807c06018c00ea08022f70082f8806e082de1b00091c848c080d04b000fd481fc11171400f0211bb4000c2f679c00384ce9d4001608001cf06de48805a080052f0059c4804e0801a2d1ffb78801808240ad000f1880e6c0b02c004e30f430003a08004933cdaf4800e05eca0007e080dc310022dc804208bde950000208030085c21b000080800608008830ba79c8040,
  0x4dd1c0022028fb00026080040f36527c8028080022d052d64803c08001c908003d1038e15007801f5540090840294024208003298675c880340800d3f0381c080a4080049300ea68801e0b920c00903e708c002a081aa9b001138806a0804339029004802a080002f08000b30a092101520804d9b000b2c801e08000535e81c080220802c57001f8c806044ba4c00447620ac001608025ab0066a8804e0802f8100a3a480c0080028101bfe4808001b82400cc0332ec0286020f8802581b9a3802b4194150004810f2e00048069e90002208067270033e48032080671900029880460800fb5004b6c809009741c004e08043330005a08014080d4e10003e8800a0690b400ea2189d0004e0802a010b2c2c8020093172500001c80420800463a280f0804871d520000c0801bd10010888010080058f55fc08801408007bb003340805a0807e43001054805e080c2770071d0801a0800b99005bcc800a,
  0x1578140028080051b08006f1003c0d00680808c810017b48034080e2cd003f8480a4189664006408007cd03075c800e0efc0000666693ec001c4d3184000e0377e000c0080006708000e53eda61005a0ceccc018005f13400100800fb30014ac8038086e97700008c80a80fdf6401b4137814002c0e632c008e3c3cf00014025d78003a08080d70068048048080146b004bb4806c0802b9901d3f4800e79c73002a0080650b0003d081c808003c70b2c008066080556f0004948016683f28001a08010f10c1da4805e0800be97d60e880600803509012d68800808001670541a88016080011b4a2284800c66a35c002adb645000180f2e8000181a9490004e08027350b5eb48084319c5c01040800649507a0c803a0803e57004dd0803e080d8a1000b6c803a057e400014970dd80082070ddc004e080060d02b698802a081f26d0000b481980960240230,
  0x8994c800900e16980022080183500b6348020080002b08004250ee085004008047ed00059480540800dc744d894802036a3940054c9ba5c02680350ac019e080083f029d18801aa40f24003c0804c55002a1c8030160dfc00365d8cb0000a08044530010bc80024632b80040080029301843880f208ec4c0022080023902c9d0801a080202702641c803615ded0002e4c7a84020c080b5ab00122c834e088d6000340b96e8001208001bb08001cd0b7625001408089950011bc808e0439b0000208d7a9d00001c801208d891d000068803a08004e102ec5c80c809c3b1300001480b208014b1007b00803808002f50209308024cea33800220801e4d009cfc8030682fec0032109840003092b8a000b87f1cd002d00800f5b4633b0813208016a901557c803e45b27000100801a2101f2f080060805b19011a24809c08002690176c480180814db300011481320800d8500ef8882a2,
  0x80c8d500053880165d53c400188d312c000e080ca690006b0802e54453c001e080010f08001d30528d9002c0853815000040801033ed6000180c5430004e091a91100003c80140800b2900bc84800a080206300dcc8800c0c8b800032086bfff00019c801084405c00360800eed1831508048080c2a7000c008008089be7b000070804688641c0030080528100263480b6080138706e608804ed26f04000a08003df2ea838801e5b280400480815035000ad480302cdc9c004e080019908001f7063ea101ce341bec00f27ef820000652b67c000a08000ef030180804a4af3b4007004ee7c0006080004311580084a020fd4000e2080280d007f44805c0bf8a9d0000048012080065b003520803c082a185000c0880d008036d10006788024080009786e2c0809e11e45400120821b090004608028057b7000623a193c00240336c400047a1fb4003e08000fb26c780803c,
  0x812fd70001f480220802b3f004338c0320811a79003644806a0c8280019a2cb67c02da081301900421883983fe3780054305cc0006c080402100dbc8801c08866470000f080320809a5500fadc802a08009ef1e66c88046083fcd90000cc801a4c503800340800053055b9080660fa34400247d9904001e080bd71001f80801e270954001a3fc710000406fa9800060af92c004208002e7080058100bfb900a419aed000cc0803f3d00c5d880229beee4001205307000080801ca3015b60805e71490c001e1471c8000827d148000c5c4700003a03dcd4003607f02000860a8274013212d55006783d48c0012c0808369003958800a0804ded00b34c80184caba400240816aff00030c803e0801d09000c208012080033701014480040213b4007e0800f432701c880b6080092b0106c4800a080556700bb38807e08493c1000234804a,
  0x80006b080025f08c269002c0815ee9001700801e0805cf9009e3c80360a1df6f00000880120800517006e8c817a0e824000160802db50191f480a408096d3000254813608106d9000660818c2fc71803d4069aa00072083832d000574804e0929761000020803a0806cf500189c803c08115b10006cc80440846f67000184800c0802e930047a4801208014a10012b0804c0811771001878806212ca04001008017f302e3bc821c103104005c13ea8400222c30400032080a05b000b44800408015f70e418c801a08185d1001ba0807c080097105fb0882661a3f0c031608002d700789080020800427004aa4802e08000e3049110801408e3419000028802a04f3b40184c88c8c000c08010e7000f0c8032b25cd0004208033eb001394800c08140530009ec80120835f000240809b510041488046337d3400182eafac006e769330006a0800ceb090ef4801aa6ce5800168b80b4002608019990b03b0805a,
  0x803aa9000a3881d60249f400240802d6100581c804c152b2c00722282e8002a080033704a754803e0c1858001621c84c004a0800b2979c61880340818e1d0002d08014131b18000401fb00004e080032bd96a7c80120816fa5001a40803c080001d865308805a177b040008080031d07964c8010d560b400123786c0003c89a408008a080017f38250c80f28866d000160ee1f40008b73bcc0034080155f0029ac805a080ed8b00247880140800c830017b080060802f4b00611c80cc0800d3f00b74480100800b6f220ca4802a08592330000a8800c16cfe0002c080d8f5000188801e42dffc000a63a698002c04892001420800cf1004dc4801e084e4630000608576081069100078c80021e4bd000105c8d70003e089402b00004c806c08002bd006824801c0801b4f00225c803608071cb013ed88042065f1c005ad8e8e0000e3038540016,
  0x5a634011808015250426848006342078000c0801d210020d0802c0aacfb3000008801c08001371ffd40809c01b228004208001bb4a100c822e324b5802420836a6100026c847e080021d08006a100c0a9001408000c7039d00801211e9c4005a081d07b000088800695d424001210000c11b7fe88024080177b00211080dc065118003c2725800002212bcc00167dd3f00038283420000a0867d1500006c802408013670022bc803c08990ad00005480ba080018d13c338800c0800f530361808050082cafd0001a0802e0871d9b0000cc800e08068bd002d08801008006f14a5b4880240802287001b008080080010f383800805a3d32740058120ad40002080027706d568802e08008210045fc80500533e4002a08001990805e8803008002810160e88064073da0000e0d813401b008000659d4c6c814a080f30009408010c100b5f8805a08c79010000248014080496d0080cc847abaf5a80040,
  0x8003d100fd8c800e033380001808006fd046fd080480368c0001e08005fb013354802e08002c508006c5008a49000234fd54003c083260b0006bc8042040ac800060891a170000748054086122b00004c80100c97a4001a080125317b2e0801c182178002a080ea350007448086dcb1e8000639cfec00a80800841001fdc801608008bf0168008002080492b00052480ac13b7ec006208e1937000020804e080cd150023b4801e317ab8003a29042400fe05bd080028236c28005c080048b4ca0f080100802527084210806e073a3c00ea4f0940004cacd208005a0801acf00254480da0803d21007f4081ec04053802880800dcd026ee8800a02c7b400c0080062f7b4b84809008000e306fd4480fe93c05801c8081148001c08001330a2660805a576b640008080018d2d150480180804be300439c801c08003ad08331c80421a3550002a3e934c005c,
  0x9400c0064080152b02d654800801ed4c0024a5dec400ee0800a6f01c23080260802e790030d48016080062f99646880063627e4016e06d6b0006808000970202408006b9ed240022036ed0004a0c5ec15000004800c080abbb00d4fc800a080024100c8d08018157c80007a0800af10028b4812ca9e76401ec08006bb00775483f47d1ec40096080122b028e4880921a561c000a09e250002c8f86e800100d2ca800780a2a080030080003b0d2e288018081b01f0003788012080013d076c14803c080064d2e82f4800e0d9a20001208003f55fa61c803c080526d00e69c801c080075100ad3480142365f400043497f400500806f79003eec801808043070003f48004081dfc30002c4802654b618009a21dcec00b40803637001c74808a0805e73013ab88060080006b0262f8804a2dbd7c00060802683063c58809c081b41900089080400800d8502a390856a,
  0x8009f76fd7ac807208001bb038ee0804208001252da8e4809c14f76c00440d5a9c0006996eb00036023e54002a11adf00028080093502c10080201f5dc0001e05a4cc00a8080008378eca48156039da800960e4c1c020e05844000200800089068b008016080755f0022a480080847093000154801606c52800120c716400aa080005308000598bbaa100460809bcb002364805a2864a004a06aa2a000d80800301371590801c03a84800060b68bc00260836cbb0000e0803a0a65cc008a08039290590b8800608072d9001cbc8012081386500379880a808005f3061788802c080b659002b00802e080023314256c80321c19c000160800b9b1238648024081674100057c805a08057a10049f8806e442f9400407ee34c00320d0a18006c628180009a0811c71000ad4833c25e5dc028204daf001980825753000060809808217f10000708042,
  0x81414002408199cf00063c8030032a54003e51de10001014a2d0005a0884bad00003c803c08000d3024414800e080821f0006e8801e0861b1700002c80600ae8bc001e0a3430001c18a428007eb35fd40032080353307d888805abb390c007209728005680800e9b009750814674f1040040a9956c0030085553500012c8176815968000608037f70011bc806408000530b7ffc8020080057713e17c8078080096b00202c804e086962b00002880f0080040901e6b8800c0875d21000040800c076f88009a080314b02fb7480ba080006108000678f6401000e080189b00a81c8004566064000c345d5c0140080170f1168b4803a08003cb08007eb005f1101202d08700216cf986401d0a66eec016c05eb9c00485d54240158271cc400461f81e0004a0818ed500016c80120590380070047118001a08007138fa7fc800cae5eac007c,
  0x84958b0003b880822bcfec004e0801bd901c728804a01c7e405260801b4f06f918800608036f7002a24801402036c0016139638003e0aa98c00460801147001050802608bde21000014814892328c034aaf79e00004081000300019880260ab53c002803cc9c00066ca5f0001436ae88003493b8e0002c72b0d8006408003770528c0804408007137fe5d880c4082292d000150801e5d0f5400722baeb0008a4a379c00260800f5b01dd10801e0801f4b18679c8028023904001a0f1070006c08000fb03d3188006100000d08000e96e1f1d004808009f76f730480227fb1f800120ca7040030098f1c008c1bd8ac00460810237005af0824c053328040a08a40e300001c8384080006103e8248034d1b584004285a070009008000ef06e0108018080092500462080140ab9e8000c14bae0001208012df00347c8064,
  0x81ad71000268800a080022d00776480120800d3d07ebd08012205f2c002408019970627248008082d07900012480160803e05060828804408009a901d20080c608077b90017848012080224f00391080343e4e28009608064f1000c6c808625d3900054080029500cf8882be6c139402a620c5c001f00a062000260815eef00032c801008247310011dc800c094fd400980800517ba04f48082081fd9900064881144b85800032be125400169da0d000300802a970019b080245cca480038080119b002878802808009ad0fb838800201e7b40082080015b120d80803e08000a701f60c8076036708001208023ad004e0c82580803d210005648026029ee8002a5d6c7c010c0542ac0060962acc0092080035b25e92880360acbf4002406a1e400407c3bb4009e08018ad03db68804e080062f0107d48040080021d080031302c03500e610aad0001e08024cb0ba4f4804e,
  0xf390400640800529b5d97c8032190a380016080183508058c804e758d0000de08058c102be3c802c08006df0032a480a6036960001acb07dc01ec0809fb300059c8064080766900063c80ba080276b010c08854807a0a800704a1fd80044080013d02c4208018171e9000180838f05000100800c080094f04d96880480800665045758802a1c868c001008056b100b874800219c9a000521326fc001e080010d783300808a0800503353e74801409646ef00002c80460800e2737af8880ba08019791244c4804808000bf2eea14802c7808ec00e2082203100070880140216b0047208001f300a83c809004e4ec00140808af10001b4802806599400300801a7b016bfc800210c5d00042837314009c08006cd030314806c056b0c001e08001250c6f40806608009f55eb13480540800e7d0d645480360a4de0008808001670c02d080b60801c73001d9c81ba02c3100104,
  0x8021dd00d328804e080058f01f6e480580a10ac003808017ff00142482d608001f3080021d01a1d10138080090501d4e081920800923003f1c801e02560000780805e9f024a10810c08eb4c30000188014080049d6285508078a52b60005848bd90000e08494c000a080048b00ed00801e170f4c00120800a85606ba0801e08003cb00e58c82120801b0500ed4080d8083e6dd000110809c8f6e28001008000c70a02a880fc320f40006c08006df0045d880a8080146f11fe9880060227dc009c08021b512daf4800847e6840016082c93300007880140801229008b108058081434b001bc080c208065c500c17c806604c75003c07bdf7000040800ffb000eb880982d3958001c08001c12dfa80800c6b34d8003c080098f001770806c080070900a27880e008059e90240288058081352300043881b20800a8bd175fc801c081844500066c800809b8f1b000014801608013c3072690801a08026b3082d9c8036080018d2794f0801e,
  0x80860f001c8480460803229000e8880020800e3b002354800c080089b0303ec8010080033b09d65c800e080008307df20802e08043eb001914803608028750acc9880f0083be9f0000d881a00800e4b314638813e6ac22c002e08013f301b660805408000430800053085ff900e6080d4ab00731c8060080486d0077e4804c080127d185a24804e14d58800cc08011690260a08084080032b1b32b8802c022640005401bf28002e08008c33b0d9c8048041dfc009808004070228f4802e082b7930007e080380804d510044b0805a039754003c080538300225481c00804b3b000ffc82f40800acf00402c8042c1d14800ce080075746c86480521533d8008a02d5dc00200800aab01130c80100ee80c0042080040709efa0801e129c6c00aa08008dd037e7080420cf29c00300800b7b007aa480420e4a180004051060004a113774001e039430005a0a53c4001017a9fc003e08006231f2d408084,
  0x806f7900df20800e08023dd014fe4800a09ddd00056ab8f9c000c031c1c000a08002930c9df8800c05628000060800115038f048014080311901ef6480280800dd5002c4c80980803b7100c5fc807002d27c008a4ba5a801d66139e401b4313fec003c0980413000024807e08001991d12708038035020007603af1400a20800059028d7084040470080034cdd3400020080c8030002008012348794001608003c700ddd0807e08000b5018d5c8038080008b06a8d480720801eef00482080180c32f0003c608048000adc33740074079d0c00706ddf1c0018093ed3f00000c8078bb2a2c00421b2da801700833bdd00006881fe084cc9100009480040805453000714802a080064900480080440d40980034080004f080006b1a673103501561f000341dbbd8007e080065301746c815e080082907c0108168934180000a08001a53d50548014,
  0x73a28011a080033718a8cc806e0d0768007e0800653003a24801008004b1041c4c8096123ed002de0802bf9012e2c82a008014450125d481620616f0013e28f79c00585234c4008a081eb5f000210801e080346d004794807e3724380032081885f000a9c801c0806e4500318c807a03c2680004038460002a080554f0025bc800e0808639007bd080468c262c0012080f38b005d00800c0800e710476b8808a08002ef04f194809c080660101092c800c08003ad04e714800e0805ebb000268800604bc440046084add30002d08008080015d0ac7c080043b82a80080089540500002880042642d0001208008cb006f3c80de080aa4d001d7080301489b000260804d330233d481420806f8f0007e083141fae7802ac0800a8169d76082ca0df23400600316e4007c0a3ca40048089184007a08041ef001850800a048654001a080044f008de88010025d580024,
  0x6f86400500fa71400de183dd801aa08001f70ed79c80fc0802795000ed485380809cbb001524807e032ac000380802b550009108034080a69300bc8880480ce6e8001202787c0062039710001c080463904f518801e08039ef000864801a0c5d98007c24483000020819b9d0001cc802a0801a3f00c118800a067614005002072c000a094988d00003080380804d9b00044080402172c0003ea76324004c02aef4004a0800823490a3880188160380054080050963c4c081f6081a9a70004a480740813aad0010f4809a080238f012d388038443c48037808054b300036882ee09eaec00660306b000220821f5300017480060800115080076d011ee1000c4d80680042080025f03f15c805008a6dd50000bc801804e4cc003c0800259011d4c8066082ea7b000890801c13aa7800840819ff70000908072048a5c002aa39e18000c2f6460006c,
  0x885bef00003c801e0800335008fe8806c0800517003d8080f6080048b052854808002fdec03e827597c0002186a4000309fe42000125c3e240028080009d0591b480180807d4d001bfc801808012d11f2c84807e0922219000030832408003730c7a2880b41ad1e0001806e3d00008080010108002d7011c610018083c300006080123700e4d4808a080181d16061080064a0d4c00180804f25000c2c80c0080244100503c825209f910012c710288006a237d14001402b1240016b0b770008a106ecc00120801e8f00a908805c0800727570580805208060850087cc80d8080300d01455c8336401640003e080c34900094481022d424000841bd108000a080193100636c8012080063db80b0080500800397053f20800a08970190000b480080801aad03332c800a080531501de68802a08001af50dbc480484e77ac001e08b3f7b000048803008000df08000e33a699900203d9198000a,
  0x80ed0700022880ba08000ad03f2f48014026414006a080006d4068488014040e2000961a9e4c009a08001c1066cc080180e85f0000c0806c3100c378803e01d414003a23bc98003e05135c00060800455387080801808185870006708006021cbc000a286530003808098050001c083160800223080023901e33d004a690b00001603bb8c012e08246b50004b8813c361e00000c080266901c63880260800c8904bb8c804208019a900f5188006080068300553c803a080215901aa48800c401280003c080042702974880960804045008dcc80c0182d3c009c0809ab7003c0c80420f1e60004e08013f300fcb48062080156500adc0801eaa8d2c00ae08056b1001e5880463dda6c00e00801fe108e624807208000434f2d28820407117000660802965004e5c804e0dab78000408000b3080024b0e1c01001408082b1000c38801c01a5e0009007668000e019f1c00016,
  0x22b48003218936400a0235254023a394890001408025e102ad1880340800329007d40807e0801b2502df3c81da0800029081b1081023a0c5c02a0080062b0a5054802617e18000120800c9d0204a48066080e0f30053f0802408337f10007d8802a3977cc001c096805300000c803e088b4f5000140800a0807b3700495c801408097b7000bcc807207e620001ead855c00d0080e7fb0000fc833002049c003e08000b50e7ec8800408033a10017a0803808019fd001c708030084c50000a01b12c002c0802af100cc7c80160892353000048805498e2f00020080077909cc708016085088b0002dc808008032cb01ee9c803c08002330800305028c1d000c13a44c002a08002c500c400800679a98c007808003f502f68483ae64853801480801273035688805408018a700ccf0801e080035f00a02c800e27cf98002204a45400320801b6500d6f080520800b03001614802c053e64029e,
  0x800dd302cdb482940805a6700ddc4801a080f1fd00467880040800061028c508014080e90f000748802814ff88006e275b34001808147dd0010ac802e0800d8d003f90808a083bf7b000444801208001078fc7a880f803ae98000a08028ed00984c80fc1aa93c008002b49c00240826f41000464809021058c008208003b9045f908050080b9a1002e70800408001f7b42208804808fa1800e414a9f0002626df2c05bc08001fd08004cf0171cd00200800e171cb59c815c03745c000a1353c000482f2470003e080dd6f00023c801c0800a2100308480201e11a4001c5897c4005a08954530000f08050080004f08000891024d100302eb8b001600800ae5c96f3080a4080756b0127a88042156bd40016080038b018e8880440e1d70001c080a2c5002988809c080058108df608008080032b00f490803a08000710800097059e5d007a080006b08003050802d9003a100001d080003d081b65001472dc9c003c680c2c0016,
  0x80736101025080be080108500132c8018193884005608021490115d8801e3880ac0022080244d00505880022be8e400c615210800304633b8012008070630010d880040800b2d4908008030080022d045f60801208000c1080025712d47d001a080124700266880640800025080013d07c081003608016f701260c80140800611a9df24800c0323d4004605d228002c080002f08000471f62d102021d8d94016a080032b00593883cc08021af017080822c0800c5b0eafa88066080630d00eb14803611163000120c40d400440800a6301223c8036084d33b000338803a0e058c004e36b6b8002c0804b430007708006adb93400040816e400540bf63400060d14a8001a080071303a69c808a080116f1ab6608016080172703a50c805431088400620804bdd020078801608003fb05ac9c803803df7c00d008022a308c82c8006080187f001380801e08085eb011fdc801a8eab7001d412f8f8033a,
  0x68b7c004c0800ec33ea33c808664a5b8004608006fd027a5c802408100c300362480143a136c0070080014b0c4cec83c008007bb753dec803e0912465000010806a080078d002274800e089fb090000e080123d123c001e0ac24000240822009000188800a08004b102cacc803855141c00c410001b714850c81ee08935a1000070806c08069df00e8b8801e08006fb0800727002ce5004e0802e3f00cb2080a23d79a4002879dba40044080281300b234808208003130396c080c29ce614009008032f906694c800c0800823009664803a08010872982f08036401934000c080127d02666480e40800b15005c4c800808d41d1000014806c0800287080028d036d65006608002f50668f08136081f3e50007bc846808012cd001e24835c08009a30021448006c8873000182524a0001008001510126c0801e782bec00060800463038b088014083189b000370802887c300004a939334005e08000d30a4cd0802002d5f00030,
  0xf28600166807bac00062568480066080155f07c59c80080801e0109689c82c2095238006008001331d84b88324080653f00696080621419ec02fe5daaa00002082d9850001f480180800eed0011d4803c08009f70060ac80060800655003a4880160be0d4005ab9554800080830929000758804e2d1ea40010144d2c0072026fb8015e0801051010d548004080010708001b7015a45007a08002bd013220801c3b3658002601e76c004e08003371c87008034268608008a080e1d100231c806801e184004e0783e80382080240b00d1dc8018bfc76c002a0808fd500b790805408008e90cd818802c08a7c81000070802e092ed401aa080148d000de081c208019ed0160748038080268f000d0c801e080007107b2f080fc223bc80028d1ec08000808002a10464d880300a771510000088010089c9130000a88018391068005c0809085001310801e081eb510011448054,
  0x804255005c888018080c6590001c8803c10fc5001be0800509004dd4801e0800617059668807208770b30000d4803408000592fa6fc80540df0ec01da08008e103ed90833002abd000f8080e2f3000580800a0809caf00467480329acb38001c08001b7031a1080180323a000080804a8f006710800a08025930017f4804408036310075bc803c096242100001480400808c2700522c825e084e400014090833100002880120800dc936a24480ba0800107080028100ff810018569c500046080074501f494800608254bf000288803202d10c00100800a3d10ff2c80aa080bc6f0038e0801208017cb037f3481d808010b1003cb483140b36840144080c919000e0c80a074be0c002a28fb4800540804859001560802c08015bb03e2a880d880e898002821b1d8000227af240004738aec007402c204005ac2a560000c3bb7680076080025f162b64805a4d73a8006c5ddad00038,
  0x800e7108e9ec80327ba1a80006080580300e5fc8006080263b01f13080fa0a1ff4000c0808fb70008dc8056081961b000e688064024210007208411df0000848078137c7c00500a0634002a13b5380018660c0800040803ee7000db0805663a46c00060802275008648807c3474600254080b0e90001e8841aa7e01c028e0804efb0051e8800c153d30000a0800443023c94805a080421903e058800e0afe9400220800223015678800208013df002a1c80460599e800360803d3f00ba3c801a441ad8001608000bf051bf4801a082e3b1000058800a08032cf024fe4809808001374e3ff4801e1e2288001c08003c70bf8e08084080808f0106f880140ca5d0001208062d700163480100800c734c30d4801a080092b01c5e880220800de515a44c803c080fc73000684804e0804505001e60800c080d01f00517880721c169400cc0815d6900023480125510b800b408002a10106808054,
  0x12ca2c00e00322540028080044f00612c8014080040700574c803407f224001808016e5008c0480740f094c023e0801b470686b880061000013080006b78abcd003c080804100cef480a208cc1000300800f67005cd08306080059900f8c482900cf97c002a080215b0016f0801e080062b00cc448076080c317000438818817f10800060e54cc00180801f97018f8c80060802fa500d490800c1a4b18000c1cfc40004e08dd8a9000014801602dc78001e080024b10989c80a2080169f081fa8803010000595948e8805c13072000b404953800103390780036085011f00006c8072257868024802ff3801d439aa3004f6089a6b700003c80d2080025134ddc080080dc9f000060f6b2c0046080480b01c9388044121810000a088101300006c802a08109630001388030029ad8001e083412100044480124044a8002a080142f052dac800208044510003b08022,
  0x52ee80003a080a63d0022a480ba0800cbb04e34880424740fc018628777801da48dd040024533a6c00261bd0400096081276300415c806a264b40032c0800251afa9d880160ed3fc0038081e62b000e6c8064038b2c008c071c0c01b0080289f000c4480ea115b08001c080015d118380803803d010011426f788000a0420fc001216ecf0005a20d48c000c36077400804f6bc400784646cc001e0800869015088809c27e180015a1192a40006081ede10003c08002080076d004bc4803a080011908002ef00dcc900c813611800161e656401f4081729900127c80580469ec0036080100f01162880e005f818006008ed48031e0802b55028dbc80d00f3a5c0086087ea910000208022a8597c001a456568009a080187f1770e4800e0a7a3e1000008808408005d50031f0807c7022580006,
  0x80011b080024106a6f900360ba51c004a85d4080046027d74007e08059750034e0801a40f2a40046080001324a8608026088fedb00004c802e08036310048d8805a457b3c00ce080046370d8e880dc0b71b006d8080094d4d0700804208047bf0011ac80ae789a2000440805a95016148800acbb434002606fc08000c0249a000721f9cb4000a244788002c08017e10030b0804c08000b3382c08805012a3d80018080bbb10006e8802a091aacd000014805408000ef08004fd020b9d0028080233509435c800e0804b0b000e00801808018c7003eb08076554a9c000e08110810050a8800a03e1cc00681ff5dc00283875dc011c0809deb0001b4825e0837e170003a0809c022ca8009c10ced0010208011d704526c8004081bfb5000714802008000615650b480180287240082d1c2500060080041b085e908150080014b00f690c002080631d0009f48006080185504d2408060,
  0x815c19000fdc80ac0803995000eac82d64edc5001ec081b4b7000168824c0bcc4000682590f000760ca314000c0804109034e3c802a08038c5002178805012fc88005808d0d80020080c5a7000538802488ff4000407ccd40000e0732ac00540c5bc630000048042080058101e59880480800713005f78807c0938877000030806008001a387bc7080540bb5180038224db8003608399730001b48012615f28002a08030c7000b9c802440243c002a083d0370000888048089bf89000068801e20e51c009c034f9400ee080129700112881b2080d0e7000e6c83ae2ef4d802700bfa38007208014bd001274802e02a8580054c4f2f0000608370c700018c8056080095924e878807e08001f30078dc8004d7304c00080800745c8dbcc80a8080250101354c801608008e1a8a9388024898920002a0ab8c4005a08004a30eb5788066080175d0063fc8012,
  0x80035f8d030080ce08013f3032adc807820a3dc008a1d7260028214259403a008001a30e145c8056701db000c408007559a6668805408002e7845340800629796c005c0813e370025ac8024080006108000e3030cd50028080222b0262bc800e027bf80012377d640028dd4fb4003c6bd6540048080ba55006d14814a0802a970a6a58800c080098901cda081440ddef8004a0805dfd000434800a080014b08008bf00b91100026ade6c005408076f10036dc800c02308c055e9d82b001e0319210000a2a963c00420354a800080802d65000e088006080a129008e24802e4066e000260ad8e4000c642c4c006ca52a64001623cc880018087c0a9000138802c088610002e5fceec001208000c11a7c90808408022f70006d8802c249590005a25dc2c00d24ebc08001808002591fc4c880100800257080026b009d39001808001df080041b00dd290062,
  0x800cfb03a93c838a02321000ae0801c5500217c825e08034af002548801c083c79f000600800601d6ac005c08c15770000148096797570004608006ad3c648c805408055e7002fac802608002b305737080100803aa9041b5080540800a3d2b9a2880509c02d8006a08009350207548018162d8c003c080138134125c800c053cc4003c447edc0482081680d000c2880160a05b40032080179501a2e8800408002ef01c68080967ed6ec003c0802ae30007d4830008003df028ddc806e08000c101d500800c0803037011018801c035a3000560801f1b0037ac802a0800107025990800a080040700666c8032080080500a898803008013070025b880ac0806a4b003480800e082541700016c807c9a611c002059671c00161b480000140b3ee75000008806408175850005708006037074008478a53c005005c5e4005a382c78004e0812d5100088c80b80c447c003ed301200190,
  0x80003d0817c88050080024b9d9ad8813c080028d080033b0203a1000e08037010060bc815a08065ff013470800c0b0988001408b9f0005a0c14011000004817e08016450031e0805408078610022c8809802c94800a005bba8005c4ea97000a2080cf0b000ddc806c01d914000c2594bc003a0805803024be88048080026508006d900b2f9023a0800e71000f6c80aa0800d4f0076d0808a08002e36b1fec8214080015b169f1481aa02c8800032080002f49744c805a1784c80028277158008469e49000200806785005630805849176000240802905000c48816243df0400ec080cd570005cc801e08009232a1f00801e01f21c0042538e40001e087e3730001248040080a83700020480384f2134002e0800a210b85d8801408005810bdf10805208000350615b4807e080024100ecd0800608027530c2f0480300807721004af480b4071244009c0809ebf0022a4801a123bb0003cac2f2800ea,
  0x1f058007c08f229d000030805608041ab0293a480180803afd02906c83e808005f30800679003bdd001a08013af051d70801e7bff440088080606b000924802cdce52c002208014991f7b988084080023b080041900ee2100480e085003621ee1ac000cd8061c0076080254f0008b8807e08016c3172fec810e0c273000600816d750004b0800e411e740024aa0ec4001c919ecc004a080017f010ac080480a59565000010801808004cf006580805e2526cc0032129fa000700801ec101398080300800dcd07fe6080da08000ad06e4ec8118080052f018aec80180800e7506809480806413bc01680c4102500000482820806641006418816e137c5c010223e23800160293c4003c080aceb000924801e5b1b98002a06dadc005a08001511999b080842c881800c80849d7b00006880040807bfd002310801e08006170052ec8048080570500c33c80b40582b4003202a4180040,
  0x7ece14004c15d3bc001e18b640001e19ca94000207f100016610127400b6080a475004898807604617c00182feee4000e080ee4f000d908018c497200012080023b010fcc8052080187d05e458800808faead00002880527d7ad4006007bc9c001a0edeb0003c04ab4800a6735a140716080210d05cb0080044b5e6800140804bad0011b0807c080096b2358d8805008016eb07eb988060080359b0176088082080534b000edc802a08002410094208012029664001841087400500838639000784800608009850056608040169b60001eb56dc4006608005ab044c5880247642b0006e023f1400ea0800dc70585a08028080048b0d30b080140506a800240824ec90000a0803a03f0cc001415dcfc000412c534000c082711300024c805408224a50000fc805a080e53f003018801a8fb60400360c4d980060,
  0x807879000a8481789aaacc001a6db35000180801edd003880809c0803a030071f8800408005e735bd4080ae08202c003c0801025001ddc804808007550020ac80421a452800d4080001d09f1d0804c0800599080079d0046f9002008014b11578b8801e0800dff11222c801e080092f063ce08018031ff00082080004305ececc080080130700b1ec81a20809f3b00106882e41351a0033c70b9b80010048f4800d208059b10051fc809c080048101cee4800824455c000c0800e6b09c5a4803a0ce9d0001e0801af3002eec804a39dac0002801d7f00066316a1c00da080074f18c8308138080023b26360080600800c91006a40804008006df13584080260803aeb001ad4801c08000b304a2a48044080336b067f648022085f83f000030802a03b2bc004e08039e501ea8080080ab1d0001c4c0b4800ec0801b7f002b6086160801a510ae80480ba063fc0002c088cb80016aac6640014,
  0x35f690000a0f0c8400020dd1f8000a0802c17001a04804a0812a37000250807824b2c00010080215b014460801208015170042e4801a08002dd35f258804c080013d08004a902661100a80804e17025860802a08593c50000b4801808001a300dbb4803608001cf012c908096080b5bb00ac5c80420801a6b0015c08146080024b802a14803a08026530051c081802b29c0005c0b0de9500000883fc8326f0020208008231463ac802a0802cdb0431e880a40800133080015101501100360587a400220800ab500bc408078d7f3d0001a080e2c9003bfc802a080285b0222b88064080154306900080140812497001838800c230ec0000a19ca34003c08016f9009864802a0800503007fe08042100001108000a711d5dd00302e731c003808019b1002d74802408004eb00373c81d403143c00a0082d47b000b648068081355300169c8046080a795000300800608009f50c981c805402f0f403ea0800bcb8849b8802608000add3e904804608013ed002ca080e6,
  0x2d2ac00066037134006c02d6fc0002ca8b98007e08023950039bc804022659c0030c2957400240214d4000e06e4b800160803b9b00ce948038080191500ca6c801608007ed0277508012696b1c00b41fc8cc054808045310133dc802e08000e908005bf02a3490002077f9c00520801f0f000e7082900801ab1004cd0800c08029110b0d38800a6acdf4001835e344001a08000bf58d5408004080036d24d90881aa080f5b1005c1c80200800dc90093c4801008000df053244804a080013708ef1080660845f7f0000a48018067d7400360812713001408800a0800dab009744801e220458001a7445a40022127ec0005c759208007e08001eb2ed9848046080006502418084ec0e026804044feaa000061bfc5c007c0800c07015a44802c98c2fc000c3dc42c000408007f734d64c803841998c00a80549bc002e5e1cb8008c,
  0x3d488000e161dac000408016db08df9c8030080004f92d894812008000830800655035b5d00fc080315d00227483f60800b6f0083d08008086960002a01c2bc003c080e72f0003c4804e0402c80012092b1c003408017c9005fac805608009d900d90080e208000ef080022d07bbdd01d00cdaec001e5829a0002201c56c003c26a81c0026080151701cf4880362edf2c0004080026b2c58cc800c06c1ec002a0488b8003001b378003208000c70638bc805a0801f85003200800c0c3718009c08360110001708006080a7b100025c804c0805ca700d1c480a808004690d998c80fe0800a630091c0853a04b884001c0800133080024b08a36d006e083d373000158802a0800a6107b7b480165928a800780800935074e08808a0d049400841f412401ac0805f7b007b5c804e0800a97006b3880100ecef8001208707f9000024800801b38c000c2b4eac001608006d30047a08030,
  0xd648bc0090080006b0313d4801208004a3030c0081b208000833c331482160b44d0014a1a360c0052080c5c3005a78801e080004905dd2c800c080095f4b2bbc801e0806c1900049880806e543801ec01b23001d41a74580162080a86d005dbc801008017ff002454800c0341c4002a08018fd00c4388030080017f0f01988024238b900006047c4c00300804f6700033c8012080006754d620804a0be2d4001c080485500054c800c08078d3000c54807e100001d080004776494100303242a0002a0801d2117ad2c801801f56c0008076b14001c02ea7c01b21cb1300042080033b080058f00de450064080063d00c15c80300800ce502a2348050c38ecc004608004b108004c70040f9007408038050016908040548910001408c64802143c32a0006c08002390e6e088092080460900ff5c8022081e407000ba08060448f20002c05fdb8000c0831f4f0000508058080103900dc808114,
  0xc04f00100080405d04d2b0800855d8600016080025f00cc24801808003b908c04c8168080009d080016f10035d03fc08006a100252c8014029d1c0024023c440046080c29f0003c0800223c474001c08003130102fc804408009a900d3b4800407698c002008004935058a4801801fa8400824543800060cb9040001a03e83c00225415480086080678100847480180886e85000034803c21d00c0030086b8b10001548046190578006205d4fc001605e8a8003001c30800b608c3b03000064814e08007cf1b0ab081582479a001ea0801c8d00716480b008000fb0140548306040720000a0808ad700113480060957c0001a0a7b0c002a0800337009e088142080144d007e3c8054080281b00291c8020080019107024c800c8782ac001c85875c0054114f3c001a080078b28e6a08040080e10100036080600800f95430da0802003a9a0002e,
  0x8028d9003174800201edb8001c080017b00b13080b417ab88005a0f3804000c099fc8100000c8066a59f3000687b212001da0804a1d03a2c480961c1a800102025d8c002808009e300ef4c8008169f64001030a2e40054053ab40114070f8c002607ffa0008208002e301a37c807411b8ac04aa08e1269000020801e08016d90c848c800c08540bb0000d4804c08095cf0021fc8048080154300162c80780aacc4008408142870001748056872a800028080230b01e2d0837401b21800ba054e0c002a596080002e065dcc00480b895c000c0801aab006c9c800207ede800180815c31001738804601df04008c081716d0000a4800c080483d0114048064022bb400120c6960000c08030cb0516a8803603f7d4005434fb6c002c0800c417d6b2480340801f1b006f0c8090080033d02f25c811a08160b10005a08338,
  0x8023e3002ed480b6697a600024080a39f001dd880b80802e0d06055882c60822507000f4c80a8080ff5b00073c807e01ff10000a080061f00441c80320804db100828880820832047000084812e08003971542588048021478005208003a900cffc8024034c74000e0800f0d00aea0801e080020b6be6fc804c03cb7c004e0824e110003f0801808020c5006a80818c080bfe1000888803c080013304de50801a082b0cd000194818a0843c090000d88014081efcb00008084a20cf5c400380809f05002bac80660800fa730f8008016080100300177c806e080215b01094881180524e80116080004308000a70fa48d0042c649580024080179b033d708072080120d00344c80042b2f9c0002080c4a50001a0802e0800043536d6c807208000ad030360800605cea4004e0804ce1000828809c0306c000180800ceb0160b0800208037c9006b44802a0d63880048080164f1a0fc8805408000df098c0080182eb1f000120815f3d0000dc80a0,
  0x80d9a500031080120805a130009a480160800071080008b02dc01002c0802c57023968802208059ff0032ac800c7e170400060801733006cc0803223b70c0246080457d0056b0806a08017770047ac83420800581bd352880067dbb5400140802a1d01538c802408007cf02ed44802405d584005e0813d93000a38801e08001af22c434801e0800df30c0f00801ed2d434002c02f6e400183f9d9c004608008154260f081b02cba1000f6da06c4001405cd8c00360897dad0000d080540801aab06f028800a9c8ea400ba01dca000063805a400180810b8b002a3c800e0be77800ac028b9000b40802b3f002aa880e008005950ce678801e0803a310006dc800436ca14001a02b0d0004208083dd000fdc800a08005c9011328803e47f2f4001602781002f40803653015c48800e0808ecf002f3c800608000e3a71700805277016c003828cacc01240801a2102c0c4800c,
  0x8014d50035c480a417914c001c1c52dc0030211fd400ea023ce802b47c82e00006080e915000b2c8036153a18001e080108728ecc480b40825c130001e480b2080076111f520800c68086800080800a8b0038088046b7ef3400a808005fb3ed7bc80480803095007c5c81b06d62fc00140fe0e4004e0804faf0004588070abe358005408012cd0c0060800e07c85c007e1d16f80004115740007a08037df000ff4800609b3c0002a08034af000d64800c01a3d40004053a3c003e12499000040803d2d001008807408001b10e2ea0803c677ed8005a083232300017c8640087670b00003c804a86d2200004080007f0800409029b690036080227f0606cc801e43a3d000020804efb01ac748028021a7400060801d6300d1108014032438005201b45c0024b49ec403800805afd014494802409cfbd1000014804e080055705c4888024,
  0x818d5700019c801618000110d548080980812e8700347081d2d1c064005c0800a97001c3481660802185000ee8805408000f122ab808030d124a000120800b2d0073d480020dda68000a2d2c4c0008080f0a900029c814a0803ee7005240802e332154003203a18000060e2b94001601e58800381522e802d6052c04023405ebd4001045981c0024085689f00003c801403f764020213a3100006088bf8500003c80962221f800140800e710aa690806c080c59b000cb8806607923400040800d7900375c800e0800fb3008e48808202d2dc00367acb3800440832137000050805801bba0001e1d538c002a080028d0188d080025541c4003442c30c006e20b0a800a68e4ff405120864fd5000098805e080e39f00057c801a05daa80018029a98003050fb180004371bb000680a32400082,
  0x800fa11c035080300708f0002c097088003002f84800700446e8003c05b5c000062680a400540800355052a7c8080080d3b1003814802aab30580006041f3c0016798c0000a208085d30018b4802402a06c003e08025270006f8803c06ea80002a505e2c005808029a10059648066147e700042b2c794003c3636fc005a080001308007bb0fd201000212818c021a0802b4f00c64883920801d3f08b95481e603a86802620801b470426e4800e0809f77000bc8801c080007f029c4080140802a6500968880100802897090b88801e080076d0e9eec802a0d4418003008113bd000a98802403b640001e1c4b140024080008305a7448026050ad0002408003730800493009db9005ad51a5c00280803e870358748086084b2e300006880e886bde8009e08006530026cc8096082b54f00052080de08007790ef7a482ec0802e19001584804a08027770017688006,
  0x19fa94001408005d50e4c5c80102306f40066053808003c08001190f5d9080c608007eb2cdef48098085c50f0000c480100801b37002d54808c5c965c01120801cf90132a883860823a0d00088c8004080011924af8c80660bb008002008006fb00d1c8800a0574ec001408001fd00cc14800c0857fc700032c806c0348bc004e064cd0000a0801b731410cc813e080026b347520805a0bb1c400360803277007e00805003b3e000580804c5700069080120861e4000e0800c91013130806a1dcd0c003e0889d2b0000a080ae080adcb00b56480b80801cf301274480200252ec0726089cd8000c0801241004ff0800602fa5c0010080079f049c5c800608058f900b29880bc1b6400000c3cae88003c042d10002803a7a0000e0825fa500010c801c08046cf00185480420801999003f788002080292300071c807c0818c4900027c802c031fdc001e0653980004,
  0x803cf1031ad8804608005a76adf4c801808695a10000548012080955f001f98810a0800ddb001484805a2529800090080004325a2a08096080102500210480dc0800abd001fbc804e080024b02ec2080267e52e400a0ba8d3c01280810ca900050c8532b6a960001805e6b000841227a80008080183502d838800615d16c004008004250127a4802c08070e5000304803463708c009c158a24004a0e23c0011e1219d4003c26198400bc08038e1000a7c8004048c5400200d81ac005a0800115098c48800a0807f3d0003b480560800aa93506d8801c080214900936080860800a6101bc1c805801e834015224cec000ae04d6bc038411c06c007008021a1031284800e0be5e0001e08085b70020fc80c402adec000e0800329007b80811808001a510bbd0800208142bb0004248016080031d04c260824c08010fd0053e880860805e750005a4807808008f500365c8028,
  0x802773004ca8807608002b39acc44809613b660002012d8a0002401c318001214e9cc00820f75f0004208024790e001c804a080acab007868802808000bf08001cf01eb2901620801421029d8483001d6d0c001808000bf02205c81d0083418f0000a481862d7858022608015c5000bac80420806f4d00d7e8801e083e31500015c80080807d45000d4c802a08194570006988042080009d131b7c808401beec000c096ff4004208326d7000050805208042b502850c803201f89800a608006792146ec801805934c0026080008b019a0080a82a0b9000ba50d574004c0800815005154800edd91f800780803761039748802203551401a60801253012cc880f008c3adf000028838822ccf8004202682c005008023dd001f7c800408b511d00006c80e62b2ee000f00800e7d0197c0805a08006a30199e480240800443bd81d48082080064101a7c080541cf2a800367f0d4c0002,
  0x273e400480800f0d06c72c8200875e3c014808003135cbf2c80e408005b3012a5c800808001190bbffc80340805da90052bc80120934d0d000018800208271a30000648064080003b08000974383fd0012090ad25000018812e08178510001cc80d6031fe001440800eed0901f880863aa03c0030784eac01ec440bcc03540805e310012f4805408005511a3ec480340c69e400480800419ddf2a4800808139bd00157c801c3c93cc00206d6c94000c081a0e7000f44803c9e110c002e08002c50077288014088af0003c087f74d000068802e4f92e4017a8bf09800300866b4b0000788036080025912ec94802408fd28f00003c805c0577fc00161325d0032408052ab004938823c080003daf9f1080be080096b276fb48122b77370000ac33b4c00080acbbc00280800083080011905307d001a080029509e398809615a8ac0022080161300ea18800208157c7000adc800c3251b400a2,
  0x8cc21500001c800a08008ef0054188014080c9bf0063a0800a08092ad00375c80ae08231d70005d0806e0a67140064080088310ca7c80020851f7f00006880045dbf4000480800fd30739b080200801e2f009a3080de097cdf100001c8018020ad40016649308000c98a240003c0801dc50037f8800c0440d0006e088a89b00013c801808002cf236ee4801608021e50043f88012460bfc00320e77f0002a1a372c00ee080003b0800043501e41017691fedc02d6021508004611b4f400840677dc002c080280d0027bc802e0805e6900a320803c057288004806acf80002036004006a7c560000b43924480158034fd801f203751c002aca3cf00072080092f00bc748018080050302cdc4801610f2f000260802e37001394800a0801fe1005bb0800608bdceb00009c8048193aac00721b0150003c05383800184531080066,
  0x26903800be63ff6c004a50f738002a0800ac100dd44803a0801d9900084080241ea998001e080035f3fdcec80fc080489b000d5c802c080204700091480e2080035b2364788242080121f012cf482820800c0b108920826a0a174c0066c5300000460285b40012080092500a6b0807a0a472c010e0802f27024a4080300219e0000a08002f904dd24800e06ddf000341582380006bc86bc00080807f190012bc807c022134004208055e70021f080540800ed501a6e8801208006f10303cc80200cfd1c000a148590003c0803071006858800c2a1800001e080062f0a32e480360809203002748802a0814699000fb4802c08012bf000e54808a0807075000878804c08000a708000e304e30100060b5c14001208002650065108012084da3100003c806c63cccc00480800509075c9c802a10f530001208028c1022e84802a08002e30d510886560c60c4000a08025f9000b28800e,
  0x805705002dc0800208000c505828c801c0b8fa400b03150140126944fd8007808017b9139898803c08002950190d080160d3e3c009e529178009c080ba17003b30811e08001c9080056500cf6d00d208469d90000f082c008001c90abf7080a6080017f080045500a80d01560353e8008a08019cf02358c800c0e1714000c08097930107f4805a02ac000042080016708003470177b500201abe64001e080092f004f00800a08003b9012b34801a0843add0002d8804c0827bbf000de0812008001f70d76a0800205813c0072081ee1d000868801e08dae1900002c80881e488400c20800137080018500c7b9005a041b1c02d6444de8043c15ec70002008001df08002ef01aef100280802a650012c080123fa5e4000e1e638000285bd190005a2c2b2400a20801b830f136880140574d0000a17b2fc001a0755f8004608068ef01818c801e2a5d00001e15a0a40104082e87f0004248012,
  0x8008bf001b74805a080163d00107080283c1620004408013f30013d8805808ebecb000018822a084d0c01960802f8102548881e6080031d2d28a48006799f500008100004f243dc08048030a700004362ef8001808005fb019968800208001af08003a1017d2d005e0800ec300f6d88054085af0100003080660800a5752623c80d20800ceb3ace6080c86f6a30003016081000064893d4000408016eb0244ec807a0344180036941d5c00281e13a4006ec38710003c035e180114200f3000c002be7002680a8ba000420801d090039548056080b5e7000410802a08a088300007c814808028f707d58c820048da9c001c080003d4ba2e4803039408c004804679400440814bb7000e14802a0800dfd7cdfa880580805623022e7881d008000f101d078801608020b90024e4801e080006b08001fd02ba110060060450004e8d6eac0002029db0000408019ed00abd88054,
  0x800b930020e4801c054294005c02deec00280795cc000e218a70004008000f11750b080328cbae400340ad64c0018b8b2c4003c100003bca485cc092081fbb3000208801c080038b058bc0801408007c303c6f8804c08016db00330080320ca694004c1685dc002a1518300024022c38006808024670026a88328086538009e257b34002a08024f5007148800a08005db3201cc8030080010f0144e4800c08003fb0066e4806e279d90005e08004930f5c34804a03a000020e0800dc902979c805a08034a50027f0801e3b6d9c001e0aaf58001a080397900044c800a0806a07011a30800c0807c6900031880ba1546ec00a208003cb222ea0804a03f1dc002e08000c705ca3082480821e930000e080180800101243910800408000a7080019104d65900800804e4f02cd5880180a3f280012061eec000a8d7c8000a223822400a80800101037d4c8104,
  0x8035b707f570801203e47c001c0800397017e148002084fb61000050804604ee1c00120804219028b60802a1dccac00180806a69001ca4809e08060730010608024484a48006401a67000f2baf11c00543d894c0018120fdc004c0829ef1000b3480560800b03576c5083042e9f08043a07495c00a0aa406c01320887ef90000f080120800565446c4c800e0803335002fb08006084dce30000f4802801d28c00b408069a300ebbc800c080025101e0b4800e0741680006080a58500076c8018030a7c003629bb50000c114f68008a0800b6f02f2f480101711d400ec08005090456648030080064700dd6c802812ad1c00fc02a24c003608009d90045788074dc40b0000a080adf9001fa480d40801ecb0056bc883a080ac27005480802208018b300de84803c04b27c00380802203000f4c806a03768000060807b5f014e7480ea029520001a,
  0x22d8f8001e08009853b0d848006080069d19ed8080480d083000380806b4100638081aa22b04c0078080059901fdbc80220801933005e08803205dfc40016080079d008688801e08002950ab144801e0800e090be7d08026080048101150c80223e0820002a23e01400360863a00164080221b0e1cb880b808009f7011b38822a0812f770025fc839a4588e000260802ce1000e54801c3512040012080017501ec1880246f50700006080021d647bd48026085b9a9000188801e0b4f340004080285d00177c8008080004f05c51c8046067908009808008e1a5e888807e5b25e400a608062ad012240804e083ccf70001bc803808001b703ec14805e080116f390b88802608004cd1d8db480c61cd320007c08008e9002478812e08072710053ec84d20804ded011118801408003d1080055100c281005a0800d2b458c0c80e808044a100092480d2080080502c538802051eea8002414bd5000660806193006644802a,
  0x8001c14b5dc0800c0801c330018a88006037344001e36d860009208357fd00076481c61ea2f0005008013ff001ab0800409670f5000018803e07090c064e08008e9005c508010036c30006c0e2788000c080f377002fa0805408000fb322098804a080089f0074b4802e09894d3000018813a0800d8b4c9774800a080058f014340803008002dd00e2e0804a04deac0012080aa9500078880700619f800240802cff003480801401a798006c244a80002e081192f0002dc812008004ebdae4dc804808043bd00426c8012080325902b710801a080b705004eec804c08098c300084c807208079ff001380804a0878f01000044801608033f1003e40802c08061c70002788006071a1c006a0812bd1000e888138080d7a100832880661492ec0176080c88d0001a0833608469f90002e4827a0800305041d0080c808027350035f0804e080181d224cbc801c03d374009e0802d6101a260800c0800a4936fd58803c2495f00004,
  0x1c6e000018080037100c090801a080092f0168f4808809b1cc0084286f8c00020800bb905c180803001f2a0006c062b8801260807c49000464813214c2880670221958014474b1100008080beb100212080120800751008344801008fb5d9000024807208002a500d1588018256ff8001e6eed4c000822444400660803feb00c05080064e073400181569d40024080e93300097c802805f4e4002401bbc4000808fbe4002808019ab000b6480020800a3d00f97080040803e6500bad8800608000530800095059d25003c24cedc00b00800c6d006bbc84e01a0c24023a0800d0f0596b0802401a69800a808025130008c880341cc2900026080052f18b114801e0802fe7007c7880ca0801b590f84cc8006380fb80020080dcd3001d988094080091d6f4c8080fc08296d10006d8804808009c7018888800608001250358a4801872b2ec0062ac75a8001c,
  0x8025ab01b9e4802408003fd048954803608051f50194d0801e34f9440006080ada1000d9880680802159000f5880600805cc9000e38806cc221c000100804db300bca08030080086901d7c083fc05f538010e020dcc002408000e902ae1c806e43cce8008e1179fc002a1f7cb800140805ebb007f70803c0266a8001008011e70567d8805a099b7c300000c801a0eca5000360800139082edc800c1d4b24002a08035650138c8800c120280005e08006d90d24bc812208000a7152380805e08008715185d480601b1dc400320cdd600048080038f004f1081fc0800fa300763880c86bb298004608dbac04dc059cfc00780829f69000074807008000df38c85c804208204290000f0801e080067f2417c4801802efbc0006080026b01b0a880da0800fb5002434800c08004cf01b814803608003290202c0802e53b0ec000c17388c003236e848002e83db7c0006,
  0xb33e4001e081a7d700064080b204c4f4001429a524013208005cb0066b082b808005030b5d6080225756f400bc08044090007dc80de02967800540217c0000a08024430592ec803608003550528c0800c025ae80036256464004208077a7005fb880300b7648004e78efc4007208003e50af2788102067a6402060801837002b4880c608d45bb00004c802e175c20002c08259370001e8807c490830008008000250c3910801e08004190110e4812c080463300049c80d002019c02e8087dcdd00002480920801d7d0ba098809c0800e4b0049f08004080f9770002888006080008b080017f020e45000e08002ef007e80803c22cfa80004080014b50610080c60800191050eec803c0801c4f02970c812e9481a0013619383c009e2564080270025e08001e08004550215cc8006080582b00343080460a26fc006608003018365c88026080123701104480c63479e002fe,
  0xb949ac00545af8ec00c61e4228000c080107b3ea1a08004090cff3000048806676c62c00a801eaec0018080bc3b00213c8078080036d244a1c8050080089b01b604800c0801ca302f69c8022143a60002408032b7026dd880180800e21240648801e17c8ec0132080217d00217880684383580022503784003006e1cc01ca14bd8003946591a8004e08000492f2b54803e06754000900800eed0b76e080ea54e404035e08000290800301081091005013ca5000900813643000850805e08002e300fe64801e08001910ae9788008080157d009ad8804608034550457a4803c80712c00088e441c000c08070510024f4801608000830800335029a310008085d2bf0000a080780802a73000cd080580800709654840805c5757380004ce3a00003808001e7013010803c080bc410003988040935478021608003b3cfcdec81b2080021d0a8ff8800c604750002e0800c83001734808c,
  0xa1a858048208001a5008dbc804283e5d00042080063d21a4e4805417da2400040ce5ec007408337190007b4817808010b1038bbc80441010d400060d427000223a4cf400200e6d340028080016106bf94802a14b4880050080f1210044688010022b4800cc2312100008039b2000129a60040018081fcaf001244804c0809bc50001d480cc0827f4d00039c806c080089f007cec808008065f3001a6c807c89f55c027836458c022e5a50c002505836e00060080030502d960801e08000b30bb224803e0803001015b48810ec50df4006a05965800d4080753d0068b08028915b4000a805943000500800869a3a230804c0950e800387a1cc8001c0801eef0164d0801a0802753002054807e033c2000300800a9761fb80801018ea600054081ae99000678806842e9180246593c44030608006a333fbf08192,
  0x7c79801123d8cb4000c083ebc000606a770000e73861c001c080c06d0001d4801a08007b5006938801808000830fd0b8804807509800545dcb8000045478a8005c21c0400004080015101c6c8803e0800c5f00448480ac081d34100026480420803dab000720803c08e6cbd00004882fc080026b04e41082140bc3e80204269940009808001f310d4108076080ff4d000294800e0411880012080f53500068c803408056e700333c80140803db503ac0c80062a9ce800367e80d400242cbb7c0090080094d2678e480229bfbb0014a09921c00201519cc00460800d0301257080c6093d24500000c8054291294007466b9ec002e08012b50cffd88012080065b00240c804e08032f3000ac880440b893000060256f40042080b80f004100801c080159b0100c8805c0801d8900631080c0695e3000520801139008244809c0a0b54028e,
  0x56afa800920800e27002714800631d4c8002e056bbc021202b9a8025c080e567006210801a08023d5004b8c80520802aeb0013c88188080021d042aa88046080063d00450c8054082be6d000084803c081154f002d2480f6081d6bf00015080440803df300b73880300800985071a98804e173494009ac43db8001e0800683c730ec8038094396900001c8028080c5d7003c9c81040803e8701234c80d8cd3d8c0276080035f004f4880221af5140078081246d003aec802c08011a74575348082594558004208018c703f24c800c0669cc005418d94400622a916000a808043c70007d080160a1fc7f00000c801208038c901a7c0801808002f90bd1b0801808008a50e2b60800e035204003c080161b2e1f14800a08001df119058804408004cf037a50817208000d3080069d02790d01f2080ba0700217880c20f7ad401f208000830800101076c0101d8094afdd00003081f419251800300801c8d14dfe880220802beb0b6ed48086,
  0x295448003c0801613017650814259f39401b80800949073e4c80d6080552700237080144d3cd8004c0801675000c30800c080181d0009488030109a280044cfb71000180801bd9011c00801c0b8128041c08001df010e108102080074500ad0c80ca0ad028001e08755e1000024806608035ef00525080081c8160004c0694c800780801d9500457880c808000a335efb880060914acd00002c80d608038ff02d930802c0feea8001c28ed80003008014bd046860815e0647cc001e0d29f8000a01ed8c004a0800b9b00d880804637de2c0024219b1c00660802f45050460802a0782dc01fe0a6bf000300c4950003635e2b402c60800f7f003038828808007db28aaf8804c2b8990005c08009fd1e4df88136157e6c002c0800a1300677c803608002b300716880280863d510000a8800e080158300fc8c801c080e22d0001a480480ec7e4001e,
  0x800f6b0335bc81860fbda0007008002f91eb040800c080016f08d468801e09ff1c900000c8030080917b007bfc805408003fb00a0bc82306b09440010080023b006cfc804e08006a3211a28807a39fdb4005808001d3ab2d6c807e08003b3131868807e08002699e988c826c0acc4c0136081069300499880a203efac00560283d8003615104c00460809f9100540080c008079b1004c80800809dff41000010801e02d8a400a60800af15ea5c880322dc194006093773c001808020470131bc805e08222c1000798801e08010790ea93c80080807f4b003b248040080062301f83c800e0807e4700529080e81e816002820800e590c92c4803e0baee0001e01d9bc00400800443004f148042080019907b120804e0a193401b8ddab14024c08043eb049bec80e408032cb02c194800c0800ae5009614801c08073610003b480360800d3f10f5d880800803d970004d88004080061f23d4b0808a0d971c010a,
  0x5cee78002a09798e5000024800202d95000b24cab2c007e0803a5b0041d08158080083f00ad6081480803be3039f3081ec080067902152882043675f0014a6486b400481bf594003c080040f0090248080235afc00660800c8900890880281ce0a800020fd5dc000c0801475000e548018055e44004ccc5d8402845c0674004808001e701c714800c08003ad0ff914809408003d700ea24800e08fc9650000208006080132d05396c800a080015d71e08080488d6810002008000c50278f08030081846700079080060804679000994803c0808ac1000344801608007c305136081940484780234080958900a0308028080001d080007f0d98c1025a0801f9100687480300812e23000ac4801613e48000980800f4f415570801031023000921e5c74000a036cd8006c0800481094c2080202456e000a6ab3bdc000e08038350008f88058080010701f4e8805008001e70f72c8807e,
  0x3c44800240800a61cf2000802e0d1ed4000e04cac80022bf23440020b8d3b400940cfb94002a327cd8002a080035f006fe4803008002f53521f48098084c94001e832148000a080949f0002dc800808106eb000c1c80640dfc14000801d8c4000a080059f021d98801a0294f4002208000e96ea8a080e605879c014207521000da0803f8b00041c802a5649880052080009508005fb01d0950026080292100fed880042ff5b000ae0231fc00245f7b1c004e3b3d9001f2080085300a08c83680f6d0c0042082dbe1000308805208013af1cdf7c802c30520400ba0816b7d000ed8801c0801d5d00207081d608019cf18755c807ec1a03800ae05525c001e8a4190000407426800ba0818ac7000354800e082905d000068804e57c8bc0052080560f0046f8805a7108bc002a2fb290001808001190152a0800c,
  0x355f2c000601a1d80062b784bc005a7a0a10001008003a9103b30802a08001df01c7648032138788002808000a308000e5346549000e068b5400242594b4005881a74c005041212c003c08000c50ac844807898674c002808039dd000aec8108080472f005cdc80ce04027000400f813003b601e9a40028080141b00116480120804be3001d10801408211270000c8800a0810f7b00021c802665a5480034080014b255a80805c080085959e658817e08143e100066c821808322ab00008c803008211df000e0c80163be890006808051110002c0808a03b674000a0800c1102b6f880d2080047f003b6480120801e2f03fed080181000007d97d608050026180004c080599900bce88008a89188000a32928c002a01d010000e0802051000964806a272b80000e080cc1d0007c48060080006b08001f318f93500d0080c473000a7480b604e36805fe08009c7005784822a,
  0x2a256400240801e89001c648078bfa4fc00169a16b8002a0b370c00300820b6f00021c80260f4778000c0808a850027b0804808002ef045ac0805a080bee7002704803408000df05c49c808aa094d000c8080042501a500804808002cf0294b0802e09ad1c00fe0ad291100000882f401adb001de0b0d6c001a1729400012690f440052080170f06e35880d8080279b0018d880840800eed00e340803e02a64c00220c420000a2023eec013a052ce80162081002b00561480ac075fe4002a0806a910004f880080808d5b008278800c0801a7d003910806608042070009f480065381080054080004f0e8150807e421d8c00360823de90007d8800a080009508003f10282250006cd4e9800300800337025e48800c38cd90001446bba800049ada0000386daa1001480800115015f0085c00d318000040819655000318805a080377f02d0248018,
  0x80401b02116c802208001912613c081ac088c4a700002881e42b5ba0000e0800fbb002024806a08002ef038a3080b0086a8eb00005080580800dab0028e080a40803571080f38803c349ee00006080116300344c806408001a508001e7011965005009385e100001c800c080036d080037101778d001c0802a5f000f848036080095f016c50803c080addb0001f88030035fe800ea0800a21059ab481bc03747c0020039c4c00480800e27002edc800c0812365000d6c801e020f18016c08008ef295c5081400807d5900f0b0805408003d7198448805808000f1288b88810837ff6800f811e708004c0869949000060800c0801c8b1dad088002061a24004e080038b1f7548800a01b42c004a080025105bfc0803610876c003609fed7300000880420d20d4005e08d6c5500001882cc04be5001cc0814e9d0006a8800e080432700d49c8094081bdc00081498540118080ebdf000e648132609b1000600800047285ff08002,
  0x8002ef007f7c80c41112dc000808001f30828f4801e020bd8007008007136692e8803c0988500018080035503ff008012b7084c00440330f4001e044bd8007006469800ced533dc002e02f0400018080235100fb10801a8f8f3400644d2be400360fa51800426ef69401344aa33402401ee20c0052080b53f000f7880a20ada5403f20800f1733f430828c080010d020c5880360801a0305dd8c8006025b600024054df80012080b50d00603c80020800cc732fe10800a0800b930060cc802616f1f000420854c4900029c800a08001752b4538801a55d71400120800347023f20801e02f3cc00280806c5f0004a480781c5564002a08001b108001f709a83100d4040378000a036954015e15edb800e41800007ccc3b080d218bc4402a0080092383707480d0031704000e6e8c70001052e0900026,
  0x80238f00078c8098080366d0077ec800c080319f00298c802e080002508001010eee01001e080013d13eedc80a408005d101225481240bd954004e088f9e1000108805c080031d901a2080b402346802f89b7e2803e6394cb4000a485fe800300802f090a4268809e0802ea3073b8c80ac080289700fb0480140801367009e8480041805dc00080813ab700072480760800a97006888803c080c4370020d080986f4720002808006fb162390803208004a900c3a48006526ee0005e080033d0076148060481e84002a080020901509080540800e17054b58806e235f6c002e08026650577b0805a0800e871dae34800808019fd00df4c800608026050098e080228bda54023c09d748500001480dc59f484030e0803307001970830c0800653135568802449e970003c08005930048b880962fe81c00100a9f81b00000c802c0804a3900343c800a080cdfd000a80802a08004bd03a23c802a09a968001e021bdc0020,
  0x80763f001a2081fc0b0bf800da07d0cc0034080221b089f1c801408019ed02948c801208010bb45068080400e700000440e9d68001e7a2a240034080539500d5e483a4080051b0128b4800608001cd010b80800a080018d19530c80a4a6d5cc003a08039bf055770807e26e734001e080008304cb4880240b48d00006b56cec006c0aa2ec0020081544f00010480a20800c5b023ab880104f1fb8001e08002cf00ab3c807a363f5800d057bb68007428bdd000b8080033b080075500768102d6521b8c0008b8dcbc0012080163d106c60800408000ad6c7b4880380804bbb006ec880ee151fa4000e023350002a18bb1c034e19d0c00030168c20001008000e30917408150080038b08006850097e10008238e7000460a9458300000c80060804ecd00a3088006080075101020c8012058f68002aad145c006208015cd00f9d0800c4b3f98003a,
  0x800fa33a7fc080420801ad70017d4814808263f3000114810408587400b404a78c01ae08000e3080010d54a021001e02370c000e7ceff80016080c1010002c4802c0801877001274802e080108701b978804e0831e9500033c810e0803d9700a17080bc0803af30006b881560565c4001608aa321000060808623e8a40018085f79700002c83c004cb3400fc0800c6d347a7c80100803143000564808a53bb480006081f6970004bc80060907e0000e1536ac004e53f038000a080410b00117c805c08066b90012448004a8b91c00ea0266400030087d20000c087817b00010880140801c4f1863a0838e36b73c00b0783434000a08006f70114f080180802f6f004860802a0803437003b7c8006043080006c080a29b0079f880020800139028fb4801c08139eb0006e4801a13f98800a605b0a4019208002d7b6ea28800c0800c11007bf0800841ea2000ba0666dc0126,
  0x95ffc4003e080049d2f3020801c0801529004d58804a0f547c001008002570099fc803202639000160a770c0032bf638000060803217004a54801e028cd8002208001c11737b48146147e0802460804f6d00035c81fe01e46000d60614ac00c8082b883000c148046114768000e08008ad60b98c807208029d5000fe8802e2d8b5c000208035810396988016080022d19fddc82d6043f2000a2080a03f00099c80180812a4f0012b480a42312cc0004020f4c0014080b50f0001b4800a0800cc701fda0805671a2e400360804bf1000748803408000c7080025701f3e100c2045ee40064080066502793c827c080b63300017480f06a6d7c000e0892471000020803408004270127c880320230b4002a8f450000340eef68004408002cf100430801e291604004e08000d3b6e658806ca2e56000be2a513c002a08011c30829b0803606b91c0032,
  0x80127d03b9e8805408103e10010508072968424002a0801aff00f70880360809f430076a4800e080004f0800199546a31001608026b300792c803c074c34000c080013917fed480600802b9702e9bc8006085a781000138800609a434002aba2a1800080800d812364c882bc08012c1051ae0818008022850b56e0833c19c24800382f6e780072a52f8c00060800de50c13e880060803491000ae48004069fcc001808fc0400200801471001bd4804e086b7a3000068804c080034708003c700ff91003c1d7f48000c18c5400008046f1000d8080a673001100801e42037c00580802c17002f3480ba080004f1acb20804a0804e530012bc80420801f97089018805e080a0d9006bdc8050080089f11296c81500844ebb0003dc800a07d14800fe3f04ac00d0d2f1a4022e0803401007380802008000890427c08096080062302cac4806cd5f61c00e8080062f011634826a0808b930016688096080009d020d848048,
  0x4154c002e2a5e380038080c103000b0882d007ecc800d6083aeb500024c82be08027a7000ff0802a71529c005c08b8c750000a4803c1d0744000408004a90259d4803e0804555013f88810e2f68cc00ac08002a50a841480a808013bb20b494801e08021af0deaf8805a617f4c00c20414d00006bf9654003c0ee69c00340801d3507b2f48056146ea800067d49f4004208338990000c880043a89c0004a08046c70272d4809c080357d000aac805e0801b371e766881460801387018be484141ac6d4003c021d4c007c08057230004a4801a026ce00066a71fac006408007c940239c80962fa8a0003208f802d00001481da1c02f8000611cccc002a01c3a8005a08052a500364480100800a7f106efc80500800f4d05432c800a080529700066080aa135ab4001608006cd00b5e0804e0863115000054800e0809469000268803ab216dc001e,
  0xb082c000ea6887640008260354002a080179f076c18806008126890027c8801608069df021c3c8002dad5780016743334000e57059000ea03d27c00b44f1df4001208006f72a11b080520bd21c0038046ff4009a08021c10041b8800c0866dc10001508012081875d0002c4802408042b501047c803608017a50024a880060800133080016f0dec85005608440000ae515ffc00349a5f24003eac3ac000c60800185537d84825008159cb001efc8452080051501c910815a080006102909480d801e4740008080260b01222c80181cfb44001c0805dc1000564800e08001851afff880102f965800440800b5700ab50801813576000060800239057c5c801608175270008e8805010000473537e8801e08eb0db00001480520806d27000b58807810c398003c0800c9d5dae00807453e5e80006080010f03f964804c080035bb18424802a088069b000060804825c1100026,
  0x685060001209a1a40036c89990005a065f3c0006cbcb30002e08038d500804c80e608002f901ef3880dc08046a900e430818c01c728003c080008b08000e5a2576101bc019e7800120991bc00020801f0d0dab008004080044500346880380662f8004605d5c400320562a8002408066410129d0808e0a39a4006e097b6800a203853c00d2222b9000362c21b40046080015b3fafc881bc080048b004e008038080405d001eb080364fccb4001e08658cf000218802408001a500f7a0802808004ffd55cd08036431fdc001405e4a4002a0805fa100717880360a060c016008029690d0d7c80080805a3b00076480a208002770275d880341ea38000ce08001b703818c8070080125f0362048050080431f0004c4807c08007eb013c448488080265900179c800a08009490669a8806808006f1012c38805408183b90001f08006080900d00110c807828bc7c000a,
  0x4fc398007a08058150007e480de0853a1300003880fa080038b171bf480de01b8880330080c4cf00034881c20800107089364800201c6a000060800e7100227c80c0dda46400360806521018a28805a04ad5c002e3789a8000c0801ebb02520080980480b00030332870004e022f24001c255d740054080b3e10013a48024081d66f00009c8092062e4800e408001390112c080c039a840000616eb440048082402f00009480e8080eb61005e8c81580facfc00600d3bc400360be1a8000c08055fd0173e08096080002f0e48a4801ecf7ee8003c081dee5000a00805808032b3001e90808c956638020a3cd0ac011808000c55a15cc8180083639b000234815c0800617032acc80ba08012b501c518800cb1f5d000540800bfb0889388060babc88006e080007108000f11fbe550016075b4000d2c01254005c38736400300801ab9000cdc8012,
  0x806079000bcc8046080143b2f44c88048a7f65800140d76b000d808036e3002f0080be0896b3900009c808608045af014b58802a0487540012080c2ff00040080240802e5b00069880180800e171f0f588042b5d2dc001e08008f52897a8800447cf4000260802e07057a6c80120a08d0002a02867c00ac081eeff0011ac800608dd6b1000018801e0801bd702a6e4808c08005d10078348072080017b00c020800c08025cf009f08801e080151700f6c4806408001cd0192848050100004925252c8012081fdb300008082a002aa400024080169f00d04880940803c0d0141f080382579e0000602362c00fab5b4e000080800a9f006530802208003ad558f9c807403227c00b4d983dc02ca081ce470005f8814208007c90f144c807e08001cdaf2be8801208000a3080029502e7c5001e08b8a17000018801401c0a00040084b0a10004208014753458002a284b04000a061bf000180800dd308ca60803c,
  0x1b67400160be230018e18e6bc017e963318008c084d4730000a080042f9a4800c208026c300316c800ac59280004a080283f0028ac8046086700300006080421b28a400d40804d4100206c802805fab4002608b9435000058810037cc980050080004909ec4881e00872ebf00003882160b2684000c0abaf400220805e21000450811414d8b800483bf5c8002a4414440018080df5b00078c8002080094d31e11080360803d430017bc800a08a870005a085d3400500812b6b0021dc821a0919e5d000018802a02421c000e080972b000e1880e2080e9d70003548030080010f034c2c807e6f9648003e08000710240a480160855bfd000210800603714c007a080044306cf70801e0801a23172b7c804e082588b000088819c08064c9000960832adb845401b60802221001e60804224e07c0044b4747400240803e65002104800a0809881000ee88002,
  0x8009c739404c801cc8e974002061045c000404d994001422f8c4002a0800ac1032c30803a0254dc0216080015d080022d0109b1026a0804c0703ac8c80320801d9501295880660805e4900155c800a07b79800b07e2678005204dbd40098080298700520c800c0807295000284807e080006502b9d080300800f0d0bb1b0801801c7c0006c080316109c0688004032160000e080091d0476cc8010c5d3b4001eab8328004a0829ac100007c802a08001bbafa000804801f490005a11891c00840806b2701d44c801c07fb6c000208045ef0019e8802e089b47100003c80180801b8301527c81520d00b801502b779803480801e4f114f3880280e95c8003e080040f013e5c80a008000f1016134808408001eb080029305ac8500c006368401b82716b4004ca08f84002c0447a400061a0108001642bf6400060809eb3006060801808001cf03a530801a,
  0x45e4e8001c084362b0001b080b00a1dc1f000010818605f9e400ba06dbb001aa0806c7300240481740800f4f008c548006081a9d50007b88016d0e77400620e1ae8002208000c53edb4c803e01db1800040805639000f908020080a8d70030708082a7d7bc002028c58c003407a61c0054080013302c52c811a08000bf016788801209d6fef00000c8060480654031e080835d0022c880920800923002014800a08023ad0ae570801a0801cf900254c803621c83001180e8f2003902aa800011ac8d5dc001e0800a8b045030802408028bb008118801aa8251c0088047964009e0803f41041768800608164650005ec802404e764006c19f754000608001cf08003df0350f100220800d8586cb14802c27e054001c2334e4000810b35c0172080360700334884802b1e980020092d82f0000388030086f037000028803c080068500d750806c080028d01afc88006,
  0x8004bd41766c80140f3c1c005803684c000608016db005aa8802c080243d0262c080280812ca100291080300b3b5000183ad8e0001208114610004a480aa0823837000538807608002e7008a84800e080bd1d0009e0804c6792d8020c08000e904d0b08004080011b9c5028803609ba84010408059f300148482922bbe7000140800f6701448880840d4f2002d00805bb1003f4080100a94a000140803ba700140880100819bfb0009a8803808000a3145e38808a0800e950c7c3c8016597c480002b56cac001008009778952cc805409b7fc00da0978880102038bfc015a0814093000f308120087a2f700009080240340c8004a4667e400340800239090c3c805a025638007401c25000460804a2304635c803c0800049080010157b3f500aa080cae50002a8800408d5635000030800661416c003e08009490042e8801c0800f5b2b7af080260931b3700001c8214081123f0001a4804a,
  0x803871000f70803609995c001e0230480094117240000e0805567000b8480120802813001280801c7075380048080005905a9188074080015100fbf080048f044800e6080112700af6c805aa22f7800960294bc003a0801697021b888036080f8ab000444803c258ccc00440800de500e8b4826208004c1013cc882be0a97dd300000c809203572800541f7210017208001b101ef84805401cf4400b6080025708006df009089002a08005ab7fef4c8094080004908000651307f501a60800199080022302d8f1004605fbbc00080807ce5018d94802a0800a3d148580800c01b9f8001008001f300dbd88084080017b080037701f1410044080014b08001af19d369001c0801dd70d998080480801b6507cbf0804e02355c0122456b30001ed556b40022082ae5d00039080bc08171f5000c5882be05aee402620807e35003ca8802a0b66f4015e08003a10160e880300322e801b032ce88002402c2400022,
  0x80035b033ec4803808006a100dbac804003cb9400140280ac00ba07c0e800062ca05c0010081c1db00012c80300abc6c00140800dc9003334800a08005ad3f5850800c12b08800021bbf54003c0800c89017284803c4372fc005808000530800167232ddd02d011afe400f008103bb0002948098080119b00320c80a6080811d01009883d808002dd009af8800c08000fb04f4d0806c40d4a800de08006853a04f4801e062a0000080821c85000130802457f18800180802beb0028d8803c08001370149008048026150009040a69000188c5e200024406a180046207a2c002c3b203c0012371950000a0800b29002544804406181c005e0800fad0013f8804408000e32fdaf08096085f69900008c82d41f260c01b80b313400be0810aa5001230804e900a2c00260803f0d042ec88046080009508001df01e3fd00c80800db731699c8046084f54d0001e08008,
  0x1f5d3c005401a1dc001e08000a308000b309ce6900040829f4b000240802a0800ce300b01c80181db65c0072082a1e70001f8803e4bb23c001c0872881000024800608016a902bf38811c08033f100a6a08016081c23b001794803c08058df0079bc80e401c6d4002a0344a0006008000e90dc6e0815e02cefc03960803857000cc88180080007102e958803c08004451b110080b2080068315fdec80a21fdfe80008120b38007c09236e500003080180803e8704482080380801a69103730813201f4b4003a080017bc82db880140800e170022f0803408028d9017fe880024962640028080179f005454804808002c500f0fc809c080bb3d00459c80484256dc004ebbda0000200800cbb28054080281f36b000420da544025408013810577cc861227502000181c465000280801069571620808a0510cc005408087dd007e3c8012080055d0c45c0802428d988000e13cd0c00dc,
  0x8000a3056304803008016e50021b4801e2e30500002080090559561c80463d5d8000360802e3f05f4cc8038034b2c000aa6ef3000089ba980008a08030ef0384dc8012029d6804602a7c38012e939d9c001c0801475001b3c800c02295c001e08002e30090608014080b449000488800c08078a10002e0801e058f3c000ad5d890006c134e0800cc07a460006802f6f000360899b95000074800608011d70b4ea8807e1d7ab4004608030d7001cb0804e080240b00132c80260801d390011f8808a6e0494004208003f599fc1080360800b9b00400480a60e3a78023008002930099f884ec1ffde0001208013df3e54d480282ef07400060809ca3000420801a081503d0002cc805808183cd000d148030047a54001208052e502314880240802a9700def0809e08000839fd9e4807e128cd8001005b668002c745e800078038fb00132,
  0x8000290800089127ec500160800a81003858812c08031ed001140805c081f10f000958812a045b4c006e0807e55002f1880c4082cf2f00009080cc08058730052c8802adda12c01222826e001de04bf5400ce080017b2476b8823208018770042cc8032080010f029680805a9525f40034b915640030083760100030c802c08086b30002fc8006086044f0000a0808a0800cf700412c8232048dc8003e0648bc0048040a84005808000b503a9ec8024085e2370001148068048bbc0100080221b0019448006074d48002408000b3020d00800c080824f012bb880802c1668012cd00570021c2686580096080bfad00026c8082083215f0003488018062478002c1ee5a00016080051500846c805a0804133007440801206993c0018457c14005a057b28001e080c61300309c80320800a39028c18809c03e32000f6081bacd000194803a3319800204080aba7002ad881e6,
  0x9f05230000088004080025100c9308038080016700f0e08042080081506dfc4802208005cb06be08805a08005ad1047fc8038080006105a49c801c0cd98c0066b3853001380827ed70000c08080080ac8b001f40803c0809c67008548803017ec28000c08005e7002990801208071ef001904805e03e970002a080037302f6f480181d65ec005408000df3a644c8042080098f0bb140801a0882ec00b80236c402d2082b1d700011881dacd41bc0004046c7400360a425000380800269020de0800c464d58000c0800595003370803408006ad0071b8801205ff1c02300840ea300025c838a08007eb050cf0800c0837a950002f8806c086f4070001c0800ab524a40006080422f037020803608ec1400540800a6f06d92c801e2b27b0002a0814435001a4c801e08009fd523ec08008024430003a01d04c000e0808d29007d20804c082121100007880841359000060dcf740003e,
  0xda13100088114360015c0801c45042528800208233b30004c4867208091f10008c0805e0800eb100122480060801a690a77d8801e0806f8f0055148026c8cb30001808a7edf000040804606fcb40014745e04009617a920003a0822f090004ec806208000ef03c0f8800a4c98e4005005bb340022080075107aaf08030080006d04ab5080860809e5100040480e22000003ba7c00c03e4b0fa4013c066ce4000c0800abd006f5480080bd590d000004804008000291f7bbc8030544584001408001a508001c903c8fd00040826ef100023480540c1524004aa275c8002411cf3000ca0800ce50203dc850c08002e3007b94801608028610a63988396044c04000c303aec000e08001cd18cfe8803c4a2c6000180800f25001c9080342d4c08000e080bacb001d44800a081174f001a2880240ba6f0005408151450001c880aa09afb40048da4094003408153af00141c8002,
  0x42614008849382400680752e4007808132eb00190c801e08146650005a880460a8208300000c8012827b08005c080227f014120809c08156f1000758800a080a5e9003bc480300816ebf001ac4801e080326f00e238801aa5dc7c00280801147007cbc801a09e0c0000c0823f090002488024031360000608078850052848090080df01000e8480dc0702fc005c084757f00015480180b5bac009c34d5b400f4080025107782c847032afdc0304082dd9100005480060b85000014083e083000058809a08000b303f42c80480a6fec001e024e58000e831a9c00100592bc003208000a30630c88058863988006208008c300305c805e0800683b02fc8800808085eb002d5880780800a7f01c8f8802e080152502be3c805a08185f9001ff8800632a89400381927c4000408001bb00d80c803208e6f0013008086170001b0803c080758b0082988056033a64010e,
  0x1235b800260801b55005fd480040813747000c9c8008080018d4ca32480582f0d54003e2d6388000408011fb069fc08036080032b010ecc8056080e5cf000188806408035bf0010208150da6c4001ec0ec9b80098b14a38017a0846909000044852e0804ee90018f8804c188f100036080a80b00138c804208003590043208056080007f0abe3c8036080146f0065d880100800191090fd8801e061b0c005076e29c003a0811b1300073880500803fe90008c88066038a2c0066370060000a080001f080055d09b395002a0804193002808803808001af00c3c8800a2758440012080003b08000e5cf78f10042080044f0d15bc803c13cc8c009008007ed00957c800e0800293006358804603e664000234afd800040800641094ec08038080144d019bd08006ae3db40046080c4eb001338806608001f3080021d05cfad0104031a2c00fa0809025005130839008080ad00333082c00267b0005202db04002c,
  0x7cfdc40006200aa8006c0f6ba0003c0812c01001218802427db600054080025f007c08800c6d6e60007838e9b0000c08033fd00e4188032080096b00244480120800cb3007d50804086abd000780809c2f001560800e08008ef00f66480340800de50015548062080004f1aab68801008006559734288032080df13006c8c80be06a6380030485ad8003e080560b006cc4800ac36f480060080315d001ba88012080007f05b5248060485a8400a80800aab022cbc8110026e4c01da0843fd90003e0876e28bc5c0046029388003e269924000a0800959054378800801b7880016080d60300296480020805917004928800a1683b4001e0806bef017658800608004194814948030080152b18a404800c080014b0132cc809e0a4a95b000008801008004430bcb98801408018a7004c10806a0d7dfc000e1b5de0004208024d902f29c801608005d5003e708002082ee25000254806a,
  0x8142bb00069c80a8c1167c000808001a3725f74804027480c005405202c000e08006d900f8808028080c839000990805c0800313044f08802802bc6800240d4ee0000e9372340064a64de4005601bcb002f2131c04048e081fc870009108028a4f100000c0800c25085ff8801aa2ad0c00460800fd94821d8802c0800b5d0019d0801c0804459000348801208017bf08af3c80e609dec85000008802a252b8c0018081eff7000ae4805a080263b002050806a0802737002724800e1d66800078080adf30027d0803608003e50d7f5480fa080050301f2f0802a047d24006608001af080035f04233100c8080402503fb80819c08006fb2bdaa8800e674f2c0024080e09f000844809608023b102985880420f5564001627ac38006e1d0bf403e4080103d2410248022914b2000260d5bec01868e75d80064086100000802e67001420803c0d00a26c8054,
  0x3554c8001c08000531ce840809802b7b0002221030c006e080a4cb0011f0802201a85c00320dc138009c08016ed001cf0807008295b70002d081ec0809e4700370880560792c400401ec2ac03e004c59400a0080061700383482840c442c000c0807f1300fe9c804808a1a2f00009480300299140034840b6400208fa3ec006410cf44000808165130004fc80060803c65024c1080400800c1102079080240810777001ed88018101568002a273fcc004a2bfcd000362d66d40006080a6b5001058805a08024af07fd24805a02aa70002408005f303b6a881d2074cac001e080079f003408801e02d5dc0030339d2c06266d60c002a047a580005403c9c800040802e1f029f10800804aec00058296eb00002080004f0350d4802201cb18001e0e7e1c00123fd3c8003801d248006a,
  0x3bb54c00241f4aec00040809095008acc802a737c1000140956c8002a08019ed002f74811e08f98d7000018800208030a3001e1480ca318b400032284b7c0006080042d059090802208ae4d500002480600800dc903d104809208008f5279158813c08100e1002a308062084db0300005c8022082d28008a080739f018eac80c203ded002042b1df8010c08000950570f0809008a2719000030810a0800ffd3cf92c802808003fb17634c8002c3b7e8000408006df03de608050083784f000340802402b6d80070292ba800240801b4f06bbb0802a089724003e028c0000ca029064004a081df810002488036080e5a3000ee4854608002ef026060812a08005290049d48170ba2d140046080063d11eb60800c08009f50ae768801805f56800140829300054bd4ee80084297700007817e5d000220805fd50004a4800e0800293025a5080040cbe380098,
  0x8002690095d080b60d1c84003c1c561400100bd5c400180292bc00240800cfb005d0c81100af54c00d001e03c028422364c0180022ea4013208523b700003880100803941027a38806e0808a6d004e34801e080028d773cb08012bd4e140042081116d000158801c0804a570239d0803803dca000dc0c1cf801260abeedd00000c8012088974d00007880121f5384002008005db008d2c800408006b9090ce4801209e7a8006c08006fb9c4b9080a80804d1b015a80839c0800b2d4d5908801408001d308002650758e100060801327003434803608080cb00e108800a080a0b5003e7c80a802b674004e0800a8b003528805604a62c0064ad75f400303263f4005a0800373006f60806281bd3400360800449005710805e080011501c7f4805c080013d080028302eb1d0112be9548024e0806d250006ac801c07ba44003e08006f1126fc880420a6874007008000b5117c6c8038,
  0x8000b5080032b02e7ad007a080022d16688080660dec6400b20800511217bf0810a080495501a41c80fc16c2f4018447a45c003c01a1b4003e0af988000cb49170006c32e17800ac120300003808f07e7000010807008012d10b9af080a208011a104e8ac800c080c37f000174808c25366c00ea216ea8021c08d4efd00007080ca040efc00ae0801bd902fac0808004814001602d6d80002c46a108000a080037700804c80147ec5e400540800ae704aaac8028081082f00054c8008080f881000a3c803a53931000d208063c10047dc8054083aad5000054801e05698800a8330b58015e9c74e401620804c0d005b78806a0807b35000b7c80fc080392902bf2c808408000c5080016f079ca501346b41040082080083f036c488002d01bf4003a080405d0586e080620801c2b023a64803499d314003e6bc008002e53a00c0026080388f0365908040,
  0xb036900024138b38000408003c738028080120b2df400a80543fc00382536dc00762bc95000060800b650fc54c81b8080add100046c819601d0b8019812691800124972bc001e0703c800b608007570073f480304b72ec00466b95e0002c08007735117c883d8080189d005db8802408005930b5930801c0801bd703da2880ce0801b651676a480400801b2f0526bc806e0805b4b00742080646ba49800060266dc0018095fdc006201fc48005210463400141027e4007808001b7008474817a0800b4754a448805a0806887000ba4804697240800540651c00006480f6c013449184c0112036cd800120ddc34010e0803ec300520882ac080481d0105f081ac08a44af000098800a0fc654006005ba64000e08023330626c8809c25b950002a170ee4000408003df68592c80246a953c003c,
  0x1cb9a00010056b80002a0434dc00780801871017ba4800608002f9019e30803e08028210012ac8004c2445c001e097a10001a01a28401740828aa7000e3c80f016a27c00fa01a58000140800f4f01310886b415c490001e78638c00101ab3d400060802a4f001338802608011f504f52c8010134484005a08036d1006a38809e0ea3f4003c0801d0900c11c80a6080160f0a4e68801a080008bcd98ac803c2898a4000a0834ca90000a8801e0802ea300906c8056080033b0805c0802a94b9ec00b42149e4001008003b904d6c4801e6c48180054033f00000c080187d00aab8801e068d5400920808c9f0002a8801616ab2c0246080725500ae9081bcbc36e8003e0808fb3001a5482c8080023336543c81e8036484006603cd30002a08011fb0019fc8024080121f0018c4801c0aaa6e500000c803e08000a3acca60801e080010f080058102966d002a,
  0x23d68004253401c06c408011a500165c803c46467c000c08657ad0000fc801a0810b250006b8808402e790007808000ad02aec0800c021e68001008007d3243d08804e08001af00e33480320826a8006408003a1b319c0802a06561c0036080001125a70081f405b408002e1fd4fc0014088a9d1000064801c08000f10b98bc802a080078b7839a880540800d2b004b60803652d34c0002120070002a0801253000c74801608002390074d0800e08046090007548010080356f00087c80080801a930498d48024080568f0004cc80fa0804937000b588066083172100012c803007b7ec00560805297005ef0863008136e5000d3080240636e801a40803e63021ce081140801993002af88036022a14006a0800463006798801e08243b30004ec801202e008001a0800fe92c440c805e08000a3037cc8803c28e3900018080015d10704080324d9adc003c0ce17c00a00847e1f0000848002,
  0x1387c40040034b24004e0800115091e188008080003b04b84880720c2b1c009a08006df0035d0802c0806e7b000ef880a808006fb4b61a88016052d7c00ce0a6dc0002830c0300002049e94000403c96c00084163d4004201e290003408001f30080e88012368c040006080013d3afc3880060800a670187a480bc080151f0015dc80060d166800460802d430032f4804a0801bd901002880b808000b508001b7032809089a1f41e400180804c0100b94c8036080009d0776588002080648500d0e4800a08006f100a770805457ec28001408005fb02cc6080100800e8f0624c0803208000530660a4805a0802285022168802e4247940020057d24004808198910017cc801209f248000601d87c00cc01e9f40066d49f48001008001f72a49c8805c817e700012080161900116c80a8268474008208086a50001f88066080007f080014b01e29501d608016d3002da080cc,
  0x80076101c0fc802a0800e5711aa00808405b528002e0fdaac005c080451100e414803a080114722e75080182bb6c00062059f140010080796700426c8096080028d030f90802a080006b0738fc805a048378004a21cc6400061b2a880036080900700b494808828cbfc00e408004c1010cbc80960c57a804700659a8024addfb44003c095664004432351c00360800d69050428803a080d74d0006cc802008759c000a1b0e700030080019113af10802a080125f16f41c80500808ab500e0fc80d808127130015ec805a08022f7000a18801e0800593006d0c8018134f14006c26c9ec007001b99c0044080aa8300017c801c0827071000114806e081b27d0000f8813288ec2c010c08005e700b4e4806c0800dc915507c80cc08000b508004fd01497d00089c308c033a0d3ed801465609fc011204f188000c145140003243addc00b4,
  0x856ae900003c8090081681d000114801208018f5000cd880206f6b78007610f0bc009608f2cff00003080024701ac0072d426480016080191b0c5cc480180dda9c0008080025705767c80300834063000104803008001071acc0c805e02b560036899bcb00198080149902b7e083d225a6d4000c08006a31ce2bc80060800a9f03c818802a0806fbf00139c805807299c003e08014210085e88072064e8c0010088554001808001b1080028103501d002c08013373cf8548016080006503426080300859cfb0000c08018080009708c5b0800c0800b1b01f6688068080001d5986288088ba1c680042171eac00300293ac00480800373006fcc802c89653c012a080819d008358801208002e7017afc801208015290041d080720804aef003834844407472402c00803bc3000a6c8034080000b298ac480140801541002404800c0801e6d046e44801e08021590007a0800602f57c00341bdf14008c,
  0x39204c00364f66c80006080094d01bef4804a02ced8000a08017e90cdb9c800e0e21c8001608004cd00adac80180800373016d94805a02a318018c0800f3139882082c40805c4d0011e8815639303c0366080021d019aa080de08000a713e48c8050a40584003092a4640036080128f3e2868801e0800a990137148060080623b00a604800a0800ce50d1f88802c0804115049db08060045a10000c08016e11446e8806448d53000020c00ac0036da0800001e6cc29c0004080582d000fe48114080f971002eec8020080013302adb48016b6461800060801345005f4c80cc0e2224001e08006850055f880141a9360005807dcd0002008002696dceb082b8080dfd5001ac084d208003470cc0cc803208003d1008918807618e73c00a80807d8d0081fc80060db030001a0a0c38d000014800ab1d93800540815bab00018080063fee2c0032080181d0063b08082,
  0x8c0f4000300806fbb0009608044080028100cb088018cfbde802680753d800b408e57e300003085ba9ad8ac001c080228700cc6c808408069e3002b74802407047c00360904380038080259300cd28801e0860fa100008c8012080319f000e98804c080008b057f60809204cc0c00ac0817c590007ec802a591570003c2c26c800060805b4b01cfd4800811f6bc004204ca780018b5bda80064080092b018840800c08018fd001ba8801809d4e65000018801e06ba54005a08007e1015048801a080028d5bcd5480c00a108c0042080024108007c30066b100880812c530042c0801a67d6440594022bac00dcb45784011008003476956a4802a113ea80024022a500034080bf6b00016880081b7388005e0cff8400420328c800180e05c8001412dc60001c046758002c045890000611a72400280800481071fac8078,
  0x8000df261d08802c0800f4f006740807e08001c1080025f00f2450012080016f00bf208084080092b0031d8851c0800de501916081061d4ffc003c238b9c003c08075b90023dc805c1afb24000a0801d1b01c308802008a91a1000038805a08007450036d4802404b4c4000a039be8001207e4ec0020081ed730001048034080b3ed00044480200bc914006a080006d1c6b7880c60b5254000601a19000362f2824007e0808641005c28807e083d0750003fc80d4ca396400d80815c6500019c82ee803698047808011e71d7b2880480804bdf0184c880860869cc005a01a878000c02eea0003a0803e7700053480180801949006bf4801e0800481020a00800c080015b032e68800e080035f8519b4802824f594002c08177e90006ac806c0ea22c00220375a8000e07c4e4002a02a8c8003a08004ff185a3c801408008e9656da4800a08071cb000288803e03f4940016,
  0x80aee5000264811008011f504175c8300080191b07586c82c40bfa7c003408002ef01b02480c8031b94005208005990542d0806208000fb00f184801c61bf0c001808211270001d480727ab80000020e6ce4000408094e10109bc803608d2425000018807a8ab5240064084968100021c800e0903115000010802408033670044988016084b97d0001d48006458f70007808013bb0084c0800208001df00f7e4803610d990003a110dcc00e4080045d3ace9c8020080010101e58480760800277007e18801208007f700228c803e080009d21f778807c08006552d29d0817a77b3ec035c080cbd5008aec800a0801d71006ff080740337d8004257154400be8e20a8004a08002570e8acc800c032dd400161ae29000c808000d301a6c082aa0846bfd00009c8014089538d00002c80460832941000198803c080004f077ac0801e08005d5002994804e1a58a8001a08048cd0007648066080033b02a9688028,
  0x800b5127ad94803208929d100002880be08000c1015504800e0bb15000960e24ec006a0800067080028106243100e408021e9000b28803608006a3093c84800808fe94002a08243cd000238800c046e20003a080004f03c2c4801201fd880086042ed401980803d0d05f6e48088029ab400180800e575becb4803008000a7031b3c805a092838003c08004bd3cce40806c08149a7001398803206eedc002a080f79d000550804011b53000d808047b104a880804808001c11f9ef0804e02952c005a080e4a900366081e208013c300370c839608052db000d70804e080d1c30016dc801e07d5880054080565d00e2d0804e23684c00220808f15005f1080a8073b0000b42e474800127659e4001e041a78002608005091787b480340800dff30a0d4801208027af07e5a0803609084c00125732d0002a19e75c000801a054003608012af007f0080880ba63001ce,
  0x80259d00062c80b820f3c400260800acf09c5008006193844001e0409180034080116f00555080140800e570013888040c7b6780080034078001e69df54002a08b048000a0837c6d00078c804a080085d002cf0805210b33c00024b58280160036558027e12cdb402081a3544027808001df96f3f4800617de0000160800b2d004044801e080026508002a500feb900440809d3100019080280805a0100dd408008090eb2d00001081120800623005fac800c0800779004a6480080808f1d000ea4804e08035a104ae4880700800bcb22f90880d808003a10478f880844b31b0002671b00c004803b81c001c0807d1b001a94800e1e6100001e01a8340052816a20005619a4c4007204fe50000a0804fdb001d3480d80800c0b01584c819a0800cf70498b882ce82a37c000c057c24001e08008bd002aa8802c0800f0d00175080d2080444b001f248010,
  0xd5255c0068080059905437480963972a0000c0ae068001e0fce0c00300ac9dc001003eafc0020080127d008d04801808011a7001e7480a698de10000c07912800122c2374000c06d9bc006c08000a303672c82fa080683f000390832602eea400de03fb38003a0808369000594801a086ae59000040803a042d5c017080ac8c00fc0803d8501ffe4800a08000890800101056761000c53f0580032080735b00093480401139ac00140849a710000f4802e69b16000a80807f15001530805008010f10477b0801c08010c100dae8805a0800e5906c87c802a08088ed00f2108008085a1b50000a0800c0800137080045500baf900941771e000440a55980046b493240264094df40276080015b00a66882c60800649003d04801e08023b1000d7080160805a1300138c80021cc4e0006408080f5000b5880080d0b58002a06464c009a0800b111389c08002,
  0x322a08001c0800a9f004110806e083633b0001dc8018369ddc003408015170026f48024080001308000e39cb6350068087e6050000348094b1edfc0066609f3001fa1f241c0474080029508007db00634d010c05afe4004808002330076d4810e08045f700951080a8080107301d7c0805a025254000c128964007a08270310009808006024904000608010a30085b8801c08001cd00a830803ebc126c00100801115028f14803e0eb9a80028080243d000a68801208006472db8ec802a042ab0002624d2f4000c089013300001c80600800829017c2c802408030790043dc8298084e73d00032481a60802d65040df8806c062d50001e0806fcb01194480f4165714009201a848030608007c300a00481deaa2f8000088126b000160802947002094802ab9919000240b7bb8001a08016bd027ee4801e080026502bfd8801008000fb2ec54880180dd028001e0c5c940108,
  0x5d5640024063d4400141dc02c00047d744400080802c35003464804c095c81700000c81ee08013af0a2f88855008012df006828800601eb1c006e1a735000100800b235216d080063897e40014056a040016088d70000635c84400a40ad654004c1408740018080040903041481ca084d65d000280800408008bf103c0880800800c25008c488082080008b080082301b715002a080051544802080140803dbb000cb88030113a98000c08052ff00298080100800043172320801e080513500558c803208008e9002bc080581ff650001408002b302777880ac0809ce30013b08050024310003c103b28033c22460004f05485200038080103d00265080060804f6301072c80600808eeb00dd2c80900800bc3019cac80460809c1100c4388006537e4c00300823fc5000204803c080028d0070a48018083c8bf000114801e080011b080051700f2290030080074b12a18880300811b210001988020,
  0x1da90001a29c4640022090883b000018809e3d0964001e080518f0006e080a208068ef00ba9480420800abd01e9e881240a61d00168080001d08000b3a3638100d40800209397f58839606208400400f348c000e773950000c0801d2300309880460837add0005dc80080816d530012bc800637aad00010cfd230008a08005150037d48024457cec009069e54401dc31c38400820800dcd046d58805acaffa400cc4916040020082e2d300033480960736400054080187101b7e880220801b550009cc8042081131d003ff080b002a530023808065fb005d0082a008000fb080015b13344100480800617003450801a080ac630001fc8046021210002c772ac8004608011ab018dec802608001bb15f2c08054081edeb000158803a5422ec001e22993800440a38e000480810d0f001370827c147d4801a46f439000061d2934002203aec00006,
  0x5f51000043fc1080018080204d097f9880420802363007e3c800c080103903fad480360800133124410801e0d75a400360832a9700022880484189080066080c55100042c8060216d5c000e48e0f00016c8ddd4002c4addfc0010080688700aa4c806c092ce11000024802a087a80000608001b1031d1c801e080044f5df4f8805a083d90900003c8012080048100cf608002650d74003ab44bd8014c0803991001810808a080150b00c89c818c0814ddd000cc4819608011c307735880180b72b8001e0e72f40080080178d15abf4822ccfe0c402ae082acdf000538801e02d50c000602a2b00004080020b98ba58803c276bd0006c0805cc901d8c88012080009708000c128c74d00300234fc000c08011a1130f74812608003017c4cd08018080003d080020946c86100360800bb725ec9c80622488d0001e080451304b17c801c0b06dc01b2033b1800420c8aa40022,
  0x19f5000081b9ee0000408008dd0047288044083976900041080522d971400fc080045d0e4b94816e080116907708881a40478b001740802e6f029b9880800801d5d035ea8800c075b30001208013eb004c0480661a94a00010bbb9c0006842c490002a04516c00100800047080028d11e645005462dfe4009001f1dc03f208016e1000e90800601f754002408002ddab10e480940744cc000609fa68001a02040400360aede8007e0805deb000424802a081f2bf0000b8802801e4f8003008e296f000078803e08956ab0000a483e4080074f02ba2480d864b09400b2080032b009090801e729e7c000208014a100bb70802e3d782c0020af969c02e208011a700edd080341661e80024080dbb9001f8080360942cc001e0800d030026b880300ea7680050080062f006dd8802808067910158888068080a63d005f38819e057fc40006,
  0xc70d400126a89c0003c08000c1080040701fba9000c07f9b0002a029d3c001e0334e0003008006ad037bc0810a1dd8fc00ea6580580052899f640006092b0800aa098cbe300001480fa080009d08003590187e1017049330002140a6518004809328b900001880123766440014080c953000eec808a03dfd8001676bd4400860ef590002202feec00480814665000564802616543001ae05bb9c0132198c9000180805b97026760800e32f264004c080091d0364a4813a081228f00024882460a3fb400060896f3d0000a084324c96e4000a080064d02a9488056080011b013f24801208475df000068800c080004f114b808048280ab0003a265df4001e080078d08124080780800161042db0803001a790003208003d7018f8c809a5a5d78005608008cb27b8e480c4133bb400726060c0002a756264001e,
  0xc8553d000004813008008dd03273c8036175c08013408c69e50000a0800410000e51676b88006474e4c0018080112d00696c80121373e8004205f4b4016a080330700046081ae09b7e4040828449c00620cc3d0003408436db0000d8818c03153000de0809fe5001644800c0321b4000c0ad3ac0018393d8c00a42506240066080059f2489808012d56b54000cccfa04004e080059902fee8802a080023b08002f5007afd00040811339001f4480380800f95128ca480d2080013d528b388012080d16b000134801e423868001c2f99a00048082e7b700045081105e471000d808008592e6e40806c08004c7633c28808208067810002dc824805b3b401020926300426078d240016084da130001c8802408005110069f0802608083b1001da480040800f6b0b03f48002c9d9a800041ac6d000140805c75003e6880c408000fb06fc0080129fddc4003c,
  0x27ebbc000608026270006a88020083d7f50000c880120803e1d001264803408c4e8f00003c802c028874006c080f9610048148012080106900273880281521d8009e024fec004608020fb003e108066080002b0995ac802a089b1fd000030807a0d657c00400805f4700381c800c02961c00320801999049a208030615340002a0800199080040f0098e5000c0803e05000a048636028a08001c08001c9067e3081020852405000084803ec0fad00046080a5a300029480980800aed00293c806c080219713180c8046080139f0154508026356f8c000c0808285000d8480700800cc7004a64804208000a30488e8803620e56c001e08016a904e96080140801e2f004fe880121b91e4001c4aa2dc0006080065bafeb10804205a38400326925a800040d0c20001816df70003c295c6800069254ac001a06e4380004032e50000608005030b589c801828ea8c0050,
  0x2a909c000608006a300f798804a51f92c000406acec00b46e3cf4006008075f500411c800c080646700120c802aa3429801145ebd8000c008002a108002b3049201004e081eb2900044480ae0212b800240806cc7000fc0800e1aa67c00340800de70018b4800e0809b8d00056080540800c31015848829a0886fc06540455d400b405a43c007242adf0002808000b308003d1025e010012080e831002e2c801e080002b1816e08014080202d00b8888030167a9800100802fa505a0d8802475a710001e02d03c00507993ac000a0800095210fc0801408000130cd07880300268580024354c70001c08001b1010818804e29bb0c00361fcb300044080d5b5000478800ad135d4003c083a6c000c080161500ca7480300802e79000a5c8006080a59d001d2880780800aed007248804a02f7dc0034121fd4063208013910880188094537c600216,
  0x800c9558940082700833ba5000620801e08188ab001f84802a0dd570001e0805e9f0058c4801e653458009a,
]

theorem S0 : RSFrame.seg 52999722000000 52999722998276 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500110510504114514514510514514514514514514514514514514514514514514515555154114555554551515555414515555555555555554510515555455555555515555515554555514555555551555555555555555554555555555555555555555555555555555551555555555555555555555555515455555555555555551555555455515551555555455515555555555555555555555555555555555555555555555555555555551555455555555555554555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999721991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52999722000000 52999723000000 52999722998276 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500110510504114514514510514514514514514514514514514514514514514514515555154114555554551515555414515555555555555554510515555455555555515555515554555514555555551555555555555555554555555555555555555555555555555555551555555555555555555555555515455555555555555551555555455515551555555455515555555555555555555555555555555555555555555555555555555551555455555555555554555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999722 * 1000000 ≤ n → n < 52999723 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999722000000 52999721991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999722 <= b) (hhi : b < 52999723) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999722 52999723 RSData.cov b hb hlo hhi
