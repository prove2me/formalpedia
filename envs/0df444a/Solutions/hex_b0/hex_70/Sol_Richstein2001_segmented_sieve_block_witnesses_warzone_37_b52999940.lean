-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999940
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:22.077237+00:00
-- url     : https://prove2.me/submissions/563b50ce-0c2a-44ed-87da-c37a470c9d65

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999940. Every even n in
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
  0x80027705b5388160025e18000808bc00900008880840a6c70002a6f3a64000c15cd340082b83b6000aa0826add0000a48040128d0c0042401fe80012080015b0873e48024265f44004204d11800b40421b0008a080877100026486cc080006d4c3fd4803e080096b0117f88004100003508000590838810002026c14004e0214600036081270d00041c802a08008ef0117e0804609f32400aa151240000a081260d0001d4801a0803af300638880643756900036080017f01cfa4801e07b498001a0e5dbc00188da9540064502a64003c080007106540c801a080340f013010802808006df3548a0800808003fb0b75f08006a3aaec007c0dcc8c0014081cafb0000a480545e8064001c604974000e08017b900ad38802e0804505024b94800e0806c7d000470802e2973cc000808006ad0d88b480180902d400700bb02c161e,
  0x8006838a139880480800edb032b98802c6b60500048080004f08ab608082080030107b08480024958c800d20802b55084c148148434a5401b208006cd0805408240080059f00d84080de08060bb01f654807e080316d005a38809a08011e7001e0c802408004ff0124748002020be8001c08274a50003f0803603c63c000608003b9004c98805a0803a5100075c801e08001c9039018801e03caec000e08571df00007080120800071080007f09356d025807bc14000a0803db5001338807208008ad083ed4803c08138ef00069c80c60804205008940803c0822ecd0002288006080def5000fcc800c0847f8f0001a4806820a5cc00240800883001e14803a080112705e878801abe5bec004c080024b061ddc800e092f37300001080280801273282960801e09c042900000c803c03ac5c0042080959f000618824608010733dfb2481e20832e91000718805408002230b91108006082b90700013c80126abe8000ee082d9670000b48108082b240176,
  0x80010f0173a48228023b4c007805bb14003a1d044800120800ffd02cae4801808087c70020c48012111b10003205e6b4005e0800337006c908030050bb00074114508000c0801d09000f508052042dd40012080943f0007f88044108080034e039884005e086ad05000108800212c1f4002208076b70011a080240822bef000618801e08025ab00ba5480f811a914001808032e900976c803a0800b0301e8e880480d98d8001202d12c003201c930003408016ed000e58807408107770000e0843c080d685000228804201bbc4004208005fb007aa080120715a400420b5f08009c314d0000ce08020e30010048016577c380026080442900143c805205f358003008b9cbf000078802c080689f0179b08078577820005a0807fcf0055fc81c6084b649000420800201de8400d208006550197f88012b90f0c003408001b70800209016a95002a,
  0x802f7500444c800e027068002a01b79c00523bcfa00020081147f0001a0805408028d50027f88024080c595000130801c09ca4d9000018803806f5c800669610f40016503910002415a5a801b277b174021008002390286f4800407cddc00260802803005710807e0dc23401ce08000ad08001e70f3f9902a0080a56d00788880104c02d8000c08000d307bde080a80809635002370801e08001cd01e684801807df4c00060fec880036088056d00009c80660b8fe00054098d8a900001880140800bb9003fd080220800907003b94801eae92d000200800083161b70800a08112c000812bf44004208008dd10c888802a85cd0c001608002cf095838800c05ead00056121c0400340885d69000054801e080d6c70051c0801a0357a4001e080685d001910802408002653debf8802208014e702be0c80183fe91c004e080001136a128800c5bbba00332,
  0x80005908001e703453100540817a59002658801e0800301154d4c80360800f5b0019e08072080204d01209c803c0800b6501bc6c80a8530c6401380801f4907d874808c03fd3c00760803565009600812c17806800d208000c70192e48036c0133800d80206e8002c08003cb83d070801e71c98c000a08c040002c0d87d800b412c38001e6080010f324274806009f2cdd00001480e8080c5db007ca483660800c2f003f18805009c2f800c4080854f002d908050080ed5b0015d080062d151c000a0329d000060fb4b400620386e000660800371099ee480040339e400420803fdd0092b88068042f58004e08049190004cc80e4a52cec0004080116f00399c80242dede403cc0800c0b00b6dc800808002a531cc0c807208032ad021748804c080006d080009502c2e102760637a402a68467980068080e585000878801608005570c798c80140806fe3010b0480060806fbf0118788022,
  0x80014b080075100b689000259632400060941d80028d5c25800fe08402f10000bc80a60800a3101572081580bfe300064ba92e801e808001a349223880d21107dc00880804bbf00941480d208010af08ec80802a1b31a400321ff658007010000618c8ed8803c08b1949000030809c0804c21000318800e08077cf00545c80420802113007e98800a152a6c00380800c2f00d24c801c0c4fbc005a080b68002a0800191014ae4804408000df0120ec80168df9600006b0778c00d20800679002a30809e08013810059e480280800ceb05cd2480481453d400e46ae6840050080043f0096ec80181c6534000c6ed4340058080040f01ad0c804e080010f0800119064c09000c08008e90cce4080240801f91000b88803848ca5802520800871008a04800a0800137017010800c080006d080022309c4c900720809f910002c480a808007e1003edc80300800a1f09faec8008084bc0b00004480420800119080024b00f2f10010,
  0x801237069918801e0802ac50372fc800c01ae14015e08071830003e880043ba720001e080120d06b25c801e08335f50004f880182b9608002a0800fef252c54804e081dc9b000858803c08135f50003f0801402990800060800b29030ae4804606e07000300804d05014a30801e409b3c004e825078001e0801ab1013d9480b4080031d15695480d20800649087c3080fe080025101abcc80541ff30c00660802b31012ca080586d581000248a58080008080157d00fc6880460800e8f0174848012080e29d0007088032082e54700076c804e08155b1000218821408000ad0f7f80828e24a41c00500a1a1c005e01a8c8003c08171df0015f08084080534b007e18814a033aa4002a080afcf001320808408014e3005ce8802608005f33d148c80a8055514024c28494400249d337c001c03027c0008080366d008084804681d3c800142c1e600096080634f000b2c8016,
  0x7b42300002081b133001f4c803c36c38c006a080011b3fdfe080c0c758a00050100000b080004f4ef501401c080137b00895880a450fd80000ab9cb8c002c08425290000a480420651700004080470f013e788024080015d04cd4080300ce760000208b698d0000ac802802e44c001408010e701799c800a0800cb9001e90806e080298f000e5c80dc0a77cc01462ad55000ea08016e100ead483de043e2001e601c69c001208496cd0001108018081ad23000680805843bb100018080003b04a82080ae19287c0014080663b000df4802a033478003413c260007a2e8cac009401f17c008032ddcc000403a9a4002601c130001c2ce45800a21cea2c00146c515c00b20803ad50025088036321cb40030beb3cc00120808927011508843a01fc7c006c8cbbbc000a0803c110073c8800c08008410fa3808024,
  0x34a8d400a402b954005a0800d1376a588812608002d7007cac83760801efd0008a080ce08aac400060e1988001c0800251008c4080240467b8000608037d50012fc807808129b500099c808408012b901da54800608001190107b8803e08000c5a1462c800a080232900cdc8805a0800233021ffc801e080153d1a353880a248fe640020349b8c001808014a100dd0c802e8cc088000e081f1dd000d9480fc04531c009a0836fc100051082ae08011f54710bc803685f108005e047034002c080655f00369480d254413001f008003f1561ab0801408404f300006883ca0803ebf001b24800c0800517019f148012020748002a03780c002a0cc7b0004e08008710085d4802c1f5f4c0006446bf0000c08059e300803880c001c8f800180800dbd201ce880060808ce900230c802808e9b4f0000548018080947b00bb2c8020080677900a49c801e080002523474084a4080006508000a77e02690004,
  0x171930000801b58000221d6cac007808194f500231c800e09e83000285a13e0009808004d5b24f3080040801a2f0f0cd880120800869a3a25c801a24b23000600801231456bb080100546f00284a2f178019e080ca55002714802e080097101371080540442080002d283a4000c08222190007fc8010d8c12c00360800af342bb80805013412003221b5c7c014608009a3016f30810c0800101080024109a939006e02f23c001e16d860002402040800300c9688007e080a3d500149c805e08074b700a6808038055d30000408001390258d8804e080078b688ecc80020420f8009408001cdac7c40813e095a3c0036080035500f3a8802a063ad400180804faf020d54801a023660016c082d4d50000d8802a4bea240032101990005408023510029a882c463f8e0001c0310380014080008308000b3079b810028080007f1790d080ae,
  0x800e870971b0804c080015121d248802027f2c8000c08016cf005a808040048000005407d268004e080006d02bfd481ec0832ec10006fc817008000ef080015b010cad0298d0629c000803526c003408000b508001610fc0b500180800c953093fc8002b01b480054080007f403780809aad520c001a50cfc800062a08b4002a02340802226d5584019e1cbc9800709394680006080121f011634802c3796fc004c0801bef08271c8012859398000e02c8fc01540802d49000e348042080085f2c27d0800c080017b343b18802c080289f07e5808100080008b19ed80804a02662c00244e2c6c000a195a5000800822d11000b508028080051b00ad40801a0800d0f0be7cc82d0ba320c01c207f5c802340803d21000580802a041b54004008005f309042c801a083e3150001b8804608008bf01863c801817697c003601bc30012608d4a4023a,
  0x800c610742b0806233b374002a08032f9049dd880220807e35004fd4802408032b3007ee4801ad2ce18000a080046300abcc80441d65e400164bb1300048a26600000c08001cd20e4e88006080213500b16c802c08420070005848006080015d01c228800c0807d8f016a208016085854100006c80d2201db0001411beb8001c06e310002410e6480054116dc0005a0802ff9021eac80321732780030080147100aac880666888f401fe4a2000019c08040db01207885c62eaef40006080102b002a50803408000ad0800593045ee900121cd124001a080021d69af30803a080ca25006b6480b0059f3c0016052ad000a40acbb8000435ec200038342590000a080187700b79c804e48540000240201a80056100004f47bafc8022080348101a4188020085f7f70000288070080878f004ae8805c087fb2900013080880800af124d920803201d4ac0306,
  0x52904000c080009d271b44801608003d70b4af8805401ecf000ae4eb12400a2551550011408006bb0c02888020aa339801a208003e50f927c804e0801091001f3885a2080295d004984801816a23c00aec77eb8001e063cc4001e561820001e15d4a4000c08918710000dc80b208085e1000408801408000df35e4c080100820def0004e08036119c7c000e0806fb5000788802408000a70eb450806408009ad63bcb8801e27cd5c00480889efd00003c80080800233013e7c8010080007108000ad08db05001a080ebab003638805a0803857044b2480b201ddc0001a0829a010002a4803a0800dbd0048d8801a08440bd00004c80664ac10800161010ac016494decc00347b503401580800ac10b17948022080015d034db8878003c948006e57da54003601df000012080005308003470f40250028080ebfd0025448002087f6fd000038801e780bec0070032dcc001e,
  0x8008e9001a10800c60d218003226f5340022080634f002910801a08000c107637c807202ca6800280b5908012608101c900015c80ec08b8e5f00001c80220800aab007020802008002a51a8ba08064080478900223882f6ad59b402aa30e41801a40db330002a08007c301074c80320804ded009ce8800c6000002a68bc0c012089ad4004c08065a100230480780800e3500195c80184ad57c007a01dcb00024412648000c56b330003408003770588d8801408003ad07edc08006080179f0075bc802a0838615000220805a08019810f6544803408010bb2a7e548042ba2ac000120800599003b6480202c644c00e8a0824c0368080300d08eb7c819014be6c010a2eb5a8012c1d5970009a0801de100a4f4804a1590080034039a80000ed9d084003c030ca400060835b1b0003208046080040795bcbc805a080062300366080180800dab08c310801a,
  0x75501c05ac08002f50188c48012308298019889e1880038084dda3000178802e080052f00e8448020080024129fe9480605c639c00c4080360700540c80080800397b9e864806c19e57400662343100006080037108f83c8024a43914005a02a358001251d37c00f08123bc004e097108002209fedc005a036db00018080040907e4e080740a58e990000088024089002300005081480808a4f00cea0805a205b240032a2eb780064080004308000590ee501001a088dc4f00004c8012047ae8001e073f0c00120516080012080eaeb00130c805a463310009a080329f00051c805601d210008808000fb055f80810a0ca95400b2080017f0ca518810408016a902bf008042080076d0070fc801803dc94003c080410900437c8018d8740c0010080abd3000b94800606a6c80072021b9400200800955003fd4802a081e0b30008008088,
  0x80077900708c800e023888003c08001af030f40807213762c000606a3300010083032f000150801a08012bf001054801e0809e2d0094c0801808013af009cb080422423cc000c080b5670002ec801c076674005008004d50aa0b48022be3878004e080199700194480260802ff901b0d0803409d9380386080022306631c8484080cde700074480445d0c44003408059e3001554802a0815647000e70801e08254d7000204802608030590025a8800c0800d1f0466708066aad154007e4a6578003c04c8b0004608015432b839c801408005ad186adc80340801ebb0e9844801a5d848000160393b400080808b401066201d800620809fb30007dc804608027ef00c25880240988200038d9df50002208023f90552cc801a080018511d208806607990c00dc028f440050083ccb90000448064080173300249c80800803be101ce1c800408003ad005c4c8096080028703de4880ba,
  0x3509400020b420800220800b7ba92d5c80ba029a90002a0f55bc000231eaa800060800265006c5c8028080153701f554803233d4980012080050b971c1480040800449041ae4803e08048190042b0803c082acc70001888042080031d02231c801c08011d105d1a4809208703810000f8829e080006108000971fa1cd011408000b5026124805a02e86000200829995000860804e080022303c4248004080337900a0bc804e361ce0019a0b77fc03360800b932d0b00808a062a74002e02f7f0004250e26c005a052398003c2e182000064177ec002a08011a5001c80801a1ee2c4004205d9b80058080bf93003ee88012173b4400204a63bc00240800f4d00737c802a3d1738001c08076f10065a0801e08059db02ed1c810e080065301a8f88164080041b39034083820404c402881be96401b6080116313b6c0804208002e7024ffc80325268c80082,
  0x801475004a78801c0804ad500258081ec080edf7000c788048036468000e0c0f7d5000004801e087c463000040807e0800295018e6c804011a36c002a0803e11006db080c2080c59b0003c480724a4b7801120801327002244801408c63eb00004c801203ff980004080aa71000270812257837401a4081db090006ec83700f7e0c003c90c3cc00300502140062040ad80004080b989002a008012080d74500036c8026807d700048080319902e700812a04a04c00de295110005a06d7940002080199914b1c8801e08044590078a480ee08003054d72a080301200c000088a0170008e14643c0026036298010008028d502f718801e080032b00c8948014037f84002e08009a31c9f08805408001a3270960813a08017f303d2c483760800139080026500fd81005408054d100058880200800125049e58814408046790020b0813008009a90bce50804808012cd05b0e0807208046090006fc8018,
  0x80637700027482fa08115cf0040f0804008015cd0016b080140803d1b0354c8802e5f361c001e086070002c0dc1d80016483bf4000c08005c93c5ff4804e08009075665088008ac14b8008e28b0540050244c9402c40808483005c5c8106080219704a718805a08000610b589cc03e086d9e10000b8801e0800955053f74805a13ad88001c080db1700582080120393fc004208001b708002ab02a949004a6ee94c0004080015d06c81c801e833b20003c2536980006080438d0071c480600800419b41014801808003e50bf6c480c2407968008a020684026a08114b9000b00802a0807ced0001cc815c45044c00a208e490004e080040700a4e4800a0800f672d4800800c7735f800120741b4002a08008710186f0802a0800641086e4480a21b8d1801ee08431c900047c82bc0809aeb00b76c80c221cd00000c06bde8002ec5268c0036081053d0055208134,
  0x80041b0066d0803a06ce4c00320801c33003b988070045c18003c0800c6d59fa6082a236056c002e08090b9002d0080f808050a1035d1080720802867001064802408004a9004474809c08012c1000fa4806c080ad5d00478480a0c8499c017462bbe40024080068301217480260800fd9001d188088085fc8d00004880540a96e0007e02645400e61c832800be0800047069714815871747c00348241b400aa081dc1b00037080525c5dac014c03074c000608017d5111778805e08014b101bf9c808a09b5bf900001880120800377027e34808a0803c6b02e6208002232e7c001e08002690407e0801208003f1004f9480408aca5c00f809cf7c04900e9244001e080033b00acb080320803103004cdc80103a0dc4001a4dca38000c0800a31054860805808011fb00be50800c089898003e080093501fc0481e402a93c000ec30c680052080374f0009b48008,
  0xa8bfa40162080319f062560836608002f5004b748072080e7f1002b90807e0800c95007244804008004070047dc803010000255201ac8014080e4cd0001f4803608000e39778008010aadde0001408540d10001b8801e0802e2500323c802a23faf8001608005cf00752480301de8b4000c080341b0592bc8006080811d000bb8801e08001396d1ab4800c25fdc4001208010391b1200802a0812bed00135c80c603fde00044080033d015818834c080096b00510080080801a2315d5b0805a0801867001e64800a62dc4800203bc43802fa08079b70014bc81480808369001e2480c006063c005403a80c0020080c2770001f480d0080065b3c071480721e1a28003c09d20000440210e8001c08003f50141c08032080a4e100539c809c08011a7003e74806072b8840040080201d0ce22c800808006d302e184803a03eee0015c3e6b08025e0800b6f02031c808c25f31c00060801229001b08803c,
  0xb9fbc001c1507d4001e0a9290006244180c002860ad64003c080020b06beec803c249f5400060800fa300f06080083d76f000768115b4009608000c501e9d880960801bd718987c808c04702c00160801b6b022a5880240800119060c00800c1ff518001e080009508000df08963500a408005bf006fac8150080534101d27c8046080006d026c2881920800d01040fbc827847c894003005f7c400ca0801549042a5080ae045d8c0174080045d006234809629b440003e01f30c0064080033b6dee4c8062080146f016378803060c788003c3d60a000dc0901951000018804a0c6edb5000004802a19dec0001208035dd03d454803a080064706b058800c030f90001e08000a302420480260823f77000ed880480856580006080648d000d6c811808c1e3100008480cc08000f108005db01d58d01ca361e10004603708c002a79a67000b008023c904921080f6,
  0x3c6b40002503bd8000a0800277307014807a8c28e0006008002e70800377023fe100240800a97002938800a0800061080011b04e51d00260804f3f000688802a086e28100007c8030270dc4003c0bebec000608006f70412c08004080962f00082880620801c4f00431c803a01d28001d6da060c003c080082131f444803643e65000420991fc03360497000108c2bc7001f2036b9c0052080221b0100f8800807fda8000a080009708001392947ed00e4080531500945c808408000710b8ecc804e08002cf023028802618351400220941b510000188084080006b0bfac0803c08017e90029888024080010168bc80802c031228004cce9370000e069e5c01c009d61400242d822c00540800bcf003294800c08008bd00b10c801403151c0058080601102051480a23b8230005a08000c12b0ca480ce0806c73009380802a0e01ac03c60800949070d60819209a6255000014800c,
  0x4526401500803d850008048026080207d00126880a604e1d4003809c0f9700001c802e080069d045c90802617cb6c0006080a0bd005188811e9f234c002a0803983022068805c0804b1f01bb90802408009ef039e68803a081c67f0013d480cc13cca400c608003290075308596080019926b18c801e05a028001801ade8002207620c002c0848b9900007c81660800097080017f02139100c8395e40002808004eb00c5d080089fab200024020758008813daa8005002b3b800300800e5d021a2880460805cc300036c8038a3e41c00040800e2700417c80060800419003e2880440804417002db080a00801a87003030804e551e8c002c1edf94029e05478001c80800269cf14d082ee08001c91fc05c8036080bc80006080040f4e1efc8018cfe7cc00380998cc001e08000fb0445c0801c081fe61000498801a069f04001e0810979000268803c0800851008720809a,
  0x8002950057ec81fe1fd09802d6080134f0bf06c8066080025114f96080660802fcf0749bc835a08046d3000460800a0800a3d095c7c80a8081dd5900015c8006bd6b70003608002b301d97c800c564bf400320800751002be8802216e08400240802e9d086cf4804e080011b08001eb037f210018080fd550015f080804b9a1000306493f001da0817c65000ed4801c66ee8c00181edefc0062436810007608002bdc10854801e04a268001896ca6800c8a4415802580819f970000b880fa08000c7064e6c8018080253d0aed5c800649f8480006a67cdc004a0800dd3001f488030080a9310008a88016037d7c003815de5c008a9a56f806243caa500028080004f08000b503be21005a08e314000c044db400321ee410004801c7e0005408000e50eceb880640801d7d04bf30802a08016970014dc80480cfd4400242191a4000c0800503009c54806c,
  0x17a95400060800061067980803608051d301a63480380836287000064847e20acd801b808054110002a8804e0807e4300124c816e037040023a2b92f40012084357d000038801c08001a5081330802a13a094001e086dfb100012080200879a7d000020807e0800d0100134c801609aea8003cb2d580003003b6a000306006c000360802383000c2480120298b0006c080008b1859b8800608012fd0234e4803808016f7052ef48004290fc401b201c9700018091ae1b00004080a00800443090c0082360dfcf401c6022f080080465938001e0801a87005fb4803a080d1410003d8801a0232840030dd3374019616b88801e6b15cdc00120800047080011b63808900200e3e48009603800c0012b332a80016082250d00009c806008006d92ecb9c801207e588002acc8ea400a20e6970000202f914006a080021d00fbb88002,
  0x3a571400e6080189d018f888174084711f0001a0801c08006c523be78810405a32004b495c8680036207144001e082d41b000630801e08011ef03d8b480505a2cb40042080044328a3f0802eb4639c01100ccb5400580800f25004c2c806842946c002456f914002a01dfc8008a021e44001608006d942d3688020080034708003d1008ba9004655e9540062042238000c2794f000e208007b5082104801203295800740a38a001ea0800b030132848288080034711c61c804208001df080026902c11903a20805419029274816208184c9000570800806c8e0001e1f89ac0018c3a10c0012030bf0001e0801e250eb72c804808006ad0022648042082b9ab000c808058636db0004a080088301fb04802408006d900e75c80060303580012088316500001c8076086dd0f00016880120803e81003dbc807402fbc4000608018b907d8c08004305fb80096,
  0x80e5a5004da880e40801bc5023a40802a080018d06d40c803010dbac01ec08057e501c73c805a0810f610002808016132594002a080006708002f5107a01001a081032b00391c80040800827010044801808038ff0033fc804805d5340012080152b0da22080c813c37000340800175076728802008019db03b4888096039e74008808004b109282c800e0802ab904915081ec406e6800040802543003150803608007c90f5a6c801e08339850006a880c0066018003801d0d800580808fd5005418800c08002bd0091508062087f709000074827a04af28004e080174102d6cc80140804369039b84807829cb9c00220854f3700006080366a77e4039e080050b162c88811856fd4800ae08034c9007e6c800e02e430004c08036070385f880569533cc00f60452e0007203ddcc002872546c004a08005ad00fb98800a0b08d400182b46dc006c080091d02333480202672740094,
  0xfdd7c001208004450b56688078080040700c5b882f0080009d01c3b8800c033a300102080507702fef481ea080016f011508801e0d0d040008486c440036083ba000460d70f4005a0805d19001320800808616270000508058080146b00d32080360800355005ae4801208000ad0800119026071002a0ac319500000c8014080cad90024c4803a08002cf006ae0802c13871800120809a8b000ee48148074874020074d62c0246080ce9900036883ca08005b3760c44800808015431c6964804e080a039002198801808130af00026880045263b000020803a4b0265fc807004c4c4012ca482b400120800641022bf08036643524001208005270076e080440800097c8dd1880120675f4003c7b1f1c002e0335a0002c080018d02df68816c080e1bb00105082a00803275036270801a08000c12e3aec803c0970a850000148016081317b0018a88024551af0003e08032c90065cc81ec0800e09004264817a,
  0x800185016c70802e065814001a0800db700e800804219b5cc00300801bf7001f4c806052507c0004080189b00726c800647fd48001e080074b039f9c801a7f5058000c01fb40002408008bf005158809a08014450059dc802475e82c001e080005308004250ad9410036080025f0b1ce4803002682c003e0801c1900d6a8803a02aef40180077a3c0150086b14002608a480100003880d2091941700001c80a0081d32700020480ba08000ef0800551014f4102c40803b9f003f188056081057f00038c800424dd4c003ebee248003c08002e3018310809626e54c00420803899007b20801e0bd0c4002a080014b0186b08052663804001a080041b02a008816011347800f294ab7c001208004eb01e590806001faf000161f7124000c59dec4003011ddd400440800d550074b480361cd5d800a2083a3c10003bc811e216678020c19cc4000e2,
  0x80040f10a4ec800a08011ab0d5d2080800800059d1696080a00f5be003182bd670003c08459e90001988008080122b0a6d3880480ac798000c08005d1002b00800624304c00540297bc00542dd0cc00d202860000880806fe900033080540f33a8000e03c3dc001e08013bb001ff0801e08140590004f48016224b9802222682fc02700814be700282c806208a34c3000020800c80b8880078080033b01a3f8801008043b5000f78800e0807fc90087d4807c160aac000242a720000c04d638008408000bf1cbac0803c08019ab005e18804c080993b0060908080081d03b0008508046083aa4b00005480421b95a000084cd270001e080079d6e8c0c8042080e0b90015d0802a05ee5c00340814ced001074801a26ba20001008292c300084080680500b000c00800cf700c710813e23cfd400e2080157d03b73080f60800e090027248066080011b08003e500cd3905b4,
  0x801ef7026010808c0a4a05b000008802a08000c70800757016c250102080031d6a08e08004080244300c588801408dcb000dc08e77db000048805c0846439000080816c6c7068002c080321700053080280c9600005c0805b3d00f838802208011812fd3cc804a6019100046540b7c003e083c0b5000088802809c908700001880080801367071b78809c0807f1900077080700800509052710820a08003a124528c80de0800a1f1593608410bdc500005a0a249c005a080217300fa88806a6e26d4003c08004810c46bc801e071070003e0802ce3014764803ca8fe84006c080207d0007e4804e2da71800341712400036080064d0503c48024081a02d0000b4806c0800eef1ebd8480f6082c3db0007c8803c080c64f0003f08152080032928ff348060080061701a9cc802e0913f4d000030806e24d0e400109dd49c026002aa3c00161f8df800300802e2d01fc68800e08624c002e08225ad000150800e,
  0x80102b19c67483a268bba800b00801aff0111b8803c0800923056f8080c00803d03003200803c08920ad00002880123529340034280794002009394c001ebdc880000c080222b002db880043315600048080123105c67080780a82a0002c08260a1000998803c080aa6b000830803601b824006a0801421028530806e081b6a10006d480408aef3401ce080078d052c3880960801a2d17ae1c80444c817c0004080107b06150c801a080008908000fb0365f9002e0851f4900017480140800c951514fc8012080095f06c64080120801d41045434804608007ed17f25080260808245000674805a08636b5000250806651d66400a265c080006c080048b00566880540c4000003c08011150e682880220803d1901031480320800d810011e081062657dc0134080de61005224843c4976c400300800c25294924802c01d7bc002816e5dc0006022560008408000bf0f0a08801202187c0012,
  0x2e2c1800240804d29034aa08018026d30005a571c44002a0245b8006e0820d5900008c80220800b3f025ae880a403e68000b862a9f00198117420006e35e4a4002208077d500714080260802ce9004dec8006358138003652060402ee0803d9d0090a0822c0222a8001a0800557046f4c804c0802a8301827c800c15243c000c1db8e4001e08ee30006008000fb02e590800e08024290013948054080034700595c80281324bc0138097b6c03140800ed100294480220833b590004e08032143644006c080064d01511c80640800f290efde4814008007270027c480341d18dc00440803235008ad4800482f38c003808000d308001510564dd00e4bbdffc0028080aefd00125480f60c8fd002720fd35400040801e0101995c801e06b0b8001a0803c4f000c1c8012166ab000ba0994b40030081f9bd0005e48010080184900ad1c8270,
  0x140468001008006651288c880a40800a2100d400802a0800d0f004394804e0801537003130815005977002408ebf70021c35c618000ab9e7f4011a080037701f9b0804858f0e000a408098f90001e8802808493f70000a881c401edc00078080028d088310802206990c003631c020002a1beff4000e080048b30b7b0800a1c2e9400248cb55400120b9c7000840801085410e3880320804e1d0003348112080492b0127e08072080efc3005184802a0806e290005288020080020910ce68801ed3957c001e08000470800649072d11003c1d1ef8002840f878002605a244000c0800e7d19001c801e07acf800580802cef000bb880022341cc021c0804e9b01cd248012080086901326882800307c801940800bcf005bd0804008010a50050d0805a08005d1175b54803e08008bf042220801899f550006a0c3c6c0030080015b117084803c01ab5c010e,
  0x84873f00018880460801c99001c8c802002b93c001803982c001808005cb0f5ca4804834802c00400801f75003f24800e08168530000d080300923b000ee08005650065c48014c66b84000c0a1444d000014817a0270a001d817b0b0000208002d70aecd4802a0805d8002e0800c310029f4805a4a8b4800d40219e0015602587c0022081d9ef0010b0809c041328006e0693bc006c0801f97037c84814208002a500e7c08026080fe27002bf480289fd434026c0800517150d0c8060215d74005e0639f000024c5fc4003a01e9480024854370000605856c000e4b54080028080150b179e08804801aa180174114a2001a008052bb0009e0800c09593010000288106080074f018cb4807e08006bb008dc080560b4124009a1073a000660800b47c0fd14803e0c7a98008e080642b00024c801e080016f035040802c,
  0x800fef243fb480ce080095f002a288120082d3dd00024881d408000c5cc074085080800067045ed0c014063a280010032a4800783809e800682af3f80010080f977000918808c07f69000300800d4f009b90801008088210028b0800c2b02780008cb411800840805ad3013c4080300c35e000547f09d8001036b23800064ec174001a081d9e90000c880301c028800348ae2b0001e080958f0001a4801e3cdbd800b608022250047e4804608001252c00a080ba080520900c9fc800608002f90055e0800608017b9001464802608004eb15cba880340800083080058103a02100aa08021e500274c80a0562d0405b2080e44900022881f8575358002a022584000805e0ac00e2080024108006fd00c2710038041120000a111d14000808017271b058c80060806113002b10802ac7ba64003c8d020c000a080035500b310803e081c2dd0002b4806a080021d010f80802c,
  0x8124bd000afc885008009350039e4803e1803e80012099cd7b0000148028080007f08217c808a0833b9b00012080546920e8003220d254003a080bbc90001e0803c08000470cc5888078082ed80066080513500a50c80022395b8006a27171c003e020998000a325f5c00120801edd007260800c02f9e8001a08061390040548052081d13d000870800808d1389000020815645a9ac001608f28f7000018804408016d303f2008216080642100129483f6112f780066080cabb00977c806608004d51860708028080283f0024008138033b100026080029501351480be08006f18b94888032080ed59000694801e08230e90005d880760800cf10012fc800c622764001eadb9f8004e0801af303e814805a080f635000e88803608031090009e48074080041965426c800c0800eb102e1a4803c1722ec001615e4a8003c0801a7b1807b08006bca62400a46ec1c4001c0801bd10025748060,
  0x800b6f001608805008342df000118806c08006c5008720800a1a3dfc003e08004eb0b94b08004075ca80096c7053c0008080099b005d1c855c08000df0800443011de5000808001b7019a44801c0802bcd002274808cafac44000a0803be1014460802c080134f0030688022045774001a080103d00a63080040800f0b053358803c080327b0099f08002395e0400c608009eb003b80802a9844b40030080420501c63483c60800b9b0a7fc0802205d0540002069118000a029e1400302974a4002a080005908006ad0343510020080015d0737b0802408001070531588052081736b00030c801e080006b071d18800c066a500002074fbc002e04c5900018080096b001ce080061be004003c08029f3000ce4801808063d900032480d808169d3001284803008033350012e4802a137a18004808042b5001668803c588f0000020df1d400280480840012080d3a5000888801a0bac2c0108,
  0x8010e7001804800c0d72e40048414d9c003019175c0016080065b0048f08030080aee50004b08012082a7c01dc08001a34ab994802e0800167011148802c36b1a000d8080187d02aad082dc0819b17001d48821c01cdc000161164b401d046ba240004021a14008408003052b3014801e711f48007e0800bf57fd94c80080392cc000c02731c001c0803a1500d9a48090080004308000e5237b7d008a0800409076ea880a24d253c002601dfd8002808000c7112998804408044450261d0807c080062b0391c8802608026f500251c801c073fec002001bae4001e093cc6f000028803c0800f6b00b54080406c4140006c0ddc8800440c94a0003a085167900014480360803ae5003600814a1eee44003802ea1400cc0801f51001f1c811e086815b00010880200800c5b00372880640800883003de0806ecca45c010c0806f3d010c748006084a9050000608024,
  0x8029d70146e880500803199017488802208043e100e9dc805a080028173f9e080200812adb0001a08010080006d02ee00802605af040004097d187000024818808478cf000094829e1843200446108dac000c08013f307cd6c800c1b84bc004207e92000ca080015d02e02c804801d8a4001408204e90000d4800a08012412e6740803eac15b4002e02aeb800481f47d80030080154304e6d8800e057644000a38e0680014080c70700472080120542d40132080067f694558801e13a534002e6e178000ae080094900c414800c08067c100477c801e0800a7b0e3fd0800c4ef3a8009e08021850af834805a080a4ef001c48856208017d5032e5c812c08001a308003fd00a525022803cd5c000e080358d011ec080060823b79000104804802dd640006077eb80004a620f0009e1392640034508c5c002a080f7cf0011b8801a08cd7bd000064800c080302308e18c8024,
  0x514c0003c0aa9065000008800c19aa5000ae0800bfb01853c806c3eee4c00760980d0006e16f15c01744fa1c4043e278db000b804e96001ca080109d0085ac803008016090f290c80a60643e0006008000e308f1608036080a26b00096c8006048be8003c097d10000e2d5bdc005a089e0c3000020802805b650001e12d9a400240800029080007f07ce0d00540dd31c00363ab5b8001a02250400a608005991f70e88012093173100000c8098a058d4026a02957004920884cb900002c802408066eb0063948006ab344800a00804541046fc8807803b628001e04dd3c0014ba9424009a08b3d5f000030807808043cf030120807e08014d5000b7c801e08152f3000168800e02a4dc000408009e303ffe4802407adcc0080080040f00736c800c0800209032c8c800a087570006c0800751004ff880120800709442794804e,
  0x80015d062d04800c08012470c28cc800c1a641c003addb998000c080024101dca08012943fec003e0800b1b003440803c0800b6f00579880300aba880010080017f00b3b880240800709331500803615abcc0006087e6f5000108803c172e30000e5bf7ec004208112b100437080cc0c4468001608bad8700003c80440801039002f74801e04fe580040088d463000108803e224b94002208dd39500004881aa0838eb500009c84e602881801e60809c4d001254805008006ad21766480400801faf096e7c804a080007f0a54e880660801aab0056b4801e05e00000060800d2d0032b4805402dd04002e080100f2323508026b2b97c00160800281006d388012080222500167480480df50c0044028bd400180ae0d400161f09e0001a1c3cac0028a76bec001435519c00283832a4003608067450049f880120800851001df480aa082bb610002008060,
  0x3520d800b85cf2f8001a08037c9000f748010052ca400802e6d6c002805ecec0006080c437000cd8802008022b7010b088016080dc3f00287480240a10940020a7cd4401060ab7f8008008008bd00c5f88106122f4c002603aa20001202b54c005e0e18400476080008b22014483e808122470000cc80147255540046080059f00f7508032054bd4000474c154002a0770100008080014b080018502110100343c3a98003cbf5fe000680ea53000181ea720005408131570001a88046080024101224c80120803191001338800241bd2c00ee0808d4100214880140829e75000140801e8baf74000401fc8c000608000fb029a90803c08057ef01b3788018d10d780042088256100003c80bc06d38401d8080130d000ec4801e37d16007be04b3f4004808b3b5b00002c805808607c001e3829980026,
  0x803509000d58800a08003f19291248050020164006003f76c00e284ae60001aa314ac00342849f4003e6f0bc8005808001af01a7d8813e0997140332080187f06cdd880520807bd3013d948494314794000a0800b1b001b1880242ff8b0002acc48cc001e08062fb01c5c0800202347c003a0801091010d88800c080066506b370803808032750040c08054031dc80012080041b04692480520817143000d50804e0800c611cfc1480200803ab7005bfc801025bce40038a9505c003cb1512c00b2091cb33000048805c08046810003b080120826eed0002848012080535d000a28802a0804e05000c8c8084080083f0044ec82700ceecc00b8080a2b300144c800808017e1003b9c80224354f800360224dc000e080024106a70080780eafd002a608243e90000dc81800d84fc0150022ccc00580800e090ea96c801e01e2b80042249594000e,
  0x805273002ed4802a02cc2800440817f09001240813c08030590821e88006081d2c100114c80544af5a400ba3fb0a00414080568008c0800097024b20800408001eb6b85a8803e02467c00960800ec3001a30804c4e0d68011c2f92a002ca2527ac00420e8048002e080006d02925c80180802a2500084c801a0548a8005408003fd45e1e0802408145f90006b8803408055a90052b0800250878400786d3dbc003a47a0a8000259c404001eb26a78003a08e914000c0e9e14001e0417c00030080e6390019e080205e942000180a36681000010811e03930c029401e024027e08000c5027850806005155000400800469080055100a711002418a548005c2ed8d0026e0344c4001a080cd670061c0802a0817a5300017c80400800761001f5c801a13e098003a0800425565614805a42dcb000740379a800a8,
  0x81423d0007e080380e28b00018080006506358080e2080745d00021c80c208005770e45188076080062b007b2480120abf1800780806a7b0009d8800208036d1007504800c0800ffb0103548064094cf6300000c801a08000611c2e60801c080008302e398800e0801aa7081dcc801025effc00420676c8001a0a0d5c003c08217d900008c802808424d300003c803c08006f711d56480d208185e90000f0800c1a3e08000c2164e0001a0801369008f848076084535f000240802408006c55f5cc882c006def80264080013731f330808e0802333048ec4801245e25000a81e7aa0006e080075702b66c80ba0802209000ef0812c0813561001cb880ba1f2b74007008093ef0006e480560ad5d800040804cf30005108008080079f001ea0804649aafc003e08002d70082588042406024006a080031d074e80808c080ba7f000aa8803a6d569c000c2e2144004e118bc0007aa8223c0058,
  0xc3e24001216ff48005a086dca30000448006080059f090148806a0835989000294800e0389a80010035a480032273364000a08009c7006ea08032a017d401200800d0f00298480640354540020710d04004e10340804ba0801d230049bc80d42dd2140004039ec40086080017f009e3880702d0438003208046df02c36c8034338cdc001208002bd8e8618806e080044508004a300367501da04c8c8005a01e02c002208021490030f0803cb58eb8000e0803c010019f4801e08896470000808034229c080062080501d008ddc803a0800e0900636080782098b0005a08008bd2371d480264bf610007008048f7015630808a080020905aad48024080018d9d48bc80421aa27000aa080028101bf1c833c080630d0003a481f00d824c016401fe6400820800fd1004e488008116ba80064080e23d0035a0802c0801c33053cf8801e07bbb40016,
  0x8000bf01e9708022172df4006e051fd0000a0805e8b000504805a080358d000df88002b23c84005a080018d0cfdf0800c0336c8004e0ef68c0022169e48001a02e66c000a0800fd3149010803208fa6570000648070080135d026acc802a10a538000663d134003c0800d87016224800c083554500024c8048080733d0028d480087c69b40046080002f080003b28f3b100240801e170a0d8880360800f310b3f34805608004eb0113b0808808000830532e082103d974001e0080000b1b900083de3e9e44005a0800e9b03aad0804e080061104ceb48026080afbb0015c8806603238400406cbfdc002c16870c00062f49880004b67ff00048365e20002c0804bbf0070d8800a085e0390000e480443c988c008408025b1001ba4807804942c00b431a51c0028056b2c0008a76ca4006c082225f0002bc814e3d8dc8004e0800be900528c8008,
  0x229180084029560005e08039ef00e2d4816808159ad0003cc804a0800607002ec08052080179b00711c800608032ed011670808c2af058000a0800161ca48ec800840c604005a08005c902ea20801808016eb1200d0809c04e5780034080092f0c05d08054bf5db8007e0800a6322fc2c802a080033d00b08881b808035410059a881ba0801517002514833804c6c400700800a3d002724803c0801777009024803c0800c5f002634808c080059f02059480a208007ed473198803a0817f9f0006cc802a080069d1732b0800808000df24f400801608080150112d4803201db70002801e120009c08009ef4d2908800c080163912ea30802051899000a898f440000c3dc268002a0801933001fdc802208000a30dfcb080020803c71000c44807808001df00ebb4804803f68c00120bf42800049710a0004a230bb4008808009eb05cb14801205713803c25c12e40468080254300fac4811a,
  0x82f6230000e08030552f800012080024b00cbec80041f493400960fb59800084d86b8001808004a300fae8800a230ebc00f6080564b00043880083bda8803ae0801a6b0008d4800c08cd5fd00001c801c0832a0b0004ec801208004cf005d18805c021430001c88c2a8021208080c90002b4814a0803afd0288e0807c08008f90041e88002080143329d55c812014acec005208002ab08004930079810012cfb6f4001e4e4b60005c30e52801e0101048001202538400061fe2c8005e0802fb300053480123dfab8005a3440f4001e6edf4800c00803a03007d58800c3bceb0009008001010a0fb0800e08014e7002054806a0801b4706990080b020452000c419d0e801bc0800d210103e080ec0229e80094080006d08002870d2c6101681c77f0014008001d3059b708010080564d000510800810eb2000ca08007ed10b65480a458f5ec00ae,
  0x17ec340028080524500045c8002080017500f680800a08010790448ec801a080628d0008988028312f18000208011fb00837480700848c050000848068176c2400d20800821004070826476e3c8057c08092b90018d0810c08000f10535f8802a08004491dd0cc80121c3bc00020080013d05c50080180800119080051702d8310010c1491000064825740002080a4b9006ce0801c3edf780050080008b03e0f8809a027ad400da080026b0c5de080e825acd0002408001390353b8803c08008531907d08044019fd8003c080041b080059900a9d100240804e3d002978803008002dd02e778804608002693f4d94806e079dc0001e0f05e4021c08012cd00137c81fc08000430b8d1c802a0800dcd00468080200800a393f1fc0857408000e928642880782e3d58006608001bb0fc984800208009a3005c7880040800aed76b7b080b008010c11621308004080d483004ea880480805213006b588020a558780024080307d0010708018,
  0xbbd2c800260806ac100052c80160800ffd20d030800808000fb0800233018941001c08006550062e88002117fac04cc0803b810013748318103734001abcec28000c08000532e987080120afaa4002a0800aed062728803a0803c4f00ef0480ba0c1ef00006910cbc002a030810000c0801169145b4880560b4ba4000a08003fd15f888801430e2100064080187f13f7b880500800de700db3880c605836c000c0806cf500026c800c08012712d6e9c800a0818c17000378808411541000260c2c14002a9d933000060801021015644801e0812c53003868807608072cd0018cc849208016b51e553880a4080010f03239080665f15b4006008041ef03023c800c08057a1000c4c804e42e690002a05d314004ea13600012c08008f5d1df0882260800e17009f248012080096b00712880141141f00022081399f00032480c66ba6c00054080030197804880320486bc0030,
  0x8000a30a17bc80548b8b2c001287a52800528dd08c003208000d3024a308058202b00010e08000fb08001c10cc7a500da08000b3015af0813808003b301144082ee08b298b0000148064357e4c0026030710004c3c4a28002c080c93d0008e0808808002410800829009991001408052c701d698804208003559bf92480280803fcd019884800c09e97c001e0800265018480c01408155830000e88052050c3400c20805d3d002bf0800408263b90003a8800608000950800407026eed001a0800c830299f880c41b5760017a0809c2b00075c831a033ed8001c08001f3031b00800814cb10022608050ed037d04800e18ce9800300802629000ed8807202952400be6a68a800b408025930d72e080300e40000038b18cf0002a02a56c00127901d800522f64e40054080534500033c8060080103d06903c806604dc40003e08825cb0000bc80365a56f80006080013d0317d48082,
  0x80118d001060801c080029501fa5880060800779cc924c807803c72c000e08066f50036d081d844d7e000080809023000cb0807e08002b300628c84a20802fa5002130806212802402e204d46800160801b6b0060248048084c2d70001bc80560dd4a00070081b70d000e408038080150502a790802408f618003a08012bf0629f4800c90198c0006080002f05ca308084080085f065fe88074080125f254c00800619e32c002e0421f8004a080139301e19480640801c4f015f3c801e080139f00a200800824c5f0002447aaa800160804c7300396c8170089801500003486ee08006f10bf4c080de588a140080083f06d000214800cdc4374003072dbc4004c33a74c004808007d38ed85c802a080044f2c0d90801208007c924e244801e080050302f670801e0809b8d0040ec805a08014b10047408002050af4003c08011a700434c8010080069d0ba8ac800608075a10003a8801a080341b01c1ec8030,
  0x75ec3c00e80800259b5053c80e60805da30020c8803608003591cede482b20842d4b00033881cc084d081000060810a05abb4000ad5d038001a08021730173cc800a2807d000440800abd0039e88052080075701e5dc8036080004308005270667f90198080cc2b000198802408021dd00c7e0803c1333f80036032fc4002a09475800ec08015670032f0808208031ed00120c801407321c0018080026903182c804608468d300004880260801fff13453c803c0807cd500074c808808f5b0f00002481e208002f508004cd01207101860849cc7000104825c08002cf097a3480c60815d9d000240801a083b9bf0001c481a488851400ca0800fa7021ed0811009809000dc05cb6800020d3ebc0018080052f0106c480043c4224005a08034550016c880b67bde3400046a3b24000608125b9000918805408004a9003e408018086bd61000030800808000430800185062481000c9a2268000c1def10006c0800b93001408800c,
  0x802f2706b124833c080044500758480da080023b25fcd880545f2af0003008100f10008b0804e0801349395d8c80160800b5100aa8880c00800a610205c88026080b56900a04c805a021758027408000c505d84080800800119664b4080ba080121f00425c8004069c84003c080002f14da44801a080b46b000608808a106a540066080025708002a10435c900600801c4f02dcf8803a0803e4100063c801e0800f4f027d9880540800eef1b3120800c08299cf000498800e10f304007c08667f300006c8132080005308000650e3c7100ea0dfac4044408006bb1c23e480ba41b2c001fe052b84006208001b1008e008054037418000c081bf290001c08006080015b0c8b7c80180383bc001e08111eb00041880940d2ae000060806253000774806805c53c003003dbbc00660800c5f1bf48880120800c11009c2c800a0800509600ea080189e59b0001e0a020cd00000c800e8ffbe800060801931001fe480d80e275c00fc,
  0x64ba4006408001cf080070900945d001299e1d8000c0e38500032080018d00f1f480046ca95c014408013bb00306c800e08000d3080021d0b188100301695e001260880fc0010adf64c0002080197900cd30802a158554007e46bc2002080801949000ff081b20803a790003dc802408009a905dc6480340800e5911b38c80985a784c01c808062d70003ac800c02ce94000a0801645038f70800608ac8c1000024800e080089b395d088010023b98004876cb18000240204400240210a400820804165009438801e080055d0cecf4807808007ed006d1480ba237a9801080f1b4801280591b8003a0809e51007b9c80240e1024001e0800017080064d0b979100381fcb4000120806f9b009b5c80600804a03002ce480046103bc001208001a5008bb0804e08013df115d3480020800a85044110803c616fe8007633bdcc003c0801d75029fc4818c21345c003c,
  0x24c9540078080095f0226ec804408c59a100001480580809c110005c4801a0801aff0c8788801202b6b400880341c4007208001f3009db0826408000bf080032b02b3f901a408466d300006084e6958fa4004a03604000063d56c400240801fe700a5ac802428f1cc00164f0c3800082850c80040997a58001e080fb0f003a8c800808093e5000764800608003b9145990800c081328f00011880461a034c00440836eff000074800c59c464001808025f704ea1c80240ce464009608058d500633880580387a8003e0802867017e6c80542589bc005a0892a0004c025a5800ea0454140062087f0730000708006070f04001814ebd400ba0803d85005fc08070080015141da2080904a5d4003da0800cf100229c801eaf0370004e0851cb9000044801e080009d0b1e98803c080023b080028700e801005e08003a1049c44801a080c3d1004490820e274bcc00b0,
  0x818efb0004ec8180023cac0024080050301b2c4800c09e51400988dd03400d27755e801d2bcbe0c014c398f24007808013f3395d4481b4080238310c86c800e020708006c5f89d0008aa45964000c01b454007c075c5400145b216c01da08022e1041ed080460a49dc000208009d99e7460800a0800047080016104167d00c208016b500194880065e6604003408002410092c4805a0800f25152e2080020f519400c40804bf700c77480cc914214036072ba5402a211201800060861fb100005c801658df4000720a41540056080010108001af03b6f1001c0800049080006d0701590086ab45740048062b94002e07e180003208000471a1e2c80cc091cdeb00002c80c43595bc001e08043a901cd40806e09a9fc001e080428900110880306bb5280024080018d44a800801c298c980014237520004c01c1e80072,
  0x8024af018578803a08003df00b2d4801e0800aa909913880980802e2d0241b880301e0cf800180c8b58001c0c8ee000260806d990057bc804605836800620826e370000ac806608029a103a4a880160961c8100000c80420800e4b005c28806e22686400060adc20006c023c18001c08092ad0004b080320800427078244815608004d50fbc0080a8718630001c08021f50095e8860e080014b080022300c4dd00340826b19000654807204dd900060080134f023730800e098a7c00a0080cd5100678c80065c410800680317d800360969a8d00001c800c082d673000064800408013f900a6d4801207add8001a080263f06280c80ca0800335b0fd60801808b74c7000030808a5f2f14000608721ed0000308090080038bddd3f0803008000354906b081040800509291698802a089a62b00001c802a080024b08002bd00fb2100d0080f4a9002280816e080005302ae1c80500357c4007008009e302d74480300802a2f002214800c,
  0x8067190077c080040804a0f005b38800c080224b0373208068739f900076080451300a8b4801e080005920ed5880ec080c8110001f080062189a4001c0c83dc006c0800f5301aacc80080827ee9000584805a080026508002a5015fb1000c086669b0000288030286ac800360802a550151dc80c6080035f0174808198265df00190080467900153081380801ecb000b40804e080258d000fcc801e08006f70075d881be2bc77401500800f0b04f48480ac061254022808031ff01757480260803059079da880340809401000810805608020ab04513c800a08000ad0d485080023bc7c400700900cc002c08101bf0025f48042028c1000784660000030080003b080011b0e12e140e8080352d001ad080303707700020cc1db000060801271013754816c080803f0016d48014081f3b10009ac8024080468100233c81ba080013d037a8881140a0a4002e808004eb0030f0801aad42d4034c08002b302dcb4804808003f50d69bc8026,
  0x20f7d80098826198001c08006cdb47f8080a22c63640062054628003a4d1b04000c066c9c001e08001fd03def0801808244990004808090453ea002b4032a28017408b8fbd000070800c033358003a1840740006297ca8003608177e9000354804e1c6a10002c0800bcf6a2e18808808002cf08a31880fc14d03000a8080036d0ff3c080180800071080013371feb1004a09193c003435c2bc000c080003d08000df1d86bd001ebdb040002448040800180800d85002718804e0801a21005f64807208041f304d718803608002dd02efd480a43716b400a00c699c001408001e708004070112cd00be080eb01004a70806cafe3a800500a2d78008e08060bf0030e480b69c80f0025e0b94ec028208005510bafb081de0801e01000f3c804e0fb9880006080077301752c804e08ffd0000208005c973b3f4804612432000360802485007a4c801a,
  0x8851f300005c80222745a800720cc6e4001208012df34a67080480800f5b0143a0809e080d2a7005ec481c0271524010a08c3b003a8080800f0008c08154080002f08007f705f2f9002688ad64000c080c499004fc48004086bfab00006c800e03eb1000340c28f8004e229b84000608003a903ab00c036080092b712ddc802c08001cd03769c8066b1511000360801697010894807008004090211ec804a126e3000f41df868001808011390041e8809208035bf0024448052080017b2539b08018023580011608004cd0800581002ec5001c02c7cc000808003b300bb3c8010080041b00e16c80420801bd914d4f880fe21edd40082080042d23f2c88104263b600468059cf0013e08017ff00143c801e043058003a0800407052c2c80607a1e34008008001fd08002410108dd006a0806e17004770800e0800d0119e724804e08015830ae218801c080300d001da080960800a7b008964804808009430643d4801e,
  0x437d2400c808006410602cc802e0801faf0232f8804e085a8690000e482360800fb5141f1081f008000bf0130b08012080e97b00024c8002026818000449d0a00030080004f080014b03a74100200f0e800064cbf3880050080d655000ce880300801607001e98800a0290c4000c10000a301f5b4806e22193000240301880054081f6ab000a40806c08052a500033880480385480030022288012a1b9a2c006e093af2300002880be094674003608007450784e0807e0829bcd00021c806e042428013819e4d8010eafb634008816df7c0066080271708e9e08050644b00001c022c3800d8080091d106f9883320800251020614804e022f8800580808b130005b880e02ab348002a402994000408039010009e4803808069df0027bc80b40800139080016726971d015c337cc400820800071080040708f089000640155c002a08016e1010ba88008375d580006,
  0x4117fc004e04e2c0000604514c002e6793c8001409061db000050801c1ad9a8002408006230625b0801e08ab7df0000248032088d3310001308004427008002a0800fd103d02c81800800fb35a9edc82360805c290003e8809004bbd80004cc2460000c02c358004e080c7bb0002c4800e0472f00064080002f08000ad23c20901b814a6c8001c080007108003c707e721001263858c00720800d0354ef2880064851e4004208086990001f880720467040258080392904ad54815e0e4a28000a5e4a3c000207882000b808000a7080013d0242d1009e03d484002a907de0006002d6e0001c0800cf10027a880600a89d8003008ee480344471a4000160dd3c4002ca1a6dc003608005770394f080040846d470000a880c0080011503c7c88014cdd4e00010080015d08001eb0c9181001e292b9c000e0800fd90026d8807808008ef001df8800a,
  0x291200022080bd670006248014064e34002e24364800800804cfd00f7b880160800d3d4c9e6c81820800b47007eb8841a082d9af00015480b408033a10322e481b008011ab023d7c806a0e2bd800240802afb0914d080260892f2900001c80280808eeb0101dc805a0808351000300801e080aae90015848066dcb0d8009008348530000a8801a083997d00004481a4152be4001c080006b1c3a94806e0803cf10004b88024080d2110004008034080006708001a338dee900f00a4628003c0800fbb34ecc0800c815dd800480801d7d064a58805408001f308002a100a4d1002a080068300eb148030121854001a1c418800040806b1101e30080540800bb701b85880061eadf40060080c1450011dc801808113cf000a2c800cbc802c000808026b300364481aa0800a81080fe08010080d6d9004ec0802008025190a53808492a68a9401c80800871132b14804007cbfc006c16899c003076d634003c0801e490092348020,
  0x805e5701fd108020028670001208005fb013ed480120800df3504b188036080083f166e7481ecae6cec047a2f8e1000782d1ea0001208093b300496480060371b0004e0805077000efc80ac34e3b4009608000bf08004cd016e31000608006c501c5fc801828257c010e271bd80060080004f03c8e8802a3779c40002080ace70036a080a60801343006edc8030060ec4009c084c16500006c80860aaab0006603e24c000a080067900645080780800017080008b0b54a100480800779012f90806608076c300165c81581ebddc013008002cf0e4f2480aa10fa6000a20450d4043c03d6740066080636d016788809604effc010294666800140d75400016146acc0078028a64000e081c8a7000088802208752930000cc8050081990d000134809c96635c003a0803b81004b18800209733c00540808d5f003ff480c054994400120808cad0007188024,
  0x812b69003768804a036ae400100804511000414802c0805a5b002fb4800a080003b0800101446bf900020be34c0012867f700024aed718005a25874c00060809deb0001a8806008000495d9058803c483af000703fb6700218081af03000260801608021f5032424801201b570002408071690189a8807e0836869000294801864301400440801da50040fc84a40800829006c5c82c40800607016144801039161400ae080072700baa8801408000a3079820801633903c00842e260c0002088919100005880b41f7cc0001208064c1000fa4802e08013190027c080061154dc00140891d8700007c80100719940032083adb70000c8807606621c00241b228c00c608020290888a8801a0e426c004008041f9024e94800c0acc8c002c080015d00ac548034080984100639c802ad1d97800d275c3fc004e088d67f00007881ec4f953001020f26ac001e,
  0x165a0c000608005031a405080300801675000e90800ad3ad84003c080d7b30001d4847608bbc390000288174057970028808002f5028dc0809a2d264c00907a01e400020866211000028803a080045500423c803821e6e40036080031d07aab88016081076500585c807a08007130021f8804e22d92c005209072d3000048802a0806917002a3c800605fa78001821c0d800123cbf4c00300843b0b000294801201ae8000180231f00002af901c002e0438f000080801cb70a7a20803408046a9000438801808014a13606a880260806a2b002104802841a26400a84353b400480803a8700069c801438d9a4038e08021e90019f880500800b8d0256b8804208018710025b48016080425b0117d8801849f038001e080193306e61c800812ab8c001208005a7113b18803019aea800960803c11022abc80100b60ac01f20802f570079388384080051b0051008024,
  0x8004ff009fb8805a080319101807c805408567c0040080da29005d9c804e081758d002b2080980496d006280800a1f27cde0800203affc00d0080bc23009d7481d609a501f0000108024081cd6f001058800608233710001048046061710002a08086870011dc8084080374500054c8026254df8001e086d64001c07f5e40032080654b001450803a0800f0706707480060800083035310801408015650027b88012080018d11f054800a0800257026850801e09a01400300800fa32883cc8036035358002c08003a10099d0813c49c2d803501750b801720bba4c002a08035c300efa0800608033b900128480bc0800a3100179c80f60933f3300001081bc08c1f15000038816c4b8fa0000c08003fb031e78806808006a304cda8807c0811179000180801a08010690181c4800c020e040028080015d0142bc800e043fb80006080179f001edc80045ce794003608025bd0181f880360802ce903a4f48020,
  0x409cd4001408018ad000cc480d63a8fa80120039af8012e08514bb00009484e457d68c003c0737ac0012080135d0062b8803e099a540018036dac001608006f708c460803c059da800800801d8900a568809a080a5a9008d9c804e043e18005a080ee4f000a1480200531dc001e06de08005a0edd9400a808e18400340803e1d01380c8080020d140036081270d00085080369e332c0040082ae6f000d4480300a76ac00482cb20c008c082c13500028484fe0800d2b58dea081200897f9d000020808e08003ad00b61c808418a41c00600802c4100716480d8080157f03aa4c807209126c9000048806e0808cc500064c8006080b50f002380800a08130eb0009b4807e080392303e0d0801e08009fd3b0e5c807acd7cc0001008028db0ada60800c0810b9b00070880260209fc007e1b2d4000240801795007dc8803433a3500038080614b0083608024,
  0x811a2300011c803c080227500e8848060080d0130040dc88320803be30015f080304083f00018080061176fc808050080a3b7001fa0807e5768a4001c063ad40054108a8c00140bd1f1500000480ba059d88005208020ed063a7480020800c2f00d9408060084e9d900010080100804c73003ba0800e080035501613c802a08786c1000050800a08000a703d824803220d848003c0800fd9005780803408b4280024080169703bc70806808047cb000400806a08004d503b1e483b6080018508001a504e9410414025a480042034ce4000a08004cd5c8b008024080029508002f90058690038080da0f0015b8801e7b037c01fe0dd630001601d334000c080433902ef448006130ec0000e373fdc00940801231000eac80066f73b0002a080371b03e79c804a080f21d000c38801c5cd51000981791a0001e08038a700377c804c5c1354004e9179100014081193f0045f8802e07c6740090,
  0x800265801750837402b8e800900800bcf173ed8801216ea54007608b5f5b00004880ea0800833080f64801a080028d0fab708042088082500004c804c0800905208bcc810861cf8c002c170f2c007c08027af003d5c803e08030b9001f7881002b4aa801a6080015b078fac809c0804dc900036480361beb78002e0801ddb00f93c806608017bf2169c0803203a7b4003a08000290c2e688584033220005e0801f910060e4803007da240024549684002a0804eb3000f788020080512500153880b401da800006be6774012408007610f300c801206184800143351a000520800419015aa480180800745063e64803c22d514001208000c708000fb012211000c4b4248006223f1ec00ba080368f001ca08046080366106e22c8048b549c400180872cb9000054809069390c001a08003fb03d8808018099bc77000010800418217800080801b9d003cc8809408002b300a2908032,
  0x80d44b004f40832808003b938709080380d4f00002e08183a900042c80300800af356442c80060801c810052c880060801bd707eaec8074a541b4005a0a5af0016c0801d99000918806c08004270121e080960801475005acc83a406856c00067fe5e000040800167060858801e08003fb08cd9c80060803c5b022fb0800840000000540a2e0800be0312e4000cc7ac64009e86c1880096088fd6b00009483b202e5a8003808004fd004eb8807202ff3c009a080085f01c29080840ded38002408020ab0299a080145184e8002a0801981000f7c801003389400420804a7d00030080784505d0001e644214003c213bac01220358e8021c4afae00004068b0800500806943000428801e068b94006ad6bc78001e08012230089ac804a0af44a900000880520800509d5cce4805408080a50019ec802c03092c0052080001f080010dcf00310090,
  0x801e070011d0804a105a9c00be080047f0419a0814a0800b93008a5482240f7c7c020404cc6c0016080283f04da30800e080197907ee24800408099fb00183c805c080224f004a24803004c51c01da0828f790000e081a20c204c003006e55c0014095ad1100002c805a08003e5080051700662100660817c6b0006f4804002ed1c001e99d878001e0800df300735c8014051f440022080023b00d8f0805408001330800425010939001e03723c002408001b101c98c809c189474011c3ca9ac00240802e1f00073481187affac012c06026400920801e0b0d5ca080580acd700018b462400026080dd870031248066890d5803183710c8022e089e7bb0000a4806494293c000608042e3001f088002080089f21378480460805567019488808a8e320c001e0d3ea80006087d21f00006c8018080ed5900063c80c008006791d24dc8014086b1c10001548048047764011a,
  0x9a98b4003c0ecdfc005604b938003c0805b4b005aa080542e746800401305780158080ae0500690885b2084c1ff0001f480540efcbc000a080004308001b1718c690024080c7730014a08018086f0bf000090805a080d74d000144804e0801ab10047a0802407f308005408000ad08000e53fb131003c3723d800022e65140040081919b001a948018080756b01b7d4802a029b50015008298610000f0802a08060ad020d24803c07437c0020082f065000124801801e5bc004c16fb6c0086cb1e300018080022d05120080120800af30019b48054ce34dc0042080014b00ac308486aab4cc01901959fc00063c0dc800364b14ac0038080d4ab000af480a608053470179d08018080016f06aaa0818c08680b3000168815203844c004808ad7c004002e884001208005990990f0801e080023b03885c80300489cc002008045f5000b3c80781bfafc003a,
  0x9f8ee000320e20cc00d20807ce5009308816c45258004220800565006ba48070084800b00015c8024080d217000294805c08003a12ac8ec808209217fb00001881c8139ff800021c0ad400540805afd000364808a0812aff001918802417ca40001613697400720a6bf000603e6bb0000e1e7034005a0886f810000208022080116300fd4480480800a7b15e604802004e004002a13673800a8081353700086880be08001610a24ec81460808eeb000e2080c4082c380170080007f08e6a8800c0643a000220800e4b017b4480381306e4006a08009252f58788068548138005a13b28c0628202c2c00080800ec30225bc801808007c90123ec801c01e0b40012d76328001808002a51a4b288014059d70003008006df251b10805808000c112d08080a21bf8dc0084080e7cd003744807a081301900034080c6058ff400ba08086c500404080e2,
  0x803e2900b53c8082b99f58002a08675eb00003c802c02d56c00280c036c000e0224500060535c9000100ba63000ea0803e870467c480e008011a700388c804c0800119080062b00d5e500ae095157300001880240800fef2e8900809e080151f000c748012080004f08001c9486021001c08011fb0048d8800289786c0048151f34008408119990001ac83be080bc77003c9082f60801a170d541c800c01c58c00244acefc005e08000c708003f501b259002608000e908001e717b7a5000a40f128005c0908c0d000010800c08f6e47000058808a080035f0047fc8024152234000608003c72ccc508042655bbc0082081e2290017e8800c0e0d9000440562e80022080be6f001ca482661ebe58000a08000539195fc80480835a4002008003e508005e7004dcd0024080235900443c8010b2f08c002c07e22400b808026b302fdcc80020800fa101c4e0806a080050b005a3c80260802a8908c74080180800a97017d708058,
  0x811555000324800ebff578004004f638004e08049630004ec801410000256c7b2c80d00801a870046ec803e140fc80012064204003414f15400548f1d14001e08001af00f888803608145ed000eac8068080ed1100020c827608017b9001a30802a12ad7400e2080019925861881ca0804d9500d48481140801c45001bc4809432d984008408009ef1c92fc8006081002b000780803cc62a78003c08003730e2b308048b2c200001a02d43400c406491401f40f665c003c08005d10092b4801092fd9c000c122c640030350034001e0a81b0001e0861d5100012c800813796c002808016bd010254803e080828500066882a00801613000fe880602384d80004080153d0ced9080320801b310008a4802a080157f005eb88058080029500bd78804e080151702c8bc817008001c900b1ec81a847cdb401f4080c4bb0035a481ea05b800000c08009850b0e68800e,
  0xb2f6c8000c0e7d80001a080159b04cc848018031a1400b4021af40172ac0c500074081f741000c08803008042f1001408800a544a94009608005651916e88074101920005e01f7c4000e090aa800580cfeb80248202688019e080017b1bca6c81d80809715004434804a750b0800ba3a58a4001216489000188ac800004e0800dfd0aae9c8016080804b000a9880029420a4003a0801a1702e140801208010fd03c0b480c266b2a8007217485c000476272c003808007cd00903481600800dcd006edc81580800b7b0101548006080057700bcc0800c08085a9003e988010082307b0001388006487a340038022894007c0804613001d1c80e418ede400f6080e8370002a080b6080043f24226480ea080743f0003e080063a2fdc0052080d32b000150802601cb4c00121f9880038e0bcd0c00142927ec004c,
  0x8161b30011d48036082dd030000f8802410754000d00336600294080017500b80880b0023ab800100b34a8002c080e4c7000ca0801822f27000580800a49092f40803e08027c1008e0c801c0c7bb4001e0801c45000c30806802f20000300807e35001e2080e8117750024c08003057004e880d2080046945552c80c60809203000d9880c80810b2f000de88276062944000a080518f0007088018080430f0203b8800e0cab2c00720800b9903bba88034080004f06d6e0812208036610007b4804608686cb000210800e0835b2700019480be7ccb4800ce08018fd002bdc80100800133080016701a7fd0078083fcb500003c802008001f7080041b00cdf500460800035222000803c1891680014088fb8b00002080422253ec003c048a4c053208018d107140080ae080f265003e34803c08008e10019a4800825fd14008208026ef0969d8805008002dd185fd8801e080092566d474801c35f13c001a080017bae9850801c,
  0x87cf8000a04716c005c0800a8b00b29c801e08001990419e0802e2600dc007a080af9f008390806c080732b00035880061540840024389474001c0801bd900c054805c130b140018080398303325480c608934250000b880242f243004aa080c4d300398c802e0800469010080803608020e700107480bc18c194001e080074500a0a08046080011b0a6284817c080dfd50048bc80120835f0b00063881740837ead000190800c348688007608000e3080017b013a4d000c0802ba5008f64801a0800b9b1563808022081c63700018c80421cf5a8001a03a21c009c08013430686b4803aa73448003608223190008dc80c8085f33b000034800a08001fd11f7a8805a080ac6100152480ec082688700028c808e0801d3f054420818008001c10e71e081e00a0560022e08005650038c48012080bab50001e080301bb2800014aa1c6800460801afb00287480b0080091d66f7cc800608000b3080010d36cc21002a080f1ed0005bc800c,
  0x352d4003c47853c00420826a790000a88140d1255800222ac56400145d0dac001e08015c517fbd0804e031e34001c08007e1005e5c805a08114610042a8812e0806139000d34842602866001b001de40017a144b54001e0805c0b001010801eadedbc002408002570368ec8022084ff9f0003a8800808047ed009e98800a0e829c000e158dc800102174880072080065b084d448036080285b006a988048080009d02a738808a0800f17004eb4805a0803ff105d9c0801808817000980921d5f0000208040b029e004d402b2d80126080460904ff8c820a08021a1027fd8808c080023b382840805a0801163002c74801608002770095a080aa08092f30036f4802440ab0c00540472e4002a2194280004a5c3c0002008044f9031100801608e704000c0800223264714801213efa8001456cad0003c08180d70012b88094080102b1d63708014,
  0x969f000240511c800b008031c701748880040804f6d021180800c0dddd8001e02063400aa175f48010809ab38013ed9f784001001e9fc004202ba880044080014b00e0208066d2e47c01d2123270005c08077b9000688801601ed740062085423f0000f882dc5fbaf0002202ce2c0002080019161451880341d3160007a083989900025c8040080a6c0006217ce000d8077f10006e080235100094c80f002211400821122900018080050902b3808012391a7c008a087c8af0000788086029b7c047408043af011c5481f0810ccc003022d154001802becc000208000e906f9e0807c08142c900037880663e5b84003c0800137080018503a765004e08092cb001998806e3cc40c00540ed394004805f8f4004208002870497f0807008015b500b0d08024080617900046880c20802ff5000f748028,
  0x969e400184eb874005a0311b80084080094d0100e081d408005cb00acc8800e25a3fc003408052c7000e1c80060800dfd5213b8800801fd78002213b1d4004e080279d009a38803e08023450ba1ac800c01d42c00787fac5c004c08ac70900003c8068022fdc0078049f64022233dfd800a0080003d074fb88080a76d08001e47d0bc02e606ff90003e0801bef0077b480be7b5cb800420804919000f84800608b627b000048800e0801fff0f78bc8004088b909000024802008003d10094cc802e08001370a4ad88102489e4c02700802b3f00078c812224a3a0003a08003fd003c3c800808339710001ac802a0801549000fc8801c087cc3f00009080140c01180066080024b0c90a480340d84d4038c0801f8514484481ae08210eb00168080507b17e0000c5e36b8005a081e38b0003c4806a0800eed29c6408002025f6c00fc02365c000a,
  0x80aec5001eb0801c0800a8b008cb8801203d7340008080019908008bd00c17d0066099cc8001c08001d300d3808038099ef0001c0883ed9000108805610f47400607609b4003a0800b8d015be880080810795000e388012080788300658c80060802f7d0047c8809c08018c1029680805208000df138834805608009050030b08048080004312796080760a460400a2080006b2c03d0805002ef9002aa0808da7000dbc860e08038ff03d7e0804ea4770c001e549b3800220800a8100255c801e0857f01000108805a08006c50181a4801e01d2980006080065b0166d4800813e11c0028522f540014080c88100038c800c08031a9001a548090603c5c00300809caf0002cc804e2c51f0001c3bde58003613695c001e06f210006608004190d5edc8092080b8af001b808174080720700092882e608006a1002334831405a83c001e0800e7d015808801c0800b9b003cf0803c0e98680036,
  0x2387740018080279500257c8046080026971317880140831a0007008000590ad100804a02297c00420802029000778802483cde0000a049674006e07c8d0002a176c0c00340b3ba40008080dff10004e48076525eb8004808000c1080011b0e2cf900140cc1c000068607bc07860526b8012c0805243015e9080240801ea101001880462bce24003e080015b0800337052281003c8927c8002e847e3c0024019fa40078080ab11000774804e0a3338000608420ad00009c800c080107300846c802c3339a40060078974003408000a308002391738a50002080031300ef30806c0801237013508807803ddf8000c08036590024708028080098f0525008036080013700e7fc805a07e060006e08021e900390480a603fa6800260800bcf039e5c819008152d7001e548012080109d00c28880e4080150509d020847a080e78900630c82f408159e30024cc804808018370015fc8002,
  0x80026b39ff6c8078080f2330001a4807203294000600800011080003b94e301000e0f1bd40018085351900011c80100901fc3000024802408536b100021c822a080476f0008f88082058cbc00060b0748003c0fa9b0006697920c001e0808d23000b8880240800083365b20801a0800cf700d6ac80944bdbb401f40804d8d00bf0c80a8081720300152c80400801db7084ffc80268acbc000ba089b5670000f480ea0804025052e38805808000ef0a7b9880483d0cf8003e0807ea700290c802805a87c01525622080142089ee6d00002482841de61c001e03d000004008011a709f780803e080c857000c04802223994000380813b79000e90802e080089f0165e480721c7e5000300308d0002408003c700457881b22133bc001c8da824001ec495f0015c08016af01798880c058c2a800ea08248cf00015c808005ef6c003a080152b0220b0801e08008710121748008,
  0xd0a9000006080025100a55c802a3a41200028080021d0cbf70802a08002591866b4803e08004eb4b6c80800a0802197000da480bc0adf6c004e0800bfb29ca98802a0800c1100a91c8034049e8400fe081a6a10008e08010169f80000604527c000e08093a70002c8804c080038b01af4080320e5b64003a139cf800560682b4007c15c294001e08016ed01435881f40813069001660842007802003b410a57800100807d9f0089b88002080050902f7ec805e01d68800a808005270759788026245e64002a0802033000878801640887c00320774f80024067bb0003404b5e80012a7a15c0036080127d018f788030306978003012a098001e080038f00a17c804e08053ab017c40814a01b2040092080665b00030880720801b25176ffc81f808005d5023e1c837803643400180803805055cdc80c6096bc8001061da48002a,
  0x8019b106ec10801a0806869001144803c09cd4c00220625800030080006b02ee60800802cdd0005833b8e0017c080467b001498838a080332b000b0c80f00343ac000404e57c001408009713691dc80d2080018d02ca208118152130000c58a958001808000c108000fb08cd790006080062f5c7dbc804a082695f000298801e0809eb300103c80284911cc004e08002090904e0803229f49400280800e4b02eac480661acfa000b4c9a3c8000613be4c00480804e67025e6c801e08001b70103e080c608016e101a964804408053ff00190c80d80fd77400a0080289f000b348012080042d003ee8807802734801b80802c35001c58806c08050350058c0803c29dd5800160800f170018848030cfe16c000c080009d02a39c803e0812c47003bf88004080b8070008a0800e06f55c0006a7289800460800167039ccc814a08030ef009f488200701c78046c0800971013f808140,
  0x5d7a0001608006410188c48302035210008808515330000608006080524b00147c80b00801ba70f215c805a08001010b39c0800a080075500308480080801f670007ac8034080316d03690c80260626f80010112ae8003c0841ea30003308114080026b01cea8835a06ba9c0018080f2f9000ad48026080051b0098a8801818938800462f253c000e080274d002720807808b39ab000070809608c077f00005c801e0464f8001e0817e2500016c8036080277f0a04208006021c5c00160800fb50b95c8803619b24c002c2f51b400c439153c04680800d3d002394801a0be088000a338d840038080052919399c800601ae78000a021b4c004803066c0098082a31d00074c80240800a1302d424803446faf4007a60e0b0007208001c102dbec801e02ac50002a4579b40172176da80134080df990003b0816011de100062080049d016acc802e,
  0x8168530002588030082718d0004c88014106d20003403c618004408002514ef97080160800083080017b0438b5006208002230169008052081632500173480f004de2c00187a64fc0012082646d000cd88014a11e0000160800de7096e64801a080094f002120804008014b11b9c60805a1a1c54000801deb4007e028220052c16e2b8036e08007370031c4801e12e530000408032f9001b7880900800f0d006768802a08cd8400180802af10016d480441f12fc0034038c9400180800a75027b1c800e024a5800120801369020a4480040514d4001e843120000808004e10093708042080e42b00574c802a0805e2d000898801c0715800002080cd5100247c8036062990002208016db0032c4802407a1b4001803e24400600960e2900000c80780800209091b0c80080800a4902315c803c0804bad01a4ec8042080042504b63880180a1c989000008801e08162230000a480c6,
  0x6d4bc000a080017b0800377019591006608000df0a17848008482cec002e082b9510001c8804e082cecd00026480e4080003d08001a5087dd5008c08011d70a09c48670065cdc00540c3504000603f28800241ff980000808016ed02551080345834e8001208006fb08007370041950050081d5eb0017148042ce5ac00004080013703f34880300e80f80102081b6350000848020100c0c002a13c640004808051f7000dd080180808ce300310080520e8fbc003e10396000f00801b3b00440082ec080004343b408806e4ce794006608001fd018b80801c0800d210016f8800c080189d00dd10801a0800a6f1749ac8078080030520245480100aa40c000608004eb788ca080540beb480038080726700020882320805e8b01115481c40808939012e748036329db00072080336700bb6480280835e4b0001d4812e58ed6000d64553f40002030bb0000c0acb08003a1494fc001e,
  0x52ac5800062333dc005404d04c0008080606b000d3480160801b2f002028802a08004cf0768e48080064dcc000a084dced00006080240801a0500e298801408635d10001d080c4080015108001e705f29901c8080002f3bc568807a23a1e4008a06c6b0000c849f380016080a4cb00087c813208000c708001f3018ee9004e08048b900081c800608006c51b9d8080083d6cd000100801d890d9770801471f128000a0832ecf00033c803625c098006e027ba400580e7fcc002c304cac05ce6ab19800080b7c380084d428d000042641f800080882be90001288042548cfc004c08077b900051c806c080135d00312c80500800c41635d148060d72604006a0800b5100c690802c0b4b98003c08010bb0de500802a0800acf02dbcc80a8077ddc00c073a1a40022080cee70028388060080266902f6e880a408049e102b370801c054ac8000808003050056688012,
  0x2dd5d80044178c00002439c698004802ab98001846b6e801b608001a5142f34839a4681c800140831cdf0004708036080079d007f6480182abd5c002a080273700124080040804cf10012d880660829165000294800e08002590a16b0807e2816bc000c088534004202675800460de924003c087c039000024800c526e6c008608257b10003d0807e080041900d4e4809016436c01320482b0007608082c7003204801401bbb40004080178d0010bc80447434ac001c0347dc00ae08cbd7d00004880020d3744013c08001752c67e4804a080037102e138803024cde800c6381d3c00404119e40030080023300b1b4808c08001f70210bc8100099823b00000c814008000670ed64480ca0e41b0009608001a33921b4815e0811641000a7884e6960d4c00580867c930000fc8002042898001e08143c900273480061b8e600034,
  0xa919400cc39a284000c91bfb4000e774448004044b908015c02562000f20800c074b139482dc080b4c70005ec803c080144d000d3c800a082b31b0002b88042035ebc0170a7f32c036a08015c13133808012080005908003c7040d1d00981ca27c0078080059500dc94800608030b9000610802847da2000203c0be00016080db910017f48002105ad0000a01ee1c000608020fb002850800c029b38008a16b4bc000c5083ec000208b00f3000038803001bba80076083fd370000b48008080251300670480a61bab60008a35c9f4008c01bb44057a0bc94001982c9df0002a08002810096e4815c080230b04d91c80b40a4964007e08100970026a0800208010e70ba52c8028129c9c00481ed16400260800d553b2810802808001a51069e0800e08000ef08e87c802403055c001208115450005a8807208009fd0b0df48016,
  0x27a50002c08c7e800102644f800060807e790001d480240338c4004a08013272a2b308030096e389000010809cca12b8007e024584000a080d17d002d48805a080de9d0002ac808c04f5ac00c40572c400540a3b66d00000c81f20802c3902af18815608004c700fc2480300803577000624801418353c0010c476dc0020080622700026c805454e204003008009350021c4801605be6000689b9390002808027c502e440805a0805675005094806e07c8b001ec0800a1f01f4c882340c65b0003090eb700034082dc11000408801208009d90087e480d234ec60008a08069df01c6748098080064154fd2480462380500080717370016202269400101694dc008a202c38012e0800d0f17ff84814e08000b3020be080060801915153bdc8020283f7c00e8ceb854002c66b984001e0a2b0e300001080220a8ffab00000c8024,
  0x8000e32e9eb0816618fa2c004a0803a790489508048054b2000ae0802ab9010724801e0857a69000038800a08000c708001152af5f50014d9bf4400b8042474000c1953540008bd7fe4004615f5e801a60802c410018448054083883700004c80220801d1b1786b0800c07eeb800b408162a3000150807e0800f2500e40c8084662d3c007e692e50033e080f8c0034080061f4c96a4802a0239580012086bb5b00003c800e08005b30033888006080232f00463c800a1ef168000c0812e2f00060080020373cc002448fb0c00ac0806dcd012c6c80323ec66800a0d3e468003c0801bc503abc0803e5f1e84015408016a90022d4812808020ed00330483d82bfce400601a6b34003602065000580699c000420811bd50001ec8020c27f040052080154100cac881a008004c718f41881c6080033b22ad24802408001d35d8214803208011f5009f208028,
  0x3ea8e8007e08011fb00345c800c08059b100c15c8032080e1cb000640809408004bd00b688801a08a0f40018b9705c00820800a7b05e530806808035bd005ce0803408039af0611888054059bb0005a99d6d4005408744cb00018c801e089944b0000a881522757a401422ecfb000ba03f15c017612865003041989d800a499866000fc080019100d9a8801208033fd00092c804208167930001c0801c0805ced007d588012059d6c00780802e930952a4803e120788002808000130dd6e8802a080289700159c8056201c28001808006d3198178818601e84400400800679002a8480660800d2d0014a08020a98560008e080058faf989c801217c9a001d4080071f3f24d8803e080028110f154804c08007eb0052a4802409654c001e0800fd100162080128000f400085c24d40096100001f080004f3d0b810034080358d00376884580827059000068815c081e2f50004d08030,
  0x808be10033c080300838d250004e080e40440e8002622bd54002a6647980054022b10001e0800f07002b6c805e045a6800240801ec105e3b080360806023000504806008016bd24cec481620801cf902cbe0802a08432d700003c833608009ef2e27208002082996500007480360800d798352d080369203b40012a3e62000180806e15003ad080a6080026b080052f00605500080e63cc0084083b9050000dc80700801025026664807e080009708001a501cb9100560233b401cc0800581002fdc81ac08659f30000f480640803bcb0004d4802033a42c00420ece28002a419c240030103c7c00220820a950000908060080151f1cc41082d2926b6403300818d5b00086c805e06147000201f1a10001c08003299ac7b880ba08002090b103c801a08007570031d0805802c2800026080a8a900161c801c097896f00000c8024248b74003c0800067d6ff5c80a8080008309a08c80380800c4100cca48022,
  0xcd2fc4000c0ef3d4003a08001bb129e108074a49948001008050c9014c88800e08001010a36fc800c1881ac0058081a9150002c4814608b738003c08158350000e080287996500012080026b114dbc802043cfdc000a0649f80036070efc00060520e000620800a3911c1a480fa080134506a0f88660080024b0ba7c8807e35889c00020df4680042630d0400661f7bd8000c0805fcf005d40805208002d7015534805a080f13d0001c8801e19be04008a080011906946880028399d400102ec2b4006e2874680016036954001208001c101a38881587915d800121217b4003c51f58c0042080043f02c1e8802867fc38003208011a5002b24803c0801a890013f4807294fc880012080f3410060f481ae0336a8031401f2400010080025100bb20802c0880d800340800d3d21822080440800751012088804c,
  0x80044f4bf1848010080080f001efc8038080085d00546480100805a4d00030c80a4062a640198080031304f0dc802a065ed000100816f0000c08001a503c7c8800208009f515c404802806e5ec001805def4000c08006cd1f917c8080084a7fb00004480f03b81a400c408000a701689c81e0321c6c0404080065b003a04800a764b0800300861169000078800e08003d700622c8030088cad9000034804808007cd00239c802408026b3000604803a334c500036086526900005480c820acdc008a042f40005e6040d4004e0801dd7008b0880300800b57015d3880903e6d4800540800aed005c4081260801c33030dd480da0800d1f09a9c0807659625c011a08013d507332081ec0801445020778801a041714000ca78604008e05eb6000483c1a100032080481901b5d480368aa600006040094001f00800053123ea082962ef2a400d808009354352b48054,
  0x80492b00069080141f6d78000a0810c190038f4805c021fc400640a530df00000c80143d54940052080067f00253880c657a08c008a080018500a1b881e01b8d480134080079f0ad92085e00800883010da0808c08023bf000e088048080682d0002d8802e08013f33c79a4805408002f90074648030080016f00e994802008206c0004080019913032c802408e7ad30000248054bb938c000e08000a72c0bc08016080028d18cb3480360803a63006be88002040ed4000a0800b3f28b090800e1791440012080bc5d006f50800c08015832227d8805a2e3bf40006c16da8000c08155d5001960803008005273c1400807c0800d8d002b68806208001070ddd34804608357430003d881b80802f81001bb8849c080fa6d00111081a60868d6100005c80100818c7f0000b480180800fa700993c8030130884004426ff5c001cb1a464002a080004f080026904b001000c0800449022848802608033350008fc800408009ef008a548044,
  0x3a96140014d957ac004608004490c54c080060389040018893c0400660802d1d01aec8806208e01bf00005c80060800dc9033c38805acefc1401a20e0070008408a6c0d00001880f608024b505b28486380800137080029506643d00483ecf1400060801b91014c30803a4e756c003e08002930a000080460803f0b057fe4800208053f50021b0805208032ad0044dc804a0d87280066175174000a085e23500025880620536fc005208002e3006f908054b2fff800560800175033e14803a0801f67024d0880068cff4c004a47b388004824e9d800480800f070c8e2880420800ffd013d14804805db24001c0818d4500077480660cfb7000540800e7d698328804e0806b5f012edc826c3eef84011e0815fc50005588410080058f006008803c02f2a000d8080281f0013d08046080166f2e5ffc803c065dcc0014109ef400300801f010010248012073a000028,
  0x802c770376f880b02beff800f40809ea1001cb0800671055c00300ffbc40032d51e40007c04ee28004208001c90b4a5c800e080052701f25880488dfde80006094c47d00001480760807c730015608236500fec006c088e5190000c4807e0813d93000b608022080031d012834800c080389900c6b480269e49e8006c08000bf080015b04c5e10016081d4910002dc80482f298c0008080d4c5001474808a0803d1b017480802808002bd0177f0805a080029325632c805c08004270149bc812c08005c90073ac81500801d7d044abc80de080089f2fff30826e098473900002480120814687001950804e083942b000084802cc6b97404020acec800f4234990003208003b30e668c802a08043f9000568802e080534b003624800e080517101570080048ede980042530c34000608002332799a8801208042cb00192c8074549274002ebdab00001808001010139b08012080317305a5f480020804135003748809a,
  0x8065f30008c4800e0803cdf0007c0800a0f7c14002a12c07800b4080b2c3007ad0800c6267d8000208005d1004bd480282db904013440f6ac0048080b8c7003ab48060044f840004dcc3ec00d80802dc500102c806c08002d70eb8548056080341900b7d0800601a0a4001611f2980048080279b001d588012080303b003bdc8012116e80000c20b2d8003e16c3cc0018053ecc0004d20c54000c0298140114b7b8bc03d2073d1002be36ad94000e080018d4002e8801c080027703510080240822fb70009a8809815461800360805441007f24805408039fb000ea4800c082068f000dac801c080059903eb14807e08000c702b3088222080015125e84c8054080033735c874806808019c700653c80280a1ba4001a081ac330003c880180654e8002a0806d0f0018ec803608024cb028bf8804e099164010c082a875000474809e1889a80358,
  0x80b22d0002a0803c0801115004c988084082ae530005a08030096d80026c08005ad5e47b8807c080273709ab9081b8090008500004081c00800e3b3ad040805a080e875002634806e1699f0000408a1e970000188008080b7c10012c8804e08008c3001cac809a0836bc90003a88032080116300f0bc807c080180700be5c801e07929000200828ba70009b0801e08055ed00139c801681ea1800561e9314002e080026508004a900ed0100ec080118300f938805e08094a5000c2483da0801a8900a438802a1ae1b40006049178005a0806e77012274801002a2dc0158bac98c02f47821bc002e08014b70e6550800e0808fd5003344801c812094000c4311b400182308ec00980800d030053d480160801459151938802408152b7000570803c75619800540bf85000603e667000180800301054b40806214fb5400cc01fea4026a1f805002c4507d2800280b740800ae,
  0x8005770adea4809e3bb94801fc0804c8d0090608278039ef000521000017aafe2c800e08002331d8f70802801fda002dc0812c6b000618804e080356f00057c8018081d6f9000bc4808407077c0086081d023000448802e08004d5003a44800e042df0004202c0a400249b2d8c006608005770800581007bc900a0080a5e30002b8802008001f300d8588060afab18003614659c004002b8b40054b9dd7401ca08058f900a870823414f6d8007608001254161b4802408031ff07f59c81b808010690039748330080043f78bf74800408078d300645c801eb478600018190a70004e50ea4c001208002ab289c5080980800f7f639d4080280802195000c30804810000650d5060800c084391b00004880120a377c0056086c883000058800a054324000c0800871848ab4800e736510002e0b4fb400480c02ac00200807f33000ebc80d82fe2d4002a086c800010,
  0x803d030069c080d811dc9002900251f0000a51a614002c0803a1f0009148018d0655c0016091098004208009eb453864800e085675f000268800408389ef0001808002080214f003d54802a1797680028d91d4801e608001f30c7af480ce080386f0395f0801208002bd01e07c80120838f7d0004d88028080197900859884a6080df5b00346c805e08001d3074a30801a019fb400483c6064001e01f250002e080049d04a73c80320304f0004c0365e80030d4536800063b3ed4000c08001f708004a3008b75008a0872a0019a194cfc01da087713d0000388034084b8dd0000308006bd5c7c00321464a000122d5b94005a07560800ca03f62400de05596800301d3f5800200418a8002408007db005630800a315cb40066080004943a670801813f800001e08001fd011e5c80080801efd0ff98c8006080040f08009550039c9006a,
  0xcdf2b8003447fb800084081792d0002b88014080016f2d7790806a080089b017424800c0800469016044803210f900002a0800ed15d5ef48058080119b187dc4802c0804df9002adc805408034c90015148042180698000402973000060803bd10019d4800608010930119b880540803b71000450805408000c70615d88042085b4110001bc82d001e1bc03260800e592680b8801e0806f4d00bdc480367f0cd0002e744654002a080010f5badc0806e0575ec002808255eb00015c800689d7680054d8b8e0001a0a5314001608059ed00e1008002081efc10008e48084795f4c00ae1e6da8005e03c15c00381f9f54005a30422800049216900038080092b233ec080be7de7dc02b28e3b600212033c0400400800b1b038afc805c08003550c1b5c809c080229101c034801608012c1141de08080089c3c10000a080040800335140148804a148dbc0022,
  0x800f470010a0804208017e11f6d74801c0815b570001ec804805db0400600743c4004e081764b0003d8801e098aaef00002480140c7570f000004800c186c440012081338100026880060801bd10093f4802e082f48f0000f08020080031d007d90805808002230a17c080e00800049080014b06da8102c20801d63004f74836695bd70011008003770042b0802408a14310000b880240805671000980805404e98800460805e8500768c800e08036d10055308028080061f098820806c08000974e53b8801e0804d9b038e14802c08005d50800727002b25000602118800ea17ddac001c08023d5002034801208036610182b8800e080024b058ba4800608011a1035b10809695941c002208f9a2b000060801414bb38007e04d774001608085fd0007b0801e09a17bb00000c8138080127341846480d208000831c7d00813a0802cff0009a4854c062a2c01de0800851058758801a2a72bc000a080089f86a4b08038080217303b680801eb0d1fc00ae,
  0x390794001c080a301000474805a01cdb8002a098a0c00080802a2f0147bc801e080028308004d500eee9004001cba800ec0800edb11a8f0808a08001a508001f7054ecd006a08038d7038208803c0804e3d0074d0801294e0cc006203b6c800940823800410024920037e0802b3d0009f4810208001c9388ba0801627afbc002a080042d1e91208012080098f004cbc8006080015d08005ad0156f1000e0ca7bc001c080326f00837c802c087268f00002c802e080013d01cbd880a8105408002408000d30462f0801408003a9286fa8805830565800500ba268003401e93000080802ba9000d6080520c41f4001408115ff00250c803c2fb754000a080023901339880b001c1d80028026d18044408ecd2f00003083fc08052db000dc8801432a8b0000c09f6fd30000088036083aa9b000044806608019510035208018098ef8700001080363234c4007e0800167015268803a08005172adc8c801a,
  0x80014b0a02a881ca02bf94018008007c919f3cc802812ff24017a0800f0d03f93083141db2e80060360c58001e04354c006c609ed4004608001cf00cd688030080947b0052f88012080391d054b34804a0800c6118f77080129f3a1c0040080121f001b54803073158c002401d9f40054080125f11bc5c80320805945007a98811808189410011e880bc08018df01f8b080a808005574358808024080111503a238802208000c70155dc82828cf550001208000b3282b1c804201edf8001203bd2400201b265c00780c1684f000004833a08002a102238080141fc318003a040d6400c80803325000a5480065ed9d8003c0805fc500bff08088080c9e30003c080e40801319170f2881149cad70004a7d79bc00360a5b3000600806b230100f08096096e5400280811f050011ac805008004bd041c74802a08286510000a0802a08773110000bc802477f12c0018,
  0x80025f0800283017ac100480b81100078080044f00ccc0803e358fac0196080013900eda882de08011ef004f3480a80800223080055d00f1b500060801ebb000b8080160800b7b0d2564802c08002c5b5bb6c80220800089056f58803603ec7c004801ac7c000e0a73e0000c080229f0259b880401e19f800540844aef0000608278081b2db000230822e04a74400d60811d350005b880080800959191b58800424e0d001220800a210017a48046080f137000180803c4652e8002c08100610002b08040080011906dc50803c080030104fdb880026f1fb4029a080035b00a7808054080067f040f788114075350001814f6800064080016700d3c8800e080be0900514c804008069c50041c48078025104004408024df00e45c801c2533ec000c084ee0b000384801808000bf01a55c803c2898fc000879984c000a080095f2c8158802a080900d0097bc8018190eb400480887f3b00003c808a0d4fa0000c,
  0x800a490ce9e8800e0876b31000044802a0813c25002128809c080139d310600801c08004c1ba6d0880500804b3100239880540f54800096025304002e0802f830a99388036083835f0000fc800c080083f004ddc801208f94a3000030801e080254b000bc4800c0800a1f02f03480ce080c1db000aa0817408221ef00068883de080031d6ff454824008003b90299ec802208053470004c8809c08055fd02964081e2084d3d5000104805a071278001208017d5010124804c8a333c004e08001fd031770801abd08fc002e080206908eaa08018080035b0c38d0802408003a14ccd88801a085f29f000064800c0800b5d019c3480100804d81011cac8006b00f10002408000ef4ded88801e0e577c003e0595d0002e03153c00f009f4a400140249ac001002fc7c001a0800af303f0e8814a48cefc00280645b403e0080015b37748c806408801400480dd4fc00387463b40018080143b1ab0c4802e,
  0x82011d00034880a40800f5b004c30802208005d101dab4800c080006d03fad480200b18540028096915f000024801e08006c5338298808c0aae70003405a5b8017c08014cb00a4508040685530002008015f711bb10829e07e84c01c40801c4f00292480ee0890d003000800955005a908048080042508004a90054610020474520001608096d300323480c2080057700e9f08078658580007eb0f3d400900812a510000f4806412ecac0002622d4800343f41d00066080007f2b2114806e635b18007807e5d800049bc370001e080de4f00228c80060809e870050e8800e0807b4f00eb04801802aefc00700800b9b060a74816e0800757035ac0817cdc9fd800402e35180054045960001a02efac004208000670c7768803442d200009c350418000e08002591b5a5c82821731e8021c08011830d44108046080139300762c816854e3940036,
  0x8001cf05cb5080c0183e70006ea0bfec036c187a54012a080083f0030a8802a096924004e0383e800a477b3900016c1e714001817a48c001e08034ff001f38803608cfe3f00006c800801f43c00480800dff001154801c080004708003fb10f2fd00260800c25069a8880040806191004500805a70ef9c01d60c6a60010e080087155a07480d80d2a840004cea90c006026697c0054024b7c0006d19808003e080c7fd00772480340f27cc0002067a9000220800fb3006864802a08247ff00007880303e8e4800720b5a34004808005a77e1e248042026e800014080244d0011f8805e0802d6106ca14801e080034708004fd004e610012080076d0e9c1c802008185d1002014804c080017f0152ac81b6031668028a0800df367269480a6103d2801b808008210027b8810808046790005088004264570001e04f1c4001408020a10e51a4803a,
  0x2c640000805845000100811f590003f080180800a810047a080263a7a64005a528be00190080b9630003c0804409eca8002a085bd1100026c801634d1a8006e7ede2c00303091fc000412e7e400380811ddd000ba4804601df88001208005810028ec80923f193000280805b790128a080620802209048cbc808402c2b401c619774800e60d93940018054b4400421ab6b8008e09e82c00900a22ac0258136b6c026c0801ba701c924804208000a70215c0800c04bd58007608019b50022ec805a080164f043008802a1134cc010208007c90071708002080059f0279c4803a1572780032080035b0dd7348012108e50006008020b909fcb0800408008f9070e7880540801df9001ec0803c08000f108001b1022819026c0800eed024110806c080009508000bf033ab9019e08003550d957c800a06f1c80056080b07b00035c800a080028770f2d8800c,
  0x800727006848808808006830312188036080281f02697c803008000e540548c8020080277f00119c80280ed8940012b1b5f8002a08033f1003c5480180803a6706e7b4800e03b9c8000c082ae4b0001d08082293f6401e601ab800210084129d00006080900e0ac0003e3064b4007806fa3c002e0800065080013393c589005a5c522400140800c0755837c80047ef42c006e08000d302b37880ea1eff4c02620800985716ee081280491f0009a0a9cec003e0800097080028d01bee100841763c80016d6d30400060ec5e0005a0800cb9066c24804a026c98001e03f2fc00460dec30001a1ed0ac00280800bdd001e3c80660d0380003801b3b0003608013d90839cc80c60800151333628804808056d50018e880d008000e303973886fe080010f0800167011abd001c03a194003c1995fc000213896800460854e0300003c8012022a280024,
  0x806227000ea880ac133ad000b4080007f46ed0880b40805d95025bc0818623d5ac006e09a178002a0802a5f00077c801e331e0800100811cbd0001f8803e08001af01e2bc800a2da1b8004a06533c005e2a34f80042080963b0001d4801a0800017080016761fdf10072080cd5b003ea480124b1228004215ca24007c08024790dde448174876b04001857e334000208023bf005a50803608b552900001c80283bde340014116f8c001e07eb50005e07398c00240804e9500f02480aa080416b0100d8801208001a36dd96c80e80869e1100006c8006188328005020361800120e3c6c0028080263f036f0c8020080649f00067c826a1346f0031808010730222e0809618d3dc02dc080028d00a57c804c20d75c0014bf166400100389f40030807bc4007e080022301a280801a01e78400284e1c8c0018087114d00018c801a,
  0x80132d0913b0801a0800295078ae4810e080137b019d00803a09ec7c000801ddbc002a0800bcb005428801e081929b0000bc8016080094903a8c0803208257a70000c48010089f1c003c0802203007bfc8036141948001a0800e2704368480a8dc0444005e59158802360890840010080098f002d548012059f58003801e448005e045e6403fcd0406401aa0809751002d3080c0080013d03ae30803008011fb052230800e45b144003c2bd6ec000a089a92d000018801e0572dc002024a904004008007e12cc574809018861c00260805cd1002800803608006ad05d95c800608029f3000a2880d20800cb500b93c803a08113ad00033080029d330c002a189058001212a994003c08b13c001e2a79c0019808000c103b93080280841945000240803c4b2e9800200800da3026d68801c080089b014df08420080230b000ed0813408092b90030388060,
  0x17f7f8009c17c87000169a605c006c4bddf4001e0800049080009d2bde5100660b046c028808043e7009dbc80540804faf01d2d4841406d0a400141b45c4003c080778100325c805e0801999010668801a389594000c218a0400282b0f5c00360803ffd004080807208335e1000054801a05a868005a081af69001574803a4f6740000663f144005408020e30007a4801eaf7af0000c30f5880008080022301b638804ea2efcc0018080b015004afc8064080060d0054b4801e08001df08003d701b709000e0806d3900028480482a614c00cc2d8ca4001208001d3080035f00a4f10088032a60000e04e25c00c40800301009504803e08000474a8940870208155f30000bc80180800d4f005684800c080050b004754807c0800617028cd4801e08007bb0141c0801a0800b51031f4c8084047ffc00460801d7d003a08801e4610c4003808373970004cc80240800223025fb4809a,
  0x4b301c00661574800078080025102f3f08064b128f8003c08009f70eec5080182473200092af4b3c0040382614005479d94c0020460a14074808033a1007824802c08004270054bc8004071bd4005a08070c700beb0801e080008b08000bf081d8d001a0800b65490b80804602c91c001a080616f000c40801808347810000d0801608388cf000384803082928400320804fb7001c6080a00801f3902eaa08066080283f04d364806843c93c005a08009eb0025f0801e0800083a9bdb4802808097c300036c80a814352c000208004b10088f0800696b66c00a81388fc014a08002cf01394081e00801345086a8081440803ec9000f3880e40802e850014f0803c080074b02d0c880120851ba100005c804c0801e490972e480060801567014af0800c01c6c8002a0da8d40036080023b006ac88002080009708005e704694d002a08007cd009bc0807e080d8cd0001dc8064086045700011481eebc33e0000c,
  0x80605f01ce1c802a2c4e680034080010d08004810184e1001e080103900e24480322e04c0002ebbac4c00143ae9f400282175b4003c080059f010d4c805c2246fc004e4575e0002a0ba62670000048094516c2400021c1d20001e1efbb4001c9b2bfc005a08002570f55c88008028cd8000a0800f9501134c8048353acc001810f1f400240bfacc0086084ccff0001c08144080118311bfd8805e12ec7c01403492dc006c02c70403f6940af800a80803bcb013b5882b01dcce80018088a4f90001388024080512302af3080080806d5d000980800401db08001a34679c004c0a3dea100000c8008080005302c8cc80ca1a37d8008a08009710ef3f48014083308f0006bc801208087170070a880121f799c000a2282700054037698000cce643000620a2e74007008037ab034c8c801206070800ce,
  0x8012b90268d0809c080205103e1c886700801f9100fee880380800161017248800401fd40008037244000520802a250271bc801a08064c90004b880280800463006a0880060562140012a1e0080030080af2b008e08804e09b3c401040801d7b10fbc4803608619910000e88190080089b2de9b88014080026508006650087b1001607809c0006066af8001e0801d4100120c802a873b2800260801105019d84803c080006507aabc801e0436e8005e081942100110480140516d400b4551e34002e08072d9008ac0820a91cd0401200800029080004712fbc5015c0800101049a9485109f7e0c0068080b4c1000224802a0800dc9010630800c043ef800300800833004ee8808a08006a301d30c8006273308004c0801d4b02a6c0800c08000a30c982880380800e950210b8800c080005308000f107ada1003c25b278009a0800683bc82b4804208016130557d0803e081bd9d00194c800c24d75c0018968b6c0048,
  0x91c20006831c690001008836bd00003080780c5a0000240d99680030184cf8003e364ebc001e08129b5000460802208008a501292480380800511843ab480d6081e611000240801208003290a25c4801a08004cf00464881240758a000fc032c2800740825009000c40806408c4795000018802c5d9020003a0802b3100056480080e0674000a19ed6800d8080085d00997881c219625401340800ec30014bc804208019db07a528804808118270002a8801e0802ee70025e48018032b3c009c080610f00105483dc27ba0c00200804627018c7c8022b3aca8005a080ff7f000bdc819e0801b6b02b878800c08002a10618f08032081cf4003008977290000d48042059828000a080028131cc2c802ca7923c0016088f8d50000f080180802a650008a0803208005db02ab3c80040e990400b60808939000578801e0801df5001dec804e1214f000cc08021a100db088024,
  0x82b111000138801a0800e590074cc81201f7834002a9ab46000e408653ef0000388298970668002408007eb001ce0806e0802803000764805402ad84008e08018370ed900807e080157d0156e4801e14a07800180816c450002e880140805e570012b0800a089dfc90000fc803008016f700183c80240809829003384803e0c2df8034c0478200240080010109e8e080720818f6d000444802c023374004833a0cc006c2b501c0028080161500293480ae7e0d500026082872900008c807c01c9d400080c6c2e30000048028312da4001a0800e571104c8803608006410267ac803a080247d005e38804808020ed004578803e100004705e48c8030082d59300034c80580800b2900254480620808c53000518830604b644008231fd880386c06d64007808009f5006a3480580f3b3400320a768e1000008806a0800ab5005dcc80c008000f1080020b03ad0500180d065c002c04c094002e,
  0x8020b900b580801e0459cc004a0809eb3003ad0817e08019990844bc8006083b3b9000438819e03aa1c038a08004eb0043f88336089feef00002480203f22cc00180c98c530000048024080109d0144bc80ae080824f0018e880400956b8000608000e908001af022c5d001a08007e101157880180800fa34d3678800a08009f5471084803c1497fc0038080003508000a773705d003005243c00a0080e83d002fac8024080060d0315e4800e1e0ad80058059da8003008014bd0644288002080033b18eb24802a086784300008080b201c32c003e080078b1ec02080060803ee1007004805209f15005a2080a001001a14826403ff440036081e265000328805a13304c000a0594f0000614acb4000608004a901f248805a8481cc004e789a080024080003b080033d077a0100322b64a400540803bff00cc648004620f4c001208002f500c828800c0802aeb0053d0803c476e38000c0800b2d06ace0803c,
  0xe5530005c080118d001018801608011e7019734805a08a6def00001880e61f647403049709440224a5dc5400240815faf0000a480ac080009d330b9480542509d4006843a1dc000608319db00005880c6500804002a082255300018880a60800ce30013ec80660800fd10072c0804408000a77bb12881360802a6d01d664801e080314b000ff0800e1efcc4001e08038e1003cf88042023b54009008002830818848006c29bd800226eebfc000608000fb00f7f8802a080062f0a0f2c80c008048b90015e4804e38f538011603f8cc05be0801c99001d6080520800aa948920480bc0b0aa40036afafa800b408026c30006b08028026be00042080134f06bdb4807a08000df125d8880943a5fc000120801a7d01debc800603b2b0006e78c6c4001c08051b900476480240c0564002a080032911dd2080082ae17000180800b110a3ba0800c080b1dd0044088004,
  0x853080018080074f2aaab8801208001eb044fac80f0a6200c037408001df08002cf00d24d002290bad8001ac6724c002405a58c001870e214007279ded800528a2a3c0050080029501bd3c8078080023301677480d008003b324c74480de0801d53072a38806808033c1012b6880a0025bd802ea049b4c000c08002d78a73f48010080047f09ba9c805408256e700081c800824e01400122cc9200028acac700002086e6c900008c800a66bd18006608000c1080018d059cdd003808018ad08d97c8046083868d000150814607c0fc03f60800551035f3880c008888ad0000c8809053d728007608021c702a66c81280cbf23b000004801608000e35b545080480800047080008340d0a1000609ee2c000c0b6ae4000807c42400521351c800e6082211b00017c80040e7ef40162027ff0002c18a148001008001c101e648804814b158000c9ff7500060,
  0x80002f08242880246d9a7000480800df30024c080f2143a6400f608014d5006d10810208063f500061480e205c658004a6d1dec0042080489700e0908006080e0030001cc803a099510004241c99400240800a1301046481b80806023001fcc802a080016f049d8080c00801ec70013008004080b1790004088090081eeb1000b28801404927000f6020e6c03e80751140036080300d008058801e08032170006fc803033e9c400020800ffd00f3088010080491f003fd8803c05d0300038038ce0001c2660e800260800dff048224801c078a44005623d298000a0e0604001a080269b051770802223439c00560841551000140804608000f102c13c8260cc377c0244cd13f401da39cf7800080803cf701be18801e08090c1002684803006bf540042181f18001e028bdc001098f1fc000e33737000540804b1f0004188028,
  0x1e270000c0825a8005608019330959d4807008070f9007f14805a0911ba700001880261b2bb400a0323a8401d40800d8d06f45c8188ad4904004e4fb4a8019c0800fe90088e080f208003fb0f75dc800c0804945025d9c803a0fa3b0007a0cd1e40058259b24000c08032b3000ad480360802bcd0b80f8801a08b26e5000074801808000a302a494800434c05c007808003df00c80480920800239678f08801e0804429005e54801608008c3036ba0804a08991db000044803a084a2df00004880de08041bd006a148128038d4c04d2080b76d000738801408000b5019ac08012080283d0cec9c801c2d1b6c000e08006d3035758804c08000a701f1d0801e0801ebb002b5c8078080065b00d584804408003d705839c802e08002d7046b6080ea0809c23002b8c801808016f901e6fc800895f3e4001c0800815057cb4800e040a08005206096c0038082356100010480700803995036564804e080ad3f000f788108,
  0x8516a700021c80368ded900126098c8d500000c810e182ef801740826e0005a080064901863c812268c8d8009008004190069b8802808003712c0a48803001def800cebcc1740034085830300003c801e080047f00610880b60a437400060800ceb0f08e080240817281000a58804e515bcc00600800ce304a11c80241ded3c00a807eb5c01180802af101940483d41e11240048308aac000a022db800440800ed56ac9a08006322bf4002202d3f000780800c0b003420801255e3e400121000017986568809803c7a80496080014b08001fd026335000603dd1000320806a870180c4803c068d44001e080010f02ef18800a0807ed3002db4802c08008c300200c804c080215f000b0480a40803edb0003a480d60801ead0013e0801a02523400963e36c0009008009ebbcdce082ac4890f80070126e280036080775d00024c802c08348530007dc800a,
  0x3ff788020e2572d40068082bd170002248028080f2a70053f4802ab7340800300801105007ed8806608005d50071dc80180809df100423c80200c8f14000408004270aa2ec8054080033d02fafc80f612969000089233c001140803f0d02e9a8817e080044f004efc8332052868000c080065b0a76208018080040f21f8f080060fb66c002208072770019e08078037bf00006080003b3e72f4804414fa7400700d2e4c000c0800f07499e8480021825a0003a0221c400420816cf30022c8812804f8b8008803eb9801200401e8007a54a13c00de081612300081881e663db4c01ec39e324002808003b35d4b84813a2f6ef001b627187c013c4a1894006808fadc000a1f1448000805be28001c0ffde00020afaaa0001c08001193cf4f8800c1ef87000020e6f74003408002590168248024,
  0x828fc7000118805801da180110080076d13a2b880a2219e3c017a080022302a53082c402e958004c0801c4500b25080060801c8100387c802c7c3e4c002e08001250800191084211004408002650514e8800408008f502c520804e080010108002e304f2cd000c0802bbd00674480aa04d27800280800049060858803c08005c90a5c9080060a773c001808002c5080040700abb50044219ae4002a083295d000268802817d2b801b636b76c016205d588001a228a1c0126a3ee78051c08001375f63c0804608223c3000084801412d5dc008e028950003853b6000022d4ffac0050495e2400300818b5300064c8016177b700036091309900002480060520c800260ca30c006c055d84010e0c1f48000446b0f0001e080078d0027e4807e0b3448001216c104003c0eba1c003c08080a50026f4803e08008db23ffc880166dd7b40122,
  0x807925000458803a0802d8900ed9c8044080dd15004a9c800a080003b08000973965e9002a08036e901a3f4800c028d7c0404094a9c001208003373284808004093d741000018808a04af64021e0800e7503d77880300273b802fa1f22cc000403335400200804549004894807608014590559e0805001c900005202e4dc000c0803865018d74803c0800e1d04cd1c800808011f512154c8022080599f0208988012080d2bf00744c803c0d7cdc00420907687000048801e52a31c0002080008b080011502d989005401d110001008001f300a7d080360803b1b010c148012080177b0009c0804808008bd004110813a08074e701186c81d205590800860708bc003c08015650b890480460800b5d36c61881440812fa300018080e4762168000808006b98d17c8802e21c024002408128cb00021c813a08103a3000130825c088facd0000d88126080013d045744807808545810000fc803e08198950022a0800617f9bc001e,
  0x82fa5b0003cc80608548bc0050080060d086f5c809a08000df0181208006080551b015b048042080102100e910800617fb740008082782700040480469e7d680054080098508e200808008050e30023008004080485b00187880780802e330005b8801e626c640030080368b03488480500a638400160803e5700d32080a4206518000c08001b71fe640819883fff0040808000170bae008016202dc40048080062b2ad7dc801e2760a8005a14b08c00362b5d0801aa4cac04024e080fe9f0004b880100806b05002aa88012b24ff4000202e8b0000c101a88008e0bb67400360800509580cb0802a761a9c003e03614000642001d801162f5c2400e4199774001e080a5c5000308827034d738003a07a2ec0044080340f0005848070369d2c005c56231c003a0804d4101716080a20e7ec400021b71d80078,
  0x809f7700105c80a8080819d002ff480620c37a800820800d1f01f02c80120800025094b9080d87a8260003208038b70008a4803a2bfff800200802a89000b38819e08005c9036a048004040d7c00248af47401860804fcf00ff9085340803c2900061880120800e3b004bfc800c0804bd902187c802c0cff2c006a04ede000080800ae50089f08036b51584000c08012793b935c802808000b5080050902cf6500322dd3a800940408f000420801567014c34802408016f7000d4480300db594001408001bb01b04c80a2092fd800ae0843c630000ac807c0a469400380e866c000c080010d03ed148070082706d000114806608004b101d19080080801ba70073c0807e948904002a3e12f000c691874c0100388dac010806a9ec009c0802135004a348116087004300007080e4c4aab801f208deb5900003480a20800f0d02468080d2080afb700a0dc80120843c3f0000688022,
  0x80f6ad000654804a080018d0130f08006080850d008a3480360803599001268804e62c8c400243c502c000a080019908004c7016861003809c1c35000010803c080a459001bb880121ffbdc001e022c2800c6047f2c006c08022210064c480be0eab88000e08031b105f9cc80520390480038080c6590003e881380805419013fa8804c898ec0001e062e8c006602d2580096080004f0800239051edd003c0806d25000924808a08001855f6280803808002e34c997080940946080006080013d0800377011fad004a21f69800a00800cf7003d38800c1895d001b8d8a78000b208157e50013148014984ba400dc27f3fc030e67df60001e0803e23001244804208011a5035a20804e023fe4029408024af02938c80ae08190d3000ac0803c2674a8001c0801b6b0008708020312c50007e20353400163b7c48004a0808f5900164c802801cb840018080b7ef0002dc8024,
  0x828d17000948806c080004f2b0800803e24bb7c001e0800a81a3d9f8807c25e570001a3b2154001c9ee23c00020800da30030e0802e08003ad004614802608011d74d0a68800c08383ef0000a0800a221ab4008aa6a598002a0b1ef40054c0fb0401327db428038c08001a339298080820815e9f00020480f60829ce10000908128080004f1a374080a80f179000d6081b74b001b848104080154100b9cc803cccda9c008e0800a97003c488014037e80001808066b9003350807c6006d80024abc870000e0809a1b0096448028080223910041c802608005510924c8800a0838ce900047480660800ae5001f38806208002e3016e2c801608016eb03f4988012080085301098c80a40805aa902d074801c0801e070918b480d40802b310162dc800a0800fa1002bc88012123d44013e0800d4f2213e880480800a930033d8802008027b9011e4885ce9ae534000e1a4100001c1a92980012,
  0x117cd800980807e3500054880ea080036d2fb1a4805a05fb10001605b5cc000ec06cf8002e4d376c000202c968002813de08009c062d600014080b8270050d880540801a03065150827c080b111000908800a0899d0d0000fc801808002871362248026081e55700075880e808056f3000f18832c0809a75005a20818a0800281012eac80420800d7900916880080a33017000008805a118454001608064090004088006080025102f544805a0811651000168802a080ddcb00015c80247e76a40108082129500006c80b611ea00000608016550241e48046c2c6580066080a9c00440200bc002a0a15c000061e531400a008002e700753c811ad9ecc0006c138a9800020d143400a80846c9f0000ac83423ade10013ca1c3e8005606ac24031e08058c70012b0804e080010d02dc44800c3fe2ac002a080046306f48880102a14580018,
  0x80009d08001af0868590162101f9c006c08000e5034f3c80ac08101bf004284801401be9c001008001bb223ddc809608057890015908008080e84b000220802208001af08002690135fd00145996fc00101bd464000e2327780076080254f02cf4c800e080120d00afd080100801537000c30800c0f17b8003e080116f0017a4803a7aa4c80044080024b247e8083d6080458f03662482940dd48400b0080015d00d1e48244527eec003818c86c00124eb950001631f854003021407400a815543c002c01ef340010080097705f424804a080071fb17b88803025ae2800165c2854000602b6b00026080074ba4ab5c8018090b24100002c80120826689000cd0800a0800b7b21ec4c800803805c0022080079d8cba8880120808e51002bd480ea0800269013410816e08000fb2d6d748516081b331000558806e0818e9b002494801c285b7c002043d464000c02af5c003a,
  0x840a1b000144802c0807b3b002a8c801008020ab0eb164801a0800b570026f08036b59b8c005a0cdab00018080006d02eb40801e09c59c002819d9f4001a4000002b8a5c6c0ba080eaf5000494809a08005110084d8815ebc68c4007e0803aa90056608162db8e240016080036d06e55084ee0385c401b008ef66b00001c801c080293f009dd4801a09767800100312d8001e08018b3013f8c807ebcdf90005c08021c7008fc8810286f72c000408b35c001804fcec0054080c8030005c4800c264ffc000e080045d0324208034080d9810029b880020313fc00760800269a807c880024e0d9400465e53d80042b9dec4001e04ff98001a0cb53c002e080004708000fb06bf59001822843800180368b800b60393640004218ae4009c080562f013e8484bc16389c015202cd80017a04361c002e3c723000ec,
  0x80060d0032208052086c5e100003c80d2080022d07e108801e08872e30000b4801408654b30000dc80300800eb7008e0480160800773876c48802c0801d690019d080dc0803fbf0222d8803c08001b10085e0803c02d6a8015c0807133000330804214ed34001e0804a7d01ad30802c080566b005878804602a81c0134082a3b50000dc8186080468103bd0881a2080553900b1b481280800cc74970cc816c0814cf50006e4800c0802b6f00dd04801408005650428ec8018c84454012a07489800440802a970280a0806457a4b8002a02a624006ed0fbc800160802d4d00068480860800fef1989b080460802f4d005a6c80e60827f4d000298802208008e10058a4801a083c2830000e080700800bc30034808020061c4002320809f7d0069cc83da08001f344a458810c0403b002183f1be0006408006850285d880122ab244001208002ab0647d0801e66ec34002c0805437000374801e029300001c080044904fbd88006,
  0x36e3b8001e0800dcd80b4ac80680619ac00120802303001cd8804e0800b9b0137cc800c1ac114003a0888e0d0000f080020812f4f002054802403e6ec0022037380000c1a28d8001a080011902ed9c80121f2af00016082cccb0001a4808008001fd077be4801608000a75cfe6880c60803d9700aecc80860801e3d08422082683e103002c6080ffd900578c8016284bc8001e2c18ac00620b09b6900000880d81dbe6800d005d5b800380df6a800180a5b211000008800c080391d00c070802205d6fc00480812cd90012fc8008080690b01801c80406e967c006c08006851545b48048080033d03738c808c085fcf500010c8034080038f005ed4801a041a50007674454c0078174a74018c08758bd0000e48036080010109d95080d4080564d0002f8809a0ef6ac008c1064bc00e408467dd00031c815008002d703851c83b8080022327ee44802008160f100022c8042,
  0x8063ef0026dc805a0800125080015d187279001a0800dfd53596c8012082310d00061080960308e4000608001510800655012a8900180e5bb80040b376d800d20806c7d00398480060800925002748807e087bc4018217c618006c09040004e40800bb918319880305bc2d801260800ae723b44c8056be3ae0006608019ab0029a480466d3968002c08096a900bcf080100800047b8f470802c0813d2d003c08803ac27d2c0080080703900080c80540813931000194803008002c56c5404805808005e700a53c801e38de700048bfd54000320c4fdc004c08125f50007a4804a14449000a80b96e0001c962cb80032080063d0108f4806a083c7b100021080120d2f9c025808025ab00525c85b4080a577001564802808004b100624c800c075e6400360800527dcab20800c3fbad8008604765c000a0800c5f0f1f38800e080006d02df1c80364a37a00006356a140016,
  0x336b0004608074b70005ac86b62130b8002a30ecb4000a4a5a70000808002f98b08808022038514004e5359200026080101f29587480040800ffd0900fc801e084530b000450800608061c900c59480b60800d030027c880305f96c8003c0800097054c40803c08001cd046e88800a55e204001208001a56ec8b080600808939009270801a080365300d5d4803a08e9fa1000048801e3d581c000c0800335161bec800808004eb00baac80ea0800e57013730806c081ea6f0006b880640812121000c30806c08002a5008e68802a08019490cc27c8002080a3a5004d208186356a64017a123c2004f00806cf5011ac080683d6f900066080876b000dac800a08006d9b7c2d080780809bb70001e0803605448c001208156c700021080780801f9d02dc6080120c0864000c08014b10029dc8008080a74500053c804610d3580014080d32b000320801e08009550020bc807095ea64000c080020b02eb9c8078,
  0x800e4b017cd0800e080ac9d000844806a080060704ea80806808043b50152f080162c480400260842a930001888034acebd0003c09e1d800188b36380018083ba73000108805a08018fd00930c8002080049300a640802204fd7c0036b46510017608007db4a0324802a0800049240df0801808050d50385a08154946ed802f00800edb013498806408009491392f0800808000d3021bc08016665724002608003c7038a98803408002ef014be0803008000fb09bb808036080102b03cd2c81280800ae72dd81c818c6d6e2c00b20800c89003ac880240800d0108a600803208009fd00499c801801ce2c000a73fa580078081e6b900130880060822b83000d2c80660897e310000f080025f1f8c00e21c1fb8000608000fb084edc801a080136d000ed880180997e80030080016700fc98801c1fb6c00032057544000a083ae11000618801e08002bd6dd09480360241e0004a0801f4b001864828e,
  0x10000174fc6508014243b08002e0802273000bac801a080016f01d27880300801dd708feb880a804f94800300804025006148822008000e303c40881980801b3b1978c8805c085a7ab000040803a080245f02925c81620819469000288819a06822401120800dbd007a10803c08001190c5ef8805c080010109b78080401263000092080a3db005834813608005cb002df0809e08006cd9a8dcc8060077d4c001825f4b4003c44e924002e34f2f0006c7322e8006608003771eb5d4804a0800f17005ab8800460fc9000bc08019c7013768809a08130af003894814608013c300444881986554f80052080002507b444813840376401c408002e7080061f00a5f5001e0d99f0002eab76740012196f5000600802351000ab0808a0800af1b65524801208008db6045788048081b5570001c8817008012c11a42a882a008fa01f00005880160e9eec004a08029ab0005f8800a08005950ddd548038247a54000a,
  0xb0bec0014032fe400240499240004080031304c8fc80320802c81027170802a0800e350143fc80040800b23266064804212dd10002c168818007229f80400700809a610004ec817a73d94003cc0801e6d00124880783320e8004a08018d9000aac80185a96740036080139f042398802481b6c000ba08016db12a39c803c084bdfd000134803c0bff9c001e151de0000402b8a8000e0b20b400160800599002c70807ea454ac02580dc71c00b66185d8002a0803b7b00113c8064896844002c18d1a4002208002330cd8008038b4e0f0001e29e25c001e080497301b83880540414d000f60803d1f00068c8042aacc00005e0aaf7c03c6105af800fe080d36900070480420e26480030a3b4b8002403a0d000280802d61007d40802401fdb8003808005d10049e88012125bfc009a,
  0x87d81f0000a0817208098cf009024837423cb7c002845df2c059405127c0032dce148000c89a920001206cc440012231608001608011fb06162c80020801ba7004ef8805e08005d50040bc803c65d33c002a01e5a0002a080134901b4bc800608002e306df80804215de54001a08000c708002cf014709000c1944b00006080356f00302c802208011c5000ea08006082c7e300036c801808000970b74d4801a08f98ef000010801e08029f3016424800402c52c000c021144004a0807597005300800a06795c003c08007ed001e6c80560553b800461a8e54005a1bfc780006080723b0017ac808008638400d80291f400467e1ec0019a080169f01ca1481f837156c00340800295039abc80c21288700040444e10001890d38000b608241730007fc8018038a8c00480800907c17f8c80f408004e156f6c481800800469022a0480f0,
  0x8001f3013f74802008002570caf5480de0800251677c00801001da60005a06cb4c000880e2340046021810000e0808bf700034c80160fc9d8006808058c100e288804c6dbea00038080461301c25080ac09144f90000188024d68870002c02d7d8008408016c31562f08172080610900045c826c0803bb9002c1483fa08000fb1511408008080052f00d390800c0868d550000b8800a08020b902df6c802a080681700063080ec080050b053ea880a208090430016c4804806ac7c001c1000047302f0480066b52c000680801e07004730801608005fb01d30480320301a000222002bc00721282c8003e0806731003adc804e0526a000460aaa54006661b378001a080061f00a5dc800a080012506cc0080209970c00070080004f39fde08024083fb80020d69d780028080521900ba48803c08018d1002a90800c08015110449e880548df330008c044828000c,
  0x8a4628004e64ac4400a2029938000a081a747000d14808427eb8c001a080443b00c3c880584fc7b8000c0809c4d001b30803601f1c4000e0803d19016b58802e1553640018080065505612480560805491019630819008008bf2121f0801e08130e1000c9c80068cc058007a08011d700190c8028130c740062080002f04eb6081da53eb4c0388180000d5bd46c80e60800257025eb0802e0806641000e1c80605cebe400300682bc00b60801ad7005618807c0d7f10004e05ba1c0026379ad8000c081f7ff0001f08010080079d1eb370800c279c780026081314d0000c48096083d55f0002c080105525a0001a0818bef0009ec804608000b3039c60827802bbd0001c165828009009d8ee3000018800e08171df0001848034d41c3c003e08031450008a88264108ef0036a08006830807cc808608002a10d6e50800607589c002a083ac5d000050800a,
  0x3a0e54001808006b903aeb4801ec6f648001e2b8c9c00380836275000494800a851298008a0800727866ed480383d1a2c002ed4b12800560269e40124080a11b000c84834405716c02be080094325df0080901131a0025255ddbc002e08003b30095a080422192c40048080d96d0002c4800c50f9340026085768002e0819b0d00033c802c0803023007f84803c080031364010c801c080043f02277c803c44505c006603684000322f1af4009608000b50455f0800613dd340018b6ecdc00520801d1b02c370816e08343570000b483360a78380030080028d00dae880c60265bc000e0800455069100806a0800ce300f324800606d26000321dd244003c04120c00060abce80048122a3800c608963d300008c803c3127340072042bc002200800503062580806e2d7e4c00c4083359300008481ca,
  0x1ef2f00082099504000e0ed070000a03ff9c002a0801f0d0297d88008140f38000a080346d001b0c800ca3c9bc00360800b8996d8c0800c083b93500034881e0415c0800960802a5505bc5c806e0802c7707a8a08028140cd0025208031b101272c813e082296d000c908032056834002e0805617012630808441c148000c080006510bff080060800f17664bcc800c08006d9015aa48002098f380042080047fc2dfd480822bfe60000c15cf480036080013703fd8c8056260ed00018080006d08000f18afd0103700b92e000620818c71001e2c801e2a8260003a08000ad080044f042d75012e080015d00b8f08058080009db749e080260803e410003a48048081cc7b0000dc8012080d7b30045a08054080177b0862a88070083aef100064880620839d610000f481a4080320900fe5481141d11e401740c86cc0034440364001208001cd0ae6f08020080025101651080123d02340004,
  0x5198c001c1a6c94006e,
]

theorem S0 : RSFrame.seg 52999940000000 52999940998214 0x410400041150500115050115500011414410455451105555014510514504011014555450555455154515555555455555455555555555555555555555555555455555515555555555551555555515555551555555555555555451551555455555555555455455555555555455555555555555555555555455555555555455455555555555555555455555555555551455455455555555555555555555555555555551555555555555555555551455555555555555555555551551555555555451551555555555555551555555555555551551555555555555555455555555555555555455555555555555551555555551555555555455555555555555551555555555555555555555555555455555555555455551555555555555555555555555455555555555555555555551555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999939991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52999940000000 52999941000000 52999940998214 0x410400041150500115050115500011414410455451105555014510514504011014555450555455154515555555455555455555555555555555555555555555455555515555555555551555555515555551555555555555555451551555455555555555455455555555555455555555555555555555555455555555555455455555555555555555455555555555551455455455555555555555555555555555555551555555555555555555551455555555555555555555551551555555555451551555555555555551555555555555551551555555555555555455555555555555555455555555555555551555555551555555555455555555555555551555555555555555555555555555455555555555455551555555555555555555555555455555555555555555555551555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999940 * 1000000 ≤ n → n < 52999941 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999940000000 52999939991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999940 <= b) (hhi : b < 52999941) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999940 52999941 RSData.cov b hb hlo hhi
