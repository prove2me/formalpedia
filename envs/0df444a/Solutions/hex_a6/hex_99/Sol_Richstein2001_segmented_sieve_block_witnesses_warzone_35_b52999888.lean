-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999888
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:15.816419+00:00
-- url     : https://prove2.me/submissions/e22bfbf3-02bb-4d3c-bbac-5a87a4ea7df6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999888. Every even n in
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
  0x801b4111b2a080400a5360001208cfac000c0803775032afc801e0717480038030d180046081d405000b04801401d3440022081580f000180802c046858008814f388003c08009e30019e08086085cce100012480462348b8002a08f9aa900003c802a0832a6d00036080080800089021430801c080444b00112880924393cc002202505003da24028c015a08021d70028c8816223f5ec01f208000ef080016103ca2100385c0a5000a229d7f4001206cab8000a08059bd013b24802c0801d5d19defc801ed34420000c092078005e0883b8d00002480680311fc00105fc9dc00060837787000630800e08172e70000a480ac080018502a59480146cfee4000c08004933aadbc802a08004c7bd63c8805e992364009208009250046888022081e7b5000174801e0bf418006608020c30012fc803e0803b710196608016081ac290007a480961347a81628,
  0x88d6400de080089b3dc3b0808c080060d00c5188018080082100ef7880489f3b980072082527700091480825593b0004401e1d80484080903b001320800e043f3c002a080041b03c7908022085d1d900006c8042080e2030001c881c215fef4001421d5dc0148080048108004ff00b85d0218080022d00f134801e080474d0095c0807c0801115023718803c0800371744330806277d10c0076080002b0800755088621001e080a80b001d348020080110b001e6480540801f510484b48042080030506bcd8801e04f024000a08002ef00e08880080a58c80124080038b011850804808003f10149408006080568900c4d4806808cf259000034809602efd8008e01f8e400180877740056080153d046c408022080426101653c80740860cfd0000d4806aa55dc0021e5b30e405260540d8004a716f4400be30e358001a6d67e4012008007615db5f4800608108b30008a88010d66c080014,
  0xc8ad80001408001330404d88006074bfc009c5829ec001c0800c2f05d95480e6a9d950032e37d4cc009e02721800f008002d70b862880360d5e0c004c08004d50366b480300542940054080042702b134802a2db9b8043e024edc00180800d4f008d0c80900b88fc001408566fb00034c80280bc9c4000c0a9d94000808010690ca0848006080195b01d840805a19c40c00b208000efb603b8805a08002330083dc80200801f9708f0ec80062c742800280800a6701baf8808a083f57b00008480ec249764004e1e14900094080078da3a68880200b5f4801547cbe40018e0801499001aa4845a1610100030409770000808017e1010180803c0664b8006c0903ac3000010804c02935800360c632400060800d031e80a080c608001eb01dae48050083ecc300016c803a241080001e1dae3400020800be901de40800a,
  0x167cc4008604b1d0005a8855b4000a12d69800483069d8005408008155a9db08032052ffc002408028310007dc8022328920003c09f249d0000188056080107b0097c4816881679c03d208000951a9e5880fa0529d4020602145800a20412fc002404913c0010194994001208176a70002e8800c080440b004020804209036a300003c8012044298004820bdb8004e0801c0900138c801a08006ad019388800a080360500941480060800a3d005118802c0805209001420801c075d68009e08007f711821c80b40802f2702d62c83c40fa2240014080026b01eb3c801c0803a6300561c8074133994003c2539f400100800557043f2c80320e681801a408019b51092508262a5255c006c080258d02d96c80260818c710002f8800a080055d04b21c80907bd3a4000601d9e80044080098f00214080280804255002130805a080157f218c64801e,
  0x800061ae87f080da08019ab000a4c807e0814d55001ba0802408035ef01bfc880e40805eaf010c908340084573d0000908012080132d098a3c807e08002e3012f30802a0800acf0ad64c801208027c1055ff880b6aa3d7c007208009f70cdef8804c06405000020671b4000c080205f01d6cc80fa0805fe7024f0083c00804633022980803008001fd00b6a08012080210d04a574800299b698004e19b644005a0fb4280054b6fb00015c092a77b00003883fa080323500542480020800449130f30801208003a900e68c8018086cffd00004c801c080a1c50007ec8002672940002253876400182f49fc0044080072700f6a4803c080076106d13c804e0806ac9000df08024080384b006718800408122350011a080026e7364001c0b885400321303400082209c1c03120800eb93b8308804a0825859000fd4807c0800137080017b0180e500060800503bb20008018180001310f2f0802608000710800139043d150064c086040030,
  0x29904000c9eea94002a35b9b0001e4ef684007a5b43e001f205b114016624d650006c08005f3008508802a10539c004a0861991000070803604ab34001e7061c8005201aff401080807c1b0002dc8012d832d000260804a4100035c803c080004708006b90512d5003c08060730011448072084708f0000b0804008007eb8eb81080901252b000b40294a8000817dab8008e08015431f66ec80241eef34043a08001f73c686080ac08001b7019f688026d33eac008e186720003e0800d3f1182c4801c06bf4c000808000970288ac800c087a8bb0000d4801023ca2400660801381017c28804a0803be105579c805408007db008e04801602a3f000021dc17c002a08d226b000068806c300bc0001e9a70fc01cc0802f410049bc810208037f1001338802c08308b700013080060800445004c7c803c01e014003a0814155001e188024,
  0x80d7270048f080920808bd500ed4481540804799001af482a20d88c003d00801cf304dee0802c0801a2f0082b8803a073524002408161210013d4807e08074410103508008080b3e1005680800604075c002409b39c007e0802e2d04add0800a08019fd0071ac80fc08004c708df6c800c080501d00246c8054082588f00063c801e100002b39e778800e06498400580754a4002a08001c917416880261cb6dc000a08009490afb1880320d13e4005802da2c001e092c199000018808c080403f0064c08282318094006c128774011e08006830779b880920a49d4002a0800c2500b6f0800a080079f01491c8014037f3400520819993000330805a0eec4400060807f6d002670804eb53a04000608063050197b8803c0826c930004508024052a58003e08000a3080060d029fd500880805413000eac8074083ec40120095f4fd00001c800608005651f8c9880220d35240212082ef7500008082c2,
  0x80002f08000b3371239001893931800480804cf303c9d8804e591774001802e80c0044080221b01516c80464d60e80002080076110130c803a08012c104f47080020864a3b00005c801208002a5080031d029ab9004008010850cfc48800602c6dc005c01e55403cc0800fad41d8bc801e4e623000040833d13000318801e055fa4000608002e7790320803c1bf5b8005a08002ab51f06c8006080214902f508801e5020bc045802f08c014a08059bd0013788154080008b031200800210d01400400431f40002023ed800040800125080035b035eb100680b8c60002210b6cc005c022d2c00360806ae100033880046856b0004208c55e10000248050080782500f02c80cab88738001e08005f352416c80c009632af00002480740a204c001e11a118001e081b5c000a033f7800ea080474d006534802a08006474f51e0801e7ca6f400560d3fb800f4,
  0x8295ff000458801822ca3800780800cf7015c0880d00d522800de0800cfb1e39fc81380b3a0c01fe2de8e004ec08fe9800260801d71000b748012118d98002208060d900069c802c08e624300001c8018080041b08927c801c298434002c080133700b5dc803a0808dd90050b8807a03826c005849b03c00122736c0003208123df000104800c0ddb6400121621a0008a33c8e4001e0805d1300ecb0805a12476c00fa03451800a408005e7115fa0805808002ef005eb0800208006ad585c04800a0834897000048800208005cf006974805a0800509838b20803004640002a024604002b20815f0b0002d4806009679150000148348975be4001c080113900fcb4800c080092f00846c806611475000060831a570000cc80600ae78c000614e3080002080e611002af480420801ba7003410802808020c309054080060894e40092080064100c8508004,
  0x74e2480062080346900079c801008008cb054f0c803e1ce5f8014a1009dc01440800dd55751f4803a17869800120886af700012c804a37441000a001b150001808005930159608068700cd0001c06ca98001808013c3008538801207d4b4004e08238870004388474080055d32064080a20800d2b0e012483020800de501ad58801008181810001f88002044d2c004608002f901fe78806c01a0d0002025b250001c0e4a08000e7b359c006a0e39e8002c080a5fb00b170802a034744000408023dd008c7c80320a6950f000010801e05a134002808581cb00009c8006063a680044080d6d90004d0828004e870003e0803b1100046c825808fbb5100001c805a08011c3014c908024080011500e6c8800c0800a7f011890802808000a303fb4080380800af1001fd0801608030b90005dc803026c01c00722d7e6000140802e8501a7588016867e1c00c2,
  0x80971501061480064b18780006031e9c004e08314630009f08042088cd130000fc802001f0f4000c3edafc000a08001c9625bc0806601f40400c624bbc8000208012d11710f4808a6c0a300178080928300b820807a3e452c008482a60c00a208000b50f1960800608098c3000244801603550800480800f530c38588180965d18031a239c8c001c083219b0007bc80f808080f500029c801e08006fb0349c08046080009d07d484800c0af8fc01c21dcce8000c080134f00180080024e4f0400640802bbd06e91c801a08003b300f500803608350170000a4801e637958002808002c50139f8801a08088fd0013c48040080039704917c804e3d0f0803f80c8dc8003c1d3110026408001fd01d128800a9f77340062080125332dcb080284ff320000c080067f1e6b5880481356180002080055d1df9748096080e76b0027c8801e08008ef0046fc800a,
  0x84c41d0000c0804808006410fedf0803c021c48005008002770d0eb8801c08001cd01a16080140829f5700068880420800a5700bffc804208001af0084b0800420e368002c3dff10008412a808001208087a9007bec8006080e893005b7880040466b0007e08022e501fca48018083283f0001ec801a69cd9000fa0800b93633b648042080222b00eef881be191e3c00541443f4035a2d58a000460b57940060080028300696c803c01d6ac00c80b4be4006a039f480042080078d003f0c805008071ad0140148018081c35b001984816806ccbc010808252e500007c803c08000c1024b74805a026018004c23f1c00012697a04002a08079ab0104b8803608009550c8a0c80180803c010003e4830808885c100002c81d8080042519af6480e6032e60004809d441900001081f2080001d080002b46ff654036462740003a035c0400429df548002a08012fd0075e48048,
  0xdfd3801c808002cf071548819008001b10137b880500f77380016067a94001a0893c25000058807e47c95c003c08128a50008b4804005e9a4000e0805cbf0037588010113f88001808019fd006b888008080101f442bb88040164628008a08001a5054d148066081215d00349880540802753000ae0807408006df20a6588006080011901129c80be100000b0800095cc5b5101040808995000578825c16917000ec080017f0597b880ca3358440134082d8650006a481240ad13c00260b11e800dc08005770b42d08012100000b8078f4c0504c82bc0006080146b027a4080a60803acd0004ec801e0800a9f30b71880862b2994001c08000c7080010101ac65001208bdd0001e08019ed0014dc804a144d0000901344e00010821940004aa4b184017e08003130347108350080010f037cf080104d72d0001a08004bd415dd48012083f20900005884ba04a79c001e100002508000b31752a90054,
  0x89834d000028801e0306ec003c080309500125c8094b51154004a042cf800581dd0a800de083ad7500006c807a08005576ac1f8801e0c9404004e0822ed70007c081f00807591000ba082dc07b2280086080087102291c807e080002908000352d0821001c082552f0001f880145daf40003cacc8e8006a0803c4f005de4811402b2b4001e0ab810004a032a74000608028310023f080a0074a900048083e9d7000060831803afb000a80d0320000613d994001a1d8fa00036024a64001e082d6a70001a8802408af10001e04154c00720800151080034700b3510066081484003620c608004e089a43b00002c801206baf8005405bf10000a082773f0007d4800e080540d006e80803c16fe38028c0850ddf0002d081b8537280006608056d5003dc4800c080690d00e014803ad82a78003008052ff027c18808608039dd006d6c805a,
  0x8022ed00400c8052080004f080018d041f41001406a6e80004080187700d0508086080138b005a1c80a20518c0012c12cf0801f0080010f080017f00d459002006ae68000c080043f01b9b0804c05bba8003e0e9324004603945000123c94d4007a0251c800ba080078b05769481720812c6b0011a0835408572a7000168801408003730264d0801c258e2800243c3c3000080d9240003c08025f900cad8808a01b09400fa0b1e4000200800dbd05290080463b30dc006e07c0b800600803b45006cf882d008031db0746788040096977d0000188078034e7800440aeec0001808409b7000070800a08168c500273c801e080080f014940803808020510012708022881dfc00926ca1d8004008053ef000eb8862a02cf94000c08045e30034148062080048103ed0880160800fb31bef1c800601d100002c09a658003a35850c00200800fa70010348006,
  0x8018431e231080aa0800be910492c80160805815001290806008003b301e870804854a0e00062540ac4002808183b300092481ce1f9d1003720800c110bdd8c8008080052f00bcb4801e04c580000c0a3d3df000008803c0809ce300205080289664e00014656308007805fa98009c6486b00264080107b2af6c881a214490c00480801bf7052434805a080068323220080060800dbd0039cc80200869fc100008c803a195fc0005c020fa8001c080042702811080560803167000ae48030082359700019c801e06e638007614625c00086f92ec0016080260b01ffe0838609b504014807acc40008812aac004008003f135598c807e080943f00049881ce080091d00b61c813e05ef200084080005904ed68800cca7e8000260698d4004808052450019ac804e02c8a8008203195c002a0e1b100092080bcf3000614800a0844153000198804a,
  0x82672500039c80620800301018448820a04868c000609f493900000880480800167080023900c419001e0801a3f025e7c804608000170800293351061001208000c706dcd4800c74a8c400620802e03063820805e023634006e080c0d700030880f008c60c700008884e0080002f05afc881060806bef000a7480300942e6700003c800e08005930044e0808208002bd0a1664807808000a3080015b02e14d00060809cd9000960807808004a33f4ad0804408055630076d8801e0ad33c0046080040f35e7a0800c080159700e80880c89976b802200890edd0000a8800e080489702ece4800420d96c001a08050a100892080400808b91000ba0805a06b73c002016d50400901c9034016e228f100108080c4730002208174055078005e0801993001a94801e16f20000742b31f8009408001a5ae525082720800d7902a53c8012089a1bd000038802eb72934004808001c108002950181150008080038b226f4c800a08000c7080026b04ca590050025bb80004,
  0x80102137a688801a1009b40252080204d001a60802208008ad01a4cc80181f203c0006080018d1f30e080140dc4a8003408001d330c870801401c9a800940318c000de24f5f40044069cec0384a294cc0010322824001a0803e230038e0801c0800463c0a098801e0570fc00ec08015d7001bac800a01b240004e080388f0065948048d0e99c02300853e4f000034802e080013d019c08802a08112cf000324800208066d10101008022c5d2ac00980bba6c0052080a64b00073883020802bf300254c803008124ab00224c800ac76050001e080081502916c801e080d2bf004e4880200803a13004dc8804c0c7f2000020801f6700328c808e06000000e40453a800c00d26d80060509e0800140832c510004f0802a3310e4001e09754000540800e270015f88058080074b3d7f8880a858a2c80008c90cf8007e1522cc0058,
  0x80417b000fec803440ff7400a20806bbd00fc90800c39b6b800780e467800925fc47c03de080082303eaf8805808126f7000198843208015650a8a2c806e445018006008009a900a2e880be14999400860210b0002401b3680034080145909fd808050080016f6249e08046195c6c001e96a488000c080004f069c008014074f9800100811d65002cb880740c1b700010088c7c70000f08008081f33f0001a08004080b3930008b88002cb0e640006080425b000758802a059cfc00420855b47000070802e080357d076c44809c0800ac11412ac80a208a66190000a880500802cff001058801c080072721de0080320800c6100f3ac804e080021d01fd0080541430a8001222c07c02da08043e7001680801840fe90006275dc84007610ed20000eb127ac00c431860c028a08039290077d8804e0800f7f0016f480360294200010100001d9390c08024,
  0x801003009a74802c0803307007c94809c070634002a8d835001842f9fb803060863bf30000cc805001b0dc00cc080312d00b8e4828008000e5087f9c819208071e1003fc0801401ec58000a02d3840002080071f00b480804e080362300409c80180816e070017ec801c080a22900c5f480080800c9124a48c80ac2763b4002a082ef790000c08018607bf00036080694f00230480442952ac00480800b2d3933f4810008e697100002480200800c89016954806608002830266008016080091d003c2480140843d2100041c81f8af068406300800f6b001624800c0801d5300b4d4805a0c5330002e081c1b300021c801206ac500006080051b1ac664801208eb60000c0803445014b98804208032f300cd1480480804ea10006fc801208017ff043350804e02ef14000e0802dc500933880300807bb30025a88028063fd8002a08001192f9eec807e08019db001908802a01caac001e1cf1880026,
  0x800ffb0013488042080134f00c134801279988000524c41cc005453010c001468e36c005e5c59b0001e0800b1b714eac80a201fef000300800fbb0215d080e008005ab003a90801007e210000c08007bb9635e88048045cd8007801a898001208966cd00003c800c080074f002244807408e828900004c8082080025f28257080243814f8001a0800409003c1480a2125bd0011808004cd007ce081b80802ce9000dd081e00806713000bf084c0052e300006080ba2900045c80240685ec000c0f90cc00740efa2c00220ec448000808004450411b8805808bb141000018801e0800bb9005b44802c0800b5703f16c801247c3e0001e080079d0220c480123647c000a201e2bc005a030638000408004cf00444080360800acf0035c48024081c3af0000cc8038aef0c400040803cdd000e6480740800edb002d6480340801763019fd4810408000b5080010d068b0d0094,
  0xe4198002c080029544ba8080e2080a1b7001494802008fa70f000014801c463734000ecd8de80006086a2eb00005c8006080049d009b90804c611958004802f658002a0508bc009e08005ad00614881200944f8001608213e3000e6480380800c95018cac80a222e458007255e19400e25039d0002a16bedc0174080df01000b34839208575c5000070806408553f300004880320b2d6c009c0807a110003dc81ded87470001a080676f002f8c8084100004342f5a480220977100024080185509bb68802a08549e9000144805608059f300531880182f61680058046398004e0f9edc000e0800827d51690806c7d10b80076c4f9a4002008884c0054080d1d7000904801c0800223081dec807471592400b8760e3c00c8081fac50013fc8114080085f00d8bc800601ff30007cbd6cd801280801f7b0389a88042082758700008c855e,
  0x32cec003008edcd10000348034043734004408021af0031e481de0800071037fc8836e512054003403242400266607480004080004f08000d30cc931003c080f11b003978803c08034d30044408014131e78001202b96c003c080013701aa0480120814ecf000e488022080085106acbc8050a9defc0084030f4c002e0801933000a50814c01bf8800a20801d6305aa0c801c0aa28c009232d38802e008002e300655880605fabb8013e8c970c001a2c0c9800300e277800340a63200096086be43000114809e08008db7a3098800a08001bb03a1f480800274fc001e1368e8008a1ed24c003c734da4007c08c7c73000054801e0c421800080807bef000b1880165c5c8c01aa6ab52801a4b92ef002ea080028700b7a4805809930eb00000c80300884a6d0000b480203acf9400d808022e104d03c8042080058f01a1388130,
  0x82410f000420801a15228402b8da94a401800801eef0348748252080064702448880a20801645015d4c8076080013311d55880180809e47009e288006080d55f000a44803e0826d7900019080520800971440e2c8012080058f0031388062188ad400720802f4103b6808012081ccd5000d348142102f780008080280704a948808246d82c0054063c84001e1796a00024a15ba8002a0818f950000fc801e165fd8000c08001cd0267908018c7aac0002a080150b0a2a448048080001d0d6eb4802a08af3f3000018806e081626b000934801c080685700153c80300800b650106bc806608073df01d11880c8080bbcf009ab881180800089020bf881f20803e11000c6c806c0800295080033500efdd004268d618015299a6f4032203252000ba0803dc9001b6c803020d2dc003e21ccd0001e08004bd43d1f480120a0a52300001080220993a2d00000c807a0802cdb00c068801e57aba4009608006b9480e30801e,
  0x4ff4000ba12a46c020238eea8001e026d9c0008080dc7b00284c804802adf4002e0800647062bb08032080021d307e7480120800c0b0044088010086f307000138801a0801ca30aa2e4812401a72400d20800c7304c1b880fc080062b0068d080120ae0b40012167538002a01e81c0122b6a5b00238080009703cf008018082588b000630800e0800f4d1ef4cc80244cc154012c08009eb001bc4802e01c098001208000df17562c802a081106b001a40800c048ee800022d7e94001cddf5bc00d40831ff900007c80960a4338002403d270014e08001b7013f8c806008011c301bc2481260d5e880168080007137de6880cc5f0f400018080518f0048f080081db78000160880b2700009c80260800313a9b9388012028a44005418775400060812ae70001f0803c0b1808005408004550b76508028032f400020323d800130,
  0x8002590c0e50804005e890001e10df1c02b20805615002d9080b6cfcf5c004e2bd488004c080188f006e10805a29a6b4004208006d91096c8804208005ab0693fc8144080353b01e78c80140801bd10020748004078f9c000eb7e140006c0891b350000288054607540001205bf3400a0081f6ab00168c803801fa6c002e08008a58132d0801408011390012f8804e08036ad00b59c8078659264034008a24c0134080481900089c828008011450030b4800c08005db2116d4804208005770151f88026080681702192c8004080007108001c1081c0d00620811365002bc0803cb2bda8001815bf68007e08b303500008c800402498400560802ac50812688052080892d00050480240801f9d006b64809808000614119dc801608004fd0077a08026c8b7d4005e17eea8002c080015b015d4080a2469a24005a0d77f800168be6b400380814a4f000e44806a080383300e118808c,
  0x4672a0004608347cb00005480020809eb300017080402e62f0005c08009eb001f1882761b376c00340800e950665048020080157f007f6482860801f010043f881220800dff01be54801c0800191237714806eaf1420005208054fd000d5c800e08008bd0cf460802e084c4cf00003c802a08579fd00003080481d2560008a08d774008a08049550009d8801210d3c400680815b3300011c81500800f6b12e6248010080236b0c60e4803218b260005a08b36ef00004c80e409086c700004c811a890a700432080595d00055c81aa0800fad0010588004cef1f000028f1c7c0022081b4ff001bd8800620c1b4002a080169f017628803008a7d490000788066112dc401701fe424009a0800463006fa8803080b728002608009f7021a84800407131c004e09aa6af000018801208001cf04151480b6318298003c145f10001c0801511000bb880140801b9101423080a214bf0c007e,
  0x800acf001530800c2266c8002c0811461000100800a08000c118a4dc800c8f86bc00206fda14001215bd50012c0354f800480882acb000038808e080229101d814800808c425900005c80a0420ef4009608091450012f080b008009ef0cb8f0823420df68015a023e2c005cac0cc4006608002cf3bae5080520800d0f0494c4803c08000c1027bac837801e39c01d40809805000bf4800e0dae6000069e1bb400040890901000054803008006a103bc1c8024080007f0e820c80060428e8002408095b100555080a402148800780800a8b00254880066e9ac4003c080392500580c802a18d40000ba08002a50530bc800c02330c005207e69000200437f0008808001a508002b3044e8100c2037c240006080009d08000ef063471000a08005290d320c8012048888000e92b8440030249adc0004082278f00024c8060080b1bf00576c8140080016f00fdac820a,
  0x800d2100162c82226fb2b0003e0802329027eec80701277dc02de08062db00464880160800fd151e85c802a08007cf1e0e2880141f86b0001e080a561002d44801224c2500018b5966000360846da1000254800a086f83f000060801a461e9c001e080085d0fcd30806a0808f3f0001a4836e08012290014c080a0080052fdd7d8081041544c8002251987c00600801d53003a14802a61c5600020080f18d0002208094080025708002ab0089590014d3bad0001862bfa00030025000000c0800869033a7880f00807f39000dd880300c4048013c0800be978513082840800907020d8880340805c1d01b9c0800e46c90c000406744c002a0818ac70001088014037ea00090030400000cac3e88001c081916b0003f081fa105e84001008003373a7604817a0803533022c0880ec045370015a05e614008c08011a5024cac80285a0564002c15dbc40076,
  0x1e003c00140803e87002a44800c148724000a080046906f7c880d2658e9c006205a9100018081f2cb000580832a0aa75c001c08b014001a080169f00ff40802a080007f055154804e080a8370001d0818ad613dc0020088f9c500004c82c4080325900099482460800ffd001fd880461246ec00542bf6d4005c080161313d56c8082157f98000208351410000ac801081d554000c85b2f4000c635e14000c080064700429c804257145800123f2124003c1033ec0006080136901c56080082fd8300028c24d800044080052f010568803c080012500d480801c082f29f0004f880c00800b2da84e1880ea0367bc006220c1d000a80803f5f0105e0801e48b67400048414c4000e080576d01028080dc172278006810ffd8035808039a104d928800c08008e96940b0800c08002f9031b48800279ed3c00600354440130,
  0x8020c500f4a8827c08017f300184080100800ec301bc60800e08000ad019a848072030820002ac84fec008a0f1408006408013d902b650800c08b978b000078802a0800e1d062c04802412aaf400420891a80042080042d0057e480a8c72c6c0326085e9801c8083092f0001188004080001f08007cd092a0100300804e670064e08006080601100048c801808003cb8292fc805c1207c40022080202d081648800628ebac001a0922d13000028800cbe23d0000a544be400d20800c891b8fe88092089cd4013c02daec00f808012af0019ac806a080178d0f14b880e008758d1000188800a0800c2500df2c80aa03853000940e39b8002a49d934000803e1ac002208074fb009f008018080041b0045f082480220c0030a08012c10245f480ae081228d000ab080320800c2f1d911c801c327dec004208002230085508002080094f009074804610da600026330d1c0034,
  0xb00580026351e44002a0809a9d00050880061abb5c003608001016313d0801e056f0c005e08024f702df4881762da54400480809c2b000214809c27059c00e4080006508002ef05b3fd016c0b657400a83bcd24001407bee4000c2798b4007644ea5800020813f03000bfc80ee08018eb0431e8803208098410071fc80048cf96400720800607003be88174080008b05d39082be0814d55001d34806e080335b002588802e08000711650cc80500830f0d0002a4801e080057767fa60803c081b3a1000088802a08036cd00489480481bb864002a08016ed0740f0800608001af050c6c801e08038ff02d0c88048080d415005318815a3ad7b4000203c6e000a0080062f027f608084d24428003201b58c01ce08025930025e8814a08030d102a28480100df7dc00540d50240018081611d002574800608006c5675e40806c080078d0cd1e8809e3194e400403f88a4013a,
  0x1a80f8006cd36da0003c080179b20848880500800fd30020a8801c0805789007bf0802c9d778800300ec3d8002208002a504c26c801808002d70318248014ae4e5c002408029e3071654801c598164001a093c58005e01e20400a809a86c004a08006a303203880a6080beb700038481a436ff2400260a6e829000008804622550400381ac57c00ee08005999bbf50808007e770002a0800d870249ec802a08004c1004ef8806c0722500030080028702fe908016080240512873c83f20800aed0264408048080018d03be908090851a700064038ef80060142488001808967790000a88066c2ea3400cc080259d00087c800e1b9b48001609405c00681f6bec0036a03910002a02c114004e03970000640802fd100058882f4090267700003080143eae08001e30883c001c084e4870000fc806204c2700004,
  0x805beb009660800e0802d49065c24808e080152b005f288026080686300688c80960d53b00006080a6cf000254800401a424005408529c00500805e5700f214808208005950212d0806602e764007e0801ebb01a29881340801d411a45608018096a129000010800c111ff8002e0806d0d00864c80680800ceb059ef480be080010d0614d083003bbef0023c080e43b0006c88042087127b00017c80580e1c54003608010a50010f8800c13f5c00074dcc328001c0800e090152a080920c0aced00000480240800bcf013a74808a080071f028120802403a3880096392854001003429c008460d83c001e021c4801160801b410038cc8030080062b3c8954808201a3b8005a08014590022d4801e93b9b8003c0800f29002f1080180801381128760801454458800c447b4700090046530001e080763d0006b480060802d89001818805a080051503a64480b05635e4059e,
  0x1ef4dc02fa080352d02f8a080ae0806415009be48522080094902b10080340a8b88001e1686cc002c202ad4000408295610001d4803c02940c002408028bd0008c4809c08008530cbafc800e0807c3701229880b20a2a45900000c80604adccc003608008713f5bf8800283b0fc002e798fd8000229f0e4000a08008270053a080320a88440046082aa07000090803e30b224001c08014b701be3480020800301076df8801008050fb0028c880366165cc00060804ee900ee20802c080b5ab000808801e08010f3000e8c804c080011507029c801241bcb0006617bb3c00680806209000544802208001cf061d7080b616e20c006425892402fa080009d546dc8812e08019a3028e2c804c0809007012f0c80200c631400640961b7300000c802422791c00863ecc980076080300d009eac80860800653a57c00814e080becf00593481ee533bb8001c0803c290098d08018,
  0x804133003a50800e6a7384001604b1f800140800ddb0042a08022064ddc012c080335b04ba5c8002080001f0c76008004083210700022880b4080060d0743d0805466ebc80002684034001208003ad026cc0800408045f70266b8800808000e50800161059f39005a08002871db0b4800408001a50864e48038081048d002b348052be7598002056d42800040800233051b7080361d5bcc003e028a18003a8ace340038398d8c00a208039fb000c8081020c628405ce17ad20024808017f5007b50805e0801afb0081cc80060807d750011888002bff02c001c2163540054081b5c3000c24806e0805c0b0002988024080114500bd80800cb35948000c080035b0ffe50804e08053630003ac80160347b80096080023901b414800c53c1e40006080808f00043880302ce2d800188df7680050792c58000a080044f008844800c76a2d400420805e130178688062,
  0x85980100006880240823a470002e08066080045d516d3c810c0702fc0054084530b0003e48020080146b24f05c806c1d966c000c0b6efc00120802a4f06884080a208020ed00160c80280807f6d00516c803001b27c0080080f413000a3c804e53d61000b4080083f002638811e0c8c4c00aa0298480046079854001e72eeb0000e087cc400700804be5012ad4803e0807b5f0115b880ac0800049047ee081b608000e911040c822e233ef802fc0821383000160800643257400b8526dac000608000a708001af0888d9000208033a300a004806608017e90044d88028b82438004e20e08c0008073dfc00160801a69008d6080560807187000364805a08010a505b6008054083956f000548806640a2fc04e629e040005e59cd6c00060800577034548801808036cd002e38803cdcc950004e0807303005d84804827d3740056a3700802c81217b8006c,
  0x8061f1007bb480200428840018026d94009a04117800662b214401e8c7474c01ea080061719c818804282f704003803a2bc011e417fa80032080e831001e64846e594b7800d2c0230c000401ab7400660800b65009240803c0807a9f008778800808018df0d143880480801b83002788803c0800305018d308004080a291001c38805408001750800511011b810002302c4400120804c2d0163d880669d05bc00160800347106c20802408004bd003e2880600800ed100f828801e0800727008964802408022250c815480442747a401960800283075de0807208121750005ac8078082c773000054800c0801d750007bc80120216f0001a566c44000609ea7000e403f008000a06a9a400383fbfcc000405316c00180803f7d01974c80960806f17000ea081743b54280150080228506ec588246023484016e1000011832b90805408000d303e9288050,
  0x80026541f13480360804357045578808808001df1f4dd88108088fdbb00010880680e73f8001008004630195d8801405bfd000641a428800600324180356080166904314480340801da7001374809808cdc69000034814815a28400260809b510003c8804212826c01a402e81c0054080153716d9cc8004080010f08002ef03defd00261cbe20000a08ddec001e02be30003c080078d00a93880e6082658100026c810608013670012008134086e5b1000028805808090fd000e58803c08038b7004d70805408323d70001f880200801df9001be8807c2e6d70000cb87b080048603eb800420801d9500500480480801ad503f0fc813e0803dc900a78880f09d948800f0080341902cd4882be0804327003e1c800c04b9cc00020802bf9013300804e0843fd900004c801e53e08800300888ee5000028801e0820c7d000b54805e04f050001a20000072e46ccc0120800fe900186880161f692c0048,
  0xed34000240804dc900969880d81c43c802b07ac5c8000208025bd01ed0c800c0800115019a448034080079d03749480081a227c000a08001612298c080380204b00006083bca100023c807e02c7b8003c08001011026b080160855d9b00009c800c080489700abb48194080013d0e0914839031c16c000402e5fc001408c8413000034805812dc74001a62cb700046160cbc0036141408001e3e3acc001e08000671de8c08026396e4400160804d650008588032a08f04001c080493d01a8ec803c02e89c007203e2500044028e68013c081cf4b000c9080069f4734018e034f88003a134afc011a080045d00bd0081e0963cc0003808fff000541cadf80148083316100052881ec87bac0000204cfe400461898100068080017f009da080360804aef000694806c08001190e3cec80ca080139109de78816a,
  0x33ed1c00580846dc900038480303b3f34019a01e92003f40800a7f04dd78808408000c506c510800603d04400020236e0004608085a500030c802608a982f00003880181111480006b6c35c00a62c4180003603020400060776e8000e0c649050000048124081980b0003fc802c08a728b00009480a0081dc5f00026480321fdc3800d009dea80032080d387000254811e0207780020080064915c3b880be080024102b9448036087c0750000c08006080c1ff005f6480020ef7b000b41893c8015c08042b501699080460849a710000b48096da5db8009865756800841f9660003c0810693001208807c0802795004a708024080e14f0001088014081683b000a4080f005ea2002b208068c5003fec815408014450143dc804404dee4008214afa8017c08103cd0016908118080149900d860803008035c3059c40803008012bf136260804202262c000e,
  0x800b11533050807e08015bb00263c80100807aa5003cb48048080e6e3000f8480429b3b8000062848d4001a01edc0001c0805723002da880fe1c6dfc01140808f150001dc8142080015b07bde0801e0800d2101622480120805873008a00805c81cf68003608008db413bf4801c100002f10dfdc80b4086f51100006c8024080043f65850c8032290cf00010080002f16f410801e18bc04004e080032b08003e500a6f9005a04d4fc006e02874800120d45e4002808007570d55ac85304538d40144080348100167c803c067ef400a617c148001a0804d2902701c801208003d1606f708066080340f00be948078ad1c44005a2ceba0003008086d7013f4081920802d650017a4803a080065300a9f880b40800065035640800c0821c8500094880300800aed008328801208003970175d4805a188fd0000c0ed7c8003e225b6c00f692ec30001601d55c001ebce2480032,
  0x594214008a0801a8904ab7082bc989c28001ad3f31c00120800a8100bde0800a080039708006a300768d00420823f770002b8801a325b74000a0801e07000a8080060806fd700567c8036089c7090000d880140803f8b0027e0801242dae40030052e0400360810a2d0003d08010227e5001e208385c10000bc81ba67b2e803bc080022d007b20803a08018d9036d8c805c14b1e4002208100b7002310802c060b380006020d74005a742168004c08010c9001e00802c08009050194188004080016f999360804a67afe4002a08ae4800220402e40024024084001e0800ffd017f10801a08003010579a480d00801a6b016434807208003b9005b388042080031301586482c6135328000a080b2b70013d4800c56fc34004a067f58004c07e090002008005d11fa29080ee2f95a4004808061b500498c808008000476eb69480cc6e746c042009e85af000014804e,
  0x127a6c0022664db8003629de040044080741b0013248004080774b00a14c80240800059047c34800e08010215a52488058042228004e082242d000d5c81680408e4006208ea18061e08049730159ec803608008bd011ec0801ea709d4001e2910c800b412d2e000520822937000294801e0800481007080801e0800cc700a1f4800ec99b780018020428004203838c003608038c90008c880400800a7500d608800808049e700188880220800e6b00c5f480322566d0007c0a1088005a37c9bc003c0801f39000abc801a08016190019e8803008006d9006b3880126451cc005208004a300a29080b00804541001b70805409d82c500000880a008025930077e8801e6c8bec0002055bf8001808083d70005d880100800607006ee8806c05d42000b0080de7d001240822c0803a4b0005e88122091cc402861024f800800878b6900003880041e22500026,
  0x80116f00279c804e08009f512bd00804a083eaaf00010c811408033790007b4804c026b140026081c2dd0000e080520800f47028b6c800608006a1003930804801ec60000c0802d1d00373880060f837c02ca0824e81000a3880180802f27001ff884aa0800dab35529c80800800905144c2c801e0805efd02a9688066c15dc4003408026350f501c8074080028d640244802a02048800283bfb380008028c5800a03a16280086081539b00014c80106432b4001e08000c113a9708012023094006e0bd13000400800e950105f080a82ec3e000020800af300173c804801b254005458345c02ca03479003fc75c988011a0805bf3004edc809a08059d101a55080140802cad00bb2880ac1e1b30000254212c0066252620005408055f30017f8800401a190003c0fdb7800060800f07036dec8018080150b071db48002088be410000388022080047f0292bc8164,
  0x8024b5002400807e0800059080016704ca650036088e7cf0000d880e608016f909001c81bc0c8b9ab00000480520500d0006c1337e800480856f80036080398300a464802cac07d4001c1c2924004e0802209044370802008001a50f9830801835a2c0001c08012790010988102080cdf100029480b408007c300882c803e0801ca30106a0802e085ebd90000e480180802fed01e02480260800be100b06880720808995012a3c80280802e2500171c80180804bb30072fc81e2080009703d9a0840e080036d08003df016c8501bc06d4e4000a16204800060b091c000608000a70800355043b61001e080bcf3000d8c803882e524001c1da42c000c08015370026ac803002a0cc000c76947c00440802afb0008cc80a0080033d006bdc803e76c89801440800599220ca0809008001cd01c400803c17ac68000a0802c5905bb9c8024080421f0008c4807201c5d8007208025ab0006e480c0080597b00480c8008084ba8b000094801c,
  0x4e360000082b3630009a2844b4008a89845803d2080010d096ce48002080a765000400800c2738f8001205ad7c00420c0f40000a08006fb0080948050080083f02341c80040d9464006049e48c0002080031301d740801208009d9093254800608055270073d0801e24648400064b67e80096080098f0746e4800a8f2a2804da14081400a29b33d0000e8b000c00360800d1f0015f8802a0cd282f00000480180815b890001dc803c3302e40060080013d08003b901e6350028026d24006812a66c000c081576700079480220808f650016b08008484c40000c030f38001e2eb5fc0030046abc00120825213000118802208015c5002a84800601e528006e0802abb020f44801e054100008e083818b00005480200316c401e61173f80072337b2c00e2b58ab00018080033d0f5700805008fe600130,
  0x8053ef00f05c802e02e158003e63686c001201d3a8005409883000424b134c00fa27b20800bc08b6383000080817e08070c7000d5c803208014212f81e080180801c27006190802e1a1fe40018033dd4001407d1ec00a8b6a91c00a0b4113400740843c2b00050c81743c6dc40106080042778dd7081ca6f250c0070081fc4f00081c80125c19a800bc080229f0f3f4080e8080036d005cd0804a083db6b00005c801e08013ff008320800471e5780096081da7d00147c800e175d5000fa22d3c4020a080163d055c3880fe601324017408025cf0f404c801631dbf80048077328005a116b5c001a08030850779c080585953b00156080008908004ff03a2b501bc080040f316fd4800e23b250002ad6a254001608000bf080063d032e5100560801ad518e20c80067888780018080041b1303d8802a080059500385480c012ec84000a,
  0x36134001278d0400010080017f016860804805c850009608026050151bc803c04ba140030080118100a4dc805424cb1c001a2b1750002e084248b00039c8044202724024c08000c108002230b352500120800eb10260308072081aa910000d4800a4b0288007e08008290709148072097ae80012080118d01a964803c08090df00111c8014207254004608143e10035e881921e8bd4050a04eab00020b97050000677a8e400942bb1d4001ac86be8000a08004fd01ee6480440f787c00b21ba78801020a9fbc01321ab86000300807d45001740800273ba6c0030084cebb0000a4801e02af20001c0800fd1015c48801403d540001e08016f704315c805a0800115016670806608001c1080035f010535007e080da1d000158801e0220840006086b0890000408030096478300002080120200e40030020a8c0022399a380002,
  0x7b1e0c009e01e188000a06c8c4015601a5680018148c3800aa082499500010c804e080170f00186885c461ac90013008003df0139b0800c02d1c8005408003fb0800751006391005c08033eb001888801c01a520000c08034e104ff38802636a4bc00ac08001f31075d4800c08004ff00da7c80080868f5d000064803c07b494000a08203b3000870808c080fa430006b8805a01ddbc00120800e7100e6c08040080032b00e1c0801e08158c500153c808a08003f51d1870800c2ec3380098080015d11b6b880f60800c8301f1bc821c026d7c00900800cb5559f6c800a1723b000300800f17008a90801e023cf4010e08086d10001c8804208004070074dc80240800d130478d4800e08003a9020c908004080029518a158801407f400006a0d818c003e08002dd6e36b0800408034a500184880060827d8b000924801436559c0022080079d0025b084706e4790039640a02c0060,
  0x8b54cf000048800c9a9200004408000d3080010105b20900ac0803749005460803017f040007e081f657000084801e10ea98005408085eb0007e0801880cf10001e080011b27ab8480e60b700808140800083079680800e080023b080026507357d001c080103931c8b480260819a3b0000a0805a150f7c001e083e33f000050800a0800be1002904800c080026b05abac80020800cb90a6940802208019b500b73c803208120f50002d8801039ad88000801cc1800ca0800577002fc480c60800cf70edb28800c08003f1940050802c0802b3d0050a8802808004cf0a759880020ce66c016c0800067026ff4802c080233500068c80dc03a13400cc0811461000e34827629947802d0080018504dec8817c08000b536250080c05fcc8000101a72a00036205104000e08007eb20cc48800c080006b10c0c08012080075700895c8054177afc002407a6540046d8b4600002080013d01b274802808012d1005c1c803c,
  0x89fb1b000030800e221e0400220a2c3000500995f000660bb36b3000004807c080187d02afb4803c0800df301595480320a60f0002a080007108000a70cbad5000c08013d9000fec801e080815f011218804c0800239089970803e0a19be900001480160800ed1001c6880080801b250500c880666d292c00ca02a678008c08000e5b672008004080102b0d3ae8805608185f900018480103fb66400fe58abd00024082b807000c088036373dec000414b3d4008c080021d02cb8481e608166db00101085880800d012feb8080220801b7f0c1b6c8054098791f00000c802a5d8040008a0801b5906339c8078ba81fc003608000b313e8d0805a080080f00c47480aa0800047071fa8804e5c8564012008036310062a4802a080358f03c6688004080030512c990804a25da4c000a0892ecf00004880140874a650000408088246bd00012089994003c081165100014480440805bd5004c7c800a08058a301fc988030,
  0x80024b02603480680810e8b00037c8196083362300007880182ec03800383b9b88003608277cf00007480420801a23000e38800a19ad84003001dd5400e0080026501bb9c801c0206ac047c080138b3bca9480ea03875000b4055cb80034080266f0013808054084d579000048802a4cf1940026080d96d0015e8801008007f7155e388038080399b00449883420806c8f0065248036747e7800040871b0001a08044ad01117c800c39ff44000a080035b0c765080bc08006df014e28808e0ed2c40012080036d005ec88014080d0bd004eb08070239790005abba10c000832383c000605efc0000a080078bc5f85c802c1a25a400220801b6b011e50803c01f2d80024490cb0000608004bd01808481142359ec005a08010f3016698802c0800ce509dcd080820814c2d00017480920835da3000758816c080051102a27085a6081179100155481bc0800c8929f6c4801e,
  0xa15278003c6041a0000c01e37800500800fbb05f3088006080051701c4bc80305a4c94002a0800ce3001c48800a080004f07b1ec80a40553e4000acba55800380801069121088808a0285040004323ed4006016044c001a080540d0072e880063d1134000c10fae4007e080035903803880220800a6f63b64c803c65472c00480800a4900350480440801609004ef4815a053010003c176e6800020248ec00463388f801160800a3d0016b485ec08001c9052614801807ad9c004a08333890001c0811e23b9bc006608000530403f8807a01f1d4000c01bfa4000608006f1003f20804e082640b00007c80280ff5ac002a0801db31a3a6080321f1a4400040800233012ce48038087699100008c800a1680f0002a3e0cac000608000ef025830806608274c90005dc812e080926b005e4880120805a2f000ba480fc2d5a74001c,
  0x8060d900c4ec8002059768007607c9a4015029982c01b8080031d0060c480969c3dc00244080094d0099188014080aa3b000b50809c080283f0997288004081fe47000330802408000530800065066cd9001408f660008208000e5080032b09dced014c05764c012a0800dab20af3080aa0d8914002808004b14f96ec8012045b88005008002d70086188022080079d007d4c803e0800b8d018f288076080b4e500033c812e088cbaf00008081ea08045610003cc82161f8a80001408097d30009b8802a080887b00a3fc8030820e7c000403c324000204fca80006093a6c0012099cb800de118d0c0016042a800030265b60001e080673700d05c80f2080064d04270080340800943012e88804a3646fc02ca09a69a7000010804c687be804ec107a0000d804ee70000e08549b30000ec8048080023308002e7009525001c080020900b2bc80b6081edeb000a00801e0800b5d00a0b48016,
  0x8001b701755c800e02c81800300801c73008e488006080ebfd00010c8024338d3400b82dc504005a08023bf028650805008002a1080033701d2f10046080334100d89c80203d976c000c08488ad0001ac80341db4f4009e0801a890779f8801c03db30002a08044ab031c44823c080e98f001c7c801e08005d526efd8800a0800ef9046e5480b413197c00540801a87024e3480860803ebf024d28808808010c1000e58828202c664000e5a53d8001208013c300dcac80281451340002080397d002890801831f340021608f024014a08088d3009500800a231fe40030101f94006e082cd9b00037080165a45cc002a080014b08001cf05f071002c3e89e800040809a8b000390804e080017500c2c481080801a690146dc810e084cecb000408819e08001f7017c4c801a08080d700fea881800803871003d48828c0801ad7005280800808043c7003490800c04f4480018080092b00b9488046081190b0000fc8018,
  0x30b840048080028d28da34800c62621c00102acec4003208005db002ce0800402350800120813507000384806c320f94000c0801d53003804804e0e41c801ee0803a3100118480340802fdd017c9480e4080138100555c800808041f30094ac805e0800f25005d308042080e7fb002ea480e4080166911baf485220800c6d08ee0080080800f4f0032f080301c3d50006a01f794007e08002a515edc08008082449f0005b080065ba5dc008808011a533cffc80aa08003d70bdec0805a08c8f8f000014801208001915505688018080040f020d98801031c9f8002a02772c00080286c40078083b3570000c480ba01e3d000400803d73062fd0801a0800e751f98f4806c0801f910008bc8060636fac00420800101036e80803a0802f27004c14801208055d900df98800e08146690000bc80062d244000660810061004fb480dc0800ae700f75c800882a26c001c0800be103255c80f20800cbb00659084f6,
  0x81415b003bac807e0917325000030802408001b71811b8806c3f94b0002a080101f1e53ac8012080ac9d003f1880fc080028d0201c0806808025e1000bf080b447b078016208362ff000374802408077d5000f1c807c08023b1032cac82c01be3e401000800655029ed480a46069ac013e082920f000140801c163ea8007208002bd16431c801208001b1080083300b40100b40801471003138805a0c1c140036080af8b0065888096080079f01376480500a64ec009408000c1025df480260800c110b34e8802a088cca50000c4800a712cb000060801b5500299480aa0801aab0d027080240811f4b00077880f6044e9400ac06099c00801f11ac03f0d46d1c011a080035500c710829e08004c721887480020f029000486ef800002808000b5021e1080122a6894001a08041e7002438801e08007f70a13e4803403951c003c2d9d440032080038f03da6880781474b8004007ec78000e,
  0x808e7500600c80b4531fcc005608000ef1329a0800a08178910001a48030173e44005008027e3024a9c801648972000cc036168000808004bd00b488801e27d214004c08002090251c4812609e7a800501e8a08007e03427c00180802a550021ec802a01a7680006200d640016d54500075809f4d0000c0800049039458801008008690d93c880c8080b1dd00a7f880f4080064d186de08060080d9910001e0801402cd58003605fa440004080b80f0082bc8036080bdb30002e8804802edb80024058200001e080004f08002e30428c5001408264070001048004021f54009008007c90a488c802c78577400100800281017a6c803803be7c001c02643c0002175010003c11ca580004080082700405080900383d0000c080002f2b9de8c03c08001853131a080060804e4002a080010708001330849c10012080aa8d001734802a08d5445000018807e,
  0x76290c005a61f59000b009260fd0000108054924238006a6c3ce4004e08041bf00a218801e0800043080004f072f3d0066090d8f1000030804aa7089c008408001c1015a54801e3854c8000c244180001008005510121e0801a024d0c00d208120d700012880585a5b0802001fb21803d20211f401de0800503c08e3880c2084d2400d00801085003984807e08000df10ea68800e02b6fc001608128ff001170802c5b31d8003408002f9073b908032178e1400120840def000038802e08099950008c48054239c1c000c080f6890012fc800837555c00220bd7f8004208025cf0d79ac809820df8c002a226150001008002930606908056161d94002208008bf0f2ac0803604c5b400f80800fa70d46d482ce0800b890090488164080172300238080e208011c500a9ec8116044330014a081470700236c8088817b8400120f7518002a,
  0x890e78001e13d4ac0036086685d0000d08024615db8002e08036ad00729c8018081de6d0000e48056080571f000f508090080147501c01085b8080034700ef00809c01fad80058080013d606ac8800c0800e09006f00804208013070080348002c04d78001c0801c730ac440801e022fec0018024654000608000c516f0f8800215c11c003c7dadb40064092fac100000c80480811ae500024c800608001c101e07880127c41fc0078174eac000c080085d27978c800808020e306bce480240801c2b0b380c80a802950c011a1192a0006a080097108cfdc8012685158002408000d308001370494a101be086b3f90001f480d60801f6712c9a880ea080115f00f63c827c4fe8640176080004708000fb0dacc10142080bf7b0025448084abd7c4007e237768000c080003d08002810529e10044080063d029a8880180807051002ee88006021e24002e0801c4f0453008026125c5c004e08005cf473308803a,
  0x41f42800060800f4d28ada4800c03785c0036080142f05d9c8802208099c7006a8c80420802b1301f08080260803e330004e480a60ce8980014080127302bc4080660800773006e1480360777280064080028305a6c080600802cb7000f00803208006f1054d1c80fc0801231015494803a01f9500012080357b001cec800c6eebb4006e08003a90346e8800a08008e9637e3c8002370700004e027b8c005e0805da900277887d408153e50006008018dae290000607bf5400320802ccf0023e080062f29640078027ea4000a080a1b700699080080546400042080003b6086fc80369dda70003008c5e3900005080789f1a0000280906f0003208077ad0001f48036085b2000b808000ad0d3cb0805c080a55300881880460801a5100846c8008118b4c00400800283034ee4801223b9c80014126bf0004e3545b40042515350002e0a6c5c000e,
  0x80034700d9e080500800eb10098c080246e09380022101eec005a080070937b00080f811d3b0005808000b3031ce080080cd9300016745554001e08004eb0e1438802a0817071000a5c801a080004908001cd05876100c008038d70087a0836008003c70147e08256082455d0001bc805a080094f5b95c080240803be30206b8804a0826b190008cc800a5051d00024191aa80060033948001e030024018e840f7001ae0553bc00f008000b30978b4800208003370393708022080338301aa0c802c0800c9103bc44801001ab14001a0805c6f00754080420802e2d023974803a231b28002c09f550000601bd3400280786e400420a521000180802a550047a08138617d3000360b463c001408033eb03c664809602059000221af7b4003e080006708000a755b771001208070cf001b2c80fa296c58046a08008c31c05bc81ea080141b24375080241715280008,
  0x80a8c1001734803208024c50014c880f40800095095dc08090059520002a08003a1008cdc800e02e61000229cc7bc001a0843825000038803613695400782f96a40052080062b041208802c08008ef15e1a0802808004270041708030080cd57003b70802002f9b003c608000970eff9c80c008001150800277011c6d00a0080002b08000671aa385014076a0bc00ba08080bd0157f082d608135cd00236c80180804a23007e5c80160800b5715b50880180230e800120f122400260805671005bb8804e8e3234004c0b23d400cc0662f4000608012b500a2908036034b9c002c080013d042ddc801c082f07d0000b4801201aaf0002a1df1b4004e08137110002a0800c04daa8005a08002d70bac84819e082038007209cdd40140464c2400223a8150001408011830010a88058080003d08002a52a9e29017aab816c004a05aa900192080004f0cd93c802e180000b1978508018,
  0x800665018c6881ea6b8e2401e0080002f07577482e8080b50d0028d480d20801a0513e6008114080008b01c1888012d4235c0002080015d08002bd0119910016080048b02cc4c807a7c7150002408001b13058b88036049394003cbb285c001c092aa2700000c801a42572800061f2734003c3f24dc00363e8448000c03e8f000340800c3187a128801a77599c009c085bdad000044818c0804e5f003a34826a2cd5b0002414b918014a080015d0242b48004080d979000c3c80180809c4d00024c801e1357200012087970f0000b4800e08026690306a080180808153008990802a085b139000104803a08014b100775880b602b2140304db9054003ca37afc0024a18224002a080036d4d12a0801808006c508d57080360809cbb00095480204a4fd4008a043c90003c0b61b8001e0a75f4023a08091130003088112050724004e230988001e,
  0x33dbc000426b8f8c004a0800a670de458808808013f315d038809808001eb0800295020fd900960804045015c74812a1b8b68005a0965dc008cda8acc026e3abfc0042e0811339001d548076080017f075a08802a06816c004852d5d40030083eb1f0004d480080804b650044848030080cec9000824801e08017b3021238800408030a300b100803e080010f080014b019d2500040301440006565230000e08001610db064808e080de2900034880300800dbd1015c8803e0802d4d00a1cc807c0800df32c5b8480c60803c1f03931880920800fbb1ef5cc803479d2a4002abfcd4801140800851004890839e0800ceb0164fc80120266f00016080159100831c800e0801da701dbb88034083040007a06e734000c08006470046c4801802a3a400464b5d78003808012c1005f4880a00803d030481f880c608008cb00f5f480323a08c800105bd778000e07a96c0012087f5430000c88078,
  0x4f7384006a0801639000ff0802008040df002ab0801008001a30604b0800e081a4530001848076080001f0797e8808408000d301a8e08096acabec00b008233ff000eb482261005a804c4080c3a7002b40807c08001bb02a3d88020a8a3d8003c0801387001e10801016c650003008005db180450800608000e59f8874801ab01490003c31fad8002208022a3000aec803009e70c900000c801e080b92f003258804e080060d9fedcc801441698c00ca13302000142ba84800d2081ffab00016480e203045000e62e2a7c020808fbd4008c08006ad03cea48132051e0801cc08000c708712080180803d2d001ad080860806bbf000b44803a0800a61004650802c560a580180791d98007206d24c00240825d3f0003f480360801a6b009980800603ae140070080006108001153b130d002a28284000061c28f40024080010784e7b48030088e13b000024804212d5480024,
  0x87ec2801f8080041902b578802a080024163c2ac802a0800eb90ff9f080c6080071301d7cc8002080274d04dd20801e063d0400120800e7d01234080160dcaf4007a029e600072080a0330001e483ae08007db03386080dc080004f259ba8800c9a37d00048080056500c000800608008330279fc803e08017d5003f888006080153d000d948016080195b0acbc0802c0ac53800d8076fe8000a08031a9002f94800208167d70029608070080016f0800647013d4100b497435802d80800115097408801c094e3000c808198410013608168080156b0e35d0804808003b301d000801608017b309be5c80180805bb10003e4800608012bf0091f88014058fd0005e08001fd0800295013aad01f408001df00a31c8262131598000c1d4b10001e034e54006e08018b302db688004458af0000e46143400ea1adb600034b02e480132080892700137480263fec48006608005db682e64809a08054130006a88032,
  0x82643700056481040801eef009ca480d6236b68010808104290001988258080582702ad3883cc38ed7001080800a3102f6a0802c08027c1001a3880040800a93448740807a0800517006f4c8036081af69000b608018818750001e100002b4944dc80be08000255cf028819232fff4001a080009701b9e080186ad45000400801619003c30803208086ef0003ec80664d38c0001ebb376c0018029f3c00967a18d8002408010a506d7e080160809ef9000b6480620806bff000550800c0800a81cb00c8804c0800d8b24f84080380602f0004208001cd017ad48078080283d02fa9480a20806f9d00042880ee080000d2e296c82f07a893c004e0800281080043f009741000a080036d004344800e2621f0009a09f48c0002080152b003db880160806f830045cc8032ab2108003a08000bf0d16dc800c0803a2b00570c829a3686280002080002f08000fb5848b500182eb59c001e0da3a8001c049620000c,
  0x800dd322af14806c3a011400661ed7a8009c080d5f5001f40853a17d074002808015250ae3fc800627c150004e03045c001208434a70000f0805c0cde58000aa30c2c001a080411501cab080100611d000380800265513560802a57ff5c0016080006b023ee08050081452b000680801008003b308004e100e2e1001e2996040012080006108001af4c02010006080095501806c8072080049d080058f0030310024080062b1284d880120c6594003c082d3650000fc81220a6e98019208025ab001fc48004093e54700000c807e16bb40002c390c08070078d908000c0817711000330804eb0a39c0026025fe80046030dec001e119ca0006605481c0008080aa590079848006caa9080040080a00d00757880066c588c00120800269744be880aa0800b4717c74c803c1d8a5c001c03a7dc00020800a57299200800c08058b502885880b422078000e2,
  0x800aa9042c34805a0803a3103b0388028ce67d800801357e80034cb2e6000180803cdf0039908072080020b012dbc80660800b7b0218408026029bb402080800305055ddc800e08005032c1c8880a003562800660802be70147fc80140bff599000004800a028980004408027b30018e8820e0800d3d0031d4801e080166d00132080420801a3502df6c807e29586000440800607686a98800693b44c000a0804219000468801a0503840028100061f03a3a4812c080015d065964805408035dd01986c80e01e4f7c02b60975321000018825e041ae40086080cd310016008012038a2c000a09364800fe0bef1c024a085c76d000078802c08114c5003260800608100ab00017c800a08000c1080021d0b61c1000e08003a149aeb4809a080041b048c3080540801b470fe95880845dabc0001a09a89a5000014802a0805723002768804608353e30002ac800808067e501afa480ee0801777065340802a56700c0068,
  0x31804400161dd4c8001208039bf0346d4808a0daa00000e0800aed00e3ec800c2e9bd4002e080011b0f663080180807e61000fc0800e08161f9000134805a0808f9f002ab080220800df308f61c800c16647c008608000fb08001371c09b902e6080fe570026ac80a4096628900001c805e08b41c1000018800608007b50112d48056134980010c080325d066e5882b20800be907f88480a40827661000bbc82265fcf700014083de7100012880d0655248003613a64c000e0800337b94820800c08016bd05b9788004553b00001a080134301587480fc080f82d0062b480ba09046000ac080013d08001e7027a3901b0bce6f800920269740034539094002608050c902089080162a8424002008002e34479a4802a0800ac111b79080220804bdd00e8d4806808008bf210f4c80521000029158c8881ac078b0000d0027ba0009e0229e400340803d1f0013ec808008002510c7ec4827009996400a8,
  0x8028d50de6b0803a080122b056afc80e60be130001202ceac000a080e2570027d88054080049300855080cc09bd1800060890acd00008480244683cc007a1724500016b6d9cc000e0904a800340547e00030080977f005c40804204236c009c0800d4f0d839c80d2080004945d9e080360800083048f9c8012080071343eed08164080094f0323d8808208d6235000024804208001850373808252080b1f100405c800e0c0ac000d001c7a000c2080558501e38c807e08008cb1ae1e08316081bdc004e08000490800161088f39018c0805d5b008940803825cc9000400236d00006028d3400260806065001618804233ab340054080d2b3001dcc80180c45dc002e08008e10167408096080110b2062a48060080121d057834801a0267a00058082b1a7000c90805a41d75c002c08000615dfa3c80603804c403ba0566f000d80801d2300110081c80b32100006,
  0x8014b10078c08026080298300b79480128e3690002a080035514407c8052019f080030034ae802604d69080096080016100e114807009d77c000624c1e0001e0801597097d1c806608007db021228813401def0011e0800a6f00261c80ba0d5480020c08026530018e8801c095cd000500f2a10000c50a9c8001203e7bc000a08004091baa4080ba0800089ab31a48050132224000402b224004208018070caf2080380802f29011db0801208c8e4000c067acc0024216a2400a00838c3300065480020801511008fc886de0805eaf010b948072065e58000a8d6ad400b01349e400228e9290001218e724003029bbfc00080807e470020b4800a0b479800cc080ada1000210801a080228500844c807c03fb7c001e31e25800320802605009aac801066f4ec003c08008db576c8480b4b4e694001a,
  0x80097700dcb4800a080021d00dae880623eb5c400240825fe50000c480120801021534ad8806404bea00026089f94f000064816c02213406620805a2f01ca78801e0800af100430c802208000c1018828801a0801a3500117480640845af90002dc802a08a83c10000788090080b573000408810e080009708000df0a7b15001813e30c002002d49c004608045310096f08002080b7c100af6c800c037a6c0012080c509001f30802879f9e00024b321e8008608051c1004c8480420801a21003ec8805a05e60c0006080827b00104880066d261c008e0f996001706db8c0004e3ed314005216440004920800943001914819e0801cb5000ae0806008000250691e0802c0803509079a9880100b75e8002652811c002402d454000601e0c8003a080037709fdd480c0080092f066a44803c02144400445dfe24001e8bf2f8016e0800e1d00298c805a24d5c80064,
  0x1609b0000255ee440028318b1c00360800053080021d0404d100ba08000ad026c7c804a08011e700261880280800c31981c48809c0801271001380810410e6f8038402cb7001ea80bd0400184408bc001407cfe4004c0583d40006110760000808083530001d0807e65bf9c0010237684000208156d70034f0801cbc2578007a03d44400580802d4301f7ac807a09c820001208004a9010d9c80220800b9308d258801808084250002b880320800b5d0a0c7c8088197a9c0060081b5d70003fc80300b6dfc00e008017f516561c80100800cbb0042fc805a08000ef585f6084b00800959005e80827c080add10012a880a40800b511eefc080f60e4af4000609df58003c0802e010154f08016081b9530002f48012080029500708080260814a1d001a248042dd6ef0006a0818dcf000e4c80c0272e740048080013307f17c809e0800c5f2b46f0800a08002a108005570070d50008,
  0x15b918029808040df001f0883aa08004930fc23c800ac9cea0005a3188c4005c0805a67000b0c80183abf14003c0800923013c6c801e0224b0001808003c70288e0804e722a7c01620801ce116d200809c080402b032348807208016bd01fc7c803a052a10001a0692840028751bfc0048675714001e080a7ab0036608078bf829000c60805b4900fdec80242e482c003208003d70092c8801c358bc0007a0c13ee100000480400c039c01080802ff90a3f2c8512193d1801200807c070041f8800a080024108003e5025b55003802ce94000a7babc000900284a0002409d4580008022eb8001e080067900b56c8124099cf1500000c801a08386c3000050800a7c69ec000c0800b2300ae8480a230ada0002608467410002148048059aa400a8531b2c00460edf78004408003130800907004a6100fc226b0801b4080002506f0008018,
  0x1bf800036673fac000a0800481ce3400806c0805beb000978800c7fc3b001220800a67006ecc80d82c0c2c00e408010b102f16483f68b6cb8006008003e5004868816e0801fb50130948090123bec0082194aa8001805fb38001208058df0059c480323211d0000a39bfac001408003c700607c801608005a703c2b8801404a6200016b6b734003002cfdc002a03a08000bc08006fd0c05688010080029306bd488066085f25100003c808401bc0c00c608000b30b81288110027ae802940f64c0013c08079c90001f8816208091db00ac7480260b8178008e08007f787930c80e408145c9000ce48126080cfb50001388074080091d2ad460801206ab04000c08066890056cc803a084eb630003f0801a08012b306ca64800608004e1051b308016080205f00089480020803bd1002d80805e02d864003c01f074000e08029c307c55080580800a3d0976808104,
  0x986b20000208003ad1d1484805a0721a80004080013d080014b010b6100b4075d68001436af70002208014b100b64c8056080340f005860802ace6bfc001c08005511a91b480540829ce10000fc804808027530111cc800eb85400003408005110ec388801267a454002a01d2e00008081851b000c50805e08301c00320806c5b000310801008004c706183080501c3a500004419e380294080003d11ac00804e0807669000924803c08de59f00003c805c01bf4c002407ff5400640800943004d34806008008e101f83c80060800313209658804a080a3fd00040c80906c593c00181fcce404ce0800593002848801008001cd24a7b880380801529016768804210001c903c5b480220db1800072082bec50000e480360dd490001e081abcd000144803e080006d031e888004b109f00048080062b0299a080620d6c1c011a0801f85010ce8805e581afc00140800f2900b1c48042,
  0x1b2b000160931ecf00000c80440703dc0016086c92900003080120800265bd897c81260b8e60000e515794001e08021dd0117e880160472d4002a01bc78001207d67c00121b8100005006cfe000b40b32243000008801008041150005e8804208001b1473574803c0802e6f0004ec830608010c1002eb080da080c3650004fc80e2080f2b3000498818608025f7051f3c80324783b80042082220b0000d480100854071000294818633790800ea046dc400c208017950094a080240373d800300801aa7004258804c01a3a0000c080003b045ee880360806a8d0074c4804a08000e90f6aa88036080055d0041848012c887c8000cc925a0001608002ef00894c815008000a7080028d0259a5001e08008f5633918803e08168110000f4807e026d20001e276b9c0004ce1dec01b8083fdcd0000ac80a8080059f100784849608005d5513750823609ac79d000014804e0801147001bc88004,
  0x2a1efc003c03d854011001fd8c00581bf654001e080083303021080480800199027720811c029a5800720802831000a5480fa19335004920801bd901fe9c803e572b3000040800ef9000f1880200f5b18004e0800c31001f3c80520827bdb000078801e0800c4119c404800e0e4a1000244a31e8002a040154003c96ef54008e090960008c080326300a228811208021a1006654806e0800617007ef8800c0812077000190811a08000bf02e84481de088a400012b9388c005408012bf0d9e3c8096781c08004e0c321c003e0800dbd069590800c8af848002408000478748d0807008021fb009870803008015050393f081085b788001042147f80030060cc803f408062d5009030806208d030f00005c811408e723500005c800c55643c023a0241580102080ba29000c2c800a119a60006e170fe400160805c29028de88014,
  0x765738007408013f915e4b0802808000e935052081d00802605095b408370242460000e080013702a78480540c4812d000004801e048320006c94bf88009408004a90336608006066a2c004204c1d0002008313b50001f08048085624500010081da08006f700291480c42c14bc008a06f51000482f5020004e253d640042143d000018080039780c1f08044141e7800044308c000a801af10000847fae0007c08000b302c688802c0572f000b8110d6001e0080055d01ce608246082560100105c81a41607dc00089020d40030080028d16df8c8012080064d03636880541efe90007e1a5f84002e1c00c80032a1e8dc003a08000b301eba08002080e61d00016480240800af300251c80ae0801cf9138568804606954c00240800115030e1c800808002ef010dbc80522269b0003e0e857c004801ea940058,
  0x80610f000264801a069e30007e08028130154dc801208001190c815080cc080003d1048b8800608018071ee374801631a10000020801f0f02c404805808004a9013e0c802a2cc23800da083487100008c8322080003b2ade00801e0835cd5000144802a611550000e298cac007e2f6a280004080080500aa1080383fb020004e0802af103ddfc804e060a180082039abc00863d1df8043807e5a800645c4ba0000e080b005000524804808008711259bc800a080009510b120804e921fcc0054052ac40014080727700a684803a08000610f12c0807208005ad63bcac8054089334700006c800c080099b0032dc8036080085d003b70806208282050008bc81b4081516d00039c821808054a9002bb4801c08010a30181a4808a0831cf3000078801e3eaf6c0072080249b057c18801a080083f01d2cc804808a435100004c801c080118101575c801208012cd01dd7880140800f6b001120803608017b3016ebc808e,
  0x810187000cb8811e0801c1303abfc8018343f2c000c0800d0f39da64806e105b08013602d564004e0805a67000ab0802408000c50545288014265e2000460800dab010b9c804a7007800048080013d08006fb00ccb1004608001c904a4fc809808058bd00151480fc72a96c0130305cac016402734c03c40801e890046a480020f7378006c04279000460822081000a2c805608055d9025e88802e04a394003e224320003a080438b000b7c8012209a78008408000e5b2c50080620826b6700011c80180800f43001cb480a00802113052c2c8038080232f0628e4808e08000171da240803e1218ac0034468c0c001a0800aa983e988800a080689f008a84819208008ef150a5082600a1590001202cfbc05ce116df000540805567013848801a0299bc00120805ddd00e5f0801202c86c00580800821343584801e0809257012060800c0800ac122cc98800c08004690671708006,
  0x802659007d6480144a94bc003cd733540018089808900007c80060801885015068801606feac0102562ea8001408075fb000820801c3ba198002c08003fb08b850801e09da8400340f621c004a080e431000ff8803c34d0200018080044f00f49080300800aab00479080701390b000060840f69000114824e4fd528025201ff94000a0825ef5000090807e4717440050b800f400ca113be0002a080008b445a1c800207fac8006a0800a130a8e1c806e080009d08001c901a06901560803b210005fc807608001fd227b8080141212b800d604887c0036081bfa70000c080060801319051ec4803c01e894001a099b380162519afc003c2cfaa40060100004fbcc17c835e08296ed0001b0803864202000169be95c00180803b230012e4807808002ab01d76c80300c927c01ec0825a0f0000e480a4083dc870001dc80c008059ff0144c4804e,
  0x8007510076d480840a7d93900000c805c132fbc00780809287000f4480180800dab03e0748046080bfe3000420804a896b9400a848d94c001608000e508001611831b100060800a75002d54806608003371a8128801408021b50eafb0807c74d7380012080ed7900033c800c205f14001809ea24002a6f7458002a080558500635480620802867083e0081120801f9d000fcc812020000077ee34c81860800301006ff083840ccfa8002645ee1c002a0800373080055d009b09006a0807bd3001e5480745389f401bc0800cb502128480fa8f85c0000208ccf49000014805e0805a8501ad00801a08001510b86648012084703500005880060800ddb03d424804008003e51b636c800c4a4cb4000e0bbe58000a08000c101a13c8044427cc400c60f2bc0003c0800a670024b88090aa6c1800be09de3c016e041eb0003608010a5004fbc816808016af001bfc827008001e70cfbc483560820ed3000f08803a,
  0x7d10000126a1cc4003c08000b5343e9c800808009a305239480400800955001a1c801408001af00884c801c0daf34000e0802c870432c88028095ebeb000018804e03dee4007808007eb00cbf4801e08000c104aac080080800f4302c290828808028c100296083129a4ec400240817639001784805208003a10391b080a8080026b030840804808017951670d080062ae1cc0024080006b08000d3095f9500540802027000ccc802008525010001cc84120800133062370803e712544003c0800377015164804c08092a100fbf4801e0800ddb24bf58807a0802e9d002344800a0805d4f000300802a158a54002408012cd00c9cc8002081d30b000e208094673428010208a1c590000e4805c08083dd00c65c8120080365900177483e40819c3d000ff480300800b5d00974c80ac08002ef42c23480620bf03800162b287c007e0800fe9013290801276a2ec001a08050fb00294880e2097a7c007208b09dd000030800e0800755012cd48034,
  0x80158f2398b0803808009a90341e0811a080ea19003fd480d6100017b38958083aa0bcb33b00000480a60800db7001b608018080018d00b670800c08008a5046518802c0800f0b02c840802aa486ac001208002410800463008d99002212bbbc00142bfccc0028081fe4900039c806e440b30011e0da4540068080fc430003dc8006086050500005880040b86b0001a0871033000044805e080363500222080380800301063c70809aa98c0c0096080102100d470803c08000e95c5578800c6a5e40000e080009d24cbd48046080020b25c2d88066768edc00d401b5b400640802275003b34810e0800c2f002ac08002019e140378a5d10c01200800aed0ba02c8076b6a4200084080715d000258803c0805b19000d20800c0a102800140800083080021d07946100780280d0017a08049b5000dfc8016080fe030017d0804e03a584003e1881b800160800fd301428c805a08004450034c8801835ebd80054,
  0x81b20010e6a8b2c02046d34bc00045e66440020430f24004615ffa80036080244300332480480800115083bbc803c080011b08001a30a05b500140801145004844801edd7890002a738d4c00b220000058134f8800c086c5710001808066269934006c0801b4f002c3481040800829050c5c8190080017500b034803e1f4a580078080463d0003b880280800329006ca8801207668c0008080ca37001a5480040819e890000fc80180800133060ffc8002577f8800ac08001152170b0801e0be49400d208542e10000308096080a6f100039c803e0b5f5af00000880043b16600218080023912de7080fa01bb64018e039920001608925c00140804faf00031c8018585a6c004664c7d000980d39a000765d308402de15915800c60801a2f007cc4801608025b10048c0802608092030009ec8012080051b03ac90800a2d72cc000c08006fd9a851c802a,
  0x800ae73f5400801428c2b800240800985032b9080340be27802a03a34e800080804adb0013a8801e0801c7300671c80060661f0005208008cb6dc02c8014b6f83c003a0803c65056d90800c15d308006cdb36600032080059f002b1c80069c48b000060801a1112e6fc809a37a8b0008c0292d8003a042864001a08000c103a5508052080003d08000471200fd000203e048000a1094f40038939e44004c0800647002c948014080135d00109482c40808d01003e84829a0ea6e8003608001070109c480061ac5d0002219a46c000886072c0036c1d0f001965c952c00500806dcd000a3c82ac14e2dc006c2c82d400348d9a74003c2cc9f40030080029303657c800cc57174000608000ad07daf08036080037302244c802c08085a900c04c80040801039004df4804e08001850b92f8813e080062f0176f480320807fc90047c88324,
  0xce52400249002b40018080085d0d5914800491bb7c005a080116f11e968800647a444003c0805623003f24800c061ecc009e08001252257008060026b40006a06a1940048080074f6f6a5c80320800b9b0db4d8807013372802340ea3f001e608001cd3da6c480da0801efd0007708010080074b0038d08048080062f197d00804408009f701e0388052080002b0a599c804a0800373022840839c080036d00c5d8801008000492d373880240801a3f10a9a0807201d3dc000808002d70066f4801e040cf00064068e08006c08155110000f0802ab27c4c00140819eeb0005bc800c0802239096af4803c08004a3006764806c080052f03f0c4803a08089090008e880480802cff000cd88014080018d049940800608013ff002e348060068b4c002e08011270129a881f20594cc012c049d6403ec0293a40012081c50b0000a080de08395510000f48028080127d0115ec801e56f538000c,
  0x138ca40064080072757fe1c8030081aef10000b48018c5fbbc00e480c9f4011008005bf1be69c8588579784002a0800fb5010840803408004bd003d988006080061131905c801e0800a57041910803e1399b401aa0809a1b0011c0809a6377dc002608160b10017c080280800373005cd0805c080236b0cab28805a08027ef0ee1e4802a080064125531080060802aeb0243c4805208002771ae80080aa36ff64000a0b1ca8000808020b905a848802218327c001e02923800f80800511003398802e08017e11edcec802c08003d1009df4800a08c130001e08292c3000444808406342c01680805aef00036c80620800883037828804206e164062203e430006008009a9073cb0803808474fb000280801610dcdc007a08003296fa2e08036097e3fd00001c80604a2174000408005bf0173ac800c0801acf00120c80140800a210097cc801c0ccd140018396eac00800c9acc033c,
  0x80d96f0001088374090333900004080160802b6d02bd34803863793c002208009850381608008435eb0005204b89400681c1fb40088080044304127480300800a7b3eb61482300b990bb000004800618b980000401e6a8007e1402740038080cbe90060d4800a2de1d8000e08003ad00419c80247abe4c006008352df0001cc8076827e380050080fabb001d4880a2080035901a48c800c2cd70c00ac08005574bd74c80ea08028ed0009c08006070854001e0801025000df8805a08117400444b7574006c0801f67000c1c8070081a1b900150c8132158fa0000c0815d3100016884e602bbcc007408007b51adcf4800c0800a1f001a4480b40800d0f01f894801e080acbd000218803cd655e0008a080266f00071c803a080295d011a7880aa12ca7c00068553e8001208014a100220480462268d8001285041c008408000610a70ac80420806b27015948813a,
  0x8012471bedd88050030d180016080aefd001c1481f4dd146c003008010510cea2c809608012cd03162881de2e7ae4002c42e0d400821153b0003c08003a908fec8804274be240020080012502e1bc8022023f70001411396800063f87d40028080b6d7002184802c08645770001e4851408006a30064a480240ba414004805c12400082cd1ac001c0801349005ff480067378e00006080bd6b000654800229a290006a080004910ceb4c0381dee7c005408027c50006ac80065c7d1800ba10ad4c005e08016db009468811c7dbf100172162d2c0020080085f003944813e08001150706f0805260b9f4007224f9d80056020bfc00700800029533d3c8014103244009408113ef0018248008080410b0059e4802a08008cb0bc728800c080050b004610800a08006fb1ef15c80380800db7001b7c8100082f71300006c816e080095f6cc2d081d4,
  0x41ee28001c2d7e90000c0802c090174488026317a2c000a2113f80068517e98001209fcc4000a0208b002720811a3d000fac82820806da5002fa88004080050b46f26080060800f53001284805a0803b8901b8a0819802bb90001a1e692c000408006d30630b480020800fa35afb90808e0801ee3000c84800c081052500384c80562e04f0000c03bcd80060086a127000088810e01be44007eb021e001187bc75000b00807c3100023080ac08014cb0089b880b029e0e800a61064dc0234080236b034ee4800c094494000872f47c00a00800a397c47cc811cc661cc0034080037103c60c803c08002e7008a548026ce93a800280800067080011b926839002008002770378588090080181d0010e881ae080356500135c80ec080078b0030dc80063290d800cc085416d00017080fa084ce1700036c806c0817851000e94801a0800329027310802a0802fcf0014b4800a,
  0x80115f001f1c815c080080f002f5480347c3974001a080013308001cd0183f9008408007e10bf1a080c408017a5000ee88002704194000a08045ad0434408012072e4c003e0805a3b000320801c080071f0021a880720903c3300002481520809bdd0004608084021bc80012080475101273c801608013ed005958812c081f5d9000090801e346ac4004e082775b00016880300639a8002aa4f934002c0800bc300bc3c802e0801145152070800c047418002a0f831c00240808675002f1c8012080030514b1e8801a080015b02fb24802e08000838860f880c60800cb501f9d480360800c5b13fe30801e39e4cc006c080007f080018d12c565004a19175801f00c8988017c0ebff000520ec3dc00f20800d0f0015388030aa4ef80028022368000808000670786b88126080316d040d748144080045d04cbf48220028a94000c192b0400cc02f214007206666000841082580008,
  0x3bd4540004bec50c001a0801505002b48809087cbc8000608045f7004c5480be081c225000c30802ab0373c001a081362500068880e20ba17403780800e9518eab483da0848079000040802a0f1c84003a183d0800ae9283d400ba0807b3b000408803253d4c40006080042d2940b8801e08a769b0000ac8046080acd9000b10800e05d6340022047430004802e2000032083632300029c802221a7b8003804f70800120c04e4002a08143950013f08010080481303921080260801a2300334c80100806bbd002bbc80b08e493c0082080036d81d080809008001b7080020b01ba21006808151e50003b080c4036b58001408006851d3ba080040800fad003378802008016330069c8807046e82800140800923005e9082260b06ac001a2fa6500034082f87b0009d8808408002391b7260812e0800209bdbf84833004f7540022080207d0289e08024080098f014e38800e,
  0x801e250b2718801608004fd00909c805a080008349edc8812c080011b012c0081c40801edd00597880880c3fa80174080a05b000780855a0957a40016080002f08000a71979a1006c0805deb004a8880080af26800ba024f74001808104530012ec800a0833a2500030080147e30b8000a035634001e0d4808000208023c9007a44801e031088003008034690016d88042079e3400b2080905300240080240800e17089208800e093452d00002c8030061a44002860822c00de31d61000a808012c1244aa0804415ef0801500802ecd04949880180296d80016080028d7bf9e480a803354c055e14bc50005cdd327800ba0800283080055d00b50500181a8bc40046081c4fb000228800608006f7031434804a0801ea10059f8800608012b50120ac801608006df118d10802407264800f2026804004869344c00060b08e1b000008802808001c904093880cc0ae2a00026,
  0x805461001038801e5b8f6c00da0510f80010080d0150062888230080617900adf8818c080886700455083c00822c2d000070800408000431522f8800ec8fdbc000a08001c1d585088006082189900066c800c17affc006208f9b00052c752f400e40545dc00d8093236b000024800e17f88800061f41d400360802e5b00536081080822f37000310803c0800d2b002c188076080b7d300963c80142172bc005e08002bd08004d5016d59005a080028d33e3048018081539b000444809606dba8007228dd3c0578080151102fc5c80c60c06e80034080020b526e90818e08016bd0029cc80283146c4001210dca0000e0804799019fac800c2a8df4001208052bb000418800a0de5ac0038080524300056c80a20800053037b4080d604d55c001402444c007601b600001a081180d001b5c8016080003508000979258610032021674005a074158008e23fb5c001a,
  0x8001d31a9104801c08054d1006624801a25732000d801a27001f20801da707ce1c850207fb48002c0800c6d089d7080220802897007074800608016b5013b60800608006554f55c4801e080037300a848800e03c5fc00044e084c0024080336b0247a4806e0875ed7000110831c08001df3f7c08802a5ce6d4000208014711ab180801e080148d0e49148028080229f0045fc805402421c0038080015d08004fd02a4ad0046080364d00fc90801a8f4bd4002a02120800c6080027775ba3480040807efb00447c827204b41000480ca7c0031ed5104c00720801b2f126b2080220802635001b9c8056082e50001c12a788003c1d7600000c08089270002e88024088860007a702a7c00dcac548c000cb5a19c0036080c3c70024308014084268b000278809a0801a03001074808a95880000a808002e700c9f0800e08003c7006ddc801e08008059c590880240800b652dcc70804c,
  0x2c78800280800167080038b02da690162078fcc03fe080d7b300039880400d56a80068082a7e1000178805408032b3002a10800c8f6a280088bcfa48008608043930004fc802e1cd5e0001e083ac5700012c805404ec6c00440300ec01fc0f3534002c08074ab000224803c01dcb400180dac9c00460800d2b00dd10803265699c002a15e0c8009002ba0800220800e8700114c802407d13c00380800e1d0da2b480040803be10033fc80425770b000800c5890013c080179b251b6884140807cd50021908228080006d0d7fa08008269e7000100800b8d5ff1f0803208013370ea85480060810e71000280804e0879985000134802a7b9e900058080614b00d860802c08317750004588006c1f22c002207f638000c080012502646080600475e0000e080013700ead48046081de81000498815c080009d27690080800800a977e0e00804808033250871308012,
  0x2231400428608c8009e03e7a40096080bae3008770802e2f2f1400187c862405a008652670000248012080004f08001cf15afe100680d3f3000401a4e700002081c1cf0001f48052ba0228001e0864db900023480441bbf5c001208007133106c0802407242800060829ac1000d84807607e300001e0ab02400c22e4fc001000801529000fc082de08010250329e480600803a5100055480420800565031540800422db38000e080cbd70001fc806c08005d50731548082052440000208006f701b7e480a684531003440803e63017b18815a3902c400180959f400300801933000f0c8024080082301547480064fc41000567805140022d54e60007e9f2d9c0054080007f0800755039c6d003c081262b0002ac802c01b0740048046b7c000c3dc14400245ec73c00280807b1900054c800c0800a9f82c47c800815ec9c0006,
  0x55eb400600838e990005648014097f9c3000014801e08d0b8000a01d3940084cd764c000807ca7400ae080050b004c708060080026904b5f08030089c2590000d080246330e8010c036d50001409dee800062e6acc00180800925009c4c805a0803e2900482880280806ca10010c8806e084b83f0001b480f00802dd300f9ac804208005a700623881f6bd333c001208034ff0096d88024034dd0003004f6b000022dd484008a01d278001208004ff04b35c812c3fd6e404d80649ec001401ef140004080ec69000174805447220c001e08022910f0d68800e6e8e0400be01bc0000925b090c00604ec874002e0800ae505fdc0800808021c102f8d080220801b47000b94802408004cd6abe94800208003b902d460800c0840b25000038800a08009fd649cbc807a01a00000e401d698004c08005c90055e08036085781b000054809c,
  0x818f6d000c908032b52c44003608026650006a080160317f4001208004a90067b0801804f620007808075a100027080240801357019e7881260800d690d2624801e28fc200050092a2fd00004080e4085210f00011880580facc800d408484690000a08090086d22b00010080120820f6b000e548030dddb8c0052081ba190001088030080263f000ac8800208738ef000124806608006b90e44b8818a080d4690004148158080085300b60c81a251612002240801b25011e78800c036c40000405bc0800143b959000180800a49007ea080a204bd0c00160800b7b0c0ed0801a08e4ed100004c800408032e900a614803e01e5f800120802d61000ebc800a08116ad004c80801e05d0b4006c503a84001421ee7c0004080bdb300234c80ce1f946000663d81240178997a7c018002511c00120468c0000208045e300154480580adc6404bc078f9c000c,
  0x8032b306876c80260800f5b000fd0802e0800b1501e1ec8050026554000cc96cec003c0808ee7004e34801c08941b90000fc80ce59f1700468080170f00aac0807614706c006608073e700cd688006080aceb00cb6480240803341000d748018080430700084c802c27352400300800c07009e5c801e48d370007c02f2f8008627efe402fa5931e800a8080e2fd006e48802804f6f8000e13dd04001e0804021017420800a08185cb0000fc8030080a3fd00099c805a309a08005a06adc400080806c5b00043c80409875f4004e0344b8007208004d504dd54804425c514001c141414002a0bf760000c4869d8001e025e0c00540d60a400660800e2f00a398802a37527c00320bfde000ca080098501503c80080805e2100037481381caec40024067f8400b230cba000061e49a404881994ec01ea,
  0xfb2c0000c0801d8705ae688034acf140014008a050b0000408358081e6fd00069080ea0e78f400120db7980038080157d002a388034183e4001b602316c006e46ad580048081430b000118807c080040700e910806e1fab84000608e46d700002880700801c3d003c48803801f3a80018140188004c2c19f0007a080005908001c117d9dd018408229c70003e4815608002a107aaa8802a70debc00087969540046c9bc8800260800edb0135d48034082027f00021c80201cc3f400240800283007ec4802a02127803ca100003b08000c50a63ed02060800a9702138880063d7134000605ab90002808013ed001a408002080061101084480606811e400220800c950e2ea8800c0d9860006e58e7fc0012025a2000ac714f780314097fa000b208004a901be7c8012081254b002958801a06253c0004080004f08000830578f50072080015100e5c880de,
  0x8052ab0022d0804e09d6cdb000014803a08285ad000a208066bb8f3c004e0801d3f107cb88018223e78003e080020b1684048054080021d010304801608000ef037c0880080a64a8009c080576101e2f0806a6f9bf4004e14880000a4025a38007608002e702a1d480f852819c00b44f7aec0004080344501f2248852065688000c0821db70007b0800608009490150cc8008041b64004206f5f0002208cf155000024800e081bb510001d0801608016f70580a480bc381f34001208000b302a0f8807010171800140813157000da0800c080023b73e7e88042082d6d700067c801608092150005b8800c080558500cf00809e0800c110206148028736c8c00080e6834003c0802543000b2c805417206c002409969c700001480400d869c008628db300046172d94008c08006070d84048016080f8350014a08054088008004222176c01680804b6d00a9ec8032,
  0x7d49c008a2ca780002408002879da1d8801208101bd00243c800828939400180cc79a7000004800a0800095080033d032c41001a0801223053b4c80120b720f7000008809a0801aff004e5480380810bbf0002fc801e08040eb00290880ea0857a3d000034803408022bd000b9480308bc41c000c02a48c0044277d6c0076db4b60005a08037610005dc83420800cc701f2788162192d2c00c0080004703f69c80120800d4f70bcc0803e02083c01ba080a5c10025b0811a0ae534001a080fbe90002f880341ac100003c08029a700a06880b01c274800220818ca100018c800802df64001e0801b3700dc28800c0e1580000c3cab88006c03f3d0004c01e55800320e951c00840800c5f01714c8148080ce51003984804aa63238000c080a52900377080f6080092501d18c8034164e2c035001dca400ee080007108004eb03e881000e46e74c001e08003a10043e8803c,
  0x324974005e0800a850b817080da982c54023a0aad9800580802ba3000558800c0801d230012c080360c6dbc0018256284001a1c495000460b5d04003201c600005a080067f00617c84687b0b5c01020800ddb03e738804008bff800360822e7300036c801a08002ab444268804608007ed0051b4800e081626b000310809c0e5d38000408051a1011190803c186f48007e088ed6f00006c80061da330000c080263500742880a80847ef9000348802a08004490037748030046adc000e15c698001248a25c00b21da15000120ba36c005c096ce5500001481d459e6f40006594560001c0800371193668804408005171293a0808218a95c02663f6610043e0816405001054807001d184000608015c11b9438809c080040984d0b08006b4ee5c004e08006b9005508807e23fcac003608cd9db000060803c0964a25000018802a,
  0x8000b508007c902279500aa08003fd0e05908094227b98001208004fd0e705480300908ac0006161208004a34aaac016e082f0ff000868805a08027530735d4805a087e3cb00002080280837f0001a0808a5f000ba48304080285100c1ec820a0800eb9001d4080ae17e1c4005c08007d30913fc80360230c0001203242c0066080142f0331f080120802fa50007c4801c080004f0800067105c850020088b34001c0800b290757ec801e080002b08003cb2592c1002a080efe1002874803827943c045a08508910000a8809808053fb0196d880100802239002418800e71f384001e0800925bc3560803a0800955ae729c803008269d100092480082efe340048039134005e7b201000625eb0a4017808001eb016944811c9883f401840f387c01b008003b901c6d4803e0800623a03120804008008f529a1e0800e0815fd90005ec807603a818002c247940007e147bd4000a034cb00062,
  0x25c4c001c08007d3004494801e0801051014538800e08201550003f480820fd3380030080001d080015d40846900840db480001a080008b08000f16324bd0004086a705000144815e07da5800420ff64c001008002cf05430c805a08001b10d93b08038080013944fd4080ae1af7ec00049833f40042080335f00466881344fb8900106080229100090c801a08038b700f0508070068cd0000883b6c00022080164f01c7f48038de0a6c006608001b712b5c0824c1eb6f8012a081f06900048c806e52c3880034080006b0674d0803c0816b17001e78805008023f3004c18810808063170005a8809608002830763b4806a08004cd192fa8801e2b6704001e08001a308002e7010ef100680837c450006a0812a08a144000cd8558c0008020a8c000c5e936c00060800209424280803408021350078d88066080276b01463480380808f15001fcc821008009a3547fac80f408139c900036c802a08003d7026280801e,
  0x859c8700013080063b026c001c026f64001408025bd0009ac804e2191e8000a08001b10122648014080be5b0049fc80364fb380004c79f8d800f873d018000608000ef08002f9010a9d00460807ded00fde0801414fc1801261935dc005e286fb0031e08016cf0077c484400800853031b5c800482f8cc009857cdcc00060800293d1c1d0800c08123650019e8801c086a600090080074b009b40801a21eddc0018080042d00938c80307c7d7c00460800251014bb080b6082fef10006c4802e082084300070880540808eff000c00806808021b30b7590807205c77c00241939540006080efad000748802204f29c0032080d4c5000b5080c008002c5068dd0802206d82400506b68ac01841b584400e603dad8001e080048b01eb9c802e08004fd004f8080861f3f0c00fa12bb80001e0800b0300168c807e080092f08f538803204ef140534,
  0x807d3b001cec8384081f83b00078c814409646d100000c8008080882100d3cc800a2a4770000e0800d796d56d48012d4e5100006080957500034c8042036b8001c008002cf01dd008378054c900002080163d0022fc80965f02a0004208b880500004c802a08000e508002e706ae290084080c88f000b0080340801a87175338801422d5f000180800bcb08c740800c9cf5180018082ae470004788010082255f00007880aa0634ac0046637338003c0800047225d80800203f43c000a0805903000918820a0811e870003e48270081126100039c801815428400c847cefc000c0a608400040817c0300015c801a080048b088c608030080010f21c800806a08e65b50000548410b8b86c000c0805e390034e4801608037f1038ad8800208004d50cbeb4809a080099b2b1850812608108df0000e48024262464005008015170011a480246cba1c00040800209464d54800e0800727031690801e080277f009a6c8042,
  0x800a39036dec801a08298cd00009880340800223008ac0803606135c01e608005f316e5b8804e09936c0068daea5c000c0442c4000a0802fdd00111080503a7770001008015c529b170805c08195010000b8800aa48a4c00440809f6d003b9c801e0fe1a0004608002e700ea2480fe08000b501b9e881720801c190c2fdc8068083d8c00ac08046d500297c84d61656e001500a9cc0001e0802983006adc8006080ad5d001748801c0801ce102b7408074773fd80012080228714939c80060802af1001238803c08006b91c07b08010080a4630041d0801e1800007b3cc04800e38fae8000a08003e5c430a4800608001750ee9c88038048968006608004c131910c804c0cf17401d00802d1d01782480100801f970186848024080005959dd44810a08043f10003e8800a0800d2d0ba7d4807a023660000a080015d01187480060801f85000900809c0e3ce800e00b9158004008010a5000f188042,
  0x2d37c00520800511030480801808000470800529037ef100620db014001c08276530007bc802a0801549016e00807408066b50002388072b202a400c0081f63300016c803c0c46c4004008044d701320c800c080708d00c51c801408002d7022b8c803a08024dd0050888018080015d369438803c02df60004e172e9c002c11aac4007e08000b36687d080222d404400120801df90553c8802a080229d003a8c8006539aa8004e19e144005a085ec25000048800c080263b001a4081ec08004cf003ac8822e23204402c6bac9800046087e7a900003c8134080145926004480ba08004c70689a8801201c65400280bf4fc002a92ed1000120800971119d0c805a0803469000858805c08e51c5000040800a0800c95204624801808024cd000b94804a08006830116388048080f02b000568805e08866b1000054803808004cf00572c8072084502f000308806a2a188400da4067c0019808018130fce90839a,
  0x658c80014081012700049080a60804bdf000834800c3dd7240048080181302a05480500800f5b0023448004080072700545480d208065e3005d3080b623977c0030080280d000784805208048f700582080022d98b4007608270370000f0804a080062b023c0c802403e65c00ca08000c1061140800c080030522dda880900800e6b15b8f8803e0800683079e1480227e34f8006c138510024e08004075e178c842a080061f08970082a8650110002e10000252d8fdc80180866d0d0000848006529728002409d35000204dbc90000a080028105756480020800a97b784988010080006b08003f5095809005401afd0003c0800af10121f88024080013d4b447080080800a930099e0800c08050b700098880fa2fb5fc004a83f9c0006a0800ae5168384800c2e9224004409e854001208086c5006e08804210fb2c001c08005f38af36c80745f6ec4019650f658004408038cf0010708696,
  0x8109db0005ac8042655830020c7f8b38007626f37c03aa08003290062688004400000398449080ba0800089080019115a1dd002a98992800080802231047ca8800ad290e400140800b2900259c80100e0cac001a0805ebb026228803acc7e6c00600ab7a4002613a97800820307440042080023b08004bd0075c100208b3300000c0fecd8000a2bca4c0030265aac002a15f2a000120ad37c00140800e174f7dec80120a8f10007008003a907869080ea9a1e2c00722fa9a80006080463d003024803c0769740080080137b279884801008000ef02b014803e080061f2a2ee8801c080146b17a240803c4367e800aa08485c01a8080015d03a8e4806208003b300d16080040800611109968804e3dec0c01c20da11800500800fad4eeba88292080022d08004a9006d75024e27864800c05d2d58001e03b20c003c08d25fb00004c8016,
  0x800641080096b00264d001a080175d12bff0803a081595b00165c80989204ec005ec96e700036bbddb4000c922a4c00383b52f400340800a7b144834801a08c6f65000020806a0804f7b0002dc8498080db2500021c80320802275099d188072082b03300021480100805dc700254480540a7299500000c80086fc904000a0784f8003c07e1b000f263b80400360801a2d1062a080100800b290140408014080060d02e35880ba080074f07b764803a023c1000020800ffd19ace480720800955002ac8807c0805e8b0016508060071eb000381a0360000c08816650000e8828005518801ac080015b0800223068511014408002a101d4888024080bee5003ca081e0067a2000d60801fd301b8f480240800c610f11948066062a6000120802d070b5e3c803c08003f100f4ec803e08059f502e9a880880ce0e800e00800869003c0880840801517002ff0803643690c00280800e59002514800608035bf012f18808a,
  0x802e1901c9c08034446bc800204993b80016080703300d5cc801e0806be1001050800e0800d6900a7248022d361d0047a03c4a4037e08001dfc1956080a80800095a32a5080665bf2cc000608061e10058f88068484028001c0801021002850803c2000003c57d0880200801b91000bf8803c04e880000612158c0036080044500ad68800a035b5c00120801709012cf0808409a8bcb00001880260807267001bbc802808003970047f480140f2f6c001e08038e100bb588048080013900b638800a08013c3005484805608001fdb9a4b8808406301000488795e000060804dfb00d43c804808003a101444c808a25019000ba080159700333480c4080f29300666c804407580c02d008002f500b4ac800c7150ac008e08057a900b6b8802008000892ac5c88006080e545001874801608005a700dda0801208008bd0084e4800c08005ab13998c804808000df080017b01f9a5009008000b302150480720804a7d0050708006,
  0x803cb5005914811a080077902d458804c08005293525008018084cf910003f0801a0804c1b01156c80040800e210f90b48074050294005a1ed9a8009402055000060d425c007e4c8df8000c120c90006c08002f508003a10218b9027e08041f30009bc805408015370be51c80ee171588011c05cf2001c81b9e5000a0766fb000180800989703fe0801e0801feb00573c8012080130701f740808a041c1c002c0c9d94000a0818f950009c0803808001850800469022331003c63c9c80054080275f0141d080a00803daf002bb08074077948007807c3a801061a5b9c03089586cc00400800fb30080dc8012a781b80050080457d00f66880160904051000054800608000350a8f00814c0802d4d032c0882cab3818c01960809fe5001e7880084e5e48001807e9980016b10edc004408635050000ec806a08000bf04e1e080320238dc0018080230b000f448006,
  0x80376100463880142e0010002201bbc4000608001d30347408056042ae4006a1953c00020080004f08002950a3f01010209ef0c000403e13c001a080ac4f007940801611024400b41ef98400420801619000b288048080042701a38880aa0803e3300229c800c080136900362c8114080116302ec1c857a08263cf000690820a025aac001a08d9541000068804008bacdf00001880964f77cc006003462c001e7cc1a000386ce3300006080030502d3ac800c0803ec5001c4c804e12575000300800ffb0010108006051cbc00be0800257135408805608017a500107c8040086ca490000cc80085d48d4002e0234f0002c01faf8005218177c01200805ddd00b40c8002080003d1ab69081c21a91ac019605fa00000838f1700018080d62d001ac080a808001990ca990810614a8f401be0800e170013e8805e080363100fe04805c01d53401d4,
  0x8079570046c880140f79400040080015b1116c08078027c30006c0ab5580002072644004208001b708001cf009fb10022275a0c003c08018851448dc805a05ec80003c122f5800c8dad6c800040800043378510803c87fcd800023a35f4013e4dfd08001008074a700373885580806a69005748815c08005930bcf7080b4080030500c648805008000c5051158804e100001db3166480060803841000ac0803c083ddf9000088806408052eb0252008068086801b000110806017ff300024130df8003a0800a9f2063348032080610f00427080340c63180062019e440034147774001476d11c00780801bbf005a6480d042272400068764f8001a04827400ca08002e74a163080623f0a0c021a0803e0501c5a8851e04085c00ba08062ad0210888094080092502cd6080380809287000ad08028082b43b000660801a028cdc001c52d70c007e,
  0x801655062ea4802078628c02c40849f970000d480be08024cd0262088006097794000e4a7230001e0e5e04002a1748200028082a7df000270801e080077310e4a48060da9f940090080028d00900c800e080057700afa8811808004930a17a882ac08002b30094b08056080dc9d00040c8160083d3810000b480500800d8d001c0c8048082a6770004b4819608000c10a150880980800dc70020a8801603be8c004408008710c7a74801c086c01d00006c80844df9f4001e1e3d6801b2ae467c001208271a9000560802e5318f4002a07e090004456409800100ceda800060a93bc002a2c1c48001a0844e7f00022c801612955800aa080052f0051048162028ab0059e0d31ac00ce0800f4f35f4e880600800251096448801208004cdcff0a4801627e08800360a68fc007a08000df080018d0583b9001c080268f00efd080060801a210029648068312bb40016,
  0xd9f540016085f6ed00004880ea0800047100008b1026cd00b40800191080028d00906d023a08006470098e8802c080079dc58ae080122a810401120800a8510e2b8805a0fb58c00921430c00028080024108004d5008bb1001408005e7107728806c3d28f0007008022a300de3080b40a5528000e0801af3002714803c6ea3a400d018684c015e08002ab0800359026699005a01bb3c0148080a4b900030c83060580f8001e1f31f4004a0804679000f9880a2100000b3cadfc8012080022d091c70801e21171400ba08004691275808018060970007c4225f8009c073f20003808021fb00155080040801727001c088014087e4fd000080805e09eacc007824588c004413ac54000c158c3c00ee0800fd160a6f88356083027b0003a4800408040df00d974807a0a4a10001e0740cc002a0808225002c2080a6134e5c00d4ca46bc006cd44e8400180814cff0005ec8064,
  0x800097018368802e0803029005ba480720809bb7001968814a0fe85c001808004cd4b3744819e080009d07d268811a024a44005001c03c039601c588001c080042500e6a080c0082d86f0000608024199368001a0a177c00040432fc00aa02c428001608020ef146a54806e3d8380001c02bd5800323a849c000a080067f0091b080d408006ad005168803a08081af000774800e0800c0701a938802a0833817000184800a04d5b0000e06596c00368e88a8004c07a7f0007831692000900800115018900800c05c68800740800ed1002800800a05670c00f84502bc016c080706301ddfc803c3e44a4001e3f747000c87641e0019c080095f00187883020fa6e4005a083e6a10000b0804c080003b0f6e2880f008001c950d138801209695d900000c802008003d1004024804e5588a80066080139f017b24800a08038a70110588002,
  0x163f2000240809e5f000fa880020803259022a24800c0806689001abc80ba045e08001808017a5000a88800a09abc8100000c80263e5be800346dfcb0001a08068ed002af4801008156bf0009b4803608092410030f0802c067298001e0816fa900047c81986af16c01243965c4018e092587500002880de02269c04f235927800244000002d32fdac0362233fc001602acd800300801d7b0db348802a080015d149b8c8012220ad0005c5b2958003408001614fa610803e070a54001e0800d810038988036555eb40016080051b02e4a0801232384400840675840008080005908001672f5acd002208068630022e080300369c0000c01f93800021201cc00360824cef0001288016083c62f00003c80c608005bf011a00800c08029a103b8f8800828f9a80040080052f0049c880060805ba3008274800e08001c1088b5080ac0805a1f008e9880da080acab00176c8066,
  0x5d5bbc002408015670021cc805a165a3800384e86f8000a08424c002c1d99240022d82088002c0819f4f00088080281e1f500074026c98005e08008a50d356c80e617f9c000420800d2b00a5c480720830b41000968806c3b03800624369748019608005f3007bb480ae080002f080009d07b5d1003c0800f07000fd8800663fb1c006608096a1000960802608016eb00e5b4802a173cc000360801e070041bc801808030fb00ac4c80165adae8004403389000101f4f1000720800185080061101b7a5002a68c748004a080914f00395c803c2571f4007608013f9005ca08012084d513000294803e082b60f00008081cc0812077001ae8842c080759100195080443450c800280ce598003611a27c000608004a900b4c080380800f6b0052f0801e0803ec900523c80f60af348018a0801e4d00167480421f21b000c801d3800058080026b080078b006d510018,
  0x2063cc0022080062b007f98800e07da7c000c16db7c0046081db0700007880bcc78290000c0802777001298806c08dc15f00004081ea080075100a34481640ea53c05c208034970271208066700fbc005c75e58400489d95bc002203dc38000248515c001817e2f4000a0d4b800078d3cf50009208000ad031934801608005db019440802a1aa60c001e093a6030000308008080110b0043a080120800305080064700bb95000402fd24004221b5b000120800d0f0118ec8024080755f00da7c804408018f51fe97c80480806fcb00077c8024080fadf0055648028080007f080011501cb9d000208006fd4390d080760c498c0068227f5c04de01dda802660293cc001804f9b4000608027b30008f0802408001a30c7df8800c080dd9b004490803a080017b0632f480f0080296f001be48072040968005408017b90162308086813f8c0030080023b01408c8058,
  0x8020a100152c810e0803481019f0080364c1adc007c089fdc000e0800a3d2cc78087fe03a4a400ae08000d31927488016080e125000d74805408c4f91000054803c06bb74000c04d88c000c080d0690006e4803008001df469d1c80180bf10c003c080008315933c80120801cb51d2f80806c080215f0034f8800e0293bc00121551c80024080075700526080dc080e749000f1880aa080b5670005bc802a08003591aeb40803c07ded8003c383a10004009e0d000603387900480081372900033082b4048638001c091ad0002a080002f064614801208001b708002a50753190002080028306b8fc803008024bb00146c8058080059314cf1c8072c97f80004258e0e400200819f21000164800c2b508c00dc0800e3b2123f4802c105c2c0022cfa65000261c9274004808158ad000d9c801207b430003c0c93880048046f480016080232f00129c8038,
  0x6e824000c110344004e42cbf000f02f65d000240aa9f1700000883de08006cd044aec80e20816cc700094880140806f83011680800a080151f000fcc8086026c60000a0800d3f0c9bac80200802e010103c4800a0800b1b06e7a8800e080228700074c803c09515c0006090ab6300002880286847c80026081673900086c8028080d45f00339c80540801c8d00399c80061ed66800540807fed0012f0801493eae80166080002f0c1fd4822a06a6780040113ec800b4080184d0296a080180800035063ff0803808033b904a440800c08593b10000c8804808001eb234b08808e8e3c2c04a6080025960ef90807c08001678ce96880200804205057c88800c0807e0000c080aa4d0012288006026e94003408077410006b48020282f4c001c20205c002654c77000be08155b9000b0480120e3f70008c08051a3000ea880181ea538001607da9c00420800223140f28806e,
  0x80a7ed00a758823a53dcfc024c08032f900702c82c0a5608c002808037f30032ac804e08004274e822080140bfb58000408003df004230801a0800a8b00373c801808008e904455480463db0c0003202c4c40006080003d0800053193f71001e3e97d40004035acc002c081538b00211c80a60801e8f003ee8801a081ec4700008c80220802b330599d0803c080013300f288806cc5a6600014ca9d48001201cebc001e083b30f0002a8801e11d58c005408037f70031e480303e6d44006020ce7c03f4080efad0001a48014080008908002cf063c7d00340803c5b002d848026080503500091081540800fb3040b788096407b44000e08000710c83e0801eadb55c000a0a557000180813f99000420806008045c7012ae080240800e4b007698803608003f1036a1480080806c590032bc806a0816255001098840208286af000774802c08417b30000bc80220802eeb09ddb88008083c4d9000208800c08004070800821003941001e,
  0x2b8d80026577d44000c03953c00100800259521f4c803608211870000d880142cb09001f03db6300006083bd250001d4803c957ec4003246be180028080010d082d888006083de1d00030c801405044c001808543eb0001fc8006412648003c3025f0001c08029d700b23880b403639000b60805b2b01d7f4830404db2c00ba099108900001881140800cb957c90080240801871001ab8801e08012cd011904801e025bc0005a080e3830017ac80362e09e0019ec1e96c002022f5c400182c1914001009a86c00440802e85004904802a08000b508003a1081a890066080076103818c801c085c8c0026035738004808029bf001fb88022042204004208044d7012ed0812608053e900149480420809275000f00800e0d3304001ecadd3800120802da903967c800c867a4c002e9a85d0005c01f7c800c008027550646288100,
  0xad44800480da2080024100004f18fe70806608007570705fc80321bb8c00010a7b9200006146064002403fe1c002003fbd4015a643c0800380800335033178803a080099b01314c803897a4740064549eac007a082c405000118801288f574000c0800751004eac8018080169f01450c80ee6e80800006048bf4001e08fdd8002ad9056c005a01f1d0026008002831acd70814402aba80430080078d0069a880d838f74800180800a97005fb8806c080018d00fbd0800608e374000208025970170c080180802bbd0038b0807e02c5c4000c087326b0001dc801c1ccb54001452347400760756f00002080009708001910d717d00340450b4003c0800e1d0154ec801a0882b41000088801605274c003e093f47b000010800c08b7aab0000b880580827b3f0000a8814c65b15006703942900014084cfb100038880a0,
  0x8000a70471c0800c021d68002c27fad0005e0800397b4b72480600801b9104cc14801e083ae11000108805402f070003202b33c00042daaf400380c6c5c00481c21040022608940008c080c24d0060988382082646d00033c811008002330ed12480042d063c001e0830af90006c080180800ae530b8b080604589d0001a01fc64002202c1a8000c0800b8d191f408068dda290002e08017bf12c5dc801808b56c009049f34400960262380020080c5410016a881900800233016ff880840800b5747d3908026985b340058080001709d554803208003d77173d0812c08012af0071c880340301b0004e080016f722484804208010e7001fb0806202bc6c00062cf2a0000a0802467020c34800e06fe90001e458804059e1324c801521cb334002a03ef8000d256a0a4003c6520ac0070449e44001e,
  0x8000e53588e8801c7884f00012043bfc006c0805855024b0480060802da9020ad8806c08007270161d080740800a3100266880066eab240078080087100930480461a9b200008065e9000f0080862f007cf0803c08094e100de38803408002dd1b4c5080a40809a4b000278817e03c5dc016a1584c801c07f366800e4080e683001530805629411c007608275090002e880082635b8004e0803ad50323248018080011b034f3c830407cee4007208005a7002b508056776684009c08006b9046f3c800a14a618004a08001d3097c4c80222161800050080017b0925a080180803bd1003af0802403ed08000a08007e13a50cc801a08011450051a0801e0801f7b001954803008003df10206480460804bdf00079880560871af1000134801001ecb400360806d4f017f40824e0804fbb002b7c83d8081a81b000e0c80460832bcd000048802608774ef0000648096dd6170001c756858003c,
  0x800095080058101b06d00123c9c480042080042500759c8006788ef8002a1981d4002a08026cb002dc0803008002f91108e080480821fe90003308038080009d08001070e57e1003a0804a7d003eac809c083fab70004d4801a25df00012a73221c05be0800b6501c3b080aa035b04000a0800233033198809c0ae93000140801741000fe880127fe23c00344abd7c00bc052e9400600b513c0028027774005608013f30fdb5880069e960c000c080109d000d6c808e239118001828e2e80020080386f0563d880040360300008037ea0001608011270071648012025bf0000210000bf16efbc806a086d10b0000788032080478301113480220800071080026b12c8d100e60445cc00fa05ff70003c0800d2d0233588008086976f000038802a06dedc006c9b4af4018c0800a39004ff480b40cde07500000482320800eb1016c38805a0800da301415480c009cd44030e,
  0x51a76800520801d99041b74801208007c3068580801e0807c730078248002032240006a086a6d300012c802a097d28001e080036dca779c802a7525f8007e028e9c002a08011d7016d88802a08168110019ec80720800515039f00802c08031430029f883b40800fbb02b340801c1254d80048060b58004e0800b8d00582c800608001f717c1f080120989c4003c097f85700000c80020ce5f0001c08004b1007e78800623fff4009608000530cbc40801a080016f0800265081afd004608003f5012f00801e080a05b004bcc80600800ddb08459480f09fc3240012080201d053a008018081a3b90003f0802a030fe4006e08119a5000c20802408001a5011dc882ec2a6a800036080016f00c66c80200804fcf001ef4801c0820a1900063c80200363ec0042026368002a080007f8ce9f4804208000e3012400805a0802681002b9c801e44a410000a0b39640074080b05300039481327c4a70000a,
  0x2deee0010a20b28c001c080a7150005c4800c01c944000e080020900efe08012080059905cb3c80ba3949d8001808217e7000428801c080002508001a540db2100501a1580004608002f5cffc24c0ae035d4801da080204701cdac80c83c8fb400641659fc03980800cfb22ffdc8004080044501d5d4801208063670002d0800215eabc00160800abd395a00800e08003cb0fa6c480d8081591300234482ee3bccf800120806785000ac48096082ff57000aa8803c723b30004e1a51e40034080021d007dac8012086a781000078804e7ec6fc004a0800119080025f00f749001008016691f8f7880062b79dc00420804061021228810e0f29f4000208037df007a78804614cf0400060806bff00ff90801808112b7001260802a7f94940038083fb690003d4842601c0f000480802f110007008054da7098003430000059c9ab0806c080f5db000f48802a080013908a354800c026d840032,
  0xeaaf800ce08001d3013c84801c04902c0020025ffc01661ce978004e0800aa9059b148030022f5c003e0807e79000cd0801808001a51d3a40c02e080006708000c542d0ed003208003050e1a00806c0801e0b000958805e080037732628c80da0803cdf001a68804080e728000664e54c00fe080232910c6d0818c08000430ad7c8839a02412c00d80ac5f4b00000c8032080116f3e94d0804c6aa3b80092082bfd30005b4805810ef24001e19fd88006e08041cb0009a480540b6f5c001628b64800a41cfa30007c092060d0000488032c7f2ac0066042398028008033b90159a8800e08000f101082c80160800e9b0459c08066080da0900129c807a187f00002e083892700021c81ee039d8802f808003d7005328809248b26400160809b510013f8801e08031db007c8c80500802777021cec800a08001d3080026500bfe9001403e7d0001e4738f400b41cd5340016,
  0x97f080066080f6050004ec80483b40cc001a080ab71000658807032e5d8004a2ff85400240a0dd40058174d440072065ef803f85fd538002a0804d51001e64801e0803899000e38801808003f5522e0880400800d4f0057d88018ce25a800140f52f0004c0469c8000c080230907a940803e0aa2cc020408116410013cc829814403c000cb7650400361fc87800860c0d8e7000004803c330814001e348688000c0800cf704225080180802e2d05e28080340800ab5022128803c08067cd003de0803e0801ddb00f8e4801e305c18002808001cf015fa8801e07dd5400381650dc001e24fad000fc0800b230d9468804e19a84c00660800dd3043c108052b8e4ec00c0080064116b5048686085c46b0001a0802407a378008e0aafe5d00000c80144177fc00160800cf1011748802c02a77000460689c4001e,
  0x180000b37f764803204290803f008034c900903880ae0800fb5023f9c8010499d6400326bf3c800c093d5680082080033700a50c80380800df30039dc80280944640086be556804ba0a5a2c00060902580024032670003c097ff8006e02c824000608135a9004150800a08043f100065480120800259011a1880180801a890138d880420800649016c14800e56199800580800241011148808c080f23b00014081cc0a0938009e08959c0022032b98002a1c068c007e0800a610fbfb8804a080c99d0016dc80b80819955000714802008071cb00d264800a080016108006a100ac81000e0c24b5b000004800401ff4400240f444c00bc05ad9c02468b24d0007c082f38008c080eb01004f0080060800445142574804208003cb080062f007851000a08015c500f21c80ae080007f068d00802408000531b5508802c69aa60009a0800095080017f039655003e0801f7500389082ec,
  0x1988e000460802a650060548008039fdc002a0800dab082870805e08015650549cc8026033908002e08028ed00a3a48020771adc007608000ad1232a08048080c3e30013b081f80800e2703f7e080540800b990022c88014080085300ea70802a086b897000154805e9cc2400086335c740022154a70000c0801fe1000f18803849c5c8005a0275ec005a0802b99032780819e08017d5078f44804602cd18006e0800d010026ec827406af74000c080030500f51c80500c3890d000004806c551bcc00060801d090623f8804c0825c000f60a1ff400e6080799300458880a2080010703284c8046c49638012e7d7cd400a004764c0080038efc001c08014e720b764806c0800c619f5904803c131f4c009c20abdc00240802443090eac807208042e301d7f0804a080831b00058480160809a1b000ff080501e82f00012030e0c000608015cd003a60803a,
  0x800c31789aec846208003f1c0bce8806e080316d01d714802e08390a900009080b604a8e4003008024c5001b7c803c22fc64000a07f81800240810bbb0044d0804e21b91c00d408000c109b5fc810808000d3021b6c80245edbe40130080c59b00054c804a08001df1941e080121825cc0022080d1570001388062950c5c000a50c1600008080467f017b1080580800e1d001b60800e080bd1900121c812c0809c110056d480d008001750263f482240800923001a9c840c041ea4001e30d5f00006081520b001644802a08008f9049b9080142f5ad8001208014bd00265c80041aa684001208013c315b718807a080026500901c803a084de550000308044296a58001e0863e4001c0801393016fa4801a03fdc0001c1392480008080722f0157e880f408013910b9d3081ac0836a090005988174080065503157081360800335049a4c83000950b6500000c8024222e9400180581340026,
  0x23cac002a1e843000080800bcf31de6080240813d9b0000f88054092b7730000108084080983b000208801c030e100006027f6c0132080016771340080d22b578c000e469f400036081199b002ca48054241fac003c0804a890278a4804e0830f790002a880584190e8000e080151f001474802a0ca31801a40a823002ac080089b2e8c28802a080723b019834803c12a7b400b2023538003e0800c0b019e7480544face40022b71440000602d3cc003608001b7059f288048080955d004d58803608027b30006e4802c0802beb00061c80ea02dd6001f00800287013d40803e9e55ac00220802ea5001080808a080139d06a9ec801e503af000080800fb303e4e080160805b790009cc801e832ab80008080013908001a30b489900041c22a00038081271500451080360801a7b00089c802e29d5880030080074b036ca8805a080214908058c80546451740210,
  0x8778b5000104801205c18001360801609014b4481dc08082f90072ac8442036978016e05193c006e0800067080016103aca1001e08000253d3bdc80480907b4002a0817e5b00010080a808102f5000130801c08b3c6b000078802a081801300018c802a034290000808003d700a04080600800b23002000800402cfe8000641ad2c000c080095901fb6c800c0801115002424806e08037a9000b608046080ab5b0002f48084080a88f00054c81021a1d680434c5f660002408012b31dc438810c81ca80003801ec50000c080d70b007238802208001df02402480064c7d18000808156a70000f88054230f30005808080f50083408026084d5e70000ac8018086fafd0000a4800c0805d3d00c1c48042024298009608000670b65e4805408008ad05f5f480d68992f800aa020aa40034060edc003625158001282b651000f46ff9180150080017f0aefd880c60599f4030c,
  0x8bc140002080017f0162e880a608002390159b4802c26e64c004c06cda4003603dbc000540800d690102a880480804339000d98819e0a91ac003c0800bf50048b480260800d8d0051f8803c0568f00034da92c80038080095f00d7c8800c08001af009f2080060804b0b0010b48036116e48015a0829dd100011480c008005cf00b43c835a08011450084c08312bbf95c0008081b5d700038c80122e3628003c0828ae7000af08004080352d00fd08803210f3940036080307d000ef8800608013930223048060080432704a68c8004080153d00bc1c80c20bb54001420e2e3c00200800ceb003f7c804208038570020d880100801ef70010c8806008000c5052f08809e0885e9700007480040802831000a5c809208005b3083a10800c5ecb08008a1b69a4006608000b5080018511a149005218aa1c00121306500014080002b08000c10c9ec900340616e000080804dd70104508018080b17f002de0807e,
  0x82d6b50005b0806008007c9024590802208043c7039edc806e0a16cf100001080d211caf4018438289c00060801003003c48800c080122b0050a080980d69f0004208006d901130c81300802173060b3482d80802ee704c1bc822e026680002408004c103b938803a0f296400420dd4c0002008000ad08c00080180853267000250805e962f0400c0083e40100012c805008022250211c4802808016390aa7e4804a1009100030817af0001207eeb4000405ab4c00120819f43000420806e0620b4002e080b96300a5a881b0080077901d178800208003a1016214839a0d1af003d40b28f801c00801cf904c5a8800608010a300273c803ec02920000c290f98003c0805029032bf0804c0877fe9000138802c08010b10f2b60801205cb34001808031c70019c480100a2ef4000e02b1f0005e08008270028bc802c081f29b001264801208000ef92a1a8800a0b5284000c,
  0x8011f50060e48026755d5000040765d8001e080035b2029bc804408003b9007844801008834b500009c800c5b791c00300800fd31f9854804208000e9080024b049ff9009e0800a753bf224805a6f24b8015c12c820028208004c7008fec838e0be6800012b6673c0032080099b0293d8800a0808cab0006cc806c0807f6100711c801a181f88003c47e4e0003608251e7000ac480241435dc024c0ad954000a080020b03ae00803c0801edd008178804e08001f310200c805c0800907002014801c087ddd300003c800c08316630000cc800608000e502407880860a3064004e3c2d50002805226000540802ce1000cd8804208006f791d19c80300800e7100a4dc80d20800043b16a5085880802a970cf5a080440804d9b004c888024772e70000c08003b92c49f88064067e3000aa31863400840806ebf000fec804c08000530800191099b1d002a0821cfd0008e8800c08000bf014250801208001df012264800e,
  0x80663b0003fc80c808006ad0fbc0c806c1d771c00d81c79d4002e08584b300007880020800c5f0015ac844e0455b8016e0800167080017b07b445016a0800a8b001bc8804608000c5c49a1c8084080c029000354800888919c002e08006170041b8811a0800119080016f0a887d004e01c428008c0287f000220801e6d08af6c806e080a1ad008a10806008045d9013d50803401c548001405884000360801dc5004c1c802415f734005478b81c000408075bb00135c800c170bec00861906d800880804db3039be880f2083c24d0003a4826408011ef001d5c8366206c90002872e9a0013208005ab003624801208000c5300e28800c08089630003c08096081a0ad001464808a817500009008002870f00608042080001d08002570ce8a5004a0a6d6800346da0a0003208000f10120948042067048000a485544003e03410800a62cbf2c00380207a400120807d450006088046,
  0x8005fb43b0e08078080681700ecb0814208006850084e4801808009850b1bf48024082c61b0002948078080547100adac82422fea00008e0805e750015cc803e08002930800347014a5900302b9238003c0270b00036a082d40028080015b08002d700a74d007208840b300009080387ad9800280080003d05dd80815008001f33058e0806c0843c9900019880a41cb2c00012a461f400540843301000224804208003136803308070046590003c21aab800da0804c0700044c80be56209800680806dcf018968800608c827300006480c6ae2780004608003fb003dbc810e08d9087000048820a0824c050000b4801809b124008a08004cf021780803e086ff4700002c80a802fe3c00f60520b80136078a4402048c465400c20800de501dd10801608012df00344480261be938005423b1f0001608072c7000204801408019b100523480ba08c8d5300002880169eeb3c000608a861d000030802a,
  0x3e6900030108bf000040804ea1002838803208223ed001444803c08003df008324804608008154c51e0806208025f902e6fc8184080042d01e30c80c604e97800980800a63052cd8826a0d24540174044b4c0054088e01f00002c803c08011830256cc80100801d3500201c803208610ed000028808208207410005dc801808094090026dc801808fe2c006608000b50205f880660800241319704801e245100002008091f30005c0807802c69000900ebf300162080e1cb0002ec826e0bdf90004e028554001403ed0400460809f230006c080420801471014d54802a080085d0e62f880301c71a8002a08328550000b4801e805db8002a074d54003e2fea0801300800d87001b7883fe080149907b6ec80ac02c36400080801bd700143c808403c1ac001602f550001a08bc2cf00001480040801d7500117c801a080006108000b5162ec1000410ff380024080051b0040b08008,
  0x4a876c0022ade84803a823eba8000801f538002408064ab0002c0803601a3bc0088081f85900015c805405fb8c009e080076d0037a08012080036d04ee84804c04b39c008c0c701eb00000480960800af300c92080187c35b0002e0800dc9025fa4800814caa40030d80cd4029201b9c000f208004b1b19964800a1ec5580054062be0000ed09b4400ac080247d017b7480e608000b33f8fe081fe0804ded00062c80844ea58c00b2484ba8009008003fd00b4d880141883900090024550000408e3c170000188156081967500009c8018080fc410008c480680235c401cc083005b0003cc804e7d2788003c93c8d0004a08259d90001948054080327700b42c81326c2bd0014e04632c01bc039ccc008c022c34001629b458001e0345cc0024080b22d00819c807a39c940002e049af4013a,
  0x1d730000e959794001208ffce3000050801c081684d002e08805a37b6b40056080044f0338688010bc59f800441a9930004c09180df000018802c08007bb08d5c080180800a1f0267d080121e817400300c36ac000c080074b01eb548040080166f01afdc83420802f4d045f30801e03c3b400024e2ff00052524d3c00e44cc5fc055e248fe80012d3fb840014098984000c088e56d00001c8006080016f02d1b8800c0800313022a00803006586000480802861001e108010080035f062af080420804bdf0042e480380800427080067f0039bd404e0824c370001608016080028d021ad4800e065188003a080201b002afc807a06745000ba080008953159c801208004a90d5128809c0800599080063d00332100047ced9800d408647000120888b9d0000a48096080128f00ee6081180800d13031d10807e0801da707fadc80680800a7f00e2ac8064081454500027c803208278cf0001888006,
  0xa9f50c000c9aa9ac004408027e3001fac80fc27946c007284a7a80208080001d080001f4248a90050080972b00a8888558085a38006a0800c89018ffc80506292b40006c73388006008000c70a32c88052ddf63400600d21bc001408010c9017aa4804008000f100fe648038057d04001008000df0582e480121d16a8002448dd10005c080501d002008801e08011392b6de4805a9036980040081093d0006488012080116f00cfcc8006081267f004878801801e2e8006e03d94c00c408000a708000b533cccd003e0801ba70013888016034e0c0038083235d00056c801e04e290005208000490b816483f6080224b02d2a08012aea6ec0050082674f000074801004afdc0006080024b08002810098710012080e1350002f48042080a111000a3881640829503000200845407a0b800322f075c004e0800bb702172880220360b40008080472900ecfc804e037d98001c,
  0x8d1b3300002c806a0bad2002ae01de5402ce0803e770014888002080207700b0b4809a08002e701b390800610b8340042080047f009060800e0b52c4003c080037191f90c801860b674004c0809e5300093c8044080122900c7e4801e080010d304c408288945c50007208036310054bc807c080016708001a300c93d00a40817041001ce480120801ead043e68806402c2e000680800065034a90805a08003d70cd5a48010080028700e5748014081a0cb0005b4802a73d900002803af50001e1f779c00a2747690044aca02e4015c08002650facbc80ea080325906e25081dc317b58002a68850400280b5e8400061720380024080007f08e0e0809e97c67c0030158fec00822e4640001208000fb38ebb4800e080c917000380805a0804ee9003734808a35a9580040412668000e0800dc906c88480240e63e400180827be70000ec800abdee50001e,
  0x80025701fa1c80e60800ad9002f98839008024af00077880ae0812f170010b4802e09af50001e02814c00a483f71c00720857fc70002d8830408c2e00038643750003a08002a104784480060800277ce5dd0802c080052915ef9880160800d3f01efb48036081180002c03c458000a080625100474c80020808b130014f080180800139bba4a0801cbb50d80030080521b01de98800c02b770008408006d3b512f881cac7885c00e8080a8b5000ccc803602953800fc08000894e1ce0803c0800d1f03b358805c08010a3331790801e,
]

theorem S0 : RSFrame.seg 52999888000000 52999888997182 0x410400000110500114000114100000414410014410104104000000110104110004144140545004045044510105504405114151045100000054411504105441010141101014015154410104501414144501140410004104140441100014044440505515044114101144514041140140104011415154100400014411100151544500004154411105014040144151404115145004144144155444055150140105545105505545155055055155415145415555405555545515155555555541555555155555155145445115551155115155155144545555545555555155545545555155545555555455555545555545511545555555555555455515555555155545545515155145145554555155554545544555145555545115555155555550505555555555555505515555115454555511545155555545155555155555504555155555555545555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999887991808 0x0 D0 7625 = true := by decide +kernel

theorem F : RSFrame.finOK 52999888000000 52999889000000 52999888997182 0x410400000110500114000114100000414410014410104104000000110104110004144140545004045044510105504405114151045100000054411504105441010141101014015154410104501414144501140410004104140441100014044440505515044114101144514041140140104011415154100400014411100151544500004154411105014040144151404115145004144144155444055150140105545105505545155055055155415145415555405555545515155555555541555555155555155145445115551155115155155144545555545555555155545545555155545555555455555545555545511545555555555555455515555555155545545515155145145554555155554545544555145555545115555155555550505555555555555505515555115454555511545155555545155555155555504555155555555545555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999888 * 1000000 ≤ n → n < 52999889 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999888000000 52999887991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999888 <= b) (hhi : b < 52999889) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999888 52999889 RSData.cov b hb hlo hhi
