-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999655
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:16.94357+00:00
-- url     : https://prove2.me/submissions/fa1b3c54-3bae-4d49-b14e-702cd417ac5e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999655. Every even n in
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
  0x805297007bdc82c208001f708002870731410026080b983005764800a05fca000200801271006d608048080c91100097080100800dc7351210802403c858000e082c5cf0002b480607c33ac00040800fb3047634805403576c001a0832b800d80807dbf003a1880a8049798000a0818c3500063c808a0806e15000b40804e54aa9405663abda801980801a7b011168800a080792500078c802c0801c9902561c8016080818900117080248e1fe80080084219d0000b880400801c330fa518804812cd380060026c28002a080023302e49480065aea780086020dc40034080051500494480bcbc7694008845639c001a082fb1f0001a8800a0801247044364800608017f30061f88002080517900032c802e08001b101834880240805b0f0164a08060080008bc5efe0804808005b3a873b0803008a57000080800de704b5e08024080c7a50032a88028084c8df0001388030080017511b5d8812c080cc59000cf0960c,
  0x1d0804002e0809521000d08807807d68801f408004e10047c0800608089db00206c8094b08e3c003e80c87000040203e8007e196af40062028cd8008e0801f3900ad3481da080bdcd0029e88062080097100d6cc8184080092586f84482640947749000024804806000c00180800a1300acec8014080be750064348018ba943400240ea4dc001008000e50373ec8060080b173001b6c810e0800e3b1008d88014080007f080064101cca1002816d37000080800611013180807e08003a11bae44803008034ff0023e4803a74a630007addd5d400c60bf9f0028c08003ad04cff880740807063000c708090080033b2d971083780802f0903c0a0802a08003479bce84801c083677b00012c800c08005510daae480788a5a6c001a1a10980034080002f0800043341bb100480800cf14ec7e0803c0bfe38002a08006b900260480a44a45a4004c0933183000024804a080002911aa60802e0803b4500078c8140,
  0x803f3d000eac800c08000ad0f2d3c80548e3c74000edc6c000034080005308000591f38a901265957ac00260801f99005300801008314a5000120800210fedc001c0762cc0006080022d9988f880600858433000078801e02916c000e0812d9100368080220800d3d00276c807e08005ad13d7c0801e0800191073b24804e0815ee9000498800c08001c100d7108090591ab000322927d400047eb2d40026313aa8076c0d782001f84f5bd0000e08008510564ac803c02e2c4000605c8300046080013931cc44801208023a7005ee0801a091f1ad000044800a0800ffb07f6f8801e1a2b84001808005bf03eb8c80560808a41009a00804c085b0eb0002b8800808012b30021088042080509300031c805408014b100301c804622c3e0002a0d5dec00148685f40090080055705a46c813849b13c017208024af004dd08020847cd000241a7988005408000c708003fd0168810006,
  0x8013c30ca058803c07ce700022080023b044d3c80da06824800240de95000528c1edc000206a9e80042aed6c400720801d2300c98082aa08000fb24b55c802c0d117400220800167080050300a71100a294b4bc05c48787b4000c080821500c99c805001f2dc00a833ff7c007663e7300006b2de4400062351b8002c081328f0039e08024080004308000670cc539000a9223a40084080b53f00528c80121b0af80014080632f027bf0801201f80400a2033608003c0802c390bccf0803008004450087d0800c0fcc88002829f65800120803c4f00ebd4801a01f55000601048700138080222b006880852808004cf00b0b0802e080012508001c9109d7d024e080033d8431a8800408006bb0239d0801208364550000b4800808031190051d4801608016752ad41080bc1f81e80006080d21700686c80220800301005448800c08024410013b0806c22b6a8001e,
  0x80f7e7000b1480128b90c00004080015d08001cf10a7a900800a281800100ca038007a080222500ce2c80340804ea10028d480029226e80028130968004a08003730231dc80040801a6b0c6414802a0e002800140a3ab0001264a63c001c08007ed0770c48066080ede30004f881d4080110500a500803e03f9c4018c3a1edc002e08ba08900003083c60800355019e9c8230089a1c005803132c0020581aec005a0800853007580802a0801e890007b4808e518bb0001208006b9007b3c8002081698d0002c88006077a4c001208009050053c880700801a03019398800c08438250000c080322a6c0400306fb68400361688300018a19a20008201b204003c0800137080027702b40501a09ee84c04000f2de4007e2668c8002408001511c03e0802a081549300015c801a08016a904e0f880280824cfb001008800e4ff73c000a0293b80008,
  0x5bf50003826e58000d208008dd0dd7348072080091d01b6c8800426f13001820967b1500001c801008009e30b034c800209fea9700000880104f8e58000c0800dd3015450805473c6080008054608003c860960001c081ed13000168812e063464033023bb5c01cc0813b49000aa4802a080008b039a8080140804681001108803008004c7024c0880040802a890b0730800c080659301f1e88024c4fb30003e07d77400640803cb50005948002109dd8004e084a26f0000348082080122b015dc880061c17e4005402be3c022e08001c100b3888030766f98002c0800dc70021e0801208063770052e4800c068adc000c6e19c400d0060f6c0006080010d03a560824008037750025e082cc080024114f48882dc5bc4f00010081e3b50001b0801a4ca38c00242863240018255ac40006089e74f00002880121863dc000404410c0014,
  0x80b0cf00a490804c083c1e10004c8800c08000ad04c680806e081fe470002bc80522d060000060819259000b4c809608001910148c88276080065501e15c80f24b6158001e08012b300404c8046080029588c4d0803e08003d702af2c80f60807a5f0093e88150195b480058aab5d8007808004cd7c48c881dc080815f00287080fa097690500000c80de0826e0002a08009f50071dc80260800db703cc80804008020e70012008024d28ef8004a080052701447c800a0800f4f0c6330804a08008598e900c805e08012730096c080080800abd0d8e5080ae080187f01bfec80120800427005a1080e233368401c808005db06b064803208018a71da8c88060082809d00020880fc07994000280821067000450800c080574d0021788042ba165c003e046a6800b208000ad15fdec8014084508f0001f480460801f7b0dc140819e3160ec02fc0c138400160800af114dde0802c0866f6b000058803a9c843c006208016eb0b4b908130,
  0x801b310119f4800e9a5610009608282e5000664804e08044c901a5e8804c080413b000810804a08028df03af6c838e5b470000240801bbf00d158807e0800059080006b0319bd007208098dd0006488002080029507f904807628c398001e08bf0a5000024805c080038f026ad48012248110002e08000c702a78c813e0396a8009205d3ac02c821168c006c0819bfb00234c80d808013073da3ac801208002e7006228802a01e90c003208001333257e080300807ba9000e80800608001cd01afe480040930b0b00000c80263b13200036986af400ba080003d080017513a74100220dd46c021809b98a5000014817408008bd01220c806c08002f5139f0c811808087bb0001a4817c0439f400820804be3008160805c080472f0005088034081b54d00024080545417e8007e0801813001314811c0801c19009f5c811407b9ec0022458e98001a5d6dcc000408053e90180cc801e0827509000900805c5aec18000c,
  0x800503025a0c83061615600010080040f02fa00802c02fe28000a08011d702022c80601513a40092080468b00041080700813205000450801a047594001e5309e000fa9a26cc005408008ef00354c804208027e30c8040807e0206dc003664690800326b7acc000601cbb8001808007cf143e18800c04312000300802519020fc08040080010f080016f019bc10024468a38003e08021d7018e5c804601bb70005c4274980030d5f958003408003050800409013711002a080043f0034d4836208002570073288526080017514883c809c0813c2500228c80540d00740002089d271000028800c08002c503aab0800a08385cd00075c8014066f8c0064d18164009605796000aa75eecc000c080230b013f54803c53b38400040c3bdc00061b97f8001e05c85c00180801a0506eb8c800e0800e572178e0806401dec800aa08952c300002c810c,
  0x100001350d10c836ad4dc0000d8095a3000ba081744f000534801a080e4e900359880fc080044f3badf0803c083d00f0001d8800c080116f0a6d2080244bcaa8000a126bdc00b614bc880028080279d007638806002809800c22f571400d802f52400281534ec001e0857b80006080d72700048c8036080010f37e4b08018637f20004e01da24000c08004c7003c9c8104080011500e20c857602c6c800ea08058ff000d04800408353d5000324804208000250f6378802c080065523fa80801008840c70000608014080160f2a2a08800a07a8bc00300800a9700e37c80060800f4d1e69d880060818aa300243c807e080006503741080546e281800782c4498002c08000e508001390121c1002e08000ef0800101191a3d016e13f7b8000c08005bf2b72b08092099d640046080078d16974080a4080103d012ba88006080abfd000a6c805a0838807000148806408026cb0ae4b08002080107906a3248360,
  0x8010af0bcdc080ea08001b135fb5c8120089f9d10000b4845e0729b0005216b9e40078080078d05b98c80a8087e3b300015c802c1db7740012868990000c08010032213f880702f7918002603ccec015444fab40152080009d5c300080540215c8000ac2736c001e080307905d108800e08a66d900001c80ba08017cb0546e8803a080102100a38c8014080024b007a0c801e08030d70019608066080668b007b8c81f03ae51c04ee082658004c0802ea500978080020801ac9000e248046080001f1c0a708054087999900004880b408115f90029a0822e08ed4e100006c805008022850133648012030340001c021858001e12d7f40048080433900099c803c080cca70003848012080198100b52080502c3780004c08000bf080033d020dd9008cb204f000180806803004ea0800608016cf0889c4803a13b06000440805e1b017cc8800c66d18000c01dc50000a8080074f024ad0816e,
  0xcebdc4010e083aad5000120814a08007550c4a64804216816802be0f1f44019a064eb8001201c124000c08074a700a01c80dc080161306c03c801a06e750005408092830001e8801e0801ab100ed0480300811d2500017c8054020c0c00180892f400100801f0d01176c801e0829ec7000c4880141d7170005a080019908004930109c5006a08000ad072678805a085cf8300003c801e0215e8000c0239400030c062a005120814d5500286c804c0af5e40012080073705ec80801224cbc40036081e797000ab080b008000bf02e27080ae83cec400d208047cb0184d080060802add02ab5c811a080e1b5001930803a846f8400c8080753d00044c807210d7e800460800a85d90f14800611cf1000a2461c6400420807fc3013458806008008cb59b188800e0296ec002807908c000e080199304d2408064080003b08000a72cdd09001408000830bacd0804c080ee21001668803c,
  0x80006508000fb172cd500a4370bd400d284656000400251a00050080008b2c6d40802a0806305011624801e5307d0006a085c1400780800edb0210fc805a100001d1b87a88012498ad400720800301c62df080500546b00016044604008602c4f8000408000e5012870801e0800d130074c4802a080e7c50014408024080042d00e268802a08005f307659c80c6081e4450018d880180b974801620a7df1300000c800e4fe628002e698574033602cc40011a08004cf157d64802623b7c000540800e2700137882a608531a90000ac812a08006ad054a3880680281f80060337a980012080305b0099dc80103feafc00140806317011b24802e0790e00032073d0c004e072860000a08002bd008784805401b9fc00ce084d91500036880f077db0800820819c87000e7c829010000ef10fc6c800407c46400060ac5f0002422dd780036,
  0x2866e4008e08e0c83000018803006a4280044080158f024c10802a173dec0004080628d0066248024129abc0122234cb8003a080ee09001e9c8002080004f058bb08028920220004e08020770d1ab4800e04533800840800a310032e0807c083cec300064880500d227800ac26b0b00090080037726433084d608034190315f4813205134001c60acfd400202ed24c006c19d6cc004608002e30d1370801e284e7400aa027d00001008001330a03e0807408032b7000ae8807c0800f0d012300800208000e908000ef040c05001c08180490001d4802408468fb0000fc803c04f65c00680800821037d14805e9ede88001a3116ec004c08e534b00006c806c080006743d09480120800281047e508012086b4070000fc80c80840775000044802a0658880036d929ec001e08026810254008030090131b00002081c20845b710000ac824c08063d900148c81da3ed0b00082,
  0x8107a50000dc804608000fb0b919080540839b63000108808608e504008802226c00a81e903c00780803b590007d484620445c8005408008530095408020081d4f1000a00801e08002f90791e480300881ec002e1d191800380f3b3800dec093f4000c080240b000a348024080387d00256c80520801837001e18805c035060005819e2d000f80800517010b80804008006830336008014c3c338016c080011b08001df014701001e08b1221000084803c175f44002464d724002c080580f0019cc8010081e3d70000fc800eb0f33000703237f0000e7ec37400720807b010004f080782c7da0004671d6840014080a76500038c8052080002b080021d0651a9008c3c8a7001b00312700132080008b05a01c862805cf7c002601b970000c027e68000602fa440016028380003c1f9a8800740801093001a2080544a9f180012,
  0x80b63900099880d801af68001e0816fc70006a4804e6b19b000ac03dab8002c084fa0004e080ecf50032a4800c08004091ecacc80580800119080035b032bd5000208009ad00a418804e038dd400600800ed5001624805a0803d7b01356880280804fdb00e658814cc80f000034044988004e0800b5d142e54801e578dc000548110f8002653353c00640800c9101bb4c802008024790984bc807803a244001001faf4001439f92c00a22be48800b2109e9c0086080664700029881ae2346fc01e6ca73d0011c036a580030081cb0d00102880243b49500004080599f00082881280e0798003c0800c3108ae008006b18d2c000a0800277024f60807e084626500003c802cad93e401300810f7b00474c80ea09f46800140802e33003970802a04843c001cb632ec005601ce38000608570c008208003710ec5c88056,
  0x8006530023a0800208004e1058004800a081c7d1000f1880120804643000f3c808608072b3015d788022132084003e081202b000988804e0800e750113d4801e080074f0a55808006ace5bc01200806ff700415c800c07019c016c08001df01484482f402379c005a08058d5000468803c080009d0950d08006080221b1340348020031ab4006c0af6f4011202119801767739fc0180048acc00de080018d06e2408010450ba00008534a100024200a38004222009c00340800cf1174444804808005d500b67c805401d034002c0800b230045ac802a080002f07a7c8801c08041bf03b640809cb3ad9800a408001cd026cc08150080079d001de080822dcf240330081092b0018cc8042484e78000808001254bee2880040224a0005a0811f63003e7c83fc080134f0aaa9c802404389c000c0801ab100ba5480a202583000020820bcd00014c80180806f850007dc8042,
  0x2741000a6080bcb7000aa480060815c4100190880600800b15018d0880269146bc001608018eb03660080e0084f75700004080a00800e4b009900803008004cd48a020806007b8a000600827d4b000060802408000bf08003b9018c19024227bf2c00400806c550002648002080033501c0f080127c69f40076080130d05e740813e020ba4023056b69c01d20802cff0276c0801a08001010134fc80900a1774001c4551240014080480700dc3480580842b830001a4803e4ba9a0001608003fd00cdbc8062080147509791080425ba99c001e102e9000040800047047598803c059850002606ff2c0264080e62100011c82f80800f4f01c1ac809e078f500070080c0d90051f0802a08011d703513c805a0801a7b0035b8807e0802c2f05a0b4802c03748400ba080d60f001040823e01fc74000667cde8002c0800d030139a0802296177c000cb1446400aa3699d00028,
  0x210bdc003c0801a3f00306c8024080047f01c1c480260800dc9268e808016082577d0001a4801e08029f3000bb8806608000d302b134801ac27578001608001cf0094d48020bb43a4002408001070b80dc8064082a4550005c48014065dd400340801e0105670c8116036520004c0800107052db8804408fdec700004083f408002ef02aee884680826dd70000a8803c647250000c037f980056309fbc0022080016105c178801e0363fc00062b05c00008080059309e650800c08001f3c2a99880123792140070080009503c6548012080f107000db0803e0342ec00340819b910014c480200801a2d0eb534806c08003cb00be1c80fc0807bd300073c804e0800089043de081ce080080f0b8904818608057a100119882c4254410004e04ae340186080007108001a31f4fc900223275040042080267b0227408036069684000e4942a8001e4b50bc000a691e48001808002830128588014,
  0x8000e50d56b0815c08011a716ea5881780c5e98000e08000c101317480be080085fc8ad50802c080914f000358804c080394d00144080980802ddf06a6d0800a04d1fc003609b250006c08000490b24b8800c45fea000a87113f0001e0801a11000d7480383132a405a00c6fb85000004802e0801f9100820880082e7648001e0812337000344802e08208e70003608056093ee400420800313007850801c0800a612765e880900805ca7010b788024085470001e0800ad901fc44802038e2440096147a58006c08020110008f0803ca096580022080499700089480080811a55001cfc803c08000e3017a5c803a08000b30add48800e0801ec1002e8480460803701001230807408134290001a880100800cf11199e880127e3ce40066091c3800360a9dca100000c80ce080051b008ff084ea02735400d404897401c201ad7001200806db700029081ec03d94800040802e9d0058b08042,
  0x8019a9000f6c8018028f2c002490b814000e20f50000700807e55000360808024292000e4080078b053278831808005770dca088204080709100056080341dc568000e0802bfd0067f4801001f11c003c041fdc0054031044001468f3cc00220576f000240808d710012d8803c04a670001801f200002c067fb800d2083666700068c806404131c0042066ac8005c0800de5145a008072435f4c01b608ecd0002e080015d372a2c804207d310007e0803d7b006054819808024f70e7264800e0a3088003a08002773625a48036080134f00edd8803808000fb255e68801e01becc0012021d48010608000ad3b013c813a08019cf001348829e0812d6f00048c819408155fb00298c80e818000111ca64c800e08020a1000dd8802e08005ad01154480120801cf303f3d8800e080133700d84c800a0466c8009e0802e1f0019dc802a0b89b8006c,
  0x1b510002a6898a401622ecd88001808688c70000a881ee22b63401d807e4ec02ba0a7315d000008800c0806a670015508030085cfd1000110800a09b923500000c8012080082900d278802608c9d4002408001018b98ec80220803161012ba0802ace7f0c002a028f68004e0813ef10008ac807a05dc88000a08017b9014d6c807e08018a7009a688054080163d000f908044160198004e4d5ba4000c080727f00035c80641b8604007208b3f5f00001880380297980036089d8e9000044807c5be33c00cc080259f003d8c809e050aa001620806e9f001534824a0800a7f1e3138808c080587b00541080340273d80006080079f01014c800e08016550032208010080002b080015146b001002419db980096042e1c04be02dd90002a080094f003b2480120d814800100818c010012188008360668002808456f7000048800c080013701ec0080120804ed700372c8024,
  0xa0bec00101530e400e0393764002e01b36000789f2b50002408fbdcd00001881b2b9eec40034080079d0043bc802aa19448000c0d11900026080863f0062cc80348954dc0108080007103524480cc08662110000cc801408034d3006fdc801008020a106324c80383c43cc0030084d7bb0000d4801c081eaf30000b4808008008230031fc8034cc3fe4006806607c0078100006129a724806a080939700caf880020802e9d0a2adc802e04c0f800660864a0b0001a481b20801aad001d1885a031fc8800280801471003d9880083061480064745d70001a81e7ec001808070bb000a9c801e08012c106b9b08082080010d080010f0263350060080059900c81c812e325370004808122d50001c0801c0f160800180803d6f000f48801e01a6ac004a02c1580034080060700942080664ef59400080800b650328348022899880004225e39c00c6,
  0x802d4d000f4880840803e5704a880800283e00400420806db10002788034080151f052e9081f80800b47127b608012489b0400080800b0300394480540805a9d002a74807e0800dcd002a08801e3f7b0400120803d3f010b9880040800125080015113c261001e0f6d5c008cb58b5400480802e0d002c5c801c7df9340006392b680038085a080010080db3b000ca8804808000ad07e5e8801208012c1014c94805c1665a400780801df50181f480760b09a0041cc47888015c084a167000050801608009fd00233481140801f750031bc807a08001bb3a72a880162a021c002025c2bc00ae11d7a0006a1284e400c8080963d00254c803a3b755800805905d800640c15c00084100000b080009d62a8290020080042d037b888096080021d39cddc80a608011c511d0008072081b6e9001d64802c080156b001bac80040801c81002244803e08021f5040cc084b6029464005401c6b400a8,
  0x98772c01ee0800a97003c3880060802851001054803019e0ac008808575270000fc8096ab12f0005a5b58040008081fc0300181480300800c078e171480123c13280022080004743d64cc08a03381000147195a80016be6c2c006c022704002008005bf020efc80300800e2f00d2dc804e08002ab0265b88082080a0f300993c82b249c0800324460c98023001c9b8001e08010790117f4800c08069b30081f4800a0801feb003030800e069b9c004213df9000782acb20002e08006650049d4802a082ea15000150801408011d1003c688070532d880012641c1c006207954000820807a050032dc80621700f8005a46591c00c40800209050fac804a080079f4428c8802211f514008a08000c108000c7a7c791003c080035900cdc8800e67c6c4002433007c016208002651054d083d001dd30026c0804e9b00a4388052268bb40006,
  0x80099b008a348034056ab40006080285d0e0a30802c81b0f800420272fc00520c61b002e4067c78001c0800dcd0117f08078080013d080066500dbc1001a085a9050002ec8042064028000402fb80004417f1580028a2787800d2039324008a08003fd04eed08014d0e238001c0804d0500ec70800c54b3e800080800f530080388082080067f009c8480c20800509005720814808003350240908294246828000e01e314000a080c56b003fd8809e09ed6400064a06b000ae0801a3500195480a008005cbc0630c807a4e7360002e59946c01b20806221000260810008051a7000d20800e08001eb03fb0c806c084c45d000034811e8b149000b408006110a24c88066080068300e664800e0899eb3000020801c01b0d8006e84077c004208077d5004d4880100836dbb0000a8835c959e70001c08000ef059ce880ba16217401a608009e3397bc88082,
  0x80004f0a5528800e080ac93000194802209b4d27000018800c6befe000360802405014a6c809c08007db0023dc8050080450500067c83ea6a43a804d40801e6d004a2080423d888c002e04164000500800fd94c8920807008189ef0000c0805008061cd0066a0801608001250547ec801208002dd044fd0803e1465c400040801cb5004824803e0818527000190805e080017b26c1248024081731b000fb4800c0804e670205d480300804307009b64802a080a23100cd8080506ece600060080f6df003e60801614760c00805ec184011806419401941e53ec012a03c0780020080c8e7000da8804e0fd71400340822fbb000f54814c08007b5014084802e09add0001208078530002f4800608000c101a460807408013430023c8800a0841a610003fc804e01b5b8004808068030018d8804408215630004d084e4080033bc4bcd8808c0778d000300803f0d0010f0802801f9e00024080008306bad8801a,
  0x552e001bc3087f8001e080051100388c85700876f400360800fbb00ea2080180800c7702473080040802ba30017b8802608004c1003a84808408001bb08002dd00f55d000a081a737000180804e0800d2d07301480323b308000a095d6c00008080cd25008530801608001673f79748012080e6830016e080605afba0001a2e7bc400760800f6b01b600815801c670002808009710fed008032082af1300011c801608025ab05aab0808c90446800040808fd50001b0807e080010d0274748024ad06c401a65575c001986b17f003d20804d83007264802e080446500075080360f09e400061da70800a8181ba80006073494004a0822c750000b88034037440005a2a8bd4001a0801669005bb8800c08021850edac080600803a6301b50080d8080010d015e90805a0c7c31b000004800a05db58000608008a5001af4803208001c10096c880300a6cf3f000008804601be4c002a,
  0x34a6d0002c0662a800060a45940028100006d048e6480500cb1c5d00000481244fe804028a08000f10d85e0808e087e79f00002480140805c0900577c802473ca74001e080a04f0003c880062a0f5c00044e36cc00d208000650d7ca08050080030100b8c08004092fd7f00001880200801f39002f48806a080460100a8fc80120800653021a8080183102300074080118d02beb880520a76ac00660801c09005b08807a0810873000f448136082db5100013880e6927cd401a808040a900530482d0080024100b13c8176080a72d00d87080c401f488008c080027708004cd01411100100800ce302aa50800e5b932400220222f0004810d3400036049e24002c0802b7b0005ec808408048a100163c80064ceed800221b819c001a8300900046aeab3c00aec140880036dbd19400020b867800282bbb28006e080684d000f8c8034080f47f0041ac80f2,
  0x111d48001e08165e5000284802a021f28005e080acf1001674820a5d874802f0080d745000358805808006792a7d58806608010851e96e4803060cffc00688bd2fc001e0a34000022080a11100519c805a1df6b800020b5004000c0802dc70033ac802a080098f00342880901befc8000a080114701ac0480366170b80020acba88003607087c000c0801537022d44800c0801181007304802408431ff00019480ac17226c0062528c98002a06e88400580796d40050080122b13ffac811264bc3000b008013872d8d10801008005ad04c0b08054080144d0059e8800e0800a3903338c80300800f53147b84806c489e84006a082642f000120805a087475300002480e00ba8fc000406c9cc0102080566b01356080b605020c025026171402040800779d1f484808008064c9000dcc800a0800b991ff2188002080048b0736cc807201b9d00040,
  0x13b268001e63b3ec002a08000c1b3b5c880180803f79036098800408016252326508024080244d007ae8802c0210d0002e080091d0029c480080805afb000a0c801c1da204008c08093ef00105480480800427003c4c802a0a381002ee0815a4300149c81b60819481000b08803a0849a3300030c8054080f4bd00180c8012080230303dd28803c0800e57041790806e0934c400100989e5f00000c80980800b51b02da4829208006173eed40816a02b444007c0801af30015fc800e0802a4f001bc88022085bb4f00018c806008020ef12ad94800c080275f00297c805c0800cb3005b2480f0082640b00055480100802443000e1c8056080015109ac88800402a9f0000c0805da3000ca8801808013df060eb8800601eb04002601bbb0007c08025f702f0b8800c085a61100006080120800a1f001d04802402d75c00d808024170b93dc81da028c50003e08007d31bb2dc805416798c00401c9434001a3af61800a8,
  0x8021b501ffc4802a0813811001fb8805208229a30007d4802a08008cb5874f08036080062f0029648020028924005a216d3000168ca81c0026175ef8003408003350a1df08104144418015008008510231f88006094894001c080160f001314802a04c53000360800c5f02112c80240800bb9098d9c806e2949a000963185d4013008099cb0020dc81ee1702a8035208259c00420453f0000c35dd3800140801105095150805e0c7044001e08339e30000a8801a0e2d2400ac0806c190007ec80660803c89008040800807fc70002a02b04c00220d4088006008009e300f7c880300d5a38003808078d3000f988006080048b04582c804e3a56e000fc1fdfa8000408006c500fea081c4080d5910025a8805e02cba4003005592c010e08000e305a0608350cdaf000364088f5d3000048801852a4d80030080016f01b5588008,
  0x5f0414000a07f068001e0800aab994fec805c080118d0028dc80ae080071f025498801e4be104006a01b64801a60800ddb0018d481b608000b5034b2080460800e750014dc800e01e0f800d008004430d50a8807a08041f90008b4823e080003b0fff18802008007cd00a3e880041d0be0007e050d84006c48f6e4019e080038fac27b0803e8693e40010029ff40068080e1cb00012480541e77cc00102bfa040036af67d000200800985082910810e4eb45c00b802f19c01aa0863d0010e080ddbf004e84804a080326f03ede080120812f5b00068c801e081dff5000100803c01ba78000c080029301d57080060800167029eb48084082274b00007c807e021b200016bef80c013a080254f0b17408028080a44d0037b080ae080051100af2c81505a143402a80442fc004608537c10000488024080001f23b1d0818808658e1000040803008007b56cc4608012,
  0x80307d0624a0802a46735400cc08021350007c4807208058ab031fd080280800a7520dfc0800c104a4800140804a6b003a0080d8080014b00f37080725cb18403d208025ab000608801204fbdc001e08000c508001070ce249001208114d300019c80460800455005178802a08007c30632f480120808365002640800208002e302bbc48058090f17d00002482ea0800137246b7881d4080017500c13080d808018430009e0804808001334df5d080160ce154002608005950249c88004080babf002b50805408009f704a4788048080b201001c98803c08016cf023820807a126c8c01e604082001c208043bd00277c802808004fd04656c807808002ef00c3fc8024080035b08004c100de25001208800a500003080080800191500e60808e286cbc00600800e6b03bdfc80980800071080017502146d001608000fb9717788030080277300e088808408060cd00510080420803be3001c2c80900800191762edc80e40809539005ba4800c081e84b000a44801e080300d0144c08006080526d000dec8014,
  0x80107901cfd4809604f470000e0e8a9c003630def800c408000a73dcf80806208000612007f4800608000fb1749b0800633fe84001e132c88009c10e19000040373380050082f0e70002188028037008001475a81000401b3ab000200801afb034c1080d20804fcf0006f4806408020ed048c24800e08015370335f880b2081ba51000c9c82ba0800013080096b0d381100d0080163900ca508092080085d32ffcc805e08020ff018db0800e08001c9009974800c265834001007d9c400660801fff00df5080f808007eb0be0a0803408001a508001fd02c839002614cfe40078d46854000c026bcc0262080055d659d6080e408001e708005cf017ef900804718680082080004908000710360b5002007a4a400667a3ee8017e02427c01f80803215014e5c816e06abc0003c0851e59000198807e098f1c0032080013d0800151013359003068fbe8000408005ab029a00802a080020901dbec8026,
  0x80d2170008f4803208004b100736080300800257419ec08028080e7470020d080125038440108080021d0acb6c80620839f61000208819e27c50c0022064f9805961746f4005408c71d1000074809c0800eb90010648070b9b6440030d316f4005428bdd4001a0803ae1000a308088080098500b4c080061de854001e080015b00c198800e5b92740036091ae17000010801008001c907c71080380802965001ea080580801d8700f4508032080110509de348048bd40340052076f68004808001b10488e88038913e08001e08001a3016c2480340802875000a7480a20802593005f70800e0b88f40022080001d84b790807e0802f51000d14802c317834003a08003fd0897d8803c08060bf00087080c21739d4001c7a4f9c00ec080062302f8f4804008d8c1d000024804e080063d01b4e0804e08032f300066c8072080268308a4e08026080425b00634c819208346cd00013081fc136cf803de,
  0x85bf9900025080360800683005204803c2670740016b04660004a16890400060b0ec00006080986f000e74801c06e13c005c096330f0000148004848484001a3953c8000c0802b97001c9080163089ac003808066290003ac8052080118101f53080200802267001ed0804e080009dc234bc80300803eff001ff4800c0800fa1017b0480940803b9b008afc800e6172880006083df07000154800a100000d08000539283f900a408116ad001850825e0f8b9c014e0800c3112409881ac080529d008a80804e08001cd008a5c8028065e8c002008004a3480604801e437c08001608009250afac481580e3be402041f6ffc00b88c8224000c08012b300f21c80020803b53004838800a0801b6b000e7c80b404a424006c21c0b4003c0800e2f00120c802001d224000611fab0004608053830126b4805a13c350004249755c00120802e3f02455880b6287b3c001c,
  0x81021300013c8012102e08003c08052810017c0804e080085309865480a00802f2901c0148054093752b000024800608049e1000450805c0823c59000398805a08001c1054d6c8066080069d007f88804c08051110143a0800c084738006870c98800103829f80008022d18000c0a89d00018085a80006c1e4648001c199290001e20d21c004a08013690039e080420801223013eac804e080008908000d3a90a81033408012df021198803e0275ec00e4655a9c0372c282b0010c0800cfb024b88800c08000470738c080300800137080041902a5a10024da2f980018080219500a7b880b00804a8f000f88801e0808baf00d1b4801c080187f007a4c802a877740001a080327b0017848046080006508001eb048301003601a36400b008045bb00058c802a0cc160006008005db003a60800c08372dd0004d8806408028d5000b40846208137b90040bc8456080022d0550b080084702c000180803f0b01fcd08090,
  0x80006105343082a60a9b93300000c805c08000bf114464801201a9f800062200dc001e4ae720004002da20003e65a7ac0028085025500003c8012080016104ed50800e08001754b8f14800c08c29c007e0800e87097cc080a80803637000bb080c43af488022e14688c036e13c6d00018080172300c1008024123c9800400800a675a3528800e08065ad0078f4800c612574000aaff7d0004a0803d3f000614815c1256b4000a1dd090003e0801c4f0e6e04800407940400508a10cc002a093320500002880fa0802467044cdc80e608004430089f8800408013c3006b1080540656880024317ca0006c0800655765918801a0820c530000f48004083ee4b00009c8056882220002234f98c001208024a1120f4880440a002c3000010805a08107cb004c6c805e0800a3d07bb4080060961d4900000c86ba0e9ac000300802f45008ee080b6080031300ad0c800c,
  0x9e6f0001e02cd2c011e2a88380110080048104d648826e08005d1163a4c807a080010d079d4881f07df208003e0a708c008295b5d80060681858000e44f9d40046702300001e113e5c004469f35c020804b3fc00508f0d2c00280c0684000e0883a23000020800408047dd000b28806608000c1015aa4805c080696b00056c803cdcd34400640808dcb0001d4808a07ecc0005c914158001e79e374006a0802867000b58816408074a700cb3084de0804c0f006c0c803208c0aeb000050804008122d1000e7080144a4f080022081673900117c800608029830091f880360800ed54eb1cc800e080295d00791080120858dbf00006480520b755800c0040d88019a08060110002a480a0085e541000084804a081dec10016c0804c08001f701e88880740801b410035c08046084dbf900003c80122c8c50000208f4ebf000064806408201b3001194823a,
  0x32cf0000a056e44005a1a6dd80038365d580030080010d02bfa8811e14a6b400240801cf310269c8020080c8930009dc801eb74298000a0811cc500174c800c08026530537848060080877700209480a4080078b003c74813e70f7c8001e3af34c005a08001c10e8d48802e08000c501cc5c806e0801db3007a208066080013301912c800c17792c00dc1f6c2c0138084c5cb0000548006082134d000258856408008cb0034808018080485b0009f0806208001bb00a22c800a3ebf3800080800b9305f7f8803a080017f16176c800c42633c00b4019e2400660800b99017238806e08005c901a3e4802a08000c10141588006083071b0003348084080524b004d0c80e80cb274006e082252b0000b880060858b6b0000dc802a189f08003c081651f0029208012033e8c000c04d554005202f400000e2a334c00a608032d10004c88086080654b013694805e7adc900050,
  0x538b00006080002520196c808466eab40032157828007808250090000b8800c261a300018034000006044cfc0004607734c0102081a17700045080980806b3900f88080b4080444b015d18819e0803aeb006fec8330111c2c01980801aad000be48120092ad03000014801808006c503a2c4803a081997b0010f8802403a9e00024080e6390019388102388a7c003808de9df00004480544981fc004c60cb7c0078082ea330007a48048080069d00396c801e08000b303af98806e251aac000abe83180062341dd4002e08000112b9f68802c080188500f20080400800293012a80801ec8f18401b610a56800f80803277010d6881900802db3006ac8842604d274002608020e304dbd08060080003d0420b0805408b4b5d000098804812d65800540800c9d012e50802808015b5001140807e0803dab0006cc802a080221b0144908060080a56d00027080a422d618000c,
  0x743110001808002f5112040806460a5a8000226d34c00160240d8001e0814def0004d480321fbcf80064184c20018c0392e802dc0800de50031b080b60800a9700166480160806e29008fb88068081ab2d000088803c0801a69006230801e081f59b0008148048080092300e1dc8076080085911bd28806e08774cb00011c81501605040036339710001608492b300012c80120804e37000540803c043c680002081ff19001054801801a44c00d60812db70003a880065e7ae4001a058b880012505edc00220802ff90276c0809e0800fa3012fd4879608306b30001388024080aa7100015080600863845000030801e080009d29ab04801a48e0e000642afa0800120ff024007ed1f65800720800347552384803c0800427158b2c801e2a5460004a080371b0433e4800c080018505b24c80120802a5500d010800a0b376c00301775dc001408007cd2689648022,
  0x16ad8400c802071400220ac7400078080403f01f65080061ac10c0014b79ebc0036080038f0e7af0800c0a059730000088022080736100060c800ebf364800160801e2504c8fc80aa080087100597886181a7ab80030022b88005a085299100002c80460f0af80024361260002403b4d800c208060ad00237480f00bed30b0000048052afb810000c080047f5568a8800c0801d9f0298208050080004f045e0080e4084c7c900026880700803605007818800613e534005008020a10013c4803a263e080072080e6950011ac80ba0800eb703e6a08182087941d00003480a808d6ded00007c81de080025f1c5b1080f2059b9c021a0d47d80008082b0bd000688801008005ad0040c880380b53d8020808014593982f8806203d33c000a1affd00014025c78000c200000570e77080344659180026099badf000014804e08115d90020608010080020b007c8080c8,
  0x8003b30800409009d69000e081cd410007cc8058081908500021c80028cba78006c47df10006c0801eef00483880660800107080018d026cb50004080025718e10c80141c2f34000a08431050004f8800608001b13836dc803c0800ae73f2d0c804e322578001e08012b90822b48048080008905d9e4801e08001b739b340810e0802e6f001cd4804e0833cad0000a8802a080cc2b006aa48080032b4c00042a8f340014b69384009c08013bb0015c480486bf92c04320800071080010102d3c9015c080033d0381e082860218640002080057729bdf0800ac9aeb400b6d658b0002401d468009a0800061080016f144ad50006080063d05ea288018080dea1005718806e0800a6700e884808a0de9680012097e2c004611641800360a26b4004808057d30139448042032b68000e08001fd018e14801c080044506f3fc8026066418006408000290feb50800e08001611d873c805802e704024603be380072,
  0x800053d9765082940800c83005438822802124800b2080634f00666c80e008304ff0001648024080006b08000bf8c9255001ca3536c007808008bd003b348006080006703cc78808c0417a0004c0f52f800901f8258006c082263f000810808c0202e8000c0d53a00004080585b0076f8804208000e3080013d02fa3d002c08005c90e8f34806a081dcad001008802417e26000080337f000240322d80028080bbed004a588596080004903fff481201000053d4dbd481d2080d463007158801a0803aa501c8d4809c08008db0180ec803008030d7000994802e0805179000a80801a2f7b1400640800fe9083c34803005ea1c006608005c90dff98801402d73000040802947001c68800608000594e2f64807808000e5c545f480506936ec00040ac08ff00000c80422ac6000020081b05900034080460809e27005cf48066080011900d6c8803c08000250800059090f31006e08020290022dc860c03781401180800301007bcc81aa,
  0x10d2ec020c331c0400d605b878021208bdbf90000748142076410006c08000c108001670294d9006227f664001215f17000e8080743f00078080a208028d5012eac800808006857fb28c802a0d8fc8001209aa5e10000148028bc4c9c0026080017f00e0f88028081737d0003a8814a08001151b8ea4802c2e89a40024091884f00001c800c1cd194036a269a4800141c9e80047840c6b0002008993fd0000508022081ce730001ec804e1a4f90004e9d8d5c000208002330093b0807608122c9000c6c80bc143f2400242b187c007808032ed0032fc800641de08000408c5a130000608026951214000c0801ca300565c8040c233ac00f003387c00140831140006d856d80018485c68006608005fb007274815c58c25c00460238080018080015d8cd37880060800ceb002f4c801a080bf3900035880e214463c0032,
  0x81fe61000080807e0805b79024454803c382bf40046a1b680003c170da800600803e41005b688048059b38002a0800053035424809e04cdc800c62334bc000403221400180800abd00fffc800c08265f9000b04801e2951d0000e08034010005fc802208003b90800a3d003e11002a08286eb0000b4805a080035574d2b8801e049c14006608013430151208030080018dab9b40805006c520007c08007db003108804e04d07c02b8082e43300024c80141d1044000a0520e001040800aed038878812c068300025008003470373208020339520005a01ca1400be0800097080010109b311006c08004e101e34880544398300014375fe80078080151f00baf8809408002a101fbf08056083e8150000ac809a3fd710002a08043eb02cd3c8008cbe58c007e0414d0000408015f704f3388066080900d00462c810808043a903e0dc80744800d4006ac007b000ea,
  0x8018850048f0801419eef800961329a401ce039fa0011208001a3038d3c80420802629006498803c080769f0044408038080017f07ae90803456cf5801ec24a050003208001d30322f481a80504fc00f2540268000a05b374004808019b101a55c809808035e700068c801208000f152f60080fc86390800100801e13048468801208092cb002a24803c08074a7000264800202db6800040804e950075c08080080a9df00acc0815c2fb8680082080005309629480f2080efad005ea0826a88794402460442c0001c5f5ed800a4081249100034080641f4bc800300800e270031c88062080705100f6f48012080c0310026f08028080099b00b8e0803c5098380048088ab800360802fdd02a8c4806c081c5df0001d4804805202c008c08109b70007fc8064080079d2df2c48116080189b0134a881fe33213400162691f00050303d7000107286700008,
  0x85fc1400cc54bcac0038086a32500008c802208004cf0258c081160651ec01360801273006a3880c008018e50178f881200815a4b00085884680ffd98006808024a103eae880220af92c006e08004690060e8800c209d1001180800db7437a608002298aa4000a0383e800240800515005880801a08017a505efe480181cc414001e0800b3f0ec4e080420550cc005e08009c71335608110b687800058152850000c08009fd4e4698806e0803ae100053c817e841ce000ba240d4401b825f69c0312080066523f4c8818008009f700437880522e721400021de4b0000a0800f47018cfc800208bc083000058801e08037f3000b5c80220800ef95ee3a88032231ac40082277530006808007ed00232080342639e800801105b8002a06e7d4000608023270f2698801608024d7000d748066054960005a080343704ce0c80180f147c0036,
  0x1fa698000c08003fd017cf0804e027c1c0150080032b03d9c48418080266f01295482d208261b9000220804c08001bb08002cf00a48900500800cb50085e88018080642b00a3b880940ea990001208001b7212a3c802608062e90008e0801008000030800373a20001006208001a5017efc804808010850092748030080481d000b148006080aa3500d2408010080018d01f560801e01ab5c00420800fd10023a0802a08000b50143948002048d480054080157d0620e0808e59e0d4006614d2580008080258d010e28802208178c30028bc8428044e5400340803a67000a14804425f64c001802f114030c0800b15a047bc812408e674001a0365600012080467b001ffc80880801c8106789c802c0b8cb4004007bd74005608002a104c0788022080017502f22c805c080047f07724c80b20800329008d78803008002a51360c88054080cf5f000600802c0455c8002208010f12257ec8014915094001e09a300003a,
  0x97ead8005e0801f9700231c80500801543003554803430a7dc00a8080169f003bac801827f99c002a08013ed0019e08026022f94003008000a708001331f2495008a0c00a000ccb2988802a6048404001c08001250ce184801e083541900046880360800ae5012d74802a08cf03d0000488078315528000e08280b70006ec8042080eadf003878805804be280008035818001c08a180002c080485b0016e885d4080554f01ae80801409534800288d442800144b2c20003a063dec00300800ffb00279c80780800b2d002724800808018d102afac8042d02a880004080d5f5002b8080d29a730401800802ee7069414803e0864279000160801c082562d000198809c0802c77024c30804a0800c250042348064080008b080035f0b14450024080749b002a0c803e080010d0800515012111005a080b567000884801e0800905017de080a0080082101e960800c04ce48012c08005030075f0800c162be80068,
  0x8d7800024025b48003e080107300f13480340801fe70021cc80142d139400820fbd1800300802eeb01e3d883aa090cfcd00001481ae08c09a700007881440800199226ad0806e200b7c00400800d2b1be904800e0803c6b0127b880341c2030005005071002860800295c55134804808193090001d4801e0800af12c9478804e06f39c00862aac9000120800151065044802e0812a4f002370800208095170012d4804e18a3100018080acd90089c0800608039e5018634804808009a3011e04803c08049b50155a4805e0800071036b708014331e58002408001df6dc9008018127930005a0806d7300133480100800377032eec8054080050b003c24808c080588d006884801e0470000090080f6ad000160802a02e43c001e0801ef701ff908022080229d0e2344801a02bb8800480800f295c241880d209b1bc001c05a99c019423383c02bc02af84007e127d70002c,
  0x8390950003d88042539b44000e08113ef0013788022080060d05f2ec8258080011501ad54800c020bbc0008a91a74000686e8d000ba08001a506712c812a0800581012b5880743030a000de08005b30068ec831004f0bc0012080028100ada0803c1000251011478801207aea40014025bac001e08040450006e0801c08037f3000408807e01a22c00260802c410b9020803020b70000540803b1100ca18800408002c502ba1080840d9698007a0800be100266c80600883a6100004c80ae08059210018c880b4080058f053f9080760807a930007448066080010d0174788230083479f0001d8825e0801edd01c364832499241c00460802e0104b6a8800808010c100e49880300800bb9010bb880820801253009414800202c8d00004416b68004a05fe8400166ac18800360821c0700009c8006080005915423080aa08240e900062c800a08008ef048dc8806208013f9012d3480dcb422a40006,
  0x67a994006e08013ed017cc8830c95533000b20bfa6c013227a3980230080032b12714881b408019b12446e080120fe8ec008609a070002a0801d9900c8ec80120a2e98000c0800cbb006be0801c08005270800683004609009c0530d0000e14c29400d001c14c002c0807ced005fe4801838c33c0042031688000a23e7ac002411f9f400b49a149c00440d3124016c0becd4014608046d3003ec880281349b8023c086dd003ba6cf17c004c0853e6100003c80180804e0b001014806c0806011001b0c801e08000ad5c4f60800808006230a8a70801c0800805006048805408015cd0334b08030089bce10000f080680802ccb06c740803639a9dc005208010f10062708098074c80003c077ed8001e23f34400100800d8b057dec80ae1118d000480d1ac00014419888019008001750695e88044830e10004c,
  0x800b6f040cf4804631af1000180801bc507be40803c18160800060cee8c000e01e26000240b6468002a03b19400ee7b0d68000c0800649111ab08042030f3c004a08028f7089318801e686b6c000a03472800020801d950e57bc806a0458d0005cad2238004c04140001b00801b6b018f608162692e44000ed03ac0003c0f82d800fc4777f0010635f31c038406d0d4002a08012df078fa880140b81c0006a4143e4006e08000fb024d10800c0803c85000a48802a0e4cac0012080010f7efe80808a08006490dbc7c801203f088000409174000c82002d0000c0e4658001e813eb400900807dad0002b4807006552c003039078c00b005fc8c00420e94f8003408005fb2e75b08050112310003c0800fa10029a8802a08009a917441c800408008ef00993c800c,
  0x75b9800121498c40024205d0c00120376e80034080071301d5e0810a0801b6500166c80ea08026690049a8816e0804b2502cdbc80120803be301cbc88052080015d0a5ce4803008079010106ec80d864203c001279a8e00230080071f48f50082e20ae4fc0028080007f08002e30231cd0018590d3c00240800a31091e9c803e05b17801240fefd001aa0801b37009984807804043400142c563c003cb34df4003662bd60003a08006f70165548026202a6000b20801d1b044e5c800c689a0c00546f3bf400364df5b0003208074b10006bc80402f0664006008032b3000fe4801a08d74a90000388018080007f08001910859e9005408028df0042a0800a08004630fa64480260a8200009a080098f065b5c813e24afb005a20801a9300fe0c80120800b23018458807e0809b3500023c8054083767900041c809608babdb0000688024081ac69000130802232c6c40008,
  0x181adc002608002d7026c608054096218000c08000d30183208004080440b010548803c8b8d20000e07b22401c808007e100812c8010080116f0045fc800e080024b080037300f9690028080007f14c2f8800c0803a870078f0803cbc2fc8006e04cdec005e0801591008f4080242b64e8005a080534b002e2c80a402f5c404c80803d79018b248036021800006c080238f0a412880901d2688002e08123cb00120c80625dd288004c08006791e531080324316d40004a3a18400960802b13079db880060801c45003144803094b44400060801da7004d40801408299cf000bc880041d45100044080b0b1006658801c0801f850007b080b0080730d0001f080d81a66c0004603348c014a0800373982ce0823c080042500437884120801f91001df4804a043bb00004154bd8006005b27800180801c81030378801a0ff43c002208001394ad1808060080022340404080d4,
  0x803571076f5c800808010211396cc80100589d4000e054ee000ac0807a59002148800c0808b93007ef080b00a662d9000010802217ae7c001a0803bf5000ea8800c080160904150080720815daf0002148028ca761c001a08010a300cf58801c2d6ba0007a08022ed00286480360ce600000603b36c001e0800c9d007828812a08050c900aa94823c08018a7000c94810208016cf2a27c885e21fa044001c080296500824480264447600016035154002408001190800329064d4d001e080041b0911d0801a915cd400065f2850007854ca40000c1c9388000a0801e2f004d7c803808d904002e073f980018080275f017ad8800c080d5fb005280805c0801a3f0078388046080130d003f9c801e8880000002080068300228480180800f6b00725c8010080062f0054fc805408060bf00063c802008000df08001d3049fad0388063ffc028494e7f402a408044510047ac8056a126880046,
  0x800ffd00177c803cc4c1ac00c204d380001e0c11cc00120800eb9000fa0802838000035a1770800225304c006038e6340010080bb270018fc801802a354006002148c000e42da2000363202f4005a0785c000348a85c80054169ad00038080038b007fc0802e0e06dc00a40800241026314807e1270a0014e5a540c002408002591d00c484760800a2109ead0826808039a1038700807e080152b0ef19c807208010510184e0807e0933a7d00000c802c08005cb20e6b4802208009e3074d7880140800f4f0012e080d00d05c0000c0aa26800440979a000122f8ea4002e0800a39be1be0802408077b30007f8802008002ef03d22880420abab40006871fa80024347ec000460800b3f06bbd4808c08007bb007e7c801e8755a001083dce50024ac6a6ec006c086dc9100006c840a021fb000dc08010f3211a2881b6,
  0x3e1728000402aba0000608004a92d07448032569f50001c28909800e608016bd1f8cc4801e4686d0006a080489b02f49c80b405019c006808168df00058480341bdd340014948d9c0096080f2b3000118800c080041b0c7690804e20ed9c001808432070000f4801008049d30016448008080f2410001648046085158017408001b70299a0800e086193d0000a483be08002dd00ed788008021458002a02c6bc0078080351d0039a482561e769801580801f9d01f1688006080443f00d8a4800a0801837000bb8802a0818e290001bc801a97687000f0050d50001617a78c002a0281d0000692172c005a080774b003ff08024080052f05dbb8804a09989c004c08005150800871003e7d013e3a596001700800f31020800820808005510285f0806803482000400419a000422eac0400621190d800ee45e99400bc4bc3bc0244,
  0x804f750044448028081f1f9000a2c8026cc5a4000a02c0700000c08082b5002028803008017ff06b088800c0b5410001a080015d082fdc801e080006b21f2008016080181d005b4480020800a31003170801002e3b0008001a4b000be080481d02b9d480560800c5f10c8e8809a400000394c674c330092ef9f00000c81bc08005d10051b483b0422044006c029b1c001e0f2dc80022080025f00f36c8018b04d8c000c0a05b4001408034570449448022100f50000e63d4140018065b7c0048c9fd54002208000490404d081102afcb0002a08108170004cc8010081352f00044480480d44540044080016789bfb480c40801a89053bbc80ae0800f59061b6080a2080ba7d001f2c81620804b310061388014081370b001910860008002dd0800935005411000c1dac08001e8ac68c006a0800a7f00e6588018080184d0c14b88020a62dd80004090a5000420dd6c40092,
  0x8000df2c4360807e59643c0318080016f010cd48084ad336400300811f390021fc8020081f25f0003c4802408000e5aeaef4802a020ad0018a0803c17063f3c82184d74ac012436efdc01020800c41022560805c244bc8001008f32a1000018803c043410005c023fc8001c575ca0001e08015f70020648066080130d01afb88014080021d03dbd0804e08fbfd700005c804c0803f67005d6c804408015cd09fd84803a2d7f80005c08025bd000638804ed57d5c00b41b93ec00e40d054c00a005c25c007ed96440003213eba400040803e4100b124804a080b0ed001340802a0804b0b004f84850e080019119ecf0800c5a9768001e06822c006208003cb315ef88052080007f0b4b7c81a6080067f05f5e88154197ca00032081cf9f00014c8088693b6400061c58a0004e0800ed12548d4802a08028f7025a708018080051100ba00805004aea00042,
  0x800125c56ce080820829a91000414831e1c7760003208116f50023d480120cd1680036153bd400183fc74c001898bed400ba080420702489881500d21d802524ddddc0036b21188000608213c500007c800a05f9e8001808048cd002c28805a032f3400300803ed7000c6c804ebbcc98008606352c0016054b7000180408c0002c080e6570011d8803408006a310728081148e654800020584540204080123101109c82a00383ec0022048978004e0800af3003c54800201c678006408069e3004c208012080050900518480780809c2f0003b481c41886b4024c29146c004802a84401140badc400c61b4118001601a43c003208001fd0283e8800a0670d4002a08000fb0743d0803c08121af001938802a5b2dec002c089abc50000d480460837b070000c0803808001cf26393080400679b00018,
  0xfdc8c002c080154900d2348024080085105eb8c80220800c3100ccf0809e0cd62400060800be92cceb8804801c5e80030b97098007c0d3da000a808020c5005eb08086091c13d000044865a0800025080007f1137d10058025560002c05e118001601dc1c0012080103f0010f88042134b440002080486d007c1080b20a4364008c080c91f00425c801e08666e900003880280800d87043f9880140813bc1000b8080340800fb5003138803e08021a10015d48024666b4400845e595c019e2edbd0000a083a8790000e480420801e17009ee8805a0a2e7c000e081aa730003f8802e08004e10b08ec8026169300006499082803cc48f8a000900805a5b0004808006165e0400260811a4f002678802a080413b0003ac802808001a516b354803c5a37140026080017f084f4080488cb630003a08013450aa46c81e208001e705142880585f3bf8005008120b30001488024,
  0x8004fd00cb0480121344a800183feef80008198a8800060804e2b00a0248048345b5c001208037750030288084080013d08002cf02aa310112082898100057c844a081cdad0004c882b8080006d065fe8c0e6083f62300014c802808069290154d4800e0800e174cbe508048c17e00000408030c7027438801a0802cef001d6c801e08003a110a1e8807c0802881002610803e080079f2bd2fc805a1758e000be080004332efec80660fbef8002a09b75af00000c804e0802da103e3e8800c0804b770138f0802c0a66f9b000008801e99656c00060345b000222e86cc008608000ef080024101c5a1001e080064700739c8034080110b0b3bec8090080003b23d36c801a08040910048c880400a858804740891ab70000c080fc0801e2f01d35880a8080640100ac38805c081ba7f0001408082080413f00038481440800d2d00612c80740806ae100058c8018080085317c024803c086421f00004c804608002093783d88032577f9400d80460dc0028,
  0x1f6adc004a08009e3005b00807e0f4bf4003c0aada400100802c5700f0e4803608000b504530080060800281061bcc836e08395e10001a880760800e7544ca3c803c0800133175ee48012080013d080022300fb71001a08003a902ae44802826964c009608010f300252080c6080a22f000ad4803c022674000c081d4ef0008048018084ddc700009c803e0800e7d018d58803a080023300bcdc80600801f97000aec8026242fd8000a08e102f000024800806db6400c008006d3006ecc800c1fa18c012613c7b0001002b8f001d408070bb00082882b409e4e0005408000b5020cf88208080332501ee28816a080049d012fac80220ea3f0002c1cc688000c081ea010019a0806c9468b800de50fb04000408000c5070e3c8060353cac006c08001610e169c801e28c050003e1cc58c000a0804e850041a0802c0803ffd0009c88046472e0c0042241c38010e0800883010c5c80c0,
  0x8009590e8d50803c08108b3000848801e080378d00076c806603e810003a080098971d48c800210bae80034098190003801a360007803ead00078083bdb5000280804e01f7a400360800b2d0049d8848408054e90082b0808c03d4480040671d4800080321b8002808002c505b8d88008080ab4d001f28803c080eef1003d30818c0801763037cb8804207d17c0118085d27700003c801422a18c000427cd8c0008062ec4003c080282100c05c807027fec40008080483d001f34802859de4c007e056fd000180800017252000801408040b7000388804608f4b890000248074024b2400544071640118b9103c015c17037c01ce080026900c43881ec49b360004a08008c3005c1480061883c0003008001cd2410a080b4080116f001408801208004692ef504807008050ed0008c48242118910002a3debfc004208061130006088082,
  0x83794f00009c80d8080065326300480a437d39c001e08005d5080076d002db900f423592001da08d074d00002481ac4b7ae403d601ff380056ab8cb4002e08086750008a0806020fb200054092d5bf00001880d204a094003847ae3c0018241d5c005a825800004c039648001e49aafc002a0800565be6848800208000592c30a480360ac478002808009e3004ed880201fba58000a119004000c01a3f4004808c93490000848044033454002a08420ad0002c080788b4b7002160e596c03f4083575b00021c821e080028db77d00812a06b10c004a0277880022a056b4000608023c90343988006082b77700012c8008080b9a7003f2c80100b6fdc001e3935100162086dce7000024801a0a87e2d0000088042083bbbb0002bc800c135d7c00169740d00006080033b08003ad01e6cd003c083931f0005dc80260241400048,
  0x1d47c01b008568a5000064839a5a024000061e09540020080007f2ceb7480040802a6b0126fc8062080357b0008188058056478002c080949f0005208184080006b063528816a95c20400c6080337f01809880240a47b000640800b110ca758803c080368b002550800c09ad5800200299f80024d75b5000ca080061101fcd4804e367b6001b0080fd99000780806878e5f000120c886c004e0803929035750803008026dd00137080460caefc005c08029c300060480dc05baf4004a128300017263fbc4003208036ad005d6880c60800b8900ca248196080035f097b008272089ced10000ec8078082452d000074801c092a3c000c080112d06cc9c809c0662c4000e083f1df0000b880240801f9701e140800a3d415400a86ab2f40024080215f002f7c801a08001af011120803c08319030000c8802808021af003048802c080029508004cd0064c1005408001f7007628802e,
  0x80794b005590804c08006470029e8800e535ed40084083c7db000094803c484514003cdd4c7c003c0805c2900ac7c804c080062300b694800c08ce57b00006c802608003c7024c70801808068b100d9a0809c34f41800040e9d6000126c1e6c00060917f95000030806608006b9002a6c802008000a70b0204800a087fce1000030801e16fcd40008928aec002802aabc00660800c31615bb8801408087a100a1c080b408029a1004738804e1c393c023208003ad25c1e8816a02cfe400d65c4a380042126cfc033e72b1980036050abc005e193ef00096021c9c0038081b1b70002ec807e0752a80018080eaf50043d8807008267770000788018034a880078080092f004278806835e2f80010d9822800060800e710135248096080029301c5c08020080003509d40080ac0800989b308c880140801633008080804e703dec003a080076d003ed0818e,
  0x8001df0db2a4806c083252b00089c802a0664b80028035d18002616021c001608015830d33b0802634b104003c080015b0800277018f8d00040800be101a6ac806c0800b93001be4803c08026d5028c448002080011501907080523cc30c005408030df000c3c8050080708d002a8c800c05431c003010ae94000a080035b1c7b98809026f538005670534400225738b80560080c115000e18818a0802ce1001d9482060801105011a58804e8a667c00520801a69003f48800808019a90039b8801020788800960878bb70000cc8024080006d08005b3030e1d006c519d8c004299c798001a080099b046834805408002c501d9b4803c0b824c0010080554f0186b4802009106c001c08031210087b48050360434001808cbd9100007480d214f8b8001208003051edbac804e080095f095a38801c15fd50000e080010f4fae548010d12e2400420505b0043808291c70002a084b8,
  0x828ecb00024c801408303c50000bc800608039eb009b2080c6078b74002a0808c8f0001c0803c080005903138880dc4468b0006cbddf680012080022d1e2db4803c0d7604015e085c2ed0000a08264bf68a8021a056c34003c0801faf085df4802a0809497004de88026080035f03d2d4808a0801855284048800a4516ec00180220d400120c4770004808014b7000e4081ac19f078010e264bd4001271cc3800dc0883fab00015081948afd78001e32e85c00306287d4002802e644006e0800e27209e008052b225c4001a08021a107fee8800408004e100c720801e08000ef02c79c80020800617069860804c03694800300800ed100eaa88024080138724c120817a08091d900132c802a0ad2980614081e1f3000230823e052d4c001e0801bd70049f88026082c7d900070c801608003c753a900800808000ad020590805208058c100048c8030256d340044,
  0x8161b3001a7c8224080de4d001a1480480f399403d80816da100098c801c08103db00333c801e089b5000620822ccf000d3480160814021000540813208029a107cc4480f008006b9073b9c81aa081b74b00037880147582000058080152501c0b0803c0804c1b0009488026080e189000dfc800c08136ab0012448012080026500feb080160805da90002ac80660810d930013c8809c0814a010001e081760800f5b349864800406042c00140fcaf4001809128c01c80802bcd03289c80b408097cd0015dc80fc080a83b000334814a08000fb06a0908052081c4630002648002080013702184881f0080621d000258802a08c286d0000248024080026bc87ce4805adc6c08005408011c5001a1080b61095a4001e082c43700050880ae062a7c0052093558002a1b82a4017438be3c000e0484f0014e08000470800595033b4d00240801a7b000b1c808403701401f4b3f90c005e08161650000c0803208032b704357c8004,
  0x571ea800660a3f8c00080803d6f00053c804608149cf0001e08002199cb4004242d9180022100003592c67c80482163b4001a1e7c1000cc080529d0018f8802e080178d2971ec800e080468b04ce40809006d0a0014a066cf4004806994c01d8579dd4021e7938b000040802e3702272880320351dc0016026e0800480800047080033b035b0901b6080465d0245048018622c1400140800b1b00568c807803a07c03e408003730ce9b4804e2f6150006608000a317546c801208003130422e0806403d218003e759a7c00cc38e2a4000415dc44002a024d3801d603c10400c636cf5000fc01e0c800040803ec5001d70801808002e70aa1c0800602b2e4006812f9f4000a0820b3d000150808c08005cf2045f8800a082d85300042c800608025bd01954880180803c4f03be6880660805bb10119f480204683ac0058,
  0x74bf0008a170da4000c080543500055c801e05f038003a080031301f3ec8002202490000a080b0cf000324800c080153701dcc4806208003a900a48081480803f0b002fd080080800f6b0033a080040805e7300de488060876738002c0800e950cebc0802808075bb00021080f00d67d0016a08000fb826b74804008028bb001a1c802a3ad9280032082e4d50001048094081fb650002ac831209c4f8032408029870024f080680801da7000da080488d187000120800f0700167c800c080201b00192480120803871000430804e0ad7640090080224f00829c80100273e400207ca744002e0312d8005602d36400120b3108000c08005e70267708112b468340036080c29f00264080500803bd1001c6080a0080052937b66080d80c1b30000c08001fd028de881520800d3d139de481ae08011a706a458816a03337400160819d050003a8825a01d054014e08004bd00457880c0,
  0x97fb8002a08018770042c480162f0f280008b0cfc8005829a97800141f1e40003c50b568002a08170db0000f480ac087d69300006c8054080025f03d074800208001b162629080480800e5d01a4e080129b279c000c08630110000448010080850900d29c802c0815f9100054480061f1a2000840809103000b688052081a7f10002ac80ba0800823004500841433dde802640800259007d1080320302ec000a09a578008c3ec480001808001cf0800449008b31002a080050bb18834802a8bd9c8001c0ebb90002008000b301b0b0803a080038b004434805c041944004e4a7ce8007c0803d2100a110806e7068740060080091d00625c8048136904008e080fbe90003d8801a0e098401cc080100f04383c8032093654d00002881c0023cb8000e1374040024cb2274004c06c93c00ce080007f0474a0800c1531a80010080b7130017b8802c,
  0x837c5b00051480a28389880016080184d00ea3c8030b98d94002408001cd0109ec84ac0805713000b6c8198080232f004f6c8024204d6400240800c6d00139480067545e00052080124700768c802a4abcc800420805c6f01e74480a80803a670009848036080118101843880380805ca701275880ac0817b7f0005a080200803af30276208096080015b080026902f9b500340800d0f113f7c80080819025000c0480580800f4d1bd974801e08023f304731080307f51b00032ae8a4c001008000fb0197dc80740a2aa070000148028b76894006e0800869007738802a521e34002e047e98003203074c00160800233312888805a07155c000c08017b9001524801e0f25b0003c080170f18cd98815c29fd6003720800277021294832c080040f008b04801208003fd008cc0805a080474d001564800a310c38000c904560001e234ef4009208003f102c60080280801633111cf08090240ed00074,
  0x802c77001450803408191800d2035cac0014025ccc001629445000541c61580014ce67a00124080cf0b003f4880969b2fbc000e2ab21000760dcac4000608000c7080015b014569005608008a500be6c80b4ae3ff400460800f5316f518802c08008cb4c4920800a14aedc003e215c5000a208002412715d4815a0802f6f005c288038561ad80006080b107002684802808017c900740480482eca940062080457f00a6188036080103f00fc5c825e080013304b550801c63d998007e02895c0266080bd8b0004f081ce0c9a7c003a0800115025140c036097d7c00928fbd500084082c9f50000c88082080031d1f30ec801801e33c01260806f9d000a6880902d8ce8003c02cbb0006c10000294c6e18804a3760e400540349b40010080025f01140c8036650cd000383764800006080296905a5b4803a0807f3300030080f2,
  0x2572c008202fd90000808015490083608052081cc8b000c3c8072080025906f28880720802a9d004fd4800608f6d27000048802c080031d080074b0076910226142014001e5861e800068213dc003c5e137c001e0800841960fa88048240a68004e080316100708c801e0800125063c60801a08039fb00820c800408beacb00009c8140038e94004809b8ac01060a3488020608003f5003854827a02e09800f0080d29d0003d88014086247f000040804011f4c00024080dd150001f88050084748b000088803a08008dd0fa7c4801a080076d003550805aca3f94002408000c502026c80461b4c38017c0800d870048b080be0800335024ce480181f0e84000208000b501c480801e32675c000c080667d01e98c80d0080e02700021c800c0ef0f40056021d58023a6680540160080004f0800269109105043208051a3016a1080920800959025ef4800c2056b4000a08036e30007208008,
  0xa41f8006008000e30800397016e69002a088c02100001c8030162f74000a5485800002104ad40088080335b0027b48048080724300099c805401bda400b0112754001208003fd95599080700800d3f0cb070801408010250c56488040080183503571880c28cf7a401aa0801ab100c290803a086895100009c806208211803520813b25001e3c8020422ac4001c09192e100003c80320395a803a01a6838005408021dd0b2b9080240816b95000138800208028670eac7c801c0800d130047dc809008000c7020f348056302260001808027550ac870800c0294680088080009d08004d5042109002c5f80300004083bea90000d8802408007f70020a080fe559fdc0006165a8800a6080689f00f6548032080052702f73881d406a3000306201c9400de3f410800ae0802a4f0095a480106bdf6c008a0808c8001408004b19423808016080087156420480120805a850028b0803e,
  0x80003d0639c0806806e1b00178080002b142800800c080001f3cab78803ec2579c00220a3068003617a03c003077d774003208210b50004d8801202bc1c00060db148004c1d5fb00008085e9b5000160808478fa28007c0247e000d8080031d08004bd00c21103b60800371005c6c803019153401d208003e5004200827e199c84000a08001b70331b08038080e915002680801e081042100433c803c26b9cc0046566ac0003e08206590009ec803c15278c002a0f0f88004803b04800180ceb480010069be8001a0800df3014adc8034026db4001e0294c0006022a58000aa10c84c0040086524500002480920807fed0018e880360833e6b0001ac806a0ce08803120a5d59300000c83980ad9ec012a080006d985e60807829a2d0003008014991041908020084b0590000d0801e1740ec004c0b7e34001a,
  0x68514001e0803aa9001c3880800800e8f056608806603bb4c011e0deba0000608031ed0004d48014bea0fc002e478bf000180800373004320801201f5b4001408c8c1b0000748006027bd80438c0540800f46bc9d00024151ed8003c0f399000060800b2902073c80061df53800aa0803ad50100f480b80801ce100216c803208247af0005b08088bd966000144b8b88003a0864bad0000248018084ff9f00005480a851c804017c0806553001a2c8016080004f080006b0c99610006024e040002080050b4ff79080c6a1e15c004c080026b432fcc801a080049d0193488066080152b032e84804c08000610391a48024dbf33c00500df98401de08017410087908290494a700244080055d02b878803608007eb20193c800208465f1000338801c08008ef0289e0809e18301c001208046130012808048080cc9b00361080d00800905004710800e0801525002b9c803a,
  0x80001f08000bf08606500980531ec001c611ab40024081890100080480240800c9500297c8018080074b005304800608031390053e8805c0800cfb1a61408046083ae6100063c80380804ee900032c8048209d740048080021d159d4c803a080006d1f47308014093afdb00002884ae05a59400f208001eb01065880344ba92000422c025c002470bf3c00cc2fe61400420801aa70a1f8880620804a7d0005cc80120879fd9000050808408063d9001318803403ca2000360f363c0014080489b000b84802a08041cb000848812a0801163005cdc80420fc36000140810567001208805402ea5000284f2e400084080188507267880440315d001500803d910040d080600801e890569f0800a08005db00c8dc80a80800853004824802c0801d9500970c808808007090e9de481ee05c8b802da0802dc50083348008067b7400720800af304aa8080400805395034200803c045408001e34f1f40054,
  0x28278001408001a370600080d80835e25000050801608003d7046314800608019b50585d88072080539f018d5c800608008e91ff368802a0802a55064adc82c601f2e801da080f6df00016c802208002b30bf550801803a4a0003829029000102bf5f00018080e6e90002a0803808c0b9f000070804c30adb8003c1285e00030119e80000e08010250099dc804608002655efba8802008012df063578804209d954014a080138718cb80828c08006d900640880b40829e13000600804849f17000360829b930001bc803c04be7c003c53538c00c8080026901b48480b405fc5c001603efd0000c037368002a080aa4700017480aa080115f18a4b0802ea4d2c402d80644cc00ea080364d002c90806008001c107d99080180841a7f0000e08076080fe1d000654800c11258400e60928a6b00001082d00cf3b0001c0813fed000168809808088f30073b8801208002bd075fbc801c,
  0x1c17780018097b780048c378d8008a0808e7f0079bc801208005c93ac500804808249fb000210806e08007cd0044ec802a08003df018140802202d2ac005c094d067000014807208002090203208030080008302470080240809b1700207880180802fc3000c28806c0804c1b001a90808408004452a6fb88396249154003a0800053080007176afb9007edde74c002c3c1774001007e1ec0008d659f40024b795fc003421e01c00980800da300cd8481320829c0f0007c08208080044f0281d080600c54f0003c1d5398000e080155f008d74800a081f5850000d880aa080087100fe1480d29ef99000040e2c0800060810cff0002dc8014019e1c00100bff4c006008003ad018bdc80180800f0b00d1948030309a5c0030080008b01a784807a02239000e808076b7002a00803008090950019e0802608157400c00800ed123a094801629e6980326080007f08000a34e5e1d009a,
  0x9aa32300001c80189b435c003c08088ed001b048046080020b05f3d0801e0a5d71d00000c801e08009fd00a968801808005cb014a1880fc08000e51d133080c60a3626d00000c806c1975bc00aa08003013dcd1880701e1278001a035dac000c55eed40012089d3800463ceebc004a080094d012f28819c29901003d4036ae80006084fb890002e4801802494c002461a594004608e2e17000078805c609e800256959f340012080006508006fd02b3b1000208004a9287c748046086b3f90001e0807208000d334d724802c08020e7000cd480ac258f3c008008033250571b4805202c538003201f25c001808017ff003fc4804608168dd00088880366d23540006080006d4167f0803244e7d4001c28029c003008365b70000b4800208106750009d080f6080050900716c854a08009550054f080380800c2f01eda0813008016f927570080a21e9aa4010a21eb480058,
  0x2a744001e08aa080024080080570881080360803e1d005214801408002f5005da4809c6e51e40022080258100bac080323ac04c000c080046900d08480181f2ddc0006066aa800180707f8004653ac0c0080043c34003a088aa99000078805c080006b454ae0802a058b94006017166400fa0800949650fb8813404be9000c08fd3b000e8128ca001fa0ae6c4015490906c01c40c69bc00e4081e3cd0004b4800c08001152a8bf4804008016930046bc810e080b4b50018c0804a080959f000d04801019a004001204ccc8000801ca48003619c3cc005a49d0a8000a08021590efe1480441a8b74003a0b6b98001e0322bc001e3435f000a281eff40104080309500064c80ee08bd5800cc6eb4d0019a080855d007fac816c3c7c2c0156b103780014dad8b00036,
  0x80072701250480500802a89072a3c80124e73700082019e24005a08001d308001f70b1fa9003e080033b03d06c801c0800a2101415480020ce4e002c203b7fc004815534c02f608005299300e0800a4b06fc003e0dba100012080f961001dd480040802831000c0c80080238ac0034080031d15c48c80200805da90136e480b4080462500272c806c3fb33c000c08f8f9900004c8022162a50002408046d500040880922e36b4000c0fbd7c000aa381c8004e08007c308154c800e1d81800030080254b0014e080640280680014b51110004e08046810003ac805405497c003c0805cdd001c04821008026b3000a7c801c08000c58174dc800c08069e30003cc800808090430002e4802a76bb2000280869de100009080020800a8101752480b2080046900703881220856e8100003482bc080041b0bea0482ee19be70003210c14400120ad728000c080144500adb0802e,
  0xf5be4001e0801aff00618880c4083df51000090800207f1d40004080430700051c800e11a71800187fdae800121ac8f40054025f84004008003dfa940dc81d6072ee0036008046e501276082643a5c5800a81dc2580024ab8b40000408000bf0136f8801e08000a36d9ac4802a0804a7d002a1880e60802f29004cc4812c08010850022348040080020b4582a4804803a764003c04f59c001408065f3003afc803a0804e1d00306080720a4f17f00000c8008080064d035c3c801c08005170171cc800e04f4f80076082543500099c801208a06e7000018803c080010f0c6990849404670800ac08002ef1ac1f081e8082570900064080460a0974003c080082925acc480020817deb000b0880240275f00124023208007808005cf2d5b68803e080a1ab000874803413224c00380803cf1004cf4800c09d58c0006080032b004fc0804c1021f8003cd75350004e,
  0xe7d5400ac3cb34c004e04a400039801b010014a08004c1aa045c81f808037a3008e4c806601f780001c0801a170555d880060820f8300057c802a080d42f0008e8801e673554002008001f33df364802e0254700018080267b00282080f2080025704b1e4801213a8e800120801a89018d948034080022d48ae3c80a20318d8003081bfb8003249615c001c0836dc70000b4804808008230ce7b48006441450003e4c273c0018080bb4f0096d480420804eb3009ec080580801d1b0035d0815629a39c003e12d8b806f4080105129b680803e0eb3c40022050f4000020899b4100008c8004080512500546c800ec463b80016080010115c4bc801e0800259cf003080300800481db4a108020152890000a0802d4300c06c8020049424000609421dd000010801808000c7125500809404f8a8005a757efc006e0800241093b48801808000e904b6c88012,
  0x82357b0011f080640816bf1000678801a0826ccb00008c8022080009d08006bb019cb10050080fb4d004cd080040804511001bd8803c0801f4900a47080147a0638008e106f44000c0821e930002ac808c07469c000a2f77980012084a05300003c804a080f6350023908028a336e0006e080071f004ec480d00803bf505f37c826c76578403960818bf30000a0803a08001c90488948036080004f080008b030f0100306d6aa00026080f551000284802a080250101ea00805e0800a7b1909bc800e08149e9000728802208019790311f4808a08003715b6350800e0206540058080016f00dac481640805617005cec80ba0803f7d00050880ba0802905000d3480ea2c9c8000040358f8002a081a07b001eb480c00800ad9001e8480c63025c8002608001672fa76c804808002e700a384800418e604000e09c44cd00000880600800f17084658800a0800d1f00161480720800dcd00d9e08056455b5400e208006ad005eb080440807c8b006de8823a,
  0x8041ab002dc080a4080b9a1000908802e099fb400f60800043080008b053eb102880800dfd024c60800c0da0b800860802fab0016f4813008001d337bd1480122d2058002c060e600010080014b01a400801e080095501a7fc806243e700002401ceb8011808004b100577882420800151080023b0170450012080079f0092e0801e080059500512c801c0800fef006ce480c205099804ea08550e50000b480360801df9012558809008268b50004c8800c15ab300026500ccc00220800751003360801404b608009408014b735f430800e13eac4005e08001750340c88014129ef0006a11d09c00389645ec003408075f5000da48012053ac00014080017ba2785880184807b8007e08666c7000154863006c95c01980a312c0052b22eb80024080064d0075308012083cdf100032480360805d550002a0802a786bac00c206d1180040c8f7d8005a08037df0008648002,
  0xdc170800462e99bc0002080059900633880043bcd90001e080943f00104480d80802e7901494c801269f6c001261af574018c3bdb7c02de19166003de01ab240006080a3490021888024080052903bd5080b27f8ef400481192bc000e080047f05d0808006080735b004e14804e3ab4d8006c08000d30ea100802a0800e95066ff4801c0f281400664ab5d800a205b2b40032523c00004c08008e1195ca8808a1b7ecc000e0801ca3000b48804608066eb0006248006082eeef00072080c0081c60f0001e0800c0800f5300388880025dbb34001e9bff3800040805dd70018c0803608a8f0b0000248048088641700006c804e23fdd800620570440052080137b056dc0806c0b8b78001408031c30049c0803615211c01c808003c702281c80780801d23150be480f00233d401da08023ad0287c0801008002f94385a080180800517077e508018,
  0x81bc7100065480f07933bc00140806d930011e4808401f00c006a0800455253f0880020800abd7c6ab48028a2330c0102095c700578080034766548080105cc5e00014080402101005880600322a8003a080ae4900831c80180805aa9010ac4814c086c0c000404782c010a029f2000307f5640007801d8f00138080149f059ea0801004e0c0003208003a9024e14800a089d06f00007880482b8df8000c06ba600014026c38002e080a0c90006cc80120310c80002080010d4d97ac803a080013701f8008002361b04000c0838cd70000c4801e08094e1004b68808e0802395007d3482f60810df5000b2080c008004a939f0e080c408150b900043881ce5d6e1c021008013ed0015cc801408027a700100480303856fc009c082702f00016480468a2130001a20b124003a864bb8002c0825e010000708060455f5000540805c77009c388060,
  0x80257304f17c800808006fdc178b4813208000b301f58080100800f47019560804e084268300048c800208003c70d4840803c08712800280802363005628804e4e1c1400060802e970a4fd0806e080476f001ef480340fec04004808000830255cc802a029d780074080017b009c4080be06c17400f80a063c012c0801639001f1c801044034c001808023ef00e82c8032022298002208016b504b89480e60e2e680010061b18003e08003050dca3c801e68dee0007c080029508002bd01a6e90026080039700412c81ae08000c501a340815c0800139040308800c087a8cf00003080240800199037c3882f4088c9210000c080080802fa5000850807008000d301f41083fc0811cbd000df88060080006b110b98800e0fbd1c00120800ae7804bc8803c076fa0000a23628c000208001c108003df010049007ea04984001e01fc70004e080160900353c802406742c0024080146f011cec80d20800029080044f085fc1000a,
  0x42b41c00700800f6b0079a48030065a3c0002607c28005408003010190c08046028d4c00c6d572d80008051ab8001c67ede00048037d70003e0807beb003a1c80a0169cec00da08000fb080016709d8a10102365c1400b80805071000bdc817a0800757003d688048071fb8006e0829ce100028c80b40804f070016cc800a5a2eb00050020a5000f00805e8500917081b408001af00b20881140800de70010808044080e68d0002d8802a526d9c007c0816b0d001b84800e08008ef4542d0803a08000e900fe4c807a4033e8003408006850d35c080180875ceb0000308074080bcf300080880460819dd70003b4801212cd68001429e1b000be080655f000e6480da0805435000aa0805e08006b901aae4809e08004bd20d2188006c3182c005a0800065065a88800c5b44b000ae08000ad080013d0a859d04eaa59de000020cc4a0d00000480780800be9263a1c802e08011630b031080ae,
  0x8006790231b080760800c837e360c80020803209016f60803c0a3738006c57f0b000165749ec0012224d00003808002d70504d080e808112a90029408014d04a08001247d404009c0818b270001c4814e4645200018080233310e3f080241c7c88004808001a35885b8832a08001af34d8d483b0028e8c004008018c70009b4805c08587c002208116a10003a8802c74795000840800e5d00f57880223a99ec008015fbfc0078080003d2259dc802e08002a502a6a8800c29aae0004e3bca9c003c87e61c00020800b9b7eb19880a8084ef0b0001e8800c08008db007ee080340d36c80002080972b000e2c80287f8a5c00303a917c00c841f51c00ca080232f09726080d26f177c06720800167025bd88008829ce80006173e94005a08001f70524f8802408000ad080045d047801000408038650005e880746bb5b00024080238300cd28804e,
  0x81183d0001fc804044abf4000c081573d003174804a6c5758004e031acc0010080ec6f001104805a0800151034e48800e0837e7d00049480300802ecd0011bc8048082238b00040480480805ea50007c4804208160b10002a8800403fe700072083f0950000e480ba08024c5001638806c080035b189f6080504ede40001cd5dd8801e23f1f84004c080055700833480e04c8514001208007c9161e58801e0243740016083047f000720835c0800cb5007978813e2da384004e0803457056a50802e02118c0006084ed37000168806e0ef5c4003a026748009c04b060001a08016af004f24803c26357c006c26893400163dd790030c4cdcb8004412eef00010042d50005ac54c6c001409496400f0089eb4001c06aac401dc0478f402aa08304090000f0800c0800a9f01645880aa4dbde400280801b2f02210480f2,
  0x8005db02f3c480ba08001f70538c88002025bd40016080013908001fd10e469002a08011630020f480560808bdb008548808a0800dff318e9c801e02fa9800220803feb00054c80420871843000150801a080d5490018a4807e284b0000900804339018e6080fa1b780c017004370c03fc1e517401920801f1b01cc90801e02474c00460800bdd0071888030620b680078080043f005c88801e08020b103fce4800c80784c001a758b900054080010f0749a8801c0800e09053a308012080010108002b304fefd00020802da90a446880060800acf00f66480842ed27c007c080047f022adc809008000e30800259084edd000c05094c0078080108701ff2c808c0e009c0064087119100003c805a08000890f7f80805410567800d20fc32401be08002592220b883b80239b802c4236f4000122cba9400020803c0d044a988036087d2970000c4803645c1c0002a08ec2400a21b4c18002a,
  0x80017f3c6378810208686cb00011483000800515014dfc8152080022d0f3ad0818c0800335080063d004bf90004080007f0e9c1080201092d00012100001d33aad480280708fc003810b064005a0800d69003358806a08000830e1ec4801e0803d3f00ef88806808183a9001628805e0ee014004808005a7695244815c0801279011c34803850548c0036080b2fd001e68800a01ca7c0018138eac003206bfb003363aeaac001008021f501244484680819f6d00045c803802888c002e08000610435a8802c083573d0000b0801e080010d031e8c8006080ba1700ad48801c0f369000200800a3102c650809609e05e9000014801830e6a4001808006410305a4807c0828c3d0006b48026702c400076080198100caec80720805e21013c5080120903fa900003c800808006d90615ac80640800b8930a7f480ba08014cb079980806008011fb32eec08258080008b0a9650804a494e1c00be08000710678008080080042d015700800a,
  0x8081890009b8802e0802f5100902480d2080359b00052880de6d667401920a1c880144092f9bb000030800e08059ed005d2c802408001fd00b9a480783d126401f6080002b2bc410c06e082451b000dfc804817de4400160800119080015b02eea90014080d1690067f080460801d891385f4803008001cd080065301116d001a0a563d3000010802a28b6bc035a48615802aa0803df30079a4804e055e18002a0800b510021fc804808016ed0071f4803e678998002208005d50249fc803818148c00b208016d300318081a0080046901ccc081c80800281799f10806a34a88c0014080052f090754800a09d26000080802267005390800a080059900b73c801e046a4000684392b000100803491006e708096080d2a300200480b40813f990005948042250bd8001e08003a117d9cc800843f834000a08045af0003a880448f9d50003c17004803a6080827b0008dc8030080e66f00171c801a696d480010,
  0x802429052210809608090fd0008fc8022079c8003c00800a9f5a72008014088c45300009880220801c5501d28c8006617fe800146f14600060080022d52bb6080220369b4000608005d52258d0802008000c1cf4c30802e56d3b4003808013810017b480301e1a84006637334800040c71100014080009708001330239f900520804bdf000384800202d34000065eb6bc002844d2dc009805c1d40052080da3f00027081160946fdd000014810e0802c9f023c0885700a3d58d0000088060d553f8004c0f081000e00a1c8f9000010819e078e8c000a0803e6300dc80800c081196b001db8806008005290ae76880143ac28000120803f6702e2a4805e080146b0638a080243f94080024080395b00057080500800653056530805e08001af74568c80f60420d80144081caf90000c0802a0802d71006fcc800c0802cdb00068480b07bae7400720804e050005b0800a080115f1abfd48002,
  0x80035504f78880600800407ae5448807a0bab62900000481540804a1d002e4480669439e00026080040f05c7bc800a080a7ab009c008020131ec0000a053e14004a6bd838006004a428002208001c911a30c8024080007f08001c101f3a50074081e1ab0001cc807c0223a4001a08020890663c8807c0b84400032080071300908c804c08002e3006d74803c080001708000df6e391d00b60803e870327a0811a21f91400a623d66000f801da7000900802231000770808a0803b21010dec816208013d505ca9880cc04856001d8576cf0023cba9878001c106f800018083d30000608009a900ce7c80fc959b8c0032080015105e8388028051d9800023e65e40036408568003606fa8400160801ad7014c708036d0ddb400180805e2d023f1c844a0277e00054080073711c38880320315ac009a08000c1802da0803e08000610bb7ec801808924d300001c8042,
  0x44c90005208003351e35ac80023017380046ab833400140dabfc001e4fac0800100800bb70156188048852168012607d694002408007136d9fd4800e5a23380094113a90003008006170edf30816218876c01da0808e1500130880a4080009510b7f08094028848012608063f500027c82f4080074b002e2c800e0802bcd0088e8804c080003d08ef808062072aac009c057644008a0962900010080018d00add0804a0800577007cac80b40800371015214802a100001708001cd0d8201001c080051566bc88802008002a1040aa8807e09379c000c88083400100a7f6400aa08000a317470080240800185028c18801c0bda80001a02fb6400160800097091e6080204e1ae0004c0801381004848800e028b94003c4e155c00ba620a400040356dc002ae18826c03c4097d5e100000c800c0800151015444801a52e3100004,
  0x98ae3400740810519003934805a6f1730000a08004550aaea480240293c4001208001c93955b080142261c8007e080a24d00083c80a6080018d08002a50198c1020008032c9043dc0808a08e06c046e08001bb14671080120e755c001204b3e8007c029910007210000e914811c80020800c730049e881240819c45001f208030043800007807c830006e7ee6a400365db0680028080546b000e58805408003b39fc150803c0824dcd000ee8800c080ce7b001a40804a080162500557c8036080071300454080040801ef70ade68801201ea14003e3f36c80012028334008a0bb42000c0080004f080010d0d50210256080467b04161c81d0086303100002c826a3ba4c000300336a000fc0832b930000c8802208008411a7c54803c6dc92c002c08005fb02ee94804c080153d001c1480240807663003714800e080095503597880e208000250800049a027ed40440815659001e7c801038a3cc000e,
  0xa4d4800323a3cf4006a081675d002ee080140801bd700be78807608f6f400180803b89000d74805608031270005908060080065b00f110804206cebc00ca080296500d8a8818c0800d0303798081d60802a9d010514800a2060400182080492b001894804c0805f63000384800e0a830800400800ac1516258800208000612070c4c016085fa350000a88110394168002222f08c004a083f1a50003a08012084a21f0000648030080091db2444c80520851f25000168803c6b9040000e080af2b0045ac81b404bd5c02e4856e5c000a08030df006ae080021a077c0066027df004180800bb909dfe0807e3f6564000e0830c49000428802802c11800b408faf0000810000250af28080220a1dfc004207ea68003c080be7f0003c080260710b40040080e903001c8c803c81aecc003039d2e400080800d010b64c4800c0854e030001f480660802b3f001318802e,
  0x800da30064a080c6082f7ef0000ac847867f0ec001a0804c7f001610804608240d9000aec8014033d3c004841ca9400460800035080006b495661001e2499240012080107b0c47408078b70ab000241cfe1800863256b400240800a7b006db481da0801ce106a000805208007bb1d5fec801408008db72def4802a2595a0001c08011ef0374888002080069d003c04803a0bbcb0001808000a302d60080360806d2b000984800c0849cc01860808fb90002d080301cf1700078056160001402d9b800b401c15003220824c4018808187ed000304804608007cd011970801e08001c905c70c8050225644008e210fd800363ee53c000e058a30000cb5a998003c052220004608001e797fe24808c0da44c01720858963000138824008004550513d8809e0800be9001d8c8066b0ad1000160801619184704803808025b10007c4800c0832dd10002e48022,
  0x802afb00209880301bf5f800280801b3b0334c8806c0808a8500b3d0801409e01f7000008802a080005323aadc80460cf82800cc0800a1f0028b0801208017a500204c8062088406100002880de15b05c00580801cf3194f4c806c03777c006e080050b0c7a6880220e68bc0026561418001e080a5f700114480fc1c557404a2080a427001260800e08036d1006c2c80ac08007cf19acf480060d70a0003c5f24b800140802a970b20c0804008001bb08002ef0530410026305c74009c0800a996d921c800406672c00320300d000580a4e20002602c9cc0084080018532927c80c6b42840024002f2c00004080f38b002478800e29914c00160800e9501c7d0800608004451ed76480120800bf51a844080d22979240006080035b9f1fb08012079ee40056080b821000a40804c03dd2800a89126180048283f38004a025c64005edbacf801ac,
  0x800aab10aa64804c079a04000c080283d03120c801e578b2000060e49b4007e0288a8001a0f03ac0016043a880080080014b080065b00cff900041c3ad000ae0cb9dc021608002ef0204d8801e08017412d61a480320f1fa800420800af1002b2480660a8ea8035a08018d1000aac80e2080064d020f4082480426100004080a44d000c48806008004fd166cf8810a0800ce537ed64805e1e06a8001808024d9087af880740800185080020b02060100062e80940006c4c1d80022082e39900006c8096c61ba80030580de8005008097cd001118801c08002d71e1a40800c089efef0000a880560809fdf00218c8046080017503acb08168021120019a0b71ac000a056508004808096310065b88054080033d08004e10080a100ce080008b080010d10c5d5000a4b6f9001ee328fdc03e8351da40044024164000c09450400100801a170156e48018080254b0013d4809e,
  0x811a73000758804e08010f1070b0480ea0337b800b22eabbc020608038210007d880643000f001da082fa5500036c81160800e9b164ef080480f716000464fb39c00060a7ad800924e66740022080024142192080561db3c400401aca9c007812ba0c003e046bb800160801a510059f4801208083d5000258803c7d3340021e080b45b00040480e42abe6c0018087281100007c801001c2b401943b3d44028836dfcc0006056308000408019a302d7e0802a04f0d4011c0801253005b1c8046080019926acd88018090c28b000018807a08261eb000ddc800a08034370009f08072082eead000264802a080050b00511880a24c0e0c001e08000598230f8804446933000de082ba7d0009dc838a08ed4fd000040801802d770001e08003fd920b9c800a108cc000840d4748010808efe2b000048807e08038c9000dec802608b820002a,
  0x800c6100bdac807e0437c80022082442500036c804804653c000c10000d311640c8012081434b0009d884ec6f20700126080010d034c448014d2d2ac00d8083ea8b0002e481123510780018080010f02a5888020080ea7d0048f8801c64fc20002a53b1dc009e6e899000060b2054003c08017d52a544481cc03fa74001439f214003c04abcc005a0a1da0000408002776417a8802c0474800030ad20a0000c0800de7385258800c08028d9024b90801008000b505faf0819808023f300102083120800577185c4c81f8080041b21786c80b63eaee000040b3dd8004e0800f530011f480d4080142f304cac804e080080f0bc70880100800151217158804a08558eb00007c8042080002905a40080043b5ff80042034104002067ebfc0030080006b08000a3058e5d003620970800e208000ef011e44801e0800119011988800608007b503fe64801a080024100c6988078,
  0x81861f0011a080122008bc009664b75001d60811813004bbc804c080312d01b5ac804801cb9c00020805567006578808a08004cf0cbd2c802a86477000600804d1b005290801e0801ec7007afc800c08021b3006e8c84300989d0100000c804208002e300ad58805401da30003008005772e635080080803c3502090080b40910e800060812cf7000434800608086a5000280801e08559ff00006480780800b2d003e6c8028080033523391c80f207df200006023cb40022485cd0009c1b6fd800680805c7d0055e8831e1eb2fc000a08254cf00115880080b78c80040080004f0311b880f005374800740800d8b007a208064080017f069f488006b7c3b4000e6165b000ae0809d1500694c81ce643ca8007e080f8590024f4801209b30801262f168c0058080046900a1f4801808004cfaaa8dc8012121e7800b401ec60000219348c00060801ad5001db0804e,
  0x442b00018080003d080006104d1610002096db4001e440560003003014000840800493007208801e02a55c00100808a77001eb48026080195b13bf10804008001fd0d3dd08336077a54002c30042400183e0aac003a08001eb04d418806c08001f70800269042c31000e59b724002e09e7a09000018801e08514510002ac80aa0be6d8004608c19c02c074eccc0078080392f000cc4821408020690009cc80960800d55363d9880060e72ac009e080017f015350803402d9d8001214703c002caa41940010089bfcb000054800208009ef09a3a8806c08044ad004f708078082f7310003a0802e0800239011a24805a40aa30002c080a5a3000c3880a0080177b026568805009ff189000008800acb322c001a0802519000a1080ee08004191218248278154b34013c0801aff15f5f4802609df40006a089f0fd000054827608020e3166f80800e12cd7c006001bdfc0082,
  0x808b5d000ffc806608011470f3c7880660de1bc00140f70540156118bf8020225bcfc00663d5978003208004450d7a6480a0081ce47000bf480360802a55008f28801e082dac1000354801a0804ec1000668817e0f6fe4009e1c0520000493bb08005a080dd5f00066c80249b6e1400260801fff01f7b080240804be500143883fa08053830008dc80381ef41c0046ba8028000e08008ad01501c803454d08c000608006cd0290b88018080015b023058803c0801b4708f6a0806e18ae44000608014e300d4f880400800c410584e8813208006ad005334804a0805fcf00040080602176400054080017b69383880e40eb310004c080033b00c6788018026a7800da0800a1f06ff04805408013af0168d4806006a23400660bd9e0000a2063dc008c01bfd400a608059bd000a0880180800ed10158588012080035502b14c812c08096a7000fb480c008000ef080045502793d04b6,
  0x80ebdf0009dc8028080079d1cd8148008080471700a0dc801c0a7514001e0800e21014388803e2263fc00580809f8900ac8c801e47b320007e103224001e0800a93010f08804a0791540042080060d02ef30801c0800337010b188014a1f9b000280274e0000208004eb00319480060800709465d70800402a768005412f4e0003c080163d022338803e04f45c002803d194036007061402540805b670002bc809a1731c000bcd3323801f059b0f801d008444b300026880120800115080011b0952cd000a080013900f2d080020556b4001028337400181000071141bf4805a08066d10003d8807a0806e9300064c8004080008308002bd0f24fd00140801a8908b3c480061ca258003a36d4940296040868005a080e951003cac81260a8148028e2df88c000c0801dc5002494801208001e7545a20801c08000294c7b38801e0ba7d400480579b40024,
  0x807f19003d6c800c8df38c0018080074512004c80340288fc002a0800427303120802008002930077e0802808036350006f080740db8a8001806b428008208006a1004bfc802c0a9594002801ce84003c085d7d50000cc8024080064dbce02c803608011a70a8c6080200803c7101df60812a29b0a4072008006531ebb8c80e4080003d08c6048012235560001a2d8ecc00641c379400060800137d507c8807808005d5013218805008025e108c9d8807c08009f508c2b08038080127908eee08030dbd540001e5f35b40024026f8c003683a0100004080017f0167e88074080ca25000ce08024081b79f000d5880120214f4001c080006db983a4800839ba640036080004f080007fddbf41000a0af38c013403a4e400b20ea66000b008abe45000080841e036144006e0d3ef8003c0804b3b00365080c0080008304fd3081b04a927002080759000032,
  0x80170900ba54809e17e868013808009e3dbada8801c05cfa0000c08000c508001b120dca900ea080025918f954801e54e118008c080002908000b3343ca1004c0800d3d6e4c18800ec5b454001c0c5424006608010a50099d88144080006502c3a0801e08065ad000d7485540872a9100004480a808022bd027e0c801608001c900bd008074080263b09df28807c8f916001700ec54000ae0240dc00d8cebfe4003a611f40001815b4f0001ec74f7c0014109f84000a7884180050698978000c08000a30733a08010919ec000020c81bd1000004800a080002f3fda88803813b96800520800083080033d0b393500200d0de4001005325c00986a71ec003a0801253016bf08006080202d007af48102080038b010200833c995868053c08006fd0884f080222e64c4004408040df0021748042d90fc0000408167b300010880140821a3f00083080580a6860003e,
  0x31dac8002e080035fab549c8074080759700058c8108081f07f0003dc81c208021b5124810802e08006490066e480780800fb306aa7c801e0800ad939db188084080076d413b80808434534800240200d0002a0807a7d000b94803e0806ca90095e080420d8f04005a120598007c039390008a081dc2100152483200800c7701b75481840800e3b1d89a4806c0800bb70451d480722bb0a8003c02e9e0008c0800fb5059788801608e78b700006c807e3a1e20006273bc64002e08000c10c5dc0802601f6ac00120800e1714357080120693140054047a4400521cc020001e39a67400e646aba800d608003b30087848054b9f9f4003c080134517f01c8008121d44013608144e90006908170080017579e5b082f41f9088001c08017ff014f10802a0800b1b004d04813a0c3098000a02bbfc005c0809bc5000a6480662bd7d0000c0800a490216f8806a,
  0x8035e70004808086a2a61c006a080015b01776080480800c41001770801e9e42c4022a0735800090080120d00aca0800c0800599006158807208002b301330c80121231c000280800833005df0808a080033507e7d4800808024af044a148034d4871c004e0847cd70000a881a0c8c438004c08319310000f0803208009d9008ffc8046080002b9c270081b83d62b001740801cb7001028803a0801d21007b848048136ac4008401c89c004e080fd0d002a0080924880ec00840800d1f0243ec801208001a500a6d0800a031b24002466534c01080802f8102f15480b60800bb70a4c6880b80801f75000a988194082022b0002c08072080b21f00025c8088082490b00015c80de080040f006270804a0247c404b6035e300054113c38001c05e5900030050af000720800a390079bc801408122e70021dc80284a35d4001a09b8c0000a33dc2c003c2f9e140026,
  0xaadf5c022e080022d00d6f080100807f150049b080960817689000edc82c0238e8c003c080014b08002a109fcbd00160805e490010e0800c0279d8005008024d7007768805808e4b8056c0b4b6000223e0dfc00140846bb500022c80160358380012097344001208001f308002f903fc01007a08013070ba184802a0e829800600806a3700507880160264b4002603cc80001e0801915040f4c800c080410900cadc800a080027700bf888024080072788f9b0805471f7d800623742cc00fa2bb15005c6080038b03d3cc823e02ca18002a08031c300260480380905f17000014802a161050001e081036d00055c80280cd9d400120800815002b20800c057d08006008003130583c880021244540046d2bb080050093920b000028800a3686ac003c0800511146d2480300802ba300a8cc800c06606c000e080002b07cf28801c08001610b57408014080177700fc98804c,
  0x8020ff002f9880c008016330038c882760e566c011208007ed118ea88266080078db7f08c8190080024b0707348204ab7c740036082538d0004c8807e02681400026090c80036af79fc00461b87000018205b90000c174be8000e08149d50000bc8042047158001c080033b227e2080b40800337071bf8801e01a634001433dec4001e0803cf7022238800a4f638c002a02823000080806a670003a0800c08018851de1d8816c04a9d000f808ba2270000808526244e24000e086ba1f000188801e0800a75004804818c08000c708001fd04d65d015c0800d1300130c80221c3788008c0800a1f005a70803a0802353028e24804a080a6c90004a8803a0800d3f0013bc802408001eb00a05c803c29670c0002082956f0001908022080e1970008948018021744002a0802eb1000bb880780800ec3171588806622dde4003216ff88000c08b250003a171a5c0008,
  0x800059a021e880a00a8408009008018d91612f880060801639000d5c80120894271000048811008189c10017988346c7449c0272080029301fc788004080030101ce00802a08003f502e734800208ff78001e080195100aa44806c1d50c400e4093f2190000348034080001708002c50a14b5003c104c9400260800a571c826080100802527002e808024253b180012085b2cd000054801e041ad800d4080047f007c10804e0800d2d064fac80040803341018a5c80500357c4002e2e1d9000d4d9ad28012008157c1001da88664054c60003033fa80000813aa1000307eaff000420802eeb000fc480a008187390005f4804e080016713bab080061b726c001a08011e70080f080180e1740001607f83c001208015c1019d10802408020a1005718801a080501d021ebc80120800151080041b00f61100e8080089f579180804a1fe6ac005a0f27c8001c0800c955a5d0080200803325001dc0806c,
  0x424a80006db1024003c5db2e4005206b1c0008408002ab010b78805608590400a208694450000c881cccddbb00284085017300032880ee080009701a19c8116080098f05cda0807008005290563408012100000b7648148018080a0bd008bd4800e08002cf1083b0802e6f15b402a8080047f0077fc803609ddf8000627b3ec00c6453e60004c10b978001e080024100708c8020059114000a0804465036c18802608002bd186e848046081960007a99ef6c06b80823f77000564800e57bd200060082579b000820801834fcd00030088d04100011080100451b0003e05e204002208004d5024c9080420800fd3014d0c806c08030850006fc80064660c80012080109d06b28c803208001bb013780805808000c508ceb080686b9b0001f80eabb000180d6760002a08002c54e2e94806008085400464c11c00030080074b013f20805c,
  0x558c0000ec1166c00601fa644026a510fb000280800209080033501dac1004208028ed00c3fc8006081b03b0002d0802c0806a69003ba88030080008903fb78802a08a7d4900002c82041dfbdc00e4080036d02657c80060846919000148804608231400a808029ed00093c80300800af3377d3c800c08202bb00108c8006080023b2f1c48800c406b9000480800d4f137ac080a8080013701b9908020080a4d5000bf0825ecc3c7c004208003d770c090807c080144d05f5388024080011929fcd0804a4a5afc00040815cad00075c810e080421f0004088012ddbf44002a0c43800138081a6a1000750828a080a8c1000ac4805a0800b7b045c28802808167cf00088880060329c400500ee64c00042baf4c0062362380000a08004d5003894836c080008b080026b01c4ad004a080002f0b210081781dd870000608021af041d548036bd4938004a0800b9337cf3c805a1a7970003a080002f80f994807a,
  0x1e2e0000a0826ef10001148012047b9800200818d1f00012880180800071050428805206a7ac001e03b8f8000e0e5384003003601c002a0a5cb800f6080095f0281a480d231fda8005a080877f00033480041911fc000802b814005a04ed78000c08030550009a0805808001bb01797081e225c9f4024408e51cf0000248026080ed2f002368811a08b211700001c814e92fb38002a08027d10353f481260803491006a088060085afc500007880c0029148014a3909e400260814d53001838808203744c004a08009250267d0800a7298ac003808017770ff154806c09b02c001808008410043dc80240827523000134802e030000001e08305dd0001d4800654bd4800140803df30581b080ee733ca400a4306dfc00ee08232bd0013b080a808003e500e1c082b202501401402cfc8c0024080314b001354802e03ce88003c,
  0x800b9b06d0dc80ae0f6db80006084f271000044822e6f0b50002a0800d8700dcf4803a13e1f80008023ed80004081e58f0001b0801226f6ac000c08753710000e4801208000ad08002f503e011003c08002a501f7b8800808024cd04053880040860569000060801e0e34840068145bdc002208000b308000e302127100600800dc911caf08018080017f0da460801e080b795000444801a0800e21421ed08040bad530001208e18c900003c800e3ae890003a08007d35825348084086a85500009c8054023d24001808001d32307fc801a08002090800269061d19002e90c99c003c08ea36b00002480061542a8001e080016f025d64808c2faecc01240800cf70028ec8030080260f0c3fb48018080059f7d51c480140840b8300004c83be08366430002b884380800bcf04a47881980821b0f000ca8804808105190008b8804408023ef000640800a080f40d00198c801208018c70244f8800213522c0028081b9f7000294801e080ce15000bb8802c,
  0x65a80001608034a500045c806e0801c8100194880c4034350006608132670034a4800802d7e4000402322c00060800a8b1c8900802a02da4400ba0800d87009258811c05210000060814543000d9480180870e490000a480e4b932b40064080002b08001b1178915020011591c00a80cb41c036005b9340040bf495400c808002d700f394800c080363702a09480401fb9fc006008098f9001734803e0800d2b008440804e1bdd0c0034080328d001014808a0800e590813a8801e0800101203424803c08002a5080087100704500f802ae8c007008026cb00c33c803c0800371004a4c8014080139f001964800408015c123613c800e2457e0002808001a30adb508006080063d00561c807802b644006e08003b900beb8805e08015830088bc8024080077321b2bc80c808011454dfd5c80460801ba70157c880061b1aac000208004cf004bf8807008034c9020538802408004e104812081d6080232f0010f48540,
  0x818da5000204806e2f522000340802f4100601880b6089376d0000ac80a62229c0003808022a311ac70809a9f40ec00e008071f500478c80a025ddb40062080089f3d623880461b597c004a081e955000808802208018d903b01c816412ca7c009a08020b9007f38809808017e1001748805408012df3fa360806a080efe1003804805c0822b8900029c840c081df7700152480140efc24005e10002bd056c28804e080006b033fcc804408399cb0006ec801608000d30949f880620834eaf0000f480400800e4b0051b4814603dda800ea04d05400d008c1e7f00003c802c090709500001c8018a3cedc0004080019900b76c801208000a701e2d0803e0cb464000a080156707fec0806608004c700cda48024824c7c006c3f0b7c012629fcb80074080020b01a92080540a821f100000880280c4548003219466c04a208001b7204c00825a08149b700026c8036a5f3a000100806c8f000b408020,
  0x3ea6c002601a600003c023188000608001f70481f4805e08003cb008f4080500c2d2000b8080033d03a530835a0800a9f01f734846a080007109ecc880c00808c89004928811e5589fc001e1fd3100002041b54003608001bb3452c08036aa7dac000a10bcc0000e080316d07daf48016669f78001a081ce650001cc80520862ba5000060805c9f1888008808000b31e48a8800c0d014000306d97a000020800ffd04c31c8010080273703a974806e1cf460001e08086c30001dc80a61a2d880068310e8800fa08008f501f23c808c08017f508f93c82fe19c38002a608521530001d481340800c0b00e164808a08001c100ef988060038498006c080009d04a3e0802ad7351c00240ffdfc000ac71af0000e08003d7009a54802208001bb0d5c30803ea88b1c005208290ad0002108024080d2fd00085880cc0803d3f0015f08128080006d263bc08082,
  0x8012cd0097748006080003d186000802a03972c00440809f230010f480640800043080009704428d006c0801ca30d88dc8084041604045018830400a80802359038664804e081683d000ff0806603128400960802bf908aee8802408037df000db0800e92c7d4001c16b0fc00860a0f700010080010f0beb90808a0800a8100168c809204e44800060800c2500265c80301f7284006608109db00334080460803c8904b7bc80080800529004424801e082df83000058801838e6a8001c0800ab500258080320e02540052084da9b0002b880263cdad400580d8e1c0002090fb43000028803008010f1515fa88064080052f228f90874401bf48002a0809241004d94801408024f7000d8480960c1de00004048ac80024080240b008250803e3c7f0c009c274484002408906f100001c80220800dc70027308068191240001608001cd00a43480060803d33000528800e0438740010,
  0x80075701bd4080220800955b5a7b48018085800900027c800608013450662408020080021d4d350080820a161c000c08013870020dc812c05628c001e028cb0000220feb400060801acf0382c08046038a5400b63a425800300689980028080016f926e6880e004925804f615ceac00860800b8901c7e0805208004fd0209048036080bd7100add080180d45e0004a08004e1003524801c08001992ba82c802c03b38c0006080328d05ed3080780807eb9002a80801e080005305e2a4807008003dfa60cec801208000b308001cf04fec1002c0800065074828806c080055719dad0813209440b900001c80ac08004d5045dbc801ebd4f98001404bf500046425c34003208001cd018b00805e080010d0117b48060080149f00120c801202bda00036080dd15004be48042144090003c0800ce301b018806008000a70800455025db9004408309550001308010058ad00020084ecc500005080180511a0000a,
  0x3747c00141c814c000a168f48000c080020b0478b0805a0806c190012fc834208007cd790c0880420800d0f062214824e0813e1f000208808a080067903a0b4801836553c0006821b280004a325400020067d8001aa083da7d000064811a1ce598002a6834bc002808002a500582c803208014cb005030808208032170306b48050169544016e07cc9000361510dc00220804bcb00174080360863d7f00005480060816ec10003a8810e0803e0500077480240800c770054cc805a0495f0006c02f56800980873d7b000058802805e638004212924c000c08000bf0800269113875002a08fbf80014080049d08aec08010078d2000080875d9700013082d60800119020c4481b60800b576eebb8801c80e440001e0800511006c0c80180802ae301140c8032080132700d6908088081378d002b208054083496100004880720800e95008f1c80b6073b680028790158002c,
  0x2029fc00a0080037300495c804e08025ab0ab7e083026dc7b4000a0800dbd041418803e05396c00400850f83000054806e0e585002ec1463b8032626d51400060806439000880803004ba60001006de00007e02142c000608005ad002b988014632bd0002a08001af00a52c801e0800da30034c0803a3e8794003e7aa3d0002e0802b33006f6c802a1fc3e00002088f0bf00009480ca148338001a08001df080023302d6a5000c0cafac0070080011508001850561cd0006024f900096051b1c036e66b91801442f48c000e4080009d1fdb78805a0cc86c005a05a7d000040804df9021e28808a11202c0042027210001e080686b008274800e962a28010c38d600013a0203540058083034100024c803e080102b0996e080180803af3043c30808201a1fc003c08013d50022bc805a080051b63fc00800e0a29d40010,
  0x8068c50029248028080007f6e2aac8140a4faac009c38e054038404b664002808003f11c371c804a2c7e48002205be6c000602b3f8001808004c10048d8801408628370000b08082065cc4002001bcd4011e08002f9058110801808001b70144c0804a0813dbf0007b480160810489003480805416a0b800a808b3e130000a88332080138b01d2f4800c08001eb02446c80100adf04005004706c002e21c2700006263964001401c62400360ba23000640801ef70064388006210714003202e8880382052b9c026408007d36aa0f4804413149400427949c000220367bc004208009550047e8802c0808ec7008ea08036080221b0253948028d628f40372461280000e0ac924002208039af017fa080c0080e275000f60802c131fd800060800eef004d2c800a080006518a158800e362bcc002a351628001e,
  0x32cf4c0006035e98003e08005a702e7fc801805124400e20800685027948808a94907403d80801f0f006354802aab69c000080d2d1000160dbc6c002c02468c005237e858003e084503700003480a050127c006c0803e0f00c42c80b60801c73001c78808a03d4b400220812bed000390806c7885c80084080006108000831fc411002c0dbd18003c076780001e055a74003601acd8005a083c0590000a4800a08009ad0fc090803008013bb001d108098335980043e0863d40294156ee400ba081533500198880640801a6b01596080063f81e40012118770002a08007ed0556a480020240e8004608010fd11724c802a08000e5080044502dee90038080c2b3004d08805e084fd57000204812610000950438c0803e12e6840064089338300003c802a0803daf019428801408053f300110080240b18f80004080206510af7080120542f40080,
  0x544b00054155c58000e0800ae50021c4802a47f408004c080022d00c6c0806602ed1c007e5b8a08001a01b394001008583150001a4803608001cd011a788032043d2c003004052c0028080169f0f93fc80022a7ca000121a22ec002e080293f0021608228080001f2d22b0816aad5edc002e4375e0001a080064d00891480580800ed5219e34809c0800335080035f00b4fd0096080024b1fa80880f00800f6b0031f880f00800b1b0029e880060800971002c348030080386500096c801ac8b358009c080032bc74bc0801e08007ed4800ec804e0a13f800940800c1100ce408336cf612c0026134548002a08129e3000b84809c08003e500572c8034715944008c0800d210045ec8012080e4c7001e688084080003d4ad2b0812475598800140804f2d025e208012dbd774005a039d78002a080574d00068c80060aa0a8017e080296f08979c81b201ef58003a,
  0x1bd38002408000c508003df014eb100900800089212670806206310400a6080fcc500066083a4080e3ff0004d882a0d81da800c00802903004738804c02ea40008008008210277c080220804423012b34803008012310041dc801e0800097080026511fee1003e1aa46c00a2080458f0009a080280806fbf00c1b08006080110b00ee5c80ae180000bafae98805608023c500ed4480400bfed400540a1cb1700000c80660809ca3000618805aa398b400080629d4002a123770001202da8400100e51f400240816b400804a8d6c016e11e858004608cd9b10000548054080020b66ecc480360806ae70068e8805608d19c000a0800d0300490880240801b4f0067e0800808008510166108052028d94001208029f301ecd8803008005f3023f28800c12b43001be083bbcf0005d48034080065b03933c854804e22c0138714194003a080004f080013313aaa9002408000d3029cd0801427dec8004c,
  0x8004cd8143d4805a080089f002d60800e031bc4000a0800dab003270805482a14800080800185021818800a10000650c141c806e080022d08002cf00fed900340801a35000de0804208003f107f0748060052284000e1cd38000220801de1001074808408e0d4001206d6b0008a08010850031ec803208010510016588030087cb8000c01b3a005ac080a6c100e01880300801b2f08a818801c03891000321fc144002a0800617006748807643a55c000c3da07c001e246cd8001820afd80038080ef93000578802208001df1e0e1c805028a42c000a02e3e00086081807d0017e480160800049080009508e1e9003c0801d7502c5b0807a0800427009f5c80648480f4004240a910002401a028000848a1f80058082a665000078801e052ddc000c0475bc00920c0d90012c918698008e1e4074002a0d56180008080a1050002f88040,
  0x56494001608006f7005ec8801408000c7017e4080588f8b90009e0589e4000a251ac000260f2df4001601c45800960809b1d00d674803208103e100057880305bfaf8005e0393fc002012ec0c004c0800101106b8481d01a173401da08012470b8d90802a080089f120d54806601d9b0000a080017f080050300d5b50008080835300add480ca08034f100094880067ec84c003e0803a27065b30800408000830287b8809008010fd01e378803e08006b9003e44803008ebb3500003480dc0803091014904800e0fae28001608042910004bc80301128b4002009b41400240802e2501b6ac802208014990016208042411234002a0644e80024080164507b6c080600801597091f80810a080099b0063ec8136724200004a06122c00220803c430004c8810a0cbc763000004856417e13c007e09eed00016686ae4000208000f108001af118e21019e08113810001dc8088,
  0x80e995001f80805408000c537ae6880a84b53e8000e08112e500040c80dcb4fbdc00240800b292171f480b4080017518ea0c8012080067f99ac20801a01abac00285acbdc000e0801a1107c640804813f5b00160086659f0001b080201d0d5000f498ecf802dc080055d127230808408008db00253880080a16f8002a09139400300800cf100341c8028410c1c00500800511009de48034217614008c03b2b4001e01e8d8005203f2c4002619257800e80804e3d0021d88308080062f01c40880160fa6ec005c093c94001c080188f03a19480560802543013a00803408007eb093be880089309f8005e07806c001e080838f005c10809209dacc00246913fc007608002a10220c880020ab08c00220803611001290818602da5c03263edcb8001c100003579c260801ea11d5c005608cba3b000038806008017d51f55388012,
  0x1544000024080015d080035f014679001c081756d000180800808001d331db70803c0905d800400801cf9006fa8801e0800035080017b107845001a215d68002a20e73c0030080477d000f1480220800455016410815c1145280134080700f0171b080a0080011927fc9080440806343001c888084080260b016c6082440800b5102a288814c1a3e00000c9a52d800c602c8c4006a035448033803f8a80070082414b000378801e080017504fdf4800e0806ddb0002608028080a4ff0071d0805a080044f0d434c803c08000a707c4c480e608037f3009d2880460971dcf00000c80a4080492b001804803a1cc7d0000208b57ab00007c8016080022dd9d2e080501eb98000c4080009d368148808c23e060000408043cf01072880680804fdb000388809602723c044456e744032a1dce00005e6c830400300800af3012b64802408012b500141c80320805f47016408804c0805bd50034e08026069c04006a,
  0x55c95800fc2a0e8000b4080006708001a30da21902b822e0980456080357102fc24802a089d261000058802e08010f300140480900585cc0024080016f02bf748036080156b0055088050be1558001c080035914172080084a9330000a08004e101959c8066ad0250003c0c7038005405d3f0000e67c0ac0052080b087000a5080180296a0005a10003ad01c4ac8086080db11001e2080a6058d34007201b7500194083bb800586d6c08003e080031d00618483400803a4b00239481b808068d700212c800a08002a508c658808a45ce9400bc08001b708002cf018ac500780c2a4c001620c910003208205b500013480460800c83010140800606666c00200800755003e6c803c4cf75c005a080051b02cb7880160802a6d0a290c80606188c40084229c14005008006fb00db4c80ca0800b1b6e0520805c08019cf03f578804602856c017006b534007e,
  0x8004490562b080fe0e200c04ec08023530009bc808e0bd480000893e710003a0aac1c0032466568001217d7c400040800617c7efe4801408012b5064e8c8012b73d60003a067a640032319b28002408002e7008500801808143cb000290805e08036e30006b480060804a5700b238821c08000a708000b5016b3100540801021002da880a2080004904131c806c08108950002dc8026080085f08e940800abafedc00480803bcb0016ec800c07dc0400620907929000040801609c29406900805c290018b480f002823c004e0810b130001c88026080da2300251c803617ac4000420837fdf0001548066972950002a2b4bf400183e99cc005e1b8c70000c01fff800300800e1700538880147af810009c08170530007e880280828c4b0000d880a22a2de4004e0800503006c18800208022210010048034045ce4009e08026cb076480801c08034d3001d288068,
  0x80006d0800a13021021005e1343dc000e0cf33800362c92fc001c0391d40026201248004208002a1080058100845d00245f001400221a095800242000005080001136d141000e08080ad01612c803072f3d4004e0801b7f020be8824c0804ce10019d08006176e4c00c47391dc014004ff4c004e0499a000160800095036b64801208008db1e5d308032080f0f700019c805405717c00ee24f888011003137802d0084a90b000158808a0803d1f01a14480460800257009a38800c08030e5016f50803808011ef00184080c4446c88001208002410be6ec802a0903c0002c0b31f80010080011b0e6958802475b70000ea01a274000608000a73002a0801e080273500218480260848e5300003881180803bb7000498826c23101000100801003001a1080241622b800540800f6b00f180804402ba380012080032904ac2c803c086dc1f000064800408003a1032b5c8072,
  0x8012c1033740810082104001380800a390694508026080495500f53c80160803d2d009b88801405773000300805d0b0032f080221cf134009244ac2800580800c0b001ae880925d748c0112083a1350003f0800e080810d00055c8030085d7570000dc800a081ba0002c080c38006a3452c4006208fc51b00001080d608032cb000d8c81be0e6468049c0808495001a70802408000c1013878800608009e30078b4800208021130cf7b8801c0800043080023916ad010122081d2430012d48028080008351831c80c20801fb508f24880e208010b10407f4806c08601ed00015c80684c5f44002e08000ef01c560805008001cd009980803c03c8c8000608016190829e48006772c70000c0a37119000008806008060e90069388022397d3400b60809151000f5880f40800617049680816201b354045c0831b790008c48150080046310e7ec80f0286a1c00120812173000420800808e58bf0000508048a6d1400030,
  0x879d0400100802141000fcc805a08019ed000978800e08144ad0014d4801e08016d9009190800a07b21c006608005d5006ed08012853d04001402df2c0016090a753000018807e092ce4d00003c803207839800467cb294005a07d3e8000e080008b080014b22b40d001c080644f0050ac802a08038330008d080aa01dd0404d408051d301fff485220805bf30005b0801e08022e1007504801008014bd2687ac8002083701b0000b0800a3fda64000c0800241011d24800e12afd8003408128cb002940805410e79800120800fad173a9c801e080008b08000a7271429003c2217c0002476123800142a8b70000a08010690055448020080034778cbfc80b2021fd8000211731c0018089e2070000c4805e1f0758007203d26c00740805855000d5480b403f4b400ae08370930000f88154b2b990009c0801a690008b88006132aec00d8207b640054d4160c028a,
  0x802fcf0075dc82fa08085510002188010110238005408001d37876808006080033d14616c8044c79bd4004008015b5001884801e0800e590057f0820608af93100008c80300802dd30547ac80849fca04002205ef98001806f70800183fb6b8003c080031302dc60814c722c78005e080116f232e8480680801fe700eb9c80840800d2d167e1c804c202e840008084b14300013c801629b620050c0840c8016008000d31409b880240886800068080009d84bd508028658020009e07245400a608000c10800107041c2900981000199013948821445bb8000a83f68d000180801b3b051f00800e08012b9051bfc802a086b59d00005080160800f53374a0c805c7110ac00060800bb7638620803608286d300005c8006080307105d4a880700832d590003188042080002b080052907d43d008c08002590177bc82ee0a877001ea64520403a2031b1801be0e5bf40018080095500985c8018,
  0x809c2f0005f0804009c210000e080364f0453ec8016080007f08581880025d97ac002e099108005a511aac003c08024170607a48020080013d1ba814801626b6b00006034f5c00ae24979800320800161080028300f56d0094080009d0b3f4c824c0c096c0006befcc8004208003a911493c80020207700024080dd15003938802e08002090da4cc800e0807af90003b080de0800c8300b0a480900802c2f044e84822c0800977004d1c83f6080030109e370801407b488004c240090008402e818002053fee80046080056554efdc80360802db3000f30801408023d5007e088042043dfc0010080213512f3cc80023e7b60003a1b9c8400500800d3f1b4aa48012039188005408000c7954a0080b2080035b00c15c816a078148001008000e308004c10120d900862e51cc00124cd2b800a00800d0f004f38808c094de000b20800a93001854801a0800ceb00c7b882a6,
  0x2c3724004e08000c77399b0802404252800a8080006705f478803801dae8000608042b504d80c80246cc0dc0022090e7cd0000308006080011b87a104803c088c17100003c805c0785d4012a100002b10c3e080c00804faf000660817a0804bb300542481440823419000084801a0800fb30b5c70805808007131d4900805a28470c03ea144a38017c08001bb01ce8080581c3f500084038dd80008080044f08009fd0036b9000602bcf4005a0802e85001ef8801c080025900c9c0800c08330430004c880322195cc0040a8c81c003e08031ed0020f8804808008150189288006b8cf4c00425074d800180353f800820831d1b00005481b2080098900d9708102135b8c00280848e690000b4808c09b58750000148016554e3805f00a895a70000088052081245b00177c802c08012af0043fc804208012530011c8800a258c8400060855eaf000168802c89a0e0003c08008cb002348809c,
  0x600ec001e08306c100025080240800c6d002528803c080038f106e10803a09639f300000c800208158710000f88088080016152cf388008080edf700423880d6080b14100453c80500828bbf0009dc80f608009070849a081a452e84802580804e1d0005488010084228040a055dec000c08007db0045748004080058f025f8c80060807d8d0014288090cc3ac80026080ea5f0001b4806415f63c001e99bd480012080043f536934806c0800a9f45a9ec807e08066cd0007e0800602b584005a0801b05000960802c0806b75000508808a13af8400160ba4380024080000b90600080020836703000044801e8adac0000a04df3400121d323800361a706c0012080009d018f18800808002ef32462880840800ffb0083208076081de19000a14801e0800cb5177e88803c08000d3a3e6c0802a080092f0046d480503694c4000601b2c000900b70e000120806c67008a5c800a080009708003ad019939001e,
  0x6fb30002a080f35f000fa4803408166bd000a5c800608006bb003d6880780805fe300025880f208fd5c00480aeeb4002e0814f570029b880a8080193309a0c8804a9b7af401d808009f500dcec82d6084afb10002588008450c08005401f990003008001cfc95590806c080c3110001888052080031d0d6bb480780816ed9001644803e39cc8800300804c070006b880220802d4904fc5c80081e09f400888cf19c0056081f1a7000c68806a0801e710e559c80020808465007be080a60b196c00244762bc00063d2fc000086fe9f000180802beb04280080c65f9024006c7d47ac012c0d664c01ea084f7dd000210837432f0080118083598d00004880080804a8700a2f880300809f37000fe8804001d7d8009c08008330047d0804808188a70001e0802a080568d0003e480d8080dff100087c803c08001c10ffffc802a080fe95000690801e18e73c00a80806cfd0003b4808c,
  0x6ac0e0005a0808189002f7c80180800eef513864801808007db0da7e480140a768c001e08001b708004270088e9003c0f9d90003408190bb000d08806c2dec70003801e5c00040082f0e70006c080120804ea101a25c806c0decfc00a2ad6880005c08013c3005db8806a1b23dc0032927710007c04b0d8001408005db069bf087623c2584001605bf8000300806751000ba0805608000a708006cd01addd001639aa580036074304001a0804043031e9880229e1bf4000e0801625021388802808263ad0005e88018079128004e05d3cc00840371dc01340800dbd018b8c80460800b1b130a10806808007db065f6080580848d0012e08039a7040c1c81de0801505262db881ac080048bdcc940804008001915b1ac0800e08002a100574c808808003fb0217d4805033d27400722df49001560800029630a9c80e801f2e4005a40c6e000d2081a5eb0008048026,
  0x8017770093d081c20bfc84010e08008050c3f5080fc08006fd0151d88010080047f3175f88020080474b000938803a0800a67010a9480240800dc71787c48012209da8003001b378003c368760004e0280d4000c197ea400f0022c2c0002080b609005b88800a080587b00987c800c0e97e40024080df330006cc80480800989001ee4806c0800a6f6c4ecc8020a67fa4001c080834100029480b4080fad90003fc804eb75d3000660e103c000c06110400c0029244000608007bb0025808012080026b033264802a098148000e17fe34000408031b1000b4c800eab5df8002a10fc9c02b20804d8d034f7080ea49a36c0004803f34002a,
]

theorem S0 : RSFrame.seg 52999655000000 52999655997644 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014500104514014110510404510414104500100414404104500504510414104510504514400114110104414410114510104514414114110404414414545550514515554115514515555414555555555555555455551555555455555555555555455555555555555455555551555555555455551515551555455551555554455155551555555555551555555555555555555551555455555555555555555555551555555455555555555555455555555555455555555551555455555554555555555555555555555555555555555555555555555555555551455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999654991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52999655000000 52999656000000 52999655997644 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414014500104514014110510404510414104500100414404104500504510414104510504514400114110104414410114510104514414114110404414414545550514515554115514515555414555555555555555455551555555455555555555555455555555555555455555551555555555455551515551555455551555554455155551555555555551555555555555555555551555455555555555555555555551555555455555555555555455555555555455555555551555455555554555555555555555555555555555555555555555555555555555551455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999655 * 1000000 ≤ n → n < 52999656 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999655000000 52999654991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999655 <= b) (hhi : b < 52999656) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999655 52999656 RSData.cov b hb hlo hhi
