-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999801
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:00:44.872106+00:00
-- url     : https://prove2.me/submissions/fd677a06-7056-4d67-b039-9370be539e67

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999801. Every even n in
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
  0x800905655bbc851c086bc69000034807c08030ef0008c4808a08003133493b0804a080399b00d3ac801c0810dff0001d480020804459019f40800a01e444000815c1dc014802a2c4009e080203311d9708018080058f002aa080281c6b30003003d3b0000e0801df900103c801c080a4e100087c800608003b900b010807208005cb0de144806201d30800fc0800cb3035f3081aa0301640034081ee4d00029481d00800347150fec806ab7ffc001340802803004b8882400802bcd003ad880463d57bc00c608003711eedc0804e084340500003c805c13d924007e0819df3000970805e08002231371548056080208900206880280858b5f0000a8802008267c50004d8802202d0cc0032081a0b9000d108010080008b080021d2546d1006c16e228000c08001e708002e30434410068b47eb000300801d89077c30802a0857a4300002c801013df94002a08046f9000b288026a80764002208029d504edc8807e0803d3f0012849622,
  0x12d360007c1e4068002611c1a4008e6d5480004a0246ac00522797c8002c0366d0003c0842b1d00009880223128640014a1ab3c004008037a900249c80300800409009984805408089b900aecc8060080139d26f4e4802c0804c4b00140c80180800949053c9c805e081daf7000180801e08112f9004c1480320cd6600012080658f00067c805e08002b32e8c008042081333d00012c80620804121003d58803c081087300044081180808563000f3086c20800107021e9c801e0802303042df0805275cf9c009029274c008a083b915000048802a90792c004e0808cab0022f880a28d4af4000608008f53a4f58804a09c38c001e080d369000328801c080051b096f30805608005fb0280ac8054080b93b0021f4803a080036d290a18800c523c50001a080f8710013fc8018225acc003c0801cb51088248012080970d00feb080a2080fe1d002824808a086a3730000c8807c62be000056,
  0x80029510d25c80320227f00016080006d052ecc801e0846cf9000258807a0f63a4001c08042dd03332480960800cbb257b50800c100003b2a67f8802a180000d885bacc0546b8e3c00726eafd8003c67ff8001c20804e910012cc8290081950100144480700572c4000e496b200004089f48d000018800c796bc000c26ebdcc00180804e5f000b6c802ea24fb00044118dc8003c9ae13003900a27a53000010816208138730009948066159a00000a081764b00030c804a0802c8700050880309ea8380084077170001008001fd095b508018097b6000720dbce4004803710400181601c4004e100f20000208059e30006ec80060801537005a50801c080130d0011e8801ec23874011a10876800b60a1b4c007008004550a70ac80120802e7f01720880600803995012078805c080032b029a4080583c8910014c088b94500002886cc,
  0xb21c4008c080026b00aa14808e650508005035e598001208172070005b480360810817000d58806408003f1020ac081260805aa300234c80f25897b000220be56c00240804025031344800c08030bf01794c804e08036f70784b0804a04de640060080158f0133e4801c080c4cf00024c80428d6cc00026080010f06c3d480244afa8c009a08a19800922eb7e404140c7d5c02a017099c00120bd868007e86485c000c3dd4ac001c080120d09ede4808c0824a4b000254803408b36810000b4801e08001c106dec0804a0800b03004e148094156f54000208001b1254c00805aa6b50c00580800de557a17c809e0801d4b1b5c6080ac0800acf0015d8802a08018551698cc8014080010f080017b0d558d00309b08c4001c08001af019f8c80120805dd3009f308018080116f0082e080422ee11400660595b0003208004cd0475048292030ac8003e075544001c,
  0x4e3ac0130082554d00044481882ef0b400900835e0100077c829808ced400140847ac000c23063c001c30f954002008011a70014bc8028081c2890000848032963c58002e11178c00900ca11c01fe10b9f0016e0816b770010a4801e0807af5009a38800e080124100a5ec80180221bc00060807fcd0003408018052a5000060ed71c001e0742d8008ab85f14007061dbec004e0941863000018801ad8eaa4002e09c8e80132080018d04248c80de08016cf000d6880500801e0b0044f880be0ba30c000283f708004e08001330800409046c650006386ec000ea0959bc00460803d6f00c1e08048084bf95000150802c08032ed002248811403bef000d808000a3282ee083c0080c5fb0003208028088770000e238bbc00420800757052c1080162e0a9400c6b524f800d20800239b0430c802a08004ff021600808a,
  0x236e8003e08001252161b48004b5c80c00080803ec5004bd4801c080026b0f75e480140800065080013d0528dd0078076994002a0801aab02782080123cf85c0066081c901000bf0800a33c54c001e08004452c1720809e0803c650068ec80160283c8003e0ef08c005e089213d0000c0830c082728000202df8c001e8e05f8000c08002cf0063508064d18cc8004e09419b500003c8014080456100067c808a080f38f002c30820a0801145001004808a03c9c800ac080009d0bd6f0801408007731e377882c80803481001128803c08003fb1a4a80800c03466800140800e59002b4080720b9de670000048052080050b4f99f8805408c250d000030801e081e8ff00008480b0080049309e494805406c9340046080004f08000c1b2e3c1000608031f707928480263e65b800f6080771d0003c4805a78f788000a046314003c1425840288080023961fd4c809673db80003801d1b0001e,
  0x8004810075a8800e0815c65000c2c8022a496e800661551e4000e0803dcf000ce0802204dd9c000e033c4000120a27c4000a0ea2b8008423088000082c38f001fe08024af01ef6480a82a74bc00f609c88a7000008807608003f501b8f4801a08003e5013f5880fc057da002700830f7d00034080400df2c000ea43fcbc00069e86e0000602a45c002c10bd6c002e50e7a0000e8cc35c000a08005c9022350805a0802b9703c51c80980802335063ac48016275760001e08000a308003a90ae805001e0231a8002408007570de42081380802e2d00e5b080662018dc0014083e059000044803a07a7d80048b1112801a6080094d0345d48012081b6a3000418801202e48c0046080249b0521e8801408066cd00bd108112059334001e08009fd014a90804408023ad0008c880ca0803235068784847c3f135401a2080023b01b4688030,
  0x987cc000802950400220c6588000808092b9004c288034083a07b000090804e0982d7d00000c80081bbb4c002808007e191b84c803631948800680800b51001708803c042380001e85e5ec002e0800a6f0073688026080195b144a3483e41d3a7400182e206400101b8c34002043858c004601e348019e26e4dc028e061aa0000c08005650161e8815e027de400782d19dc000c2525a4000a08002513941108012080015d0d09bc803c67e7740096080139f3057788030176e08000e08009f7002564808e08007610115508006082058b000294800e0828d2d00006880180811fab000d7880420815cb5001db48042080013d6e5eb0802a08012c1343934806424782400a80802f5703d37486b60805b2b00992880160801d3f0b2584805c1853d4006608043a90019b8805805c0b800b403e3d001a60aef14002228e180000c,
  0x80277f0058d0805a08135610035a48094d18ecc002c08083dd0062cc801290ebb8001202f29c004e080a9930029d880180800407005eb8806603ad240022c81df80018023838013802a4c8001201d8d4006008004450075fc8074080061f00a4b4809a0802c17025368841c2af440012617149c01fe0808f710009f88024082eebb000050801c080464500253880140800139080033702d851000a6eefd4003608021850642f0801e081d5eb0003cc8014095b17900002c80580fae2400020d8ef80016019e84008002d2a4002e01e8d0011a025b84000c080340f00048c80080b0914002a080005908008cb0365810010080015d01e060800c0886ca70000788002503a8c0300080a4cb00049c801208015bb133a60803403d068005a01d40c0596080333508a86881ba08059f302c904801e0800125156b88800222c064001e08064210090f8801808018a70022e8805e,
  0x87e8f50000a0807c0801163014aa8800e0834da10006c48084037d840066154718006c080cdf70006e08082080044900ede4802c4c261c004008003ad011874801808003fb0058748044080092f03b59c818410905c007a080123700f9b0804652d6f4002c080071352012c809a08000ad0c31088222081872100062484e004be6400e608006f1008c48800a08bffa100002480200800be903593c801808420bf000124801e01b8080052021354000c83964c00427d08f800740800e6b01570080600816ae300014080a2080f60b00023c80d80819db3000274804608003f5006b40803c08f3a67000018802a1491b40002af2c500034080004334e318806c10b39000a2367b0c00600e2374004a083a889000278806a080010791e18c802a082ebeb000150801a04eb540054097ec403c608435801ba03e45402700800029194f7c801408042850064c48040080033bd852a4800e,
  0x212380002e08000b5015d7480eaba21f0001eb610cc00360801a7d00a33881e2080015b0dc8ac80180801edd036f94851c05930c002414c99c002ec23178003c0813b61000660800608000d3243eac800e23ddd8008a0800a1f059b4c80f60800b2900429880280804061006b28806e1335640004083e6810001bc805c478cc4004001a724000c08066970029f480721bc69000180800d8b495d2080e00805dfd001ba0801c059cb8000e0860d2500007c801e047c300072279a6c0016080055d015540803c08027af03e5f880680800329021fb8805e14accc000c080e35700012c808a07cd700090080098901425080620801127018b14800477c7cc003c05868c004a02ec78005215cffc042608011a5164238807408046e500b5c0804c306c4800064a1654002c081e3b90000a480460216a801088edf880182ad28040042,
  0x80121f004664808e081e9d70000c080ba032a9c011c09a36400a0061df404ca082b17d0001c080880347d00014080094f002d38801c080b443009930802a0800e5700393c819e08006ad008040802c0800115028b0880300800c2515c958802808061b5000d988018080f8d7000768806008000d3037488800e334cdc0078358c7c000a086608b0001f880ae0528cc000c02f9f40050080061f1d1e74801808025bd002704800608077ad011eb880962ab5fc00640801d5d000834804a0801549008770804c1803a801c408007090383f0846c01f098022a59740c00520659a00008584330000c2d4808003c01e140005a0800125080050301282d00040835e0f0001ec805601efc8000403c8d000240800ab500958880620802d43000f9480340808a49000d5c80324a69d80028080b25b0066a880540808ecf000c0080721fa46c006e080110b0700c0805208003df00927c800e,
  0x8016ed08324880340806c310033308074128fa8000a085a98b0002f4804a15c6e0004808026cb01ffd08088080019103a9808018080098f1d3af0801408045af001eb880300804d0f002a28804c08009f79c83708078a2b7c00084080576d000438802a080244101fa94800c02cd9c00500804e85000ac48040bf96340078087d6890000e480360800a6f0136b0802608005cf002864800a08015cd2a3a5080483f92a00030097e00004a080410b012a7c801e08000e501cab0802e0800c6d001eb4808a080099b0018c080ce46556c02260822a930008b88302081f93d000c74805e08003a9041958804a081228f0037848028354234004208009e3003d50800c04d8c80176080384106918480b2021a68001a0c6a54005a08018c7142720804c0801c73153cd8802c03d01000222e57ec00320800e3b14c3688006037c8400460813ed3000570803e08006f72f568480a2405e300070080486d001710801a,
  0x800fe900996c82180801e07057bcc8018080c989000e3c808e0801393005a908006133b0c0008080125f068b4c8048095d55f000014803608000e908001cd010419003c080e257006ee0801008003fd0443408084032748000208002dd007214802e0800595009c18801e01c8cc002a080207d00db18805a080994100072c808a6b6e8000200802a25001dc080dc08011fb0065e8815e96f6640246145cc000dc0803607057a6880382339f8028007cd5800c008202af0000d8803208016cf22319c800609b7e8001608002f51541f48012c5e63800060800b5d07c85480126bf208005008029d5008f688010080044f08140880980225380054353e70008808007cf1c9800806e080119b103e5c80ea0a4870007e024e1400220801a4d01311080506eb0f00042510f7c00de0223f00546080006d06341c802e08000bf080044302317900060805179003aa4803602061000202b7c30003c,
  0x9e17ef00000c80741f6a7400b80ff504008602aae80208080004908000b50316f900300499080036080c853000c3c800e0672e0001e2d13b4004801d0740036c340a800545024800088080d96f003db08050060a300162057b2c0232080555b01e7f8807a0806641004e6480120800e4b0bc6b08004166788005a14480400143b68940040127f5c006008001d308002cf011c3500680d0bf4006483ffac001a0800cc78168e0805436e3f804960801e6d0710f481c4296fa40042080015d33d9c080520804eb500114c80120b87b8002008018ad005b28801c0817edb0025808090d156e00012081d24300024c8050b809e40012080010d080044303cc5900180813dcf00012880220809cd70090fc800c02b2b4003c84f864003e776f480084080074f0c439081c808023f90aad20819c08441530000488120044a4801d0081ccd50001a880ee,
  0x800443128ff4802a08030d7014760802408001d3081d98800205164400040800dc91869fc80320821cc1001588806a08002bd7165ec809e0804a03000ef8800c080118105ac80801c0800e8f1004e88074080152b0d27608028041970001808178a30001208014080103908981880220818f400480801d9f1903a4806e08024d7009ba8800408000df0d5f0080b42199a800560b185c006405c5ec0012075600027c049c68003208025130dd4448024cf2e0400760804e53004e90801421066801180df0c8063201a81c002a0808f2d005e60803c3edde8000c08050c9005bf0804e081edeb0003ac802208003c713cad08042080c86b0001a48054080049303947480120801f9d000a2080088568d0001608007e10e2e9c800c080393d044acc8050411aac00120806965000958804e0800c8903193480700dd934001a08004bd004d78800408000d37b669080607e5eb0002a084cce500003c8300,
  0x60e604001e08003c70541c880c208013eb0018ac80ae08002e339c3e88748080768b003258823c16a57000100801fd3003930803c09067800780800cfb00f43880140801247069a00800c03a17800120805d9500aeec8054080800b0004548046080017b08001b101f65100381af0e0002a5455fc005a01e628000a080046300a4f48008080003507a31480461b2268000e01c754000a564af800080514b800280803a6d017f28803c0800a7f001aa0801208001bb03314480680803ae1001f84809c08039eb018fec802209963000ce0e0614002201e030000808000a72e990080588bf290000808000131d2fc08072083eb1f00004c804608005951f33508050080048b00fc5081fc0800d6908b2188012080a625008b148032083f41b00029080460805827001ca4808c08016db005054814a080046300cc2881da0908253000044849c038bec00020800175066338800409af800032080013708005030158a50034,
  0x8001376d42e084d00808a41008540833a080006705d3cc80a20f7c980008086c18001c08061c900234080420237fc0006080011b044f7080080795a0001853d790007e080202900172480420806949001690801c0802195026088805c080010d080016f05390100c608004ff067cf4800a08003350137a08002080092b20854c807e080002f32546080040800fe90065e88068aada280016080063d0127148018080417701fa4c808c569aa400a608000351404d8800808026530427d8809a0977e1d00000c85ba08001d30a9e1083ea0801741000e24801c0f663c003209793a100002080160807c1b01584c801ea8d7e8005a02eb6c001208112b7000120801816fa700014080e34d00201880480e3de800120301940060248ce400040800d214728248012180000d17db58801277778c002c084b8d10001c4804e08001cfbae69080400a1bb000361cdf4c001808013d51f02e480063df2d8002a,
  0x80010f0800371043735010e5217a8011406ff9000120800b5709479480e069a05400786b2f8400300356740028080846100021c802a080895100b98880620800745026f5c804608046330261d8802c1ff550001e020cb400060801c3d05e76880cc08446ef0001108040030f90004a080022300b76480300802b3d0008848016080240b06fb10836e0810187000c9480300800a9fab7a9c801859c03c003c085fc3b0000a480340800a7b071cf480260800bb900509880ba08341e90001b482e00801c810118bc81a0574a54000a02c1f000200ed9d000580f03c000484a5c5000023784f4009670810000420801345000f64801c080244d00c00c804208029230084c0801e080015d0f3c9c80140801d691549f4805a543c680072080c88d003ea48034140d84003e0f51200052086f60100014480f608009d9017d908014023b180036080017f009cac803a0804dc900094880b4,
  0x8000e3020e988018080676f0064f8804e08012df001f2c80200824d8700022c800a08016d9004e18803008058ab0038b8801408012b51f5b30802208009f506c39c80065bf68000080802a8b005950800c0802897005bb880520d3ddc0038080026b0800713008b05000c13273400220803d790267a8801e080227500a7dc800e08011d1000fd0805a1474340090023e64006409868770000248864080c59500371480140801d9514fa648040028944000604be8800180801499131928800608017a507e414800c2ca174002a08033830169b08032083603700023c801c08019a90046d4812e0800edb09aaa880104d91a8004a0aea0c0022079b600038b6e9d000120e6bb400122e8d580004083be0004408004690040588060212ab80048085e58001609e7240030081242d000c6c804808000e9080051b01f9a50038026774006408024430d08e48218ae520c01f002b50c02e8,
  0x873e2b00004c801631b7f8000c01bc00002a1db6d40012125028000c0802f0900945080ce0800c9501d0ec810224d85000340800443057378803c080a1ed000ff0826a0802da100d9d4801820cf04005604e2c0003c7e422800c00802e9d004b28802a02a62c001e0a4e513000008802401b2900138080727100140080480807f3d000c708274080026918eb388134a1f320004007c3e000240800de7034ed8803e15b56c00dc08016cf09ab3c80087aaac400c409a3d4003008026150ed12c800c039d44000608010bb0067988020080031d02d598801e079db400480801a51019ebc806c080589701ef5c811a08016c3011390809c03b99800f021edc8009a27327c00ae080e9510062b880cc08001af080024b0234f102d8080028d08006ad006e010318080010701427080a8080d4c50011808004170cb8002c0805e570018e080a608003352f7edc806c08004075865cc8042,
  0x81603d0005a0800c0800821024348801e100011907a6dc808008b47e500001480280807673002364801e2000005dd9f40806ca629d800567bf964013e08001370f6dc081f65704ec0006080003b08000473da659042801dc980030080228501ee68804c0805ca7026d0080320814cf500010c809a08578d50002b880380800f6b06198880040e5ef0001e09acfd700000c8026a52698001e06f1e4000c3d3a5c009403ad7c010202da38009cca5db0001a23062c000c027404003003efbc012408061cd0006e480420808095016c68819a080d4270014e480180807655012b0c801c08002dd18da1c802c080b7ef000a6c80540792bc005a8a470800100804e910006d880080c036800303326380090080028d007c4880540985e21000010809005b3f0001c020328000e07dd4400e401bb8c021a08001c979cb6082840800209008f088024c82d5000c6,
  0xb4c354003808016190860a4802208121d9000900801a687a4c0078080026900f2a4826e08000b308000fb7f3501012e08001d3080057701b86d038e0c06d8001ebf4aec0020080094f24fb7480940800aab0063848060518bec002a077970002a03d794000208155d70001a8804208000a70a6144801ead0ae80018080df990046d880a601d13c00720802077002ef8806210238c000c080089f024cbc81500ccca401a40210ac0090088960300001c8082026df00030080152b00dad0804e0816d5300029480300803fd305c0c4803c080067f01c08c824e2fd80003fca6c7680018054418006c0803749032f008054080c0310088a880400da9280006082e46b0001148038081acad00114480d2080ca9f00219880840803cbf03b9b08048dae5a00004080892d001a28801808000a308001fd075d6940480c98b80018027978000608000b51135ec804e08002b300648080062a2dcc002a,
  0x9affc00062045d8001608005c903fbc4801208000e3080026502f7490038034678003a0800e2f02150480200708ec031ecf68a804f60f94bc004808084f701224c800603dc20002a084783900006c80060800293404a00802a08c82e100003c800c08000293ba354801a08dcfb7000020801e252cd4002a080005902cfb080540805beb000b9880100800a930207d8804808092ad00ce5880303e1408002a080260f00b04c802608007d3006568808a080d76b00019480be08f208000c080006508004c7058e31000802c54000184f9f900010050670003808445fd0001008406a379ac00800800463004cfc8024081cab300014c80220800355036d98804427f1a001fe59554c00580845d1b0001bc8066080c03b0001688018080d91b000108802691e64c00d026514c000c080243d0f22bc80300808f59000a1480020816c870008f081060800bdd044634804408002dd243d4c8076080100f1950f081ce,
  0xd7d194018606b758002a2b59740028080464500123c828a08008cb010a20803a609aec03c24949f8006419c56000180887727000090800e0802f09007564807601eca800540803a5b001200801408050ed00335880aec2fdd40054080df09007b14802802856c0026080032b01ec58801c08003974fe300802408020510132a8809240153c00460e91d8001208010870071dc80a452a50c007041d24c030c080008b0baeac800801a95c004208000a720e5d0801e12154400607ae00c001802383c002e01e0180032080195100193480600805245004844808a085078300007080dc366a98005a43f32c003208022e5000f808072080052f00655c80060801eef081d70801808000d3227a20806618d65401300803a4b0340748176021ed8001c080028d006bd08030080009503c3f08002080006725588c801e080251906f4f080403948900026,
  0xe0bf8001815a7b8003c0804ffd0062108014053738007808000530394e880e80823ea30009d880b6b0601401ea0806221000f18803c03b6d00060083a3ff000090803c09b0bc3000018801410f6f000665ce784015c28c0f40312082f9650000b8806a08023ad02727c80cc0802813002e748008d18eac001043c2fc0002408c88005e080041b707cc4808c053e4c0004080075188716c805cd473bc002208035dd0012908012a314e4000808000d3080040f02b82d00360803c4f00cb90809a193be400240800595002b74810a08001eb0078a081c0099f6002f008001c10841c08198044bf00114080001f08c038802807cb48001ed04bec00122461380032313bf4018c082b4a70001848016083d0af0000f08030080025f080065b0066f1002a1000013080006b9503950048ac6d4c000208001390137088046082068d00011480263b0810007e0c0db130000048108,
  0x808c8100594480540a3e4c002a08002930328c08012082a05f0000d4800c0802c0f0038548012166a60002a3f44a4001c7e9e04003e39e978003a09077400142779fc00480803541001b1c800408007c905a9848072043d40007849f47000b40805e31000468801e0800167080026900ad65003ed6c8100142028a94003828ea6400a2080135700534880780802573049e588054080288102186080f0087eb4500008082560800a1f4c6f748386080021d009f28801e0520b400422f7e98002808000c70800119067f9900020be454001034f3440054080353b023e5c8006080007108002e703eca1001e080018508006f100f7d5002408011ef004dac809208005ad0043a8802a0812f83001454801c08007e1008f348104081bd9d00010480ea1ac230015008039ef0022108004081082f001638801a0802b270056cc80520e3910004408000950300e880046fdbc001e808057d100a750809c080490d0254d88010,
  0x98e0440068294c5c00d808067df0002ec84920973399000010803c2d4fa800609582f8002e08002930075e4801e080233307da00800c2817a8002a0b15040024080107b0097a4802c08008158e1bf4807608006790a171880020d41a400d00b50bc002403a7940056924d1000ea315dac00f40800833006ccc817008001df06276480a008001191efce4812608002816d8348808c2e091000ae08228950006ec8124080002b0fa35c80e408001e70104f4803c08008837dbefc8216027ea000c6080191b00882c80205852ec005a9d5860001608030d70090cc80380804faf00382c80480800e35049d4480940c24fc002c15608c001808003373016f480063b4d8800720802c810014ec805a08062e9001760804c1065d800600809887010d88869c304d100002022eec003a0294180056bb3c34002208001a500be988062a3a50c0054,
  0x80a057007c9880241a8170002c0803ba7005a8880300801b83000d48804e07382c0024080314b01709c80e401e6ec000a40bfd800303ec718000e080dab3003b8c804e0801c1302d3e0808808015370c7ef0803c080065300f1f8800c0800377007080801e024234007808034af008b748030080567500033c800e4f61980046080017f0c52bc806e0746f002ec081aeab000618811008009238df698818c080047f080048100872101b004790000ee0438cc001808013810574d480620800047080056507e77100a008010b10d11f0808a0870f5500018c80861fb5f000465bff8c001e5b3b48001a01f91c002808096fb001884803822c21c002e2e975800442ad490000c0b61e800180804df90038088028afee2800602c46d8000c080091d0024c0827c0811a3d0002e880c208008e10a13fc815a080375d00777080b6100000d4964fcc048080285100a15c800a13ed800006,
  0xb32a94000608011ab00c078801a080aa57000164805e095d7800c80800dbd00d258802e3ccdec003c0800935001b5481aa6ae2d0024e08003fb065194803a08006df20646080380800305008810811403fbd8003c08004fd0dccd08160080095500bd30805c04223801fe0801d5304423481bc080101f00181480160801837005a788012063ffc0006080003b354a98800e0808777012f2c8004081040b000264803e04f688000402d4e0000208003a1019d0c802208001d3009a98803805732801020887c9500002c8024a584ec002208113390003a880b050d6b80088080044f080052f004f39001883bb18003c0805f7700d380800608013eb003e1c807808000830a7d3c803c3adc3400180800fa308a6cc80441f32d400be08038cf078918867a0800035050adc800a2780d0002a30702c0098080c66500808c80762b6320000808240d7000190803a08c067d000054801e07b9600054,
  0x2b014002c080fbe300077c8042055330005a02b87405f80872d1b00014482a008235f300090c807e08066eb001590806c02eed8000208080bd0093448046080073704b618800e028b4c007c670dac0020080014b034184800c0e85dc000c0805e1b001b64806008030c705be8c800c083c68f000434801c080045d036204803008006470a884c806008056ad02b8e480181cad9c0020d2079400520826e750002a0801434b0b8005a08014990939dc804e0800fad0031d8802808002f51335a88086048b2c003c6cde3402e27755d0013608031090088d4825a0801c8b033a708306081485b00221c8034080049305a564801426fe6c003408032b7001044807a68033800280808587002928807808007091a50c8801e09d531500000c806808073610002b4801eda4eb0005a0801d9901d6bc8022480b880048080062304489880502c60f8000a0806401002a9c80428fcaf00066,
  0x300430000402536800129ad7cc00c604fb78002c094240000609955c003c04bd8400de0800295034c00810c08000651ec64880d40800bb7003f40806a08003470434c4800208024d9007cd8801c08004b103ff90800e08042610008ec805804ee94006e08000e3080016f12cb6900042fe38000420800cfb3b919c80b60800e8f1226b0806c0800b03004e98803a541254000205fb400022080013308001c10830350210080366d00069c81220800b2900fa1883300ae87800d60800a85003b04806c8c31240002773a700132028d2c00660921800004025158005a8d04bc001884189c002a080026b0f5640800e27b40400061d0a88004614a3fc00186f872400720804bd9000a38802c81602000782065300052c1b8040042080002f167088805a05d78c01205940e4000e08051c1001e08800c9b84e0000a,
  0x8007eb00a27080760800f0b03cbf4804a0803167029f30807c080051502ba28802c115d6002ec080133700d368800e250b64001208027350189b880b401bd6000b4a57e8804f8708db80010080102b0025f8805a09afec0008080a153000f1c80220807195014a60801e082ed750001448006086179f000108809c0a3e600090326e800084082650d00007880120800161055c8c8014080035900caf4c00a080d9330002888036100016f0a1de48038080193100889c80a6082841d00039080fe080000d9ea22c818008011391eb0d4803c434fe4001c03735c001e080008305ae88805a55b84c005c12df3c0012086a28500020881244a9a3000ce080688700054480102343fc001a0800aed0e9d40802208123fb000dbc8012ca59a8003008a9a801d001a0480352080204d006c6c80cc100003513058480c2080065b015778809c246020000a080241700a3148038080041b01126c8006,
  0x805c2f0015a8803e08001df080021d0629550018148f94003c264434003408000ef0414248026080083f3c0f7080a03485700002080399100eeac8046080001d184200800eb745dc00407b4ca40036080cc23002b68804e08001e711ba34804a0eca08003c08012470f3a90805a080e125002e3c80360e3fb0004c14a1c800bc3a2ee0000c1619180184157b00004e08000b35a099c848c0802b6d008f9481aa0800eef006888802a080899b00072c802008004fd00a72c80040800047080011908331d001a0c2f78009a087aeff00006c805025d074000c25cc54000c088896300011c807e08007b50747c8804608014e303603c800208017270018388004081d5d5000ab0800eaf50f400467c22880054080028701c1408042080158301d3048020020314004e08007550039a0802e02ca54000e080ef630023a880601c2458002403d360009008009c74e9f40803c0802f570006c8806c,
  0x80047f02d86882dc046ee00076080010d245e2c80380813643002d7c80de08345650000c880a20882aa7000044804608001a300cd08803808174550000b881561bcca40258094eec100001481860d7320003c08026dd0815d8800a080042d018eac803e0800b47010b28804c0800a398adb0080067c6fec0006087db390000788012087f6fd000054801e080eabb0003a8801809fd9800120a19dc001e01cbd8000c08006d9b9c220806e08015b501e584824c02006c005808043f90004bc800c08083cb00021c8020750b3c009408000df080010d0b7085006e03aa200058325e3000380811db5003bc080120816073000ae4808446b85c001c080494500d7048048083a9550000fc804a08202d5000088800a853ee4001e080152922b918803c08410290005d0807e08038210253bc817a9417000330bc51a000b008ec40002808000490800061073a1100262c416c0178cd043401d64f8db80130,
  0x83ab310000d8800e08002b302cbac800c0800f0747c8ac807e1d7428000a080006708000c507abd500361d63b8007427aab000b2517b84000208005cba5d3b8803c128db0003a08029a70087fc8060080018508004ff0140f5002401b864002a08ed88d000060803c08020ed05e068803c395cd0003008000e508001b10159f10036081ba3d00072c80509620fc0036082481d0000688034080061700555080200804705003a10800c8a4988000a080195b01283480d2080031d0b4ea0803608018ad0d64048054080550700075c806c0803f0b01997482d82ceacc002408015d7003d2480060800acf01ced080360254840028080364f01e804832a4240200294080074b001f0880367afa9c00960800869003120801e081f1110000cc803e080565f033b088054057f4000360caa0e9000004800a0804e05004140802083bd00001e08010b100c5e4803608008bf27ef68806c080183b001a80801c08014d52564588030081a2510014b88068,
  0x995c4d00000c80360720f000500800aab0044f080660802a5f0010548004082a99700033c8096194610007408000e95913e88120828bf800a6080febd00435c801e206ee00018034470000e08003e5025a148082082cb010003f08012d0be3401100423040312050f4803ea47b79c000a080003b04bf00802c09e957b000008802408370f70000a080160803d1b001ca4801208005ab0028508008080028705480080100df1a00024267d9800480357d8002403e4c0002008001f701298080f42b5df801403d21e80184080001d1a0f7081100801b3b030f10800603d52c00544d4adc001c0b98440006282bb8003206ebac00100800d5580e1f48006986a48001250e2b400140800bdd025fb4800a96aab8005a62a02400de08017630b69b88026080aec5001684806003a21c01841b968400f208248d5000160861c,
  0x806d2500b14880420800f250abb648096080fb7d000fa88090287ec800ba0858d390000e480726d6bf0000e08005e702e5ec800a0801a4d1ce78080f601db2c025a1bd0a003640800d3f0088c880180380e8001209a8e40032088cb7b0000a0804e1b2d2c006a08004e1003f90804a5991bc002a080038b2808e8800a0800bfb005eec80e01cf48c001c081c4770002ac80980800335080037300bb55005e8e34d0000e08003d1007b4480060806e290047d880d608000fb22bbac8026166bb000e8080094908af6082ae383464000a022e30002408008210cdd888008523b8800c653087c005a0800a857162b88004366c9000740800455114838808205cb5c0432af91400026080080542279480160d582800e6041af40004080aac9001ddc803805031400223e61c0005a0846a0b00027c804a084680500030880660532040022080004713be288006,
  0x1265e80002151b34000a01c3e001e20265cc0010090bf40104080c76700219480280638c4003624a0c8004808169970021d88024080006108002650817e1005008010390ee0c080180800b990036708024426d28003408001a30107a0804402f1980012acf384004c180d5c00967ee8b00012080166f0537548008440e6c00d2080016f015608814209c1d3d00000c80d808027af000f8480500800fa707adc4800c0832ee100017c804606e460026408086cf001ed8801208003df00ce7c802619b27800063fd6c4013c56aa2c029408b3b3300003c8020080033d40e1b480780462140034681ef4000e0800a8101a75880ae448fc4001208033a102910880e4181ac0000607fd74002e10c908000e08488150002cc806c020c8c00340366240092080139f02fff880ae080050b00616480d8d91d04002a0320080010,
  0x8001cd01fdf4800e18a1900018080065300a2e08138080202700241080900804d8101f85080100800d133b36d0804e08bb61900009c800c05fa6c0008131ad400785445c4006008506110002b4805e3a4dc00042081906100240c802a08d790900007880900803a51007188805aa35e64011c0809f3b00d32486d012360c002407b4ec002a089ee0003208e85e50000148022080026b008388801e0adae40006046050006edd3f24000a0800097053ac08054511728001a080ef930009ec8030080141b001d1480220707400006a22d24007a080236302e04080406aa4c0000658f32c0072080148d1249b08074080413501ede8800c081d5b70011b0802e0800107080082100eb2d004a08020ff090ee0803c080269b04b74880340f7c8000148cf858003c08009850039e0800605f6cc004601d62800902d1b7801340809cfd001ac086604b53000004,
  0x8001bb04d27480483231fc001a09ef180028080009d0b5cc8809009210c30000188024436f50002a0800151036dbc8012b86bd80048086ad8008a2fb70400180800e870099e48042080055d016e6081bc0800e2f02f2988098080045d012ff8805a0839e5100019480100800c9510c854808a08000c701f8908020080004308004e10f109101862da49c0064080221b0335f480e00800c73001a5c82560a3d70010208002690be53c80e40a93da700000c80067e13f8006806cc88003410001750cd1408020080215b014d80801c01c368000c03081000440803e2302b8b88012094bbc001e02ee6800780803ee104eed8808e084684100012c808c04c0540036072aa8033c092ea4300004081cc0834ac90001f8801a084bcbf0000ec807e08095750006088178d92d080102089bd3d00008480f003540c000c24c00c004a0800e5705bef88004ca9170003e38980c0004,
  0xc301140078080cf7d00093c805a09004ad00001880140923e9f000040805a6aab04001c03d0a400802a233c005a080023b4500a08042072f94007c081c30f0004d4835c06dfdc03e20f2028000208004cd010f0c801830d88c0028080013d019b24800c08002650c28bc802c08032cb00052480222ca87000baa7a3540006080464500bc70801e0597cc00540800329008f1c804e1699b0004e0800067080094302916d002008024cd06e8dc800a081276d00018080620800b99042734802808004c10c06fc80840802a6b00aefc8062081744f000be08096080e027003df4813e64995801ea08025cf004794819a082ba6f00013080040800a7f00283883e6080819d0003d4800c6f2b04000c4381fc003c040cc4005e08000c108001a3206aa9000e305ec4001e0801afb026860802808ac037000090804202ab1c00c2080f9770000f8802a07a524006a08000831c8720803008081df00d680802a,
  0x80161505dad4801208000bf015030807e02b7c4001e0802047005538804e0cc42c001a080285d0020d880160806fbf000384800c0803c8900275480142b76ec007e0bcce0001608000530a4d6c802a080637f003420801408001c108001eb088a79002808b03170000a8807a08015650131748022026550000e059134001e0800c83043858805207d274002408016e5015e64802c080020972babc80c4a9e78c003208000f10293d8817445fac002fe082760100008480d408000970ca864801669b970000c094f6800240894baf0000f0800e044a8c004e08814690000588028be693800141a93600042039c9401e60804e1700a850831c200000ba92d38c048080047f003978802639108400ac19d67c00320803b7b0005c0801c24dc68003c0816fa50013b0806c0806343000318800e06f1cc00b2080038f0245b880180801b31006fa880380803599000f2880cc0800e87002780803a,
  0x48c594000e0800259022e888046081bac009c0ab15c01f4109de40060080010d01ca2c80300800c770282ec80e40c7dbc0004080006b0333fc801aadac280036025444001e0f5270002808017bf0098a0803c0800a9300d008803c080109d00477080fe385c64035401e26c007033ca7400020800e6b002308802808011c50ef5c8801e080136900dddc8030080080519188c801a2bb6880006ccc8b4003a08036bb0018a880bc195050002207f23c006c08000d32ac8c48060037074005a080009501c680800c080026910786880443775600010080013700e1c0806c0800e8f052c9880a201fe84000e573358007008002570d8888805c59a230000c0802b13024f5880ba08005d123e2f480765eaef8007e08253f700069c8032080146f08b4688036080be7500145484e60802e3301ac6083b40221780012217f0c00284287e40048,
  0x800eed04f248808008018df016e688108a1bd98002e2618940134447f4c006a08014d5015b40807808f0b7100003080e0080127d07471080ae0800b297d7194817e02476800e008489fb0002d880dc69c54001f4080044900c18880060208cc003a06eb3800140800ce300bdd0803408022310009788026037cac002e080003508001cd250b6101b00800119080051b02f94100200826047000680801608040f7016074805a08140e900066080a4453d880048080015b024dd8c160373b48017a0800cf10061bc80b6080051564b09880a6080266500123c813201f36800a8080116f0449e8820608001af29d9d48012080042d0f0da8801e081d7a30003c4804c62916c001a080c005003e308018080161b271ac0805409dc87f000008800a0a293c016208012c103b7c080e401eca802001070a800608bc258001e06f754008e09c72000c2080021d006ba480ae080093505650080b82ff3100006,
  0x4e1b00174080a2130002e881ac08001a5014a50806608101ed00013c809c08000b5b182ac802e080ea5f0001b0807e081f9fd0000b4801e1d1ac8002c08015112253a08028087e6bf000030806e06a6840072064d90008e08148d300396c80bc0aa8dc0036041c50039405c448002408006f70a35608144080307907a7788014100d50002854d6e0002046bc20000408000c72920c8801a0898dc0166080282105a588831208037d50198e480060450d800180800805bad2d8807462c7d000280804a8f0003c0803c24cf48004e07d5d40056088c185000080806a08001a508002d70115bd000e01e7f0003056c090007e0801633002914803c033d9400060800b7b0197b08006028b7c001eb79d28003c08001cd0806b08078080683f007300804e080775900a5a4800c097f08d0000148018081b5290004fc8060080011506e62c8036080044f6adb3080b40800d7900daf880d0,
  0x1cea8000e08aa4f700001c800608015cd001900800a0413340026020060002413284800040749d0015008007090c48308026080262700751480ac02c81401bc063a8c000e0800d8b3b2e38800c08007bb05a1a0801c06595800300b3cb8003e74cdbc06be151bf000b6080085107d5dc803c053ee4001e080015d078d70808a04a69c004c389c6400440800dab0aa194801027eb2c002438525400300804291003b94801a08df80000408008150032588030080055704d7d88032083be9f000064801e08002d70129588106131a540078d8dd040048081bc910002048032352da8003c08020890bfff0803c080745d00081880289ef538002c08001e70e3870801001bdb00060080033b026f70807204aa54001208220db0008288066370d7c001201c968013808009eb0030a880ce080057749e83c819c113c340102,
  0x801ae30033cc805a06e2f80020305c98000a08fac190000248014080127309e074807008036610004bc8012082766b000eb880f804cbf8000c08020470ba9108010084a357000030805c0802335108f3880120800aa901567480ba0f6ca00010080006508000f1034bc1000808005bf0c89f0802ab08c7c000c21dccc007812b99c00c0299f44003603cef80088164f88027e3557ec01720346c8004e0bea6400026a83e80034080881b00d8f081e6cb181c009e0803607037a38800c0806f6100253080527e32ac00b00880d71000074802e08001f300831080089ca5a000dc080072729647880501c475800840801edd06fe8080b208178030015e483bc4ddeb400246916040022243dc8000c289b0000020859ac00100800a8b0021e4808c081a5f700014c80180801ef7004ff480fa08040f9000a2082f6026ffc0034c2c5d40012,
  0x131620002202166c00020802327038d5880a608a456900003c804e0801639005bb0803e091433b00001480360d3b68004008001a308003b3010d2900600971b80024329880002a02c6f400480800aed049b54800e08021fb00148080ca09e64c00d4179b3c031c6523ec007a080b11d008228803a08004b100d1dc800ed96c18002808005cb002fe880124ae50c00a208006c589a2d0811a080042d2eadfc801a5fc8780046080b6590006cc802c0848e870001dc8018080217d001fe480061548b8006c080babf002410801c024c48004a0802c35000a34801c09ed84007408133bd000f4480340807735000e4c8026080010f0952f0807c1c9cf800e60803acd00a094811a01ba48009435013004d60804fa5029af480840a0eac0012080ae5900c5f88028080128f448338800203e2fc000a0c6bd0002a0801ac91d307c8146080005308000ad828611004606a89c003c,
  0x3e41a0007c18aba8006e08132d900036480040b478c000608004690179b8804a03db8c001c08000ad0cf6fc81702a29b400160800be904722081b0080006b080026b070d41002a15a14c0032080122900e3c88040080169700c01880ba0801597037f2c801e080061f080080f003ac9001a4232a4002a080cc2b0004308024080b165000ad8807846724802400801505030128813c080004906ebe0806e0481fc001608004d500637880ec080098900e0c080340817c2f00034880c6080060d002f4c8038080552700dccc8040080359b05a0fc800e08001af080038b00854100462ff1b400ce1181d801967e3da4002608022b700f9a0801e08b24c01a2d7ad2002c00802ab90011e0800608016b5080ffc80162c2e48003e0fcd540058080289f0097d48056080015d1fd7b080340499f8000e080302906079c8060080d9f70001f48066d83280029a0802bf90008b4804613dac0003c0492180014,
  0xa9da54003c08353510007ec803c1c59cc00c0ae8d8404e80800c957fce5c804016563c004208001c9080037101b0a9003e080183708a524802e08018f5003630801a07a75c0054080045577480c8018080321500200c801e080119b0024388010b8baf800b008000fb02dcc88040080235100109880180f4c980050050878001c0800097030480800e0801ce11608c48030080019900cf3481ea6104100026100002b1c43b4811889b41c0054053d0c001a08011ef05d54880780905fc1000028801c0805afb009cf0803c080388f01f0988038074f38006c0811fed00011080ac08013ed0e6928802c10a8400054a84fe800480815c41001bc8800a1566240062967cd0024010fd50002e0805c890040148032052eb0001c08544850000d88032701384000a0818de70024c0809604db2c026c434684031608006533e025080121ebb4400208135140066,
  0x72e3ec000c18dea4006601b4a80066080157f119bfc800488dd5400548aecf4010a5eef68023206ff5401c20800065044160801808784e100003080a4bd2788005e0ba954001a0858b6b0002d880220e60ac002a080063d008e208008080059506d9f080849cd3280046080025f00a524805a08146c50005888032a4051c0024083fd1f00008c802208018492284988014110ef0000458c87800540800101034500801a0802af1002894807c0800ac1006354833e0801a2f0619d880de0801ca301501c811e0800e87003a20803c0800223019668800e38d07c00720802e6f04c91880100807b8b000dc8801408053f300362080060800955003674805a0213e000cc20e4380252404b54001608055d9000708800e08003ad0b0d04801c0804d51025b3c808c051b74001e01b6d0007002a9300050081157f002a108030688b100052080035b030f3c8030,
  0x80011b056238800208006072b3b44801608ac1d7000048802408002bd474390804208015170e592c802c04f16c00280dbcb40054039e9400b4080110b13e42c8014080398b002f14801608002b30063c0806c08086d1002c58814c021b30016202986401c624738002e408028f704dc78800c17c9e0007208016450ad14480064278b000220800dc700393c800e133250002e8f50bc000c0800293015d74800e0801273001dc0801c0803e8700088880963b9dfc00d80255b4003208011f5001da880240808c8900020080220dd8d400380818ad9001b348064052a4c00080802cad001214800662807800f608225eb000a54805e080ced7001bc081a0080af9f007780806008002c51e67c08018083a68500013080280801c810105c080240800dd341c9b8802a0adff4002aafb1b0013408006fd0028b88076080056501172481266c7e3002f6080184300092c800c0cad6c0018,
  0x8010c100192c801e08015cd178f50800808000fb0107c08072088aa3f00001c80ee0800125153f0081e874a1d0035408018d7066808803409a7a000140a3626700000880640800b5d0139b080600da2500338080040f0ade008006080095f005bcc804e080083f00d1488010d718e80014080085d001bb0801e21f0f4002208005030037b08036084e4bb00006c802a08063050005d08018973020000608001d3080022d059b5d000e08020ab0e831880240d6490009a08003ad09257481869efa90000c08010911fdbc8800e0b665400900818aa3001a3c802808016130046ec816e0800f6b2815b082f408000fb080015b03a459001408001250b0c20843608006fb00e12480144eb69c002a080010f0103888078080904f0002f8804e0802681004b74807806f13c000a02b5180090080a12f000b288020082d1f7000bc880062ad60400820b92f8000e9da00c001011bb2400801088cc00b40efb4c0046,
  0x25e90005408024c5004f98808008006ad008df881c008000e5125778825a08013eb005df480820800c2f87a530813e080050303ea6c807a0803191023bc0808e0801a6b0c5604805a04b330015c0a00980012505e9c026401f9740002072e38001806d328005a73d92c00461b42d8002a0803e1d00648c802a0801ae3000f9080263d16d400360869a99000038807e1ba1d4000408012370015248026298f58000a4befac002008515330003648006081e7b50002f880cc0814345002d10801c481e48006e084ed9900004c803052f88c001e0803209001b808282080080f0045d483be06ea0000900800ac1005160800e080a4c30033148028080067909633c801a2adfc00030082e943000520800c08949e1000038803a6c4f5c001208155d5000c30804a0801ebb0952dc803a0859f8900004880d8924c18000623e74c0006021de0001e18dcec000c,
  0x59f150028808001df080024b0287e1005e080b9b7003984801a080a53b0011f080040852a8005c0801c13000f70808206e07c004e057e70001408007e101da68801c080c6910040b080480802441068220805008063c500268080820806c35001e0c80c03c162c00420800fad00afc880200834105000188806c08003470800581005961001c0ae5e800180800be9001728808c0f8ea0004c098ad8000e081af7b00013c80060809f77000ce0807c0800e35009408815008012fd062ad880984407c8014e09bec7b00000c817006def4002808009072b8e04816a08006d900cae880a0033d68014a0da40c00b0080098500b6448102080038f004e808028080058f340470801433261800400801fe1031d88805001c7f8009408006c53c99c0800e0800dcd0e3384801e08006831b27f8805e0b49e400aa08002bd080076100582900109148c8000e0be70c00360244900064ac5d38006208012af000c44800a,
  0x80112d016d1080e608052c70008548010c077dc000e05208800309bf84800d60414fc0032080003d0800043292b09007e0825d93000514811802c1b4001208001eb9d74d8807a0802eb703311c8018c9e1dc012008004bd08854480d0393834005c081b9730003a482ce080004303ae308012058c74009295a2c80004081f18d0013e080ba08034c900708c808a08b0093000018802005e8b8005e021e3402a231fa080142743964004208061c7004dd0804a0815d930014748010099444004e080134906da4080146151b800480222b80016084084700006c8110082fa3b000314802809c9540032081c08b0002c8804e08000b3047b7c801c08233290000b48050355e9400b2c698d0005641a65c00640802d4900174c81a43209ac0044181ed40030095d40f00001480521560d8010e0800fa70d134c804e09aa10018e636c140192,
  0x8001d31f5ce880220dd73c00720802b97012960803809a9a4d00001080220800761366c3c807a0801b050d496880a208002590ffaf4801057e18401b208012790ff5308294080247900f808813603d344007a081340900198880e20d401c000208077a7000260815603e534001c0a95d8900000c8138080160f00405c80360800047113ca0800e13c8d400a00939d8d00000c805c085273900016c802e08016a92c4390800c3284e8002408089110021f0805a03b454006607c290000810a8c0005a08027170316f48006080066502150080540804eb300099880fa0ed96c02760800dff0028f8836c11bc200026095f7cd00001c80ac08001a308005030251dd000e0804513015fa0808e0800e27005ba4804a34cdb000427f7a74003608003c7033740804c8a04f8002616728400ac086ed4001408093c700835480165a0e70005c08016971b19488024477e3000480a12a00028,
  0x8006070b39d082d81d330000221562dc000e02c7a000b404af68001e229784009c0297c400c408002d704a4848098080686900b3fc801e2245f000160803941008154802401c0d400ae080b4e50003008080080003b144a0080ac08016f70c439881163cead4006a0837f610006d880d2080187f10acf48122080018d09d0c08108080e95f00053081b447d97800360801159002784806cc2d15c006208000c108000e3535641000c080d5b9002d288004051ba0001e080092345d77c8086088ac8004c08001c9024840808a72ed3c007a08070190005f8809408016cf01e3908020080c635000170801c0807dd500040880da080007f02b96c81a210ec60012208004190060bc82da1b7cf800fe338ecc0016080279b02838080324e971c006a0800509008c2880687a71d8001e080175d000ecc802e08008712e0fe0802c39a07800400800089055e4880060801505002d6c801a,
  0x7a7778003c6551500060080121d001bd0801e080a351001dec804e080080f002758801008061ff00a608805608001c9080028700c1fd000c08006a30024dc82b20800503002ff081c00801bd9152070824e08000e90583f481803912d4007844b28c01620b9f8000480801cf912a7f0805a05cfbc001608000e55b4d30805a08007ed016c44802638a950004606f4140026120cf80016080002f08002770990fd001401eab400581fd994002a0fbd60000c082cce7000288800c08000670800095029a3100a8080015100dda0809220a70c000407d34c000c08001a500caa48030081684900225c80a80844a470000b480122fef3800360ee164008a083332500007880c008c4e53000018800605889c000e08025190410e08070052ec00054b9b57801280806a7b00096880dc2eb1b0016e224fac00020800529003cd080840dabe8009a230cc400ae08025f9003ac880b4,
  0x83ac0001440802063009648807a080030503fa0c805a08033eb0048d0806608bce19000034806082690c01ba2913f00014020cd8000c1338b0006a083ec4b00009c803e0800925001cc0800a088f2c00123ddc88000c08000250647d0800e080028d0532fc80540801327014e9480dc1be6340066214ff8003c080804b0002d0803e4db42c00120250d0002a080a72300032c80120801e9502f00884cc080008b04cc80837e27c534001a0808bbb0095f08010080f421000750805a101cac005a61cdb8003201dbf40010024e64002008089ff005fe4801e03caa8002e0800c9d00c69c803608001af080033d0150010006bb2b4c00320801fe1001730800a080014b0800167121fd50014116654003608096fd0001888076bf816400d21fc548005c0831ead0000e08048075f70004e0898fe70000348006089e0e90000e88018080071f293608802ab83fcc001e,
  0x804b7700101880520800f0b00ea3c80084c00f4001c07acdc003209f11800b8080626501009881500b3478000208011a10165bc8054081b84000a080032b08c4788024060ea000080800097080011901f251002a06cb9c00fa0a1748000203530c019808038710011e486d60800a57836f588012081e2230004a480142b9024003c4a49f4000a0801145275e5080020811543000fdc808a0a04a8000c0fd1600012090e9df00001c800408004cf0238bc80600812c8f0001d4802a0800abd006360802a0802e0701e684804801df94002c080115900220c8028db09240072164370001ac30e84011e08013df0a3b00801e80760c000601c9080026080254f001474800608016331d086080220f1944001e08144250007e080060aa29ab00000c807e08000b30a8f4880c82d8098003c08001df360bf0802adbf5a4011e024b400168080067f002c7082b8,
  0x8009ef00277c801c2b06d4003c1125cc007883298c00201da1ac007e2f8ca8071e2bc59c01a60805c1d010c008028228e70000e3298640022080079d002e5080205227f0001205f36c006c0824a4900008c800a01c200004808006bb01da308012080cdd300102c806c4dbcd400140804609001dbc800a0bf80800600886be5000048804a03c74c000c1db8ac004608006ad04d1c0801808042c50500d0800e08108b3004bac803c04fa8c003c084e21b000034808408202ff00026c8082021d68006c0800e35003060804a0b476400520801fb5072eb8856408ea397000060823a281ed4001a080254300129880040813f55000210805608082810005b4800a08008830186f0805008013f918fd30801e08004810341fc802a02b180000c080016f00c488804e0800b1b010dfc800c02823400360897b4d00008880361616cc00660817a530002508024,
  0x85c4a70001f081000830487000990804a3e255c002a08015f708144880f04634f8003408000a7334620804408000df3b17588076080108700ef7c814045bfcc03404083b4001409151a100001480ac0802a8b001254803c08016b501c38c82c408000df0800269120085003e3af510002874aba0007e080029300c39c8050080094d00d874800aa185f0003808008230029c0801e08061130070248040080e3d10001ec803808006d9002794800a080167501758080180d9590005c08028bb005bb8800a080001d0f14dc805c03172401360802113002a60818c6ce2c8024808012df00350881f6557cdc000e08f1d0004208398470003c4800608016d3027ce081b00800257420dc080ba08012fd11c0a4803c0803cf7004a2c80dc01e9e4003c0800b8d422604807208004071044c0804208058df000dbc8060080101f3d9ca48036080028d0800779009631000616b204001406916400180d0a9c000a219408001a,
  0x8c8a8000c080025f00f460803008030b9001580802a080004f6fb3b480520b81e80042ca9d640192080d87300672084760800e9500108480120802e1f0b7c50807c18a2d8000e55f4a40096032b100066080958900eac4801e0801a87001f18803008000532e2ff88016db7e3c004808041b7043e9c8012c462d8002a9b316c002699dce800160803fdd00059480ce0800409024920805a15e734000c082eca90002bc805208007278698b0806208da123000014804ecb31b000ca05b6bc003202b868000c0807121001700804c44f89800b60804a6b00193c80b2696378006808000832ba85882ec311af0027e5ece4c00d8080252700434c801c08013d50014c480480838e6f00027c8042dc0488001e0800ceb02ca9c80860875b00012233614009608dd273000020801608006bb010704802408002230c948c80a802c5bc007a094ee0d000028806c,
  0x6e6c0005a0398bc001e070430002e080103f328344802020ddac003c0cf88c008411328400667916d8000a7658ac000608002811a7228806e20678c002a0800c89025108802e4500cc000208005770e1f28802a081c7e3000c8c80520803a4b011c40807208001a57f60ec830e0800bcf0391c080280801d71004dd08020c3511000880801ab1003420802c91f0e8001e08099bf0051348052080127d4546688024080130d2693a081100e8b80006c617588002208003d1005ff4802608002cf06c29880c603c8d4009a080068304c578813403dcf0029a5c8e7c0006c06fb0001e1150f4002201c5f000542377f8001e6cf594002a081c2650000a8819a0bcf440346080017b0948d88060080023b0e5278801802ae28001230c384005a4a2ef0004a13f05400300800aab1d041c8028080434f000e1c801a,
  0x800bf50052d0801e03de64002208112f9000210806201e8540094080b6e1000b7c80480a7d85b00000c806208a6f0100005080280806629002760802c08090c10012088078083788003ab2c4ac001e0801ba700d2a8803c0800de76e1e70805603b7ec00340605f400180800623157c74806e0c32f003de080092f016f0c837e080136d0075c8803409c4500014029b58000c08032b3005cf0801c4f41d800720800281274fbc801a0800277011da081025f9644005e08001b114c220802a06d2b4002408001df6e91b4805a098c10019e080229f000ccc80140800ce3002bb480040817f4b000174803e08000bf0223588004080002f05c2e080080895900012dddb8c007008001afce11bc80420801915001308807a08199d5000104801c9401ac00ae0802c81000c00800808261b9000190803008011d705f1b0809a2776ec01e013fe3c038408019ed010bcc80380817b7f00028c8072,
  0x401700006613d4cc006251ab7001a80b736000b408097330046688032125e7c00d80803a1f02359c80169f9e5800aa080025f0800529015b4500280802ea50302dc80300c645c0042035910000ed4d9a4000402a1ec0048081e263000234800e080169716da20829e080ac270009548098080031307c7a481da080005305ef0080720800f4d008b64814a023d08006608093010002bc800a252fd8002a04e15c002008071d10008a4805e4c1ad8004a08077350005cc80f00801c1903da0c801c01c50c006608fc6490000608006097bc4300000c803c0932da3000024806e0805e2d0003808006080665b00029c802201a2500006651ce400240803e8700e13c8048080049d4d517c808477bf44004e084d8310000a8813209c605d00000c80ae187f9800845afa2000a4b7459803a8080eab3003e4881300806c73000498821205c234002808003b9b51c7c8002,
  0x803aa9000af080ea026fa4007e02ddc0004608036f700560480120800dc700111080841be388000e08026b303d354805aab2c48019012349800d80800a390ae76880200804f2500ab088034c3a5c00072035184002c0807e9d008e3480160a7478001408054c5004e10819e08031ff00050c80e2080b1b9006c3080303f4bf000420800e1d00270c809c05e40400720803a270043508078082573f0000c0813802c970000c0800b93014388806008047cb0106c8803e04013c0048034ccc002e08007eb05d4b080a202fcc4004e044190006e080d8370081ac80541be4ac007e08033b9002ef081561ed69c0028d232dc007208071590021f080f813082000d8082b40f000130800c0800d0100278880520800e212dc654802a080023307ae20802c258ec80010053b0800aa723e9c01aa0800fad0a1180819e030cc4000a080018d3106b08018,
  0x80c5770002e880241275f000328436a4015423490c002c088844009029f834002408186b30005ec80720720a001fe6376f401ba08008517e027081760804e6701102c801e0804025002e8880360802db500203c8004930eac000c0800a6f064e84801408000831de6548006019e3800660a9d24002409bc93100001c803645b5e800240802cff006d008022080c94003cc8e23c00ce08012d1014378803c08186e50001d080400870a0b000030818c2843b801e00800df304f2a8802a08000d307ca4c8008031a6c001008014cb02340c80ec0800101208c6c80040788c40008082deef00068c804e080247d0033b8803a036f3c0098080472f01b6ac803a085b2cd0001b0801401b8d8005a083dc150000448006082190500014880be9d9dac007e0310b000f82937a0037c08002d703847880260834bc0022092d7801700946be700002880b4,
  0x8527d10000f481b04eab3400ee0804e5f00c4208008080069d00aa50812a080314500a8b480b00814e6100016480041ec2ac000e0800a1f0e50b880340808369001f5080060899f4006608003979f9b588044236590004e40f91c00640807ba10043ec80c008008270dabec80500803d1f0003ac80581cd4fc0006bdc750017608000c5017f2c85aa6cd23000b6080025708003e5006eb5002201db80002c560e88009a17b9ec00020800c2f05c930802e08000e30868bc802a08004e1002dc080445bbb4800480815623000f5880129e866c006608019a9001d1880480800a310025788004a7dae0006608505c001208014b7001b90803608004c709138c800808001b7080023b08e01d00e801ad8400262a24e8000408003ad09d6b0806e0804b1300181c8004080008b134c4c81327145b8007e080038b06534c8014700cc400a0177dd400f00800f4d006aa480020fc2800034,
  0x1bab3801188b5f480002082fe490004648040397fd401f86ae2c4001e080245f00256880aa07bcec000c08088a50001dc80064a66e000580800a31002bb08068404d2000240877f0f00005880407ac4a8004e08001d320c4fc806e0802807003f20805e0e3214028a0c5ef003a0080052fb22b7080ec080a3c700081880660809949000d84801608000fb03504080061824240014080a1fb00b084802e080002b08001af05acf100306f5970015c080005902a46880b4230370006edcadd400040a750d700000c80620803c53008528802a2fded4002202a8100014039e3800361fbfc4001c0801369005a3c820c02f084000a0968667000018800e080025f0fdf1c80e208008a500e6b88014c62e90006c15d928010e7c74c401e0acbed401b00801a870045148046081f5470004508006081eb2900030c803601ea980018080e8a90003a88086,
  0xa093d001983c7d6001380800f6b0050508082872094002a0800097029238801e04fb24002403a464000208205ab00055080a858f60002a40e554800b4082e62d000930809c4748e8000c08005d5002a008044080165500ad98802a05f1ec004e0493b8004e080004303ffdc800a71a9d80006aadc54003808001b101183c803609c7d00036080de6d00154c80fc08007c902f4a4801c1b0654027018ab8401e608086a50003d8807a01d114002a081321f00052080300800a670226008018080019905335080220800cbb001254803c0801c09002424802a0800233794640803e0801da7000c1480de080052f2dfff883520d46f4005a0807bef00e8b080261af35400645c4fe4003c08001f3020a8480062c9808002c08030fb0022c08024080144506f178801608019451e9d44803610c6e000fe080f47500055c8196090558002c08028f702eee08054,
  0x571efc00de212b680072080063d014b14800e08044510003b880067d9a8c0036088670003408002931e3c78805008008a500d4f880940801a7d0309c080fe8c7e1400302c405c0064080094d0bd63c808c02650c00760803e2f0010988050024698007c046380001e08068e100053480960800dcd003348801a08d115b000074804803343c00fa0785a000bc33813802b815d4c8020843f338005608032750008fc800a0800119080014b0d9e19003608005930082a4803c5d5664003008003fdc91ca480260893613000028804e08f1bc0042085ff89000178806008000e501812880ee0800a7b28acc4800c080010100f4ec80621e308000fc0c99c8010e081c6bb000244800a03b178002c8e0000001008077710001e0814a378174002008010a301f574801c08010910058d4806c08007b54e111c8018081774f0000cc804e08025970110d080dec37cd40152,
  0x8331cd0002108006080138b00192c80a220580000b6428dd4017a0262a001c608002e30231fc813e080c005008ce8825e097c23d00000c80180800edb01bd5c801461930c0076a4cbf800121974e4002c16eb8400120801517111c28803c480580008410fc28000c080033d080037300a3a1005a08010851082448006200c6000480800bc3010c30804c0b9c880054080115f0369f08032080009708004d505830d004236cb4800240805707003a60801e2baf14005adcca90003a08000b5080040903b1fd00f23f4e58012068a57800c40278700266080092b001dcc80120cb2a0005e747ce40042080038b0c9360801808005d100ab308036084a4ad0000548302332740005208006df009e34809008008056b6fdc803c081025900051c808a22abb0001465f2b8001c427e30001e08026ef000e4c804408003fd0080ec802456ae9c008803d6bc00a8,
  0x801bef020c0080420801a931255cc8078104d2c00407260cc00480807057000a8c802a091c44f000018803e080026900ce1480120808d79000278802e08008cb66c7bc803618e4c000240819a1b000108800e6e99e400707f3f7400c6080e1bb0035d081ce080489b002a54803c68082c0036372b10002095795000280e2fe0002c03006800b4081f2a10005e0804eaeedec017e080045d05095880242b6ec0001e080015108001fd00ce05004a0b4fb0001801e5c0000c08000ad1ee5d881840801afb026b208132d0b03c011408006a10535d480200808cad010a2481aa08044c903c20080243901a800180800d13455288804c418bf0020609f62c006030384400100373440042100000d556680800206356c006ab625a80032080032b08bd548004082d2a700081c806204571800a00800d4f0017e8808a0834f57000054806e021fb8007c,
  0x82cfb10005288018080144d1185d88030080d4810003d8804e0d9ddc0018080010f04e3b48008d3ad5c002a08093f70045f8802e0802b6f000834800216e058003a080065500d5fc80866c6c080024081cce700014081860324ec001c54b3dc0032080268300144880541c8df000580800a81005640808c02d4d801b00800043042b4882c2080071f0db60c803808014e30015ec8054481f0400220818f050021d8801208011ab00111c8018080134f020c34804a20560000342be0a80084089eff3000090817408006a30023588132080064d047ff4802a0804f07001050800208829a50000ac801e085216f000070803c065f980006080185500f8fc80700800cc70019a4803c039e4c008c0d89c40034080136707e864803208004a99db3b0814e0935d8b000024810a080551b002d40806007dc80000c04cfd800240502a00028080782b00099081d00818f2f00017081cca27c3802cc,
  0x10ebd40024080241700a1a480160802b69098220800608000c108000ef082ced000208005d10b6f30800c080047f00ede8809678532c00e40246bc00180805917000b44800a080309502bb00806208001bb08953481f20800a57006248845a08034570323c4802429bcec000e080010d209e4080400800ad9a7e5c08020b89e800070dbd3e00164080029500900880f608001b1080057700b25500be080019901eb108012091ecc003c08047bf001b84800607702800060805e0d003c9c80960264f0001a0804f3f00035c807201ebf8002e08012bf00a4c480a40801357000d0480060800d2b002e188016481b540056d6d510009a0800e270557ac800208079070001e8801e3b1a840030080139300757c803a31ec78004437c360000c08946bb000028804005b4e8003008107d10000d8888a081ee350000a4811a080006d08001392e6ee1000a0801271000e4c804a080991f000a488018080b1d3000748802e6aff8c0042,
  0x82e9ab000984801408064750028fc8030021fd400640806053027114811c029a74003a080016f09c0a880920537d4012c07606c00fc080393d001c0c803a080047f018ff0803e080877f0129bc806608002ab02b67880e47e5c20001209bc5c0004080038f01929c8080a3bf74002837bfcc0014080259d0022248076090e1000020818e4b00132480040773ac001802600400d48182c400e8073a0400c8080a1a500040c803a08510c5000078802a03a2cc00f608010211b7cc8832419eb100012082bf550006cc808c68e084004e08007e1005d68801008023330a99088038d2156801cc080004908000ad034e9101560802485028c5c80301b4374001e1aede8004a16318c011e0801d9501d3588020082380f000ce8800c08008a5002d2080120800af30403ac80829a33f8003c052a400050080017b02bd20801209b9d5d000014804608004a306fdb0800e,
  0x208254002c95ecc4001007b60c0042080017b08001c101a8210056072ed4002808010c902b49480020834f73000160801602f04c00080802eeb000ae4817e0801a890008b882a2084552d0000d4802e080016109f07883060800101250b5480c20810ab9001418816e080772d00054481268d2870000a0809127001df480980801c55000de4801806bb3c00400d707c00087b406c00640800df309e034801e080002b055b1880080213080016266b14004e08054e901aaf080ae0806695006534808a0800611011580808008029c3003c808006080a87d0034dc80241a85c4000a06fc48001409c13000040247c8002c16907000b479c2b80010c8d94800686235d80106080003d08001e709603d016277dc18009c025e90003675f0b400500808891007b7c80760fa5a803cc148c2000441804b8006a39d8540014a4218c0004,
  0x8003a108007570054a1003608ad9c00660d11c8000408002dd01a8e080444ce818004e06bb8400340800ce357b0c4801a080135d019160807001e3c0002608002ab00d75c801808004a308bf3480840fd68400040953d61000024806e08001f708003e5015909001860617800100809a0f00259880380805ced004058810e0800e9b01693c8040029c64007408021b5002e4c805e08002090a3338803c08185ff0001208068163e7000ba08069a300609480280805455003144825a0ddba80306343c34003c02eef4000ab7b280004208028d9009dbc80720800463004f68809e814724006a02cec80014022ae0005e08003d10058448048105444001e6d0ab800540615900096133a34002a0800029231810803c1024f8003e49c024000a080022d00c9a8808a025b84000c102924004208000df141a0880840800623005eb0805007c010003a,
  0x800b1101b964807e083a73f0002c0814e03f9fc00d808011c5003c54802a01b8a000200800dd50e21e080c40449b803022434cc028221cf5000220827bb30006b480c60801ea10021008098163430007e3d9154005e08012713a7e988036080325900bc4c802a0800e7101f24880620805b97007c5480de08008f90447288066089f0af000094800a025a88003231481c005a08031ed0041e08064080033701f038802a34f2fc001409353c00c609041af00001080100546900018080010f063540804e1b5cc40008081258d00073c802e1cb978003c0800aabc88ec0800e19ae84029808004ff050cac81ce0800f4d00139880f07e8298010e1b5034031202005800140455b0003a08280f9000c2480680c82240012080130d1f443880180843bfb0000988006080015d00c36480161344c00012080015b014ab4806c0880d4003c79df040056,
  0x8001990147d88002080327700652c80640f56f4005427756c0008821b24001e1a19f800820233c401227b9b300364080413b001428805c0a45779000010813c09a2d800c209aa84019007e18c00380801367034fdc8042080118137c340803608018e5001d6c8006081437b000368802e08d113d00003c8020080690b0013cc802e0814e430001b080380804253000fe0800ad676dc0018080260500ab2480f60804efb000330800e080025165b964805a0813dc5000ca0806a967f1400f00b846400c80800b2900183481d2054b2802ba08022db0020748022083b61b0000c08008080007138b49080403c165000421c05fc00541ade04001a1b3730006c080b1190043488136080028104358481040801a35059ddc8004086d3c3000024805c08777bf00014c80068b4ea8006608025270492a4810c256c14003208014451105d0804608011e717ebfc803007a66400a4,
  0x80092b95e980801e08047a5022efc802a087806b00003080d21d3ebc006025ceb401b2081a953000268801c08003058e599083aa08001eb00923c803c02b93c007c6248ac00260807baf0006e0801201b69400700802c870c1b9c8342049878001e0572f400140808587001d8c8006411a18002a06260c008208005c900b3d0802603eabc003c08001071df7048030057764002826a8c4005002049401c608a2877000030800808011d71dc0e0801e1fb4f40016080251300079880060f37ec001a080116f1e4618807e0800fd10b96cc801c08014e30d538480020e56000058080738500e6d0803e02c86c0036080013d888f58827c0801dd70a82f080d2080358f008a3480ac080362300087c8032080aef5009530800a080024b08003fd02520d00060800065080006b025ef1001a08009d9077594802294bf78006608016eb0ca74c80683dabac0058252324010a080aee900105880a0,
  0x800f0b0046a88072082f19b00004c8010080259d0ba3cc801a266a100018080006502f200807c080274d0636a8801e6824ac005a167c58003e08083e700033480304f75fc002a080275301c598800a03be5c00200456f400b208108c70000f0805450de2800f0cbad08006e0814233000d9480120853c990000b880fc0e4d30007833d1c0002e08000bf08002b301a25d002a0810489001e308056714844044e03b71800de08204bf0007ec804e08001b1466950800c0802149029c28804406ac7000180808d910001a081260774a400100820af10002ac80aa08040eb000620810802c6b0008e0802a8b002c4c81d0080d3750018f4802808167110000fc801a080071f00307080164260cc002a080160f1d6130802607807400160801387124428807208020c500402c804a080020b080050301d321003c08046390086a8800a08001cd01f41c800c0803cf1000984803c0a3794001a459bb00028,
  0x666a1c00ba1470f8003408000f106aaa080a2080058f07d13c80300804955046fec802a493638001a03050c004003fb6400aa16c460009a080013308adbc8230062524053e021750004e023574000e080092b158ab880420801e8f03a81480d208030cb010670801808000a32ee6808024644e880028080380501d1d88006080059908008ad00354d00c8080012500dd448028080029500c9fc80300816f51000f9c80de080005308001992e1fa10008080468b0070f0800a08020e7010e84800c173e44006c08001df2f237480060801d7d000e40809808056ff00dbb0801e080521902d2448066b27888005a01daa4001e08009430a90b880fa0801613000e6482a071b02c001e093dca5000018801a080064100c09482be389a58026808001076dcd5880320801b65030a9480400395640006083fa990000d880020800ec300aa148022080025704da90805408019db006f48805085a7e800360800d03010b34802a,
  0x81aee7000150802a081e83500120c8036256d7000300224100008080fabb000dc08016675204008a0800449a95600800c08ee78001a217eac007c08005ad003ec48006ddcc7000021aa6940030034d0c005454535400e40807441001d24848a4b2568000223782c006a0800a570b30108068080213503fe20806c28da38002a08015250014e4805820b98c005a103a70001401b398003a096b04003e0841593000548801208009fd06025c803408001fd017c9481a60800f310aee60800606c58400700802f7d0004bc80301653b400020942f97000010802a044024001c8dba3c00980e891c009a01eba0003c08002a100bda8803c457e90001808004c10800577002f41000c0800d2b0014e8803860bf08003628546c00040809931002a54802a68691000c0080d4690076b0802a08823490000848026080038f027d90c02a,
  0x34698400185d1f3400480808a5f00071c80b207e0f0011a078fb4024e081f7590004608130080ad5d00018081f208002e30df824822208029870012a88018022158001a0800b5d01337c80361dd658004662eaf400627bcde800540b8670000612d66c009008105e900046c802e0889d71000078800e1a20b40004a15bfc00020841ecd0000a0806c0812f7900149880540800e59001a6081f60806b9f005afc80d2139ad000ae08001cf0144e480180802ec300129c801a064970001008105050001b0800608008590b787c8026080007f069ce880c00e4548001eac7b6401801e4dfc007c08002a52a360c8032080247d03b98080660800fd318a9ac808405d374000c0c8bfc04c20805f3502b0f0801008022bd02aa508038031280004008000d3080021d018f01006816aff000340800515004b48803c14043000060388ec00146046540256,
  0x80f971002c84800417754c001a080ad53002a68809008005db4eb52881ba0801ecb09cc8481b602a6a8012e6b158400040807dd500041480b00ae75404bc0800c73091f6c800c15165400540800be15c091480166621f0003e089e3f500005c801208002e75b56d0800c0abe12100000880dc08023270017a08030080aa5d003c00802605b3040048080132707cccc807018843c004e0801eef00b748803608006790c51e4801e0802861005100801e067374005008007db04d0cc803a03dcb001645b0178000a080005311e1048002747610000408009435adf088054103020025e0813adb000ef482ca081b64700051083084e2840000409495070000188054080045500b7f0800cbb213800b00911fef000028803c08002ab0059608048105af0001e198404000a036b400002be6f94000a0d60f8005a08247d30006248026025ee8000a080169700480c8020,
  0x372bc005808029d50014048018224a3c00020809469009ee08036085e267000274802a8d54a000cc4ce008022008018350168d8818c080010dd3a25080b4080305501e888801a06bfe4001885891c0036080028d005e28801608028db01cf5c80080228ec006a080357104432880f80add58009c57334000e80800209028d70808a08003d718543c8006086aa15000030801a0811d4f00094c82da0803335006b5880445aaea00004086bf8001ad10504002e0802a73001f98803202d73c01960804a7d001d88802a080025f01c134800208059db009da0804e0804115000e6c8058242d5404be08007cfc65c988004027f30007267f704004410d81c005e08002930258a8801e02007c004e08018df1325d0802419a328001408065ff0002e080067d171c001c0801079001a64800808041cb003d5480160800119081c6080200800abd0115a080400800b2309fde08056,
  0x2e15000123d7074004693498000260a1e3c0018086f7c70001e4800a08027b9061470801a08429350003d4801c19445400140a892c000a08153af0026588066090f65700003c8086639d70001c0801f9d09ccd8806c080103909ace080628361c4004c080006d23be0c80447beb04011a08010912b8808803c098a1004de08000e5080013d0aad0d00500817c5900044c80e403001400fa1d9808000c13c4a0008c94e8c800fa080092f07af1c8030080203301c10480060e0c8800c239aec400d60800443967e78801e0854d090002dc800c08009550099e48018080205f00cec4802a0800083080009d04f1a100620806fd700226480540ca1a03000004805a04120000a6088704000e0470d800340f95d000324be794000623e240004e7dab4400e8084a6630003fc809e0829bdb0000f88046080edf7000534800e04a1d003640800139080033d02ed890032,
  0x427fc00947f656c000c7aac9c004808316a3000174800608005f30824288078699918002008015b5000fc880300a4060b000008816c10bae00336033da4001208006fb4136d080020801d890ee9048018981ff400280c0f840098bed6ec0154084dce30001a483cc082b4150008f480925d6f28000621298c0022486b28000e09452c00120802cff00f848801e080050b21226c803608001cf0820c08022baa65c004a08055970004788034080009d02e500808c7fab7800240802fdd00cda08028103830004e0800d1f571f1480ea080207d0033608032080009504339c8030d416c40054080254b03bc8c800a79c860001a08018c1000dfc805494dc2c00a005c57402fc08000d30a1cb4803c080044902b27c8034080023308002c500918d00021adb38003c080158f0013f08016080189d005724839e0802fcf00093882743146a00020058de00018,
  0x803481020f948102054f48008c08002e30f2ab081cc2f1be8003c0c05a00168080f38b000150801a4d56b40060080970f00242c800a1821a800620800db73690148016080241700106880500803c6b008b88829231407c00a208006f720517080cc087cc930000d880243c4dd000260c815c000c0801c2b003a8480720727e80012d3e20c001201dba000580a03500066c1d1e400180e6094006e7750280028080b6590007c88030083418001a05c6a4004208fe70005a08005c9030b0c802e025da0000e15f854002e0803d1901e7f88020080a8fd0002d8803408000df08005650168c102d80d22f0017e080075100e6ac80360b74680032088131f000164813809e5340210080357b01e614805a0811f5100290080e8087a5000780800971015540800c08000d3011a18803203a67c00120affa0001c080539f020a788002,
  0x3f62800100808885001398802a1141bc001e1feac8002608003f1004d84802e01ae2000122f86ec0030080055d009b6480800a055c000a080028d00d008803c0824bf5000090800e93442c000c08240d9000ecc80109532ec003e12bfc00034080325900ef28801208349370005ac80660804e3700202880740800017c35000801c5b1ef80024080010f01278080749fe318082e57c6740114084ffaf0000648066062528001e64811c001c08005a7a4d6fc80120809b930073b0801e080789500795c80720800b1b0029d08006080235102cc648002081d773001180800a080016f029ff480260804a8f0431e0801606b2740080080dff1003a04805408009eb00194c802e01c29000360c576c0026250558002a080013701405c803403cdec00425b74a800184f6ba800905d55f8001808002b3024fd881c8080d42f001fc88180028d88004e,
  0x1d8e4005e080feb3002be0801a080159701912c8064080042d02f3dc8044080741b0008e481aa080139f001f888058083d8fd0000a880c6023c1c00b60802afb000e2080b207191c02b40808477000e14812015889400166cdc380006084beed000084804a080071f3a1b58801c0800043041eb0804a04b9d400760802e2d001c50804e08000ef08002bd02b1c50054048b4c004e080085f1e97b0807e01fcec003c032f1c002a0882859000078802c0803b3901771080040800ae5006648805c080025108cb90808a08001b700a45c8018080045d08b7fc800c080071304f79c804208002d700a9108028080254b0097e0808a0800971001e6c80020717280052080205113ea44804e1ed0980012194cdc000608005e70076f8801a080059301ce94800c02390c003a0800137035778801e0838bbd0000b4821e080c4f1000fe0813e01b634007008b09d5000024803c050634000808158350011e4863008024d90e1aac8012,
  0x63c92c02fe079db801260806bdb009c84801a095848002408009770303e0804608050ed02bc14803c751a340084080095f979c14801a09e360004808001190185b080ac183c1800084cc598003c36f0100030167030008e0801e3d000a1480661e73f8001e080011900f624803ea083d00096081b14b0000ac83d806f15400d80802cad047b9c80100807aa50003848032080017b09cd608004991b4800123c61ec00500800359095a9480163d9158004208014b10307148030080132d0059dc808604b36800300378e800a202ec9c026e0803923006fd8806e0800acf00310c813c080020b02a7748122785d20003c08102590046788028080001d115a58800c09e28000200805f090203c080220805689008dfc8054a15014007e08004cf026328812e7d65cc00340800985003d5c81b8080316d01951c80124800002bd7856c06c0819de10007188066,
  0x1d45d004080800cb5002220802c0803b81032f38800c08004c1151030803608003df06c794802e43b8b8002c193fd0004608348650003e4800624e5c8002008004bd08c81880580354a80002c2219c000c0b2a740036329180001e165fec002ad8455002aa08001150252e480e601b4d0001c08009ad00b1a882102118180168080135d002a78804a0801bf70735ac802a049c4000722d899c000c0800067080009d02fbad003a08c6d5700003080060216cc0026081ad23001078804608002b3022014807408a9f400cad73f70001204d52c002008001390237bc802a08016e10040588034080340101083080a4082586500015880546557e0007e0804d83000e6c809a08001990135f08128c03da0000c081a5510011a8800408010691d21408194067ce80054051410005a18b4f40030966b6c023e01e4e000c608289730002ac8038,
  0x56dcc0002080032910218880ee096295900000c803c02be0c02820800071080013d031a110068080084109bfc0800601efdc00669666c8002402e660007008f340008c080cf55004e98803a06d674000208003b900e150800408bdb8f000018808c09edb00108080044345f400802a0802b3f02ee8c803403f1bc003e01db88003a02b0ec01400ec12c0084080132705505481484c6aac0140045d7c01fc08483dd00003c801e081265300016880500808335000848804ea88adc0040080cf9b002d548038080e43b00048482047741cc013008365d700045c80140a804c0034080015b03dd4c80128ccac000180800cfb010a70807e9d878c005617e9a800900b57c8009a0a8909100000c80082bc1a4003608118bb00056880100804d2f02f5f8806e0bb2ec01360806db700555081160816c8b00034c805a0b485000400e43f002d0,
  0x867f3f0000388010195fa802b808309f1000378800e033d6c00247a5f0c00eab05010008e0800bcf0454d480301d4dd400140802735001204800a72925800b61fdb6400b48fa6c4001e159cf8001c08021c70bf9d081fa0804dc9019f4c800603cb90002204c62c001430adec001808ac2a700001c803c088a50b00002c80280aaf4c0002080159b00174880b802ce68009608875350000cc805408306b300015c80de0bfbf802de68604402ce0837f7500021080da08005cb1c7c6c805a41b56800300803fbf0099288040080157d1281d880061cfe54000270e9c800281c3428000e43549c0082080269f004818801a0800067080029504798d002808623f300021c802c08016f900101c807c085f8510001ec82c6082169d00083880163485dc00c009bcf5300000c80960807bfd00d65080080f53c000fa082a7ff00029480080802a5f06bcb48028,
  0x800305402994804825ec3400840315d4021a080100f104fa080a4080102b02ac0880040804bdd000ab0808408000f126f2c8828a0801e89111944830408006fd4dfc7c80a20800fb301e8288024080016715d56080301e6000000e08000e364ccb4801208025f70080c08012080112d00829c800c08039230051a48046bcbe48006c37dfa0001a8b5fdc00be3006f0003602ecbc0078266424003e6201380076080004908000c703513d00021e5fc8000cbd68500006080198102341480a20863fb9000140823209963df00000c80020800241644d8880180802b6d018418805a05dd94001e080008326e4788022080014b01a54480ba08004b11ca10080ea039834012208195010001d8828201b494004c0806a7500a9ec81a415b9040008049fcc006402388c000c173acc00140800277120f5c804002c5d40056080c0d900104080d608098b900f3b480380800371007c4c8066,
  0x80009508000a778267100c20c6320d0000048030046dbc010c0941a2500003c800e080189b002b58813c080043f03138080124144a400061ed71000080272c00028324450009c835038000e0d1be4003a08002b302e6f8817a14019c029606da3800908d97880046080253100135c802608f2f4b000010802a5d4fc400300801021113fec806408038d703552c801ec66be80024080013702b3b080480805ea5025080821e033cdc02b20f1f60005204dc9400121d9f880026080388f04004c80360800043372ce0c01e0833c830004b48054080010d32906c802abeb38800c6284c6c000a08089b9001a28800608004810255b48144080028101a154800645d6f8004a08002ef0800907004f3d00280800b5715a50c806603d248000c08058ff00fba0803c08091670106c8804e080f961002c4c803c0801c810e022c808408013c32d29dc801e100dd000242304a8006e,
  0x8001b1216480807e080249b019d7c80f804546400109faa34011c0800503525bbc81cecdeee0008a1470dc040834b964013203171800d2024004000a080044f01932080120423b4005608025f9004430802810e9c000a8080059301c5f0802a0b1ccc0014080358d001984801094b894002a0800977065a00801e781cbc006c084a45300029480620b6d68001005611800720229ec01400ffc64014e045f78004259601c000208000d308004690359810022080155f08bfbc83960a1af0001408c5c27000098802a080427d03ee8480a6080042501a83880c65907b4001803bf7c01324e3c18005a1f992c01f4151e1c0034a9520400140815f53000244809a0801b2f0009a880140804a7d02392080420dda04000c01b604004808896b70000ac801807db6c005e08001eb080022d016c09007402222002c8,
  0x1088280132080268f0053dc8036023928006808a5a8000c080244301c3108082c4e08400920803d7b04f4488148030e880048ae4638007a18904c0084042f7400ba08474fd000398803408040610006308066098be9900000c80260ed658000608004e10827ec801e0800233a6ba10801e298e1c000c080a5e300094c808e23616000200800b2d15106080120802fdd000734809408034970023dc808002dae4037e083fac70001d88148080078b0025f8800e3ada7400180ac5a4002408145df002a8c8010086e5450000b4800e1dc048000a062514017c080e22b003bd4829208004fd0724f8803808016190078f8800408006df008010802a08005cf00e34c8014084d8b100014c80121011d00048080ebb1001ca0802488ddf8001c0800e7100a1a0813808016cf074130801208016ed172a1c800c0801e0b004a4c801805301c005a061410010408024cb011e288004,
  0x7d9a0008a63195c014c1ac2cc011853c87401aa08008e101bf30842627aee40012ceb800000c080009d080030104ca290006329454000208220270010b8804e082171f0000c480540842b75000284802a063340005e6d3d94005cab7304001e05b6300082d7ebb4000e01fc100030087648d0000d0802e0a128c007ab48840001216d0a4007e04d4a001200800a8b5acfe083404595a000120a3145d00000c804e080006b08001010794a10026bbde7c0052035d90003e5dfdc4008a080f0470024e0810808007b5003a3081bc08000a308001016b8cb9010e08003cb0b7f2c801e08029030b18c08004080025f1e3c488050032108010ec76e940034362c7c00ba4b3de0000802d4f0004608099cb00969c801e08000250777488020057788004624d8e4003609646a100003080cc0a73b802340801eef0225908204,
  0x80039700b20c81ba0800b6500a9f881b60801e0100f56480021773b800961bd28c000a080edf10003a8807e0228840032080169f003d2880520800a6f008fac80fe0871d6b000058811e080944f000294800e080b9e7000880812aa0455c00260803c8501c160800c080fb0f0008a8801208006a3349acc801208100a3000680800601ba0c001859c9bc0042290140003a080fccd00138c8014080045d04fb7c803c303a2400640804ec10004148222080025f04fb60805606b84c000608055b7000488803a080096b10362c8002080041908edf080660a180400480b9cb03000004803608000b503cf8880180818ac7001df88060108338008408031f7005230801608138eb00168c801abc8f700054080080502d68880645b6e60006e0801acf01e47c80e8080986b0009548006074dd800680355a8000a080074f1dc9ac80140800f3105bc9c803006e9a400063f93d0001e12166c006a,
  0x80051b0036d8803e6b882c000c94edc4004e08069e30004a8800a089316d00006c802a1bc4b0006c579a3802c417caf00078044ca00068c558d000968b6bec004e0823461000d5880343c2be000728928cc038436e0dc001a0807217000700803c0ad0a80036091ee850000348136451590000ebfc504001ea7400800160996b4005608002c5005c808054083bae3000068802408fcb3500005080220332dc001a369b38000c0806fbf016f0080780802c2f022b10800603d8f4007c07395c003883c2e4007e81e92000dc0a97280150d9a5080078189f4800020b8d2400d247af1000160803a1f005694802608009e30553b880280b1588003e6d10a400300800cbb00e9cc804e03caf0006401df880002076dec00a012d94400fc0831fcf00006c8038,
  0x808785002ce080340570a8005408007cd009e10816e080064d19800c800e02af880046080017b60b40c801208082f901078880b447de4000320805f270003bc8012080004308000c1258cf9005a08aa34004e02453800e2080099b002f7c80809f98d40010ab3834000e0855a7b000248800c0800337da1910806008010af00df7080460800aedae8bd481ac080011508005ad0154c5016c28526400780800b1b0056c48026301cb800841b5450002e080161304ea2c817c080594d0030448004080030507458c80020800fe927665080421cc924005a12bd5802f208097f70011dc808c7061bc004e01d8a0005809b9100066062ea400da08001191cc550804608165c700120c803cdd8d9400180ee9140030547adc00a8082eee50008ac814a9bf2f800a408032e902e790806c181aa800280805eb700c2588062802b7c006c082715d0001dc80220cbe680030,
  0x80069d0038b880320815503000104800a0258f0007801cf20003cb38f0800307f3068000608000df0558e480c61000047080008b03eeb1006008000c74f0e3081da0808335000204807a3baab801a238fa6c001a08000675e0090800a0bbf2c007e0800167020ac0801a0836f2500049c80b80629ac016e08003374ccd40802a080185500098480200857bc00181800007080008b5735bd0028080060d00408c800c080040913bb048002043f1000600a13d09000010802e989b8c00ce080024b011ff884c801ea48031e0802ed300115c8060083e3090005cc80ac080587b019a648002080232f004ff0800c0800d810a11688028084db5d00037880c27a7794001e6b9588000a21768c001e3a882800360e1264001e0dc950001e0800cc706690c8020a0895c007608032b301a688800c080085d00d17080060c894c00b4080a0df0001a4813e080016108001c112dce104ec0804d510009788014,
  0x905448003e080042700b04481ec08001190800455016d55004208022bd0c661080180a55e0001e08009a300ec74802808016e103d0bc801e0818d15000af88006080a1b7000b04809857d3f4001c84849c00481123d40024080019105e6d480483c1b6c004808007130f324c814c08012af1e9c7480408baab4003e091199500002880be6238ec02520c7f0803c8234e180058039918008c08060650037a0802203072c000e091551300004080180638b000240abd78000401fec00002a2d4b4002e9c7b6000120800977001d34818c0b4edc023608024df0031d880181c35c800220809e2300324c807808173f30024fc8096080179518187880180802fdb000d68800241458c00f001e69400c606c848020402590000365718dc026e08000f1584e3880062243f400540806b4100108c800e080071f0203a8802a080015b2886748046,
  0xa8d02800580805fe7000348808022997801c25d6994039a02940000c0362280004e06822c004a080900d012f108046080251900062480a4080323500064c802e082b0e5000060803808c68ff000050807001cbf0003e080068311751480280807ebb01097480bc18fc64000a08061390028f880083d05b8003c0800a390e0e70802a0800407005f44804643209000020800fd308732c80640803a51020c1c8072860b2001262d89c4005c084c3b1000284800a09253dd00001880968069f400620801d690048c880460806ee30021e4810a08000a301d0c8807008018eb0012488104308b3003d80835cd50006a080f63f6704005a08012b5099e8080720837883000044802e08350fb0003c0808403d788004808c28f9000048801808100f10033d880021566d4008e053e3800ec0803e1d01e980814a0800107011bc4809ab18838003008000c1013c688036080055dc4c3748042,
  0x5ecf2000080800f0d0fce9080160800b470015fc803e239e8801cc02cbb002f40ac4b8021eb8e424003a0801949008778802c083260001e080bcb90011b48040175eb400d81496f4004a081407500116080160a178400c081b0ac0080882b24003613ed780064100000daa1600802c0802ff90028b881180800f67005ec8800e080014bcd07b4807e08002c508002ef03596100102d00c000380800fd900113081089333400396160004033001d644000c080b2b7005294800a0796080032039f940028080008308002dd0350ad00900487bc0024080683b0149c4806c0805cd7001d64801e0800d8d4efc48800c08002e3027240807a08012cd00497c801204d468001609db01b00000c805608006f7463210804c0803cb500427880cc088b6000680832a89000290803008265990005f0800a080052f016a94800c36de3c001e0800c950197888044492c80000c,
  0x724f340292080b7130004c8805a0802a2f0c50648036080e003001c68801493d480000ab68d9400320803d750022a88096080091d0045dc83180802f0b0099dc80b8084e6c50002ac80b60800923a98710802806a6800090075f6000300800af1077400800c0eacd8000e08091db00059c80106dcd04006c9fe96400a808005bf0b1c9c8080101024004008025270127d4801e0801a6b04fdb88062080032b01214c800a0801069000e1080f2081b3430007fc8034080fbe3001cbc818204196000ca08001a50817448014170054006011801c004208015250629e0838e04164c002608122ad0004a8805a068d14002803270c002408038dd00705c814c080007103201480a0080074f0d983c80360800049172f088044076d2000660803aa90464a4803009f3a40016a07478003208001331ec3c480120800313005d4080a2080065308504c80460803ec30027908054080047f1101788054,
  0xe9800008808007450044108060483ff0000808024dd021260808402343800dc0802c930a686081100808cab000f40802e08ccacd00006c80140801ebb02f3a4817408beac0004032a240068dbff04000a080033b46fcc880c008001cd0217c8801405bf4000b2558774002c0800905004924804e080060d1d2a188034080123101de80808a18261c00a8692c1c01ce056b8002b47a5ac800060957ac0060192f8c0028081451f00048c804e082a7a9000360802a40f01400080802359007d74804c1eca74004239ebe000a80815893001170809808007510960208310081434b002f4080140d5f280054063d100030080560b0234b080461092e40012c3cd20000e044efc0066049e8800fa16f6ec001495219c00f45047bc00200851ec004e0211280004541a70002a08001cf05667c8128,
  0x800bc34a88e880100eb038004416e920002e080e2870009cc808401a9640048185784002a1e4ab8018c0813e37001e0080020803eff00f11c8060080a83b00029c806608005bf011b70802213bd2c000e051bf000060cbbac00ae1ab2f800640dc6200002babbfc00303101ec00d2080028d08003b300d0a903f40804300228080062f9c7e60801a0807b17000524805a08002590299f8805408050fb008f50804208016a90513bc8010081794500036c801a0800b1503fcc8800c08000c50635e0803c0800a630029d880160abfb4005aae05e800140801e6d01cfa0801c0be09800d408003d702c5c08094020ad80276100006b07d2a4803208005cb0041d88030037bb80040075c18007e08003ad0b8434808c08000b50c1d54801c01e7ec00ec272e94040e100fd80052245664000628804800620802d3b0036148024080b1790081dc8036,
  0x801cb511dc24800c08029ed077e14809052e09c001a080134f1d837080060800e8705918c80046c3dd400aa080b00500053880122b390400ba0b399000042ab5c8022809f70803d29aaff400ce8b2968000c69bcc0003008000a71a93e0800c0800a3d3b9548800a3fd734005480fbd400080beb3030000048024069914004208edd6d00001080cc483aa8007814a0e8008e08025f7010b6c810e080048b0087f0805c08001cf03d46880520b9cf400145e294c000408021a1006774802a0800b1107dcd08032080041b028a3c803a0800fb30184c88032081ad590013f4801808025e108edfc802e0800101080035b02b879007201f1dc001e080033d010b188098045cc80012d7500402880934da7000014812a14b7100480213f90001808002f507af408024094368002c08007c300dae080060801f99022394800431b14400380c0bfc008a,
  0x27ef580054082169b00108080060800c2f1240a4801a3e704000042da4e800420800301408f3c800ec0e1e8001603cdd4005c0803f0b0100e480060802fed002068804c667d70001208048e5012eac80300800dd571fe4480cc02d39c045e080004f06156881b002162800120aa02400340800a9704c5b48024080235300b7fc801e04bf78003e24aeac004c080099b00f24c805a0800869348600804219e6fc005402e3bc000e2436e8001228aa14004e08099cd0087388066054a9c0022080277f049a2882b80800101080028d07eb59002a08002b3c53ea480080802b1300aab4809617036800580804f2d000468833e082518100032c816060a734004a026e180018080013d07e2f8802a0807b2b000884807019f32c006caceb1c01202b06140024080002b1a11bc801a2992d00030080e6b7000530802408006bbbbc868803ccc9e90003a,
  0x45aa4003c4dcab4000c080092b00c24c802a080078b03b4d8804e082b44700021c80261dd980000c08013eb001f188064080045502fb20803e08000a7080015126ae2500060a79f80006034a5400d85b408c00040803a79001f44800e0800359d9683880040809ef90032d080740903f2700003880069fe5cc01f803a99c039c0808a35003dc483ae080452b0066b8804e01cb14001606c690000e08ab71f00004c811201d610003008040430004b08078080052f062160805a041f640036a26e400030b9f52000380801c730693b0802e09e3940018080038f0181a4801a129410002e396b4c00a208031190041108012086c2f300003c800c22bd2c00065c47380054553e60001a0811f4004c080060d94575c800608004bda5016880c2080a2d10080bc80040751a40086047170001608005d5160df480420800c9520c100804e8f961c001e,
  0x80051b0388b080900804ccd001530807e083d77100003c8026080006108004b1059ae9002e080c547000e34805667ebc0002a0818a4f00019c804c8cf3dc000c080b051001cd480aa08002b308007c30087c9001608055ed033c9c80020803a15001378809a042b6400d4049f0c041e053fa0026c0802c5900b878812a080878500318c801208009490e7f90802a121adc003e08eb80000605dc8c00640800cf71aca0c80142a00bc01720800bb908cfa080b610459c001e023798001c0804b650003c0802c08010fd007e88800608fb24001e0815cb9003020800a0f62ac0030080c57700411c802c080089f00cf1480963c347800280816abd0000d8802401dfd000ec03eb1800ea0801c0900e13486b208002f902a180806608852f700006c805a02c700007e761574004e17d1980002360164001e0800de5001928808408023bf004d20804e0800b3f7f04a4800a1198b00012,
  0x800617b7b8c0806c01a0f8034608005ad03492c813401c75c017255cd70006008004fd2faf90800e8a902c00600c6c38b000004801005256c001e0801741001428802008008ef12b40881b00800d8d6c8198814a29ba0c018a08238e1000150800208000a30800377054ca50066942200002e5a7b3c000608077b9000b88808c15db80004633a41c003c0800be12ddcec80da08033f1000f8882880d824800be0809ba7000b04800e08021c10008e0808208042cb000f24800e0829f5d0002008054029cf8004608de1c006c08001332475fc8002080dfb5000310805808002690146408018047490001207497c0042080179f01fde880062af75c001a08006b9005bb8801e34da640426080694900022082e21a4dac0012272df800b808de173000018814a0960e4007a080008b08000c5db9441002252059c002008243a3000a3c8018080af27004e7c80280800b2901284c8006,
  0x91d80002255bc6c0042080064900463880560826eab0002fc802808002c50454bc8036032f70003e65406400f01fac0c007008003df01599c81468a3b4801367cc8e4006e9a1d40002a1cadf400340255cc00127463a00012080271704c59c802a0800071080013352d029001208043b500669c801825872c002a08000250800029165541409e0800ed50bba8c806a06219000b6080280700907481fe053ea801a2d5c7d4002c080cb05000b8c801c0800c830022ec8050bd2c84004806b44c003a28cad00194080f5db0002c880640805e49001e6080c2080438d04b19481780803ba7000594809e079ff000d011a7b0008a0219cc004211a3d8000869ced80160080065b010fc880260800607010e1c80100800d0f03c57c80860806871000250801008324a7000150801801aca0002608032b700e164801208002592d0fd0804601cbfc0092,
  0x804bf1008650810208033a3002b4c80ca0271080060263928002608002ef0086e48078080298f003d94818a080009708001a305e879002a032454001a1c2e600036080cde7000b8c803a08026d500e700829601c68400b80801091004b5483980d6a14003405b55400321356c80040080094d0298c8801a04ca540048080016f08005f301cb4500700800cb300e2bc8042792840004a01d89c01188156c40006080baa3000e10803c0822df900061880140208f00028080001d08000591a4001000c45493800840800a21003ae0805a080157f30c024806c78e4cc004e080008b08002dd01a749003008011e71108988032a5a7a400608f8904007c454c2c00064526700054592fc8006e08004c1017824800a2c0e08003c01eae000c80800c0b00a49080340800d8b008688806c01df700032033794005a080229d001138840208069010097b4813eb551b8009c,
  0x78076c000a08005b3099cf080de01b39c001a08262610003a08004080976f00b328801e16dc04001208007ed0027d880841e7b90001278c0e400200800edb10f244801608005c94375e0805a0215f4026cbd0ecc0268c981b40390080138100276c800c080188513ae2c8096b1cde0001a080a3a9000b2c802a0800853004078802a40d87c0042080366100a640805a02600c0046080020b00b400803002be6000785605b000f608475c01346a276c005a08097c30089d8807e05872c001608045110106808020cab64000280802b330105f080ba01ca7c003204a01800dc081141f00192080a40800e59036a18800a055734014c01ff4c007c23d6e4012e080a0fd003ef8807c080008308001752ad261018c08004fd63490881b601a8a4006608026530af23080020d2eb4006c245824003608001df080037700bd59003a96b9940002,
  0x76e358008a0dff7c0016813a68004e08002770112a4805a080037141cce88014102da0006a14c334003282b358002a069604009623417800120808c5300874c8070044cdc021e053b4807240865ef30001e0802a1aea94000609c600002a5d260400140583cc000c0800dc700aeac804601e060002a086e141000054805a1956d800680d07980004132f0000200803ba5029ec0809a08033f1003024805a0ac7b800060991d40006c9c84000120821b5700024c8020080016f02fe048072a469f80018089b7190000588034080015d1fffe08032080043f00463c801c0872a3900006c80200391ac003c3d43d4003c17d4dc00fc043394009c0bbe940262a59720013a7e213400fc0ad6540100034fbc021e488108002419bfd000060284b40060,
  0x8009070048e4806c1a81f4000c0801ca300146480200808281002e2480660807c490075508030080ac370008308048080009d053120808a01fc6c0222080060d01610882e89decb8005a08000e5080010705adcd02dc0853d550001c480420809f6d0002f880820396fc00a2734940003048c4200030080006d08001f32d8a0100480805fe3005af0800cc64f98005c2c09600022081cc2500045c803608009ef0c7950800c10e6d800c8494b78000a0867d710000e4801201ebd000ba02f0ac012e08000c508001df0215c1006c1c05f8006a0746640032033710014e09ed88300000c8018081f579000b1c802a0d9bf0005008030bf000670804208000594380dc85320f8ef802c001adf800b220e104006e03e57800460800dcd2058cc80066e1330000c02794800180811b6f004278804a0804b6500190c802a0800ed55fb400803a08002f9025b3c80020373e80018,
  0xc43080024080002908001617e9001002c080028300c938805408016d9143b00800c46de5800120800af3108c34802a080013d0194b0801208098a70036dc801e9b35900084081bfa90002a881b608001df00ce1480480800065bb059480400800061253fec8044038c5400461f0848003007465801860aa1cc000cb89a1c003e08018d7000f68800a08001fd1745c480388f7e24008412b05c003c3bd51400160827fcd000858801a081a11f000154826a180000d21a54080160802051006f54824c095977f00000c819e0853e870000c0807aa439fc001806f604005a0800abd003b78805208013eb004ca4803c08d891100003c8108080003d171bac800e7fc82000341eeda800a808000893f6078808c02dbf000461da92400a40821d33000274803a0815d9d000ca8805a0b6274002c037a5c0040039474009808005b30109b480040829807000234800e081808b001168808e,
  0x80332f018e948050ae418c000632d50800102b8978005a082f04b0006cc80300800083080079f01d30500563e8a4800d8080017f08002230217790108080c09b00a4788042a7e2ac00a81321dc0066080033b0587c880b8039d38001e0802c870006e48006080b27b009ba0805a03a2b4005a080b15b0034f8801808014bd15de788338283798028c0800a13001e0080120803335019aac806801cd140066080015107f540804e08001a503c61c80100801139457ddc803808031450004e480c60800c8906bac880100603a800061379ac00141757cc0040317b74001e080066503fdc8800c08007bbb3be60802a080059f004314801208005ad054768804a0800d7904010c813c080023900b2d480d205c7d800c80967ae9000028800c201950002808052270005408066080058f00c6b4823a0800053039c0080ce19c364003a08001752ac9f08036266bd4004808041f90004d48270080103d00e3f481e6,
  0x986adf000028855e0a5224001801e944002e03c27000504b48b0004617e77c003c081b4fd00075c803c07f80c001804137c000c080454903a944800c08013692ba694802408008a50023f480840807f3100eb8c8032032c80001c080043f12e178801e08004d510dbec80481ebe14001e3366c000b408001b7009a388068bc95b8002e080013324d434802008003fb079274802a080023915cdd88006db1154002808090370052bc8030080a0c90008648078251de4007e2861100152080236b0043ac818408004450776dc800c080013702cd9c80422afa98005608dfcfd00003480be08005bf004800810e0228840102080bedb0064e080f80dcc30025c027d3801f418af90001201c9f4000a46849800080800b516151488018081e3350006c8802202397c0042088feb500003080740800757080078b0037290090208a6800100e74c80012,
  0x8000b508003f501a659001e01e744001e025350004a716fb40004080519701c4ac801808001f303cf0c8032080007106b3e08012084f440022080587b000c18800608de47300003c80180801fff00383480b008968470000dc803008020a102639c800c080e61100042480340804b7702147480123aab38001201e2ac00900bdc0c005c2ff0fc0154080c70d0018fc825808023ad006f3c80900828ced000264846e080efc50030a881ec080035f1ca910800808003ad2fc960803c0801eef0049a8802429452000542e54e80030123a18000a06a20c00621b28c0000a347304001e0800581062eb0803c2fee180002080095900206c8072080007f02b0d080221623cc002006895c0016089f1a9000060803e08017630284e48198ad20fc00300800089061d148004080085100a50c8006089940003e08025b1006ed480a20b3900002208003cb3a2ffc8086080e3c5000430815c,
  0x80024b554f388058052428001a080401b001a24803a08066eb010aa080080fcc1000ac081337300391880122803d4000808050b70088c4800608001af00e8788028080006b0a5648801a086a20b00008c801e7d1c9800a8131bd80124080008328a820806e0809af3006e3c80940801ab90594e4803e01eaa002460800b4700173c824c08021b50030348258049994010c0801445376efc803e1d562800220800af31f33ec8042992af000263270d4002a4db6100012094e1cf00001c808808024df00186c800e680180001008006530025e0804e01a4cc00240800b2306626480140c90d1b000004801657b5980054080004f9ec5808012081f63300009c80a2043098028a080ed6b002494800a14fc1000060f1c5c003c0800949011454801223dc480020115f580034294ae0001a3dbac4039008001c901976c83f0080215b0006ac80043ca134004e,
  0x803577004c5c8006080f1150005b8805a08061ff0102b4802a739b0000300801537001b60808c06dc2800100800c610043c88576aa036400b6637210001002f0d0000e080189d001eec806a2b2000002001bdc0003c0804b25005588801e0b664400241a611c00420801091009ac0834873ce100018083594700008080160802cef010a7c80bc06f64c002a08065c5000b68805e080051102898c8012071da8001e07049400300534e400200dd7a4003c105a84000a0800059080006b3a62c100123296dc00ae026c4001200801c3315a9808098b5ecb0004008003130c54f082c00555700064793788006c0800a8501d3d08030080011bb0b830805c0801813037028843c0802903008fa080f801c85000120819f0300053c8034080184309e4cc8002222ca0000a0800dab001bcc801208ca4830000188012080017508001e70302dd00680801db300592c807e,
  0x5eec3c01da082a497000288810a081885f00085c826e08002a1010128800c08020ef0ec7f08044081d3b90004e88060611de8000408001b10cc960800c080018d080070900a7e900441801c0002437ac98009a8c87c4002608003776f0ba880760801b4701659c805021d72c016c0ac37400b6081257d00074880a60800b51008ebc802c082987500092c80720804f6300056080ea02921c00de08026f5000ad08022084b94000c056bbc001808005a700ca14806e1fc46800ba08c8dc700008c80fc80515c0046080004f14f430804248cffc003c080033d09156c80d82738ac00120826a79000060800608001990f9a8c8020219cc400a205b690016e021e0c00468df8b8003c08003c700ea908042080060d009c9c80560800455005b40816c07b5b800b0080131902082881205a4fa8002829e248000c047d600018080a3e10008d0803c0fce580012,
  0x80be6f00228c859c29e354006011308c0004b3c4e40038a1c71400120800cfb0e3fc88048092503b00002880126a76cc000c08022db001784800a2a37080050092d375000028800408010c9021960801ecfec4c006e031028001c4140900008036380009408046d3048e8880c201febc00a0476eec001208254c90000f08050080095f03a4308174080004f08000bf10f809000a080b8f700498c813208000b535a330800c4d7d08003c080af6d006ae0803c02ff580080080078d5bdbe8822252636c0286080002b63247880025c28d4009406a91400082ffa4c01ba08000ad08001e7092569003e0fa2f40060080d2fb005444800402384400d22c7a80000c0803b2d0009788086249bfc0022080032b0070688026db9a34008e45aef000266b02c4016cc20f94001a3c58e8001e1226a400282d77c400f0,
  0x805beb014264806c0800251060dfc8024080037143195c811217b698004e08000c50d3914802c08013071252fc800a1449f00012080006b0800469025435003e0801ec714a670802808118a3000600802cc7f1080006081fc0300031c80be033de001080804bb502967080b00801e0b00e1b080ba30f7dc00820800b6f17f868806c089b0ab000060801808004cd016410856c080011b119d88816008e36800d263cfe400200803acd00113c809608012bf0e24388012c4789c001608000e5080071f014629003c13b6c00026026cec002e08090b9001668801e479ebc005c14477c008a1b17300064080025f056e9880381512280018080049301fcd880041e132000d4080385301c858803a0a653b100000c801471289400700800bcb0764c480060800f6700681080a808ad20004a3699f400420a2a4670000088028091ba8001e08000e50345fc80480800059040fec825808014990c2d6c8120,
  0x802be7003174802ad619b8001a3de72400101113b4006e66a04800460be05c006815e83c005408016c300169c808e08070c70002288006080052701d664805a08066b50007088044080051507c78080de0807655001a54808a333ad0002e0804f2d010434801ecc451800d20801a3f0091bc818c080082303d464804408033d3000cd485e221c7700022b633c400560251e0000a08249e9000a5c800808395ff00070c80300800e4b006f7c801809c934003633ce0000041186c8001ab3f75c001e0809d0100bfd880045215800006854afc00060800445036708801a01a7d4003a06ccc0008c2785b800e2080027700609c80723ff900005403f4c8008c08000471b40c084ba080047f00aecc84701d6fd4000a08019cf00652880020800de500229c80122380100028080020ba22520803808037df004750802e08002ab010fa4802c,
  0x1bda0005a025d3c004e5987300010081ffe10004508092048184001609e5e0004e080346900189c81e0080008b0371f4806807f35400be08002810118f8812c0ab4e0004a022f04005208003ad003d68803208040f90188e4800c11bc04004c080004f08000a7031dc500d404045c008417d40c003aabd29002ba08006f74ada3c8064097a26500000c8168078d1400c0966dec005c1c9ab4001208030b903293880307267b800400796c80008080d9ff000a28801c0215a000140800c5f0028b88010084eab50002e880140807669000fd081aa22360c02320800a93004ff8801408192830000d0800a05367c000208957800420d474c003a01ce0000020b8d44004e080092f0020e0801e0800c0b0dfd5c802a0801d3f00a2d080ca28c9d40350080005308002930ac9cd001202cff80066080e629002a94806623cea0003a,
  0x80002b72390081d47456680426080136901206c800e08001df4c9e7082c8b306a0000e95c494001c060ec4005608009fd0023e0800a1d6c040056082f9530002e08012c03dc40066080215b000710804e08005ad03c8bc8006080049d01c8c880060a1ef4003a08394670000a8802a080085f0110ac80185ed19c005c0800d55045fc480180b869c005e080045d01ce6080020802735005e2480820804d8d01ccc88020d40438004c0800a7b018180808c0802c3901ac38803c080dd35003770801604491c003215bc600112037af4007e08017ff0f30c081162b7da4018008059d1000c2c8468217924000408917a5000054800e0801d870009a0802a08003c70fc364801814461c027c021584003408003710c18b4801208002931c59a8808a281ab4001808020e300084c8042047df0002408013273bc5c8800e01c83400460806f1f00a020800602bb84001a,
  0x22c440140280a9c00e89ac11c02665765b0006a1c6d1c013e0817803000fc081c2080013302aeac802c0800ac110cb94801e080214900e04880064e6734004c08041e70008f480080800eb7043acc80580891be30000b480541a2be400ce080027701f18080461345d4000e080064d080067900234901020e0ddc003a93f8a0000e1b060400e4080a7fb003fdc8096021bf000a2080279b000bb480960450a0003a08134d7002e1483000802ed30021fc80a408003f1ae7c4c801c5fc6f4002606d420019807a3b000705354d00014080035f016418809608230f90000dc803c081d47100015480049cef4c0026080ca9d0077308042083952f0000d48060080025110c43c800a08000e308000fb0506e900500801229005998805e484c74001804a004002608034bb0026c0802810000a301923080080cd2a00028080036da3d550806608ce7400301a34cc0132,
  0x801c81000b98801c08000532cdc60800c109a58012801a43800608dec48014e08197e1000234806608004cf0f0c3080c207594c00300856e630002548042852db8000a01dbbc005a0801525240a2081c2080dd530020c480f05c14a4019e08000c7080064d019441035c257ac800240800335a0a6c08006080006b05aa1c802e08003a9007788803208039e501fc34803499c4d400060e4f00003208002dd0800713005bfd003408002e7089d3c802601e388007c080027701d430803208b2a3f000034809c081ab4f00182c80d608017a50051d881e20810f07000c8c8012ca17400066bec8bc007c15c5c4009c2efe54005408caebb0000848002080546100084880220804b590357548038c22784000c08006df055a84800a1d92f8005c081152d00038080d80800ec300dbb0800a0800679004614806e0800a9f0deda0802808000ef016530804e084e0d3000084805007109c009c085e08700029c80b8,
  0x2cfc8004661ab2c005c08000fb08005e7027ed5000c0801b250013e480be332ee0001e2f9214009e0222680018146c1800ae04eb4400ae0800e270019c0820808015bb059e5080080854f190000a08004221fb8003c11226002100800bdd018a80815e0824c5900110c82ec08004fdc68e14800c08006f11f2e4c8138080037703cf248024041e7400120800329053658800209458eb000014804008007450132b4801402783c0010080010708004a3024f55003e0855a15000350807e04a0bc0024057b44007c08003fb0c8c3480680ff0d400780800061080033d076e2d00160807d750008b8803c080010f0333308038cf986000a802531000a2080be9f0011bc82100801537107d4481f008181a9000cfc827e09eff000243d82480084487c4000120b1acc0034080321708bd9480840823ffb00071480069b16600018764610001a24cfc40006119410006c,
  0x1c43280044362fb0008408003f50635d881600868ca70001088026082420900067c8282898b88007013c4580014482d700018080370101a620802e7b67bc013a0802195005e908048047a4000043a9608001e09f75c013e0f018000f60806bbd000aec8248050ecc006081755c0022080041b64d400805a0315e400781ebba400024285a80046daa54c01b20803f59002d6880e8080605f0135d880a208001250a51bc801e1b89e8001e08dc88f000024812208001070ede08803a160cec01040805047003e6c8066080657d007e70800c08006f705df2880221e123c001a432bc0001004a6a00014889d480154066f3001b80845fef00032081720811a1d0003fc809e0801ddb03394081360804dcf0002dc8230080fcfb001514813008049d300b4cc8006080a033000d08807e080062b032de48014281744002e08009490dda188008,
  0x32eb8002a042644010201cbe000100bd0c000da080189d009afc809c0800167080050b014055002a06c20000f00801ba70141e081f6035fdc00ce091108009c9a666001c0c3fba0007e080058f1442ac80c201fba002b00800f951626008014022b2800a008000d30b119880541878f0004a08008f50876c4803408006bb7dfc94802a080191b00b2e08020080082301b220800a080128f00260480800212cc0006080616f0028c080a0080001d08c40080060800d1f0696848038080036d03e86480a8045cbc01fe02327803400803ec3004a88803c080046308008dd003fc10026028b1400100805e45003c24806e08002b3038fc880100801d9909e598801e080bafd00a80c802a05fcb800080800a750174f880760801d2100a7f4802008047a5004d4480780446ec00f4081a0ad0000e4817c069724002204d568005c080665b0170c080520802ecd00b3dc800808005fb1b2f74800a,
  0x80325d02d838801008005f30d072880c20800e27002b6c816c08000ef00fa5c84a608028670005b080fc53eeb8006c08f62000220800e09260604801228cff8004a177f5c003c080049338977c803607d9c000a602a27c003801a2ac00b245fea0007408205ff000e48805a03097400be0317880042196734002a0836c91000330803c08b34c100001880b00a28367000008801601db14001e080082101347080483976e0004e0841b7900003c80a80800de502c45480020354d00028080017b127e60800227fc1c012a66334801b653e2e400fc0803f370008ac809608007f702131881b008001cd08004d5009e29003e0804c8d0110ec800a0829af500013880081d885800240800c6d02455080180800fb303fc4080ac080335f001098800e080b68700029c805e08dff00002250ed400180421f40016081f9db0000f0804408003130600388042080008b3241048036,
  0x9b2bc0026081a8a5001c28807e08137a1001ce4830608018ad007ba0817e08000650b4a1480de080172304f4588102cf941400f808130450000f4820e08000c111ae2880c60801aab00141c807408068d1007eec800c059ccc003a840d98000e56191c003408043af0019bc803803479c001c3444840024080045d006114801ea71fa8005610fe64001828924c005a175a18007c08000a3049fe082c6080079d00218c801603d9c803ec07d350002e0802ccb02d474802a080a91b000ba0804298106c0014be46a4002a01df6000dc0241f800200824a4b000128801208018a705cc2480b2414720004208049df000864801808018131767b4802a021a98000c01ac4000120f9aec00480800aed3540b480329f24e8002ab027e4000a1b93c000420512ac006604e3f00020080ebb7000c10800a6d4ff40032,
  0x3d7010001811a66000d208020ab05f90480de080050304d94080c808001eb037a50805218693c0014080b11100020c804208165b90010a080060802d0702d1348060b5e9ec0084080254b05d65c804e0514f0000a21f26400440823585000e3c80220822c5b0006f08014023c480030903878002801b4680020082f7130001a882aa34251c02f40800269035d548012085012b0000d880360802287000c3c8002056bb8001808000c7353788800cd1966000281c3770006c081b5e10004f8801408009f51d2c308066067a84001e1be42800760905f400d211068802a808058c1002308801e05c05400280a557c0056154f9000a6515d9c0036080570700ffd8801a0801b3106eb54801c0696e4003802c69c0072085e28003608069b501150c804c080006704005c8014b3e9f4000604f6c0003a040f14006c,
  0x801da7000ca8800208803c00060dee3800280817e4f0001c880a20803b2d00425480f201e2e000b208006cd00f3fc808a080083f08131880180800a8b18bbc8804e0801537008b748018083b88b0002c4802c0ac0ac002e081b6a3000108818c5bc3e00134080181d0820b8802a12d8ec000c0ca514000c080cf9d0002ec809c449c9c05e006348c00560805eaf0045b0801295a0440010b87b8c00547f46ac005008000a308006070203ed00100804c9300948c8018021d74005a080009d080017b038941000e0808aa3006f14802a0a36ac10000108018080062fb6bfa0802a080229d015fa480fc0803653004c3c804cbe9a6400060801a871eb850801e08004a913f53c8012084dbc300003080480801e130b82c0800e7a8ea40042080a7bf004a2080e2080072703339c80540f500401ca01d7a00028081237f00201081a60816d35000d3c82861ef6180020032128002a08003fd080040900f365000a,
  0x5851a400a40884b330000bc806a081832f0000a8826019b878003c0883c000105689e0000c0421f8002c1417900058080219700a380800c08930ef0000a880e408001335191208030080002f080003b069b4101ee0801c8d008d3482ec080ae05001e9c8012040e48008c080279b0651d0807807daa000ae08000f10608fc800408004cf007524800c080940100245480140800eef08c53c804e7c5da0004808023510066d0824c08d99ff00003880b408ea941000010809a0821a0f00081c80c6035bb0002016d210001c07bc78001e08967af00003c808a08008210bc8f880420815a1f00044480680802eb7002ce4807c08005e70056ac81165eb7300160084b775000270803205bfc401f2080775d00075881020802a6d00370c811e0800e090bf44882c609a9b0f00001c800a08019ab09f8e88042297ad400325245400090455da00018044e10008e10836c006c020cdc002a,
  0x493e0000204bb9c000c02ec5400dc022adc04b8108d0c00060a6ceb7000010800a08003a954a53c801456230c0046080163d000a988092388d14000a0281d000540bdc78000209af24000c87b27c006608002c5216b80813e1b18ac00b2437e20003e0801733004304805803b1b40036083d18001408002cf005660801008001b70c42c0800e080819b000d4c80940800a1f002ed4802008796010000bc83a608051cb016ef0801a0800f5b01e554800a0800281015b2880600800641019ed8802a0803277016fa480920805b4b00151081aa0815fa30002ec829a0c5198000a080015d2a9c84800c0801ec50030b4806e08000e908001fd021d6100100803c97000840803c0800a6f0040c880a208034630167c4802a868dd000300822fe50000f0805c8e7758001e0805ca702746c80060802da900743080460810903004dac800c8dac5c00367701c000120390240084,
  0x29d1b004402bb7100012ae635c02ce0800e876f3390801802cb20008c0802add006c288024080ab05002b008022080116f0b7d748008174bfc00826a5f180068080068308006f10038d9005e0800fef044a9c80320cdd1800220803aa90179f4802a0800e27001920801265e284004208003f100cb88801e0802a4f007644803808029ed09070c8018080c457006104803454a6140030d768d4001e0827c0d000198803810fa4800f409e64000d4d5eb48029e0805bb1013f74815e08009250037a0808e125e740030083da2100003c805a080035ba3593080180809e87000cc0808a0812aff0035c480ec0806409000e1480e2272730022208003e5004efc805c08033790006c4801e0bee680058080094f16a3288002039c7c001208000c1b3d580806431b438000208009ad00277c8096439cb8002a0806e3b0003f4800610b878000a08002410f6144800c08002231e7bb4804e,
  0x333b0005e0803703000c2481ca686540013e08030a906638c807054573c04ec05ee6c000c08267d10000cc802c080048b017564805e038e200048bc3190000e0417ac002208162170024308050080325900f83080880681c0002c080b21300abf88042ac4e9c000a2302b000180871bed00006080246078a800a4aefc700016080585d00498c800e06b6d80048b4f938009408052610003f080a40815805001e58801e0800397016ab481380803b03005eac807c97a0dc024e080f0a90002388174080052f0047e0807602607c01440800685308b748120080025f016b8481ec089671b0000548020d2982c0018080bd9b005b1c802a0800d87002990801e45559c00160804adb00058880121cb11400e408322c007a0ae3f80028080ec290018d8800208001b7031ec4804808b5fff00003480640800c6d015864810208016db000a98802608008ad00eac4805e,
  0x80058f0035d08048456540003812e3f000704f5750001e08043370014348006080090502b4b880aa09265400360632c800c408001b70455a08032c4481c007c41970c001e0429d800b408000e308001c9011fa100ec08000970278688054080018d0ea020802a57d3040018080259d00136c8244094680f00000c8038321d34051408000b5138e34801a080b04b0011f8806408075d100834080140ce06800040801d890a47f0804e08001a330c3e4801e0ce358002608059210006f4800a0805777002148806201e0f4001008001c906cd5c80740800b03050dac800a0ccdf8005a08006ad00b4b480309c699c001a0803cdd013990809408086d701555880440800859003200806408000530721c8807a08133330000c48012573320008a08010f1000f1c802808004d500d104801a08007cd0985e8801035ffe80084080003d11d660802078cc2000cc15a3e800c4080006d16fe008038,
  0x8019cf000c248038cc6b74002208002dd080040f00cfc100300cf4e0023408024a100b23882c401c05002c46bc628000808ab053000058801e0216f40006a9d390000608004e10931fc800c080151f081b5c80100819b2f000234801a544748000a0aa01a500000c80c2083b0c500010080a2080090506145480040a8f24001a73988000a808010c11693d0804c23da68004a0801633010e1c80a2081d93f000140803a0801025017ea4800c0299640086dc392801cc100004934d9708012080013936a05c803c3bedc40044080014b23887c80180bf39a100000484dea7aa8001f80803d210009f080060807af5012b4c8008080118d0077a48024081dee70010fc8058080026b58df948038101cbc0072058e28000c0e1ef00078081a1010007608024080227f0282f8803a080109d01d97c8072080609d001980801a080017f23db84807008532c011c0cc2ac10000048076080c29f008658803c,
  0x801f7b0a3074810208077a70002b880f0080243d000b2884d00800bb935259883582be19800c60809bb70006fc80244f60a400060a8a9800540800b230162c0801a3e317c004807d7ec004606e6d0008c4fd39800160818bad000dec803208017cb0018288018844f58000c080002f0d6600801e1fd81c006c080023308007d300943d002a183b48004e22f66c004c0b5efc0072080228713f98080723e198401f40890c47000034808a1f3f60028c05176800562e40fc00180ccd4c005208011812a106880060806c1900030c8054299ea4005a08862000440801709001b98814a3c459401926d33600234085d3800160806b0500a794802a0fc018001a03065c00220800449654900806204b44c0012080be270005188034100004f0800089031dd100660bbe6c000c1c4e5c0038b856dc000a408918002a,
  0x8a4f09000034804e083e95d00020880220803eb90003cc80ce08012b5004da88018031bf800044ddba0008402a648000e02297c00220802ccb001c68805c08008db132e0080dc08006cd0070f8804a08169e700031c80183e735c00f64e49e800220801a2f00eba4801e0ec32800d405b4f00016080655f014fac8074080189b00290c81aa08006d9080085d002a2906364244b400ae202cc0000a796e0c002a0800053185f8880140e3d50003a0864751000054800219a488001c08002a5006c00803c050e6800060809841003a748024056d240036093ed190000188042082c20d0001a480620800cb50050808034326a18002008002090a5248807e10bd34004608001eb00db30800e0806c6501a3e480c408079d5003234800208000ad084aa8800a0803c530017ac80320801f97000730800a45e73c003608000fb3a6e90801a0e35e400220801bd9000e28800e09be6c0010,
  0x8001190800347033451004a284864001c0838f6f00018c805007705400480c7f6400780c1a439000004800a135630018202dc44054408031390622a4800c0803215001284803c08357590000b4801208021dd029850800e0402c4001c0b3cf4000208007735edc68808408314a50002b080f0028a30000a04e33c00240d4e2c00502d1504005208019991d6c1080980815d2b000f2081201655e000ac080153d000b2880440800751005d80801e08deb8d00001c801c0800e7506af2c801e6216f000020c6ec850000048030089224003c080004f077efc801c01f8fc004a0800977001b3881d80f21d800d8080008b08000dfa9f7b9036e251af40004080017f063294800806c1c4003608044a50004b88004488ee00042081e83f0000848276090020d0000308012080107b00216c801a8f35d8004808001f70c4478803c0800e9b040010803404d47800420800029056b8c8068,
  0x222a5c04e607dac001e084d200003e08158ad00035c80542cdc1c00182e168c000c0801837058a5c8046082d16f00016880180800b6f00d158800e08000e3092f3c80340800e6b081114806808029e3001094801808001192bd524802a0802d89017200804008458e30004808038080913300145080182f8d6000120800fd30225ac8166,
]

theorem S0 : RSFrame.seg 52999801000000 52999801997770 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010014500104400514100014504114004114410010110114514510104404400510514014514000504414104504504515515115554415555504115555511145515145555555155514554545555555555555555555555555544555555555555555555455555555555545555555555555555555555555555555555155551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999800991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52999801000000 52999802000000 52999801997770 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010014500104400514100014504114004114410010110114514510104404400510514014514000504414104504504515515115554415555504115555511145515145555555155514554545555555555555555555555555544555555555555555555455555555555545555555555555555555555555555555555155551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999801 * 1000000 ≤ n → n < 52999802 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999801000000 52999800991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999801 <= b) (hhi : b < 52999802) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999801 52999802 RSData.cov b hb hlo hhi
