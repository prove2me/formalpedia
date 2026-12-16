-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999684
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:47.535783+00:00
-- url     : https://prove2.me/submissions/22474d3e-d49a-4a6a-82c6-787363512e7a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999684. Every even n in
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
  0x557810026213c29c02fc0813ab70034fc800ab2e42000a2080059319c3ec80265f32d000160808dcb0014ac801e023fe800080801727007a1880a208024f50021f480460800b030020e880060800095019e9c805c019fe4006408209b70002648020081314d0001c4802408000bf01d77c80460804c1b040a8880140802e03006b8080d208001a543871c80401dbefc00fe08008bf00562080041791d800140814ca7000710819808000ef7a12008450080059902aaa081a8080240501f0b08020baa450004803ed400012080028100fa6480361087f0001e027bec0028cd2bf40006080fb1b0001688014049ed00028080236b001fe0802a08003b3a5c57c8024091a3400185b0efc000206aa50001c08092ad001278804e080082700972c803e100003555b2808024171bf8004634c38c00ae0687300012080038f6bf2ec803e02b2100046080a459000bdc9616,
  0x8000e5672280800402f0880008044a58000a08012234085c4807e0dcab800660522240084080025f8732ac8030080042700443480141682bc004017f01c006e080035907b860814808062dd001290841c1e960802ac14338001240800dfd52e3d880680836d4f000098802e0808fe10007bc8008080312700162480160293100002bfd50c00460801633176640801a0aa054002e02a2d0001808000ad10d280803e08264d70001f4804e0345380024658220000a09a7ac00626415a800ac7024b0007e12fffc00120806f5300435080241178e8003608955c008c3a9384002e0801bd10065288008080327b028198806401dcd0006208005110c493c80128dea98000a0800d8d00f594802475a5fc00540e8f14001e080050b015648806648e3c4002c86bc340054877bc4000a080353b000888826c,
  0x49d974002a08b4980040080141b009f1880060801a7d0040748008080028d05509c801608000950285008062023fd4002e0800b2d03c06080120812785002604804409d001b000014801e864908005e0804021007c2c801e083703d00060080320800b51044e7c814408086f50012ec80f002455c01261c8e08017e080040703f81c81b624d6800062080002f08000bf06a695005418ccdc002204c0500020080052900c170805e08071c9001e54806e036518001c08000bf4ad54080ba048ce40024375d8c00680806a75000a7c801e08022db01d07881921040b401e0080017b01b10c80ea02f7400004434f88000c0800d7902382080020c3b740028080227305afcc803039399c0018058e9c003c08069df004194822a096f87f00001080b408009f506f72883480adff80036080804b00efa4802e08012d1020f70801812d380000c6989e8001e080100f02841c8056,
  0x3399ac00600802ba300c544804e0a421ef0000108052278364001823d90c004e24d6200030100000d080003d4e7c8100360fb1cc003208417110000d081660802f4d0006fc804e1c5f48003e3d7a8c051008025f70010dc80d80800493055b64803604bb5000e213f74c001e0806fd70035d0801e9e87dc009e0801df9000a888028080091d0047e88024063780002c4cf0e800101dea880018085a7f100004880480802da105ca78807e08021350749648020089a62100004c8034080241700c09c803802ab0c001208155fb000490805e0807a050002f480600801d4b05e134800c821d2400c80800d811c636c80a008009c70d40948066083130100006085ba080045500f69481860879b97000020800a0800aa9010d64805ab92f68005c0800329042fe0801e0801cf3000f8c801e16eec80040376cf80056422944001c0585e400fc081e5b3000b7c808c04a114006c,
  0x8031a90162088018080d8bf0001a88034caf8f0003e08002dd1f33f480966b303800340800611579d80805a080651100a94480c608030910149408060080095f004c8080cc080005908000ada67a79000614e50c05dc66179402fc027584008a080351d07d528800a02a77400180822aed00018c80260a7dcbd000008800c080052f007ff080040a4c28007a08007cd01c4e4800a0800607017520804a2ee11c0006080d0a3000140801c01f78800320a2604001e2a3bf8005a3479140028080122b22e414805c6cae94003c080141b0033f48028080097701b42c804808006a10073d48102032cd0000cd041a8008008001a308002dd0087c902ac080051500782083780800853006b90804c36f4c80018655938005c0811117004b7080d008003cb04b7508084080410b0024a88024156300005c0e2508002403400000d20800dc9003454802e0802eeb020a0080a82518500002,
  0x83326f000088805408030fd04e0e080de0652fc002a20605000d2086edbf00014c80665b5ca004e639ed6402d62d942800040800dab707160800c08027af058cc88036345a140006080018d00e970802a0800eb13ad6ac8032080d397000fb8803c092491b00002080641359a80038080116f0051c88022082a791000414802408069f7000264800608e4e1d000030801808017b92ae16080e008008050044e08006043b74002e0800985009dc88026080008b0d4da480be01fcb0002008088850010d0805e080009705741480241f03a40026080038fcad660800abc16540030080049d0a5744801e080194900f2d08014063a8800be0c9e6400ea0800287075498803830216801180a1a180626080bc5d00a5948036080076d131de080040800209080023b01171900140800a85224d70805a06049c00a207908800f68ab45c000a080819b005898800c08006d3011220803232320c002a,
  0x85860020018b9e0002402c6780016030bac00120800455005c5880140800e75014aa08034027a0800308efff80110080099b0017788046080ae6b004374803eb02690002e1c71cc00440869e5f0001ac803408008e100b61c8018080103f017d6c80120801bef0d437080660d281c001e979ab8005408003970313e080e601eb240048160274007c3a1db400240801e7102cf4c80080802353000754805a0800b151b7ac080280800355007bf08060080017b00ce7080ce08005e730ebac809a080011b08001b103ea61036c08005f30315d883cc0800061044b50806001b8700038080215b002fc080046b8a5800380817437000658800608003d11f034c803c4d16c4000408013df00140480182151b4002a0806d2b002b988002080782b00028c80100f07ec0006099f87d00001880440ff68000280be1d0000c074088001404fa90003c1e7ee80078,
  0xb9e8f0024874a28001aa08083690014fc802ebfa27000028a624400c408031390021e4806802366c000c41335c001c080389903dfd480c003c78c0012957d80001a08016191bdea4805208001a504945880480800e7100f4c8812c08037f700aec080ec0812b81003a188048080130700516880760885d83000024800e05215000100be650002a080b26d002c4c803e08024410089e0800a080016109a2fc80800a82b4003a08018770334388054080cb170049b08302080574d0047e482bc080507100216c804e2a1ae800f03d1aa8006e08148c30002bc801e08b411b0000a0806613223c004608001eb1da528815e027a3c0006080060d008900801008007c912486080140800a3d0047a8803608519670000748018080005908000d32057cd0076083ddb70000f080620847d6100004c817805379c00541d792400020809d3d000190804043d850002617f83c013817c35403fa,
  0x26c2000841b15c8002e080016101ea8c802c6c18d4001e0514d8003037a878002e047d6c002a44059800442fb550003662105c005a08008bf005db0800a08002c54762bc8030087029d0000b480b65c717000b208000357a90f480c09675b40006083e9e300012083980809ba7002090809a080079d0ca02c80061fcd100032080224f000b5c80720802a6d0008f8800a4b516c005a0bfb20015c180000d08000611f7e090366037d34000e0370c000cc0235a80004080002f080004f04eea1001e080183b02274c802608017ff191b58804087b4d80006038cac004408024290013348016020508002c0800ae7530f80804e2863fc000a08587a7000030805c0800647010918803a08057ef003f6c80da0800047080008305e33100c07a077000f608018fd1ad7fc801e080ce8f002b7880540801ec70552a080160801ea100b814800e080045507305880848e3cd00220,
  0x80015d4e426c803c080ec0b001bcc800806a394001c080021d1d4e94800c080015b1eb90480600800ce337f61480021528b800161d76cc00240801d6309030c802a08037d50089d08018080013d0308a0809208292970000dc80048a705c0054081b257000084800608be00003808009f70dfd9081fe08003971e184c81f6080058fc5b578801a0800065080017f02df1d001e084df39000088807c4c7940006e08a51f100002c821a0808e51009510801e08004d5198da4806e0808e25005de880b8029da8027c0e5830004a080035b01e074801e082da09000220802408007bb0057f88022080059f2c20d48006b8d508002613bb3c003c083aa8f00011c803c053104011e080e02d0026d080300440d00024c5b30805a601ac7c00241550f4002634356800480803f790079b880901943d8000608019ed06f25c8036c40820001808004a3aa79d080a2046834001e35e5d00048,
  0x58583c002a3466d8002808002bd029ec880148c339000be080258d067c8c80120801c2b000ed0803c76198800c20b76940256081aa4d001d8881c4027ac001aa0990dc0196083ad030000c0801408009a901d558803a038484003e0a31c71000008804c440bb0011a08004632a02dc81aa08006f700a54880aa573cec002802cdfc0072080118333c180802401d23800180816711001368803208016ed001264803a0800a7529e410800e11b4fc001e08003f5006938801208025930375ec8150080084101e2a481da08001f708003a1025a6144b0080279d0068008012465bcc00340800305022e6c80020802ec1005710810c435b28001a8737fc00e20800f5900b0a0804208003a10366b480320800115287378800a01f554006e08003df8eb4588028c8c5f8002a347c1c0006085a7ff000048803e083da7500015480040805f4700063c800608020ab00124880200801ad703281880ca,
  0x33ae94003a080185500142880027c34e40046080221b003c18807e082dee900075c800e080a6c1003290802e065a9c000e09d41f30000088016080050bb0fafc806c12d47c001441b60c00460800f0700b640801a08037c9003a94801e01c0f0008208012b5140d54809608002ef0580e0806808000ad0ae070800c0800b15183208809c0800305292c0080d60857f910001bc8086081077d00267883de0834af50003c480a01f5444003605496000500d76c0000a8ebb94001e08033b905d87080240adad8000c080008b0800097139a71005086155000eebdcaec02300800aa90028fc818c7c300c0004080075701debc800e08332a1000268800a01edec003e04b54800580802f6f00c9a8803c08003d1028bc0803c0800377007188801e0800d3f0ea3fc804e137c7000e6201c64007c3b274c00ce03e03002e670d82c0024081251d0003cc801a08011a1001d988036,
  0x817b85000858814cb1ed80001808032c902c270801e0801a7b07a8c480180850e400a00a2d82b00000c805c0800b8903789480720801475008a88809a051f3c00241ec62400320804e53001618801001aaa800b408856001ee0817d47000e0c823280ade001da037584005008000d3019a44801c0840a230002f48012084ea1f0002d0800e0a8a1c00cc08043f1001264809a04d688017420556001201cfce0002a3cc1740044222dfc0048201ba4001ebcbb58001e0800ed56bec64804208000e51defe8803a080055d05fcdc8020aae024003cb5735400303a0f9400d608002f5a31d00807408006fd04cad880ac08010c90468c0813a0362bc015c027c9400100aa2140084088c8df00003c803008001252fef14808c021e1404a80800a7f0042cc80a80806b59008bbc80240800a570983ac8012094249b000018805c082a8290004308012,
  0x45a0740002080aa59001b2880100826e9d0002b8802008003a90058e8803c08000bf0e5010806427ffd80096113064004a080050b00684880287e7ff800120801d75001adc809677a138009c046fb0000c080024103031880ae093e2b700000c825e0800e351e2b2080aa08025d90377e48036055360004c0808af5005d48800c080125f141cf08056467aac000a080048101e270800e083dbc5000044800c72edec002e4d436000c0082f06300006080380801d7d01331080108b6770001409e33d3000008803685f22c00960f5110004608053db0019d480780800dd502787c80b001eafc010e080474d00053880fa028d7c003c0800859cdd67c80ea0801b2503a9388054080059f05c13080b0ca061002aa35a0fc00c2080030500821880400508f8000e080011b63f43c806a234438002a08005cf03ef94803002c82c009c080d28b00039c80801439140082,
  0x8026590c42008020084603900044080060842da30000dc8040c92a6c00cc0936e4019a081c843000238821606839c024a08029ab0717a88002084be23000244800c080e893006d0480a60d9a40006e08001af015f34800c9b7bfc00120800e3b0019d880040809f6d0028e0804e0801b591386fc80260abe4800d6ddc3340006080003d0800071d6ae8101c808002ef04fd10805408000970b18e8807a0800a75008f5c803a43bba000a208036f7001e3c802001e73c0016080abdd000990813229e1f400d2021b88008c08005930041f080ea02c8840310080132d00494480603319440008080042704e2fc8030080040f006e8c800a080958f0017e880180803703001968803208271a90004348096080ed5b002528803c98f7e0002408024cd001888804e2f75a4000408000a308003730361bd00420801169042210801e0448440038203344003602b6280246080006108006110276dd021c0801253006cd48064,
  0x801d71000a34804c0800dcd02334c80240ebf2c0032080abf5001490800408002ddc15f78801e0819fc9000954800c085bc5d00021c80843b25b40024a23b640144080009d01734c80b42500740102081e6910004b0803c080014b02bae8848c046020003808001cf0151d0803608002e3512f54814e080061702bc688014522f80005e9bbadc001a08003131295908004521f580008080073707e1a8802a1149ac003c06526c002a15daf800ba331d8c000a66df50009831bee0025e6c9e8c00780801ec700286c800a08061f1002e2080660801c73119c3481440ecd5400440342f400160803e1d03c2e88096080006508002cf0df25500bc08001670e0684824a862da0002a0802903004ac4801408006b90077248016339798001a0804c8d002e848004084d2810000e4804e08001250ba36081ce0802e5700974480600801a51002064805c45031c000c08009fd00b3e480fa,
  0x109740004808a150001202919c005c08d081100001c809c0812ca3001234805802040c01f808000e52c29a4804e07f260001214f214002c59efcc003c0858c5b00004c80640801fa50a6b3c805608016cf008ca8804808014990fcb48802a08051d3000cdc80245b178c00640807ca3000ffc823608068d7000e78842a08049190114cc803e027cf8004808bcf2d0000388022026d840020080038b0041b4800a0800b0399b2e0800c051d08007a08003730052cc8004b3a834000e1334f000060800445134f8c801806f9f40120301b14015c02369c0006080033b0047b08018024880001008000d37d0e20801e066bdc005401eccc000c075bac009808013af092a3480707dda44004a08002b303fdc0801004aca00018080eb0700051080020800cb3073514806c0810ac00100812e9f000c8480c20d64b0000a5ca0fc00a4,
  0x8000e3080021d0cecc5000808026cb00aa9c8028084ac7d00009c8002080b7d300061080600806e9300fcd0801c11ce08003862f2e800e20abaa4003208000c10800443027881000a04c5cc00a2026e9800660a4dcc032495ba0400142d3e8c000428cadc007e1368a800740800ffd016700808a080797300196c82f4039c94022008000bf0aeef48012080b6290001e08026049a8c005208000e5080016f06cb11000e08000b51e01848054080871f00040c804601faa00042080988300578480260804159002d70802806bac0000801abd0000c0801f0f0cbc48802a0802089000d6c804208004bd006f40807c096d380042080041900e40c802c08266f500089c807c3f4344001e2ef1b800c0157bd8008008025970d2ce8802a52cc540018058eac008836054c017008166370005e48340080135d002db481ca08039af002770807c01e2280030d3a838000c,
  0x8019b107e5c48012080ebb10017e88018082bdb1000a3880140b3f500022081af6900042c80967b58200066a7bee4014a08367eb0003c0802c08011e703ebd8803a080035f00c9fc800c0a473c00ea080082300c52880240801fff0516c08104080021d023f48806062090803ac080003b064320812008003f50cf7e08068081e33b0008f08030080080f020d50806c080294700ec08803c246520002808009a30026d0800c0d8c48009013d1180078080008b139de880721ec354000e0822a2f0010d8801008003c7195eb8802a04437c0026143d98002408004c10174a08096221e3c0040080035515906c8006080645d00094881160656cc00ac5ec70403421cfe6000140800287070528802a08c35c00a00d229403a408000bf406574800a436038002011cd680024080047f046f0080360e7ac4003a0802a8b000ea080d40817dc10018b880120806a7b0004cc8070,
  0x802acd077d608042080013303732c8030a683cc000608009ef00aa1080181efcc0001408004b103a088812413665000240801fb500b83882600420e80204080014b0bbc4080960800a3100359c802ea4e9f8000c0856200006080134504b84c8042080d3fd004e30800e0800da30335e4819208004091eaeb0801e086978100008c8064089914900003c804e181a700020080835100253080520800a8b00a6ec804e1198b0003608041650007a4802c0801f970013f4821c06259400ba08038dd0004c080780c473000580800ffb003d208012024fcc00a208035810013088042080d1ff002fdc809c31d5a4003698c850002a026ebc003008002c53217bc801808006530217bc814608031430291a081629314ec0336033bb002c40800bdd108868800643fc040040075f5400120800a4901baf8801201bf54000e14a0e800962ccf2400060800d690070c0809a,
  0x8000c10a38cc80b408028070af0148014934e8c00f008001eb03193480781a0c0c00360605b00004080013d011b38801a0803c1100055c805864e17401e20fa9a00402084b06500008c80300800eef00136c80180800d01333104802ac0fed80096080e243000c4c80be393f30001a080043f084a948034d555740056080f79d0006e880100800d3f057168801e0b1cb4002408010690ad30480b4080006112771c811c01b6f400d61932a8007e08012c1008c948014080c51d00016480220800f67013410800c0800209009768800c115980002a0838c09000054802c0e85dc004808037a3001e8c837c080010d024474806c2e60bc0002082b83700029082140803a4b000d38813408004a9003c20804e08017c9218b1c80a843e1040168570c140052080006b080031d04b781000c08006c50772088074080160f003f808042080191b001a4480220458e8003e9d1cb400ca08003d70524588024,
  0x948c0001e2cb23c001a08009d9039a30808208004553c425480140d073c0126080007102e0d88094080b4c70009f0800808000650c2f6080340819201001278821c1999800182223f5402e0080160f03471c8050080015100d184800408004a301440c809016f344001e08106550021d8801a08004c100dc7c801e6dbdb80046080169300200480c808295f10002d481ba080402b002e6880cc054a200080048c20000605c39c002408010f104bbe4806c469084000ccbe1a4004607e930002649d4bc004808b773f000044801035e74c005408013eb0051b480ae51b190003c08b02ff00004880f040df2802040800815019fb08314080011508001a5057ad900580805fa1004308800808060650003f8800c0511d0003c033bf800183b38d800880803b110085988078081802b0016f8802008006bb01284880160264cc00380ec19400e808011590023f48120,
  0x8000610800199102bf5002c080fa970001e4815c080189b017f5c80040801297001e6c801e03c420004e06cabc006c08172d500012c800819fbec00186c6064003a0800409018a3880180803c1f00e3e8801a0801b31000d3480480801a2d0d3cf4801008005d53899048066080062b09b1188018ab3258005a085a9d100018c801408006bb0a2fc48040093e4ff00000c8006080020b019bc08030021360007808008f50128d0801e08001e704e51c802a0800377080044500ca21005408082090005e880b60829a7100008c80220800053045228803c0800061183150802c0801aa7003b688064080850d0067b0828e080535d0360e480264f4a9800180fe368010047dc18036e54bf9c014a46e5a800405808d8001e0802b3d037cec80140817b4f0015bc802e83a918002a0771b400500802ae3000ab480120bc6f00034315df8001208003e521798c802088241c008469c35c001e4a2f000160,
  0xb8bae0008402398806ba808cbc00120803745001a40800e4d3f54003648e678009c0800acf58948080180845b770001d08082081d41700039c8018794fc4003e06836000c40800161080065500d09900de9752c40006080bfe100a830802a105b94004e2d5520001e0802b130257ac800e0812c8004e08011a11b0cec80180857cd100007c80f61469f0001c0800fa3130c988050057178001808467ff0000b8807e09e4d4005a01e448016e08e3540004189b34001e601428008c03ce2002640371680336080152b001d0c806608009ef00c8e0803a0815d73000174800c0ce2ec001e0d8d68008a1252ec00240a8687d00000c806608000177a0c10803c080008b2a1f98802a080279b00addc81920801583021780800608003b30e577c80360800fad00c8b880060805a11003804803e08021b5027080802a080570b00083c803c2c26dc0040,
  0x1be4d800ce08038c5002d9480b40cd7cc001208008331d809080a00800125013590803008942ef0000f0800809b4a83000020805208006bb007ecc81b808128ff002b84817e080175d01ad3080f2080026b08006b9008f4504de080044322ffb0804e08007b5004a6480062380f800265a7d84000a10000530dea9880b687ddec001804bc5c00340999e40018090fb4001a0825b0500050080a008000b50594c08050048b2000120800101080015b0576ed000c080ffa7005fb4805824aa4c003608000d305bb488008080727f0011f8801c080017f32a480842812b4d0011408001eb01d2e880042f6100000666780c00b6080017f080051b016be9001608019790023ac801208077210052088030082b049000558800c056040008a08012d107a784802c08006cd0103948006271228005e2f138400240801fe70a49dc805608123800a608000c50914c4808003060400b408cb03b00001c80060d7b58007c,
  0x807115000d84801615b2e0004e022614000c02dc9c001e08007cf005970805a080014b0109ec811403cdec018808dbe5100001480ca27edf0055a08149d5000274804c08017bf045774805408164c30001bc804e39c060000e080413300ee7c800408001b7080076d00dadd003606de300006c6837c002a080121d105db08014080134302d7a880340efee00138080422f000810800e0800fd901d77480068df62800048a8640006822de30000603e34400167d33b8006e0ade94001207a368000a08340e70002ac80026ee6a000ca086446b0000848042080017b00ee38816a28df84023401e50c016e5b00900424114a68000c150ab00014055b080042080de3b0012ec8036211f58001e0800ceb259e94802e3dd0a0002a08087350133bc80182b3b54000e01f640002e0800e87006384803018975c0006,
  0x8067bd000b4c81d60800ce5031de083403adca000302bbfc0006208076630003ac800445db24001a080036d051a408058b39730003207666c000a080365903fcd880200be5c8005a08003970945348028080179f0563c4802a09798000c608014cb00740480269c49780036122f9c002a988468001208112ed001b748042080e915002740800403b0580132175ecc00140351ac00340800083080014b021535006e08025cf002828809a08001c9013104807832429400260bb71804da08000ad080040904d265026a08002772c88d081684b5c6000a277611c003a082dc1900046880120800cc7825d5c803206de20001c1a869800060801aad138f3c801808006fd01e80480240a53b4001408001bb00b174802e08001fd03eee0802abdd14c00bc0603c4000408002410a6a6480a808d7f6f0000848026080035b00f190809a080906d000414802c08006df01693c800c,
  0x240ac000a091ff9b00001880320816735000844802e08006fd00c888803c01d9d00018080616f0004208002080161b0c22048048a7201c0028dbe88c00320827fe30000f8804e080146f00724c8004101ebc000e98b858004c080b713006d80803808002950077b080c61df35c0282080007f08002a503f98103966d6f9c0178080280d001ecc806c0860d6700006c800202a578001e08e4ca7000044803cb5a9fc004c0813e010003fc802a08007eb5beaf8809c024d50003e221d34001208010fd5126308016080c3bf0007bc800e0807e6b0073a880b20802c5702841c801e08c8639000018801e52716c001453803c006408001e7009c6c8020493c54002e0800859534120803c0800ae705aac8802a080016f0800827009f85005a08cb5db00006080120800fa300a7948030999354000ca0aab4006208488000040800c832a670880020b906b500000480c40800e9b013efc803c08b4d330000b48354,
  0xb946d3000004802e08007ed00304880201fe418000a0337a4001a0af5200036480eec0042080083f005ed080ca0e1c6c00020805b0f0026d8807076d7780008032b58008408005110051a080041375080086080050300aaa480b208002ab080035b027fd900a41e63e0023a01c3b4000409d98c045812e06c005e08005515eb768802c021860000c084975d0000c88082046e9c000208039a1004ac080ca082bdc90002c48012d5f1f8001a024ca4008e08062d5001d88804803f79800e410000495218e0803e080758900a6b4802a0800515318950801e0803ba7004edc8010089b4e90000b4801e10000610721c880300cdea8001402fc90000408047170006a880421814f400500609440028080031d01e27c80b6d27aa800ee0809e470028bc849e230eb0030008000470800191221431004a08013eb1ed45480240800e2f0023a48024088724700004c8018,
  0x8027b9001a408096080023b1c3b6c80f228a7b0008a08004a30c7ed4806408001071a1d8c805a080024105fbe0800c4636c8000c080051b0139508078125880008c26385802e208bd3550000448396126038002a4e2fbc0010080552b00777c807208001e7109fe0801a030bcc00700255e4007203052800368be51c001e1e73800042813d2c006006131400320800043243d58805208012c100c81c800c083960100008480b408018ad013b54809e1be39800a80800d2b005e88802a032df4006a5d8d00008c08235bd000b0880de1cd144006408c76c004e1569d800c00801a3f004308802c0800347049c70805e0800a8500f66c855e5202a800200804ccd000a5880360800c7700e0bc801ec68fb00034576138002aa12734001a0800305005a20801e0804c0d0007b48042080184d01fa6080d829e4b0001c08cd5c5000018801a,
  0x3b214006c18d13400621ff10005465fb624003c080e767000c74800a0fd518000c0871dc10000f0801e166584001e0801bf702e248802a0800b7b002eec801e080b7470004c8810408052ff000f40806606c65c01140ebfb4006608008ad004d00800a12747c003003546c004804f2b4005c6ba5d400100800061080006b06813d004a0d15700144080690100545880220805a130002c4800808c4acf000014800a080025f031ce0804e0801003046bfc80cc08009ad02c01c8048080405d0047948006082ca890000f08002100001d8e78848010752afc00c2080003b293068800a0800c0b007584804208001150996908084961ba8057608c52c012802011c003a08001cd008fb8801208000c11e1dc48002080069d0036d0807e08095f9000c8c8018080009d01876c804e08000b30adcc88054284e40004208015371e350c800a08db889000078804808c3fe9000018802608041f900a1548046,
  0x63b4a0001062124000a808001cf26ea70811c4f4338012c080058f0031a081b4081fc63000498803e5d850400180806731001484807829b934000a0806ccb00346880180811f330032e880480800043080020b31af89005a08004b1049df4800eb0df08001e080038b02927c80a8d6c78c004808616e70000c4804c080b807002db4804e08026150b905880e0080082900248883640800013080080f11fee10018090bf29000030801e08ade9300006c807808010f301cb3c801a03fe3000be0800a4972081c8014080207d0012d4800a9d4838004a08001b105149c80d0083d7f500057c806eb04a8801d2cc291c00063b5b48003c1c00e00038080025732e6f0803615482c006008000d302966c803cc027f40022082830d00010880120800c610057fc804e082a7ed000078801e0810dc50008ac80142466d4006402d3840072080755f009c488018976308000c07c6500026080017f00e2248004,
  0x805a7f00466880183afb7800140acae0000c4e64b8000a080178d009d7480180879f3f00011480240800959038d5480cc0804ab101ab5c802a033f90003e08009c7004b4c800a043d40004e0356c4001e0d978800a8a9b048000c0a0c800140127a0001c00801a2307308083120720b4008a10c5a80032080b3f900338c800608117670004b880364f370c00fc08084af00205c80300800b9b023a1c8226081b031000108801209bfdc00300808eb100249c801807d784000208f5d00042081074700010481620e61580072080062f0681d4804826c5dc001c02c604000e08623a700020080300862a710000a0800a441b6400ae0891643000030803008002410efc10807a88c8bc003c257f6c006008000e902d2bc807808037d501816483dc02d11400060832e030006f0802401a92800726cba0c003005c2d40002,
  0x80069d0641f48044080c2cf00091c83120803c35000ad0831c08027b3002328820609589c001e08010a504d5f080280800de5168de0801e17d24c002427480c001205f2c8004808029ed017088800e0800115011c84800a5ab628001a08036b901111c8042080006b056cc0803a0e14a4004807533c002aa8d938013e0588cc0002d13098003a080206915381c8012080003b08004c705d151401808003a1047b20803e277bd400400804f2501cb0c803e704518003608140770011748342a816e800600a0e68029a11de2401d409a47400ae08892af0000408064080139d00ebf8800ca642e00024080257300f9d880140800fa1007b7080900756500040081825d000150801821cba00014080621d0022a88094080006108003cb0278d1001e080014b08006cd00d14d001208062db01701080240802a73002fb88078080f0bf0056888006080293f002bd48030082b7cf0000e4804268fa480108,
  0x1b8d44001208004e100f8a8809c08029650974c08036080116f01ada4801e98459800c4080062fbcf790808628f7a400100843cc00864d26e800340801d7b0148b080780800bb73a7d0080120802e1f0098c4805007df74001008011e70022a480200aa44c0004097081f00000c803008013df1c99bc80500800f6b1a4c04802e01dec8002a08004c700c1d480120324000006159864001243cf50002a1b1884006e080003508001e704a8a10132081933f000b2c8228033b0c007e0800c07003d10818a0c9b3401b814677c020815323401ca04dc38009070cc88004608049e7001ddc801408003f515aed480040803c9700330c8006080051711c3a0801e6dcb24000809015b500002c802e101268002a0f0e4c000808003130214dc800a0808663000cc080f6080007102948480960800151080029300e6b900a8080268f00b3e8805086b01800c0021758002e,
  0x125064002a161298001808dd3cb000018801a08371870000c4802e08022670130388026080c9cb004f84800a0fd6c800680b7e78004808018eb069808804208164a10002bc80360255b8000601ea640034158cc4009e08006cd004e9880dc080ec51000d20854e106eac0082080079f001ec0802479c008002c0801f67005f6080520800bf5003534803ec4b380000a080076107701c80480866bc300008480087b83e4013c0801591005a9c80fc0800175036d4480026e2fd8002408017bf003a3080c40800139080022d017d49009008000fb0286f880240806661004620803201e82c002e0800355008520803209973f3000014805208001d309b9e8806e6bbe14001e51a840004802dad0003a080142f1fe7ec8296022b70018c080020b00d77882e2019ed400342c3f94003e0800ad90350b080103eec5000a4034108000a03a2fc0014080010708002f5014a2d0048,
  0x4879800c8711a48006c0d9150000619c2dc001819c46c003c4ddfd4006a03c6a8001e088674009c116a2400aa05620001b608124b500379c801c02f9f4000208002590a397880640800a81106410800c08002f5015ac880ae080a291001a3480540bb23c008c06df3c003a08010af0019c880da7683a400280800c8300276c8024af3914003610a430000608090430003cc8012146d000030059e20001408051d30012e880701d3088008c0800313b26a80800c0805171001c8880961dfd64002808020ef00de548006517b6000f00803c71064500800c080a10f00de48805a08010bb001e5482820807a690003f0818008043ed00525080180800029080017f0e04010050920260007008004fd035880801208007db0de69c80380801b31087874808e026610002a0ddcc4036208003b3007b68808807ed98003808024b5000a288016,
  0x8038dd0178b080560800d2101a71c818622faf8000408008ef00759080180800ce301faa080440800907008db8812008699af000098803626c024000a24d1b8000c1000053059f40808a0803b5302e80c8080026df4006408003cb2175b481b2082914d000700809660175c001c05343c0030080085900a4c480180800c5b02daec802c08014e709b66c800a0801ec1009d208020a46320000a0800283064dac802a0800481003978823a0800713034be4835404cd040080088c65700003480fc5dffbc001c52628400062f3520009808a5895000050805a031dbc004647ef50002002fcf0002e080195b03cabc80480c150c019811a9e4001a0801aad030ce080a0233220000e03e7bc001808008ef0025f4809c08029ed005a94801e08010392208e080340351d8001804cc08002c037310007821e3c004481cb390000e047074002e,
  0x1c644001802730c006074cff4003c08ccdc014001e04401627eef80038e08005b3134184800608b3005000048800608012c11b858c8026080149f027400809008001c9027460803a15bdb40002080055d1f4d8880600829f99000518800c08016f7000cd08034ca3ff800a808008e10420188032029fa4000a080a85500096080cc07657800fe01a774039a08001c9080030501d44900186936a8004e02412c0006080dbcb004a4080240800bf5166308808c08000a304c660805e16725c01580712f40172080082900c15080740802b6d08a358800444e1a00026080011b026ee4801c03cf8400060806bbd000330803808003d1097ae08018042430005e08001a5080042500a5cd00020d5250025808127c9000280848c0ef61800180801a3f00b6c88016080033708433c803008041ef000d2c803c12c954001e538908002a130ca4002a08047350007508060,
  0x1a770008402cfa8004c08043f100057080020800377007f94806c080166f000d54808809abfc01580827d4f0001ac80ba0800cb50118c0803a080064d01d3ac8080083dce100008c801c01a304000c05eca4002c1b78ec018c08001eb06331c801c91cb6c00cc0801c090149f481860803a2700ce70805c080d7270018f8801c0800f59006240802608250f700008c81bc026114038408d0bc00ae080012501eff8802208001fd01bb1c804e43f698000c080020906c360808a0800827004ac4803208031f70064288004080631700afe08014027e3800be080016f080032b05bd0501160804d6b0145d080e423a4d8001286003c0028080007f023274800c080045d0330cc806e0343a0004608016a9000b7c801408003a1013f248070080078da37544804403d0cc000a0800655d9b750801e0807e2f000fb480129cc9f00042981054002677eb40001c0806f8f008e08804e0615540060,
  0x1e5d84004e080631d00030080140c684800100800aed04339880aa1ac504008a082244b0004d0803c01e2780198080467f009538877417b54000340801efd05cc88803c0802f050005a0804a0841273000284800a08024f7018378801805a4c8001802f1a8001a08002330566d4801008003f5080042d00417d001e022ea800a4511a00000a21d41c001806e6dc003201cf88001e080325d00199c807008013ed027b7c80aa5c6108003a0fa464007ac0b180003608395d700016c80220a731000240804a89000b28801e080069d0048b480200801a2f00501481085149e4003616d7b000281023c00042cbd7bc024c0825aa700057c8032033ec0008806f51000f008008f50b3d90806e7f1af4055c1eef4c00200800647678efc800a08000bf5a02e88006080052906f24c801404039c002ec2e008003c043aa00038,
  0x89af13000028805a08002cf009b8c8078074c5c00280cbdcc006608001c106976880120547a400300802b8d00324c8036731b98002ab97024026643f49801440219b00364080016f211b7882de6e7fac000608031210022608012080042507a4dc800c2273740022080138719986080f615df74006e080af9f00ad48800408035510057908018076c200006c86c7c001a79cde000160652bc0024080501d001614803e949d50003c080013304d73880280807e2b000708805c0800287008770803441428800361377e4000c03d3ec012c7482540294080185505d4bc80f2080008372662080104c9080008c8817f80048dcb838000c080029308914080101a42a0004a01e79c00160800bfb4ce8a080540808491009138806e34ff64006a498e580038080602f00d408801c0801dd7000ba08068039830003a,
  0x801db300947080be08024dd06507c806e38f798001c0e73c000a208005d1002d3c80080521a4012603c92000ee0800815008994800203c7c00300046b40036a0804513000534800806ad540010080056501e00c800689001000360a961c700000c8140080059300419c80700805fd500074480ea081950100021080300800e57289110801408014e70282c880120806b93021df4807608005cf0046088060080715f001e48800e01f3dc000c021d0400580806dc10104f480382f107c003c080655700ba5c804208013eb1f074880340816f61000300806e112da40184087675100003c831a065a0802040803d6f004f60828c01b61801040800c6d0028c0800c0800641009cc880180801af3000d58800c21b920002208032a7011a248030082c71f0004a480020517b8003a09e4240006080006d02f1d8801a06c83c00180800b6f08fd5c802a08025e1001180800a0823e270003fc8032,
  0x843add00052c8024116f1400245bd42c001c08029a705bb9c8002c49ef8000a080241900354c80aa1b2b40000601c994003a81b340006e04a6d40018069c14006c04c07c0082080169f02eba880a435b430031ea5c1f4004808006c511e814805e1fa418000c07adf0000c08021c70c22c880020ba34cf0000048064080788b012b948006026700002627c55c0018081c8af00061480120800a63003160805808003fd7e7590801813c980001a0800151080030101103d007208072fd008f1885e205033c001e09a7f8000c080249b014c30805808000c71d0220801e2960ac000e188138000a090fe77000024800c02fab400061050900050080206504b410801e08000d301ab1c801c08001f70175bc800c0814ea300012c80840801ab900beec801e2fe6e0008a0806f2f000384807a0800049041b8880820800d3f0b847c8008296ef4005a,
  0xc552bc00480cc8bc01ce3e9170023a12d1740316027ff0003026bdd0008408011ab002898804e0e694c003c0800f6b00396c80bc08043e7000afc800a0802383001f088078080006104fc9881dc08000a3642400804601a754002c080179b0265c48036080fd0d001510801208005510b8f24800408052a5000894800808006071badd4800c7e77bc001009a614005a5ea718000c1ba1d0003c080088300f738804e13f344004a38070800a0042a98002408008dd53124080da18ad24003c07412c00040204840030100e3c005428ca7c043e08002c5039828806208046cf004e7c8412080014b062ca0801e3e1174001e41a438003c029130002ac6a224001a080ab0100d268800a08013bb00381c801a207ca0001e0803c9701bf748022080163300522080b6053944003c074234005808eb6c002c,
  0x8006d300212480b4080247d01850480240264cc009631e0d800ec0a92d0007208021350008cc802e01a85000260215ec00c00703f401b603d7f8017408002a5080035b0131310198080154906b66080163369b4004e01e7980002c2b78400ba08001c900fbe0800c752d8800160800acf00185480124f984800240805455001710802408001191249f880cc084bd310000308014080119b016c288024295ee0003a07ae7403480847015000054806c7e2d5400628e2a00011408014cb03f2f881a8081dc800e608001eb01801c816e08002e7089ba08036a235fc000441bc7400140df22c0052087a3030000608074a1ee38001c08022a3047880800c08000710270d8804e08017090012cc801a02db98016608001a3b508cc803008021dd000b04804e08162d10001b0803805cba000040802851000a08800201cda40018046a2c0054,
  0xac7fd90000088060c29438001e0801e250b6f5c8028043b24005608036b904777080662cb5ac009408166e1001be4802608000b301447080780804bdf017ec080a008148e7002400803c08004c101717880d81081f8001a09d3a6100001480a008873a900003c801804298400147a262400060800d1f002800809607d8ac001e0a160800a208000a778b434806c08029a1002e0481a808004a300359480f013203c0008081d7f1000d24802409412c018c0806ee3007ba480cc08146f50003148084080007f08001af42b3b5000a0801c09001d88801243fa34002c0803d2d0005fc835e0800a990363908012080615b0089dc800801acd40046080019102049081a6040864006c080045d277c8481bc585434006008010c10c08b4800a081d0b7001a40801806fd50004e08224bd000d44806c3d980c000e591d00003a08445c002a022de800540874b1900003080180801597005520801e,
  0xbcfd54002a080028d009270802008008db00ef30804c080060743cc688080080033500c898802ac0808c0004020c1c001e0806e7b0043e0804408012df410c3880101e47e8005008c068014e080cbd5003abc801e08000c736af808020038240000603774401260806217000628805a02283402b8080007f01f34c8304086138b00006c8074080227507b33480060edbc80012143b7c003a08006ad007350805c4bd088000c08008e936f020801212838c0028080afb70031a4801e08002a5006cf08056038ddc00162e46b80002084a75300005c804e7c5b78004e080025901157c806461bc24002a080d2e900078080aa0812e1b00042480f4081f8c70004d4804208039ef000b40805ab89df402e80800b3f186534807e080050b0083408020080e96300010080422b75f401722f98680324080751f000f30802054e7d00004227688003e08008a5003aac8012,
  0x381b5400647860b40110c3f7ac00f499950400cc08004190274bc850c080b28b004c3c8006080062f077f60802208010c102b374806e0806b1100160080100800295006ae0800e1b5edc00220809b9500a980801e08113ef0033b4803608013bb000f488006081e51700162c803c080006d080007f36d435000e050b48000a64884c0024037c5c00560811da1000dd080400800277ca01d081b8153940006608000470ca86482a6080427d0118188036080061701c754804805517400b80815be10000e4800e08afb2b0000208030021ac0003a080b9ef00036c802c1cf394002818fa5c002a08027c50143d0801208004430662ac8096a3ed8000300800b1b0aafa0807808679000200801a1700551080a8080006108005db0399e1037e03ffdc00042ab8d4000e067a80000a43be64005a05b21800121b1fd401ce05c95803c030ed48008408004d50079508006,
  0x801b590d685c80660825073000578803a10a7b400aa29e97000100800bc307131080140847d7d0000988012d8bc8c00a6080040f00de78800c2675a0003e0801835007aa484680800abd005bcc82e8096f94b00001c80100803a03000654801e08089ff001f68802c0802d650109308028084cc0002408006bb00b748801e080017500e754800e113920009a0bce5c00f2175e08004602d12c002c084b8ff00004c800a08002e3016290801209cf31b00000c803e080429d000fd0802e08008e1934b6c803c41d0fc003608056ff00075080500210100022080074f0d734c80360802e01000720802601aa0400466c44b8006c08051f5010f508038080637f01ae40811e081f8c50003fc803cd8453c00260805441000bc0802e175cd400080807aa500b88480660835cc90001e880be031794008a028308001e025014001e08000590800067052b0100480803bcb000990800e0958640054,
  0xb6465800820809caf0017ac81d6080033d25db18800a095c7c008a08000470349808036080035b211ddc801e15a128001a034fdc000408086a700020480120806965000528804a07652c012c03fab4005e01b6f0005c08e3280046080016702709c81ca0e52f8028c08000490a9ce081b02adf80004e0807907019e9c805c0801b250ab0ac801e080040f091970800c488048003a08d3fc001a20e4900018043a00008e08001850566f4801a20a710006c076e980004047070002a081affb00168c804a0808ee700eab880542bf9c00148060090002a03f4a403e0091bf8100002c810c25709400de73fba801c801e9d801340801f01042fd08006154c24001e0800acf08ecb880183ac8b8002a5c95cc003a080095f001890802a0ae27c003208002f512b0388046115e540030a005240014,
  0x8533390000c880640800cb306aef080aa1ccba400160e1ab00060080098f034770800e080e2cd00018480648291c40020025c1c00221dd3d8003804cb380058081fb650000a88044080015d080080500cd01001602b38c006e08005bf009b98800a3e247c000208554d5000260803c08006a30e3888805a32efb400b4318afc03520859c23000108825408000a708000ad9e980101c65d2cac00502abfec000a08169e70006c08006080fc5900012c805034ae7c000a881d000026028ebc0036080013d08004a301037900700800dc900f9a8802408003cb22d760802a1190c4003004851c00c00803e11000a2c805a080299b0055988014a59550008a0d28d4000408003df0bfeec800e080441702a8f88018027ba800704349880224080001748f280805a3ab6ac01fe0805135003c1081ec08cbef1000068802295f2ec00360800097036918802a31652400ce,
  0x80585b00a650803e96199c006437ca7c00623bcae8002e10fd940002080d597000b18806608016b526218c8042081ba01000628805208782dd00003c80200800ae700f2b4800605aa58000c08002950058708054057f28001819ce08002a080169f002b348090047774001e0806295004508800a0b54c400085dfd940024079db40040080046302139c86ea08016c3037ab8807a0801d09005ca4801c080006708001cf02543500020801fe70257f8800a080e14300084c80d8b74ddc000e9ba568000a1847ac01c20848dab0001808026080871d00c23c802e693f78001a08e03a100001c80220801b6b0cdb60804a0827b0300005c8010080109d00aa1c80c8080f34100362c800c271a8c001e0800293478fd8803a08000670e523c80d403fe4400180817c2f00061c802e08003b97f85a083840802195048eb88210080ee210020e8810408000c71d14f0807008004c75714d081621071fc001a,
  0xd5f2c005808003c776c4c480180800c251d001c80244e30cc001808007c902082c801401bf7c003a0808d290139b08002080035903daec800a0d8168004431a690007e0cc38c001e0c07b8003c0cb68000100882f7b00006080bc0d3e0808041e48a001800212e00040080044300ac208026080049d026624801e9ee3280090080201b000868803008071fb000e6880100800d133f03488060080047f2b8ee88012082505b000abc80082abd0400120800b3f332ba080040805989007c68802608001a300bedc800a254dd8001e0800b51001d4c8030080c4870020f48048080038b1288748026081ee57001840805e28bbf4000c080085d017604800602fb2000320802ee70044d4801e0597400004949ed8003627c21c00422776380492024e7c002c0801fb5001f34800c0849be500044c8052452cd002ee30180c01b6080030524d308800c,
  0x863d000020804a030008448066080035f037160802404b3e800f4029d300024c324180018080048134837880420803437000744806c1daa5c00560801271013a90801e4da78400240801d9500e90c80dc0805fbd013d94812e080684b013b38808e0805d3102708482067a6d1002b20389a40060080b9d100045481ae4f34d000ae08045e30011dc80060801a6901fe48800c19041000120805c7700d98c80021b7da80028080095f04fc6880269371740082080a12900631880145000002bc48aec016052224001229d7b0002a0345e4004408012bf0145948016022c68004a08000d302ffec80600800727c8e63c80640800ceb010824801e08024fb0024908008086172100004080be19ae14006e1499c8000a0b853c05289732e400380802113005c74800417382c005c2201b4001c04feb40014105dfc000c0914bbd000014800c,
  0xac692c0050080059303d01c8022080254f020ce88024af52a0007a0775c4003601f9c0003a0801de100a59c812e08000fb67d0b080b8080052f6c46808002d2422c02b20800301004cb8819871df3800a6080277f00350480320800fa100f188803a080ee7b0000fc80200802d070029ec8046080399b0060a880140800c914942308432080028120357c802e0801efd02a39080080875b8d00010080102447a00024081eb51000738803651b2d4006008000b501f1dc8006080195b00a3208012371064006808237d100025c800c078f1c001c06774c0092074c0800520827c650001a4801e080179f000bb8807808001bb035b388026229c6c0130086408100002480500d02bc0456182e100012098e83d00001480400803a6d0027b4805408110c5001014800c08005cf010be4800808053ef00339481f02a578401d0080021d029adc800a0824c3b0003788074080125f2959c08082a141740006,
  0x800a4900185080400800eb942567080420800ef9001c14807451cd7c003013c2bc000c081b9a7000f8c83a608002a123b980806801b11000185e1980006a025be4002415faec005a0804e8b013ad0801408003050d2c3880282f4b280012080010f12b49c804201bf90001402a6f800280803ab7002928800e2dd42c000a080017523ec08811402f7c00086c4b13c000a04e960013408001fd15dcb8800a080017b1e62ac81b2032840019008003730136e080140a4c39700000880722a3c6400240ae97c04a207c99800960801b3b09f63c800202381800ac62bf80001808007cd07dc108092080f13d00012480061b45e0001608002a10055bc8074081576d002d04802209f108001a04564400a0080079d05460c80ccdd78640186045630000808558310000a0803409bf4330000188062080194900116c809008034bb02a14c8004,
  0x82902300018480167c9650001208006170081cc803c36042c015c0800e59029d9c811c0bde5e900000480c404d2ec011a180000db3f478813e08016c300c33c806208000df0241488118b37228003810cbf8006c26c530003c080110b003c98811a1aaa4c0060080218500580c8072076c40013008018df21d6e080e608091ed0056b4802808007c91df8d480020800d03001cc080280800115220a10801802d6c00072d61664000e542bc0005a02c7bc001608001611e5760805a080ab010002dc800e1833d00118bc72a0004208351eb0003e4820403e724032408207400a8080031312327c80422e9f98002a0806d730007bc80020802605001c60800608002bd01528c8022082bc03000450801a0f7fcc000c081ee53000244801208023270089e0800a0800a9f0022bc805603536000a00801bc500102080320ae1040312048e68019026716800a4,
  0x8004198ab1e0801838bd90002824ee2000481086f00014080022d0113788064081ee770005a08008080028300f65080421ea394000608021f103e6c0809402b7b800200732f8001e01d0ec001c080032b00e97c80420801c190028e0803008009238b800080260baff4002a08009710084208030080148d052d0080280800757009330809808002f9031280808e080543b01490481980800047080033d05046d02d0c0a14c00f201ec50027011c810002e0802593034f8c80560809f8000c1060900076080a2d100459c8020080238f00359c8094085f1170000b48054d9fd940006033f1800200802cb3001148801c080008b517e3080800801ca3004b1080de0801ad5002d648028183a44008c02f314008408001332d604480a208002a5ae184080540cf1a801860808cad004124805e911730003e0808ef700ce748004c9189c00fe38d950013e080da0900238c800c,
  0x800cc7003120800e38e09c002a021e30001e08010a3002f6c806c0801e71012c448042106f28002402b070005a080061701c7b4801e0807187000460800c142838003a19d8a400183694140012080028d006e408056070924003408050b70105cc8030a521e400960808ebd0002a0802009e7a0006c08008ad015c0880a015f40802343853e0072e08009851c9b34800a081205f000c308002080122b003064801e199b10003008007450eb0f08018080015d018460801208004b1007f64800a08059d1014bc880aa08036070009a4800a080001d1bba008062080904300aa14800c080118302fc44800608464c30000e88028080017500e3e8803c08025f9001a108024083a28f0000a8801407c7600022080006b0300b4801a0801127007748807615fbdc007e080040f004f8080b46e6028000e0374bc00a00800d81009f8481b809a2340382080025f080066500b479033c081c5d10005d08038,
  0x33af00048080047f021f2080282820300030080009d08001c107ce91007208004fd1b291c80300800c5b21017480fe16abf0001801d90000400800eb7247080801434b6b8016e060cbc00a2a66198073e08002831367a48054074894000a080002511cd0080540d21f8001201cd7c004404001c000c06244400280808ddf001a0480302a0534000609198e100004880180800b2908683880240849df30002a08072080bf6b00020480cc1228ec001e4f3cc800380801c9900d838804840247800360dc22c000608f4d00030081a0ff00071080ac080141b018d08801e080390104644c801819787400600804c570044ac80020801b830021f8805208005b30d353c810e08000c138e96880360804dc9002064803601aeb001740841b0d0000488680047638003c0804445000dd08040047490003e0803d8500cacc804006ee2c00365928780084,
  0x1d836c005a132e380006681e54000408098dd0009b4800c10003a1013164804401fd440070080b0870010a4804a0cf8b0004015ae90039c6c6828033c08000290800595057a81019208055e7001d1c80f608005511d0130801a0be26750000048006100004981c310801808032c9027e0080125112640016108450001e01ceb4000e08011a10826788028080b6db000378801e3eea94003e49363000400803d6f0007b0812c08053ef000828802c082d4c30000e0807e1a7c4400120fd400005a44e5a400300942655000014801c084504000e044a6800940200d0000808023f9013520803608001af03db4c80c6080236301f6a8874e8cc97c0012044bf8008c08036af0006b08004080188f01ae08801a0800241031bbc8006026cd8001e08004a308004cd009885000610db00001c39d098003254f974003c080e640016080250100f3c08008,
  0x8009771c545c80a208002d70496f880ae0c46d40002080acf7000de8802208000fb0ba9548044410b8400de08003e5037ac080821db86c00e601c9700100080021d07b750802a08025e100338480260800a7b0082f08016080230b000b64806e08026b30021b880ac0810e89000570806808000c7024b60819c0802b270b59c882e4209360000a07fecc000c027abc0026059df8000c01c8b0002808493c10000c080320a3c7c002e8a4e00002008001cd4bd34080ca05bd1c009e080009d08001850338b1019c08186970001088288080036d0421f8803c5d97b000440290c8001e023e1c000cc68a2c004e0e8a380046080359b01a8bc806009a88401b808000bf027bbc811e0800ce32c574080fe15f88c012c1ce9d4000408023030006e4803c28b45c00020801877041bb880a208eb7a700001c8088080017f62ccf4803208193e10002f080b80800821062940801a,
  0x800ddb18867480040800101080031d033c25001a08000fb5b1380800c146f680070084a0cb0000a88110d7f8b80114080022d20044081e0080005902af8083720a7854026e08002650800313031141004eb53ee400120804d6b004b0080263a48c40016080285b0151f880360e6e8c00680802bcd002b54805e0800115119730804433ad38001209a3fc000c080031d0303a4808223f2f800440848865000040801e0800f670739ac802a0800e590f9970800a0801a6b0060cc801293691800140800ffd0880108004080006b6cdf98803c08016d3000d50802a0806949004cbc8030080649300032480308534dc00361829d00026db3dc4001664d658008619258c005208000b51225c880960800de50116ac808a55f5a8008c09ec9d700001080f009b09004320807e05001724801002421c0054080a001005b5c80266b5418006413c770005c391a18000a5b2bf4003c,
  0x8007d39a30f8835c080497300041081f2080742d000cec82aa080371b00106881ca2a7b1c003c315374002e0801e07045810801a080908b0008d4811808002dd1ebcac80320800419004cb88016082f8a9000144803008003cb17a08480140804bdf00dc3c80160e5608001e82d844003e0800821025250800a08116a500044480122c6688000208003972fcc5c8042083479b000050801208008e1d07dbc802208000c10134b8805c080130d01aa5080540463a800040804625011f408024533778007208000535614d4809608011e7003a388026080023357b94480160807121001410830004cd10021e0832d5f00040c83000800c83112eac80126081100028082ec00018080591701f4d080120ded1400300d1424000c0814b1900012c800c05c3c4004208424c10000d8804a77230400167ce2e8006205254c000a08098bf0009c0805a080f2db000eac801ea438b000140801915076a7880f6,
  0x575a8002a080276d003fdc804e0d6f880078080011b01ddf8801202bd3c0022270ed0001402afb80028080368f000498801e09d8f5100000c801a08006410543b8801e01c34c0018080357d0005e480700800a93032f34801e08084410002a0800e0801cb5000fa480040c1ac40006080286702d510812807f3600238080009502343082b825c980015802281000120800175018c7c802a0868c5300003880700800c91002028807408010a50349908046065c34006838aa6c001208061c7011b1080309d1750001c320cb8007e080006d08000b505c64d000e0808c81001160802e2d4f2c006209a040001c0800059080015b0decd900a40807a4b0113c0807e083b68f0001cc8036897158007c063a20004a08cc445000074802808022e1005c7c800c0941ac002608006f111156880280800a97006a388026086f11300015480364c8f5000549603680052108024001e,
  0xaeffc000c503d5403c802bfcc0006cde6e80042081c8f50003d4800c08003a1005a3480060228e000480816811000eb08016080e84f0015fc8026080489b006838803c0804e370004608012080863f003fec8016080492b000c308036094280100000c845608000c7027be880ec081a1f1001ae0802808006853c177080140800b6f50c698801e08006d3005adc805298524800205eb7b80006549a0c002208bfa410000188024081b9170004b0802a0800ceb676c7480324c8338003401c0b00018503d600048081b6d10013b0800c1fabc800140804e050174708016a595dc00620809e87000da08024167828004c029700002408000a708006a301a5690044024eb0047e0803dbb0210cc80e6080247d000698812408013911d8620814408016f90d46288024246f3000084c13c000900820c7d0001a0800a082310d000984803e08007cd00c970815a0805f1100a974806608001bb1ed71080bc,
  0x1598d800360bac4400100362dc00cc1236b4002a05f010002698989400700802a13001ee481ee0805d650058b880520810549001c5c806e4f71f800700800191083028803c564270000808005110038e0804662297400189f53dc00ea08064150005108060080037103b37081c80e4c00016a083c6490000bc82d03c098c000c67cc54003607f898004c0800139028cb08036080050b0144cc80504599a401260a671800604f6b5800049eee300020063410000a080033500cb1c803808b13c00223b13d80012080035f403e6c80c00800c890065ac80cc080fe1d00024c800c08004630eca5480020856e6300007080882d26a0013aae676401600284f400e00809f53003b3c80641048ec038a06da70001a0d2a64000a08017f3208668800e0e6e7c001c0800c77020acc808003ca3c001c,
  0x804603001a048002080340f02d38080160800ed100b04c806808065c5000c148016349c98004e1b999c0036021ab000060800a7b08d09c802a080017b00d6b080080a6fa0006a08003f50069cc805a75241800ce20000053e7d4c800c082163100046c804c08008a5037df4801405c88400cc0800fbb08ce34847401baac010c0859daf00003c800e0319900010047c70006e08541a30002448022243930000839a720003a0800595003ffc804a02a898004e0800a6f074b84803a085ea80012083817f00048c802a1fe4b00036080473900045c808a08181f9000150807e7c93740234080015b04494c802a81514800300800d690032e8800808eb00900002880186673e80004080028100c9f0801e0803749012e6480381d65cc00240410b40034c78894005008580cd00002c801c5ad8cc014008045f7042784840808025ab007604800c087f7c0126,
  0x79e8400720638b8000c03dad0008a01bd74007e57342000ba08002c5062e8c802c1020a4005208000b30168f081ee080217d00214c806c02014c00580265d4003608000e5015ba08008088db87000110801c08001b7021a98806280f6fc0252041cb00058045d80003e08043eb02575c808e082f0ed0000a880180806dcd01093880c825f898023a40864c002a08009590523a081561cf84c004e080089f0101f88004080615b003090803608012d1105714800208095090030208004099c18005a08000c7020e14805406a5e4003c082d7ab0000fc803e0445e800e4080535d005d8080c005140000160239f4000c8dceac004e050a6000b008002690119c0802808002c50061508060062190005a0665c400725407c8005a903c8400f208002d72bd180838e082ec090001a4800c58c47c009e211f100046,
  0x80c2d50015308084080115f0119e8813a7683ac00600800133080015d059d2d0012080a4c5008870801682b09c00363a780800cc08010a500b2e0804e08004a3125fac823c03bc5c017808002a51d7aec81d049f0dc00280349ec001208030fb0730c88014c1c960000c0803079004828801008276530001388020087a78009608e60c000c080cbb900280c800a292cb0001a15343c009c080689900d1e4802e0800d8b012d6880440802f0500098080160e5e84001808038c500141c801a080493d00145080e83b4f60027807f81000100bc070018808006652c4d0080162e1a24000e54a1d8000a07d8ec006008072c700afa4809617bed800682dd7f80078080d81100176880c0080246b09206880840801cb7011a1081980842157000140812c0802969001888802a08002ab020e6480940f6b1c003e022b10001c08004cd024c4880a84ffbd8001e,
  0x79b5c030c08059bd0089ec805201d8f800140801d9f00ebf0800a08001b7013ca4807a02b648001c0803b0304b2d0809002db10009e12ce6c004211b870002e112a340006080019901d17880180f89e8008a339cfc00081c0cdc001c08003370a307480061810b000080801e2b00c7a0806a0802f4d00195c810a0a4992b000008813c080010d6b0d00803c0c7038006c1b10b00038080007f080012512f4c10466080384b001734805abd5c40002c080a72d002338800431b7e000181631d000660800acf278d54809625d448000e08229e1000d0480540801607030104801e558a880012079b94010ea02aa8001e0941479000014824c062d44002203e8e000600350a0004208003fd008a548038146a040028d5e01c01109eb4e400c40f1df400200800fe900274c804671419800e4080ab190003608018,
  0x8000f10eac3080a8080201d009fc080b4080040f05e8d8809c04f4a000320807a2300093480100804807000984801a0393c8005208002930c0cfc808c0fd924003a080629f00052880120208d400740f47ec00300803c97000ebc8024035af400a208011a703dcc08202080f0d30002ac81f2076f68008c06fd40005252af4c00ba020e6800300800047035f2880b62036cc03be04aee0001a02ca7c003c081e8bf00072480420801d7b008b1080040802be705f658807808011c5044dd88050086447d000058802e4da42c00026f3ec800465509140048080030501155c804208010bb04792880e6c572a400400800607006fe480600b1c24000e20d610003c0800a7501fb68803c08065e3001300810e080088300a91c81c2130960008a0812db50004e4804c2132dc00720895e01000030801404d9f8003a9ad10c005a080003508000a38df1810206,
  0xd5c4c008a0a590b100000880061191ec002e0ad3a000e008006a300bc6080240800d0149f658803a01bf9c000c0805a1303075c801814ad8c00060e559000120f504c0012064668003e08014bd000f5c80e43d6f6c046c4fe20400240354fc002a0801613263a908030086ff4900003082be08006bb1839cc813808091f900051c80382d2054000408011c308c16c801acda5d80048a40ee8002806871800146fa270006408009fd003b888036c14fac000ec81800000c080064d03c988800c08154fd000cb0800c03eb780006082135b0001cc801c15f0b40006349c08000e0b2454009605b060009a472554001a0800e2700239881ba82f884010e08017b3041a7880d4081c9af00008080a20800bdd105b2c80d60800191080026900a2f1001ac4f86401da082405b0005688006ac53ac001e1744600028,
  0x13521401920fe3a800b8080ed2f000af880320e0a8c004c029f7c000c06645c002a08008a514bbc080069df224004e080118d00cc18800608493a50003cc8090026394009008007eb00246c803e0808a7900427082ec0e785802600802fdb06a018803a0580140042080078b0fbc4080120800d3f003c84812233fb4800280804b0703604880067f6f14001a080e755000158800a080e2bb00063c801a08003d102120080540272d800542f9030005408090c50003f882e6080023300b4fc8030080179b17a6848056604570001808630000c0080b38100838081cc81fe5800ba080051703816c801e0800377037a2880b6119c3c00a6080170f00c78082b4080094900219880cc087680001c080390107042880068205cc001408002cf1c5fa4807007ba5c0008100005355a7f4800c65c94400f40801fe1002b7480bc0bf4ac02820802485008d888186,
  0x80e39f00115c808a0813ba30017e08084026b5800461f11e402100859ccf0000e483ae080e311000270835a01c9a400a20801445069dc8802606954400249ae154002a080003b0f0b90802a0a98ac001e080439301c0a08012080703301b044801c1031ac002aadccd00020ac4c50003002107000280495c0000808013ff0a50b080780800355013640800cd313c8003a033ce40018a787340008085864b000154800427422400440907ddd00004c804e0802e2d0af43880340804787001aa0804408922ff000118806c0800a85001e8080661012240022acb810011c92be5800543db790015675ae6403d80801a4d023cd4811403f2cc001808044bf0372348066055190000408037a9001698806c08000b3080024b02d8d10012080d4890005dc80361081e0006010000895cc2e0805405a228003cd10dc000b00800a9312fca08012,
  0x15477805e23d9ce402a00800eb9015404802ac566800072082060b000af48072147cf800060800337080039701f30d000a02aac80018080008b01abc8802a08170650000e48012080486d041c10803234a80c00460800185d824008084080020b23da68809603eb2c001e080069d045f90801846b2a0003c0800e090b5bd8801822ac58000609802ab00000c800e0240b0003c4f13f800460805c890005ac802a08007090023b8806c06a3e0000c080014b047538800e06bc140034080468b03ae6c8002027dc002ce01db8c038c0803a1f0034648034591a8c0110a2084400dc0387cc003c09519c0032cfe3500010c6c7b0005a08021fb039c0c80060800d0f05d090806208003712334c4804e51b3f0005a01e104000408029c3012d8c803c3f300c00320800d0306e4b88024080160901121080760a2ad4000e7ae328002a,
  0x80db85007cb880b80800a2139e958800e08029ab009a1c80765197800066067104003c0803481000e1c800c05ed0400540800d6900fc24800206fa1800ac080108503cba080980fcc700096cacc4c003c01c0f4001c0916d4000c0805d6d006d4480120800e17007ed88024080d6e1000510809c1e595804020801bbf003c3c801e0801931183738845608011450023dc80201fe1ac00301f642c00de08063c1000b30800a0801aad052aac803809490c500001c8004c07c140002080016f075680802453e5f8007c080024b0348c08056027c04005208000c13d1cd08056080202d00388c80482195bc0018080551b0248a4801c08357430004d48032bad208000c5d1450003a01bb7c0044080045d004a74807c50f454001808e34400840800095023dfc80840e844c0032cff08800ca0babdc006c0802c7700b3dc80389c2a1c0042,
  0x4d1fc010e48109801340800a391dd4708004080d591000a38800c2e8b70001408001f700dad8804203145c001608096cb004cc880b40804d0500213080aa08019cf00091480700edbf4010a0e9b880324050ce001c8065090002a95b324004602b650000c023f58000e277afc00540800a8b00718c801c083f623000564802a08351d90003d880bc08001d3013510800c3b4b08000a080132d16a244805a08302dd0002108024089944b000018803845ebb8004c4934a000787620f00126080b0fb006c3c800e080080533a17880220801af3057dec802608004c708d298800a0801b55001464815608b6f9500004883e0080644900eab883520801ba701d4cc804208022a3000870803208098510055dc803c14ee5c004802afc4000c0d775c0036085ae0006608023510181dc800a24f540003608001c900b03480440800dff20780c8006083c62f0000408024,
  0x122b6c00060800f5b065cf08018153a00004608001a301cf14809208009a3243a7080660c6034002a08008f50042d080b208001010227f4804e0807f13000210805c081f3fd00011880a80800bb92c84388006b2c4540012082329f0000b8801c080480b0003c0800e01e05c01120800c253ce58081f8143fd001f2080230b028014842208b153b000068802e19d5ec001e0dc470008008022ed012ad0803c08002690991288028c775c8005608019810169c48046080e675000330801a0ed5ec0012023bd800a808fec89000028803c0817207000550800408027170039188038602f98002a03cc74004c0800f470011ac803c27c0e400e0bf77ac006a080049d006b40824e0800d131d0dac84600800241328fa480200800a9f003df4801c074484002408015650dabd4801a593ad0000416e918006e2974240024080009508b5ec80720802d1f000620803cb88d58006a,
  0x8002e7223ff08004080095f003168806036ded8001a080012508004c103227d004c7abd7c002a08e212300001881100807759002938808a46a7f402da080076db2c860800c06d57800300230b800420957ab300002480b660f1a8011808006f10081d880080800cf1062938803455005000c00c5d90001e08026810062c480fc838fbc011405dc3c00c871acdc003a0800ce50215d08192080156b00828c80201ab99c002a04637800180878d550000888006bbb38c0060080012501df74800c0800c31001a5c8010982bcc00020818af700014080360c3ec7100000480e214325003f0080676f006f308038080025900bfc0802409cb08004808055ed000428806c04687000124ccf1c014e12c6f001380800cb50040e0801a0800b6fb42bfc801c0808d5b002124800203697000ac08023d5004488803c0802c930043e0800808001c1053570801802dfe00012,
  0x3d5e40092080102b0027c8800a24a0d4007a080037108005150055a1000a08016e5017fac8032c99cf8001e0a292c001c3a66bc006e08042d30542d8801011e188001e023b8c001a08e0cb9000028801624f20400207e1c5400dc6bd9e4036e023a68008405db00001e080011911f08c8006051ce800280800a81011c88801408024f701694080cc315ef8002803145800b0237698000a080019166c984803c077574001ecec9d0008608016bd00bec4807835df340022b06790002002bf70005875e100030c08001070239b8850c0833a670002308130031d100018080047fb91e40802408022630127f880263e008c0006081b1ff0011e0802a300d540004082f9ed0001748068034fac0022082801f000090803802cb400028069ab000320aa98c00182394140028081d84300167480ce,
  0x380000364da9c80840817b4f0024cc80122fbb1800180806f7d001de8809e08178bb00026c800c0800649060f4c800a08269b1000540803808059ed003410800c08001d325faa8804e61873c00660806e7b00cdf080340806ebf0049c88030609e88006205744c000c2d12d40054026e340030086ee9900002c807e020f4800700802441046b18822a1d0654012c0804d4100621483d2084dfb3000038801e082830d000df480c601e410002808441a30001e080660804a7d000a4480060800a31002fb8809207ebcc004c1c0944003e0802581002db08048358c40007c08008c301d328803608038330016a4801410328c002a082457b000d60803008065fb020d80813c040668000e0800641058f3c800a05128800120804165001cd4803676f4e800300c151800d4080002b2354c080f00e7620002e08025f710a07c806c0803b23048744815e042e900130933f3001c2,
  0x4b7ccc005e08016130b7558809c2e7d60000e5742bc0024105fdc0094023694003022e714009e1177a8000c130e20002808002410d7cd0800c080001f080025f092c29000205f3e4006a07b660002a0a7c68b00000c80780806283003e048014b65da40120080067969a6cc82ac0800fbb0038b483000ba489700000482a6080121d01b2b0800452d53800363b4a4400360800133080020b0244b10042217b24003808092b9010774803a08004a90147788042a50f0c00183ae2340066088b180026081451f001574800a0ead3800420800de5001a3480020813931001ea080280800e2f4ca130802c03452800286168a8000e080580d0017548010c4a2a40060030cb400900e83ec019a08024d7016ac8820e0802cb3009204807208005d104bfd88056081b1330014148016737640001208661e70000b480b40803b9b0004ec81ce0803dab000f18838a,
  0x1d0550034a08006a302326c80160809ef900111080ce0a039400228c3fd0006008008050efc70800e0809a0f001e4c801e080738d01ce68803445b4900044879ff8001201ff540066188d38003a0809e510058d4810860662400146d9634002408d22ab00001480360800dbd02ef4880100800b6f082848802c02890000062a826c003a0800049080016f18bb81002a0801d090f594c8030025cd4002012d874003424ecdc001a823af0004c080188f0192d88042080246b00f99c807a1086e0014a085e7ad00002c81aa0b9ba803ae02254c000a5bbcd8000e0905a4009014dfdc004065183400440af67c00b81525140014080b5a3009f3480283d2a8c00605da1c400360800a6f0a83f0803608b9ec00ae0804a030058c880305edf5800182f7708015c08000a70163e0810a08002a10065b4809c,
  0x3261f4001608007cf1375b08006049d7c002a080030500ebb0805a080c18100366c80240982b9f0000248084066ef400480803e5700363c801203b358009608003f1dd7ffc800c080049300360c80140801a3500b5b4802e080007f080035f025a71003e2b8e14000403d344004e0801079012bd080080800097067520805208001f30a7dcc808c08117ad000b6c807008004bd352e54803c7654d4009c0807b4f000a8c8066080033d00f5e880920829f4002a0778d000820802c0f02c934815808419e90000948640082c51300024c8018318f3c00320800a570042588010080016f01ab688042699a74000e380cd8003a081dc9b0004a4804213581000740e0c3800760801619057e34807a03678800be8265240074b9dbec002208008e103f4e08012080e68d00135c801221dc98004e06ed54000e04bee0008a09a3a610000148118153c54002608009073b1dd08370,
  0x1b13080006080011908001a3037f1500180daab40044081828900266c80305f407400340800617080061f00627d00240803ee1000b948018746b14004208012b302e08080b008007f71d1f2080400456600048290e5000aa08104890029a483b44989bc000a458f400006097e73500002480ce0800167013ad880ac08e740007a0c63fa90000048268080013301647c817c080019117bc54806c080146f02a4fc81301255a400200800aab001b6480460802ac5099780804206e94c003008098c300018c8036080101f001a70801429ca08003408371e90003608014385148000a0800bb9007dac80540361ec009c2e6ca4005608002dd068d5880b20804919003d5c80ce080b951000e9880b2073fd4003e08000c7016ee8804c080002f080007f2a012100a808005b30300f0807a4adb0c00d22ca038003a100004358fca48038080083f001d5c826a0be0400204130d380276423dcc0018,
  0x80142f2613a880269a36540006080060d8190e0803c080148d06e858809c08cad39000050801c0211f8005a4e1974005c08238450000dc80280800bdd0075e4808a053238004a066c2c016e08a33800460b289c06ea0800c5f020538800602daa4008616838000400804e910021008050026320000c0801741011218801c01fbf0006e0ef67400e20800565008f1080060808baf001104801a08001eb080050300b8110022084d56f000354800608025270014a0806204b1dc00400c6abc007478181c004608002f93f781880360800c4100b19c80020229a8000a080019100d0bc80920800c7300b680800a08024cd005ba48002045a1800b46fcd0000c4062bf8002c0800fbb02c3e0801c01a0b8021e0800b47929f448318076fdc02c49954c400120807e9b0025d08096080f1a5000a3c80160aea9800840801115001c50809008213a30003308024,
  0x61acf0002e08008f50383dc801e567f7800440810283001df08010080141b0232b08002080004903974c80900bb0d55000004817208000c50626288120080116923a88880b0080065b0450b88028066ac800140800593011f90808e080035b318fe4808c080431f011bac814a01be6802280800ed102e498827c33a82000104e2040002cbe1bb8000607a0a4003008003fd0073f4808e01a6a000423bf04c003ec16160001008002872436c080180823419000e708030034cb000140800a13031c18812a8f8f5c0032159ad001121432a4002a08000f168cf58807207536c003c041814002008009430082b4809a01a4a800420802c9f01c14c802c093374100003480a00805f270003b4855808002c50bd24c80d2080680300352880c608002d7010a7c80180805fd502a21c8008081c6210007f48060080032970a7a4800c37c15c002a08009d90034a08052080037109156c8042,
  0x8008f910f5a880620801c4507be8c8058080101f0687cc802c586c6401a2080085300781880060803001010614803e031d80003cabbff80046a6791c00860805db900a9d080240821c85001478805e08000a708007f7017ba5006208001f703e1588034080018d03b7c0805a4a92d40012024048018203edec0592032040000608003c702862c806e387688004608000fb05832c80080ebc64000a08022f700fcd88018080d6bd002748800c080159b0191a0800626334c003208000e9080013703e351000a9b0604005c0808b5d000734801c175d04002c04f55c00420800a613afb1081080800cfb07fc00812a080076d4037dc8062080023b0f6ba8802808323f900007880f207acfc014802be6c0030080097100552c800c08002230478748036030e40002c1125e80028124f98002c04c1c0028001f1400092080594b00056c812409e304022e894eb80014,
  0x730f4009cd0c444000608006d90028f080480801105042800804c08000170b0ad8804a08001c100f694806a08007d300a2008056080f6050003dc802e080059f00e088805a08c2a1700003c80020810523002d4081ae8bbc8400260806343019258800402c61000a40806d4f00024881f8283d08064249583c001e0a0d7b1000008800a01d7840012080099b023a60801e84d11c004e129288002c0800097080051701b77140100800607146a90805412a2d800362a6e4c000c080078b0256d480142be3dc00964e34f0005e080047f012d74800e0801fb503fdd88084080d8d70075d08036080221b00e58481320800a1f001ea080521fa0c40002113108003a0801e17009edc804808014e7052d34804e0827e800a266632400140801cb70029fc81f808022e50185d4819e02dd0002f808000e9328a10809c0c8ad80024080016102ec50801802cee00018080094900f8d0800c,
  0x800c5b5c0534808e080033b37f5f080de4b6264015c084364b00003c8026080061f00c13084d801f56000060800151080015b0280a5001214ead00062080191b00961480ee08001b10800281053791000201c4bc002a3e5688001c080006b1b3b408084b2ab08001408037ab00137080a2080020b1aa314803a080011500ec88810208002a50ad82c802c05af7400a8081a3cb0002148096586a0000a0081f2af000cc0800c08043bd000dc8802c080071301b5b0802a080fadf00305c802a519ff8000c672ef0009006d0d0004c0802ba90b89f88030071e9800780b11c8007e080b795000b3481a601e8c0014e0800be9306a14837808036af02c63480aa08005ab00296081060803df300039c80361d1f48004864fcf8001e080b2b700111c80445286c400480807e2b000ab4800c02344400700800101052a04801a02b31800520800d810722dc800801fe8c008a080ae230078b0801e,
  0x25470003612027c00f008001c92f232c8020081c0c30000a48046074898003206bcbc001c08006a37998e4803e08eea001020793840006081bc850000b080060255dc000408001f3009dd4801e03bdc00036887d0c006e0334d800122d5d34003a0800959008220802a9d9194005001c55c00b8086e8c00b40806ca101038c802c6f8d5c008e082dbfb0005a081220e4b24025c08024df0178d484220811197003b20801208002d71aa1e4802a0805fb3004d38800c080309508c6508004c145680078080125f0263e880546b2d10001e08031d500087c80240815205001d04800c34d9c4000208005bf65d190808a082bf6d00026c802210261800e613e404003c4c49b400a006353401080808ecf0020648032025cc000480892fb7000050801c08013070295c88032330c04001e080170f0069f880820f1ecc0014,
  0x77c18005408014d500d870803a0800fad0546e4802a080044501d6888090080048b00c4988050a83758000401ad0000600800f6702c04082480802ae300f310814a0808ec700079c806c080021d038af4805e02a2280038080728f00372881f215eb6c00c0080044501cbc4801c08037df0678fc802408002f908004c70137c501041c858401141878740198371f6c002a0800af3061a808036b0bbf4001c0800e57004b2480300802773001464800c23be8400960813c430015a880020b82bc001008053db003084804e0860e8000608001f700fffc80787e108c000608001c908004cf00fe11004e0840ab900045c8014080107b058a2c80460802e6f002520805a05c46c002408023bf00906c8006af1748002c019f40001c080b6b1002d18804e080049d005e7481e80802ed30014cc80ae08051df0009408334080bd0d0003a8802457d17000cc08003d1007128808c0800727004960801c08004b100a938806c,
  0x12e88c00680801ec50072ac80109fd6d400020800f470050d8824c080b60024c557218001808003290fe8288046080028308003e5020a25003808062a5001fe4802208004ff730968802a0f807c0018080c3e300039c801808001b10baf3c805c08013690041e4804c09decc00661b8a18001e09bf36700000c80620203c800461eb70c00cc08005e7052f2c803008227a500006c804208006a30204c0801408069df0068988006080153d0285bc816e080028d08002ab0109f100f4080049d0bb428863ed93054001c240cfc0066232848005005b3a80060080024b066388801e0800de500324480160800be100d200800c025038001a08020c0006080016f08001cf0299f9002835ad38001e316e6c006e02bdc0007208034af02c084801e0804c1500fd6080247a27f8007608010a339f87c801e0f855000267d9ac400367f49a800185b75d80010080006d02a9488038,
  0x80044300504480c402322c036e0a216fb0000108024081365b0009b88004080038f011e208030053340026630902c0006055d48000408001330fb820807e08000df0adcdc80140800dfd006c5c8022080d9250003a88012088003500006c80382cc9bc002470c51400061e901000520800f6b01169480120800443278b9880689f8708005e0fa134000c0800c31004efc844c080064d1b2f24803a08002b302bed8802008024d900674880640ace90004a080040f05d4fc80040800617dd29a4803e081888d0002a8801804cc8800d008006df0229388204b29320016e0cea8400ae0801675003f18801a0800cc71e00ac80220800277242eb0800208043ed043454803c081ebbf00035c80549569b4004208180410025a8800c080013d080030503f47100482f19e000785a3290002e080038b0302dc80844b897c006e08007dbd7741084600800301d3ca10809c080349d0047288020080c6230020f88046,
  0x84b61900024c800e0819bad0000e0802808015c5001d7080aa04fba4008408038a700d22c81a203aa1002a60800665c821348270beb2dc00620ec500004e080009d08001371475e500300803b45005dc48010080f233000e7c803008001191a6e14804e084971500016880200b5138001009f6cfd000018800208029ed00071c80040800eef39b5ec8032548d58004c080006d0a4880803e035b54003c08001a38b294c800608048b9001d80801807a27001ec0400a8020e08000610e883c84140466d4002603cf5800280800f4f00dfc880480806377001e488018032628000608092d5002e8c803208b8f9300006880ae08005fb393d0480180a7d7c005238c2980044080079d003e50803ca4f428000a0811bfd000c3c81700803551000dac816833d754001c5ab544009c219aa40056080004908000ef052829005808173ed0023888050080067f050f38800a09622fb00000c80147737d4003c,
  0x8002955fdf24803007a85c001a048568002e0800af106eea4801802340c00560803e2303bf9086cc5fcba800f6080006508000831c406d002208002e7119058818608006530c17c4801e08000c730c2408008080d1bd001d508006080836f001114805e0808c89002358804e01c5fc002044ca94002e0806673005070803621c69c00200800dff0033948012080148d026e60803408004270a9f088060081b875001ab8801e08015052ad2e4805038d4fc0016080e5a3006f30801e08003d1058eb480246de744007a0803afd012278804807476806f40bf94000b6cb449c00360802c81007018804c08005cb010d7080aeb39b140018088130500006c807e6f0378014009c2d8001808016070332f8801c080002b053ca080140885f31000028803615a87c0006080006bc063408058085c6e9000090800c0800c7301d6288002080975b004c9480826875d0004e0800301005e74804e01b7f8001e,
  0x8034ff0282a480c4037dac005c080307d0005748046080903b0004c88362166b9400160824d630000788026080160f002f24804c0f05c402120a6f7c500001080e20806f3d003c3c802a08003a96e7258802a1a99dc0024080008b080015102ccf5002008032ad02c89c804608188ef000510800c426d98009608018df00408c80aa0807b2b00aec8804c080016708002ab01392100083eed30008408a0bf100002880700802da901a6e8802a08003f1080040f0110f500680804ee900040480100812afd00414c8036081a0a7000198802c080c83f000b60801e1d966c00a208036b90097a080b21cba1402ba080224f000ed882da08210eb0000b480fc0b0bd400f60de0f000aa21e8ac000c084e46100008c8004080016100bc94802c024664005a0811bf10013f0800608008dd118bbc8024080c0d90001cc802a080fd5500033880a8080341b006b0880221ffa9400440800359012524809408008514cf6bc8014080046900463c803a080078d1461488006,
  0x8009f70060e8806c08079af000b9080049152280014081cc49000080805409091b100005880340bf130001e1459ec00320d3310001e080a5a900094c803c08001750ce144808a081b9eb0000b8807c064290003e022c94006a0800a9f060cc080f80801885001c10804601e39c009c079c44007e82695000e006ead0002408029a70dde78804e08106730001dc80280800871037be4808c089428f0000a4814408009d900f19c8316080013708008ad00ca5100ec8db57801c208128bf00230c806639a05800120800337385bc480640800ef900368480180831699000534800608000294b4200801a0892a7d000034803a0800fb3018198801e08003550084b48242080136900c87880a2080155f02c88480100800a1f001884800e05f8b8000c04fd0000100800653935ee0803c05cc880054023040000e04bc0400160815391001248803642be14001808085a900b01c804a37e1e8011a,
  0x802a89000590813808002dd00b6c0806050000028479e8c0dc6f13c800fe1ba9fc0004080009d08005fb02118d0096211e78000608000430660848018080c9df0017f480360402300032082bb550000d480a2cacd7800100800a63842628802c08397b10000b080185160e00028083110b0001b080361da0e4007401c4b4002808006cd31283480240851ce50002dc80420803cd1000960809e0993ec02020800bf50289e0817c8e6fd803a8080ef1b002bb880960f671c000c080325900cc4c801c0a305e500000c8024bf8104001e0804c2103b4188014080017b01d9b080d608072cd000e34801e08001cd021d38802a180000d5f9f4c806c1ba6a4002a0800f2900106880440807c07010240804604821c004a08c956b00002080120800a1300391c8096ae5dd0008214d62400260801e49007c008004080068501c1b881aa080094d003a2c80e001ddf4066a080146b0051f08012080254f059a6c8032,
  0x698e000c4080184d005f88810e36929400c25729c802d617859400ba073ec8002e08008290241bc80e608004e109a1f081bc08555430001a880a60e12940018153f540036080c5fb0003308006092a825000024802601bbd8003a0800293411aa4805c08078770004dc804697e84000060809851004e3c80d481fcf400ee02efb0009802698002c83b19300198080018d151bc080080804ded000e3080065d94fc00100800469004e0c804e23e488002c08021970065f0801c8bcc9801bc0d10a0000e081085f000e44801004c884002c06edbc0088080f92500036c803c08001fd00a854816409e5840166021e100050080870002409ef24b000008804e080457f019cb48006a5b9e0002808036050226b080540801e8900bc88804e081c2250000b480481bf6cc00e6b246f000c002377000d808109930002808228,
  0x2e768c000434d55c0032081dec100086080420801ce1005bc4804c05060400301c3d040020cc617c000a025170008c2cca6800d60b58b400960257a002361ae294011a05c3c000820823dfd000204810e01bba004c4080cce900053880580800ef900f07880120800b03002a0c8014080081501a96c80360b4d30000c0800397190ec8802208361610002dc80780803c4f002964802c097aec0042081bfa10011c8801008008594eaf38800e08001a3080025901040d001634206000140b03380046062afc0032080013d01d3a880b201f86c01c40801c3d001aa4841208c8ca100004880ec092da00006080bf7b002524806c0806e290035548058080035500fce481082218740102080050321727880bab36544005008000ad21bb34802a08043bd011d50804614222400201549dc00060e12c80034089e9a10000f0801e080035f008ebc807a,
  0x800223080023308c49d008a1ee43000180800313008460801e01ae2c006c080040f00648c80300808a49007fec803208f9c800341093200030080038b2aed00800208008db00d174810807e4f40072c3957800ca08011390c0e7c828417066c0256080696b003e40813e08000490cacec8014c8d82c005208054a9003078806e6efe34001e01bca0005208033f100342c80421bdfc800da02f2b400f408061c7000354802a1435c800140804f9102f96080540751780018084cd990002488016080031d00ca14801208002f5200478803e084f08500004c804e43e560001608009fd003f6c800806b90c0010080042d0503f4818808000ef080021d012e6d05040803d0d00333481f808045ad00f47c800a08008050e0238802408127330017a080e4027ca8004291f734003c080207d00e3c48042080040f5b5198801208080ad008544802a08000e5292aa08008080a5dd00971080580800371621ba0804a,
  0x370940096083355100017880760800347017c64807a63eb4800646852c000c6080122300111c800e0800557389a988166087052f000024803208a4bcf000098803406cf00001e0a677c0044080521500067481b008067370002b4804008038dd02f5ec8042192c7800560c4964001c427f8c00140491a4000401a64c001498caa402280b254c02bc080763300050480380800a6300c01c8076194388008605704c028808021c702533c800408000fb200a3c80246fd68c0002052cb8002e0801a110708cc801808017bf011064801e3e00400026080025f03c76c800a080007f0800133299be100a40800a1f0753088154110310003201a254006a0800529c70e48802a04497c003212920000460816547002b7482ae93e1380174083a6e1000230805a0803bb9001edc8052080032b033fd880843fd290008028543000604c43500016,
  0x8009fd6c8df0803c0a37e800380813199000278802e080010f02c70c806077fed4000c080d48d004f44801206e550003c0803b890117d8804807bfa80066080da0b0026dc808008339cb0003dc8006080059f0800623002b310016426e04004e08036f7008d4880060801d53002bbc8012047868001a0801247009274800a080075101c0508024080251300d218804227f54c0018098f8bd000024801e0800b6f010a8880540b5c50003e02c1dc003a08000bf01b360802a08000df052fbc8018197d0c000e7b0f40008e086b9e700003c80da0809ab7007a90805214850c01f8058404024c02106c007808045ef006a4480565c9768000c0800515007990806c0809929001a08824a0bcb2c00d2080055d4de8008062446624008209d1b80098c469a80072059ce400541b4e4c002e31f9e0002008001510fafa080180801fb508ff508042083414000c,
  0xaa4470004613356c003c08001915620d4802a071388000808006d903b21880b409c4a0004808001af08569080d008000590c99f080e6080079f00788c80840cee9c037209e386900000880dc0801ec50489c081e605445c002a19eae0000808214c9000d708040061290002608000b503266c80960803cdf0010a880fc0800599003ce0800408003cb005b388068080102507f8088076b5a61c004a081961f000358800405b440001acc4a5400401b570c00cc34302c0132080026b00a770805a080660100d194801802db340008080010108003df016cc50012081e4eb000158801004a3b80032082cfb10000c48012080276b072230802a0298b4022e08029ed000da0835a01ddbc02b202bc2800ae080fe75000344804601bde00024080045d245838800808012d10ae608808e08001eb00945c80f805a7840042a3bf58002e080f4c30007bc801e0800b5d0023a08048,
  0x80011908002cf00f44d00e80803a27005ae480ba2d5e20004207c80c0122081a4fd00009881205f46f805b07a5038005a0800e870012cc807a057df00058080023b0c9de08006080b98d00168c802408072770003fc803c0800251011f1c800e17381800600800c95011c38801616a0340012144c18003208011fb000e7480180801ec10d014480ba08082cf004f6080c0080040f0069e080ca0b1c3c013e08223a5000ab08026023294001208312c50001a0802a06e5b400460d2b4000080902cb5000010803401e9d80008080014b0805d880180de988002a0bab15100000480240801d3504315c8028ba264c0096080364f00dc50822e0800d1f02937c822a144dc0001c1441c800e63ecca4008e080188523412081c808002590834308156080553d034bfc80020800eb7005da0807008000470e4600809629ed1c002c080477d0023d4800609fc6c7000010801e1a99fc0042,
  0x1c8060009c04ab38004a0bdcd35000004800c080446f0005248204cebd1401020241700052080e6e300030c80620822b9d000f6880281d518800600808ad70014b8800647e44c004869f78c003c080ae2b00087c80505c8ed400a289168000220800e5d0cd07480841850c40002080c979000310806c0619b800820801393013ca480ea0800265061380804a68cb64027a8cfcb800c02719c804340800d1f01e0508136033c84001e080010d19462880022c67ec003a0f3ed000209ee750006661ee2c0006080015130b1c880d62f1b04001208da08001a08009f5057b24802e0802ec3021108806e0800e1d6e582c80300805cbd005b4c806a080006d0257288020080109d168488801601d37c00320800757033a58805a02b1140024090bfef00004c800c0de4f400160800295024078802008065ff0009b8806c721840004e,
  0xce67a4000a174ca800660803127004524815e0800463027290802a080dac9000584802a08e6d8001c08150790001b080380800d85039a0080600801f4b04acc0808208012bf0d4d0c802646655006220809a57000b648024084e1c00240800c2f010d04801410ca1400100384b40018081c35b0001bc8018063a2c000c20646c0062222f5800060800607376984800a0903cd900001880540818341000db080e00ce510001c0853263000078803c083240d0001e0819a2e4e9c00a80a6a3c00840800e2706a93c803608009eb2ba738802204382402ae496b68005408052610015208016080032b08003df006b9500180808e150027b4802c082d0590002ec805208290230003488198025fc8001e080631701d874800c08e0d7d00003c802608293090000b880064518ec0006666ca0009a080222b00c41485baa65ec8003408012cd11b650802008078dd0003d080360802cb70083848022,
  0x808bd500594c808a120b580002080893900024480160831c43000048802601efdc001243e90800220954351000024803877d0c4002e0801241042948806208068d1000fbc817a05a23000300800cf1062050804c01c24800360800a6f001614800c08314690001a4800ca4d8ac002a62ab28003c082403d000090804e0800257006bc480780800ac105504480920e44c000d60b27ac00d40802d61003e8480c45bcee40018080cec900180c803233a6f000221618d4002008121430021d4803608140570000e0804208074ab000424801c4d0664001e0805747000918848c0d6d70027c08000e50103f880660e90ac00140dd98c0012c2da40000604ce2c004c0811d4f003da4802a0801bf7066f48800604e54c003e0819b2f000140803c0866e750000288058020928008c080026b18868080ae080011b080013702a825000c04066c004604cc80004a,
  0x80021d079550803c031b08002e08089fb00a7ac801208028f7056058804e4082c4008c0f81ec00283290c4002a080048101074083841da198003808b70800280800edb161bc8802a0800d1300128480140800c7787ffdc80a80808f69000944804c7b84e4008008197b1000e6c82860800cf703070881f408014e70ad560804608149050009b48002081642f000eb0801e35ae6c001e0800b3f007a08801e14797c001eca2920000a080028705669480360870600012cad214001a3bf0980034034da000300801e1703000080320803749019f9c8054086c6cd0000ac803a031380003e01b43c002e0800dd33bd408802005e448000a080040702385c80020800fb30043108012046ab40094100f44000e060f580292066b340296080d6e100026881183b674803680213e80006083c65f00026c805a084148002a08007ed0c49cc801c,
  0x5400400f008018f5000fbc8028027bc4001a08035c3000ff8800408005d501d82080500800761004d0080ba0abc4c013c0870b1f0000b4800c0388d4001408e12c000c080138100437c808a0805cd7000e6880e208022210079bc80c281dfa00006a6c21c0016080064d01ed988032080015b121dbc8076080047f9d7bf8807415221000180822325000d4080160800d2d00ae9c806c08070f9002d548036080010108002dd00fd510014027d28013212a79c06ba08f2f0002808000491af4008032080008b205814801e08000d308000e50506e1001608019ab00096c8006084027f0002e8800c080c70d000870808408f47570000188012080007104c37480267ae25800460800a750065dc806e08001670227b0800c08170ff000d4880401c0488006e080f56b000164801c41cb4400480392ac000801f49c008e0800d3d0013c8801808001991678688014046d30008e080025f006054805a01a5e00008,
  0x14e748004c0800e9b0022b0800c1ef7980044138170002808007eb00276080c0035b200006544f440002080a231005d70802a039194011e197280012c0b6ef8012606b93400aa08019330037a8803a08008ad1c7d848270082f51500063c822e150048000211801c005412b37400220813d8100127880500801d9f00f1d8801c085b52f0000f080440800611002a388130402ee8001e2a3954006e08426610001108010080024161fd10801a081ad1100029c803c01d66c001e0803c8501a228801e5ce1d4000608000c5018ec0803c080118d492ed8806408000c10d188082640808a4f001b488174948a50018cc806b801b6081ce650002f480560c72a0005e08008c3093ce4800242f9a000120800c25014a2c8036524bf000100800371004890806808008ad007720801e0800053035ac4800c4d1914009008015bb0018d480c0080b11f000e748030,
  0x1106040050021e9c004203c5f00018b95ac00006081da9500088480280800a8b19620c807a567470000607ae6c0024081188100097c801c105bc4020407dacc028e08000a70174c0801a080137b000e8480241cf31c0012080999b0005608030257240002a0805b0100fde4809c08028610010c4800c0801dc5013f2480480844d91000164809455332c000c0803bd101623c8020078be4004602fe80002c3a2bf80010080010d0800241017f59006268a464001e080652f00f05880240822ae90001c0800c0800257061c88802808001f308007c900967900904d4fd801684b361801a4359ca003b0085914f00004081da2cd464004c0800dc700132c800e08015c5003bc8802a08001df00ac54807608002d707e438805c0800b03002f20801c1c11d8004e0800049032c1c802a08004fd007d5880262384bc0016080eaeb0009c0803808010851b7430807808008f90189e0809c,
  0x80115f00339c80840aeb1c005408003774189d4805c0803cb5003c6480224365d8001e0800233396e4c801202ed2800060416ac00ae0800cb92234108020a879f0001c0801f0f0023b88030080044300ab18800e080368b00142c804003401400200801f0100139c810608094a5000450829a0807b5500c294819a1bd238029a01ae7c001c08087470143c4801208671800da1fb33400223a4ac000020220ac001004d10c0018090969900002480c608102f50001208042080872b00078c802002321c000c08045f502e67c801eb0aa48000a08089d1000c2480800b3d94001e080013705b978802a080d94f00059c800c0800eed036be4802e3a9e900126313ca4013e23aa08001a2da894000c6e314c0078779da401300801843062c0484140801aad003c8480f208c8c0000c08699cd0000b8808e0800dd3002ba4802c089c8770000348010,
  0x800443003fb4801807baec005631da2001a80800de700549083c0ad53b00002082f1b5000064800c0c4bec0076080028d1b5238806e0804b85002bfc800c08828c00484b7424001e0802f6f000788800a085a1750000e4800e0c3308000c100005905668080040801a03081e28808032a0e8001ca7f1c0002008002e73ec20080122fd1cc00840800e71013dcc802402ceb40096083f46f0001a0803c5b4fd80066080b7cb00026c804e080010d39548080520802cb700756c802642ffb0004c020b38000e08097a500361c804602f130000c080041b074bf8803e16d0ec00e414bff400540cdf34007ccf792c023002488400ea023b6000de030604006ac216900110110b100312080022d023e54800a08005d10af7b880180e1f180012080ab7300a71c8048a95b4c002a75ed00001a100006d10769c8034,
  0x3f375c003e4075a8028812d83800b408006230050f08030080062b7f1ab0804c3c7548001e080006d6088148030080214f026c4c804208004190a0f08802a0801ec100102c806c080060707fa04806608015c5002580803c080059f0f8d18802a07b0b4005a080048b04cb008038028d5002e669d7dc006e08005db5ab1f880cc060cb0006c9dc4780052029304002c1d968c007068d06c002a08001156057d880120894d8900003c80c6546108002a0801c4f05427c803208005cb0ada20801c6bda68002c0800e35003850809401b55801ac0800ad92369b080540808c530029d881d408001a356f68080a20cd75c000a01ea3800062533140036083329b000330801a080924100ae9480180804219016d0c801e080023300f49081180806c31003c6081a4080006d0a31e880480807d330185b880180666d802f4080011b08003d7012871001a080161300256c80120356a8002e,
  0x162790039a08008f500afbc8230022544002e08000110800259166501001e44c5a40002080d06f0080c0807608005957d29ec800603b7d8004a2ef19c000c04cacc001e04b0a0000462cb98002c08053f3033280802420f75801500800053296378807008f66cd00001880b00805453003ec880480800c6102dc088004046440004208000df08003010b6095001e08000c50e10008080080969d0017008108080a3e70009d08006bca98c029435a514027c0801e250054d4813e025958003c0800f9500263080160800f43002c64803c080023b0b6e5c801a08001cd008228800c100120000c0803b710032a8804609f455100000c80a80808eab004cbc804e08000897c92f08030084446100021080181473c00066085fbc001808008330313a48054458ff4000601cb9000c20801ec7003244801e08035bd000d3080820800fb3001b54806c70722c002a0499e0004408052ab009718800a,
  0x80007f08000831293f5004612d818017c090260008203c24c0084b4d9bc003e080006d03f628804c046740004208093b5006ad480b01d2504016008004cf01f674801a0cc5a8000c080235100f05080580461a001440800db7017ec8802a0813627002acc80240800c5b00a62c8036080052f007bf080da01ed1c01420226080140428008001221787c00160801f75020ef8802606439c0078080064d005da480480851c0d00004c80a6080092325053080de080345705610c82549ca27c01740b1a6c003408036f70073d4800c23010c0024086b4350000b4801808001cf0da72480aa083791b0000f8800a0818c9700024c804408001850aa56c80300801f990008d48018080136705922480540d43fc00100840f190000e4807263318003ec249b0800b408f06b5000040801c08007cd22f5d88008080f227001e58804c0800191067260803008024df015300800214c32c0006,
  0x36d2c00de0a4df00062d8ebdc00121b04b80012029b540048080071f1be2ac8066048ae80042231134002e121b48029403d92001580817ed90006b0808408003df0075f88052125ba4002401a664001e080083f010ec0801a0805e7500046480041189bc000203d180002a1a3624000c16c7fc003a3493e0001e0803c9700084c807a053270004c08000b5768108808416707001d608092cb0002b4800c039f7c006004d0e4007208013d9001198871a2305ac0010080025757111c80860804625044d38801e07f04c0076368b20002a01e8c4001204f218000eabfd84002e0803c53014eb080140802065153e4880582e24c8002a08017770017ac804e2f3b0800480809ce90006188044090cd00010080017f08003df01d0d10030206a90000208020e708f074801008003b303f2648044,
  0x8009ef48405c801209edffd0000188048484ff800c266ff3400220801391017c1080b007c5d0000a08034a500087c803203e3f800ac08060df001680806c0800265080028100685901aa0804d8d002e14815c080070924e9dc8204080025f06692483060288780030083064d0008e88032080d81100067c802808108f500245480b60801d710516c88028080038f2055d8801a08003e500691c80660804a1d01074880309b3a8800180801f4900387880064d7c6400cc0802185005cec800a080016f00e73080440803c1101ca488018894c58000a080076d0035c480742964f400780a238c00ae0802b8d016330800608009ad01b79c805ece6bc800380c6bd8000c05a5200016080958f009924806edd7398002809a428004a08010bb000fac801882433c00a8089e8ff00008c800c0ff2ec002403de04000c01a1bc000c080060dc042ec80de9bbf580280081eae50000d8804e,
  0x2140000420807f8d008b4c802a9440180046080d4e10056dc803c08007d3003b64801e10ac58008a0722040014080057700afb481b0cd0a6c03666f8080001c080679100d458803608000ad5b7cf4800e080060d0a09c0804c08011ef2b9068805a0800acf02ea4c80181dbfbc000e080169f038398802e03fe4c007e1f8f90003608666e9000054801a042b900004db36d800de0800f17136974806c0800f4d0017dc805a158460007a09ac7c001205216800603ecb4800a608058a30007bc805c0807969003bcc800c12d0240036045080001608001c100891c81b608002931b21188266080010101c3dc8010085af3b000054806e08056390246e0814e080044900825c804208006d3007200832c2869780108080116f0031e880280801bd9002a1880085476e8007eb39054000401baa4002008dc38100005c804208525d9000230800c0800a9f003b688016,
  0x2eab1c001607b588007ec55254003208e6cbd0000388070080010d62eff8800c096ea000320b5da400060802ccb00101085fe08018ad1441448008080010135b72c80361032f8004617552400540448740128021ae4003608040250025e8804808001cf1bbdb8801c08006f136f0c0801e0800a3d001f8c800e02de48000a083d97b0001d4800208000bf080020b16d65100366340640022051a200096759fb400620800199008e30803a0804ecd016c5c80320a35fed000008815a041ae4004208000131784a0803608001af00ce648018080946d0001d480680800779014c848070080671300033c803c08006df062b8c85a80862c330001c4801608003fd00c06080060950c4000207999000280800e2106048080b6023a94007208005999c2270836a20d51c00920a32e80010082705f0000a880120ca20c000208cd1000180916c0004857ca100018,
  0x80240b035ed4803c080380b0141e4801a08113dd002ad0810c0804c33001c388140080646700024882b6080085916887c81d6080013d0454a0848669cdb4000a927c00000c08011593a94e88024082a6670004208024344a78000808003550ed2a880120803497007db4800a080004305aa50805439c34800501dfd38005a080c43700103c80181b514c0036122d880070081c4bf0000d880ae3bdec4000e1cc0600142081db7f00015c801808029d70039b4800e0800709036950801c08060bb0017e8803208001bb01366481020eef10001e0255f400520802afb005eb082160800af10ead5c84e2053fe0006c58e3080042084dc890003a4800403dca400062754900084081910b002058809808213800243c3df0004c1eb868000e084105d00027480242ee2d40042043210008e0801c7303039c801e08014a1286bd880800876bb3000028800408002dd00a3b08056,
  0x4751403960805395000c9081ec080061706a99880e40808891002a9082a6baa3740014da7334000a080d661000258800c01e5d000320227fc0006080002f08000ad1b37410048080446f0176b0801e28b7fc002a0800aed00d820804c08021f5004c988024367d4000260800517142b74801e042f08008407d9500118080006124c9008044197a38002a0d2a0c004008003714d0d0c80b6087b097000028809604bdfc008214dc78003e1a2bd4008e08002f97456b080f8080009508002ef01df81009c2e75d800cc10f430053842aec0004808154b7001ef0805422a2c8005a120eac017608004251a022880c404e0600006080134301b594804a080ab010079c08040068640001e0909caf000024800e0800af1005d58803a080001d11f9f4800e3d6d4800580800acf003af88008344108001257d69c004608003cb0d8c18802c0800419b4f31080ca,
  0x8007db006694803c035714005e08009f71a40c0803c0dbfa8000e0c4fb400340800527026304813a081591300211080fa45be5c004a02d44800701f0158000e0ff5ec003a182f580098080035f054578804c082b900030d72d10006e080a2d700bec480f4077874039805ff6c01f2080031d0800449015bf9006608055a900160c80700809efb0073a48018080139109873c8036052110001a1e22cc002e186d800018080c6230026d0801a032944001808140dd002254800a020dd80032080220f000efc800408010b1001e54809c0800ce5082c14802a08014b107b2a080084792f000f4083239900019880060800481032b14805a0800773052218800c04ecf0008a0803ab70014ac8060080011bbe0f2c800806b9240042031798005204a22c00bc0302a400462f100000060801ad500149480920800043080011b39229100722560c40028,
  0x266e4000c1e6d64000a100f08003cac938000240800851001ba8800cbfdea0002a5fc0ac002c080075702dbec8070039c9c00020807bfd0055d0802a025654001c0800e171ddc3c802a08057b50301508008343220000a037dc4005a08002ef0a9908801e026ff400428d79c800420801537000aa482a808000a70f3ddc8042b79440015606f1f40046204288000c9ab4500320370db0004608b2fc700008480960f8028006008002510702d880121a57dc00500826a970001dc800684255800120800ec300176c811e0375a8002c080040f004c30809403c70800320800f5b0036c4801606fee80026080019108006b901183d00640803c6b00acbc80c602bc38006e080017f00d54c8250080d8cd0052bc81a40800cb3144aec80444066dc00f40800e4b00107481f24257c0000e080032b007c9480c60815cb50012088012,
  0x80dc6f0003e88094128430001a08000fb014f2480120804a870068c880120800dfd006e3c801e080009702fdc8812403fff0005a0372cc005c08079af00057480ea486e9001441fec6801b0080013d042f38809696061400542fb964005a08005e701c0a0800c0861f390001188028196e78000c08003051916a0804870be700030082dcf70005708032085119f0003a48082341568004e6889a4020a08000b504879881ca0333ec01d808001d384c8f480de08076df002448801a08004b105927c80ea08015b5003f1080100800c610141908020083cfb30000d08088080011507fce0800c05566800a85905c800f20801d710f2314815c0201f4000609825c30000108022080b0cf00546c800e08003fb080060d009e5100a0080358d0007b0806e0a070c03180dfdbc001008015490016bc8020080454901e56c82e208013910010408186080028d52f9cc80220803d0d008df0801208038710006b48014,
  0x80866300063c81320803401008c288020435bc8001e0804f0900074c800c080215f0029448028080518f003d5c8026ca90880100629958000c080014b01fe00800208006530033bc809c080a105002534804808001a50e4944800a2ae9a0000e4037d40022d26840004209c33c0008080abc100d51c8042080005908002090a58f9003608185170005ec808808006df38f97c8066081092b0001e080a4084b68028063ac9801140801b37006090801808135890002408086080245f01879c80d80573c401fc315c8401b0cfda3400080cbbe4002e080023b00e040802a1901f400e4205884001a08003fd003c1080360c589fb000004801808046d3002b3c804c29eefc002c024f4c000c03746c00283e64540026080dd53002f9080241e63c80024080035908006830079a100b8086db170000308294080568d0097088132080062304b504802c1b4bec00060805f090028c08024,
  0x203894002808035e70010bc800602616000660e79e40012054e700014769f58001c09eeb00038398620006a080023b12249c80ea0809bcf0004f8807824b0b80018081509b000b28802a0801d9910d2a4800209f7c00028044fd00044082f87f0004d8803008025d90009f8800a9f6204001e080020b027378802a210c3c000e039ad8008a08000d30207dc8012578a50035208002330f0dd480a8089896f00005483a8094e3bd00000c825e080c2110002d0808c18a858001275e0440028080083f2fdda48002d0d18000300205a00046027684000e0802e7f014458802a4d9c6c004017865c0036080a5e900d2d880140c5e1000240802911001498807e30dfe4007c338034001e0808e910010088006528aa4004a08000490352488004080148d0021f083fc02a8b803b6db0ab4004808004d500eb1c8028,
  0x804fff001408801c9ea240008008006493baec080a2082494f00028481aa9f3f880052085cce300003c800e33ad18001c0b8c50002402cb98000608006830278ac8014162c4400223cddd000420800f950d0be4803608005990f7b00801808008510069308042080076d06ed3c801e24c5d0000214021c00760b5e60000208256b7000a64802808012d10021fc800208004b1bd70a88012080065503c8fc80340800d2d02b89c8134080398b01b72481440bf7eef000004829e0392d000900816cc1002e508078081b1450006008078180004f07065080420801df50506c480180943ec000208017a5085a4880284a9ef8000203886c005a0815d1b002390802e080fadf00045c80b6056d88005e093534032607b9800046048e7c0014080303704c4b4813868276c01aa080013d08002f500e619010808006f1010e9881aa0803a5b00056c804208002ef00ec60806a09996c0068,
  0x33884005e4d496000240800359b165288084080157d0eb410806808e83f1000040801c080a0750030788044080055d01db0080120933d4004c01e8dc00a4080708d0005e48016080015b01d5b080300495900002081f5d90001cc8040088967d00008480f6080004732a000809e023164012c0dcbdc0010080454100036c8036082be6d0004e080d408ce57f00002883a20802ec100c134803a080107904608080480801ad500d89080180804fa900aec08030080028d0164a0805672cbec0072d28210002a0800b1161690c80a8081056700146c804608006a3004f208060bab5e0007e51110400320a3580007c0809749000eb8805003017800220817591001224804e08017d5075cd8806c08001f30234f0803c2272680068cc8f9800a80800a210029188046b902bc00021ff3b8002e196d34000608001fd12a6208024080011b028a2882d20801297013474848a23c5200014,
  0x8e894007c0804d590223748008b75bc40172033db0015c080244d0922c8807208043a5024aec8044087814b0001048058080085101211484b6080402501dcd0804e080669b000234800208001f3080059900e411006a08a51c900003c803e05ad400060033980006608017c900143c80120801d87004ff08042080d469001a5c806008039a704856c808e3e8dd00014025a98002a0813ef10000bc8004080f9a9000174803808012fd01bb6c804e080089b0aefe0803a0800a7b201cb4800e08000c501ae70804c9e4cd80014080055700389080ea09cdadf00001c804208001191ad7b8801e080450500058c801e1e028000309ad6e0005a7f7ffc000604e3a00018d526500072080f1070045f4801602b92000240380b8003e09233c003007fea4000c08000ad080017b020735002e296688008402b980003e080300d000e0c8264080074b03a024810e080850900416082d6080083f0048bc806c,
  0x800ab50020d4803a020970001a40ee7404740c50d40252075410006a0800185021fe4803208005271a2f88800c0aa3c000640481980048080119b0621488006080069d35b47c802a1d93b800124ec42c002a080061700af50800228bdb4000c81922c016c081fd5f0005f480aa08012410e6d08802a08020c303b894801608230800080800481004768802201ab5c000e0800d21003e48805208006ad3818dc80a208072fd00243081680800347073fe0807427abb8056a0802dc7002714807e032de8000c111fd000160803581001ac48078080026902bf14801e08007551399c88062082e8a900020c8060080657100065c804013e09c004408016191eccc4801c03cc0c00380800fa3082e2c800608015172b1c68802808001753ab0d8800c08002a12eff50800c080204d000b58802406dbf000320811d6500431c8040080b4e3004cec812001e15c0014038b840024,
  0x800f0d0011d880842fd9400012081114700038c801208008db00354882825fc7f404bc5cb04c0058080145901a37c8120080003d080021d257fc500143ea92c000c46ccdc0042830a88008808001250204a880123c4e3c000626962800320854fc1000034801008000c70235bc80600800b570035ac8014078dfc00d008571c003608004a30293d0800c0800da300fe2880740749f000840d463800760800557048a44819a08000df0656a880900802f570029088012080e16d000314803408011c5004b6c827c01e1a4037a05dc500030084701500017080640820b6f0000a880188926f80024080510b010470800e2e861c000c08136330001c4803a18fa68001e1772ac000832c594005e08000e3038d00810401abb8000a080016710ea44800e106c2800a008065390043688092026b3400b43287bc01ae0828ac500042080066817bc0068,
  0x800cf104cfbc80846f6f6c0018080356500048c800e020d40000614e73c0096080a7c900050880060800bfb00530c804eb9cde0000c08006110ed3c880540996d2300002080ae08014e7008f3c804c2e2bf40024191f7c00f008039790027248032080157f2b75a080a0080026b2419e0804e080021d00decc80c208003f5077bc08006084c61f00004c805a08006a346ae00801608018e501f4dc80cc08f6067000024809205a118025c080059f5ebf6085002560a0001208007e1006ddc802e122a6000180800b4713cfb08042760c44002a3207a8011a38c3ac00020373a00058080017b01e1508030a57170004438112800720804e6700aa2c8078dbb96c00520801c810008d0801e080d1e30010748060047d240018080406d01c71c8012080175d09864080560804db103d69c8016461298001408003b34b35c0805408040eb003ce88004080089f00c270805c0561f80048,
  0x37cae800840594c000080a21e9900001080700803b21002850803008009a95651708002080972b0071d4803608020ff01cd00803008047ed0044608024027db8001008019490172f8801408e60ed000010801e08dd5c300007480780800593003cec808a0aa3f00010381810003608122ad00033c809edce30800b808002a1313b1882ac1b0b40001a0804c0d0004b4806008004191d095c80a2080024102abf884443e8e8000600857b5f0001408016080e0f300600c806e08000c1080014b016d39001c0801c99007f80802a080163901dcdc80240800a7508741480420da5e0001e080529d00093c8054080eb6f0001d4802c0240c400065ab28800f0085079d0001288016080060d02cc04804e913b3000184e36c00020037900006c08022750096f880a001ec48006e0ed9c40076198a20003e0577fc003a0800e4b279b10806c0813b2f003e2883d804bc180384080079f0f5b208006,
  0x8072cb002d00800c0815e45000108802608000d308001fd1bd6550018080f82d0063f4803a0efdd80012081f9bd0006cc802a79368000b408031ff029628812c080082300ef4081a00833edd00008080c00800a61001900800c080876b00c478802e01a1b4000e0c5110001c632478018635a44400d2080010d05d9a8840e08013df0250ec8074080169f000b748046080128f1bfe888008506be800060a2a9c004203bbb80006ae38b40012080df73000638802a08f909b000014801e10803800b40805f47000b908072082d2c300046c803a0dfa880012082571b000fb48048026fdc003e0800dc95a987880240801aad00122080d6080009508002f505583d017603dfd80018118ef8000ab3763c00140800e4b0020a480160801e2b0021f08006059f4c00aa08000b30800329027dd1017408c534500003881cc082df9d000270801a08181d50008548004080018d23840484f8080187f00467480909ada9c001e,
  0x8172390000ac801809144f300001c805a0de578002a0966a4004e080163d000b98800a02418c00724a3250008a5e833c004a087e45b000038808a2fefb40082080295d043650813431544802501fc608015e0c265c00a60825595000060800e0803509004e648006081643f0014a88016080036da01b448014080008b080009502c9fd00b2080014b76ab808038080007f0408b080fab9dd74009608301c300015080f00800233080068300d231001a1c38c4001c08002a508003b900d44d006601f15800bc36ac60001e0800d3f0085dc809a080a04f001050805a5149d40008080095f082c1c803c043bac00fa08006c5125ac083980800655032050801202ed8c001e02f6f0011402be8801780800c31589a58801e080a0010014dc802c05669c0018020b3c000a0800427270fc0803208004d595c20480482c944401980b7dfc004208001b7444e38800a17b4940042,
  0x4075c800020802353004c7c801e08058ab000e388018080694f000728808208014b1002ba4835c0803ec3006764809a08054f70003d88066057bac003c080024bb09dfc8096723288000e0b1ab4009008007b5032be480462098e000740da8880042080280303b81c800a080085f002b208002499504001e07f960000c09c0e8004e0802c090009dc806a030d9801fa0426d4019e1e52880010080c2030018788044080028d3f4180804609477fd00000c805a028bc0001a369ae40052080071f3cee98800c08aff00014022dc8004ec1e6ac005e0454b000ec02c58804f82dc128002e817944005c13e73c00ee78b0e800ae0808d410003b4800608005b3015c90802a08009a9001fa480120803a79011e9880500800277016a38802a08013930b4f8c8004053ff400560809c4d0016d0805e05165401c28d32d000aa,
  0x1007e8009e2b716400342ffae4004808001eb1205c4805a08052db000510800608008e10655bc8054080102b0324cc800203f508002e08001252437a4802a18e208000605955c00d2084d4f70000488048081189d0020588008261f580004047a30004208058c10135fc8296d721c001683fc730008a080148d0025c480420802be7000ff8813e02e17400160259b000300dfe9000300801b3100267080d47643d802f408037610005e0800a218ea400360649e00024260c8800180814fef000198801e01f1ac002608012230208a0800a41d4bc001e050730008c6d517800520814bd30002c480ba023ee0000e38fb0400101971b404020805beb00576080080ea6b00006081b697001fac800a1156b000200800305005c308012080715f01a714803c0a5034009a08012c109ab60806202757400b2,
  0x10d250001808009efc05400803008000bf0b8ce0809e08001af008464805212cb40004e080051b00adf4803208000b30398c08054a94e48000c296000002272c21c0020089c9d300008c805a080006d080008b80c61900185ab40800d024f528023c1ceb8000cc0803a6d0322b8816c08000e30549f081a40803f650516d880fc01a610006e0808dd90005a4802202a510002408005ad55918880080806d7b001c28804632c13c00080a22163000014803c293d1c00c60801ab9000b3880727b949c005a080a70f000b20802e09b0040048080452b001d4c80b4080475d00bacc801411551c00a2080f60002e04d754003e86d4b8003c7c9930005a080320900085c8258080059f09e5ac80ea080440b0029a8826a069d9401b6080994900cb48805ea26abc0008064b4c013208010e700678880405831e8003c0821a3100021080600800e9b0a2ff0800c,
  0x808f65001808811204556400ea28341004bc081131d0006a8809c080003b0e31c080cc080044f557568801408004bd046b8080600804e95001f40801e05d73c006c080585b00172c800a08008511d7d08800e02555c00120d9288004805f2d8002a05036c021c080041bc2c704804e08019930f896080060804b3100037c801654373800260814c2d0000ec8028082515f00024c80360872a0000212926c007c0804e9100c834800208000b511dbe080300801877023b0080226f8814017c08021b50503bc83480538e4000620eb2800f60827f2b0004b4810008000c108003a9047965003005a63c001e206820006008000a321522080120bb02c004802211c00180809f37006f848024080008335595c80ec080726700aec4803007964c006a4631b8001808000a7212358803e0800265008ee4807c0811555000174801e0806c910004c8806049fae8005a080a247001af48012,
  0x71d6840066080038f095b68816e08001b70a5a8c830e085391b0000d0800a080143300d3bc80141b7a4400f60d5308000408ea400020080008b0a7600800608008830dd89c802a08083510013a0804e08044ab00123480340800313080061700663d00ec08037c90013cc80480814d79000ab4803c0afe4c0174080051b003464801c0800c89020814801229cbc800380802f83061fd8804265c5ac000434590c00b0765df4010c080550d027b9480e602379800340a299000b402a738009008023e301147881e8045b08006c080e0b70006e080400802b3101f1a08054080010f080028301ffc9004a319db4007e062d08008808dbb8004ad8905c00240ad324011209eb9ef000018806820468800640e3c40005a080462703342c80560d406000040a5198001a080083348fa348088087f80b0000cc81080800c070022d48002040d8000780304d00054,
  0x80033b25e018800e0518bc0006080003d1a9f00804e84ab74001e3d7f68001e080de7d0001ac81780802b3d05eeb481280800511013bdc808e0dffb0003208139d50000c481422d1d5801f423e3c000ea080274d0f8b04803404d81400361912c8003c083d71d00006080544e610800360800737002f34804208b42b1000048801a080dd7d00010c80120488b00028027ae0003e0800943005054809a0809b1700033080022d11e4000cc3438405e271e270001608011e702f5bc8050080163d0f04c4805e02adf8000601a784002c080179b00244c8024080003b0dfb4c801c081316f0038c4803c10196400600800647936d5c81f417043400060800335033428805231ea14007418e3fc002803addc005012e20c00040800c0b0429cc804408ff12b0000148016a1790000e408004279e482880ae0ccd2c01500802ce909261c8084,
  0x8115ff000c88800c080089f10f930804e834934003446bbac000e080586f00257080520800ac12e7a0c80c60801f9d004200807e0800b6f0046ec8008080055d006a3480426d0f90009008255430000708142080ed9500212480ae080cd4900033083c2082ce3f000064811208003cb003d98803c08043e7049410801808000c10406208056080299b000c64801e0293f80030080007127c0f88058084d7d7000078800204e40c001e08032cb026758807e0801271001f6480ca08001910227b88026080086915eda480180e380c00a0082533900006c8030580b24005a080b281001ba8805053acc80076114a5c006013ca4c009e036e00019c0824cd700091881440800d8d0140408056080838f00efd480600a43bc00fc0a4e0400b214b248006608420f10000548096025c80005a3cc714001a088ef2d0000388006b1cf040042089e3b7000028803a0803e2900125482e40328240052,
  0x8144850003488012080e7910026dc80b008e747f000044807c08012df00bebc80140801fbb0ca22c80180800a9300589c806a08220450013e0800c080017f21c2588050363d2800122fbc3400700801a8718aefc80269cb8480022590a0c00380914140066086cd6f000028801c08015cd001020800608b731100008480320800ab50aaf3080a80934ec9000020806a0800071023a5480a408041cb00067481545d812400780800bb9007b2480740806db700029c813065880c001a0cfd3004e4140c580078080175d00412880300808cc5000558801a08084ef000e54803c08059db019fcc80960874c0001202ae4400760800abd17c19080020466dc010c08002390d9e548026b7a538003402b02000200d9360004608013810c37d480200800907003a4c8022080012592bd70801808018c10043e08044080010d17bbc880a008000ad4057688020a3395800240800095089ed0802267ad840032,
  0xb0b6d0017a08000df01f57c802208899801022bae74028808078e500a1f48036084c6430000a88054080085f06c870801e02ae34000e267958000c0801b3b06e080801cb23f08001ad55224001edb4148004208d7640030080108700201481060806d930003d881d0080047f00d1c8800c080260f0327d0801e080925700094c80581bb8bc00540fe2ec0350080015b06dfc4812608000e9080027700fc11009408000293c1ed881ac0800301009fb0801e11d154001c08009850069e4805613163000065ab39c00900800fa111522c80880800647184fd4800e5ca068000a02b5b4004e08006a30026b8801a0803c290007b4800c081230b00053c80220802275006ca8804208009f7035bec800c03189c006c0800df30453e48012080008908001b1024de1002007e0e00082081def3000e4c8084c400d4052a08022bd0011c082f20809025003eac800c08016070403448002371740001c,
  0x3e5cc002a314840001808010e701ebf08088080103901fe00808c045f38000c08007cf04b1d0805a22f534000c0800b5711c174807e3c8f48025857050803b8080078b07696880200800dbd1e450880d60da2a40006080149f0019b0807e0800cbb002ea4800e0805afb02bd9880360910d3100001c802a158308001c08003fb32076080060802a8b003d8c8030080139d00237c8056080138b2f61e880463f04ec00ea1839d800d28c0ea40032080160701fa608048080a64b000b5080908a9050007ea0282c00542501ec00540800e2f2dbd14825008007b5008e1480440803e1100c5cc8196081b7ed0000908138080605f00456080e014452000e240923c001e1b5b20000e0807faf002bf4802803a9d400564c4938000c4c17500088080015d0c65a0808c100008b1324a8800c083f337000050803a0803d0301cefc8014080578902107c82bc0429240086,
  0x819729000438802a0800f4f0654e4802408002771a049c80660817053001ef0802a082918b0000e4804808313c900075c801208016150753d8802a080d279000864803c080152b0010bc801e080001716b00080ea0822b830000e4808c0397040124191e8c0012080109d0dd088802c0800e870069b0802e4088f4027c4992e4029abccb6800541b85200014080f7b100338880040620d000207481f0006608008690051dc801c4854cc00080800335162acc8006022f7000120d7a040046d4e1a000020801511001b34801e10562000062a66c400a81c5ab40016080043f60e118802c0801f0f000940804e08ada1300001c805a1e39b000f6080a49b00052482023fa08000c60586740156080035b0c7d2881d401e1e000200423a00042336c9400be0bac60002408144910010f8803c0818d750013e0801808606e50001b080680832a110003a08006,
  0x8060ad00138480220ec5b00008080008b0613a0807609096c00147859cc0010080193300d35c801a0800d87003b3880401696c800560814bf100094c8136080064922362084564c4154016a0801777001f60805208192890001148008d406b400841e1d44001226b78000840805d67002d6880d61897d4009808040eb000a64800463bd24000e08008c32c8f1880460804e1d01a6348018dbc3fc005a080359b001fc8807e080637f01ca94807a2a1e58000c08008a50245008042080e2750008ec80040800f4d0a661480920804751003530806053b7f000a05ad710019a08004098a4e1c85f40803581022384801e0803c1700590880360a0684000608015290b9080802408033b90010488040b70fa8004a2bb544003c08001c909cc4c8010080035b019ac4806e0804339002c3080220271a400c8c3e9e4004c080db23001efc802a1ca7f0002a080116900393c8012,
  0x8001cd08006bb00da35005422f05c003c0800e090035c4800608057d10002d0806602427c01fa051d30018caf092800be190be400bc701efc011813880403e608003f1025d788076806e14000e06f64000104501e0003257c5d400101e6eac0060080022d05319c80120801e2b0a84688066080a76b00288c801808006fd0a410c804208030cb000528802c9b2a60001e0f570400120800493017b00805208002b306fe348134b0c0a401723117f001d6080028304f34c801038565c005003a8ac0096080568f00207880a26b42fc03540812ce5001d5c807e08002f511b85080160802197060504800e0619d800c4080015b028140800e088393300004480040801e89131a84800c08010c900120c809e081c7d100069880d8adb958005808000b50946f8805a09f122100000c80da6b878000cac008c4010a024bd800a608238c002c,
  0xa421880008080089b00bf7880060800653054b6c801013b774003c08a9aad0000cc8030080059f003dbc803208100a3002ce0804cb4f108002415de0000080850e870001d0809c07c148003608002a1027244800a080017b00d938805002826800340800281296f10804483a878000c0935a37000010802ed008cc0018080017524f3548038080059302eacc8070120e040032033a10001c080010d2f5b48800808094970026d880060f778400960aba10003054a990002408003a104217880400800161414f48833208000970fbbe4803608000c50b36f880fa0ad2ec027e048c5801ea4283c4000808002bd77c11c806408058d500981c800e0807a570005e080041e325800200ef76800e45c18f000643ff0a8005a036a14009808028610a18c480be080413f018498801408006a10349408034080033701507880300a0ed800020cb984001c,
  0x31750000245ed21800246325f0004e0801f9705a3dc8034081893d0000cc80242c937c006c0842683000054800e51c0b0031208003c709834484320801369002e78801e0800c0b04adc48028cd46ac00440e91c4001c8f11ec001408097c300025480280804dd7004884809608000f1051eb8802c08003f1020ea080c4080028708002f500d7b9000c0c3b400078080099b001d1080080804ecd03bb40803c957e08002e0815cb50007a4801a2b3928007008e1b8002a08012c136a9ec805a0220500006cb837400f869a594000c08008cb01cc64807208002a1025708802405d250003c18d2380016080016708002cf045f6d00620800cb500390880760801709001e0c8050354c5c000a095a78000276e63401120800fef0082e0819834647002600800515003070800a081012d0016bc806e149380001e05107c003680b8b8061608010390063b4802a,
  0x80c6a10041fc81baba35d0003008009853c03908062080125f001e8c80041ead6400540800b47001b84800cab840c003008001e70b78c480140809c350046ac8004080037134e72c802a08002830b46008080,
]

theorem S0 : RSFrame.seg 52999684000000 52999684998182 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100001051410500545441450100551414455151450455541451555551155450555555150455451455455555555550151551555455555555551555555455455555555451454555555555555555555555555555555555554551555555555555555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555551555555455555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999683991808 0x0 D0 7607 = true := by decide +kernel

theorem F : RSFrame.finOK 52999684000000 52999685000000 52999684998182 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100001051410500545441450100551414455151450455541451555551155450555555150455451455455555555550151551555455555555551555555455455555555451454555555555555555555555555555555555554551555555555555555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555551555555455555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999684 * 1000000 ≤ n → n < 52999685 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999684000000 52999683991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999684 <= b) (hhi : b < 52999685) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999684 52999685 RSData.cov b hb hlo hhi
