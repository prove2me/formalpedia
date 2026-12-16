-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999758
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:50:42.600579+00:00
-- url     : https://prove2.me/submissions/4b242f7b-10bc-438d-b506-52b89e60a21b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999758. Every even n in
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
  0x8000b31b2d90800c08015f7000bb880480802a5f0bccb88030080363100142880500a70a8000a04842c002a050340002a9bb9a400540801e1301509c801e0449e8003c08227dd0010b08078296be000540808e2500055880060a437c006e16df30003608002cf01ca2c8678086d04000c17e954000a91f0c8004a54954400281b3c540012080060d0522008024080013706c9488054088a39d000030800c08008150af54880420800329080064100b34d006c01e9cc00020800b570c7088801c0737a0001827a2f0003010001b100ed308012080353b0036e480180c9e0400060801ee30012f0809008f580d000030801e080091d003b7c802422449c000e0802333024710804c08000e90145f8805c13786000820801cb50016bc804833b7540056650a200090080013708001cd02d401001603e55c00080800f59014efc8012d804a0004001c2601614,
  0x8009a9043a7080080800db729c6e080481809d000c4080004305af788264080d211000480805c08179db0000e8803002e688004842ccb80024026750001e0801fd300fd34803c2afb84003a22fa2802e40800e6b2aaa20837ca22da800681fe5980022078a44000e0800b29007c28804608002a553fc04800206a3e8000633a43c0052121ea8000c0371a00012024a7400126f5b0800200811d530021088048080205f051938809c31763000340a6f980012080021d0427d4806808003770078d480ee030768015eb238dc00e4186d84007c71775c0158081ba870005bc82dc0810127003d5480cc0804f8700f36480f00815d450001248028048d74000e08032ed000dd0806a0797c4008a0aa74800080801ead005078805a500f8c00160800c6d004098802a08000e508000f10b5d1d0030080017501be1c802a3b8d700090,
  0x800665372218801209446c004605ae8802000c7058000cb421500046080f89f001a648030080023b016e24809607c5180206080cff1000604812608092ab002140825e0800f6b674c74811a510b50000a0800119080013d01e6e5004e08001b70691e08030370a40002002c6000174080195b001688803c15a120000a402654003009cdec0018080186704bedc804408018c105f5e4802818afd40032080fdc9001b40804c462bb8004808000710a09388062029e94004208028d500eb70800411efc800d4282b20005e08014bd0013bc803008178af000414800cd5b2d4001e5f41b0002604675400dc080089f49f95c800608000650ae4e0800c080009d023e38803e03ed5c021c080015d046f3481a20809cd900159082be026bd4001a08012231221a0800408009f70489d8801e6886a400b044f054002e080298f000ea080720826a1300015c8006,
  0x49a040030080205f0141cc8036026f58009c083ac5d0001e080500800b4701acc0800a092b70700003c804e0805147000330801808000ef036a20803004740000c208000fb08006a101f2c5005a0800a3973965880180cc2d8004602966400f20800115080064d01ffb90136020db400cc413cac009e41600800a80e33c8003c08010c125576083cc0832fcb000308800c02c3f00040080f6eb000c908072080001f1274ac8084080016706e81480a8192a5c00b4064ee400027ff8f8006a08001bbda3f7c801e08027b9000ca8805c080159101ef80804e0803f5900170c80301e3e74009c080108700c04cc0e2210e5800c82c157803be0800029a3baa480cc080963b0037d480a8ab9834005a8bc860000804a230001e29522c019002c274000c08001613c648c80080804ab10291dc80420802065000d288004080615b008c4080200800823002f80806c0e47580018,
  0x2d56002b80800209040bb0802e080001f08005fb0f387d000c095dda500000c800cdd327400620807fcf00556080960800463013c3c806008872400ca025da0001e02ecd4001408015bb001f7c803a02b3c800060801a3502cb2c8024320154003086018400062489b80030054bb8000253b214004009451410000248068080009d30593c805808008ad1c974c801e0808a230053e88048081a5c3000198803c08149a50011a0804208000fb080022d016df500321e9e08014408039bb009cb082ee05cb7c00488f795c007e0800ddb0162888066088d9790000d4805208000f108000fb02bed9003608001df23304c80e0296a5c016e025ed000100802417110a90800e066644005e54877800ba0807633001f5c80200800b29153164805e08002dd06caf880b47572c0006c01ba6800660293340054080006b080d9c802a08001c1131fa0802a8825c4003e08001eb0078108076,
  0x2b25c0004ad724c0026b06eb8002857af08000c13c6200038080150b00c130800608009a900d85c8028044ab4003208007791a2d50801c080fbc300013880800f32c8003601f51c000aae5508000e11fa4c007c08261b900086480480801df900368480120d9d700038080018505350080ea08b2a03000074802a1fab28007c080103d185be0803869ddf0026a08133e70029fc832a080044904290882460206b400603b6a8c001e21d540005408057d30080f8801008268cd000348803613b48c00540d3aac001427737c0040a58f4c000608001eb02f910804201f5b4001808007f714f39480487412c4003c0817671001284800caa8a04008a08088510070f8800801d788004c080146b0013e0805a0e5404001e06753000240800c6105bab880f0be78c800a806220803680819c5500089882c4,
  0xd64f1c01561b0be8000c0815fc500054080300800d8d0b18a08014080013d1430488070048fd800f60800d0f00699c82640800713425694806c064a4c001e038af0000e080c25300013480127221d0001808017d50054e080120808acd000f44801e08004a300a6c080663050140006080375d001d3880540203c0007205261c005e0800977005160810a08001e72bb3a4805a08b76fd000098817252a60401645d8e84005408011c54a467c80105b3a3400ce9bffc8000c0ef110003408020a10006d8801e23c04c000e391b5000240ad888004c08411bb0002d08230081e6b900019080fa080025f08002dd006cfd00e0080570700cbe4800a0807489000288804e08015f70030e4802603520000223cf06c0024088051f00003c803e080031300b2588060544c5801c60803761000cb481f40807669005a2c8280080786d00168c800ca794fc0038081152d0000dc8030,
  0x855481000300803013e2a0005002440000280800d3d05dcf08020080003d31f570816e0831f4f0000f481c8a9661c0076080285b00dff880241000011a81f50c066081d6bf001be4803620a3d800cc08000890800355072901003e08004ff0c081480760897ddb0000188060080010db2b34880f0099fe1d00001883c85f65a8004c080016f5c5e30803c0801f0d004c98800e02bdfc001c080cc190026ac800e0a5f013000008801e0800355bc510c8078043b8c003aa15f98008c082b51900007081420800ed500e16c80600815503002094801e0800cf70089d0800e0240bc0012099ad0002a080595d0008b4810208002655439c8801e0346b4026a0805219003598803408015370064e080021fe02c0054080059570befc80220800dd5003450805630962c002808a91ab0000248002148ed0005e12897c000e08011270a5908847e307bb400180800e3500c534803c0512dc00d40801b9d07159c8004,
  0xa750a4006e081ce8b0002d880ee08003cb57c45c80c808430eb000064803a12f9d8000edddba400780800e7500625480420850ca50001a880e80839c530000788054c438f000f80800b7b58b86080826ff3cc018e47a7c002520801069064bbc80580813c010001d4803210aea8000a05a5940014a06294004e069d70002207a034007e19e8d0000c080015108002cf01828900420800f0b02b29c81881f6f6c000a080050303525080a883ad20002a080007f12f444c0300800209080035f00a825008c08003d1005da480ae081e03100024880240800a3d1796b082467fe00401c608d6d4500001880067076dc00a208b458001a0801849002a7c804c0806011001e24802c0806139003ab480160800397b68398807208182c500270c8044023f9c004c028c2c0056080e94b00024881c8080045d9274a8811a08000ef08003df017bcd010ec5c6d800de25048400220361080054,
  0x11631000181f94a0004208072d70009b48002080115f02e748805a1fdf9c002a08ea32500001080240805c6f0003c880520802cad0401dc802a080380b002970806eac2004001c0966cc008a0801b470636d880560396dc009008020e30021a4801e08019b1221f6080060749fc020e0800649977598805c0800755dc54408168bb0f1001f2127a8c03600808fb9007f3480220800b5100790880360cef34007803495c00020800c95051e18801c08000830b4390801201b42c006808026590026548054b1d78c004c081636d0009e4803c06ae54003c0796740018080122307647c801a0406e80042080421902cbdc812c0810c3d0001cc815c080064902ee7c802232ab100030080862f002490805409bc88001274454c0030177ec4001262136000241843c80008080023b080038b0147890064032940000cb29b18005a14112c0030,
  0xc68f1c01080800f31000f0c80060815dbd002598806008000a37c00c8803c08011630d0440805008003df006f208006080135d0076348090080475d00ce5c801c32ae040012080625300b4788080142388001e8b605400060803745000670804208009f73c9efc800a3f568800080801085011db8803c080a3550021b0818c02f33802ee0806a91009734813c10000c5075e048122080690100a78080a20805bf30035748046033330028a0815fa700020c803a0800e35001518800c086cd6f000030801e080422300a0a4800c9c962400560ae79000181b8ba000360e03b4000408023c90009548008080109d0017fc80160806ccb0007508006033bac003e02faf8001c080026908002ef045091001808029c3042fc080560818df70013cc81540cda04037e080296500105081e608dbdc0234028f5c005053f17c000608006f70af610801808007370e2ca0803008003b3063380800408011ef20a7688054,
  0x80023b0254b880365be0fc0060080619100102c800e0297800006080030526b04c801e0bb55800280800fef0868f8804408063430012e0803441692800440a585f900001080101e55b0002c136178009616f744006a08046130003a880180a1a48009008001af0800593010cf900780e0988004403c55000228220b40018080335b02d804801e08000bf02e98080e0080017f00a9c088b6080097100b10c8006083e6dd0001c8805c0819c37001e508054c294280006080032bb80844801e08c5a5b0000a0801e080015d0800377014e25000c08001190190cc803a1698d8001208006a10026dc800c082a8b700047480aa0265e8000c49ee50000a08004c101422c8014035b6c002a0801091022520801c0800f7f05cc288008080f1ed000208803a0800eef002124802a0800d3f021390809008002830111f080180a9a4000660865740158a0d704004c06d0ec01527f062804ba,
  0x80038f03785c804e39dfc000fc02e298001c0800869009270807e30b49c013e1080180020040238002e367554001409c004000a065f40002c080d9eb00153880100800313105888806c08006230051f0801a61933c00180800eb700b084803c05ae0c00d20804a8f018d70834e0255ac0484080202702a9cc8020080b50d000b44801e10000fb070f10801c085a3e50000788026052b64004008012bf0a917c80422efb78001a043cac004c08149db00012c810e02d96000680801f9104f030810c03dc08001a9bb93400040407dc004e0801ad7024ea0806ca93038010e57912c004a030c9800241ed6300004043428001a080002b0800061132ae500100800f17114dbc804410a984001c08006bb099804808c080071313ad44814202cfe801be08023b10113fc849e0800581008b60807808000bf027790811a0800d2b00d2c4803a,
  0x80ed65000da481820803037025ab0801e286e5c000c2d571c012c0b3c5400cc0e6714007e0800bf537faf08054242878003a081bbd70002dc80080343b400fc494354014808010bb00317481387c85340032076e380034080013902c9a08060023be0000c056b9800c00800599008988806808087c70001a8800c0864bc10000a080160e8d1c01b8032a4c02fe38f988015e096aac0024042e6c003602bd380034106170005a087e4570000b4803003e664006e08002337676c0800a08010e7006ec480b6080572300c44080660807c4900029c803c172db4001207f5f8002a879b5c0046095f2ef000018801e07284c005a0800277079e4881b80827dab000bc8828008e48800c00807dd50120d880680421780066046f3c000a081e38b0001688036080065b00c7d480120800de70d3f9880500aaa38022e,
  0x83681500004c8054080074b0117348006080f8ff0000f88036080e63f00397c805202e24800e008010bb00dd98803671178400240a19cc006a0801a690f960084800800c0b012f00854e080048101d3e480182d220c0006051608000408c3a000060802fc3000654803c08043cf0003fc8014b064a400400801f0d00498c801208002690b18108014425878001c08006fd7ef630804408002cf0238188018056818003a08013f90ca8b480b61ff808001e21f424006419014c005c96bce4009a2d3ac800a408009e30629e0805a080033b0587d4810c0806fbb005d8481560b1588003e0801f9d000cd48058445d4c013e1f06800080080010d2b148083ac0801343002d1880d404a38000282123700002080c1490004fc802424e36c005a080065302cf50802208124870000cc801e080732b0014d0803c0802ba901a7a8809c0800a7b2bd700802a080b56f00030c800c,
  0x8000b501dae88036021b0c003c020df4009c57b38c00460804b85000de080020391840012080252700c178800408000590f6570804801c320009e5625f4006a14445000500825417000a908040d33d70002a33d02c001e4639e00018080009508001a3082e31000e080249b0031848046080033b16543880444c6d000048080048101e5b0801008366e30007b080de2763fc005435adec030c08000171f4964c0e40835ed90000e484ce028ef0001408001a50937e880a8c1ed28000c05f420003a080470f007f44802ab36778006c080017f0099c08062066d9c000408003a10089f48006080008b02710880200577d800e4081bd7b000f2080360757f4001010907400320878b000360786bc00120800d0110d420802a04b4dc001c03717c00080802185002bb4802a917210003c0725d8002a01c2bc000c,
  0x1c89dc010e85363000160801997041a9c8014bea95400100803cf1035454802c0337cc001c2b30a4003c01cd7c00120809f950028b0801408086410002188040108eb80006080015102568c803c027c6c00a2034da002c608498790002bc80fc08a90f300001c80104c62540050342b84000c08036f700042480a8080101f2db6fc83100248dc006c0eb3d40012080089f031728803c1696e000060faaf4003608012291e2e98800e08035a1000a0480100809e17007f7480140801c2d00241c800c0800167080044900adfd00e430570400b4070bdc003c080326b001d5c809a919cb000380544a00070080f9a9000b40802a021edc00b6080042511b400809a5a69e400200930b71000014801c0803e6301c5e48036081c5e90017888044164fe000585298f000a413d7b80046232704001208046a90066a880360649bc0662,
  0x8001190241d082aa0803b8900357c81100880dc10000bc805a081ff19000a8880040801613025740800e6d106c002a0787700028080755f003f00800e0801145001084802a080013902b9d0805e03bdb40008039afc00840efd2c00040f3fb400060800b89003b28807e08217c100030c80e001db94002e08016450266108026080dc51004b4c8082080025f011dc080320811489000e448040080e1ad0002dc820408037010044c485a63c577800a8130608004227486c001408005570c2ee48034a5029400ae0284580008080405d003c58802408008a55b41b0800c02c8580064d91610000e3468d4005e01b2e8003203940c0054100016f045cac80420694b800240806c830010a0805808ad38f000030800208032c905d02c807e08018ad0671b081720800e27008e4482de0cb8f000304414f0003408033d3020fb8811c080abaf0001d083c00800eef003a9080a2,
  0x800f0b498ae0806e261c04000a0801d7b010d10808c088893d0001188022080029500aaac80620e039000340802b330006a8802c01f97000960812c6b000674813878ed9400f0083346f000064813e23bf5800de088e24d00008c800408008690058a4804e0940c800661032b4003608025e1001500801897fa10004e0801f390087b481f4080226700071c825808029e302a65c801c083b5c000e08001c1008218800c0ab2b000640800313009fa8800608111400360ef1900008081c277000ce0800a0800f250734948024080222106e304802a08005db7e4d70803e3dbf140028080f4a900069c801e71a46800a2854ab4009e0b2b080078080003d08000e3158e1940a60452ac002a080029505bc9880fe0f24ec0012407768001608006a3004cec804e080644300255080780830eb300024080843e3568000608000a708001b12eb24d00f80dfa54006a0800097b4d5d883bc,
  0x5adfec04bc0335f4001e0800b510d8b58802a0800d4f007cbc80f816a47c0040080143b0088ec802608043b501df78803c0928ca1000010800c5d2f98001c210d2000144ca1e800420e965c005a0813f3f001d008036081d405000f74803c08bf3c02940804e05000e5c80487250bc0010156ef40032081c8f50004608034080031d021528800608000ad0bb1dc806e9b8db0009a0803fbf010f5c800cdc2624001a02c0b0003a39648c0038080229d04eed48312080366b0088b883ba08b22a10000bc80b403ed7c004229c4f80022080024b080038b00d705001201bb4000240801ca3002568800c0800709006720801eadcc1c003e076768008a20ddfc007c080008302a62480d20802fa5026568809c080b8f90003c0808a88428c000e061d900010080624102757080021438540004080084100596480122deac0001e0800de5001c448012,
  0x8124bd0005d880be080035503b79c807a0800b2300141880a807e86800700801b251cbb5880600875091000078812608008330abec4800e06a690005215c354002011581c0030080059f008854804e0436d0001608003974417a4803c08007eb1401cc8018077c94003008016ed001f8c803c04350c00320829c15000680801c0aa208040a0812227000d64803608002390ae0e880b822a9b803e623b9dc00d601d160000eb16974002e080136704a86880300800c730dc878803c04f050001203c30c001219e468008c08049e10013f0809c082150f001058804208004690037b4801c0f0084000e080010d0ca360800a0802e85001efc80200801ec7006bfc8042080083f64895880120800f3100fa34802406def4001208005cb00ffb880c408004070ec010803c0801087004cf881e20c3dac001c0802e0700351c80140fa60c0018564c4c004608009d9007c9880f6,
  0x259ac007e023ff80018024668001607aae4000c0288cc00560804e3d0010a8801002e1b800ae0815a5b002ebc800292f15801b0089903d0000688046150d8c0012089aa800020481640052080021dabe40080360d653c0014233984004608001cd30c120803810f430004c08242b3000078802a080049d3560f481b6080045d01d26882d8080026b077548816e08009e30979548006080008b032c80806c0527f8005e080c7a500020480240813cbb000864800202846001421621740084080832d003864808a0807f5b00270080d20801a7b00129c801a080f67f00344880060810a71000e5c802e08000fb116ac080020842e4003a0800b7b00a75880d2080008b080021d0e76e5001e06c6d8000e2e8ebc004e08004436c48b0804208003a9020cbc807008019ab0033cc806e0c30500388110160008a08067c00f86c83740078d4e964011a,
  0x80061f480b5880240801a210086d0800640b384005c08008c303373c8196080094da499a0802a08005c90c0b34802c08000a308d82c807207cbb0000408aaf9f0000488062122adc00660a95349000008805a038fec002a08006f71388b0814e08118a90000fc8036024678003c0214500026084733f0004c4801c08008690acfec8074080078b005c0c809608094e7004ce883b209e8a40044dc7014000a02200800061a286c009203176800780800a63001798800c08000350be8a081f2a0fd8400280800335a28f648014080458f014e4c80480c66745000004800a02dc6000500a1440008e4eb55c00d211820000740967a800280801183064b18803e0db67c000a02eed8004e02c40c005a080f86300070880500616e8005a08003b90457f482e608d00b5000018817c01df90024c08004cf0183588172080044f01863c806208026530a2ef0801e,
  0x51d10400cc17a4ec001aa374f8036612342400040817627000144802a080042d1d2fe080480802029057e70800c08004d50c1848800608039a100e7cc80ae081124f002c708012082ceab0003cc80060215a000860800a810430ac802e082d3410002b880aa750c34004c0800a39002fac801a0802fb3004c18807c0860a002d60804adb000fb48030aa703c000c1e6b1c005405e02c001e080ecb9003cd8800e11d8240006288e90005e1d93dc000e12b2d805c801ed68003802619800340801c45000a50801408014bd0024b8801808000e36042688006080040f2de3bc80520802c3501ae08806c365f1000260825e1900031c807e0801a7b005a88809c080305901153080c6080e40100032c800a01a730007e0801d210eb95c800e081f04b0006e8800a080178d0010ec8042089e37b0000c080fe29f4d4034e08011270388e881540813045000a8081620801e891955c480d2,
  0x8038650087d4808208003f107e96080300827a27000180804808007bb07c1d080140802c59005f48803c94873000402984100018089a600026080326f0007948072080031d010330823e187d34011a08000614815c080de080280700393c806e54a658001208c184100008c8054036bfc002289ee48008447d6f000020800e8f00691c803c08002230393ec80de0825ec50000e880120214b4003c08275d10000948024082d275000a04808ed1e368006625841401880b4e3c00be0800af10055808024080143b01c36880540872d1f000030809c4a1f78000e080005308000c705ba9d017a0800a9701454881b6191c5c015c073084003ca6300400042dc18c00660800c6d0360488096080f2b100485480300255cc00562be0e0002a08000ad01705c8174081c73b0005a480120800fef08f8408004081b407001908803c082bd170000c080720ea1a4000608000f11f9ef0801e,
  0x804fa5000ccc83d208000d350fcb8804e080069d00b004830c080615b00594c80023ca300006a0800cb901478480200f1054000c3eaebc000611e5280052086adf900003c801ec3061800262949f4007014a5dc0036954ab000680800517703e80802219fbb400922fccf8000c080020900b90080540273b8001e0802467001f1c80100855da50000b480180800329008ea48080080f17b000c74802401fa0c00f6080e5a500029882e20801525000c3480fa0800c834689608026080095f050b048034055e540008080273700094c80ac0802063003c9c806208034af00500080a2080071301a83c81b0062c2c004e08001b139e6c08016321bac00ba0808d0b0001e0800c080002511ed2880a8080763f00dbd8806c0829a3d0004e0805a0801a05000cfc801e08010690010508002168eec004e080673f011410807008000a702553080e4065da8030e09562b9000014801808284b90004f4803c,
  0x28148006a132d74005c0800371011d9481143e1d1c021c084845b0002fc82020805723000b2880c01ad73800ce2e24e402200a7303d00000c807202d048003608018a702a12c8014b17b040048b6b66400a00c69fc003608006b98a6438804808000a7062868805477f1900006080030103e5bc806608015bb22f5488002864e2c003a080080f07b9c0802608006df00687480120517f00070279930001e08001c1027984806c4e554400386fea7c000a0467b8006208003a100925c810e20d45801ea08012df005664814008065a100990480120802d9d0a8e808270071860005808001d320c8508044083a3a3000118803c08000a3080052f01f8b1021c0804091012a48819e037a2c00043a33a4003c30b07c00600a55fa100000c8006046d70000801a8a000100800095080044905d301000e217a84003408001a301fc5c8078080c07f0004748018,
  0x82662f00042880a608017b300c42c803c08d4b5100003c858a08024850008e080240207f8013208019991e38cc80cc08246c01620373d800460801afb003dbc80489bc724003e080004f032e00800add616c0050081430b00079c8088b70a14003c082403d0008c4800e5bcfd8000a0a9cc9900000c802408001b10a9554800e2fa5f000a808014e707b5208046039ef4002c67bae40094097224020a0ad940060029d240004e69032400560800bfb095558801c081f279000cc08014097ca8001e3e6f140042100014b00ed68808e080026b4c60bc815c055cec00020801e17000c8080460800151065ff4800228ef7000060803b890041fc801808098410058c48048c49ae400066abe68001e080115900349480166ba8d000080801db302c060803c08023830b33f880ee0801949001974807a0800dcd001fb88064083e50000c080220f14fcb88098,
  0xd2380c00a8027e54025e08b51230000888138229688010e0800a4900229c834208b7a9900009880286b4dc800549277e0001e26d02400b029401c004c0468840062028108001008a61650000188006080154300495c80326a23b80028080025113aad8807204a8a4005438f5bc00060a26300030080078d1c029080d43590480060083bf7b00048880280800a7b005028802a01b09c002a0a91700018080035b00dec080aa0814ffb00258482162609c0043e3f6cbc002e0800071123fd880140800f076739c080a608004a92132348080080066500692c80f407aab4005c080341b0014cc80941759740026082e4170000a08016081870700015c800c08005b3717ad4803604cdd0000c0807b17000f78805a194574001e080024b06e3e88032086bfab00008c809008093e500a27c800a7f8db000500800515004b70803a080098502a5048002,
  0x8000d3080026b0267f100120872109000024802001b094000c2ef3b400a004e21c010407e10c005a38b1f8005a0800a7fcabe3c802e083086900073880500f0538006a08005d10add0c819468ba2c00dc244b6c001a60b0c00006330e14004e109a9800483715180226080332b009ccc801e08223cd00078080540802e57016a288078082badb000288800602010c00500f6f2c000402697c001a04f100002a031cdc004e1ca4d001e40800d3f4403588164080b215000280819c0800eed09fb5881f2080510b025ddc80a821a434001e08740a100010880020331940012081c39d0003b0801808011ab028e808046080073738f2ec8002267fd000b401cf18006c4acbf0009610000472dfcc4800a04ef3000120800d5558dcac8030890b2c004a080138703e488800a184614011a080008303bf708062caf1e4000c,
  0xda40801f661a994001a0803afd00a01880340863eef0001e08002080018d89ba3c815602a79000301354f00084086099d000278801c08004690427b0801e1bde8400080801849018fc4801e8b78d8000c08001c10323b0801c0de198000e08001676352848018080028300ad14801804813c0058083ec4b00003c801e0802e0707cfb0803e141f9400420663d00054080b213004be8803a080587b004164801e0802f4503c9d88030080908b0011e8810465c3f00028176a00001e0800373106c5c805a080058107e5d0805408025bd0084d8805008000ad08da88806a9a592401446e47d4005671eb4000dc0802d7103b598800e0800c9d1290ac803448561c0288080c839000984838ac2712002be080142f0024548008080368f0040648006721568001e0800fb31a455c80068f8180002808119230000f080020800a390042dc8030080371b0156bc8052080014b013758806c,
  0x249d800240807bfd0027608302028c6c00ea0ba818001c0802b3f06435080300817e390002d0802c0b360801140802b69097e50800a080044f0878ac8066080037700c0f080440dee180036080169f0042c4800608002390b2390807008022e50385508122087f1ad0000ac81c80801b6500377c815a15d78800b40802e6f000fc0805a69678c00080800cf100970c801e0842fad000040803c0b2c899000008800a744eac00244d6d3c0050027a1c00fa082d4cf0005b883440899bb300007081b490e4a800120801fb501acc480140a3ea4001604263000140817eb50000c88070080004708001010a90f9001208006232a89c4819e07add801e602621400320800b231803f8800a100000d29e1f48072080378d0034208008083e0290000b08024152c680072080618700d10c804e091c15b000028801ebb0904001e080594d000af080040802d1f017da8806e8d730c03ba5dca580048,
  0x8009d900446c84c8081d0f900070480a00800bcf12b6ac802408009f5002c048036083f53b000048801e2e12440006080027734c11080384dcbc00022081453900192c8042197e98006004bd98004e066cfc0002080817d00a98880347ae8f00002080325d033814802e08027c1007e90803208007bb0d5d7c801218ba68005e0f3b64005608ede000cc0802bcd0032a88006080154900881c808208083410021a8805c06c700000a61eedc000c3e01e40002c0b210002e1fdd6c001e0801ab1015a68801e08001b737e3e4800c08023290009e480740801b9d01127c81b408008711c25ac80f63c5d480062080756b00fd04825001f2fc00d411e81400fa02ecf801320476dc00ce0812f35002e888022080007f0800199287dfd00200836bb10001f48016080285d00145880620800c83018074804808032b3001484803a030570008ca687b80078a78ac80040,
  0x800a13007344801e080786d0004208068679bd0003c080b4e5000a18802461b0b00040080210d004410805a08001a5109044802a3f20b80062432d840042088aab700008080d60811f0b000aec80240800043037d4c8006031f80001408007c300aef880780852f690000f88024080035918e7a0802a1effa4002a080f96d0007b881201a8e5803820802add04671c82b219d6100192082cb31000054800c0820ec900008480142825b400104f455c004a1b6428003008103370001d8800c78ddc00058080107300a350800202e7e4002408006ad0110e480224ddc0000080801d7500379080060800463007cdc807e082662d000088806c080645d0033b0807e0801fff10062480280801297032acc80147d07f40018080927d0015ac800a0637f8009208035990010e4802808021f1004aac8002080135d2a0da080547d7e780042116bc4005408000a3ad5a24803008150e30002fc8498,
  0x80006708001d32cc641005c102128001e0801ca3062b7c80120800e170291b8808a035f5c001208005ad019570800a0800bc301c0a48002080368005a082f8bd000adc80120800329078f808036304bbc004808014cb009974800615c2c800361c96940006080440904100080220802dc702be24801219771800140800083023210800608008bf002adc80369c43b804f6209064008a028fc80020080136d02e9b88012d2a60400764913e8002408059f5005b20815c222ca8001a08af7c02980800287016e3c802408079af00564c8092079718003c0825a45000560807609fbac00262891780094080319f00ea008020080006112ebc0805801e1b0008c08001df04c9a880960801e6d015904803cabf9f4002e0360a80210917ad800d8086c39d00004880140ea400007808009710c94d08004080016701039880740801837001b20804208946bd0000348040,
  0xc0e6d0003c716268005c08039cd00478081900805dd700dc2082580800c892a92d08492080085d0056ac801278ceb8002c051530003006be30000602c66c000c080003d08001993ee14540129a310800b80218e8003808bf2800520818bcb00056480320808a1900de80814401f988001c03a140001208002590bc0ac800e0800e2f59ae808010080023908006fb00b5e1001206eea4002a081ade3000708803c080033b006f90809e0801159004d2c8024084dfed00031c80ba035728001c0884400032033c8c01800260bc0010054a5c0018080f60b000a2c801220965801dadbe1e400f60a1568035a0801a0300285c80200800cbb067c6480ee0889c0300004881806f0738003c08141c5000a80801a0800aab093aac80100731c4001a08001cd079b588004080037100d590806c080013927d218806e080067f03106c8012080bfe1006388803c08251ff0000a08070,
  0xbfe40000408f7d80024445410000608016af004404800e08186590005f880640801d53006600802a0804273000384806e610c1000280800eed365880805008044ab000aa0800a04059c003008aaa4002c0800133012b5c800a08000c7080017b015f0100bc0801723002468802a0800d01036a9480faa661400066080319105499c8270023454047a080243d0013e080547b52f80024081120d000330803056f970001e080018508002bd02910d005c0222640040473454007a08003e53195e8801e2e05a40072160f78001208015c100efe4802408111350006d4800c3e7efc005a35e5d0000c08021590637d880660826beb0003ec804c081627d001a7c802c04e9ac001e3f7a80003c2198a800060800047080020b0c7a25001e086a18d0001408076081dcab0001bc8002080373f019190801205735c003c080d82f00104c80420a4a949000010807808157c10013c0801c080094d235e18806c,
  0x1f61c02ce30d87800149071c00010078420006008077a70001e080300800fb55587808032080483100547c802208011a5012828805008001fd00c4a8801c3ec100001e0800083701f3480320e312000180914f000220800595007c44802c0804a03011384802a5137c00010080136d01e1e0800e083c2e10000d480640a98cd900000c822e0b7c60062c080002b05fcc8806693b6e4009c08093c700035c8046085b95100025880540810c190009f0801a08023ad0206d480161845f00078185700000c083911f00022880aa0b36cc000a1f9380000e08007e1199d2c807c02d96c001208026f5002328803208046b10029cc80640800be929f1e4803e15a2e000240228c8001e0236fc001608005572348d080b60c56b400ca08004bd08004c70041d102c008005bf13b35082d62924a402741c689c002008005cf13d48c8030025b2c001c08018c70c4cd48062,
  0x804043004a6882a6080015b080037701eacd00645f1d8c002a08005276dc050800e0bdd61d000004800a0728400006b4480c000808005514bd5bc80700dc464006c5b24d4001e744930006608039bf0383f48008080010d018ae4800a0c18c00014081da230000e880820e1f0c00b0080080f002444803caf798400a01c07f4005a1e5a180090232e7801c8059e6802b80800815018f1880c29132d4024a080123104737081988cd060000808017630052d080120802329001ffc800a09de7800320324bc0006080187100b848804e070bbc000608001eb250a0080100804f2500222080140ae0a870000088006080ee0f000104800408069e5019a94807e52ab9800c80877e9f000028801808149db0022b8800a0800251068784806e080157f0114c8804c2914e00264080224b01258881640815fcb0002b081500800cb318e8d0806a08034d300e04c81104ed94c015c,
  0x464f400540287f400f8132d9c00546d627c00a608114d3000168801408016150307f0800a54441c0018080cf9b004a64800e59a950002808019db000fc080a40b483800821451c400023250100004080094f007758808434d82005b4095188f0000288028080008901fc98806e0803fbf0058fc8076c1a2e0002a564c6c00360802615042120806c96e5c8003806e218013c3adb200096046164002c08578c90000ac80340528b4002a080014b01a160804808000250d8f3080184e43e0002c038038001027f138001a0828f4300013480120800b513dd5d080f00803a5b003710802a02314c002e080033d38bf808002087fead0000d48012080c4610002a8800a08000c5080033b0301ed00c208056ff01e040804202cc2c02ac2d4c94043e120b3800540800067117f4080221638540042081314d0005e8803001b3480020,
  0x80055d058864812a04f29001ee0279dc0060089eb610000dc80040bc70c00ec0800a31004de480220802d9d00cbd080500802773000a70804008000351db89080180a7700004808089cf011c708074080009d079a18810c098f700126963564007a5229b00018080057700ca00800a11ee6c009818615400360b82d0003a080095502a114807a08008ad001d1880280800e27022f08801a0b449c001c03210c00ae08303af000210802604bf6400faa686f00156257bbc00240baec4003c080253d0093fc800608008dd018108803c080028d005ee08026080538100befc816818d2a4016e1a9fa8037c0800fad182c70800e43dc240030034ec4002e0853f80024080045d080096b003991000808345e3000080803008000710281e0801c0ffa3800380800dff00267881d437715000e4170cc80058080007f08002230dc09900180229380042,
  0x8000e908000f10151ed005c12884c002208009771114e08038a988f0014e0800083022ecc811408015370015cc80d4080103f000fac80520f77a000b0080008b048800804e093ed401440814f470007c480c4080efe1004494819a084b60001873831001140c2b88000a0a574cb00000c800c03bb8c00080a135c00520800313020c88801402cec0000408058c7013c0880680803c1f010a988004085721d000060804808000c508000ef0948310108080062301b24083ba06d584015e04edf000165d1134017c081234700158c802e0826a170004b0815608001af022cec805c080015d0800295029e7d0006080351d00ffa0806c081cd2900083880040824d750006c0805604ba1c001608013d904d418804e080080558e90c809c08000bf06666c8008c72c4c00880800dff018cfc80201c910c001e0cd078004e716cec00e844424c015208045f7029578803c0806bdb000ef0802414337802e2,
  0x58368012c080061f27303080720801367000dbc806e080058f06b9b0801e01fdd4003c08004cd0609ac80240803f7d0003ac8202080013d0185d0804208560ed00029481340800053080030504e10500ca0838ac10002d0806c08030850081a8833e1b811c000c07171401300800eb719f05c803817dd9c003a080c719002880802421a1e8000e235a5c003406e6040008080215b03d85c800a0800167068f7080c21838ec0118080364d07acac80260bc890010cbd1c6801dc28f9c0002e08002a503f534812e022f58000608016db0023ec803680b21000160802c57065ebc8054aaa8f4004a078ea8002e08012730024e480b6036920007cd0d77801f408075b5009680801c0806f8f002178808408011e7031bc0807e03eea4005008003fb01bc4c801e649fd8009a19bb4c01c82927dc002c08295670000c4805e0277b0002a080abf10005dc8030,
  0x8000a705fac8801c08311a10002708060228330002408041ab002b98804808459df00004882b404cd3001aa0812e0b00058c801608031f700b730800c080188500b05880544ee9d0003e0801aa700341c800c08012370014e4800a08003a908ea8880841c3140002c0302f8007008025430008e8806c020e5001ee08023270188b480880417b400d403d52c0036026170003c080f2b300528880286000d8007e0b5dc400960803c1100a8c0800c08009ad095b98806c080010d080021d0a6591004a08104e700058480580820eb7000984808ca1f47400300994a3700001480e805925c02f601b5a802c808037a306433880120800e2f002184802c080112706d94c801c0800dbd0056dc8008080e915001acc80187103b4003cd6047400365a1690004020b3500014d2cfe800300801069013e988018037cb8001001e1680044080371b00085080ca08002c50ca38c805a,
  0x82330000a2f08d400360801de1001650809c080204d00aff88140080010108002b3045f590028252e88009c080010f02b110800c0800a6f056118801a0803d7900487480420800f671cc9c080220d48a4006e0800e090166a080961ac59c00220800d8d00fdb086ba0b40e40014039ba40018087f4a100001c80340800c11859b84801e0805903002940802a08000e902163c80061dd2a00042080018d080055100db8500261f8cd00030080a693005d70801208053fb00532c802e080092f00b790801e080188f0383dc809cb1ecac001e03318000120800871019b3c803e080016110e0a0807208abe7500001c815c33c0c4001208003b3006fe0801608002c5019e84807a08004bd00ec00812008538370001c0804c08007cd002268802a02cb1400900817aa30017c4808008006a101fc1c801c0801f49020f1c820c21a11402ee0806367000c9880c60905b2700001c800a080002b5df678800208006d901a4d4802e08060ad0035e88050,
  0x390340064038484002402805c0012051df802a00800223060708816e080062335208c80080808cab00b56482b6d6ca10017a080919d001194804a08bef800040802f8100612080060800ad90a8c84803c084ab810002ac804a92be980036085c2930000ec804c7ae92c003e0804a8101a888801c08086f5000450803e0800e6b00a21c804017b674000e08396df000238802408001f70381b0804204027c002a0800c892d1c788030080110b0104c880cc0889cd50000e0805e0803055006a44808c0c49fc00f60803b9b0088a08076080755f008f1c8014080236b019b7484d408029ed00286c824627f178002808038e1056478803602a8ac0018080181d00ed84805a15c2b80084306e70004e08025cf0006fc801e300198000c080028d9fdf80801e080017f01b2c4804403efa4007204e1b80010203ce8001a080047f007de48030084217f000344800a0805047001a108020,
  0x8008f9001e888094080044502c790805a08048e500972c8072377c58002408017f51a2a708008099bc0007c90e058002606618400300802597001e7480a608004810071d08080080d5350004f0804209febc003c0800ed5001934800608008294b8f3881020807a1500473c807008000df064e6c806c01c914001408503210002a4800a56523000247c36c8002a08002ef047f7c802a01a82000503a0f40048605a49c0352174210000808000ad08000c110c781000a5ac8f400544e85d4000c36c1d4001e08016e1073b30801a08018ad001cfc8052ba5718000c207a80000e0912505000034801608001cd06a5188008098ab80010471138007e30a94400025eb6f8000a0800757043a0480060875c890000d8805a06aa340020025c4c01da08003773f9ac08024081231f0002a8805408133bd00017080780801bc5000ee08022080224b07fd948050,
  0x8bbc63000078801219ba44002c0e72740066095360003a063444002a08002570aace88014080370100193080881deb6000200800f5307f2e0810008002331c8960803c04e2b8015e0803f0d0005fc80601d335c000408001b1080049d01de45000e0932c800fa13bedc00c0080018503ebbc8560025594000a0800577228e408018080ac3900021080080800425005480801c029748001e0800b115f5c44804a01c208011e2d21fc00480803eef0003b4804e034cb000140801d750011a8802808008e913b168800807d798001e0807f7900029c8004080025f00c804804e08003f5020d78801e0801bd11a03c480020800223182378808a081af5f0002e4812c4f56dc013e084a6630003808010080030108008a50062a100f00817b5d001980800602d6540018080bb2d00023480140801ae3043c84806408044ad012e3485180801e8902189c80420804aef008ba080b8db5610000ca87de80020,
  0x8011814fcdb8803c08018d909c750809220602400040800241028d4c800e08009a9188ea88010080749b0028f88050080f8e700047880cc09a31d3000010821c090defd00003880ee08002a501f464800e0827a930000e080224a5df4005c04c52c005a052c100012081be8f0001848004082d733000054809c68bbb40192080135d00fd98823016bdb800720849c4001c08008e10123b4800608185b1000de0803c5706a800780800503012bb88054080033d00741081ce080048b009da4813e04d8f8001208077e900030c8002872930007036a710000e08002a5008b7c80180a91540024a2512c000a080b387002fb8807a080518900125c807810cffc0030056fb4004213a540002209627c00920806b75011b88833c7aeca0008205e4dc00660800a1f454e908176123a1c00460de6a8008c08002950289008010080ba790013e080080447700094,
  0x80388f00c2048020208e4c001206c9c8000a048ffc001a0802a7300a58081200800ddb004340824c0801f0100bf188118733368017c0800043040880803a080120d017454802a1687080008080975b00c868800a08005fb0132fc801473889c001e080022d007690805e0801cf9024d5c80560801273005ee8801608005031b5094812e0ac7c001e6080100f09b50481969100f800623c1834006a13adf00230038990003608000f125fdec80a61676b8001a0bf2287000004805408003cb007394800426ca54001a080292300ab80801ed260d4006408005d1044e148042664cf8002c0878d6f000020803c08033c100090880044d7ea0000208041cb00041c8028080067f009f5480300802159032724804e0800e9b2df4b0811cce9f480370081e7790007c8817c01a2400096059804000aa5df8000780800dd3004590800608000bf0690b48012038a60003c,
  0xced240066058b9000060d9f740002088839d0000a0802a231a6c0066131a40000a0808d7100252c80720c79f801140800c5f1de0e0800808014d500347080163a4a9c001a0637900012080ee19000de480480fe9fc002a12f8d8003a08009494de194807a22f3c0015a080e6090001ec80fc0800e27002724800e0800d3f21191880f4149cd0005008006830983308016080d92500585c808608001330af0a880540803a4b004130800c03e4b8001c08001df080025904a1c100064fa91c00920800a6700c3508058813060000e08009070945c48172083904f000060823c0801615000e68848431ea20000e0800cf103b0cc803c1aba140046215940004a3c407c000c0802773006af4801e0801c1300a6188016080023b13f0a48042080022306b8f8800201b6ac0058083b1fb00045c800c0dcf8c00a80df644007e01ccb0006c0821ab70000d88006,
  0x384c80046239d6c002608a71000a0036750000e081aa29000bfc800608067850007e880600801da7001738804008002c5023bc8800e0800595005f74800a0807217000f18803e0e8ba40058323574035c080267b00892c831804f47401f208f36000640fd7b8002a0807f5b000894802408026830fdc8c8014080997d00337c8018315ab4000a0cb3d0008007bd70000c0803daf0004a8814a0802cb70052fc800a08019cf008970800e0856fd700013c80100edc6c0024080d2110013ec800c1b278400500842d2100019c804602bc68000619fca4000c8661540012068040003601ac4c0014d9e034019608023dd09f300802c10da58050208e5b470000548198196f8c001208233830000f0805a07b534003e2178a0000c08004a98e8bf88024021d40000a0806c0500021c800c03b37c000c14a3540060,
  0x800335094360821608009f724cbd4824408001990140f4817a025788004804bc4800aa080333504b614803008000c50882d4802a080904f000f208016073b9c001e0802e0703376880500806f11004bf8821a08070e50063fc80143a8b3c004225fd38002208000a301607480e40801aab000a148090085150f0000e48092092f6eb0000288028080004308000e30421f9000801b53800e8080000d85e5588048080018d01ab388006080063db8b6e48018080085f0771cc801a08435c7000268805a08004bd1a0bf48006080031309a208804e0811bf100011c804e080474d0094c080a029ec80006808046f90006708082719bec00ce0805441016a30801c08022bd021738805602589400364b5840013c09fc19300001880a8080f9fd005d7881dc08004d5012640817208443d700011481281ee14c00c408011d1002c4c809008024dd03abcc806e080092f013528807c08001bb03a5308126093ec4001e08129310000d88044282080003c,
  0x81e8cb0005d482d40886be700008482000805579000e1483a00794ac000608028d50169b0803808163750011208004080008b18f108800c080021d1d0100801e0805b1f006b1c8020789d7c008e080366b00df38803808fe5c7000028801243e45400540800827001c7c80100803ff101389c802a0e260800020800d8b354c5c802408000adb9705c806077d82c003a9ddc88002ab5986c004a0800d8d0430108028080100300270080e008005db2699c08454080080f289a8883ce080d4e30014fc80600800371024f7c805e08017e901c0808006d078d400022000007dd8570808471c2b8000a812bec007219869000487ffda0003e0808dcb005b3c801e065f3800280256680044080a15300a0f08016036564001a080a6f700071080047ebd48010a080a8e5000544804012b25c008a08008dd0021c0808c080136d172d48800c080017b02a410802a080032b080065b00a815006a0800a8b0a7e688044,
  0x1259e40070037e8400ce0800251392e00801006c1e00050793640000408000b550d198805408002cfba5c108042080263500894c8002ca0918004008000d386ff28804a081e60d00078480780265cc0078080115f003b3c80ae1ad398002408021850035f0807e0810189000acc803a35fa00009e0802a6b002d14832e15d488007e0800a752d560480200801a6903490c800603e060002a08000c508001a3061185008a08019810085a880100800a310028688036080050317301c800e08a7881000070809c0809c67000aa88106085f56700003c8404080134f0065b480527f1ca00012080ba0d005cac803c080033500b01c80200364fc00660801591000cb880100800cbb001db88074046570000408679450000a880429c150c003c01f854001808042f1010dac80200801231004c048036080d103000d30801208004195ba714801c080296f00173480260802a5f012518805a080427d00281c812608004b108004c10063290132,
  0x7b471000122f99040032200f3800100800b2300c43880ae080164f000cfc807408002a5012664801c0441e4003eafcbb0000495e7b800060296640012042c18000c35cd6006120807d1d00270c8050080187f01c93c801ec701e00054080006d0f1f58803a0800fbb01818c80bc166834000a5c33b8005c518600000a14ce2c008a080133700ec2880560294ac003c0368fc002e080002b0beed8802a08000e9025434802008007131c8f7481aa0755300078055280006c0206a80022080fc970012cc80e608017ff01379880e402f8f0010c0800fa113dcb8809208000596692e48004248d24000208005d5045538803a080006b084234800c01e564004801e4440024dd6f0400a2122fa0014c024f08023808000590359588318041c8800507d3768004204d95c005a082ba6f000530802a,
  0x1f5c280064125580001e0803d4302e25480380809283001bf4803a1000013311520835c1343080214020880012202d7cc0012080153d002068804615d73400562d6aa000102a0540006c0804bb500f97880c6080356504f95c804e081e3cd0000c08036359a240002083e1e50001108004080385300058880668c2044011608008f500b870805401bc98002808008690064088012080a6ff0001a480f2226b70006c081add700011880a80d50c800f408000290a7340802008018d1003400800608017f519e754802823e1dc0018080890b00f81c80120807fcd00309080d232a684000c08000b530f654801a48bde0008e029424001a3a9e500160080106902ed10826c08000b311541880c60800cb5440bb4823e080283100399080d408005bf0070788024cf0f80001c03f1f800500245980046228e640020080006b02d8fc80360809e2d006b508010,
  0x800f4f001a50802420295800640800425774600801e081ec7f0000cc806e396a78002808012af285e2880b006ca5800540ebd30023e0316bc035c081d66f0001e480fc08157d300052c807e4a7c9800701841b800aa08008f900a4d4803408460450002dc800e080312700ea70802e08012cd014a6c80720808a35002010807e11c55c001808155dd000174803208084050002e080062ad1140024081d61d00033480220f9f7800062ea07c002c08003a90084a4804e091eb8012a080f88d000654803213e7f0007602d5ac00a24583a0042e08005810035fc808eaaf298005008001a3018f28806481468000d8338a30005a9fe0dc009c080892d002ab480921345c00022080024b723b94804e026460005a080064752c3748122080411101241880a2080042707f0b4801208058bd00178080120836e7b0002bc800c08006a302f93c802a081439f0010108054,
  0x8125b9000f408006085c7c7000104805a0800329020300802808024d9005550802608018d90034f48048080094d00d8a480280a5d5c00c608004eb0463688032080413f000574800a60fa80006008074e70039c0803608017e10c453c805c0808851001d748030080f54700451480a20800d81018cb880300e3228006a34f5fc0032590c60006c08000b50ed448806408197bd0006c0801e08011a50015fc801a5ff3f0000607e7e40030080ca4004e10f01800841751c001aad892cc0282c4c6d800b2080b7a900180c842e080098f797b5880104bd3c8004e10d82c007446437400360802b6f00c27880c0385fe8008208765770000fc80060bf388001208090950003248006081039f0014b88018080010d055d58801a0802d3b016ffc805a516dc000100c17a00018080351d01809080606afef000a89a04a0003c028098000c02f2b00020,
  0x8010b101129080660801c4f00b3ec804608002c54d7b2880180b2ba80014080439303d100800aaab0d4006008016a9001af4800e0804ded008050805808000e308002f502ad21010a6ce3a400b802cacc001a080e8e1001f48805208000f10be53c80206bab3c0142086078b0000c08008080ad81002410808208031730047348096080025900f600800808051d3015d10805208083d5001f748048080018d04728c80a411f9bc00b805b074004e0e0178050c08663b300007080126218e4003003aed4002203898800780800a7f001938800209191c0010080089b0ae36c805a080008b0ab5408008080098508c930825c080aca9005e08802431b1b000201f85b00054285068007c089a54d000030805a080142f077a3c807a0816f610001188030080202d0686a880460233c4000e0808f15012ce0809603d6dc001c080010f00d85480440807685000b0c8042030cb00010080006110e8708068,
  0x800097039be880481d0418002a0802047012edc80ae06a03800140805c1d0092c0802a085a5c00e4080481300076480480dfd540094a79ed401dcb3940400606598fc00960808663002968800408000a708008db0162c1004a08025130041848036080c5a10019c080d20803b81000d7c809c0370cc0028080e9a1002e7480560819dd7000428801c0800eb1005010802a1dae640036516a50000648b7240030075414005008290ad000374800a361ef000440800fa13d989880460356c400b603893000e2080003b07b3e4806e0a06d000d808002c5080034700688101a208000b508002d70f6c2500060800b3f002eb08002033d240076080116f05f040800608069890004a4804204dfd000ccaba098006e0802fed000e3c80242d3aac0030b4e4c40004091c125000024856a14d4380002ce14cc006c08025270009bc803608159000481d96e00018,
  0x800bb70177bc800c080e8930001cc802a080033704ce88800604f534003608017950a9c0080460800565004884804492b364008401fc540118080275300f7ec829c92dd1c003408005a7195f9c8012161250006808041f3031fa0803603b144000c0953947000014800a064cf8004460d0000042080555b00209c813c080551b01ac3480c0b6285400082f7a9c002a35c1a000be0803cdf05c934815208000a76d3d0081920be3e270000048082109d28006027a098009017db88002a0c011400868b7de800fc08033a30204e0800a0538a4015802eab4003a0813a6b002988802a0804fb7003dec8044080359b0006ac802e01e7b000f008018f5001c50815e100d84002e05a018004e081bc9b0000cc8026080063d006b30805a080177b0042a480fa0520f80264083d0bb0002a080383ec090002a0800043080007f08f8550054089cc5500001c80a6,
  0x801933000f9081ca2620b4000a156198007808000890215e8800c080020b2424008056080c659008dac802a080017f3ccd008040080637100b280803c27bad80042080055101b95480e608008c3004a3880342f4d5000740802c39013fe880463aad8401ce16ecc0009010e660009e12115c000a0800b99001d708014b00d68001c081b11f0000f0805c080099b0078e8807e08030850420d4805aa6b6280042080a65100de74800443232400f20313a80090080025908003e500ca7900580408480354080017b01692080d20332f4001a0800fef02460880040800fd3104340805a152b14000e08381790000d080846fe078003608068690006bc8018083279d0000a480420800dbd0025b8803c2f399000d6112bfc01c2527ee000140a425df000008804208011a100119c8030080191b02c2b48046080071300f2b88044080155f0e76808018080074bae5870801e0800be11335748018,
  0x801511003480801402dc0800dc0800313008160805012d90000fc0801bbf016f28801202f2c40040adb56c00d2080ddbf002c40812c08007f70e94d88440081c26d001048804ec7f9ac002aacf9d8000a0e00ac007408009ef004e648022082bb91000138809e08005150050b4800a0356880090bc9b3802540307a000180801a6b00f430810008003df01725080129090e4000e084131d000070801c080009d02d52880541710f0000e08000df5b2a5480220803d370076b0810208000c7080017f15b88d004801f9a4006e0800161020180801c080043f00610880320801e1700134c800a080146b23e2908012022314009208004cf016a98800608142630001cc8144080127305ca2c80d80f5ce401da0800ce50692508102081177100469c8010080074f013be4801e080cbe9004e30807808001670f5c40808c08014bd002798802808356e900019880140801a51184850803657596c009c0894909000034832e,
  0x2708c00d802660c00823da46001b008004ff1b33c0806808069e300115085500800469075690806808000b58cda0080160800125011904800205ac1000ac7393c8004208006110315248002020870000a0804459001c74801408163430001c4801e24c4b80034109d1000440800685031f1880300800259130bc880700803dab0085c880fc0804bbf00fcf080ba0800607025224803c0800175019bcc802608004a900330880720807eeb0004fc80660805d95002168809a18edfc00e0139a54008a080a0f3000460805a7e325400ae0801e4d01e2b081b6067f3c000a82ef30027807f5e000b2080013700f6e48012080015b35b128801e082347100012c800c1d7b3400420d998001dc080c8e3000178803a0a186bf00000c80661106880044142700001c08006c502c808803c0584d000442512b80016080044931932c80020803acd00959880e88246b80024,
  0xb357e8009602c244003804a59c001c3788dc001e0800c2f00301880660804c33001374801802a2dc00cca5ee8c001a4a94b001e60c67b4004608004e10800737003e59004416ff1000480800a8543f300800c08002dd006b78801208251400040811e93000b4c8012036b58003c08353d50002a08042189e340002ad5fe800280817b8700025880309f71b8006008006fb07129881264a024400180cbc7c006608004270865e080148588180090804748008e03ba240648d9046401ce080025f9ceaf08084c1c518001a17dfc40054080029303ab348006080010f0800329085ae1000a08013c3000eac800e08002830f3370801639b544001e0801517100728801e0261fc00140843b31000094804e3e8ee8004c0433b0003258ddac007083a0cc002c080763d015614803c127034003682b1f000ae,
  0x80105102a124802ec888c0006c68d798000643f05c007204eca8001a082ddf9000314800c080055101f39c800a08001f704f03880087940d800460aefe400de08003a90b25c08036080d53100011480262152e80012644894019e08075fb006e68803a08184fd00057c806e08000a3080058102f2a900300801387073618803a08308ad000144802a1fe0f000301026f0020001af9003b84bcde0018c0800c0b003f18800c11eb30004408024b50f4a488036c26eac003a08014cb02f05880e008303050002788094080058f8a7620801a0803daf0021ec80520ca87800800817aeb0001e8801808007f701ebf8803408006177c0e30803008014bd001f5080ba0814f150001d480c2289d78001e240074002819e23400485d362400080216f4008e0803ba5000990802c2c7c380006081e22f000094818c0800e2f0080848138153014043e21e8d80010,
  0x808eeb0021c0804808004e100d41080620800ae503adcc82700421540006080020ba6b080803008000e5021fe0806a0800b9300b58c80240e667c0096042978000e1e59a40024038af4011a081101d000bc080340809ef50002288024080036d01e87080260802267001684801811491c0034086f325000144821c0800065251b5c84500c1524000608127d30004f8801e0801b2f04d58c801e80b8f000300800101080010f01d2b100628d20d4000a0801c33001608800c098400001a0d769c00360801ad50080e080dc3dfea801d4080015b1a5e0080081ad890003c414cc800240801ca50cbbf080060b25d40070098d17100000c801e08002a58346d880380800ffb0f4b888036088034011a080486d002578804c034620004808000a308000f1022c5100080e2f40001e0a208a700001480160801e7102746880480801b3b071088804a4a722402ac0800edb113d2c81ce0800c2510cf408252,
  0x2daa400540806f8f001b9c80a20800449063768812249260400cc08019ed01a3a480220768d8007216eabc0006080c7a5000198801a08d05e900004c805408007db15497c82c802bfd401bc080485500fedc805401c64400c80800eb101c2bc810608004c1a55280804a080457d003e3c803602c4800040080090700300080ba038814007a74d8080052c032f4012208001251a52d081961a5ddc0018099f3cd00000c80142bd6cc00241751540004082da0900005480140328f400120804f07009bf0802208001cd2cfb4480a80220140042080eac70003788074092b97b000010802e06ba6c0068080065b19db54801e080089f0403e8807201c8d40066a494f8001608000f10b6b448558084f7c300003c8030080067f74c5a480509da1640028081574f002a8480e04a69cc00340800af30391148026080d925000368803a0802a2f036bdc80a408636610001dc802e,
  0x8075d90002e8801490ee10003609155c00708907e400060b1558009e08042290100dc80400801763003f5482dc8a318c00ec080021d01c8048004082449f0003b4803808c892f000014809008088fd003f1480a805900c000a446670001417bc7800280806cb30003a880628a7424013e70553801e60c5a9df00000480e4080abf100077c802e0cac08005a0808a4f003bac80540ee59c00480800115792ce480380474640016080008908000b501a8e14084080044507c3388092068d1c00d20b6350031e086a7cb00004c802204d370003c0800fa70042a8804408000b508002cf072bf10040066cf00024195e8800446595c0024001bd4000120800cc7001d44810c0800f0d0076d480300801e010007a48036081d9f5000648803c051fc0002458c15800060efd0c001a0802d3b0025a8806c08003a945e4e08046067374003c02b884009c,
  0xdcb2c005e0273f00024080031301957880f02c6f28004a0e2814010c1c5504034a080075116c11880ee0802b9700e55c82ea0800d01001198808408039ef0651d0800a36054c00080800d030020ec801808005d55dc99480660800133080013d01133100600801499002ad080ac0802581000a08802a082ab6f00018c801e080077969c768801e080615700ed9c801a0d3658005e0639b400d808000e3060324804a0800a85001b88800638953c007c080006b48ac5c8014081d5670000a4804224fdd80064080085f01d10080e6b3e21400ee0568f801b20f8d8c008208006a30242d0805a17be3c0038167224002e08b125d0000308026080a76500043c803c0819d27000e3c80488b3b140010080017f09fa748014080032961a2c480e408038c504aec480b814a09c004e080003d0ce40080b699b564044a0801dd7176600803a11fe8c002a0800acf2b7d48802649d29c000a,
  0x7a1ce8005e77c6dc002a0474a80012080108505b71c801e080035b0850c8800c0818c2b001500800604c2840018080835d00ba6c80180b82b4002408009fd00294c80601c3194015208036bb006fe880d2400cac000a7e9bd0016a080092f0027ec802a829138001c0800f59046230801808024af00102080420268a400140800239080035f011d8d000423f664004ac6177802340d943000f0266cf003940802c7700bcb880600918d05000018802408001f700e2e08002566c6c0060036dac0046080317302bcb080500977107000010807008811ed0000f0801407e248000c0804787003310802e080add1004f1480481c64ac009e0806d4f020458814218a4ac006e0220d8001c08005fb010110803e0845a4300017c80960811d67000de8805227168c003e0ae7a8004039727801d6c76c7c00360801d950620f0800a0809a9d0002648008,
  0x8000a35e1c94803e0816cc70006d080300800b2d734dd0804804b1600064080205f001b7880440c9a90004808000df04ce80801caf7aa80012080040fb99c348038024dac029e03da8800380801bd913b938805a0919683000014803012e92400640800d8100702c8246080080f03cd208068080470503f650846608000a702f88c8012954ea0002c01a318008208042cb00a41c801a0ed830001801d7a0002a080039712766c800a08001a30b338880060800035195654807a44eb0800be0805e490007a480960800a499c9630803202716c0006080c56b00022081541862b8007a08008e93b52a4800c097419100001c80064bbce0005e05f8a4005608597050002388046080035f00890480320503a800d6080043f00984c80c00803ffd0007d480da183998044a089e54004815fddc0006081178b000128800a087e5ed0000e4804208d9c730000608006073adc0026,
  0x189bc8001c16d730000219cce400942dec0400188617ec00060800125012e58802a05c1cc003099a9bc010808017b90144e482240802a97000b3c806a100001708000715822b9001a0805aa90002a4806a0800d3f0014a08032080f35b0066948004082bce500075c8140080081503227c804208006f11306f0800a0809743000744806208021dd000f688096038d2c054a0314880056037d44002a07c58800220800035080010d8460b50006166ea8002c0801a690056308022cc4d1c003c0800ffb000edc802a0afe6000b6082affb00005c80a80836b2f0000dc800a08002bd080045d01c6b1000c05ce0800625673040094d8339c01820807d590006e880f491f4a0004a75f31c0064024564001e080127320c2f88024021240052808012310050d0800208079af0001f480460800aed45876080182c07f00042081663f000dd480bca336b4000c0806ffd000d0c8028,
  0x80060d0d5f90802c08060ad017b78801e0817d2b001f9c805a053b78004210b9c4047a08000a307e310811a6c3994001602d51000120800067080038b05f6c5002a08001cf0800239009109001e0800a850087fc801208001df2a4ea88006453114003604f5c00084cdd6580038080139d00200881cc118230003008113ef001a708054067a28004e65e10400300800c5b0198e4802a0800119205f08803e5baad4003011803c00c6033d300004031d880014080025900e440800a0de054003e059270014e08000610c9e4c806e0800d690dd7f880966f4e94002e08070ed00a170801e03957c00600c2b8c00c60899a5d00004884a00802a89004f48805806fc48000202be74001c0800e5d63c48c800e07d3e0006a08003776cce4c8008081363f001994801e08002655ed540800c080004704de1880280822a05000168802a08008833849e480600807bb300063c800e,
  0x800a9907f87880860803a1500b77c80127d91b80082080052900417c800608166af000ee8815e08007450beb94816202e348001008000591e586880960807d4d00804c809682ea200006da25fc00380808ad100d64c80f00f45ec005e0eb4e8009008003f102ec388014c609400034091848005c1587a0001208a9dc500006480160805c51025950801e08017a5033d2c8074080402b003f4480a2080150b17f7c88046080009708005fb01cc8d00e611053001f608002bd0a0bb481882c90ec0078080445900083c80a0080039729790c801a08008ef0043d0802808108ad0001e08048085c1a900015080e4080127d01213880800ebc780022024aec0024080b4c100020480741d5d2c001e08465b50004b881d20805da9007cec804a083b741000260810803a3f0016e90d07c000408089db0001bc80140800f070040cc80160800959002e68801404f33000121a44640018080551b0002b48016,
  0x810b8b0004a8802e085e67500027c801a08011a50e6a288036080191500124c803a065aa801340842fb500014081180bdab002f0080098919f610807008000674066508038080041907e9a080360802e790051c4804008066070005ac8018a5059400420800fa70048c0801a0d4084003c08005bf002c848010080020b873804823a0800089080011b123181016a080035fc25b7c816608011e70a2120802c424378000608021af011404807c08001e701941c8012144ae0008408001370199c88044080148d037b50800c9419a800903a56f80138080047f2c8d7881c27a614c01480800ce50b4f9c801e1a7378004242c1a400240807ebb00d8548050095b3930000148012a29f08002211708400240804d6b002334802a0800e711e8958803c080013d04209080144bf7a800183b0f98003c0807d45001160806a08069df000ec4818e0803a310146b08414047998004608002f900ae3c80064d2ad0000c,
  0x8002f500bf84802208b0e0003608036af00618c800296c7d00006cef144005208554d70000c080800d87c000660801b230032bc8028d306d400261b9ba8001c051c60001e08035b7020394801a042cb0001808510bf00008080423da8fc0112080089b0177d88182028cac00f47854cc00660800011080002911fee10048080121f06d17080380800a99002de080420209b4004e0801b65100100803008165010000a0801270d90c00040815bd100084c804e08009f7ae5448801203f954003e080006b2c10c8804802b3d80052082f4dd00093c80e40d91dc02100801625003e1c821e3769600030080cb17001b80846853ecd0000c08032d100fcf88070080b34500040880446669d0001808701dd00010080c4081239d0038b88068080166d04cf788010080014b01d268800e080089b0509cc800455782c00181cca340006080b27b0035b8807e43e684004a,
  0x803ae1000bf880e208324a70000fc8018080540d000abc8038b200b4003c08b9540006080062f05cc50800608001cf08002bd0082dd0016129258007a0fbbfc006c8a3cec008ebd2df0003608343d50002048074406aec00c60fd0f000700399f0006802fec0001608018130f731480300801d7102dc54811ad1bc8000e6080a0fd0063ec813657faf80350158f480214a93080000248a30c002e08038330004e0807a0804ded002ecc806631d0e0000c08000df25a1b88042080a4210054c480ac2e12a4004208002c513ff688038ccda780054083a1ff000070805408055e70004288012082277b0006f4801e50e448009009c818002206b5ec0054145434001e581e800006081698d000624804808000e9013c2c80f20800737002f008028080833f0003f081a00800a13154cf0809002c53003f4051d6800e0088e980042,
  0x7cb5dc00ea0800d4f0129c080180cd77000020c6214000c0808da700ae1c80480802113058984802460499c001e08004d5080067f0038e1000a0802273000a14800208001d300e78880c40803b450009c080146aee48005e0800d2d295cec8044080b791000b2c801237711000b4556e68001e083e7e3000634806608003b90044c08066080fabd000694804e092cad9000028801608059b101a8a4805c090c1cf000034806c08043eb0010e4813e01e6e000360737140294080669b0016b48166486cc00008080006114b8b080300807a9b0013f0801609180c001e080b98d0056b8802008014cb001b3880122efbbc000a14343000440801145038948805a08018fd00361c80640883b8d00009c8240080004f34358481fa41a0c8002a74bf4c001025749c001a080139f08cd5080040816ef5000d68801a08000bf01e8ec800a27a9800096bc7d7400d8080026b008e4483500868d250000948216,
  0x865029000194804008e855f00002480ae4d8d10001e0801b9d0b8e2480260800c0700fa78800a080017f00eb8c803e0801159122728801c08051470010e08026080149f0cd4b480604ba1d4010008095f900120c80c208000c702d67082220805ebb003304836408005c92caffc80063e3b08000842663800060800e3b00115c8006080646700419080783b1220004210d81c000a08009710324d880720423b400240809221000294819e08025270157e0816408007093abd58800408000d30cedf0805a2add94001261900800120806209005e7480620b5f1000160f819c002c080663b00f3dc804e0803e63000770804805fea000100804c2d000b40805c3b41b8001cbea3700008029ec000a6026e2c0176650af802320800a9306fc84813e0800751002c288020251228003c080dbb900235080c06efe90008201bec40096652ec00282080028d420c9c8114,
  0x8043e1000a20802a0800c830d3914817408000e3080040902ef15018604d5980048080004f02f898806808003f102d328802479fb7000720800095080026b042a1d003c8f170c004c0d19940044521ecc0010061e6c002a16350000c80800359007d50800c08018b30f02c88048080181d009b38803632a37400d608001bb08002cf00cf91022242f8f4000e0a4110004e2d3034001e5d6448005a0806193000cbc815c1f85d401bc039a2400880f230400060904c8008c526c6000d20b22c401a20801855191e98800c080103901f3e08030080031304410080440800aa9013e98801806c5c8003c17cc5000180800df314f3e0802808004819f4830802a080007f08002511a7b4d00ae08010bb002e20801a080004903839c83ae0f5ad0003408000df0b7a08805408001af2307008048107f70003c1ac59800122ee09c004a835dc000ee08002810b52fc802c,
  0x80e25b00059481d4825dbc023c09d76c033a08007370a86608002080371b0007f4800c1c8f94003a08052130056108006080134300105c800e0828e0d000c28801e08001a3012ff4804208029a1001fa880100acd580014080cad9008720805e0800dbd006bf4803e36e458001208021b301fba4808e080098f0052f880360a6b3c00620800a99047fa8803c080046300ee00808208073bd00b27480083cd7b4014a0800449007eb880e80801e2f0ca15880060800137080021d01c6a503a40805afd0010f4832e185c28001a952f04004808006cd0045dc801003b2bc001a0800f0d0025c0801c0810097000588801a74ed6c00d20800047509030802808017ff00a260801a056684002e080341b0096f0805a086c9cd00003c8008081eb1500016c80700801ecb0008348044196e94005a080263b0dd1b08078022f000016080520900c8648126878da8000e0fffbc001808002c5005044802408028130005e4800a,
  0x8000f1080035b031285008a08020e7018600806e08007c3157d54805e093a38008c0806b5f01d2f080180806fb5004ee080100800d8d060300806e02f36c001e1fc288001e0801bef1cd894800a08009fd00bd4880260225f400060801f4b004640800c47dda800e804fed8007e07935c034e496a4002b8080016f0101d080080801e890011c0800c0c9ab80028065298000e05f69c005e05bb0000020f9c0400701a8a7c007a03bcd800060801bd70bc0d48054bb10e400120802eb1003b3080d8808e2000840806f6100903880cc041600004c0808acd0039a8804e0803c3501b3e481b20bf45800280800a8b007b18801208002bd0807b48026075578001e08426dd00004c802a189e08003a080004303a044806833376400940803637000ec4800c260814021c080d4e7000324801ad5c06800060800d0300160c8112483ee80042,
  0x80326f02ffa880160329f4004408034bb01a284801806209c00600814e67000ba4805ec8eae8003c08797ab000180800801c81000240800a9702b9888024832f6000180310d000660d260400468b288800140875d9d000050805e143364002c08a1675000034808408053fb000334801c080036d065afc800608c3d8500009080182fb920010e0802d710020ac81a6080010f0df6d882700800d813b5a0881186a23d800c27712a402d02db1ec000c08004cd4f88b4800c9c32e4006a0801ad5003600804209df8d300000c80540881a490000e48036080004703f0a8803c0800509025a10801a02e3940004036834007a6352c00018080345700ac70802a08c4c79000014801c03303c0066080048b003408806e088e52500008c830c0949b49000014819c080251300b4e4800c05e31400420800fe900c99080a80e5b60005403a7e800ba08007cf0b9dcc81f8,
  0x80e3c500038480e0080122b038c5480fa08002b30084008026080277708eeec806605bc5802a6080078d081e14803c080085f0032a483ae0805c2f0008688006080022d03f1c480040831e590002f4803002901c006c6bbb240018408054004e048570005a042ef4001e03234000aa0c0214002e10abb0003c0830685000468805c08001330186a08028080074f10df1080182a7da00012080217d003c9c806280da18007c085380007e01c674008008034ff00d22c801608006fb003b88802a0802c2302421c8008407e3c0040080031d0de1bc801208005993be9b0804808001b1c047408018047730001e08005e7002c0480209b846c004e6af288003c2fe000000c2b5e08005e03d04404982131bc044a0807243000f4880060800d850b607c802c0d7eb4000c93dfdc00a2080144d1e91a8802a0801147041a74806408026150d8ad4801a,
  0x80c17b0006d08042080069d133f0480360800c954b68c0804008004bd57c3c080420800527008184802408001df080030104afad001808013af049404805a0842101000390801e08004454cab7480144c823c000a0949c8001a08020b90109e480a8081d9b7000bec803404d91c00e60800f6b0058a080401063e000200e70e0003008039fb00c8c0807c080005305614881aa0802e850006b4803c024da401ce257a6000688b6b7000064e95bc003008011e726d214804208009430b3c208046080036d04926c812c08035dd001ac4842208030d10006c8801208c26c000a0ac440003e080074500c9c4802a080027706aeb0800614a51400480804dcf002434804808015651c7af48042080040f0c1fc0804608009590074f4808c080079f8db06c8028092cac002a08011fb013bd88002080134501f3fc803002e42c00282178240078080123115e00480b60827f2b000c68807e59536c00be058e30001e,
  0x800b6f1cde8c806605e1e800240805b2b0038108086080253d068a7c800c08184130002cc8040091a34004205fd18008c15a2d0000a031764001803656400b4082f80900017480240881991000084855a031688012624da5400724051b8003a04c91400120800ed10020408042080700f00144c801a0802ba500a168800c51119000282fb0e0006e08103cd00448c8012210520007279c88c0006100015103a250801c3c7b1800489c5a18000c4fdeb0004204b5c400420848b510000488072080096b001cec80ea17a1500042080028d06a71c8002568f8800a803a298010008014a106e53880c2ced56c00480869d4018a0cb910006e01d62400940d7fc4036e08000a308001f30c6bb1017408002e30091e880285c8f68000608000c708001190fcc0d000602cee000c65ba7b40044112b64004e,
  0x8009e3001974808008002a5021c8c802808013df30c21c80f20792a001901d19c0003c067e18041a22ed440006080242900619880243dfd40006e16640c000a09a9b0001201bd740032080c371000c888016210aec00540e231400843d55f40014080010f03b45c8004080026900fa74800802979400125c14a8000a080011b496ca480500f32b40022345690006e28321c002e08001513163988086409f04008a91ac38002a163c54007e08008dd0097b8804801bb18001e379444000a08019cf0025c8803008001af5a9df8804408008710ac360815a080006d04b5ac8350441644022e0805df100401082c40cd08800ba0d6654001008017ff001a048008080095f00b4bc8022080015b15870080202decc00012080550701621c804208002e7015f08804c080033b02b080802419fa28004e0802c8105b674800c,
  0x800d790015b880160802e39007014803c04f7940024084bca100011480420800199789018801808c59cf000018805453718000aa08ea0a300003481aa162e7800fc08ba99d0000a083c0080b755009a60804e08006110105d48004080564d009b1c8078080383500267c804e0800a390202b0808a11a29400180800761003c54801204f308001808002ef900cd880061482b40068080217300569c801e8bb980006a08001df40284c800e080195117c530801c1c1d18000274e6ac01d2080061700807080121225bc00c8081ba1300032c8054080d891000134800a08003b308005770062410240350c4000060caa64009c4adb3400cc01b80401dc08001390134fc817a5a8e7800540800841030b308006088604005408b24c00a008338f300006c8236023890004008013eb01b2d0801a0800bcb002b04801608008e13bae70805a080047f125034807a0807c73000458800603e1440004,
  0x80c149000360803e537344001c021dd400a208215f3001098801439eec00036295ffc000c0800107080030506386d003081823c012c12197c00a208014a108e1c080a0080119b05a000802c1bae580046080dc75000174802408003d100a884801831689c006e080021d0800419006b69056a08154ed00143c82580808f590005b4801c09c4aeb00000c800608090e900ea008014080575f0016e88058080051b081528802a08213f100039c801e08000a73e7a6880185768580032083111b00009480047e7d34003008000fb080056502592d000c080007f08001370672250006029898001a04331c0046080159b0021d880440800ffb003d70800a083111d00027c8060068e1400325697c8002808555710000d880c2061bf4005a0e69500066dc888c00040557f400140dfde4000a0fab60001e022014002401e81c0024873354004a0808353012400805ea11eac003e,
  0x7f97b0002e080033b00ba2481460810489001928818409abc003d42d6688000a0800cc700678c805c0804be3002d648022077aa800680801e3d004e6880400801387014508814637937c002e0803199001650804413cb9800060801dd7000b9c80e2b00988005a1b9b6400120800101020460801a08e5ea900001c800c088b1c00d008014330381cc803c733eb40020055d0c00301700e4004608011ab001ad080200802335000af080040ce53800963b7e94017a0f1f38004408008bf30c46080b801e990021608085a30035f480f00801df90039b48038080d6af0046cc804c05c3dc00120800185c62cb8808c080152534fd20800c080c6130087c88004114fc0000e0801db30e4c34800c12082c00e406f46c02e6b0cef8013a0801c4b01d30c803c08064c700b5e4807c08045ef001134817c08162ef00016c8018cb1bd4000a08513eb000378803c,
  0x8002930f2180801031bea000749420380004033930000c08033fd000bb8806e792944001c5501c40036cd0f6800300bfdd8000c0807027000660802a029124003808502a500006480b20800fad00295880186e17080084098a00001224603c006208005115e9868809408002cf0353d08036c0c4740008080047f0c664c807605b458000c080011b8ba010802008004cd012d7082a61442540238080022d38835c80c802a53c0406080f277004ea8800c08000ad0308408002080283f007514801c085348300003c80320850d5b0000a08016080eb9d00024c804201edb0008608002510085e480d008026c9001dc480268c7b680072bc9bb4001e08058f1011e888058080006708002090e9c290078080a40f0009d880660801f010025ec805a0ffc480104110ff0001c0801d3f007698802608000c708000d304831d00de2426b0007808016550c4900802808004c70467d08080,
  0x5e0cc8004a01a624004c027a8c02180801421005834802808008414a86d480360800eed05a9c0802c0800829059668805e080008308000b303de85002a08000f10800161018d39037a080121f01fb74825c07e7140024124d4c00120801a05002340805604660c0046080091d00bb688018052338005608016d30010dc81362652c000140814ca70000e88006080ef6b001b64805a0eec480064034290006208a08170000348136621ea0001e100b8400620801b910722e080040800e17043908807424f3100022076344001a08000c718ae9881bc08000e30186808100080b573003480806e080416b04793c807c082d2a10000e4811c0566d4030c75833c0010264dd400545ef2e4005a0944a0006e09a41400100800509029ab480180800283080042500cc6d002a0803c8902d1e080b6256d2401684083d4003a0456f000124e369c005c0a148c002a,
  0x876a69000108803c0800be106b2e0803608514f900005483cc08e785d00003c815808028070022e48028c6d04400120801d95008aa88020043a4800a030e0e8006e52708400540827b590000ec804c01cdc4003c08002235908a480e4064e54003867277c005a0801fb50039988018082ed1d00006881b402b26001101ff0400018024550003a1880dc0060080c3d30003b481ce080045d0a80c081da11924400c6b3be0002183d1a100046b9f9dc00384f0b74000608592910000c8800c080ef4d001df08070080050300765080140826e3d00015880182a5338003c28b10000360800ac1004ea4802a01f64000fa165a5c015208002bd6278f880c6080510b0046dc80120200d80022081edc00120c4b30001e0bb38c00720800ffd003d50804a38167400660b10d00234069788001e07400c000a,
  0x1f3c2005b20800df325179c80e64ed55000060238540060087d84b00005c8024080fc97005a6480161bfc300030080008306e9108008264380003c083c5d1000088800408019ed066f00805c08000e925bc388064081567f000180810a080413b01a0a48052080025f012d388152080095507bc8c8004da26d4001425ce8c001029d114005008002e7038a7c80ee080c27700013881745b671000c2041d1c00040800fa70025a4801a080017f08001e70185f103009c1f70029208017d5011e2c8008080064718b9548022080016f010968800208013df06fc048006d0b308006c08095090003d080280800035a01a0080240800e6b012af880e08a69b800f0080035f005c18803408000a3016e90803c08000d30ce1a88030080015b0165d88018522288005608007c3927b8480104a412c00067611f000cc2e6d88001a080021d11b3cc800c08072c7002444824c08035b7001f54805207f650000c,
  0x800419754788802c1af0c000040d9db800080247e80004a297e000127dc2d4003202907801fe08015170411d48058087f0e70000b4806809995c005e4e52e000486597300080066110047801a5200048749f7000ba32600401986a7724002a08009892e8588800e0804dc90021dc80060ad750001204b91c000c08138b3003dcc80040667d4001a01a88800125f02540004080adcb00561c80140801c27000aac80f6080224f000c68820808005bf00841881d6080808f0068fc802a11c58800b4137e000018080058f00c7f0803a094d13f00000c814008d987700001c800c0446540004080732b0019bc805c5f17ac0082080358f00690081941c5a88003604495400343234e4001420d53c002207bee8001e3b2cbc003856857400a00807be9003174805a0813e770008e880cc,
  0x3eafc006c15048c006608017631c5ff08006063edc001e0801c8d000cd8803e08327dd0001cc81ce0812e9f000530804e2a6ebc000a0800071080011b0468c1003c1c38d800303cb808001e0800be10018e4800c5745540002c5839000a0080079f0032d080080800fa1001f4080580808153000f3082e4b25b08025e025ccc00220800a3d1f4f8880325ce42c00c0080023b0fb98c800a081a6050000f0801206e5a4007a230758005a0268cc00640af8fc004e19356000248c8b48003c083ad47000720803c08f1a801ee3ee12c00640800dc9001fec803cbea4b400181d511c001a09e578000c080010d29f63080160800335575e448006080d549001698802a16dd0c00020804445000f408028060150000c046968004409b0b47000010815403664801fa0448e401360803a4b04543880ce232f34000a,
  0x1b92d800a6080060702b7ac806002a96c00060804955000ff0800808002f9008720802a0805dc7002594809a033b2800cc080017b00d8c0801a385744008a0800167039308802a5aec6c0036080ed37002a28809c09d48001720803eb900057c8528080156712300c801e0805bfd0037b08036551d6c007e18b2c800060b2aac0050156f94008208000471003388020081f2af00056880240802b7b012ad080180e02c0002a09adcc0076366c00002405c9580162088ca1f000054801a08b804f000040803604705c003a081f60004a08006a12d00a4806008006111e634c803c12bccc008a0803b89001300809a08003731619ac80c00800c5b0430d48038080011b0371a481daaff97803b208004190055148002080008ba02ec0800c10000bf041cc880a8c9d13800160a1f27500000c80360800e350a2840802a0804289001dc4809608002dd0ecf40803e0802ba50058548028,
  0x456bc009a08002a50f202880541510b0005a0800b0327d05c807e0802ccb0baf60806e08006c500a9f480b8080a2910001ec80b00f736c0018080c179007eec800a08004d54a4bd08024080fa43000b88802008001330e0f38801603af2c004404b2e40166080f2db000648833601a9dc008a0218e8000c7a913000500800c890023f083041fe4680122188e340012080136d006040801c3487380050332df8001608001513e466c802a21703800080801039000de88112080b2c3007b6c80260a5b88d000008801e08123230006948052089591d00001880120800925002e5c801a12569000340f1c9800208cedd800a219888c005a08f4da5000010848408007c91cae08800e04ad4c00060806f4d0046a0803a0c306c0042328f68021601fb2401f8c8958c007e080074b00543080560800a9f06904480069849c8003c02e220000c,
  0x268dd00038051500015434534805883698b8000e0b707400301631e4000a0e4fd8001e080677900087c804403cdfc001801cc8400044f91ac002a080266500241882960805dad00aea48048084594f00050c800a01a4d800c60bf0ac001e1e9e1000140457a800300800191028028804e0801931215d5c801e2367b000040800dab03b568801e08f8dcb000024805a0806d39005f58800c080d4330008a08012426c6c01a6080068385c61080241aa92804da0800f47001174802a3fede000401055a0001e0728dc00020802d4d001360801e0ec66c002a7adc70000a081275b000234801e08000e9064200803e0803cdf00ecbc801008002e728f08c80bc0873d45000034809c0817c8f00023c80041819d400680801a170762048016081bb2d0002708018034980000e09637c00520850cf50000c08024118b180086,
  0x2a88d4004a434a080024084e03b000140802a56047c012c08044a501bc8c8034087eed100005480681f6f540024061e5c00542860b40034583d4c005a51ba3002fc081f03d000c28834c3894c0000608529ff0003248068080079d0065bc8022080f2330046208008032050001e7c5b3c001e08000290800167286a19003c029ea0000408001c1073908802608067910013648066080108713f480801c071b6800620b6e0403be03fcd8001e0800a7b00f804802a081f4cb0007f8802a3858e4001a08001df05fb108010080024101ef3080060801bbf09b7e480020802fdd098b40803008004b11058608022080007f0882e4808c1f98dc000409228c000c7cd9f400cc72a02c0086080247f03e740807213abfc00100800d6963a0bc80380804cf10053ec805a080f863000628800a6cb16c006201eec0014a08002232caf3481000af41c001e,
  0x8001190fdebc815608003fd006160812a1dc004005ad74a38014c43b88000fcd8a8280288685a780034080ac1500039080126bf3f400de7b7650005a098de4016406c5d40124080018d080032b02f5d500420ad658003809dc7dd000008805a0801ac90111a4803a080cc610003f0801263996c002c080153d000af4805849a00400141188c4001c080017f08001af02be6d000208004c70bef408006060e740018080aa59003b6c807e0801319398ba8819e080da5900047c80e208080c9010e1880784a989801680d10580024080021d0800223054a81001e080011b0afecc803c08000a302994c833e08005ab0a315080d604b3e400901747d400600808eeb000234809c2e80540032087d69b000068803c08163070009708036080b179006fac805407174c004609bf1000b6668204003c72358400240449e4002208713fb00012080080e54b0003a,
  0x800a7b19203080e00810efb0001d0800a07e45c0038080161303686c805808005770173648096055ef00036076644000c080065b06542480a8426fcc0008081a6d7001d9c805a2924a80028080023308002e7023f290104080099b068d808028081bfd1000c3082660804df900587c820808004fd014ebc80da0802c410122e0806a1b4764003216b0f8000c0801a23003c5080181719e000240802ff50005788064080008b086790800c08001010227e880fc09ae0000900814791000660808c05de38002212c14400020807243001480820e412a1c0030080061f0a37ac801e0a5be8003e08000bf08005d1015375001c02816400ce12bae80024193d90001208001b103f94c806058fb7c001e6afa3000040800443008f58806e1b7c0c000a254868005456a510002a0803f410042e480b0844c0c001603c9f00006080353305c3f48032080011501e920802a,
  0x2e114000c07eacc001673d538003c0808777002520802605107c00160ccf48002608017f30b944c802a08018f5001af8803a080018d080022d045205006808045a304d53c80229de600014418fcd8006ecb9dbc000a22a058000c0801381010a108008185fe000a8116a7001f80801d71059ae080d8958df003000803e6500845081b002021000ac0892d6b00004880020800ae50fab14806c0800b8d01033c80280806d73000984802a0262f800969c803400060b5e00003c080075700b3888030602298002a08005cf0116ac800c01e144002008038e1000a9c808251a308001804ac58003c0802e97000cf0802a0801a3503b13c80da0804b13017348830401f2c0011c0801c8b006968808808006172028a880260c0409900000480640507cc0086080097700c548802e05bb9c001e08009351b57c0802c026de801a4080327703ca608148,
  0x8010030478248016080085102f0408002205d84002e080074b0b32e0801405fca8004e0803d03045dac80b8080215f02c69480380800b15245a448022080269f04fff88044080051557cdd080d00610b000d8081f825000f60806008000f1080013d041821005008007371c78c080f43aafb802b8080597b01e9d88020659588000c0800125080021d02a111002408092b90002a8803c080040f009bf0801c973ab8002cab4f400060080743901b28080de05305c0052080085d0f3ae083d2080060d02bd7c80502a178c002235da98007808004ff009e88806208014a1001d54801608002b3d55088806808076c3000548800c080406100fd708072036404001c1669740012271b90007208007ed00ebd4804a3e5478003607396c00b208015f7000f78801e0dcf1400f20a70d8015008001b11abca880be0802a5500186c825a0804f6300048882ec0800313049080803c08013f900fee881c8080032b84aed8800e,
  0x23dec015003e66c027008631430000bc80ea38a8e000106ab180002008000c1054740800408085f90019f8800e081fa6900091c800a0803745002ef8803c080174103c51080180800eef051f60800803cd7000520810111000c0c803c080869900bd6c800c03354c000e50000027ecc26c034080300d03aae8801e080002908000f107b445003c06e67c02a208007e14aabe080b2080241900fbac83980806641002344802e0800293009450814c0a683801381f04d8001207ff6c006c0811fe30029748010080075501be3480080829f230000ac802a6157e80090094036f000038802208002e3080037100d6a5000c08011e700249c80060aef60003e11b3fc00a6080384701e7988006d1f0ac001436901401da0801a170020f081680801f9900d460839c08017b9078a8880a610c80c009608023e3000bd0802a08001c100ea9c80306314f400660802b55005af080200802b4b0005b08274024108006e,
  0x8018df001d74801c080c34900213c80060804445002a78804e08275630002348012a08228002c08007eb01ca90805a048acc007e08013d5009a608030bad6c0002a0809ce3003f3480300a991c009a080541100514880268fb0c400660848877000040803a0801ad70015cc842e04a6500492080051b04a95c80460800827006cc080260cbefc000408084830008c480601b5f34001e6007b0004810d6a00036237e640008b6284c002a04d3300030080153d01903080467c8a14001e0517380006784f440024a2c3540018d544c4007a08003a911cab0803a0809ded000c24800e0651e0006023a2600004081589f0002e880f8459c28000416bf60001a0800859c84844800c0801f7b047aec801c080154133c78c805a04ee58008615970400e402bbdc04c008477e90000fc8002087718b000050801608007610104f48038,
  0x80094d0a590c80a808100790009b4801a610a200036080144d014ad480100808ad700024c81fa0801345002d2081120803dc90003b4800208002570822088040080092b00a9c8807808168c10001f8803c0800a3900f3f080a401d5a800100505f80012095f1c001208672e30001e0805408011c5007c98800e20afec0126915bf0039608001df080026900d0850016189558000c0800c41031020818c080156b0093a880e0174bc800ba0801db7010e6481ae08000970800455077269002c08371870004a0801c0802753016b78801a0800c890804a480c408000131a150480ae050070003e2c25a4001208423af0000d08016badca400a8080031303edcc801402aed400427cde78001078e17800020d3f0c00100835e0f0001bc80360800dd35744e8830c080220f001380808c04cc58041808c4d801987ddeb8000c08005f30bc9d0802a08999400426429480074080259d0014308042,
  0x838ef100006c804408000830fd8a4800a08306fd0001e0800e080026517b8dc801c03d65c00240801d4b00270c80200800b2905e0248078892de408020e9f70000e08004c109cc648006080161b004358801c0800a811e71108078082fa41000300800c080650b0133f8800c0806bdb0067b0801408025970009088016080321d045f3c8068082306500022c800c1ec97c00180819a2700013480880844c8900012c8012080016704ae50802c441ec8002e08007cd041a84801818b5a40066081fd7700018080b41064280024080003b0800061b2fc51002001c210002808020c5054fc08014c04a78003030365800049cbd9000420242ac019a08f5aa900002880e408164e90000d081620cc61d7000004827608002a100a580800a08006fd03d704804e08043c700b130805408195ef0000a88060031a8800140802fc3000dc0800a0802e6f070b0c80ae5904300024080015b080021d0778f9003c08003470def30802a037854000c,
  0xdc247c00043e93940072080059500a2f0805c01e8980012080b7cb001f1c80ac080015b0c1aac80080800f0702546c8022082ea801340800c9503aa2081a4361ac8016202f75c0096072b08004c08134d7000870801207356c000208009d9076048802a0b6bc40042080db250021b080044e0888000c0868573000090809c211128001e01dc7c002001f31c00161fa850000608011a703dfa4801e0268680014072560000a0805dc10004ec80480800c89007a7c807e08002f58d4d4080366821dc005a080018534dee08200080083f163a20840e01c93c01149f262c0024061a3c000a08091c9008b808024080018d00df98801e08b145100003c804e7034a00006080015b0800175015d5d009008051e30034a4801a0800191070000801c07c908000c08334390001b0801e08000fb01ee7c8006208938003608fcc40024c4e65400fc,
  0x8006490088d081aa084ce6d000034842a01dc880006142cec002a028698001a0800cc7002c6c803c0c145c002e080413500042080601000e0002c08010a3002458801002afa80032080380b01758480820254400018639c900018d67ca0007a080469d03479c80460802c3900bd6080da090504900001c80a008005cb12c5ac80b60802fdb006b808084080011903b2e880700804c01037128807e080032b007c74804a05b5c8008a080052f01348c801c082833700083480d208066d10009d8823c2293a0032a200824012c0818809000844801cdb2f7c0066068910000808000df02c060801e0801d350043e4803c080266f0c8cbc802208000c7093528804a15a244006408003013e634c80e608002ab1d6bc08226085134000608abfc1000018804a03e93c000a080e32300414080380800f250be43080fa080036d5f289c8006081087d004290801e0801e1701a7fc8072080ee7b004d70801a,
  0x74b7c400540800eb7005184803808001150e24b4801608004a30991988074080007f08001994340f1000c082fe2b0000c8816c080070905ec808252080011512e94c807807044c00660500a0007a451cb4003a083fb5700034880b678bd440012080052f008048800c0394f0001607196400680802dd301829c80480800d4f007954800a0982b00014080018d06a01880461016ac00140828927000ba480c66f0128025e08003fb01665480060801ebb0157c0801c08006ad0479e8801e0802f5700261c8090082960b00053480a8036eac03608f214c00ec081b4af00067c803006037c0034b56b84000c080b165000cfc80120801039008340806e0244b400480801dc502aefc80dc03954c015208116770002a880540801db306c1f08004081002b000138801e2e2ef4005608002956ee820c02208002abd84944812e0889197000140800c080085d967568806c08001198813f0814259f034006e,
  0x125838009008069e5000b58805c0204a001de0800fef00339c80c808001751453dc80b2080010d08002cf01437100680b6e6000280804451003e70808008003f1019e70803004001000162a8dcc00300801bd1054f9c803246190000d2081eeb10010cc810e080009708df408072080085306a74480940803ee1002574802a2e2ea0003008001395ce38080600adf4000200806217000c8081c0090c000228080011b0e43908296080ae59002284800c0316e4004604d9a0000608001c937e114801408008f908a94480a03096fc0008bac86c002e080002908000892be0010078142bf001200800e170021f080089c7840001606eafc009208024a10040f0801e08079a3001a5c800a08002e7045c608066100001358b72cc0620802221000770802a05026c000c080015b018bbc82140367ec016e5d4260004408bf5bb000088806005e048002e24c444002a080103f0190f880c6,
  0x800d8b00388080641499580018080005308000fb185c59003e0805f6300148c800c02a3c402be080047f207758808203f2ac009008011e7003c0c80146a6a0c0028088244d00015c80c008016cf000ec480e01eb3cc00900805eaf00038c80245d3a0c001c0800d4f001584803c0809dc0044080397906e5dc8058080c9d900057c8024096310f0000248006080006d08000a3085bd9003008008bf03ade8807e08026c3006ef480420de55802ca0800bb97042a480a80f87fc00080800e6b2cc1948066081d3b90004788006021fbc004294418800284c2fd8008a0804e67001f8c816e2c446802e408001b70b744080fc9bbd3800048b5b40001a0baaf4001616782000240800bf509bef880a2080076d00675c80c630763800560865d91000164809608013eb02377080360862ff300004c801608017f30161e880c80800a1f00e6788022093a18500000c822408000c5080010709cb9d003a0fdea800a8,
  0x821be1001358802408019c7000e30806608009a9006a7c8078080b04100017c801c03de6c000e2e8320000608008dd052dfc804201acb0004e50a41c004e3b387800720beb5c002408005950d0c6480300f1dd4005e0800287085710800c08005cb10ddd8803c080001d08000610b2801002c0801db7001288800a0805171001fbc8014048c7c00a60800ed100402080e00deb6000900800175211ac080ac2ce30800066fa19400e48385b4000e01e3b8004208bc8d9000094802408009e306036481b401f02c0044bb0e4400246a01ec000a3092a000541da82802ae0c7a84012a080010f019f088080bf79f802c40e8c00001e0799cc000a0800f2901263080241d94180006326bbc00a804adcc001e0797d00038215ea00004080afa30016988054094a545000030800808075890132e080040858b6d0000d8808c,
  0x80585b0003dc8070117264000e080325d00067080220ff9fc003808005ab812e24806402f67c000e03fd880042175a9c00660806aa3002b488066d0f564003408006cd95ddbc83b064c91c005a028d0000220904bc005c08000c5022bac834208553150000808054338a9800520800b3f0178bc803208087f70010f0801c080189d0b10d880e607fc0c0030095e6ab00001480340808acd00540c8024081f2df000114800c04d184000e071eb8001c1a01f000440801f85009538800c13a270003a08adcd100003c802c0827c17000f2c801e01a008008808001f31a1378809e4d8e94003408dcc0f00003c8012080016f0e29b0805a080413b00b88c801e03fd200162080064110aa2480de08535af00006086fc080413f004098804e08001f70800223022d95001808018df00090c802cc84e3c005a064490004c0806811003e2880240c7290000e98b484004e,
  0x802135002bdc802e08000b5080011908e0210018080e1d1002610801408022e1029d0880de0800b1100283c80160804fbb000720824608000c5080045501a3f500d8486a5c01340b7f2e500000481f6080011505d39080fc0335580230080b8c70001a8801201dc54002a17cbc000100801949007ce080020804c010009ec800c8303d400a628855800021df204000c08005770039a4804c0800c4103ed54809863c3c400540812b230005a480400f1df4001e06c330002c0c76480012108efc00220816f61002e508012654084007a080020b00a40880e4761bd0028cc5fdd800ea02d7a4000676c33800300804625000a98828268b22404320877ec1000030800c0800db701a8388008cad51800060802db300073480180803899002ccc8042059d98005808003f1004338802608000d3023a8c804e082d60d0001308006702f440004080599f00057c803c028eb4002c,
  0x11398800020b85313000004801cb5b9540062080136702b168800c080218500433080940800c5b906918800608003370800883005fc5001a0850f1d0002f8801648d32c001e0805c87019f80800208020ed014024803a08009eb004938801a0f2654005409dfc400520ab1c80056081c0190003d48028a4022c003e0817ba30003b0808e18a0d40036ae3e2801b8093ef8018a0800eed01bc8480a208009c705a6c0835008002c500dd60801c2f0d7802a008005bf006078802a0821451000f6c801408006410024648018252a940018081cc13000184804edb0fb000a0081b08b0000f0802c08002d700a3d8803a08003a902229c804edb10c8000208190210005a480120800f5b004f60805804e0f0000c01b5580168b4fe88003c217b90004e080052f0303fc80560800b2922a618801206356c003a0813b29000c30801203a374004808041e70024cc804408018b900164c803c,
  0x80093552271880520801c3d088074803cb29b9c006201fc48000a08005cb08c2bc80180d91f4001e080ce0b002118803008035bd048678802a09c51c00320814d73001a808028080010f5943308018413100007e8f6b7401ca08088190024b08012041fb400161b92a0001e0800f4d000f9c8012080007f02db4080300802b4b0016e0804a6d7e5400820801d3f0999d880a2281c04067a0800dd340c33080243db3b800061c804400780800abd01e8cc802202be4800360b979c001401c9c4004c2cbbfc00024dda2800cc080018d08002a101abc1004e16160c00847be3bc002e080130718bdc08032020e54002208001a30a75988078080072703ed18800603d3ec003621c57000301f06b000320800463018ee480b4081c6ed000c4c806a5818500018080058fa272008078080398b074790808059597005d07fe7100304,
  0x313b0c000c9a4b2c00020809a25000bf0804e080326f005aa4806a080096b0643e080c80800de700805080d8082d0790001a0809c477778010802bd480040080188f0946c8801a6549f40036080029300806880060808dcb011644809a08038d702fa18803634346400320802921014948806408000bfaa14e0805a08004cf4d751c83ae33fab00150080003b3750f08030150ed000960800a930074dc82820801db702256080260832f9f000634802e2a7518009081cbe80060657978005609d0e4002a08006bb4864b8801008048550062588020080a9d90003988040080d3750001f8800e2fa1e40022080011b080040f044479007a08eac8f00002c8010062994000e0801ea107e6b8800601bf94004e0800515002fc0800c080028d0113c8803407794000aa064354001e6217d004a4080565f00129882ac805bd0009c080071f00d0e8802a45be7c00b472544c0012,
  0xa2030000e080008908000d30f929d000a0800013080015d3471c100ba080038b089184800c02703c00ba559a4000200800ceb8dce80802208000e5080019101ddb5001e065100001e08308b70000cc806c0d86cc012810c07c00ae01b5c000ac0b94a8023608001f30fd00c800c1f457c009c080aa8d00046481e408024b501158c807a080236b050cb0804008002ef007a10800e08cad401aa08001cf19fa8080188bec10006008003370fb510800407f60800060891897000114804808005d110d22c80302c6094006e4d9e9000dc2297e8002c39872000660800aab05dff48030083d7ef00005c808804b6b4007e8459580024080335b0875a080ea4ec72c00060800529020940803c08111e90035e8800e1e883c013c0803445030e94836008392cb0001448056034dc8008208012230f909c8072080097106eca081daa267d40020033e3c00780fc1340028,
  0x3749e000302a5e400054085c18000408614f50001b0805a06dadc00480801ff305f0dc800c26e944001e082814d0000a880440a555000ca0ecebc00240801cb517b56c80140804255005ee4811408002c5ba361c80460800f59002bf88068c67378002802f2f80132080521f00b06481620801a3500eeb0802a080db8500012c80080802b990811fc803443973400e00803e57002e948268080049d465834819a080020900cda080124f1864001606aef0000e080f499004a848102236c9000ee6b5404004e161478009c0285c0002c0820c8f0003288004415da0002a0801e4f00abfc803208790d5000038805408001a5080022d09488100ba08000430e37648078058e2c008a080329f01061880a08632f8002008862800120800851010ffc800a01f8f0021e029ca400e436f1cc0228d4799401a2090bcb300004880560e06ec008e,
  0x75571c0252067db0000a080026b2bb5dc804808006bb092f0480180801e2b04af648030022c5c006c02d30c0012080015b035640800c100f6800023ebd74000c0802ec3005dbc8022d5d008005c080c091000230805e3e5dac007808e0a4002408004d52675dc8012080009d08de8880380802c23022e58801001eac8002607daa40066080096b09d21080466bf0940026080358d0285f8800c378ca002883c7af002be082207b000ba482140800d850039cc80c608000f10800133153421015608001c999bd248024303a740032082868003608008bd00e5b4802809f75c002a08381950002b8806c14f6a0000808004b1003f70803a02fa9c00201643240022084ad3b00010880540802d0702c250804a14212400280800a610019448050c30cec0094083e93900003c812c08003a9092784808616bda0021002728003e4034cb800cc,
  0x1ac44004e08003d100b4a0803cdbc9c800d612560400440871a8f0001ac80a20800e8f00d3d08006d66f64003c4ce58c00282ed13c02163aa370015c08000b508cb3886420d4d0c00720815f7f000210800208000d3020d8c800c08028bb001294803a080005302f940803e2450d400340800ce310fd1c801a08000ad0bf108801e0800cfb003ebc8012080071301724880044449c0000605268c000206e4b0008403b7e8001669e724000e08010fd0e8a2080060800f5307e2748012080011b03faf0800cc7d10800467f101c001a080010d01af68806c0ed400000c04f448001e0802f4500058c80360806ff10005c0801e20eb1400a0085494900009c803802849c00e8d6f71c004409f533b00001480962cf8d000540804bbf006fc8802e0841d1d00003c805c0801a2100d8bc835a0489e002622bc6a400083584ec027c,
  0x80016f06ef64800829ee1c00060e08d800186c840800220f024c0228080e22b001524814a080025f3a4c4080420800527738ad481a40800f29002c4c803e08001b108003a100e3c9003008039bf008408801e698714001ec832a0000c103e38000c0816843000170807e1e7954003c0806785000a3c801805a41c00240805cc301c87c804e0617780018c847a8002e0800ae702bd348036081d23f00189080620ccac40190087553900003c80e6080011b4b35c0804008142b10000c081200800013080014b11100100e6112274001c1337c40156080033702f5b0804409174c100002882140e0be0027c0c298800560839f1300005c8006080ba610003708046335acc0002080038f0e28e0801e0ffa840006083470500056880780abc28000c08008e9022f10803008038ff005570804685359c008408012df0cd17c80260b04d0006008000c7037ed0806a080048100fd5c8020,
  0x80018d182c40802c12d198001608000e3012c6c8024080008b0abedc80143af8f400220b5cc800421bbe44030208000fb067e8082560210e4008c080ecbf00023c804808012710e7f2c80fa53de28001289250c004208025e100189080248746c80002089446300004480241c5c34000c08116450019dc80820800595011b208020098cd99000020803408000490b1588809e0800e2f00358c801608019150042f08062080125f003f1c800c085f3c30001fc80f410c55400864c4e00001c08781070000788066080709100711c80e402f97c027e080026908003df0088490046b4ee74001a080328d000838805808b8a5f0000188044062fc00064081d1430017e882e22b5f5400864cfb2800280801ae3002e0880500801d4b00c908800a0a562d300000c801e08f0f350000188044080006b2ad0a0801608005090076bc801e0814bd30003a8802608368e70006a4804e0802b3d003cb080f40800c41002dd8817a,
  0xb56b0c001208023530471d8802c08012b90016f0803a0828fe70004ec802608002cf1af11080400813ba30019b0805a0befbc00060801a030216f0808ca892680010080a3db000c48802c08151bd001ba080d8369f10010005127001880259a00046080052f083c1c845c0fabe4009c08002b300a11c801e50a1f800440803c1f004de080b22db61c00c80800c255c41e4803008003550252f48046080013911514080140801b3b1e1ef880c408000d31f5ab0806ed5911c004e6cfec800300800de703b3088066078f2c004c080139f133f8c80240805243007a64800e0290b0002a08003c7058034809008008e9008644806003a7140054044e3c00120fb830000a085dac100009c803c738dec0024085deef00005480020801df501970880d001b5b8006e068e6c00d60579f000da08b483300006482da3b65c8009e0805f6500f41c8018081262b00310c802e,
  0x48af440002088f89d00003880120988dc001c5905d40014049e2c0078082d01f00064480181faa8c002808000ef0e823c82460804705002388805008024fb000878801809fb29f0000088066080007108001190debd5053e10b180011601a2ac00160801f01001f08804230a08c001a07fc70008202d2c4000608006d32bbf608086081485b000cd4806c08007eb00ed04805a0804c0d0037e8801c0800b6f013830802008011c5001790802e2221a400c809ac340018af6c64000c0800e590011cc80246fd394000a0803ee101194080a227d4dc00a827045c001808004c1375c248006080010102c1f0805a053b7400680a1164006a4f3e1800b42d00f0051e082fd970000648142080d8bf0010b080420800115080016f01b0b50074089e3b70000ac803c07d36c005408d1e1f00001c80b80806e950108e48002063f700060082f029000050803acad4b40048,
  0x291ef4003c08006df21d11c80265c9b90002a08021dd0056cc803601ab10002804356000600804133000d20831a2710540004082c48b0006e48056198fb805f454df90005e14c51400080e540c004808001d3033404800ad2c360001a0908d9700001c80460800e8f0abc60800e08091670007c4800a128eb000060b046c007a0816669001f908004080011b080017f0138d9006c0800ed10a95f08012247854002c082dc1100039480a608004d5021e5880200f171800600801885067888807c0801fb50061b08002837424003008067ab001ae481ba08007090f3b28801a53fa5c000c08009a97e943480464568a0016408007b5289e08814e12d164015e08003010061c0831e0966a401840648cc000e12cd60000a08014b1001aac804808006fd1da03c803208e936b000068801c0f9d200066080582b000a5c8006080028300ead8801e9ff72c0078,
  0x5e1b00006052da4000c08014c0058080bc330017f480920800a6f05b648806c20bb8001c0087f00030008016150bbb00840a1dce0c003aa375c800ea08026b3006bdc8024034ddc0048081736f0002648032080b2d3001228801009566a1000018800c1abcb0002c10fda8002e045b64000808005cf009b6c8054080065504326480108859fc001a08008db029510801208043bd0019e4802a2acff80078080007114bfd8809a0c4c440056080310903516880180332f8001608001bb233ebc802656f080005401a6d8003a08040610167c480aa0800f6b1d191081e4080c03700661883840800647002ac0817c080b9e70007b8802408017c91ab300801208042dd0132d48064599eec002c0c4954015a08002692048b8808c12ebd000240a354d50000088006abce4400280801565005a3c80660ad580000208477c700043c80be08115d9003f008006,
  0x802ac5007e54815e02ca38000408006a14e2490803808003fb3daea08052089cdc002a11a168001e7bc72c003681e4c0001a080031d00d48480d837c1d400400800971aac124853c0dedc400ae5b6c1801e6b3f98c007e08003c702abc080a8037e5000227aec74006c08021c1012f84800c55d16c00240b673c001808418f300008480020811a1f00094080647eead8004a264d4c001608007f7bfede8805008038a700e03880ca080035b2c262c80141160cc004e1255c00058073ef0007802796001760828bc01840800581017ebc819eb01690009c0802443000ca88108933eb801a00803ec3000e3881543087c0004405bd48002e080413f010d94806c4ba704000c085e46500005480540800b6f014c6480140801c2b00cc5c804208040b1023af880460800b0303dd948086024080000a066e4c000e,
  0x800e5d0849ec805a0a4d88016e080ca8d0076b480b408172f10002ec82d0148fcc000a11772000980805b7900091080900337d0000a08005e70039fc809e0827c0004608883e50000fc801438abfc0078080545500032c801c0807a5f00f7bc801e080001d08001c10aed09000c0bc97000204c1090001c023868000c546a8000420800829002724800c8c523c0014087673300003480462e8270003208eccc00dc56844c01e84112840022080003508002393b2201000608020c50022ec801208004e1078c9080142579d8004008000a7080012501bb89002a034824002651bdf800dc01c0b000e408006176e25a880ea08001af265ac4850608051b900368880480807d77000d28802499d730000601dc6c000610000832313888076080900d00d1648014085f3d10000348048dbb294002808001f3080037101827d004a08004070213b080e408010e7008018810c08001c900e970801e,
  0x8becf700003c8012082fe690002708018080074f00414080660818d09000504801408067e500e1f4805411ed2c002e08017c927ce88800e080154902fd1c801e0fd33000400801c730158d080080641e000180812c770000d080e4080fd19000ad880780809e230068c880fa08003c705559c802068c4bc00940800ed56e4534800808000b503c26c806c264a4c000a08005ad7ff6e0807849aa9000541e25680008662ee80022618c84006838ad0c000408006a1007fa48026081458d00113080c00800b290083f0805808002a5781c2080621d62240006080042d004730813e43753c02da0835f2d0002a08030055c8000de095676700000c8060080a3e7000e04813202592001020800a4915123c802a15a48802120808af500050c80282d3f6c001a08006652062a0801c08000a3036438802c08245d50000d080e87e7140000608000c106165c802c0818dcd00028c80360800f950850f08072,
  0x1358700024046ea80066953724001e0ba540000e24376c0078083c8f3000214801202dad00030080041900f230803a07df34001449d104001608004e1c10548804a0d5dac00180812f2b000f448022080042d005d608044269878009a0800223080094f007d1d00501e4124004c080550d002f1c804e087d4b3000030803208019ab033a0c80185fdeec01ba080089b00b17884e80801d9914a89882504171f8013e08cd58f00003c801208964ff000018800e051c440012080074b17dec8801c030e4000200811221002a8080160ad41bf00000c804e0800dd30028c8801808000a308000c12b88b9005008003b9012e488004080634f009a20804a082142d0007ac800a0800de54781e880320204ec0042081854d0001108096080a6e70056fc8036671f6800c608d747300001480b40804a810003d4807002b74c000604534802764c8f0c05060801ac902caa0804201c4440064,
  0x802353001cd480980800f47044924810626fc70006c083e6ff0003a8845696644401aa0827b29000198802cb05600004e0802fa5003fac805408066cd0077a4800602945000281924e0003608074a7000594801e08002870078a8803c08000f105bbc08026080654b003ea480120302f000121b7d540034080069d07103480c2061dc0021c132aa8004e08015cd02428c80160800233015fc0802c082f1c1000128800a045264000c1870a4002629be50049e1515940120230cfc00ba0824a2d00020080427d576c002208003470a4dd8805acbfcf4001e4009f80012081830b0001ec807e289428003e7e2e9401120810a7b0001c8803008001fd01ce18802408007eb002520801808002ab013f508006485334000c0e53bc001208016d90cf7f880180dd1180038063368001e0808c81003a3c802e080191b000f30817617326c045a,
  0x8005d100e4e880906fae38000a084eb6300027c81700803dbb001ad48058081f6ed0014648300081afcf00036c85220a51b000b4080be21001308803e024ed4006a082ead50009d8803039d9f800140800ef9019390804001d8b0002608f584003cb562ec000a080011b079f68804a22b3bc00120802bcd019b20803c080570b002e2880b401cd00001008173ed0002a08036080ff8f0000e4803e081daeb000148806a08000c127908480020e7ee0000c082d2510001a8803a080009707e8dc804408002e312ee548066bef7c000243e0e7800248299d0061e08010870dd2fc828208001bb075d30805826b74000500800c83165ee08030080268f002b40803c033d2800100b755800120810189000174808cca1b94002805796c000608053ff0085b0803e0800cf101e1f4801608028bd003618802a05f0c400740800593006f7c804008016cf00237c800e8065300052,
  0x195d000036bc5334004226591000120f29b4006408013272565cc80620ab4a0001808618df0001108004081cfb500193880382b3fd8002810001670b70a88006a7f454002a79e2880042a6875c003608079b1000a08800c0800dbd5b440080122abcc400501923a4008205fbc8007833fc180012180001184e874802608002595468c8821608021f500078482105faadc000c080a7950001fc86ba253900000a24ff0c00120763980014090661f000020801c08000e90274988048a2be68006c0800199a89300800c080161b001d2880124641b400260821ad50003088010080011508001b118a729001e701964001a0800b6f005cf8800a08164e9002724805c078cf400880800239011c7c801437d57c00040817b5d00054c8038ac585c005e0803c0d00219080060e7eac0036098478002008006a1002b188010080058f164ce88050,
  0xa875400100d8c3c002c0804d95003e5c80a808002cf04225c8034080327500d254800c1450a4000e0c5a3800f408001bb0d1b2080f024a200001a080010f080013d2850ed002a174c88004808015410030688016080079f0045e480140336f4008844558400361aa3180044c3b87000a2080281300082c811808081b30022bc80080800b9b0160f48070265a7c0134080493700c374859408000c5136a8c802a065218005a0801d350197b4800c0a2f4c006a05a4380008080055115dbe8800a0205a4001e29863800369cc114002403e94c00424bd9500078080009d08000c7b83b610042080038b024c0c801808013f301abec803808092d500044c800403b7b400120d97700026080092b097d9c801c0a18d4000e080025f1417f080e80800e5700336080ec080069d0f4a3882b0086b78f00004885820801e2b01baa48054081eb5d0000fc801a501d180024,
  0x800a8501d9488016080017b1a5fec8030020ae4002a080159700dff880740800097234440800a08001bb0221948020081fc6300008c801c0800f3100db84801401d4dc00c41eb3ac004a08063f50005908078082c75500098080b44006580096081052f0013f4809a08b8f81000018805a288f3c00b00b332c03ac08069f7001fd4835608002770fa16081ec035a6800360301ac006603eb70000a0825345000834800c08004d50092c48006082451b0006a8806e0800da302cabc802e529e60000e0811aaf000314802e0800d0f597b288024370e600026233e04006013ea7c009046fccc00d60809af700031880742b35a00018b00150001c2c305801ac08000c108000d3017e61001e0801615034d848046080dbaf000a38808627af3c00b20806b930004388348738d6800540804eb3019bf08024310d58006608e44c00240800f950024fc836802222c000c,
  0x8001f32bc58883b2210f9c007e203f28001e0ee9bc001208245bf000228800c1e8250002a8b4bbc0080080321d02f60c80722d1708001cbc4900001239e8ec0068080b04b0003bc802808014b7010d64801894905c002a080090500205880200871837000038803a02d92400aa08012fd24563080c0024e30003401c518012201a24c00120800b652c74608010311f40002008000256ac4808012209564000a08059e9016248810e08775c001432421400040f158400c6847dd000c608000b3046074804a08e74f900001081f2083112f0000dc82ca04aaf801f808004a3014a088034080006bc1cc80805a5cdbf4000c08050470098ac805603401800c008006fb33c548813608003a905cbd48158b2cacc001c080d393005e5c801e08482590000a880120805c8700099c806e0800c9500caa880460b7444002a08052090198188008,
  0x663e1c016805df24005a08013453751c880380cb468005a0824f2900088c806a0a93e00194221828022c08003fb1d076080540800409003918800e26641c000c0802fcf0004dc804c080024101278c8002020a8800b42e5d00002a08080f5000824813003bdcc0236145760000623ae9c0076146028001420584000060800a6700694c80101d7a2c00320aa870001635d53400bc7bb984007608000710a7e208098080013700b81080b8080028702af00825809b8b001860813f87003774805403e334007e080043f025e60800e2432240022b919c000302ac42000080802b3f015eb0801608002510104dc804a080de3b001750801e20590c0036086d18f000068801608056e7000a8c8032080141b01b7d8800c0801e17005840806c08009230021e880a80800cb901bb6880f002955800520332ac00980761b4034e,
  0x80046301023c802a0830cad0007e0801208002690440dc8038032ee400160800e21012660801408000c504e9f880702d49c800bc836c60000a09004bf00003c800e08006170031d0801c0804429000678802408026530479d0800c080a421001158804e0813c4300069c8006086eeeb000030804e0804229003f3c80240821727000984802a0d6b78002c01b3200004571f3800ce3d3504000a0800c910028f8805408066b90249c080067ae17c00ae0699a8012e08166a30001f48546dd329003cc2b7c38001c02ac60000c052ba8001e0801525010efc80422ad4e8002055f6b8004801f0a8001604e60c0008081345d00027480160811fab00093080060807d75001c5c802abe1550002608003770098bc808e09208d700004880aa08016f702ec4c80240800125aedf84804808005cb0098e4805e080003508001619053a1000808022e51217f0800a038e74008a062a480066,
  0x85f9c30000a880422730e4008c08023a70051048310a97a6c00500800c7700156480180808eaf00b4a4803c5152cc000c2e3984003a0b14c8001820c1180020ab9f880046081855300108c8212080042500da688466765da400080800f67001e7c8078083d3d90000f4800409e35b300000c801e4dd3a800140800ce3014d408006080640900f304802808011a708826c803c08ab3190000848006a751a000ba080018501188c800e080147500bad0802e2fd30c0008106a5c005a53839000460f66cc001e08018070083888020080004908000590b7729002a04bb0c009c081e9910010e4806a0807a4b014328804e080008908005c90354cd00022d34b8003608004690f9034800c081306d0001f480840863b9f0001fc809c1a07a401ea32da50025a0824f3d00026c8396b7d03001087a3260002808013f301f710803008194210004b0805c08a8eed000058801201d5c40070,
  0x8b40c0034a4124c002a080101f03846080440c74f800780803e330067a8803c0804e67000f70806c24d3a8004e03ce6c01380378d4010c08020890298a4803cde1f8c01380800095120084801e080032b0d8bd081e80800b150279808082482dcc0042039768000616461c00f202b1980076080057703ff8480a40800d0f38473c81b60efac8006c01b0d00022080025901f9ec8042080006d057288802a22470c002090c21400c60800b7b01f718801c022470001208018550128dc8054084c0c0080549ebc010808006c5019a84820208000ef06f210826c0f69880006c6a60c00cc2708fc00480800aa90096148022080002508000350de5410006080075528c38c806c15258c006022be34004208000a7179f58800c08002d700900080b4d7a888008c08002c5080043f009c8100780bf9b00016805f44001408011ef0043fc800a,
  0x790864001e080675b017b7080060803191011ecc801e06b3c800581764180038080025f6ea4a8804c2a7290041c0494980070085c9800060e61540050080122b05218480160800503046e0085240807c07000818800c7b25a00022589d1c000e084d4070000408018080249b0951b08028066cc000082b36d0002a4302ac00760a70d00008a2b9200040d8bca0007a080a2a90063d4803a0c7938001e080f5990014ac812808045ef00410c80100803fad001aac801e4dfa90000ece5a9c002a093da000280800d850031b0801eaa193c02c406bcf4011008008410051a480460992a000b40800bcb01bfa880cc080949f000ba081c2d03c2c001408001a3039e3c8004656154005a0801ff30012d8802c08002090076a0804e2ae3ec00480437a401020c19d0010608024c501275c81dc0827c1f0007ac8048,
  0x800337007314811645926800dc4de0b0005c08034bb00e998803a0851569000174802a0800dcd178770800c08009e316be88800c080026b067380803c08003d103e20880c801ebc8007808000e902a27880460800f290016ec818e08000fb248c20811e08096c1009ec480720578400008080004f0b6d508036080b3270076cc806a064230020672e9a401a408000fb010214804808036f7007a44802208104e7000e2880240801183000f00800808011ab01fb108006080bacb00598c80dc08cac2100008480248eb2640068081183d0000f4801c08094a500a194801a0802b6d0143f8809c08001c9316f70806443bc4801c201e18c025406764c00340806839016f8c805608735800460ce1b4023602b270018a080a99300ac2c806008003fdcb478c80500800aab00b4948054080563f01dcfc802872fbac001a0801591019430804e082e8cd0000f4800c1da20c000a09aa26f0000188006413a0c0068,
  0x800eb900d750800c5351f800a2086a2c100019c80180804c730007fc800401a04c039e08e180022008001cd00b6408038083c0cb0001d080881ab8c000720802c23023454802a0dff980008080065b0d910880220805fc50006fc80020805c1d000bb08268080139111a4e0805005b540001c08005292f94a880960a4f3400660800ec30013b0801e080d1ff00012c804a080359901c4c0801cc4ba680038060808000c20d500003408024df007c08800c0800bcf005b80800639993c00181429bc002677e588001e045b440030030ee4008e085094d0000c081e873bef00160080005904c2308140027b90006a0800709cb0ba48006890d90000813444000108419e00018080010f02097080080802581003520801e08657e90001cc80840343ac01180813b2f000264809808091bb002ffc83580808a4000804acbc002208008bd006c188012,
  0x433b5000c439c70801168dbf2c043002222403380802267000f7c802eb90d90004206f57c003c080078b005dfc805c79d7ac003c1b35d4000a0837c45000150814008249e90000d0800c0295e800220800b4702b44c806e080c2110002d88060120f38005408008bf88ca30800464de98006001b078001a0a0a54001c1293e40056785770004608041e701ee7c80926e5840002e9f9e1c00e608687250000288048161a08000a08002690cda1c801a0800617d760c0807e08074b1001d4480280800ad90059dc808c0caa14001009bfdc0120080055d042e7c83da2ebcb803820340740048082172100104480f008001af22bd748006ac9f68003e0e1824000a41bb78002a0801f490091bc802c0346cc0006031a0000180af330007c03cd38003c2a81600006082527700006c8002,
  0x80008308000c741ef2100200834ac9000460801c07c27800b4080062b013d40802c08bebd700003880340804c6702ec80803001f9200012191f7c0030080759100066c804808003fd004d1c80965519a00062aa66ec028e07be00024a0803b45002dcc803808382f9000614807608024cb0b14b0803e0804c330015d4804208000fb0a8a70802a08050ef004d14806408011fb015f6c80500800f0d007b64801608013df01f2d88024080254f0212a080200294e00240104de000cc0838ba50000b88048741028000408083ed0001b08006767f04004210da60001408149e90002f8804008060f50049c880ba087bbb90000b480aa0800cb5032f50805208226bd00006c80080987523000014800a08001eb09e1d8802c080788300065080182be5e00016080a6bb00459c803008091d900027c80f008001a307c56c800e0807151004ef880523832bc00927023d0005408ca98001c0802b31001d70807e31515c0032,
  0x10e654001e046758003607032c00600800e4b01e8ac815c1246a4016e0807d8007e08012af00d9bc80140800a49282db4803a1875c0014a0ac1f4036008006799d28c48012080a79500a0c8801e0800649a22934803c080013d08001bb0568ed002608000df03ec08800c080046908b510803a214d4c005081715c001008002830936e480a442d34c002a08031ff02cf608054080457d005878801ca0b60001040800b57001f2880060802ee705f2fc8018c12e8c002abdb1e800241569e0013e08089d1008d5c80ac080008908005510204cd01947a08cc02ca05fb300048100000b0800067271a01001214bbc40264080005308000f103c76d000a08007f7323700801e4086fc000e08db6800040b6d600018080802100f510803c0806251001fc88074085ab00040080004f423ed08012250ddc00020b2d9800de0ce048d0000048076b391c0001e071a9c0132,
  0x824b9b0000f8805a117884007e0801e250dbb688010097065900001880440801237339fd080780807baf004960816e08004fd029804803c068504002808001cd02190c800c19c1ac003e02504800340455400024bae4d8001e023f6400020c3008006c08069830155e0807808009f5054d30804608001a50da55c802cdcd234002e6810f0003208188c5000334809a08fd1ff00001880068183dc001e08047ed012b10805408001cf0714d880240800067401fa080c00801b47007ce0838c08006f712dce8830097914800cc0af010011408174d10001d8800c08003ad03c050801c514ba8007e08001b1008acc80181be2ec002a96aa28001408598c7000190804e05e3fc00a008040f7000c3c803608000970438d880120408e40002080c6410043a0800624f9ec0016081385f004038808408779590001208030a3f20000143bf7b8003c560c200046,
  0x8009d916c43480260800dbd003518809a080591701047c806008068d1000ccc803e08003590049e8804602c22c00860801945052550804605034c00d2080001d080004321b9a100501cdf80001208317c00644f380c0012399db00012b5c95c0020080017f56da4c806408dc8400de0801cf900685881aa0800277015bf484b24429100252874f7c001c17e8fc0008080024b08004eb0080d500180800e870020ec8012080150009649f984005208019fd018fc080b008a159d0000a0802a08008e93a1b84803408075eb003a2c8018bfd26400b408005571f119c80140850b9d00003480340809167000924800201f918000a080ce2f005d248012080004f132cc0808a09a85b900000c800c080408704266c801408013c300b5f4802a0800e4b004b68801e08099cb00e9ec80940247d4013808000a311118cc00c0800d13005ed4801a08020ff010b088072087a20d00016c810c0809829001a4c80c0080050986376c83aa,
  0x8000e30628748026080b7cb000608806008017bf021bf8813008000f101c2d8810e0d065c002612dbd0003c0857c7d000208800c0782e00012080059f009a4c8046080002b1feff0800808040bd00196080060800259c91f64805e080034720dd08813205e8fc00427abc50006808070a500b9e080120be84c02461e067000f408362801c408000c7029cc0800403eb68000e02f764002205215800300a5ac8000208c6d6f00001c803c08025cd00974c8030111f5c00182ce6dc005e74421000b61e84940028080017b04536c809884aa7401500fb924012408006551e4074801811864400545f66f40014082fa5b00007c806a08032150067f8803c38cb5000300805245001a1083bc08017d5140a38828e80fccc003c08018d90daedc803c1af86c003038557c001608b2e5900006080120804357003cb4800e0807381001b20811e,
  0x801ba70031a480aeaf5fc0009e080089b0464ec801e0543f8003c05a370001805ada0000a4ae3ec001a723c38000a090311500003c8084080483d0003b4809e0800059140f00801238148400600803af3006404820208000a3017e9880fc0803f3b0196e08014080011b0ba838802a0803e6300e044801264e380004eb62d3c007c6cf8c400c608011ef40cc2080ae,
]

theorem S0 : RSFrame.seg 52999758000000 52999758997906 0x410400000110500114000114100000414410014410114514000004514004510004504000514514400514514104505505015554145545104155554540145555555554155555114555554555555555555554555555515555155555505555555554555555515115545555555515555155155155555555155555555555545555555555555155555555555545555555555555555455555155555545555554545555555555554545555555155155555554555555555555555555555554155555515555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999757991808 0x0 D0 7568 = true := by decide +kernel

theorem F : RSFrame.finOK 52999758000000 52999759000000 52999758997906 0x410400000110500114000114100000414410014410114514000004514004510004504000514514400514514104505505015554145545104155554540145555555554155555114555554555555555555554555555515555155555505555555554555555515115545555555515555155155155555555155555555555545555555555555155555555555545555555555555555455555155555545555554545555555555554545555555155155555554555555555555555555555554155555515555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999758 * 1000000 ≤ n → n < 52999759 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999758000000 52999757991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999758 <= b) (hhi : b < 52999759) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999758 52999759 RSData.cov b hb hlo hhi
