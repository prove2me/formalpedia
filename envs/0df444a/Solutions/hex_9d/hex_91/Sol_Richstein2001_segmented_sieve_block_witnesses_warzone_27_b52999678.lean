-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999678
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:13.490263+00:00
-- url     : https://prove2.me/submissions/6bd8ac17-141b-420a-bd92-2ed9647dc4a2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999678. Every even n in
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
  0x380118010a03cfbc0006080a93700318881fc0800107055bc081dc08002814908e880e206299400620843787000080800c0811f590000c88030129278000c08011a5001810802813f56000480808867000930807a02bc9c001c32cc1c006208007bb8be02080cc026a080024034e4000282a9bd0001e49866c014408002a11b8db4803c0817c650000e480360b55d8001863703800206ad908007e03ab74050a023d9802ee08000ef9586fc80220801369002448804e02993400060b9400004808032f300af5080c0080245f017790806608021c7003ce4801208005db06ff0080420808d5b00035480320206380036080a7bf00074c801c080217d000bf4800e0805f7b01e9688058080006502b8788038080e9030019a8809c27350000060a2ecc00180800b5700226c8004087b965000084803c080357701491c802a080358f066210808a1c47fc15f2,
  0xdd44c00280800bc3001404801e0801537294cc0802a0b753400029307480046084dd1f00027c805c08007db0047fc81e42817b401560487b0000c0800a9900d968813e1c7f64012e22f04000ba08b3840010080f91d000aec80380b4cbc005e080003b1a8200c04a0c251c00960800829678d40828c080016108001a302a559000e0806d3100283481125a7bd8000c080bb1f0004b0802a087ebb300015c803808003590099c480a6080a8e5000fc08044080009d4003b8807e080f7bb002b1c80a00523a4017608020ab0295f08154080010701636880aa080a3730003748172085410003e08042050058648040308844002401d904000808217750000c4803026ce9c00220c5778003c083426b0000c0801e080519700d80c803208042b5000520824408069bb000eb880e60810399001274800601e640001e5b3484007608e6a4d000018802a1407e400ea53529000cc,
  0x997d9c00a60801a6907eb2880960a3d7c900000c80060800a13002d0080cc08016d90bbbd88018c0fa9800c008003d7696d3880fe02c65c019e080266f008c808082cc7b54002425706400785a2d8401527b4ca0000660d6540100246bf4035606c6c8002a08002f905fe24800a0800b0351a680800ed3556c001208cff7f00004081b6080319f01ef14805a08000bf080020901ac21003a84fd4400061eeb20006034eea0005a0800af30050dc806cbaca8c0096080850d003c18801e0800c5b643f1480020485f80082080152b01e99c804e024198000608001a5080044501c22500540800cb5706a1c81b8080ab5b00073c800a080033d3c7ef080141db68800f607b2fc001e0800c5f2593c08010081b2db001c20800c080078b7ab0c8801201dfc4005c08005d504cd6c801008004c7242cac803c0802f5700d04480784b6e94005c09f34f9000014817208377c3000078809e,
  0x8007cd056ee880420800335010a9c81fe316378009c0bf2300006371a04001c080226311c8ec8060b5122c00e60801da500d9a0813e08018a706a9f4801c0cdd34005c1bde8c002e0803edb02ee48800661bc9c00c6080d04f001740803809c0781000010802808002b30484808090219660002408010792d03188018080038b05ddc88012080009503d02c802a0800ab5347c1080061686e40054081910b0012cc8042080e40b0001c8800e4368ac00a608033670114f080984b8a20019e0809343009854810e0804f2d020048809c9ed59001422c20bc000c080016700ab6c802408005d109234c803e081736f000110802e5bb84c000c0804f490010a4807208002236a98d8800608159ad00056480681aae4403ee36c72000662160b400140dab54003022b24400480aba4c0030438064005808004d5a9be6480060b5da0000808002831f88b08006,
  0x80017501137880520676bc0014076d840078066ab4001e519670000aa156d40024040464000c052404003003caa40042b00b3800b4080207d009f308006080004f0800137078565003c080058109b2448036080062f29b4a08006080077901ad9c808c02b2dc00840c1564b000004813808005cf0ded4c80720808095014f6080166e80d40012080047f04527080c20802f410756ec80c408001f701d0dc817c02125c034008005db525f6c814aa419d8017c08084f1000dc080340801a23155c28801406afd0001608149db00042c803010965c000c08003b908520c800e080023301015080c0080028d02f030802a0801e6d007f7c803008140db0006f4800c08033eb0012bc806008e2fcf00001c80640963b400982087440004080317309d2b4801a070df00046080f94f00021c824e1b762800403cfa68001eca431c007255450800b4080178d00b280802c,
  0x800527099a0c811a08000b502c338800c080827b002860804e2ca1ac0172081bda3000120801e0800edb03450c803808000d3185494800a08339e3000660805c02b958007608010870067a480482de1b4003e03bef0012c1a8f4800480808dad001238803a0800b4700cb1c800c080006d11309480724580e8018802406804362d86040050083677f00037c802a0801115075f0880702e5408000204312c00fa8c5650005a0220a4004e080033d00648080da0804c6100067c8064080061f009ccc803e174c08003a080004705c2ec800c1affc400240835087000084800608017771e88088014080026503c08080220801a5101cbcc802ac562c800187b49f8004a08c657100007c802404ba5400a008025ab0730448050165c8c007805a4840060080359b0004c480d223f75806300807c8100d62881620724f400b810effc000609a84510000188020,
  0xa42800042743e5c002c2cfe64005488e59c0066c3ebf0004604025402760800139044ef8825810a0b80032080360505358480c008024cd00208c800c06c3c4004e08053630026b0807008006470049508008026f80002e1c45a400060806ff5009e58802603582400060342400084082a2110000c88018058df8008a067dfc014a02c32000f65177a400a2025990005e081801100222c807e08004810333d8803c080105103e580806c08057010006a8802435c76000189d8e7000062ad9bc009ea316080078897428002408006f70581f080100809fe5001110808c08008ad3eaa78805e08069290011ac82a80817c400480532640004024b34008c080509f000344840608003a100e250801e4ea644002408007ed493194805a08002ab0104288078cf802800181263d80006466d4c0050,
  0x8004cd032af480880819aef0003fc800805050400780800ceb3a0654800a0801a7b00ebf88050039a2802d008003730043b88040080017f0c5748807408023290006b080421ca2e401da82ba2800b408042230007f08040084c7990001b080e60801e0b1a8e74803a0dc9b0002a9620dc008a08004c100886880182653c8000608036cd002094802617f860004207cad40012b68bc8001c080001133ae00800c080a0570006a88012080513500623480480800b3f00dfec801e08013074295588060080fc97000858825a03616402ee080c773001a18800c0e1fd0005809cae00002082aae50000a4800a08005fb0196f8806608047cb045d74804a08002590982a8803c24bef0006a0800ce300411c8006036c900008090200001e5a1ab4012c0d98d401cc09357ff00000c8084080015104c55480a23956b8001205535c00369c71b80012106a04002a,
  0x86a4e3000028807c073a70000e080a7d1008314801808029650558a4801208047c3035f208016071e5c0008bef514000c02008c000c03e59c007e080008308003cb01ed49008208668cf00021c803e59db3801980800b51008a9880845bb140000c315f08000a08296bd0001bc80380821ca30008fc80160800abd0044588008080164f222ce8802a08943b500001c80ca02a7800068082e3990000b080040c430800264179f4001c084cafb0000e480785124cc00182e38cc001a071ab0002a167ac4002a4a0c38017808029d7004ff8800c01c3e0006c08786c100013881da6ea39c01561a3ce8035c0800b930e02f0815a08002a5034e54803008080db00087c80680816e710000a4801e0bfab0006605023c002e0801e070255a88020079198002e08e23c0038080136900f4ac801e080033b0b0920804286f2f40052030f18003e,
  0x8002d7018030805c0804a41009b38801c47bc20000208009f5003014802e08001f3008ac0802a02abf400560800de70130c0800612566c001cc484ec003c08000e335bb548048081e3b50000cc801a0800d13512d4080ae04dfd4011808007090162e48014775edc0078080a03f00829c802408018b30262dc81cc02ca2402301b3154003a0801a3f0064688222b0c40c01620801675000c60806008000c508001cf044a610044080118300fc3880ac08018d700e640802c08359ff0001a8807008006790810d880320809e510002bc800c03f8d400940801f5100470480144fb49c008429a544004e08a77cd0000288166027c84009003333c0026026b6000120814c23000184803406a6bc000e4c24b800360802395091f848016081d6f30001e082be238f2c00c60c5f580090080252703079880080515c8002a265d8c019601e258040a0800b030029b48006,
  0x66fc0000608036e907a3c480061ce918010408008830a2ee0801607fe6c004e080098500a758803c080015b018060801406ed980034080009d0271b080060809b4500519c801e0801ca3001308804a02735c004208002cf0a3c30808e0800259011724808a080014b85284080740823c0500009882700802831013508817e0800095080068503564d024c080f881000114810a09c3367000010800a080014b02c45480360af650000242016c0090080a223002734807c0827dc00021560d0005808000fb3bd600800605877c001ad352c000120961cfb00001c8034c5c844000208067bd02209080a808000c50141e080224fe6e4004e080d259002700803011d1e0001e08003e5080051700de6d00261a03c8003c1ded6000a619a2ec00c2080786d009130838408037a300113884e60800d4f0152bc802e0985200018067ef0000c0804ce10009a88062080085fb0a1ac803a08000a774bda08048,
  0xbb95c002c10af74005208214370001f8803039b838001a0804f63009fbc80100803c97002cdc80060800f59003d68803c08000b5088a40804a08006cd041a94809a0facc8000e08edf4100002c80840ded3400d83b39cc04240800089044cdc803c103344000808051d3027bfc8040080076d2e52dc801a08aa32100002080e808013d500735080aa08a9940154287a6c018e0801e6d0033388010080298702878880cc08004e100b580802a114324002a080f971000138809208004430111dc802408006f7341554801c0800449020e5c800656cf5800021a980c00340801c4b000aec803c08039bb01857c801a1bcaf00004157338000c08000b307a4f080500800dff052cf0804e07316c0010919adc00ec0c1cf40096080015b00bf3086fc06f0c800d808418090001288046123204001a604dc800040800371462660801a080010111c6bc80420801feb03f0e88094,
  0xbdeaa000249a93b8009a0729cc00422e4be000960800623b11c8c80300717e40162066930000c0c934800420800653008ebc80440788a400542f3314000c0801df90089a4801e08329cb000530803c07dc38016208029f30546ec85a60aade1300000880040800137019c2080428441dc00cc0800ce50519e480920804453004160801c0808b07000318805608001fd00e75c805a0763a8001608001c105f3ac801e08018eb000d20802015dde000840800e350036b8801c028ce0002a080033700afd4802c0800e2f00275c80100a550400f008928e500009c801203171000083e3500001c080024b3e425880540800287031b60800208457eb0002ec804208000d3016aa884d2082b98700005480420645f0005c0809c230055a8803a0664a4001803b01c0380469844000a0800ddb3d590080440806727000718806a0801ead0bbe3c800e7c7af8000a,
  0x80a44d0007d0805e0b907c002405418c002c080079f2defd4802210d610002ca764c800060803d030343ac8022021fd8004819e97800320800065073934805a0b8cc0068e02cf6403022ce5e0001c080036d27b6b8801e08001eb080023304e78d00261c10e000160813f25000b04801e199b780054080024b29db1080120806b2701868480380233440018080849101240c80060800623620b008016abc78c0054080526100b40c801e86ed10001408008297b9fb88018080280300e4388042a444ac00040235a400020806845000758801ea28d340016073560000c081814f001de8808604bf3400d6169410000870cc400078a33450053e08020ed0008f48026080009501e4d8802802b3680068054f68001e84101c002205a948002433aaa000ba046e9c00360800f0b07c5c0804a06388c0006,
  0x800a970fa6c080d60dec0c001a0802f05071260802e080139d0a19dc801808005930dc9a4800e0800aa90078f880ae0801c5500109c8006080357d0007108022b96b2c007e0801aab007ef080ea092c640240082611100008482e406b0ec0072080009d01cdb0807808079ff00dc60811e08000ef250a04813208000b57c1d00802601f06c00062e20f80066111aac00040800db7011f3480921a63f000124ffd9c000c83728c0046a428d8002a11e8b4006c08084830156e4803608020b100bf1080720c5acc001a1f4d880024080102501f6d0807c02bde800140801bef10caf080e40895621000038847a090b02300004c826e081dd130000788068080d10300015880d608006d94e54b48018080017b018ec4803801b70400040f61d40048a9e27c00860257680010080184d053718803208468c000a0801541017be080da0802e5b0076b480e2c10248005c,
  0x80049d546360803e14834c007e639a480124081108700042080242a24a8002c0800295017f00801c082171f000ac8803e0624ac057a225a68001408005cb0105508076234b340024058224010a39c4180012109a2c0010082a0410000848032080076d023cc080ba080011b027fa4811401ec1c000a080b71d000c3080365a0dbc00140355dc004e08000a7d7bd2080c08c85a000100805cbd0003c080b408008bd008fe8805a080020b012444802001ea6c0046080a6c1001bd8801a03ba3400c407c9bc0042080add1003138808c7fe680007c040398005608002cf8d942483400805c77000d2c83aa61ba48004008187b70000a880380800821043328800c08007db0ee4008010080161300372080661bcf9c00300805281029fdc8002080410b030d908082080a349008dcc804a081127f001048806c0810715005440808e46b3cc001e082650f0001988014,
  0x80335f01233c80420740700168080085d003ae08060022ce002640807439000ee8844c0800a6f00ee0080b20809ab7003d2c801409fa9c00280800e2f001be48048080214f004e24801a32d26000045a6078000c9fa44000180800e2100ba30803808000e5095a208028235770000e07c12c011a1db000001c0800eb7003cd88072080a9310017f4803e9fbee80054080017b02a34080180a719d5000010808a080142f0054c4825205ca3800180653c8000a08005a721a82480022796b00070073e9000b627242c00ee0545e800e6080856d001ea48150030bfc00c005a9ec035e080032b00d440803004fce000660800fad056c7c80120803e7702fc10800e084325f000044802208004690a9ef08038051620001c6177a8006c080115f0040b0811602b40c003408014cb1cb20480140220c40076080006102f68881100807bc7000a788034,
  0x80027700eb20801e020e8c006206d1200084062518004e08016cf0358dc80a20431a800d01afad800c8084ea790003b880700808a0b0014588068023b78005a0800a570049948004080f0e30032f48048146c64006e0394100012128a74002a3d84d8002408002872be5308028080d4810001e0805a02b7dc041a08004b18f68088108081ca15000d08800e03134c00ac5cb7dc001801a49c006e090bfef00003880121b72c400840801003008a048010080193110fbe480204af944012ac98358011c468970013008008cb849870816808892000561b481c0024154924000c0802635000944801e299a580012080008b08410c805e01e58800542db670000c080210d0233e8805c08000c1092a80801e400e1c005a386c900174081c8f50001588042d86ae4004ecf2a28000408018770073808006,
  0x522cc00380dd0a4006608967610000f8803008012fd00c7d880340809aeb00dcb080740800c892ac6988034080007f11c10080305aa020006eb8c01c00ae09650802e27ee65404c2080217d0115a08048081048d000f50803c0672c8008e7c8564003c081c4a700009c800642efb800ea06d6ec002a080afbb000450801e7deb540026066f28000a5287d4005a08003e5bca900800c2c4af8001208086a700660c802008e701100005c8022080001d08000253a9d41003c034f3800380801bbf0371c88054083ed010000708034080058f019ed8802a067cd4004213059000185a7a400024160278000e24121c002e06d980002a0800337255b34800e0805a9d0004d0802e080047f2d91148018080478300135c809608000c508001eb0236290012080eb850000fc82900feef40004080016116c38c80600800fef0016a480aa081449d00086883a60800dd3002e5c8066,
  0x91f9400482d869c000caab364001c08001cd080031d01e30d003c080bee500029480180801db700ed5480080205540042080201b140bc0800605b1fc001e0830bc500042880420801e070007e4801208b19000060801885017b7c8004cb41ec0018081c0e1001434801a082616b000128809cb06660021a0813d1d000c9c80b6082920f00010080300814473001460804e08040a304d92c80280345e40030371b8c005c0814e13000424800a2dacf80104080029309178081921216fc0046080007f0800133186ab1006608212d5000594815008001b108003b300a26d006c080025701e4bc80560cce60004e1a78140196030f7800960803bd1000a448192269b98002c8c23700010035610004808003370186c0803208000c5051c4c80e8067404000608000610800067076981005a545a9c00680812f01000184805408003350137fc80a20800e350909708036120f7c00120837de90000808016,
  0x80080513777480c40800737007e5480260fbd58001808003f5090ce8804208005950287a4802a0800557038a4080e8080003d5678108038245c000022283e9c0116080002f8c8570802a1021ac0046080033d1d5230802628000054f01cc814808001b7011f4c802a0bce80002691759c00280801d87000e04802008102fd0026d4801c08001e723f6dc8126058c200290a25f0001601b954000440800e1d0199e8803c0205c0001803ad300006080480b0040e4804c3dfaac005a09372b500001881141d4390002c085c1f10000388042073474005e081ec3d00082881bc1af58000a408008db5e2968801e0833b1d00032c8030500d5c007c20f3ac007208054fd01c2c08122080d04f008abc849c2f2be400780804adb004884800c91869c006604767000080813195000fa0802a0800425004bbc8024080567500070c801e0809bcb00cf38806608005cb470e648030,
  0x296e1400240800089080018d0e3c4d0078080042d069d5c80660b3b2000080807603000410808e0803ab702a11480920801ea1001990801e0801b2302c044801e0a24780010080ddfb0003a883ce0802875000a5480220806f9d01e8888032090d64009c182714017e0800313af5f0080a2080198100095480120800ed10d69988008080382106465880540801a05001be080420578e40046cbe3b0003e753fdc000c085b0eb0001b48012080062f63f218801c9d7820000c081e661000528808408000e308064080921df41400b8086a48f00008480ba14920802fc0805c51000940803c7a4058000c080285100ad508024080266f016eb8805808469550003a88014212cb000240746680010058db8010e0804b3b0012fc8008081fab7000e4480d604e2d000380a64e00052172c440032056068003066ecd8002413e3500018080055101d080800a93d2b40128,
  0x80114700c25880320c5e940178081790f0010ec840e081d801000108802608003130af12c803408003f103888c80d8080118d04ac34801a06b4d0000408007370b3f288020339de800581d1a68015602772c00bc7b874c00460800125080040700d579009c08002a108003ad00c631003c435bb80018080029374f808804a34f22c00c0080042d2a0c5c8010080321500c2c4802c0800977062bac803608016d30746f0800a0806b0f007b5480328690c8001802cd68001e0825f930000ec806c0dd3ec005a0800251014b4081c067d64000f6080017508002b3055be504100801afb00488c816608001e700cd0880300af938000213cbf4005808000e5080016704c465000e08000c112ee288006b2c85c000c0800ad9006adc809c0800c5b8a511480361ab070001006da70002049c37000cc08b9f17000038804c17b1a000500801e2500adc0823a0801e0b034454801608000590a0c20802a01f2cc00b4,
  0x5789801147cda70000c1d21a8005808002a104eb28806e08009ef04c2c4805edda0f0001e08002bd005634801e0807beb00073880020801ebb005054804008000a308003b901fdf54054080007f0471cc803008000e30239c48026089670f00008080c4317a78007e0d2f3c000e0800053304d608028087a69900003080380957e0001c0803865001278831a72920c002a2dc4a0003608067c1001b2c8064086373f0000e480f6080001108009710ef341050a1691c400129737280062081646b0022c4800c08060ad0007ac8010080dbc70005ac80140bd98c0046080044301c608802c12d7000006300eb4000c15adec002a0ec318000c26cab0004208007d3008c3c80a00ba2ac004415e50c00b8080fc7300042c80b6084a4af00009880e2239fc400e60da048003c0800ac10440c080360839653000214802208002c5005b50801414fb78003c08006d3002bf080dc,
  0x2e53a8018e93b7d400120804d2701227880302bad08000608024bb00d89480063cf55000840e70280088022458006823c038000c08015b50b98f080880800e870466e0802a080038b3cc3cc800c503604004e1efd3800c6081b88300092481d4080166d01856482a20ac36000ee080669701b2c480120ac4a0002c056ed8000a0800373016a4c80260800b3f005a28801e2a277c0250080023b14c6f481680806553000a2c800202ddd8009c08001cf081b00802208092e70075fc80242cc5a400140b57d400480bf83cb0000048076342e70003eddc17c002a59bc00003a0800d69174d448014081436f00093480060632f8002a08009719e299c805a721af0009a080824f00072c84e808072f5000e24812c0e04340096080003505d2c8801c08007576880b0802a0f111c00200423640076080661d0002d080182c47e00044,
  0x2d0df800083bad4801d465ef0002ee08007cf007f6c811a32d5f0008208007bb00999c80740800c6103ca248034080040900ecf4802a0800c91001698802647665c012a13ba6800d8084a45f00004880bc080188506a7808070080bfcf001f2080422bfb9c013e0269a0005001ac0000161510bc000c1000053ab000c8030338a24007a8f12d800de080044306c16c80b4080021d07e14c8262080127306cd8080380d363000700800df310aa30806c08005e70d7208803c0801cf30d21e08078080032b009c90803e080031d06f4e4800c080121f0804c480f622d17000e40800ef90a0ee880220a41e6100000c802a0803929020cd080440ae3c802440800059096300827290c544000a080119b184848800c08000ef08002810f75310072d76bd401500803cdd00146480180801ce10603cc803606ff30000210000495092548016080273502d4e080b002e0c0007c0c11e801b0,
  0x87b6d700014c80640804dc9037fec80780800edb0040bc8014080387d006d94821a08002bd00d62080ce0801e170025dc80e81eef4c00180309b4003c0802ccf00453c80060800067099fc0808605fd8c0018a30a9c004c043e0c000e0800a6f0028908060080155f004e50801c053b680048080055701e2b880aa08016e50102bc8064080062f0046d4801a08128e3001ec881f2563d2c01080800101022cb4807e0800779131b8881ce080116f39eb94806605e8e0022e085fc090001cc807602a6d80054080085f018b7080b4080338300553881500e57e8000e2f1044003409e0c0100000c801208012531c5900800c1d3b38008a08792230000848012080a81d001770801280eb54000c0803c89000474800e5d4e980022080018594f014815608007d300dcc881340800ffb05ea0080400801c5500198080060805a6700339c8018bdb5ec00140800277d4f2f480d80801a89042ac480f40800a39624e1c8066,
  0x800a67002810812608006d901876c829208004cd63d440801208019ab09f77480c00853f050000b4805a08008210faed88026709e7c000a434cb8000e0801093003724802e08017ff0832b08014034298002a080025710403c801208013370069d080ca08012b901854c800208018132891a880240d4ab000400802fe702cc70804209094b10000248086a5bf00000640a65c000a0802b97083ca080060802f2701a8a48060029b4403568c852802e208fd27100005c80ba08005110bb130806a08003a10e82cc8254080070902ce848040082349b00015c8024080634f007a1c800c1d8f74001417f71c00a00b850c0012080089f215ef8800c311a90002a2fd4140024080063d07a4cc804a025700003c08036af000b7880f6080c83f00178480a80809043001cc480f00800b93056494800a081fa030004f8805c02a260039602b24401600805701001194805c0b98e400584400ac002c,
  0x8ae233000018808c115ba0001e08005ab0053bc80a60865947000138809c309de000789fd47000fe08048cd000754848c080763f01aa44803a08001bb01c278810438a5e0022e02b31c00040e9cf400120800abd039af88002080019904c6f4802409a7fc00460b9b80001e054aa400a208001a3010e00804e0800c11001494800247a4a00234622148004c2da320002c58b9b8001c0811461001830804208db8bf000054801eb282d0001a08012bf07e524804c08050b700102c81260800641073908814a080030100a9a48180080446503fc8480a2b90820000e0800d3d00190c800a088c819000030803208361b70000ec8022027eb80020080026b01fa68802a08001fd080035f0123ed001c080015bc9ca5c80687a929c0088817e3c01a6080b111000490801e08003b925abc482c208026b3000b108140080b5df0003d0801e08009ad005024802e266aa800622bde040042,
  0x80875b00025881040850431000050823e0815a4b00057c829c5b6114001c11f4cc00200813747000374806008066b900205c8022080782b0004e0811429de2800680800f4f0104d8802e0815ee90009e4800c0800c89094944801435519c00225dee0800a81085e8003e431734000601b2b000040afff8001e7544340024308ff400320800287261ec0801608001c1b0f48480981242f400220800e570028e0832c0812a51003ea880b408002410064a084b008cf00010c08002c5014ef880360803e0f008184800201a36800301f868800521107fc0018d8ee44000c080363b00369c801203d3c800421d924400060361c800d41d2af00024313b38002404ae400012080045502d55480100a4274002c080395b071474800601c718007c3b1ba0000c1de3080026d1837c001c3b478c0066,
  0x8002590321f0803e81d81400f4c2ddec001e08068d7000930801808021dd0746a0802a0b09dc003201ce580094080016f010080801a0ba28fb000004804c084800700030c804e0800035290868814a15798c024043584c01aa080803f000870804e08000c10358748032530470011a088fe25000104800c0802033000754800a07aa90008c0890780046080011908003a901cd9500120800dab12dab880360b9b14007412391402c416537c00100377dc004a02efa8001e0810ab9000c64801808008db00437c82040801381015fac8232057c600014080107b001e28805e0c416400121671d8003c080020b06336080060819b7d00009c808c1275d400b808025d900fccc80f6081354d0034e0806004266000860803383005fa4800a080035b00594080663d665c0002081f9b1000650800c920258000a02c85c0054ca7454000e032f800274,
  0x382a0c000c08755f90001c480c60801a89007468814e0801979006ad4811610e6d0055c1f75f800380800e95024a18804608000c118324c80624197380046080062b14e4048018080364d067164804408019fd000b2c80540790fc001c081684300033c80380400dc00464bb4180018053d780006028584001a0801039001a4880828f067c00300c66540060080217d0034ec80329b908000040389b800260808bdb0099d480a2084871b000388800a03054c01dc3a831c002408004e1121814810208016a907ed7087240800251054858805a0326f4000e67b778000a2cf874001a080c48700a2d0805a01ea64003603faf0004c08030c703d3388030080009d01cb48805420511000080800167067520801c080175d0837a8806e1db06c005212c43800540876c00080168ac00052028f5c001824e16c001e,
  0x82483900054485a4080020905a174806602733000080821295001160801008000710e700080306aea20003008001a55a7440821c0d5408002a7187f4016808119e9000f9c802a5abbb0001a080631700ff64802a08c1889000038800c083c71b00013080060800097179a4480763d20a8003c080005944c880802a080003b1fcb2480263a2b2000420ef2c4016229a728003405bb30006207981c000c05bcfc028e08aa87b000038846e080c1810007c4800a081924700046880740d0f6000c60805a1700f8cc800a0825f910000c0806008007c9037b008006065ba40024090797700003c804a0414f80010080285b02c268804808032290028f880da0800047080010d0a742d003a0805d190078c08036081c44700087c80240811f89002cac8014793f7c00040800b4706000c801218058800140803865015a90806408005277799588012066ccc0054098da4b00000c800c08009e300462c8074,
  0x393580028050cb8055a17ae3c001608027c1003b888018080058f014b0880120f5bbc0012080150b09759080d40802b4b000ef880a80807db7000de880a245355c01ba0803275080c408144094d6e5000018805c0800083195c80802a0800bcb0445dc80300800da3002404800a0364980080080052705603880181123e8003008fdb8008a0803a1300a28c802208098c300585080420800db700d71c80181929e400b0080b2f900038c81aa36b5a8032a0ef324001008cee8500003c806608001af06298880260815bab00053c8034bb986c001e08547330000a8812c04b12000062f486400ae08ea143000018806209c119700001480c00817fcb00127c810c01a43c0168080180700288c8068d8444400060800833177190803c080552b032ca8801e02204c00340b466c004818fad4005a080062b889890801208033c1000bdc80263c7ee0001808025d90036d08096,
  0x80a4270034d0805e02cdb40096080078d2c16788024080071305370080ea080065b00c894827e522cd0069a85689c001a0de158002a1723fc007008011e7011b1480320800edb430cf0801222881400281cc80c001830bc9400320d52380028080035b177af88018099512100001880060fe0340008048b24002808005110039fc8002081718b000368801c08000432e8900800243e944013228133800d008007e10ebf3880320800577017fe4803608009ad06be7882aa080955f0011ac81be080d8f50002f881060806a9300096c805008050ed0122a480480734a402ee08003a100b3c08186057cf4000608884810000288016270f3c001408003b30804ec802401bbb400160801bc5013ce080185b8810003c08205b10002e880360f50f40050081d0f9000ff4803605a2c00012080079d00f58c801c0426cc00b6080bfdd0007a88028080033d080064100a3990008,
  0x80b1a9000e58807a080008308001cd0499dd018c081eb290000dc83542b7ffc00420814add0022f081ce08435a90000648046025ff8003c080009d08001df072ab100020856cbf000094800c05fbfc006a050460008408c44b100001880ce1c12640022839e08001a5bf42400040894f0f0000cc803803750400880800223014574809e01b640002e08004c700e544802411604c0042080000d2dd278806c6cb7c000ce6188a403c027655c0328d5bcc400620801271019eb080220c297c0090360294000608037d50182a08032082bee30001648024080009754595c806408002ef08003730155050098080cbb3003f8c800c2e391c0022080076166cd20801e094ec0f00000c80200802fdb005474801e08024cb0282588016042444007acb83a80010080130d0069788036080060d06b7fc807219c4e8002a08008bf00201c804404756c00241581c4000a08009357889a08038,
  0x82d56f000878800a2d86dc01ee08010250402f8803ab05eb400123d3d40001a08004b10033bc8004080a10500810c800c080003b08001c10e543500023286a8006c0801e011aa6d0800c1589a8003a081d8f900189c806c0351cc00320a90e80010055638006e0806d5d00106480a804e5ec031808040db0057c481120800fe9055e48800c2fab70001405ade8002202cb5c006207da20001c062598004e0800c0b010e9c801408004490e1fa4809a080092b0230d08002109754006a0801393000f788030943ed800361a028c01500800b6f5dfe4c803c08003df19f6bc80b6032708023808005cbb62b1880020800e8f001d74800c04e01400348be12c00325c7490006a0818e4500099c8030080024b7450d4803202e4f8001601ebf4008c08005db01f78480fa080002f16f62080960808821008b7480020a8b3000464b65ac001e,
  0x398d4001818f9a4000a06652800440802665000fa0801c0800137213d0880480bf74800f203687402e20810f0700037080e43084f802ca0bcc6a100000481680804be5031e64801c080038b02c5ec80080800b2900ec5c8034184df40072080701f01e63080380800089078140802804eb1000180bae40002408000434db638800e149a2c00040986040036819e280066064be4002408008513f17f48012074850006004c650001a06629c005210261801200805df10025f880181d8488001208054530287c480120709e000080806f170145d08040a78d1000660802e85076a948012bb6c200030080007f08001370214810008a9f670000a0805189001e9c8050080044f0761fc80700800bcb004614803e08030a30108a084a2079d6400061ed590005008038b7000fd080e2022d9402e4080021dc27a048040085f14000e,
  0x858f87000030801408380b9000158804c0802501001c508014b73f880058080b1f5000c788012080092b38ab1c80ae0804faf0003788008081104d0000f880340374a0004208044ab001eb480aa0800f0b009088800c08030c70067f08058080a72900834080200800293007f00800a08005d508ffc4809e0823603001130803008022b70030b0800a0800373007944803808009430131bc8042080a0c9007378800408005bf0104408074ae7f1800eea2942c00061612b0002c08000fb4c0bc88006166ccc002401ee9c00520851181000120808a12cf3c02060643000408080010d015c7080be082ae4700099c8002d8e6f0002a0553640018916e940096b1604000d80800b238bd6308168080404505a7408004080a1b70082f88078080015105122880060800fad00a824806008171f5000654800808138230000ec800a0804f6d0008b880c808044a1003a18802e08016970014048030080018508004c70099cd004e08001cf4b7e908062,
  0x594cc001408023590010dc801630bad8000c08658bb000060800c08021c70bf7d880440403400046080337f003234803008002830812048068081e967000a94802808005b318732c8018080035f01d8148050069094002a138e90001c02e96800180827b9900010880121dc61c009078090c0012080014b873e4080780873327000030800608001511f998c824837e73400e808002efc65514830008065ad01b78c825408005e70b9714807c04bcb400d4187f1c006c077ee4008a9dbf70000a080577d014ab4801e0802bbd002ee0803e080138701063c802408003290643b48048080035f00de94802808000b330cc6c802a0802c0f01888880300b0388003294294c003a453ab0009208b9cc0090080b9a70001e48034080241700119480a20823dcb000fc080a87e8f1000b625bf2c00700800b3f0017f48060433a6404b808237190003f4803408001bb00f834804e,
  0x8003a100f3fc80360800f2918b0d0804208ed64002c01d3ec0028082660500078c80060a1568002a080007f0ad544803c080134500c3cc80120a2a0800722a99cc00180992293000024805c08003df080041b01156d00d008007f7042174823a0956b8016206fe0401b00800fef00315c832a1fb33000180800427007b008014432c08006422fa70000c08000bf03cca8802001eab800de0b9a48300000480180800f5b0031548036080052f0225e0801208005fb00332c802a06a168001201f874003003322c00460e6418001e08715c000c08e5aef00003c802008eb94002a093550001208722ad0000bc8006070dc0004003b040003e0805f0900084487980805fcf01d59482940b043400480862adf00008c80120f6218006008020b10018c880040c057000140801697007478802208009890aeb7c8044080207713d60c804039da1c0018,
  0x27870002a08002ab6dc07480740803c5b008da4801e080035500467880360808db500032c80120800853029f088094130380008011f3800096755764001808041f3002294805a1af03000300244f0001e36c25c002a1a698000342d4c0800185f9ce800b6081297d00044c802a410d08002a080844700898c80041bd044002c040f54008e080166f0861d8808c5c6bc0002408007f73c4358808408012af001150832a0805c2f0089d483c002261c007e17fce0001608031c703878480a80804445004dac803c080326f031eb4802a080006b062868801e088664500012c812c0800c619377f48084080305501d49c80200808bf7000214804c080187f0e62bc80662c4498001208001512226e4800c0803c3500d824801208007090171d8800808001cd453118802e080143b09a5cc801408189b3000814800635c9d8004e104854000ca9e14c002208006530026a08042,
  0x800185080042500b1a901f80fa87801ca11bf6c003008000470800053048e2d013e0a643800060831a7b00010c803c01a6ec00040804bdf03171c800608000c701ae2080a4080a60d000328800a08004fd0432fc80380807a69009bd4803c0802ab9001c4c801c260b2c001e08095050003a880980806d9901bb0880785164d8007608053ab001a34818208002931b94488010080ab0d0031c8804a080cc0d00028c83ea191db000e408002d7044ba880100800581131ec8802408001af080069d00ee2100480800e9b032fd0807e01dcac001e080b17f0021788048100001382f0c8802a4b0b4c001e1549c80014081c9c90002b080120800679002a1c803a066048003c080017f08002bd05e681000608002cf15ef948258092a3c002608042cb011ba8804208196d500059c8018199304002a810950003c53b898002432951000180803bff001580801c0803b9f00f3d881f2080009509cc8483f008009a30cdb6c80de080acf9000438800c,
  0x8032cf0017cc80300805fd5000494804e09de4000f4080351700e0288122343bdc00ee08001d311e0088296081e39b000094801023463c0044094fe40006080025700bb288012080b6a5002cbc8010080023917cd24807408213c5000af4802804f55401580727e4005208008c301141880300870e8300004880366cd8b400b60ab17003be3430d4001a099a5930000208034080762d00ef88803068a7c8004a08003054fc7bc80ba080066504f450806008061f1000590801c2975b8001a0801229000eb4801e08001859cf7888306cf32b400120803071070c88801617991c00ba03acf8007e08015f70052a4805404d004000c08006f100bb4480325b4f7800c608239710000ac833a0800053acbf18803008032ad0004c8809c3f6c60002a2097fc00f2080e53f0018c880120829f23000604801c08039eb0541a4800e08064f1001f108046057b6400c008558d70003248006,
  0x800923007a44800a08002e7006db080720348fc0026080cd1f008240803c084388001e0811c770000d4804e081605b001e50801209ece40066080003b094700801c080623b0003a880382e1908001ea309f400420830f7d0001b880b4166570008e0e1bdc00380801c3309f3f4802e08001c9067968800e1159fc000c0e6a64004008011450faefc808a082989d0001808020086f7c70001c081260800e2100112c805408009d9079124803c09e38c02ee08004eb00716883b89d819800ba08004070ec2d4800808228070002fc808e0801b47000ca8802c01f790001e865b1c009a4e0120001e0246cc000c0800dd3098cc4804a0d1198005a1b640c0012059b60000a08004431142c4800c081ae9900066c801208017cb0065108012080007f02cc04801802649c000608002090ce310805408028bd000b588044080518900068080160804a39007f14803208008f9124330805a,
  0x8033cb0004b08008080084100f5c08040080074b1fb0c0803208001cf04060c804c481884001e0800a1302f208805416482002780800e710027508040027810002008000a708001152f5031002a080152b00659c848a080028d03c6a880600e2158000c081ea6f0000908050061ed0008a08007e1004ed480b86cc8c400240800dcd004d1c806208008f50326c0803c050b58004608047bf01260c801a0808d0b0005388064080abaf002ac0806c1aa9a8003e02ecf400061c8860003c6bb1d800ee33a224002008003d106c46c802808077d50148d4807208006adc6de488024080316d03aa70801408022a30009388058080f4c3002da88054cbfaf0002008031c7000d90800a0baa8c01220800101080011526505900c41e89d001fe0d139406840802849000f6c80140801813035f8c8016080565f0009d880360803a67035fdc800e01af500010045cf0002c08aff0d000068800a08010870014c48020,
  0x347c0c000a080049d046e308024080095f2d83b8803c0803469000a50802a0800abd289194800642ebb000142fa0c8001817d5c80012080c115008f84800a482c40000c030258001e0804bb300983480020803ec5005978805e23d6cc001e0f6b70001e080062b0171cc801a080152503f800806408005f3006d98805a0720fc01260800c6d11b2d8801a0801b470954ec801e041bd8002e08297400022b2ad8004c336e100056083bac000a08163610001b0804e080015d08001c1039b95012e1de718039602a3c400fc187f6c005837377c003c05223c00321d78080060080037100cde880b80800cb9057e588056b8db3c00100802c6900ba2480ae08007b51163108018080a553007fe0801401d578001c0800e4b3b53808012080ce1500018c805c16d88400c02bcb6400d0080007108000970203dd002ad8a890002604e944000a,
  0x65f04000f80801073001ff080222d68f4003e1927d00030080083f003b30801028d31000681b70c000120841309000104802a082c053000098800c080789500707080b4080048100423880580806cb3003b5880020d4a64005e640cc8001e08001e75eff44800e08010510d4200806a0800377015d5c805402cdcc00c6080c9790034f880320b5324000a01e780007acc065c010e081a995000710825e0915bc065803303c00269fa9e8001c463080001a08012df28dfcc80640823e91000264802c080bf8d000b74801801bc6400660f77f00030080b3770003d0801005f610000208002a100701c8004218ebc00060804a89005118801208002571625ac80060801181003ac8800e08d9a400041bfdd4009210aba0000a0808c81000204803608026c300cea0801208002ab63368482f008f154900003484200800a2100bcec830c0800e3b0080248060,
  0x81fc97000308802a32bcac002808001f300f834800c25d43c006cd420ec003020375401d60805975011fc8827a08101810015248152084ad65000320801e080b963001b1c80a203b1e0002a2eb37400100800d8b042b94802c0ccea40010192bac002a1681200062080fe410019648018080180717635c806a0803f41004f38801e08016930024cc800e0813ea1002b008022076074003801a97400b2080003b0c4c08808a0972840332080d1710057b080fa5d6e7c0072080388f009018814a1a57c401e208002830f18408072081a7fd0002ec8006db2d7000220800e1d00b97c800e15c7d000be065bec0006080050983caa8810808026d50006a880ded0248c00260802849000e508016080064d00b1548018080909d00767480380203ec001e0344d800120ff4f4006c99139403700298740126080013906d6e08128081a6c90016308208,
  0x1bb86c0022080265904b0a880567a398c002408002570197bc8022080002f8127f0801e48b13c001417f4340076a268a0008a6f840c00541f2abc000e3e45a8000a080228508a56480561e25b800d208000e9080079f0152bd01cc0804dcf00240c810808007570abd448020080110b006cd4801c02d42c005408010fd0fa02c80600fd98c01da0803dc9001e1883a4c52ae0001c17d1680014080004f080008316258100ac0248b8004409d520003a08011a50371048014080004767316c807c2a630c001a085bb97000028800c031540005ad687dc005a19c9e8002e0800cc701c17c81940800f590012ec819202ec1001f0080018d76af7080624d0cbc00600806e7500047c8028080130d3d90448012080029300a518807a08081df00f14c81440290240298070a34002004c8bc004008005e700bae48002080358100ec68800408021af004e6080a4,
  0x41e060049008001fd1d2b0083862402d4003408009431fe0248014080011b0121fc801608000fb01216880147b4c70001808010a303e060805e080621700d56c80121ba8000036171fb4002c92cb040028081070b004734800e0800283010df0801e01e6ac0046152298004808084410002e880140824de50002f0807208026810b05b4801e0800e4b0075b080880802d1d00f2a0800e01d7ac006408000c1079134802412765c000811840c001208001b735f5c0802a021c1c004c01e18c003838035400060802c59018628800a021804001e571ea80018243078000895a2f8003408251210007e0809008000df08005cb01584100e62d42c4073ca29b94007a01e788001c08009710068108012080158f00aa4c8068080cd9f0001c4801c08145c90018248012080134f01578080663959f40002081f29b0013f0801699150c00260804a390015988066,
  0x3896c004e1475a800ae08163c70030ec819808000a308005fb041825001e0264e002e09fc7e002a808017330028108034270df8002a08003b90de09c8012561990001e080e9e700012c80301ba59c00864a3b1800d00c19080018080018527dea882222c4714000201dd7000160804cfd009ef4803001ddfc00565c015800281ac65800a208000e57c016480262bf808000622f85c001e0855c8100007081500802ccf0bda1081240800b150b77f880b60895ecd00003481445e625c02040d0a9c01c80801fd3004cf4801608000ad0684308050827b10001208000a708000fb03e1ad00129ac2580010509fe8003c0801b55028890802c0805780028042ee800cc15891000aa08035e700d74480a6080e4710015308050086fdcd00007080343a3608005408000c105cca08006895224009615961800840a51200080,
  0x31a2d4019a052010003c32c63800104fa9e8002a0802af1001b9c813e31ff38014a0800b7b017304800e492fe8003a1e6834002a0807f190007508062080a1870007cc826e080074b007590817a081079500045c803e4b17e0006c0804fbb01c19880ba01aef4000a044b80005ca531d8000a080003d08e1348012080109304c8908020138a3000bea1f61c002a0803b590292808038082e70001e0363ac0090080a75700340480300832e3100017c8390080089f01a83c8100080047f0114e48024080056584c60c80aa77c8180120080927d00044881961478f401a408005cf030c24808c080016715bdbc80662af800001603290400140809e8700025c801c0b3484000e5d1be8002e08001070cd2e48012d29408002a02c1b4006e353e78007c26ac30001e080330702421c80120800685005610807a12d3e4006c,
  0x87ddf400180236ac004259c040000204046c0064080012502a4448006918678002a080031300b43c804e0800dd3025c6880548ff5b0005a2da98c00b006bd2c004241bd08006c08002e3080038f00d221022c7109880294136f2000921e6484028008038c50023ac80b409a26ff00000c80bc3d89c4002a080444b008e78806c08021fb004b7080242949c80022080022d1152548026031088001201c70c000a0800de70deba0806e080112700a81c808e0224e8003608001df01973480600238d4002a080047f016278804e08aeebf00003c8008080e717000134802e08bea09000060800e0802635034f6480e808007c300990c814a08001070800119328b6100260841b070002ec802a08017770a3c00805409cae801a20806a7501e54c80aa8c2ac0006408010a300472881221a3ecc0006855938000c0c8e10012c08001c108001cd0e49090034083f2330002108066,
  0x3b4d8001a0800ab5012a34804808011a1014344804c08000610ca1f4801413198c00040801a5100216c803e1998a0008a01bb74002e080961f002b50809c08006499adda880261105b4002e08002cf0051308188028dc001ae080642b003e94805c080b27b0001fc80dc1e957c039808038ff00b27c80a20800fa1000e80803608005d52a883c800c03d87400181b685c001c2c178c001203ae30002c17873800a8080078d005d58809608017bf0064f4801201f568001c0811e3d003b4080540800709232fc880a808000a70800281059f89001ecd8714001208248ff00010880484ea638010408004ff467e9080220471240680383aac004003306c0048099a76d00000c809008bf5c0020080052f2afddc803ab92ba8000e08020ff00232c8016031aa0003c08000df046818800e092180500001c802a0800617023578805408007ed18a1b08018090413d0000208016,
  0x3c203000520815bd100330c801e08003b91dc7f080aa0805f950009bc80b21bdde800b60806b0f00cb74800601b6800042501afc005808427e70002ac832608001a5c5bd0080220802353102d14801201c9f801740801d3f03cf3082720cd5e4d000004801e4f1950003c0c55d800f66b3abc00120803001083d68802a9af86400220292b00006082b01f00093c801442228400060800095a651d08016080123700447c80f60d8e8800c8057128002834afe8003804880801a82f39580006080243d0009fc844c0800c11006de481364c093800740809aff00028080580800fd107d97080360231b4000c0c6eac007e080015102715080140802b7b07faa88054080112d00778080120800199424b948030275ccc001204dae800540801d1b0009d080943c25f8015e0800a670f823c806608009593818808012c8530c00161408500084,
  0x80326f00071c81ce28dd8002da0e8e3c00de08003f100e070804208009d9003da480bc080035914284482b60800c0b001548800606c2ac00a4080654d00772c801001f3140002080125f00faf0801e7c7644001e6ce0a8003c3affc000584c38f00042061704004208008bd04bd9881021cc4dc000e080018d4c6ca88046080044f270d7480081f5554000c0627bc002a0238a0003a12b4e4003ed44a100136080047f004a7c80aa08056b100089081da0801d5d003a4c80520802c6902c718800e7f79bc009408021b509bb8c80060800b5d81a2a8806806fc58003a080061702100c82300804417001874814a03bbf001a2080109105b74c81580a7744000a20a588004401e140000a086f5d700003c802a08000bf08002e30aec79002a08002c508b20c800808022f700074c8048099a1c0094a10a9c00062aaf50010e0608040002,
  0x1800f4002408d091f00007c803005c2e4001608083410098888008080448f00a828806a54564c007208000bf029520815e032b0c002e0d0338009809744c3000028803a061efc0006100003b206e68803807e60800460800449055e24804a6fcc08003c18109000d208001cd05996c8004075ce40006080403f00067880600800b23078618800c0800a57088200803208015c1002554804c08660400e60830b630001d880960807dbf00ed0480180806e7700477480880800bc3002d6c83f6081555700312080aa0526f40096b7a2e002460800b8d001f34807e080142100e4e8808a0df964001e08013ed2ead68800603815c000acd759800300b5ed8001e836afc002604bc80004686298c00120c42300036080586d00d47c8084086c9400cccfa4dc002a0800d8502a5d0802a080153700159c8038080d38700019480283c85440020,
  0x18ea4800cc080050b069270802608003fd003fc4801208006c50523a080163e052c000819efc4007c1040340006080007105bc2080b605bf0c0012080018d14ab9080281800005080002b655a41003e08027b3001a3c808e0248e80092d95b5c0046080b4350008e88002089b24002808000bfa6644c802a080035b23a810808a080006d024ccc82c4cb846402d80801dd70020cc81181433dc000e1a52b8002408017e9003dd0801e080ae4f002d2c809007325c00060807d5900867880ea080006d08001df04087d006a080008908000e5041761012c05eff8001a08250330003048054080c23f00034c8010080009d279894803c080055d007e6c805408003130677ac802a080968f000438803e080215f0016f48016080199900a1d080302c967000080801369004100802a057a6400160801bef005b8083a8080081538d33083fc0800047080023917a5e9000202a52c000c08035bf03c92c8030081948f0000ac8012080622101e0c8804e,
  0x6373ac002e0ee098006c0801ddb001080806605625c004e0ce778002408018a7000c9080726213540054a2e49c003201d260007e0801a7b02cfcc800601a7c8003c080a8370003a0804215e2940066080115f00daf080300801efd08471080120805db900338c806a28132800bc08032b3021c408060083735d00008081b405b75804c208021c10407ac805007af7400120801fe100b77080403812d000140499b800782cd21800100803085016d288002591dcc001e3f891800240806887001490804c081cb2500037880322e46bc000a0804f4900a38080120800503008d6c80840800407003dbc801a08017d5000be080b21419fc0036080067fc53d90803e01c50400b8080010f080033701db2d00320fc70001cc08001670942d881be080cf89000ac4856408fa7c001c08085d5005a0c804e6abf30003008054f7001ad0801e08334090004148066,
  0x801a69002b8880347f7c40000e025d0c00540805d4f001abc81ba0800af104cba880f805c9980060080016f05d7a881cc08010a300b34080ae08011ab0036e480180800419003ec480061603f8000e32ce3c001c0821c470003fc800207e8f0002e230b74003e6609b8002a7940cc002e09c3dcf000018806e08005f389f08c807003276c01b20800cfb00434882da08001d30817bc804486ffa4013608000ad04bc00813411de3800de278a0400c00806d2b009b6c8030030f44002e085f8e100006080fe080352d017d1480100824ab1000a2c80387eec2400960800833003128801808010850dd21880a60a721400241ed14c000808022db01a71c802e096ee8003c106d4000360509ac005a080008b49e960802408007cd003e28809c08000c70ca9e08036080010f029e44816405945c03460801d8901a82083ce080a0fd00043c803a080006b08000bf022831000e,
  0x43db80006080580d001194800c0805ffb002994800204d63000061dc734000a596cd000865141ec003607ea88008e080085301b60c806c037fec02720b3aa0001c079548042e0802ac5000a7c80480975740046080017b00ae9080fe08e04df00002c801e0ab5f80078080364d0093c88040080544901daa8804401cac0001e0828213000064800a1686900036088393b0000548006080049d00fbb880180804f870004f8801a08019cf0ac06c802829cb74000e09425802a408001392c20e0801808000c108001c10156f100e0084e40100029083cc4ec3e80034080004908000bf06039100620800f6700215c80280c7ca4000202a428000a08046390007a4801e08015830495a880b44df8e001b60800ae71d9a0c80b4080071f06282c802a0776e8001a9181e4004c2a3b34001808064390008f4802ab57fe8000801e248003c2a4660003c,
  0x33bd9c006e03092000c408003df019d2880da3c9a64001c04545c0026cf9aa000640fdf68003c0811527001da08014197888000408000b5080015b0ce1f100020802593000f2c809a0800b3f021be88002081012d0001cc80f4bdfa140072080009d0488e8828408945eb0000e080580800dab4899f0806208033a10532e481ba0801727002d78841436bdf0006208058c7001c4c800a01b888000803a8b8002aba721c001e0a5c880046081328f001b0c801444e69c00240800a7500d8bc8010227a3c00aa08413870000b8800408004a3009d208036080033d027dec802447136c002c08010bb0368ec80760800fd10073c88018089d84300001880b0039ff801bc0805aa90018a080360845f4d000074802818717c0018780da40170080279d01d25481b60c45f800d22e0fe4009049a884011ec57dc8022a8d263c00760402180018,
  0x8002e7117a9c803a080095f01d0e8800c0818f25000ff080260817aa300034c802a08003050104f0800a03735c000e080045d7b6f2080a8080102b363110802a08aeec001008003550042cc800e4f34000076080296f05c70c803008000e5015aa480541fa364003262b918005e08001eb00e34c800c043b0c002a080a76f007c808128074cf002aa06c80404ee08007c367f900801661f5b4000e1ac398008208086a50072fc802c08012d10017e4800a111738002a08003d700b4cc803cb3eeb4002608016130332908042db1d240022080b0e1008f8880240811f0500042080e008028bb004820803c0804b13012b08801e080011b080017f0a973d000a0aac88005a5c2f5c00062ae5f8001807312800b41f1040004208038ff00285c800e0beb200034044d480068081b529001738807e0ba704500000483a808011393ff19c8052080c6b90006788024080266f04ad90805a,
  0x80019902180080240823fb1000f28803a0f219c003e0800059080013d5cea6900d0080247900901880860bdd9c001e0800335005ba0804208f224000443bb940024063ef4001e05a09000320815d7300011c80340dd8ec0036081306900013881040251f0023e08128cf00230483620800a9700821080b208305fb0005c480120800dfd2aa788805c08002e70d7950800608033410011cc8070080470f00279c80da0800dd32fabf080720c5f5c00b20801ca300acf8804e137ae400c8020dc400420800b230094d8802e0804c550077c4801408017cb05a49c800a08012711a27a08032080019108003710191cd005a030818001c031ef0000c11fb9800680860cdd000088809402bf80003e0801d410b612c8040170dfc0018c2b0ec00fc0801b9100defc801808000c7d6f224860e7db57001b41ea54800920801a050193ac81480268d4002442558c003208009230022488006,
  0x80009d443c2880020800167059efc800a08017e9016080800c772f080006689d84000608005bf0b92b0805a0801e49000f54800e0876f13000080801008005950064e080ae06c6fc000e0806da5000368801608000291559c4801a0a54d8000a0800139030174800c080d7db0035dc8012319ea8000c080135d2d1620800c0803491004278801a0800ce301bc4c801e0800c2f1e48f8800c04e380003c080100f0adc1882bc08000a708001991692f1003c4a10480006080a81d00114c800630bd00001a6f730400225eb2b8006c080089b001c508066160a7c024c607b8403ea034368000e16d7f4009c01f13c002409d7ec003c08000b5080014b01aa050052080004908001d3033e4100920800a857a7f34800c04be74001847cfb4004c080009502097c807a9728a8003c08290cf000110804ea1836c000c0816249000aac8096260e9000d80801f750043408046080155f0635ac801a,
  0x342db800dc0800679018b1081ca2fcf5c0334080067f036cfc813e036588002608422410000ac801e08008838de650806608085e10049ac801c95ba34002008048e50484cc804e0800cfb0082d080100800a9900cbd0804e513dd40050080528100424c813e030ae80004080756b00fed0803025fa1000560e269c00f4080002f380eec8006a73c10056077621000180bdaa000660800edb0751ac80460800a9708e968809620925c0012274ed8000cca76a0000203ffec001e080d597000c2080521b651c0056080058fa48fd0801c0807895008268800c08005db06fcc080260801319000d7c80640801b05000a2c80380da74c0018089256f00004c80040800335014874801e0b857800320801af30238e4803a10d1f0005a080148d000bf480ae05a06000140e06f8015c080001708002cf0dd60107c2019e2c006056789c00d208066410003088040,
  0x80118d11f5088002080008908000e501addd00160818da5000108803c1f521000500801e130a56508006450e8400180276d4001c08002810affd480060805e570021908042080570101d0f48012080065335a978801e080015b084eac800c08007c3009504801805964c002c636e0c000c02611c003c0ca3cc040005b59c00683ba814003a0801d7d0037c8801e08029e9002ae48020080458f003ff4801c0803ba700326484740800eb100198c80aac575d80004080032901a10080500a74a00022080238f04677c806086e0140078080d84002c38ec240022080260b04d3d0802457f888000e9b8f540030080e81b00026c8012080827b000238802e08000830af47c804a814bf8004805c008003008011a1399c28807202c4a400700801807000984804a222fb0007816eec0007208e9b2500001c80ee020d0000440805623016108803c0812db5000200809c,
  0x5e4d0000c08000e915f1f880a21d7e04012c92f1fc00b0028484000a02ecf8004a02a7ac004c0c7374006e0807d4500dba0805413f6a800120802303077d1c80520802b970016b080240801381031d8880780cba780014211c30002e0801ab9010cbc805408000e900ff9c81e2081e697000758812001a6680084050140020a08002dd3231148070084ec6d00006c801808611150000cc81109825ec003a0801f010febf880481323d8000e080511100093480e20800409080041b004d59002c080534b01cb408058140130001e08042cb0073bc815e1607c801320898ec90000bc8010080134501008c801e0800581c3973880140800e7d060290801c080329f003948800c08003c70156608006080483d000e4c80540ff1d40006081b1550001e08048080125f00e2508002084b323000034801c08057e5008274806c0841ddf00003c817c080846101345c8016068d4804ca080050b27b89c8016,
  0x800bcb0026208090080103918f44080fa0889c53000054801208014cb0ddb388026081c70b00008c80120809df1003dd88006086897b00002c800404a6c4007e028908004a0804e790005e480be01c008002a080074f0021fc80020800b232291c0803464e4f800a8523a58010408059ed006a0082d00801a8900bba08616080357d00da348012029370003208068110036bc802e08006a32e371080a408001b10f5eb880220803095000e34801a080025f1db8b0800401c9c8001208033eb00099c80180804b13023c7c801408015d7002ca4801c080040f008ea48008080007f08006d303131d0012080ab0d000ce0804808059f50091f0802a080060702a4248190082790b00054c800c08002d700a1648008081a903000ecc8016080568d0029e8808608000c108001f30349dd007208046e5003488801e24b9bc0010080049d00815480660801d87069ff08014bcd60800040800a6f1c9b00809202851402ee0800d3f08de0083a60321b40044080085f01658c802e,
  0x80051b03253080705b8b10000814f6c00012080481300321480300811ca5000ecc801e02a100002a080d1c3005ce4803408001c106c8c4806e08025430026a880063931fc015a0800eb12af76883600800133080029306814903d408009713632c0801e036e44003c89b75c005e08010e728bff0809e081f53700017c8018073c6400040f26dc00540a1808d00000c805c0825c4b00011c80040802c09031a64802c082d7930000a480420801d3509ae88808e05fab4000c3ed0fc003c0800097080041907ebf5002a080016104c5a880080803a6d00332880762e1a6c005402d69c003887c56c003a615270006081fa500062080ebb70007f480a202aef801b404a6a000c208a478500009480100800c610bf34c800e10f0a000580b8710004e082b3d90000b4817c080240b00805c80de081524700362082ec080048116de3880fc0895b0005c0803347000d1880400805a5b005e68805c,
  0x844e2d000034807c09576c000c05e35c001210001bb00f930801208006d9009024800208000d3043448801c08002930258f0803c08036cd000f7880da0c9aff300000485880c37003000004803a080010149560080120662c400180800c95019d1c800608000b5013ce0800c4e60780006080210d006744801e0826f350000c080021253a4000a0801b7f090ee8809001da78000e0803ff100254c802e0800d1f005c70802c136a98003408003f109141081880914f71000040801e4a1034001030e0f40050908d3400d608027c1004098807a080425b00493c806005efc40058508e9c002cdbe3bc002e080c3cb006600810e0389f401384f97640660d426bc0020081762700025c802e080044300aed8802ad2ba24000c3850440062080061712d2b8806c08003cb423290808202a42c004810dcac00444c124c001e3de57800660800e09006854801e,
  0x2a0d140012356328001a3f9eec000a080179f000db083c8080bdeb0008e0824c080c86b002eb880a008002f50331f881b80801aff000988812608008f534fbdc802e08016750013b08054080024b08d0d8801208002e710314c80621025200028080b4e3000a50802c02b0880018080144d2d1c788046a0634400ec0338d400060453080022051e1c005008002f502f804806a04f920002c373418018608000e54d5a3c80820800655008a18803608167cf000264800c080591b00ede4802a0802e0d0007e0802a080359b06c42c80b41732ec029002b9e402da080317f0004b08080087c9ab000070801003b0d0004e080006708000b505cd85001208018551aa27080480823e0002a08021b5039e9481220806fcb00155880ba034a6c001604eeb8002608148ff00058c801217963800480802a6502a8c880040800d5526ad20803621dd6400b6080072703d0b880a008031ed00b8388062,
  0x5a6e800e44d1a400102b5e10400be080cdbb004ec0808a16bb04001a08333ad000128804602aeac00180802089000b348084081d44000e08000bf034ac8803a082956f00063c80421279e00056080016724eb9c801008005e70cfa44800c0a67c40006080cfd1007fb080aab00dac000c0800049041f1480960804333003c2881180800035d1adf8849a121fdc00ba080043f3d15c08210080173306d8208016082bf1f000a7480260b0644f000008801604e5c40036083387b00057080480800ae500d200800c080092f9ab468801ea0947c001208bd58001802d9180050080321500ab38803c0800df3002840805803699000140806265003d28801008007790169f8817c842930005a8a5f54015608007e103abb080480800cb5004fa0800ad2f87c006601ae800012135e7c000626cc7000240802ba507036880060aa8d4001881851400d8,
  0xc728740160080462502ebb48044a71ebc0040095327100000c80600800cf722185c800e194b48007208a445f00002c800a0802add002a00801a0f31f400780801bd7001954815a0800107301b7880da02734c03342504ac01bc080028707f2b4801a08000d355e0a0804804d3f0001e08003050ad1c48004081e3ef0009548006029b800008227b90004603c09c005a080050300b25081dc080184905e7d8810008016f700ba188002344bc4003a080015b4b96008018ae21f0001a0800c6d02cf248036043cf0003a08040bd037cd481d402e02c0014085c12300006482ce0800e3b693bd0812e23cef40078554704002a291070001e48b2040070080dbcd000354805401a424000e05ced0000c02e0d8030032dde8000aaa5c740012080004f0c9180806c023238000627b07c004e08002dd007200800c1c89480230,
  0x8012290025e081f2d3baa4029c08377690000648030080006142789480180c7184000c088124d00010c80040800b230016a480b63e5288003008004fd15cff8810622a22c00660800cb900acb0803208014d509e53c80280800c77006b0480a27b3048004408005ab006a7080dc32cf88006c0800355008160804a080041b01d554800608001370148c080780800dfd0029908028080026b014a00800208004c708007c900461d010c10e1a4007a0801d091a9ad0806a0804b7700350481dc080263b0013ac800a080134900ce708038042c2000660803901059fa482c42ba0d400223f205800080804f7b0010d8800a08587350001d480200da9b4000402f39400ae479b80003208001bb009bcc804c08627400200d7fb4001217ae60017408000e308001af028e390214b83fb0000c0808563000648809c02ae4000480800e6b0642908074080247f0134688016080020905dcb48102080e7fb000948803e,
  0x8035710065e0804801d5d0002408005cf06e9f880280800b6f00379880020801349000d0c800c09c05c00100800a3136c78c809208002d7b8a528816879293801d20804165004e0c806208020e300f4a080467eb04c001e0800eed005418803208009d9112ebc803608007eb008cf8801c2e4af000fc5762880002080c8ef001da48018080fa9d0041d480421eff2003dc0bd888015c08106550000f081740801cb50047e88044080035b017980800c2a81f8001e080275f06812c80160807577000c00803c01dc280060767f28004a249cd4002808052450005f4807e103f38000808000b50800443050d8900240800ed50284508030080bd670016f08024084ebe90003f882d408006cd57eac08006080448302c304814c478574001c08439e100008480b0080204d0e2ccc800a0800cc700a4708186080010101335c8056080a0b500edf8801240f86400c008008e10045c4800a0802fc302d78080020839a1500029c808e,
  0xd9cfc0012080051b64c41880300cad3800601f2dd8000a080107b025cbc804a0831f3700058080960800b15267cd480a008004430260c4807a29126000780800f250016d08082a1816401ec0579e400a81ac73c002602796800820824d0d0000cc80660d6a8802a009be3f500001880980cc3880078080025101a8188054080074b087b20803c08002b302cca881503318b8020e08023630051cc80181a78dc0044026a74001e0808a5f000278802403b090005208017950a6284800804e1840132066308009c08019b116e9a080ae03121c00461e9f78001e08032ed058d1c803608005cb002e508006080084101ac94801e0d555800080800685007ce8801c8b740000021f18e400520800095080018d3e48e900d8080004708000650b2db9028213b15c01e608052ff032e6882300800a630d3a08814e08011e70e781c8048cd872c00062dc6c00050,
  0xc3128006a08021590058ec801e0847b1b0000488036081d3b90000fc803006c4bc0014180000b2bad048036033638008235c484000e081143d0002688004078ba0003238c1a4002a70dfa8009c01aef001440801517006cc8800a26ac9c001a08067850003208030080008b080025902a741006a17fb5c000e0803833000c10802a08016db00dbc4816244ea68032a08001cda917c480c60801931030698802e02adbc000608007ed0133b080120801b41006d44806018ce4c002a080013d0d63f88116080699700340c801008008c30151ec809008000bf04a4b48216080058fb0da208132032214000e080277f06cbe080481675d0007e07ea54000c080302304d18c8016274290004a036c3401180801d3903243c81a0905aac020808467b1000264801a0a5b68000a0801a1100605480de08028ed002118806e01f37c001c080396b0012fc8032311140002a,
  0x205900034080008918a3088020080828100eff8805a0800fa15ae7ac8066080009708001b72bce290046080074f438abc807408a9efd00008c800409d794005a0804e2b000ee8804a0c984400820806ccb00084080420802965000ad4800e0822f8b0000e084b01fef40024008005e708006a3003c41405a5cc3b4002208012d1046728802c08107b7000d10804c080004f2984b880e60802543001294801808002950e387c80c4108a14000c0805b8700d2b4800c0c920400c6c912d800546297f00036080028d062a3c80020442000018080083316d3b080301932700016085a8b70000548030ab0ccc0012080016f8dfcc0800e19f5ac005a03e2f0001247ab0c006a080205f057138805a054b1c00060800e7d0067c8808a18f1d4045c08025730da184832439cfe4009805f5cc00542318cc003c0e97ec002e08008f9001f98800804653800603c7ec80018,
  0xb4977003d0bc06700024123c48002a080ca090012cc8050040d14001608067510221b8800616128c001e08000531e0000803e080021d6e8d9c80a23731c000240801c8b19197881ea0801d8915050480200804d5900d66c801e2b035801600bce9800c81666480010080137b0976f88032080743900b9148084080058f482be480580800b8d01836c804a08014d5312188804608092b900084c802611ed90006612b44400040800c7301446c805408026ef00417c8372080031d031a70802c6de60800ae612ba4002809a4f4002402b3bc004a0bc7b0010c080002b08001c10c6319001808002931d731880440800641008ba080420802cb7000b9c80280803bc3002cdc80020802c17000ed880a80731f8011e047ea400da2dbb88007e083101300004c80282b3704005008000c702c62c802a0800581003598803a0800f2900f9cc80de08000538a63a880c6080b0fb00933c806e,
  0x1fba80066080c7e1000bc4805608104e7000fd0804c536ce800302a52f8004808000bf80ad988030035628001e410784002a086e83f00004880e60801d95045584800608003df0047e082642b772801d408029f3008ed085d008123730008b0805a080307d001424800a08436d5000228800e0879d5300002c803c0801c55044824801643c9c8000608010fd05d4bc802a085cf8003c0801d7d004230803c08092d5001638804e08d323100003c8018080011b01077c8030080018d1dc31c803002b1c4003608320b30006c080780800511011c7080360800be100a0a480a49e811400280815ccd0004a4803c0a03a4007a0237a0000408076b7001848801e080084100315c8050080421f02689c8022080082100baa88006743d2400420804297005ce8804e0822cfd000d74803008003b9542e8c80c012d35c00b0024cf40006042dc00058080025f01797080061c94c4001e0804fa5007c08817c,
  0x80002508000430e97b5004a08001fd11bdc082589567700010080003514cdf080d408003470135b8806c03dc70000ad4da8c005408004250075848056b416a800040800f251333808036c271d400fe080136701730880b4080bcab007f7080d20cf08c015c0805a67009ac4822e15c24800de08007130923ec8078183ae400160833407000060800618eff40036080184d2482c8800c0801f9d02fd3080180272a00018080026b005c70804e08001c1018b64800203c6d000b20a74540140080018d08007e100b89d004e080011b1f525080b8373e600006421d1c006008000a757fb0480320ae85002ee02a77c02ac08b244b000034803c08918bf00001c80100e9544007208007b5057fc0805c081e9800640800371032dc080440807207012628800c080009709b5a0800402de58001e02febc0024080051700738c80080800cfb0061cc803402a24c00442af70c0016,
  0x82c7b90002e88018080045d0039188002080a943000164805e08059ed004008800c0800779007350808008055e700ceb08016080b13100030c801407bf5c0022189eb8001a080116300376480126257200034c7cc98008027e7880282d7e7cc01b008002653c640c801c08018f5000ec4801808013df00c4d4801e0800ae50026d082840804df900302881ec080002508002ab0cfad100180800a99056ba0806440f2a8001221075c00a8080010d0776dc8012080004f08001bb0edd810042080014b00ce94805408052150265148018072b0400300801aff0745a4803e25dae8001008001fd06ab7880060b51c400bc4d76a4003008029a106b594801c088fdf1000024800c08003c7013ca48084080acbd000e34802608006df00622081600e1ba000fc080a24d0001c880c60a0d0a700000c807a0972080012027674002aceaf70004018c2100054080d4800de08090410003e480089211b40094,
  0x801475002af8801e25cc7c0034080092304b264807e2d415800f6460a4c0026082baf3000530802408041bd002db8806608005ad00a99c801c4fcdac00360800c910041b88002054634004e084fa0900005880300800a7501a108805e99a6a400d8080016f17631c80088c63a4005ad89718000ac536c4005c080332b0006a4806c0806901001e1c802208000c5084f608080080263f05f6e0803c0801615172e388264080014b0ec4e083f0694600015cbcbf180024080005908000ad0845010028080006b080023317e89100240ecb08004a7fe14c00a608000290bdb28800c080202d06ae908038cd9c00001008005510037208006080028735a87c806204f49000520804f2d00030c800c0801ad50e49848096159c48006e0804ed703b64480760802c4103b6a08020080018503cce0803403d878003602688c002a080015b0d1cb880de1332e4025a08048e50006f881f0080efe900052880a8,
  0x1642d401ce929ef802c41d6eb00026081f2c100034480280817b8700174c800e081545d003058801e08073610002b4802a0802d1d0ba1888058084b3fb000048810208008cb01406481e808024a100073481c803946c001c7dd33c0006086fa19000030812e0800335076bec8018346454003004556c0034080057716944c8072080867d003f18800e01aa5c000c023f840046083a6c100004880900f2f2800320805b3d02546c80900807bef00cd34819c0840e8f00009c800638f6d00050045290000c146918000ab8e5940060080039702190c803e080749b00cff880a2080179b02bec48052080019921df8080d20801da500903c80183adea400740804c79000a7c801e2922f800420805a85012a0c808214be00002a2cd89400060801247000de080060898ca700002480080c0c94002e080a18d0001f8813804468804e03600180096081c91f0001448002,
  0xabecc002202b4a0007803c7b00584080025900779880040816343000120800684daf4006037457400081c918c00220803e1d05070080241725a8006831efc8020a0a78e401ea080099b007e0080140800fa7003fb8800a081fefb0001ec800e030c68002a182b1c0012bd4cd00052329fc4001e080034701a31080120b2f44002c0801dd704cf2480be080de0b00055880446cfa700030d0fa90009ab0c3dc02a80802203006a948184086ba970001a480540800c2544eee4801450cbe4012a086c64f0000c08152cd34e4031608006ad8d3150801e029cac0020293bcc000683ff980042923c3c001e1d5888003a099067900000c8042a87950005405be1800840800257009c0080140801a690108b88006032564001608101f500156080020a1ffc001c081f84100009c803203f5000076,
  0x9bab4f00000c8086080025901ca80806667cdb4001c080061702c8a48042080024b08002cf0434e9000c08005290c08a080120804ac3016c2c802c0801f51002b1c80460806fe90003a880fc08017b329f6a0820c4c38c8004c0806caf00e9d08036081bb810005948038080ed55005f44803a08016390011a0806e080101f0018d4803004153c0036080035b1453288112080263b00090c810a3cf4000082081b4c000e0813157000160801008004270066c08014098c78000408012fd078ab0803e2bb22c0058080254f0ea924817c08730310000ac80de0800029a57f3080940800161034d5881ec0e2ef001580800029116b0080606a23400166080da8d00017481760800c07656e288016080082105ea948078081e10700161480621a4598001e02fb3c005208007450045a8800e08d82ef00002c80181286d4002808005cb04e8c4804e1bee5000200800ce3006cd080100c5430008c0800757004e08802e886524002c,
  0x11d91800980dedd801540800b8d008550844c081bacd0000f8801c035e20000808002091698b08012022c1c000a08113e3000228803e25e8240022080db2300031880060800ec3276fb48014278ddc001609701730000188042b26c5c002008012b52445dc80b233cf3000060805413003414806e0ad5b8004601a3dc0014d2b44400282a6f3c005a0818941000210808a0a24a0500000c804449d05400f06d70cc00b2080007f045cf0809008147070008d0817c0a55680052080a765006b04808a5f694001c408307450000b8803c139e4000ba08486d700008c81fe080457700c8f0803004d510000452e0780056a9f5f40010080047f0da5bc8090080319f003324802408185e90005f4804211eb3000720239dc002c0281bc00220802f4d009690803e080795d00718c80a6080003d0de82881860822a890000b4819a08928802ce,
  0xc69e4001e1796700032082de6b00049c80166c3de0009832c83000be08134270003cc800802fd4401980808a4100169480fc29dbfc03d2035ea802e808009ad0d54188012862b7c000608009f7003088804008032ed0085f8803c08000496305a08014087f3db00008880421939f40040082a76d000324803e080028d0164a8805801a718000c08016e50b0370801e0291fc00060822b6d000d98805408018c700d140807230c624001801c0ec0014080ceed00209c80100ed3cc000620d4080006080098906543c801e0cd230000c080e537001968804e080095900972c80a40cdf84002804623c007e082938002a09318c0114080078b0ef24480ba0802b970019f88030067848002a0833abb0001148026070958002e3be8b400f606435000080803139002000816008027e30078c08050091d5bf00002080120801e130b763482da,
  0x2a2380003408443650000a88084080277f02b5308026080ca8d006ea4801e08025bd000e0880300c1e58008258ad5405400800061080061703ef050030080055700defc8062921f80016c1679b800ae0803b3900c4bc80de04f83001020a6d0400320821973000458803cadda70000c0c8d98001c08007e1027960800c0800047080015b0c7a89003cb27eb0002c6ef678003c0802c8700260080185b4db0000a2c8ee400860802507001cf0800c0800c830432988006080229d0017d48040061e0c003816d1f4001ea3af20005a08e74e700001482e608004c100d560817a08011390caddc84260d28a000560800a85b60e4c802a06b9e0003c033a18000c08034c901c690801c47128800020c23a40042080069d912b50805a080823f00041c805a080025700da68805e56b7dc0030080036d004704802c08a4540054080224b001a24804601a940002a,
  0x80326b01be4c8048081ddd700030c80142e642c000a62fb38000e080bafd00014c802208006c507cd8880244dac300018080316d00c8408024072d68004e080175d001d7c801456312c007008019a30008f480900808e1500d644802a08015832d5fa080ae108b040008107edc005815a6bc0018080024b0990cc8090080e903000684806808152d7000c348076a08a980008084b529000088800a17bd4c00c009d56c044c0802581020a1c80ac0800097080010d0e46fd0002058e20000a01fc8c006e083e7e50000d08030106e1000161acc4c000808004a303444480b208002510089d080960801ea100b25c807808003f59a29b483c80b9b4c500000480400a18a400026800002957640c0104324200002069c74002e1b3a800014080663b0003c8800a262d7c00740410fc006425de140050084752d00016c809c1d8b5c00120deab8000c,
  0x6a17ec000a0802263002aa880a8080026534db38803e0807c81007bd480d2080283d00075880120802395104dbc804808044ab02114c80d06b2ddc0104080040947b04c8010184974010a080006d08001071495890034403890012e82156c009a081b1790006c085fa04eef4000608a66430000c08050082f501000920800a1e5d2400c60540000002d83bd4001e1aecc0004208013af00f9ec80280800241080035f037f15000c0834e40012080062360c570803c080a22f000ca880266506b40084080120d001d9c80520803cbf02d6c0800208019930014548022080037708dfa88020080568f002288800c081a453001b20803c0800aed01bb18801c0800151759450809608006f1011bd480140800dfd01cbc4802aaf16c8003c08007510d9970843e0801bf70010ac82461d300800640483000080080010101d20082340815799001808801229c8cc00580802803000ccc8050d97c44006a080a9d90003908036,
  0x3969c001e080120d11c4a8802c1615400058080031301dd30803247d1b40070080481302463c806e01e010006a06620400cc8ac96c00260804255036e488048608608001e083f79900016480fc080428300a19c804008557ef00018c802408a18c1000024800e0801051092e30802a08036cd0184ac800402184c0038031484001608000610e73a8800608230e9000f9c802a0801871097ba8831804bcd80684080363b035700802001c6c0000604958c001601c45800e008002b3029d08802e941fc4004a08612eb000248804e080766f0075a4801602feb000080808851003100800c08005f3c1b068800408f4600032678bd40004080429101be9480420ee65000320815d450001b48036153da0005808004d50bb17080868c958400a6080092b08bb7880080802ccb000dd880040d6e0000427b042c00200800e17083554804e0a3d20002a,
  0x218fe40006bd2d38009a748b9c008609fb48001001cd5800120800503052f8c800608000ef027c788002080008308000bf055ab5010208b946d000080800c08013ed027628809408000e3080028d013141000203baec0136082cbf900069080260259840090080037300890c80840802d1f002dc4800a11fcb800903adc5800140800c5b1eb300807008001192c1960801e08008271e099c807a08001cd02aa90848a679464014a0806c190193f880140822829000560802e027114006856a5fc002208081b3000270800c0800347618bb880260804c7f00288480360800623017420808e080035b027ef480260800b030017a8805808075b90002588084080045d60e040800808056ff0079908090080551b017c9081443ea398007c9c22b0007e0800107014a54803803509c00ae96d988002e0a2c2e900000c80b4b2f55403b6041908031c080ba0700aaa0806608d58b1000024801a3ce3200046,
  0x266fc0012085d86b000118800c362d50001c0809d55009858802a0801b2508e764800608af8b3000018801a080d31500295c80425754e000220805d31002b8c8092078e38026408f73b7000010805a0800ddb045a1c801c08346d500038480e408e4c402d6081212b0042f08164080011901529880cc06047000d608011d7073eb48036b809080062045d1c003408000e3016a4c8008080010f1b2e0c80548259dc0040182cc4000203d45000340807faf001b4880060883e9300009c802a0802ff500052880080402880022268c14003e0674180094027810000c088d5800441f5bb000583359a0006c080008306da28806e8141e400281e9324000e0820659000bc0806c08045f5005618801c08055ed026a9080e0080083300fdd083d048b3d00384080c4d3006918800603d3d4003c04b59400080802e070276ec803a08002570e6dc0800e,
  0x80132700b58881c2080201d014bb480064338f80004080050b04fef08012080014b0a7b5c8014081234700017c80d6080055106a218801808002810114a8806e169c54000a08003ad003ca8804203bb440012080065b013cb080320889a2300001c80e2570798001a2ea1f4026808078850004ec8026080258d000b38810e08006f744cf9c8324021f1c000a0800cf701c920800c0812707000dc88144082298b00048080360e7c24000c0827c2500015c807e0803d1f003c00804808008e9009c308026080035b24098c807022df0400d80805aa1008b1481040802e7f001d3c80060835243000080802e6479f4004405357c009a6ae4980008036bc800663ac6ac002e080093506c9f0816a09239c000a080044f3ccaf8805003f9f800dc080023b019b90800e26205401f00801e01048a4480b40801af3020a6c836e04171000060805e2d000afc8046081d1fb0000d8800608032e9077f4c8110,
  0x7cf0b40024081ef8900008c809a080044504398080180800727207690805408009550418688008a6ab58005e61d9640012080016fa0cdb8804419f0f00016a6374c008001b88c00be08d3ba100007880bc0802b550371f0814e089800f000084802a0800859024120802608092d700050c818401c3a4011c5ed974008808037f300146483ba080006d080007109843100f608037ab0080348008a4632c003c115394000408001b10dacc4800208007cf7324d08028080098f002f408074083a2d30006b8804062f118004e0800cc7008ea48008363db4007208066eb015028804e5d844400a2080245f00155880b2080317300357c804408005a702902c803c04b85c002a0813db3000d30803a08002f50120fc80a4043e3401540814dcd001bb481fa50543801c008003d7052f38812e473ca4000a0801d3f001e78802c040c3000400800805002cd0805a080705700075c80560802ed304bc5080e4,
  0x82d72d00015c801a0a22000018080161b00fd30804c081565b001a88801e080dc7b0002f48042080230b0069188026080a283005b24801208062dd0086d880be2d245401520816d7b001628803c0802ba900bfb080487f8e60014e0c7b2401bc0a0463d00000c83800481b4002208034ff00e74880483e2038004809b34e100001880620801307396b24803a0803c4f00063080a20801feb04c3ec803e1dd470003a08008290ea90c8018c5be9c00189428dc002013e23c001e0672a0003008071590002c08018095630008208007bb002394813408848e70000dc8030080025900a78480180804c7300175480d8080cc890003dc809a080130d00189081401c99100660080170900d5b0801c080521b023568801216f65c001208003b93a46d080061e1c1400120800eed000fc0801acb8e440028080ea8900068480660bf8b0003e5f455400120800139080015b035a7100660801f390050d48084,
  0x207b20000684eefc00280802501009da480326a7c60002a313634006608040bd001280806c0722680598055128001e0801e6d014d24801a081df8100008880605a8ee80012c5b2d4002405b4bc0010080f3af0004448006815d3000180800d87038580800e08005fb04127c80340800af1352d34808c08019c7006af480b4081eeef00010481d8080258d019d948006080009711c1c0809c080002f0800053068b690006080097700558c800cc5331c001a08064490002b0807003471000aa080026b06cf3480540807b710007f48036025408000a080e7e90002048068055c4c000a0800dd3001110801a080b2c3001894816e0800d2b042e2085a40636d80020080006508000bf0468e9000a91206c0002080f0170038c0800a021fb4000cc6ae24006201cb50013608001850482ac80b608007bb0ad588808808be40300007880540e07c0001e06e3dc0068080a32100872c8040,
  0x7ff87400cc553984000c0d19b40022349698000208003d70b24e4805a4997b000be0340bc01100800cb9005c2c8526080098901d7188014080129700c44080540845d8001e031ec4000a080094302f838806c05337000840800c2500310880900800c9d070308800c080013707ebd0800e08015bb0a801c801e39fb18000a08019310287048012080e615000120801208099ad00021c8036080079f003e70801408011a10021b8802e06813c00d408004633f23a48042154660000608002f5029e348042080d91b000af0804608141c5000ec48062100d00005a081b3dd0015d4805407efd403d001d9f40036080823f0008888060a69b780002083c48b00008c808208002ab009ab08008041ec000060801f991487fc80d26287f0000a080fc6d0000fc810208096a70078d8830e2ada5c0006080ba6100041080040800a63010f088006090613500003c8102080134522f758802c,
  0x34f27c00fc08002f5007e2c800c08039bb00868480883289a4007406cc4c001004356c000808169d3000914804c08385c10003cc8012080a7d70007508006080049d0b588480b60825ca30002f880c0080025f018578817e087574500015c8018080481d0017948020045fec0136b09a0000e008003e506b0c0800608027550018c480300816ef50001fc80700800be91feb7c800204609000640294180012080169302646c803215e5a000ea0237c4004606804001dc3ee978003408003df0154e080421723ec01b008011830152ac806c080050960f654830637aad801b00b45b8006e632c3c00300bff1f300000480121cffe8001c0380a000140812fb300038880780800925003208806a082842f00054c801469abec000a0b2248001411bfd0003a08000970db7ec800205fa38002e0b9a3c00262359f0009a04f88401a0,
  0x634728002a08001af13a3f4807e0e5ff8008403255000900802dc5015ff0801808004ff01dbe0808c65bd48000608024a105b64c819e86db0001500804ed7002aa0847a45842c00720834e4d00009880460709ec000608000651293f08050080154913493080667d362c00340800c1100303c8012080020b019ae880060a1f72700000c807e080a82b000270805a03a404002c0800d2b08118480400800265080060700a2cd000c0802bcd00386480061098c000723df4c40006080007108001cd1f95f10012121f5c002c51581c001002073c003e03da1801200805c05000a88819c08024fb008ac0800e080283d0006ec8058080014b09dd94801442608c004c13a78400320801df50026508078083aea90000e0816e080316700929c810e080bde3000e68821c086c16100007080224bb37c006608007132f9d608018a8de3000420802e0700af1480120295c8010e08000e361e0b481f4,
  0xa403c004c11765400860801433000c40801c08000618f14988018080ab9d0053b88008b60c1800840800ac12d2b4083340801b59000858801a019ec4001808276170006448414220244002235278800140800cfb00146081202840600022080413f013fd48024080032b07c77c8044110cbc001006581400440279a4001604dfe80026080227f05a28c8012080087100f208804608012b5020634800e088820002208009c7057414801808078d900500480c0182f1c00a80809ac30058bc801e62d2a00006325b3c002a080580f0003c081f27418ac012818e324002e0800b1155d07080d408014a110e6c880100c9c1800360a19e1100000c80480802543010e0c809008034af0005ac80ce41ef3000420819bfb00116c80ae7020700042081849f00067c8046080007f08001fd01e3c100ae7296fc00a40808f23004edc8054994204003a184980003c,
  0x1d190006e0427240006080008b080011b02235900129f65bc00060c89080154284fd000c60e943c0002080064d856580831c089d5c5000078820a08001a362643c8002a4c9b000281b8ee000860800cb302d1e4801e2e820800a670a70c00ce080017b0106d080d00810747005430800e0cdfa23000004803a080ffa9000780802a08007db0987848020020d4400f005efb40022080f18d0004088024080089f002280806008023d5003840807a0800e216bacac800c236434007cd19784004a0801c330013b8806a1d5d040002080b07d00055084aa08851f300002c80d0051714003280b7080046082c2ab0002ac803201b3b800280800a3d0e58488024080024b6bbad0803e0802ccf01912c803a0800b6f430980813846e510008605dfc400281480bc00120fe550000801fb8000360800b23b4d8dc801c080046343179c811608005fb0fc3508066,
  0x10921c001e080229104dd28800a08a418f0000b4800c14037c00321115a8000c02941000360e362400480800f5b447334805803ea3c000e0803e33008198802408003fb004280808838fdf000380800419177a00803a0807cd50006b480681a474c002430584c006005d7c403d8080e951001a24803408007cfa57f4484fe6d5120000624f3e40032080056501c310804608308c300063c803c0372840032080094f00f8a8801e419804000a06a9f80024020a30002a080157d09fcfc805a083b483000678801208000c710179c80141135dc005a084e6af0002a880768dcabc003e08030fb001040803a9887ac004a080772d009068802a0805d4f01df5c808a04b0100066022a2c0040081087d000204809c0800097067614802c05483c00780801d3506695c808205358000aa05bd5c00040a2729700000c80200bd363f000004800a,
  0x42bcdc00127958b8003808025cd002fd88066a0b61c00160b6dc00002080046303394c804e08040eb000b60801c0800f4f05e8a880180a0f3800240d0e30002a08085630001d4806e037940001204f754000415800403561e5c9802260804b49000c24801802250c028a073ce801cc080027702ba4080380800bdd25f3908018112ca000460802bfd00c894804801b204002c1f0484007008050d50228e480121005d8000c08020e700bc70806e3248e4000a0813913001860802008007ed034e20807e0eae7400060800035080004f339879003c0a976000100800ec30021c0804a0803745000964801e08003550107f08184081972f0000a882780803bd70036f88196072a7400cc0801b3100a28482f408346a300030c818e0b90b00034593aa800020907abf00001c8028080a11b0001bc80320620b0001608001f30a3cbc803608043a9009e888002,
  0x809b1d00024880120800655017114802a08045ef00289080100804c67001d108048080000d4c3f80802619c51c01a4080068300303480f03b2d7400cc08001df0a10ec8102080651100b6f085100206b00034080006108002592bf8190078393d9800780803dcf0047b8800c07bf90000c020ef800120801edd007ca4804808071590002c4807e3c80e8004e0887b5100005480180800d0325fdc4803e9199a0000405e5480024057090001208001eb02a21c808a06f6a8002c07f1000040078d80000c029bf8004e02d17400068fea4000084088b00024070708002a1c81e400a848c4540072082eb110000e0800608002a50059fc811808060f5000d14801a08001d302039080e214cb5c0626148f6002b608039ef005874801466f78400041376f4001ab82c10008e0a1cac002c252034001c08009e3002214800c,
  0x80041b0046b48054080083301208c802e087870032402e7280054080b8eb000f60801808daffb0000308044080818000408008cb002220808042afa0006a05c48400740801b7f002354801e07a518000a080a0f10012e48032429f70002208000c7aa8fa4800e7db510002808089c3000d80805c72cc2801ea08024f506a4348312080060d03d590801815b160001e43c6bc003808028f701ac5c803a98658000780fcbd0004a30df24005a17f1580046080026508348480080806443003c1480369a5dc00262796e9c00d2080038f0800445008c59000e08523bd00004c8064080f6ad00015c801a060d40000a080503f002604803850d05c0054081e72d000c4c8006b13de800120801655071bcc80be0800c2f20a3188014080b7d10005c0803c08051d30006888028295b780024081f42f000390802c20562800540805fcf013e10802a08049550040dc805a,
  0x804807022224806008000f10fb4548024600a7400780800d0107da0c802c5b289c00d2080029531b92882040b45b000cc59a59800a2ce70ac000a080010d08001c1104fa1000289539c004c08007b501d94c8006080056505c3b88042080059303314480c608023590007388006118c8c012008008f557be7480060800d0f002550803e21ada4009408001a50479f480c239b97801f2080b4c100427c83f022f3f400167d11f8003c0de3000020080063d0052408028080035f0c8a3080140803b890087f8800a080199702b4ac8006088c00b000048800608017f52acaa4806850041c00720800b3f0038788046d00614002a0809efb001278801408000b30800101017fe1000408000590b7918803201eb140004080234500969c80420803173001938802a080024b00af1480120805b1f0003f080d403996801860800b99086f9c820810971c0096080187d001e00804808000a7023d90808c0208d80102,
  0x4283c007208005297c91c081120399fc00202768bc0024080352d0006a4808e0801f4b0bfcb8804e08000650800161032f650012bb78980006965c64000608001a508002b300fd2100180a19700056080055d20402c80b2088353f0001208084080359b089238832c080016f080a8083760800a8b2528c4802a08036230021c080261fab2400524d1570003e081cd1b0016c48042087790002411b0b800780d62c8000a08000ad03243c801adcf7300028080058f334c80804a0811a730017bc801c03075c010256eb900008285ce0001e0a51ac006a240e70000e02d224002e44da38003c0858ea10000608050080018532c0008018080ef93001a50800a08009a3091d04801a0828c9f000328807c045db0003808305150005208028063ff00092afb7ac01f81d566c034202ac08001008014a10019f880440801a7d003170802e08006b901a2148054,
  0xe277000200800a63001ff0800a087a99b00009c8066080003b08283080180800f2503de608020080001f080002f1158a10054352fa8003c0f8900000a0805c0f000ccc801405ca2c012a0800a975b6110808064ad70007635e8fc00480801ee306f5f4806208021f500f7108054112ce80046097ec6700000c804e080010702b7a080260398e4004808042b50004c48022c036c000dab3ab2c01360802849079920816808ab8870000908008080ee21000dc08028d58e500032bdf86c005408024bb00064480f4082166b0000848216716d90023008050b700047080169bfafc004a08001157b70908070081cc4f0002d0800208004630087ac804e68c590001c098628003e0800aab02793481bc09c668d00001c81da027770001e08002ef044f4480e2bcea7000960808b0700ca148006080033d1696f8801e3a7ba4003c2704d4003c01fe3c00363b0e80006e,
  0x802a010ad7a4801e0801549004568802408001752a19608042101e24002e080002b14eb00801e0800ae70021fc806ebecb980028145a28006808001b708001bb06f8a900c603b824001c080010708002e30259a5000c599f640096080059f0c48c0801ec4fecc01a008a39e10000ac811e0805e75000ee885b20800de547487c8012069780001408016390302c8800c11eac000580807741004290810203c9e4003cbceca4001e0800c25141588806e11ad9c0042048c58003c0800337bc5f008030080130700b420800608096a700419c80641443fc002002ceac003003931c000471d5c40038bb184c000c028244004608025430a2f30804808000c108001df039181002a08ee8bf00005480bc0807bf10019cc81560800bdd00143881b408000970513608050080006d08000f104d30140be0801a7d00281480c00800cf7011d2481ca02cdd001ec0802abb00e048824a080018dbb2b4c801e09615cd000018800c,
  0x8001a514b800806c8d8cb8004e0840fa900024c800c08621cb00003c802a029ca000060b64fc000608f5683000018803c0803a2b0743d08012236904002408576d7000234800608014d5027378802404ab5000e40800f1700790881be0f961c0196064e60023008012b307a80081082b13b0006008002571360f0804e084ad1f0000ac800a0800119080013304cc81001e08001a57da534804208219f1000840803c080009502fe988072890ab4002c080098509f67c810673e000000e080078d002f1480280803cdf0006e4802a08002e70af8c0808a092a0c000e0801a21013690802808002410e514080300804031043620803c08000df0d2ac8803208001af00a49c83b80883140132217a1002543f696801a80af908000e08253b500007c804e026200005a7bc94c00300800a6f01c50480044fa694008c41849c001c080112700198c80140801c2d0009ec80040800eb9004ee48080,
  0x5c7d00006a081848d0002dc804e0803a1f0089708044021d1800d6080028d00c2648024365394014008001d3138e2c812c11542c00a0090413500003c804e055b6001b0080002f08005510b6d010104080159712522880580835df70000a8802a080012508001b700ea9d00300292ec000e0801b9100a808825606651c00260803ae1004a80815407d178003602c85c003808028970008a4803601d0500006080006d0da56c8018067d84000a081e92f0015c080081ff450001c0803aa5042e888032241ebc00100801e6d015ec4805417cc4c00b66153a00552080110b003f74806003c6ac00600800119107b94800402e5fc0006101e38009c08009070204908080080011b039f108004b66568002a05ee6c002c080833f00fa7c802e0803ebd0008a08042082d17500038480f25c9098013e0800eb104e3a48030284224007c08017d502ae94805008029ab01db1c8082,
  0x8009f71dbfac800a08000670bc5e080c806a730002e0807d7701166480360811e93000a3880241d88c000fc0800bcf04d23880c608018c1006aec800c0583a40062041f60000614ed0c00360fd0d8001808000b3033058802ad626d400f4080139300608480f001ac040156080243d00d11080300801675001bf0804a35f27c0012084d8630001b8806c043e80014a0800241080025903b465056808023ad0c3b3480200334cc005406451c000c0800b15119f2c801202ab7800523e9d9c003c080249b000a14800c080005308be6c806c0804eb5009bdc8018080a4570007d4800e08004a9027ee08042080392500bda480120801b6b022b8880060800be9015a8480480801795005bcc80642ba82c00860846f3d000038802e081ad4300021c80020801f0d003f2880760801fbb015e64801e080015d63420080140570f80004081a02d000810801208028f7012ce4800c6f012c0038080004707a6848012,
  0x805ea500baa08096038b34001823dd4c00a602422801261717d4006c08010790e714480480800a3d063d2c803005f85c00540800cb500663c820c01bed4021608002770af29880161341e4001a2cec78003608018fd024d1c807cd2b22c007208162550007b0801e034104004e11974800bc0800641012f4080c408017771d24b88018080bfcf000c78803c08002e7080031d005a31001e087e46d000084803608000bf0264788006946794001822b90c008c0ce6f23000004802a10dfc00046d58a240012080e6810009908026080144d0017d4800408002ef00df44800e080143b0031a08004080030500a9f8802a23ee5400440801ca5106f3c804822f2c40090083d0070002b484c008004fd0163a481e60800bb715c0c080861bb81c0042081468d00019080400800c89033b1080180807ead000900801a031874003067fe2c0016080019900c9c0800621e6340020,
  0xb9bc48026e0648b403f8081222f0010e480060801c2b001850802234f014000c08018e5068e5c803e08016eb003358807825a1f8000c0800b9306cef0802208c053900009c80060800047080006593528100240800acf0020588072080799100d374803c0802a250129cc8024080050b0800515002cc5008c08006fb043f6c800a080667d00ceb8802c09f027d000010808808002a5005a00c0020804c21001f9c804212e128007008000f17d61a880621f571c00880a09a4021009d61cb00000c84680804bd902d21c800808be1c00180801345113eb48012080298300bbd080180801b37001dc0801e08008e9011cfc802e08000a3023b688020080050b02156880585cf058006e21c4c40198052294004601bba00068280cf0001c01aa180084089a7350000308132097368d00000c80420800685011ce88074184ac000a80800ad9002230806408011d7004ed8803e068f24002a066758024608004c7005d648036,
  0x1b63c02c6080047f01581882580feea801da080d0ff00647c800a08018551cd91080200df7500058080febd0002a0800208027950011e480340801c2714e5e4800605689800360800bcf3f75fc800c080159b12f4a4801e039d68004a12355c002a75b840014a080023b083d4c8022041b98004e01a6f400060363c000960807ce501152c80fc08013670bedac800c080006b50c76c800208002bd08005db00dd01003a29628c009c432c8402000a6b1c037008069010031ec80782de394003e790858004697d88c00060801f990008d0806e0651ac00240800bf50aba6c80720801093001948801e06469c0004086ad1d00009c805611e4f800a61db82400a408006cd02458c801008045e3000dbc801e0800dfd0717188030040878001ea5de3c00c8083cc370000bc8178080891b000f6c80200d5c1400182ba9cc007c1dad2c003e,
  0x5f0898001e080010108002e301b4a500c63994e002b20803e770008c480d81be46c001a08030d100543880c04d6ca8005a2603440012080074b03f34082c83201f0005608003fd003b84803603a678006a09f4fb700000c8068080254b003a3c801c0815515000bf4806805aea4004601a2e001bc08034810858788068858578000656ed3c002422cd2c00220800b89002b80801a03a7d4007209c17a10000088036455ef4002808004a9004e6c800208b2d69000068807205966c00220832ad100018080320802e9d0928fc801c084d01100021c81ce0801ca300e4d8816a080d21f0082548040080b3e300093c816202a1500198080ab07000f008026078bd400246568cc0054080010d0160c4800c08024af015af4802828c6d40012084511f00022880325da2bc000c099f5c00120cce08000a1b01a4004aa538f0006697a65c0028,
  0x80cf3b00023c80e4039c8c01ec03f80c00583956f400420817851000300804847d3300054086ef8d000048802c080229f011650805a01b66400f408001a308006530130bd006c0d490400482034fc002a0a6ed800720abfbb300000c807208037010010508030068010002c0800a9f0dc91881080cfe4800101175b8000e08204bf000134804608026c300444080e0080003d0d5800806403a51800620d4e04010e01c2c803480e2ec802a608cf8a1000034801608003b326d9f0805a080556700936c801e0800a1f073aa0800c01f66800e4080e8000200dc1c0003c08031910008d8800a0436bc004201d8b0005c0ad40800ac080236b004c208066087c96700006c800e080018d3686f880b431c5d00082082411b0004a4805aa755780014158e90000a180aa4002c2b64b4000a02fbb0008a08000ad08000e9029ff5005a,
  0x38fc000520801af3020e8c81d41ea6d401860800be9014b98833609d0e2b00000c81320896e800126abe940018080e3c50025d48008151e7c00460804c93001158805ca769b0001208a9543000064803c01bcc40012431e70002a0800883ca171480126887780084080b3ed002ad0812a0bff1c00d408002230085ac802a08166af000160802408018f51d9068800406b97000200800a8b027bb0801217101c00c60b7520004e080499704456c811e1ac5080068088e8ad000068801606a464002008042cb01b89c806c08531e30002e480d00814d71000dbc840898853c0224080224f003364811808005cf00b30480200800ae5005a64803608003ad048560806019f820003a45393c008608377e30004a080460801f0f00384c8038b8f84c000c022dbc000a0800b7b2f5b48800c49f9e0001e082d27d0000cc802a3f87f0019a4099c401a4,
  0x8000951d2d0c801602518800540f2dc00048080005902ffd08020080496d004d9080240232780048080800f0042b8803c01d06001b004b1c0016008013bb011880859c0818eb7000488803c0800133012430802a03db64001608027af004110808c0802ee7000a18804008174970002288006080d43300423c80240881a9d0000b480320800191254900804003ca80004e08b4f4000638a198000c35f340000e0a9a3c0036080009d0d430880a2046564001c0800b1500cce481d608000c10128b08016356934001e080018501baf88002080569b000d6c80160800ffd0c7458802408002f5028d70805438eb4800420802f4d0025bc805a08000ef03dd10807a0c8d44b000004809c033e84003408001cd012c3c8014a6421c0012082b7e7000c708084080067f00584880166238a40006080025f0080d080c808001bb655ee0806a080001d160b6c806e02d610004c08490bd000078814c,
  0x80eed500020c80b201b810009808001f705dbe0845c576e0800b40806dcf005f0080400804c2103dc80809c080011528b1f8800202095c001008029bf00204c802a0802285044f708048081b4a50000c0803c08001379542e8803e726b5c016628638000080800e7d00799080160803fdd00fe1c801a08610730000d08034080290500430880b4080099b37bcc0807a080122b002cbc80c6081ebed0001408004080052f0475c88026024b8400105189dc030c3b64fc00fe0801f99002d38801e08005ab0248fc80160800139080017f016ef10074080029308004bd008ea900ee8d086403300932e4500000c804a080c8dd000e08800430ed3000200db910001004c95000440804679013c58800cd2f2300028025bc0001408018d7117d58806c08002b3028540800a080008308001a326ed1d00380800d210b7c0480a00a3ecc002c5cc1ec00242de10400120806ac10002188060081b1630003c8803439d5f0003e,
  0x224c280014080268f06b8a0801c08106c7000468800201becc000c080083300cc048012080045532070880662d3de403b23fade801f801bd9800a8033e28004408028490b16d0800c0801c3d091118807611a564002007c18c0040960b4c007408492e50003ac803608002873cb5e8801e0807835004244800608073570129d0804e0801c2b000a348016080cce500016880682ba0180010020d78000810388800047ae080001408016550031e88058080020b03c168821e08013bb00a54c81fca98774001e0800f0d0505c8801e080009d0dd8748102119868004a1d8eac003a080013728f9b080f208032f9012e84814a022f5802b8056218002408041bf0025c0805a1a7574000605960000587736d0001a46de4c000a0804d2f000f18803008002c514da68800c080071f080074f00219100060801229184b24800e06eab8003a04a3040020,
  0x1b3744001217452800e02baa3800062c426c00521cb498000e09b78c007ed5278001ec187e9801de04223405840829503000814816e411f28001808010c10027c8801e0800fb315db448052080166d003af880060800f4f002e2c8018080c46f001f5c801a080560b00f118801608025f7018fe48042080007120bba8800e08006bb9db074803a0801c27000d9880548e2d20001e08098b10053c480725d0180001a0dfbac000a080763d0005e8801a0801f7b01c2dc80361101b80012020a7c001c08398cb0004ec804a080092b478e0880940806c77002e8080fc031248001411e96001ae08020b90ab2dc803c3c035403f2080a56d001028822c0800e571be6d0800c0807e550022c8809e08063050013c480364ac050000a080051509ed9c80360800905005310808469dea80078a28a78009e080085f00c8ec80187502fc008408878d50000bc802e,
  0x81a30f0001bc801e08044fb0060f08024779e08005004c1a8003a08001f301848c8018156aa4002a3a155000306fe85000080804e19001ea0800a080032b02277c801220fe98000c11b2f0012c08000f15b64b8800208c31f700002c807605bba8000821114800700360d8003e04a914002808575b10000e4822408000df0ea1b485a408005030053048006080038b007530800c1ccd280030080013d025b48803c96d5c0005004a060002208002bd313cbc80084ec2cc005ac79c88000a081379900108c8008080fa43003584802a080467b015e6080120938415000014800a080040908005770066a9005427144000681a363000160814a970006cc811c080162503089c801c08027d101c104801228aeb0003608a91b700002480140801a2300fc4c808801d04c000e0801d4b0026f0806c13e088003a07eedc000c092cc4000202b108002e,
  0x8023c503c1bc80023c1168004e10da1c00e4081b17900008c802208000fb080042701a8210038080044907db9080fc12e3680028080013d00d6c88030062e08007a0c05f2b000004800608207f5000128800c081da4d001bd0802a0800dd321f26c8024256c34002a03aac000640800935005e3880140810d350010908076080002509047480501c54540010560064005008001d30e47f481b408000fb019bcc800208008cb00c848800a083ac6700027c803c34c4f4003c080061f07fdac804e072a380026b16b54004008000a706882c8050082b16900016c8010061ca400aa0fad780018080432700f5a88012080042735472480349bc40c005a01f69800145ab20000940801d21000d98805008019310079b880a2091a889000034871e1898e800140805db900a8d08030080018d08001b100de11002e0800da30019ec801a080abf5009be080905aab80002e525a740006083dfd30006188036,
  0x80158f03ab4c8028080236b01bbac8012080008308000ef0d9b01000608165ef0004bc801e080010d13186880d202061c001a0800259009e20801608003fd0e295c803e08025f70032d8805a0373c40006080004f080023903c4d90058080dfa3006468802c6aaa70001008007e1002bb0803608052b10015e4800c5898fc00260803853000f80810c519f780062032a7c00de081325b0023c881740809085000200865a66b0e400040807d5900072c8008363e54007c0a9c1400540803a2b000f9c802a6525c0001808002f5009db0801204029c001e03d1700008105d6000045e924800180811a1f000108806608192470000b480de0805e2b00bfa08038080007108000e50482910082089095b00009c803208102ad000fe88036354e8c00640801517130c7480080814f4d00169480289bec2c012608000830d0a2880140dd2000018029fb00084080051528f98880160801d7102d894844abc22a802be,
  0x80125f0014288044049420002e0884dc700009c801a2e0130002a08039a7000b84801c3a992c008cca225400a037eccc001e027150003c09a5d800260d340c001e08059ff0019d08004031a5800780bd40800980c4c18004c080033b074310809e08019ab002eac81e60b7428023809035eb000018801208013070132cc802a346080001a0812701002df4805a0e55c8000a29637c001e02d4f801264a26ec01680d5ec400840217a4000692f928001208004d50b019c806e0802d1d05907880d208866400d239007000040345d80008080092f50eda8800a0800e5d1657ec800cac266c007a080045500375880120813dc90005e4805a08001c1024ec0802e1ec00c001e08005bf005cb8807a0800d810b79bc819e0832fc50006e8864e08016390037c480348ebcb400846ade44008402d4bc0038,
  0x800f5300d8e080cc11e28800580810e8f0001c8801a33e3ec000c280000576a0d480d004be0400060816735000de0805609f7f4006c07e40c009c0246ac00d66ab5e80024080022d00ce1080ba01da9c05ca4b94c8033014d858003208050470008a480040802467090444800608004490800551004e31000e080ef27000cac80422cb1b00006080035900a21480121bc440000a29240400080a02bc003608002f902ad30805e080001d080003b0a863d0014655bc4001805146c001201c6d8003c0801021013880808e3433ec003e080cac9003fc880780a2481f0000088046080080f001efc81f2124248010408005cf96ec80806c49446800120800bb903059c800a08011c500ae3080500321b000160800611009894806c0804a87003f6c824e08006c5181c108126d7fecc0294dd1eec004208001e70800259007899002208002a56587ac80ba141480000c,
  0x53ae540070080823f006444804e48fb100042080003b080014b07bbdd002008004cf16144480160edf0000b608000fb25021c807801bd9400f62ecd6800ca5184240156285b880024080011908002dd0766b1006e082875700076c80a008046430010a482785613c4004e0800989151aa883000635f8003414d2a0000e26972c003019b59c001e43a4e800840ef020001c0803dab0203b88042328ecc004208001a301cc20804e81381c000c0502140036080006b02be008048080004708000ef044bb1000e0d4a2c005a080152b195160801208051a1005f0c803c86ca5c000a080a349008f1080ba1d2d04028217e008033616b48c00c80806859002944820a08008dd015e48804608321c500071480140800be10c863c80220800329006750800609a82af00000c8030081e76d00113480a20b0ac0001e080074b003c9c800e080150b0054f88048a56ab8003c,
  0x9aa5d0002e08008e17dbe3c80685d202c003c0803dc90521b4800a02a078003c080006508000a322200100360968bab00000c800e08286870000f880121541a400520804577000e70801a080cea7000f94807c0801645069b4c803208003cb006e20804808001cdc35cb08006358d74012c0800607002a44824c0800443068cfc828e01edb8006c2d3520000a080366b00279c8018080037100480c80a808017f50ad1548002223e3801da8cd784000a0806b05000240802a080055d00812480441dcfe4001e0800223013d18807e021d3c013c0800af3010c5c801208000890492308006025d94004e080020b0072788042029ed4027c1d6a9c01445f49cc002008029f301f16c8016081ad590004c8805a0803c01026784802608044f9004fd8826a0800755164d2c80f6ca9e88016c081b4d90007208020080038b080055100bc21005e1f743c001208011a11d2ec08014080dbeb005ab88012261fec0084,
  0x84bd73000164802207b300000c08001072f78588018c4c3980090051708005c080079d00c260806408015bb07be58800808006a3c229e8805e080295d00150c80c60800fd9236f40801e2e8bdc000e0803af304ae1880d229e534016813846c01203aa654039424861c002012cadc000c08006f713f0e48028023ebc004811058c0006080b82d000e8880680802089033b68802408999b300005080160db48c0006095f3350000188072080114701650c804e4c95780012305ed401a608023d510de4881ae0303cc000c023b4400aa9fafc0004608017e10052748080023474006c335d64007c0805bb1006384801a08e011d000010800a080b7c1008a6c8074080a4c3008f14802e8149f8018e0803e11001e7c8052bb4dd8008c0803749000c8080be08005bf00b9dc82762b2ca801da08001b708005ad00d70500f808185170003dc8046034848005c,
  0x8008e1166da0805c080011b044fc8804608213290000cc8006080003b060db08020274090002e080016f11f5d480d8080994900464480120572a00012080064d3df28480120800c952480588096100ac40104080da0f00194c82bc0801a1702ebb480b006dad400040802af1001b248002080093500b2c08016080e749001f74802008023a700160c8150d82e6c00fa0800059080016f0da34101bc0805aa9001db881260b68bc0072080a175000828801a06d2c400241398d40010025c74001205b8480050080055103cf08800c037460000a0800313abb544800c0800305010e5480201ca06c005403e8c4000c08054fd0002bc806604b718008a080268300079481a408051cb00049c8436086b02900006082300802cb70052008066080136706638c800a08000e33355e0808649fd5c000608082df010f1880280800c89002aa8802025fbb8004c570de0009c4dce38001408003df252f80801e,
  0x80026585f4c88006080bf71007d148034080163d26214c80480c357c0078080059f00359480920800a9f002f30801e51672401b0041fa4016edd86d801f6082f9a50000b4808c09ea5c010251ae1001440802d6500acb8812008001eb1ae6b88034054960006c08000132c0cb880361335cc003c08036af04f194805a083c9350005d0802408024a11015f88030080267b00082881c40800859032000805408000a308000a7092769001e5ce64c0036c93b90000428dd48003808001cd010fe88060ca4ca8006a30834c002a08003fb0109b0800c084748b0000488006090dc3f00003c805a080028d009fd88012045fb4003e3e03780004be4fd000900ba1500024724998003602fe4400540864cdb0001bc80780801aff001e54800c2b815c00a802c34c005c572314042c080477103b6bc80120874089000028800a0834d830003fc800c08101bd0000fc801e,
  0x80330700c0c080c01e6540000c0802363082608805012344800a20822d090003648006034dc80124c65cd0001a08009354db4b4839c0882ff30000ac81e60800b03019b28829405a35000040804243051348801e17a27c00140f8f74003a080135717a930801807c980001e080031da339d480860802eb7022208805a08024190064e480842896b400306fe6b400160f717000480804bb3003d208006028134002c099093100001c803aab0018003c0803ad5002850803208004810099ac8036087c97b0000408004154c38004208002dd00b91c806e4a4cb8005a01fa0c023e0800239038358825419ae00027a085cbcd00024c807208013df1aaac880e40acda000c00808dc50004e080120800bc30024cc80260801a2d0d3ed0801e080f2b100523c8010080013d1319ac80b07801cc002a08012b9065560800a08002a504542c8026080024b046a00800c10eec800c0,
  0xb301800480836f6d000548800a5b58940030080044501dd8480420800251031b6080c8080023927ff5081d8036f6001e0080005908000898c1361000e962d94002408002b302993c803c15bddc03f40803bc302e44c80f8044e6c0028080cf7d001f2c808408008a502154c800c056cdc0054080624101fe5480b41cf8b4001a1eab9800360800e1d00368c80040ee5b400126e9a600020042e6000e209918c001a08018c10057888024081fdb30006e080302389c000ac44a9a8002008005150050a8800603e264017e0800f4d00276080180803dcf001a1082a80804f09000c20824401ce7803060800a1f232cbc800c08011e700821480980801d6300333480460358c8002010644800420f67340022386a9000240800059080044507159900860800de50031ac801e0962985000020805408caa33000068800c17926000520804205050754800843d3fc0076,
  0x3a7f38028e12d91c044e08001996483f080a49c88d801540803fdd001f20801e080031300960c802408030d700180c80b4080026b015c9c801208003cb10e75080500818f9b002410806408025f900f3d880020800f0751973c80360803b1b000418807008000610800137050d49003e0801faf000934801688fe30007e0800295234204803208002a53d4b90800a0800397109014802c057c1c00a00a1dfc000608006490050288108080004f02f0b8800e4599f4000605c7200018080018d080050300f97100160c365400141db6f40052332628003e0800175080023903574d002e08054110010e080200630a0004c26daf802c60800b7b119c74820e24c1e000f60af97401740a3adc012c080520901ca7c8080080e39f00026c801604f9c8000617f3dc000c080a4ef0095c480a40805b87005dbc803c0800a211b049c80241e9efc00124097d800540802ec1062990805208009a300357c8062,
  0x218880001208006d306c5ac802c0802bbd0299bc813c08082070006cc800e4b99100022080d655001efc80a4562f3c0010080d4e1004584801e01d95800180802e2d0061c8806e0a5de4001e0804bb5002140802a0818721001634803c0929e400e208009715b8e70803c0d72f80134533930000408003f557e0e8801208006792aaddc80ae038e980042080bec00c8080505301b8b4802a08a1a0000a0800083089c6480080801b411c285c806c1ec8440394024594029c42203c00f01015340006104d28007e24c34c00460807a2300c0908030080006d08001df0b87710008751660008a067cc4000a08072cb002e9880185b270800bc0800d4f1ba0d080580801d3f002460803c080008b05dee88006087737500002480360299700018080092f01740080500800a611599e080460828c870002dc807a033f200028103cb0003c49def80068,
  0x7fbe8000408000ef0800119032e2100b00acd00003c1f9898002808000b5510798809819880800300800e1d1b983880040800b1536aaa08078080862f000510802426d4c8004808019fd00ab488012083cead0000b4801e0805fb3000bb88018080027700715880260cc91c007001b8c4004e0801a69003780803e18dde4001e7bd118022004a3b80146080e15900065c800a0801c33002268802c16745000340571980246032f1c0344080033b04043c8018082fcb100025c803cc817b400e21aed280048a983780054080ce99001410804e080013308006830121450002083147700007080120803d1b05621c8010cbc4b400a225a508005033ce0800482e75b8001ea63564001206a1f800280800653007878800208283d50004fc8028044dfc001a598520008e02a3b4012e0800ac10016e8825e53ce0402d088dd7c01c6,
  0x8029e304c100803671f50400100f7734001a6a1540002408047bf0022888058152e980072080075100c03c801a08037a30069708018551000003c10000a3193fd88064080185505c4c080b657233c001e025e88003a085d39d0000e4803e0806c2b004d1880c408012c100b9a080080805df101f3f080220a2a74001a049388000401f410000c08117130001c880c634aba4006631a460036c080031d00c0a884bc4d6fd0002609bc04f000014801840021c0022086cd00024028b78003c096030002408001b7080042501ed99002008016d30168b8804208003d100bbb4800a0800e1702eb90804a0801a350567148006053770002a0a04443000014802a08004a302a908806408006cd09bca080084a227000480eb600000a0802f7503e2d4802a080074f738e2880720802d070009e4803808092410090dc81985f22a4028208011c502bdb08450041b700084,
  0x80028767966c802408013bb003334805a0b406ff00000880640ada0000200801459021340803c0381f800d004c3c8006009678e7000018802408002cf11fb2080c0080e5670007e0801a08003011255cc80220260b8004405db60004e0800cb5001264804c08076030018fc808c0801fe10039ac80cc0803b21002884848a0740b802d20229cc003a080084100a9b08084080065b0220c8804e08005a778693c80321d661800180804553009208802e200000397d75480020801445107b18803a1b1aac009801fd44002a150f800054030b08005e0800fa1008fdc801e083c8d50002a0800603e964007e0800d79024f7880260801613000cdc803a0ce568005008002830239d8803a08001e79bd45c802408004cf00dca4803008001f30114fc8020463984006001e8d4001c080d6c300255c84f81d388c0194080f1ed00067481f008001330420cc80e60be1e000160f19ec001a,
  0x1d7e000054386de8002e089d0ab00003c80c89f8a44006c08006ad0893cc80160802dd305cd78805408000c103f3c080300c02a00032080ebb100130c82320542e801580807c070002d885320800133023bec80020800a7b5fac8080400819303000300802c1a9d080010080014b011988805050391800461d39dc00300800d1f001104801e0798c0006c080083301e8e8800c0800925014f10802a0801b051197e4811608039010379f0808e080112d000fe4805a080001d0ec880801a427a84001e420a900028080064701af4080020800ffb013474800c083686b00049480100295a4005a0805cd70002d08002092e80100003480300a733c00c6039520004241780c00be25b5a0044c08004930ba8a882b00806557000378803c080003b16dd30800604026c00600801867002d9c800e080268f0f3cf8808e41d69c007a6064d8002e0803ac001a0844acb0000388012,
  0x1ae610004c0806b11005e98808c0807e55000260801808024190227f080820873c1f00006c80780a4672500000c8042088d2870000a8801a0275d400c60c7ec801e00800751001ee880240a0e3d5000010801002ae7000540addd8007a022394005a080006d028000801601ee940002080003d149710804c3f973800080206d800040a01a00008087bc07000050801221b9bc002214eae80008123f680046080029508005fb01082501380800ef90016ec82e4080276b01f6ac802e5d56e80024080001f1343108030bec1d000cec6dbc4021677eb68013c69363000720467c4000c08099f1001614802c4f51cc00100801777019c5c803808010b100233c805e409b90014a08002ef17976c813e08000ad0232e0805608018ad004834800c0890e4000a08007610081d8803c2d357000203ac850002e080e7c50031d4803e080e6ad0006b8803c,
  0x8022db017a78801e07602c003835318c000a1001e8000208044a500053c801e0587c800040800301040b6080a44138580040045708000608000f1080031306771d00360849933000060801e08001e7086034801a641c3000340fee98009609b9c4002c0801e2b17f59c805408000e501a08481fe0b6fe0016c08018df0028f8806e0407fc047202dca802280804a5d0006a8803e082943b00034480103800003b7ecc4c02608014e706ad9080460800aa9015ce4803608022bd007c08802a0801c271d571c803c26133c00502fcc8c003a0800515017448800837d7c8001808016070734f8800602b5340072555968007e0436fc00340804e3700131481f2340440006e2aadb4004e3fa898001099499800860810d1b0002ec801805764c001e0909b9d0000108034026058005a1df58c018208035dd00cfd08478720d200008,
  0x80112723159080289c6a8000320801115017a5c80760804c3303825080a475d298002aae22dc002e0800f7f02fe6880544cca10002c0801c8100540881da080317f01466c849202bc60007808002ef009670826a6e6dc4000a49d838004e080566b001d048054517914003c0c578400e4080ae9b00756c80080f35ec0048080230b0c718c804608017bf0d7898800c0450c0002408001cd047e0880c00811bfd00052880180802351022f68801a080115f00feec800a0804255001680800802fef00010080a4f3000db0800e154aa40016080123101bbe8804e080013308d60c80060801ec10058e0804e17c1b400de091f680012080011500f2f480384c339c0036775cd80006090aafd00002c803c02145405ec08012c10a092c81ac9a1b6c01f20801387005f50802208004c107c134800808016e50027bc80280892c9f00009c808a08c7ab1000078802c0802f51002f20801c,
  0x26418000e0a697c002a286f5800b42a69a000043c0228003e02b5d40190082387b0001a480de21a08001b008002930073e0848c0803995000d6880660c4f2c00020801fbb01c838802a35d38c004601fc0800601ba2d80044080d177000310803c10000bf032098804808078d30030e88012081ff010010e4807e2e4d3800580e8ed8012835c4f8002a0a85840058080247f00968480c21a5de00006acf624005a2a7de000900803ca7001e808082080032b03ff9c8078080138702805c800c08a60c017c0625f4020e0804c2d0014a0802c08019a90179c880b402e960012c08254cf000088817208000430609fc81e608d5b800320800043080006b197ef500460800c25191bf880960931d40008119ffc0040167dcc0024061fa4001408009890169c480f0072e44000ccdd6ec0058085792f0001bc8002,
  0x80568300238c83be0805fe3000be880741c13c0000408038e10048d880b40800a1fb816d0805608c9bc000604f2680022080469d00033c8024046cbc003e72a4500066148c4c002e08184fd0007f88054698f40000e9d98a40024080944f007ad480300800cb50589c4804cb6217c004a1ebad0004211a5b40010afa88c000e29bc3000880bcb800032994cb4001808acd2100001c809a080128f006708802039981800400808a0b000c18801e0b9d24000208004cf0105b88012080491f00f544807e08061ff00029881ea08009890c48cc874c0a2754001c0800527013524801208001ebb692508060080b46500abf080a80800d550207c0800608001610204b4806e08048310267f8801e17d4cc007015138c001894287c001a0718b8001c986760001a9145540006080028300e1a08072111bcc0018d8b5fc000a,
  0x80539f002668807c37ecf000240801f750095b8805007daf8002e080096b00f9248048080df09004c44808a080127d19ec18805a0810df500102c80bc0805f11001d44803c17ee74000c09b5eb7000014800a54dd2800140a96f0000418fca8009e0b4a0400480800ec305854c804208a0ae90000c880487b3cc8003a3e98ec009e06fc8803b2080569b009b3481643a910c002a0a5bb4d000008804ec08dac001e0800287175660800a36eafc003008019ab02594480360fc780006e0823e09000d04803a080040f05a2d08008080245f037360806408016cf2cf23880a2080068528b234822e0802195003258800e029e7c001e08004eb03ec20800c080127120a02880540800bf5014260801614402400a20800bb700ce70806008022a30009f080a2080374f00f1a480e60831b2b0000a0800c0976d800120823f8d000f148046336af8004a0b8e21f000004805814e0d402d8,
  0x10002a1006d0080122e190c00300dc1a401da08017c902e5c88018090188000a082742700009c800629dd68000604239c0032a10978015441f82000180f9810008a64eec404b01f3fd400f2080b053002858800402f010001a080103d0c799c804c1a54640054a3cd9400720cce2800740809829001910809a081a6e70000cc800287c008000402ecb0001a2c482c003c0a198c00720217c001f010e96000440800dff00f1d880420749e4004c080c4370010a4800c0801625146d6c80320800cbb036d4080100802b4b0950a0801808718ab0001b080620304e4007201ac0800a608028bd015c0c802a0800f67001b788026098c1a50000148004080039704a88c808001c8bc0276267db80268080976f00028882f4377f10005a08016ed06af44804ac410d800340800869563880802a08017b30bd03c8002,
  0x8025cd026234802e274d8800440204a0001c080f5210001688134cd694000660800dc9034b5c809608004fd55ad98803c0802881034850803c08000c1016fa8802208004270829bc801a08016451569e0805e09831ff00000c80300620f4011a080f50b000db082a808013d91374408054080025905b6188006080013308004a90103f50006100001d0800035327801007602694c0128069ecc0184080144d042cb4802a031ea80006080007108001b105a655005058f91c00480c8b9c0034495d8c006808007cf003364800a038b2000200244a0001208005e70066dc8046080049d28f890801e0d82f40086021b78001203e864005e2e6fc8008c024eb0006a01fe3c01f408000f1012214814203f090029c20b4f8027008002f952b8f880069872cc000a1b4d880012029f6400540800d692cbd04804211e788004201c9a400060801bef005028802c,
  0x3b75b40006080249b000928800478c4b0002a5c2fec0032080015d00b8d88084080503f003b30801c08001f30800713008869013e080160f0060b480360800d3d016110803803aa00000a080013d3727d4803c08008cb009354800e06234800b2132fcc01f408023dd01f70c8256080abd7000420801a0b461400220800f310b1138800608001c9007d4c800e0322c0000c08079f3005d98800a21b844000c08011a100870c810208030cb012e588072095f6400c2182a10003c8b1a88000c572d8000280800fbb00af508014080035500e3a88016066dec00383d257400964a98c000d20801147017a04832208004430612d8801408001b144da90803c08001fd02e9288028080033b013c68801808000650627a8800e0821d9100047c801e08002dd064e20803411311801b0058b480246080110b001d1c807e08032630667b08002736ccc0006080f1e70014808010080d8ad0002a0800e,
  0x8226270001688020252f08004e080019108001d3054efd002a01a2780060027f280190d976e800745d07600030084bce500004080ee0801e4f015fcc81e802045c000c086eac002a5a3698001602fe5c01b608b2f001ac02cee800c04b9208000cbb5fe000820801cb70ad724808a08020e7012168810a08089ef00182c804808024170c9784801e08001eb0101a8800c02a970001c0d1538000e08026b3015b24802408019a9156e54800a08001b701bc60800c080b7ef000df8806008010b10048488024232a40006839667000523604d400b40389640162080c115000ea081ca08039e502a6bc82080801ca300231c81f4080017b0458fc81481d8404012262084000586a44f0009808003f1060860801e080033702ab84800c08008599db6948042080037708cbd8801004c818003008017ff1d6a4880380becb8000a080026502f3048050,
  0x934e1900000c819ac31688004c0822b830004b080120b2f74000c08003df0284c4801816b6e40078080042d008574806c080cd970082ec804808022db0224948258080a00100044480f00805147003bac801a080015100fed8801e1e4664005408007090c58f480240612ec000a0800a7f0b5d888138080169f01b3d88030,
]

theorem S0 : RSFrame.seg 52999678000000 52999678997890 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110104100000054550545114455450514515514515514555555514510554515514515555114555505114515154514514515514554515554514514504554555514514554554515515554514515554514545554554514515415554514514514515514555154514514554511515514554554555514515555414514504514554514514554514455514511515514455554514515515515154515514515515514114414515554154555515555555155515555554515555555555555555555555555555515555555555555555555515555555555555555555555455555515555554555555555545554555515555555555555554555555555555555555515555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555554515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999677991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52999678000000 52999679000000 52999678997890 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110104100000054550545114455450514515514515514555555514510554515514515555114555505114515154514514515514554515554514514504554555514514554554515515554514515554514545554554514515415554514514514515514555154514514554511515514554554555514515555414514504514554514514554514455514511515514455554514515515515154515514515515514114414515554154555515555555155515555554515555555555555555555555555555515555555555555555555515555555555555555555555455555515555554555555555545554555515555555555555554555555555555555555515555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555554515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999678 * 1000000 ≤ n → n < 52999679 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999678000000 52999677991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999678 <= b) (hhi : b < 52999679) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999678 52999679 RSData.cov b hb hlo hhi
