-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999697
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:06.824157+00:00
-- url     : https://prove2.me/submissions/6f4ec344-6eab-4755-ae99-84df1cc57b5c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999697. Every even n in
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
  0x8001cf0500b4802a1d3de0001c143ef800540803c53000480801208004631168d4801e0800c89014ca0808a4907dc00300e5554000e092ed0d000010812a0801e8f00f30c8026080061f0046d0804008079d50009908006080545f0026c4809c01be3400423e9ce8002001df080076080010129ed34805a08002b308b7b88002080749b00b2548030082d93700033480540854013000034800402543400a40278a40136080004f0630008632080187d1a7de48096080048111d790802a03391400460800751267870801e080004304af4c800e08003b904ba58804608507bf0000fc809016178400480819d8f0007bc80125b186800200453f800180831ff70006e88006080321700436c804e0800883a4b1c080040800a8b00fa088006b5992c008608016a90025a080b2257de400960800167027330800e143c6c002408492df00008c80221f09f8000608001f700b34c8044080075702f98c962e,
  0x8014cb0139bc85c40c2e5c004a081400b000ee08060080018d060d608054080f5c90002c8803a54d3a4001a2f023000664c67ec000408056ff000a7480303669b4003c0a1d840008110a4400a00815ae70023dc804a11038000300a38a0002803af5000fc0b4798003c0800167a5b160801a080279500134c80120806bff0007e8802a08017400360800251076b6880060810e890049fc8012080075109bcd8825e661c4c00e401ec8c000a0818a3f000a80805a7ce294002abae088001a080422f001054801e10000254cf928814208009890450fc80b60800cb90038c8847a02b354003417aa2c002a0802e5b004788809c0804de1000ff080621e109400180800679138d04804c05a1ec001e037ea8003c0800e27007b908048022920008c080228503cf288022050ebc0024080015b45603c80361ff4700054041748007a,
  0x800ab501043480bc08000533bb1a480520808065000df880b016797800280591d800060800283063b1c809e08010870292f080fa083acf1000084812e08007db00f980812c033128009c0800425003bb08058588fc001b83b40b0001ec83d74001e089d35700008880160b8ac4001408000df0247fc8034089089300009c800808003ad61ef04805864593c000c1136f4006601be88014a0468b40200080259f0010e4803a01f350042008019b50025b0801e58c8e4000e080cd3d0013e880524de794005a080b99300090080240800293a9e318801208965cb0000248002081476500361080520b1ec400da08751970000288016080051500bb74801ec08f7000c845e9c0001e1d5a0c008a081ac35000370805808003a100ad40800201cfac00160805713000ed0800608002bd1aeb6c80560ee43800189d8ea8012c08168c1000790810008094970021f0814a,
  0x96b2d8006a0898533000084806008001bb28721480900800a2117accc815022f6440260081fba1000b24800a08001071ddbd0801208330a700038480182de34c019808005db0cb90480b00801d4113e29c80d20f40580162080778100034c806608004690075388028080fabd000798809c3f7050000c206c58000c080065b003180804a0800b99001ce48034080079f02eb6c8032080048b0dfde080b80f6e70013206c0fc004a0817a7d000b9880123661ac002808007e100d4ac801274d060001401ce58009408008cb01005080f208000c708000e3026a35034c191afc015e01ded80010080059f0142f8803c0800dff037500802a07970400500ea784002a0807e010036c8805e0cc7ec000e103fa000ba01d2dc002846013401d068cbfc00820801cb5010698802647741c003a080026900dc98809609339c001e0801f01012d50801a08009051d58dc801c,
  0xc3bb0c000a081da8f00030081fe79d0640002080013307850080120327ec003608466930003d0800c02ace800420802e5b0008fc80540803b7b0086bc804c0f2454004a08010af004a00806a080004703dd4c80c60806b11002e20828e08055d900249c81b0019e5400620802e57011660803a10a9dc00a808003976bd93c800c08048790023dc809e0812f31000d58801809c6bbb000008802a0800599022834802e080006b047fb8805a01c6ec005c1ba78400640800223008ab480080801229002b8480123800002b9fb28c00c080266f0fda98802a1ea8ec0012080a8c1001090804e02fd04001e16416800545ffad0015cb85448000a06023400b4080d1d50004748002080099b551fd88016020ab400500cba0bd00000480180202e4020a031088000a03a8540050d50afc00b439c5240180080279d00082480280813ee500129c801817673c004a,
  0x80010d011e90807c05e0980056a3c0b400ee0cf4b000fc08003770065b88002029b24001006e70c0078112f5c00200c2894007801b4cc0172080002b080006db96e5101ce080457d04a304802606eca8000c0808351001cf080760379ec019e6effe801500802bcd009ee88062086e93b000094802e9823c8007408000a708e8a0804e073144007202b42000c009908ad00002080d608079f300d25480e6080095f003e788066080033d00709480ee080085301c080802008342e90008c08018020290001c0801b3b0533288006080115900306c80380714a4001c5068d40020210ae402ec08002f90116c4823011a34c002e080028d0357908218a46120006a0801d09069b7c801202c0e8008408085db00f1e0803c028cf800805f733800400332b8003001e168002c34bb50001808009d903cec0801e080187f004b7c8078,
  0xc6840003012c060002008009ad0af5a0800a7c6e9c0018080009510ab7480500801a05001ab4801e08011fb23ab80801008004fd006360807251bd2400060806863013bf0801208027d102ad748048587eec00121907e8001a080085f0f0e5c800608a598000a183c9c00500747d4007c661434000e744c5000b8080009d0c5ca0801a0f10ac007c080020b0800293014f4d001e080008330ef28800641f8740054080336b00045c805c0800e71216a1c80040511ec005c080ab9d00076c80d0080139f001584806608035510619e084e210087403a6080055d011790800e0819b25000214800a2f6a60000e244b44000a0800481005c1080380800fad2d7c4081680801a2100b69080720a2aac00340803f0b0008dc800e08001af4da2f8801808024df001028803c30d8a0002e0800025080026b27363d000c103164002a08000b308000c107fa29002408081bb0038d080180802c41004e608008,
  0x804c6700d4d48004587de4002a080075718e2808032080b791001654802408042cb0009c480c608034a5000568819c0800e710031b080800828acb00007080343d2b88002008001eb02c338801c08004e186b5f080a8a5d620003c0802221000a38801808287b90000a880303794e805fa0800b2d3544a480c610c848001ebc98a4001e0323a0006e080040f004b5c805ab97e3000180801645002ba0800a0805cbd0040148056696f200010080025f010ec080560825b85000d34800c0809a61000994806001a41c009a13b738006208004eb8980b48052bba1600008227090000c0800e9b002678808808000e3080010d06f7090108082a41f00031880140801e01001070801c09427800840869eb7000090806208009350021348396224c8004140806731000fe88016080aabf0001bc8018036fe4001a0890bcb0000388010080010131102880540c7200001802cd90001e08000170c25a4802a,
  0x8103e50034a08040080010714f160803c08002f9008ce8801ec83a24005605c6800070080f4df0001e081380bd1b003da16ec04000408006b90114e48008493fcc00d2080035b04aec080b431ecc8003a08011393600e480d4d1f09c00be02bd4000e43c523800487717080026053204002a0801a1701ab58802207a7b400d264b1e0000e081091b00189480100800e8f008b5c803673dd780086082b37500009480100800043096774801a0800971003c08808a0294ec006c080032b00c6d48036055b80000608010210080d4805e080060d0257e880541a78d001f427e0c804925027b4002a3c16d0001808810070000808040080006508000672fd301007e07d7cc004a2e0af0006419186800360800119615f3c801a081b5510007788016080010f00e31c80020800869004898800c0803ab7000740803040dd20000c0805aa10118a88036,
  0x608160000c8697a8001827d638005408001c984e370814004c7f000be0801597099dd48146031e0804260802c5900de94800408043cf02520c800e0800257062c6880160806a6900030c80120809c1100046880380800be9386a68802e5896d4008408009491a9214803c080044561f464801208015050d9e18800ebeb26c005e0807d770022e0802a0804ea10003fc802608021e91549408040080003b08000650705c100140891a1b0000e88084080337f000610802808006ad013140804a080236300505c805229fce8003e0802719000a0c801e2610d0007e08029d5000a7c8016080007f15bb98822e093e32300000c800ea218d00088080017b00e46082840801bef1dcdc880960807ce50002cc80dc08276bf00020481c40800e3b026e6481c20824173000728806a08136bd00030c801233477000060760a4005408d5c8b00008480020800683076d6881ce025154001608020fb09699080141eb1c80024080015108001e706cac10030,
  0x35a754001e08006fd0159d0802408469e1000038815a02a864003c08003a92482a4800c0804e0b000324803c06774c0026074fe0001c2b9368011a620bec004828f46400741c4f3c000601ca90004c08001a308006a300bce9003e0800c61507704801229dda80084aab150007608000a7ae171c819a088701f000050810e0803c170138bc8052080013d045ed081ca08000830715fc824c1075e4011408001e73cd95480180800eb10a41d4801808489af00011c800c562bbc004c14bd4c001205b36800920b6aa4004056ce5c00060b71c8004203177c004801debc005a2fbad000a2080486d01ec84809c08118fd000a14801e08000290614b8804406ffd0018c3fb1b80054080184901e310805a081343500073480d6080043f05b410804e022164003029cd0c000c080085901674c80360852d27000090806e0866ec003a,
  0x837909000084811a0aee4001622c9d6c000c46053c002004447c003005c0e4001c0299340092609388003a24d044017a0808ad7008700806e08018f50173cc8054b971940072c50678005a0805ad3000274802e01fc68002610ea9c00646d74e402242fb3cc027a080035f6958388044081130008808000f1019c2080d408b62270000288052081509100174c8026080991f0004888016080eb9d00180c80260811ddd002990802a04b454002a1841a8000a0800c8359136c8026080042709edc880c40800011080004735a001019a078dcc001ec630d0000606931c019608178bb0021488018246df8001e45d1c400180805d410033e4800208014b702334880dc0807aed000f0082ca08002f952392cc05035984c01c8080030100517c80d60800cf1006f30808a1124640050082a22d0002a4807006519c0044081e671000c8c8024,
  0x71670000c080016f2bb5888044c023b0001803e02000665f56b40096082ce3f00021880f614599c01ae0808c81000d20834abbcd14001c12366c0080085e44700002c80840604dc003c080044f022e5c803409d7e4500000c80069481200032a2a49c006408205390003b4806e0802441008fa880640800445222a5080140811c770015c880282c57e8001e6a7d6c000e08ba4a3000040810c0802e9d00322880080802ff90092c8811e8c6bd4010e08006f10234c0802408001c97a6d18808008013ff006bc8802e8a8ebc002c0801a93000a4c806496ed0c003e080189d0ed80084c80800e5705e990804e1c0ea400fa080002b05b1a0800c08043bd01fb18806c0800061080026505e2f100244f4088001a08018130040cc805e0c70c801ee08004e10054d4806c0800f4f024acc80181d1fa40004080094d008e14800c0804e40084c33dbc004208004490aa41881da,
  0x85a2c900004080160804e05000474801e615828003608005fb13df648056080fc9b00014080700801ec1000ea0821c2de92803a4080b8270025a0803602c26c0028080049d08005ab005635007872518400b60b4488002a01f45c01de0802b690057a880200800fad00254881c009fa3800840805d1900033080201c2ad0000a08006470a4304800808000d3167cd4802a0a3dc8009a134a24007859046c000e01d398004e08107ab000104803063e2fc00220804255000648806270f60c001603a0c8004208564c10000fc8014080013d2ff2e48052080101f0f39a8807234bd8c009208015670064f080760801021008a9c863c04182c001a08011d103d7988168080040797c3b8804606435c004e03636000141515b800400800c91001b78807a1a8c9400cc033cc4002201e1f8005c2cb4f0001808041b7003280800a080505302334c801e,
  0x8655d500005c80823f08a000489660900104084b9800fa0800dc71ea8fc80bc0825d4004007dacc003e041860026808013af0087f0828844334000a4080006d0329488024080074f2388508208188160006802a05000160801edd0a4ea4800608037a300151880024e3c7c00660804c07003568801c0342f000d40801c4b003928804c080030500b3108048080707900bdc0808a0a4c04005402aaa4006801d0e400960a136b5000008800c08057000d008165950001b081760aafa4001c02e6bc001208013f300c6a880489065280026080042d09fb5481f8080ac8b003e74809c0802f0500244c82160806f7d00380881d40a39d000960803b5900579480120801c8d0d5fa0806a08067cd00b58c805ab2d598003008000650331c8802008000d32797d8804e04097c0028080013300df2c80060800d1f00b94080c008002ef8dcfc0802a08056ad0004448056,
  0x220b000aa08016eb00d2dc802a2c6fd8000a080814300663c807804137c004e08001eb02a73880b60801fd303545c812c07cab402dc08070cf0083d480ae0814b39000b50802a1c8ff4019808008bf0d941481b0080100f0871548034081602500114c802403b1240036080b0cb003c3080080800067080010f21a16100a22e72c400b20808ebd000ac88096081d9c30003fc80662626800048081ec0b00021080d80800115029f408078080004704ab50801e0800067038f048008081fd2700013480660219580016032c6400120800c9d003408804e08002e722277480329e6a58011202e8fc01ac03b43404081381cc00160804a39014e50806c0814c750001088032080163d01ec4c800a6f02a0005008000b508000e90281c1000a176ab4000c6c798c000e5b7c08012433e730002008024d700119080708a89d0009c080465d0029b880bc080036db525e08010080334702cac0800e,
  0x81f1450000cc80060800013080013720bae940360800fef0052a480600e52cc0002164e18036408035ef0315608020080d5130041608070080ae130036c0830205e8ec01aa0927015000028802801d718000822c738000a0801f5100a65c801404876c003608d54930000208010080008b080027701d641003c0800bfb0097f8802a0802c35008e44803050e67400360800481114138806201d4ac0004080011b019ddc80ae041700004ab22ebc0042080873500530880040bc2e000602b72e00006080253100183c809208003718b385080d608488d1000054810a0800761003250814808c32b90000608156084daef00003c8098044a14001cab15e4004a080006b2b779880dc08674590000c08126081b7af00072c845608008410061c8800c0800049042bd0800808009f700232080180817603000650800c08e4e0900003880120bdba40010080083360ea24802008011ab00b144804608004ff02eba8802608015d70575d48016,
  0x3b4f04002408030fb01435c80122614d000668c1c34009a08001f3c2df9083da08002a504b1f480ee0801f910df86082640433c8013e06e00400500801c090ded048036040df000787fb32000063654ec003c7a0f3c00723fd588000a0b181c00060a5468003627bebc0020080346d00c5548036d2b740002a080014b01b1fc80160800ce500dec0800803bc9000367e02ec00760800065627678801208009070e2b6c805a0800fd102d00080de085824900015c80840800e57247e84806c0cbacc005a8f7c9000bc08008a5089288831e0273dc01ec63eee400be08001cf1dbfc881e8065078002a41f9ec00ae08474d9000058802808099fb0006a88044054cb00006035824005208033fd00456080300801241009b40800608012b301b90c806cd16f0400140782d4007041679c00500806b0f0046c48028,
  0xce696800669ca0240024dc348c002a08386a7000370808e0800d856d6b3c8012080005908000950bdab1001808000df080035f02a24100c20807beb00688c801008019490b171480e6029d5006fc0802d1f0166188042042a1c001002025c003c08000ad01bad4806c081ec5500018c80320805aa3000800803c08019330236d88006bc911c002808005a780061c80381a5f64001c080170f1a5944803c0800d8b0082d4805c2ac944006a0800061114180800804f1b0004c1f99680008024d18000a1d2adc00f617401806f0080187f00ad288120d2cf48005008080db0024e8802a08006470067c48018080d5770001fc8042080019103b00080101a18a0004808062650004508060080031d23a5d08020080575f011210803006acd0000a08018b9005cc480320801619029078800a05820c001e021d38002c08000d39d019080a00802e070060308042ad0de400320800985001c888006,
  0x80050b2bb5a0802408003d702e338802a081ea6f00023480660810d21000138803c0808e010078c0800e193a440048036a9c002808481910001a480140801ebb17c6cc80400813e31001fd4800607ef90003c0800f5320f9b8800849a8a800520802c0903cf3c80125682c000964c1d840036080335f000b28800c0800cb30909908012028c5c001a44235800040e7cf0009608030a901731c806c0815bef0000b4800804df74007e080011b039860801005eb0000360800a7b00537c8038036344007c4f2a4400244290b40008080319103fa1c8040d3a214023008008a5003b5c80a8081052f001a54851c06ab8c000a080045d027be8804235aa2c00f60800905225b288036030e7c006c021a140024038ba400185353ec004408002cf3419bc803a080150513bb70800226a3f40034080010d080042700efdd003e080cc19006da8801208001bb01f21480c6,
  0x8001d30a66408042080309102ab0c8046080aa47000690807adc6424001043073400245c9514003208001a35a9770800a01ec3c003c0805e57012504800e0801d09053a88800a028d7c00780fad7c00cc080787900abb4801e0801b7f001650802a08002dd04926c803608130af000750803608085630037d480421c1f40037e08b714500009c804e4db818003e01b2b4002a01ea5800180800a991d36d8808e0845e7d00003c83b6080007f01d420813e2be28c0064080059f019674802ca1fa5c002a080043fa15e108004080011908001390ad62900680801de1007a188024080085f688cd080360804553004e04803a0800fb3001d1080480803fd30161a0803c080047f23cfe8802008030fd005588803a5d46440042374430001408009ad2452a8807c080078b00d47080a80951000158324d7002ee08008c324e5e482ac0d89bc0010080321d00a95c8182056c9800e80801af30c77e88084,
  0x85b63100004080069856fc005808032cb000a2c802c0848023000124803c12137c004208006bb00df10800a02973c003216673801ba080028114175c80480830dc0056783de8000c0835c8300005080360806f2f004814809608009c73d9e588454802710001204cd4c003208009eb006338800408029a70022208038080017f013010800c084d8a90000f88016081ec070004bc8042080006708000c50412090032080345501acd4814218bd0001aa01a54400322f6c9800c0080006b076b38801608005e732b6ec80f80829a970004c4800a01c548003008004a30a3fc880781b35e800320801877014f74803c11a0a4002a173d38004e0a189400540806869010bc4826a587500001801b79000180800463057860807005f640003615edcc001e06aa58005a0d9074004a36743001b0080042d01dab080c0a6241001ec0800683178e68812c,
  0x8001510252e4808008004090054bc8016080085f00318080300810a6f0013e080b4080085dd2d7e880600856663000048803808043930134188030049ca8005295721c0078080086916e17480c608001af0331988002080246b002eb480420800047959480801e0800b6531202c801c10c0a4000201e4880084080013300d600803c2a932800f0080556300159881d20803ebd000804809808030d10048bc81fe028348015c01e9e001300800047080009713a041001208033250009248002191618004c0800ddb00270080240800aab080d78803250b88c00364ad5c800060801a7d038bac8046080029507fb30803008000a70bfa30809619fddc00c0412efc0176081cb23000158844808027b3002268803624a56c000202f5a8004608013d911b41c803c04d1fc00b408016ed18eb7480aa08001e7c2fc68809408002090ed2708020080457f0018b0810c2cf658002401b270000e54ff2c00ba,
  0x2dbc40048abdb24006e0817b990009e8801008005cf004f38803648a4dc001e024a20007e15c2dc002a1f04100008080215b01f7c0804008002a50063c0807e0849fc90001a4801208065ad0004e0800c083597d000438800c081110b000e708012078384005015b6fc003405ea1c00120800abd706f20803e06d19c004c0807b1d000c54828205359802760801e4f001a7c8174115f8c000208399710000d0803c0b41aad0000088004130950001a0802e97000cf4803a080a9eb000498801e08012c1000e7c80ce08003fb064fd0800c0fb51800d6755c1c006e080024b056c5080580a25a000422b6674006e55450000426f305c0042080040f0052a8804e2326dc020aa3aea8003408000e3457ce080568dad3c036c08005fb842bf4802e0803b0301d100804a244874002ea5f2d000780ac26001385d51f00282,
  0x804409006624806049824c011a09b02800ea0d0ac40140021ab4000a08000c50154e0801ac4cbec026a370ad801c808007c905daa8815a0861b4f00003c802a23da8000081116b0000c683188002474c830000a080015d11d804803e04ee800028080050b0068108002080011b080030502d9f50070047f340006080058f0d85408032073c6c003002183c00160a5e1000540800151030be880360216cc004208006170ec868801208011390877d4805a1dcb20009c08008e923ffe88158080326b00675886060579dc001cb0532c001208011a5000ff08096080008303e724800c1d5fbc0038024ae4002a080899b0002f88022080010f03e76c801a0800047080035b09b5f1010e08006d90acc4c800c421bf400a6080201101c410801892fb200006080b40b00b10c80d80806157029ab48006080001f55c1e8804408007c301c5b080180804a8f002c208046,
  0x88571700002c836c06d15c0406080529300c048803608010f300ba8480120847b87000078802c0a2b7f7000010800a0857f1f00024c80800b02f400420851bb90000e88010d5c408001a0231f400160a0788000c08437b1000060803608004c7019e848018081c0fd000774804e08001f7018a38804a0803835018c1c800601d498005e031314002408013c300c42c803608005e7c58878804408002810096d08042025ce400360e776000ac08005ab0054a88038526b8800a80802291006fc880a67ef69c00e40809a0f01053c802a172ce0004e089e8c009c086606b00009c840a080401b055b288138080201b0065488010956d48026a025dc40006080008b9beea8802c080033516bfd08052504204002052ba64002e0346500024082b0630002e8801e0802b6d0008dc80680808c1d0002ec802a08006d328b1a880780800095120d18801205b4fc000626ee980076,
  0xcbfc100054081717700079880061a5044000654819000b4076ba80012080cf0b002acc802408001f3080025701d24500360816f510006f0801401b0c801481270c800320807603004d44803653a9c800ea0c6a6c002204aa90008c086b03900006880e20800e1d26016c803c08006f788adb4803e0800db700e9c0801c08c6f37000018800c080f1210013b08066080060dadd36c8062080052930bf60858c2c779801e2080066588fb04803a438e100014080036d009d588072081e77900089c8022080074501c2c080240808351004c0880080bdcf800285aabd8000839681800043802800054029e98004a08007eb03b53c801208000df16daa08094ae5f58001a0c1bbc00040f4a64000c08022e1007ddc80684336dc001008996a700003c801e0800049032a7880720800b51010164802c080fb0f000224800a451a88001e02d8f40108080bacb0006e48140,
  0x85668000608018eb00e07c802c080160700232c80360800ec3003f28807601a34c0066504db0000c09f9180056080004f052ae48034764844002070edac00221098000038101fb0004208093f70002448034083b7bf00048c80320ece4000280516f0007e5c993400480480e4013a080082301a9908012852874006a0801f4b003b5880200800de5007508800403f2d000626fc6dc004208014a104fb8882ca0800b1b020e3480280b41d40620080651100049c801ebe5c0800180801d5d0016288004080107302b3b0800c081b79f000168803c08000fb374c40800208016a900124c801608014e3000d50801a0800065080010d1d83dd004008015f71d2e84807e061260001408034e10219f8801c080010f034200806801a5700010068bb0001a080a6ab0004dc80280fb094004a0802a5f0046b88016080009d473754800c08b17c000608002090aef48803c,
  0x17d47c00842b5cdc003a080006d080007f5578e100422e686c0062081d77100137880300800a85087e38803602a8bc000614bcc000400805b1f0006c0800608005151a5194801e08005d101b558801208006df02d2ac8042080035502bdd0800821e5c0000608002d7275edc805ac4960001684e1f7000700800083080044501b7b1000c0a9e780066080064d19163480260800115b1086080b40800a9f0b7008865a101b24016e64da68008211304c002c915f44000a085d1bd0000488038080106915c5d88004080060d0f3e408036705edc000c86517c001e0709800036a0f37400ea0597c00062080024101302480160800137080075100d9510026080160900a1cc8064080016f08001cf009ccd0002021488005221eba400180801eef02b20c80060801fb5031c98802408068ff00483080b69f3104018c11b40c000a08000ad01ea388560459bc800222111ac001e,
  0x8001fd167e5c810408002090712b48214112be4014607f46001b4084bda900004881160250f400dcd8d14c001e05122800081d8328004606b544000e08001330c14608018202bb0009a08000490e9634802604385000661f4954002a3c15d000362e049c00b80821b75000a5c8006080183b014f88801e08015bb09527480b48d078c0060035d0c00cc04fdac02540816f130006bc81860a0d187000008838a080574d00049c80160831a770000a88048028ae800442c6720005208000d36c68c4804a0bfb280054080327b0244c08060080002b09680080280800611007a708038d94d400094080ab4d003588803c251ee0003c767358003808005290800829003d79002e07b564001e037b60000808004e100421080060812f9b00019481540ed204039c09be2c04da0422d00024080065502adc880120800151014c7c8014,
  0x8002e3080038f0136c900a40801a93123a70804207aecc00f46956dc01b804070c009a080267b002460804aceb34c00061252c000600804771003f80802402fb4800c608002e300f2b4808801a5d401020818d45000af8818c08000bf035b8080540801e01000c4881023740c402c0080507700b314804208000b5080013d03bab1004e0815d930015bc8004aa064c004e08143690000f08026080060d00a3f4800c08000a308002a501ce450166070320019a0c53ec005442dedc000a08eb26d000030806008002410209d08014022b38002a206d7c00480445f400766616380008217b88000c08009f5001f908058c14be0008408149b7000168809008a37e900004880900800089059b3880500808a4f00b9a8801696ede4017c0801a110011e481c62384880024097e00000e04ff6c000401b894002a080156705e5d8804a302e1c001ed0c808002e,
  0x8004cf47d97080760805c390003cc800ed0a2b801d20801625012c9c8186d56f7800320357c4002a08006a106e50080160800a63001b0c8096080add50002888558163848004a057e0c002805ee3c007408039230009ec80a80855ebb0001e4808ebb29c0000808001910af0708018087e859000080800a01c68c001208098e3000258802c080033b185770800608005572480ec8072023b00005a14e26400820800e7500df38801e08023631025c480da080063d005138804c14cac0029a08000950be9a4801a080049d929d98800a080041900560480ae1a2998000e080049301117c81120d825800bc01eaf00012a683a4007e18643000dc67ab08016e080954b00120c802001c75c001e0f9e000028023c10004408013bb004c1880dcb4ef10006e0801ecb0012d480a212f73000c0200570000653ad7c001c01ec24002a,
  0x845f7f00006c821208c510001e0441ac001008041cb000ad4806865dacc00580817b870003fc80a80801bf700126c803e074f180040080021d0079c880aa0806caf001b7c809c041dd400ee08025f90860a08248c352700058045ba0002a186dbc0030080071f26f3f48032080085900b2488064080038b0a050080960510cc00c28474500024135ad8007c1a6f700012cc0f3c003e241ff000b808009073cf30081229e819c00ae7c1a20001219387c009a08008cb001bd8801233597c002408d24c00aa2cda18015401bd2004bc09733800025ff0cc00120800e276a0400805a2785e4001c0b86ec001a08003fd212f60802e0309e4002c080044502475480282343fc00300812707000114802602e31000cc063148004c66990000200811b630014c08078d6b0b00030,
  0x51e94c007a0cc490000c1ba598001e72802c000a08660fb00019880381c12b8000a08009a91181f4808c0803f7900044c808408cf73900002c80300336bc0046080006108000ef0d36090050080fbb7000c08807c080089f01b720803c080082301333880184e8b68002c08283870000e0806008004eb040ae080d805c4b00088080045d00aaa082ac6d000800080800b7b0037e88042085a9bb00007c8028027c3c001e08034f100046880240801d41006a20815201ff6c021c08003351378e480c09b55d40036a36ec800421cacbc010cbff574004410868c001608979e70000188042758964001eaf90c8000c080015d060630805408009f70240d8804208000c7027eac8002082b3e7000080814a08089ef000404800c04e2d400360800ae70baf38818ace7edc004208002f5006cf080380f50e00082080230b01713c812008006851e9264812801f1fc007c,
  0x813a3f0001c4801008001b1080042702334d000e08008210038d8806608057c500169480ac080514700e334807463ae1c00666a1170001cb0ef08003808007cfcf1808805e1020b4003c0c264c002c26146c00fcc28b2c01a20800251080041b00bfa100740805f11000e088040080669701e738802408003370b18d0800e080c775009b2c805a0801d090009e080d8071e7000a20803145057134820a08039e500ee288078080010101d9d880481861a8001e08001a308004cd00d0cd00900934940028080029301d0ac806006cb64009001effc0060080741b00225c808a08836800600800a6300c1f88072106ee4004408054370024f4808e05bf50001209270c00800808d5f00037c8018080018d08879c801c0800821032e74801208432b90000c0800c08000c71b3d98805c04b3d0001c1f6008002a0d3c14012c0800905762f8480960806ef90007e08096080e101002d8481c203d0b002a6,
  0xcaefa400e401a24c028c0800137047cac803e08052e50294d08034198d3800080800277841b58804e08030ef015e8c80a0069ce4000e0800c83046100802278bd3c00840f1554000e0852bcd00005880460809f3b0001d4803208015f7005e28802204c9a401f404a49400040800373015924801404669400460805c05000840803c0800607007038812c2d7a70007e083fb5f0001ec8068082cccf00090480d20811f0b001a8082320805d19000e1c830808090070006a480ead93a18001808057470095c88016082eead0000b480203965b4000a027dc80008080001f08001610b46690012aeb83c005e2822e8000c08000430800067042d81007262166c006608011d7002c1080fc080098977e2a881fe9d475400200a871c001e53e52000880800049626790802008016db003f10804e081036d005cbc803a0a7700001e080049308005570045e5000cc5385c003208000651421488012,
  0x8062d500552080ce02231c01ae080c97d000168801e0800e8738e71c80144040fc001812d9c40046080108503f828801808070c700a4e8803201f0dc00060800b2302e628803c119350001c7187b8002a025a340182080069d0402e081900801f7500f000801808001f30e66d0802633eccc006a637050001a93337c007e080060700a280808208003fb18324c842c02508c00380808c27000274805a0a2700009c083075b0000c8801e05ed6c00ca0803ffd00df6880300822a8006c0801a5100ad40804a0800b9307a4ac807850897c001e13b70000300d4620005499af18003c01d480001c10774800562acecc009a080268100cd9880d202918400380802e19005a2c802a0803cf100050080a8082c6f9000110800c2eec08001209043d500001c802e07585800503154a800300816a9f0005d880940fc3f00212,
  0x790e8000180800049089d70804602c70c00502bab64004c0800f4d04b2dc805c08019db176f74801609c45090000188030080058f0c127880260801d3f001514802408033a3002c1480a808000fb02f534800c59e9ac007e0800c5f35e0d0808a5509dc004c084225300009c804e18c528004807a1180038095bf63000028800c08036070036d081420800ef9021dec800e080060d0492708126b1ac7c00760aea38008012f15803e2080cb03000fcc8056080434f000ba8806a45515401700804f67005abc8016516408009e0806ee3000554815c08000c108001bb029ded001c082deff000054805449bd5c00140804b3b002cb4803401b57c00321c1000001c0800851006948806c026bb001ac49ee0800ac0774c0000c08026ad007c68801e9a28dc00084cce94007808008dd001f7c800a0828927000258802a080020911d4d4803c080c347005a9c845208010c100ab8880c4,
  0x800e2f0087448066080773500804880580805ca7004488800291756c00a8080253d00061c8040ae29ac00b008003a901b8e4841208021730049208008353830002a037bf40022081af030001c88012583e5400300807b5501997480360821d5b0000a880360855e400b60804633000d7080d20800043080036d056235001608021c7000de080d8080e567000210802028efb000480800a81001e20804e0801a4d03b7f480301ee1d4005e08012d100439880022c6f84003607a7c8000a205aac000ed5638800700800727159be8803208003d7351ddc8060080071f1e6b448016080059903a1b88012080ada10001a4803035c3f4002a187e0000e604c66c026e02af480594080badd003570800208048e50031f4800608007d302402080ba08203db0004348046080021d0254a0800e0385ac00700800d8b001374807a180000dab53f0802e08004a302850c801e74a048007a080481900b7348012,
  0x2a1e2000460802f2909069c802a08002ab00c6c080304135e00002080582d000fdc801c0932f4000e0218980046a22ab4002a02b99800683210f800340872e630000f08036242f4c009e080215b002a988084080321d002a408078095e300096c326e4002808970c004e081b49700136880ec26522003a80584f000721a7454029a080109d003c88801008122710016f8808c6f874000306be1e000280c3810000e08553cd0000f4800a081d30b0002a0805a5fa6b400b60917607000040804c08003c7cbc11880023faeac000a0a99b001ec08006a103f2e880441408f00078080ae0500124080fa0805671004ee480482768940024082c56900065480300800851d99e9c800c0800035259af481620807eb90003a881201672c800120801af301a52c81220800dd51fbe90815404ed680110527708019c1c0d70000e,
  0xd610800ac080004f0800061055021005427ab480020057b48000c2582e0004e08072d700d12480300802629002dbc80241b3e54007e0800841025120801c08087a1000c488024920be000a408263e1000ad88130bf42b800080da228001e020224009a0c1c0800360809f43005cdc80420874d73000048855e08203cf0000e4807208005290c39a8800604df7c0068c72454000c15d4b4001804f3ac002a088f79d000050801808169f1000100808208a25110000e480541013c400241a01fc001a0800bb9006568801e0802a89001acc807c080005303d854802406fcfc000e4d48c0004e080067f38843c804c09549c005a27fc7800323f829c00780c2e6400607280b40040080055d00a8e4800e5bf2f800340805a170011408288040350066e30836c000c08039a7006824800c0561ac003a212cd00008,
  0x1f7ae400c208015d7005f20801803bf3000241af558008e0815e45000b04801e0800259008f70800e22fdd4001c26412c00a802afe400360811a95000300806206e14c00120800cb3004ad880b4080175d003070801e08022850c072480164677a80048120438004407f9d0005a080036d06e584808a361438019c0816f6f0009f0804808002f507182080e6161f440096080156501581881b4082be250003c0800207e61400342665a4002608f19c9000058804201ed1c01aa02d1d0018c0800239034c88802808d4c8003e136de40096080061f0225e081b00800bfb00d04080040813f03000e288002080b85500175c8004080892d00f624801208001cf00cd68805a080012508001b70bc34d005a08011a1000de0802a080155f00134481b60801aab054ea0806008013370080a0803e369b9c00d008347cb0000cc82221191c000360821f3b00060c80a40a507c014a,
  0x800c9503a09c80407549ec0032080760f0085a88034080006b080052905b681002c0247a80010080048b0bb3c88084080733d002100807830b8b000660800679302874801a0800ceb3a7b908016080071f17dccc803808a959d00007c8090d1a2b4004227041005980800df30113a082420c24a400ea0803fdd000f8880280800a57002f28803e080744100065c801035fcdc000c01b4740056194c38008408047dd00e6f080040203e800180806ae701b3a8802c0803d33003800803402b24800060800773271dac809608020330054608014080715f0011a8806408005d100fc3080180c7440002620fc5c002a0812e9f0008e08022637224000c0800175026a0c800e068828001c0802ccb005c10800c0801c4506f1c880380842d4b000118806c01ad50006408629110001988072080010f080035f0302c500422daf2002ca094347700000c83780802a01077b1480e003482c00d00803e2f018384800c,
  0x2f7b00126768cbc009008004c10031f480dc080008301f8b4802a0d91e8062c03b380000a08002cf07c9d4808608007f771776080188bc1900004080d9430004988012117bdc001813e23400180a158c0020080034701c78c805806d3d400480800c6101fdc480320800049080840800404e73800180800f170d8d98800c176f100020080f70f003fd0800c080efad0001888072074b9c00400cfc0c001208000a708000c70a96510054080014b179a18801e0800a6fd6cf5c802608003d10800449004d6100c432c2c80032080022d00a4cc80ca0819c81001860808008006532fcea081442a4438001c1d0e20001223b6d4000e08003f5003e6085ca080044306487c8130104b74002a080006508002f5082a2900480803ca7001b188038028ad8000a080051570fd1c802408032ed01293c809234f468001c0817fcb000120804a0940c1500002c80820fc2b800384bc1d80006,
  0xca2838008208986bf0000248036080004310fcf88084546ff0007a0e2b4c000aa0d02800a2080d8ad000a74804e080292100352880e421840002a808001eb012110802a0812d4001e0800a130e41a0803c081a16b000568801008020ff084e5880ea083ce4b0000cc80d20800a211d9eb081c2a8ed54003e0353f0008822650000a2792bf4006e075520002806d7d000380800137c564a0805a020f8c00107dcdfc01bc0800d870173c4804203d7d000420e54ac005008024f5004c54805e0800ae50014708104081ceb5001be8803608004450305b485680611dc0038080dc93003b8c803603c3d0002a080136701afec802e1807e0003282aa8c002a09c0b8f0000088010080009704c3f88002080170901bd64801c0cb784000c08008dd112b3c802005d53c00160b2ff80006618a8c00a84e8ba4002a0800fa70012488104,
  0x3856c400220800059028cb080146e2ad800cc0aed7004241e78d804520814b190000c48004251f64002606cf70000a1bb19c0048053e8c0032458b180094024ea0001e0802b6d0006cc800e175e88005e8d0a1401040ae3140036080007f64172880703ddd1800300800287328a58803e029164002e160f80000e4ff774007e08108800123a82bc000616aed8003c02a740008a86aee400c0a3d3bc008808897d100003c8248a390ac05581c3f0c000a030bb8003c1697d0001e076e9c0032027530003a08011a5011544801e0800a8b00e100800c2715d80014cfc3400006893d2c00160513d8006c078f30004a3fe3fc004604dc70000c083272f0000488140080a603001b28810808006850028e8802a080101f01e9748036,
  0x800f2501ab70803a0803277021f6c804408000e51d356c80340803ed70146ac802001d6a4001808012bf36991480420801bc5195c88800a081bcf50003548032084e03b0000408046080058f06036c800e09885800ea08000b308002bd080d1d0426025778016c0803e05032d608078080266f04d01080480320a000300803b5900b34080540801a2f043578804411a2b0004e081cf4b00020c800c08067cd0012d480300801df5002654802a07037800402d94f800320819fc9000cf4813004aa0c003801d9b400043816e400a20800a970019c8812c080009d1347f081a658de8401060803f8b00aab881dc08001752d71c0823e08007eb008c4c808c0415340018080025f0e376480160800e9b025ad0806808665db00008080361107bc002421d474002208003730cc888804208001c14497b4804e080006d020c58806208006550f26fc80180800481080059f007475003a0800029077a008078864b70002a86e7940014,
  0xa1837400f00800d3d00215481384fb8ac0008080c0f10042bc801e08000530b48008048080022d080044f01d651003a0a2bb4700000c801a08001a3080028d00a6e900460800d1f127fd4809c08bfb7500003c832a080007f08bdd0809601cf5c00022acf8000a6199194006808023450010b4801008022db00219c80565ea42801303c346801be0946dc01021856d800c00e3a3800c63ba7dc004858c21400040801093002994801e081577b002388800e081260d00343480e408083cb001f54800a0801b55163aa0801208009d9007854803c08020b900578480360803dcf00097880b408010212c5b90808008000b308006bb0306b101c208020e701921c80a222c91800601f3e88008208000e508000e90e8d7d00360864b470000a8800604bef4002a2c6f2800a208370670000fc810e08001852157a8806c080002508001cf2dfd21000cb1bcb8001e635604002a072f7801321bc45c02a008094a5000c3c8002,
  0x28f2bc000a2e1d78003c080112d005af0800c085dbad0001f8804808005930084788044081ca47001340818408008339850f8810e0877440002080050901cfb880160387e4006201c808003c0800347483310808201fd64006e0800af3003670802e080006b04263cc33e0801d75006c088072080692901ed24804e080d6d9000988803c080d7b1001400800a0800161c6e0948066080143b05322080663eefec00500b878c003c080094302d69480b83a1ebc00a40801997000ddc80160801a51011e38801a136ec4021a08007c3008c108068080088321d960809c0527f80040ae5118007452e58000e8464f10002004607000ba080aee500232c81ce0801d7d02f9e081440800e8f345488809408110bd005010801a081e661000c3480700331bc00c608038e100999080f20801a871259bc80180800ce30015c4800407fa4c004808076b700102c80362a4998004e08027a700081c8060,
  0x9e4c0f00001481de0805dc7008a60811408036cd0014e880120a039e100000c830e082798011e09eb740174103a04009808008f5012754802490c73400126a0fe8002a0808df5000a64802208001d300d9208006080259d02d474801e080403f047fb8801844a018001e0804a6b0357fc800e081041b003130801008016f70553b0805a906bac003c080050b2253cc80085e43fc001656cbc8001e08053470015fc8062090384100003880420dbcd40022049e0000380276d0007e158f6c014a0aea00056a0801115094f0c80e46f21dc0144081cfa3000e0c808a080032b011fa88022035b1400260807d3300071880480802717009ed8801066faf800300e06e8000c0804b8500609080cc095ce8000e0800e3b6ae7f480640800a810050948054d16fc400120802add0018d8802a2f66ac000808170650029a480220825505000060807e0c18540014,
  0x800de70033fc8026080a05b000398801208004ff0592c4802e0d7bc8004a020a2c00040800d85174b04809c08001e722d7fc83480801dc51a396482b80801ddb01488c800807552c0006022dc800161af43c0044086f73300002c811e08000bf080010d022399038a080033708003e5010555000c080cbff00230480080819c3d00017c802804842c004a08036e9000428801008001d322f218801202f31c000e080008908003290f0779000c08351190000b0803608bbceb00004c80340800251006cfc800e1339a0003c1b0a280094080467f0207008548060170005e4e4c2c002c082715b00012480121d9228000a0800fe9008e4480081ba9ac001805c624002a08004630379d0804008007d300261080989ab0a0001694feb4001207fcb000140844a8b000398802808006ad3cbdd880842a6810004405b3d80018087536b000038803008008a5003e38800a0805cd7001d1c803802186c01ec,
  0xafae9c0016506b98002401a6a0003808003d700d6d0803a0f2c3400a2080011b086a18801e0801e0104e144803812532c003a07486800388cf5a8022e3fcbb402880b703400280851ccb0001a4800e2de89000046115f80098085e1330000c8802a0805bf300169c800c080c0370001dc809c080107346911480b87f06140006080a243004d588054093e10010a37a1040372080033b0349d88010155f880006081a8630005ac80062095e0005402f2f8004216128c004e0807a110046388006080b413000c3c80360801bc5031fe0801827bd30003c089f28007a13a1ac03460800c9d001c6880325a452c004e0801b7f04e688800a44514c00d2080077305a780800216aaa4000601be30009c061b88004008008590248b8801e0303b400240801357000ef48006058818000e0805cbf00f50c801c,
  0xc0b70003608029e305d5f4806008004a900c6fc80021753000028071fd0006242a5a4003a08016c30383b88072080217d00c57c8024972dec008602d04000640365b8009e0f1aa4002a5c2d78001e02e12400101f227c004a058568000a08004fd04e7bc801e08008c304ae0880440800e3b006d60800a08002bd0139d480120a1f88001a080061100316480a0099a417000024802601ce3802b8080a9070005f885c408016e5010d9080280800083027de0802602f9fc0016068b0800a40800067080007102fa2100045ef7e800420818589000d7480180f31bc000605911800ba42abfc001a08001c121b8d0801e0800eb918b8ac80225e1c100074976d78000c0818b29001730801c0800301080051700ceb90012080111500f1748006464b68002c0803e65002d7080222b0c2c0006080f871002520802008001d362a020803c0889cd5000028814a,
  0x79f500056123e3c002822275c00ae04408800540801f510047d0802c946d48004c34e48000ce282ca402040a9ccc02f80425f40066080ef4d004b60800c080d9f10060a880a84527d8007a082b0210007fc805e0801ac90043c880320807e91000c2c80f4080691700497480d408039bf00121c8022080065303459080540800e5d3318488014056500006a3459e40024080900d0128ac80620800b5d33d2a0802e03e5a400020805aa900c440801c25b7f8004806c9a8006e03012400360800f5b014810803c08002c5039cc881480801931001f3880da080044f31a54c805465a7dc00a83c0a4c00240802185006d0c8022080001d0c47d08042044934003c0800bc31d00dc80500803d2103269c82223c053003ba082618900038c80a608a15a50000908018100001f6e02e0804808000b508002c50db6f100180811cf900072080740948b80052081040b0001ec8012,
  0x8007c900819c80264644e0006a080867d01551c862c026834024a414420000c080121d003d38802462c70000680699d0001e0804c010033bc80300802753007db48016080018508003ad03a489002071dc68001e080b58d009cec808a08087f700059880fa080774b000354802608038ff004858802a3c637c0010180000b1a853c801a07759000120863bb100002c801208097c3003818800a0a09ec000c2f4c24003e08477c700020080040800e59003e888006080103902265c800844af640012086efe3000118800401b8d000300822b6d00009080920802e1f009d0c81260806e2900056080d2c45ba407ce08000b596d8e080160807f790005ac800628ed3800840800c6d06bee0807808006d9587cd0801e17802c002606f968000a4621bc0018c9260400020801aad015f2080060800c4123704480040831d8d0006e480ba0805683000ac8800c080074514f40080081989d00040,
  0x76f74c002408005cf00423c806003852c00f008483170003fc80140800af11425bc80be07e450015e0800ae500597480223451500050798350002803ef40001a0800c77344554805808001195ca21c80180800e7500a5cc800808006c513013c80d672f390009008066310033f08156082a94700012c854018a1c40014a198b4006c0800b230030f4801c3209c4000815c394004008043e70034d48006640a10006808005cb61d30080480800071b65e10801059a6f0015e080503f0045c4800c0476a400060e0b7000160803581000b7c800e08010a5017488803008023d50045f8805a0fc8ec002a08016d3083e40804e55c714001c520404006e0805a3b027650801e0891e6d000064805e07d748008c02240000281a19f0006c32d258003876a2b800ae2df2a40016080ba61003960804e080e5850019a480560a39ac50000088016,
  0x80377503807cc05a074a18005c2563d0003016be30003401f548003c280dd000146f102800de044e64005440cccc002e08006ad0173588030080036d217158807e68c484003e22b5f001a201d19c00180800a63004f8c812c08021590d5294824208000250ecc208066141d0400100487d400540808af100237c800c0801fbb09896481340800335162f04804e08c44bf00005081ba08ab26900002481200801e890042cc80200819dff0002fc805a04a668006a081205b000b9480180426fc005a08003fd0c6630802008008ad0074f0803c08001f701799881080a453c30000088088021ac800386b564800ee084229b0000548236080c6a9000f4080400802b3f000540832008096d10106008024352a98001c080008b01e4808030080003d073e60804e4893fc002c080067f258874801601bc000086080b8b7001f648006145cd800361fbe8400a0,
  0x839904008009a8c2d000014800a0800097039d5080540807d1b003288823a0804e3d0020ac82ea0800ddb070a80801c1b6d38013a77fc140028080b38700671480060906d8900001880140db550008210bb64004a0b508800460a038c0156082ef3d000180804a3ad9e400041e37a40002082856d0001608010080002b08000a33bfc4100bc0801951081a18802a043d3c001c080088308bb54800e0801b05007be08082080031d034d1c810e08001070800167026b81001a58aaa400103562bc000e080015108002dd046bd1000c0801bf7004768803a080049dca06bc814407475400201a03b4011435960c00fa0a686001b28a1dfc00189ea6340078125edc00541e455c003a080005913a10083860800107163e348064080c893008acc8150080010100e7fc800603e280003012ada0003c08003f1007c988002080137b004f1c807e04d8280034080001f08000fb341c414012,
  0x3d844001c080391d00858c801e0815a0d001d408012080202d00297c8066020f70001403d62800340bd0c0003005fca0008c1bfbf800780944d80084080078b290b9080961a0b9c000a08095cf0001b0808608009a90140ec80480800dc701a5048022d5603000a8080049d08c5e08098080810d0019308024080615501a6a8866608006fb1caac48034080023914a12c801802bb6c0042080003d0f0780800c0800313016818801a0800cbb02617c80461000011080007f9f16f9003c0803119003ff080180805d31010200802a0edbc400184a04540006080132d05e4d08096080008b0333fc80260b24d8008e082cd2900006c800e0801a2d023ec0802a08002dd08006070076850028218d9c002a08004eb0be81880660800fe900c48c803808024cd00094c80e40800f25001d3c811a0800c07003a70805208002bd19e15c802411199c000c080004f080095f03591d00260800853335b408022081779d000f54801a01e7d80022,
  0x80015b08001f30b4b8900f8080a7fb0013a880300805f09020468804604707c0036085b9000080801fe1050e0080ca080179b01c77c804208024b50315d880c6080013916b9fc801414c62c04e4080061100353480900820903000714802408000670d292480860b2d7c90000088018097be800c408001bb008dc0801a01a66c001c0801c7304760480200966eeb000014802a2599c00058d098f002fa08011fb004f5c80920800a1305f3d880060c6c30d000004802401c624007608029c3000eb8803c1d8d40000e08032d100127c801c080babf0004ec8014080986f00062c830a0805f47008f108390080007133ccf0800848000029b170ac0160818073002184802c08031a90005548024082112500008c80302c97bc00220800ffb005d90802008002650289d080126d5e7400160222000038080534b01aef0810c0800551023da881ce080006d08000f102385d00c608acb0d000030803e080169705b1bc801202f3900004033858007a,
  0x5a977c0282080d7210009c8803a0ff0b400260533f800040800a3d00f4e080c608017b300d584800808112f9001a5c80a608004a9652f0880242ff0d0004408009a3003808842401d0a001a01b992000420797fc0004081bfe5001344802c28f69400360b3f50009c03d5580016080285d014ab4802a025b7800747b37300010bed910003c041148004e080091d2e2dbc805c96e5f4001c08115630003b48030082a7990000b4801238cf2800060861b790000e48092080023b080035f00db3903c008010af0012e880cc0809c4d0001c0806483e788001808003d72ed29882cc08006110204b080040802c81000a688048080062f0d4c88805a080b213005514804808024a10112a4801408005650234648046033f600092080ba0d0025fc807e08001a300ac00810c026448000ccb439000060801a17204234800cbaa4f400081789dc001608013eb033e10800c,
  0xa192480004069ae0002a080130d001dc4804e0e9010003e10de0c005a080015d8dab8080045fd4c8003808000ad0741f88052080074b01dbbc80260769a8001c08057d10002a08002485e04004608a93000780d0f20006602244c001402f0fc01a208061790005288032019f6400ae7fa76800f6080da29007ea480541515dc009003eefc01ce08014992735a88304029670001a08009f5002444803c08007bb027e9c80060801bd107020880540c385000647fab38006004c8780024080759100d7a080840802ce303853880c6157674000c09f61d500000c804e0803d85000e88802a080006d08000d3035695000608006fb3ec118800e02971c009408002e7005f64803c08006bb099f8480a4080d943007f64802e082d33d000258801808001c108005270093d9000e081a04006a080235105b57880b408080cb000210801e0800097034f8c801808000b301eeac805c,
  0x33ea0000806529000480809aff00b2c08004086a5790001c880621fc09c01360805c7d00112882cc08000e301a4b080a62a642c002c7fa1140042085e4510000688024ae308000649a8be8001408ef3000340822f07000888802008007550237688006b2375c002a08001bb13fd188064297b4000ec07a4e80388d5fe28000c08001c9134940806008000df16260080140800469d713388034088af9b000090806c0caf0800142bbd3001600eb8f0006238bf94000c111d6c00600800943046fe4809a080055d003f6080380802b6f00cf708016081495d002db4803e080b5bb0022b880460827cad00015c8012080009508000fb01b64900300803145001f388054cb2e30002a080010f080013903216d00bcc38e0c00c0101a740114080c80300634c80222b73880044a96c70000c080141b0026788292b76abc032008e514012a533400002c,
  0x808cad001dd0823a081d43d00009c80320801813000fe88024080a65d001a50803408002931a8b78809e0801271002764800a085718d0000a880203de5c800d0084370f0003a880380d7b58005e080f70f00131480360ac50000260800a1f00742c8004080035f0222b480080805f5d0008b48078022b2c005a08003f1004e588042084e1b70000c48018171734001e080351d0134c88024136c40006605eccc0016080191b04a2f882b8080a70f0005e880020800fd900448480660b6426b00000880245471c000464a265c000608036310056e8808c0802b130016908018080110b0358608004080157f0028688026030c8c00360800493015ee0806c0802f51000a18805a06f8b4003c080300d002914802426e564000c0803805000e7480160823ccf000b1080120239c400020b04d8f000008802a15f05c00600253dc02bc09935400260bf71001ba0404ac000e079d800010,
  0x8007ed037ca88048cfe13800480e02280004080013308001bb0939f10024080119b17317880064ecdd4001e02652000020800f7f3cd83480520800f95009ac880124500cc00a80800f0d0042cc80c808004cd0184ac803c08055e700fe9c81120e51b801a0080035b228008834808003550800679009c6901260801a1719973c805e08001911f59c08024080015d072d6880240801549000e10803e080621701117c80fa08215990000c0801e04de5c00480b42ac003c092d8400120b1798001e03e76c001e084678d000420803e02097400040807e7900039c8006080033505e23080680236800054065498001c2c772000300826a9b0000c0806e086e540052080005908001af39864100aa080076d02c68c80c6080298f002020801008016c3041340804e0808dd9002eec8128da2c9c000a082dfe50000c080381e72d000040801543294fd88234083dbcd0000608020080020b281c60803a42699c02ee,
  0x13055c000606c5f000182e2100014808000b3080040f01ce310036069144000608002650961688014162b5000180530e0002e08060730052bc807208047dd004fe08044030da80142164064008c0800f25020a64800408028810c9b64803634e228000608011812f39f4807a081dfc30002f880ca40b45c02d208003f101e59080ee08001cf845bec825a084b9ad00010080180436f0004608035c307acac802a0800049080006b4b37510002080336700188c80a608000ad03b76080860793f40138081cc1b0000c4809c08007bb70aef4800424a254003c080094d0024e480bc0970fc0034080eb610017c4801e59f910007e080003d080051104ea5d002a48d800002a080010d080089f01077d001e08002236d4490803601cdac000e0800295abb3d8806018d9d8004010a17803263ce35c005e07f860026403880800500cc0c800e4b21810000605578c0066,
  0x1b0f0006208a94400187ce6dc00222a1fc800780d321805fc0801ba704169080820801f6702682c803608002870718808054080006d30169880200e5178001c086d60000e0be874002808010f313575c801a08002f512b5c0800609de4c0046080ac1b005268803c099ff000140801471019388803a321474005a0238e00012080a0750025bc80362af150000e3d4bdc013608008cb0094f8811c1c433000284023c000500808b090002e0825008023b101cf8080082338d000461e261c0012080b8cd001a408044c1c888000601cf0400360800959001ac080160a99d4002a08003cb0180c08042081a73b0012cc800c0c42fc015e235b6800e811b39801e808008ef008ea8803a0800fe91443848072084294d00015080a802b7a0002609859c016208007455c7d108138086ca490001a081e408ff88000e,
  0x288e400180821b5d0000cc803208344cb0001d880040224d00002080df690003a4807208001a50299a8801008023ad029ad880440d5fe0003c08032770005a8803067c4d800e803e658002a0800d3d00a8e4802c0802cff0134ec802802af0c00de0800043080084103c781001808598c300003080c80665c0001e09eeb4000608004d50068d880780802327048c88801c02a8d0004808001b772e34080a40ab8f8f00000885a00800359008998822e0b085400300801ec7014b04801e081b761001f408004220d28001e0800cb91985dc800e0f05e0002e0807169000324801ec7a98800bc08090af008fb080700801aab000d5080120805f270011648006480fc0009852229000ee071d240018096eac004408051d30039bc803c199f24001608011c301a95880320a4be4001698c2c8002c030dd000480ca8a0003a080010104d70c805c081d9cb0005148052,
  0x8011452b6f448002081d95d001058804c080002f080003d0ab63100a812ebe0007818ccf000780800b7b01a100801e08000fb7e2cf4807e080dee3001ed880ce0800827003f5c808e0809a61000330803808012af01e9a0805a041a940010031104000e0809725000a30803408016b5002d7880480242b80134080069d002b7080463345b4024e080099b489ba8827a08062a500093c8176080074b50b7388088080899b0002b8803298b95400c41284b4003c0807673003cb4800c026c3400200833c9500004c803608072c7002ed0803408476e100043881200804b3100067880ce099ca4b00001c80540801bd101c2f4800c08001b701354c80281c767c00120305b800600aea9800120810f6100015c80444ded74001201f348008e080063d00756c807a0216b800fc10a20002ce080438b03decc84220b6620005e1a51f4008c080103f0010ac805e06447000200800097080017501a2710022,
  0x28a758004608406a300003c80200801445141d1c802e08080d70025b080145a47a800f008004c7059ac8805ed7658c004e1752f00018080092b040500801208011ab0286448014533dbc021008493730003ac8016080021d00b328805a080191500737480c8086158900002c817408032290946fc84ea41bd58002a080202900f5f480b40802ccf00285c806e080078d0020f0802208001c108003df008845000c036204000206cfd000240801297004e088052080075592861480480ed384001e0800f4302158880200800a572808b8801c084503b0000c080500fa160000c085ea270000e880100804801002418802c4801f0002808007cd002f408012080bcff001fec8008080004720581480460800c310564008098080cbc30001d0813c0582d802a20340cc002e08006531eee38801403dd90005408c1b3700006882dc080abf100017080067312fc006408003a10277a4802a08003e543da48801a02fb9c0004,
  0x32a1e000080d03f00004283d28001208012b301f3748050080120d0fb644822e080241700239880220668c401c203a620009e2f6aac001c08000df02e85480020ad098002a0802ff5003de480600727c4001602cbc8000c0803b53001c50806c0800161a3f36880800c3238008e63c324001817fb4400cc0801b73000b3484280801dc5007664801c0801a7b07d76c80500801d75000b2c802a38724800780251f8011808002b3008e98803e08004a944a2bc81662c8230001208004550132cc8014097edf300001480220800b290024608008080279d0037308042080b4bf004384820e08046c704689080740808c27000c08806601b9140010aa27f4008408091030023dc806e0804043032fc881120800a1f0b921482c64827e8022008008c300b178804a0802bbd005bb480c4296124000c0800107015054802c380b04002407ec3400040800bb756bfd4801a,
  0x809151000260800666098c0010080163d000e4c800c02652c003808005cf00d7e480460801a87044a60800e080157f0860b4804e08002939887a8809601de840076066e10008c0800bdd001328802a07b5d40034080015d00a8b4809c0833fbb0005c4801a07bfb000ea080025108002cf02ea75004802371c00222d1458000802efd8003c080dea1007d60806c080015d080058101b00901f868934800a00e07d8034e0815c0d0000b48072056aa80162063fe40168081ca3b0002f4800c05402400861b4f600036362ee4001008008510c309c801408001d305953c801c0e082c00240801d9f000abc808417e74c003208052430233c0805a209914004e1c00d0000a0dae5c01588b9f7c011408049df00f4648052223da000327ebc24000c39cd4c02882791c402200803f41000ffc801208119cb0046b0801a08023c912c1ac808e,
  0x134e2c0014080007107fbc4809608016751a1ec08012083ef4d0005bc80880801e07081384801e08000d3098cd0806653e7c4006617a378002008000e50800133031349002285e47400e61ee7c80010080085300607880380d4648004608002a5052224815275b6980280358938000e227884006a080491900a5a8802406e010008c0800083080045501f289009c08001eb0091a08040084439b00012080c80820d4700007083823ccc3c00200b5bd40090034a74005e080246b026b508020080040926cb30804c029ec8006e08006fd08e904805e08200830006008068080023b0984d0803463f5880008aed9a800900348580034080acd90092708012080064100390c81f2080010f1b2cb883560a811c002208007c9004db8802005e448001e0807187011d6480120b65621000008802a0c178c0022080138703c30080782ef5f000060802a6501442481080332c4022a,
  0x404cc0078083487100005c8012096e169000010802a08003e503b8cc8018664ebc00660800a9302e5e0806c3e8c7800180800905009b98804e4acfa402e81b70cc03f008028ed00a6e4801208320470000c880160871b250000248008080121d2a6dcc80402f6d240014081002b000b8480424000002d64b7ec0045819b8005a08564b300026480680800257009cec80d6168fd8005a04aa84005a08014b7000ae08002080c1db003574805e080138b04cda0802abf18dc00ea20da6800cc05202000746f6f9800240801979075170800a144f24002021218c00963ac6f0008e083e4d90001ec80ea515940002a08029ab000bf4823401fc2c0050081b9fb00023c80400e6814000608128a500019880920800095080016714cf6d00348f55e4014625e8c0022c0800bcf00130880140961c0002408018070ff2f8808a025c54000c0217dc025c,
  0x1be5fc003403c30c000c080a309000684800608ffb11000018800608d38d100006c80060b982000486f1050002a0423b40018080f8630000fc8056039be0000408008bf121d88802a030f0c023aa52df004b004f65000326996dc00180814ae9000664801c080001f080028148decd002401a154002408004190e6934803008b2ded00006c805c08a76b90000448076028170005c0555f8000608024b5000ba4802a14321800101b436800c28228ec00100803e41002c04804a0801567003860808a080047f01e62c802208003f537b7688032080305907f5c4800608013df099458819e06d2d4041801f5e4008408017f500c804810808015911c6f2c81380801025004ac480200800f0d031d2c801001e2c4003c0872afd00009c805608b04f7000020813c0f0438004e0bea4c00180809de700779480120800125039dc8803608178790007a4807e6c36300086,
  0x817497000190805202cc94001a08002ef0800551005d69001e080018d0d6acc800c8a5a5c00480804451024d7c8082081d305000b7080260802969000ba482320800511451f8081d633571c00160805e2700031880600801d410e2ba8800e02c7bc004201bd28000a040254005007d2e400e408018a706f74c801ec7b0b000660504ec000413d154001a01f97800640800151080045d0119410162036a5c02f40802fed057bac801e086083b000078802c0806571006c808006045a2400160800bdd0ef3e88038287218002a083f07d00008c80580800b57003ec4802a080071f1c63808008074b10007c08003010c60188014148450001e023bac00520808bff0138f08140080009d2ab210821618e06c039cd12bf400ac08009ada69e3c801a01bd00013e08009850697c48018080269f03d7cc809623eaf8007003fc18002413b00000840803bad00f648801a,
  0xb78fc001008006850121ec80540802d6101113c804a4b31d000180818b3f0009408012099124000a14a0780020762ba8005209d26c0006081c9c90011588018dc1e680038080065300296880c008b3549000058807e080d537003284818c0813b8900093481ae146028006e080950900470c80547a117c0018115fb4003008001f701cc3c8120080867d0011fc82fa04a240006408004690223f8803008001eb01e2e8800608002394079f4818e0800a9909587080520800e0900126c80260801cf313bd0080100800167080016f00b52100140861e80040080ca750033d8806e02eeac00240806023013b2c800a080032b08003f5008101005c08acd63000028800a0800ed50080ac80de08006df1373e881a60801645000fbc816c0826a9700096c80de2ee34800360820ad300009c802c1641ec007c08008e122bd7480c610fd1000e008012cd02e61080280876c8b0000c0806c0808fe10004f8801413bd4000a8,
  0x8398c00640800ac1900894801208009a90059b88056085d53f00010c806a0c703800028cf90c000c0800d3d00287c801e0800e35002a70800608007c300ee0c80520800b030c8880800808008f5003890801e13e0ac00120996e3b00001080341a9208001208026b3005fc480d40d2f640030546eb402b229ffd8026201c16400fc37178402de0ece6000720802afb06ad84801e01a380008806b550005408247a9000228807e083a969000174802603a7800010080315d01bba0806008003df439e6080080821aff0000d080a00800dc71ed7708008080252704a9c0803c113c08000a0800d2100576c804a234620001c080363701045880da0863f590000dc803003103c00dc027ec400780800b9900fef4804806e154005c06106400840802d07001ea4822008366dd00078c84080801813006cfc804e0800ab5007e30803e12302c003a08000b345ed00801a,
  0x6babfc000408025bd003f3c80420800175442e6080080e4d3000f0080891100a49080280800481023ca080860800223080038f023e3d001c22761c006c0834dcb0000fc807e080085d00352880600d9f0800d2038bbc00e4081f82500171c84fac31d0801fc080455500eb5080620822b9d0002fc800c69f2e400720809c2b002b90800a08012b900384c800e0803833000740804211c41c004e0802bf90639a080305f12c0004e08049690016b480340dc17c000e047560002408000a7765818809a054b040024b40e4c00320805f570249c8808e080006d02447480260db7900004a1f68800380800493b5ab588058aa67780068080615b0196e8803c08016c30ec3208010080210d016e00800e0809dc3001f1c80be08002a5034ae8804e1794cc03ea08003f53b66e8816e0803c350010148162080340f0167b882580800bb700bd78806c080078b06fdb0804413b158001e06ce84000c,
  0x81159d001824800e08003c738b27080221cefb4000c080a2bb0025bc8020060d54005208482110000908026080a001009064808e030d98000e2cd0040084080556f004b148022080001d07d4c080121bc474004808001390ab60c801a036a88000a022d94000c080ca73007f14807a0800e8724d0e8801808027770014a88028080006b080007f050d79000c15b3a0001e1c7604007a01da50002e1c8084002a0800035080010f05d841000c08cf901000018809212263c00180e61ac0148ccfccc0054a1123400a889cdfc000c080109303405c800803f34c004696c4f800e60d27ac0622080368b005ce880500800fef05d8c8802a01f994003c7bb58400bec5d42000361af01c002a0802581006720802c08103cd001f488054044860000c06e0c8004008041ef006168802608048f700065c808226ddc800063f89340020,
  0x5d50c001255b8e0002a08009eb00332c80400804c570050f4807220392800785e75f8000c08018f50fc12081b008001990122408002c1cd7400400800bb7006d2c849208005c90a5d6883b09548c80048080028708002f90128d9000ab938bc002493563400142e3ed4002293a0e0004a08692b10001c48016080f17500276080260b90ba1000004800aa6b0c0003e08003f500a474805480633c0054052a14005208001c13b2950802604474c002a06149000180800e572c80008010080016109e160801e080df6700012c804409fb2c006a08606070000d88044080064903efc080b20801085000e4c802a08095ad00ae1880387b111801920802f4b006c5c8040053d2407d65c50a8001c036e10002c0800665005a08800a08089cf0005c4805c6ffebc0024080020b9322048034080be27008ba48030080008b01d844804a08003d7503a58801c147a500012,
  0x80011502bfe8805a08d385f000014820a27412000ba2a464c0010080800b01031480540800c7700bbec800c0441240032080127d046208801609f5ac004e0800fa704452080202f8420001c089d9fd000078800e08002090de31c800a085a625000048803208007ed1714c4803a0afda0001a083a7c5000214802e04dbb0005425408800fe141a24004c39a43400ae0f3498004808000e3251ad8803608002e301418481be0804c3300278084fc080068322e9a8800c08c0227000090801a36241c0090045154000a080122302de588012080002b23ab7c8002080221b055a20804c08006c5003948801a0801505032224828e0802fc300fff880040801d0900a590800202e12c001c285a2c002a084351100006080720804c0700d64480aa08007139b834880340d23c00014caef6800520801565000b4c800202edf0004c08000fb01aa188072080246b01b81c801e0801e2f000dc8801a,
  0xba46c0024040f3c00100801cf90010ec809008051f5019c8c807208030fd01d508806e080071f00da8c8016080055d03ada080c68019540008080055700457480a80776e4002255c3b0003233d73c00060dd30000ae080518f000ed480520aef00018e08002f500bb3c82ce8cd13800cc08071fb0026108054080758b0001f883e002f288001c0813195000390801a068a8c0022a8235800660802737031d94800815d954003608042dd000a9080ba581fb400340803df30006cc80440800dcd035d94802a114ab8005808011ab003678801e0786b4004208bc833000018801e3f2d9c000608005bf002ee0800e080050b04affc80060950ad500002880c60221e400060a2b600024080fda9001298800408061ff00381080500801ee3002d1080100800493004a1080f20a262c05ee87c710000c1fd4b8005a18c66400340801025000f9c801a,
  0x8096e5000a8080060801f8502cf1c806e730e2800c41e40b0006c08000b507d778808c1fdda000360800d1f1d6d64806408003a9080046901284d00960801357082d408038023650038e08000ad0800407054355012801bfa40010080029502952c804408001df0442ac8052080099b02a3788032066d64013e39e48801a8081a8f900010880fc08046270012f0801a6cc6a4001c08006f1006354803608002091e6fa88044080179f054f1080940803fdd02fbf8802a080042505ad5c803e086c6d1000098803c080c0b30002e0800c01cdc8009a01e354003ebd0ad80012131254004c08019db04e5dc802408089950081248062057e30019c0801ab10039a882be084669d00018c801a0802359001328851008006531be8788004257d00001404a188004201e7cc006408005d116463480380824613000ba4800c0802665006a9c802e08007bb0c3a38800c080011916c0b08008080023b010780801602a2c40020,
  0xf341c007204441000ba082f51300017c80125123f800400800c7738c448807e3c9bf4005a0810283001cc88006a10db4001a080db8000c080064101c6d08028080009709d860802a080def5000114801249a808002a0ccb0400723af410000cbb87f8001e8be624005c04705c03c6080f5db00626880160801c8d002a6c84be5c78b0004608141af0000fc80687e8fe400dc08080150021e480187cd0c4001e0800af3004ad080120800b4704e2dc80140801db704f22c801e08009a900cd28807c08008ad00d5908006080d04f002db48008034fac00102c0454000610001af03b8f8802a0800313020d8480020749b000300802327037b1080820810c4b00222c80380cb7f97000004801e033980000a087f9cf0000548036080003b0800133448801001ec1985400c60800b110b0ec88036080040fd86b94804211a4680080080037108005f30070190016223c74004e,
  0x552ee800a86eccb800440825105000cd0802207d73c001e0846f330001b08008080177b00f80080be48825c00b608000bf0428a8804608002c50088d4801e0673b0008a1bbd9c00c08414dc04d408001610a6a04806ca8066c0002080ca370002a8804808018eb01c9d88012048ecc005a08000431e9a10801e0800c9500295480161731d800060f01bc001a08036530088d8803a237cb4001a08005c900da80801e08045f70295348024249a84005e084a7df000240801a09af1c700001c84d29e3f88000e080561500097c801208d32850000288022107d84003033777c0014a180fc002e08005cb11b800800c045c18001408007eb0472c08048174050003c08042c5001738800a52e2f400080800f0b0076ac801c0dd574001808007c90492fc80320dca9805160e38e40022438af8007804e288007208007270e832c8008,
  0x356ec0070080561701e63c803c111984001a08009852b4bf0802a6ae8fc001c08002a108002f500b4e500e02764840028080101f014a5480500800f3101dcbc806c08127bb0009ec8048080285d001dfc800a92fcb800440a9e7000b8100000d08000b5dd3d010012080049d1896cc801a08272e3000d78807c5766300014080037700df28800a0a202400120850d770002d080a808014cb00e400800c57e298001808a08830000a880740803fad0005f084180800119080060d01dbe100182428500008106120009608088cf002e54822e0809eb30005088114080004f08d530805e049ca4002a080a3d50005a0800c081e2bd0003d88006082004d00018c80d80801f91000e3480540806f1101416c800e0804ed1002c488052080109100e364800602cf8800200800cbb00204880100cdd2800142cf6b0007c0800043071e388012497d84000c15648c003806e314003408001b76395ac804a2430500064,
  0x8012b903867c80240441cc00b088f4b400040800293080040700d65d00304341fc00420862105000060828408e3e8012a08492610000b48068021d3c007c080074f675e4c8036080079d2eddf08002270acc00180bdb84014208014330771788162080004f06f36c80d80b7e1c01740807d0900b184802604aa10001c08013df001f38803c080085f09c30080200802ba5000640801e94820c003cad767c00160802e25043ce080b6025504004e25d338003a080078b183e7c808a080cd49001bf0804808000e9080047f0120c102580800a75006810805c1e20d8001208000a308001f31a217500903f778c001c07b6fc005001bd1c001e307c0000a82299d0000c08013af13eed8801208046430003d4803a03ba0004520800119080024b01904d028e090b32900004080400800ec300114080063be194000c089026500003c803c29c3f4017c08003713b99e48058080240500087c8020,
  0x2bf28004e08029830bf6e481ec13168c02320a4130001802bc8000063a406400140806791004b4c800466c9540018271ddc0066080510b020da880540800067056ca080c808002cf010550816e080aa1700128c80280dd8a40212768ec0018a16e1ec002a0800c610460c880a208001bb5387048032082db0003c04e7e8001e080014b08003d701256d004e49af20003426bc08002608001e702545481ec0717f4001e3c161800107bad2800980801273002e18805818b3b80054ac4490002408001c10800295049759000c4454d0008c0d36a8015621fe2c034e0a43f002fa080440b00ca6c801e08037f1022100800a0816e7100189c803c080ede5001914800801c7740010080035f06e64c803008124b1000cfc800c035cc400260802fdb0018808028147750000c080060700c7f88068135028000408002c571eec08006,
  0xdccc400d6084e4ff000270827808009ef0066a0814ea38b0400f2053660000cc9b3d8001c0816f9f000c3080020801b4f0700c4801c0887ac001208016970367b08002083225700067c804608019db0094208030080035b1ac10080aa0800329006d7c80363f49c000780f445000521c5dd4004208052c7019a28808c357b900070b311b001e85f37a0003a087f9a50000548018080003b5fe98c835cbcb2c4001608027e307fea88050a90af800183461780100074e98010208008410696fc81e003bd840012080006d08000b363ff61004a058d9c003c28987c004c55017c006e08518630000a0802a03125c00166dff2000080807e2b003710802402bb58002e54f2dc0036119100005c01c4080072081dc6b0008e4842002595401023605e000340a7058003c0800133080024b0459c1001e9d4d9c003e,
  0x80136710771c801c1da3fc00147f591c003a080038f00591080322f38ac01060b3a00010435a7580030080047f043af88070178d2801fa5bb41c0010080044975b2bc801208001fdb01d80800884eb3000160a90da900000c8032080bbb100292080064a8084011208056d5000bd0806e079ccc00480803d3f00104c803004a594007608003df4dabe8800c028fe000123e59a4012606d590008008013c3332db082b8a0fc0001da08019b5021e7480be03795000320801d6900db5c801c08006f14f8abc801e08000951e91c8805a0801c33000d5c80300800ec32176148054071f940030080051b16919480ea1dad68002c080021d1072708054080317f00578880160b4f240012083d57f0000a880201382f8003a30311400383426ec00608b736c000a080011508003d1025141006e1330f400d0080cdd900366c813e0800cbb0e9d188206,
  0x2bf65c019a0804291005a98801008021fb024e88800e06b27c00880801ad502352c801a0832e800b408000bf0da4808066080197900707c8024080089b044af4808e080061700ef1080b408001a533a15880180800e95001188800e01fa6c00280802d0700a524802a2244a8001e0ba234000e080102b12a9a080240800e7504d73886ae884ec400040a2875d00000c8014be1f9c001c08004a308784c80300800d0f014064806c0800cb904c4f4800e0a9340002a3baa5400302cfeb4003008002e70f3b9c80301a41c401ec080efe90005b4801208d35000640800b99004938805c031b50001887baa000940802beb001de8802a09de2fb00000c80300801d35000bc4804e1289280084081c13900132080620802b33022f4c801c08bac2900006c80fe081753d0008788070080079d06b928805408004b100c2a080480800f43018150806c080048b07c54884380800a8bc2a16880140a61e0016e,
  0x8012d107aa78802408631e5000030800e0803347001abc804c0deffc001e08009d9017a008068a1f4d00016080068550d87c80121cbea000183997500048082102900042080eaa1b25400249418d40042080004f080025129bf8100180662700012035484004e01c2f0002a08003f50a5f6c801208029690e3058803c08008ad0311a08002144c5c00ba029c08000408040a900666080440a3d1800fc08001850a0ae080161e9fb40026186fb802b00802c5706457880da400bf40010019fbc001802e32c07460801139003a48801c08004432af900800e080a0750009dc807e080020908002f9010e59000608004c1006bb480043655a40006090e1510000188012080266906b8a4801a080332506d130804213fc0c000a0806b95013368801a080011b0a0154800c2333e4001e08027b301de10805236128400360357c0005a080013308005bf012fb50036083d4990000608042,
  0x1e6ec02e8086a8af000164804c0800a6f00359480380635ec00120839d0d0000f8804202f3d4004e08005c908f068807e081fcaf0001ac809a02f02800300f9d08000c080a9c1007860800608002bd080035b016df500363ef4d8002001faf8004608004fd022b54807e08050ef0005a08396086fab100002480c20803b1b003050810c3a66c8028208003df9834e4803e02eeb8009a05f91c00360812e27000b28802a0d49ac001203684000380804847000c1080280a7100005ca1c9a800046d0a400060080006d08001751cf9810032067b74008404690c00124f42f00078080005308007e1034d01000a0801a51054aec80f218fb480042182b34015008eb16900002c80a0031d4c00fe78710801380ff578001c25aa0000f6032cdc016450d5d401442666d4006a0800cb301c4d080c2080357b069434801e0800175080046300d7b1007c,
  0x919f8003c0816ed7000360825208054910003cc80380800a7f01ed4c802e0800b650043b080440806f11003e18811a08001a5018e4480b2033a500048c3324000300876847000060807e026574002084bd2c008e08000ad02a018802008002d70662f8801808b755f0000b880cc044f8003f00800d8103c460803c080025100a528800a08002ab08007b5005c950008080074b00598c80403bc3f40002278d80010008000a3080023b0d1881000e16deb402ec08038dd0674dc80f0080ac15000e64801a08010930ee768801620826c00180800a1f004e6c80120800139029328803ebffc7400043492b4001a230cc0005866c45000480801021002700808c08634ab000088801c1e6750002608003730079f4803a08368090004508048080049d5a79e080141e5618002a019ed400240800f5b001a4481da0836bef0007e883760828ad500009c8036080041b0097b0800803958000940318d8001a,
  0x4bfc80006642bf0c007801a7ec003c08601c700013480120800c9d8be0e883be085939b00006c805649d3000064080009708002770c5d19001408019c719a99080400800bc300237080ce019ebc003040233401060809b27002da8802c040d5000ea03cebc030a0800755173748805a0807d530043bc806c1b93b4001824105c000c07716c0006056b080008229f18007c080002b080003daf5421007e08004250792cc8006095988001a6f467c0072041cc0001002bf20005003cc8002b2080963d002c9c80ee0801d1b1662c0810808000b50152d08026080015103091c803a0803167011550800c084115b000348800e0800359006e24801e08002bd0d670080640800e8f00595880320800e751aedb4801c080177b040e3c80aa08003a100933880ac080006702caf082485a7f60000a0802875000e34807a02a008008a0800bf5004bd481060800089039378800e0800f67193ea48022,
  0x8020690023e480284e4254003e2cfa3800181291d8003c080382103e0e0804008002bd0103e0802a02b944011a08049ab0031c88048026178001e0575c40086080003b08000c103d24100fc0800bb903fa4883cc02a8b000ac563f580068080377f03b2d880040810049002e80802a198fb400780a4dcc0012081da95000108805608028bb06909480180800b890bb8c4802e4483200054080767300d068804408003d7008cf080ae0bedcc014a08004275a1fc081980a75700082073ecc003c08000833b22b48056020e4800281b3f4800540c66f00002a4616400400803aa900086480ba0801a230098e88074080496900dbb08028359940005494264800e41bf630013e080195109a0ec81620800443015210822e2b96bc000808008ad009614801608073030005b880240e1810004a02b6b40006083e515000490803408000830a7c888014,
  0x80089f0024848008550b04007055a52c00742f686c0130080074f002de4816a080004908004cd0dcb2100581da0f00030b5fef00068080badd00020080580800c1141dab080b00829a0100013080108c69d0003c080366d00301881820811333000adc833c08007790230d480240edd3400120a41d00046076a64002409c0c1500000c80021000d8b0011a880401ebd1800a80d46b800020800061041164807c08020b100d104801e0803a6300063080480800043105900802c4cdeb800040289e00056080191b1622bc81000859251000294814c08003ad12e26480ee0800241029b8081da08010030fab3c804e080dcdf00129083d208129310016bc800e0835c390002908024080d2e3000398801c0d65f000500800449019e70800a66945c001a085f180018521348000625bed4009a0421980038085c857000278803a092eec000808003fb004eac8124081244500159c8164,
  0x807883000288810408029d501c03080c6080501d01606c806408006c583106c809e2cf62000d808061c7010010800a0801fff00170482ae153380026e081807d001adc800c0811e73001e24804a0800dcd0083088028080094f0031c88054080009536ff008008080148d0028f080ee080016f01d214816a0800ed1159dc0805a0808491001aa480b208018d90756a880420809eb300366c81f80e7ef4000e02d1d8004801d1e8001808025d90071188042025964003097f42400281057440030088cad300003c801424cb24003a0804807010c6880ea0802813012a1480ba080f2f90007e081e609388dd00002481761b89980040080a603006af88050827d58001642564c007e08001394ac5e081401640e001900801d35034bc080b6080259d0563448084153afc001008002a5330aa481ac2757640052a19190000e0803847007ce4801e02bd78005408030df00ee1080060802a5f06cc1c801c,
  0xb590800449a4b60000c080020b00a77880640800b11032100801a08126d700019480480804511007db480340ac1f400620804bb3006b30803c080044f004a3880181600280054081c9870001c0800608f0a4f00004c809687356800a89e1f980028024f48003e08051970005e48006ca6a2000fc0580a80012085f1c10000dc802a08013d90bea308012080657100af3c804608000290d2b4082840b32d80262082839f0006e4801807314c00202a59cc0004a9875c001a0800377034238804e0ca951500000480ae08006f70a7a7080fa08079ab00024c83ae08000bf1d0e8081140801237038658801e0419c4002c59ad540010d127340068080e0d5002d9480580883fab00002480380808ff9007e4c800c08001cd02515c8018076ab4002e51081000bc0bdb38002408002cf00df90803a05f5d4003814437400420806c970006e880060fd0340052,
  0x80357d0009e880600858feb000028804802ebb801ec08085b7000310806066751000040802f75002fb8801208018b9005274803c7842240020080a309001f9c85f8544e9c000c091df4007e080013d159258802c08010a3005a1080540801ebb070bc880720801b2300fac480b208008535d00c0802a0800107080017b03912d009e048a300028072ba00036080012508003df034a4d009203fbb0019c6f9678001408001cd00ecf08048080099b001a20802e080122b013704800803acfc0010194634000e0800af1118798806a0a0ecc00181dcd84001ecfd368000e037534004802753c006004c57c0102080025f00762880ca08023330ef1b48026080276b000ec88124080a31f0023a0823a080b345005d8480e008017cb062ccc819608001b70ec40082a608160730001ec805a0802419026a008024662ce8000e08137990017e4800611c870002408007570075f8803016ceb80040,
  0x2baa00050080011b041c008034329ad8005a07a2ec00320800191917080800c08001d3243d7880ca080082301f16482ba08046df01412083b40801d9f081a888046dd610c00860802635003da080b20800f0b01b0cc80bc08002815e5fc480760d1988000207c4fc001208013ed000d3080a6082e3ed00069c801e0b4738008a0811e150001148024081079900417c80020802e9701baa8807201ef5c003c0a985c00060806f2f001360800a0800335005eec802a0e6e68000c5894a00078080041b064e90809c0800ffd00c198808408000653779108092080023b0279a484f2085f3d500009883a80801d87002d28800487885000260800f59003ac480820841dc10000c08012059934000e0800821083380804008071d100a2008018956f70005a08007d3001e24808412603c009c0800cb5029f04801410b814000a02d5a0000288b4c40006043cf0006a080217d0006fc8032,
  0x84bfa30003d48058d5b19c008608042d30553d880823035dc0020081cc0300130480426916d0004e47acec002a08001f301efa081ea5992140288080062f01a30480b40839cb900008480fc080095f0236f4838608003a90102d08024081177d0001a8802239056400022f7d0000184b0dd0007072dad00018080023b0800515006b41001a0800b9300134c802208002950176e880500801e8901238880be0800871001d648026080649f00026080460801b3b0d583480080b147c002208007db246000804201e474006e08221590000a0814a0807b9b017b4c831608003d71a72a080483de21002b40800ffb034408804e0800da3002e94804608005291dfac080020801b410018d4818a1298b8000e01f364000c080955d000284801c681414001208002f9056ec880fc08000355fc52080c6271d34006208000c715d9f0801608001a379f02c808c08b089100008c8036a527a000302d5cc00010,
  0xa14a000120801381004c3480dc065b1400de080222b009948808408003f1004f8081d48f77f804f81ad4f8009e08fad40016080033509168080620800853004ed480900800de5001d0c8010080524300128480020800b2989b5c880120800949012c64801c0878dc001e080030505d420800e08039e503ec54803005ec540018080078bbc2f34802e0aa988002c083918500008081120825def001014802c0922cc000c0800883067ed48036675b8000fa082957f000954835c083f67100011c811208807850000308302080b50f0090d4802e08005ad005a908002081367900024480780815b0b0015f48016102c900008024c20001c0391c800200801f91009cb8800c084e0d3000070802a0840fc700016c805441a16c001808008cbc653748076a40088002a08496810000848062080fdf3000fa0800a0856dc100003c80b408000e9855d2c80540800fb5309f0c804e041160001e080c4d300384c8008,
  0x612f000bcb83a0800360586fc005806dd340038083290900005c80060800ec30060808030080149f00326080240807c8b008428840808028df000ed8806608191ad0002a4808890e454004208004c1007ae882c408006f10bfa60800216d774002e0812323001680805018000134e0160802208011c339585c800e05338000240253d8014807efd8000c5f94300036c762cc000e080d199002728803a0801bd70a1c348008d223e4002208129dd0015c08026080157d00a3fc8136404e08007a40f4ec03fa11a4e0005a08021590012fc803208004cd0800761004ad9001208003d72b6d3c837c08012cd001dc480260801e4903d2e0811408611a1000058807c0809787000300804226166c003808000df035c14800a0816df3000168801833dba8005a28c58400080801bf70f73cc801608504530000d880785e777800b4110b80001406ff08003008049630028b8806c,
  0x30dd0400bc0800a315e58448028080060701746c80362a6ab0005608018d7004e34803408001df00c12c801208000c5b16e58800203b174003a0806b7500f3c0804e08008bf3347c480b4081d56300072c801e08016190ab300801410fd9800640803b2d03105083380811ccf002fe081de01e4ec00bc1dfdec006a084d08900031880e40851eb300003080202d86900060034f3001de51db0c011436b04c000e2b8a1000963475ac003c084f22300004c80220d32a800380800c73006998800c05a82000040429a8000608082f9002b5c8032080d32b000898801c0804c33016ef0806e07018c001e080178d0656688088081716d000dc8816408001cd0913c081a808047e100903080f60800c770014648080080341b00b9e48090080143b1c6cc48016054468001e083c10100026480f6080009d078ff0802a1de974001472b4a4002eb5a7a8003e075c4c0016,
  0x3a9af800de080099b0048ec802408001b11224ac807002d654000c08031610018b480800804fd90010048078081ebed0010f4810c1222d4003809fe74001e4769f80024083468100005080120801fd300156480640836c2f000504801e03028800060806c8f00036c801e0800259038700801e08122d100435c807e0800acf00232882660a5fbc049808001eb08005290105f50028080028725173c8030080008b080064d01e6e5002a4cd448005c098f51b000010803a048e7c00bc080de61000b8c8016080022300c828807201b2f4008ac72c000164060368002a080265303dd248066080374f003e488012084268b0002bc80340800dff144474803008006f1015c0c803628ca40001e09c86d100000c80780800233055344806cdda54c010a0a57f7500000883880804409032e68808c402280000c619028001e5ec264001c080588d030c9c80f01d073c005008a718300004c801c0367a4000c,
  0x874700046094fd9500000c805008066610002b48010265ca4002403d28400208ffc54002a07dd680012082c09b00023c824c0762dc00d608003550071408146631b2c0018c4e37c000a08007c3020790804e091764006c3031440008080d8cd00070480166b36400002080019901738c802e080249b02412080489712b0008c05ccd800cc080041b022660803008002830800511006ec1015a044e5c02f408250390004a48152080154300ba80810608001b18c71a4811ca56ea400420800b15008848801c08144e9000a80801a0c674c01240803805003084801e3ab2b8008608056e70128ec800602a490001e096c44008a39ef2000a6cd4d540018096219700000c801a08014e725f570804008004a9194a30820a01babc030e080052f08810081420803ed703b69480600a233c000e080ad05007ae0801e080e81b00369480600c66ec001e,
  0x9a4e9b000020801e12688400161b2988001806958800780801253015e8880060800dab003f24804e095251900003080848d055800a407a1a0002808000958dd17082e8080152501bc0080320804ded00178c80961681100060c18df0002a080e6f3005294803c5b309c003a284a30010e1f956c00c008004a3245a54807a081fccd00016080d0032dc0031e0800bb7003e04801404c7140018086c343000184801e080038f0996508024080580f0193a8802a01ee7400120800cb3501a308052371f0400a4aaa7cc003034ed34000c0805aef00794c8018080727f0033dc803c32e74400040802ff5002e5c800c023f4c001a08020c3084350801e0852b55000064808208024bb0258f0807a080050b144964846c0eb3440060080953500bf7c8032023aa0003408005db005a488002a87a0c001003878400328bec50000c0800067070d088024,
  0x39828006208019a3208aec8054080010101f78c802a081e4c10001d8805e08015b500441c801408002a502306c80040805d950002c4805c01d84c001e080005308000c522437900bac2ce3c001c1471bc005c2c9c8c00042ca0540126080008b285c00827208045a30005fc80ba080074b01335881020792dc01ce0810dd1002eb880040cd800001808002bda3dc1080140829e3300017880040515a0005607eed400b8080018dc1718482300825cc700018481380800907026914804025f284000c08022e1042c84801e0805ced0018608002392d2c0046089f55300003080240815edd0000a88002234a4c003610d3680076062e74027ea3a4d0010e080618b004b648028083846b000564812e0801c8d157a78801c080057755d61080180800de50b14808012135264000612807000aa04b874000a080064943b978803e08064ab0003ac80040c852c0014080050301caec804e,
  0x4052b8003e684a040010507f540018af1bec00c0080044300b85c803208128d70004788118080251906913880443e05f0004816f9000040080a795007380803606b2bc0024080010d0405e48038257834000a0bd1380344080229f0ab7c0803a0e724c002c0801cf317206c810c0800125080026b010f2d00300801f0d00467480060ce2b000560803b2d00085c801605e278001e67e4d400500800eef0804f4802a08021b5005788804e2af4dc000a0804d0f019cc8805a084063100036c8134290c5c03720800d8500f188800c02bf6000407ce5a000d40816f0f000118801c2fd8400048080430000808186130005208018307b10006c0f011800162f427c002a09f3b6d0000188012226e6c008a080024b030a20802a058284009c01ff8c009008009f50bdabc817408372610005c483da08210050011f8800c080092f026c808094,
  0x800a7fb90ae88028080268f00d3f8801a1357cc000408000b3080024b01cb3d003201c01800960814c1d002cb482104b674c040e08000491ad1a0801c08000fb013b488042088c789000054800e0803637006bd8800c080048b00677080720800d790b0ef4800a0800d211a50c88042080062f002d3c8008080064d00442480040800611003e6480140804eaf001b7c802e2dc408000608021af01170c815e0912c19000010800ab04fcc000808004c700357480160800c410031808026080020938e0c4803a080444b02e2c080189dfbf0004a65540c000a502f68001e04b7d4000603ac200078080080f136530806c1d2d28004e080dd6900137480480800dbd0035f4807a0807655003b08801c0a338000381f15f0001e0802c230255648040036fe400f27c621000a8225ca004a408019a902492880ea04ae2401f2080015d1aa52080106b1000003c8aa0c800380ad6f80010,
  0x800e71097480801008032a700102080fe0804a8f00032c80a808002cf00652c82a6082e3d900009881f624a0a40050081ba2500008c801e080060d006e008058080b7a9009270802408204eb00049880380803bad002f08800c02168000f60800125025d5c8016080014b00d54880020812619002b248034080005908002510aeef500d20901e190000488182d3659400ee6ffd08002a11ca2400500800c41029c8480360f5f18006408007eb01bab0801208019810f6c9c800c0805147023db480ae06c25800540800133069ed08236080092b0019c480040800c830025ec804e08001070c4e00802a080009d13a9c4830030ff0c00b6bdb740004608e07df000024800c080211300b9ac805008013ff00299c80302d4ea40030c0bc3c00540802821008a04807c08013eb0093cc800c5dde3c003e0807589000e188012080036d00c094801c08002d700ea3c80240820f5f0001ec805008016090ec95c80f41dca2401942dd6ac00de,
  0x824715000108803c05c7f0003c0820f930004988038080578901aeb88048080089b002a588094080096b00273081d608026c3006dcc809a7f1a90006214cc7402e86fb6ec00a64ae6b00026096457f00001c80280800ac101fc8c807e080413b04d718801e0d7ed4001a14606800280c2da8015877721800fa085d21500006c80960801ef7006528802c08004a39c10f0809a08ac95b000054803808024170022ac800608003973283c0813c8e91580020825e6800ca0809af70002dc8014080cb3b00014c844208006550083e88018080385f029b38808c060a00002e062b440006080ac610001688084080122b00957080320ccf8c002e3177f00050080042502b850802401cf18000a08058c10003e48012081f12700015080060805e3100033c805a0802c570777f0823cda42d8001c080101f001140800e08009e307ebfc803c43a8f400346686dc004208001fd0800377007bc10020,
  0x19a7fc00740801b41012fd4803006d33c00889849e400240cde2400a2080016112b208806201a02c043626413803a810c51800143d72d000dc1dba88005496e4300066405dbc0002688a000006080045d018cac800616b05800fa03b7fc00126e05b000120800a7b09036c80a80808a7901133480501137c4002a01fb58003002e348001608000b50cd794803e081c415000d608006080043f14ff2480060800e95002a288058084ad1f0000a88050606598007e0801f4b0051bc805407bf74004606c498013808001af080025f043cc902060800e1775e8fc818c08005db003514824a08011ef001620801e08003c700d8b480e6080a64b001088807228eddc00903f040400a20800cfb008d1080d8080254b050960800a90a86c000c0312e4001442372400588624dc000c08b3b07000024800c51c7a40012,
  0x24bd940028590ae4000c080236300cf0c8068ab1b0400180804f81008134800c08f65c00421d288801a80ca7e80056da6d44001c08c18d900002480a4080a759001364806408021fb03ce3480920801e3d00419080169df13400d408001a32544d48048080259d0500fc804208037f7003c28801c08004090042f0801412980800960493ac001630dd10003c08066b5001d88801e08020ff00198c800e7f630000040924123000018800608005d50117b480e608012b935cfe080c608006d9036e5484ec0805a9d00d1cc83ae2c24e0001c0800751006a38801274322c001e08b5d80054080002f080006533de61001a08464bd0002bc8052086bba900004880480ac638000e05e34c00040800469030a148002080004909b0908022094af4000c15507c004e0801ea10792a8800c080013d04e48080440f9ef8001814c908001c080694f00663080ccd6fed8001e,
  0x801b7f00104080160804dfb000f9c802408043af014fac801809b9be700000c803c08002ab0718d4802a0346b000140f91a80018089138001e29189c011e01b48000560812e270000dc80280802e07000a8c8018080091d004df4808a06834002060a652c008a0807621015be08004133038003e08004190163f480820800511007518822e0801e9504388480440800e2702946483ac56654400680800161027fa48022382e4800240cc3000054206b08001a08deb2d00002c80d00835ac7000114802008087a10017cc801808fa1ff00002c800a0800f95028200800c85d74800d4a6a9c0006405bc0800b60839ee700040c80720aa31f700000880360817abf000524815a080004905f658805408008533169208008231d1000340819d590001f88026080059300431c80041a0c7c00365921e8006608003f10325148104080044900c27481800efd4c0226080013900d1288116,
  0x16b96c005c048d4c008a43811800220800647004644801a0800059193520801e080970d004f24800a0800061a84710800208123fb00311c803a080019900b928801e08007ed39c4d4858254d00803fc0804cf301c7a08002080568900c9948096080119b0043f0803409e6d67000018803646e12c00326850180048034d780004100013d138ea080360807beb00f7d48072036d5000143d1f1800660814ad300139480122ab648001c08005270470408026080021d08655480060ddf98007603e604006e06ba2000240807f5b00d528806a0dcc5c00320809a6100cfa0800608002b30541b480580800a311552148002080026b08003e500a0a100180802b310064308006080346900ef24804605be780044080085d491ff0804808001af08001e7030e81033602f7f404920800fef2f9b90800a0ef46c0084080123101659c800e081a8d90010788016080623b001194804e08001c1080041b018b110050080230302d8b08048,
  0x13af34063e035cc8009a25e6fc014006f39400400bbf2c000c0a38540018041124012c0802905041b7480060edcd800080816987002f18803c363e60005a080059f0f877c802a616b88000c080f0f70003808010246660001a080195b00889c801008002870445d4800c40cbb4010e0800a7f012678801a076474001008101ed00035480440c9a0c0060080815f00021480b8264294005004258c084608a02000cc0800a5719dc1880040800035080017f0f1801005008020e7004160800420dc780030c390d8003e08009f5001d4480161e79b000120803b89002fdc801208008dd92a4c880180802a8307fe48804e14460c0030d90fbc004e8cbd40007e0802d89002d2480180800a852b038c80380fd7bc005408003ad00c2cc8022080135d00b5f880240800737002b50801a068a44001c0800407004044802a21b1300006,
  0x67ddc001e19cfc8000e207d34003c08031210386a480646d0cbc00200d3f24005e080013d8331c0810e0e157c0002080001f08004550975e100824c19f4007a0800f7f074fc880240801b9d006be08016080008b080070903609d00660821607000e58802a082f93500008480262317d8008a080c641003d048028090eac007a0800493252410876c1c7358012e085956900005c8010326d9c002c08c379300001c80180736c400640e0514000e080146f0598708078a2a0c0009407ef18000e0856e4001813f92400a0035db4002ca98be4000ad0e1e00038078e3000107d81d0000e08011f500d33c8018087f1e700005c8028102ccc0012080002f12bd3080b41df62800124a16e4004aa83830005808048ef000f00804808086a700141080d4080250100d62880060800ae70220c48028102cb4004808002dd08004c7005cf5012c,
  0x8003e50073d0801e08006d3037dbc80640bfa9c0032130138001c080013d04e5708068134120009608021d7017d34800a08003fb01aee080f60804b3b00990c80361baa88051808002570254c8801808009a9440948823808000ad08000c511956902461199f40026080026531a5608030058e4000de8c4164001c083f1f700006c80783ab2ac003e08035c3009e20801e080083f007c4c800a08001bb01ce3080020800ddb00b1c4805201e0a8004e024e940032086cc950001288042080991f00b9d480100a07c40050b6bb7c00f007cc6c007e045a8801681562d8007207fedc0004080007f747f548024a1568c006c08009050293f4806c254bbc006e0800139010108814421373003ac4d84e8005a5a59f400ba08007c90b0c7080500b5e50001287569c00643a50cc00c80bc2a2300000480041f9b6c004e0800cbb0031b0804e,
  0x36740c021404b0cc00620f132801b60886b5700008c8022abe298001201a094003008003fb124134800e08008bfdda8a880120814a35000c7c80820ea2a0000602949c01a0080e0f300028c806a080003d058200822808042190021f0816a08040a301234c80402b4964001805ac9c00020a9e103000008800a08002a523250c807408001fd104a8c802a0cf0e8000a080018501c98c80b027f9dc01743f50d402520a6e3df000008804e19a92c001e0851e750001008058035d90006c0800a571cd508801891a7d800380838c270000888016107ebc04820800c41001aa880100b5e780014080335b0029e080822184b4001e080006d08001390e0e2100480800e2f05ba108006b8c56c005408009a30045fc80781d070c003e083efc5000290800402233800ae4f07c4006208015bb00d4f8800a08028df0016bc806803ebc400647aa90c0026,
  0x8020b9073f5880480c4e9800460804c2d01c0bc802c080da7b0004b4803608011c3012448800c08006df00b060800658b40c00040800c950131f4800e0931ac5000010800a080007106eb7480b608003353f0c50801808005ad0574c0803c061b580042080280d0073dc803a08003a117ed708642080fd9f00128482ac080463d00a47c8030080116f00aefc8002080107b00337080f62240fc00160496080074080c313001c10801e080017503706c800c094b4c000a080017bc1b588800e08006b900548c803c0cc7411000004804009dc16d00000c80020800373080065b008e31000c08009ef0170d88006020e6400700800851008f34801e1ab17000c80e4d4000040800bb9b285e88072084530b00006c80205515f4000c08010730129ec804e0801b250092e08048080ba290004d08196d7459400200800c61001b94800c081961f00009480c6080891b00cbc080b458509800c6126814016cbaa9a400b622be780102,
  0x8007d301c4f8803a0de20400540806901001674802608004cf0c84b0804808198410007a0800a0826f530000e480a2cd05d80018057ee800240815b15000330800e082bec500007c80166e60b800083cb0a80064080264b000e70801e0c723c003c08046e500248480680966bc00166ca08000cc0800b9b0083e8802a0800ffb007e5480d46bdd7c00240800cb30a777c802408007550ff16c804208137470014c8802805e7b8005a04ba1400b404ecb4002a08011fb1df418803834a0d8002808006bb2d7a88801e0a863ff00000c801808082bd000234816e08008335b395080420809e4700618c802c08a9d6b000034806408010c1001fd480de08004cd005cd0811a1aeaf4054609629df0000308020062ef000467ed764002408038a7007ecc802c028a6c0028080006d05856c802c63f2e4003c080011508001cf0c235500180c87e4f00000480b2080004f08000657dac31005404c8180008,
  0x547b3000320805cbd00404c8012080015b9f83988018080065310b26880dc0801549094ec0802a080316d02e7f480380e4aac000a0679f80086080486d00fdc48012080d757000b9880100366480018080023b00b41880741c3d00002a08005b30064b4805808070a5009f3c80c8083e3f300005c8070051d74007a07691802ec08000bf219e40841408196f70012d8804e080050b01062c80200800a7f0048ec80240871a37000154808401c66c000a08019990383b880207bb648000604ef5c001e081fb000e4028228002a0575bc00340826fb9000174800602d24000c008016090e40c0803030d020004a080ad5d00640c8030080009508a91c805808003df132654800e2adde0005808017a5013fb0800e08007099ad014801c05408400260800fb5007d50801208036cd00506c804208012311f3c588894b43e80003602521c004628dfb80036085d2290000548002,
  0x8000bf080010702886100500801aab0101c080640800b11af2ee8801205850c0026383ac800be0800f4f00adc4803e23cad000160742a400422cf2200018081f579000990802a0801183004eb4802401a2d4007a080a6df000160801c0801b410045d880980811cb9000f8880ac080bdb3000420805a0a12e6d00000c801208001a50259c8801a146d44025276079005621ad0240032030728000a080051500ac44800c167ae400121bf0a800080800419005e288070080abaf000bb88012052764003e265c78004e08001fd0800a3100716d002808051b901ff44815e184900007c30529800020f57f4001e20c078000a0806ffd00096c8018080166f000dbc8042080045d00990080080f9770003055c210009a0a3b05500000c8060080016700fb0481a608044450120b081cc080013d074c58805a025c8c029c27a27c02620800b03140028811a0815a2100150c8012,
  0x8000a7085b20801e0802363091aec802421c89c00c402042404280b87ec00420800119010d0080d61769dc003e0475b800527e55ec0002022c70004e1bc49c00fc082c13500016c80064bd3900076c237e4002a080080f25ca108084303078000c08a51fd000030801a47818c003a02b6c8002c08227ff00011081c20802921003e148214021f540036080c5750002e8801e126ef4006808000e3012a9480a20814ed5002e88805ec1838400c0085c1400b40806d7300030c801208001a30c2400801808005cf0800757003d51001e081cd6f0000cc801e08015f700d158802605341c001608002abd4bfe080b019b88001500fdc6001a4036e0800d80800c5f00219885222996d400120813643001e80800aaa405400080bf2fc005a08047290030e8803a0800239080042701e95500600330e4006008008ef08b8e4800cd55c4c001e,
  0x4adcc80036080079f19c48480220d7538008c080c6dd000dd0806c080059f0800713002b4900480804859000458806a0802b3d029664807208000710cd290805a0425ac003c080254f00e634800808005d100355c805408025e10b37bc800a080042d2bb9a8803c059ee0004408001d304a5e8804608001190cc0cc80420805b67007e78805a09519ed00000c8140080023b01edcc86005e1cd40012080564d000e50800a9788ac0002080003508003350557690064082cab90003308018100001708000c13da46100200804c210118a080162a39fc00ba0800251055f80800655fb84004208001751ff1d080120889ec0024811524020c3c3874005208000ef080017f01df8900020801f3905d22c802a080041b1f47508004065e9800060800d5500126c804e84ad40002008008e100ff8080b4080153d0c99b880760801085006bc481d404662c0134029e84000a0811a2500019880a20814ef70001a480842b7cc4005c080067f0025f48012,
  0x1412700068087994900004080a6a439f400440c5f13d000004801e0926b77000010805a08acd590000ac801025c4040030080540d0298bc803205c7580070113ec80056080554f004114803c08954cb000104819801d62c04601c9e6c0084080097100bacc8048366c840062080e095000578801c0803a2702ead080383678e0001201aa440060080320900064c804018864c00320818be30003c880ca0800b11335b14803008004c18c71bc80800803979002b8481300805d05013a04810e13ddd80026117334000608054eb02afb08034084ba090000788050080c99d000f28800c08327dd000290802ea7825400b4029b8c0002080010d00f1b8801c08008514858b0803808001df069e0081b40800125080018d0336a941383ab4680074080082300b3c08208125a300056080db670002148012b40260004c02c3b8002c02131000a6231d14012203eae00114,
  0x80269f0c439c8034080645d00bd0c8014292abc000a0802a8b005ec8803e0803e8701e1c48382080163d00415880500b16c800423f43e40066291c880096080c775000ba483000e87a400781739fc002203dd5800480808747000228801e0807cf7000444802c0bfcec000a080026b158fa080f00b0880003622eedc001a08012cd16e320803408036e30214f88018bc9538001808004251f72f8801408001cf08006df00dc310016080003b080014b0457a500a20800133080017f0100810012028a640054beec240030080294700534c80020865f2f0001308022081294300042c8006080071f079b00804450ca28002e0806cfd0041ac800c0800d1f00477c802aabcc30002408000a308001c9298429007e02661c00e63db4a003fa06c5f400060803cb5064ce08050080127100380080e2489e4c0008080a43b00d0b480460800fb5115ce0803008011f50030c0804a39268400ee8ee8700120,
  0x80018500da1c80500f0044000620e99000420817d23000104801208017e90050a88178a7fce800961739f400060800d4f4001a0801208015cd00435c808c033b24027c01a494007c0800edb6204b4800608038d50016988026022cdc001209559ad0000288348030d18013002ef38004a083a0790003148004080753b006384801e91fe30001e08013f90dbc8480260e3c38000a080087100585c80c8080046908005030067fd00123259a000480c7f1000280807fed00834080360808759007f7480ba080072703fa20809618ed54008c99a4bc00fc13dfb4006008233ff00013c806408007f701662c800c8263ec004e07d358017c0805a6702ecd080e836e8e003f09a3d40006008008414e9900803205fbb4004e080fb75000e00803c080078d0afad8800a08011c3002afc80420800a99056070805408005c9003ca88050346a18001c080009508008f90199b10032,
  0x800a67025bd4805208001a3020868803c080010f01b180836208038e3000f5c803408001cd060dec8008080f18d0001c4800c025fe400ae080020b0ad69080060800c310fadd48078bc6894003a080014b11e6e0801402c248003608002f5038bc480160997e000380801273041410801e0b3074003c082a48500097480d0080657100135c802c08020fb000db48016080016701cb78803c10602000d208001bb03542481340345ec01960dd9b8006e53a2e400c40802665028434800608002690fb9288014029810002208000ad037d4c8080138464001e0800fa1010330800a47e2b40060081a4fd0008dc800e0c1a60049c08162c500013880260800a7b012034800406b58c000608081530004388002aed5a4003a09de90001208020e701632c8024080116300db6c80740800529529cac801808334430004cc804008d54c00420802543000eb880ba0801db700288c80e608141550006b88076,
  0x8013370050d080420b112c0006080002b0800095aa74e1001e08029e3001cd4800c0703bc005008043f100556c80127c3738001c03a710002a08005090092f4804408019330d8a4c82f4080a6e700034c81301fa01c00025f98a8003a87c4bc001a08001337d9000802e08000bf0192e4805008024f5016cc48052186de00030965a00005008142270004608028080715f00ba90801e08055e7003ffc8012039450012e03014c010208006d312821081e60800283005ca4805a0b06b0014a080509f000efc801008135a90008ac8012d11408003e150f7c003a0800b1bc6d9f8801408000b30c27a0801608000530591b4801ead5638005001b2d80084945fb000160801b7f03ccfc82ac01c77c009c0fca1402220532500054436b180014338200000a08004d501193480260800edb003be0801c080007f21eb98802043f80800a60801807002bbc8020,
  0x800b7b0043208008080021d0ca3f0836413720800b6080afa30001f4809026a97400283d392c0006247f20049402f6d8009c2a9940000a081e9bb0001ec80200803e63005f3c800c08001754c5074804208adf0000a4f34dc002a0800bb9015c4880260320fc000408069e301374c80260241a8008a470f24004608011a50026b881da08184df0003e480020816f2d000310801e08f082900004c80100345e4006c05e464024ed6016000160800e9b00369c80264059c80060080059f00f238805e080285b0051b4801808068b10019d4801208010791399088050928bc800e8080167505f2c8804e26730c00683a045400cc02871400e208000b526b02080568bcf040322027570006e08003a912eb1c8016080064902b338801403ce800040080003b08000431dbe01002c08000590b936881865a08a402f87ce1a40062080114701d858801c,
  0x415cf8001e0411cc00140800959006af480529719d000420800f950147cc804209a458003008000bf0300d8801a0800fa700889c803c19dabc00240800ad90022948004080c1db002c7c8086080096b0a5200805a5ce9f400c4069aa4004a40a5d0013e09b5fb3000014812a0800e2f27daa081da0801093001a64805608013bb021e0083a8b7131000783443c0001e082f0ff00016c80d80808e1f0004c4802803474c00368d7ff80024080649f000ff0804808002d701f8c0801e0804bd903f1a4802a7806f0004409e58bd00000883a2082aa2700077c800c0c9f55b000004804e9c78500088080006d30216080060803e1101542c801a080b807000e60803a0800119080017b01545d00060804423000360804e0808fb900324c80d80800d4f00b6dc800c917ea400a80828ac50000cc803608085fd000540800608089fb011b8c807aa157c0003c199cb8001628d70c000c09f1d8300000c8012,
  0x8008410053348072b7e7c000564d5ea40076080017f00c138802a0802ce301613481d6080137b0120e880cc43c27000ea08010fd01018c804c08000a70719dc801a08003010cf6708028084a6bf0001e0808a60c42c0024082262500104480180223a4004208af48f00003082cc050578002a4ba30400640800727003e048030303c84004408ff9a700002c80ea0a51a002940d6b98003c6b200001b0107ea000600804bf7002120803408012c1008058800608060e90155dc8032084364f0000e8807008000a7019ed8802a04a28c00d40289cc001c09c3fc003817c5f4002e7fe3480062032f54003a1b477000d208008cb00846c806c2d6ccc001e49ba080048080036d0057a8805a080006b08001250d1fc50012065550001a081e9cb0013cc809a0800989809628801e08008e1003114812e0812b3500041081060800f25091a7c826c0812475000194803a,
  0x80043f12b53880d22c2f2c003208001a5012ac0812608011c5001e5c81260b32e800185d8378004c8d0f60007408c5f8100005880420aa884004808001cf0800259026c45000c1020dc009a0800683c2173880f62a50c400b4080f9cd003fb480a40800fa30f4d0c80d60802c0f04b9f0845ca8fb58001808012af004db88030073c08002c0801237011a1080220283bc004a07c198000c08e41f900004080ba08e3b4009a080580f0003a8802608009a300af24805a0854de5000298801e0c38c89000004803c08004810db944802a0804a57015fd0806c080a129001868815408000fb08005ab01e751010408505f10002c880d01ff248008c80dd10001e080032b1f7ffc802802cb14009002460c0008ac0f6400dc0492e400da0801655005348813005fef8001222f914004408000c10135c4814a080473502d84880ae0feffc003608081a7007c40800c081854d0002a88082,
  0xd96c8014c080008b256fc080160800e2f0368f4800608000ef08003df0220c90020688af8000a08beee900003c802a0319e0004808000712fff708012055494027ec12550000a08006ad010af4808c08002a1121c54819c08023bf002c1c82be04b3900054044898003e08011a70026fc8012073b9800900802c9f002098803a0810a7b003534800e0805a95000298801835cd08005a081400900011c800c035f5c00165598f0004e08001614457dc80020900a0b00001080b20800083055e9c817c0800f4d00bd4c800a080002f08003590eb6e1003c080024b73c4b88008377018005209072c012008002ef006abc805c0e450c00ae0802dc50031a081480803f8b0012908074081131d0008f880360802f2900e06c8078883ebc00160800b57002ca081a0d83920020a1569c4011e080c1450003308018b2f4a0009e080b66f00323c80160801a2d00d3f8801e08016c00c6080d9730011d080b4,
  0x800af119d834808e02283000b40801d7b0124088002088acdd00009480a608033b9001ae8806e080065b1d5cb4803c13733c01e4594b04002a2d97c80242d952cc001c080e8750004ec808408003550211d4800602dd6801084209d800e4100000d4bfb4081ee08125090003dc8078081e5b100172480300dd47c0006421c48005a191654000c080901700c10c806c1775ec0088080564b0007ec809608019b100253880a408005fb1a0920802e0800a5700777c8056b1e6f80208082a011000438822a080109d0138ec803a01fc800012d2830400549058a4006e08000971d50e88040148ab80038801b68008a0800a9700cf34818c077e1c0150080006b289f7c81b64b71b0000a4e6714001a081dc8d0001e880040bd660001e08003b90fa2548038086a8310000bc80a01a11a400028353100064080035500ade8806c0803ab70033f0803c,
  0xdde1800100802bf3001f988032068be4002208016f9038ac0800208030d700997c8096a024d0005e1d2b3c006608003cb051018819204bf5400c00fe994000e082cb800181fa3f800240a0382d0000108018080076d345ca080060800757007f7c8006133b38001879ff280034080774b002670800e08001a3160004800a19ddc000b0080ffa70004608072086cd400240811ba50005b480300800b3f03349c81e63619a8027c080b687000190805a080062b0063748040123294000e08015cd0a13c0801e0824d8700113c808208006bba8900080aa088118b0000348016080079f090d80807808031c3000690801853d5a0003c0788b8002c080450502f6908016080113901a52c8086528128040c08001eb063240802632380c001e0802c410034d8807c01b3c000260f701c0004506844001808294110000e480840403bc002c02fe1c0018,
  0x26033c006c0801727076b74804e0803eff009f9880160304bc002608007370081d080160800329008e44800e317668000a08001fd31418480060828480020509be8004c0806a7b004f50801a4a0cfc0060151684004608002bd0428108350034ff00024080038f0084c8802e021a5c00847b61bc02f0080ebab00011c824a0801693002a30801808003adb61960805a0806a6700027c803c33c864001e08004bd0350b8801a06d48400040800d4f0ec4fc8044077c4400280801a2f000a4480020767200082080849100440480c20800251036278802208007c900c1a4807403065c001e8ea9b0001ed9bab40054080411101333c802808e674002015a5ac007c0801837022ecc802a14a2d0004a18953c0064080d2790001ec816208769190001b083480800223007a4080480800dcd00cf30808c848ac8003c1725a0000a080013708001cf12348d0002,
  0x801fff04332880280800a61060d38800e04dfec00120887a800b4080028d08004810093e1000c052a78004e0d74340012080352d000a78803a531654003208031a9059410811e080026b0c64d4815208000df064450818651921400640834c73000054801e0800c9d10aa00805618b5fc0078080af270069ec8040080008901ddfc803208135c5000380800a068784006c080396b00137480500300ac003ada5680003e0801069000f1481840805da300fe64815608001fda80390804a084abc9000184804609507000565c678c0028082a4a30000b4800c0800751004f14801a082c6fb00008880280eae8803c007243802f4b72d300024023a78004e94dcf4000c0801f6700201c800e08080db0002188018100002f743408805a080416b000d64802401c16c0018dcaecc00240b13f4003a08005e751a8008026b4a74400460832bfd00007880aa07ae7c000c,
  0x292b0007808000fb0d080080ce08045a300035c81fc080179500d17c8032080b005006268804c06dd1000960ad6dc00240256d40036082fa31000330806e4262fc004c01a3c40008080067902c0bc802e080008908000b31ec6f102ac0aff0802b2bdc8dc0470086b1170000a4800a0802ba503720080682e1a50003672c40c001cbdc1bc001408000951371948022080018508001b706a321001a080c57500094c8052080567101522880560818fc0006340a90002e081248b000384807a0800101031f40805801b21001ce081d395000abc8012080020b080022308caf10002a42ba4004e041e10001601c26c004416592c000a039738001e08000c1d5e3dc802004fe2c000c08b25c00100723e40014c32d8c0004291e9402580800d1f0791ac82763ca1580032030904004e080949f002e2880580341e800020372ac004e,
  0x29133c00083586cc003c03268400062afb5000180800527006440800c9a37d80022021eac009c0800b150c1df48002082c94700005880a208017b300c8448012080e1830013c0806a0805cc30005ac80ae3a10d001a00800061080fb0809c08b2a47000088802e821acc00148612440004087577b00006c8024080002b197544810e0800647006c48803c0801dc50301b08002080305903deac80de08012b3003e50801804964000c40806d7b00fdf88026080d8230021bc805a106c58004e080319901adec809080aefc03600815fd300010c80a2080e3ff0006b8800a100005361614c800208000b508001cd155f2100700802a97001980801e0807d030027848062087d3a1000080807805fed00006049114004c080023300672c80180b0cf40054084126f000084803c07acac003c0800c5f00338480120e01000026225e74002e557e080008172148008e3f396c001e,
  0x3984e4000c080030102c8d480bc08051d3001934802a0806b0f00231880a00805aef000b58801a0803feb000c94800c08b7a9f00004480a2063d28000402d360003e08006490aae24800409558c0078086669b0000548074080146b0634fc800a080015b050cd080124ccecc00780802e5b000b64813a080060d00df1881200806ff7001748838401f5e0006c10968800548590a0001008006fb03d0808006022bfc004e1be20800020826833001024801e01fc88001c1a7120009208ec9cf000034800a0856e1b0001c8807e08005cb00267c806c03c9b4000c05b32c003c01e63c002608008270a6eb8800c1b302000300807295007100802864c9b0001a0801bf71b4f24807208008bd002758808808000df340b788036080368b05220c810208055a9004d5883540d72b0049e02b0ec002408004eb01dd6c80260801ff30241a080180a40c73000010806008006fd009e908016,
  0x22846c00340663cc00124fff50008a0800e1705535c806e243880021a03fa44011402133c001208028f700f9008014105e48001233424400b80c1d64002408000a737251cc0260803e0501c5d0800a08236d5000114804a60bf780030080263f024c988004293fa00050081d06b000d008072080bcb90001dc814e3e9280030202ad1c005808068c50091148002513cf80046080058f0344ac8038077c84002208008ef051df8834a37055c00901c7b1c0066078e3800360801163049cac80060839500048080c17b0040008010080002b08001370b98e100063e894400322874100022081991900014480b4080046302c7fc806008028ed0980348042dd658000140805ddd016198805aa732e4008421e8e400ee080050b043bc0838c037a18002270a5d40024080077903a434805a0801849071f5880420800b5d09839480e4,
  0x2646c0050064b2c0136146040003008003710055e08014080a931006c388096628f4c00b408203b30013fc8024ba907c00182e79b4000a0247c8005614c0cc002e0800c415c625081b627060c05040800851206274801a093a4800220369b40008080b8930019b4803a238620003860d270002e53f6c4000ea73e780094744630000c0800065096a0880060801ff3015e64802608001af076820806601a734000c08005a702581c803a0802a1300b2988008080328d00b8e8829809d3f80002080727700c0c4813c080015114dc3c802a080025f010098802019aff800060801d7100b93c801e040150007244dd6400e21502e8015e0b7d0404ecd5f1c4000c080249b0113848028080050300483c800c0802c09003744802422c64400022fd5480030096a5c3000028800408032e9002ac080120802b3305fa248050,
  0x80037106d5b0803408016d91bde18801e080cfd1000aec800208005170b1cf8807208016d307d5f4802a291df0003c1e23c800b235b4dc007808161a50000fc80ec103624053808054490022ec805c080051b78227c80821da840001a01a1ec0064ae1e6c0050074c4400700ab93c0002083a5e90001c08058081192f0022b0800eb81f5c00303ac2ec01020392b0001608b32c00b60800a6f002ca88046b6af0c003c24b334003006279c0078080c6550080f480de022f98000e1dc884001e0800337097910804c08017cb00e41880120802cad00f5f480020800067080037704d09100a8080e363001d00806408000c50150a8801e0ab48ab00000c806208043e70003e8878a07cca4001408004490d23ac802a08013d900fad8802808002c5010668800605ae64000608046df02acc080080486b0004e080078b035cb480360802665002128801208669c5000164801c,
  0x800bf5024ae88042b3a40c00580800ceb002ba480020800043b1db40800a0804577001824800e0801e250073d0800414ac78011c5183b0011e0800a21019d04843e092de9500001880080820d71000a4880060803571001dbc80180e916400240815ee9000374802a084e6af00019080b8080016702ff40818e2c24740016080119b006138801e76523400c60800b2d7f2090802001f91000180c2bc0002a22e32c003608095750003808018080610f008bd0806a0800eb904890c806c083264b000984801a51a970002820d12000140801a110063e8809c0800859124840803007a92000660803a63044a74800a08003370fd68080140800a75005b58809608007f72311dc82680802f8107ae2c818608049e7011df080620c33f4000a024918003e0c33ac009a031a5801b20802e5705787481600800e1d46bb948020b31b84008808025cd00194480e0ac4764001002f82c0002,
  0x4d55a001180800dff00d1d0805c01c9a8000c0800bcfa22ea0802e081bf91000984809c08057a900096c80242b6a4c00540805b670007a48090374d9c001801ae74004e080001f080002bb512b1000e08112a9001ab48024032dac003001fb040060bd96040082020c280042080052f003e9480de0808021005748803e0801a8715c6d4813e0fac900232332e1400ce2ee73000700392d0002608015910c68a4803a023a30001e959db40108080121f14990482d80803b9b0160948004571af4003808002e300526c804e08011630682c0804c0805345008f8880440803c970010a08100053b200006082d1490001748026080b7c1005368800c372950001c0801b370146888056080049d08007c90047e501cc080329f007c4480e6083a0df00008880ae0e840c001005f40c003808019b106973c808801b9540336080065b5e2600819218825c0030080017514cf048002,
  0x3ff3fc007208014b10311b88042080008901a06480020802c0f00154080180801bf70575b080060a1172100001480360801b31000c28805e08003710127748002083a68b000118801c3a1160003809ddb00132082d8e9000244802a080cd150006e882f41000017742990800408014e70090a880240801f010de840804a0aff34004c0809247010e5480cc0801997000ad4802a400f0800180800b7b0017b8802ad01b14002a084ecd300027080381cd8a00264080019102a0f881740800d3d0027d08058080040900708080180800a9902d3308090080352d00b0d0800c080132711e6f8802c0805683003740801804bd30001e846f0400100c15b4001e08014bd0127988024080003d0800047c807310084080de59000c4880240809d610002a0809208000ef055f5480f601cd90005208009ef002a8480b00802195096b6c8022080737f005688827808137290006c880b276f34400740942de300001c811449e6040184080517900170481be,
  0x80006d03201c80c067c4c40282080012508001bb08c1c100020b9c31300000480100803aa9020cc4800869658c001e475d90000c108e98000c0800ae5002020803a2c6ab400320801597235f78802208919c00086030f4003c61f8c4006a081482b000228800208012c10040c4805e08000b511c0b8806c080028360d17080389d0220035e0501cc0044080092f0043ac809c0882e5500004c80820427e00006081cc51001734840811402400380cd1e93000004800608006cd11cd98805e01a64c002c08004ff0800515004b1d006a0802275003ae08024089d180096153e0400680801a51008d1c8006060bb0001e07931c00220565b0003e08008e949889c80160800f535aac6880440492a000e80804b43009a508092035eac004c086b77700002484283a881400343b78c4008a082e12700046880480802f110005288398092aa2300002880dc08005090057308012,
  0x80023301e2e88014081756d0009508012251df4002a634388002a56125c010207c5a0007808045610011f080309f5dd0000408037c9017dd880a4081f5e3000bc0804c080068501b9488024080982900e6a0800e080775d00023c802e03abd8001e08006f7070cec803e03229002b8ceee4001da087ce350000948064080401b026934803008009770070bc8036097820d00001880600800d2d1dca1882640800905001cb081ec081981f0000a8807208225d900015c80200800b15892574801603bd78000221b6240088080018d02b9bc805a100017f01ba80802c4bf3580018031978003c0802d65012380801808004d5013a5080340f7d880060080d6610036d8808026a308000608001f7009af4809c080003b08000f13bd65d003417a2ac000c0802ea500251480440800f5b0021dc80120800bb97096a880ea080136d02fcb483ac02e9d4014608000110800649248601014e08005d104abec804403c734004c,
  0x80a64b00a4d4806614e9700034062ce8001a087516f00014c805a0800a7b044600806a08027ef00addc8030080358f00fe1c80ce0806d0d000d9080540801949110c48806c08002a10e371080160800f290070d4804e1a3178004e081164100033c80062127c0003608008f90564fc8014383a9400041497840030080017508003cb02e20d000c08011ab061be48066038ee0001a5a6d9c003608006790068c08010140fa0001e3e5314008a19d2b0001a080008b01c12c80040801fe1013a04802092674c00400805b3d019ca480741b7c0402380800d3f0043d48192488028018008000f1017f58835c01d3600018babef0004c69496800b008012df2f18688018025c78006408066310012008006067a3400020806947000830801608006df0bd594800608001eb00eda8805a0805461005ab4803e7c9f18001c64a5500018b590e000d801e2d0000c,
  0x22d58000e134464004608040db018990801408027770052d8802802d1c8004e08019c701152c815001f6d401140806ae1000b1c80864971c8002e317d0c04e0100d640150080059f11f52c8038080470f0004dc800a080077303e028800e2b7f9c009c8d1f0c004227e570009606674c001808009230054bc80240806dcd00238c800c01fd2c00300800a393d6184805208016e50009f0802a080095900c05480560808d41000550802a08002a10544f480300818341000974805e12f4e0000808b269f000070800608007db007874800608030b90058b8802e406cbc0096616c50000e08069d3000824808a0265400076490c14000c0863cbb00005480141e6a9c00160801003001ed880383c84f800544e4eb000283be08000080a50d000a2080187106128c801808504d700007c808208837970000a8812208105f1000614867808420d700032c8054,
  0x800f1701980c8200080010f24ad54858c01cfec001a08114f5000c88800adc605c000208095bd000230801e0c457c00040800ceb03eba48006474b40000e0807879005944805a0801ad70e55d080540bbfd800640807b4f000300800e2a16fc0076,
]

theorem S0 : RSFrame.seg 52999697000000 52999697997694 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015115111550005541410104544100554105045140400001110044500545550005050140004455100104104144111514155000400114515101054400501001114550145114100145114501055005004100044051404014010100044405145500504115014054140401001401054504145540014010504105000514005010505154104040150001151114114150040445400140514044154100104404141505005050550140545414004504100154411545514514515155554555555555555555555555515555555555555555555155545555555555155555555145555555555555515555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999696991808 0x0 D0 7610 = true := by decide +kernel

theorem F : RSFrame.finOK 52999697000000 52999698000000 52999697997694 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015115111550005541410104544100554105045140400001110044500545550005050140004455100104104144111514155000400114515101054400501001114550145114100145114501055005004100044051404014010100044405145500504115014054140401001401054504145540014010504105000514005010505154104040150001151114114150040445400140514044154100104404141505005050550140545414004504100154411545514514515155554555555555555555555555515555555555555555555155545555555555155555555145555555555555515555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999697 * 1000000 ≤ n → n < 52999698 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999697000000 52999696991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999697 <= b) (hhi : b < 52999698) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999697 52999698 RSData.cov b hb hlo hhi
