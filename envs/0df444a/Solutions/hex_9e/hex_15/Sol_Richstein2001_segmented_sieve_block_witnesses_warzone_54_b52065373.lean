-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065373
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:10.753778+00:00
-- url     : https://prove2.me/submissions/b254d817-a376-4175-a878-9cefbe8a36e6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065373. Every even n in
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
  0x80040f08005db006121036877275001300800047080051b03cc91003e9fe9bc001c05e1f40098c2ee1c004e080108700af90804625ef9c002a04a01000140801993083e28800c080158300c7d080480803d79011b40804041cc4000020800581a4d79c805e08027d100b100803005aae00008172cd0007206646c0076082393b0000c083500d85e000220714fc00500803e7700108480dc080ec6900147c83ce080de801c607490400060800c0704755080600821f47000150802c0810f790000f8804202fdac002e0801525003f48800c0806c5900a2c080026568c4005e0800f7f013680800201d5c4003c0800c9d402a0480762b5c18000e0303c400460800fb30059d08066080458f00098480300800aa98f834480320801d8901ada0801c08043c700b478804ac43174008a0800acf012e008088d96950005ad1ab34007e080071f19fec0808c08029ab0007e895d8,
  0x801d5d0088508060080044f22b4b0800829a32000e208590530001d4801a0801039005348830a08088cf00054c83200b5d84004602e368002401a940001a0ee82c0030095f8c006a08067e5012ca8802c480000287c290c0f4021f18000c0c5a0000140809e23004d98807e080028701c304801639ec1000240357d800060801d3900c054800e080684501fac08018631f70004608084f700024c8012081154f00456080a84ad3900078027660010a0800da300176c817808013070026ac8252acb4c801c801ee88002a082aa2d000b4c8104080089f1edae480969bbba001de08000890cc7a4805c080536301373c801208022ed0054388004178140001ad0267c001e08008e1002d5080363b3f14007c0bdd74001e0800a390d9950805405d858000208065c500bdf4807c91722c00201c57dc000408077f90026c480080c7a4c1000004800a,
  0x446d9001b6503c7c001a0800269375e3080180ff3a000340f385800060802e790007448018080151f19974c8032626f68005808018ad000a38802468316000500801feb08c38080220d8f0c003008011e7067b9c800202b148005a699f2c002a081836d00067080780800af100746080100803b5900b040808a086c5530000548050045dc400840c817c000c08005f369851c82d60801f3900184082e8080204709b110816e0800d7952b9348034080c3cb00030c80e60801079022a60801e0800b3f4588dc805e080d823002fb8807e62988c002a08c6571000018802408297d700021080aa0c767c000c178964002208015111382a0804203438c0030080045d03545480de0800107156a80800e031424000a080028d021990802408004550b97a8804e0802cb3002664808c146e3400220bec50004408001c169f118811208106c700132c801e0821a67000888800608001af080028300b6950036,
  0x8009ef233a0c80b40821d510014dc80720800e57001188801805a1f8000c080004f108240800c080576d0002e880b02178680220080055109dab8801e08c81f5000024807e08013eb0270f0812c08070f900fa3880360278dc0008080152900b20c81720800dc918d968813e1f848c01920800d8b0227b88002268d440028080178d0efd84808c0800a7f0021f480601778bc004808ed11f00001480160801dd7021c30801208039eb00ede4802c94af8c009c2ba50c000c02c284003c0800293011f9c81b6080060d03ade082ca3a2a0401bc0815b3300098c800410c26c0002080149f02534880400800b894fde08805a0800a610168fc80060800d0f0037088006088ddb700003c800e080612d0002e0804e080013909d2d4800c03811400120800371005f388094080501d00aaa08030082358b0001808084337bd8003e732c64006402d9e4001a358100008e080006b0990fc83781b17040402,
  0x652d400080827df9000364800a080094d001cc880147012c000100800e6b013260803208016b50045f4806a08006f1061ff8800cadcd900008c7e34000fa08006490800653006055001208002e70083e8800c01bd50002a08006df003aec80d8080748d0016ec803808125f50003bc801c0800e1d03dd7c860634b378005001fc78001ca32180008c01e7d800a60824cc100024c8020080346900d3cc8148048a1400d801bb94001a0800305007dc8800408004a904cb60801a3ff0ac0052209d7800140833d9f0003e08084044f7800047907d000246eaeb80014080429101b6a080120c2f840024040a5c008805181c0038080048107ed9c812a47466000e0080215b00356081020818ead0001f483cc5c7be4008a0af550007202d0c4003608005579bd460803401beb800320800c61240d9c802a080073705dbc080469611dc0030,
  0x30a56400460800a81007c98800e024afc00b80808cc50003cc802608009ad0064a080540800871887d28803055f8c80082082b7dd0000e4802a176580006809f7d0018a080064d0263c48104080103949fcfc84060802b13001d588014047320006408002dd0d9ab8802008005151ba358802808003d1015768801a11d3ac002a080d800030089534b0000a0806608073610005e480460800ac1003258806c0802c23001ef0805a1ed7640044051ebc00ba08000b5080015b0755c1004c1904880014080366101d38081c24c3f9c0030893a74001606f270005408007bb044c88807e0801c0904ac048036084d5e700036080060800f2502001c812e0878f110000f883ae080183b0108ac813208001e7080058f009e99015c080010f025280807008000b508000f1019aa1001ebc7c6c003c080002f080006d6c8f050008141bb4001040bb4c0006114f90003c082de80012080006108000ef05925d0060081909700171c8024,
  0xcadcd8010ecddc0c01380803d0d016dbc81660b92e000060800eed00408c805c0801837000e24802208132a100067880260b789c011a08071510002788400042f7800ce23ef6c000a080243d003a088006d82e440008154c7c000601be00000408000830629888078050838002a02ac2400020802173003530802e0800dab001f4482f063676c008e03a668000204e9d4000a384fc0006008000ef1d5380802608035c300c59c80183c955c010e464428007008001c108005c900943900a408003df0b3540804c080b49d00076880cc03e7f0004a6f25f400243ee4cc00100800f290087e48024cbca3c00440a5004005a5ac01003ea08002ef01113480a208013573fe438828208015d7006f8c80e208730330000f080082a1b200064043758000c198840002a080015104fd6480380878eb900016c804c0982bc0050,
  0x802275002b84803408006531b5694802ab0c1c000440807f870158c880066df4cc00420800d8b023ea880100800df3004308803214873c00a20b74a0000606b4bc002a3c4d800040019b00001804b8d00006080015d07b774800e06fb78005a14d0bc001e0800059079d48800a05412c004a0a8230003cb66428001e0e6ca4005808bbc3100003c806c2f508c00840802669024e64815c08018b9001ecc800e0803307002768858808007372b40d8800cac07b00034085c009000048805011f318001e571c0c003a053fe8003202662400b4080207d00c72481f8080035f00416c800627e4d00018863a20001c080105100b9b8808a2641d400023e1b30004608005bf0d78448006228108002a0801ddb001284803c026034003e469e1001600800c9d144f308038073dc00016082231500009c806e,
  0x814e43001010800a0acc02900000c8048080d3150001a4801e08001c1007e90800808053ab0038c080460801669003414802a08001331be5e080187148d000966ce57400969da9880068080b5801f698a684011c1ec44c0448197c4c00140811e4b00170c8016080123700c00080241affe8001477ad7000400801475000f308060080af8b0003908042080038f00e514803008004cf131a6c804e0802ce301f770803608003590800577006a7500121341c000022136340058080411502befc80260f62c00052081f421000444800c080071f0054e4807805e6bc00bc08432c00e2080092b07b2b88002080334100e18c802a080382101a200801201ad7400220817d71001cc8803c080138b0cd0e080320ba162f000004803c02f17c002808049e100060c80560801885066e18810696b1240008097cd2900001480be4c059000fc08f4339000018826a5e025402be080274d05ddc882f6,
  0x50c140048a080d463007b54801808001cf08156480c81f5b840028133e24000c0a7f94000c10224c00020801c13001b88803a08002e703c6fc801a094b4000100805c390205208006080b74008408002654573bc803e02167000968d00ec0030036fbc002408007bb0135a4813608134c300099080960800d810090e4802409e9d1b00000c800e180000d3af9c08036080107b09208480060d30a800240868c69000080805a0566fc001c080146b20a5c4808c8c8d14004e08000b508000ef01b261001605a504008008000a708e5bc8018085694004c020bd4004e9a13d00018048420000808026810c5d508034085b98100004888debe7704001208000b30800137019bb9002808000df0d29d8801402797000d208098f9000f14801802533400041cc52400140800067080041b0d23ed002e08046cf0017d080262a217c001208006bb0318808052082db050000fc8056,
  0x8002e34cc92c800e0802f7508ca3880100316980050080013d013b38805a0c7964005a08000d3021bc08036084bdcd0001c4801008003fd123cb4815e1c8208000c080049311cba0800a02619c000c29bbe4001a17de80030608143e10000bc84d40800a8b00263c8024060fdc005e0803a31007818803c0809445000210803e0804b0b0004c4801896b834006008019510008fc805a080015d01d5108070027bd0001227d7c4003c080002b12f174801e29335800544b53d00042080429702f814804e080035f008910803c0800161aa7408803e0814aad00017c804605163000120826497000414801806f51c00240197dc006008017e91f0a1c806808030e5001b34802819740c000208004450055f0803402f3580062080c4a50002bc801e08029a100269880580800d872c4d088018080af5d00484880240804f630022e0801e076c74011a3f6510024e1fe8d4002a,
  0x1f4bc01980800e952746c482b21069400016057bc4001e081fe5b0001988026080848b005d3480180209bc001c08009eb1303d4800c1b93840026b348c0006c0272180034706080002008003cb53bb408012091c53100002c801c4775ac004e08012c1002fe880de08014d5294e4c80481cf35c000c08535c001e0801c45006708804208007cf01836c803c08001bb1427c48072080064174788880180804ec1000af88002472a0c003a0808c0b0008a0801a082d031000134801e08001cd00973080645fe9f8009c0d02f00018080013308005a7012d81001e08144670012cc8030080011b01379480249f67a4006817b1fc00d808005810568fc800c7fb28c00341137fc030c0808df700114c84740801871008ab480202a202c00240c856400160800049080025f131569004208005952b1bd48050080005302f8cc801008070bb0002c4801e0800de7095fe8801408002bd0d0f40805e,
  0x800e2f0032dc80ae3f5d600068b890d0000c08001150da09880123ece3c000a080199902d6c08002d46c3c004e7683e000400800577190260801a0801c4f002794802208117370014b8803877c318003402e590003068a1b00036ba8004002408b98eb000024800e3efce000482d1930004c02e518000e0801aa700266c801c08102f50004bc802a0801f390061b080260804bbb00485c800a02c850001a12784c005a08156f5001c188142731ff401d6088f55d00002883ac080009701c2008048055e300038080009d0e6900802208014e700e7e4803e42254000d0080007103bd6080b0c221c0005e1fe1740044081c3b5001b44803a80bae8002c0863cf10001f0806a0802add0056dc810e681e400020080509300140080460c2e5c0030143e8c002457f9e4003281bff8004e0b0ac4003c082a47900097c83c0,
  0x800a493da8c88126080016f03485480bcbdb8fc00c00283dc001c5f814c0018628b0c008c978c44001c0800a813e564481c805eb5404b226d8d800a0080003508001eb0eecc900200708f800640800935026ee081700f76c00004080025f3fd18880080801cb5000dd880600801367002ee88024080512501cb20800a080116900225c80302f40b4001a03fa78001608012cd01386c80c0100008905000480501074dc004c08008e109ec1c80540254c4002424e88c005025a2cc003608002870b1f68801c0a4a60000e0b86e250000048006092bba30000288030085134f000128802e080831b013e3c80b4028fbc004ed40ad800787436e800060adea400360803d3f00e8b0808060fef000280288c000d201fbe40032a9c0180018a82c68069a08537770000cc80060802f41000bb88096080008904293c803608015b52493f080ba,
  0x2f24d0001a9aa80401e6081092b00023081020c9aa6700000481b00803c1f02038c800a08003a90799c8800208004d5427cfc802838dfe4002a56ae70001a04e32c006440707c00a80800e590068048006a080a8000e216bd400040800065121464802a410b800018081667b000390800c0d83d8005c080055700ae8080127334e40028080010f032f64805408103cd0030e480380801979045f7481ae08077b90191b881344115b003e4026d2801e008016af0088d88054038b00000a1d4aec00060800c7700642080360803bb9020dcc801808001bb9543fc802a5b869000a80284a001d60800a3d25f52c80300801cf90081c4801e16dca8001e13c75c003a08022390009a8801e0800065080021d2a1525000601d2200012081708d00105c809808006a340bbbc8004080038f15483c800c081ad4900047480121695d80042036c24001a3c81b0001c,
  0x1568e8002a080a4930067d4829c082457b000554800a08008e91efc48809008090af000d688050086127f000128803a0803c0d000ec4800e04ae880018036ce8003408000531e14a08018190fb0001a08002a558cbf480048407a4006c120bac00480801b9d15e13c80600802ea3002904823c080795d0106f480e4610e7c00b4080150508f1c481c2080c7ff006c20813e08016f70724e481b00933d6f000014802208012b5082740800e0808c47006c1481260db81800520800089139f44801e59f148004a5f7e24000c08000831bdf64801c5db1fc0036daab28000c080010700e31080360a8d1400060807eb90078a88030bc0c580048066ca800600800b990025f8809e08113db000134800a0800e4b0065e880240881c5b00003080180800aab074fa080680d2bb0001c08259210007088096022a4c035608030d7001fc08150024d600052080096b016b3c800217d3580004,
  0x4bcf9c002a17a7e000ba080019114aec4808a0256c8000c080152b001a408030080040f201ba0806e080043f048164800a08000fb3a8e1080180809ded00b940803008000c70800529030de1006e086238900008c80c03036d402e20800dfd4ea84080a2080823300108480100de69c003808062db0014cc808208f28f7000048801850a2880060080099b99cfa880140806695000a708180080010708003470297d102be08001390a22ec80520800097074fd0807e2a96540066080026b08002e70075a90066199f2c0032080187d005ba88076080141b05df0c800e6095b0003c080031d0084b880b208012c1021a1480200c4e74001e0806c31000a18804c0800223b1d8c0800e1348ac034208000a302c86080845fe3a8000c08006a10b8b80808e3a5954003014c0c4001e4772e800080340a800ca080059334fe84800620c2c8003629f40c002403630c002a21fed001760ca004023e,
  0x800aed0c05c480aa0f03080060716668002e0800853ae939c805023816c001c14d2f400567674980016080044f1f548c800e0800a6300706080420f800c003408017f329a8ac802a0800d2d1024e0812031c620003c04786800740800a39062a808126553c34008a08007270564a08516249454024008024dd000d3c800a08002b360f1e0803c176d78006e0806ef9001e048006080285b002000801e08143fb00013c8004468edc0056121cd000040800cb3003d98802a3c40ec01380528240020d391b4002208129b50000c0802a154adc000893b35c001008001b10fcd5c804e593a60004e080018d1f098c800e0800167080076d00a6e9007e08005ad006cd480040800059080007f027b05001e08254c90002b88024080000d08001851753e10030080001322080082181e24b00150080455500127080a834b8600022071724001e08000d313d160804808050a100cff0804e,
  0x4fb0c000808002cf05f30c80300f27040022083218300004880de08025bd000cb4801e08000471c4c7082a2a7dfbc023e0ca5f0009617d3cc0408082bfd50003cc80080475fc0042296d80001e81b7d4000603a508001c08057470039008062acea040048081db6f000a94800c05eb4c001e434dc8001827c968004281f06400222a2be0000608002a1011a548032817d50001c423a98003006a24800260ee3dc002408001af0667dc803610000593baed8804c0273c0003606195c000208018df0414b0801c134da8002a08014cb0042cc806245da00000c30f818014e1602e4030627fe40002c06f7b8006c08036bb000730803c289178001204636c0016687798001e4ee094005a08083e9003d6880020803c5b0014748042180000b1c07b0c042205c340058,
  0x8001d301548483a2033a580094121470018e061964000406366c0060080051b422cac803208246a7000218800c024b30016808000655a6c2080b808177d3000ed0801271f07c00d208023ad000a38808a08005c9275de480863fdb880040ad8d580006081fd7700009c80ae046ce0000c0d7e38001e0e8cec000e08024af0020908078080b4350029808046080312d005db4810a08004a30ee66080d202ff6c022e203f60000604efdc006407e7bc00720803ec90196c8800c0804339045c90805408084050001c8800608003fb114fcc80ea7fef48009e03793c004608034d3005ac08030080004708000b504e2a1000c4287a8003008003710bbb4880bc678b5000ac02dd980096080413f001fa48002879b680084080015b106be0801815f89000600199f0002e878a0c00180cb36400fe11d65800ac049890002a,
  0x8021a10015fc80ea08003d102584880026ddaa4002891002c005a4698c0004a2c2c24013c02b0bc002c0805bf3006b7480be080279b057360803c08010bb006d98801a080015b0800251018f45000401bb7c0018ac086c001e08001bb1c47c0810e43f07400f64de4e800d808024fb032f5880380800161097fb880220802dd3000dec80d8080546b002814835608096e500224881ea080155f05a0e4806e37ec88000608055c90019dc8012080134f299f38805426d2f0001e08179050005e4800c03b734000608001910516d080d0080a2290003f0805008000fb099e9080a0bbb090009c96e0580006080019908002a502cb8d0066080276b005e8080145c142801740802479005c50805a02a58c0082027f4800cc647e20003e08038330225c480042f09dc0060081abcf001dc4800c07b20400420243c00006263b5c005a918780002cbf1d480036,
  0x8003df129100805a051d7c0024082a1130001348042080010f1d2780805808008bdbfead08006b085cc0066069258001e0754a40068080243d02866c826a058468008204edbc003c02490c000c088b8400ae2583d8000c3dca70003c01b28800a202a444003e284708004602bc5c004e0802a2503d710801e1914240066080fe95000d38810a0c0a6c0102080205f0009d080ae06cfbc0178080fe6300054c80980285dc009a1a9160002608001eb008dd480420802ba50085f080040f2268001408289d5000a6080280800a63006a5081a41b3228006208003f1bc4c4c806c259ce402e608006cd01de208032317eb4008e0800071032ee0803023fa0000b4444288002c0840f730002c0827c15d8f8010208001a301121c805406efe4003a08001e701a388802c0d5e900072082c41d0007248028,
  0x8024790804e4808a0b4240000e080311906d3b480d8c4def4005422927404060800101069fc0816e63c86400020800fef002c6080360812afd0002fc80887a798400020812a5b0000e08028379d7000560fe8cc00280800f5300a4ac8002082d79300023082aa0499740104aada24001c6a30ec0002080769f0005d880420f32bc0004080052f0c6b1c801a06596800102dc588002605243c002e1cff500020020cb003ba0a1924034c084f0c002a66d7d00002083d7c006a049cf800060801ddb009aa4800608006f13d6620801208041e7047394800c08e7c40014459ebc003008164c008808006ad00480c800e07cf9000c02165b0023a08008590b4fdc802201dbf8004e080dfd500033c801e0eb1a000300800dbd1bb700800806001000ae080649f0097ac807608001f72b045880d4,
  0x80006724469880206dcec8004008064390024a8801a08fa655000014803a0d67d0001a022e740058c19af4003e051010000408004eb12c6d8805a08012b900126c801e3e47680060080170f053298806c0806bef000a2080120801ff300119481ee08208210008e0808a080e6f300115480100800b9925b21c809210d558004c08003a93a0e3080443ac3d801300246780008022e980046037a6400bc080244100352480160800b6f038838837e082a3fd00017481860803c97042300807408000a701b0f88036080106914f0fc801c0a353df00000c80387c1b3c007e1b3e980022080396b02fafc8002a18240005208a7d8b00002480d408011a7001ba480a835e2dc005a08004e134f6d080460396240008080de4d00035c80909e93a40058082eec10000e4810e02ec38001e646a64011a08001af0096488140080b999002428813209a20400220802f45012e70807e,
  0x8228070002c480385c4d1c004208000a302968080460e7dec00c80a8f5c007c3429b400bc080046300a4b4827408002f500585c800c0807e610001ec8026234f88001602751c0044080039700bd74800a080243d0113a0800c05c868000208019b100b14c804c08010bb18faec8036119ac000b41723680080080451300b0988016080017b080028104805500744d82940048080074b0105748492d7567000de080041907cebc80040a0ecc0020088bcf1000064805208026cb0021d8803c08000c5080020b0913b100261ca444001208014e7004a0080be03ec6400361881a8000c0824a73000c0080ba08001f70228e480260803feb00b24080420bd81bd00000480940809247000984800608082cf00553880a2080062300fb04803608000a3121fc8804a08025cd00082c806a9ba270020c0829d8900027882aa08001c9059de4801208001bb080025f03f121003c0803bad00157880240820d670012608036113b14001e,
  0x800277007f38803808029e3047ba8800a080152513761c805a08034e1001770801e080055101647c82580852f3100003c817c0827af900067c8084080083f00b59c801208003b31a39c08052080058100ff9c803e0800d8700632080e4080248507061880be7a3d24007a080430f0021088054080de3d0016c080100800b1b0121e0806e080184d0024dc80280800d212b9fa480242a4554002a0801bd702a4f880c81153b80012080002908000470967e5003c0805ed902786c80a0082ff5700047482de08002c502a050807c0800eb901ab38824001d56802100805093026658801e08001df08008cb009a8d00060802eb700e9d0804207d88c001a080142f0067e880c6038b9c00107173cc00e6c27ee000ea7b85ac00340847d8500021c805c02a8e4000a0800a850097f8800635d3b4000206f38800720c39dc00248c206c001e094de00022080020902318480060b8830005008000f1023ff0800c0428480592,
  0x8b376b000048803c22e8d00036080095900753c8024080321d000c54802a082f3e900052880200800191313498804c082e96700045080cc13bb88002004301800ea08191d7000854808e9860e8000cc31290004208086ef0009b4800c0801693001d4c8036080048100346880a801a628000808125b900048883a0080632f0039188074080010d0800257033e2100640804193002c28806c080ba7f000240801208002e306cc3c80360800511069c90800808008210112a0805808001f708002a100915100cc0756a800da08fe6b300002c824a080c06d002f10801a07ff64001208004ff003028801e08005ab077f54802408023dd01f0ac80340803b7100bc34808006736400161cf3e000a2052d4c003c186f6c00380280fc000c08000e308001510240a5009a1b7a28012043c51802ae0808f9f00034c803c0800e95000fa480e25ee870003608127a30036cc80ec0807f3d0008cc801e100002f074f30800408038c9001ff88060,
  0x13dfb800780b82a800200809a4b0005a88090092e59d0000388064070290002405ee18008608018b900642481c60803f0b0054f08254144ff8000c2ce250002a13f42c000a438a0800060800a8b0120b4800e0802fcf01c1208016105ec400380800443004ccc812a087655f000030821c2de208012e26a304002a01d5e8001c081d2fd0000f080080800cb303a100804804e9d000ac080ef450003d880980800ceb003b18800a0820ec300027c80f00b9a84002c080a70f0095b4813208002d702a0388046080003b05439c803008022b70011c4802a2946d80006086d77500003c800801cb5c000c0800dbd009d1c80a804034c03421394b0046808010b100122080660220e4000a0803b2d0069c0806208068450008fc804008c36400264a7850000a0800137044b2c80240802a1302ba94802a0276000054082a3ef0000a8801407af500004,
  0x8bc02c0072080060d4c39b0802408003f12ab598805408068ef000c0080326903640012080162513f0588106080027703204c817601dc8004bc02da78008a05ab9c000a0beb600056080d55f0006748010080020b1118f480120803215028e3080a4640c8800121c1aec019c08083350009fc805a073a580110080009703d3188006080249b0034e4801608001cd02d0c0801208298f3000b7c8062080044929877880100469c8001e080258100348c801e0fd74000324fa78c008808001bb2f9d24804e03c39000240803623001758803c080062b091890822e66c0cc017c446764000c080047f0538e48010088f3690000b480445bc09c0018087ca750000bc805830294c027608000c7080065501761101f80456600026079984002a0805323001e80800a3eaaec0044080195b0db8d48006081afcf00194880180e76b8001608c75cb000054802c0802b27004834805e,
  0x81ff9d000ba480f4080317300117c80185196e400860818c7d0009a0814808004c70069f0800ccf85380024026730003c08004190416e880ba0803229001bfc8008080132d00334c8010177e94002a16ff8000d208196f3000fb48032080357106f518803408115f90018308066040b84007475a3dc00ee03a680009c027b5800420804f63000474800e0830d5d000238801e0964a0b00001c806c090b2e900004c8196283c08005003ed8800161b554400142d92540004090abc007e080043f0bc61080f808011d1019a808426098a34f000014810808186790000a480720338c0001808b829d0000708028080144d0570c080241278180014080493d00293080ac0800c6102d7f8803c0f078000180808771000f908036080ae4d00231c806608000e90163c8812e080ca5b0016c48058083337d0004748026080017f73c3408046064134007e1aa1680032080358d0028348100,
  0x803e050458e082a6030194003aade6200018080045d05175080500a9b70004c1f696800200800cb9015c88802883a0a80042080033517dabc800208003ad023320800401b1080006c9417c003c686fdc00081a2f3c0040368934004831d40c008c6b4bb400c4038d24006608023bf0338b8805a0800083cf6a8c801a0800dbd004520802e0a5d11900000c801812a53c004808025f901e8ac80780803cb501179c803e9e7c68015c080166f0064a0818402080800ba080044314daec8050080017b0468648090084621900013480520804229006180803001ede000021b31cc007624f210000608ccf2f00006c808a0c2d90007a0801d3f083ccc852208008e9074ff8801608013d92050bc80bc01ee3c01c21a7670002208006850683ac804208006a10ef298801a08190cf00029c806008bac3d00001480403ef9ac000e08001fd0800593016989002a,
  0x8c21010000508048083bee500004080e208000bf020ab4830809584c00060811be10006e0801e04a344000a026430001819caa000c80801dc50097f0807e08068bd0002e48030034eec001e080b22d00206880100800d5503445880180800c8312cfa880540810c000020537a400244f6c9400040915e40018095b8e5000024806803110c001007512c00c0051054011a080062f00715886ba0800b3f17ace481029247e00012584454001403730c0036080031d006028801e5402b4004c01c14c00440819ff700065c80060800b2d0594808010080004308005ab0497a1006c08005b30125588098080061f007558801e080e851003ee4803c0b04140028081114700012c800e5a6b38001c0801db70012008050080177b000fe080124474c400400809733002cdc8006080105104c3b080500800469009bf0824c171c3800ac0ca260002008000ad080027701a1210480,
  0x2513c00100a7d9c000660ef8800240801d69000b40802a08cf83500008480140800e2705cdec801c0809cd90003848026080951700bec0803c08032cb001088807e1fca54009c055e7400d208003df2f4e5080181fa9c0004208028f704d4f480220800305568f08801e0b86ec006c09aa340038081846f00133c80a6080701f000738808c3e23f0007c08742730001088002af5b5404320276b003f0043af0004c080446f0007c880b608002951b4dec800aaff0c800360807243000f548026029f8000286a2e10004e326c34001419f834002a0800d03004e58800a0a290c001ed06f6800420800e1d56736c801e080004f2b7e98801e20ef1400601a631c007e0800551aadb10806804fe40002e01e1a40002080d8550026e0804608003773ab6fc80c60808da7006c48813408161050009a082140813ddd000348801817947801dc,
  0x20f7cc0206214df804ea080101f12654c801806536400e608008f90024088006080474d00229c8096100001308000c1664401001e081d581000244801208010bb0c72a08016081aa2f0004ec800c080079d015174800c22ec54007eb9c418002605b76c000a82ec48002408ef20000e08085db002164800a020370001a1d19f40006080560f001450814408018b9001f7883ba080083f0e044480d608009230289f8801abc13ac003408000c108001850771b5006e0808eff00055081f25f086c009c01be7401d22571f0001e3bee6c00660812ef5001a288042c83544004a080017f03385080160fc9fc00082b220c000a1102e000143484e80016080406700231c812608000c708002930804c1003e159c1c00a208007c3006580807608042c50040ec83fe0803ec30159e88016c4794c0030373f8c00ec01e1c400de0801aad0213688082080006d02a0e48020,
  0x8030df0038dc8012c121e0002c080b5d5008158800401c080005044c56000641039f8000c09ab00004a080bc9900686c800a34912800906775f80006080083f018b4c80080a72e40012251228003008006490040488028080281302365880020a8c64001e086b62d00020880367a4db40094043cbc00a2085438300027080500877701000070815008080ad001c70824c246998056a3bfe5400060808dad012778804608002f902dfb480200a2794007e080025908004cd01bd3100040d6638003e080011500e05c80228358a8006617163c000c11c0dc003808024850024dc8066085c0410001b88016024a440012080136d00f3488054080fbb700027080123abcb400140800c31348044801e080006d05091880347212600006022e0c00481b26340042080062300c240800c080160911140880121d028c01d0bf8ffc00e8,
  0x8028d50495e480060800cc764ed08804e055df400320808dc5000d28808e0800059080006d038e8d00b4080039702376c802a08004d5813600802a4d553c0024080139d0e865c803208001bb5f0500805a080079f00cb0c8096080019900d5208058cf62d0002014555000221b1ddc001208000e3293238804208002f915753c8038083c90d00011c80424a015000220800d8d00365480f0080385f000774820608054f7003620845c11bb6800040801b9d0e496080140802285005e588064080011500fd50806c082a0fb000d98803c0800013102660802c080085101a948807e0800dab1e1234806c08215f50001e480ca080f56b0001e0802c0800281024e08802e01caac003c0800529003624806e192b98007808613bb000208803008027a7008eb88022569cdc002a080044f005c70802c04db780016080017f0691a4806c09c12c001828f0bc001201af4002dc19a8680122081a551000d7c80dc080e76b0001148384,
  0x46068000061212240008081a4c5001c04803064c01c005408017d5002b7c801e080215f0023e0809a10000171a9ed48090080024107c5fc803008020c3000dd4802c08335470001fc80be080169f003dc881c808011fb1208b887b20e48a4000403d41c0026080150b002510800608000953fbc8c800c06f1e4000c08003f54519cc802e080040901def88002080468b01b544801c1ea49400500816f130007fc800a0d9338001e2b632c000e080564b0062f0802e081c3df000dbc802a04e0c0002c080f781002bd8807603bc640012021d680002059e9400660800e951b2af8801c080017501ecf0804208001b715279c8002187bf800ca046a04002a08001612bc9e0801472bf0800900800e5700276880cc10760001685b3ff004b603cdf400be0806ac900bb68800c080061f045e70802a986ea400aa08007eb1a0a28800a289ee4001208255130000f08036,
  0x800d55006a50804a0809f91006454804c08005f3015f9c8038081b2db00020c80780251a400ae068a0800d6215acc006c0801567024aa48008040b4c001e0806943002f38806a026fc4012cbdcc3c059008342230000448052d5e8c8001408001d3080d40800c0523a800460801727014ea480021dda2800f40c8df0002404d8380050059a08003c1197b0003cc6cb4800d2080268100b4f4801c0380940056d345700004080dc51001f08808a203ab40054080175d18c06c80060800295026e8080320800bf505486c8076166050001804f500004e20a954008c08391d5000154800408001a3b9f40c801a082daf9000050801c080044f01e228810e08a8dc04d00f50b4016c33b0ac0096a6675800240800dc9001770805a0e40fc00020827f1d000428802a3420bc00040ecc4c001422b694000a,
  0xf8cec012a0802803080d1880a408002930088f080184c15a001e601b22c001c08080e1000a74801a1ac828004c08005e7085350800e33cbd4002e08016f900e11880120b2614001e08003d100fc4880241202d0000e080056500613c80a00800581080083f003d15010a08370b500010083180807f79000230806c14d6f800642cdc90000e0389740024080a59d0096bc80366c39e0007e0804a7d004094805208003590800709007441003c0801cf3038748808408114490002408006080015101b7148048080315d07a184801208007ed18af808032b9adf4001842a124001e080535d005f3080fa03966c000608001b704c290809067a7300170080768500023084a808fee0001e08000c10137ac80140800af3445edc8016080010d13f770815e0801df900c2bc808808045f7000ec4805008fefad00001480340801ad500b40c80060802afb09969080660313bc002621e4c8004c0820a4d0000c08018,
  0x8021f106b0f480660b8248004208000c70534e480a40239a4000a0801f0d02077880742d3520003609f374000a03dce0004e080215900147c8002080069d02b4008042080a56100184c80520802d65045af880380800259ad25888046080017b02543481289dc3cc00a60801f67001a40803c08005cb002c88822e0801139001e54811c054c7404da08000d326d38080040800481038358804a4384b4001c080071f04707c801e080ac370002d0800803fa600040082388b0007e08048192ff0000e5d004c00360802b31001d18804c080041906ce108006038ab4006e0800cbb1b683880540802ce903e7a0814a0801d35002c2c80a201f658005aa120840046080153d0142f8803e0c103c0010020a3c003e080518901f270864208010af00245c804c0bd30c00600800b150034d48054081fe4700063c800c080119b011e2c804808001b14d17bc8030747444003c08000c52aa4048020,
  0x982f8004408196970001c0801032a7e0005c187ec8001e09f3ef1000014801208037610015988016953c4c000e086b2df000040801c08001610207a880020cc30250000048102080bb2d005380801c0836c6700007880263cdd3c012407c59c003e42c748022280711c0420081205f000854823a080004f072a40802808004d50196b080244c0ab8001e080029513941c80140803b5300e344809a0827fc5000390800608011450c27cc8002080281f016c00803003412000585c541000141a4a5800701714980018094578007e0d1d6c001e080001708001a5599e810036080b9470003b480120845473000270801e08008dd013b84808412669c0038100005926825c803408299810009cc80300895bc002a5993a000f008009f50b814080ec083ca8d00014880d20261340268080314504e48c80380805cc301f1e480540808f2d004384804c0802d1f00a6a480180bb80c0030,
  0x80b659007d0080167c245c00085557e4002a09716f7000010801c0653880018399408002c080952100047080182b8e80000c0342e8003c11a610007c5729b8000e080074b009694803c149404002e027078002a08035e70105548032081aef3000af080180806415003b208030090a3f900004080ac0812dcf003ac88146467b84004e080079d02464080a60347dc010e0801387008328808608011150037048280083355700036c834407147c001c08027b3000d8c803e01c3300060043030004608069b3000ce4800e14d418001272e6fc00100800e7100b10c803c01a3dc003208ef780084080017b2d7300809a080032900876c800601d4c0000c08449a500031880b019b0f801cc0804a2300e8b081bc08685bb000048801208c3ac007201aa3000243f18a8002c03a450002e080026514751c80180461dc001e,
  0x165288001e080057703000c8078080006108003d7045bdd002a07d9e8000808023a7002cd8801c2382600020b275a0019c08027b900577881b60d875c0044080da05000874800c080006d03ac3c802208007bbbdda28804a08001df027bfc803c080023301040c8070085a8b900003c80120800175080020b07a989002c08018670056f0803c73f08801fc022ec00180080023300aec0817608050d500f11c80d2023270013603840c000608044fb04207880260842d6d0001fc802a080081546dd58800a080392f00c2ac80120801acf0aa6a080020801ec1003bcc801e0800aab006ee0804e083aac001e2077e8000c0809941007d90805a08313b5000814803c0a8a1c00180812a010038bc8016080001f16e10880b61cb0dc00e2080a7fb000198828e7a4bc4006e0835c39000080801e11c69c00940800493af9a4c814a0800e8f009a3883b408002ef0061e080149ef1c8002e080332f00081c80b0080036d0f23b4801e,
  0x5d60900144a4ae88000e08000e301fd3c808a0800115080027707c359000409423e500003080329e272c002203970800f013e4c800fc080f97100537080e65796440514080cd1f00012c804803252c0048080030500621c8006080006d080055706ddd1001842804000aa02cee4004e1f1050001ece1a64006c66ec5c006c26877400ba081566100313080941ea518004809d938001a0800c2f0216c480280ee9440080089fec005e08010f105e0c8803c080017500b100808a08a01f300003c8072327c780210079f08002004a2d8004e08047b10102a4801608001a35e67a085900800e27034340803408014cb174dc8800207da34001008000f104488c802a0801bf7002b2080cc0800cb503f3a880420806c5f00029480121d1ba0001408006f1073dc88004645f90001a0378940018081f69d0000c48066108bc000060395bc0046,
  0x83bc6b0000588024056020003402f5f800b408000131aed7082b40422080118044b6801beb69e4c0016080a099009510801208006470d6a7c807a1614f800040802905001b908018210d800056286c3c00401d1aa40228569f6400140800cf70b36148030080010f00e2fc801e2d64c000640800407086d18809c08001c108005d500894100084a219000302a2bf000400801b6b0008d0803c0800f4d0074288014adae90003cd3b578009a08000b315d2e4810a61e8900006080135d08168c804e080058103542880ac08028210cd7d0816201e0e4030808005ad010964806608017a5080fb0801e08221c900019c802808000430b84dc806e0723b800fa0a6ac4005608004a9009e388046081778900060c81be084755500004080b80801e2b002d90809008000df0aad30807408000bf08002f5044c39000c20b43000be08000671974cc8002080247d000770802a080d3930011d48046,
  0x299b8c008608001fd08002f901571101020955aaf000014804e08009e301015081f80800ceb439600804c080246706b1a8806602547c0044080a72900047c806419d5bc001e080226303d4d0805403ca3800240454e0001e08000e30772bc80389a25140010080032900864c8066100010f015b8880668be54c010408030ef00058480100800565d361ac80320800133080051701531100b402ab480160604ea8003808d0d0b00003880060801d9501eb5c80220c4c68001e078084008c09cb61f00001c805208000e5080bb0804ea2c95401bc080156b29e524823a0800a39322c68802a373af4001a8da7c000220800c2f1a81ac8090087fec10000cc801411363c00460801db7022f08803608263ff00009c80c81a92cc01ce081f7bf000850810c18b178002408091d9000390802c08119e9002458800c0854f1d00004080760800cc70011dc806e1bbb18001c100002f7c6140806e08079d90008fc80de,
  0x89bf510000f08030080a0ab001f50808408158c3000e8880180802185003918801808018350293588018080127d2c96b880c803cce8003069da48002805d4f8002606cc340072071468005a0a439c006008002dd25804c80cc0800647091124838e07920000243a459800180800eed1e652880d80819d8003c0800ef95c826082dc16fb4800020801b9d002d4c802e0802e0d0004f880381da338004e0b6c5c006c0802b9700925480120801f8500134080e2101d0c001e080002508000e531c141408608145df0004dc803c01f0dc009001da34004202c5280034023370005ac1c9ec002608014cb00317080b40820bc9000548800c08000df030f70804e0807f390007dc807828322c002e0800161021f78806e0801bbf00086c8042a8fea8000a3405e40026080f01d005e18802a080357d0191a4801206a2b0002208c88c04040802f2908ae448094,
  0x8018df010a2c800408021d701bf3c8018033d8c005c54f3bc01ae080017f27913880e6080854b0029cc80946dcecc000e037cb8029408003970d003082ee08012b9083abc803a08002ef0a4c40802a08009d91da21c80301c1cf4002a073f08004208000c512c75c801a080c101000d008022130224002a15b41800500800049080018d0b9bb901080802a890005d8804608055f300c03c802408010f303ba24801408001f36fa8c4803a15cac8000628526400e00806da500c42480041dd5f4001e023d7801c4080e900240080ede500019080340803a6d003d08807e45fc9c006e0688f0002e0806c5b00027c8060080005308002e3098e2d003c0801b4f00f21c803e0471e000d8254cb0002a08016bd0128cc80b8b0295c00180800c77058dc48018a85db4002a0c76f8003c083929b000540800e083095500032c8034080051100936c8030057b94000e0712c00058,
  0x2de10009e08008710068e480541ba04c002808000ef0866ac80120806ae1000e888012194f64004acadf2000164dd54c00868498080054543f40002815f4b000c608001cd00a9ec8036031db8004e028efc005003e4bc00342a9c6c006808093f700308c800c02a7c4002ab020880010062d48006e08001850800335035885003603427000103a3230001a0801c3d025964814e5451c002460802afb0006548504a01fac001408126050003dc801208004bd033aa0801c080e401002e688026080185502f5b4805a022b38007208011d70121f4806608000ad090b38801c08055070264c0801e3dd544005a4215f0004e0800c5f0de2c4802a08005cf61f32080320817add000e54801208b971d000028800c4240c0003c0802ab9051c0880242d8e0000f00633e000c0080033b766e2080b808002ab05f3d0809e06c8740030,
  0xcd1e0c009c080d62d00544c803402b74c00960810c9f0001b08008080100f06ee6080160810b61002b8c803e1dc858001021bbc8002604d62c000c0e4e6c0052083576b000270806208012b5075cec801e0800c733bafb08012080035f00c91c803408013270060cc800c080013d021eac802001b0040024080042d02ee64808e080056500586880020806d7b00de5c80ee23c4a8031408085ff010540808a1cefc4003403d824000c0800107075d5c833e0801021006350810c080293f0160f88008080eab3005a98806612082c000c08052e502cbac8012081c5e9000280804619a58c002c0474d40028089874005408355990005c480186ce1cc002a025f2000e60c49e4001008007cf001eb4805c4d683c003a08028f7011e688020045f280046791d54000c9d9fec001a0802f51001db0820a08006070cd5a483700801d3f0490a4803805626c026e,
  0x80006706e244801e08001cd6e0cd080127f4f640002081ccc70001b8800a3ab9fc0036080006b080010d166069004a9007dc01180802a401dc0800c8300179c80183db94c002a1d54980034080a17d002d608062080998500ef7480dc02e89c003609f348001e01eb4c0054044dfc007a08002a505bea082e21486ac014e0801c33024e4080a245fc24000e0918a0001608073c1001a7c800e08006654c3168807c0800a390082e080427447a4001a148408001ebd6b54001608005b3002a00803e0c0ca4005808aa12900008480c0022d3400bc080050b008ac4811a0800ce51cd318809c08003370db650c0585988c0005c01f3d8001c08130c1000150801e4d0a24003205bf70008e0815a2100021c84ce080032b1614a881e00458580048080035914ddc8800286721400420800529b289a0804608003df3ef3dc800208069b3011110802a,
  0x801ebb0053f880100800c6d09229880121f41b40014087c0c1000074808808005d515d35c803c080010f00d86c809e210628002408043b5007af08046034a4c0072080013700d14080c0080009572804080ba0250bc00a80cd7c4000e08013ff013b2080340800985001cf88024080253103219080189b1d8000320f9914001c080064d0cc534801402a26c000a08032cf048df8808a080013d02fdb48018080266f002fc48030080384b009da4805c058cfc003c0800bcf03788c80723c323002620801af3040b0c807a0872d1f00002880a8080abfd0005f8801e080045d0d9024808805106c005006c42400f0080c145002b54822e08003470800443006dc102d008032990590e0805245294c00180805639004854801e086f241000030806808719770000408016080314b0019d4806808335e700088c80220800067107400801e0a13ac0012074d6000780801d9f0069f080300684f0012850000029d62d4c06a,
  0x80035b207ec082108b6ae0013c0a5a98000e0847a6b00013480960800b290018208046c161ac005408003d16d2bac802a83c9b8002608135fd00343c8028080094f00195c801a1b3908008e0800e1d6490ec80020800d1300b1b880420804459000a7c800a039c900048080001f3af5c0806208055b1000674800a08169e10004f8801e08002ef17358c8002080006508001cf073989001882d4e8025208056f300037c844e080008308000c750179902605b29280108716b1800a20800c5f010dfc80403613a400360815a51000f48801e081780d0013148002082dddf0005488030080016100e8788030085e23700002880340803a6303c9f0802008690ef0001f0800a0ccef4003601fad0000c08000e3080040900fac900260800cb9005e3c801633ae00002c0b2a780040080026501417880740a2340000608008051f915480b2197bb00066059a24022a04073002220802f11002b34816008657d10000248002,
  0x4d742c004207c260004a14469400460336c00024514158003c061200000608000ef08001b1028e5500260808065015a58804603d5b40056080177b152b30800a272a84002c0803c3500e404802e080006d1eea48804249461c0036080015d00d2a88006b77c74004a080476f000878808e1ec8dc00120803ba705d9d88036407f9401640cc3ec017408005153ebafc819c027384011608152210010b8801c0806a003d4382bb80034080033b0127508036080110b0998948014200a34019008013ff00e37c801e08038c900372080360800955127e6c80145cc8ac0016081594d000960800e088a10d000034801e0e8d180018083125b000178800a0801c3d000c9c8042081e22f0009c080500802c590081a0804c0800305005b68802a1d150400501ed18c00c6081e5cb000b6881ae080c4d300012c801e08010fd2c529080a8080017f00e9a0816a08001a30146a48186,
  0x5fe48400660800647011740801e0816b410000ec801608004b10f41e8800e083a5c004808023f9032014801e12caf000121d048c000c0884b4000c029a9400c002c764001c080aa71000eac8120080fd310005dc80202c542c00463b40a800020800061080044f044e4d001008181c008a080014b04c1a0800e06b96c000c065e6c00641cd2ec004411e04c002e0800ed104bcc0806008107d100018080620807e47000b9c804808004431dcb0c801c0800b8d0612fc80020808ca70001d08090080142f0080908060080189b25a1d080060801fe709ecb4806408043e700ad34809e19120000189fd870001e0800827002824809c22352c009c08016e1025b1c8096080520900360881aa08ec87b00001483540c3c04006a137f58001e9ce2d4000e186470003405f9e800240212a00002080b03f0088ac80960805261013c7080340803f7d00e5f88012,
  0xfaad401360800b7b0537c0802008fc00001e080025f014014801608002a100a2d880265d5264002a08073bd0009088028477108000665a99c0020080136700cbd480400850bc00600807e2b0003fc80c8d99a2c000408010c9005874806c76dcdc006e125690060401cb18001e08004cf025a6480500837b070002fc8010080025f029a3c80c211427801605a05e800561e23140016080348b004ad080380801afb02f240800608010b10a14ac8004080e8a9004e3c8024081561f000354801a089e4b900005080280ad160000e47c8340046080062302d288800e080025102332c80c408016e5011004801e080098902d19880380802e5b00a8988018083c79f0004a8801e441ff400ee08024850b9e20802a08000e302928c803012a2e4006c08002c57a1bc480de0802d3b0011b880426a10c400d80800581080074b00309d055e087469f00004880ea08000bf03ae0c801402f5ac0030,
  0x800053162c54804a08c6355000020801c06c5b8004e0801efd023d0c804e08001850814b0800e09dbc40556080d7450003a8800601f7c4007e031560000e08009eb0c88048024058ad4000a081db6f00025880126145d401260801b7f003258805cb85f4000820800a13005d248038a61864003006fd840048080059f062e9480665c4bb000de06ea040100682d4c002c080599901163c805804d3940042664e1800d808c146f0000188072080bb2d00098483b00801da70ddec4800a0800f310bebc0800808106430005508004080007f0394c8800603474c00500802b99007e7c800a021138000e069644001e1b3c7000060242d4004608001b70cd848808493def0000c726df800380591c8003c0802abb009b5080640bb2d80392081da7d001024822c01d7cc000e029470003c0d5dd8001c9c6de0001a,
  0x3e44806b4080c8570001208060080aee5001aa0802c23eb880018084356500006880580800185080032900c0a90030081092b000108800208016d317e3b480480800b6f0019048016080023b018a08801808ecd9500001880ba080070929bc2c803c0800a9f05459480180272dc00c821bc2400060af760003008002cf005e408024057a18003c080b71d000800801e08005f300d864801e0809f890002d8800a133a7c00028ad9f0004036a6b0000837d3600010442bc000b00806c9b000260818c37cfa800180ff15800240800c41066cb080341342680222086ddc50000fc821e08000670715e880ca080da1d0001ec801a935a200124080017b4ee8c8803e0c87ac004c02b19400140803d73057d84802a0802bcd06c278802802adc8002c5d3ca00042080295d00853480ac09a53c019a083131b0001d08066028edc00580a6fec001e08036350005588012,
  0x805b4b00abd880140805e0d00d7e080541ba138001e0d16ec00180809f43000724800a8954e80038082376b0011c880160401640134ad176c002a080102b032960800c300ff8003aa1e71c00140806661000e248040218034001a08000d3080011b010c4900d608016450048fc80320800557026848809462dc00004405d458010c080663b000660811007e2c00082080ebed0004ec81b80b61d4042c080035f08bba4804cb276ac000808092c000a0801297098fb8800c08045ad019020801e274e54008a052dd0000c1d899800120804445000bdc8024080055700bb5c80660800551cb7f00803e0915453000044802ea650d80074312940007c0e52d8005cd2e29000460802333048d8c80261fc8580004080e3d1000cf0801408168df0023988024080048101b8c080220802b13000534807404550c002a08008c301f540800a252eac0192,
  0x80023b01e078803c080bf5f0005a0804e03876c0048080082701046480021004b0001e063cac0010099a440038082533d0004dc8006080083f0020a880120c749c009008026c303ee348006080024b080033d019fa900842c3bc00036080410901c754802875ee2c0030063c3c01104f11c4059e1d8f98005008784070000688064080003b203e2080b008000a3329e0080ae08a38c00dc32793c0020080099b341b0480180803f7d00426480360c83b000526776c400300808d5b0001d48066087a5f10000c08036080037700b6348006083ae1f00004880300b59f8002a08008511e0b34802408164ad0011948008082b71700007c800a08000717d4108800e09bb3c0012109f78000a12a494009003848400060803ee102c448800e029f24002e08013af059d30804804932001ec8333e80422c03de4012a08005ab271230804e080493d00806481e6,
  0x8152bf003528803612849c002a080020b009fd8800e0817ca10014bc80241258f4009408046cf0261fc800608002e338cd008030049ce000380a19b0001008001f70618908072080127d00501c80b40801b4f02a78c804a08003f5018530801c08000ad08003e5026d1900b608a31bd00002c80f0082b2b30005fc831c08003f116fa7c81f403d1ec005e083a0fd000090824208017d510228c808a15e108004808000bf080049d032ed9001c080139f14d210804808079b100096080503e65c0002a0803659000814801c080470f028104802a0801741020d60801210000116682bc802c080a82b00443c80460f5e9800540c0f90001a9da324004608002950453f0808c0e3fd8001877eee80016bb0a94002008005cf1302bc8024087860b0000a48006081568b00105880121dc0fc010c08349790005dc81c208000e99850f88192080052f0094a4833602af4801281f484800b408002391ad1a08046080a907000bf4801e,
  0x82aa3d000478802a1d513c001e01ca980004080f40d000330803808000b31325e0803c080e12900011880ca081794d00084c80fc088f76700006c808c15a334004208002dd00cbc080e8297f9005b4dbadc800480802ce905fba880120807d75001354806608017cb01521880060803235029b6c80700800305364a7c807e3dcfe0001a1a81bc00223b8158000606315c008a53b15800da0801a6b014294801c08a894007208022db06f76880240800065113df0802a08002bd00ede4803e0802d61007ca0802a0755cc001c0805c7d0003e480306a0d4c0032344270007c08003d103a4e8801417b690001c8123b8002621be0c007c3dc98c01760800a3d00401882ac0c9f10036c237808004c08004cd1f2d8080620802f510030dc8030080078d0b2ad48036080232903f6d0802e080063d01c6ec805a08093f70032a0801e0802ac502745c80661427e800c0,
  0x321b0000760801f910094ec803802d04400164bf61800120800dfd16af7c808408000470345e4822e020d3001b24e3f5c035e09d470003c0830a91000318800818476800d808019a907b6b8802808009350089288050080e80f000218801e380aec002a08008bd07cdf88028080003b08000491bfbe9004808372c5000108801a021a5400540801db30010ac80760831ee50002d0802008001c1014570802803ada000322d133400f06d4bfc00420803e1d0005f88016080023b05ad5c8008080061f00ae4480160800ab501725080900800925017790801405f4c8018403bca000c631923c065408001cd02ad148144080aa8d007dc4801a08dc7a10000508066423a54000c09f8840006080ca6900028080180892e7500007080360be28c00460801ebb010908807808001370bac7880680cddc8000c515980004e10000a306ee34804c0803be1000a7480181fd8d4001a,
  0x6cffc00440f464c00780800823002f8c801608015671c2f78801408027b3009560805a080009701c28c80488fc29c005208029030044288120068d7800b00800f17022e08816c182340000202cf4400100800acf015c8481d608006537e851083b8085b00001a3d583c005e0801a11014e50803008003c7080058f00ab910008088d42b000020802808003050054308096080035f15b8bc802c0822d51000dcc802810000257882a480b61a1910003c02a988005a080024b03e82480880a72ec008a0800e8f009540805601e55c006a0ac4400014080ff0d0004888028db9e5800aa08005950056a480761e7f98016e08d6cb700005483620801a8700da4880585b17a800cc3caf20011006f28000780980500256080147100455480140825aef00011c8012080006708007730273590016083b3f90005ac8006084b45d000060800e0800269057eb4801e021f08006c08291370002308018,
  0x66d480006080062f1e9ca480460800abd9eebc0809008007510167a08006303aa4013a08001af00f2208154080083fbcb06881e8436ce800c0035c98000a080139300bc64810a0800035109a00801809645190000108058100001f7660e080500800fa701d7808288080011903d810801821de40003608012c109ae8c8064071274000c0801af30b115c801e08000b3029ec8800808c36800880801003487ed880120de834007808009e3244e84806c080acf100396c817c0802a5f00116c803608221d1000f8881a269ef6401fe080023907477880e69a154c001c025fbc0018051bac0006213e28001e0edc9c00120750d8003e101a940046210a200008025f90001e1189e402f2080077300ec1081160800c6100f1cc802808000e3042c0c803c08015bb0233ac806208018f50024388022080164f03fdbc80b6a31e2800180335080004080007f0b4db08012,
  0x1f6140038008001cf01a2c0809649945400040464f40008080489700749c8046088671700009082b4080018d03dbe880420d3d24007202212000220b5d94019a0804f09000608800408000e9011e208026037dd400040800fd303ddf4801803606c004a080085f015268802a0ee834002e4e7578017a0800ce300869480180e186400bc0ce054005258e3d8000c080a49b0009008044080029501aeb88046019dc400bc02167401ccc98c7c008608058d5000350807608148c30000e4801a0802653047c90800c08001bb1c2b18801c1bcc6000060800cbb0041c48026232168003407326000740291f8000c032420000a0f1a64005a0805c87006948808a08058ab00c9cc838c07009c003c0272fc002a080016f08001e702ed61003408008511cc7e8805a080013792229c800609bdd9f000018809008055b700088880020ada4c001e,
  0x800425883a748076199f98008608508ab00019c80780572b400a80803b1100076c81f8080545f0013dc8010080134300120c80a8082aca300024c803e08000c1080029511c47100ac0944b80038080ba410043d88016080001f0b8ca48050081895f0003d480e4887d64007c08025cd01659c80a8910adc0002908e88030c0800c89082750803008044c90509b0800a08001a5212d0c808611da10002408012cd00c238800a0800779142b0c80800293b400100b2914002408001b7712c44803203c4d8000a0803a63000744801831cd1c0012026b200024080178d006438804830e8c8001208025f700659480b60802d1d000668829e0ca1ac013e084f93700018080d4080022342a888803a2746bc00380800c4108914c805a029ec0006c080036d2dc98880940800071025440804832bb90000804bfa0004008000bf220da0802c024b1800280800edb1cba98802c01a0200070,
  0x30a87c0118b1af4400900804f63007d4c816e08156f5000c30808a0801979000a44812608028670236d082a808001a3116a8080b262046c002ab24d180024080009d03678080720c9834002001b3d4007808ada2900001c802e080067f012b108014080010708001c902fd2900300800cb90a2bd880720801d23000ae4805a0800d8d006fb08094080051b04f3088080080630500918880180788c80100080010f015048806e691e2c00060800923013030802208c21d900006c80fe080006177c89080ee0800fef1cdb448248086b0810000c48022019d4000200800869617380801815553000060196cc001e088131f00011880547cdae00046080a1ad00786c80d8313f44001808016a90192b481620803d001e604371c0132080206302df00807a0800b65002524815a06a0f80060267dc800080215c8002a02cef4001cb052cc009e0800b150017c080124d9fe4000c,
  0x2ac1c400f004e6a40028080259301bc848002080521f00c08080300801ca50386608022d8456c0002080346300401880220f4eb400240a55ac0018080010f080017b1b17c5001e080024b009d20800c080417b01e9d8802008000fb96150880640c99c001fa08007eb1127ec807e080bd3500383080be3640ec006e083d841000098800a0800de5065a0c8006081167d001f688002d6a734000c01a4bc0112080543500172881b2081230b00014c84ae08000df5e03f880200802ec30017f8805a0800e9500130c808e075c48001e08017e915285c801e022e9000c6096bc4d0000248044092eb400f008023ad00e344800c080a985000254803a320af0003608035b70096e4801a080135d0066d0805e03590400aa0802f6f0094a080ae44d93400424472c00022087260b0000cc80201bf56c003408041f901ddb480060230e8003608035e700822c804808028db0035f4803008274a500006c8008,
  0x803bcb003f90808068015001f88b22000036081081700073c803407c95c001e08017d50725108078080004f753000803c0800959020328805a03e79c000c08002c500a47c805004aedc003008007bb0051f480b408002510800923006d25002808045a30006cc807a0199d0010e0805c6f001b348024080a5530069a480103a592400561086a000760251f4010a080224f001e2083101056c00018459510001a08001af120b3c80fc080100f00215c801c08002cf084dec807208006850234a8806605f40c00a861800c0222080139d02f688800e1f3da4003c0807cdb00815c81020806073012a70801c0800529002c28807e0800a21003aa4804a080a02100f0e880340801139272220800818fbb000ac08000d3016c388020449308007054bfe80164080a64b0025d083100800bdd014d30800e08011ef0065b4800a0802f270856808018081b0e50014d08050080954b010e1080240e9ca8005a,
  0x804b0d0064b4807c093e15500000c804e3b4bd0005a080dcf900048c802019aedc002e2800003a6f860803608003fb081e94822a02b8a003b208066b9000324801a08040a3014f78800408001d33e5740801408023950015e8801c37c1a0001e028d4c0006021888002a174594003c0804b850039e4803c0800af10b4c6c80360209e8003002ab58002a08062fb00af448042022dd0002c0257f8001836bcc8024608004070053fc83540bc1340016080050b6ff558802c11bcd0007c0e6e68006003b8c8004a08000c56933bc801e5123a8003a12a50c00480800805003bdc802a08001c10f4cb0806c070cc800f808001cf3d2bd880c608030a900235480ca08006cd0025f8813e1902fc00ce029ff000a6035cdc00ae5b4cb80044080440b00b8a0804608001750cf8f4806208011a71d4890807683b98c019408055d90042348046,
  0x344e4007e080277f000e988064307fb001ee037cf4005a080009752162085320800d2d1de074802c0802fdb00545c800a026a30000608000b308000c7021f55005085d86c003408237ef00099c8054bf94b400325c551000240803d7b05f16880342a9e4000a2100015b146544800e098a26b000020800c230258002808001910651a8817c08009851987008096082d7330006f481125cf190008a08004250c9e4c80060803b11001230800296fe2400460800011080003d10c201004408306a9000088801e4fd17c002801cecc007a72503800e80800f6702182880ba58b51c057879a6fc00220804a6b01de8080420279b400ec64bcbc00300bbd6c01a40801d7d0212ec802a0807e550124b8808808180130007f880b608018d70177bc801c100001f08000892475fd40260800df3014518802e19176c00604c3ca4002c08025e1005404802e36b20800080afcd800a2,
  0x778ea0001c08002c501c968c030075738004a0802303000ecc8006211e9800180a8fd0f000008800608006f7192db4802208096fd009408801408ec55500004080640a3248011407deb002f608161f90002a48192080026b00ba40801608063b300339c802408019a900ed3c8018620cac00020809133000278804c711600003602d66c001e69fc48001808003b31b097880540a2180007a6a3d74009a04fab8008608011f50965d4802a08427c900036880060800bcb00dbec8096080249b0076c0803008001f706a460819e099f4401d8493a4c04101d2f9400402da044002a0800b23003480800c08dd08000808007e10040d8801c08016f9004e60807408002cf08005e700707900105575f800780824f9b000d988104187d60000c080319f045b48804c08005031a7c90809808009ef047cc080160800ef92b6b9c80020805a670010d08078962020002203b8740014,
  0xcb084007c08148df00186c800881c94c002a058148000a08029a100063c80300808717006ec4801408001b7057c34801608030a90011a0804ad6703c0024080042d0afa6c80a020fd6c01fa0800581029770804608006d906ab6c8120025d9401b046ca1c0032025940003a022d7c0014080189d001fe4809a085d10015e14b60c0088080029308002c50380950138080889300f4ec80ea080183b0013e080c608002650ec0ac800c094b58900000c8032081ce7f0012688012b4fd1c003c08017f50732ac801e05d100000c0f4618002872c5e8001a0800f590076ac80120800b5702084081680800761006350815608048010350d481ae1796e801ca080296f0059e4801608001af0106f880a208007b500e55c80d80800ad902313c81b8caae94000608094c3000c6880403041b8001e0802e0307c76480e6025c70005224e154006c080008308000895a9e1d00fc124bfc000e,
  0x8012c1029970803808f480005437e518003c0800fa100ce2080c408003979ec7a8801808001d308002bd0388f900060800b7b00a62c800e08017410392808006080010f2c17e4801608000fb080022302fc290006094835100000c80240a1a47500000c80062f6e08004408015430d1aa080dc22e0a800b4088ec0016e26be24006e082b5c10002c8815a3987e40080080474b002464814e08006a121ad28814c0801ef700a760805e0355140014087e1d30000ac807c080c827006b348168080065b00a3ec804e0800517007ff8813808392ff000138800c08004251b9ab0800e077adc001e08011590c8bd8800c68bbe00004a4db280026073a6c00780bc1dc00c00800a9f00622481d21234c8002008040eb012248803c02ca40001e0814dcd0000f480522881200132080009708000fb0f59c500f2bc483802c2080aa1500240c809808018d11890d48012080029513c340802865a69000aa08032b30032a4800c,
  0x1f6bc000808004a301fdbc800c2e79bc0144024d54001c02c67c001208001df07f350801e080281f00201c80ae08008c3008508804207f74c002061dcfc006a0807b1d005760810a039c1400d00f4764019208045310004c8806e1c4df40166080060747fee08032080244100374c80d2080120d0018588042080032b5b2134801609ae4801f4082439d00104082b60817d4700078c80365d2868002a56e62c0002021ef0004208006fd007d54801e080075500691080520800029080015b913b250050080cd1500053c804e1c12d00006082f5010000a480040802479010bcc803c08370c700063c80d409da4400404583f4000608001b10384f08012022314002a08003d75106a880680809e2d00083880a8080341b053b4883d20803a8700dafc801c08006470260f480920801f4b05fa58805e096a11f00002480c20800c9100332882ee0800dab006d6c80c41fed740006080080f0036a8803c,
  0xf7384008e080013d015ae080f0025bc0000e0801aa700f944801e080078b01d39880240325a0000a08057010006cc804a025928003a080025f237264800608c3f2b000018801e0800199012144809208005770aaa0880780cba380004087e5110001208024022f680018082989d000738805408034e1005e80801e0800a3102121c806205c08000040841680012199e24003c100494006255b388003008015170816688096a385e4014a10df1803ea080051702948c80160987180078107f880122640934010c080247d000a8c804e07b4500086b72234004208096a7000880802a2312d400040800067050f948114032e74001e0800a210adac08048080062f09c6908008081a3f30004608022080050b08afe4801236af980038081a70d00056881ea848acc014c080009508007eb02623d0058080059f02da44800237f02800400800b2d9eb8d88006,
  0x8029a702fe2c80180909da5000024800608000899d6188800c044a90006e2a848c00d0039d1400260747b80006348be400760bc130035c08010e705e028801c080010d0691e0808c08177a7000668800a2e2e940032083f685000230800a0803c1100cef4802a047088010e43d754001a08360d1000418804652a22c000c080beb10074048002080480b006e30803c035678001e02108c00420808957000d58804c081116d0022e080ba183594002a7a7d38007e081120d003324810e080017b3b5440811a080026b08006c5005b2d016808002f908190c805c081b25300068c800c080611300025c806a080015d05368880b6080f0ad00023c807e08001910549508244080028d6627d880cea68f140006080089b088400802a080493700191c800609b02000b8080722f0003f0809e08042cb00501481e4171a14001e0816a090018f0803019ef30003c08009070c85088150080034715dc98815e,
  0x80033d030a9880a216da540192081d50f000f90800e080166f015dcc80ae08005bf033868804c0801aa70009c080d80345f00014137408044208003b300599480fe0a7278001008098e30027188024150180002c08d7beb00003880180805ba30101d880100801b470e386880240800b6518b73080c8080016f08001fd054b01001e058c6400460826fc300007880300680b8005001a90800c408116ad00015082882818e00092080020902e6cc803c1d093c00420859acb000080801c4f59d8001e1555d40006080cb35002400805a0800eb90178bc802001b094002808443b90000b4805a084a080156080360700045c82280800ad9002f04803208072ef01b368802e08018b3033fcc806c08314d100026480a424577400060d23e000820a271ef00000c800206da38001e0814d73001bbc80120eae0800bac10acc003a08028df013a70807a0830b8f00004c843e080017f080032b0272e100be,
  0x96796400420823e800180800b9b00c2c8800408008410cd350804a2ca464001c08091c90008ac800804ce5c00960827ed7000068800a0800ab5aea7dc804a07628000e825b090024ca0654805840806d27006d9080d008000a708002571807b1001e080048108004e1006bc5001a08002f501030080100805cd1002460801a08001df0105f4801e5c0e9000040808eaf00ac68800e08265fd0001fc805a18d3880036083a7b300007c81663be3e0004e0a3bb4000c417684005a027858002c2c1f20007e0811e91000974801e080201d0010b8803402d300026c0808ce30020d885ac95e690001c01fcf8001aa43f5c002e649ab80006080cc190061448008081e7e100083c801808016eb003e3c802e080014b02412080360266ac000c080138b011154803c8f745c002c02b31c00164d4360006e0800d3d015a548136229188009e93daec0052,
  0x6717c00600800f4700248480980800e5766970c800a08b147900007880360800a7f002604802c44f3fc006a3d6a700044081a62f0006f888400875f37000098801808019ab00095880160803ffd000b7c8020ae009400302469f4001e080460900091080040801d8902bf688024022ce0001e0800ac11d964c8032080013d080023900c441000447ebd8003008005512b1328801a058654008252fb6000720800a490035f48024327c84002c02917c007e1c616000040803ed70037f8801a080ecb9002f9c804c01aeec00d8a5909c004aa6f918011e33f5f4012c0b0bbc02520f0570017a080a9a30003b480140812fc10007dc81fc080162503a85480620a9a61d000008802a0806f0d00026c80040806ebd0006b4806810e65c0078260b34000a0809c4d000fd88086082cc5d000364804c08047ed01080c80060820239000378806016ec48002058c3880156,
  0x7b49c000a0800617027c30801201e6b4004e0802b6f00a41080187aece00074192b48001c0806109000a8080540b13a8002a080dccf000444835c080454901d26480d608001af080032b0145e1008c0800bdd007c4880400500b80062d7797c003008078d3001b5c801e0393f800840831469000820801e08036af01570c805208000fb38d6c080420800089026004803e082e5e9000140828c1888f800300800071076ea880120810213004a64803e06105800580800c5b17e518801a0802a8b01540480060803bc300453880220841e370002ac827e1ec2980070047d4800920804aef002c2480280819b170004ec82ca080ae4f0001508036080067f10965c801e0526680140186f38001e080277f0733f4800c02d6f4001e08025310007a8803410479000800801349003d90808a4d95dc0082080371b006468800c21da400002992984001e0885f6f00008080a2080013301ac248058,
  0x80088301fc5c800c08070c700032480561577f801687fcb9800700805e2d0151f881e848f7e803ea080258d01cbc480ac056f34001e0f126000061069740042080cd81000150803c0800071222fa880140805fa1002b1080a80800b890015a0800a08008ad003aa4800c0807d77008f1c801408017f31fa3bc805e0851737000090810a080163d00577c804008005e700338482360808e7900d150804e2ef3fc002803c2ac005a553950004403a6d8001c080059f00ec10809008136bd002f70808a100001745d8b48072d4a1c8000689a954009e0c5890055009f87000320308b4001e08003fb80aa10801e083d08500005c806008006fb1ffc24801e0806ddb001508803c122f200018040d9000045a4938001a08000fb08004c101bc0500d82fc38c013c4a17bc001e080022d0a2f308012414d14003e0b7f70000c0801ca500bfd8812c080100300c8c081ce,
  0x455440016168eb800260bcc77b00000480120802983002eb880fc8a02900048054260001e080188f002194800a06ec10000604752c002c08031990006d4800a08012af317118805a080059f48d47c8032a84280001e080e57500505c816644ae880014dbcf70003408009250e7fd8807208051a30097ec8002149b00000c080c31700026880820801b7300087c80de080458f00094880440800089078ce0807009a8c0006e04ccb400240b1bd402ce1c560004aab09cac008a080004f080006d1bbc2900140806065000410807208093a70009ac801c08267790001448014083fab700004c800c081ace1001e7c801808008e90034cc80546aa5b40066dbc710007e35497c004e08001cd080035b01b8490028080137b037d88802a58d8740002080205f03b690800a08186430002f4800601cad000423d6464002c080034705b66480e808016e1028adc80f209ba80003a,
  0x23b50006603735c000e080801d0079e88018084711d0000f880369ca2a401ba0801f9102b0c882f4080af430002d0800c40ea080020081d429001348805a080545301af14802e0800067080010d07474900e45783a0000e081ac5d00064c8030080317f061364803c2bd57c000c0366bc004608001f308003970183d90038080529d00050880100800fbb012678821208023ad00091481aa90efc000be080009d08001390191f501ee08293d1000c38811208094c300dc4481ee08097cd000bd880f60983a4004003ceac002a01a7780018080d9d3000c7880200390f8000c0890a4f00002080160808ba900048c800680eff800c243988c001007f044004e070cf8001e0eae1c002c160ba4001e375178001c85caa0010408058bd000b6883ca08517150001a4800c08004070e006480bc037b7c0054bd788c00761012e0021c0807e7900118881be01f72c0054,
  0x803a15014fd0803e0805675003c1c806c08290870009f48006026f50009008029e306ad90801c080bd170002588020080028708009a90063f900d2906efc001c080276b0032dc80145e60b4009605da48004008c8c7700001882160da2bc003e08038c5024220802841d570003c080001f5a55c8802a05502c002019eab40100080110b00120c80140801807056414800c087ee4003408000b303a044801a08000d3247318800401d3a000440fbbd8000a6cf99c00320ca3600010021b4000e0080336700110082aa019d4c0038100001fb5276480a202a9f800a809ba28001c080018502f25080065bb0cc003605b578000c0800445003de0829616067c02ce0866683000078802005fdc8000a0747b4006208004d5c67000803c08024df007eb8801618eb2c009c31c6ec00200810a1100114480166611b8000808028bd00c418801c,
  0x80018d048ed081e2080462701f7bc80460802e250116a0806c080346d0014b884080804e170079f8803c080003508000bf045781001e29475c000608003a101fe7880c8081e413000118802a0800e6b0d493c80f00805a5b00079c80700800e091596fc8050080276d0113748076082452d000318802659c32400720b26873000008802e08003770092f4808c0839ddb000424808a08020b9001c908048225ec0000497e498001208104f900492c8002080061f223e50801cb3f0580038080b3770001a8809008115f10026c8800c081ba1500025081c82de1a0024c158a98029a0d223c0078131e340028955ee400621823300196711264002408004ff007e6c800680c730002c0800233039068800ab2d544003003059400080800dff01714c804608002a514d4f8801421dcc0000a0828fc003c04b3fc00aa0c2ce0004008004c104a5e080e4080078d1d9ec881a60800a85007acc84ae,
  0x8009ef8736648042057aa800224f638c013e373ed80272081e54004008024df0009b481020800e6b3a6b00819207517400140802e3f032a44801e1d25c80010746898000e088f4610000748016080036d00d590800e080cc0d00136c805a080560b02aa40806a080026501f59c80e6060aa000fa0840b77000054801a07ea1800701b130801744705b00086123884001808004bd3eaf048030080033d05bdec80660885a3b00009880e8080152b12d18883ba084dca50003cc80660802a2f001c98800e0fd45c00b405d4fc00400800e2f0014f4805408092a1008bbc8024155094007a0800371004e70808e55a70c00080c90a4007008f9f4000208001250ac7c080ea080aeb900040481560ba2c0010608111df003144803c08002591aa7448044054a9c00667271980046035db40032cea0880006080065b0030f480061d13e00058,
  0x6f630006c080004703c01880f008960250000188140162ef8006411925000b00407f00396044b3c000a28167000d40800841bf4ab8805e093b30b00000c802c08002d7473e9c809c04516c00828e5978000c045600003207ac24019c08002770060e4801e1e3d98001a080090705077c80226f6cf000a8592c2000320f6ff400281bc63c006e0800397004c90800c0800fd132b198805808005d102b81880b456982000e609badc013008009550074c4804e082c431000318802408000d304d610806008099e5001ad0801860eca000982bd770001608007cd00638480420207c0001e080223100068482dc081cb73001d4c80b60801d99001de0813c96c948018608032150009cc80cc61a28c001a052f10001e0279a4006a042f00002c08045bb0040288024020a20003006d400002408002e3251b588006,
  0x803899000bdc803e08000a708001a5029ef101361301dc00360667c80012082cab9000054801a0fd9000060086f0cb00004080420800133080017f025635008a080033d12d46881cc08001196f3390807a080e125000c44804816def400065621800196021654001a90cc200018053a50002e08038e300d23c80360549a8003808014b1046d9882aa080026b367c74801a080055102b5b080481932a000040801517245d48807e0b868c005c02857c00342927f400444f9d9c003008007c9001fcc803a0801709012ba0800e074c8c000c080091d05e0fc80763ca200030e081c70b00139480720816465000100807e08000e508001a3012e9d00120805fd50015208034080c3c70020e880080484480058039a08002aa80ccc0030080094303e54480369affc800780d1b0800065c3ab400a40ac26400460806b950100988030d419d801340801835000a008028,
  0x81857d0001188018414418005a0337e4003c10000b51603f480040802627014c4c8156043c38002008798cd000088800c042490005e080025704cecc8014080085f240e9c803c477a240216d079a803960847d67000064801c08211190000cc800c08001af81081c800c0801e07018c84804204893000aaa7f3a4004608271b700015082ae2aa73c00601c7104005401ae7c001e080148d002c30800a5f531400420805b2b01f6f8805008025010462f88064080193317d63080020cf004006003082400520888d8002c08669000540808495003b0880340800a6300348080905905e0003008002571b3900800845f650025608000896f76148042080125f00204080961000011c98f64818c080116f004b3c803c08092d700b9648062030040001808003ad00c6b0800ac29544002608e69b10000508028100000bc72ea0806c0f583802de08006a303c52c8010,
  0x260bcc0048080073730794c803a08002cf049f3880140816b1f0003e0807e08009595d6674811832ef1400540578f4027c7b300c00060806e8901e52881ca080236b03cd54800a088cc410001208020130e20003c08023d504b93880280febc8000c66de00001e083b09f00054c8026081d417001568802a080009d01bb9c81c81acfcc0348080048b6abe74809a047b50000c048768001a080387101340c8034080b08d00606c80140802b1300191c80de080116f00312880100802ba90028c88002081d86d0001b4807808004c70babcc80300804b3b00058c8106081523300148880a2aae56c010e0803037017028809c08031f700c120800813829000040800fd30022c8801e081f47700018c801a083070d000a4880de08002a5059f24832e080163d029580812608001010800161017f9502520f49b0005a12df5c0032080004708001c104c4a9001c320640000c3c31c800500800c731b4a3880120807edf00035c8096,
  0x800b2902ddc8802401d01000480803d91030a80805603dd84000a0800565005f40807a09dbac019289c79803700801e4f008538842c0800277048d508018080307d000fc080140a8a1800360803f0b00095c804c080298708025c80a40807e0100031c80780803dab00171480340801387028a64801890a4c40024080074b00b2d48002043028003a54603c0008080026523d5248016080015b0dcc0880300643f800360b970c00747927cc00420800c95002150801c110bf8017a1371e4007a08000c5016b1080301310f0001e1000013daca64800c085b0cf00002c803c080a223000a5480ba04f03004021e016c0190080011b035244800e08083b1000250803408001330144d8802cb95d50001e38fc2400dc34ad9c00740800a3d01381c8036b7a08800040801877002400802a2f06ac0030080187f13d3048054086339700011480ba055ad00032,
  0xfadfc01c2749f00021602b54c00400dba140072080043f01335080781c3f8000b02966e0003630fddc020e08004ebae00a8810408002c523f5708066221b7c00b854498c001810ab5c000e09974800520800d2b08eac4805406de6c003c961884006e2dd258007c08014e30a4a3080ba0800af3007f2c80422b81380044020fb00006084541500004c800c08001f308922480580b90f40038041234000608023290ee16080940d618800900807dcb004ff88042b539bc006e08a2203000088808e08005e701917c812c2d2ea401a6080069d022238849e080783500c57480223c5bf8001a1f5c6400100eaccc0084074e5c0156ae243000269bba0c000c104144000608006530391c0802a0812d730002a4803a08002b358d1a8806241551c000c08285a70007e4801e05db600004,
  0x8004ebdb86048014082248100113c809a2016c000360715a400240aed2c002415162c005608017bf00d6d880a23794b401aa0805e1b000800801601c67400180804ccd002d6c80ae080d195000858801a080152900119c80b208000e508002a5016d1100060800259016b5480c011bc14011c081ef8b00040480dc0801db70024fc80d8080006508001d338cebd00327aa6200016080430f00582c8008d8836c001c08126050000fc8048080020907a3648086afbbf000040800e6b0059e8802a02e7340054c7b42c003c747b6400180de7d4007223f580003203a06c01fc0854b510001a481f40800a630444448070182c6400147fb4dc0024080819d00074c80f608002ab23e900804e0b20dc0010048f24001e085b480054080018d2233e0c06008183f5002220812641a8dc00481e473400e4193b6c002408052130222fc802c9a78b4006c,
  0x813ad7001b508034772218005008036bb0013488006080121f00175c801e080080f02666080ca1c83e4007e027a50006e088e4c006a0bcbe002c40800c0b0d76888198232878037208001070bdb7c802608037c9002a5880306603f80018080a6ff000e18801e08008e9322ce48012084488d00020880300800a4900450880ba080050b0056bc807c0967a1100002480540800a7f00363c8024080a8290002dc8032cbade800361257f4002e080223901eba080020418ac000c0c57dc0024080486b004d2c807e0a3900001805ba50003404cba80086080184900655c801e080490d003d60804e556924004608012b50063788110083ff80148080ce93000df8808c0693b0001614910c001a080766300055080a80801ddb0230808022a447d400624e47380138080065503b88880a2080064d059144845c1f40b4005a082e4d50004888040080283f041868801e,
  0x7a8e0000c082688d0006a880089bb048004205269c00ac08000b5034b84808608038b70528d0805e06b49c05bab9a1a0014e0809b6f000774807e0ddc88000e084ec1d00011c8096080075100d58080287c5a5001ce0800761004e0c808c0800071080045d05e9ad00041503e4001208013930f05d0800c097245f000018801a044fd40028170a0c002c0831319000274800a080144d276a08801e0802d4305f6c48014109ffc00300800c9d00ee4c801e0800377008ca8801c08000591efe1080264b480400160800ec30cfa0880500822d0f0005788066763484008a0806a2b019ac880780800463d479e883ba0802683069994840cc25a4c00020800d010fe4f8802a87172c00222cfa00002408029bf00145880b44b2310001205055c001e324b70002409cd85500001881440325e0017c501008001602dcfc000e7e1de00004139ba80014,
  0x8d90e000703762c0008401c1e800060815d4900057c80960801d71000a80803606942c01880bf782b000004857c080467b025ad4801e0804a81016130801e5f2d2c001608000290800427110f590018080052928a9588074080013d283cf0808e108c84008a080067f03d860810e05bb6c0098081719500019c80160927c6f000018801e2adc14002c593bf400ea0800b6f0faac080100805ea5000420801a01f684001222479800103bf3880032080043f00b97480a20800e57020300809a02064c01340805b2b0119bc80a80264bc02140acac402f6065e00001c0802173041838803c1b015000c83d10c0002208162d9000174807e0800ffb07488080844a8b48005c0dd6c0000c0800167039898800a0280d4000e0800fb543fa388048080322908ff988016080160f084f84806c080632f00173480140800833001d24802208000670ddf58800e080074b052eec805e,
  0x9632a7000014800c0227d4001e14b618002e081260d00045c800e08006bb005ba08028080427d004ad082580805c0f0055e0808a0dc1f400ae0800ceb0284d08026437adc012a04335002ac080c437003bb8804a08109d50005bc801e08003f1015cf8807e09ddfc000608000ef142120800428387800380800f9504440880180755380004080351702dd5080f2081423d0023b4801201a258002e08bb3b5000054801803018c005a1734a8000c511530001808003a10052e080080c1810005208041f903f32480320804f630081f880720dd96c0004066e4c0170080fd970001cc82b608006df078d50828a080158311c744802408002c5042d24802a6f4060003ca4541800d0468d68003208008530062848046080d2fb00043880a80804c33003198809208001cf022ef4804208003050078a08030150e80003408000e90110588026080c8ef000994809007fa240006,
  0x822da700065480a2080005935c77880aa08001a31d1364800a6179a000ba03cdec00780801e4f00482480060635d00086081af8d00025c8018080f79f00073c8028348264000c08e869700006c8026080169321bf80800c08007ed0144c88024082a0b90000a081440800cbb001bb88168080080f03e2e88072080a2b300784481aa0800a130045d0838a08032f900076c81480e6394001e091ef0002c1c067800100800b151ee2f880480801915001608801467fe80000c25c6a80070080222b13333881b80a95fc900000881260800773016654802e0801a17068f7080306b43f0001e08002330a25c48038033ac4004608001010340c8802a0f2ea400e46f9d2c00c008000659c291c80200f2e8400640800b03012ccc800801f8c400360814ce70000f8825c0806fd700fc008038b3ae500064080037300844880600800cb9017fe8802a0801c09014c6480060800841017508800c0826cef0000f08032,
  0xba5b8004e0800aedc6d62c800e080976f002000803a06b5bc001e080028302427081ca080993d008824813208c338028e20c234005e12ac80009c05bde8007a081ede100008c8012080085f0d4870804c080143302095880061b83ac003c0802069040fec80a2080036d07cc5080260fe344000a0800d8b00591080183a86c0008a081784b00039c80c0693204001e04e5d0000608007730044ac80020785600028080023905dc9080600800b8d0d1a30803608002951bae848012080007f034bc080360803bd703054c803608008e906aae880365902bc00600800a7f01ac04801e080008b028380802454c2b80024032730000c0565980078080116900af68802006d258003c518d100028087e55f000060805a09377e500000c80d808002ab02934c802039356c01f008007090ce01c810408006650f173c81f608007f70118c880f201ea9400de08853d5000038811e,
  0x803e0902a3dc804e080118100700080660800eef0080fc819007713c00721bd830001a0815155000b54809a080ecad00397880da084a0400820319b0005c74a358004e71798c00060800abd7dbbb08016ca9a04000c857724007403dbc4002a0805dfd003f70801c080f2b3002958800c025da0001e080c4bb0001a480720464400056080043f04fccc80460ca5a8002c0800233009170806a08009550c1e6c800e080c1bd0001c08046080183b00f1d481280809299005ce4809a08004810d4010828408143c30000f883e20801b91007a0480269a21a8003c080078b179da08048481bd0003402d918000e2805ec000a637b7800383bde08002e080013d0ae9fc804405ef84004608034e10335e8810e0afac400a205de58002008062950004288028080135d022b1880de3d796400680801517003ae480a2080195100291880c00800ef96177f880d0,
  0x807d530001dc8018140e0402dc286c84066c035ec400280804577027384806008006bb15f50480081d90bc003420d8ac00120800665016e78801808106070026288008031b28003c0674800034178668000c794d00008c0801c55037b38804008016bd001c68801408004cd024c40804c08051a3001d288018080230302923880742e7510001007cfb000bc1b8f180022080310305b7048032848290003c062168019608012bf000e7c8002031c1800b207476c01a03af27c01b42e494c004e13590000680953f0004e288aac022804c1cc00e804803c00ba080009708005d101e001009e0cc784007208320750006a08016080120d00984c806c08213fd0001448078474804005608230d100044080460800cb900726c80560c1918000a42ce34009c08019ed01b7ec8314080065b332a4480d60801a7b06a4b88026,
  0x80214908d124800a080f21b000360805a0ac104007803077400300801d871200548062080101f0bc4588054083555b000530801c080043f01ce18805c08012c11447c0803c32d248009408005ad1e4e6083664441ec004e0806dcd00ba18800c08003f593f5a08200081095b000f208076081097f0001d4806c08238b50004ec809e08005fb1ba1608052784b3c006e47f720000408aeb77000018802603101c001059daa4000c0800bf50032dc80987f958c002a0801633026fb0804048a7d0006e02552c002a0800a8b96866080720801c0900089c80d80800a3101741c82080bb22400bc0af6fc00880654cc0024080073702493c80c60a5c600006a7de1c014408001af176c3480b40837c7f00011480240804b3b001b0c802c0804b1f0117ac80181c8cf400100469d40038081fb7f000c148024080006b080018502e66d001c0801bbf0c324c802a080356f003390802a080004f08002e30dc0a5005c,
  0xbec8000720803d7b00efdc801a08001e71707c880700e95c8008038e348005408002ef06a0a08030081244b000b808024080166f00cb388048051298003a340f2c003205317000a008006cd012a5080600c3db0002405a43803562760ec02c422393400160801ee30b6178805a0e7abc0006611b380078b37a6800141906900012080724300028480221943e8000839e798000c278ec000281b0db0004e0801169006f54803002bc5c0032312ad0004243601c003a08001a30b89f8800c100006d264f00806c080028310ca28802008005d5018c9881a802fc28017c0821a2b00026084921231840004080045d0a68e48024089add70000cc80f64b66c00038080b7910025d081124ac9c40074080410b000424800c0808771000e84802e36c2100014531898008e95accc000c313f140020,
  0x2389000400800199016ef081020800b51033cfc806e0806b95010810809a09387bb00000c800e080b87500aae08114633fb80438a1ca580022176b74000c2aab8400ae083589100009080ae22abbc0002080ea11000eb082c8054ea0001e0800d69032bd4805c09e81c000608003cb0055a080162b60a400380800e5900338c800c08169570010cc80160802bfd0bd300803e080181d01d5648010080b8930090248032080052f0226008012934c1c002e08000110e118080748fdec800229d401c004a080049d00de408090098720004c0ad56801560805b490042cc813e1a1ae0020c0801d7d00d808800c1f5890003608016e506efec800408380ed0000e481a611827000f603f32c001c082c89100005480c0080049d0efb8c810e0800287014eb08050030bb0012a46b5ac0006204f30002608005fb0031f4800a1227f0005a4f61dc004e,
  0x8050770009848002080e55700419080460800f0b40dd0c8036b252b800060801b3107cfbc80065e75e00062080013733a4fc80a0080e9ef0060b4802c0bf2237000004801c087903f00003c800c0802f7d0117fc801e080c065001788800c100001f7534208030080013d00f3008006085c5810001bc80480801a03037f8c80b608001cd0a176880a2083d1a70001b4804e62204803c0b987a8001c0805315000d20800e080065317d3bc8010053afc00903484a402c60802ce1012578827a045dd4004208000c10d23008038080050320ee5080780800a7f161f20800406e4a8001864f218000206e884003007f114000a08091030030908060043a100008081f55f001660800a0810345000504807e080980b0007b08020023a5000400fbc10003c08045f5000cd880f0133068008c2b9ba0002408000df021f98800402df90001a0270c4003403495c00560808ddf003d78803c,
  0xcab7140014174f4400041cb504001e0229080032060a6c001c25b504002408030a9000954800e6184e800a80936969000028805e01df6402900800f4f006d24801c0800b659c081c802c08002e3031604800c7e793c001c0a6cc4d00000c8048083a46f00005481b808261b90000ac84604c4bbc004202b548004a084261f0001648036085c72f0000b88088021c18002654080c004802806c003c08012d107474c8040080128f007e3c800208000b504d8f08012db8b24000440a91c0084089165b00008480361d0d90001e57ac2c007208000b308001154fe9f1001a0800f5301432c80040800fa7012fe4803c15b4b4005cd257d4001808304790003a480ba08186cb000700801808002830b195080a0b73e7000aa080139d001ad4801e0815db7000200812cb4fe4805645bfa60018c08041150035c880960785e4008a08245c50000b8800a,
  0x80011b080073700dbc5003c0802aeb00742c8124080326f001b9c800203ba400030232520011a08000d315e7c4807e08000c108001a3081bf101a2080595d0005f485d293d6d8001002f4d80012080042700c474801204c4a0000208064db01eb24808e08023450126c080540f0a68001a0800905001bdc8018081f5110002d480224f38900032080095f03706c80160816d290028e0803c08010872367a8807202b524001a080078dc9d090800a081f267000414805a0904c80006080021d0380f4808a08001fd00dde881ce08000d31038e4803c0804e0b00b07c8014039c4c001e0800f31000f50801208012c10a6d3c82d07cc9e404ec1efe6c00820801ad505f3d08018080074b0cb3a08020080037701f3a0801e467074003c27be3c00400807c8b014a6c803c080091d00d284801a9c8980001208004cfd5ce5480880801afb00177c803c0f7e3c0066080983b000f7880cc3e74b000084585600076,
  0xcc51f0002a06de54004e080321d001680802a0800c0b06ede4800c10c914000805879c002a08073bd001850807608010250022a4807e0800ae50049c8813a08013eb001b64813eb6258802ec42600000060800713401a24806c0801df50dbc84801e082fe000080800cfb1740d080340804bcb023958815e08064c700276480de080552b001df0805e080a39f00174c801a033d00004604a3ac015878eb240108034c840016c76b480006080ddbf0038f4800e0803991027b60800a0801b250193ec8042080040700afc8808c08001e7075a30807228c5d4006a064cf800c81b983800b2088db0500002482c62d07b800281d113800f008002830280f8825401bfe00046d1e26c008c08680c004c02a9540048082a2b1000774806c1ca0ac004808000df080074f01682500081484e40078305d2c00362e43000046092bd730000248038,
  0x34090012c0a266b500000883180cfef801fc0801675000db0801aa09acc0016082c7730002d0804e6717fc001a080011b04fb208042044174002808058b5014ab4802a0800a130a86188024076b9000e001a35000a808002f913e520812c0811269003868812a0800815aaec74801e2d2088000c200000542a3e0802c7dad58001e080eb9d002d1c800a080df69007818801808025f70057188084080116f0d6380800ec27224003623ac280048100006b09c248802a080de190062b480940a4c04004e022f500002082be430000648004403884004a38b75000ac08ab8805ae0905ff500003483c60800a4900b270801ec569e40030025a0c0010080ba55004b8480086eee2c004e0800a7b47aba880460ed954002a0b8b180006930eac0090080a65d0031bc801e26c9400012080107301890c80260800e2700295080223babf4004e,
  0x6c9ec4001201cb00003c20821800b008a8fad000038803c145070019c08025d90046c8802a0801279001ee480380807c69001154801618733801040d1d80025c0826a3d0001f880d801b82800c80ce5b8001c021f900050024710002208c8b7300002480f20800773001d98822020db2800fc0800a9318e430801288cc2c00560801327036c808040080042727de00803c08e3f80056c0ead400224fa928005c08009e3005e60802884f3f0000805f680001e0801b65015c94802808b317900008481be0676280436080015d00d6a48012080236b00a0c8801e080003b0e1384800e08015c10010d08018080c3cb002960802202855400080311b4000ca098740030935d8c000a080002f080005318c181004a7cd99c002e031bf000a80805e31026c40800628626c004a083e989000160801617f55c001892157c00da,
  0x8034f1045720803808043e7002a10801090c6300198081a7010002a080140801fb511a7e880227e2fdc001a2acd0000820804dd7014fac802a08005bf0037c880200198f80024168da0002a30ca3c01209eafdc001808004490a6dd4800c70a70401d2080229f041820812008bf60500006080b40801ae317ffb8803808667670001788006034ea400460928b000180c7440001a08000ad01bbd4801e088e849000050801e08008f907510c801e08966b500002880042d26100024ccc8880002912ee400de0800f250abc28806c0b9ef0006c536a3804500a70ff50000088064045ff001225475dc000a09b3863000018801a0801afb14b34c80760311580074080751f0004f080d8245ea00054080191b090fe880280800481867c1880720be284006e06f458004271152c001c1cc98c004e039d50001e08004fd138c9c8018,
  0x8000650cbdfc809e06af1800043159000050081b475000fe08040041a60000608000ad02b61480260802947002758803c08032750268f0802a08183d9001204804608006bb0aeed080360801d9f00b8bc80962ec06800d40800665005ff085e008b97af000090804e08024cb0014348008080112d0249648028438654003e0801bd70676588016080159b01328480725a11b8013808035990026e8806608004a3080065300342d003844fe3400420800b15005d08800a1a41440036081227b0040c8802c18d7e0002a05362c00300800773003f74803a6b032800c60703ec008cbe3234011a0809241000be08018080ca09000a1080126c150400de1311500036091e43300001c84b4080071337c074802a261dc80038080002f4c0978800c095b68f000020805808011150051908032081991300085c80fc48116c0066225758001002bcc802480e8868004c08056ad000b408030,
  0x1c584001e080008b08000c10a35c1000c2a7278002a26bd7c00740803b8903163c80960800c41259f40800a080026501020c803608003dfc9594080360801d21084cb4800c08007c3a8078c800e080024100c320800a36f834005608007bb0a9f60810c03007803922b56bc00d008000ef1141bc80186f666c00147d0354016e16067001e40824a250000a88054080ec5d002220801a0800dd3004954802408054350253dc80180c8554001213ef500088080e0b7000180800e25c7e400342493e4005419371c002c1a65f40046081f6ff000150805a09c17af00000c803008012c106c534802a035bf8003c3fa9b0008c03809800460243fc00f20e0bb803de072e3c001c05fdb4000c14916c000e0814bff000ee0805e080122b02276480060e0c88007202370c00300800e2f001c5c8020028a7400105084640018,
  0x94eeb8005408000e902973080380706c0005a080204d0011e480180bdc4c0004080904f000bc4806e7ad9080034ccc270001428ae88009a106e0c02d603103802d0020b98024605cd6c002a082638001808acb67000018804a0801183003e3c80525824e0000e36e614000c084f9400184c63ac007c188124005608bf7c7000058800408003290071108018075ba0002612104c0012083cf2f0002508018080336b0208c0800a082206900075c8006080510d027ea0801a080071300988c80540804f4900679c801e08cc7eb00005881500805a7f00056880240808c47001d60830020f7a00498080057700763080122eb2cc002a081eee300026880d8080017b052918801c08001f31cfd10800c0801da503973880c008003f101f758801e082bc21000534802a081ff010001c8802c0816f390001708052080153d030ad4802a0800665c4c2d880420301bc000c,
  0x80af9f001a54801e08078bf008f48802212b82c01760800287080064700927901f63f2ba4014013feac0004092d8bb00000c801888053c004a08031910013d0800a89e5b4000208494f5000038800a0ee79400ba08001b72f0a3080361abe6c00ae080044900898880180823fbf0000a88014295e70003008018ad04457081ba05fd6c00502503fc0012095d59b000028802a22138c002e3728b80006080063d02a8f4803201e598023408054f70051d0857c0344a8006a0566ac001e080043f019b78801e105684002a080263f05f028801e08080c901548c80364b4a70000e080d58b0005ec80360cad98003cd6edf0004608000610d3a348006196878001e080156500399c80660b8dd0001869ab6000300801b590018008008080a2f7000370801c08014750011e8801e0800a7b003e0480740c3904005a080595d001a2080be042f6c0006,
  0x80051101794080ec08002b3112a088060080eab90007288058080169305b008806c1edf200180085a617000060839e08000ef08008e1012585014e19843800260801d41000bb4803c0f900400a01b7cd4000208fb98f000040801e080011b080060d020f85001c081538b0000fc80c608000a33e01c0800808004c713f5d0802203510c008008000830afba48046080032b322260800e0825763000164806c046de40048834704002816a06400c26957e8004608004430046748036d04b50001e6aed44001a08003df142720805e0a9379100000c816a080c4bb000a30823e0a3ac4f00000c833832a52c0114080122b01ebfc800c08a33c3000064801e1c2f2800040800269015060803892c1b00016080058f08005bf00363d000208005d108006a1005681003a0985a40026080006d8cbcc080120d5b2c002e08010af0309c08024080fc73000ac8808c20000055023a081ea02682c000208002cf013eb8801c12fed0006e,
  0x223d440022080033b05a498802008131e7001838806c6248b003360800a7f3698a48120080cd9f00169c802208006a3148260800c397de800c608018d900090c800208007eb004be880b20800047080024b0fff9d003e32984801bc080d6610027e08112157cd400b00800067080037302a1dd00d2042058009a08001dfb7dddc8006039348002a0800b6f0018248020029f6c005808035b70060cc806808008cb1872f4800a0856b01000030806003ec1000680804f19017540802e213e64044c0b561c0070378144005c04bd540012a13cf00016080032b665de4802c08000e908001df01726d001e08000592bcd90807e080351d00047c82080801d8700180c82f603e458000c080165500e0c0801c08058ff0021d880480801e250046f8802c4806a0002225c944000cdb4fa4002c17c20c005408583fd00005c8024179ce40028080079f00e2ec80029416c80030169d180004,
  0x30fe54001e2277500060080152900d3f080040dacb800a20802239002c4c80202c6194015a142a10000256237c000401c98c00a8080b1bf009c248032080028107165080c00800d2b1bdb1081029bb0c4036c0815e59001eac804010083c000c05facc000e08001fd1e9760802e081e72d0014c48042082a5bd0003c0803253456c004008038b70004bc8042af67e8001e081c4db0007bc80500806aa3000884810e0803ba7001220801c0800be905bbd880f0087378002a080014b08002ab0466a502e449c6cc000c2e38140012057df0002a388fe40016080636d011310801e080026b080067900c535000e0804d59026918803402cf1000120805b87003b648096080145900486084d40805395000888806c0803cf7000420804804185000d2080460900474c801a080446f001658805809ac080036080121f000cfc8020088bec00120800dd52054a8803c080feb3000980802a,
  0x81ccb100014080dc080014b06a6f8800253f84c001c07c8e4001808011a701af4c8012089cfa10000d8804808064150213d880b41d7600000e08030b9019e648060040f64028e414c2800060801733002dc4800a0801fe10010f8804a32a874000a080018d1fa64080b408003f5012ee88164b7b9f0031c0800199080055100bb0900480801db3018e88803808004190071c8801e0800d6900749c800a080631d011c28807a080012508002f50107fd003408329990002ac80300800335009eac801e08004c768763081a6064f54001601d4d80014073c70005808006bb0045c0801208002416c5124802c0aa68c00240810b5b00125c80664748f0005848990005d602c25c00c649f8480008068678004e080263b003cec802207642801ac080004740768080ac08cd879000048803e08059f30002fc8004080198100fbac805a592830001a08020ed01934c805a080024b080031d0121b9006a0800f4f0076d48044,
  0x800f4d03a7188016080124729511c834a01ba280016c9f8dc006c080018d080046303174d00a2a6edb0000602907c002036b7ec006444942400245c9304000e08083d500306880240800fa3339c10800a8c118c002008005f33f7c9480820800edb035598820c08046cf00a660815a1d26bc01f808010a522508480120800c9d214ba88080087ad7700002880360800119067aa4806c0ea3c400780f66340028043cd400440800f5b07c04c80120802c390887c88004080215f0712e08002b1eb54000631a0b000360ceb240024450484007c08002f5024e0480380808119003b74810e08009ad3384e880707a30e8026431b5700050080059f6bcc5080e408003f111da1881ae080015b19584c8074086be1f0000748142bddf8000082f6650005a58b97c00a2086805d0000c8803c080289f004600802a08003f5029adc803c080425300d4fc80c60800ab570307880b4,
  0x800edb0b2a14804c0802e0d0a39448096027060006e1930340058080834d0009fc8078083200300009c8186080169f029f8880ae1a9664003804ed94000a346968000e0800db7002dac8006080078b7d42f08010080008904b5d0807808102bf000540805a0260f404e20805f350044f88006080d823000d3480640825435000a14806e08057a1003818819e241654000665f810004806014000520a1bd4001e029ca0000e4421fc005208000ef050be0804814cf100002080075701d414800a40c93801680b2068000e08009f70760c480160922200012093b0df00000c800e9861a0008412ce1801001cdbf80098081275b002a8883c01afb880010080010f8affd88002080ed370007e4800a0800c3102bc5080780558c000123fcdec001e08012b504c620802037cb2000340896b8f0000488066050754002c08038ff06e4bc801e,
  0x91f1df00003c800c0800a6726778c80561f7aa000100221400024080975b0037c88050297a4800ae08005d1317f24801e0230c000c608257a7000184806c03398c000403558c007820453402ea811550010c02d2e802c60800bdd1fcd748010061efc001e386e50006c082a02f000cd8802608275ef0000dc801c09f46bf00000c802c091f82500001c8070080059f0ee47c804a0801835038a38805a045acc0006080017b692758803a03ae2400140af354001cd2e1b4002c6d21dc014808012af04f644823c38b0c4020e0b8218013808002592c0868809e7beabc001c0800b1b10146c802423538c001a08000ef080052701ba590148080143b0188888158058d780088080034701d838805c09a150000408968bf000018801e192cfc00080801ad513e26c8012080014b0212c8801e31793c00300708d40078081a165001e748024,
  0x80708700a27080101f9950001e04373400680800e4b12cca480161012080018a727e8004a0800e87001864802e091c98000208056890060a480340310bc00c60802e19008e80808496e3b80038427b5800e83cd63800c6057fcc003e08d1c5700005080f40800f6b016a88821009d36801c408006bb02096081a208001cd007b2480c008000a30361bc80ae08001b1008b80805408092210002b88032080017b04a0bc801208000a308001a306bad100180801b0500b5608040082c5630008a080d808011f51569f0804e081bdc100009c803e056a58003608051c10043048006080122926cea08004080026b30feb8806805819800e41250c0016008000950bdc008002080c28f00025c804201d678009a08009436d7b8c856c0800f1700130c803a086268009e050b4c0006036d700024080467900dd6880641b0120000c0271f80042080443b000ef480b408000bf017d2480fc,
  0x822b7100086480f0998e44000208004c10d7ac8804608000a308253c80261ce950001808091f1000f8080120800943449954801802effc001c664efc003c123f9c00128fb8a8001402f5d000664aa1fc0016081e4e5000768803804adf8004614c2740050080d28b000a64812c0e638400be08017d50ace18801e080065303357c804a1fde88004008178cd0000a8802a861d5c003c08034f1000d5c81260800abd30f4208030100800002008001f30127c080061735f4000426ccdc012808001c1085b4c80f005dc14047808007bb1a064c803230e548001c02f1300056049c040036080244300b8188010080d84d004a5880a2360eac004851e454000c8a0b6400260803c0d00328080766566ac003c080006704e96c81d608015cd002990803608020c30234948030074164004216b2e0000c17ba38000c,
  0x8003d7051c688034102de00008080101f00b4b0802203c4a40060080b309002cdc811005a3d40106080244d0008a0801a08042e3000934805284f7380020c57748005a08002cf00bbf4814201d610011c0802da1000ae880820800b93039bf480208d9b2c000a98b980004408002a100875880ca0a404c024608000e57579c881ca0800af3007d3c809a08108f5001b9080120c294c002ab283180068045a2800420aa8e4000608018b30eb078802208000bf0800209030e05026617dfc8004202c48c00580800bf50768b480420806c73001c50804a084441f00004480240804a4100384480780b8cdbf0000048070083d24100003c8002080143b094e4080ac080004908002bd0608590050090c98002e0c5b5c00325a5ac8000a0363e4002c080149f15481c80420709b800cc0b1b80025808006651718f0800a08074150019ec80ba08037ab00d458816a08e930300005c8484,
  0x12c0c8000a081a5970000b4801e080077901d538802c0b8400008a2b157c001204c2e800400800ab50030788006083ecf900003c80180801511077e8c8090080007f2c2a64805a6803e8002c13c2a0002e0854c41000264800e0b363ef000008800a080170f0074ac801208001750773d08012080fae700051c809893236c000c0628840088094aa5d000024800c08012730c419481fe0800ffb1e636080c60818ca100045c805a0800139015de080ba08020fb00414c8026080092300242081060801b91008c3482e20801d6308c2b0806e08b4e6900001c807662c3e8003c08018350667b0801e080d685000a1480080ae884002208000590800061250e010008080123104a65080a808013ff0012e080181988300096081cabd0003a48030080aa15000d34808a4833b0006a5799fc0008433b74004c080743f00f84c800e729f68009c08000fb08003e5049901005a0869cb90000448060080023904235c832e0802e03000f908014,
  0x1e36c0014094f32300002c801608000e9075900801809927000023d14a40028b290bc001808001af13407c84200806caf00f0b4801e1227300014080044f009da88054278900000408021f1001ae880560809fdf001534802e08001df01eff08090080151f004e90803c08002a51c8df8801a4057f4001c1b47dc000e02d2b0001e082a83900016c8186080e8801aa114e0c011848b88c0042080062f0352808026080040f00a8dc80940859bbb00003c806804c984003c1d097400fa0866d000aa08b8bf700001c800a678fa8008c0a9bd0000608001bb355bc4802a297850037004d5b00012028dac00080803ebf0016cc8022080016f00a5a880240806b57000f30800c183198008c058ca000180801279005a708040080018d0daf10800c394f68002008024c50f807883b4080dea10052d0826a0d77d4010871e7e40012,
  0x808fc90001cc8034082501b000d44802a0801db7011d18802c080006d08001990bd6410052042e64037e08041bf014d60801a084e2c06a214be3800160801b550667ec8012080128f03f4988038080279501cdc8801216b29c00340800dbd00b0dc80140e5184000a080032b03d620802c74d36800185be188000a0800b65004404802023a65c00222af600002a08002a1034e5480200803e57001514806a080052f2ffc28800c0b38800020080330700fac0805a0801ca311a30480300802a01018ed48016080059501a100847601ce640024080024b0090ec80ac0800c9100d88480a8265b9c00180804021009a8c80ea77a8a0000208004491e7abc80668e38b0010c8b99f8001808209ff0005e880440800ae50044808028080001f080061f125851001411baf800780805d5501a0c8801c0801f4b033ea080f8082d4f9000110800c0402b8004e0800503080062f0072a5007c7c727400661c94880012,
  0x2ebed40036114538004608002dd0f83ac8048027114006606c300004e080022302879480200801051001b7c8058080109306cbc480180ec3dc008c0801675100fe4802e13fa1000120808e1f0001bc8066073aa0000e0802c8101f154805a081da050000b080960eccb4004004b1bc002c0800a8100ea048010081da7d0000fc800e085b94f00007080ac08021fb00a3088032920084004015f0e40084080144d00756c8002080023b01b15880281cf9c8064a4cf204008e08319d50000a88018087d8030000d88066263a54000e08004816b95f080060478c400160800f17243ac8800c3013200012151d1c0024041094003e08000c508000f1012a49003a04e7440086083550300015880584b93a8001801e49800084aa1b800420825f6d000a4c80a6080173304d7a88038080122b3f10d880220a5b8a100000c80060800757025698800c08098c9002a608026,
  0x80eb6f0003f08050081393f00107080ac0800bc37b355880b405f2b0025802ab4001d0042b60001e02e37c0018082d2e70003a4801283ecd0002a0804813005f0c8058a93d6400141319ec00120827e95000c40800a03cfcc002c08001f30966d48048080269f006adc8144074e9c0028080015b05d2ac80064eaaa0004e08000f108001cf01b75d00e607dc7802a6080038b00fdac80580800f3144a1bc80180829f33000774803076cbcc0096080005908000ef02c4c1017c0c00f800ac080166d0021f0805c08bfe2b000038806408105e9002310804a08cd8c01d81ae53c000c08004ff005454806005f27400022d3a70007008008dbbbc11080ba0800df30010ec80960314d0001a468e9c00240813ceb0000dc8040088d94007e08012b52e8a3880b608004cf0212cc801c08001df080035b027e350014081708d001414802a080043f0c27f8807e029aac068a5ecef8002a,
  0x8011d700290c805a422060002411e2f8002a18fa4c009a080065b01d190806098da5000720d4c040036030b40001a081b2c000608000c7028f0080121ef65c001e08064db0057e08036080082156b22c804608001610184c88224dae8a000fa100005373ba2c803c53657400140814f47001a54804e08089db000310818c08006a301f34883100808d0b000a38801808852c10000a8808a080316700300c805c080032900aaa4806a080045d1ea0388068080312d0015888012ab5e3c001208072ef004e5080280802be700114080249b39b80008087011d000188803408000650b5800810e02b74c001e0800eb1001698808a07e2f4005608367800420f27ac0028080927d00923480780815b1500075c82220800cb31649a082284bff90001208003010077c4802a08001f7080026903f7390044080004708000c5033771005acf8834001607dd90003208078d90001fc8006083efa100004080b8,
  0x80650b00109080481ecc40010c1c2e88001222014c001e4dfe3800320805179000c64800c029a7c00be080232f01e0f0802008066eb00179080461b882c000804bba4007279c130009c025aa8018484fff0000256fc5c000c0a63cc002a62032001360800095080040f026ff50128080033d006cd485f27c0a40001e0800c9505c5ec8066080023905a0a880260803707003ac4801e05f9f0000c17db38001206850400100819201001794801a0802831000a6080580804a8900d1d0804e080040900882c802a0808047012600808a07d51400bc0816789000cdc807008027e3065bbc802a045fc0001a080e2af00424c8054c02ee40024069454002416189c00420892100004080188500487880ce0800f0b0033f480ca02bff8075e0367dc00b8080124100408c800c08069c50062f48050081afa7000be4802808007cd5d76748008,
  0x80043f009958801808035bd001348803c080009d9bb120800a26b08c000e040db0001e22fb2c002a50b660001e34258c006008004a30168dc8022c48360000608049e7030f0c80320850c8700005080cc08000970c5c18827c24b4e000ee05e3d4001a0377f0024c080283d0cf9e882d60800e6b4073fc803cbd2bfc001e080086900998880280805d0500b688805a08001df3118148006080024b01f938810853d168002a0407f400204e9254000a0800a6108bb30803e082502d000344804c0803c29000474803c087022500012c80c208000590dd6008010080cad90001e080320814905002864804625b750002a080006714394c8024080788b001b0c8014019d3c028008255050009b4805c31c5a4002a083d1c30000e0805a51ca9c01ba11d97800b403e790013208000b508d1bc809e11fbd0011e08027370084cc823a0800c5b007ec08012080615b001e6c8026,
  0x1a93e00004343728016408005e715d91080280801e4f05b8008018080013314ec50809e09807d5000014807008005114635548128082ae21000afc81260800c5b1df97882ce30db6c0374080023304bb3c809c05cddc00047f4d54001a04dda0000c0801c3d0f1058800c03dd90006a080226305346c800e0803cdd0076008060080038b00f640802a080115f2c04c4806c0e293c002a2c9740001008031730094e0800c0800925008d1880300800851035fb8803e06a48c002a0817c5d000718802808000c701b4388024080083300414080c2080076d0d854480460f1830003c0800709045e8880840801aab00189081980800649bb4700877608023530006bc800c18911c003002953c00761644f000180800b93012180801208028d900117c802a080032912d398803c021db0003c6c439800080805227003a888010080038b0181f88006312dbc000808068090041fc800608000f102df40809c,
  0xf09700636b777fc0150050564000a080042500b8b08026080042d0b4eb4809a0f9db0000c080c49d006318801808024430541388068cdf8c8005231008c001208014e7027bd080480800061035e2080120801ab90062f480ce08006ad003e60803c08014e300b288800a089dd1700009c80060856dc7000048804408079b10008008006455e4c000a0da460000c081d70b00052880e4080011961f200804801fd1000123bce44001440c9ac002208001f7008a60801e0b3bd4003c08066e3001a4c802007bf14015c8ec7e405f8080032b0049d480840800b8d11fb8c80060800c730e721080f208000df08004930183950028217f8c009810614400ba05dce8002a089af3f00006480b8080815300036c800e0801ca50821a8807045f678001808017cb002958801415f1c00024116d6800042599b000240eebd80002145eac003408013df00225c800e,
  0x8008db1ddbf8807e173a140154cf14640408080382100dfd4810202e230003808005fb03028080760976a4001a087ffd3000020802e2d6ad40030d4241c002004ea540028080016700ed3c80500803775001744803c2e6ec400360806fd30004908036080227f0008cc814a06d0700142138dd400a40800481328384802a080095f66b390807c08a471f0000188054081a4790001b08098080032b2238a08040080022d1e04e0834e080487903dbe480ea08000ad0e82308038080d141000140801c08d309700001881140803419000ea08012080036d038b74800802dc44001c08003350088d480180b71440008080c827000f8c8018080b03f0009bc8046080017f524b98803808008cb6189388030080139f002d688060071528001e1bbedc0022094f18f00001880f2043d1400b8083e87500008480620800b89003a908010080b839000b7080148f68b8003c080763f0006b0804808004c17300008108,
  0xa60e800220802ccf00741c804a08001193a3930800626554400180814e6700031480160927c13000018804e18b84400c0080888500d64480e008002a5013e6480a6080582700a1a080562125dc003a0e46c000360818b15001404801a08099cb0036e0802eab98c400180802e9d0193a4808442e604006c080acbd0008dc82d0080010108002c500e5a501b0080079d00ce04800e0800a8b0395c8803608078e5002414802408001df0d140480242fc59c0034080a03300bd548084080180701ab1480363adc40000202ee640090029e340030080668b000a4c80600800cf166a1bc817e03660003244739b800ba66c024004408131ed004144801e0383800022080013978377481040801f75000a9c80c6080023900b2e881fc08002f900675080ae02d9fc000208020630011f080060801ea10cef2c80582f7294000608104bf000138804408010af00310080b206fb94003e08004bd0084a0803c,
  0x805b1f0030348064080a793001554803619e9f0000e080e6ad002ec4800c084836100044c80d6082695f0001508026081b70d001b148030080a60d005bcc80585fd60c007a0f2e40004e0c7bfb500000480f6080a76500717885f41749b000160805035025ecc80786866f4007a08450d10001c080060809d610004e480dc5b0c74003c5e9f7400180806d27000234801a091a2000040806bbf0023588006080085d00314480540802e2d00243c800608126ad000b588018147b58017c081d873001ab08060080273500b410800605bba4005e532ff8001a0800ffd354d6c80580800e1d2b04ac800c080004908000c164f6bd001e08af35b000030803c0800c31008a18803c0d48800024080010d07e3d880500274e8002202246400540801e2500087c800c080005307e2ac80c0402d8c0084080034701e9cc8308085e0730000dc818008004bd004ec4815008321b50000648084270c4401ae3814980098,
  0x128ba000520800b9b00198c80da0806ebd00036880a2c9467c00542e40ec006a0800449008e08824208001b708003f100863d001808c0c5500004c803c57c544006a1a16180042080038bbbfc14803c467c7c000e9f42d000400801e0b0025b0806c080017b054498807a05161400480804679000b9c80c6080134301b4d8811e094a8ef00000c8164080143300308c805a080110b080830800a08024d907cb548018080aa81000204802408066d1005bbc804285d0400050025c6000a00565e0001808ca5e500003084ce0b4e340008b936b4011e7ddee80054081468700156080d81000035d193d0802c0cda08004208025b1033f5c8046080416b006468801408197330003e0804632fa24002002f06c003003feec007e0801145024328823808023f30049688050080259d00ce78802e94c1ac000608a1d850000c08062083093b0002a480100802501002fc4800601f0b00056,
  0x31f9400f01fadbc002456c204003ad7706001741a10d801b208c3b5f00002c80ba080a7b90029208042080139f079144801208594cd00003880caab6864015808ce1c003a080427300f540804425adc800b20800e210025ec807a083faa50000a081022c89840040080207d00075c80140800b3f096ae48030080e095000dfc804008069b30002c480560800aed548c3880a822db780010077b680042143c640014082887d00010480700804b650165cc8014080a91b000194807008001011bd314805008022390065ec80a0026b14017a3e14b0027630a77c000c08405400420809fdf0008e8805c275a5000c4080538100535883d803d84800500801b2f02cb88800c08684ad0002208024080018501d6c8800a08002b308004a901917d0026080a0b7005068800408004a306c810801a10e92c002a08069c50014c8803008c76db000088802a3e239400820800fad00f8708008,
  0x36d2ac006414055c0042080345701e120800630b8740042100002508000671918b100180800e1d3efa60801808002d71316d080920800125080013d03eefd003a8ec878003c47a2a000300800281138a80811014ce6000340805747000be8800608000890800095029b45004e1fa3d0002008002410a4650806406d8a8001808072670119888054082e123000150800608022b70466448008098941b00001c801c080008b0bf07c806808031f70004dc81c00800a97005ff4802030c5a4001208016191978b880b20801d2100b7fc815e08001675164b88040080006507baf88006080201d008f34802008008f90facdc80820d6e78001a08084ef000c7c80dc08002b303c5348108080340f00eeec8030080007f11d0b4808c095efc000a0800115395c10809005bdd000380a136001b60934d9d000034826e080a5c500070880cc2560800018154290002403d8780008080554f0076b8801c0614400048080015d351e10801a,
  0xb4ba4005e08021b5000cf0801a0a4b64001e87afa0007c080023903157880c808005bf1e8b788006b5a4dc001601b1e00024080748d0002e8800c495c0001b6081631b00024c82480800751912fac824404ef5401980800b890080ac802633bc00003608072c700232c80120801b3101e190804e1907d4006608009350735288004092a0000b401d6e8001a03d48c00c608116b9003a1880f60c32889000004802208015290087a88020082c9b9000208800a1bcf9c00727e2c700024023f28002a080058100a824800808050fb0004c4802208000f1011e80809c80ac78002c08058a300bdd0819e08012d105219c8636080f7910008d8801608095e3000f3c801e08011453a99e08030080001f08001759caf810006080006505991c8036094de8000203ae1c004e0801115013b88804c08031ff0014108072c5103c00724041a80002148f24003a06a4d00032,
  0x346a58001a79b874001e06138800100b2e7800540800b57258300801808027af02e110801e6478bc003e0800a211141b880280805f27007128801e0859e0d00009c8014070d440012080949f000440806608047c30009d4806008070390028b4802a0872f350000208060061460002a080cc9b000d34802a080422300059880160824fbb0002648062cf6838001e085ee2b0000ec807009d8c0d00000c8006144f60005408005c9002fb88312193a3406083de28c00100800125d5ba2480020741a00010d29e40000e0857ad900004c801202b480008a46e9c400160801db700c6c0802c9d93780006083b66f00017c80460800ac10219308014742e080016080220314f1b48032080010702381880880803167000978801e0332640038080a291009104800608010a503b8d080280800011166980809808388bd000070800605be0400240294f400d60800f0700c2708002,
  0x2f8cdc000608000f14f97008012080662901c2d48004080045d093bc480149f67cc018408009d9326f0480aa07229000041e9d680018080dd8700280880420860fcb0000cc801408068710006ec807c0ab42c005a0808995000e4080204526800046080016f0f9eac83a40803d3700102484ec080968f00a61c803408060d900039c8006080287501d2e080140801e07002968803a0800d8d005ae4803833202400a8064894000a0800c89031c50807e770dfc004803ba9c001e08001b7041d48806208009f5003e3c800c0800abd00222480120800737002c48800a08440510000cc807e421938005a0804e4f00e61c804e08003590993a880060800dc907de44805008006f70156ac800a01bf180020647be8005408001d3080020901bf2100640801a4d173868802c080009508000a70bff010016d8e7e40012080112d00b010814a08002590569c4833649a9d00044080b4170060c88016080394d041dfc8410080c18100602c8052,
  0x41180004c0ea2b800260801ebb0014448028140e5c003e0811cdb000190809072c43000040801039168df8801408006550767808060080011938c24080040adda8005008005fb007a48803408038cf003cf080300801a9301323080200801877001270802a0808e7300115c805a041f6800c401de800150366f6000860a53dc003601bb0800244e0a60002808f85000aa08004ff00b4a4801e053740001e082187b0000ac802408fd27100003480be080035b067a40802408003b92d3c78800e08257d500019c80240224d400120801d0914cef0803410eac8000863c0380006166c9c004007b99c00503e92b40022083fe7d0002e882e208006fb17181c83860800c250f3e18804e048404002a1ae0e80012035cb40016b3a73800080800295045b78805208007b508008050029dd000c0801de10055a480140f92e4000608001b18144a88036,
  0x3e684001611b788000c4c1fa0003608396010002c480180800377070b9c803203b620001208086d7000ba48040080033b1be4cc804e08a5f7f000060805a081ca3b001b9c801e0804253002130806c03d42801620654e403c00801d71053bbc824e080260500a538801c50a6c0006e080141b003c7c801e0801cc9003008800a080436900105c8012080103d0022b0800e152cd4001c05daec00420800fb503b7d8802c046fc000280213f0007808003e5d9b000806208ce1a700001480220800257011fe88236447c1c002a070f28000a08000ad01544480d208073bd000a80803c0801999126318800219696c001c0800a6152b93c803e0800859b8a270802401d128004e1e1ed400462c92e000b6260804003c08040a3002594804608002cf080037301e2d1000208005ad003664806a0803a130098e8801e06c33c002408006170ebf5c80ce910ca8005e04d9c4051e,
  0x23294012c0215d404f608078e5000b40803e23485c003419608c00120ece08003817a5d8001608012b30a83cc802a0805e2b0016c8800c0802bf307179080120c3e94007e0809bbd0028b0801408025ab0007d8802a0805c1d001aa4800a080055d021480801e0800355023f64800208001b111fcc0802a61951c001203cbd8002408012fd00548080700259e0017404cf38003e041e0400f60800b2d0118f0808e0806fcb00900c80c0073d7c014a0801349361020827c080229d0e3e6882c608008cb366f8c801c080014b04f71c8014da793400360819331000c10802402a5480018080110500daf8803a0b8bb4000c16881c00140ed5a400660beaf802c408052e5032b1080104ed530003201fb2c00220802051005a48806008032150131588056642c1c007c0802a8301574480140801c4f0013b4805a08006d9009ba880420a19fc0150,
  0x1e18c0012080106900eb5080080388c000062daffc002808008a500aca480560767c8009a08b7c430000848008084f74000a08069b5000ba080122a9c840096080ecf300087080120c0a14008401a784004e0800257009108802a62affc00305783040090087ced700009c802008000c702848c804c08006df00657c803c080063d91b144801453fe6c00820802813003a98801463fdd000720810a71002c8481d408027c50053cc83de08066d1001808814a080155f0b7a54801608012b5003948803808280ab0003e88018080100f01c888802e298fec00260800af100508080040644b8001e0802ea3007194806c080058f006f54800c080a7b1004dc4800608000950341408060080143306ca80800e30ad740010080122b1ad144807808281d50008dc8054080749b009b34802a17f4a8004460e710016e0d7df4007e08000531173f88058090a17f000048803216040c01b0,
  0x503a00038781f7000a601ae44003833859c0022043230000e6c3b74001e0481a80022497c7c0044051cd400480300f4002e0520e00098080055106365080180ec8c0000631d42c00180805c0f000434807c01c83c02640801ef7042c8480e63c845800a208000df08002a101b93500fa082c3a500024081ac0805da3004ee8812c0800b3f0a4290800a080de3b002c4c801208002bd353898808c02e4c000480800955416770804e08001c19e624c801008003f1322a4c800e2f7a780004083730004e080136d29cdcc809605b15800800a38baf00000880040802653001b00801e08054910108b480440812f79001f7c80183c6044037ebac17002e80840c2100004080287ccfb00012080edfb0022748080208b5c000a0800d2d1df3e8800668214c006c056124009c14d2040018080096b02afcc800c080649f00213c8030,
  0x8085090004a880d008086b3000d0881526d2a5403822fd300019a080016108959c800a080276b09613880061752cc00260222a00046a4727c012208039e5008f3080060802fed07e23c802a3ff25000160671ac017a02e95000cc08016c3020d4880120800823d59bf480200802b2708842c803c5bd0bc00540caa007000004802a333ce0009603767c000408009ef493074803008019fd050364804208004bd598db8830c081794d000b70805c53b9e80018048a1800040803c4f001380801402b83800de080004308000670a1285000408003778a6c3c801a080040f5b50e080468521a4002608000f101df688072080534b0009f480c009901c03ca02d330009c081768000c0839ed7000540801408513c7000088802e080017f080024100ffe50018072a44006c080121d006c84808c04c784002a0806e2900284880ee0801a3504304481ee2d5ed0001c080013301def8821c,
  0x1b6228003208017f505779c802a3a1e300052172d04016808195790000cc810408140dd0003a4838806ddc4001e031de8000210005cb00328c80a01631f4006808003e5080089b004f1d015abf50e0025209336490000248030081fc030000cc802a1609080026080059f008d1c80420f48e8006a0802f7d000d2c8042215ca0000c6bb8d800261bddfc005816926c000e0a9a500006080003d0603d4802a08001eb0b0770803c0806947001298808a45c24401800f15740198095eef300001484147cdf24003a080399502fe38800802208800181018b8004691fd64004202eab800900810ca3001fc8807402d46000a204fc34001c08003fd088194800c0809eb300020480320813e1f002ca8815a0ec91c000c08194f5000e4c804875368400660acd40001208005cf003a14803e080c8cf001f60807c03ce5800b0,
  0x1357cc007c0801af30a27bc812805a4c404fe0800a85002420802e0659c4002408004a335073c800808019a90dbe74800601f4e00054080123100384880168b824c00a82b406400921a8dd800648d6630015c1c8588004e13b8ac00140805d6700125c801c0800cb3011f4c80a20821b39000ca8806208002e3359654804c09da96700000c800e17f920000c25ece8008a080327701085c80460800329009cd880a408c80e70000208210079cc002aa083cd2b000144806c0809dc300021c800c2d915c0102080002f0800047836c89009808001b702303880d8080015d0133b880780d6328003c06fe30021449cfc8004403f580005e04119c004808001f340a64c801e0802e07000fa8801a08bbcdb00008c802208002c5007980801808037ab068af08018100006104d160801a04d9b4002a08c7e95000028803c0622a00004085505700031880b4080015d067bf08024,
  0x65a90c003812678400121a2d3000e208d72c00480dbccc002608030d701ff70802a08091ed00e63c805a080c27d003a48805a080022300800c803098dc64002409cebc004014a6e4003208002cf01fbb88084080285d0006e080469442ec004e0800049080011517c2c902dc08018c1057a80839c08018d102afd8800e082434f0005d4805208002951473788050081fcc10001b880e402a920002e03659400080a5c74005a08001cd0800293012a0100067ad38c00400283ec002608004bd004a3881420802029027aa4810426d26c0010056a84005a01dbf8001a0879e0b00013c809c0800281053e1c80222a661800261acc9c00060801a11001940800c10493800780820eb5000f28804608017ff016314804e770370000e2496bc001e294568003475e49000180802ba9003060801a0821bff000074803a0800ce300235881220804f750145cc80a8,
  0x8001c9d3dc0481b00cefc403a83f5604000e080a7e3000200808a080161b0025e4801208001010134a8801834dc68001208020ef01dc54805408003550189a4801046d7b4002a0803b11050ef88170bc84c800281a1648000c382ef00042080074b00d88480560397a00028021f9001b60800b1b4ab50c8020b13cd400060817ed90003988030080772d0025488042118bec0006085c68d000028807c0808207000c90821608019b100b6ac800c0802ed30008ac800809bfcc00540446fc002a08bf89f00002080a04c09e0051c08012411510c8805601c8ec00060802395001b50800608021c100418c807811fb84000a049020000e08269390004b480a60800e570de0a880020801a7b00b7dc803c0805d310010c4803a080036d765c788012,
]

theorem S0 : RSFrame.seg 52065373000000 52065373997674 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410410510504514010114100014414510414414504514104500110414014004104400504014004404514510400414110114414100100110514510514514010500110414114110410504500514514504114410104114500414004014104404514514014010100004414100500504114014414114410504510514544154545514155554514515514515114555555155154055151155155555555155515545555555555555155555555545555555555555555545555555554555155555555554555555155555555555545555555555155555545555555555145555555545555555555155555555515555555555555555555555555555555155555555555555555555555554555515555555555555555555555555555555555555555515555555554555555555555555555555555555555555555555555555555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065372991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52065373000000 52065374000000 52065373997674 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410410510504514010114100014414510414414504514104500110414014004104400504014004404514510400414110114414100100110514510514514010500110414114110410504500514514504114410104114500414004014104404514514014010100004414100500504114014414114410504510514544154545514155554514515514515114555555155154055151155155555555155515545555555555555155555555545555555555555555545555555554555155555555554555555155555555555545555555555155555545555555555145555555545555555555155555555515555555555555555555555555555555155555555555555555555555554555515555555555555555555555555555555555555555515555555554555555555555555555555555555555555555555555555555555545555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065373 * 1000000 ≤ n → n < 52065374 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065373000000 52065372991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065373 <= b) (hhi : b < 52065374) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065373 52065374 RSData.cov b hb hlo hhi
