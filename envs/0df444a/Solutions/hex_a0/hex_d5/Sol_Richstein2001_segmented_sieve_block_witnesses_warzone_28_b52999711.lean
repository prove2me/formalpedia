-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999711
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:34.774122+00:00
-- url     : https://prove2.me/submissions/02f21c04-2655-4636-8e30-06c18cf26592

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999711. Every even n in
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
  0x117da800460612240026040460006a07a46c001a0800cbb002558805e080c7cf0043ec8012080c499006a08800202be7400360801ca50019a8805441846000460f861c0024053754000608006ad01e600800e90537400a20803a1f0033e08040080e1b50040e0807e0805815000294832a30ea3002300800ab502f350800a0800095080014b0635c5042c19617c000e22d428000a0f3e640066080aea7007068801e027e4c004a08182350001e8801e2bcd2c00280a57d4003806eee4003c08064ab00ee1c802e0800a3915628880500505280018080041b098428801e08a61c001e061660001e3af51c00400800d87034d1c80020800da30a8520804e0258c4000605ff4800d608001b16d77e4801ad59fb8001c08005cb0e1ea0802636923c00a008014cb064f1480d20800097080018d02ed1100020c3e6c004808189050017e49632,
  0x8020a100a81c80220800e5700a638800c0810dff000a508026047944001808ca547000044808808000ad08000b5026e5d003c082431900014480181edca404bc0e1a5c001a05465000642ee618000e08204d90000c480100800035080005913680d011a080079dd00a5880140800ec300347080887d98200032088985700001c80aecd11e00082099f24005c080451101675c8072073cc0015609c6940082082570f0008708032234cf40018083b7bb00004c808815cffc0036080020ba21800801ad948c40054080154100396480b40800c730038e4808807821c02fc2d9c8c002808015f7011574808a08002570731d0802a24cc0c00320800de50ccfe88120080031300a8088384350410001610ff14003c03aeb4006c08cf1c0012080006d88ea50805408005273ebf08800e31d414007c0845b630000e4802a1f3fe000120ea6e400380801271001afc802a,
  0x4a2db0002a08090850068e4803a080259f01ebb88036080c4eb0021cc8018080cb2900405c804a075898002e554cdc002c08136f900025c80c41031ac00860eb750002e080394d009cfc802a29f2200108027a5001be07a314005408021b303fa9c822ca54efc004e1c4b6800060270b400a40ac46c00820800d85082da0800e081c05d00124c801c080041bd2e6648122080565f0156f88034c71d60003208008bd16e67c80ca080ba250003d880260807b770084f480843e362400780f04fc005a67627000a00800c6d001c5081022e5b04009e080aee50019f081bc0809ac7004c48805428c2500010080002f08e9508096080059900e16c8092080098f06cca080822cae3400c6031c5000740a526803000804cfd0288288046080004f08000612a45e5000c0813c7b000f0c80720800b8d002ca08054226638004408011c501de70800c0804db10005688066,
  0x81c23b0005d0801e0800a9f13c014803e0832255000148801c895ec0001a080961f0001c4802808002ab0853bc8018080269b0148bc80024deb980010271758001e080669b0092f4805a10cae8003c210480000c7e8748005a080df2b000c3c803e0a3643100000880d208002390128fc80a812bbac006c0563ec004e08020770012d081aa0802e370060dc819e0800dc900d04080ea08214e500029c8120024b4404a4c26ee4000a513b10001e5b31c4000605677800120499740006080518f012e288048270678001e132414008c0801a8900535c805a0805975008fc0801e38660c001c080202d002a54805a08001af16e22880604f61580018080015b08002dd01c96900180800aa900190880780800b57001818803008000a721d158802c0cdc700004080af5700b7a880420800089080031d01bd75004e201ee80006083328d00008480480b14a400fe08077c50011508060,
  0x803413000b0480500379240012080bbcf001100805208000f1026a8480364dfb50002408000b301e9d880660802d4d01e1748008080204707f5948070080154302ebb4801e08020b90044d0802ab56c14005a03b1480038080066570e158805808001390800449017c89003608026f50008dc806649e1500276080017f080034704df6501ac08072a3000f44801007d4840018081183d0006b4800808000b304d6d48022c5f2c80090069b28002c0458f0015a065994000208023f903a4f880280819189002328803c0801a2305c0d08012335a6c003e08000e9636910807c34de68001e080585d001f44802c01c984002808002d70800a210051250014c60c2c00fc0801273004dbc80a00bae6402240946227000034816208c8a49000088836c7c92700018198580001c08000e3086178803c3fe2b000b653003c023223d000001e0803ebd00207c80420800989069b4080180805053002eb08030,
  0x80121f081880801259e22c002201d1d8006008441df0001f88180080041b14aa3882b8080079f0037f88002081b4cd000b2c8018080259d01619c8082787470004208007bb030804801e0800dbd0710708008033ee0007e7c7b2400220523e0002a01a4b4000208be2800a808001010deaa8801c041940001e080127d00360c800e04077800120815ccd00062c8058080028100b22c802017708c00cc08655c30000bc80f00800ad92126bc81b64c0cf003c0080166d00ae50828808012df001360800aa65f54000e0a09f0004008044fb04e5d0806008960d300003080060831cf3000294801208211a9000540801808002a1477090803c0801df9005b388044080011b0cf350800cb89898008e0800d69021f54803008018d9017844802a08be03d000018804e0811b2d000d14801208008f501a478800c081a20d0001508048080010703a4408018060c90002c0801e3d002098801c080004708000fbc4e001001e,
  0x80794b000e048012080142101ed20801805dbd0001e4c44b40044050dc400100d293c001e56ccd000782bd0a0001a080059917da9c801219cd1802ce0800bf5004bb4810208000df023e0880f6080444b0003e4811c080bde300122c809cdc75cc00120824d6d0008d883f42cfac0002408050b700034880120801835000aa480320800151b47e108010080011b7c52d080500a45f150000108018236600002a0800337080444806608019990034a080a0080a58b0013e080c808005db00791080ca08067190005c48056269d50003008019a901be3080840800f29006fb8808a6ecbdc003406435c004405fe1c006408047e1008c04804203661801762e81e40010080134f2045dc804408be27f0000a4806a080352d02ca3080ec08018ad002d58804c0800043252240802a257304020008003cbadbfac820409737a300001480fa080022d080025700be51018e20e40c000a25a4c00020,
  0x8016330180fc8048080090515804c801298c430001e56ba040006331fc800560d550c00220800b8d02374880900859a610000d8802a084aed300003c8050088f8390000dc80b260c8a000d408009e3a9a498800a0802581012264800e080065b005d6880e2dc8e940140220a7400769141d80020baa928005e19effc008a01dd7800140248e00084038b8801e6082d81d0000dc837e48e6f0003c08031db00081880d0039588002ad0b4bc001a0800503555eb0801c04c0c8002a0801c8b05eca4801217eec000560d4f3c0054ad0adc009008054e9006ebc801c2ea3c40032080011908003fb01a1d1000a080835300738c807208006d904fe78810e081794b000edc807203bf5800560ced6400b2917a180002080179b01d8ac801c08c304004e08017b3031470803c08007b5012b88801208002a10164c4800e049618000a,
  0x8065ad006e7c816eaf77000276080184315c684807408020e70564bc80280a4bbff00000c8038080f8ab00044c8028081e557000ec4848c080ba79000174801a080003d04b550800408027e30014e88042080002b13b4ec800e054b98003a0879597000024800c0800455038de4801401aa6400300800503d58fe4808a744a00002a1091ec001628ea800044369e98002808001190800425018289000208490810003ec803c02306c002e09b55000080806fbf002b4080220800c0700138c80080805897005834802a08036bb068f688016124dc40014082b3070006bc80d208001070fbc60804e15c65c00660256d8016e29f84c01080800329038e0481681ed94c034808002b301ef2c80360826c530001008022c4748400120801c1900aed880140801021019190804008007c300ea9080060453e4003043a58c00b4086d531000024826ca51834007e080c3ad000e48801c08006f702c4308006,
  0x805e730006cc802c2d96f4002206d158001e0a8804100000c802a08001391ee26880140623e0005e01b414005618cc98001e0800d01180d1c8022287cb800180802c81007368807e08000df0791348044080a039002df4804e0806b2700f57880f40800329004e00802c08002870319888004080050900b0a080140d698800581b59b800120a2e34008c080006b585fbc80168b75e00018080edc5001e30803c04e52800561c882405d601e86002887b7ed0002e08752210000248084122ab4005034678c004602bd40002a38ad44005608007c9c05b40802a0800a571bdab4800490f38400423e4ae000361c21d400240281f4003cb540640026040078000a08017231151c480029493f0001808298cd0000e080220a92e2f00000c806008003a900a47c8072080beb5004338804202a234000e8d7078005e,
  0xc3ebf800a40b1730001e0a9bd4002808057ef0008f4801a0801741053f908006082200300049480040362dc0020081131700071c8012080370700045880480827e230000c880d6083dbcd0004bc80120804a0f000738808a178eb4004e0801e170053288024080116313f44081fe039dd4022a0803d190060b08130483510018c08008a50069a8803e082cfd70002e4803c080022d11f33c805801d97c01e0081b937000bdc8048224994004a3b36900054d3ab48004c080007f080017f048331005402e27800740801c2d0cb960802e081fdb9000564800208147050004c08012080abfd000974801e0bd2e0005a15cd540066080202902b5e080068ea1ec01420800de7001ef08026080273708cc3c80a61b973800180472f8002a0800c8304e444803e0227c8003c0805cdd000bc080581e519000d408029ab021508818c76f5b005c266570c001a0bee280052,
  0xad01750000088030080078b002758805a080010f0800257020b05002a08046c9000340801808008e907e070804c544158019a097f9400066ed818004e08012af149924801e0801ea107582080600225a0010c2abcb800e4080173300bf40842c08131390019f88068bcf4380010080181d00af388038080055d024a78808208024bb0174fc818048723c0104080017b080032901bc15004208011e7045e08801201a3a4000a0800d214fb6c08080080045d018ec0800a08000df0dd5a4810e08000b508004cd0581110008035380001e12de04000414fd3c00020800ce3001e08801c0800089245a00802607835c003c09269af000014804e08003d1046360802a08005510089e4807809812bf00001480527c2138001a35804c00903bc13400302751dc00700a596c006008002f91b2fac80a21528e001582053d000547abd3803e2081474f001dac80d20801e4d07c02080140250180010,
  0x8002ef050c78806401ad300014071678000611851c000c673324002a080684500b1b080480801a930103c08030080564d02fc20802a2acbcc004008009a9a2a77c801a0a5be9f000008806a9a2b94000c0802c0f00261c801203d6f800145187e0000c1aa2c800b208007f7016134809e09cfbd100000882b60800ce5018684807a087d0a7000038817a08003df06080c800a082f16d000600803ed4d6c400e406cd3c0106080037700e4f0802c01cc48000a0800101080060d00eb4500140285c4000608071690002b080b806e1600018d6323000a2419d3c00080808bfd005dec80ca081ac69001188802605bfdc012408015c500239480720800d810170d0809c140388008628cb8c001608152050001e081ec6356e80288253fc800140802d8900d25081600805fe3001350805c164a380028080105100fc4880240800e8f007080800e08013af2cd604801e,
  0x41347800b6080491f00115c804c08006d300828c80083ee78c006032caac00064b03e8001c08e980002c080940100873880be0301a40012d80d38016a1db6b4037029a0b4004803b9dc001e080733d005868803c06111000420824193000ce4806c081c1d1000204803e7840d800180801a2f00096880060881a63000064805a1dd1e8000c0356f0001c298308047c080afa300098080ca08002690b10e4804e026a90001805346000080800b11036d30803ccc25b8005e0800cf100621c805008dfac002e0802737005be0800e080254b0007fc804207bd4000ca058e5401a019ddc401723f5b680042b49c6c00122aa0e000d47f7de800040802ba3006e10803811dec0000a0843ed300009c81da4eb83803ea080756b00056480201cf5dc002401c85c0066031e70000c,
  0x91690004808037f3045620804230358c00ba0806d2b00b048800a2810340054080032b0062c4801e0800a855ba73080320e3a0400400802285028d64802408592c10000e4800c0804393000564806608000131931a0800c080062b005178801e080010f01062c8006080033b03c000806602e74c00c8080aea700481480426a136000244aafb8004098317800061147a4001802d0e4001a080047f10bf2880100a51680020c7ad6800a60ab21f300000c812826d5bc047a080446f0151a8816208005930524ec82880891c8700004c801008000df24ccfc800e080fd510013b880283839580096211a64006019086c000e080831b000350800c3f90e8005e0800503572d24800c01c50c00cc0803b71004464803808001af01f5f4802808012bf0288fc80080cb6b4005e080b46b000180805a083254900008480120800301c54018835608034bb0579d480a608000ef019050800c,
  0x80a0c900409484ea08003130cff3083d4080015b00fed880180847a6b000098806a08ace4100003c8018080099b00bdfc80060812413000258804e080122b0093fc80726c9798006602fd540036051ed0000e06f31c000608007370020188010165b88001e111c24004a061ef800280808f590018a8801e832b84001a08168530009f880463d28ac001a239a380012024754001008006d97258a48068080092f52f54c807201af60002a067a3c023e080038f0800641005fd10014080e4af001048802a0802e1f08af5c805402b8ec0036aed90000421a85ac000a314e98012042a6380014375200002e396e4c0014080319f004e74802e1e65a00012081de210000fc80200808e5100692c80c408002bd0075e4827e1c0558056e097584000e08086210073c08012d9afbc00160800a57061dd0802a08000a721c7148038080169f00166c801e,
  0x8005c9008274808c9e95ac00420809b1d0061588048058c8800fa9fa4f400200b9506f000004823a7d303001e608e364016c08008a500a68c8006080136700a6e0801808007cd067bf0808c1a5948000608017b3002d8c802873b14400022058e8004c34f920000e0812713002f9c803a08001a509849080cc18316800440802f4503947080700802531003e70800e0840d450004f48016080201b00070880720800c1100824480c208016bd2ee16081f0080042d0800443007ec100e008004a9080059500638100722f7584017808254c90001bc83a40883299000064804801ce8c0058080023908007130095c5003e02999800be08003b90072e480b008238e50006ec800c1b9acc000a08020e310fc208036c0c6cc0008080050b179b9c80063e2918000a080410b000a2c800608027af0047e8807808004d501d148801208001af01e6848078080453100498c801e0806943000c78803808ddcc90000388004080078d00c840806e,
  0x65fd4003a08013df0034088168698d18038c08028df04d140800c0801241006ec88034080158331c140800808005db01f090800cabe8d8003021216800400800b5d0065e8804e137034000629f850006008032a70058b0805608002ef0428ec80165f620800320886a7300001c802e43d5680098496b2801180802c6906277881b203ea64009c09efad3000014801e107c00001c723a98003e54833c001604dbe0005a5857a4003e09c57fd000010816e099333900001482a020b514020a08079b7012640803a0d9bcc003e1223f0002203a1ac00065d7080001e13e6b400240801d4b0373d480120800eb700ce28800208359e30001548016080b50f000e2880b40803ff10009c080120801cc9000b7c8108080102100234c811c8634ec0016080c4f7001518800297b874008262c3a001040b1c0801180800047087c4880a2,
  0x80754d00052c801e4f23e0000c547568026a03270401620802a73001870806c080c31100791880220803daf00105c80300522fc004841acb400681b44fc001e0803a1500198880284a7588005403b52000421de194000c080003b0891fc80aa080048bbdb4b080484cdae0003c0555f8001c024bd000a8081d0ff000ae0805a080685900522c813208005db009fa88168080f743000b5881d60800fbb0369948022162dc8007e080149900309c83f644b260006008041f9000a20803808086c30009108034cab378007408001cf08002cf0367a10018080089f028a30800a080080503246c806226b5380054233290002e080010d08004630420cd004e088f4610000a8801408017230048108042de07cc00180800607015f64802208adc8003ec9f5d4005e08006a3002be080c850cc5000ca080037766498c807a0800f4f22dc48822608016d900b6dc818808d15e500002c80a8,
  0x801609000a6c8034080c4910012fc80c80800f7f00c4048018080047f01e2a4808a339598000a0800abd00f5c4804201c800000608004b10447cc8044080b6e3000fa4808e0813621001530803808018071bb0208052080028d00f714809e035c0000ee033c24000c080bd6b0008ac808605ab0005d60815d1b001b2c800a062f40002c1400a8001c3619b0001808007d3001f8080f8128c50003c543c280052080021d0e47bc80444cd05c00120a42180022080a5e3002e5c804e0803b5302a88880302d37c800440dd3000064a7dd680018c69f7800260801e890026fc80225d92e80018080004f080009519c3f901be080144d049874803a08f058001e0807dcb0040d480c00801d99007adc802412267c00860ce13800120ba5c0b0000048028080134521fb0480e4081c5490000b482b40800c9d00cd54811a02c530004608adbc00184c8744008c,
  0x8008ef344c44815a5a798000c0080144d14550080680861967000170801c0810e71001b488078080d5670003d880242451c0004a31477c006c080037706a0f480126a157000100a9d1000bc09e0e93000008803a08000f1022f74805008002e3006694805413eb3c00e40800581034b2c80600801d89058544802208000c114eb30801e0801bf701895480060800b29103908802a08002cf821964802a08051f700e8e08014080722501931881020235dc00ac08006530094a4842e08026f5000ac0806cd4e388005e035d84010e0ee7100032695e3c00e44b1f84000a03fc30003064d4300098080008b07e8c081c008014751f7ac080980571d000060803b1b0009d480c0080049d00c454804608059db001d8880b69c4b7400060829f170000808004080276b022d88801e081d9f500087c80080802f410045c4800a080546d000ac8804ad5f1f400b2087e6f1000060819884ae90018e,
  0x80161b000e54801e0a3a5e300000880880800b113769c8800208012414190cc803c0807e6700284c809c080064900e03c803414049c011a080045501d958800808047230009388120084f1270001a8819e080da77001a5c81f00360fc00a2226a28001406af90000401a0e8004e380c04003008352c0012080b345001c3880140805c3900f1c0804608134290022a4801a08001cf0eaf8080241c6df8005a60feb4019008003d70092f480660800dd300298883145c189000ae8d3f14009448111c0026034120002808001990f40b0800e06676c00d82c3954009a469f50000e4b059c001845b234007840d6b4006a0264c000020800ffb001a2c80460800647051f908008080121d043a60802a7719ec00120f37d80052081c4bd0000b48012082850d000c6080b00807271013400807608399bf00011483080819d870016ac80100c953402d8,
  0x1db1d8010e08019cf003694800a912ca802ea3bc30c002ea36a88007a10000b5526bdc803a080003d08001c908241102f6081515500102480b808005dbd057748044348e740018081f73f0001dc81500a19140070080031d00510c801a5ff318004c0800c61002eb0801404353800d62cf64c0084080004703cbf48018c6fce40024054b64005a833bc8000808020ff002938804808008ad0694d88102ced9a4025810ac8c034c080351d00150c802a08000b5014058800608001eb01f194801e022740003c08137a1001ba88014492e60004002412000061293b4004e412a28002a0800071657624800e0824db7001168804c08002330f4290802c063b48002408004c7053570802889d780000268c47c003c08002b308007c30054bd009462e044002a331a880302100f1c00161cf3f8006010fab8003c0800b4705e560800e,
  0x9528cc007208005db08005fb00280900ea08d9c13000084833003b1fc005008000c50592ac832403e8c40028113d9c00c00800053080006504092d003008340570005ac802608001b1101a8080360802b7b03958480820801345056610808004fe5000d00296d000a803b8e0003e36be24001c0803e63029bd48014080044921f38c8004080264b0f9d2c809e0830cfd00050080360898fe700010c80062b71b80048176d8800240325100040080127324e6108012bc4d8c001e08004273a1970814a080125f01b60c822e0801c73011160827808000f10315b0827a0828cc9000084805439198c000e032f68002a050e7c002408000b507eeb48028083d57f00003c80201cd21c005a080038b006f888042081ec3d000854805208000610800355075b71403c08002e701c4588018080067902ee18803c0803afd02c91080fe3c89240006080268f0a9918802208009075d0834800608436a900004880860ca00c005a,
  0x8055f302292c807e08ac63d000030805408024df0bb1b8808c7bf170002408009d900e28880400800e2f014268805a03e9dc00240800f4d0055bc802c08027a7001304805ad1d14000703b7ea000540801c2701a6288036152a6c008c0f6eec00f60845d39000448821a080d085007ee4803802bce400a0082a3a9000abc80480803b3904acf4806c08021350361ec8038609cdc001e01b1d0004208094a50094ac816004ebac014608169fd0009808282d15e5c001608003d100d050804208040a300141c8006bbadc0003615000c004a083876d0001c080f07d1be0009408000970225d881700443c8000609a1cc01c843583c000a26176800260802c4100622c8004026814002a8b398000ba5f5adc003c08000b301755c805c08037c900589c801260f9c800040805c33000ed0800e0809ca300064c802a0800469100040801c07fa280006,
  0x80038b0111308002c551ec0222080009d080026b04b3e9003a26e2fc0060380b5c00603497ac005a0884a0006e3300a400d2080005319a6e080760806cf500197481dabdf900003e554224000a068130003208046790017bc800417d7bc009602c9580014080a5dd0052f08090079730003a9775d401080801e010a5c84802cc1b24400d6080457f01b43880c60ee50c0014080ef2f00026c806c08050e3005c54802402a0c40030c8f3a4030c335804035408007ed03acf4809c0800eb717ae6c80120817f5100059880a6ad6d84003008202bb00114c803212ee780034cfb940006c0800337008d4880840810967000c60801e01df94004e6821b8002a6ee404001e0800d3d002178809c080020b00a1408008081ddd30006d0809002f9b000063ac36c00880801669009264801a080001108006830e86c1000a05805c0030,
  0xa10da8003629ad8c000c0813e7700041480380802605000ab48004058e3c00cc08281d500024c834a080006503bec08124081bb8002a0802b6d00752480061fa388003208000ef080015b0586c5004608000c108000df4ab669001408025bd0e12808028080611b0130b0801e8e30140030080055702ee248024049d4c00300800c250616a4803e0800481004af08030cfbdd0004c0800167080025f0bfda9001808a0841000048805a0d5d8c00b631c3a800a6080028308002e700c51d04101732ac000c082a81500016480c008003d7004b5c82c2082d2c30001e0811008006650d5f8080121fef6400120827bbd00006880040802e010135f0804e08005d1147e7c801808010af01c2848012aec240002608001df13b3d4801c5beccc004203ac380128102c2800162ec11c0032080644f00be88807e0804bbb005bc481da08050ed00099880760859e6300003c804e0a4460005414008800b0080083f020a888004,
  0x440a880010041c28003c080a4d50036f08024080048b00b2f8800e9450ec009a0800a81003108800c04ddc0003c2f3bf80032080a247003af4801c0801a2f018abc821e08f4cd900001081480800d0300162081a409a66800020447040030082b45700034c803007d80c003c0ec4dc02b60801c8b04d070817c0cdec800640810639001d708042642954001e080008341f370800208015370032fc803408006c5105894802c05fc0c0028082a79100078c80140800af12597748088054abc00440801127002194800a080153d0ed3d8803208007cf02d9f48030080121f001144802208007db4b0180807e874f7401ce4a638800606eb8180230083813100050880661c681c000a0804c150016f8803e0843ac002a15131800a8080163314cd988330080637d00554882166f3c74001e5a4a0000120800955033e14802208000132525e8800608ce5af00003c8012,
  0x805245007e74800c034a5400b80800bfb01f29c81e20802405019a78805404f4f000220800d7900cb9480420822091000eb880620a05340058080cc590008ac803008020b10127ec801a2bc1c0003a08003d14443e4803c39005400120800e3b06f09080e60800f4f0e6dd48034080f17b0001d4800ca7d75c0092337840002818afb00072415f4400a45ea26400e2180000d12f30080e0c8264000c40a74d801260800a210058ec81fe082fb190001b08096033024005c08001f3114d4c8054126ddc00764cdd7800a208041ef001134805408002a530378c8020b72884003c063cf400360800b1b0035d88060ae07b803102443f8013a0c18c79000004800688da08002812511800b02f8a7800a20982b400940800359013f7480080fed2c013206e408006a080018d08c154804e081929d0001f8808408004817eb580823c,
  0x2e4bd4003634cad000120905c6500003c800e23b930003008043f9007870804c08006070b3b988072dc8204027e080173300476880cc077ea000540800d031bf8d881a808002690e3e9880aa064144001608005fb350988802407f26000f047a9000018080b40d002d90802c058e88003408159b30000f0803216f864002808008c309ac2c80c25e71c800e4134990002412f128001608007eb381c24806c080aa8300018c80360802ed3000dc881520800bcf051e14806435e65c0050080031d08e7ec817a0800595004328825808003f12e09b881ce0800935260854804008014b70433d48006080009d8b12808012080cc910004d4800c08000592ee12c80722318a0004408049df001e68803408013ff2189d080060803509000a1480f008041e7014154800e2fd4e800100801537001f68801408004bd0069a08040886e6000960608f4006008008bdbd207c80967cf0380002,
  0x95f6e800480d3f9800060863d4f00012c805051bf44000a0800a21007878801e081289b00021c80b40800035060054812210351003c47b3bb8022e5371bc00b0095a440006080118104a540807c0800125080022309c4f900aa0802c39000e3c80043966cc00300801ca51b8a3c8032080266f002be88028ac6f9800080800dfd0666088016b9d264003e12fee0003a080089b2c1924806e08873cd000050802808002cf117600801408024f5002e18800c086ceb10001c0815a0868fe900015c80240801c4f00a59c8050081771100032c8012080017f080033d01160100060800e2f01f5c4800ab40120003e48a97c00d6080328d099be883983f9578001e08011d700277c802254f5580054080166900c1e0802a08062ad0031a481b203998801720db12c00201fe2bc00360800233976b28801e03ed1c0240080137b001c0c80363d6bb00078842200000a08003b907c4f48018,
  0x8027730117a8803c08000c5305b8080300800acf0069608008080e38300023080d65cffac006008871c900003c801808034af00054c8006080006b080022d047ce90018042fa8001a080006d123af4801e08006ad04e4588064dbba00006e08005ab01dc548046080001f08000351aa5b9001e0802a97001eb48036080b7ef0001508038188a80001e13c234004e080d8a1001268802a0816055002d14803c05df5c002a131638004c01a670011c1d1ef803be0ea2f4002a08020e30e1cd8807808049ab000678806608003fb0db00c808c01b48402580800d0f002df4816208139510002e08144068dc8001c0801a3f001c208026080434f045e24800409510c000c0271ec0012030e700024080001d08003373cab79000e11f054003c080645d0182ec801c0809a4b0030fc80b40801b7f002d3c801838db1c001a05f7d000960801df50162c4800a0800137921990800c08028ed04ab08808c08015f702840080dc,
  0xb53f8001e080631d000cfc804e0800e9b05cd00801e08000e31cc884802c08ed4a300001c800a0800287006558804a080358f002eb4800c01e8d4003a08143e10008888018ac282800300805227001338808ca52cb0003c08007270078c8829e08061e10025448002486848024c08000b5080018d0157c1008408026dd0172e88132080b0530005a48126348778001626e16400720859c2f000048808c0800e35055a608040680be0000c0800c6d007ae88024080017501248080e60407a4005a080c1e7000a008040029880003630213c003ec02d5800041eaad0004e2ca8dc005a0800455070d40802a0810895001efc8024080aabf00120c803e0803eb9001dc8827c081b0310001f0801e190ebc002208013570014d080120824c400e408007c300e9f480480807f390013ec800204075000640800a310479e880240800199080028301c621002008001a3b6936080160800737002d8480b40807a27001e6c802a,
  0x3ead8004208052ab00065480c6d3ad48015e642eec00fc01f0540040080033704551c80ae08008ad0bac7880480872979000078802003974800300804255006d8880360818ed70006ac800a09782df000018802608001cd017efc80ca3f3ac80006080009708001bb019795001e08029470035708050024ef0000a080081521000c801442d48400a20819d2900097081f603bc1c008003f45401f60a9158004a08a3f9100001c802264734004220802b6f003dcc801e08007cf0107c0800a0ca044004808028490e4aec80120e8ff80014cbe5d00054333cf8001e023c8c0012080dfd5001d488028159b88002a080031d026154808008124b50004ac808808065fb00050480020a6a90003c081d813000758802ac5884c00de080013304cf788358080022300cdc88014347470002a08032f3016e34802e26ad800038200000731189080047994280018,
  0x96df64001e411cc800240b37100234ac5c28021c01ec500040a239300008080fae700104080160800fa3009d2c8050af2c44001c080004306f054801e08000a33f7500800208000c7027b5c80520812f770006a880540819e91000210800e100003522ecac801e0903980028080047f925cf8801e0800b93567edc80f0080042700d4c4802a080107927019880621bc41c0334080006708003290d0045000608030d100a9208056b7cf2c008a180000d113da08016080006114d15c809608121d9000b58815e1b5edc002e08000975fac30808c0809f89001c4880e8bb57c8006e0801d1b00b63c80c4080115f1939748032080074b601e8081601200c0004a55ddd4000408be9c00320800b57010840802a080010d07be6c816c01a3ac023a0800971079260800e302c9c00340807e550005dc80963db030003c08000ef160788804a89616400420816735000320813815fc500034,
  0x809fb300040080120fd714018a89a8e801dc0b30b004925e022c002a06287801506febe8006608004630aee5c800a48c0d8003c442320003008079d500084080a408016391b32d8801608232c900006c80240fbc34000e07188800302ae098000a248d9c003c0c97ec005c02f0ec000a08000df016e30803c54f0a8003803ea0800cc0802b27001390823808000b302244082ee080f0ad0000fc8012080007f1f6bc08002080704f004a54801c4f3b840066080018d3fcdf88020080179b003b4881a211d42c024c080035f009b64804e2949000020080078d06964080040cf2b8001417b190004206dc7c003a08013ed0a801880029a2e3c00040802735017844800edcfd5000420804f07001f4c8012080373f0012f882e2080047f12cab481a808014750eecd4800e2b3af800100e9ad800b4080018509ff90800e,
  0x80355104dbc08166346b0c000c0ae7a4003c080074f0032dc811add18d000260803dc1011fe4801208002f50057408088410a90001408002810a84188324081178b00044081f808004631325f080060806ceb0067dc8010082677700006c800e0800f952e81188042b63ffc000a08388fd0000908012116844003e080151700a8d080283d17000008369f50004c351738004216ca64004208006d9404f70826c080004908000df05a939008e080036d00f7a4809c080226702d5f4836617d1c8033009cd809000018801e9fa17c00060b8a100026080025102554c8042216fa000100800043038f40805c08021fb000f08802489aec000600801fd3008e00801001e5a0003e0801ab9005b64802a381b5000222eae74003e10cf70002a087837300003480a2080073701586880240800d690027b080300802ce3002830808219ffbc001a08001857820188028080b7050001388044,
  0x8016f909c9a8801a1e7d8c003c08005650999bc800c0801231002eac804257c55000365a1f9c001c0a224c00d208058ab0019c88032ad51ec011808039a1002bd48002080017faf99f0800608000b380b414803c867bec00280696e4000208090850012e8800408078770080d0803c3f30d8003805462800b80812a4f00235881d408007c306b1908326080013908001a5014bb502dc8f05ac001e08004b100a91080a008001330edf30800e080183502ca6480d202a250001e02c5b4006450bd94000608003a11559a08008081140b002fb0807c080038f235308805608b5ead00001c800a0838e010002b88078023d78006e080092f002944806a08003d12b9a888062322474027608004071e38388058082dc11000348800c08008710beb00801e0800c07069d74801a23761000226f2244006c08004c10104dc802a54f960007a08bcd1100005c8022080095f00db18806608087a900030c806e,
  0x84414100003c80260b4f40002a0803611002c74801e080003b062570805a3a613c0066232b50001e060a0c008e772e4800066f408c002604bb800192080224f0b606c81749922b4000a0815f35000a20802a080268309ccb4818248c17804566cf8cc000a10000250b7f48806608009ad1c5b64805a579dc800200804c01000428800a080052f6e18348018080014b01788c802008007130071848054086337d0000748082080012502bed8804204680c007208002e727c6f080301d9fd000443ffdb8004602e7ac000c08000e502bbe4801a0801979000d10809a08022ed02507480b479d51400564ce4b8009c405f50003c08006ad03f9388028082519f0000d8801e0804555001884806008045c7000384807808002dd013ac481b2143348061604b72c003c06bc64001a0801da7073f40800a29bd340084082fdc10000b4800c20649c002a,
  0x8cccc40096080263f0262c880c8082757d000988804e02e42400100802ff5001d1c809004eb94001a08000830376d880400802777003258801a285e54001208004c1048fb080280803ca7001bc0809c6eede80056096e8c012008811ab00013c80a0080056505844c801e0801ac900eca0800c080c0bb006eb880420d2a140012110be000c01deb6000e008216b3000b20809c09a8f8002a0802f11013f7c8012080034700cc10806408017cb037c08802a08009a300788480060817239002a18802408082bd00f48080240800265009a3881380807af9001698809c08096fd000330802a080265900201c801818510c008a220908003c08001a30715808060bff340000208045ef005f8c80be025440002005bf000042080048b08bacc807299d7f804360806697002f9480120428e800020800ce5008e6c8016081bfa10001f8807e01c7c40138080c8530005dc805c08005d500c9148094,
  0x8001f71518008002347f3c00100c5bec007a08107ab003f988072080059302de3c804c7ffa940078080001708001afc278c5000208008530038f880283a915800ba08554390001748078055c2c000608019ab00b98880fe662dc400d61bea30003c0800737136f08801a0810033005b3c801008042f1003f54808c0803f790022ac808266be980236080d4e30007e4814271b8d804620602dc0014080cee700261480360801a6900166080a208005f308c384804618a470003e2f4fc4002a08027e3067b40801e01b4fc0064081a7ad0009fc805052622c005827bf040026d5002000340b35f800020800151035a7c80060800bf50315888016080e84b001a94801e08002934b2dc0800c080ec0b000c78803c080089f073e308062083e8a300005c804e08002bd05c9908016021dec00440802a550126ec807208d398053a0803aa900047c81020265c0000408018d70074888042,
  0x8005cb0106548040cdb384004408075a7000bcc801e08043930299c8800c0443f0001201ee24003404ea8c000801df24002a089bfad000020800a17add40008080079f10e76c8066071410000c0800a7f001f28801e7d19a4001e080009508000c70279a100120801a8900276480be08001fd009780803801d7d00036067054004806a29400240820659000adc800408372610000cc806010dc7c000c0802ab9012b04802a08056e70156d8801408b630001c240588007a1d9dc4003a080474b000d5080506ab590003a050b2c001e9f2b800002038804009c08031a906aba4800c0288340016da4f00013425c49800cc1e890001c80800d550956f080f02b4d500192050c240084046da4029e080429700085880240800ad9002b2080203792a0000c4b7b28001071b3f8002a1d9964008a,
  0x804115000dec803e08002594c583080600808ce900389080b2089d9990000cc80f006477c000c0803001003da480441886ec0072080125f0345b880280800d2132d528808ca5f6a0000622c6b40028080004f05b71c801e085c98000e039514000a080553d003168800855da98002801d1780014af7530002a0804b6d001f4c82883391040036080b755003d0080640800af103ea1884c47586b00240253e10000a02259c000222ec68000a08004cd009fe4801a0800edb025f10803408006410513d880840de5a0000c0801a2300b2c88008080181d001208803a08006112010fc8020020ac400064d2828006a99b81400060801edd095448801e4aa63c008a85645800504644c801e4adaf60001209996c002094643c003039f40403e8080006105be3c845008a12c002698afe000a0024f60001a,
  0x80111501fd548172158ec80012080251300363c803808008e926e3e4803c4123c400780c6c889000004808808001610173c4802604316001c80806d250059f080ae0b2274017403977c042a08050ef000ac880500803d970010b880160804be500045c80320b0e2c1000008802808006533de4c8801a0826c40022123480002a0805a85000504807e03a4d00054a8d57800440802239019c00801c080081500ddb8800e08251d100034c801c02c724006e40a578009404b8700054080470f001cf880a40803e05049d8081562e912c002208000c508002e3042e71006c0800b9b0d8ee8801e0de39c01700817c170000dc801608012cd00651080141a93780012117664003a08000473b8e3080320d150c000408001018ad70480060af0f8007e0813c7f00045c803608000e50ad010801a1cadc400100803cd1002f948002080262904e1288028081e22f0000a8810e1f5c5403c0,
  0x8029ed0047d48216061160007e080023303178480060fc068000ad2ce4c0024080004703744c800e0800c0b001420805408007731abb28804808001eb00b798801c0806b59002f7080360802d07000e1c809e0906db1000028808e08734b700006c803e0ce1b00010062d90000cc19a28001202fdb40066036258019208088cf00849c8036b0a438000e080123716c78c80060601900034022308004808192590000d883a408defb9000010802408002c5005ed880dc0806f9b000870809e0ac9fc007ebf544801667c6a1c02640811e6f00051c80181259dc00740b8714001e05303000363b10d4005e21b6e8002a08004e101e80480141f67e40012080747b00ce9880246696200018080124100c8b08082766a94000627a320006004566000542d09a8001e080069d0287ac802cc864a4003a08000a30af9b0804a,
  0x80109d0314608018406f900016080138700198c80540800f0700258c8006080036d01ee1080500800b7b0539308054c93f98000602b69c001e524e00000a0bb9a40054546f6c00060807655000f78808a080094f008634803e6336980016080046330addc8014080389900577c801608001e70312d8800eab5114001e03a7b0008ed035cc0014082f3c0226080a05b001a408134080031d095798811e0800c1105c0dc8182d0c3e80030080f54700062880961892bc002a080203300746881a2080016f0254dc80ea08005ab22c26080b008000bf08001af02dc41000a0802a890380c48072085e78000803f598001e1b798400a2080016f08005c9016889002808000590800095a11ee901ce0801c990d6674805a1e3678002644092400060641c0000c080cbd100183880940800bb78d2580801e01aa2400a20800305341700804a50d85c03c608006cd0279208064083b6090000788026,
  0x80335b0061c8800e081b3fb00013480060800bc31126d0807cd1f4a8005608005fb03b404804ed3ab7000120e5eac004006bc0400120875d7b00013880021660c400ae1193a8003c522550004c282348004e115884039e080385f0014c080241442980022081c1b30000cc802c156064006c02975c00040804e5f0042848060665814004409bf8a100001c80723943f0001e08020ff000a7c806c0ad41c04602836ec000ea1906000301f808000160800ab548378c804abdff40004008068c50036c0800c08089c3007998803008001d3017b68800c6b79f00102080052f0168fc8006dc7be0003c17a8e8004a8ec1a400b2082405f0000f082780803929008ec0801c0800d01005988802c281c500012024e5c007e0803c29003470805e0817bd90026f480bc0800bb71bbb9c80d008000ef02b52480ba2704c803d4,
  0x8004fd00e6208180081abcd001ba08004080334100046880260802ba5007864800cc7de3c00a0271ecc003808002f545a624800a17b950002401f9f8007e080003508003370cbf3502120801bef000848801c0eaf30000643ed5c007209fea00108080017f02e650c1ce0804c0700aa0483f60869bdd00013880200400d80012387e140046368e98000208018c700e54c80220800c2510f050801208343b700006c80740606ac00060618e8003c06b180000a09d20c00aa080005905bf8880720282140066329f38001252e404001e085cc8f00021880164ee544005408360400745f6644010c0801ec503846c81be084f3ab0000b8801c9022800008027f10001e080127d00139c80360a89b800400801a2f004728808c06073000660805d41005bf481540801ec7000b04817a08f2bb5000018819e080064105352c800c762c3c001e,
  0x81eb2300009080140801a05027d18804805f4e800420808357003a34805808033a3085bb4800608000c5c685988012082b1bd00018c802a0802ccb00846080420819df900102c80a40800aed432ba48012264eb0000a01a2bc0042020a78000205fbcc003c12262c002a080f21b000d18800a0812dc0074aa1e7400462cfdc000b0080af8b0015a080c6332b8402860802e0100aff8825809835800ce0801241001f0c80c6080156b094150817208013eb03db9c804e08001cd874290802c09c878001285cf1c000a7e2220002605d3a4001e058d68001e3758fc0070080131926d33c80c608026830672f0804e080023339953480320dd470002a080069d08096c80a008005db00b00480e018874400900801537041fcc80720802c5700c3b883700801d530019988006080118d0170f48036080064d005880800c0800a6f0076f8802c1091b001aa153c94010e,
  0x899da8008a6b5a94005a08000e9080010d01d10100bc5c945801362aa89c0060098698b00000c812808010c1004024825227ee88001250caec000a381c30006208065fb0035fc802a8fb468003a052b84007208001af3f2f4080622a35ec0034067e8400420800aa9007350807a080025f01f244801231dcd800a01ffe7800480b70d800ec080094f004b7082ac25c048001c081a4530003c08008ac4ad0000a0804ed10038c4803e08002a5017f208028080458f040290801e0822da7000fb4805a080008b110ee08002496cdc000a49dfe800ba0252e4001e091ae800325fd7ac000408005cb0167f4803c02f6c4003e0801849021968800a79d8d4009208003a17992808004308b980096080063d20be54801e080028311d390807e083b9050004ec8084cdb30c0084264cfc04d46862bc005412b1540012,
  0x370c800c0026ce800127428cc004a0674500018ac610000180804d0500097080120fcea4003408001e7253a4c801a964a300004080af5d002358800283ac740078080249b0011d4814804457400420800617160e00809c01ce1800e6080300108b65480ba051b0800ee05372401da1ad438001a063c9400a2080a97f000c80809408002f909a788800e082abff000454808a08008e90c19a880120257440022312b40003c08e9c75000048820023a18800b41e71600060433fa0000a080f87b00030c80660800de7008dc081704bfe600052af343400660800851067b90809615d71c008c24082c001008012470164f480e604394000120a56c4001808011e706cf94804e66cfb0000c416af8006408400e1000330800c08cab3100004880080810f69001c18803c080127106f97081fe2394ec0046,
  0x80021d010000802a62d58c0078d82d64001c099894009e0801b5900944881447ab7c0020415db280234087a18f0000d0801c0800bcf031908802a3bbdc40006080060d00886880549ad310001a080076d16c9ac803a03ce58001a03f8fc001208007f7a79930801e0b0a4c003a08043eb002b208078105f90005c080031d00816884560803bc300c8548046080083f471180801208012c1000ec480260509300034454ea8001229945400240800773009534806c01e93c002610dd5800be080dfd500209480a2aca898000c081f0bb0000c0809c080044300c64880aa08037c90068748012082d2f50002f0801008112a9000210804201b8dc000e0a1a2b5000010801e22408c000a02958000800800b510014808012165c74002808001c1013b3c801808008cb0093fc80441b3fec005ab3072004a4080015d01592882200d495800d8,
  0x4d268010a74345c02a008005990028cc840e0800161027e488018773a28000602de9c008423506c0012080006b0de940800468d1c800061ee9340026081ca510002608022028e84002a0800c6150df78805a098a9c003608008bd004cf8807a080013308001c1053675007011c7b40012080042d5e22708008121b200016080099b17fa84805a6e5140004e0805c7701986c80240800e6b02b8b48054081de9f00027c80720800727066c9080962bda3c050cb7a10c00040800a390237b480720800355516960808449d08800ae08056f30061ec80140803079091234801608001a519a3e8803012c2b800420805f3b00984c80120f52e0005c08001eb0a9408804c16ef900152080529300b18c807808279cb0006c4802a09bfc8000c2cfd10009c5566d80016044cdc002008202c3000614821a08053990048a8801814ca48003c36f5d00008,
  0x8004270054d8800c08002b303acb0806603aaf4000e40ed88005a02ebf4008208a86d700009080500800d0f18dbd0804c4b190800325138ec0010080bdef004d1c802a080163910bea0800c08012230678a880b408008710067e08042081b497001cd4801421bf740028080069d16641c82d808034ff00d694815405c4e401925e882800020802b4f0005548006197578004c0801f85001bc0803c080018508001bb0850390026027dcc004808017f503218c80309cd3b400960867a001d20807a1b00350481d608024cd0c7c30802e0c6a74003c1bf90c001ac92408002a0800fd300218c800a08007730109208026082cee700085c8048d93b1c00a202ab80003c08030fb04c688804c0800d4f003570803c081451f000bb8805c080098900214080700805dc100eee08006086da3b0000b48066062c8800ba080556f0006e48042116b50001e08005f3033d5c8008057bb40016,
  0x801237002760803c0802beb001428806ed3deac000c080d343002b6c801e0813613002d98806a21e94c00020800305036e20809406eb980014680a50000605df7c001e08006cd002ea8803074b5e8000cc2e91000c40804159001f68804e08069010220bc80f6081dfed001800801a082cc8f0000dc8004029c64000606763800ae5534340062055c18004808004bd0080688012177f2c007893c97406062fc8b80072083dfff000194800a0ac11000860802b6f000944800a093ab0007429b618002e307254006808002397ded8c8088080a3fd000414802c2fb2f40054080095500a0ac802e0800b6f0968d0800c126948000c080103d0085e0817043ae40001659001c000c334e0c0078080078d0064d4803608000b508002510a8f61415e08009430084dc81c2c71a2003360800b471478b480fc1c094c00660ba43000c4,
  0x6949ec000e0801337025b408064107c88000208121b70026b48058080325902fb4480ba08002d701371080380d6360002208005f300516c801890e064002a08081530001c8804a0800407080049d00a45d002822debc0096080002b38a918801e0800fe90040d4808c0800c5b00991c800a08a96c90000608270083a1570006c084e2047614002a0ae3f49000008802e4121ac001e080049d095f10802c08007f76a7618801e080da5f00168480ae0802e0706a6a0802e0803a2b001524802416326c00301fbd74000c14247c003c08001910eb80c80680c13b0d000004809008f4c1500001c80108fd4740008080240500563c80306977ec00a211c798009c080904f000250805ab56aa40046616470001808007134b7020800c080f3770001088006084868f00003c800e083de0008a0974ec007869fcec010c46db7400c60326880390086ad802ca0801da70039cc8132,
  0xb89adc002a08003551fe9a880680d6f5800820820167000084802a025da0004e080010f043ee4801408002d706628c80ac023c9400128b54e0002a081248700021c8086174740004c04675801520552c4021408002a504cdc480f8080bea90019cc855c08035d502e89c80a20800071080019111e8f1001202e734006e08002410800577008931000c2d2338003c0802cdb000620801e0e7bd4000c05d51400280806869003054801e0800607643e008014080064106ce1880180803941004aa8800a08010fd00267c802008484df000064801e0868d610000288028590cb80020080042703ad78802e081059d00413480ba08026ef08320880f00803401003d9881621311b400ce136fd800cc08003a1005ba083ba0290e401f2080acbd004768804e088131d00001c804608001d308003010138610084080b4c7001f68803e0802969024224801608004fd0043508012cdaed400140800241019a7480ba141b90000a,
  0x1bd6c0282080017b00c718802e08029e300308480200763fc003002795c006c23036c02689ca344008a0814b19001470804809348000540800905003768803c1e1560005c1411a800221a112c0284080064d004c24801606f810005001af90001608001cf00b424804201caa0036808000bf245bd0806c075268006a1171d40032080061101ac00801e8192ec00040805bf3002b148006030690005408017b9013158804201abd4001a08bfc4b00005080220802fe70006fc80240804c73001d4c80860801cb50024288022655f5c00e6082ed2f00030880fc082bc5700019083842774c800700804b0d03d668803e24a9e4001c08041f3003edc80200813a8f000f7c8018081810100022c802408014210041bc80102ad6a4005005a4c4001e080a5a900bc2080ee15969c000e044438001008018490a3008801a0e468c001c,
  0x8006ad12f3908030080007f57da1080240800649169818802c08008a52915f0804c0800883009be880c20ba02830000048096080161901a048800a0801c55013fa4803c08029f300c14480540d11e400062b88280024085d67d0002a0801808068ff00a2f08018083df150002408030080022302b02080360812fcd00081c800608033a1004d588078088569d0000788078080033500877881bc0a69b002ac0802fab00f73880140b44d0022c021198002c6078200018080050b003830804e0809c5f0013c480ac5ec1340006110250000c080025908ef08801808e0c8002408000df08007cf0140a10008066dd000243017d8006008007bb20c0d8816611226c0074080531500afac80282de91c003825fe2c005402458c000610946001a20801ad7000c9c812808067bd00493c81fe080254f00b2d0804002dbd0002a03ce4c000cb55084004e06b9b80002080016700adcc803c,
  0x800233b126c4801466dc3c0010080089b04e1d480380800b9900c764803a0800185099000805017a9e000fa0809751002a24828808000e5036a74826c683e0402c424c794001e1111c0001803bed000120ba0a40054080077902267c805808019330c4944802a08000470f8c4080322bbee400049c7a94005611ef7800be0327cc001e080009708001070aa8b100363c2d9c006621a9f800120810f03000624802a08023450021c08036080151f21cdec8014080eb3f0001948414080051b00e584802408359d70002cc8010080013704dd3c8054080003d0b6754801e080098f00de48804e080010703bdfc80a2ac27f8003803b49801800693c8014a2f989400a80847cf30000ec804c08003b908dabc8084080827b003f8480120802bf900bdc0801a373274001c1adda4001a080037300476080460f28a40050080743900061c807e08064c7000298807808004a9247238804c,
  0x8028c1085e9c8042080013302d870802a080033d00492c803e0810d0f000520805e2e6dc4002a080220902cf10801e3e8dac001408015670012ac80be08acf001021ac0040048051c84003c0807e2f008dcc82c0080949f00034480dc53069400720c9138001422c52000486bcab0001208008f572ad24801608044530078008014080268f086f3880402ebb88000815e4f800241f3d00002a080d565001f5480d20800bdd023ca8821c1261f00186080202d008174800a08000131e537080c2086b96b00002c801e0800e2700a33080a808003f5db3b60802a0803f4101fabc80540823d370005cc80460806673024768802a01da24006c05dabc002c0800ab501199c801c080051b1f2b4c801e19c9e00048083d42700039080420836011000144800e08012311752d080b40800745004e28809405e920003e0800287011d7c801208000b520d8c0800c0849759000088806a08051f502ca3c8054,
  0x800eef061668800c0800059080007f04cb310014528848005808003e581ab4880a4075790004c0859b6d0000488038023c48004c4f9110002a76323c002a08251ff0003a88006080064d279f8480300816b0d0002ac80180817cb700009c82f608007550fed808018d44410002e455c7c000e08e2d890000388184081102d00039083720814c23002a3c802617c620002a5e4614000405897400fc3c6b94001408000fb0150a4800c0238dc002e08000831cea50800e0b83275000004801e08091c9005a68801608001c104cecc806c080696b0014c4833608000a753d0d8817082dac8003006d808002808000ef01d538801208015970dad3c800c71210400620808867007bf880420832bb70007f4801e24e108000603bb3c00340800cf702d53481520908800084080327700f818806a0593c400320801a89016c408060101980005a540d6400180886dcd0000348394,
  0x1cda000120801b5907ac4c80a8080061103b5d48068080031d00f284801e29d6e0004808001070cfa70801c91a9280122080058f022364801607141806e00ad3fa3000008803a3d464c002a0ce2e0000e15247c008406aaa4004608016190bb530802c0801021001aa8803c375260007c080ee190001f88042121d4c00180810aff00014480180699b4002a0340b0001259622c004208c298001e080013902afcc800608000970b5980804e081cc97000b94806c080002b1dec14c0140800a6f00242c8016d69218004484f8f0002803fa200008080023900de1080522adc4400a81f176c000268acb8000a080358d02187c803c0804a8f0014dc8078646f2c017c0327bc04b0a2f6d40102400000273219ac024108488004608025810260c4804ea1661000620c9f04004610a040014c08004a30e66988010,
  0x1b528001a080281b00652c802a084b2e30001c0806cc261b8009008075b901b6288082082eb400180ca6ec007a0648200018143170009a0ab43c500000c806e08e021900002081440802e010009c880522037cc003208017ff02435080640852d8000e966224002208001bb080061f008989005a080013301ad54801a080050b0b26c0803c080052f03b6088022082cd400120801f0d01c02080200723e0024c080060702190884b0131438000a1fe1a4002008019b503448c804cdc287c002a0800bcf5d42d8800c64d4f0003c0952e2500001880064c0f1400020801f0f01989880280800e214422a8803008028db015ac8803808024850028b8801008030bf0028c880180455b800125459dc009608001071b1a8880120800c1109540c812009f15c002a0800097080013d03ae31001e0800aedc2a36c801e08270e9000078802601c93400700d6bb4004e08e5900018,
  0x820bc70008d081500800e5766891080140803e41000668803c059470002a0251cc006c092100900001480be25c4e80044030220007808051b9020db0802a080097703b36c802a669f28001c080bb9d0002d0803e106da4001c08002391464b4800e3d058000180e027000788a8260001808ff21d000010803422e94800120a245c001e4b676800021c07bc003686b1a8000a3f79bc0048115b8400021c78f0008a0801d7b006be48096082f74900005080280fbf4000263e0974001801d08c00ac0802ea3017e8c804242a428013e08002a100555c81c4081127f00049c80340800a630ad3dc81100801505120a7c81a20801f4b04f608848e0813fed0003c4800c080006108000b315bfe500349cc93c001e08002770087c080320800eb900c20c802e0802735001500801401a728004c62184000140800cc70253d8800a08061c700063c801e,
  0x2b30800660801949012bc4801e08000a317ade08078080dfab0013b0801808000fb2de400800604bec4025a083d95d000340808a7d443400ae080028318fb30804608ad8d30000848006080f8a1001428804a085518f00034c808a0803023001030811408007c900326880be1f184400060892c9f000060805a080055d028b0c801e080142102f43084d603de5c0046080052f03b658800264cf8400100804087018eac803c0800641974244800e080246b013300806a09b85c00300808b0d005bec803e16bd9001262745c400b80827905000084802003578c00360b1568013008c54d90000188066080031d07047c801e0800089033180802a08cf39d0000248020080013d01ffdc805a545b58003608004cd00ac0480343607a4003ed4dc88000cba1330001e0803103001064804c080120d01d9ac800c473d9c001a36cb90005408042b502c258801002da3801080807e710001f88624,
  0x8115ff001e8080b40801efd0815a8804208002b300ec24801008003b3080093500452500360800e170061c8806c0e18d00402064eb400de08059ed0022b080020813a59001474803c094c49d00003482be0730b800d60800305014cdc8006073ec0000802ad7000f60807591009fd48040085705b00014480d40276c40006080158308d9508012080f265000994807808033cb0730fc800c08018d700187480709794ac002a3132f0002408774fd0001688026080b5ff00473c809608006f7005e3080d603330c0026054bc8005e0a6453300000c8038080611b0026848004086c0770001d4805608026ad041ac880d08fe1b800a41afa70024409236d30000188026b56a44006494a82c008c080085f00260c83960800ad9cbdcd08004080017b1560788030069078005a08003f500cb34800c23559c002022b38c000a0800e7502e2d88018080031d0cc828801ab6e36c003a2ffc700024,
  0x28000037f746080060261b4002a08009c707c3808030080052f02376080ce08052130089b4801e01ff480010080173300f16880720808d230084cc808608050fb003de8804c170d60003c0e0418002c08003df08007090067110048080007f0c2240800a0745a4013808035a101d97c801e0802821011e80827e0801c4f009ed485f8081519700084c802c094ef4001e80c600000c2a31a800300c3e480024253c40004808007f7001f90805208012b90ed0cc800277f4080018085024f000058802e08d7a2f000024801e08265c70000c0800e452e34001608003d1c914b880720819d290002f4803c0f9c9c003038d6e400267aaad000400f8a300012080904f0034a4804e080130705fcd0803248772c022608006cd004b0080680a576ef0000108186080341901cb7c80fa0acfb0005408001cd144138804a7d41f400280800277554f0480261ebe2800344d11500038,
  0x8105d9000798801a08021f100ad6c8024090b917000014807608001fd2d95a080c008009230619e08072080048100315c8036080007f080009502d091003c0802e0d024918802ab4cd14005a08046a900159080900800043400d108198b40c00039007d5e000380807861015c7081361028f401200800c31010a1c80609d610400381d7ff4002a089012b000040804c28b7c80068555788002408038cf013cf0804008029e303bfd080d20800175082d64808c08b924000608044db006cc8800c091542f000050801205197c005e08002c5006ab080080800c0b00244080305c8160002a27f22c002a07d198001c0fe100001e080125f0248c48032080005904f7e080ae0dddf40378080067f0099c482d0bb9fac00c40800185020b448032461548011a0800c7300d4448030027404005408001e70104bc8034019fbc00120803edb04cbc0802603d5a400b208005fb0695108018,
  0x832279000068805e0803d3f000414803c0800529024564800608043c70004f8806e08a0cc900004481201d0c3c00700864dff0001448152081e3ef0001a8832808013870f7b48815802af6802f40800be9112510803006c370001e6c6404001608002410e66b880721496ac00180817a3b00114c8024080154900b6f48018236e5c002c09a70c0010081f2ef001674800208009597b4580801c081edf90018188042c16be400f006e91c017608002590472288042080d3b1001684800608000430c0968800a081352f00012c8044080085d018d84800408068590093fc8012080007f1e8ca0803203693401740829f71000d9482100810aa50000dc827008399af00004c805e0ccd3800680a614800e208009050171cc801e0800859288978807408000fb080010f08572100126752bc00300a102c00040812a0f003d8c80060bcb380044080033b228140801e08000c501d15c80221e9fc0005a0800223080025f00d17d0042,
  0x8002f914603c801808e0ac01020d9e680034de1830004408005651fbd28817279be0402ba23ec700268071c4002ea58ca3c00040804cfd0122c48054027e1c0020120ebc001c0803c290037748038086c569000134804662d708001808025310123a88018080795d008b08801205715c002053ebc4000607c3d8003602090c0048088681b0000a4802e080009501f4a080320f2b84002a08059b100c29880ee080fd67003da48002792b7804681e3ea8042c080448f006fa080b40ce1680016080084103d554802008018d10029748076878ca000120838afd0003cc80244ef3e4001a029180000427e9e800082b0d48000608000b502479480520800cb900f078801e2e77b40012080013906a698802a034c74001e18a99800980813fdb00033880780afcb8001c080082300267080148463b80018,
  0x1e75a4005e0b62080006499b6c00c0080028d00675c805a0bd67800503888f8004002c988013a2262ec0234080ddcf0021a48096081730003a08002b300909c801852f4940036080009539d3808020076340001e1259e4002a173e9000640804bdd006198802a053b440018080006d0539f480020800a5700c760807008001f3024480804412e69800e818000170f9258810279b6fc015c080006508c7fc831208006071fc578802c578e90001e081d8af00020c80de872878003408015d72ffbb081d407ca88000c02e7100030083c9a70000f0803e02297c00c008085a5001b4c8012d2b0b000480800c9d73c34080463f7a1c00621ea430002408043690006e880240804e19028120803608036b900106c800c084ed87000154803a08000a301a7d8800208105e90003348012051ac0001e0b579c000408001cf010ddc8038,
  0x7c3b00014d06478003a0815349000384805a28d340000e033d94033c059584043e0ae6b000160ff6cc001e057cd8001e08054350005dc8054067a7c001e08009c718ee68801a07cc040022067290001eda01fc0024127b5400ea0e4ac800420801c2b00279c804a0800c5f02efc0802408006f13581a8800a5e6bcc006c30ad94007459132c00120800f29003d00801c0807b55000618808c07d69000b8080060d2ed7c08078318cf0001a08016692c126c800a080481902ce98807234869c004208001a505bc2080440634d803480485c802fa08001910e0fec8028038e8c001e7677a8009608008e16e4e3480480803e0900285c800208b198300009880180800a61002948800c080002b080008935480100189921d00040080001ddd7810803607bef400d208044fb00084081040801c09006958802eadbb840014,
  0x211c54009a48f5280060080037100ceb881a40800059052080804a02be5c024c0800f4f002b6480de08074b101b0c8800a3d5c3c0062088a52300004081fe034a2c0198094c4cb00001480165f7b580026a653c4003a81a8d800200807d4d00476880040817b7f000a2080600800685010c20806e0805e07005dac80163bd108002a03255c00c608000e95424a8808a0303cc0012b4eb80000e08032c908165c803ca6b5d400160800071060e40815e405ab4002433f0f40036021cd0002879170000c20808f59000d3c81f8080433701012483580800b1173a43c81c408078070008d4806c0c6a04000a0d6608003833d7480010080010d00fca8801e080034701c764800e0815edb000580801e17c50c0024080009d0256fc801c08430c006e0d2cb800a2045164007c080037361800c80120598c8003004ed68000c,
  0x8004811fbb8080c408002830083e8802008267d100020883be08005b30094ec818c0800f6b0094a480360800bcf0116288014297a30000a01a99400b6080064d049b10805e0800f0b012e7c826a08716ed00018081b00dd7600008080e9330028d0801008004eb829230800c08000c1151ff8800260563c007608026650152e8803e0b9f971000004800a163ba8002008001cd06d56880960809b5100200c80120800f530d6e5880100807e290008288074031640003c080efc500018880ae0800c07003bcc843238b208000c080004f0800359032031000408c944f00004880c018ee08002013ddf801aa080136d00226c8054053a6400a80804a5700afdc800a086c17b00007880080859189000038802803a788000e080251308ee64800c080a693005e1c800453aef4000c08017952a2c04805a1779600008044f3000100800665002370803c080003b08001eb61c7e900ea08005db009dd480200802d070c25c480520801f9114fb808062,
  0x8001010cf71080161069bc006e5569a80052ce940c00ecc15fac00c007cafc05ec08046b1013764803817c82401780802aeb0bb65c802a08007c3293d008020080269b058f4080180826a230001d080100800b7b216450801208a8ac000208005a70135c8805408000830800301087fe1004635349c005c081ba3900008c80040800989020a2480aa08011d1013d00802808000b514f070801e2ff40c00060806df70030488032080891b0065548016883f0801460758e400460237c0021609ce8cb00000c838a081e547000180809c0ed5e800929efbc4001e0800a6f00fde880482957c8005a080079f00244c801c03f1ec0090027cb40026a4fc00002a02d46c006a080215f047fb8805a833a9c003208001bb094340808a087634005a0bd958000c0800277026de0801c08038210100f880fe080195b0c5984800a080123102bd8880480801a6b0015788044,
  0x8002d722736080960803d0d0012d4800407c01400420800665004128806802e43800420802c87021aac80540801105002c8483fc01ddac021a08156fb000300801e080763f001f14800c095334003806c7dc002808005db0bde34804e08006df005c108158c6a820003008021b5006a40808401ae1800d217f7c4001c084e1b700003c804a0994b800d2080b61b000734814e1e8328000c080003b121bf0807808320f3000780801208070ab00621c805426c964004208010e70016b0804a438c14000a039f78010a0226cc02e63fb80803c203cf74002408000e503852480660802ae3009d30800a08011ef005d84800c0800a9301c0a480484cd424005408011a70367d4800e0800e71003410802a080097100946c80420f48f800400d40e80056092bc15000014801c32ef2c001408b470f00004480160800f672ba70080300837b2300036080908e818000f8,
  0x1dd3c00246c3dec000e048c08001801c658002e08006551ab49480140c41cc00180520fc000a08009890042c080240919a6b00001880ba08001d3032f6480b6079e980010089bf8000c080003508008db045ba1003c080775d01060880140801cf9000dc08016080005908000e58afbad0014082efcf0002cc8012147a580046080008b080062f03fad5002009278e5000034800608425890003b0801812e8c0007e6e384c000a201630003208019a301aaec804203bdb8009008001df080026b034ac901a8080006d03a338840e0b54dc006e0805705001ea0803008003f108005fb00778102bc1178e8009608003b90050f4803c42bb44006082b3b400060800779006018800881ca78001815c668005805b6f8002a0803db50017048042080023b08002cf0192f1004a29d52c00060800313023fb0802a08009070097f480840bf9bc900000480120800b1b00979080d20840711000244801210d0980084,
  0x2262dc00220625f800020cc50c002875d3ec00080806779003284801c080b6e300945c80300800aedac27d480480802bcd0218f480f003bfc4003608000b501d5208030083ea5b000600801a0bd44c001e52bc10001e0813f49002af4803639f6b8006cda5d900148080081501d580802a08058c700837c81040803f0b027574837808018a700092c8172d82f1000d828aa600168bc691000140800bcf06659880180800edb0b3a58802808023f3047bc880a40b01e0006c13ebd80066080a141000a7c804c0800f4704b39c807851ca8c00201b39ec0012080316d019b10801620522400e60593f8000c0800859004640808aa36c7c0028080019109072c80024a8e28001c08084f7000d20801e08000c501fbe480083513340022aec690000c080032914fe08809e25537c02580802afb021eb482620800ad9005e6880800533680496,
  0x8004fd8f6ca0805003554003060c9e19f00000480060b3fa8015a099f0c00140800d4f007184803a0812f830018a8806008002390181f88006080002f6d851c803e0800ce5044b90803408045e3037218800e0800eb1011884810e080258d004bd080b808000c553e38080b401f3f800e40801d7d011670812e0800b1b00269c807008038410006e481c2080068500beb0801a024f2c00820846b8500007880260802f2903545c802e089157100003084340277b80066059f84003c089295700004c800a0801183003990800c305f880038025eb8000a0800049080011b092bbd008acbc34000680800463042a7080060800853001b648004915a5c008c083383f000284803c0800fbb015ecc815a04a47800b608000f108578c802ad9e2d8000a08872590000cc8024081a7f10005ac805c0803b03010d74814e086f23300004881a008010e7063808819e0800101022bf481c008007db05a80480fc08111fb0002f4810a08000610452e08012,
  0xca39b4006008041650008148036589340003a08023b101872c803e0801b9d0062b08048080013702794081e0080095f27460080046bac7800980c3988008a08053f500031c8022215fd0004808002510160208026045d7c001e080044f023f4881cebea3cc008208003adb5a32881be08019c700472c805e080069d08e680813a080007f080047f02fd5d00ea08000d308004b1014f0901e00af7143000008802851b29800300800047106788802a03758400209c799c001c01cefc002608004eb006d10801c08005110168d8803e04818403c4032a240006080049305a8e880200802d9d001468803c08000670af3f08172080acf10004a480da0801145007dc881c00846bc50001f8801a100008b08074c802808019b10078fc802c76e57400100803259000ad480180852de900011480240804be501cd4c80620800a9300182080240a28865000008802208c46c0026080afd5001298813808001670754d8815a039f9c0042,
  0x453c0000e04c9c4000a0f5c10007808008ef0685e0805c08009eb0046e8803a0838440186080564d01315880bc01ff900094080023909b448801a325db4000608001cf00d4f880b408000a3032960805a081a2c900067c80a00800f6b018f9c81f808002a100e58c81080a854c01ec035c64006e08006fb0f51b8800a080094f1ab65c800c08061c00020a7188002e6de87c002008000d304f00c803c08e5c400489210d400420352a0001e08089ff0001f480840800053080033d03375500a80806be1003d54801805905400a8080016f484dd4817208000ad02b938803c203a900044080a111004da88004383be0008a042c54006008000134e3294801a080142110ee4885683f05280018080123701be58800808016e10c1ef88034c9b0a00048080035502d9f080143bc4980030080bc3b000a18803c89e030007608002bdb0fb44800c0242040050,
  0x25745800ca0800ae500cc9c802c081a453000a94804e0800af10038b0802808006df004da080c60800c5f04b1a480b40951b4002a021888008a0800517055794826c15c6ec0076080002b4a250081fa034e740088b53ac40002083fdf3000518808406ab5000b4357e98005e08444c7000114800e04f31000100800fef0052b080020961fe10000148004080486d0394448006080110b01f518805c08018f5000940808a080959b000334828c083c7f70000cc806603a1280026239ecc003a128bf8005408001bb0080a08030080039706c900815e08a4e5b00004480e81afc040074281b6c00ae056110001201d1d40028080108501c044802008e6af70000448136c4083003ce2bb3c400286b6a3c000e0242a8001008000c10347b8803208007c3032c2c800c08032f300080c8028080e12900353481c4080ddcb003614800aa846800056080052f00397c800a,
  0x81cf4b00043c805a4d5450001e0800a611cc5c480fc08051cb0002e4805e163860000e27dfdc006623c64804bc0229400058080553d0002d0806c182e0800240800089156090803c08008530057d8803c08009a3943b008014565288000402007000722cb8e4009e0800aa97e581080ac3b296800c8030ec801420326940018080028301389c80380d052c000461e5ac002a084f2df00007880120839a6f00005480020811b6f0006e080dc1cb3a8002a080004308000b3732b7d0056064808000a023b7401223e9c50009616400c0042080b4170004a0802e080035508005570070450008080299b000854802e0806155000b28813e080013d3d6bb4807a080017f080023302957901a80800b5d00235882540206f0004c08034ff0008e8803e261cac00420440c8008208010a500a8e4815e0a5068000c080346d002bc0802a0800061080020b1edd25004604eea00074,
  0x810795000714800e0812f490016e8800a080017b1b6054802a1a1ab000180882211000060804808005c919c1708078055aa0008a01ba8c00480c9edc004e080009d5108a08150080009708002e30597010096052434006e1c4fd8003a5434ec005079dbac017804f5b4001408140db0000ec800c7ac9d4001c0802653022cd480421571280030080041b58708880201c03e8005e100002f17924480320803509005af882b80800c31002368828008019a90078d8801e08001e7091cec8008080addb00014c802e08001a5aae0e0804a034f64002408003cb00985c8028096e31100000c80020fa550005e0806f53003e4c80060dddd802b21377fc00b6080c9190003c880f6032b3c00d6dd01c000f882fc30012408009490020888006131fac005a079128001e08006830778d4806608070ff01cd40802008000f1150580808208076b700096c80b608007730eb2708126,
  0x2f2d70003201b28c006402d504022243a3a0006202e2dc00160b44b000200881f2b000070802a9201ec001ec957e000640337f80006080e423000654817a08004eb08e6f880560800377cf247c808a2d105800a20801b31025b1c807608032e900ff18809c553290036c08046270073f8802604a32400100b85fc008c08c56c00160804ecd002238800c282e70005c080279b0019d880307a84c800660489ac001817089c001e3919000052082758f000384803e01ece0001e080003508001c94e4925006a08025cf001dd08002080199718994480480800c0700efcc804e72d4e00138189490022205d19400c024e4ec003c049624004828477400940802e8502f9f4803c4a7cfc00360d6578003808002b30156f8801201bc8c045c14258c00300352940034080006d08003ad02a2f50018,
  0x47b940022080089b4117f880360801279001164801a043ca80006afe68c00181173340060665abc0028082654f0000b4803c08008f902466c800208081b30013f0803a0811ca70006cc800e080b15b0060208024292c28004608023f300bb44801edc05f000200928d0000a0800a138fbe3c80d4080036dd548bc8046080063d0143b8802408001b703c780804e080341b0007d4808c0800dc902fe6c807e080015b113f9080942e63f8002408011fb1319a0800cc446b8000c8caed0018c080e6210022f8800c08125cb000f00801408005ad4cd3f880400800c0701b3a88078090c7cb000018801408164110031408036058b7c00cc1e586400660800161080021d017291047e4d3bec00aa080003d049220803a09561c0030080c0bb0014648020029ccc00640804dcf010df480140af7d4001c0281f40020080004908001a3289535004c0800551908ebc803e08001cf073a50802a08006fd274a248016,
  0x402678000c08491cf000060800801a17000424d7adc01120a63c800300ca4b80012080aa7100156c808608018e5018478802429387000040e0058002a080f93b000354800e52c478002a5ca74c00180ee48c001e68cd08003004f86800a6099892900000c821e0800d8d189110814208003b90c2cdc85ba08080030009988006030ac40082080c811001f9880420800ae700549c802a258450009606bd0c001a19b370003408001cd00bbf8800e0804d59005234801282bda80012080023900931c800c2679a4001608019cf006f60803608023e3003edc804208007f7003db0800e0587a4005406aa5c002808012d10091a481b0080bee5004e3c842e08001cd78e3208024081d43d0003988022334efc00127d0c100042123f0c033801def4015408004d5210f3c804494e22400283a3284004401a9a4000c,
  0x175230005c0801ec7002668801808003ad0291e8802e029cc4004a03b3d8004801f8880012bd4874002409497c000408002bd00e5a4801408002e332f20480182442ec008208042dd005b98800206607c007e58b5d80052080050325cd4c810e0801345035b08809e0801c4b00a33483400800d2d00edb480320800985082388809c8e3100007e053e9c00a0642c6c00fe0800511004408803641b22c003a0801223006c48808401c1a00020084a7f70001a0801020f580000c080025f005e0880fc082fa9d0003908006035214009608012710512e88152ad0b64005408000950c892c800a031ed800320801e010bd34c801008003f50c91a4801a0804831005ea0804208006ad010fcc803c0218cc003a13df10071c4c8838004622b77401100467e4005a2a1598002a0874e130000bc800a080033d05e1708012181e9c002a,
  0xc5e44001a224140000a30c72c007818273c003607401000025ca71c00240800cf171d3c4804e0f9928000c67ead0000a080bed90004ec822e08000d376e06082a80821361000290802e08016c3094c748014081ea400360400a0000a0801949009264805c08122c011208003cb2d95d0809e53b78401c029ea6401ee044068002461eef00096080704f0018748034080051b02c55c802a080033dbda008800808451d9000038809609790c0010080cd090001ec80020800869005438800408018df053400801a080096b444094801c08002dd004e9c801a0804c33000b60802e08085870023dc80a208008293d5b40800c080228501ab9880722eb0b400aa0800bcb4ec07080fa08014b700252c809808007090062d48838080232f020d5480180925a5f000024802408007edd6ec84801e0800d3d01f8188006080004f1c3fa4801e2d79e0000e0800ce531b57480125432e00028,
  0x2f7d800cc0801dd7007e30803608ff6400424a868000bc1fc65800a088f99800c60800a93005a3c813ab263d80004080e1970009c080141e0ba8000a78915c004a086cdbb0000d0802a0801c991dfb1c805e4a38e002f408045530006a883381eddf8002e08046450010bc801a0802f2900def8802a15709c0024080167500997c801653bfb00210080908b00021080483ff4800008060070005408080ff00021880820800665008ff480a826d2ac0096080700f000258803270cdbc000c0804505000fec801e2080d0006c080006106e3488048080289f081ba88046197fdc001408023030efc9c802a08002bd04de60803a098172900002480301a98d4011608005b3a707e08034080997d000f78814a08000712fddd4803e08003f10390988066b6e7e4005e315de001940804c070005a88076084742500012c81801d5bfc024209bc7e1000008800a,
  0x8004c71e2208800e11229400120ba658006402bc50000e1cc82c001008007c9009bdc801e08004cd0c77b880440535f0016e27036400dc24ddf4034e3cd980001808008e90281d0801e02f9ac001a0800ce3001ea08036464474006408032f900231c802c0800ceb2c170c80340800eed001b6c80326685780012083a1cf00025c814a978cb000fc081fcd3000208800c08000ad080010d014d41400c0800925005588802e0805b9700102c803617ce20003c0807a110004088050627c680004033e4000fc7ae608005a17021400549f7c740038082dd4000c113eac003407386c009e0804b65021c4080b20800355011e2c831a08010f3002b2880b408025190461c0806c16ee08019602dbc4007e368c4000123f5e2c0026022f1000120216bc002e614f10001a045574000457195c0006,
  0x806a7b0068ec80280b9c1c007a0804ea1000c50801001d9d0000e05ec0c0030439cac00cc1d9aec000a080052900e388809e0e2ba4010627aaa000d80b5770020601e7dc014e67fa2800140800eef0182208058081626b0000f0805a080115f48ee8c803c08030cb005244802a037d1000200a51155000010801001fd1003c0080042d058e30807a0809a13004ef480105c26d400cecb07e0001e09710c002808009439606b480380802921004c04803c09ae5c00c0080075702825c8028a748dc00323e25b8000a41b0ec002a080dd7d000330801a0800a9700698c80ac082744900048c80026326c0012c081b1210002c8826a100001325f8ec80640802c6900c504806024704400fe0828045000590805809876001100c824000160808c27000b348008080074b29538480340ebfa401984988f4027c068994001e,
  0xe07900062080115900956c805e037890002a0803afd00285c82e8080179b0dad0c868a080034716d748802a149f64001408009eb00649c807208094b5000218803608019311bb74c802451961c002206af20000862fa700064082a95f000438800e02219c001e5ea9900030080011908aeb080340805cf900b5f8806208009590188cc80160802a73001b78802cd3a660002abca91c001c080019116223480781e2604001a1b2990004203767c005223f058008c03bd7002a0082a08b00017082b20e0e6c001c233dfc00020802383041710809c080017f080031d03a6d9001c2211600006080134506b2a4800e0c7b38001e080215f02419c83901f27b4001cc9a1dc003c88fd7c003c0a6574500000c80240800b29008514801e0801a2105d21080780800b936cfa80800e18cf14008808930ef00006c8006193ea8001e080009508002570ed15d008c,
  0x8000d32d9fe0800a080004905bc8c807e08004cf1f20f0801a08016971b95cc80660800623002e3080940806ee30057a880d408059ed000c4082d00800c9d083620808a26d694004e080c93d0005308040080067912afb080080800449011c6080460800f53002274800c05e3d4001208009070019c8812e0327ac00ba0800e5901c8888010080004f080006d3013690018080010d08003ad02b1e9003c035100006008000b3015fc0804a080576d00773c807c0f68dc03300803ee1010f8c802a08017a501fe00802a0a707c0024080179f00135c800ca2e25c003208afe80066082855b00009482b221021801d4cbde50000a0800269247aac806c33f5c4004a08000d308001610c0eb100109928b00014080069d2cc0f88022080085d030d1480420800d1f05fb80803601fa94004e080005908000a709d78900360a17b9100000c804e08004cd03ef70803c279a680062081437b0003d4805a1c8b800012421edc00060bcef00010,
  0x80ecb9000dc8808c086cc3b0001c0800c03d0a8009408006d9004f80803c081b8cb0002888038080b17300111881c804e2f80046c8574c001e2f154000600800751c0a08080320803cc70140b4803a8a8c580036d6c14c000c03174c00f617dc48007a08011ef01ec14801c4576bc00f2080b4bf0001d8824c080004f054dd082ee0801a111217a480cc7fcd24001c080387d00591c8012080008901af4080ae0801f6700d13480189ac16400d206c690005c08008714e833880040800a8b4226d080120885ba30000548030080074503681c8044080275300298c805e080f5c9000b288030080321509bd48805c080124700f110801c080b82700106880125a65940042180cf000360800c7301bbdc80aa7b45500042422344003a08002d700ae488056827b3c00b808000fb2030ac809e01f9000028080010d06e730804e0800c6d16965c805408000c5034f74830e0bc4100018,
  0x2ef33800201425c8003408000a708001cf01a6a10072080002f920754802c02026c00105f6394003c0bb53c003c080bf710014ac80aea17c480030088d3730000788110081e92500032885740807bef000bd0820a0d59e4003e0851fe300004080060bcc84000408001cf080026903657d002402cf94003c40c3bc013a08015670036b88006113a7c0034080009d4770fc800e12a02800100800f4f0d7898802c067eb00060080038b94133080ea93e4ac0006081320b000370801608003b904abbc8008080891100125c80360822025000098801e0803f3d0008cc8040080207d005544800e6c4690007e080221b002b1c800c06d4d4001608000fb01587080240808be10021d8800e032d4c007008925c006808f78ad00003480ea100000d9f2c1882be2b574c00b408094a500289481bc080b62f004544819e080e639001430804c0820add000558805a08b62c00240800133858b7c8012,
  0x800aab9349c480160ea7b000d82e4a00000e027b54001e02e19800589fd93800ba0450540020074dec001c03d854014c080899500067c800c03dbac004e08011fb08d0408064138be8035c080005908001750f44c102564b813c002ab8efc0005412d368014a0800ab50201e4810e08167230007388060080062b068da880322e9d0c0066027f58001e0800a9f0343c480300409ac000ace3e98000223dc440024500494008e356e2000780800329021ed080080549a00096080026b00a724801e1b1268007c0801d9901b7808024a57b780662080bd170016dc801e080240b0067b8803a080343708da2c806808005d1535204804262c05000be0800fa102673c801208012710901b080920aa32c004008010fd00269480060816a77000c60804a083d59700016c800c0269bc00300811d110016cc8024023f2c00e2,
  0x80842300dc14805a29ec80009602448c006608013690198a88062080227f003e6c80b2080132d0425a08204488aa8014a080044f004d6480080801e2f006934801c091f0a500003c802a080cf4d00013880380809bcb000d28801616be94001e0800e87009c9080960516e40002044f60004601f8fc015208000351b6f708234080078b0032388094080050b002ca08134080005905d9588018080a3b7002528801008007f7624eb8803cd8d650001e519fb4003e08fc4801e604c2f4021c0800371032da480b82614bc008a1860f0006e08147e3002f6c80300800943003014804008033a3007b6c8084080bf8700017480300800f4300681c800602f340001801ed50002a099aec00061a7930003608029050381848018080050328821c80240800259afadb4813a1419b801b40853fe700015080148c15f8016c1cdb50000e0868040012080071300f190802a,
  0x1ec65c0064089cc400ea0ac818031e080061f0939fc806261370800040786f0000608131e3000744808c0800293c14d64801e9dd9b0002a02ab44006008079ff00829480360836f8500011080240821f7d00036880700defa8000e080fe9b000b8c814a3da3a8002208003290492fc80723e7d500026162254000c0803f3b005374803a05f208002a08028c10b3364808a08002c50800373027c9100144408b80078080164f035a9880720d75e40054019e8c00ac040e0c011c29e24c02d43e8434006e080048b02fc98831808183110005c8807608000650347dc8002041938000a3435b400260827bab0002c880ac080084106ea00807a04ea54002e08009eb00bd90803608020ff06bba480300803ee70069b4804a08088cf00061080e40a5b0800480807f8d008198803a080017b0180b480441a8bdc002a71000800104a9fb8002a,
  0x1874b400a8088292b00005c800c2b00ac00a20801df901fc7882680812e770002e880380801c73009a28800a0800089089dfc809623f778000e75ff2c01000be7f4001a080008b0b27788028080028701ed988054080060d10cb90806c3d27f8008c079580003c05e38800100835a650006d8803608049e10004bc8006080003b08001a30fbd31000201f75c0028080008328a76c81d0080094f1549cc829a01d858002208043cf01d4b480420800aa933e2808242080774100973c80ca0800d1f001ab8804e080adcb0025a481100f2d140016080624100768080320801ab906103c803c02538400a80805f650099d4800a894540004e08000f1080011919fd1d005a08b530003e15610c000c033b5c00280a382400502349f4002e08000ad080015d2cb8f102b82a5e20003c08000e51211e880540800ab59b688081a04ee8c00082085154b00039c802c034ed400160639480032,
  0x80001f2ff980c004080032b021708810a080103d04fdcc80940e57c4003e0271400024090a6b9000028802208007eb1d09c48008089d09f00007c826a0802b55000af084b04402f0021603a324005a0806a2b003cb0807c0800083054a088032080cbd500845c803c0818cb90001348004081de13000774802a080017b069ba080602a26a0006609e2b8700000c801204047000180800089080036d023101000611c1b4004a08078950002e080361e77a400460807f87002178801e0800a7b00170480601c4c04000608410d10001e080180806317024c30801e080022d4a498481980807b5500053480a84d8974003002ce2c0024022a7c0036033f60002a12b75400082d707c0072081af9b0002d880340374d0002674b6dc00420e3320000a08007cf009c6c80360e89200020240ca000b408008db07e23882402a8ed800820801fb500326482762f64a80032,
  0x378c4003c0368d4000a080010100f9f0802402bbd800d4080059f03c1008012029e64000c22622c00660806d73000f0880b80800f310043388162072ec402be03073800ba0800137080013d06426d0080080014b00e20c800c080118300cc74801e0800445008980804008005f3a3dd008056080f0c50002bc802808000a7080018d04860d012e08021c10006f88024082a33b0009a0807008001fd07ff80808c0802dc70188a880366c45ac0046534b10019437d4880054a044e00034081c9010011e8800607a634001208bc38000e08008512f8234802a080214f02b648800a01c37400e0080150b00920c80b878e12402d8c55f6c02260804bf1003228827e08003371bed34800608003550087b080100804c070068108036081ff99000414801803407400380800a6f539ad48006080092b0c5eb88018080166d0ee438800a08029690008648036080b6b30002b880487b7cf800140227900018,
  0x4e54c002a08011830acc9880140800f0b0757a080542ef8c800280ccf48000c080109d010950800c08000a7080021d0a8979003002c53800c60a3254020c0be0d83000004816896b52402d00800f6700e75c8006060238005e081b6a9000e1c80440800c9d005b7c82821169f0001c68ca1800480364f8000c08013df091830805a0214d40024468ffc007a080138137a66080247ab058005a080016799c83c804208039dd004d20802402e5b8004e4960f4001e0676c0000a0800dcd032b8c8024ca620c0012080071f086dc0811a0802ba500372c80260800443005bc080240410d80112080464302fcdc80840804f85000b4c827c0c1c8c04761153a8006a08010690010bc815008022db00101480180801af31021bc800601ffc8000e10d84c00360807669000310804202893c004005f2740026081ba190004608030080065307e8008042,
  0x800e7d015a94801c08001b701334480300803e8100480c8002080094300a96080224395e40018080002b080018d145855017608004070b134082140800355211758813408006fb01b0108010a8b4f0001a080146b00172480100240cc004e092520002408008bf88ca28801a08000bf080015d06ffa5001c0801b41012384800608063c101d1608036080adf50026948074040edc00280235bc00860eb9d0007e3da53c001208078a1000a70802e080233503dc7480509e47540034080f373001c5c80360a6740001e084dd5900006c80560bea7802340818f610010d080a8080084108416082a60810ad700134c805a080062f0a83e0816208060cd000a2480f4202a6400680cda4d3000004800c42ff1c000a145d28008a0ceba4002408002955d3684806e927440001608029d700738c80183463bc001408006f7030b2c80107700c40030081b4a500176480360800c7301917080420808da70051b48018,
  0x80597b016ef0801e077e8c0062081ee57001490818c081cfd30003f8834e30f95c000ab6c8680024080002b08000533b1001000c8601d8001e03f0540048080386501d364801808035090800948056567440001e080169700520480103000003100000bab5ded401402d0dc00120217b80004080003d2ff07080060743040014093eb4006a1a521800121061c400440493040124178a4c01f408001a303829c833a0801393001548821e080095f01122480e40807877002da4804059cd6c0038080470500032c80340800b7b239844803c08004cf8ead3c8020263f3c00646fdaac000c0abad400320452600058080a7e300cbd0803c0878e4d000048801208000df08000e303e185006208cc90004008001390baff0803225a6b400460800e3500fa20800c195b58004a6908a400360801169005498803008006f1009d58802203179400120800269015a8084e2,
  0x8003370f09908030a265d0007e080f60d00072c81920800f07026070806c080762d00b418801408000830692b0802a080074519d494801601b1b000081e5aa0001202a6c400720931780030080033d006248800c0812f710005e080ee080064d09df44801e518358000801e278002856e12801a4369c60000e0800d0f002804804e020a08003001f9480072080312d0344e480d00800f7f001af486267e13d8008208010af2592b4803808027d100805c803c0802d4d064ec48004080cf3700246c80120eefe0002a3f975c00ae08007cd007110803203e32c000c3fe044001279a0b000400805a110003f080d4080018d042898801c0816efd0005d0801a02a16c006603fe30002208002830800527016525002c0892c630000a4801603e5080036080377500b1548014025e8c01960807c730064c8844c081716d000190801e36c4dc0004448614001e,
  0x8015250787d08004080128f0094f88014dd9ec00018080020902b670808e082b9a50005648068058ed4000a080116903021080060802395000744802c02554c00589ad5740038b567bc000a01f758002a080e1bb0001a4802a080094326ce50800c2896f8002401c1100044088b1830000e8800a0801159029c64809c06108c002c020bb404d20878b110000608132082d7c70006b4812608041ab00201080505083f000700209100068080f93b00166080d80801645001e10805a7a4ca4004c269b5c0018082dfd10001448014080079f5d48ec8010168384001ea9a5b0003608053f5000d74801a0249500082088afaf00003c800e26ebd000ee080329900a0d480020801c3301123080243331780030023a68003608027e300245c84b008082b5009f1c82e60801237034110803c0bb758004e080011b4685f480120801ddb00b47880120814e430002348042,
  0x1c24c001c023fdc003c7ea644000c08003c716bce4801e0879669000060801408131390004e8801008020c500307880320814011000194807c02694c0056080be150015d0800a658374005c02bf340096036b78004008006cd01d14881080ce5f800aa1641ac011e0828bcd00058886d4080018d01d930800603b79400240802c090926a4800a080103d003fa8801408331c9000100802e080164f030264800e9d4f7800400800a9f0955088018080017f0577c88014081cde900017080780852cb70001c0800c0838b430005f8803c08021b5011510802405d778001615702c006e0437e000240800e7d001a4880342f6250000e080246b0008b48022091a709000030802008d8eb3000050800a0800c2501e8ac801e080082301be408054ae0198013a05bcc401740c2fec009646e790008e2b2bac0212475d50039008011a73c43f0805803f3000008,
  0x82d91d000570803040f290006e08022e5000a6480223dad3000325c3a04001008033d3000654805069dda4005805d7bc00ea080052702ce68801a0808fc900020c82fedba008042c0804459021c60800802bb100064080006702e338808c045290004e0800059259b4c809a0d1d6000025936bc00101dcd24003e080e66f000100806c0528c80028579f18003e02c7bc0010080008314a3e4800218e548007c029640003808000b30bb21080300811db5003af08028080c6b3000420801829307000380800139010780803c08005ab04fb5880180800ffb003418801c8884200002070ccc005a8b20980102080050305fdd481540a8da403928f9f3803ee0800841008a84801468fb64000408018550087848030080187d00126c80264ec6e0000c080044972fb38802a080363100d60c804c08004cd08005ab00666d0054091a5230000248008,
  0x244b2c00360d6b8800401abc680048102048003c080001d08000e907f9e10012082223d0000fc800e080553d009760801208ec9c003408003050718d480c008013271f3df48038c7c66c00120809257001dc080220800449013f8c806e562f600034081bc130000a8800608001c9007d648032082bcf1000578802a1ea2f4002808037a3002b74804809474c000e3679180004080033bd02090801e290664000809928c00d208001a3601d00802a08004cf02b1d4802a0806c7d000ea8816e087c00d00015481fc0800f0700423c822a080007f03d0f083a201bc9400460800409007c20802004d960009608137e3000ae4802201b4b0002408128cf000648800611a68400127faf88005608009050196dc8006100006502fa80805a0801475001ff480464ade40002a096054000c080178d000f6c80aa292880005808012fd00ebb080926005fc00240805fa100536c812a,
  0x81c23b0004a4804208001c933a29080140700280018035fd8001050f628006c1268a000b601d9bc00222a69f000720811e73000174800606e100002c10000530a9928801c06cb1000bc90173800cc08041350009a0801ebcd8b400dcc055ec002408071950038348032080004708b0408066080096b7a70c48022202f50003c491ce8006c127860003c0801c3d003a6881502dac68055269a1f4008608080230067888024080005308000ad085cf10040080c4f70035d0800e080013d0142c4801e082a6ef0000b8807e0807fcd0005e4805e76be40003e080015b0690dc80640800089080024b0617c501ac0800e2102b58c800a08004552e24b080061f39440036080006db6a7c88074080c8d50001d0804208001eb0800329008715003c08212db00152c800a17d7200050020300000408001bb0098e8802c0905a19000020805e7c25c401b8724cac07960b0bc8001a,
  0x8063e90031b8800a080358d0173dc80d80f21fc01bc01a0640092151f5800e80800cb502ee18825e56d3fc00320801e6d0013188036dd6e84003a08035b7017598802c5a05c000820800a4902b6148008080152503017c80f6080f595001b408082080159100552c808c2000fc003416bf84000808024f700112c826408004d535a23c80c097cb1c010230c0a0014258ac4c0012090d08002a08000df02ce74802a088bf4500003080780800e8703dce08014da544801260672a402c80800043080017b0ae6b5000e0804c15003b8080600800623005b40800403ab7800122fdaa4001a0804c67001fa080100b0640018002d6c00038080c3a7000c708112081c1db00048c800e0800ae7002510800a8f8bcc006c08010e700803480bc05a8b4001808279b500040c81feb27e00008a0384dc04c201a578005e022d7c001e0805c75001830807e,
  0x80003d062dc0830608005930101c4800c0800fbb0075e4800eb0ff80001c1c8bb8000808005cf0079b8807253606c001c3cfbdc003e080e97b0027e0800a372174000e060b50000c08000830bd0388028082147500016880e6080741b00c4048034080199707c80c80020803f0d030f50801801d5a0004001a520008c080009508002f902d7490076083109d00021c803e080019104d7a081ae7b996c003808062d7002c8484800800e710882ac8034080322904fd64800c0822f2100045c808c08cf635000074803c0803749005b6c803608093430002d8800a0372cc000208001eb014b40803c0cff080028393ac8002a01e4a4000c08142b100054c8014080177b0013f4830a08007ed003990803c01db98002a1a9004001e02ca180042100001d0d9e5480365973780006080089b001b6c8018080047f0165fc80060800191080019912db31003208011d102478480180df2bc002208036310005b88038,
  0x12cec4003c08166c10000b4805c082d39100016c80fa07d1a8034e0800b5100ea6c8054080d283008d3c82f008280e70007c480baa834a0000a08108ad00290480140803a2702982480120b200000424f0cdc000603d8b000c65d4b040010676e3c00cc08020ff038094801e035a90000c0800223080026b0123190002080006d08001a505a215002a483e800054083207b0000e881181659a8004a08006cd30b17c8028080015b08001b10cfc3d00563a3768009c730de001480800f6b06a050839610ee4c005c0826ac70000d4800c0bdfbc00241207b401ce08201ad0000b0801e08003592028ac8042789cd000160fe13c0018131e2c0006080025900f7f880c80801b050795b8801c31de80016e48a764004e080411100127880f008001850b18e8801207955400260804d830115288006295ec4016808012370122bc800a0800b6f0031c8810e08298c0276,
  0x800133028f38804e025fbc02c0090ed2700001c815008023270c8ce480960800bb716e4f0804608003fd1b696c8062433180007e702e240054081a6050018a48024080136900154c800a04638000ce091390f000014801c1000017529b3c800208000f1017f48801e029414001c08015170a839c800297f090004eaa69540064024984001e2c5d1000381d6260000a0803a87000c3c8024080856f009b648332b26960005a95abbc006408000530fc1448024080024b013dac803c0838893000084802c032edc04980540340036042970000c12be48000408017c9055530801e0bcc0400260c3608001c611f7000020847b13000184805208002a508004fd006a09001208005f35e350c808c080bd19000a7c80ac039294001e085c2c10000d8803808047e100a0788052080078d64adcc801208024dd09e52080140800a810b54788078080d95700129880a008008270330188096,
  0x33eb18001c0a0c5000200804a03004970800c0625b800527ef24c006c085d1eb000144809802e744004208005930043a880820806fe90005dc80020800259027a40801e08003b31703ec802e08074fb00d42880780801b7f006168800208168bb002e7c80040fb97c0086c4c3a00072080009d08001fd20b29506d20800ac1014198800452e5d0000c08000c705ce388086080790101aa8c800406b8d400021a9de0004c115c380078083348500070880721bf414001a0233c00046080118301bd8c80320805efd0005f080ea080144d092ca480f608153c50016d080901b3650001c0801aad006d98802a080127300771c801808003ad061614801e0817f8000683549401520298e801181d9bc8038c22e2000046333e34001e085cb37000078804e080067f026f1c8002142af80018080084128fad88012081112b0000ec8016138ac8000602646c002a,
  0x88500000608000c506b79c803e48669800060809bf900a364802253c658004408000f18fa3e0803c083ae1900039880ee01d91c00b008443f500005c848c02589400220801231001cb0813408001b703365880fc0804b07004eb080120c45040046422e80001808035e70070b080268ec66c001008052930114fc800c08000f11a43fc8036080011b017220805608001c901b5e4801e0802a5f051518813e044dbc00ac08c1c7900003c807208278510006c08008080085957019080120800cfb006af4803408036bb07f014801208000290ac800801e080006b08000df4720d5005408000c708003b3012c9d006c0a6179d00000c8008080041b052fe480b8040c14000e0ad738018a08134d70002f481e60800ec300a7e8842edbb26400ac083e129000654803601a86800142bcd80001008000b3127aa08002082882b0001dc80d0080177b0d61dc8002235b380042080383301b41c801e082a3dd00008880c4080acf900beb08074,
  0x80063d013bf080f002193000c218b7c400b81c4e44035c12b324000c1087f400783ba934004e9c4b8001e4084fbd300013880080296f8000a080c4c9003f0c800e08008210202a8803a0803f0d04c68c80241479e40006ce9f70006214032c008e068bb0018e3c685c002a06f260001c207fa800440696e000120800905563c248168247e4c00160803c01001680800c4b98e800c0769c68005a08081c700944482a872d99c00580803325018dd480320808be1012530800a1215fc036c0a6e9c006e08018130ae36880063c2c8c001c0a8b9400248e4a3c0002281248007c0800119452280800631fca4002a080069d019da0803e0b925af000004809404a5bc0014080512500059c807e05ea4800721f238c005a080037300fbc080760644c400c0080a17d001ecc802a,
  0x7719dc038e08cac5700003080541cf6080026080e995003d7c80300816735001d0c80060805a0d000fb08058080962f0007e0804423237800280800335035598802c2400b0000408009711f177880241669e00024145c08004ea4a29400909586440020356954007e08023dd0744a080160800d2d00ba0c8096cc09180236080c1db003ae4803608cbf33000070803c02ee9800160800d8b045774806e0a1e30001eb76fdc001e0896f53000038808a094774003a0800b6f026f70800e08006fb06acc4805ec2d438002419c83000960800b2900266482360801421000b1880a20c1ff4005a084497500008080a00801e13020ac0808a26f034020c6480ec001c2520e4012205ee68001c08000470526208030080eb8500240081040800b5d002518804c08005e7002a60801e080f107000714802408011f50c3bf4801e081e6710005a080080800067022ff08070,
  0x8000c10800565022aa1001a05279c001e08006530032f0803a0e070c001a082324b0007b880100213180048080858700298880267e078400160800b5d411d2080c60801bbf0d71cc808608059e9000c6884de102ad40008081504300036480060800d4f2a7d508018103840001e01a6b400340800305056a5480660803a1505abd080da02f38c00520619f8001e080399500093c80384826a400600809e8100f7fc80043a404c0248080bc23001b1480940de2c400a40819289000b0c80fa08109b7005490810402066800820802eeb00959480080727fc0010080158f00e9c4801408c705d00005c801001d0f4007408192110001f480400210cc00860671080006886b74000409c77bb00000c806e091c880010080011b0be0f8807208002a1013d64809601cff8048208318c002e54e3e80006080005307bc9c801a0819d87000118800c1add4000ba,
  0x44fff4000cc3bbec01be0800dff0287308214080016700f7988122080a29b003344826403ac0c01ea08011a7014148802c080c3d1001670800c045bc8006c1bf980002808000250e3c7080780803145065dc0802c08222d70000b8805808009fd0025f8800e08dfa8700004c8004a30a7c007204d25000380802eb102b7c08036080cd090002148082080059903405082301052b00016962694007401cf0c001e4fb4600016099fb9100000c800c080011b04838480780802b270c869480cc0eef7401be2b2878027a08000970280d481760800e1d04f888802e05cc1c001438152c000c02acc400280800bf5003c3c808a080009d204ac880961e3f9c001e080078b01c950808608000c508000e54ad95d007e914698003404b1e0002c06be8800062231fc0082080004708001c915da890192bbe174002a08034c90192c0827eb2e5ec004e0800b47001bf88004,
  0x80821f000204806e080595d007c00812cc9bd88040c0a7bb00120d381b0003e08044c9002fa48024091dfc0022080006d08001912dbda900180805b0f003348801e733d64007201ea98002008096d30001e88018080010d00fab8800a08066b50224c4809878222400640800a8b05dc3c801e08000b513fec0800208035dd00d76c803a08819a9000078800e08027c103637c80420a90d8003c08013d52061108070ce1c90000803a0c0004e034c340090080009504696c805808011c51083e4805008008a549a78c8606042f2802140857c3b00018081580806fcb000d3080040804c61010ff880123963cc001805f2a400321faf30001e0b21b4000608031c700d408801c091009f00003080060801c19028704800e2e9e0800601c8988001c175170000cdcafe8007e0b7da4000e08117130001c0802e09360c001e080023311e51880321154cc0070,
  0x48ec4000209f7c11000008809c4a73100040c672f000d2080027700a46482600887e1d00002c800602de80009a08177c70013bc800c080067901e414802c083bf7500028c80042af4bc01f4030a7c003008076f10003ac804608000b3179d0080440803ebf004688802a0801a4d001f54801c5c9eec00ea22d74800de36bf94034408028d500ca1c8022080c9af007950801a0800655033af480120b133800180808a49006508803a0800595281874800808013f9003ff4801635be48000e039b3c01863e3350012070a8d00184552468000801c43800401a5de8000208049d3000fac802e374f880054212df000380a74e000a008091ed001860809e080676f00ca648006080603701922880580805f090068b88002080336700284c800a080b8f7000930802c3f23f8002e0804739000bdc810a0802f8301f4c8804e08000c7080047f03f94d000433330c0024,
  0x80476f002054802408018d7092be4807214e38800ba01ed0c04b00801f0d00cfbc80540800f170054d4806a08014cb0037c8802a15231c000682b858006636e124002a0800ffd0069d8800603b91c0036080280d002a008042080008b0882e4801408027b3000824800c080065b16d014801c08fd6c3000054803c0800c7328e29481be080026507f6f080240800751002198801c19461000509ed350000608007db012e7480226533a0005008011a700310080a607037400060decd800260805c4d0006ac808e080a543000b4082ac08008cb494c2881b27d1f7401f60800295037cf88032043f1c0016a60f380006060f24000e0801cb700aae0806c23b3d80046aaf8d400200804f4900037c8016080217d0091b0803808001f33895a0800a0800f0b0017ac8014081d51b000104800c847d84001e52f8b0009402848800f825bde802aa0827bbf0000b480fc,
  0x5d3bbc006608000470492e080160823251001164803808000f102db2c8070080082102822480980801e8f00e44c804c080151731df1c808a0800e1d281c28801803bfb800084002b800460da28c002008008330318ec800601b130007008002b30121b0800e66235c003c07cc84001c0746340024080260b008634802c08011692fdb3c801008006bb00977480060f559800060d488c0032080044f0b8da88030317b480054048d4000dc854e980066080cac300603c804e038520050a0909540044b02dcc02380800fb5015f2480180a488c0038080061100efa4802808023a7000dbc800c9fb67c002c0807efb00070c801205f270001c0821497000078800e092314004e09b60f5000020804e04f934001e080013700ed088028080119b011b9880180301c8005ad8dcec00f808048e500307c80f0080157d00972481f60800a4900a5a88032,
  0x8011590c50bc80040689dc0078023a24000e020138007e062abc004e087a0b9000020803c0800abd0e9ba8800608027ef00187c8052080051b006c488002080db850001b480c6080a3d500020880cc0800551049b70802e08653e300021c864e08016b50039788012033b7c00240802cad0701c481748b7e140048080065301e89480064eade80068080025707e2f8801c080e5850005a080e60955c400640800de700a44c800c08002830bb20c800808c073f0000148030086bb8d0001fc807208006df5525e0807e08cf5400a208002ef08008ad0064a1003a27e10c00421be058002c08072ef00a5d0802a50acbc000417ca6c0030665a840008c5d76c0040af4eec002c6a738c01e0080012524b5cc81b410e08400c203be00042420f02800540802d3b01c77080140a29f0d00000880a209ee340036080051722e6088024165b5000300801459011d108012,
  0x2ad2000020084c783000140801c02eed800d2080e93b00014480024827e004c816c210010c080159725ebe8801208001eb080052f0099fd0018084dec00260803143008a588016a0269c00060801979148b60803e36805c0034633c84006e08001d30305e080820800abd001b3c80061c06b00044080076151dd9882d008392cf00006881a8d485180030080d2610020588020019e6800c4080136d00ab3080180805a2f002ac0800c080089b007a288050552718000a08014590030b480185914bc006e105bd8001e08013d502287c82b6072840026008000b50174808034034ed80050080385f000b78803a0800ce303bc7c806e71cb18004808007cd012a2881ae0800259023ea4806c7a565c002008097d300054480e85f0994001a4ebce0000c08026050c04488012080010d01b2748052048b4000f608008ad020d248162081367900015080140f7988004e,
  0x80037700b42480d20800fb50cab30802626848c00300801069015c4480160800925003b8880200571a8006c1cc0a002880800757010ed0803417eff80068146188002e0800095baf1448008044b5400e2080266f00bf58801e095dfaf00000c80ae080b6e100831080f00802287001530800208070ff00cf44801c08019b10d8fe48042063ed0001e6e2674009e08002b30a59f8813659a8c400f802ab0c003a4ff9680074080ec0001282bd3c00100800f7f1e6114813208000ef02317883320806bef00f50c80fc080116309e554807c02eb24002010fedc000a0800199038310802679163c00ac872db4001e049e3000a2116e1400021aaed8004c164a900078080095903f840802a0e07240008846cdc016808082cf00bf2c81b04b9df400a00876e3b0000e4800c08003b909f174807e0800a2123b60880020529b4006a,
  0x80006d080026b079435024e08053ff01694880e45aece00154080184d006018811c0ee000000a51c0e4006c0800469085194805c0800a99006d0c809c31f3e4016208036590014e082f408072fd009e48801808001cf013738800a02112c00600801345400d1c80180800e870066248042106bc0004408003d103f268801e1e9ff4000a035d48002408022210089a0806008052a500852080d2080082112e01c801e080002908000bf08f70100d287bc3401ac01ab5400900800755144d7c8030080004f03749c8022366540001e0807f4300d9ec8018c18e7c00603be6d400aa2833c0003c080050327e498802209532710000248014053c6c002408007613ae674807e3825e800540802af10188f0813c0804f750034f880b608bd2401660800425035340804a12731c00040805c090002dc802408032c904f58480180800407b235fc8006a1256000f606075c020608017090972f8827a,
  0x80008904611881300803e65001698801e038e7400aa08000e9080036d03e1c9040e08077cf003ff4802421efb400460801b37000b58805c0804df9000410801c0800101039e2880541733d0007ea72b540060086544900006c81f25f6a30009201e364002e147db0005a64fe8400360845599000330800e0803b2304242480421993f00082080006d0a679480780800b65003dec804208030fb0276a8801a0673cc000c0cdb9400249b6a4c00e24a92200090080069d08550081e0080517101014080ce08002b3080075700a6b500460804e91013ab8804a092e46700001c8084081ae5100015480040f04bc010a0800f0700ad20803008010fd02ab008202728b1400140850f4026a080008b0c760080a008003d12e89c0805a1264d4002c081316f0007dc80582e6014003e290ae8006412dbc0001a080004f0977d480360800db70058608010080061f04dd008050546320008e,
  0x8001f30800241017731028e03d47c002a080303b003660803608084410012cc800e01c558006606acfc002808009350d104c800c3f531c006c080016f080058100a105002608004e100a4c08036080014b126e5480345ee32400a4081136b000a6c80d6080b5af0056e880f808a9255000028800a9c4c440002080043f00b330801608e4c4005a0801997033cf08086adf77c001e0402980018132488016002e9680068080405d008008805a24e644007e3ae36803c00807019010678807c08298c30008a0800c04378800360822b4f00009c801a08002f5195de88016080ab8900b19c80060800161885cf081c208a73fb0000cc810ab50d980058082a4d9000af8813408180af0001408066080025115abac81f21d6b90005409b378001c0cc2d000440aee9800540f1a80001008006cd0076208014087eaff000028800a0803a6701002c8018080017b34cb9c8024854e2c0032,
  0xa064d3000008802e7eeb2c00b6080210d00074080a0080943f000300815e02d5e401fc0802ce10023dc80360d90e0002608052db02b234804c080092b0542dc805605c830001c1f822800b00499b80064080035908004b1011791015002c61003fc0800185018258801a6ddfbc000a0801a690011d0802608217450006d480160ccd080032267ba4000cde18d400660811519002ff080243973a800540333e0009c080050b3d48e88082086e7e300003c80a208002cf00afe082ae0889e8700001c80040801051089a84804e0807a6500b9a080360800955a3f8248006be88b8000ea9066c00240800c9500b5548054080113906b34480180816f1300127480a20bf108003acd613400421f7550001e08bbd83000054826c0800a97619904815007e0a4004e08d58b1000020800c084f3790000c88018801cc80006080abfb008bc48058046d1c010a08035810013a882bc,
  0x805c0f0009508028080872f006a208006080300100b66480380872a40018080540d016c34800436dd04004204057800f00801e2b00ff488002080078d02af94807c03389400d2125a18051c08045d9000510805ad8c984000c11becc0050121a6c0042080f281000280802a0298fc002e08076c300c150805c0800949071f488054045c10001808006550034c080f00801b731fe2608040080085fb0b6e080b008000610a1380805a10c1bc00240805b01000284806003ea1c010c627f6c0018057dd400066ffc90000e0910e4000c080092f00628c802e2b8360005a0a19dc00800809ba10007f480fa080010f0c81a8822a7632bc007e0a34680132081170500070c8204745aa401ae08207610014a0812e127364000608005c9676e08802e0802ae304bf0c800e0904400022038ae40024080112d001e84800c08433bd00003c804a,
  0x395c4000e903c58000a08000fb02fe74802a0808405008ca0805c08a53800420917cd700001c8004080139f0814bc8096080164500ce10817a080134f06b9048356069d9000f408040eb0042d881d608000f108001c1039ebd0006727330002808005514da360c05a0894c9d00002480260806b930002e0805a08009fd9bea3c804c2f8efc00c20802335004570801c08d0781000078800e0d07fc006a0800be9033d3880c00c25c8005c08190d30019d080067ec28c0022791a60001a0800b8904108c807608004a907488080fc08b87fb000078803c03741005d61ba9d4010a0803497004e70806c0411c8000c044f20004608ab71f0000b4804a08006f1002840803c0800ce5001fd8801c08755f9000090802408000c5056da8802408014cb0aef008026080274d0014d481740794e400580800133067f4480740804a03000b7480220277b00026bbd88400e895562c016e380d7800a4,
  0x8004b1063894800c1071b400560802e1f001cd0800608012bf243284805e031968001827fbe80002ac3a8400220804c1502f8b08014ab264800249b0fe0000a0800107050a8480360800cb30c61208036080745d00057c80a8080004f080017f3c8a0d005408012710019748024307f1400020d2ad0002a08003f5008c7480b401af7400b4080c7d5001e1c80820900529000018838a0800ac101101c82782d99bc001e08063670019a88084080026508002d70356c1001e080229d000e8c806416f08c0026080fd5500191080460800f47005ebc801e08000a30521288038d63fd800065903a4001c080341b012f9c800608004e10458b8807e08000c508000c7017d6d004408b40e3000074803001d0ec01d804973400b032a0bc011208002334969b080020808e730016848240080006b0bdfc480be08005fb004fb080720e4114001a0806371001c4880220756b400260805f330030c8813819a3f8000a,
  0x1489f8000c08014750043e08002ba39f400f408039010138248002080023b08002a10637910502080033521ab84801202faa8004e08043ed0003cc80f22708f80016089715f00009c804e080008b611e80802c9b5c88002e01bd14000eb3c4d0002e3cfa8c00500a175c005a0800139080045501310100360800059106fc4801802bc6c025008003a100c9cc803e729748005a02d1dc000608007ed06a20880b8081e72d0000d8804e080089f9d920c80360804bbf001bf08056080023343fc4c800a0800dbd01617080480802195000cc080080bd1f0005808008cb5c4000800e080046932c48c803a20000055da890c01e08001bb026dcc80260aa7331000008801e080267b04039c8066082af9500032080dc080004303874880c8080007f01f2e882d40801f0101dc1082ea05cc2401201c9304005e0812b7b00102080500ef9800094079ba8019a0801db30062fc800c06508c000c0808d0b00353c8010,
  0x28193c002803fd2c007206d0e000ea022d0401ec7d643c01203813e400020278300018080550d00c2c080040801591032d18803e193f0c00a2080008b0efc38804c04fb60004a0b803c028c0802a4f036d5c828e08c3b800fc0801d71085b60806808038ff01a9908012080c0d900267480241e787c00526417c0002003cf8000060829f8d0000a48016080060d00340880120800c614de8fc8038080023b009b84803c0820663000134805408000c5263044800a0800089080017b07b1810252080194500188481041be59c004e0742e8005e0417b400540800883005cdc800e04928800c008001b13d487880420777f4003c080391d039e2c817a080480b00047880f4046c20015c2948e80020087655f000068801c08231af0002d08044081dcd50019d880340800049080006d053341004442918800ac8246a0008c08009fd00e6c8801833aaa80010,
  0x9a0f9c002a5df848004c1848c000606d11000042080015108002bd058fd50008955364000a0213480018a7caa800060801163035754805a0800ef9003108807e4e8f4c039e0876a0500005080f008003f5009290811a0808b07003c5c805808007512355b4805a0800a3d002e68800e1c71ac004c080055d02100c802a08003fb02b710802411b518000c080003d131af0808408e9b99000018802008004d508004e10040e90012c5822c0010080d96d00014480240fb2ec0012163e78006608003cb30867c802608004cf00c340803c08003b9006628802a08058bd01f6cc801e13d63800408243b800900398b8000608002a1080059900e875000e2bb4f000a0080025f08005cb009db1020008013693512f0835abdcd6c0264068b0c000a85e660004e07d5ec00201b96740030a5f74c001608009f500b5c8805009002800040822283000bd0802c551a980012,
  0x1fe17401d433075c00860817cdb00114882740202e0008c02ac68030008847370000c8823e030b1c000e762490002e080042584e4fc80380233d400660801d7d0014d8801c0401a0000e080742d002dac801e01c4c8002e0775740012080283d0126a8805408007f700f420808a08052c9005c94805402ea1c0006120d68000e0aa0fc00420800af167775880040801e170090f080305dbbb001220802fdb001804803432a2640054080085f00375c8020020abc06f60934e19000010804e080038f4abeec800c04a0cc008a0824bf5000118801c0800649003090c06e080032921acf4800456535c000c0800281055ddc80620819c87000850802808002f9090c00804808005172efa708006198e1c003c08cab400da05ab3800ae080017502ba8c80580807dcb00083480362ba4c0004a0ed464000c08035bf01fd24800a9c720000aa,
  0x80003508000590cf059000a08007cd01f914805c1d8a14000a08005a701e888802628d6ec001208064f9003e788016333dbc001408058150074cc805a182900031e068a4400d64264f8003c0800eb1034ce080200805a0001e0c13e8b0000048064029dcc001804410c000ebf155000100800d81576f90803205162c00b808000e9016bcc8048313ee4005a0895785000048809208009073aff34801c080034711fff480600808eff0029348014080dd89000194804e13f468006a0a5dec0428081cd4021aa6bc60003008fdc00072aed79400260804e9b000af0800a0812d5100021c800218a6a8006a08010f300833480c24fca60003008000b50800209191cc100546c57b80024080337901bcb08046080157f02d7bc806e079a6800160800e9501695c8026087a80900005080900425f0000603799c004e01b6f8004c0a7e50008a,
  0x81a1cd0002848004080dda1000ef480060810ae90007b0804a080063d04663c80460800419006cf080441039e8001c1dd090003e0a6054001e02555800a208059e9000754808e6a1b6802e40800b3f8d9e50801808032e9015f20800405cd18004408085870019f080121c814c000407ecb40012100000b345e40802003a300001c0804f070009d8800c066090004e080011b0800175016315003008007db01d3ac80cc0b0f3401380a7d24018c3625a4037e0802065000a688014080076d130f30802408d9d8300002880120806b870010c48028080005303acbc802c0824589000464801e0bcea0001008003011e9000802008044d7004c40801c08049b5000df8800208019c700328c801209b4a000241208a80024bb981000520803eef017d0c802641c120003c16a00800520800a310019ec8038298fe4018a0800ceb28cd40801a01ca2c047ed34790005c,
  0x80061f00cc6c80a8080003d47ecbc803016a0ac000c0800f7f0043bc8044188d7c0018a1adac00120800db70124d0801842364001900334200008095530002a1a79dc003a081a7e50000d88050083fa800663c003401661728300002080151f15be84801227a778002e092fe3900000c805415ea24009e080032b624238800a22d6ac00908618dc009e100011961146883782e84e801fe02329400b40800a9f00c634800a08047b100e790806c080019900ab78806e0800b11035a7c805a530ee8000a0e934c002408002590f3b0480120816eaf0000a8806c0800287370f50801e080144501d934801e85d388003e08096cb00019c8244080619d00627c80063045180050023188000c08007f7004330808408047830006088052080046903630c803c080276b00177c838c08047290003ec81901241c400e60800c0b01a7c8803408168d90024c0800e,
  0x80026b008c1480161600b0000608217f900114c801a08006fb1992b08012b9a61c0082080c68500037880800b07e8001e01a48c000c0801645085a3c801e080103d0108e8804c46c740005c08005150088b880340800529004da080140be388000a01ffec0074326bc4002e080033b22986080240800359005f28806e4db214001208003970042388088120e2800a8080468103f52881e807e9c802e854857801da09884c01f80829e2700007c802e08013192bc428801408deb000040801a930023e8803c06b3700002156eec00be4760700038a9f240006c7d6698000c08011470048d0800c080010d0148b8807804bea8004c081d5ff0006f0800c080002908002e306c7c9001e56daec006c08025970c3e1c8048100004fae48cc803c08047e1000dd4803201d4980058080019131beb8820a08de640116080475d00f6c8853819f0380012,
  0x5079cc0284080084101a30c802408b4ec5000014807008664f100008480d80800e7100b634802c08008bf001ce48012090f88005e335c7c00c80800dff002704800608006178a593080940800101026dd880200b768800340800a85b138a0804208021850013a48042080121d005f58824811ca0801a80ddb6800420805d650037bc803208007db297fb08022080698300023482d2084fa2d0002c8806008aef800cc0bc6f00072102c2c00180681440088080df670061a480600800a2106ede48014080327707903c80100800035080007f0486fd00324dd500008a03e19400160801ff30099c0800c06bbc8000620244c0020080625f000e24802208039a7002ef880920801ca5022ccc8070080062f01a36482901e27f400404a045400129da0d0001208007d30fd5e48002657d1800765a8c34021c080032902163c84da08005d100fa5080028bb92c002408002a506fc048084,
  0x8000fb014514801e0800a970c181881c408010fd00e5f0804c1f9cc800180b83c8005c08001f70110f080240818dc90021e880580801de1009af880360806073001dac804e28857000cc0819bb9000a0880563054bc002205ebd801b808004c1383ed880ae0b79dc900000480ca09454800a4080019100e14080060e31ac003a084f7530000c0826c0887d803ae3cb02c0004080036d00a37480180800a9f254634800291fe10005808028d5031860800c0804193052f08808a075a8c000e080a175001f78801c1843e0000208419d50002ec8286080008b080009d425a3100742b980800122e5e5c000a10dd90003c0588d8003ea6894c00be080010d04050080800801b2f012400817e01e234010433a21400a80800eef0044cc80e2467388032008005ad1be5e8801e2cceac00040802303000a74805a051570003c08489af00004880304d2a88005a,
  0x8000c108000c5037bd9050007f018019e080064d1b19548052080014b016d2880440822b67000ac080220921b40008080074fbc0d04803c4c160c002208015b5127b3080141ef068004e0880b19000074808a080363100ad48803037230800b80c3d68001eca3ddc001e086799f00003080240819df9000198807408154010000e0801206b2f40064051bc4000c0800edb05a534801e01dfa000180801fe10038d0819a7c585400220801b5906c078807e080564b000354805408015bb170e148134118424017e0c4dd0008008aa489000050805e08216910000fc801431e61c0028080139300b094800608003cb0285f082d808004bd55be80802e08483a3000054801208000ad22530080060949d4000208a7911000050802a033224004c0801c2d001efc803876fb1c00b2080074f00387082120caf131000004814a080019901b208802a0803e0501a7ec80128579000120080275f01edc08046,
  0xc222c006e587b18003408000e908001610124e10014080025707db288042080041bd42dec802a08000c1c7baa0808a0804eb50003c48004080289701605c801ea4437800d208a2e6900006c801406a954008808003df07709483ec081394f002b94800a091440002008000f1080020900fe0100420800de700427c806408532c005a1000005080010f36000100360800d5517eee480440cec6c001e08053db000890815608139690001b48286093fa800da3abdf4014225a760002a3eaeac001a0800e1d05bbc8800c080023b79bbc0802a08134090001b4801c0930ed300003c801e080107b0159788002081c343001924801602dd080050080d013000328804008009f5004ae88002080014b016f1c804e08088fd0049b8809a08008719e453481380808bf700b9c48024081745f0000b48002035e1800480803e2f000bc8806c08002b305fbf0801e340024000c0800b1b93a7a480040814bb10006fc80b60800355080035b00782901844499a0009c,
  0x8008ef332220805c08000a30a2f0880541220c0000a0800b89002e44801e3cf930000808099f1004ca080461cdc040012317310003c0803871000d9880360806e29001c74803c08013d92866ec805408013690bc94c813a0805da30008a88046ad11d4014a08008cbc9e478871a08005f31557fc803e0819e67001178801e1b8074004808004eb0109ac803c080529d000f7c801003438c004a080b45b000c7080043f71880002348794001208054e9001240803c080023b17edf8806a5f3db4001a080036d7600c0807c0800851aa7408804a401b240036080163d001958800a1e35640044080051b03d9b48046080a349002b20803e9787ac00d00814b5b0001a481da08000b50ba030801a0899a9900010480780801a7d0027c480de054e50007889ce00003008956ab0000a0801c2bf6f8001e082bbd900018c805c1cae6c00723e08d0009008140990004f0809c080b93b000688824a,
  0x6643c00060228700060080032b006b30801848f0a0000a0806c770003b4804208030e5001338801e02a0e40078635844002a08001d3007db8830e0fb47c00720fde980244afad00002c9ecba8001617822400362ae9d000f00800e21027210800ec8c7940052080207d0f441080b408073e5000768800e0921f2700002c8054025604008e2597280014048400010c08065a501d77881160800a9900d96c807207b0c8005808002b302cb9880d20417cc001e071058005a080067f02487c805c733cac0300080c4c900083c812c0b9dbc006410000c52aebd4800679ffb0002c080ba2b009c08805208cb06f00002480560803df3009f38809a08c07c000e08286b70003c8800408a7b8d000030802a08041bf002844805608000bf0c1930801808024850b398080220813b11000dbc8018080354106e934801e082602d000270804407e2480094,
  0x804e1d01663880600fd1b8008a21b8740030444684001e0832a290001688054080800f000390804208000ad080058f037a65004816af4c002a08026ad00178882601883a8012a080004395192483f0ad2764001a080020b02c6e080f67a7b8c009608021d7002788801e8b06dc002a08024c50019a880c403dcb0000c03c07800440800ef9002fb0802208000a708000c101599d007e080050b135990808642847c00300b359c00222ddc20004e3f459c000601fea800320800e3501cfe480180967b40082080575f005ee080840812ca300031881280800c0706c9f8843621504c011459f34c002c150d7c003c080a279004784807e0809bcf0005f8804e08012b5148f54818401d1b4005a08012cd0892b08008080090577c3008054080a54300128880340853bbb00003081c808179db0014a08012080de4f0015fc8002080069d0a23c8800c26f620003c0423580006,
  0x80040f01020c800e1ba06000640990ab10000188026080026506b71480820802c35001668803e08018eb01863480b808059210287648018084cafb00009c8038512efc002a08008e101e0c880ac0800d874318b0801a0812725000184809c407d2c001c0bc3dc003c15c2f400442286ac0096080038f00c8008012026b340066d8ce30001808023590006a0800a080bf4d00633c8032080179f00b668808265ac3c00060807441000ac8802c0802051078b00804629699400c60a1bc8007a01c6f4001c08066e3000a5c8026084ca83000370817a084699d000034820407979c02ca15a520023a326834004c03288c00744d957c00041f65cc0026081d42b000d28801e04223c006a0806c5b000b88800e08018070cdcdc803a08001075a52f88068081110b00017880040800a97770fa080020808eeb001dec8028080004f1a322c803208047fb0006b8809408002a5019d40803c,
  0x82cc2f000a208032024b5400fa0f07680008080059f007be880041191f00060053f70000c08031210a06388030035598000c08003716902a08164024328026e0b654402a6374850001e08069df00336c803e08004453cd318808e0800d1f00e2bc800c080503f0041c480241abc74023a08004b153cf2880b408001d301ffe08012080074b1a15dc80b60257b0002a0800223029f6c80300802e5b065dec801208040a3000f8880540800d0f01427080520a3c5d900000c801a08ba965000028805404e470003c087708900018880040807fc3006b708002080015b0d413480188726bc00180831a2d0002248022080007f08001df107bc9005c094270007208015253723d48084143a340084c7bb8c00480800b9b063cc4801c08000f101baa4810a080045d0881e08034a51e7804c80804fbb000b8880320807e9b000b2483c6080010f08004cd0304a9004824e0180010024df8001aafc31c004c,
  0x808ddf01142c80640801cc908bd1c801e081d701000a50801408016330d2b1880b21f2a4400f62d12d8058208027c10064a4800e0805a1f000788803cabcec000720ea05c001e1c26a0003008002ef0076c0800a3bc874004a321e0800067357e4001c081b14b00087c80cc02472c000808d176b000014805208000a308000bf0d4899005c080047fba25f0806c080095506d7c8800c74ce60006c080108503d208803a08008dd1d50748008023d4400160828b0d0000788026080083f00a1fc801e6a00f000360c78c4003a083b5d90004b08020151130000ca0d5b80006080dfab000514801c08013ed0016148066080008b01d53880c239dc6405e208128dd0001408028080f7ff0000f080b60fbdd4001608071d1000a988024080106908fbb08054055f38001a092af40096081aee70014c8800c5f9d5000061f4b4c0006080044908005fb005b59000a04512c0012,
  0x8003f100abb0801202c614000a01b828008610b89c00720817a350001d8802808001750370088630080060d31ab0880260616ac00940a0ccf300000c802008f89690000148016524148002408058df0058b0801e080006709d11c802035c5b400780246bc001201c22000a250bd9c00e808040a90134dc80f008018550025ec809608051cb0177c0800208666370001948072080025f00aef880160800bfb0277a4802c26327c001016092c0026233678006008017f300b678802401e0a0002206bdcc007e0b6b20016a05fc8402ce10545001a67029440042081001b0001608084080018d56b238807c3c53a00012064a7c00620801da50ec338804e08014b7006c64802a6a9e88008a034444023e080434f002868802a05c3c4002417c24400900a2b71f00000c80240a3944002c23c52400120a70480012,
  0x8002a14e621081fe7e9edc011a080a37b000c60809204b154000c0816bc00120800049096640803638e39400ae08369050000b880540800edb1414d0800a080a94300024c800c080317f00a25480060800757012d68802c02bc40001c080ed8b00022880381344b80054,
]

theorem S0 : RSFrame.seg 52999711000000 52999711996972 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510100014414114510004504410114510500510404104100400004410104400504510414510100114514514110114104414414514114514514554144155555545155155555545555545155155555155544455515155155555155155415555555555555555555555555555555555515555555555555555555555545555555555555555555555155555155155555555555555555555555555145555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999710991808 0x0 D0 7611 = true := by decide +kernel

theorem F : RSFrame.finOK 52999711000000 52999712000000 52999711996972 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510100014414114510004504410114510500510404104100400004410104400504510414510100114514514110114104414414514114514514554144155555545155155555545555545155155555155544455515155155555155155415555555555555555555555555555555555515555555555555555555555545555555555555555555555155555155155555555555555555555555555145555555555555155555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999711 * 1000000 ≤ n → n < 52999712 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999711000000 52999710991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999711 <= b) (hhi : b < 52999712) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999711 52999712 RSData.cov b hb hlo hhi
