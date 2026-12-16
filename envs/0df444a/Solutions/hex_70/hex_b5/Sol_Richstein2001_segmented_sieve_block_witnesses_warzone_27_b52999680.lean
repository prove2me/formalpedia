-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999680
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:24.858769+00:00
-- url     : https://prove2.me/submissions/a8090dae-beab-4332-b47b-8774f210a672

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999680. Every even n in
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
  0x31c5bc001e19472000160800053030174801457e2ac000c0814f81000e0c802a0800859030be0804603867c00060bb788003208f37f900001480524af280000251d87c0010080033b0070bc80180789fc001a08072cd013358808a0803a130007f480040878c11000024803208037d5000e9880104270380020456208001c080095901b7e080483b8e9001f40925b801cc080954b00267084ee080a7ed000bec803008012b903dfcc80304972f40036080f7870035d8804209aeec007808006650659a4805e08020b10f7a288020130838008808262c1000bb88012080045d07ec24805a08000e502031080a40876980016094385700002480720806da50002b88002080bc3b00a49c800409b48400540dbfe4009608006850233b8806008451210000d88038234998007208007c9009eb4801064116c00024d5100002abba83400300b225c162a,
  0x24670800421170fc000e080035f05f098803c08002f908005d5007971004240d234002208000ad08000b501e7c900cc3aa4900026080642100a0b4804606907801bc067f80029008004490154a080400258600024080052f04594880484556e8001408260f30004a0802e08003a908003d1017d0d00b008002c500c52480b8080015d24e22c80900801b0500746481fa08012232bd02080e208005d506611481e8080298700205c8006080007110c400804608041e7005bbc805631b0380018133d08002a08032590036ec805208092150002a08006080028d023904801a299260001c0800e092a7098802a080010101113c80262e20c8002a1c874c00221ea290007e046cd400186336cc0050ab30d400a202e9a0029808584fb000090855e041afc0020020c9c002a0900e000240dae1801740ad8900018100004f78ef008018094bd0004808000c52ecac08012,
  0x100003b1ed168802808010fd13a868806c080004faf302081b808e616100005080180815349000200805442cd8800340800199080025100c3f100300800709212c10802c096818000c0e0120011211d1d400660802405015f90809008001c908b41083d8080024b08004bd009d2101d60db37c00104ff914002630abf8000a0952d4900000c8032080033b02d6d080120c5e7c00641402bc002c07151c00060840429000280800c75572800168abb740072080149900892881fa2b699c0018086485f0000448024080970f003eb48006080684d017a20805a08012b500ba2c8046565c2000c60800dff00159c8024080599f001ddc801a08018f50077d88304080089bda71b080ec0afecfd0000088082080edf50011dc82ea358c60001806fb9000169f2d9c007235a420001a164324010e0800e17001c70800a96030c003006245400c00224ac003e028520004c,
  0x8000df02b37880120800bc303a624801cb45454001e08002412d72308086091da0d00001c802a08015f700a7908036587a74009a080ae6b0018908012080007f04b4ec80127e4d8800863cc28c01ea082ae0f0005e880028fe2a4003a18d7d0009208001c14ae09c836c11f30c027408073ab000e7c8140779dd4000a08017d5002fb8800801a8d800167b9a2c00122b1538001e0800ce500927c801e08136430003c0800e0829e4001c08673c008a1c19e800140800119021070806608f90fd00001c80844c759400ea0e07c801a85244d8000608008c30296648006142fe00006080009d0546b4802c04f0540028051c2400060fe2e00012080f38b000b1c805a181db8034a0813d810019b4808208006834e0390801808006f108007450024c1006808038cf0116f08018080008308003f501b2c10024083b3650005a880062b9ba4000aa4fb680008,
  0x807219000ec0802e081353100015c804a080728f003310804208021f500155c8024084722700043c801e1c4f7800040aa040005408000c50f4de880243d6d70003c0477d800024d0c74001808001eb0eb0848004080081502949c801e0803dcf04d2e080020800b29001edc805a0802ce1016aa880305edae80052080006d98100c800c08005f30d095c817029a61c00ea08198e900176880824da5c400242436b40008d53094006608055ed000410801e01e6a4009008006fb0090dc8004080a3b70004148014225db401120292800062082658500026c865e380400000c26122800960a0d3a900000c803c01aea40042080ac4500c540801407d978002e080835100bb74802407f38c00c80800dc71a750c8048a87c4c001e0e02e80006081dcb70000ac80400801d9901b1a48006080007f080064d01e601002009ac40000a2d155400aa082e74b0005c88048,
  0x81af030001b0801e08001850225cc80788ace7c002a080010d2b8bd080445bfe880084090c40002a0383140052080020b08004250094f901bc07f1d0002c0802a2500d2e880160816c4900014481d408013ed1066a4826a5c427003660806b2d001a7c80320832def0000a08018080038f0515b080240801d9506bcd880127a8b5c004c01f74c0006080036d0c792080265ac07c0066080015b027e988066080139304d93c800a0a04e8005cdc6eb0016231b03400480acbd4001e08028210077608022080015b089c6480800800527020d7c8058830e1400120809301000be880540cdda000da08003c70cec0c80660800a6f3f29e080640800409255f1880780800e7d08c8f880201248880064080046379002083000565200408080004308001f7457471001a03e74c002808015cd00f8ac803e083ee370001d0800c082fb73000ab880300802dc50009e8800c0805da30184008096080028314d0a4808a,
  0x10b5980054430ca0005a020d74001208001150821688082080364d0006cc808408001670272dc802a045d68012808002ef08005cb00b1f9004e083c2470001fc801808006f7015a1c801e060f70009c08097d900b218800c08002832399c0800c24c5d800340800c5f8d96c0804a03283c004808009710c6cdc80840c1bfcf00000480644e531c01e807d474019208b4b5f0000888028080043f305e6880380683380036082089d00027480100800bf55a375c801e77e0500018080789701ae20800808036d10007d08096080040f04310c800c080d1ff00029c852e0878e09000070819208088370001cc801603eca0000c8dea18003615d794003c08015b508d684802408061f100033c801e5885a000140832e03000328800a0801d391622dc80540801ad7016824801a080013d0302a8800a1b258c002603da3801420800b93017cac80124cf080004e080015b147954805008008f997a84c803a,
  0x8013eb007ac080780802e9700c730820e08019ed000d74822808033a1002d3c8014080577d0039bc803a08016f9242c588036081a93f00027c8014080039704f97c800c0820f4d0011fc803a08033cb0032b88032b2ac6c00c40fce9400e031972c013808005090088fc81b6081bacf000220802e0f0a2c0072334b60001a0800cb302ad1c8160080094d008f34802c0564340018050434000a0b0910000608006bb0050048062167f00003a080aac90001a4802638cb4001740800c11001a68808a3cfe3c00101e368400fe10c588021408033c102b20080fc38f868015c141db0007a02cd2c00280845035000264802a08095ad00b6b880aa8bfc640006597bf8003605110c00420827d97000118803c4747d000346a2e88013e0800265014604823a34f4b8005425cef0008a1748c4001a07c5b80060089ceef0000388090,
  0x8249970000b0802408080470018088024080062f99646080040ee0f80020819d1800700803871047bc8805a95700c03680c8b6c012008002ef00808c803010e014011201b690031e0346a4006239b930006c08ae48001008000650332b88024080082100d2f0802002aa100030b28a900016083ddb1000054800c1001340060080755f0069b480807a68ac000c26f764001c080169717ad14803e01bd0000d008003351aaba080fc080013333b7d880666dc71c005a086b79d0001c882be0800b290134dc800e0ad4500036034754000608026ad10395880280483a8005603281c01bc889964019e081948100036880a204e43c01500804c7301769c80b408356db000104801e080018d08003e502aee1000446006800246969f0000c080071f004d2880060205a400962a75000006080103f014a84800608009ad01d44880d4,
  0xc972000200800e87004ea0803c080a81d00225881321998ac038410f594022003a4dc00bc08367030002e4800c080b0150005ec808edd871000420a6f2c000208001df739c8880520802eeb0329ac804e01e2e800f004d20800bc080377f04b050801608001371d2fd4800c65d8c4003c0382bc006e031018009c080010f0317e0802a08024c50266cc802808046450128648062085dcbb000028803a08000bf133104807e1a8e18003c024b1000088f060000243b28c8004208017f5004a8c8018a670b4007c27af44014a0221e804c208009f70024cc812e08103a30000f880ba0338e40036080e7f10044088010159a080074cc0910007ed8a84c007004ec0c000c081e455000894804e02a060003002814000e00800083042200805e0fd74c000e1fbec8000a0807cdb0002ac803008012cd04ddb48002,
  0x1124d001d6080085f009f94809008183a9000a7c80360802195004e68805808a14fd000078813e098ea7d00000c800c445944012201e410028e0820063000094804e0487280010028998000c08005e72da140801408009e30868a880160800083d09e9c80120801e71001428807802578800540800cc74e20d0804e081ec4f00011480241cb5ac00022c0c1800120800c25026b7c804668ae28007865ebd80018beac2800b007175800c408000893263d081347c8218029a08004fd01e554806a08010c10088208008080011507a410804c080cce5001db88066080122b0602ac80fe080004908000ad4796b10136081924700024c801e32a018004e080020b1e93b4802a0827721000678806c093840004e0800c771686cc803608000e501882880ae080003b10904480aab5acf80084080796700208080a0080159b003fc0806e27fb8c001608000fb014b988032080036d02cb84801e0f09e8001c,
  0x6ffb6c0070180ce4000802757400520415080156080121d021c84811608013f300d3d084087dbe2000f421226800240800443307590803022be70008a4caa54006c33bba400a2080062b05d2a0802a08034c901254c80d20805491002b08800c080fb0f003f3080140805a770013b88012175c84008408004810bd79c800a080109d014538800e07261c00360319a0009c0a6aa79000008802e080864d0020f4804a01b3e8007e68101c00ba0801bc5004718809a25b3240060080022d0100a4826007a0a400ae27d10801f205650401d825b51c002a080151f00ed90800608003df00f99c8008080062b022d0c805a08035e70012408034080b32d003a9880081275f8006406d080000608127f7000a5c80503a141c0064d5768c003810ca0c00641dff4c000208000e94d1ef0803408027b3002358802c091b6a30000108010,
  0x815601000628811a05b5a40046080044f00ac08817c178400012605822c03a85ef20401f80801247010534801223fbd00010080e66f001c5080600828607000ab080082d5020006408003290091688014095b2a5000010807e9ad5f40018080329900b9d4801c080002533642c80020b3ca8007e0865aeb00005c802e08013f90ddd30801208005bfdd5e6c804808305cb0009cc80720d96c80038085a427000038800a08099af00168c80300811d350010ec801e08009d9ac24c8803008052db0013388032082c1c00a00800e7100b004872608001511c70288030030a68000e0f1f9c001ca28ba4000e0f6fc80036080b5a300ae5c80cc0c78e05000004809c1a167c0028080fb8f002ff4805608106510036e0805e15deb4002a08001fd071f70809008d88cb0000308032080478902fb1c800a65faa800320c9bd19000004801c02067c002625cb50003643a2e40024,
  0x80013d01643480420828a8d0002a080c0080052f013ce08366080031d36d134848c03ca4400120803c6b009b5880320cbf1400d808009231cd5dc80364567d8000c358a00003a08001f700ddc4802408b23c00723612600024025b78005c08010e70015e0803606e50c00ae0e937800100800035060a9880380802c930a7558801208178610000a48004080010fa6248c806e080123702f0008006080074f00244c8028081ff9d00141c80320f9940001608024af00821480500d68bc001c1a073c0002080007f01c0e8812608023c901ee8c812608570b500016086785c8ed001d20801f7500549c8020080028312e5fc80280800aed003ec4806e080259f000da08024080a5e90020388028243258005c020350001c0905f9d000018800608002f97abbfc801e08006a3007e30807e0800e7506273c802a0801ec1107880804e0894e0b00003c8020aa32c4004208001f3012760802e080b6e1004cd48086,
  0x8003719dd154803208016db084c10801ea033f40048080455300046c8046044028000c0f9900000e1907a4003c08c57c00060800679284020810254247c00a00806b5f00b48480b60907299000010804e080092b00ce5c80240800125543664802a080032b005b18814a08013ff004c7c80461ec918003c0822d770001e0804e080707500033c821e0449080450081e1ab000148802e081bf910000b480268e3f4000100800e2f05efe0800e1a6dd4001048c1d40018080062f09972c80660d3ab800a40800f250026e08028035310000e080016108001990358dd000a08005170037e0801808c495d00003080600801db70052b0803c02aee8003608031c300bf94804e08007e1002850802608419f5000484802a083553100005080460f4bb4001834346400240806b11004074807231bc18001408001a3080063d016d81001c2c78580056196c6c00183f3974005208001d33eea588012,
  0x80582d007cec809604740002ba0800bb9485584807c94a76c0276086f58001401a380002a071bcc00100805617001c5c80361b5520001a095ef29000014801208478e5000248807e0800ab5014c5c8036080201b00106080100800fef052d4081e606a4dc009008398150004a4807438cc8c005808081bb00044480a4036d7c003c081a99f00124483d60c68d0005608000d3a506048046080017b0dfdb880ae08006b90624fc80326e3cf8004e0801cc90073fc80120fc32800401800011bf11c880ea0801d410010d480140812aff00113c8084a2d654000a080341b065b80804a03400c001e3a24700022080396b002fac8020080058f01e15480de080771d002a7080a60802303012fb4803c07826400ba04ff6800301ab5d800060804efb018c6c843e08002ab16a9d082a608672e3000144804e087ead30000788084980a60001e3203dc008a08017d5005cd0801e,
  0x3834f8001c0800fd10275108050080002b08002330b6f3101680800017504c40807c0a0c9800d80800125afd1d88032080e27500010480180800043080028703aea500040a308c000e39766000108cfc40000c08001fd014e38802c24169000120800dd500862c8046080094322e36080020d6724009a08000df0ae168802a028d34005a0686a00072db5bd4003208001cf013018807c01a3a0002408006410535f880243b3fd0000e0800e4b00178c80120810ad700121080a009462c9000030802a08003df06539481d60800cf1008c3085a408005fb0477a8802408000d308000df040801003608002cf00a134801a1289e0000a480b4c000808003e5005eac80a809c94ed000014801c08367eb0006b480fc2cf0c400140802239005ce480160800cb5007db88024080001d93df20800eca7bc4001e2b6d380024080032b08ee8080187caad0006601bebc00d80920dbb0000148018080f881006274813c,
  0xd47a800200d1308005802c02800140800449020ce0802a08009231515948028080020908003ad02fdb5018e0238a0052c0803023003d38801a0800ac1526f4c800c6d6ec4003c0f1cac007658e978004201ecb4002609c26800fa2fdb34006659eb7800060310ec001e08001b103f4808072080d82900044480440807d5900376c80465bca280200a8c9f800881a812800440860e8f000070802a081ef3d00008c803a064ff80018b1b2680104080812f01615081fe08026ad0008cc806448531c024c0807f8700396c8090080011b8c3514801a0805c2f004c40801cca5798000208021a1024734803a08032e9002010803e080e3770025948058742ac4001a0369b0001c01e108001e080191500f6848008192454003c021df400540800d0f0108948060125da4008a0800955071a288040080ed2f000558847008005cf00b85881f8,
  0x8009f5021ef48078080cde700243c803c0f9d8c00d428b91c001c0834b230003e4806082a37c01f40800edb00172c8096080048100575083220800c83813f6c805c080085f047b4c80d002b1c4009008002334ae8e481e0cfe40c002c0814327000964808e08000a3ce41e080260274b4002203c1500020b647d000182bf2e000040804f7b002a18805c08012d11d4820807e08237e5000c94801e0811a790032c880481f427800e8036b88001287eafc0032085ae57000040801002862000720801337055f2c81520da728049c08137d50014a0806e08006d900a94c8016187cf800060813f0300057c80243ebe9c00329d7620003c0805b9700056880040c2be0001e069e6400562e7d08003a0801d7d00c78c81380eeecc000e0803d3703c338802a08368d1000064804e08080cb0002c8801642c174006e13a9c00018064f30016c,
  0x809fa30006d8805a080021d00ebbc810a0801feb0110b0853808004cd0116a0815008000e51b3f00803e08003b900881c801e0806b89001c58812a09296400b6c38c1800340802d43006960805404147800540800427006030809e089777d0000648046080016f8ad8d8800c0804e4f01b27080060b66dc001408000d3d64b3c802a080120d0a7a088016026a6c000808029bf042af480540802ea3007a2c80060a8ef800180a75a19000008807c1535d0003e0802fb3015784804e080563f00ba28816e03f02c00ea0800329529ad880ca0800fef0041dc81b2080629f0035508060067570003c08017b90188f8807608002ab04c9bc829608018071eb54080945cde2800ce04d2e4007c08005cf00504c80a41be614000a1f4a18007a080015b08005c900e8cd000a0800373245fa08012080f2b3000f0c804e080078b017ca0805408127150015a8801208085a900b7cc800632acd800500801d7500bb8880420801609039a9c801c,
  0x31e90001e080d7150001d4800c0451440030026184003c656c3400200822d41000094802429e76c005208005111669c8805607d9b4000c043c9c001c39537c0054026724002405ddec00060800025183480804e08150a3001a64801a0aac90002e0800a6f05300480b0080018d0800335042e3d00827413f000a40813339000ea880040a90e0002a080f067001a04806c0733bc00c0080089b00ffb480f008002f5010a7c811c044f8c05a40928a400143122b4001017ed34001214cf28006e081e35500055c80ca08014bd0051a880740800a633671308012055a5c001e024a30000a0b8284003221269800a21b709c00220800f2901f1108014080adc30018f8804c037b900050091e1000720802063001eec801008000c708003df02e285005c08004b105645c802804386c0002bf2000002e080052f08005990075e50066,
  0x80026b00674c803057853c002a06dff00006088f53700004c8096851378007e35da640046080175d13d61080440281a8001c0806d61007350803c08bdc1f000078804e080601100167481a61694f0007008023350f3c30804808161230005408018acfa10012808000f1080ec0836409e9dbd000018800818cab80346080388f0004d4803236363800040812b690010b0801a04d1dc00061e78b0002e0800cb3002cc4802608bc780034080ad5d0001e0805022d30000041904b80044411c50001c08054190024188012081854d0001ec802c080027704e40c808a56f6080016080295d00077480300800e9b09432c80b41d2af40096080d85500016882b408000b3080023905a221038a080178d02e76c81aa04883800580800e2f002bc88012080154300819c8072046800005008cbb87000020801c08008050093d880a808009f754cc48800e0267a400729245d80004,
  0x800cbb1ac530807ebd70840088482afc00cc930264001e039a500068080009d08000ef739001003012a160003452c1880066c12e6400fe12817000e208497a70000fc82d608001e708002ef017701003c1000035072498809ed0af14004201c4180004080027700c9c0802408010bb0076c880300800449005d18801a0857e710000ac80100800b9904eec480540822ab7000804802408002590202d4801a01a0e001080803c1f00673081a409ebe5d000008800601ee24003c080446501322c809a08101f5003b70804e080139d026b2c81e8348e7400a8080a26b00382480ac08b1e9b0000b483000800d79172d7c80061c6ad0001408002230107a880064afca400fa082ed8001e01f6bc0108080085300351c801a080af7f004fd880660804e79005cec80fa08189dd000198803c080137b005f1080740801cc9012ba8804c080014b08002bd043111009c08003d700c738800ec96a7c01f008026810033cc814c,
  0x1a726003e408005110141b881fe60a66c01da039b08002207a07c00360b8098001e08004b103497480388d9b740046080002b0800053646b01401ad08fbc00220802395000df8806e0802149004474800a080033d006d98802a080085d026a8480120802353000de080060800e570561fc803c0800841002d9c806006066c01100801b2501f12c8120082b925000064805208011d1398a4880120800925036dbc807a0f6640001c0806e930027d880b647bccc003a080026920b098802c08005e7003e9080040c30d800540801a11005ee08006324e64003c1c7754001a080098f4a53788198068bd8024008986230000988036083df4000a0c16f800660800aed2f8d1c8096080963d0032408018020f10002a080076d0096b4804e7d35e0025a08338cf00008c80728b40d8001e08b5ee3000094803a055b48008a080289f001fa48032080ece700032080ac090c811000018826c,
  0x80044fb37648803008011ef001f3880200289e8000408307bd00024080aa0800ed5001bf48018d5f5b4002a080e5a3000ba882f2067e9c000c087717100003c8020085c3e30000d48024543c0400880801d8903a9d480084fd3bc00601c5b14005264cda000480e89b0003c09b9c5300001880601e7638000e08315d90000c48006456bf000221fd3f4007410872402085a17dc014a08005bf00b8e0845016ba80009621b82c002a0803c4306b400806c292d28001a080a8c700c064801e080092388aff8802a082f5e1000334801c080023b00c4d480c280732800960802c4101495c807608021fb0177f0804a019f6c00045e19ac002a080a4ed0005a0803206593c00360938df30000108046082a35300008480320801f9d00b1208012080af27002744803c173dbc004c0808c2700138c800256d3f8008ea7511c00927761f80204,
  0x800989014c80811808007ed8cea1080261c909c003408001070b04b480a8998de4004a0803aa900686886240800527010c3080c6081719d0000bc801c0577ec000e34c370008a02347c027c0aa234000a05cf70004208021e90035dc8030080cf7d000234803e083565d0004f080220af314002c08212770006ec803a08004c1004b00804a028024001e08002dd00caf0800408003e504ae08802a39b82c000c93362400923497780028082fd2b00067880c0053778000e080438d03982c803c159d3c003a0800dff0018c080a2a272e40012019ff8007a0812193000de480dc08004cd01952480c80663ec00d0080060d0280a481dc0387bc064c0800d4f00a5b4800c036d74000619f458000ed32be4001e0800199080024b01ca91003c080701900dc18802e0c822c000c080095925d67c802a0801f4b0009908044029ab8003aa3338c0006,
  0x800095179d0c809808027c5012b9c804008016390013d48012080028700b250805c0a52c8006a321b1c0008065834000a08010fd205920812e1623940136390eb803aa19cdbc018a08002f500e850801e31f92c005027df84008a78d4800064084ba5d000078800e080078b00868c8012080215f0251388016080e005000f24801e08d5d0001406be48003008014bd005df880b208056ff00128480260801d4111d8f88064090ac2300003080060803cf700131480f0042e4c003276bd4000406c4d40036808005db06f77082be0801a3f0085dc806002370400340821f400664d370001dc088ae9b0000f8800a08015653251348002355bb000400367b0002408154d9000d9880360800347018d148024080baa1000564800e1fbcc80046ca33a40006080738500ff008086080696501b77c803008011ab00188c802e0800d812a9d68800e0290d4004e,
  0xb7e0000640802e570177d881ac17246000ac068a480092082915500029c8052080048b1f7ac0804a080487903aed4805e08033fd00c8d0814c054bc801ce083a62b00005c801c082040d00012c804e0804bad007ed880502f8da8000a32d6fc003c080193301bb4c800e01d260003408002dd0c2778801e080052707bd74805a0d9b78005401e120003e0530d4005e08008db0049f880e002a77800d83a253800d8028118005e0800f314b5b7481aa08008bf00976880b608139690004dc807008231670000848006080025900a320801254e5bc008c0b80b31000004831c104acc0108080052f83e584803e080099b025c60806c5552d800105bb0d800247166a0001e08581cb00012c803054690c0290ba69dc001c967eb40026080e2fd0056e0804e0800407005434808401dd1c004e08010250039a080840803059016dc8801208067ab00065c8028,
  0x8084a90009c88066080ec4d00040c80280e331c00780362ac027608005ab209c1080c808000bf0f91c080cc080010708008f900eaf9017808030cb042a9880240800067040bf080020859eeb0000ac804808013c3013e2c8114108d1c01020845a850000b080660903a890000148052080037700cfc0807808001eb080062b01425100020801d39070c948012ade568000a0258cc0042091fa9d000030800210587400ca534f18002405d63000f008004079564f080060801391141ad4800808018b3001c54802801e39c006601e3180026083f23f00013c872c01f4d40052080371b023730801208000973e6904801e0805a130014d080360423e400020800ffd035c80801e0811c3b003e2c801208064270227208076855d2c015e1db5c800480814f39000238804c080016f144f3080145e950800ac1f56300066bc65a400120800065080011b2752e10030131b80005c080312d028208804608066470104dc821e,
  0x103714021c1bd39c06ac141cfc0036080a5fb005da88036080017f251de480180805aef006a44805a13615800080965780076082518100009c801408219050000f480160850939000078801e80361c000e081201d001670809408002391d06b8801408c48d9000080800a080010db3f91c80de0800355095370802c0a32ec5000008800a0838a710000e4800e1569f80048350848001808036af01c2888022080275500305480320800be9001c408096080857b0005e482920801c4f0ba27080140801093012ae88036080cf0700340c805e08000bf09bca0806078de600006080001f080008b248f4d0018080055d0a569c800e08000ad390f98808408000c7a7ad008028080008905c67080182f7180001826e9b0005c0872e030001b88082080834100a8fc80b46b0cc401d601c480002a08001df00da54800a080042725b2e8809c0845e29000060805a07c5cc002a05b8d8013a679ffc0042080715d00afa0800c,
  0x4dd75000020e59ac006608000a305eb40802a01a42c00180801bc50268dc80463cbc10000208009fd01df9c8054132aac005e2f3b38005a08016250b01fc802c08016db003d8480421e414800220801145003c54801208014710073508020080ea890003108064127bd800380e9c98004802fb48000a08000b503537c8002080128f008ad080dc080a83b009d988044227770005440e9280126080280d001d3c856e2dc360003808017b90a2e30808a0800f67004bd48010080399b01929c80e00d4eb4000a034158005c28ddb0000a080092b033894806c080102b07f6bc8026430288004008c508005630221c001c080062b9e0d3c803808013d509e234805801cddc004208049ab00bf10801e080112d00359480180802d43020034801a080005908002870a33f1005208005657257548026080aa830094a08004040e78001e0520ec00840800c89001e9c8008,
  0x100003b30da6c807e28dac80012052b1c00420805bf100c1f080240804e4f0006f88076080015d021c2480560804a8f029e30802206030c03d2080069d00d728802c9637900006080728f002fbc801208005a701cd20802290e8ec00200449fc000408002f5180bf4800e08012c1009098803408016ed0141f08026084e9a900019c800c371e54027408017d5073494807e7da5b8009c1fc8f000aa0486dc002208bfcf3000048800203e83c003a08001c900a5c0801a43694c007e08001c10108b0802a3f2894000603be30004008012fd001b9080c60800067080015b7b4ecd00cc20a78c004a01e808002e53a6cc001a08130eb002af8809608000ad04e64c801e08005c9145f0080128a63640042080169f1ff7a880120acebc001c080033b277c5c8054081d79100015c8144030294001a60c3c8067c0806e89010aa080921a136400520800a810b72b88024,
  0x8002a50090408046a01b5c0026289cb80052022fbc00c80800209080025900e78d01a268c8b001100800fbb002ef081662ff724009e0ad07800285cc65804c8080af8b001038800cb8d5b000080804541048040802e0c4bcc003c0801feb0473f4801a080fb7d004eb8806c0800e5d0029208028080229100bf70802029f6f0004e0808bff0004cc8048bdd99c001005e074002a805d100038037e40002830d8f0003e080864d0001cc80280800223008a0c814008049df000dac8160080508300122480b401e54c003e154480000608024cb0006a48040080112700f0fc80ae621be8012609e29b700000c826a080003b08000f1094ae900c80898d070000c880300779a8002e0801237004dc480ae03a230009808734270000a0800c03de680052082718d000d748012135e400002080159b0079fc8090081ec7f0000a4804c081a2c00f8083344300005c8060,
  0x80296f000b8080340802507006fa8800808003a1bd437880120800269026b9c80360fb098004e35ee34020e2634c00218081aef300011081f85fe52000480802a830034d080a808019ab0064408006062e4c001e46be18005e080094d00341480f60801147000cf0802401c63800660dd15400960800251cf76b0807e2b38cc006e0804903004258803c080c02f0032c0802e081f3030005348006080021d033a68807208000b506771c8036177678009c1efb10009208001012c9d0480be08006d34e7410806e96eb64021c09a86fd000014830c0800cf70055dc81020865881000080802265cd2400480bac3c001e18b5b0003c01eee8005a0805a0101d21480320801619000d60802e0b00040002080006d23a0808076080b96300030c803208b326f0000508054066fb8001007096800120800859092ed4807808017630083dc802a080011501c200801e080025105d9e48002,
  0x5d108002a08022f705cb74803608c1ee5000048806638e9ec010e0801069032280807a080060d00649c8190080010700fb3483180800ef904f1f480180800c114ffa0480de080018d02ad5081e067da90000209749c002a0802cff030208802805a978001208021f10b4a5c801a08015bb001510805e02991c0026089591d000028802a9f6d0400d20808acd00e750806a08004a30f8c348072081798002657f184002a055198004208021590fd39c80060858a9500009880549fbc0000c00800bdd8eaa80801ed823a40054080026b01757c8010086b0cf00012c83fe26a58000060800257082204800a0823c57000720806e080085d1a7dc482c20800b9b2cfd0080ea0a7b08100000c80a208004ff364818804a4e3f64007608021f5003f188006201c9c001a0805c87006b68809a4b284400020800907002f30800a07ffbc008a0805e07000318802c124510001c0fcaf8005c,
  0x8018b90385cc805e0801241007a288092081474f00076c803608214a9001618808a48341c0052083c0dd0000c080e603b4bc001006e0dc002a039780006008003df0498c08038080144500ffb0800409b658007808ca48004213d28c017008023350024dc802a2bc7e000300208c0013e0801ad700e2cc80160803c1100bc28845208009850139548078080556301aabc80641a622c0036080220f05ec50802408001eb040c088024a209c00030081645d0004e080d808c7a3f000030801e080c2cf005364807402ee2c00180800107028b74800a08ca033000018801808082250017b8807e4768a4003c7ffc14004a401bd0008202ef8c000608010f108f580801a08004490039a4801c0801de1007284802a102e40009008022090034e0805a080018d0152c48048c6b93400140225ec006cb76be4001e0737e0006a08136b100302480080805cf9014fbc800a,
  0x2f0da800600801ec7002c58802a0dc9ec01700801c3d00847480d6080582d00082880da0878d401c00804e5f0012248048d86d8c0072080027708e020800e56e684007c080149900b42480020261c8001e76a13400363c4de001a40542c8000c3d7480001c080465d004a288038088700b00003880100810903001ba8802c08004a9426fa08144080e2d90005a881e42fbcb0000c080add1005cb8809e0805c750002a4800c494b9c00280800283046b9c80140808b910006d4806a7ef3d800d40800ae70027d0817249a63401b024360c006c0807a7d002eec8014080058f130c8480fa0b2878008c301960002408079c90002c8802808085d5001f0880666ca584006c72de84006808561e50000a480fc08043b501f7cc82382d18b400320800191080037302b2b94016080047f01a55c80aa23da88005e128334002a0b7d680050080a7930002f8814a,
  0x5f2a38000a174024004e24f618002a0800293012f24800ec6519800340ee2f0002a065afc0024092858500000c800e080c98f001468800a0a84fe100000c80120893a00048af7cd0001e4a207400800302b401900bc73c03a27545900044080085112959880220800371005124800808063b3000fdc801207eeb0002a080098900319c80280800301080041b00756d04a008a0940004a108a4004a0800761201590804610fb240006c17b9800242ad59000240817e5b000bb880080801a4d087ea8801814b5c8000a3d1a3c001a2d98c000160800b6f0771b480620800c8909e29080220a1984d00000c80b608ae20009c03c20800fc0800b5d0015108024038eb8002289411400620800cb902ba20802a0801345000bfc80120692a8013e2517c400f0080023308002c502e035002802e1640282140e380048,
  0x801e3d01cc08800c080368b07f71080720801069006c9c80065d8d60000c217878001a0812ea700011c802403bdd4008201ab380150080065b0103388188086db9d00003884f2023344000603c2c8003a08007db0034d4803c0845ea10000e4801ed40a00004e0acc7400f8081a1d3000274815a076ec0002650f894000c036b54001e08001510169a08040cef8e0000208638150000dc808a080be5b0006288010158e38007e08005f30062ac80681d3f8c00305031a4001009d3dbf00000c800c060504005c2167dc02440821d850001bc8020080083f0027448010083bd7300003c806e0810c87000e388018081d41f0016b8803c0808837001b2080043b5d2800d2080063d38f3dc8248050e3c019895877400940832d4f000084801e03dd700020080076d004ab08018080023934ea60806018fce0028e11adfc0028080352d001074806e,
  0xf3294003e02f3500016080215f0306b480d4aaa344051408003b90345b4801e08e9d7d000018804208002a14b189c80200247cc003ca83e54007e027220000a081198d00138c802014927c012c7d7f940126035d98016c088ca77000090800e04baf400ca080f7d3000c608042080011501c32c8014022844000a2639a0005408029030062b8804e42063c00502893dc003c07d78c0058460a6400ae080181d02a16880080802f0b03fff88006080025fb74c84800a0800125080032902845900aa1fa624000a08147050007e0800238b274000c080082900bf848052081374b0004e0813408009492d7e58877408000b308001a50226f100ac08000830372d88014a58ff000060813c9900109c8006080b9a7001678801c053b80001210dfc4004408053f30045948028080a6e7006d1480480801b23000a14805408004cf477d5c80320800191031dd88018080a2310090e88028,
  0x81b9e3000660826402a55802c4496c5000141349c8000608013eb13b2cc803608001fd08fc3080100800bb735e23080080deec00076080005302f81481d008001156d981c8028080c6b300080480080810b61000434804c08026b30d11fc809808591cb0000dc8066080108701a24080a0080e675002700809674dc6c000836c5cc004e08010fd0023f880280800043038d48807402573000180805921000340808204053c00200538f4034008002a501ea5c81e86cc76c001c0e970c002c8584fc000c081918d00086c805a0814ffb0002b08004080122b001098809c08019db0033f0804e08005a7441c8481140802443044424800c3b6d84016802be6c002c080c0b500497c801e080004738f8f080e412ff28007ed9ba3c001e7c0d50002402445800220816a5900015c800e08b98eb00005880c00800137102a78802e1654a40050080555b0022c4808e1fba500042,
  0x58b3b400a80800a7f0026c481ca09506000460800d3d3f708c80729997500078738e400050080229f0022a08334080a42100073882420818af700149c8010032a0c00141c214c005a0891c91000058805e0800bb91cc614807a0807bef009a28802408071c30134c080783474700004473ce8002634214c001c08001370bea64800c4a2ddc00420800de7391248807e061c14001408b37a700004480767c4a78008c08005cfb1ef008166083a24d0000b482120800517022c90812a06cd5c0048080524500918c800c0fd40400380803347007834809c085a3830000d48226080047f021d2080c2664a14004608009fd016950815608055f3000564808608001a321564880460a6c14001a080001d081268802a0808e79000ca4804208008830a9840813807a530001601dc4c003224f940009408017e9001ab8800c03cd80009c466ff8004ac96f64006a,
  0x3d96b80064080002f080085f06900100021046b4008a0674a8008a08053810004fc8016080013721e5f8805c0804c930005b0802a7d542c03e408939c500006480480853b3f0000a480fa11757000441ea9d800dc080094f0276f0800208132cd000c14805a080074b00234881a22f2ac4001e080064d05ec6880a8025f38000c080017536a470801e1a133c00ded0177800f6081fd8f0000cc800608001a5187f80800e5d02ec007c0805455001944803e3b89700088439860005008003ad0c47c0803a0e5aac007a08007c90093f880ca04992c00260768b8016208082df00129480240802a8900b6448064082bc75000294810438ac5c02820803a5b018c5880a257d88c00600dd41400820800871006270805008687a300005080300bd430005e01b5ac00a2082040700045080440c0e780046386ff40014085759b0000a4804608018d701807880a2,
  0x800be901fdbc803c2250440016080030101c2d880300822b4f0007c880a810aec8013401d3200006395384002e03e508002001b028000c0803dc9004660801808002e303c2f0802a0801537013a74800a390a08005cac54f000520539f4001e080006d080009717a991001e9080dc004e1000017080009d6ccbe900420801d7b002a3c80c808111a30001348034083462100074480ea080008b036d988150090d080086080751f00047c8042080c829001e2881de13b84c0330081518d000e94803645bdf0004a01a6a4003408026d5001d34800e08005d5003758803408000f1188df0803c0802f2704db98801808245bf00058880501cd2d8012c08001070ce53080360422bc002a416770007808012731333008072081686d0020a4804208096d3002c3880121a6b6400600800509009f1c8088240fcc00020800611b7b720800c091f1dd000038800641aeec003008014990014fc802a,
  0x1c19000a6080089b04fa1c808a0806fe9001230814608183cd00034c8018153dac000609f4923000008802a0800c251cec4c800c08006cd00c2d4800c02d854000408092d70039cc80c008001cf010b6c801446b43c028001caac008c08000fb00edbc80b2041e68012808026ad000f888244080038f0b01c082e215e22c00120800199987df880e001a3480004080377f00057080200250d000180800713017aa0801008004a37492808002066e6c002e0801241003060800608018b3103adc8072bb60b0002a48bcdc00665bd8b00002080146f0de8e48006072100003008005ad008720802a03230c0066027f8005da0ded8c003e1925b000600809883007ab0803c0887761000038800c08259ab000a0082b0421b60005a080a649000f0c800608013af00ebe080540800f0d00100880cc180000d2d1ce080260810b55000244808a0595c0001061e7e00062,
  0x16d12c006c0cef5c002a417e9000840209380016093354009e0a6a2000820800301006294824050745c03d4080175d018c64803c04d2040048080097700715c80726fffc80028103cc800440800bdd00335080dc08f6907000018802008006fb0bf9988054768830005e08068d700084c80140805d47002cd4808a15d80800041e41100026160ccc00a208002cf005a408076080015b06876c809c0c084c0066080010dc06cf080860802011000844811208308710004e0800609c6fc00260803419037658802e1b375c0020080071f006bbc801208001fd00c9f880721b3d9c000a56e8f004700800071022550833462bf98001a08678dd0000bc802408016b5219364801c08b0deb000024802403954c000e0803e1100ce5080040800c0700b5f8805001d1f80010083bf570000a880022db89c007c350244000608000b53a43a080f8,
  0xa9a040006192240000e08000430800071046d45001011a2ac00381791ac001802ca34003a036cf0000216a6bc0072200a38000a08029d700234c801e0802d1f00d3f8802a080080f090e34801e9480180048028d88005a080109d2bd42480140800511033ddc80a808006834c615c805e03aa1001ee1959f400480801709011224800a0805705000690803c0800a670881588192084e44f0002f4801a31fd6000100800097080010d2375410050080c7ff000160801e0817e43001594807e080063d0043588084025d200106025ac40074080085f93f5e4822820a5d40006ce4f10000c080af7500287880520801ecb13f8fc810a7f7fc0004c532db80072081fc6300087c807808006d902cf94808c080010f04528c800499189c005a08081bb0024008030080413b00096080020802b8d0021dc801608005add2c93081160ccb5c0012080058100bc2080900800a390058008042,
  0x805d3d014fac806c08071830017c480140e59f4001608007cd5ece4880080d9bc8003a205e54006c25635c012e17a7a0016c1541e80024080424300168080620800e8701259c80243bf8840010432b640036080013704e798813408001b717f180801208011a50011e482460800e210a07f08172081d9e100008481ca01dee80046080fd67002bd480365993a0002c0801591000dd88006080183b004b34802408017b900134c800c1f8334005808005c9002c4c8018105c6c0006635b50003c05bd8800c008fb4bb000018801e08002510139448002080b07d00a41880060e2e64000c080065b02faf48082080138702289080140800d2b7cb8c88384080071f0abbe080c0080043f0af8e0808202516400180853cc500006c8042080085f5671c8801e08006cd0418bc80966e0b800036080177711e9d480b00808cb10006c480284d298c00082fe37c003a140be0044a,
  0xb45cc016c367e6c0176552b1800160b98bc0032174fb8002808006fd1a6ce8806e080411101e02c809008001e7a321ac802a081b713000118800a0803dc90042cc80320805803000320818603988c01da081057f0000e08004bbffc80038da574800460801bc500888c801e15e8e0005408023a70184c880180801d35008448806cd1079000aa98600c001c08006c5003d5c80682299b4012a6264c000aa08009f7010b44822e08006832832b08244071b08000c08004c14ec6908020080191b170290801608122c90007ec800808006fd00707c803c02b2f400240800d6902a49c8016082fa55000078801e89b7640020aad784003406d3ec005a080774b007d10800ed1705c008208031f7010650801875fae000780800fa719e810843a170bf40036080021d82351080040801421003eb880122a9a2c001e21874800201bb1980052,
  0xb29600028080033d009870801a78913400467efc30007a080d51f007774803c10f61c003601e9c800909cf87800460625ec001e051870001408000f10325b880100803cf10477d8806c0800f5313ef9081dc08018f5004d7886466dcd3400ec43d294003a08017b301c560806611cd6c001e2c5a88000281fb44003c0d784c001608001bb00dad080240800683002328803608193c0078729a14001a0801567032a2880a80802eb7000aa8808408077810157c0800a7a0d3c002a4a2cc80012080bde3001a7c800c56d0e4001a080a5a9007bc8805408047390018408070089f33700006080300800647145e00806e08005a70065ec80340800cb500cda480aa11a09800060802363000f6480be727c20010e62d14401520805461016de08022080d4c5004f5c803239545801668da374000e11a29000d69dee0400ec,
  0x7dc6400021f9be80028057bb800500817321000338803c49b800005e08005cb00833480022b73c0008a117b44011a080d82300048886360f44fc026e24d6b00024a3e7c8000c08058df0002d080180804133007b608026db0dcc003a0800f951a72a0800c0803cdf0246d8803808020ed06053880060800a8b1e3cac8010033b1c000201b728005202a474001a296d50001c964a5800aa08086a700118c8006195b78006402cd900032080763d008564806a080010f08001f70116e9001801e558013408018eb00fd6084ae0807105004bb48050058c3c038e055ed8002c080321d015530804008006f7011130803208e516f00002c800a0800e71031ab880140800313260d10807808744070000e0802a0f051400760803b530013e0800e01c2a4000a0b4210003c081006f0020e8800c18c960000e08001df08003d1007c1d001e08001b1a352f88054,
  0x8021dd136584808c08012df01849c80963585080082468bac003601a958000208070190010f4801208008db0073c0800cce12380064034620004e0e73e400e6080bc0300027880a6ccdf740132080d247004b78800e080109100c3ac803035920c000a5dd57800320f575c007e36b8a800f40bd5d0032602d4f401c62c16a801b608006170d5e1c8012100000d528d68802a0431340002080c3ef00155080282026e0001492fdb8002a039c340054080bb4f000b24802a0801a0302e5b8800a0802fa50006cc80440d90b40006024bc00028080483d012f308018080c40004a08024df0c2b54807ea4f3f0000a0803f7d000414809008001b75b22ac8042080094904b5e8805c080230300154080ee08001fd0fe73c80180705cc000207cf90001e080cb5900011c807e0800623008408801e092b9870000148090b6ee940058,
  0x8000c50294d8800e083782b0000c4800a080149f0043c8806602f454000c080074f02e0d480060800cf7002ad88056067ab4005a37cf78004c080040f2b296080300804f75002280803e08000f108001a50e4585005e080006b34d2c880142befe000280800a75195db080cc084a4f500010880240446700030080664700e550806c2800005dc26a8803c04efc0025a150ae4018401a4b4013e080059f0049c8811ac2013c0126080166f215b688144080b56f00030080780802777001b9080aab7781c003c080b8b700122c8042021740003a0801813000dbc801e08084e3003630801a07352c00dc080021d0800427010ac5003808026050d267480069ff7b8002a08011f5001e7c802e9f7a58005c080032b007e40802a1a308c003004d9cc00040800a7f06371480920800d8d2d1ae081c0092a6002ac08000ad15bd4882760245640014b4854c0048224ef4004e5b0c280016,
  0x80017f415840800608003d1298934804e0930c5500003880b4080025f83b250804c08000a708001bb01b7f900620800985149f5c80420300b0003c08013f9004b8880222ef614003008006230035348098080038f004424802818a914001a0805ddd012580803c0f630800340800059049b60806c100007101ffc8802a756cb400ea0537600042338f4c000808003b97b9eec806a080006508000d3027409001a0978c4000c6e68fc010e08001eb059ef0875604c14400f00800b7b006d4c800a2d591000840800c95012fa8800608018fd00bb2c803c08007cf01d4548020080052f2d43e4801c0805675008cac800c0cebbc000e0800abd01e7488006080004f0916cc800a0821301000168803608a1a400380800bb7002ddc803a5c61a8002a086a91b00003c803c2c379c001808000a326694c801409242c001e60c928003c0803121004e10801c099558002408010250cbdf0805a0801c730034748042,
  0x801db3000b78803626656c001c05256c0048a63a9400083ba8bc001c07f82400200800ae72183ec802222cc3800680bf548019c35f43002ac285c48017a0800cf100c30c81160412580034080673f001e9080bc08003712575d8804e083b5370000ac8034080172300470480e41a364c014a15a84800143fcf70005a023894004201b2f800600800557009bc88030100006727e108806008000b50566488006080020b0ef254804e0803aa9001ab080040805ba3000558800c04a8500062080335b000eb4802498e3e4000401aed4005008a169300007c8006080031d00f890801e0800377220a2c8046080163d00211881ec080079d001ef08014087bb9f000028855204de8400828a54c0007a080269b068d64800a080094d27ac0880561800005aca92c800a080c06d0006188026921c34002a0800f0d18a76880840805a9d008bd0803c512e28000c,
  0x8000bf023a6480dc8bc284004a06fe08007c1320000140082f537000080848c05ec8801a208039e501f91480621d8a2001ae08000c5aac994800e535f88003008980b9000028800408007d3085680804e082291300006c801edd1f18004801e108003087c4c800380805aa9000638800c081c3df000eb0800a08023e3000834805408052b100a9a48014080031305039c804e085c6bf000070807602385c005047d9ac003c61060c00464eaf2004100800c0b109a00805e082634700045c83a2bf1600001401d3c800728d8b24000401f44c001e0800115015d50801202781c005445e88c001a08002770398f0808a089812900007c8006a8de100072081bb5d0002a480700800a7b01c50c8014080e07b0073dc802211d2a00096080115934babc800e080141b183bf8803402c970000e234d34005808794ed0000548006080008b080025102be790050,
  0x838a4005008dfb7100001c87140bbd0c009403243c00020888b2900004080100811d3100492080260800f47002dd4801012450c001a08002cf7bbb00800a08129730031ec803c0800c5f00a8fc80120383d000140693080064080a0df0068a0810e080049308009a900330d005c0800755015644805e0497700062a02d340118dbb934001204495801c401efb0001c18b988003c08000712848808008345f5000483fb1a0008a08c57e900003480e20800133209988859a0a070400320800371089830800c0801f49041bb880160355140044a961a4004e01e3b800220800a5766a4dc8026082629300011880ea05f914007608000c50253f8802408002c5047f708014072e180078034c780010080292100aff8801a4c9f3c00160800bb9001de8801a01e2a4009c29d05c003a7cdcb80030088a7ed00007880300d3968007a,
  0xc6c3a800440a03d0003c0831f0d000058803a617934007a0b32f000123a933c0076045cc0000e01c9b4001e04dfc8001e03098c001019b474002007fc4c000a08024fb003b8880200551080028127098000c080d283001530805408002650308888032080022d04517c80221551c0013e0e031c04fa080199300ae70801008007511afe50802608012fd001ab4800a0800dd50019b0800c0801fd3020aa880d40846225000430803408004630526c880182803380006080df99007c44801e04c23000441425880030200788024c0800a6145d15081560800fd93e5274800c08001c903338c80344ccd3400cc08009f59081e480c2081af6900099880c008009ad003c3880460804b5901016480061d7f9000aa0801d39015d248016080686300e31080063aac4c005402b53c0006d2c150000c0750a8000e18913c0094,
  0x8002dd127f44802c081c03d00176c804203d3a8016651eb4403a201ad18014601ab8403240cfe3c001c0808249004164802c3d909c00180804f49000784807202ae8000100803761006660805015ba40002208013af00144c801208911890000788050086b4350000c8806cbc46e0006421b3b800200801b55001c4880182d54e8000a0bbe6c003c080001f08000c10836f5009e096af0b0000208070080074f014700804e080014b40295480a208035dd000660807e08002650752c480bc029354029409665c000a080629b0076508416aec86c004c083a20d0005dc805a08611bd00007880961003ec0048080004335c8bc801ec46e00002408083d700ec28802a08029e9088fa4801e08002ef21e6e88012080a7b9009864803802eda4000a0808c27004980804216d67c00720209580008080f1af0015588058ce0bf8003008185e9001218802a080177b153c548036,
  0x7426600070024780024e080230303da7481d8c2d6540162b51430009008001bb029610800832fb40001e08064030003d480ea518a50006a145dac00260820c4b000070800c08009eb06344880121342c401420801b470739b0808a05befc002a08005cf035ef8804808001a5080071300e8c9001208001390f1194803e08004b10073d8808a03893c008462faec009408008410321cc824c0800a31049d1c858e08001c91cc8c080080800c110030108024127aa80018d86cf800cc093a60001c0800047068bc880869a33c4002208032630131b8803863c4e8004e080b40b00027480341c0dac001a0802ee7000eb080224fdeec00500804859014b4c800608001cf693980800c0804bdd0081088028080ab0d00acc88024031b900038040c600012080074f1985bc80100797c4002c081c415000494800aac6a1000200807525000430802208039bb057d448024,
  0x800c250823448146080015d0b5fe880601c58080234154a800096244894000c0b4e9c00220800dd3014838804e08001f70800287008245001e6192600002d0111c007e08000ef060220803434b3d8002605d4e4001e0d115001ec0542d8033c3d4e60001c04b738001e0803f91000504800c036894002c08024dd0ac96c811e08002a55f58c0801e08018d7000a8c80900939bc1000024806c080010d2d39cc8032080580f004c788016080491f019a7c80a8083addd00039c803c082777b000174801e0801837000a38805c080005908b3c080100801b3b0014a0801e100006535b164808608059f500fa58800608060f5000ba4800a053e0800120800f29001e6c802c08001a501b934807011f49c00120559f800c6080032901307480c62883600132080026905d30c80140bd8fc012607ed4800466208bc000c0805777019f8c804e080358d00b1188086216104004e,
  0x22c48004c116f10005011a470001608014e30012fc8008023494000a08000ad0f2a60802008003970614e0802a080ecf30003c4807012d1040050080010d011234809a84b178003878779803e8ba0bb80014222fd000060869e530000dc801c08002a10058748096080061f058ec080900800f4d016aa0805c08055e7000b088058080384b000e2881a0225ea800c47fffb001f208000ad12297c801a080509f00b9d880220804ea101b7d480020800f0d002a50805808043af0006608008080d8670001908012080118d014f74800c08491d10001cc8004080010f02294480086672340042063cc800400800fad038e3880aa086df6300002c804208060bf0111a0805a080ebdf00398c81a461ca3c00e8080125f01c0d481e8080887b004874800a1782f0000c0800137017d18803014f1d8002c0800359068fe08010080006b080007f728e8100ba082d73100027c801e0804465005850800608002bd1cca648048,
  0x77ea7000b6080b21f0005548006077ed800a230544400220800aed0208b0800e080e0050001ac8006080138b0612b88064db5ee0001a098bb91000014803408001c108002a100ab0d006608001df01633882246b38f00318081198d000740810201a26c00640800481921bf4801e084ed7b000288800c0805cc30002a0802c080146b00371880420813d1d0019248006551f1800400800bcb019518806e08008f53c62ec80102793cc009007aacc00620800ec3001268801c081325b0009608138088e20d00009080507523b0002853094000600825bcb00090080b4026718005005a068004208024c50032448094080c3d100036c807a080260f09d5388094080005308000e30392d104fe080127901dcf482d801c12c00f008103ed000c3480660801dc5069f2880340389700012d71b1c002c0be2ac0030516bcc00160801c8d04f158801e08002f56857ac801e0571b0001e080091d0037448026,
  0x8000890afbcc801208003df1c11188048029bf800121057bc0018080b2a90002dc80300800e1707fd64801e0803aa9047658803002f1d80014322a50013208001e70d150c818401e0840014081e33b00007c827c0801e01006c4c832e0800d85011388800c08050030187508006133a1c0018080327700180c8054080044f00f0cc801a155818002250115c002a08006ad03d4a080260dd74c006608001cf00da48801caff530001a0804229036ae4803003595c017a080035b01f978801803b9a8002808007b512688880380a76980004080e17100027080380678e0003a05c9c400320802a6d03620880a006ba780018066d08017a080051b0a6554800e196358001e081857b0000a48270080c0310084ec807002abac027802eab400642c9a9c0048080187704f05c8054080114706cc9c8042080804100757880a8190ae800d83742f80084,
  0x774cc40006069b680054080009708000c50302b10006029edc0030080288100074c8048080043f032564808437a8b4001e080417703fcd080a0080040fa2609083aa08096cb004754808208000950271c880264d9b640270081374b000d948016080003d080013928f1a10030080c59f0015c080148d3ef800606d7d6800060803f37002edc808a080052f002db8801c0802c6900d200803604476c003c0536ac0038806d1c00360817b390001c08010080044f12426080de0800b5100c2948044080146f005e24818a085735b0001f880140813f55001ba0802e01c4940012139320000c08015c500322880fcbcd870003e67538c01da01dda006d2080050b00872c8028033bc400620387f800ac083010001e0261e40012080221b024990803cb1f7c80008081b385001838801808003d7006bd88022024e7c0066d7200800260801ac9001ba4804c080082300f4d48024,
  0x80010113268480360c3d08007808000717636c880124a9afc005cddc66c004e05933000300f5570000a054054000e08000c72b5e00801c08030550044e8800208006f10259fc809602f258005a080010701108480100803daf001ca4805002ad4c005217958000124f5d74000201e988001601ec8400b40802ecd01f83c801a254290003c840278004c080150b017280803032f520001a0800af116e35c804c08105cd000144804a0800257005fc0804008100ab00054080500859bd500016080dcc2359806ce0800acf1fdee480060800829151940800a0800ce5885edc80540818ceb001014807e080723b009a38807a080836900023c806c08024cd0154dc804608002ef14f5508054b5c998000808002a50056d8800c08029d5001ca080b88dc15000b40ccdc8003e8c2bac000a4b39a800440800a1f6dd830804c0377b800060805435002ea480a4,
  0x8005650074dc8038040904004608000d3018c00806808107f90003d0801602e074004208000fb04e48080080800c41003a3080540803847000a48802a080fd2b00293c800429d924001808034190748bc8042080406100724880540803067000ab080a20895057000024800e03cb30000c02e74800be080018d070cec80c8062d0401ce080006508004cf0384d107746c8ba8004e2732bc007e0b7a90001c080280d003c48800808015bb21cfc8802a04d0ec00460805507001f08802ac513b40024031efc003008042190010448006080103f0798c080060801f7b000bf4801806ae84001eda82a800744133e0000a08018c10e1a8c80260823251000080801608042850008ac800c408fcc000608075e50197108006080ae2b0001ec806e090cc8004602316c028e081eeef00012080380800443003fd0801227218c059208047b100f018818210d654002438548c001c,
  0x80035f45851480200802a8b001f7c805ac263200090cd4bc00012086c3650000748066082ff1b000850804601a4fc0018c8ae7c007e02c658041604fc7c000a0800b577b9eb8801808003df9afb48802c6d0d50003608037d5001de4803a0800641022dd0802a08080a500530480020275080060773fa8006608012b300352c80288dbde40056203990028c080007f0800287096e8900b60800d0308992481fc08f0dc900003c802008043070030bc806c080229f11f224802a4c19f8000c01c5b000100829b00008081ed190002e0803c21bab8002808001bb080025f02f7a900785093880018084ecbb0000d880f20800bcb31563480820800119080016f0994b1004a08000d304d8348004089bb79000024809c08529790001748032080224b00662880d630794403c80845f7d00024480220b8c3800d8080002f09af38801418178000340800133087288802008007450548c8805408056830002f0809a,
  0x1b09c008408035bd002bd48018a17774006c0803e05028824815c25998c039008016750817d480020800d7902b438806a0801139237d1480202a0374002408071050013348018080013700e954800608002f5023ed080041c1c880042080199704d064801a0808d01003d30802e080652f000b7c803e0b7a58000a29426402d8066e2c00be080170f0278588134080265306841080ca31932c000e027140006c0a974f1000008812a08051a100065480a808020e3001524807208018ad008460803008001a50331808012080005902d234802c08039bb0032fc804e552968000408400310002a081a408000fb6654d8800e51f31c000408000c509249c803e08031d5001fd880240748100018080013d01c00080425335cc0016080ea850043b0808c0800af1006cc880a8730438004e2d8074008408004bd0a436c810c080085d00570c837e08004690800481006b1100b408002f90111d8809e11acec001c,
  0x800b8d03476080540801f5106a5e8802e0827bb30008ac805418c51c001202b1d0007808000a315a02081a604e2540136254b3800ea0bce5c01b00806b0f00387c8278080169f0a31cc8172387ae0000808003b3015770801808003290338208046088932900014480620800853005b308024080018d05c7288036080157d001c94804e08000bf018ec0803a0805fd5006e1c805a08008695431088050030a18004801f748003a7e3fcc001808000bf345c3c801e1443d800080804f7b006658800408000610800095049411002608059890085e480f0db9a94020408004d51afe9c80820a17a8001a07f57400580802719002154807e08009f51534f88096852da4020c0800fa1001e5c8208080080501592481d405247c00140800269011684807037644c005605e168005a09ea1c001e7e8458004209da8c001c080440901f3d48012081678000e0803e1d0057648004,
  0x802ba90b644c803a08000713f2ca08030080004f997c808062080586d0055cc805421f934008808022e10019bc8390322a1c001405800c0034040c14000808000ef03839c800c02c02c003a081102d0009d8803608051230112148086080249b001940801604c2fc002608244210000888054cd3ba0003002c24001980a045001da18b1bc008a0800065027b788018312d580022571ac4007403130c00240803c1701a374803a0802c41001890801e997cd4000e20f7b8063c145ca000160936fc005a08000652de100803008002094e2e208018192150001212825c00480801c1900180c8066080022d8a2a308042addd74011008016250019c481f29c0ab800704f3098000c03ced000240a84f8002a080163908f8ec8024080a5fb000174803214b5280016080204d00396c800e080064956b5e0803608038a7000e84802a,
  0x99774402440800e576596f4802008003cb1b49ac8010081178b003b048054080a7d10011dc80ba08004fd2061f080b639385c02800aa76c002c080303b080f54806024665c003a0800ec301a2c88078d34b38006e3de1ac00b80815c65000414803031f9d4015c088b3d900002480c2080545f0228208034094523d000018800e4d6a7c0010027924001a426b98010608001c900fa448020095e1c001c0327b4008c83ad54003aca429800080823c1100068880820aa4b400c03ef18400362ed32800442746f000fc0800ad901f49880ba2559f403f4081e1bb000504800209ec48d000008802408344f300005080764739dc00662a1638004e0803ba7003aec82840801bd70059148024175a3c0052080e46d000528803208b8e310000148040339b64004208047e1000d20805a0802abb00056480360810073000300814008544f10000808096,
  0x321308000c08001011415f080220a3014003e0800581002cb0801c0802e1f0010f8800211dd84006c9e7a4c011a4af4e80094080025f0062a0803ec1a8cc00480800be904456c800a0814aef00018080260801343417bfc80ac0fc3fc006c080050b4d637c800c080028708e20c829a08007730bd288820a0d1934002a40c7d001280859b5d000200800606733400040800f5b39b724805408001e7013a04803e0801a9301ec38804213e6c40028080d82b001be4808004e2740042663cb0001e0825e73000b0c804c080236b026b748008100011b0129d4802e0801a89001050803208000fb0d1ffc829406006400ba08bfb01000050800c08006df0047d8816e080143b007d6c81440548fc00d8120b54001008140750017f48006559128009008000f11e2fe880564db2dc00160800043080017f0face100780808957000930801208031d50005dc801808013bb01a64c80186f5304005c,
  0x809f91009e70809808011f500e4408084c3d588001c087480001e03926400840800d7900234c8024080090705c6ac803008002870cd284818c8d560400c20803dbb024cc8806608007e108aebc81de04b6f001b208002f9167a1480beddc6700006083d4450000cc800e2b27d800604e19a8003c08098fb000bb0802808abf35000060801a080094f04e2bc80120804043009dd8804204617401f613e7c80140080259d0006b880280802c35031f38802a214c2c006c080004f47868c80ae0800971155ac0800e0e7094003c112dcc001813841c008ebabbe000306013800012029a54011a08006a300bc288048080263f001998804a08057470092b4800c0802f7500718480363bde800144101a6802e00800b6f00745880ba0800683108dbc82480828f4f00005c805a08003d77f9e80803618bcec000c08005fb00562c800c0800335039dcc801607651801e8,
  0x80042704ce1480d238f630009a3ebfec015015f0cc000e08026b304630080580801b2f073e90804208006a306a65c803808016db00ac3480120840af50002d8803ca1fbc0000a215c1c00d80800e1d01008c800c0800cf74e8ff480980b8dd37000004804e0808f8d0004d8835e2d6e1c010acfc488000c0203500082080191b000dd4803608a7d710000c0805a0804903003a8c8078263bd40026080084100ca908006081bce30003dc807e02a0e8001c034e30017008001f331f1508252080323500073480540802fd100278c80180800095071b8480122f2ab0000a0578640012081a16d0002288078080094f243378801408f74000600800257080060d010301007608000a7080019905ea6503145fcddc019e8e523001200811c770003b0801c0ef71800360967d40006080594d01af40800e0a667c001008001a508001c905904d001808750910000548044322ba4005218aa58009c,
  0x51093c005008005290d5ee48072192f1000641d0e08000608009d90281f48030081a10100020480ea0800101140b0880149c44c0001e080e29d0010dc8006080928d000538802408078fb00ee9080421923dc0028080cf37001f2c808a0800301b13cd8801e08008f9001c8c83080ec5fc010218671800600800d8b003f0882ca119e1c005802f79c002a080010f01f56080140808ce300c538805808000ad08000b395a859001e0825fbd000474803e08123df000530807e2435bc0040274dac002a07d1c00024086f30700007880123584c4011003410c0016072228001e080107b00a47c800608012b51e1ec0800c0803277001ba88020080025f0c51688070081104d0027488068085abcf00014880e20817eaf0000fc82a23297d0035208086a5003c8480020800a57053318807c08001cd0ad8b0800801a60000a020c6400044080005308002812ce7c9001c0800025080020b072001009c01d8c8001a,
  0x8169cf0001c881b80847b8030a080a1870007bc809e08031ff0005f88022022824002a0231f000449506380376080022300e994800608003dfa460d08008880ca0000623a47c005a08070c70048e0806a08000ad2bb32480320b54a8004608039a7005a9c801808002958612348098080329f03a44480043982d4005608024cb000cf8807c4890f0003631008c010e023da80038080197910d37880a6084379300012c800e08015bb003b308004021d3800200803383013498805e080e1830007d4803608001b7cb5740803605f52c002003ef8c022e08074390004b881f00800d8500301884940dddb000340801525025368801a717d6400540802a6500a8c48030080019994267c800407a55c00300897cfd00009c804e080010f08008150112390002829294003aa151d0000c0479880032080496d01e7c480120207b000400b22900050080c179000770802e,
  0x803b7100d1e88498088e31b00007880c8085ab390001188106081da4001208014cb1d986880202b72280094024540000801f15000160666fc002008000ef8375e4800c09bd2c0042032b180138641858004e08030d70027c4808e02dc000020080de7d004040800408001cd1b7608803e08003590b2ad480780803cbf02356480340800f070a66a4804208290d7000060801a080a39f0040948078026be4000a0800067045c4882180800139080033700cd79037e22461403060809ac30002f08042080322900290c800402b314007e48b238001408005290971c0801c13f3c8001203861c001845596400065fa348003e080ef45000a7c8006044060001e1c741c00520a44c0001821f7b000ba20b50c00264e3370002e03dfd40050080028700cfd4804004ebdc002a4b8e80003008000a3343620802a0804cf1017d5480a2,
  0x80759d008148803c0938709000030801e027fe4001a08053fb003f20800c082b6af000778806c107c50001e08000a75bf32480040acc4d300000c8030080073700b8a4806208007570c9ec8800a47cc640026080390101878881780928c800720800883ca3344801e0800727b1c5e880b06d71380120098768062416b2900018b372000034a4ecc800320803e330007e480180924d7500002c8004094eec100000c8014083e8750000d480d60f6e88003eb0ff0c001c319f8c001e0800aed10cf0880120c1584006c5901fc001e6c990000480397b0001e080043f08004cf004075010405c86400120a8fbbb00000880785df5d8003c080007f080010f0adc61007c0800223080024100de7900060800c255d8484805007a744002a4574c800280800e1d00520880180800089034ab8803c060b700056080010d080076100e36d00280800c9108fa8480c00842d9d00050480840805cd100084c814a,
  0x7bbc40048080032b0126cc803e0800e2718280080d20800df328eb44804c05c90400203eeb8c000a0801da50063908096081dcb70015e480140801a5118cde48058089d3c007ac7de580064080057710d25080ec6d028801cc08005bf003e40853c080e1290014688036046ae4007e08049e501baa0802a080e1350008848022088791d00004880181522080006080166f04c17c813221df6800323257bc003602fa88003a08007575d261c80a208006d3015120801208007cf18390c8042080395b051528802008030a90016a880a8451928007c4325d00002059ec400b2081156f0003d8808c0a6930003c4f3a98042abd560403da08075fb0196308022080775d0006b4801808003710105e480141d96b4002a9ec080000a08761f50000548014c8d85c004026289c00020800cb5641a408046080224f022614800c080c541000ad4801e350460000c,
  0x8c1680018720ec8004008161a10002b8800e08011e70512e4802a100007f92d2c88040082c6ed000198800614952c0008028dcc00061b7e50000a044fc40006130770000608026d50cb64c80020808a0b006dc0805a935b040078080739300038c80ee08002f51368c0815e05385400b4388fc4009603da90043808001f700b18081bc04c6d8001226287400340801345000d14804e0804e85005ee080127df6f400cc08034d3000edc8060306b64002608238e50000f880280375d80066215b74000c20e38c001a080411500a130802208001670101c4806e088be05000070800a08002090a230c802442530400a498845c001008050e30011f480c022a844006246470800c40e76000158b11730015608000f102c9fc80160802a89026328806206269c007687e0b8009808001b7ac1bd8802a08004e100872c801c,
  0x8030c7008844827233b600008a08403d90000f4811e0800fd33130508122080468d003ddc800c08059f5006f2c804008002e330a7c480083761b4002e08008a53b79488002080485500ed1c807805657c000a1ef5a0021e08011a1007e3481243010a400240b72dc001e080022d00b298800e054fbc0006080ab0700bd1080046d89d8003216541c00222c4780002408499db0000d88092107a34000a10950000080801b910010d0800c080017b071b8880365b2f1c00122b641801200801df90f764880d609e2fb900000c814469950402346f1e0c0348080121d00233481b608006d91f9b90808404b8b80026107ad4003c050564000c083d640006a7c080009008047710009a0802a0802f7d0038fc80040d2e640056080188f0aa908800402109000240800d87001f08801808003d7065ad88068b1f1a8005a370544004e,
  0x808a85005f98811a3be4e400c008a6a0f0000ac812008005cb02867c805847a2c400240850ec006c08006530dcaf480060802573001038801a0490cc007c395034000c080006132fb2c808c080417b00bedc8012080011900ec9880280807efb001d58800c08000a331e930821609527fb00000c8096049c680012080fb1b00411c80122465d0002008000c535dd70803a26433c003eaae220012409b478021008010c10295c8806206043c006408004b108005ab007b0d0020085d1d900007480240800ab505716480360807dcb00045880160801ee301dfac801a437128000cb8ca00016e46370c0046080198100706880c20800c7300613c81c00801ad5005d848180080247f00ff24801a064820000a7cc554009808003a1040ffc809c971cbc00043700bc001a08011fb0016e8800c083f671000230801c5b39f80020456758008e080e39f001bfc81400801a350272b4804c,
  0x60b40007e01ca7c0024080006503cbf4806804eed4001808ce1c00b87180d4009e0b3bf0002a0802c2f00133c800c825ebc00189fa33400180807d9f0052ac801608000b54282f88008be02b8008e08000c1080046304ce250036053940032620b1e4010e2f598801e45e25d0000c05f89800020801c4b000e2c801605c388001408ce5a3000020803003ae4000120f01cc009a34c8d80044080a141005ba080be9196d401040807e0500036481c008032a700641480aa0800c91003ae8800c07483000760800623020904803604480800a405e5d00124080100f00bfb880ae05d03c001808017330034d4800608c9af100003080620806440114082913d000d24825808004a30266cc802e08000b308002dd05ca49000602d1a4004e1a3bb0003e021854003c0856f2f00008c80a0080088300d494805a26d1080080,
  0x8008210222388036081ee5700013c8016080023b5a3b10800808125d10000e0806008001ebab742080120800397045154829409700c00f6075da8002e0cee440090080cb350001ec80203fb0240094080273700de3c800642f3a80008898358000a16b0cc005a08022bd034ce08006039a8c000c080004708000a7086de5000808305c30000ec80780812ec0082098398300001881580801ead0009b88292080017b098b5c8068080125f0319e4809a0800071ad86208188080a3a5004330808e06e4b4001e0800581102c18802007aae801c015232800bc4081c0003c06dd08008455f540001e080524b0118c4801e756c380028080075503af088060080a9430001c8804a029b64003a023eb00018bdbd00001a080150508d96481fc056a8401740800f0d28be64805a0811abb000528800e0c31dc006002cbdc008a47841800c4080585b022bc08180,
  0x72bc4001e08035bf033de080020803e8700778c8004226044003e080e1e500075880045bb4b00014c200080040242328006e090138300004480220800d4f046d28800c08f490000e97592c002803687c00ba11d93000321a98f4004c0801db306d07480a40801613002fcc804208024f700200880180a4f1800601637a8005e9ebe9c005642cd90010e165c7400ca13b84000560b789c001008302fb000204803c0591fc00600800e8f002ae4812e0623600244080016700ef58803e0802ea5001bf480ae082a2c5000b0080d60800509592cec806040ccec01b00801bf7002a6c8048833ea4010a01a9300006084a26f000044801c081b227000f0c804808029a100057c801e0801951000a808060080094d0486c0813a080329900046c806016abac03700815bbd00083480fecdccd0005e08033ad002934801e138fd80038,
  0x63bb001480801997001860800c080b2810001f88038081f7e9000268803613f3ac0012084afb10002a8800cbc5db0002a08092bf001f64806c0800a490031f480300dba24002a086ef0004e3101b4000408000bf013b54801eb3df90001808977cb0000c0803688b78c00c051d53c05c60802e7f00ffb881b05d51680004080229f00d560805c025198000408002f529ce2080301ecb40001a0806b41001bdc801810d26c011e08004cf00e5e080b40804d51001f98805408000e912c450800608010c102f76c8092080ac7f001120801c0803e4100055880320809cf100c8748076080337f026b38802c08004431fd500802242a6ec000e080198101736080760802225004434809008001af0229ec8006134fe800020815073001d6c80121068a00034dbfac8001e043ca403d40bbc37700000485bc2c3364002c0803037048c1c800a084a88100009080689596e00022,
  0xe158c001e32e1c80054080026900ad608004080eb81004548800e080153d042244800c1f1b24000a2acb70001a082449f000064801c08005d511976c801e08022a30f7c688038083fd1f000038808a0802ddf020eac829408965e300001c81980801cf90008848432080486d00bdc8800408000ad0719a0801816ff50003c0802a01015eb8804201dc34000e08001b1013d18807e0816ef10013dc80b4049dfc00042d186c000c0c42b4001a40e020000a08001eb0202ec804e080002b08002ef0e7691005a08137110009cc802aca13b80012083ab4007ed25e08001208003d7c67494802601c408001202d934002808007d3004134801a23ee5000180800b5709c440806a08000e3915084801a01ac9800ac08000fb0322208120080006b08000b30880e104380800065080038b029a9101da08005d11079dc804a08054f702d83880820800f4d02cc6480140363d400220800db70022f880b6081e20f000094804e,
  0x2e600002e358284001809db9c001208c66890000308008080276b001cc081440800251a9c268802209d86c010a388d6000d80858d21000050802208029030095dc8036742e00000c02e8d800500802ac50470188318080062f1c89b880a80800d8b0192588246ac8ddc001e080f2690007008076084f63d00003c806608000e98877d880660831b310002f48042090498002c080775d001460801e66544c003a080037330dc50804e02925c008608052b101d87880e208092cb0069b480666789d80024080035b02073080a406dc580042053f6c00b80836a6900006c8006081e90d000a38801e0800cb300185480320800241048098802e0817ca100009c803237ef08002808479800143de8b00028080c89500150080720982539000024826403c294015c0800fef004f4483720fafc800080800c11003ff8802402e8e000580fc57000e42562780032,
  0x80235101c830800e08021af00655c800601f7d8001c030ff000324ea1a401020800dbd018178801208734c500010c800c0800e87005b54806c08cc5400ba084571f0000e081a208052190011dc8282d4527800260800fbb0029848006075d40002208ac12100006c808a080560b0183a880868129bc000408119cb000444803e091b6800305f33d8000c0618a00058080043fab0cf0803e080100f12334c802a08006fb03ee60803001bf800012531b0c007208008f9007568805a09384cf00002c803c0803ed704b95c80301773d4004603f6600014b234c8003c250e4000480800a31319550805a0801a3f00301480f608020ef06dd5081c2080047f051dac8040cd28ac0218080118107831c80400801837089cf4801402da54006008c32c300005c808e080fb3f00016880c601ec0c00ce9937f0009c080bee5006068805e174f9c004a0803cf10085588114,
  0x800acf0b7f74800a08008f90024c0800e080011b080023900d1e5001e08035090079e8802e08003a9080051700abe5004229cef80054240660004208006d300272481e002b05c0044be7fcc005e08047cb000828806608004eb002eec808c0800a8106a27c84ba080033d00f480803c0800377886a8880b008006650b0158804608c888700003c802608016ed0bb63080040802849020a488032bd08fc00820d2720003208003d7059dc48012071228004808330e3000088800c08016690012d080ba2754ac004004ca940036080faab00057080500800841008230801808004cd047f00808885545000d808042550027c081ac09096801a23b83140026080a715000cb880b408009230086f0800a0801ec5020f4c804808dcdb300003c80360800d21002ca0805a0807a1b000c0c807e082eee50000f081bc080461300067880082121e8004c0815079001a1081da08143630002f4810e080003bb41d40803e05e5dc0006080101f0503988004,
  0x8004c70c4248801212e604004808189f500074480323390a0003c0911180078035bd8000408000c51f2ff080a8080008908000e3035a61018e02c4ac01f2c0e660006008c591b0000208010080000708000a7813301008ab8a70c003c0f3c84000c080074f08f3f4806e080187f016580800408009250186a880328764e4016c2590ec0006080020908002ab00b0d1004e03720c006201c430000aa39a940018080029501bc848012080007f05c568803208026c30056bc80060a19133000008800a06413400c0080055d70e9b480121e5c4000ea47163c0110080009514719c805e128370002a080023363089480480800d13006cb4801a7f13d8008e080036d00c24c81b20804ded0003c882e008001e702302880e6037424010c080018d01013480d408104f90001cc8016021780008a32e344000ea192f001d403d088001c0800067088ef080020c9e24000c,
  0x2a46800202005e800a00801db3013cc880560d6d8c00900462c400286daafc00020894f8007208028670006c48082034d1000740800be9003f38809c482e7000120829e13000554800a0801acf0070c8802408108430001b08026341e0c00d0044a0c00305aa68c00686ec09c0238080018d01be0481620806c2900150082ba0803029003eb48246098f00001841dad0002e10902c00240807f630060cc8002c69b38002e386d6c00420801d4100d5188062338f8c000a08539c300003080322a0ff4000a0922d8500004880080800d2100ae38802212dc74013209f240000c08003a169fc78801a08294bf000cdc80ae0b3a58000a0800cb5001a34801a080062b3349308066c9313c00ea09a02df000010849208009ad05d10c8028080315d005c64801e08327bf0003008006081125d004f7480080816e410004e4801025c3740006,
  0x8002a50c4cc0806604e38c00124a8df0007c03ad2802d008043a5013c08813e04c1ac01ce08086e90002a0803808000e39dd9b080660f133400065c6e78001e0800ffd03a9cc807008dd7403f60801ce1005bb080080801c8d023bc080280934c110000308026080092b0e531c80180805b79000644801040bec4000e0855aa70000688006080040f0d55fc8004080f1a500063c8092a816000016080035f080038f00a50d000208010f30c5bf0800a0800293010ecc80c2080127d10b9e8837c038040003c586c68001408016e527b960800c0801093030f588058080118d006798806c105300002008022b70a67c080540800f5b0083a8800608015d70015a4803a08018b90058688038093ef8001e0807507000d04807208016d30661288052164bbc014008050e3000a3c836a0802d65005490805401e5e8003e9a022c017e01dc7002ba13d51c000c080008904eae4802e0df9380048,
  0x804bdf000ffc801808234c10003cc800608002e3091e008024082dc1f000108801208059e9005acc80021ce250000608b74c7000014801208012c1007d208046080040900492c8074080ef1b000a0c807606e10000ce085808d00007c80520802e6f0056408002c723ac00060c4cf0002424eee800224b8db400722057400062080263f0010f4810c08001cf344c4c80384b0e2c006a0800b57078d2083180801e950009f08026658ccc009608005fb0c221880546502f0002e01b2c4006c086574f000084849e081d9e90005a0800e0800b112b1e2480420802a01038cc0800c08019930d00788012080aeb900238c805208000b55d5be0801403b618004c08012af0020a0800608024bb037ee4806008010690c6d2c803608039fb02c778801434cf4000425ae09c0004080003b04730480620809a910020908006080788500022c802e0801da70029588006066fe4003e74d9800094077718008c,
  0x8d880003a0800821003084804408000251e730c804c01b38400bc030284001c081b89f0000b4805a0800e2707e798800216025c0012080397901fd6080160550740024080099b0f234c80200801b650015048066080061706a4e0802e080016702598c8002352280005232d1a404200d371c030e08007d3346e80825608ac9ab00009c80060800655121ff8809e053fbc001206d0d8002a0810b250008ec8058080006121933c80143a47c400706b76e40038080d199001b5c80360804c7f006380800a0803c7100063c801a0ee948000c080258108aca08018056890002e083e37100003c8014080043f00797c8012d18868003c0800d0345e030806a55278c001408019510024d4804c080038f0883ec804a7607d80012080541900d394809c0bec9c0004080059923f5ec8020088525b00011c8004020934007208a303100001880481075c8089601cc940010,
  0x800e2700115c8004a70ed4003e080019101bee0807c08eae800380459e801560806c6700025c83fa9a5858010208ea67700002480a208002ab4bba908008085654b0001c080042bbeb8003077c388000808eb0bb0000688006abe1dc001e123f800046087d527000084807e5ea088012008009ef03cb58803608072110026c480de26bb30004a0835ea9000184817e08007b501590080bc0800409004d788036b6ad24002a08005ad043868804205d14c0012243da002fa4fc504000405b79402420802ce3004fa080d0100000d080001d38400100209d654000a601eb3400840653c400260800209110920800408031ed00fe588096536d24007e0800133aea1d080020801b73007ef480160838cfb0000c080440832b930001b8809a0800b2300162c802608001e70ab328801c080095500528080e40800e570313c8801e0805e570019d480060f405000ce6cd5a4002a,
  0x4afc480024080020922c7908046083ed401ee0800cfb0018f8801e31193c00341fd93400b60801a9306f09880c0082865100044880060a30179000014805a02ac38018408082250008d0801808000c708002f50194a1002008002830390e0813c08009f504a718818608026c302054481b80882211000154800c975e5400c00801efd06ed9480b80bf5140042db846002ee08d395d000024813e0801369042288800608005a700bdb4802003ddec004e08343c100056080420f598400060801381002030803c06fec8008eb4a434001a0803d97046c188040192c1800144d61e0003408000291bdf3880084b22780012022a9c004e08045bb00266880e808027190236b8814c080351701d4408010083105d00006080aaa69f5400f60801ad508c2a080120c979b900000482740889d1100003c80800819169001664801606b058000c08025e106d8f0809208132670002b4800a025248001a,
  0x840a7d0000ac8040080a243001494800e080232f017150800a02ee24000c01e9e40090080136d02daa4801e08006bb009a6880382897980028100b48004295accc0068a70c540112081e0c5000bd084aa2a4e24000c08b4be3000024847a080002908002830a05f1002c7f317800640800119054a50800607371c0020080c4bb008be4801c4f7cac008a080006d07eb88804aac9e4400820800e1d03198080140afec80006080294700083c802a080000b144f388036817cc4000a08005110ddb98801a0c2024002a08020ff005a10802e0803dbb0088d48308080ebb70002548036083110b000068804c0a3080002cbd4c48003603b7bc002a019e98004634fadc022208000ad080015b128b09035a080817f002664800608099170079088032081284d0009bc80043d5abc00020802cdb001e288034080496900600080023b476c00640800151233f7c8008080033d9d9c1c8006,
  0x8031db008a3480160c9af804220f1784017402aa9c02e6054a8000260c8e7c0012c372b0002208086410004a4800e231c10009a046ecc003e4906000060080017fcc9d408082082eb430001a4801e6324000086245c9c00dc080222100c2dc8006080cd3f0002d0800c082abd5000108800207ed64004008000e303d53c805408009f700261c8014080476f029474804c02160c000c082be1f0000b4805c33403400d808417fb00011c84020802047002d98836c08001af67c730800408036e30112c88038d2def800182f31c8011e080022300b70c801208005990531a8809c08000c5370b30807208004cd00e8a480180801a23201294801208000df092a18802c080035503c8008004089e37d0000188014080489b016f90805208007bb0057e48020081f6f90009f4800a082bcc1000228800608001670305f4800e04319000281628a0002668b6040016049cf8012e,
  0x80b983007dec804602b290004227bcdc000e080184900dc1080b81000011289980821e08030d7001a74808a0800a93003850806608000890800191221d7d01260818ad90001888234080067f028850816008028ed00bfd080087992e0008208036bb0007d4800808015c1010aa480283b49e40050373f84006c2a527c0016080052f0ab1f880300803f41005ce8802a08017b30365c480124a0a0000ce9e05f4003a0800823003ab0805a1d4dd400240acf2c009c08001df00e5bc803808002e713a54c80fa065ce80206862de40282274688023208001190bca3c81ec08006a308f43c800808031f7000b44801e080de9d0002c080780802e330040308030080016101e05080280b3a60005411ebd8009e080151f000cac80b408008f90256cc80160301f8000e08815110000348064a93f8c000e2430f8000c0800241035530801e080753d0002a4806a0801085017e8080360316bc0038,
  0x8004070105c0808008000435317408102081594d0004cc80f6054070008202771400140801a050516d4800408020110dbd2c8018b5cac4005a08035c3014538824c0801b37011ee0804a02525c002811237400f67071f003840813fdb000708808608058b5001b5c800a082acc7000798804a080060d31e904801609b0280044082fa41000260804808024d90284b0802808018f517430080020800191030004802a080274d009ea880540801229480400804008005bf06588082a806f9b000342818f8008a0801c2b0019ec803808053db001bac80600843a3b0000d48012571c6000642f03e8000808002c502cee880124558dc009a08e9b0006c0800869006a6880845d279000322149c4025008016d901e954805608021c10c5da08034216258003c08000d37944c080b008318890001608006021fbc01c00a46d9900000c803003cf3c0012068190003c5aacc8015e,
  0x800b8931c780804808da90001e45f6dc002805085c012e021c58006408175f30006c0827808229790000708046080007f506454847a021cf000ae0801d990007d4800808078ad019fc480121cf0c00072080ae8b0010ac80f40800d55007e84802a1b4fe0004a0d787c00220800d79331428804a26531c003008006a10239748016080e71f000e588008080da510002f880220800233036aa480fe0a1fe7700000880cc124340000c0bc758009a08000b305af54804808006cd00551480a208001a52b28a083440d24a800660819ecd00060480360800ac100502080460808cab0093cc802c0e1554000a8594e800744e29800028227f1002e405a44801aa0800139015734800a40dd00006e0389b40018bcc914002e08332d5000168804a41419c0004080011b080016f02049d003604545000440800641045a8880040800059080028717280100380800bc359b91080e8,
  0x8136bd0014f8807e1f88e4003402b92c006e080036dc8bf5880b22a669c001208005a727f1e0800e0800e1d0373cc80060800be9002978802a083aa170006a4801c081161700264c80240800097080013d1a75dd00785bc26c0042104730002608011f5000ddc802e0800c6d099d98801a0246bc002abf8e40001c0808f83001c98808c0aebf00078172f0000d20800655004844800c08011d702ef3480760800d810c4158802010c418003408521f50000308006080085d02cc7c802c0cdca61000004804008008e93d047c81dc19b31c0288080014b080080f01110503b8080005905dcfc8012080040f006570802a0a1012100000c80061337100014254608008e377b44002a04b468001a08002f913a09c8028080011901101c800271159000340808cb10005e8807e08259d90004ec802608031090034c0801608cf20f00003c810801ae74001a080006508000c10bda11003601df14002e08027e30028c88044,
  0x8065b9000b40800e082c2400780371b400240ae074008208032290084a881860800a3d002904815259cf7800fa361d1c001a08008a50768d08012023dec00d20812ef5000f388250a00728006e08015650020748018096dcc003c083447500049480160805fbd000708804e080009729f84480068dc7b0002c1b7d680010080b903000b88822a4bd21c00d833cd4c006008001f300ba7c80523551d0000607167c0042080018d017760806c07cfc8003818bb78019201b01c00160beae8004269345c007a05f0f000040800065038718801e5f09940092027448006c03e0b0003c4b87e8000c0800101080010d0a7301003a080044f010efc81040c04e4000630b81802b60b89bc048e080024b08002f90371f1000a2fc0340006b0d330000c0801a050019f8806c92b26000d208022750a26fc804a,
  0x80018564758080c008039af000c008042080ee0900017480321134b800a2080cae50003d480220c9e7000620807ced002d5c864206c6c80076080f0350004a480420498a8003608070790011f4802a080052901f9688056080605300143c8012080017500b8b8800c0800c6d0014f080940802659017d78804808246a90008e88020080098f02e2f880600801931002a3880220802e1f0049bc800608030790004c8803608148790005c480e408008f98589b4808408011a70ae93c80bc33368c009a080022308002e3021e41007e03035400027b88400010080cef5000a208038080009d06e59080642db5c801da4920fc00bab16b40023402c148037a9c6b8c00100b69c400920406a0001c082ed2f0001088014080011b15d0c08016080dc7b001194802c206834004c2dd32c000ea22428000a05b41c001a080262904c040801208082df003884801e08031c3000ce080dc088a880174,
  0xa5f5dc003608009f5005fb8810a0800abd0d35f480343aa4b4000232e388003a080015d08001af010a4d00b608000c5031558800a023bec013408003ad27727c8006127db000240bb748001c9841500012161034002c2f624c001c0802a13004674801478e8c4004e08025cf006b088004083228100057080c802b5e000f4bbefd8006008d40b900001880502aa2f8007e10cd2c0712080026b0126d8802a08550e50001448026d1d3280022080375d004af48032020050000403439800ae09f234003e07741000420804bad0016e4803c0811fa5000104801c073f2c001e0800445031c20800e54378400640814dcd00051c80380805fe3002f2c8034080041b00ad34801e024c48004808c69e50000188026302474002a08001af00d2588058062c2801200f8d78000c08002931835d08008080008b08000f10d70210060035ae00010,
  0x8001b10c9300800c08002cf09fdf8803208012c100187480a2080044904054081d208055b1013dc48060088eedd0000fc806e0800047080042505720100b808057470018f0827203cf04002405adac004008053470005f480ae882be8000608032ad0004bc801e08016e500bc40800608042c5041e748086081f0e70000b8806408000df080024b0cb9a101a40800013136f088030028ae8006201aaa400d60800df301ae9880680800ac10078988096080285d09e6bc80d608020270262e08008038090000a0800a7f4de6bc800e0800d03004220804208007c39df7748072a65818007611172c006213b4d8001e693584001207eb180072080060d00590c804e04c1a8001e080d8550002bc801e08004eb3b8fd0805e08008bd0021b48014080a31f0019cc804e0826b9d000f70802e10ad6c000203f7f000224db8fc0126080015d0800167024481057c080001f216e28805608213f100065c8088741dec00120803263057b888012,
  0x7b3f4c001c03bb2c000c0afc7400ba080010f0b17b080120803661001f74800608002f90258c080bc08015d7036b1881d808001cf008a7882340fbd30000c08000a7080023905bba9009808008bf013898802a028cdc00420802e85008930803c0806c91012cc8800a080045d9c15e4801e048a08000208048f7002894804809974c007c0548dc005a0820c77000a38802a08000ad08000d304ad6d00500800dcd00959c8406080204d001ba88002080741b002cfc8012081c94f000fa0807808b8789000050800a0801fbb09f2048008081171d0015c4805408021fb03fe54800a0803eb900c2708066080003b0709bc804208000492d7bc08026080b46b00074c800c0800fef0fee84801c10fd0400c201f760001e080514900038c800c05f89c004608003d12724c0803808116f5001630800c0800f2500248880f00a1bac10000088114095703d000010802408000a30234c88040080025701144880480c1548001208031f70008c4800e080398b018298804c,
  0x800da327ad64801e6bacc0002a04e4bc003008042b5000774803e02b25000b44897e8005e080244300f60c80783b5a04002c1ee39c000c07b23c002808017230e07cc800c01ca64001a081721b0002508010080005304773080d2080da1d002124806e0805a1f000a30803608027a7000fc480e809298b300003c80aa02c9c000829c57fc050001bf1c00341ecd440006080694301fff88014080017508005770180a10046084ad4003c18060c021e089d00f0000a0811202886c00380804e9500062c800a08005e7072a388084ae3c9000140802c23000d28802a096d9c00b4181a0c000a080056508007570037f9009e08005d5008d5c8006b257d000180802ac5005e40804c08009c70060d8805603a42c00300800c2500a4cc80120348c8000408008050c9870805a0ff60c00bc0800295b2a5b4826a57b89000d65f72dc0008029c7400c0,
  0x8001fd0c1624801c0833d4500011480024929380004080006108550080420800b930382d4803e080015d093200802a05f6e40078088cce30000bc803c0803ec50231c4805803b37c003208008f9028390814209026400d8bd9f0c035c0800593010b1c80580853e730002dc810e6e5a58002012b3a8000a16c704006e5e7338005e080a9eb007c5c81681a6f34010eb6d66000f05684400060080000708000254bf001001201c4f400681807e400420ab80b500000880420815ee900145480180674b4002a7d8480001c3b9f58002c0803b45035830801e0c81d41000004802408009ad28036480068ab020016c749dd8059c04801000f608002dd2bd7d48018088b13f00001c80224fe5d0004a254e54003a08005c983c95880301fd8c800b6025b5c00300800f5301cd14800a06b988001a08005cf0e1754805a080b76d001b408022,
  0x5a7764003801ae9c004208016130241c080720819f85000634827a08040670030d88140527fa8004603633c007e0800d0f2b77608296069f8c029e0c00a800b430ae30002c0802501000ae8806a0448a4003208008f514398080302edc600006080863f000a04800a08000e901f500801208020ff0042e4801eacc620003858cc7000240800fe905201880040800517014b20802c15b518000adb9dec00260943cef000028806c301490003403e148007203231c00960800089143928802c08001c945b380800a8331fc00141cb064000a68055000680803841006620831e0800edb00637486ba2977300030037af00022162dec000eb67df000182bbac0001c08003fd017fe880480806dcf006348800c031620001817d7b0001e85d82c003c1339bc003646dc10001ea2639c0008,
  0x80067903169880240804b6d041910800220de3c005208002e30620b880680800b11002b288040080491f0024d88002491f5c00ba419920000a08000a708000df01647d00140807271001bbc801c0801343047514803608002ef4d9d0080200814011003140805e5cc78400501fdd8c005a042eb00018080010d010d80806608384c5000494802202a390001808003350f7d40821c034f38001408003df005360866408042f10103f8800601ac1c0018851a6c000602523000fec4d8ac001808009e3001a4480120d0e8000040821c4f000828800606d7f4000856716c0042028c1800107f2a38001e021e1c00440367c40010080f47f000864800859425c004c080e035001cbc8032080069d152c98800604280c00420802bbd03d0b8800a04df1c000e0645080006080598900404c80160802ccf009f308038c64d200048cbb8d0008e,
  0x3128ac001e73ec4800020d5d9c0064dc7dcc008c547b34000a0f1bf0005408042850108788002092c115000014802a08048a10429b0805802c10000540a8c18005a20589c003030a1f4007808006d35f066482040a248d500000c8270080b17f00077480ce080009507165080066ee1a4024a08003e5037f50802c48b42800423ef6fc003608007db133cb8800a0dba14000608047050014288012b41c2c00b00800df33cc9c4802e080089baadc788014395e400004081941b000dc8801e080016f25b8c4801a080108500471880fc08e1d2100007080280800aa9338d00805c08042c5003e18803c080222100617080580800da32362e08030080293f05f64080140efe48003021fce800220f4fa4004e0803dbb0534a8806e34925c04d20803a870012d8800e0822bf700014c84b008001d308001e704712d00640813f2b001d648048450eac00020be4000034,
  0x8369c100012c804a7c956800580810187000138801a0801fa5001c3c801e1fe268000c08002b3299a50804e08687530002248048080159105f1f4803a08111df003c3080240808dcb0003a8802c0800a6f4948d0802a05da84002a0802851001bb881f608461ad00006c825448a09401060816987000498801e335c64002a55ed380024081c27f0000f0801861a10000f8080014b0396d0802e09966c03800800e7501526c8078a22a4400100807807004efc80500805957005974802208017f5173ac080140803119018928800a0939e4000808014d5000bec8114189d94000a2ff3b80014084853b0000b0803c6fde68041e06bebc000608009430637b0802c0800e87004ef88070100000d8744588014082fc7100083080a01ddcf0001208001330130bc80da0357280058080319901ee2880c008003d708005570048a900b6060eec03781b69bc001208016930057c880060800469035a04801c,
  0x30000037b63fcc024080297506b604806821b02c0024079ed400340802b6f0a19dc801e08000490800269048fa9005008000b50748d880b20813747001674805008017b309c83c80fa2d4890012c080010d080055d00ed79016e08001a5080049300caed00561035b000120800397005da480340800ae703ea6c80200810b2f0006dc826a0dca50014e0fb85c010a080cdd3001720804e3175ac00706f999c00080800529009c1c802808034a5004764801a277e1000b80810b9500012081682305b00002080035b264b0c800c080007f080008b020f15003a0800065080009d1c6381004a0fde7400281d4a2c0024080262702b41c80e4080013d00dfbc801a08012530b4e4880186acc18003c0800f5b131c9083b80800481049d40820a05748c007a08049e101064880605ce298001608002c501adb480441d61a4004e14de3800781a4e0800ea0ca9161000004801608010b10017888068142ec8000a60adac00fc,
  0x887080010080022304c9c8804408003730069b08106081755d0022748020080b0401f60820cc300019882ac080049318234080180800e8f0d6b308074032378005416f480004c158b38003801d8880028019f9800a8028458005c07582002d609a50eb000014811a0217400060080055100aa8080400804111034e00800808006ad022330804008487090001b0800607bda4003c893514000c0800cf1008a24806c080024133f324800e3957a000c624e1dc01208c06cc02ee73f7a800a004abc8007a0806f2f001d54803408038990005f48072475d5800ae81516c002408c4b4000c080a913000a8c800c0814017000204804e080388f000f78802a03bc4c0030080040f02c40c801209dbf0005a087a86700018c81be08000d30800101060641018a66c33c003e14b130007296c344003602a0200070421f80002a,
  0x37bdec003202b68800180333f80078503be800420c551c000a114540002008001eb008500800c60de68004c08009774b0ff0801808000a7022f20802c08035a1000838802e1462bc0036080007f022500802a07aae4003e061c90003a08002570f9a74804806e4fc002a0805c75000c7880f00800b9b004ff88114bffc70002c080357b0008f8803c080cb630002008030082334b0002e0803008015cd01bbc08226080a6b50086c4803e058f28007630000c00721af59800600802807000d98842e0825a2f0004248012062968001e080003d08002e705c0cd003610eec0000605b7a40006199418001c779fd0006208457af0000648022080cb87001f3880180870e650000a8804206581400142a3c8c00120801bef101018822203e83401720800277080032b0060c1004a0f631c00660801093005260800a0805213035c4c802408009072f20748086,
  0x803ebd0011c480e60800617036f2080ac85621800d25625fc005c080120d05b8dc808e0800f5905961080500eac50003a57d41c000608003130db750803808128a50028c08028082c6cf000210817608017f3048b6c82bcba60fc002008006a11d63fc804608002932565c08008080279b000ad0814a0beeac0016080561702ffd0802c0807217001dc88342de15dc00100802231003324801402e9cc005e080005315db3080b4080067f026a7880140800359020c0080be080f65b004b6c802428d01c003cc2d8ac002608035dd064b38800c04166000760815eb30002dc8012cebe90001208028f7088bcc8048395c4c000e0800097462c80807e1cfa8400780800599002e7c8030080443f001a3c802e0800b3f44f538806c08008cb219c00805a08005f30028ec800804c57c00220800ae700523880f60820ce30000b4802a0800b7b0025c8834404007001ea02fdfc044c0800fd90bdd9c8034,
  0x1c20a8033e08aeabd0000c480460802077030e40804803363000361f1b440006080224f09ac688066215fdc00aa0807c49003d8880a80800bdd068c1880ca08001370190bc800c0a8bac002c3e05f4000c0261ec0072a354d8015ad77774004a09550000961565d4030c8d7244004e080370300cce080160801337003204801a08003e5003ac082460d2ff4000abf8320000c035b98003808004450444088004488f10003c0c4548006008045bb046b18800c1812c00042086078100008480060800d1300d530801804e180000c080009744ef088002080061f00fddcc03a2a6930001885e3c000307066e0008a140c1c00f2080016f02031882640871c59000160802e080011902f274800808099310001dc80b40c9c98500000480a62e54800170080032b00fce08136523c74001a0817d19000e0080041987f80006,
  0x8007130116448102056b70003a15552c002a0802669004ff88132a26f24009208020ef001e20807c04d3b8000c0478b0002a08009710312fc801208030d103d608800c7b1bc0001208b42690000b4806c0803f79027edc800e080025f8cd7e8801c0807f15006f90801807f5c00078029670006816ef8003c6080e87900010c81b608059ff021898801007b078000e08255070000f4801204f858000a0807c070024cc8062080618b00449080280800cc7256800807a290cfc001c083aa4b0003e4801802def40006080103f03dd28800601e5c400d208016db03b778801808006df00d158801427da5001ae080568f00861c81ee08002590a27e88016154e6c001e0805527000330809c08002339ce02880a408359ed00007080060817c57000eec8016921078000c08017cb02aba080540800b654a0a188006080249b06d5b480561052c0000a080fd99001cd4815e0800d032a8d708094,
  0x55068004801a868006008016af00241880680800035080025104aff9000a031b6c00322f851004e609781c0084080f18d0002e4803a08037f7000468800c040fb0001e08003f5116ebc805a08001370800191107ac100f00800277010c208032080020927d364800401cca400320801a17003190802204fa7c005608005090e9ea0801c080018d02986880c008072d901a2c882fc0800529076bd0807e0381ac01c81073a400522e944000ce080047f00964480060805a4d000e0880400804577002e38802408003a9711ff08078a1826000060b87f40086181dc80088295518019e0814c23000aec801a08033250028288018168e48002212954c0014318994001604f380003608011c50073ec80780c624c00ba08003470719d0809e080b04100030480a208026ef000d70821c0d1c6802b2164d7400700ec274007a43024000ae080317f00416c80d8,
  0x8001a334423c812608051890168d080be0c009c01ac08008530c344c8084080c5a700167c80ca45fa8000382ec9d00108a3b80003a2080211300283480040800a4900159c80240800a135e271480440adb3c001e1a5a78001c080121f1767908012da52e4000c080496d02f724800e195c680088080742d0007f8803608010bb0036848006c6edf00018080250701a8e080300819955001b00801408001d300b82880c00806221025bc880b208002ab03a374804408002957bd05480309c46fc0340491fc400f001b9540098085ae41000184802e080018d1c1760802c047ff800701200a80032107b540046080094901a6b880f008000df08000e9438649014403a95000f23ed51400700801511026c9480a8080b4490022ec80da08f7cff000038808408021c70053c0805a02725400586bd0cc000e08013930211408024136fd80024081e5b3001070805e08000fb02a2f48126,
  0x81b9eb000d14804e050a00001808769c7000030801a20000078d8d44803408000ad0391a48092080006b08001e7306c5101ba02277c00020802e2d006d18805808065a1002c8880aa0800419003df482ac073f0c0036082c90006056a0d0002e048bac008c21b72c006c11353400100800bc388a66480720800ceb036b408050080093508d6a0802a3339ac0076080606b00f360802a080139305dcb4802a0808a2300d968802a08049d3007104801e98a6d8006c080021d951ab081920806db70019a4833c8b710c01be080a1fb003068801008002413ae6a88042055f140030080282104c4048132080015b0c76b0804408352df000088801c0800eef004470802c080091d001df8800611074c00a8d0c01c00280800d6901515c800e081d1970001f0801c080010708001bb013a890032324fc400227440300042080694701ea8c805a06b8c80008427238011a1ff784002a0598c00042,
  0x80427d0005948036184fb0003c1096f8001e080152900a6d4802a0804a8003e02095c003a08034c90007f880aa20a5e400300851ff100002c800a08005514ed29080540804eb500ee6880620801d5d009ca480581d0ea4016a02d820001608004b100743480800800049080006104d13500122830f00196380cf400f606aba8000c08000fb080031d026ee10170080047f0800623005781002a416d94016e1d3fb0019e36b6d4001208016931dad30801c080d6310001f8803e04126c00dc0811291004074800e080022302565880881251d800320800e8723729c81b601eea800f00abe3800040562e00012612b64000c081b15b000aec800609ce5950000188024182cd0004e080121d00fa74824e3734c800c408039010035d0800208007ed06be5480522f6e98000c112f50001208cd49b00002480080801f0d00b20c807009dbbd300000c809c0274ec0054,
  0x27308002a080685d000b14801c0801ead00f56480542766fc006206b470003a08002dd00585c8002cd9f180076527e5c000e135e90003c30f148002452bf7000340838669000048800c080ed07003630802406e2f800200823887000088807e079814001e080553d013af0801607c34400200800a3100286c80d23f280000e808043af00381084e20803b2d003d948184080006715c114800207f7e0001e1cb7dc0012080044501f700804608087a1007554806c080005306741c800c227034001208004932300a0801202352c0014084dc4002a0800af100d3408082080031d02709c800205111800340862b61000150802c0809e1700107880700e6d48011608013f901671481d8089873b0000b480721756c80164081d74100041080ea080f44b0009f4801e03cb800010471120006e05bd9c013e080163d00888881fe17a3340088,
  0x80065543cc74800e5d23d8003c080021d098ba0805a08004fd002d7c80840818905001484803a08ce57b00003080420805beb001854802c08074b1007dcc80340e4b94021808b549f00001481300803aa5010ac4805a0860cbf000048821c71c5b0001a0893d9f000104801608deb63000030802608001bb040f24804801fd0c0024024fdc009a02710800606479e8000e050a2c0024080280d001fe4809c116a64021c080042701c2f4804c45a1dc00da08005a70284a8805e080299b00782480929096280010777228000808002a1007ee8802408024cd011b0080900800d79001ca0808873cb900296080ba0d004984808e6838f8002408003b908003c70093c1003c08000c10184c880141099a00060080cd1f001960800407db98007808001191d4948802a0802653021c3c82b4080cab5005e7c80fc08010fd0190cc80d008193790000cc810a088e685000080807c026058002a08001b7589c448056,
  0x170f100006080003d1b5d3c803c2b8c840020af0ef4004608003fd0051008042121b54005c71fffc00ac41efd401160801105009c4083283116700048188ee00014080751f002e1880120840cb700007480160800a630b7138801e02baac002008053f50002b48006080069d002c2080520800bb701881c802a0800acf3df0f880920803bb9000c8c843237de60001c0800277022e48808a08004630130d4800c080011b24066c8020062f2c005208007eb1dc26880740800ffb0bea5080180800251006c8080580244b000aa0800aab0025dc8024081fadd0012ec8028080014b25917c807e5a3d98006e034b4403f6080360004805b09000a0080078b2a7fb0801e08041e7003d2c800c080536300ba6c8006080605f000990804808000b35f29e0806c0800871d3d928805608001e71a815c81120802b310284e882f0aa42680016080048b0151a4802a080399b057a6880363557c4003c,
  0x8017c90475988002121b1400ca4c7eb00084096fc370000188096080026902c88c82762cb1d00018083e45f0000c084a601d4bc01a801e234005c1e6934005a08014a10057e8801c0849ab700030080140800481007228803a080314504d364801807428c00140843777000164803c08005bf00b4a4801c080159b00588c800802ad3c0064507c24002608008e90c242880281deba80020144c68002808063e9000528801e036dbc002617f81000060a0bec001806b08c002445c41c020208036cd00d398804a08001cf4bc5d4808408439b70004cc80f062605c00c4084ae8d0001a4804a0801ead000790804c0800841014028807805002800808d4288002a081e41b0001f480840800e2f71b8c481e00803ff100953c8232759f780026a794ec00421db888003408132d90000f080300800e59002a90805407207800063067140006,
  0x2148000540800fef001b4880180801f4b0824b8803608006d300815480f208002ef00693880460485f400060567c0006207d74c0022b88f48001e06b3c4002a8f71c80042080004908000c710f2fd002c6ebffc004608012af074c4080145467b8006c080019100d3c080c008001afb483c080be07005c00a408005cb017cbc800402c91c001a0801609002d40801601f374003c08001e708005a70098950062080041bbff58880100800d81051df88038080552b01f018802808005ab002aa8802c256be0003a0800665030fcc803e024c10015a86c2d4003e0800647095180835a080036d01e8848174080969d0062a4805a08067e50040f0812408000890fe568806c08059bd012e108050133bb000de01bbec00240d118c001c0800265056d5480a20803f650031b0800e037774000404f50c0038080364f03d59480247d053c001c08022a30113348038080165502572c8022,
  0x80029505b6bc8012080028301252880240e2620005410001d3027f78801e081e209001a4c80540802a89093e6480b017d35c0034080007114aec48026082208100098082c80202b0000e0802c9300149c8018085b0cf00002c80529c5400004e132da4000208007f70053208102080215f0021c48018080bd8b001114808e5047b00006080812f005c1c801270dd60005ab32794004a1ec298004e080c06d001004800c081056700455c806a1fe810001808018670882608422082a80b0002bc80220800301007308806c080580f02a780802408006a303d548801e20aeac003c0a06d400240801a6b003e4c80500917b59000044801821ad9c004608010250035a08002096c28300001480160801a231a6310800c0801807209688809e0960ff700001c801e0800503080074b003be1006a0801549001d6480180800a570dac7c808a18382800980812f5b000788807e19718c00cc44a92c01021500400460,
  0x23d78001208027e303039c801408039bf001e34809414643c00123bc280003e0ba55400183a52bc000a0805fc5004bc0806e080332f0094e4801208001c908002cf02f5c1001210e244000a0665580080041ab8012408003290c33c08360081fff30001808006080049d015c0c800e0754e8000408441610000908038081997b0002e0802e0800905c4d22c80261477e8002a08001a5008e9480b408003fd3ae90480f40837c45000684810e080019102ecc88150083ade700034881c4080247f0cdbd080a60800a2102a1ec805c08002f518ed2c806408046810004748002080050900f88080a00fe0400038476c9001560801979001a2c81ea1527f0000e3aba0c004e026e48000a98fb8c003208019db0009e080060805897000f74811202c4f0002a20933400320800f590023f880242138b0004608003010d16dc8030098efdb00000c83d409d14400ae0837d95000100803a,
  0x3d4cc00161930980008080004903a79880182e31f8001e080b9510006d480242685c40054150a9400600834a2300010c8106080028120b5c082ac16d08800080805029018bf880063ed52c00040801ea1007d1c801e0800f9502fd4880840807e2900060080b00800595231860837c11a8e800420800685073b6c80020800a1f0177a0809010000290da80080c40801237025a588026080187f003b5c804807c4fc008208aacb3000078800c087d50300018080326f1dbc00160801fa50ed630802c08001b700b3088016092bbc00120801d9f0251b880a4080006508000b536da01005a6183bc0006a9dcc0002a765214005208003717f53188020736898001e0801a2d0039748018080326f0017a480040817905000324805001e92c001608023090091f882181d6e8800b8080008b0bab288104032ae0027408003132f02c882e408108f50002f0803a08009a30a88f4803e89a3800034,
  0x801511014ac88076080cbdd00057c803608016cf09fff08254080328d0218a880460d119c00600a0464004208140350017e88014080009d03395080c61c705c010e080189b000ba8805a08006bb1661cc801802615c00300802cb700f60480d00800b6506dc5c800c0800fef15a7ac803e080030106c23080a208003df0c643480b808008530bdd14802468ca0c00060800083bc8f6880480d43e8001e5b06d400a84a4ffc00140801a890795a48054080572300043c806402d81c005a0e99a001f80800af30200108264080064d0bca48815c08052a5005a90814408000c508001c9015d0900020802e25002e34804c03d89c0068087221700005c807e8b54c000a20822e79000a2480120877e9700011881ae0800b23214a9480662d0f90003e02389c0042080021d025490800c082784d00018880840800175165dd0801808002ab23a0e08046080139304e63c82000800ae703a19c8112b7aa10000ecb59ac0078,
  0x5d4588003a0704ac0006042738003c080002917cb5081140802f6f0014e88008080013d03e428805208017c9001cec8018048a1400061c015800060806ca9000294801420dd840028310efc000e40af98000a080f50b0024fc802408227dd0000b480629361b8001008029a1000d088008080421f0166888028090c4ed000048801206642c0018306e4c002c0804a57005e6480dc080044326f58c811407b72c027008026c3012e34808c08007cd07acb4822c9f555c00bc3085840024080085d06751c8004ddfc4c0366029688002a080074b00651c801a01a86000183dff100012045c640012080032908e558801c080fc730017d080540805243003258801a0c5843500000480180fe504000608022750054688018084aa9d0002d8810001ed3800180801d7109055880b62c3fa4008a119e5801fc080003d0a1b8080c6088026300014481a6,
  0x8003c700884080121374c4001815c58c0006562960000602a9340006080491f001748800a0ff74400441ae2f4003c08341c00ac0a959c001e080d1030023a0812e13aaa402be2c95880024055780001e0800d0f082e4c803a08001a50442b0806e06978400be0800823005298803c0f150001ec052c3801d03e86280060606d78014208001c908002ab05e89d003018ee44003208002f900fc8080282cb9b0002a322524001e081c1ef000c6080200fb1e00004081dd77000e58801a08006fd01423c80360863a1b0001588010a80ca8002c2fd04000540800a9f002ca8801602582400c2081d9650000e8811a07efa403280589a402a23e7e6000a201ab24004e08000e508001cf01864100840800dff004418800a0800d1302b3ec80360ab9180006133fec004a0804043026e1880160805a9502448c80c2,
  0x1bb700002a06fce4001402e0c4000a080894d000330804e539d3c005408062ad00063c80aac6407800e4080029507a77081861de01c0106086c7810001f885d808001c101f5b880360377b4003a27f3d8000c0816ff90006308026080bb2700068c800c24eabc002208004eb05e398804808000bf0800199014e39002a08001150800371025fed00600800f9500147c804208ce800012080305b00b97c80021cb058009a0a6cbc004a0800b896d0af0806404b558004e4ed98c0008db6814007e0580a00012080156b0026748010086ec3300014480140a827400c013c3240004084abf700006c802464c4f4000806b4bc007c0809c2300861c806e229d000028080a9bb0011108168045de0017408063410060d88312080128f0496ec80540829bdb0001ec801208021b30ab858809c1404300092080036d0473b480360800bc3073940806008000170b63808060,
  0x93e98007e081a7ad0001e48042080028d02b138801607ae14008c080032b005edc806aa44a5000c0080fabb0020d0836e080a5e30018f4809c08011fb03349c806008000c5080022d0240050306758210012c08001cf0af2e8802e08008230102fc802a0804e0b0130f8806c0803a2b003390802a01aa84008c0808245000be4801208000250af960803a12afa4000e02231000521b3b1c002c02d82400280801f0f02a2048002adea80001c08003e503bce8802a36bf640054cade44000608003d131e0c080c6084e41500006c808628f55800d2959d44031605653800fc0800e6b0022e08054d50018003808009490852888154087db7500006082a25408cc000c1542940016080067f0049f880081e22880036279964002204015800020808fd5000dfc800a0800335004ec0806e94d3ec006408106730001a4805a08008dd002f5880322e1e7c0082,
  0x86a9d50001c8800808038570367b8801e025c24005266784800740800c5b006460815a082629f0002f481c26d5f4804340800209809e4080822c7144000e080e93b001e20800608151ed0002e480160800053080010f09a699003e08003770d562c8058080833f000984802632c8f00174080b3e3002de88034a67e20006c08001390a22e88008080011b019ac8802808000170800161cd2a09002cb51450002207863c0002085eff70000c880480293f8002a2769bc003a080386f029cd08024084248d0000d8805608008cb5c9b4c80600800af10111ac80540805ad3000a7c830a0800337013f8081200807b9b000b4082ca0806b9f00a1ac82940a6614008a585f30008008003e5375cd080761db9bc001808d90ed00002480260800923006748802808008db0019c88014080067f091910800c080005908002870308c9001e080035500569c801e0805a2900d300803004c3600018080b165000970800448d038002c0800335080094f0052110024,
  0x8015cd003c8480500769cc00be0815691000b58805008004694b14a880a608025b1008c6480b412465c008602d33800ea8d260c03a20b9f30005208004e11912d4802a080105137a4a8807e080103f009ef48002036f380004080300d008a3080180803c430019e0804808000830800125046231000e080050902c23c802e080241901f7e880180806467000498801220fd6c002a0801ad5043f508008080009704766080780612d002800bf43000421cc59c0056425ec0009c0803821008048808a0831fbd0000c4802e0800fb50a4b08805a072a2c00421741200054251e680006b7f08400c8020cec014e0424800114625188003e08093b300e4c481000800d8102bd6480a208001c1270df8812296c044004827a8c4020808c64b5000054803808088030001dc807c08001994d6ed480b00427f4000a465fa80002023fb4005e081342d0001f88030,
  0xabe8c8002a08cb44006208027af006350806c080085100c0f880ca29def400c83543d4043e080fd7b002b8880521e918c003c0800737103c2c81403f74ec0046080014b51da108048080fc4100408080323a612c001c0800eb9024dec8014080045505f4ec80041c80b4002404d9f4003602550000780801e8f002eb080080800577cd06008100080025f0504008054044bc8016e0800e873c1854801478c7f40004067d34002608000bf028000802208004ff00339c802c081d84b00073c822c37cca4005608015911f4320850e11802c00801376d4008a5e3f3000c00800a2100d31080125d398c00464fec00000208001010126dc801c080074501b4a4800c44b01400a20913c57000018800804a4c8002e43a94c0086065a10001643c17c0024bf57ac002c04c3340010080031301494c802c0894ebb0000448064,
  0x5b32040058080002b9c141c80d4080136901d254813e081f901000d60823e08043af02337c801e080010708005110198d900020465a4003a0801d95007d70809808001cf009b8080be3a1f64002408024411014cc807a086b62900003880d2772354000a5c34300020081fc030000708028c21d800008080007108001191c4871000c3f80c800060b25ac005839d164006608000c1c488d081741ab3f8011a463a4c02d6080013d080044901114900c23d099c00427dd7000018276130000408007bb0382f8804a08000a302041c806ac451e001fa08002810e26dc8024c2455c004608019790016f880260c3c2410000048018081b2db0000bc80460800c83001cb0807e0219540038081ed310008cc802408157c300060480b201eb58002a0800abd03b22c802a04df700038082652b0001a0800408001b103700880920463b40018587aec0288080029503b86c801208006cd1ae3d08004,
  0x9658c00ae0ffdd8037e04583c00540805a4d00028480520800c5b0066f0801208012d1001614802608008290ad660801608000df0800137010b25005a0800a7501d7c08066080017503471c80e406744c004209bfe800740db8c0003c080867500798882c49d70c0001c025008001808096c1010b18803c0800191280920810a08cfe75000014803a080a5d9009138803c0800137239be0802a080049db577b480180763ec00266f3f7000100801b7f0459f08006080bff30026f480781d6844005a08418730000c0818208249d30000dc8054081938b000d6c805e08006470fb238806808021f50010a8801608005d10106d480b408057d3005b4480c8063fac0040080008b08000d30fcc0d010408018b9002cd48022037ab801c4081699700157080a00800ed165127080e60804a4100181c802e082f3a1000258808c0e92f001ae0350ac0002328090000c0802c690005a88036150fec00b80833aed0001d48044,
  0x1081a4000e08005f3003ee0802e080033b00b21480480e066401c40814c750022cc812a08055f301d9e8802a07f59c003808002e300773c80ba08017b9288b20807602415c0080096a245000014801e0810ad7000a78802a03571c001608457eb0000a880ba15714c010201e90000c8080017f06055083a80af66000580800a9f09e6d080420809b9300018c80ae08012df028cb082d80803fd30006e0803408015d700b71880120c8b2c000208001cfb24270802a08000591c042480460800755002070802408008051350d88002088b18300012480e804fbcc00180efe740084080016184662480f008020b90311dc80260804ce7003a10802a080e94001808048f701760c804c080503f02f4cc809e0879dbd00005880cc02bd0000be1c09a40006059e6802b80aa8f800120a6a1c003c08007cd008d6c81dc08001fda8ff2c802a093ee00022027c9c000e0800fa72f5f008066,
  0x800e7500163080180807a9f0002e080a0045a2000085033f00060706fd001e6080399501e3bc8004095107500000c801e08390bf000240800644970c015001d7cc00500ec48c001e12dbf8006c244a20005a080060700eb4c80a208271210000c880be9f54840030037fd400020d27a801540ac260049a0c289c000a08018df002ce8800c131280000e0801d530590d4801009a68c004a08005d100a0308012080368f0132448088080013d00c99c803601ebd0000c08001d3015138802408002810748b080d208000e900fbf481f4052274007008206510009cc801a08c7b00024083a97f0006e880be080157d00336c8062080202900374880a60800ffd004e248048080092b00300c80500800175026da4804008018130535a4802408408a100003c80181abefc012808003b30114f4806c0273f400520eb578024808a74bf00009881c80804be50014c88076,
  0x810cd3000a5c8020080006503c424803008071690006bc80184eae7c0012080ea7d0001408066080a349000df4801008003fd110c1c8002080005908000b3069f5100181163600024080011503b128801c08006a300fde0801a09625400360800ab55f2100807e080496d00032c80d80801c8b001b1c801605a5b80384080049d0043208002080038b00ecec803037ff9c00100b29a4008408016bd02277c800808002cf00c95c8046080279500088880840800611007350801208005990163a480c8351ba40072080a59d0036b8804e0801f910370dc80309b0c5400240adedc00220803ec5003510846e3fbe740114080ab4002a08002590ac008803212c62c005a0802c81002da0803c01ad880004033c60003c08029e301a1d8800810fcb8004204f3fc00720804561021b90806c253e880012082c6dd00012480420408b000e40fa5b800461a4a5c01b057e91c0056,
  0x1ee934000c0800d2b00fd8c803c080621d007ee480c0080043f0170dc8024080626500254480328a491800280c8a78003206bc7401381d4484000c081e9d700039480222c89c8005408003fd08055080067bcb94002408007c300f354803808004bd08007eb0033050036061f000082080078b0048b48054080267b000c0c80780800355cb147480c203faa0041808003290809d08482080147100385c800a0903711000048800e08026ad00dcf48016080011900ef10800c210ca8000208022f7008dd4803c0807ce500022c801e08001256b5b80802e08004490382d4801e0804627001ab88050038ab8001c08463c90003f0803e085ac55000064806604280800160802ac5000d4480180805e07003eac803e03df90009a02afb40092b8cc48001c174d200104029b4800404094e80074083ca9d0001708208a14ea00174080d2bf000348827608021fb01b2c480660273c00006,
  0x29ddc400660803c6b033928800c19c930003408f0b800080614080030080625f000a28804008050a100b4488014081c8830001708378080017f01bc2082b8080a6f1009370807c56f028005c1d26400058b86b3000920802acd00056c8178085b64f0000fc80d281ef58003c0817e25000120802408001250417a880121255a40018052b9c00d4322c3c0010080534503294c801e080019906f54080504ff6a0006408a7af500007880a40807195000a70802202b04400020800d690020a8805ab9cd640028a440fc003e0800377004ce8804e06caac028c01d15400e6086eb800480551a8001e3db3d4000610a090000a1e7ddc004e082c5eb0000c080ce58036c002804eb34005008027a7000d04838208843bf000030800c08002a5302b9880ce18f61402c40801e1700685480240803dcf0561348030080b8a50001fc801c,
  0x8000612b1f00808808045d9002a30803c0852975000348826c0800167090ce0804603069c030284be300372268eac003408000c7080059501b6b5001808072d90005f48072081c14d0001b080380c2a400028662550002a092cba500003c800e09ea8000240800a3918012880223f0c9c00322185f0006c9c429800520803b7101aa24802c76ec3400060f9a30002e0800577119e8c80d441542c008215a968005008017ff00300880a808003b3006dd8809438d3f0058e13dc4c00a80320f40068656aa4000c13fe2c0006080018d01789080180804e53002200803005e5e0002811b470002a08246f70000e4800e08cc20002a30019c003056595401060800139030de08078080c997001b3080a808003970380a0803c07edf800b00853a1900008880187b9838002a0800223065c0c806c32596c003408036ad0027248008,
  0x8007cf33edfc801e080052f006b588012080018db9433c800e186ec8002808003d1055a5880060800bb70030cc80481d4264001201c12800180800503051bb8806e0800a3104418c80940ce4b4000c080082104731c8002039de800064d70ec00b81aabc400440c5b24007e2a8cd800ac08000591f9500806e0800dfd132194809a080005344cfd0804408174a90000e8807e03c01c03946a54bc003c0800d3d003504803c08100030010ec809c08001990568748048080035f873b7c804201d508001403d420004808003fb39d37080e82e578000b4080a1050017288026080074f00f1f480a00801ecb0017ac802a08022390843488002098d10b00001c805e29c9b8007e08028ed00e58c803008004c1004d3480020b755450000088094080002b091a10803e0333ac0036273908008e1fed5c002608019fd0588a080907a5180008e04584c000808003f52a716c802a,
  0x8dab39000014828008030910014dc8030080b7ef00455480a208171df0002d0804a05d5ec006008001a513892c802203622800140805a2f001b70801008009a9062070805408002ddc88b18800e156a3400180eb844005a060a8800660821265000df48088062e440044080662900127c81720800305080058f006a2100ec02b678004c080671f0002d0801e080456100639c8054aa6e5c045e08120a90003d081a408154b700102881960805815005cc48006084e937000030803808011d70132e08012090996100004480040800af16d0374804e0803d9d0059888008081e1990008c880040800a8b018540802a08059bd003564802408002ab0247d4807208003370402c080140208180018a921d800ea89ee1c01ea08001bb071f40802008015370a6e808010081a69f0005a0800ec0e1a400c4baf3240048080910300ba248080080164f00161c816808010fd1ac9e483f0111adc00f664eb30000608061c7003fd48028,
  0x79dad000229237e4002c1c09dc006608000a7501598802e248934007205833800120836e3f00015c83b609dcb8d000008800c37678000542ede2800b808000476c44e880b0724d08013608004a9006564803c08010e7000f8480065ded480006080002908006fb0662c50036146520001408012b323a51880ae0800a6700bc6c801e096fe001600800095058f20812e08407e700046c802a080b4e500305080640800841001e4880620365fc00100abd5c007a3d78900072080842500b6d4850a0d0c8800e4080206300241080a008068b10009f08042080349d005364800c088dc4001e0800fb300bfb88012bc766c001e08083350008288006056b1400060800209813a80802cce2bb8009a28ae1402000812eb100010480d6080055d5092088032846ba4002208098f9000ba0805c08044f9001658806c08b3d5f00007080f004f4f00124aff1b800aa,
  0x802335000a64805a080062f02f968803c377210004e1c31ec08800802c170078cc800e0808687014288808e080147101c9448002080015d347698803c1b84400046080ed8b0037d480140d55a400161e6960007e056acc001e08000df0ac878800c0801253021330802a1825740008090b0c0060080201100257c801e0801a210cf970801e33d774000c0803cf7001a2c80160800137020cd08014038e88006013103800100d2828003808000e969093880160801543000edc8044080025769184c800a083a90000e080030100d72480b8085823500006c80200846a8f0003ac81fe061e6802760805617000794835a08029f3000fb881da078cc40028082c7d90007a4801e08003559e2f388084080f6790054c0803208035e7000e8c80060823ac50005508016082affb000054803e05f5a80028080016f0dfd88800608003014b1d4c8072141fa80012077784005c080059f017d4c801e,
  0x6dc20000c08032cb03c2888056024e1400304ed3ac00283b3e5c00021c9af8005e0e0bd4001a01d0d800f408030fb070b308024081e2650003488044080a729008240801008177950002a0801808001670126f0800627003c001810d28c009208e9d00018085f0f90000e080d608522890000e481a6080050b2006c880ee6e86a4004201fa8800c21ac47401de5b07e80234021c60014a080044f00b81480363c59a00098517cf00022086806b00017480b0169cfc00120800bf502763880061a04ac0040084638d0002f480380803bd7003b2c8036080319f026180800c126088007804eb380028610788005008044830005c880a2b6d55c0084129484003c080096b014f5c805e2452f800027b3cac001e17856800280c442800c6080028d047a3c80360fdf80003e080033d006fd48024,
  0x1c460018674bec4000c0800287252904803a08002810f6528802a08c2a5900009c81f8081e16700054c80b0035eb400b20804135003a80802a286b8400084b10640058058b2400980803c1105df64808e05e02000429ec49c000e08000a3029a80800608195850012ac800a0212a00008080242901823081c608048790013d4840eda1d08003c9fe7f000507e1030001c0801c7302ab2880720818b1d0001748002080023908004bd008871001817fcc0007204df5c0256414e7001ec082800d0000a880060800347073eb480420800089080010d039f1900180802029017e38800208004cf0033f4800c26e034000c6cc4b4001e08003e508005110050090064bc8f20001410c3d800600eb7a800340c0b10001a080276b0437e48024167d7c006ac0abc000f22bbe5403520800611005c88805603ce5c0354085b52f00008c80c0bf91d40082,
]

theorem S0 : RSFrame.seg 52999680000000 52999680997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510414104414414555544504515051511510555514554555555505455555550555554515514501500554514454410514515455514144055455415515514154455455554510545555410515115455515555555450555154555515151451554555154514415415444554555555015515545551554514515454555555415455455555555555555555551555555555451551555554555554515511555555555555554515455555550555555555555515551555555555555551555555555551555555555555555555555555555555515555555555555555555555555555555555555555555555555555555551555555555555551555555555551555555555555555555555555555555555555555515555555555555555555555555554554555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999679991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52999680000000 52999681000000 52999680997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510414104414414555544504515051511510555514554555555505455555550555554515514501500554514454410514515455514144055455415515514154455455554510545555410515115455515555555450555154555515151451554555154514415415444554555555015515545551554514515454555555415455455555555555555555551555555555451551555554555554515511555555555555554515455555550555555555555515551555555555555551555555555551555555555555555555555555555555515555555555555555555555555555555555555555555555555555555551555555555555551555555555551555555555555555555555555555555555555555515555555555555555555555555554554555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999680 * 1000000 ≤ n → n < 52999681 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999680000000 52999679991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999680 <= b) (hhi : b < 52999681) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999680 52999681 RSData.cov b hb hlo hhi
