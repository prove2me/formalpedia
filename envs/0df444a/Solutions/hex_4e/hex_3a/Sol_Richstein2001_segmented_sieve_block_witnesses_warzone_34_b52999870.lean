-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999870
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:26.40149+00:00
-- url     : https://prove2.me/submissions/1ecd8404-836f-4623-b35c-f77ba8223b3e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999870. Every even n in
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
  0x84b5400600800eb708cf9c801e08004811af0f084009a2570002a0e6604022eb0be0000680e70500016080e81900035480260800ad900ef18800a01c68c00029a082000123e72ec00465b90b0002a22d94c003c220e54003008001b708003d70093250038080081500370c80b409fb44007e0802f0b00e0f0801008033350784b080804f1470007e0801ead066cac80128fa9b000f009b4d007ae080149905997c803808012af0022b481c00592bc0024080214904e60c8006073d100008080037127eba0802e3a7fc40006083b9bd0003a8803208058bd0006dc802e05c7d8001e083b89700021c8062080085900d7a88040084f9d30000d880a205b77c000e12f1b8002a08000fb011044800c089867b00004c801c080178d01c5fc80fe080087100215880061b7934006c41317c0022816150003802a7a000600800e870021a09614,
  0x8000c7080017b10cb250066083d28300019880320499dc001008001cf02703c801e080028d02ed288006b44bcc000e08018eb002050800a08083e900480c80fc7bc3fc0020080040900998c8012aad020003001e04000540800a850019d8804ed00ffc00d008124450023ac80f2182a680124080007125ca7083da9ffd9c0040080007f01c71c803004374c00180800c91003d4480500988040094080224f0028ec806cc5097c014a080170900e9e8803c08009a909bdc08020ac9a80008a0800119080074f00e36d005e08008bd2a0510802c0804f2500b63880ba0bdf1c000a0893d0002c03b8e8001e058e04001e080015b07de00800c0804fd9017cc8808a07b794002a36d580000430205800080800f6b002108800c1ed49000640802d61016068801e08007e154c21c80868614c0000a08035c300240c8024080514700039c80b408004a90ef154802c08b841d00001c803c,
  0xbe24800320801115054be48040080341b004b2480a406d1cc00c6080161931c900801c05e3c80024081de6d000480806c08001b791e5b88060080006d08001010290e9030208003d14508b480340805d65024f5480ea9158880044021820001604c43400320803b59002b10806a0800a3dcc22d4802c01a70400121358c0003036d12000040801723019a58819e08048790026f4807a0a511800820800241080035902a95500d4080263500140c819c08008531849ec80180800239d0995c801869cffc0038b0cc6c0024084c7b300011c805a08034e100cd588094057570003808010f154eea0800a09ac5c00380801e3d02cf5c80ea080134f001718805a0802903000b74819208005cb08006fd00311100cc4cf08804061de4dc001208020ed028ea8800c081ce9d00009080720832a29000174802a970c9800960800061080009d0866dd003e0c2a5001b6080440b00049c8048bf5984003a0800e3503b100801e,
  0xc9b644001e0fe9f800240828c13000dd0804603210c0036080048b92cf8880081dada8005408d4a050000208064082236f0001f880440806a930002f081780800a673116a0807a0818da500251c808202faa8031408001c908002ef018d41041205c18400140800e87049ad4803a08000a708000b3370b01000208011a51376bc8040080092b00edb4809602bad000440800883003658801c08010af000e10805ccb3938001c0800059be82a0800e2a1a4400040800cf70025ec800c2888f4006e084780f0001b880480279b8004c08066310004e0801a08a4bbd0000348006080035b492be081020861d270000ac806ac6cc18001e08003df00d26c80b008028970006f480847c1f4403ae0adb71d000008802e081ac0b0002948078290c34004802a8c4002a080067902a528801e080748d00992480e60805d4f00449082b808003c71d4b60809412d818002a08001eb02dd5c800e0801f9d165a48802208034f10004d48006,
  0x1f6ac00120acaa8004e0803611001b348006080152b01fd80800408001d3bff9e88084081bb9f0000f080322a0b0c00ea080082746c868804e046a0c006a0807d3900022880cc0f021001b8080065b1728408214080152500d0c8836c0831d450003c080205fa580002a08000bf1c412c807208001f76186e880240810675000200809a24acbc000c0802f830079a4800e0801ebb000e48803016d158002e08002dd00579c8014802f9400be080002b1f6cf8803c2a75c0011a3b48040044087bbdb0000a481c2080be75001580805e080b69b000ef4801a0801ab10024508006080074b003acc800accf7b0001a2ffc7400300821adb00089c801608000a311a9908030d3edb0024608253c0392080006d1f47a08076080055703c0cc80620fa370002a0801229000fbc801008002ab0dc20c805a0800b99908a48801a0223ac003c08024050335fc800a080095500ad58804e080146b001d1c808c,
  0x12c5900012050dd4001c08016eb006894802025420c0012d7f03000240904580024087a20d0000a0800a0651e40020088f79d000044802e06b190003c02c95800500816d770002c8807e0801981001774805a08011050020d880404e967802ea26e8040690080375d000754807c08011c50026dc801a0800edb06e608801808017950014f880360811767000cec8030080b3810065a480460800209008e8080028f7b5c007808016f710ed64800a65d1f8000808012fd035ae8804008020c3045bb880305806c800240847ae30000c080024ad45400040c525c001208062ff002b5080660809e270030b480600802947007404814410079401c2081297d0004c884fa01fd8400168177e8007a24b62400460b7f1800f25678bc0058081d72f0018e4804208013193ddf40801a084554001e524a1000a6d3f9140044080036d04f6548018,
  0xd51a48000601a864007c0543b40014170774009008002bd0a78e48138080afd50004fc827007b154003cbb0a0c002e029e980012088f13500008480e40511bc00aa080170f0fbb58800408003fd1feae0801a081193f00067c804608068570009608072081941b0012e480246bd38400500803085000d8480345d8274000c0812725002de48018080bb970006e4800608004a9003d3880320800257080036d0289cd00b208002690092d0802008478d9000070807e2327ec005227d830001e08004fd6a7664805008016750027f480ee08001bb08002a5018ee9072622da6c00b436ae0c00023776000006126994004608030a3008b98809270585c00300802d1f004f6480c00801b3b00179c804e70b5c8004608025d900078c806008001cf00c264801a3e03d800222c9814000207e40000300337a00004084d8e70001f88002046d44000a1063800008,
  0x114170002a2a9a54012c0f367400c030ac9401d808002c507d6348012082434f000b70803808de3170000208016080622100846c80680826fb30000bc801008100ab0006cc80300cb5a4001e080026900a308801a08003f10086e48054033a64000a0b3388029a0801279005ed483f008069df00357c8060083ac43000204800eb9d9c8000c0804ea101cb7080820801795043a7c802608009a90066e080ba080032b00923c8066080136727812081c6089660d0000cc8090137934000c58bc54000208638c30000388006080adf3000434802a08084950001b8802a0be5777000004803c060d54004e0800b03003d90801608001a5cde084800c682a4c004229989800140800d13617ce0801e20dfdc000a0801a2d1a4a5080a47e81580018080422300047880180a9658d0000088076080026908004b100765d003008000a308000c1989035002c0800cb500db2c80d8339184035e080059f007008800863e0780078,
  0x69cd3c00dc080432500047480fc080280700e27480120800b89008d908032080179f00a564800a08005a70903a8810e67e51c0018224a9c00326465280076081a9a700123c815c18441c014c08003010800509004b95017a08035dd0040888126080c5fb000a9c80e20800e75006b5880260844687000074802208003fd017cb8800608006b90027fc802c054c74005a23920000480bf41000300804e35028bd08048080002965918080f014dbe0015c023ff8006cb9069000160801807008f7c803808037ab00704c80461f8258001e080292300147c80ba7d3f88005a172ac40044054fa4006005573c006a0800e954b5da8805408008050048c0803619884c0030080040708004a3003d2d003e547c1801060296c4004437862c005a080391d000d3082be080585500dfb481de0803325001398802a01ccbc003c0b031c004e4c803000b00d9bb000f0,
  0x4aafc001823fc040072086810d0000d8801e554acc003201b388008808007c3164538852e5191140012080316d0215588002679b2c00d20803be30003d08022080254300a98c805606fe80000a0800a970017dc80ce1a58b0001274108c003c0811a4f00028c80d20376f001d2182ba4001408170ff00011c801e08027a70040788042228094000aaa037000120807b77000ad4811a1caa4800a80923b80132252414001409032c0046a012b0001408001eb010a98803605ba8c00424fc6280040030af8002a08009ad02817c8002c77b40002a0800e71011fcc80420803f650185388426093c7f3000034816808029d7000d1c8118b6181c00a253800800420800fa1003bc480260c18e80006080096b7c64b48012124838001008055070090a8800666063c002c041aa4001001ef240128,
  0x8072d7014d18805c0800935169900805431a4c8007c06a560004a01d66c0052108d980074080457f000dc0848c01df7802940293000040114480003e322ae4001608001cd038b98801218755400326995b0005a08079ab008674810c080052700669c803e0800e5715e5288046080009da2455480305b347c0006081e45d000090806c0800779070a88801408042dd00e950805809bbe0009808010850d0a90806c0815fc50013d8803c6fc8e000480800641002ab082ce08001a32ef7ac826ca6ee9c00d6080016f046a10803c061d88003808007b5574b58811208187af0011c4806e08001cf00ee58804235393c00367149f80006080049d30dd74810208006f1002f98811ab54a64003a08010790a39e0800c3f09a800540800e2f040860800809abb000160800d010303e480080804ed1000b0c8070d445c4001a0dd180003a080509f00338480d8,
  0x1bf98004c7bcbd0005c42c2c800460803cd100bd248096258f00004e08c0f7d0000848002c25ba0001e0899e1b00008c80726a2740003608003130107ec80f4476dfc0182080009d1b34588052045f24005c080443f00054480660c4b40003c0dfa1801362190fc00381af11c004e0678b0004891bf40001c080013d030a0880240800923002dc08018aa3df0004a05fcfc027401d4fc00142110c4001208003e5009b18800603ba8c00400801afb0086dc8056081daf700043080400812ac10033f0800601fa94004e01ce1800260756ac003ca1665c016c31a25c004a0f6bc800d80941f8005e08001b716c7dc83ae08661810000f0800e02359c00061d44a800405fb998003c0802abb01e150800e0809299001e9480346bae04000e0b5a30000a04485c0072,
  0x80cdbb000fd4801c080c34f000c0c800601c560002a0800071b85aec8050080a535003a84801c0def0c000e104f48001e0822db30000a480280803fdd04f2e4801a07c7d8029e0812b99000174825a080f5f90001b88012030874002a080012503cd7080d203661400d23b3f08009a082bbdf00005481aa080085d01de2081160800ef90015ac801611131800022b6784002a05ddf0008208016af00240c806e0802ce3000bf0801e080062b05cce4801808002e30958cc804809ab14000a0800115019500802a213b7c000c08003df0b17a4805a08007130429608062080199910ea8480100407dc00aa04746800780e67e800a60cea24054e056d5002c2081d4ef00087c800c0802e37001e3c800c03278400440800529004fc4803a681ba000145818480018080146b044d0880520800e750069fc805aa7dcf00012056574010e08006cd0026108014,
  0xb53e000062875a4007836195c001e0808321002cb8803e6cb16400300838baf0006d4813008000d30e6484801203694800080800abd037d3880280800d4f05faa8805a1869e4001a080030100cb008028080223104b27080081f0be000a60802735001df4800c080003b5acd14804e1be46000185ff310001a0bc9569000004802806cb1c000c08003e507fddc8030080146b00420c8038041ad4001c01ab5c0044080059947b904803a0800ceb022c5080240800a1f0040f880180800d2d06c648813883227801ec080060d0c3b70824008000977f55708228a59240003e08016eb02f94480940500dc000e029480001e081aa2f0001fc801c08020c30008648020083749f0003148024724ad4004e5fd39800a6080110b1f7a54810a134d68017a0c269c00880a06d40158080089b015584805a0878edb000020802873da30001808005ab005ee0803e,
  0xca73d4001e08004c7035ee8801008000a30de198803c08350210000f0802a0345cc00145c5624003409465c0038080022303f03480280808e010015cc801803c45c0012d86138003eb62cdc006a6b4a680072089a807000024806c08008bf041394800c08006ad06c03c801a215840000c082116d0000e88006080052704e56c800a0cf858004ac42c94003c074ee4010e0802329017420817e07be3400ea842bb001fe036dd40462080001d122910803208001f700f53c801608540e300024080784976d0000608001bb04fd4c801a07d450004e0801a5117c36c80941a499c003208045e300fa788004080031d008ee0801a08012b927e23c801e08000f101d330805a60df4c0030080a1c300130c806a2a4ae80078084ed670001388044081c8c50000b0801e06434c001e1993780084080032b1cb6b0821c0869ec300017885a05f9228001c,
  0x80824f004fc88020021ef8006604a20c011a08485570000f8816c083264b00009081ee394b7c000cb8187c001808010f3002924806a0802dd30063a8806012f8b800b4080613900069080120a815c002a0801e4f000f78801e0801ac9001d4c80500b8484002a082d2bd0000f8801e0800281038294806a0901f8038008016d9002978810e0807901000e0c801c080271700e07c8026080326f04f67880040e6010001e0398c4002608001850829b880520800aab7fb8dc813208000672dec4080aa08003470800377022205005208013f9002b0880660800f950c2e2c803802164c003c09b6cc007602cb680018080006d0372d8801408039cd000470803a08030550291e4801409f4840022080452b008fd0805a0820d1100086480186980f4002c05752c002e080294703bd488018100848003c2109f000126ff234011c2009ec03640800089080014b1c548d018e08015370a5b908306,
  0x2a0c80028cae558002c31e500002408af099000068816ca11f6000f22b6c7c00ee18dc20012cbf6a4800022b9f1c007c51b76c004208024850ae588801208038c9006ce480361361e800201cca68001831ed58002a080160f002d648004086fdc017a080e0530008b88050057c98005208481a50002ac803c07d8ec00c202c1080006021f2c00a65dfde000440826c0b0000988090023e48002a93707c053a080101f36fd70803a061d64005404254c00320800115080018d00f771000611afbc004e1e5eb80022081d0f90011f4800881057401180801843095ed480260800cb500ac48803c01bb8000880802285002730800608003df00ad34801e080032923359880364198d4004a5c47a802b6080041b00a58480c608001df034350806e080319102a29c8016154c3800060572f4005a,
  0x3ef388009c0800071bab280804a08085a30019e4802a4cdee8003c1fc2a0003a08001150160d4803e8fefd0002208014cb00105c8050080f6370012f4805e04ea50001a346dbc005408069b300739c809c08001f310275480e208008dd00c5588026268bec000ad124b8005c32a46001b0080011906c04084fe080c4570046dc802a1f5cb0002a08018f5001ec4804002a984000c0800335dadf54801208099d70019e0804208004c105c7e481320801505213f18820a08079f3000594802001dee4002401c4e4008208003b94dcad8800c144840005634c564002e08fb68000e081509b000644803410000492c2fa480620804be900241080369b0d64000a08026ad0008d08024081eb29000fd8801408004ff23d800802201b78c00441b542c01022a437003162d99cc01be07d5d8001e36d87400580a2b0df00000c802402cc940056,
  0x80e1cb000d988126080383503669c80e0037ff400283e9bd40002812c980012080531500614c80162f17c8000201eebc002e70228800f232206c0030080076d00a6e4813c080e97b001ddc8060036aec00fe08021b50511a084721f293c003e080022d011b00804627339c004a05d760003c63f638001608b434009808008c3006c7480160800049d93920805a0800d8700399c804208002e70073c880660351cc001eaed4a0003c0800a85070cc880800409480036080fc950016cc8010080008b08002830608c50044080bd7100027480340230dc00120d5c1800860800e7d5f9c6c801208002570cec9880120800f590015ec804c1a58fc003c3fdadc02ae08080e70091788208158e98021008476c50000d880360803c6500180c8002080138b02b6e8802e08007571312bc803c080035b0f882c801208001d30563d0801808002411a730080120807f8701548c8012,
  0x8017d5005218804e0d32ac015c080024b080085100700d016c0802c81007794800c0801391252534801a0813fed00023080a00b71b0003c080050b00511880080f0dd800220802851018c24802066d0fc00420800b1b0032008090080005908001b1508ee1027c08008830d4558804e077c24000a0a98d8001e0800e87055a7c800c08000b308000e305562d0032085ea4b000280804e08e833100005c8016082112d0000788068080663100bd5880d0080006b08002650e6dd9003e0828c7f00007c80280448ec0044080d48900027481240803631000a5c81520801ad5016108833c08003470f569080180294e00022080025f5ad26c805c08f5065000064800a0800527026d908014080085dd72af8801c080046302d57080668cf06400b4081b14f001f2c815c04b4d40006080002b08000351eda590102080011b00fffc801409091a10000348046039fc00032178ba4021c0811de500093480280803533002e1480200800e5902b5bc8082080f9a3002cd080b008598870000508064,
  0x34120000040800d7901a23880180800e5d136e1880600800ffb001458800e53d29c022c0801d3f00ad4c800eb728a8000a057d7400240806bff007c5c801a534f58001e8439ec00302b3b640042054fc803d8080af2b0054b8800c08066f5009100830c03ed28001c0e7690003612ff5400064e72780002080008b8dd72c80340801a1100105c80020a00b6f000008800682ede4000a16d9880120080010f063378801e032fac0032a6325800060800d850011a480460812e050003908090080c51d0008d0807403e1f800c4c84060006c54343800a208001b75272a4804a060af0004c080008b21dd88802ab6f1cc00420800d8b00af808024460d58006208102290005cc801c475914004808019970017c48056b2360000e208a6e8300009c863208000fb1c310880040553b000060b1c240012080007f08000f10b08e1002c,
  0x8008dd10cb908024082c2930000a881261fc5e40012a097b800140d72d0003a513444019e421aa0011016dec0036414c5380128080007102b3788010043218003601db74000208024f505372880f00c0e18001e244a14000cc3ced4004c0b86bc001e08242b30007b080320800cfb0038b480a6080036d03d920801e08000610509948006039828003e9dbc0400c4582a740006080091d00a8d880a47480400196309bc4002408000ef138d8c80301132ec001a08004a908d628821c0801ddb01af808036080c15b0001fc80660813bb3000118801210000e5055f5480de0837b8900066882da080b99900164481ec080a3b70007748030089fe1d00003c803008000f10b85fc803608539b10000308098080006708000df0be181003615515c00fa3824a0002403232800561113f400120804bf10010a8800a080154902e8e48054081ba010002c48026,
  0x247b000082c50600022080bbc900129c8006080004908001c1341bb100b4067cc8003c08053ab0220b081944610a801de083d05b000594800292274800244d55800154034b48003c0803d1f0207608086489ac400f608080d7001018815c29a55000100e391000d25ef8540008080ecdd00262c806008002dd0842a480040a39a4000207b5b00022087b077000084804204c81800605dde7800180800fd905de28806c100000d08000d37b978100c8080161b02d4f0805808009e3006540819e0d601401260802cdb079ae882d21cbb1401a803d3bc001408065ad003f44801008001af41f15480bc1c2b8c01187ceccc0020dcc06c005e0282180012082d5a70000fc803e0253b8003c0800611d336408072080074f0049b480a208dc3e700002880165e1de400ba85213800380801241051b38801e71243c00be080493d0003f08030,
  0x80096b248d848032080085911f0d8803a080089b26cea48002083be150001d080c40803401003b8880480295f800bc0808249002800807201ad34011e0800af14907a080480800115042f3081aa095d86b000024801e019ec0003e0804e190134d4801c0a4124007404b34c004c1b0b34005c03026c001015fdbc00f2080012508005150237d1001c0800925002478803608000c1080015b2c26ed0038080042500946c803402682c04869040c800ba0b9e14004aae1e40000c080009502da7880040326a0007802c49000320769dc00360801357016520802a0807225000f8c800c08015c504b8b4800608011a10017f8808214a8c400b608002dda065b8824c0b7fe001422b0c8c0030413394004a17e778001c080040908c190807a080d9790001e480c00805623001424807e08238b50006408028080472f005af0803e0b725400160802e3701ad48803001b948003c,
  0x8008e100d068803230844c001c081a61d000444801a333548000611003c0010039c9c003c30bd6c00480807e9d00048c80740802ed303f07480160803419015cc0801208003c703b7e480140684a400180821b4b00007c801c554a24008a080119b02f74881b801c17801300802f05088998801e09c18c008c0805cf9003164803a08000ad040920804e08006b9006174801821135c009e0809b350007a8802a4105e4001041a504000c08002393d0af4801e035250003608000ef1078bc807202b2c00192080dbeb00012c805a080147104f7b8840a3ebc54001810cb440022103f200014663e78002a080038b00e75c800a08002c5023c10801a08069df00026c8096080a4ff000230816c0305b8001e040aac0024080242904419c80260801d750b89288084024f40026a080fca700016c801010c5cc000808002c500697480ba0800df3718bb8802e,
  0xc6274005e02194800240697b0001e0800c733f59f4802608004a90ca1188034048f00001a08e039f000014804e08000b5025790800a486c0c0014928eec00405b6e24005a838d40000c080299b002dd880860806ceb0030c4800c080156701d524814235c10001880779f0046e3825dc001802c1a4003408120df00072c8024080713300486c801e08001e70d7d488020081981f0007b88088145ab8000c4f515000aa97435c003a0941b800e60805e21001c6480282ae484004205f9b8000619aa3c00260800aa97cbfb08010032b5000380fb2c000a20dc40c002e0dfce0002a0800a8b04fe8480180802f4d0010ec808006772c00b45c9a7403640802f4b000a8c813461e8fc0420080addb00061c801c080130d0039b48002080253d0b247880d66013a40006b2b69000380800d8d0431208004,
  0x4d19f000081ffc00002a651aac002e080095f8c7d50806608103e500135c8056080038f080048b004a09007c08005b304662080060221f400ea080051b089100804808005155aac50803608012df01df7c80420418800006080c5410017ac801e05ed5800840701100030080521f00ef1081f80800b930b1d2083080801c2b034490801c080085904fcf8805c0811abb000320805a096aea500001480ee080012579d73082be11d564000804c0fc005408231c004208c65cb0000988018032d28006601bba40060080336701237c804808128d50034fc802a080644f0096588010c136f8004847c4780024080013d039c00804202220c010a081635b0015b8801c3b3bb0011c2249c8003006272801300ce418021042025800da0805e0d00080c8040080be7f001404801208247910000c0803e0806737000a4c801801a52404063f280800fe080043f38d46c800c,
  0x200c4c0018080063d017dfc808a5dba78002601c64c00780803ff100240480dc4e7cbc0020080135702c57c83580800599652104823648ffb801c01ef288007e2cf37c0036080040f0041d080300800fa1029c7080e01378f00018080076d0041e0802a2dd37c000413422c007407c2a4002a080008901e50880160801565000ad4803c100002561aa8480061414c800260bc3227000004807eb3cad0001c035658001a080019900b70480961b9e38002a08006a323fe4c80122cf98000780814bff0002b08004080c385000a08802a1bb67c00cc10f77c02180216f4033c0c2d3401c80948e1300002c801e0801d09026a3880de080002b238afc813808002a101ba3480a80800067080013d04eb75003a08242690000d880607e37c8003c08001cd0ab300801e094549b00000c800e056848000a0801dc501194c800e0804c0f033ae8802808004c7005b38800c,
  0x33c414001208009779dd898808a06078c001a080092b0034008010080003515072080145e986801200804fa500144880d603b63400440bc3a400ac0b481c001a0845c0b000328802e977fdc007809fc6c000e08059e3020c90800408001a55105e8800208d6c6900004c802e421788003c08001cd03ec10800e08000892f5acc80f018dedc003a080010d06750080c626c514015c263e5c002a080055d0be75881b032d7f801ec35b6b00080027a700030080004308007450494310028b0ce8000144935b800665a737c006a080121d238d8881dc08000a308000b320360100b8810ff000ba08a8df1000024804e080146b1756808056081dd6100046c8072d6d950005a01c23400160800be910047080e6021ac400240866f5f00017c808a641f78000a0c9c3c000e095dc800be08034ff000b1c806c535df400080800949006f948034,
  0x4e2bb000063b976c002a04dfd000188e6a40006c08000e92416f8802401e360001a08006df03077c807c080006508000a3125fc50048991e84006e08001d30194388016082f6d70001bc80320801c8108fc08808a080fc290016948046ae4bd8006e0800ffb0b782c808405f72c03360800c4185d12880460803a030025a48024080078b02bb248008032644002a01f810005208009e300c54c803c080b393002bec802608003fb003ea8835a080154101a7c481323c2a10008808015d7032dc0802a466104002a080011902827880063b1564003c24e3ac001204d070001a080061100745c810002fa6c00901fa8bc00440850e2500029c8088080047fbeb21c800e0800c61009d48802e0800257a46fc4805608005bf00656080d2080029502d4f4804cbdc504009e028da80018100002b4437c88366081386500028481ec05048c0042080023901f8b080160816025000684803c,
  0xa71d4001e0802573000b688004053dc0006e08008c300b114807608000470800265043de9001a1fdc14000a173d90009208045e301613c80b2073ae8000c0800493008c708026cde974000608000b542d1f880540a9b70003a0809d2d00210c801408005d51ed6c4802a0801a110b1c20807022f2c00078080163d069ab080601bb070001e08618a300003c80b6080032b0b8d7881421914fc03f6022cf8032606760c00d2ab9718001c0227700008080058f004c4080280800f4d003cf0801e04ef84001e0816780018080211300187880180800e2f002a48805c0800095027a6080540808a6d004a988072087ad0d00019c800c082044d00008c800408a5f4000808004190d46ec8030080050900805c802208023f90042008024393ca8008c1a6620028e080549101f4d48036080398b0483e8846e08005a711c35c807e0257c000100800a7514112080960804f490015248012,
  0x816c87000a988026080434f00247c802896b96401582ed17c00360802335016cd0807208077030002ec8010073704000c080017f027c548080082ea7b0006ac832411f3cc01380801dc5002144814a8b6228000a08040a3025584800e505478008e080219700ab548050080107b093a6c80ae080022308003130116e1009a080025908006230068650002080049313c5b880461d0b14002a033048001a061e1400ca08003f5098d008014080283d00881880160cef6400320aee919000008801c39b070000811d800007c0827ae1000be8805608cd17d000044800cb4312400480800305004a54802e09f9dd7000018800c08004fd7dd0c08044ddcb28001608011a50038f481d4022a7c042639c588042208011e72de324801804fd2c001cc2fc04000e077690008208006fb15c06c801a0d437800522896bc007a08021c1001d00800608061c70003ac805e08001f302bc98801a,
  0x8001b108006bb0099310024081ac35000e88800e36b29c00360804e670017e0800a0801c5501d004803e080020b025d5080585f8ce000e008012005e608009551b3714809c15383401c4081b34f00125c809a70506000060801dd701c14c800e0620c80028c8ad68002c0800a210cc6d0811808187ed000360802c082dc310003b8800a144804004e0bb87800b645349c001e08003d100a45080120224d40018193d9c002e4e4f800002867d04003c3f473c0066130258001c0801c2d000c00802a021d8c001a7ba3b8047836028803b0053be8004232663c0046054be8001a078c1c002a08109f70004d0803a18da9400360800d81001b9080e408025f900604880f60801c811d68bc80b0084ee41000184805e082058b0013e080381bf5500012790544002e0800257021c90801e055bfc002c080063d01e584800a,
  0x800c5f07eb0c805408031b1000914800408014e7005d24805acb3538003c08005270a07408012064104000e08002a11aa5008024239218001e0800ef900cbfc80460809929000690800e0800c9d2ab30c80a60208c8004a080d0a300073c80ba0801307003e8081080ec83001ae1791e4001808007f71abc8c803e08003e568d8c8800c08003011b0c50801e0e332c00460a4a1800420814bc009c120ef40060032eec01103e7dac00460800049b56fe0800c09ae009000018801a080018d02650c80220800c1100fed08158080dc75000620801e63a384003c9738ac00de0906500214dd65380278574f480268080037701a298802608000fb08006fb01548500900801145002edc8012320078001c0801a9300ab0080f605b8b40030087bdc100009c802608019330041788004080035b602e208012080552b004c748050237ebc000a0803ba70004f880061ea0d40006,
  0xa97b08000e0576bc004608125e7000270807860c720002608005ad0196fc8010083b7d900042c80fc20781c004a080ef270009f8801c01a7900042081a579000204803828752401003b7fcc00b60a7077500001080880805c5100174082401416c000924c822c03e8219594009616cce0000e083e8c7000074800409328ef00000c802408005810b801480320801223177d10807808014b700496080c608006859dc1bc80480c9c7c0042080187f00eec0801608005d500957c800c08007271ba0d480ae0800185080019907182100020801d8700105480fc09bfec006003b974000408026cb055f2c802a05f0880018076c9800248bf17000cc971ec8028202513400140ea04c0054333e440078080664d006f44800a0802a8b005a60802459fda8000205417c004697b13800660801139006e34818e04a9e004600af5600002,
  0x469480002201c5e4001a0809e330003b880304cd5b8000a0801ebb083b1480560e9a2800be0b21dc016408005bf01e02c820e08a228004410d300004008044c9000480803006072000300805d1700bc40830e08012af0fd084821a2004f0006008001fd00c4508006080045d006144802c081893d0002a4801c03536400c6c00af8003e256c0400243bb9dc000408005cb06f474802612dbd0003a173904000e2e7720003c0804c8d01e4e88060c298780034080025f00b7c0813a137f0c00cc081918d00013480421e815000400800761076e9080cc08011ef049d8880e60800bcb01a0bc830408006dfcd1c94809047a9e4003e08011e7017638835a08164e7000df4801608043af00ceb8800e1ef5a400640804fa900978c801208000290e5bc080060807f5b012e64803e9205b800227ae74c003008085510059f4800c0800b6f00708c8042,
  0x60e6400900802f2900053480624fcc40000a0800175016164803c082569f00015c8002080064704e130807e080214902c9fc800c0803109000b248028043adc010a0816127000788802e080217300bd848012174858000808013f3014b188040162fa8001e08884e300005480f8080037119ad0481540800a490cf45c85ee02c718003e058e14004e0800a850899e0800408006830c4c688006080228701acac805008069bb00035c803c28508c000a0800f2904a2e080541f7c8800081ff058004675daac00740ce54c000a08002bd0061e08018088a16d00003080aa08184310001e480601ef59c003c0800713380a4c809a080006d080008309aa7100922472c4005a84a3a800ea0ede2401f00800a39008ab4805c08003ad005b54809a080202707bd3881caac5bec006c0411040058083e4110000e481d6080e9a1003710807008100c30040b0801e08044bd00a08c80184a445c0032,
  0x64f8c0008dc02c40066080373f00073080760803f5f019fd4802008004bd4153fc802a0805c7d000770801c0846ce5000348804812d638002408000b5080013d0626a10270bc5f80065405b578000c0802135089f408056080025721b524805217df3000600986d000ba08007134c3944809e08001eb00b000801e080160f010d0c800c0bebedd0000048022044bf800383339b800124aec1c000c02828c002e57f8a000122ca144000e1e25a0000c1b5c780010080006508004a903cca9000c080a1e3000b10805c0ac648b0000088054080144d1b5750803c1271d8000c0800e2721a66080962c19ec00e40a672c00b40844d4300005c814a632710018608005db7ddc5c802408003b33abd248030083aeef00011c800c080ca8d000644804ecbc678004c08001df00aef0817c08024dd004748800608020ab000b848244185d9c00263242f8000c5000002b54876c02e,
  0x153c84006208006850468e88018081cded000338801008003df011058803646ab1400140843bc0064084a05300014480060384f00626080637d001ba482e0080044f1ad2f4801e248448000e080807700021480ea01d2580084062110000c080006b05ea688006080263503097c8004b4410400268c26e800122943dc003408095090006cc800e05f95000120234ac001201f838003a064aac003c8f298c00060804df9018210800e08063e9023164801e01cdc8000c080094f00e740801c01a3e800a2085cced0000b481080c389400e0671a5c03e208003130061b080b021f7d0003c0b19e800ac0800a61243600804408001257e1078807e0806f850003f48030080162500446c803001ba1c000a0801139000d98800c0800c31004170814a080e837004e24806208136db0002a8804801f688002a08006f106990480944bf7a40030,
  0x80042700c53080488a81a000705b230000440801ca300aee8803c09b800000a7941fc005c0800d03002ccc80d0245f1c02f40800709463614805a0801d630049c8804208003fd26412c80e4081fb40050080d9430001248012039f080004291ba000360342fc001a4244c00030043be0004804873000064dedec00d2080195b002da080c608037df000f1c8046421488001a085b03d000044802e5e1e38001408115e700019080d004131000c2256b4406a208042c502fff8800408052a5004320806c788238003001ab080008024a48006008005cfc07b38801014e998000e080033b08005cb0096ed00821cfa88000608086b700a4c48032080101f001798801c0677d0002a11583c0086081842b0000d0805a08190c1000184802241b3c8002a0802e1f00846c80020845eb9000040807608001d3008304806c5d71ac0018,
  0x6f5f6c0004081da5f00078c80d208008f50e031080360803bad010efc804e08002a10f09d880120994b1f00000c80fc090e72700003c80d2465ca8014a08007bb11196c80d40499c4001215303800222b9aac0008397294000a01b000007a080680300103c803a08028bd0008b8801a026144007c12678c001e0396900050080505301ffd0802e082218f00006c802c06a514001c076f5c01f4080002b075f44810c08000b51286ac823c080c0650002bc80dc03ae6c0002080007f0f5d50805222d34c0014040964002e0aa98800a40800527058900805808000e3080010141dab1005c0b3018001e8ae54c009c8b6eec0078cec0fc001e08013930f048880040805c8900075080180fc54000740800cb5016c58805e080025700732c81ec0800c0700209480180827a37000abc804a1b2f800178080181d0b11b081e60800abd04059c80140809f610045c48096,
  0x8019930078fc801208000df024cc0802ab02704004208019c7002c58808c0807957019a9081067ed1dc001e03c7f8001813d5980006080010d080035b05c5450012080166f017268806e0805c0b0003748070080009702f72480304c9d64052a0800a31005f78803c080051100c1c0808a2590e400f00bb7e65000004806603fe80009001e3e0004699beec001e1c49e8006002104800980646a8005208008db0092c4800e08001150800191015059004c08010a521a17080a4080220f0918b88070d77a08003c080006d7e2250802a08018d11bc12c801a10b0680036080052fc47ecc8048a47c2c000a0808153000be88078083d7ff0000d880860800e1718215c802a237aa80030080374900090880222125ec00300800acf00be8c8018080050344a32480620800dab0020f0802e0a15dc100000c81220833f6b0001708390080024b9654b0800c06585800a6080006b066b7c80241df2bc0014,
  0x80aaef00044c8058098c9400aa08003d7080078d0043e900be080151f00d014803e08003e51d434080a06c6d80002617471c01e408098e3000c248096a221c0002a05dd8c002608073e7000e2080940800b2918b2f8811c0801bd700b9c082680280500014104ac80012080006108000f1a4581500f00800a7f00519480b4080ddcb00127c806610261000180df8200030082f38f000580804c080018d1d4558801a40b0c400760801bf71919b880320800e5d00196c8034080100300176480240800bf5001be4806c0801a8900a64481220226a8003c0801d9f00f3a080220800ae7002b2c8062080046900714880a808042dd000ae8804008001c903bfb880306db1680012086f61f00002480420beec00026080bacb0085cc80a815eadc014227d860032608030fd01abdc813201a030025608005c90080f480060800923014148805c08001e7cc6500800c436828001e08241e10001dc803008045530054ec8034,
  0x609090004e5cf79c003008003ad353334805603ae280004032ac0000c0832dd1000708806ecbb114005804620c0018080222b050f1c8092100d78026e0254f4012c0dff5c00300809a5500051c80380800fa156824480d608004072e1958801e080060d021d448086059210008262a18c008c23442400a60812c01000b58839e0801115001b74801027aca4000874adcc00100800a9f32e4048008083f03d00007c800c190354000a08016090017a0801e053f4c00369a1e68000602151c000e08123eb001d90805208192110008ac8050080020902ad3c804806bd4c002e15c120001a08066b5004e74803618700000b80801b230026d080aa4f816c006677b6f0040e1b9b2400fa06d3e0005c080094f2669f8800a085a1c9000054801e08006492c7438803c0d33e00018080040f0954308020080b5d5002b70805a,
  0x2fe1c00229eb6e000322dba64006a08000b3080016101ff0900ae0801ff30431dc80a22ef038010202e3d4000608079d5008da8801469d55000189116200016080033500732c804a080132d0020e0805e08016af0068048026080036d004538819e0822ae100037c808a0cc0e805260800fef1cd2d4800c0800c2501f8b480b0080179b1845c4809c0d07a40036134ce000102b9e00003601ccbc00060801e4f02d0a8801203eed400268b22480036080010f08b4bc805e7e9510002029ac7000180803b2100278080040a0bd8003e08017cb001e8c804e571d2000701c188000961209e40008080123107b284843e86bf8800a8082577d00024881320800ae700225483720284b00016080016121bd9c80260ac32800660800c95069ac4801608011a5001d40801e080058f0fbfac8012180c60000608183d9001974800eba6c980064,
  0x6330c004e080631d0008b8803e022b940028a9f82400860802add05c9f0802408017411121d8801e08033f1043fc48024080b263000a64805a0cb57000280800469004380800c13fae8000285289c003643a42800181dea080028080b4430004f8803c0261000012036eac005a7e2d180002085fcf500005c8064080085300449484a4080101f03f00c803201a0900036035dd40036085c48f0002c8811a04b76c00720801a05000ec0807e08030d7001144808a08014e7008bd0800a1e195c001e052c2000cc080836f002538802a080009708000df109495000e01d78801a40802db3072eb080100800b47001e908078033f00009e046084001e29c49800ac0800bf51822b0803808018491e58c080280800d3d0496b0823c101098031801d7080196080035f96e394800808028bb001244800608000650800185055d8100400800c1109c300805a0313740014,
  0x8013af016d9484a64c5e4800060857f550002e4805a0800649126ad8802a08b51c000c0cebac00600e6e24003a0817d49000be8801e9edfb4002c0badffb000004803001fedc001608040a30018a880c0076a28003808023ad020468801c02bf50001808009f50020a08014665218001c11df00004447dbf800240ba9d0004c08008bd4e90a8801222b144003e08007b502ae68807c0802e0d00ea008464080d81100018883d6347394015e08205930016d0801edcc904003a020e2000200424a0006c085cd8002a025db4001c4c5204006808022a3000ca48016742c8000305f26e0001403c9c8002a0804c1b03797c8088080132d01d04c800e16c1180004080080553775080180aa4c0000c036618001e0802069006024805408002bd0108cc8188080151f000fdc81a2c8f13002a20810e170008a483f4,
  0x80016f0a59ac81f07320e4015c0806947000eac8002080087100c968801e080004f08001190485bd005209276c1000018803e080612d00179c80a0080048b0117b48006c44eb00078080016713dd00805015d06000e40a409fb0000088106080134303168c800c0c944400320a5096f00001080282cf1c0005c083ffbf0000b8804e0825ebf000664801638f64000620806f2f013bd4800c105c64004208089ef0064a08034080074502d6488120080491f0307c882d807553802d608039dd007a8c82561aaab000985cbd00002408005570ae038802a035a8c001e0f0218002408130c10000e0801010ddc00026622144002e08030670258a880543867900024131cb8004808006cd877c38801e252024003e1a632000700807e410060008026080a6d50068bc8064085b86d0000cc801e0e2b90000808000c501856080180800095080029302edf1004c080a5dd0028c8833c08253d5000360816e,
  0x80326b01c8b8817402cf0000c41633f8003808045f500c098802e086d6c00c016f91400300a50b4002a19e31800243ffc90000e070cdc000ab88c0000a808000ef107070808602084c001c081daf7001014806208021fb0007a880462578bc00ea3e9448013a08009250124b4827a08005c915cc608044080041b003ae8800ac58c440020092074002a08000832ea7d08024092e27300002880ee13d16c0024080721700129c80900888cc01f40801df50071b480060800209027fd0801c2636280044080040900fcd080dc0800d6900151880140800089080042d01ecd10036579c64001001d4fc00bc0844bcf000034803408050a1001554802a0db1b00048080017f00a740803c0814c1d0006788038119e7800361dcc9c007e045010002a080366d000574810c843744004e1eeef8008c752e1000102ce1d0033e,
  0xa9f7e500000c80301e5ff40042030f90014411b84800ce6c764c0286081c0910002a08030327780004423859800340800641023d90805008006bb038510803c08009590025d8802ea8acbc005c080571f003c14801c0db4ec003e4790f0003a022824045608042c5000750807e0800e274502dc80145de8c4004e082a799000530802a080275f002d1c801c04af7c00e607e698002a08003130332a481a8714b7c0066080026b080038b00e179008601dd4c005a0530f80058080059f3b4918801483e27000240805f99000d5880187fd4680076021714007208027b30025c8801a0759f4004e080059523a0b8800608010210b081c80580802b6d02e05c806c08010930071ac800c08193450000fc80020898a230000988004081ac69000420803e366c44004e0dbc8802fe080016f00ae0c81ca08076c300068880663dd7bc00c6080014b085b20815c,
  0x8000fb055e48800c08003058cbdd0801a0813c430001cc8040da816400920815295000b68805e08010b1073a948036080177b002d30804a080003b202d5c806008bb6db0000ac801008dadc100005480a40807beb00a13c804828229c003a196cb0001a85f63c00400e6b44029608002ef009830817a03aaec00729d4488001c046c80007208110bd004dc48014080646702232480b208003d7015c3080b4109e78015e10825c01ce12c6d0004c24cd6800840803d2105f7f0807404fce80024020380004008006a125fe0080360a395c005608009ef005648806a0a7f64001401a444001c081e58d0004a480b405385c007452e0940192731cc00160084031900018080140820b6f0001a88024a819f000360824ec900056c802e113928005c080002b08000672ac471003a080664d002694807e04c3e000180800bc3050490803c0801319006e888042,
  0x804111000b4c811405f4cc00540e5764003c080045d00aa04806037c71c000803d9c4002e0832080002177b2c000c04d1a4002a2e2608018408020c3001440833e685bd4007004a18400c6080050300ad58805c0b452000c4080042d0045d881560802ccf02d93c80500807c9300023c803c93cd5400240801d230206a480100800f25004f2c805a0747d80006080010d894fcc801410cdcc000a080021d0554108066080161500a0ec824602f3b80054080c5a7000db08020038bd0000c161ba80006082b88300065c809c023464004e08a683500003882f802224801ac080024108007db00901100220818d1f0003548078080127900374480680cf764000633e4200010080003d08000492f274100020ae6440042080303b087908803408221b70000f0800e080244d002144804e08016d31d25c880820d02fc0110aa1fc400ae2d3ce801a8,
  0x8000a33cf0c0806e2e46d4001023516400600802a8300c24c802a1b6270001e0800e750034ec8014080166d0021a4803a080063d0800779002b9900120800f5301716c800c080164f002f9480f00c9edc00de08005d100f18080e4076368035408002a50083d080ec04db2800422e1e3c000608001991b4b5880286f30d8006608001f70b51f4826008043b5026ad4806c08020ab1307b4802a08195130000a0801645fbf4001a27e4400036bf7b0c004c080085100405c800c042234001802528400120f23d0006e3abbec00d8080b639001b7c82e6080793f00ccd882f6050324002a04eef800402c0868002c07bb20001604886400964d08c80008080127100a44880040dd55000140800cb5012bf88070080659300559880420821491000ce480080800cfb0020ec80180b404c00125000002aaecd6c084082a1990000b880303298a80076,
  0x800da310103480780800d2d001f1480140800c5b0022948012080026902e2b880480803ae50036288024038ea000a2029714003410000295e1e8c800e07af38001008002e71d4618801e0864277000114802609101000845f89d802ac080819d00263081bac14c4c006208051f7000698825e0801e4d00540480900801945023354804602f4f000841123f8003208005ab028a148016080035f0262f8806208000c543376c800409fe2ab00000c80060802867041dc0803c080035b005898824807f1380006080041b0036c4804003ca5c0012080332b004788800609e4fc00180538ec001a0840e55000268803c49e320047a08008bf0a547c8198080018d080048100ee3d019801f8ec01200882dc003408021b50008ac802c08011fb003d34801e0a2e300058080c8a1000720800608001cf2568b48006bdad28001e08000ef08001a502d1d500420c4ab8009e4934d40040052e3c0006,
  0x9ba30001e080021d13f65c802c082b2a7000134811e22a8e0005a01ab14003207afd80040bda4b800381e27e800b808002e300826881a0030c68035e0800ffb2fff9480300800107033e94807872396c004a01dde80010080b885000318802c58f9900052027864003208014330024c880e40800edb002b40802a080018d08003b303f17d00300800e570026448010899ae4000e191930006a080035908005f3008b150048254784003008004810089dc800c08018b921f1748036080090500a15880182f20f80158200c9800a8688328009a0800b2d4b91d480b001e62c0052080006d080010103eca1009e08045f70280dc8124bdb61c0474aeea9c02f404998c000604d4c0000e0814dcb00077c803c0801db3051d0c802408186cb00011c8004080099b003e0480606a8f3c00329eade8000608a19c0040080085d564edc80063395a00036,
  0x3c41f00040149a30003007e510007835862000140810b5f00431880c40801145004170824e049cf400040808003008b2c80126dc06800980fe97800c026508800185159d800400806b1101b138818e25100c02080800d7915b5bc802c0801223036e9c800a5c055000180e12400078080028701a7f081fa0d4b0400403dc34401222d14f8000c0800449777400821a0800c9d22533c8066db6f00000c0ce7780002ab994400580809dc30002348026080785301709880520800a3901eedc807e0802e25000a68800c08106af001590801e052e54004a080746b000260801820249000d8182780013c0241080386080078d0042ac802402789c00a2080510d00c85081fe0803a1f00fadc8046080132731b4388012098f1c900000c800208019310026c08070082ae5d000120802a08005cf0305c4806208005f3404a28800c08019db0116908040,
  0x2998c00480c09883000004800c04831c00280820a5b0008048032080615b0044c8804201dfec00a20941443000020801ec2882c00240237dc002a082825b0001b8803627d19c00a823a04c002a08001671a2cb880cc0490a000520804d8d0007bc80180fe4e400180804df9000fcc803222e538004c0807877001da082ba262da404f27d5fe80054126820005208004cf00ebd480141137dc00100801ba7004704803c0809ef900074480120a1c8800540833d000200803b11004d90801008155930000f080720805f7b0045e4806c0800ae52965a480660811be1000b288050085970b00006880b88bab3800381a38d8004c08325010004b0800c0202c800262000005080006b871dcd003601d6600010958440004a08027a7000ebc80900884a4300002c803c6c66ec000a08000b303360080b00800a6300e620802808000f108001910c30910284081257d0001e8800c,
  0x1e3ad8004c05f5e002d2080137b048314802a0e75980030092a62b00002885b208123bf0019348064080ae9d0010148014107e9c0004062c4c0050080359b000b748034080074f00b3dc801a04ac9000280801c271c7be080362db9f4002c0758e4004c755de400243c3b4c002c08044bd00426480580557640024080044500a0a480060800d3d0a5060801a4ed5f4000a734088000c08025f7006a8080140800af32cac2881d20803bc302118c80ccdb696c015c0c19bc000c0800305040e3c801e08015832e2c30800209bd6e100001c80a0029a84009639afe0006e080092547bd0c813008050710099248444080032900927c80680802b330028e4801241eca8004c032b50001a080080f00a0cc800a06e088000802d1a8001047ed28000e08005510bcfcc802a081f2df0000b8803c0801c991029b080060b9f14004873bf8c00a8,
  0x802329005be0804a080229f0006d4800a4963c8001420f4d00102061dd4018c0801d75025dec818c0b13ec0046080098f178890800808120e9003800803a02dec4001e080052f616c50800c7b2ef800120804a6b0010a480680800449004054806a51fdb0003c0800d13009fd88008080005303a898800a08032630162b4803612f2e800fc0800b510021f081ac241c5802ce08000430a09ec805c0e31440006080878500a7488010080042502d2e880140807e2f0004308022021aa400cc080080f0023f4806c02ccf403720800c0b8de808801e13a8ec001a69f928001008045e3003cd88074081efdf0003208028430e90001e08002ab08005c900adad000c0386dc00300b6ea40068080b8750009048018062f24005a145298002a0339dc00306430040040080082105cc04801e373a58003209a812100001c803c05f4dc000c08009ad00a6e480c6,
  0x433ec001208001bb0b34c080540800a21058de88032742ea4002e1602d80054080021d1c7c70800e4f57fc001608008dd07bc7880660800c8902dc0c80120801aa7009498800203b5ac000a08004fd0061e0805c84f998001e08670bd000124805a0809a13006a48822e02fee401c802305c00040815f35000c24807e46ad78006664b2ac001e425f400008030970002e12ffb40096b32218003808005d100287880a00406c8000c168ae00008080247d00163080280d0980000e0801e0b03b734805e080be79008b6880900898f800200800d2d013828807209e4ac034209c7a0002e291e94009002dd2c00a20801d09027ae0801208009ef002de4801a08003cb033f088010026c5800600802dd300bb08803603ed9c001e080013dac8840808a0803d6f0003e48020680f8c005e083d99f000330802a13ee1c001e,
  0x801da70466d480380800971001d5c8040080101f00ca7480660adb680038079b58009a0803e8700ecac801a0b4dc0000c4efd78010e01b30400de080068573af90809c0800301008b8880222cff04001e0805c29000df8803c07f320009c082b9390000788014080115f01e8c08030080467900aea08028597b10001e080004f0538d4805431b93c00da0841a79000488823e0803e09029ab4829a0801b5907663880c603390c002008035d500526c80be080018508001df03b8810044080060d13146880100d558800b40804d6b00291080180802b7b0051c0804a0ac52c002808000a308000f174a3b5003e082b8af000c2080220823ff9000dec803e080a3c7000320804e080319f0006bc8010080010d3f039c803005ebe401b80800265024a4c802a0806d2b00ae40801008002f9007620802c08004c727e558806c07889000ac071da800aa0802531004aa4816e080003b11c218810e0805c7d0012d483423737a800b2,
  0x85d95900011880901e8158001e30ba64004e0802b4b008ab080060807f3900a45c805e0802fab088e1880ce08003b3013d3c820e934cb0000e0800737be3f24861c4f39440024080702700093c80420800805001cb080680824575000080802808013910065d080020800de701fa2c8084089f1a300002c80463c337800145d62f00064d285f8006e0e2d3c001e080011b069bf0801e01c9f40058087193900003c80440f4ef400480800cf1227af4803008001a301298c80220800b477b3648801202f634005a03c87000080800ab5017b00803c0800a6755eb9880a2080220911bfac81601811c4030c08003d1023904807a080061f78662880240807c670027b0800a9f6c6c002c03358c0040022d34039e0800e8f03cf6880220801591001344800c2b749c000808b7aff0000a48036052e50005a23a6c4002e026ee0000683ff3400620801bc5004cf080be,
  0x801541008964809208008f9008da08100024ae001b26b6fbc0180083ac7b00005c82c2090dca50000488134080753b004b708006050594000408002d70099e480500794fc000a5f24e8001a0844aef00013c800a0800017080022375d68100ae192bc4003e081c7fb000298802e083c4bb00003c837a090644b000028803a0804fcf001d64801e01e79800140800fe905a880800a082b0e100075c800c08000a305dd2c8012dd25f0000201d1140066022ca000060816a95000bfc805e08ad43d00001880240801af3001ad0806806ad8000940800d2b6a510885640801a510a8930800e15c37400221a61300054081f15900127880200a82ca9000008803a08068d1008f1c8056080059f0041d88028089a43300010880200977cf1000028807808003555ad7c880340759c0010256dc54000e080ff2b000560800608fa517000014801c0800d1303e94c8006720030003c0802ddf0babe8801412c2500024,
  0xb60844000e080861700078880160803ebd00288c805a20875800021a018c011a170bc0001c79a89800020800241021f64802203144001b82bdbf001f8080044f03a0a080a64fb1d4001808043c700f6b48074441b5c0054081f8c00100800373080079f00537d004810c14c000e13d6d800c608006fd01003c82760a4186500001080060800d2b02dd64804013a73c007e25cd28000608008150b67e4805a0803ff104b79880e635501c00ae036c2002580caf90002205dc6c0030080a9bb000d5c804808000ad2ad4f480060801e49009b70800610c11c0012080127303ee808042080179b02ae4c802408028d90107dc80c804451c000608008db0b7278800a0a9bb4009e062e28004608018a700126c801e0801f75001800805a12387c0084080094300fc6c80720802f750062a0801a7d44ac001e08001b102071080286bb3e0004e,
  0x80358d000f64803a093ab000200801d95000d70803c0800059080009d040df90004080016f73a250806c080002f0800191087cd900020828603000734810e797a8800240800359007850801c080097101cd58802008191710002a8807601f44c009c99a1ac000608c1e89000078801408094c300082080700801279005340803c039ca80074080033b04e920804202aa9c010827a54403240a1a8c0094085b9c003201f798001c080118300114080c80ba350009608005b3bd88cc816208021e503c4c080460ad032b00000c807e06fe5800060801cb7006654800e01bf100024080a9b1000fb881c8024838002808000f1080030504c339002acbc16c003c0800e7d028b0c806e2377c0012007d78000400801fa5037800803608000b39dbb04801e080546b003be8801808010bb16624880b402eec0003c1802e8006c08000bf1d32b080a80800d1f849d20826408024df096348805a18c2ac0018,
  0x32a17400b602684000723586ac045a0d2b280066a3974c00ea080130d3c9e588050020d8800420801b3101dd4480040800d2b007554803015036c00ba03f6a800a20e69c4001208063c5001020800cdd7318009631f77c009e080002f08000434b36a100fc928c18008a0253c40004080044f00cd44804e056c70003c080081517fa48806e309364015408004a90050dc81561128d800080806673000898801c080060d009900801408006fd014558800a2e0b84000e732448003c08021fb000790802e33b244007e26b368012c0bc28000260cedd4004e08037f30069c8816c08006bb031d40834e0ad3f4004e08003a1009708801807e4f800240a8bd0006e26d04400a003d5840018c810b4000262c2c0003609497c0042cacb70003002eb1000600800b5d0064308066,
  0x801949001f888070080010f0ef5088024119b8000a40803feb044a58803ca273c000600803be302f8008016080cdfd0012cc804208002810162f0800c352668000e080004903532480180800ec31d555c8046080047f007b60802c0800d2b0bd688808e767e5c0014080c9410020d4801007c5240014047dc4004e081a7fd00056080064f4d1c00dc08505b70002f482f4080002508000e9085d0500d406934c000a080022d00952883800800bcb0035a8801608007cd007a94801808008273ad76c80cc080b4650051fc802c913acc00520801a0501807880cc15e7f0001808062170024c0801408006bb00ace8805808001c908001f307ff0900260b2894002a08000df1c8a188078080690b001fb880460802531009bdc807a1f4c18002e08594f10002f480c80801b91015aac8222cc153800aeaf0844000608063410126408060080009708001670b0181001c081556f001c3880060e2bcc004e125d600006083c2ef00050480b4,
  0x73523801620805aa90003148052080002b0800049948901006c0801b3106ca6880980800e7100f5c8803c0237800066040fb4002a06aa200058087036f0000308062080082327bb7c801c02a924002a080003b05bc20800808905d50000d0815639146c04b0080b7050079cc806c21559c000409c1f2d00000c803008008ef05a384801e0800fa345823880480802b3d008da8809c7f6e00005a0804a0f0027e480920801a4d072788802e080006b080034703e01d006808002cf07a17c81fc080002f080008905daed409c3527c4000607e24000140a7a1b3000008800a0801d95000d2c80b40802ea300719480321ae8c8006c08022db00142080100800dc703e7c0802a26cf6400320800a49089648806c0804285001bb0800a773a3c0032083b3770000b8802454ead000400770d0018608018b306195c83c20803b45002da0821483a04800380215a8005a27140c001008015cd006564800e080fbb70001888018,
  0x28458009c08777430000c0800c08035090084a8802c081d50300017080061a9dd40052022260007e080526d00b28c80020801e950033e08030022940002e0800a9f341364803c080057770368c82c6081afa5001b2081bc9f4ad80018080c013001fa8804c349b600048080003d08001b132fcd100301240500018027f00000c0800359431bf88128080074bd92da88090095ca803a6b000ac008c08004c70120bc800c5e20f40034239fdc0002026710003070ebb0000a097bcc00063e493000240800737002568801e032b14006e991430000a8f80d40050024f3400dc023c7c005608006d93fefa880ae3fdeac02b0050a2400fc06b42400e40800fb3003414800801b314004e0800c07004a90800a085a185000054803e08030790285a08004080183516297880120800265044844803e083cf3b00005880401444f80128,
  0x80715d001038800e7fd6b4008e080003b080018d133801000e02c3a4000a080005902ddb0803801b9e000122040ec000608016d9048bf08018080145912a300800c0376b80018080040957d4a8801c0800011425280806c080089f0066a88008335bb80108080024100ef688118043bd801d6080388f005a1c8012102bd8012408000d30e8740849e282bdc00180816d7b0006e4801a0f6820001e0926b4000a08004550703b0801866fa200020075260001c08010f10201188002080741b0089e4810c0801e3d005ae4803e0460f000ea032074001801c5bc0040066a2c001a083d57f000058803408000470f9c90806e08001a501282c802208009710a1f7080a408036110041688034080132d2fb3e0803c0800097061698815c080091d040f50811cdbd3b8003c1bf2c0006a0801279092e5c806e0802531009f508276080d08500304482b608044d7000588807a055f7c0166,
  0x800cfb0bf11c800427aaac0032080085d03b480803a0c135c01b00803637041c4c805408010af0293dc808c080ca010008a480b808010c900249c806010000250800067336ffd005079ff3c002a08003e500426880540c0520006c0800a3106ad48822208061c90007cc8414080433701f77480460d311000560800d3f012cf4801807cd24000c28dfb40024bc8d9c000a0800dcd2ec200801808724bd0000308038080006d080017f1045a1003a3e7a2c002c080006108000830d0845003a0358e0008c08000356bca88800408a900001a0801bbf00274c80640806187008304801201e7e000020fbedc00040800355975dbc802408000ad080012501aff500180800f47003aec801805b494000e6cc0b000580823bab0010e08032081be6500071c809a0461880062222a6401180804633007fa482d6080260b0019388174d569c003f00aad60006608002b301b33c8050080195b001e8c805a080071f0044c08004,
  0x82325c0052028e480060081880500016880a801b348002020cb78004608005ad2099648012080187d017da8801a0810ab700280c83b2080006d67728080020a4ffc007603efd001e8080468b0034c0833a02f0f400260818e29000e00802a6f0224000a08009eb00355880500f6208004c080095f0360608002094927300001c80a80802159007f6c8096080008b0240e0801208006470039dc802208001af02d7988066080bcff002d548006083220001208001252508cc800e091a0dd000020800608061b502020c8004081857d000114805006a1cc002e036570004a022c6c004e08051cb001ea0825c6d3728009e02996c01f01ab1c403aea577100020080e02d000ad080580800593003c00805408003f50479b8804a04bca400640d359c002008655c300015480540800c0b0017cc80288138f40026093b2ff0000388060080794b00768880400814c59001de88026,
  0x80121d0012dc800402447400600800199029b2c80600802e79000d5c82c60801c45009d3080587e780000320809f2300e4a48034080008308001a31d3455000e05fa980072ad9d2c000a0f3ae0002c08000ad069ce8802a06bfcc003c14c80c000a212dd80074080127d16e40080b80827d4b000090804e08011f50197348062c1129002161b517c03a803c1f4000a0803acd06a860804e080bd8b002874800208000c7766100800a080658d001cd4801e08000a70185108018080009d08004bd02d481017002f42001c8807c5000667a57ec003403e22c001e080008b080016702bce100a80800b7b0541508014080433300ff28800c66d3d0001e0803703000964804670b468002483be000054080393d00049880500800d2d0036b8808e08042b501a31c806003c834000e080091d231640802212596400600276fc0006084915f0000f0801807d880003c0801d99002ef88026,
  0x8001a3c3c7e080b4084a7fb000288802c01a2a0004e50b43c008a080353300739080c409f7e25000018809008009a37c56188014097a305000020801808351170001d080105b281000ea08007cd4036bc80600804eb30022bc8068088424002408052c3005abc800c080032b00e02480a008019b503708c80082eb794006a09e470f000018818208164a10002e4820808000290ac92c803e4d720802f408056170002f0812c0808ed30021f8800416533000420806ca10004a480560c9160000430e1180054080103d0e6fd0800c0222480012121d4c002a080150b001f20803cc17868006208003f583f20481c80800a31001c3c802a08001330f3340800a08001cf5f0f64800c088b47700008480120802add003750800e0559940004257db4012608002bd0682808236021634005208135310000f080320817dfb000104801608028d90151e0800c3cb0e802e20804e850010ec8012060ea0000e,
  0x1baacc01b60c9938009c027a9000040802527000648804e080005908000d30a39bd00a809123c0128a55d1400060801bef00212080ac08003f50313988048080664d00a0f8806808003df0489f881aa60a1fc043202ea50004608001cd08005db0154a5002a080008308000e5029a91003008001f3059c70800e11ddc4000a0801a7d01e840804808044530466b080627f2f44005202bed8001e06f96c0060d1edf4008c0803373047cfc80760800599027a68803e036f74008408006830208e4800a080a5a9000930801a0802c6900790c80fa08004cd004e788018080281b00b2f8804e0807b2b00b2d4800e219160008211e704007e08002c50122a080e008025f90125e0827429ea8800b40bac90002608056d5000d84805a0802b8d0070d0802a5febec012a080183b01204880f2080013900e50c80be0497e802942484600030295680000208019db056a1c800608013c30793d08028,
  0xbecfdb00000480ba0801b7f06f838822648374404d66a46b0002849464000b6083f1f70003d4802a08004fd8d500081022dd3f400127053680054348670003a080043f0ac47c800c0801c330015e4808c080018d3cae9480120800293339fc880340800de56b7900800617b764002a026ca00048a958100032080259f011e34800c71239400e40e6dec00280800fad000fe4800808019b1022c0480349b8a940038080026905f6448034080011508001330259a500200803b030648648034080016104b39c810a08003712b0750803a08002770d8804807a0803c8900d5e882940800067080021d0c68e1021a0ee0bc02301d4e8c005208005811e83b8809e0801ac908ed54807cc3a92c00027888d0011243f2e4003617c9a0008c020ed800100ce058001801d958003230dae4001008008050381b4802a0800d01156c608012080359b01218c803806527c003c,
  0xb3fbab0000088078080485b002de8804c0a52d000360803c4004a542e30038a081bbd500032c816e08002650127a0811a809ccc000608fedd3000020802421fb9800420bd0c4003a109fe0003c21dc38001805185800d20802ed301adb480445d69340022080044f0346f880ec37da7000c001f790001208015671b416c801c08185870001bc80180806b7500039c801208004cd018240807208003b915e13c8018080046300716481941480940006da0c38001608008510215348168081eac90003fc80480296ac039e08003e50058d080b40ac33ad00000880fa080067f1846d481d00740d4000c454d5c002e0808321001a40802a53da44000c02a30c00382f60fc007808010af012d04800a080005905d2a0801e0835639000294804489d3dc0034080036d00d1c4800e01e5180022080050b010c74807201d07000780391800002,
  0x801f75000b8880bc080010701b0808018349510013ca0dc2801625e370403aa2620c0000a080147111fab4803e35ec900012080c3650007dc801e0802fed014e30806c0ad9080076513fe40050082211b0001848192080060d048b98807202792c001c24459c00ba303be8011022ed180012053564002e0800e9500a9988014a18c100040022ad000780831a390001808020021ac0008e027ffc000815c7b40052080229d005850808007f2b000285d85e000260801ecb01f09c84140342dc0030123e1400340d946400240bde7c00660ae51000ae0800b2947e85481261c5ee8004a0806c1900f31c8030a29284003408008f5b3fd2480301164e4021c1e003c00300814b850002c480b607a788003a02befc005c080011b080015d0bdbb50036476a50000608001a54b8df48036,
  0x80c1490008ac81706c6944015408005ab0bfed4825e43ddd802ee02118c00560800f470579e08094020868000c08328e10005a080140269a8002a080b7cb0002ec801c2ac45c0026a3d020004c8f3a7800264a7124004e8be020004008019c7003d20801808003fd080044f004051000205a6a400124480d80052080606b00774c80483d8774002405b32c00380800d132f28ec815c5ed86c00de080012506638886fc08024fb0298d080340953b8006e085281d000214802e0800e870c99f0804801e60000240800107076008800610000830f267c80260800c250305e0801c08015410036d880481efb88004416f99000280802ea3004ec08018080c5a1000d5080cc358c0800184ffcf8001ab369d400282a3324001e08a36cf000018802c08008dd3aacb080700800c4104d070800e10b35c00180996a4002403d7cc0022,
  0x80254b00219c80c20800fd30020c8800a24650400140801541000f4c8040ae672c000c53103c005008a582700001c80a0080bc2300026480080dcbd4000c07031c00240802c1700067c80128a45a000a20552bc00840851fc0030036d94000c14be7c008a8748f80016962b8c003e08007f70e6860803c0fd0280046d51c4408061bcef0000c2906f8005e125dfc00089097ac008e08000c5024c9080240802fe7000bb8803208017b90010cc801608d35c1000018801a151f2400420801999012e00801203994c001008a2ac001e0800095080031d05b381009c39f0d800900800b8d1a4fa88036080067f002304801408006cd00322c80fc0802e0300ff5c80040809df100c48c80540daf64001498b0cc0016080032908006f700478900d825f78800e0a72568005e73ec3c00661b13e0002640ec1c0034,
  0x8009c7062cec8046080015d019b00815c080021d019998806207925c003609439150000388012171eec0064080088301850480e67eaee00010080029500a2c080de17ab4c0206080ddab000238802808001670d98a8803c08006551e19b080020801697000ba480520882ccd0000a8807404a4e0004608030710005c4817c080094f0040048108141904004208029470071f8804c86a930035608551470000a48022054180000c0ece380042080020905b374800808000d302f144805208002e7616e30802c08051c10008f8801c0801a3f019c20803e0dab84001c079dac0042051dc8001a080006d1d0354801e080dc990030b880420c7aec007601b7c800e0081409900012880b20800185080028100f475015c38433c002c08322d900016c85da080008908001f302b7a1000e0817a370008a48030080002b08ff3c805a080f3c1000250804e0305fc003408002510604ec800c080064d0302c4808c2d2b3c0028,
  0x8015432aff6c801208001bb06e5f8804a04f4140024309be4003606e2f000c601fa54018a0803cc7000bd0805008035c3000e30811435405800b4082b0c900028082801795800002081ed3f0008cc803a080214f023a7881760b288c011e080042d159d20806208271a90005bc804008afad1000054805a096fd8001405d74000a6080043f23e53c80cc9bbefc001e08025970124e0803c08196ab0004c8803855e7d8001619f88400260800137d7bc40802812b85001080804511000720809208033cb0014d4807e08023290a39c081da0800d2d04c28c800607b10001e603ea4400f002cd9400760801b5507b3d880ba374904000e086a0ab0001888034202830004e9d6c5c002a0802f4b006180805a0801d870041dc801e0818b2900267080d29344dc005a0800bcb00421881d00826659000068802204407c002a080035f7cce0080e493b1180056,
  0x614180064080003d086100804a056ca4004e08ea51d000010808803d14000180810a83000270809826d160001e023c9c0364086edfd00006c8128083067100004c816e20fb3001860d453400f41aa03c00ce10000a3113120800608c68d500001480120262d00016a7d744001205a120002c079a98002a08006a103b38c800a03ff600024081de8d000078803c080004308000593f82210012080048b22f1ac8066080111531a3d080500e849000ca6da3c4000863d51c000453dcb4005408043f104577483f20800071080010f0229b9020e080166907548c81f4081e359001264803a0801dd71046a0807844e7d00044052be8000a0801d5d0dd61c80b608030bf013dd8801e080017b0a17a4801e0800b2d060dd080100800fa713959080060a441b100000c807e0826f8d000078801408046d3001d6080782abb10001c0800de503be08802a08016d3173784805c082809d0000bc8058,
  0x80bc8f001b4c805208012d1095da8808056e4c8058e080047f01a7d48418045d2c00140f3d640018080521b000bb4802a080019108002a100fa41000408c0799000018801804531800140a37e0002e48abcc000e0806157028fa880300802033173d88801625f674003c2a3e04006c032d0c004a0801349001d188018080711500d798804c08076b500a830801a0cb0fc000c0802d610255ec80760800ffd38ddf8801808005b3dd3b08803601e81c0054080139d0029dc809c11553c00fecf2300023a0800b110018dc83040800cf789b374802603008800a008b17390000488062080eccf000104804e080d0a3001cd8808407e3b0016001f47000b00806c5f0114d080a609b0dc100000c807e08017f501e9d8800808001df0bfae880060800de51cdf6c801008036e90114cc80120800445029d78802a080134f001a7c812608038e3001758805609f80bb00001480185080c4002268b1280020,
  0x80a1c500dc4881240800175056400805c0800305080050b006c89000c08001a54a869080060b7df40076206f28001e08154930001d4807809d6ec009c0801727000e1c8146080dac9000b688252080f7bb00286c80946d847401d408009591f5aa4802a9b178000140882df3000058801208000b3080011b0168dd000c1336c4000608003a903a490800a38a0b400380803a270005e4801c09bbd5b00000c8030080529301593c80a8350ea4000608003c712409880500b64280114074950014215fd2c05280800101012ce481ec08b4c40026080052f04388880520800f4f2771f480260828bcd000128802a15ae7c0012080075103fc7080060829f570004ac80340802af10ab324807808008a509f7a48020080785300058480840819bbf000acc803c08016af0b0a44801c06489c0008bd0bb400480dbfac0010041c64002408001c9008664802462cf64004a25375000c6080b855000d248024,
  0x6396b00052047f1c00061d8200029008013af11d8608060080028d00d8e0800c0828de1000248803a0837fc0054080551b00084c8024080a7bf000384807a081db7f0001f0804e08009230d0dcc80340814ad90003cc800608001b1013b60807e08f0c4005408004e10d499480200800ae51ae65480a209a438008408029830936b080e29c08c4002604b860046e080303b001b74801c0800d1f43560c80480826819000174800c0807f6100d794801a08000f109c13080c607a8540034083ce59000294802c083af670001e482045098e400fc0801d3f00ac54800a08014bd09c7b0804e080050b2aeb4480120459f00018082bdc30002a0800c0544f8007401d1a00004412b780006084006d00003c804e080618b0005708024085c8990000a8804a080c83900257c8130080285b063cfc803c0801bd901542c841c1181fc009a080158f0cc9308054080321d0922f88032080399b017044801e1bc4880060,
  0x5ea9cc0010b4caa4001408007cd0b4c14801c0813913000b4c80a8378f84001216b1c8001a05c07400048e7b44000e0bb6d0002e052d1c002a0800101011580806e08065390127b480a0026c64008c6433f400540801d75007f64817208010a3000e40840e081638b000b6481c8080023900e88c80f008013ff0461dc804a038660000a080023b0226ec8006080075101398080061aaaec003c0800517be1f64805002d22c004608003ad0097b0801e359dcc001407ec8c003c0d4e3400180597c400186f2c4400240bc92c001e0802e1f00575080063d28bc0042056680001219273400402991fc001a029dc800420c973e1000004803608033b901ead880220f312c015606d338002608003b30050e480300800a3906f0048036077ad000e20800503cb5d7c84d00800c8301207c80480332140006,
  0x3a24c00041dd2dc002a03c528005c0db5200106080013904a37c84408f63a400120802ee70036b0803008002871d87f080340800f4f03dab8806c08001eb080022d0515d1005c071b880036b45b84001808005291e37c4800c0a12fc00120207800066080d6d90023b4802287603000da08006530e7034823802432400e608378ad00028080a0080019104d940802c08a3b17000038803a08000e308001510e7dd5002a03036000260800dc7043f9c801e04fb88002802932800022039d40018527edc00220866095000030801a01cfdc0034080af0900aadc805a496380007a08037ab001834810008002cf02bc7480421e5ef803080802333001108811808047ed0027d880da98977c03f638a7b8000c080326f026f90805425c91800281d5ff80002b80d440034a5df2c0032080276b0005f880580779e8002a2db9ac0164,
  0x805117000438804a02aefc001e080d4b100194880240805111001130800a09a3bc01ca055fa803e208005271ecb4c806e08005cf3201e8801c0800eed14e4708014089bec700002880042e65c0001208001a337095c80202d281c001046a6f40032080a8d7002cd8805a07baac00185f66fc0064080201d0b247c804e4197f000800800125024c7080b4b9bfb80246081068d00295c80160800de50016508108080062f016fe080fe8b23640034080127d1cedbc8018258e94000608103e5001ec08012081dfd100048c804e123180000e08038c9001a6c8024080076107ac24807208094b50078e8818c0c83200130080086907b9c0816232c484012c08006b9057aa480780948f0d0000248006727cf8006c3c4d1000320815d630000ac8016bfafc0001e081b211000264802604a708000c4d4e60002e36225c000208300d10004c0800c04ec38005a,
  0x2a0bd000063a232400de0b82180048081d5870004c8802a08ab8950000848026080268f0006f880340802b69009ff0801a80a7dc0064081db070006cc80440284bc00340800b030573b4805c080160f0035b4808227bbc800d4080031300bf208018080149909fd90805208000470800095043fbd003008011c500761483a208399cb0004088014080041b9728808048083121f000050805408034010456e88394398be000e4080122b28b4f8819e04083c00080d2c1c004004bb6400240800089210084800e030038000a05138400320805dd30030508024cc4f48003608016eb00638c800a0800bc3153ac8806e08030a900721c80060e290000720803bd1001214800aa45cc8004a0ac67c00522d4470002c080079d00bfc88018080004918ce18802e132f8400860bdca0004c0803023000a088038086f38005e0800b9917022c8314080c65500113c802408010bb01162c8052,
  0x80116318b2c0802208098f500807c802a01afb8000c08018130085b08032116bb40084080808d00bc5480469cd72800360e36dc003608005bf07bb408012080004305df0c80140801237004894818a080224f0703e0836208001678bf75482bc0801b2f1ae10480860365c80024080483d042130804607560c004e3027d800320813ba900016c802e080f8710006a88024022560004804eab0001e16c0140048058d34011466957c001e081d3270001e0800e080060d6e57cc801ca83864007a0801b2304a6d8801e080024115533cc01e373f60003a0809f6100219c801a080189b001268801808280ab000158826a081cc4900008c82a002a08c006c0244dc01bc08cb84006008ee2a1000014818008014e700d24c80760814ab3002ec88012080332b017304803008024df02541c802a0800097050460800c047238000608122c90005ac8018062fc4000608221b10009008018,
  0x80684500284080c60801d69001d84803a41e7400032059204003608005f3060c1080e409c098002817fe9800080803a2b04cd388324082022b000080844a080232f01f604804203bbb8001008613a90000d8807203099c00420800641006660807e08026c904b5dc80366bf118004a027404000c080f115005e9c800408002cf00a2fc80540800aed0031d480780800c07a523c4800208188c5000578807c0800a310033f08012164b2c004208008ad01a86880140cef20000a08011d128d9ac802a180000b080002f182fb9002042a7d8008a080006108001332333550052052b0000a808007613844b08090094290001e2a5a0c00060b2728004e01cac4000e1ee390004c087b5800380c66f800cc0800b110780d082f8099f0001280818467001910813c08001511258688066b59644012e6caaf000cc082db29000178804c08024cd0895e08026d61194002a,
  0x8001a50fe9e081f20801f1b01abdc802a770708001808a389d000038805e069c8400fc0801aad0044dc80147202bc0036080018d013fd08004080d7ad000138800c08010730047108044104a080070080002f08001755ddb49008a080065b00845480140bef2bb0000048076080016108001bb04f381001e08020c500fa14801e080198103f5e8802c0800233012550802409b398004008478810000d8815c080130d0097b081b608000b308000df0358a50018080010108a234801803a2fc00149901dc000608009c70028908088100001f141ea085d624f47401324fcd10003c0823887000e88801403cf50001e0803a6d014e4c803048f584001864aefc002a08049ab0005b08004afc60800560810bb3000a1c801806a684002881446400c20801a4d05d388804c0802e5b000600802c0801f9703d1d8800c0807f390030d08006113014003c3c2e040046080013dbba5808084080004f0474a8800c08028f708df608050,
  0x68554c00c008093ef000224813c0804639018f5481c2080042527898881387100e8039208066f50003bc8012080082709ddb080604d82700036129e5c00305c254c00d20800097080029301f5e100161c40ac0012035bb0004408036590019a8801608003d100576c8012095c0c100001880a2080149f00d8cc804408048b900087480d603258000142808b8005a03c4ac004c08001d3016dac80ae08002ef0092d0805c080364f0050f8821606b464002203ca3801b8080143b0028b882c2603e0400240800d3f007c448164080112d00da8480040800c5b035eec80423000003cee8e88002082c5d90004dc803008005997531cc80180801d2300555480a608042cb006e28800208d00b700004c80700ea504009e080694f001648804c0f0a20015e03673c003408f7b4000e0870200010080006108000f111a30100a8130e90009c0800a6f00e238811c6baec0007e0a77dc02b2,
  0x4111980056080630d024bd48484080f2bd000bf480540800af309f74480540800c2f001cbc813815df74017c08002c501f70c80dc02d6540012080298f0018308024196fc80026021d2400580454d40008080998500730c807c2e8d5c001a080022d080035f008ab10084080181308e9188004037b60000804fbb00046080299b0008c4805a2aba300038d32b2000d20800241399f64802e080055101f020812208191403821d68c8018825e598023e09cb11300000c8056085a53b0000e08046089e83900005480260801de10035f8801e127e5c001e08007b5011950803a08004eb004ca48008d6b52c0070080e129003714801203f0a800680b5b3f1000008800a26d0fc000802e3c4005a19bfe0001604b2dc00500ccf7c00dc0fab6c00600804a6b001ddc80180f948c00120802e0707933880d40abda0001e081d41700029c8030,
  0x812469001aa4814e029cb8026a1793f403fc08034690058ec803e0671f0007631e2ac00620800a63032d2080040665280096080013d05711480127815a8004408000a308000a7b383010036080037701f7bc800608002bd006748801e0801c4b131fb4801808831d100007c810e08001eb38da0080303123a0000c321bd80010080052f035fe8804ed12ddc006e080da7b00047080284ecae0001e0800b572458bc802401c734005605aeb0001c0804b85019e1880682c7268039608015c511c344851408214cf00012c800c76f704001e4a4540000808000830a3930800a08009f7058ee4800208004bd081458803417c0d000f84459c0007608001e702a0e4802c080083f042814801e41fa400094080044500eb988006164f1c0006081a80004e08086cf00054c8012080121f05f6408008cb1530005408038050091b8801008065a1001728804a0800c5b00250c802e,
  0x8000bfc184ec8042080bf5f00a278804e08009491005e480841190dc0024080042500a5b4802c080e747000afc800a03ed90000e0826239000074804c08011472cc10c806c080748901452c8026064a78006c05dd60000602bb1c004041b7c4001808000c108002cf0599dd001a2280b000d208601a50002148004082fa5b00084c8006080017508001af019f39002a0800ec30537b48068080017b01de5481321bad500280751a70043a0809257001f6482b804f6fc0006a990000028164eb000ae080010703e76c80140c9ea3d000004802208004e1003018800808002e72ebf588046080006d0a5bf4800808029690046ac802204ae080008080055d01f9788004204420001283b9140066201090000e08001c1093b6c8028080269f00f48c8018080025104302c801a0c4a200004080220911dd68800c0705000006080030502835c801e0800fb5006a688050080358100c878803a0abbf4d00000c8098,
  0x8003a900b17880180800223008538807e08005d53e160c8108080071300447c805a475db800860802653007414802a080105100222880ae8a7684002a1090280040080002f080024b072af9009c0800295043ad0806e080220f034274803c080015106d2a4802a0805209000958801608011632ef16481d630b2700468080102b02f9808024080011b01f4f8802808007737ce4c880182dd128001e08003b9026a9c8050023bfc003a030318003c02a5d0006c0800d790587888014080019913d110801608003b3145f8c801408004c727ba6480dc080035b0366b4808a0800cb90035d0803602115c005c099574002e080bbed0040b0808c90d058000a080077909a95c805c6b98e40124da3ab4006e5d276800060211c4000c0818365000134809629ba9802c20f626402fc1b674c01c0080e28700029480260f89b0000a08013811fd49c800e3f3f80006008009070b2640800a,
  0x80552700fb74805a0800e571cda10807c08006cd00d128801a08013370017cc803c0801223001d14800408015c50059f4800208012d101a0e0802a06196c004603ac80000208013f9000bb480580804289002ed4801a08154d30004a880040800557172c50803007a49000d40800d0f00f53880460804bf1005994803e21308000762d83c400b0086f0c0334081a30500024c82ae6bd250007c08021c703c4c88014082df00054080cbb900078880c6465e2400302dd48400d839ae44008805328c00120802681000d08801e0804a030009fc80182813ac006208027770966b8803c0800f1703269080180884e93000100803a080024b02f604808a0800b570e5f38803c08000130e7900800c08f418000cb25bd001c24aeb6c00508e73ec0150083ef4500008c819c08000f100ecac834408018c11eb03c8040099144001408018b300191c80421000025080005366682100227ea1ac002a,
  0x8002a508004ff007569002e080131904e9b4809e08108950002208006082c0c30000ac804c0db084004e436e60009e0800097d8c85480ee6dc2a800ea10b6e402280802a1d04706480f80c5804037608059e30156488090a39ae800063b9b2c006808005cb75229c80305978240022080534700394880380d60d8000c692e6000b264f014002608035bf000530803c081800d0000f88042023ee400460879dad0001088042080004f077664801e11c1780008891de800780806e1501e65880540800359083500802a08020b9001aec800a08001cd7a6a1880560801e4f0562fc804e08032ed01cfd0800c064438003a202c14010408029030ac744804c80646c009208010910e6f0080dc08000a35ac288840e08000b50664bc80fe08004fd6feb30810c08069e500232880840801a2f0056d0801208014e300477c80360800515022c80801a080b5ab00b374803c8ad6e400522c6a3000b6,
  0x80036d004f98800c07260000503ba56001440263d802b21b9394002487dc6400482370c400762206500018a909800024080023b71905880c04d224800080811a1f000118802262a95400084eac34001c080006b08000e5074cad00140837da500026c80220eaed000ae08005d50071c4801e08005e70d1418806e0808baf01418c811e08000531a3400814a2b2ef4016e03fb100078073aa000140800eed00d5e8800c033fa00060080096bd046608048c3983000700800647736fb084c4080d40f001d48811e0801f75006b04802c0807ced00182c80b232feb0002004b2b0002810000b30ca7a08038231550000c08003df2a71c88004080015db126d080960822913000f84800e080eab3000b78802e03ef04004a1d6ff8002a08016eb0052e480c0554b84000a0e0eb00026075d3c002808000bf03c6cc802608000b3080023b05bf890168,
  0xb2bc00008044cf0001c0805111016f98804808004250106f88014080008924b6c0800408080950038e8805469f21000fc0800c310c76c8801e27aa4c0072080033b0800419011749006c0800859003960801a080006b40619c80720fabf8000c0966b0001e0800e350017b484e608006b90027e883480800a991041e880660810651001324801e08007e104df3080160800eb1003594803e0fed68003a0800119133be480065ce5a8005a080a74d009264802c0804a8f00ade4806406dadc000c080034700870c8042065ec800140226f0000c081ca0300056880e208016bd001c1480a2080240b0fde30800c18da88000c080635f000240805608003a900cb0c80844ae33c0030080020901688c8004080b0bf0016a4800e2ad9a8008408000e308000e5049701003c080010d666ef881660800e750156cc8038af58cc000a08382ab0005e88018081e9a9001a5880140bbba00016081f10f0005dc803001d28c001e,
  0x2f79c000ccd4604001e0815797000150806e0800223031edc800c08003a1386b548042081a9f90002f880be044304001e1e3a2000720dd6dc003008004ff008cf481ac08001f70fa5648022080031d129900802c080033b08005810078e9004c0800b6f6f9c9080362cc72404be169958004608b7fb5000024801a080c56b002248801e02b4d401a80800c730c93cc813e08014d530d4a08002035aec005a080259d057b08801c08002f90095108014a9c5b80028236ec8000208430930003f480660800dbd265d98806408037490043e0805608059450012d48022080ebed0004508068cea7a0012408006530032288012080086944acfc80143d52a40006080011b00ec0080b408002931bf35880b40bf99002fe08024f700099c834a48086000240803d1b006578808223187c00fe040b88000c39d84000062197c40048080060d0410cc8010085016500008480b6088174b00002880ac,
  0x800727054690805a12ce040018127bfc007e08000ef080028708b591000e2c9404016805768c0010080035bd6ebac80501d2bdc00100801ddb005394800608004a9c58c0880180803ee1021198804a0804d83009b24802a084da00022082405b000324803c08000e513fa7c80720f97800072021edc001e081b72d0003608032080002f0a7e9480760816d2f0000f081920811bc900240c806e080f2a7004130801c080005312acc8809608002c50210fc800e09367ff00001080cc0ed218005a0e09b4019c0800fd30085d4817a030f7802b20805f6500be4480322b32b00090080013715107080162efb3c001e08000679559c88044090a82b000040802a0b36e4021c080222b001034801c0801d1b04f4f48044048d3c0102096793f000010805a1d431c0082083fa3f0004f8805c0e49800028129990005a08007cd0100a4803e080177b001d0080a20800a6100d43c815008012b9000f6480dc,
  0xa33890008408005d5c82308805608005a7004f24801c084ba09000324800c08006410e9d548014081064500033480124a0000002208000f14b69fc800c1b13bc00902289fc004a080036d08003770220d10028473d6000380a8650002a06f4b400160802b6f00d7d0801e95e17c00a878902401a40936fc01ce0810271005ac080aa08001f340c21481063f7260017a081895f001aac809e17c7d000ea08002a500b7c4804c04e35400129b99a000182501100026096cdd100001480d008025b10079d4809239c86000ba080cce9000f8c805a042298001e0800b3f003dcc800408e0345000024801402491c001208001c903c24880a60804cf30003e480380372d40072281e88007008000952d421880721b1884007403613c02ca08001e700a498830a0c04d4010a0800c5b0376608048084710500005080a80394c00016a362cc0012,
  0x8004eb00e9ac80360803c1f024e88800608002f91825a48014080963d000d8480180801acf0c5ee48006057f08006408011e7001c20801208182470009b4800e3c9da00084641b1800180802f6f0272c8804608020e7001e6c81b82087840310080091d663d2c813e080006123c2b0800c082c5eb0002288006080040700888c801a080568900b968813c0800059080051102ae41004e036b04016e456b28003208024cd0bc9fc801208000b508003a10764c1003010e320002208008e9009dec800e0800115014600804202a05c008208003d114b5a8800ed4287c0052080d7570009d8801ea7d3fc008a66e538002c080001347d070806c0801fd3000988803c0800581018740802802553000725d0a74015202034805821b9d0401aa0805273024350800c2a393800b208000ef080011b1e0115003c0801655000d2c807808012c1010404800c08005e700ae9c803208546bf00019080400cbcd0000e2c5f840022,
  0x80166900e6e48054080094f05dac4800c0801bc517056c805440006c0084527efc0046082ffd100052880aa080015b08008e900a565002a08020ab00d8508120c3541001ce08005bf55483c801e080d171004e58801002338800245ea2b00032c83dac0082080032b009e88809e082b45700040c801c08005651a8d1c8030176d0c00180800a75001584804e0264a80054260220007810eb1001e62561c4006604b1f8001408004bd004390801633dc5c005013948c002207afa00096060ffc009c035fdc017a2b13880002080025701177c807e297818008a08023530012a48190048534000208297b5000230808463df8800060adcd4008e080028708f8e08036080044901104c8134024a84011a0800fb51d955881980802969043a7881540803ab7002880802a03f7d400240805585007e5480180812a2d001c2c810408002ab00829481b4,
  0x429b4001e08007d30811c88036081666d0005c480786da85c0044087d5f900011c80340da844000e0258d0000a08070ab01311c8002a7492800220893c4003c083a2d30006e4801e08028c1025a40803610ed8c00060e3dd80006080690100cbac801e0800419313800808a0800071051a5c80246c3b64000801d324005a08402000de0c32aff000004801808004eb00300480040572940026080009508004a902c0610034080022d224988802608036110030d48046313da00012080582b02199c80060bbdd000540801bbf095148804208258a300008480540a4aa1500000c800c080586d00567c80540e1a2c009e080183700896081cc082a34d00079881ec0800fd30028b080300807d4d004890819218279c03140800f310026bc802a08000f1d03670804c0801b550045d8801e52c164003e035720004202ba8c00100fa5840036a63e9000480800883001e008026,
  0x18bea002b008006f7003c0080e608037f1034b5c801608adbc1000018802008021f1024a488004023c40007e080244d00212480140800371220bf480060802303073a50803608007c301990c8022080181d012ae080d408018d9002d28800a0800335a5182480c2059620020e0639fc0252080019100ff60808608013f9002a5c80ca0657c0002c080a5e900ba288012baa51c019cb4668401bc08000a302e6d4809802e07c00481c4c8c000a0363c000080800b7b0fb63080163a99ec00141fd2b40016080bf7100021080ce0800a63005fb4801c08006a362edac804a08234c70009f8802808007090027a8800808a9d330000c8803c08002d7080033d0115d100340a1e68007807f18800c00800a8504de38802609724c00100800ddb03bd3c805614548000ba02fa1c00940801795064f748092c16cc0016e0800119889eec841408de00700001c80040df9a4020008424c100026c80a0,
  0x8008510067c8801208004c1012c3c806625b52800c0081c4a70000a88030812fe800240800a993a62c08020080127300aa00803619fb940012c7ab30004602130c00a8a7001c00ea0803a670158408060080001f07cb0082760ea81c019408031db01de94800602eae0003605c4140046daa34800241c47600014028078004e0a0964039008009a3834f1480c608002951621308022080c46f000c3c8026081540100136080160a7eb9d00000c8078080038f006d8c801a01dc50001e724fe40016080624100aed880de0801a0500b5bc80269ebe200040080016702a7e0808a08014b1063fe48488428e94001665d450001a080062b0b58ec80126258e8000a0829dcd00009c8020080029301e2bc801607003800440820dbb001090802208021dd00ff548024080018500f03c805408002f5009da480ba082625d00007880261545d4002425666c008a,
  0x80122b0218c4802a08000c117806880300800cf7002cb8802c080040f00ade080c0069b60013e080202d0e38cc80e40800e95011cec82c84f70c40228080020b1b480c80e02d87bc00f4308afc008c08064db000304805a08007c3034ac8800c08009eb03e510800a0ba02400180800d1f00de9c80d832574c00140807fcd00752c803602a338005406ce00001e023b6c004c19992c002401adb4002c35af040028087df2f000174805408006f70ac614805667b0e800341eca80026c080c401008b88810e080dbcb0001f4868a1325980018025028001e0f8bb40016080029300ea6080780801f1b001950803608008ad001ecc81760899bb70000f880f008006f7009338801e08001eb192c5c80040801c09002fac804e35c4d8000e7c256c0022080348104cf9880060804919000aec801243354800420801459003594801a080095f003490800401eb880018,
  0x82a328000c03f570008408551e300004880324d9bfc003a299af001940800b6f01b898807e0820c210001048022085d6f5000108802c080195b0b8e5080340800ffb3e63b880025a496c004e0f42b8019e080353b0063bc80dc04506c01ca08f45910000408064080018d189b58806605e5e4000e0828f630001d08006022da40004080e39f002afc80180813f490009cc80125011f8007208028130722dc808049164401420e9dc000560800fd90029548252058310009a43de2c00aa092efff0000388066080028700e7a480700284ac00480cdcd4001a08063710120e88130080081501c2d8800e04f0b4003408ba61f00003c8014080033506f734803a0802ea5000a68811a08013370141cc80daabd0f0015a5803ec00240801cc9000bf4806e0803b81060a18809008012af00212880603d11e800360369c4002808147dd00357c800608000e308000ef6a18510012,
  0x1fe3c011656731001e4034f6800f808000fb046208801c02ffa0001ab39d9400540802a1304858480881f8bf4001e0800be99fa368808c0805855002360803c080916700ab5880b2080025917c844803e03521800c40800175080026b00bf41020c038cd8019610bd14010e0804df9000d20806808001f308003a90112f1001c080069d0042a8809208d594f00004c802a5d52a0003c0800851033478804e080399b0005fc800408003c7cc33e4800c082157d00018c8008080006b0d140480280e52fc004203b83800fc080061f006f90813a073844019e08173210014208082639d14014408015431f4f3480440a21fc004808004bd18034c804669b5b0001a0800fd104efec8064032ae4004aa8716002641b3f5801f23ddc840066080060d061d08804e1162e4001c08002e303456c803608123fb0002888006086583900003c802c29e06c0022080003d0d9500803c,
  0x837d7d0003c881e0080dfd50003b8800408000ef5d9600802a0d368c001e01f2f000ae1b00840002080112d0b153080220ac878100000c80181d86bc004a0800281080071f00adc9003416c020001204bf240014083876d0000a4801c08057230096b4801e080004908001df03f2a100020821bff00011c8010080cb650003e4802c0296cc001c08000e513b99c8018080095f09062480da1d006800580813dcf0037c8801e0abd740012080038b00d9c88068080079f3af9d880160800ae500a37480d804dcc4005c093a66b00002c8012082a1db000410801808001916d3780803c08008ad0cde588010080001f08004490afde90032080060d010cac800c22b7cc00960802f4100fa4080a031c50001c80800047422730840a01c9040028080014b0f89648030bfeb54005003d504004802d54400483f2374002822a43c012817393c000a0800059029bf88002082f81f00013480060800e6b0016d88016,
  0x8012310019688048063cd800320800e170f8f8c803c080882100e8b480780844cf900050c80360800be901a5008048080232900163080640ed4680014585980003608020ab000994800608000f1030f98801e0800bfb004d44814408003590c130c80180c0f3400a20801feb000910803a0800cf104050c8050080bcd50004dc804824c4e4005215f588001e0815263000e348002064dc80022747dec000c08002b308ae1c80683b242c00ee08000b5dd0ac081beca378401f808196ed000214826e089a2a1000048814008015c1003128810808009230043b880340802f45001e008014080031d013fd880340800083080024104c5f1401e2b518c009608a6bbf000018807808b68d9000048800c791100000608005bf6cd554802610fb2800160801bbf001be4800e19d0e0001208042b5000f2c807601b0300050202b500028155d600018080006b08ea7080500801fa5017710833008007d37f1b1083b4,
  0x3198c0056bdbac8002808009a900afc8801e085490100003c807a08003972cf9788030080169f00458880a208441410001dc812a72c270008c0c4ec8021642fd1c011403ea9400cc0802da9000cac804cd7409c0048081215d0011dc80061991b8005085ca9800341648b0004e086bde500002480ea08049ab006c008074080010100e878846608001b10234e4802c08078950023bc80066bbf78006401e660003c9c4188001e06854400244c14cc0002080048b049720803c061d480016093392d000024806e0804c3300a2a080220923587000024820405d4a4000608006110047b8802618952c00360824a490005b0803408003fb0b77f8801e08013ff05223c80140a56ac001e3a0a08002e0800a2107209c804e08eab75000030800c0803071096618846e08007c30030cc81c2080167500bf88800605c88c003255a25800280806ef90126d88048,
  0x1025c400142a239c001801edcc005208000a70483308038088f40009a049b5400120800337010728800206e3bc001c01fd3400501aec6400160f3720005a08054a900503480440cbd7d5000004803c5a0f7c0046080017b39156080b6080002f3036a4801e08055070116d8806c52f5e00006454bbc00160ad0e800c202cbfc002e080160906ad88813808007130040c882c40c189002a60821ce500009c823a3bf3100042127efc000e08002a107cf90805a0801aff02505480d6230610000c09304800260e97ec0006080ab9d000160808810f7d0001a08003fd01421c8012076b580036030c1c000c0800e570099048012c5261000303baa100040c67e300026b387b400340801b6504212c813e080157f1a0340829008094a500b020800c080033d0303b8803a080019904dd24802c081d34b00082c8034,
  0x5dd3ec037e0800a6f02bf8080b409a788004a0ba7dc1000004800a230c70001e0801145053f048042449cd0000e080277f005ecc801804f96c004204bb600054080026b03fc58801c13ce000002216dac0028080085d0047ac80269473200036174a04003a17388004920609540078081c637000444807a1a4db8000674a89c001249abe8000601e25c003608321001ec743218022069a4e800a408017330016f08034ccc5b8005c93c5f0000a08000716de2948050068cfc002e080016700b340801408057ef0007e8800408017f5030030802a080532300033c803c080051503f4d4809026ff7c00661157880002080010705dc1c800c0e8a24004c080042709c39c803e08006a30180b8809c02b0300220d61fd001e255ef0402bc0aaf0402de19f3d8002e02e5e40018,
  0x8004cd03ec00809408035090077b880141e295000300817419002d5080782aa4e000720820755000e3c805e080087187e9408150022fe0004a047f4400180800d2d29bccc80640803ee100051c80020801d6310acf080121c798c001007c7dc001a08050ed00c4288024080146f0034d08030081f8910000b0807204a774004803cb240666080ed2f0005b0824406ee68003e09add4001054342c002c1c501c000410ff5c002a046cf8003c08006df002b20806205c6bc0088115f5c00380800aab0038cc80a20806f6101f678803a033a2c0018123ec400300800b7b0a3074800802a1ac001c08000bf08001f303789d0002080017b00d9a8800a26a264000e0802c2f003478801e08001a5103d5c8004080c455000174802c0806f11001f8480a808043eb025db480460448e0007808003a10a497081560800d030e099482f0c29a0400900806f9b01807c8124,
  0x80006d09c87c803c0809e170015fc80627a222800460804021000ad480300801297004614803208007b53eda28803c0800455056ea081c64b1ca400bc694e1c000c0812ce5000bb480b808008cb02fd0c865608132e9000c08801c0800449b8767080362c02bc000c08064f90005f480260803659030e608006088fda3000074801008008e100207c802603f3e8004808051a3000478803008006850025288052080004908001b704964500262a8f6800a004ad78000c13a8b0003c081f42f000a98809009dec63000018800eb90eb4003a45f3a80048036198001a080089f0132d48024081560100011c8042681f2800185fde4800040803ae5001200800c08002a50151f8803e0802e1f00446c8166d37ca002fa81852c01ce70101002f408007cf02992880360984fd3000024801a446588004e01a6d400220a5288000c08009052ad890802c080110500434880280800e9501ab388074,
  0x80082709318880c4033ae000360801271027c9c8024a2bcdc002aa7896801a46d0ef004fe08003ad05ca6c8012082b9f9000150803e08019490a95748066488818002408054df031fa0800c2553c8000c080005308001af407fb1001e293504001605b3f8002c0829011000130807801aa8001ae09281eb00002480a207cce000022363e4003a08001250602e8803e161ef40070080020b0800577013d65000e76765000040526c8002008000835253e88012080246b0028e4800c080026505c0cc80424b7198006603a8dc002e1ee640003285f97c009c42fca4007c080b8a500231c802008004ff00b5f483f608000df1f0000801008001e7010c208086080309500e764807e0800a9300a8988040082e1800260800757024cbc8030080b1f5000424801c0800bc3ae76a480180d3f44000608015290039488078090628b000018801a1d5bbc00960a13780082,
  0x802aeb0257ec815408013af011db480aa080351700131082380800d81128a0081da04802400025a19a800600802cdb0006b8805402fde00036081619b000374806a08006cd04152080d20808bd9001bcc80ae08251dd00006080e605fc5400fc156ae4007c08007bb00342c803c137ba400262ee7a0004c0806efb00d1b8800e04a674005a06a3a800064bf43c0018100000da7bb34803c47311c001c8e290c0018082fb3d0000548056091eb000580802cef001d4080ec08009710118d883600818697001538803c0802f05002e10800a08008db44088c800c04c374008c0801ecb003764819e2b123000240800c310021e8801c0826251000bd080140801e4f0576b8805a080254b0009a4801e08028ed00e4288028087e607000048808406b1c0001408003a1033ec8803a080797300087c801e08002930371588048b43d68001282f9d4005c0801a2d0b67c4810c08035bd00395481be,
  0x845de4004a08020b905485081300d96b00056201a2400a227556003f008001cf00808082700804e9b005a2080101d3280001a081c8c5000e8c80040806b8900c3cc800e02f49800520804e190287048018111b64002a08013eb00960080480801ab10ed51080aa0c760c00100800ce503626480060830c070005708030080048b2cf43080480dd1000026080d643000d0480e4080394d002cec80fc0dfa54004cc181d4002a080a07900d908801e0ab2ac00a808001370236c4800e084fa0003c4f8b08001036a96800ea0ec45400660800233049998803808000fb069cf8800a0819c5b0001a4800c080ca07001f74822408250090010f480ae08001fd0e9e8881300803eff0039d88018080031d08005d100a54900060800eb72804f48048080aa15000384805c08024fb01bf048028080064902265c80e408026d50320dc801e0800de705997080aa083715d0001cc801c08020630384cc800e0828b2f000308804e,
  0x800287005d548006284748001e02e8cc001808000e928527c8020433dec00400804be3041a9c805c080204d00760c8070080425502436c8008179c9c009a027750001e4d30c4003c14964c000e080850d000d00802a03898c002208003d12b8318804e0894e430000cc80a20804fff01cc08809008003df22ee888438080060700253883180811563003e5881920800f43001614802a127a700024080062321c258800e16e074001e080006d3ab4f0c04e080d8ad003074802e0ac2a8002abb32e4000208198af0005e0802a0b21cc008a08135cd001058800640187c0042050768002408013d505d3e0803401d4d800140a1d50003c0808803000ec88142069804003207adb000ae0aa084000aa83e4000028d485c0028a7880c00c8080dcd300026c8052080169f00a818808055674801cc08012cd02b3e08050080002b438a00805e,
  0x28710009c080009501f5d8800e33518c000a0800125041d188060081f733000c18812808014cb00177880be080064d00b8a4801408a42f3000044806046b0f400760800f4d002838801acde92c05380800a610ff0b4805c051ea4017a06c9f8002a20143400460801bd100d698802a415a1c00180802135016374803c199314003c0803cb500513c80e608098fb00f6e8813808035d500fed8801c0800125080015103dc51002047ecd0001c198a68002a2afabc001811274c000eac8c6800340805ebb002850804808000d30129608006080042d006dd4805c080db2500418c801208af56b0000588004080062b00e8b0802008104b30001f08010080006709cf908044355918001e0805cc3014084804681ae00005608001f30212cc80a0080a88f00ba9c84f4080058fa522dc81b608040db005140807c0800b890019388086087c74014480db14001208010a30b36508012080279d044c0c8004,
  0x80102500164480021a25c80024080033b011aa0805e048dbc000805198c001c080144d1850f48048080cb7100029480262d25c0007e080227511c794803a08008c30243f084a497795800aa60e71c00760532980032076f5400ca08010f1148e3080a87b1f80011408ba51500001880183b3dd800b6095dbc002a0a2c84300000880466a99bc011a07ad18005009a34800103a1ad8000829e1d800240802285007250806008019fd00a91080460bd024005c08c27d900005c80060806bef006380800c0800355083978803608013c30041cc80ae0803a150012a080fa08009ef0a356c802c05034400f6080e84f000458806a096387100000c804e080727f0001f883980802221004e3880be3ccbdc002608001eb0b9f0081bc2ae4380118080c149001a2880181c81c80068080025704a7588024080199300e170800408007518277188014080191b01a7a08028,
  0x8001f700e088804a080810d004294809058e82c004208025cf00304080720802c3906a35480b808000970977dc81345cd58c04e408053f50033b48110075a5400460801e250bb3b0808a7e612c002a487b4800320835640136082d2050002b880080803d2d017f78802e0807a2301166480421572d80036080341b005dcc804a08023f3000a188010090593b000048801e1c424400980801337002c748048c56114001c08160f1001374800e01c5f8008a0da4a4002a0801a7b0235d080400800b1101c830801a083844f0000ac801008002ef35e1ac800226f57800309ab668000c0801d390019c0801c78c91800e0080006b027d1881660303fc021c0803fe90073a482000de17c00c60e2d6802aa07ed5c00aa080221b0027d0806c07eda800a00803a03035838802610adc400160802329009f0080240907f800147e3d1000280809343000240802a,
  0x80026b080034701fb810072097a3c0018080cbdd00286c80362b97000150039ca0008808000f105667080680802a650068808046080363505201480202bf9e40094080134900a8248110081b80300015480cc08007db006c1c81c001a3640110080434f002984814401e59c01c8d4779400060801459020cb08106080002907c764804208009050040808090c07f20006e04eaf4008a0800805003e3080040800be17c2eb880140800c5b0192408022080006d08f51480200800de701c7148004080122900195c80300800d8708570480120800a1305b590809603ac8c01c416534c006008143d700036484d2025c08004285674c0054080bd4f0001d480086b6354001c10d9f400600552fc01e6080653900034880800806f2f00b3c88024090950009c033a18001e0800c770083cc805e020d60006c34cd2800300a84080030080012501ed6880067b55a40042,
  0x8015110526f480641fe63c010a0f2140000c081893d0007a8802a083eaf5000284802a0801da701ca80801873b19000480800727037b40807c0808cb10002e88092080017f080074b011d6500b809cb10700000c80ce0802e9705633882d408006f7344fd082b8080018d0800305025f81008403cd0800241337d0004a8244a4004c0812ab70045fc804a01ecb0003408030df00d0c8802c0806b410017f0800c087239b000028803608f97b700001c80640803001022464802c11cb0c005e081c2e50003f0801e039024023a0800d850e1f6080568ae50c0054080011b00d72480120800529003188802a08033ad00ae7c806a08016bd006c0080b60385f401a208003cb003e10807e08b903b00009c80c608004a3024198801a0800c7300577480481f3de4003002fadc001e08025f906eb2880422c416c00180b612c000c08008e918dd8c80340803217000b3480243ce82c00742dbecc002808000df235824801a,
  0x3f96005e44119e800480817e4f000148801208012b9009c4480160800eb909e328802c08027af014fe08018080051709d8b0805808002771af04080da171f5c002a0800bb949bd5880228da3a400860844e750000b8801e08054d1003fdc80be071190001403b1e800240801a4d1c0dc0806a01a25c002608016cf0031a08016bb920c0018080019903f63c8006700008000e08019c707ef14800a0800f1700c858803208007cf0e497c80300815d690003dc80ee0800f5300151880209340d800e8080010116f7588504080022d08b9b080f608411af0000cc801a0805b19004e70806c189788009a081ee950003e4815c08077f300021c810e080000d791fd080120961b43000024807a08016752e3088800c07cea0000c2a1bb8000a0800eb70084fc80083da83c0030080144d2abb9c80300800137063e9c800614946800960802f8100a3f4800602b16000520832d55000264804808040db0035948008,
  0x5094c00264b7f8800701c75c8002011a9e8006c0802e0700c9e080529d5114001a081a47f0001588036029e84007808008dd01012c80060804b49000920800604228c001809018bd000034802a08004c10a02d0805208000c50f167480080802c87001cac801c0268bc0038080050902755c801e085e84f000058800408060ad002cd080540e39580008081b6d3000fc8801c01b480003808f0379000010809aa4247c078c080025702fdb480c608035810100c8803e2f060c0040080042d3ed75c8032054118005a0804021002b3c802434d2940052020118003e030464001039795c001420227c002a0804285013960808e080023308002f5031a6500300800d3d028b248014084bea500004c803ccd7cbc004604c578000834f8c800720800611016694802808024d90277d480867ad1a800182be488000601b41c002a14df98007c,
  0x80037707a328800219711c001c2c7414005a0a49e8004808000970bed888002080c06500a22c8060080009508000e303cdfd000a0b1b70007208005d18e32b48056080139d006040809a0801c4b0261fc81aa03112800320fd19c021a7499a0015e0801e6d000b84846608ef891000048802c080474b00de4080180802851000970802a0806f83009c34808831f8e400127ea7b8003c08000e30279f0801a0b4784001e724ea0005425f43800967910b400100806a3d0022bc802408006653d0824800c8d61440062dbb7f8005410ed60003a0883edf000024801408009e3001d54801c0846f8d00003c800e080b435002870808a08b027900002c813c5a1d3400060b3ce8004208048ef00099c805a021de006e408000530800065032ce9410e080f2ef000174802609802b10000108028026be000620eca7c004602c970005a080006508000b30283d50026789c100016,
  0x8000ef080021d0cefa5001c09b375b00000c805608000c50342d0832a05167405040800ae5831dfc800439fec4002a080033b00aa588006be79f40048081b9eb00015c803c0800281117924800c4977cc0006088c200014080a5970089a8801c661e0000360801b6b0011c4803e2e127800fa0800e5901245c804a3e6f90001008006a10032108018413f4000022fa9a40022020988009e08000d308000df088c7d001e08798000482e0a5000a6080151100297c80f2228c40005808582290000f080262f9a6400d60801499008dd8802019bf28065a02d104008e4c8f48001e0800071403f148006234fc0001a20389c001208019a302c33880340800a219f3f0080a808006d900c9f08030080144501077080180812bd100012080d8080a0bd0046508032084ceb300006480280e748c000e080236b000b20801e0800dd5598ba480367e7e6800482ad3e800a0,
  0x18e5580060080017501ad98804c8a5be001342c0cd802e6080154101223483780808fc9007a34800208003e5003c0880181017b80022714b94005a080337f0005708008080aa8300c58080580805d310032d0800e0800095063a848016028b480054080c8ed0008a0800e08070f900b224804e66bea800fc0801ff3000d30802a080165502cf6c802e08003f1054d8080b4080226300d548800c080071303180082d80549700072019f84002208004fd01c5d88050047fa8007c080042d422f108294bc9538005608003f1094bf480180800551029bf4801e9afc10001e08010b1002284801e0805db9000608802e081ef4008408006b916e9b4804e100d58010a088672300004c80060804f6300066880460800167014dfc802075e6a4001208000e9131528803c14dbb0009a0802777062d3c80180800295005754801e099210000c082db51000078800206e5f400068a6f58002a,
  0x73f0c4000c0803cf105fec4804004fdac004e08017e1000b2880300800095081df8811608019330fc494816c084a1b300006c804408005ad006e8c816866781c05bc3cd9d4004208053ff0250e0800638aaa40032115d500018080011902f9c080a8080038b009910801c0804937045d08804419ec70001810ba00002e042a14002a08002510df89080542281c8008a05e494000c080a7c90010d4800ec41020002a081b6eb00184c80acdc5b9401e601e138005c08031430005508084149d3800240d4de00084081173b0001b880344e2b500012032334003ca23fb4006e4342480118020b98001e080025f08005030132cd00a8168e04003856515c0006218a40006ca88c1800fa080004f22710c8038080125304ce5c815a0808d5f000a5080120c8cac002004d6d4002805a1a400120374e800e0,
  0x8004c10051a88060080035517ae58822ab47d0c004e08005c940e328804c080004708002a50d590100540800e3b001758801a081eaf700007c804870e9dc0034080049d006fe4812c08001cf11d5f4821c0800f4d0441b480de238aa003300800b6f0e9e808036044c34001489be4c0018d69a6c000c6121dc003c065edc002a080064700a088803408041930026108090063b10002a08005270c060c800e08015b50bbca0804e0802fc3003364805a04bbb000241d483800640cc180002c021d5800581420f8004e6529ec001e07e06000200800d2b010ea08262081a42b0001a480a804a37c00e00819ba3000754821026398c02b003f15c0194080a7ed002804801604a6e8003008003474413188012b083bc000c027f54003e08b921b000020804e080017b4a7ed4804c078b94000608014332d85e0800e080db55002bb480160800d85019ed88026,
  0x80085f33336080860a77a4003c0810e8b001c04801c08076db0005dc801808006bb05cdcc80069b953800e6239984002208009550045a8805a08000c506771c80720800ffd28608081a60805c4700053c84b005f83400b408002ab01d90c8022102a08001408001b700c50080d21000133032c84803a036438000c08001370994508006080044300ecf4807808063c50214bc8066080914f000df88012080040f00dd04803008005b305f5a480561015880018329108007005ec68003e080ebc1000ca4800a08011f50010f88066080099b015ce4803c08003cb003f3c80300311f40098080a43b0002d481200f90bc019008008c3005cc4803c080821f00261c81740776c4000e0803bf500062882280801645001a6881e427d59000240800d79390eb8801eddecbc00300db1bc0032bd140800249b4d60008a150f1400be08005d122d5b08014080109d01cac8800c4ae5d00064,
  0x8086cf00048480820b163000124b4c440024032cc4001e0805d79005538804202c6ac047408b47c02fc04885400f077525c001020469c002608002950142b8802e080120d00552c801e08010e7083fa080cc01fe480012027bdc0020032d4c000c0803cf700913480220804d1b000a9880ce5c497c0088080035900db2480180801537011844801408004a97740448030035044000a080010f0b1e708050477cb000341ecb58003208407400ae082b58027c0944181000010862a1b96ac00461441b0001208007c301a0f4803208000e30183588094080002508002a1244ec1003c08000c703e2988002c6459400ac14541c001e097410003e53c164002e0807603004b788048080023b080047f006499002008168ef00206880400800b2d0040f880020711c4003a0804cf10099f0801802f16000140251d8002e20352c001e,
  0x86a3d90001448036084d8b10000d8803208028db00455c800408004cf0878dc806c080052f467db4806201e7c000720801db300548c80100d02e40042288858008c080045d15886081f2080480b0005bc806072ce7400160805c33029e508078094020009008000ad08001bb02394100260801093001f24817e08008cb0092e881dc08008bf0530c0810608004ff0038dc800601ec48001e083e6ff000054800e0802be707f810801c02a0a8003c080001f0848a0800809e51000de0844ce9000154805e08001af0f67f8800608064c100128480869627800030087e47b000020803a080434f00c33c83fe0f8e90016e0b7c94006008000ef68d034818008117670000f48082d0e7500050169e1000180859bb5000040801c08000c5199a88817008000c1020528805a08025970058f4800c081140700346c803c05173400041b879c0018127be4000212b1c800d604ad24001201e3780002,
  0x564450001e2c724c000e0805a5b0080188088080003d08000c72015590054080044f019b608072bcf3c4002408039ef00849c804a0801aa700a360802410eb48000401eed0002008437db000130801e080788500e66c807809202401b40932d0300003c83020b8d08016008000fbc12b58806c100003d8bcfe0804a08677cf00002c83826514f800120800a13369da48032030d40001e080188f0009ec80300802c810287fc804c4f056c0068540fac0004165984001e0801c13058158804408000e9471e90800a0483b4003c104c1c001e025d2800320b6f44002a084eb2f0000b0801c0800647513a38804aaae61c000a8224b00006021f84004a0216d002f436468802ac08002e721185080f0084273f0002f081f2551a4c009c080028708008c300751500040803df3031fbc8006080202d003120807208004091a478c80481755b4001a080001708001b724ef790022,
  0x60c6c00b416aa9c015e08a19770000208024080018508001c1084a59001603855c00420802da9001db8802a749d0c0050081436f000244805a16af80001608008f513aa5480120800aed113eb0806808000ad0800443053c21005e032184001a080329f029ad0802e0824d7b0001a48068080402503e3d480a00888ae100006c81b20800d010e91e080e2080032b0071dc82c005cb9c00c406e82c0014084ea3d000164801802c3b4002a6801c8008208020770878ac8012080076100e700802c022f48001e01ff3c00c60631a0012a0807c73000324804a0802e8507416880120808d910007e4803419f8cc001e08003f5050e50807406a5580060080be27000f38824c0800a13004310803a01b9cc00d2029b080018082684900013881d608182ed00025c811208002ab082ba8808c08001c10286c08060393100012008002b3238cc0805808007370089d0800c08104bd000eb8801e0f53640066,
  0x807d9f00324c801451a5ec001e1c74e0002a0800977005dc4800a10001f70ccfa8816808004b128ec48805608022390210d480222ef3f8007e08247f30007448044080b08d00880c80240801bd7015704808a3434c80012293f9c006c1945f4001e0800cbb0014e0800c0564c80018080011b080023909656900cc01c1c000840317180030081e1070004b8816208027b900999481cc080edbb0040a4809e1eab4001d8080085905a270803c08032b701ea688024aefed0001a08005f3003364801e08006fd0765e0801e08001a30092e48022080032b0184e080b00801a2300188080280804bdf003030803808001af058fc08186251d7c001e033d880058b9a1980218080ff070001d88024080011b25fb70802203e94c004203df6800540c7f20001208023f90020dc802a08002870827b880b408000bf080018504a40100360bc2ec01c402795c008a080139d2512d8807808025ab0005f880e2,
  0x80189b1417248048080282100145c807c080061f0324e481080802abb02661c804408004c7004bdc80180801e8f03376c8252080082310c74882da13cb3c016e07d7d8023408005158be450801a2a3e8400240201ac000408015431f7b5c800e02de3000160800905017dcc805a0a18b0002608001610ef4ec802a081573d00037080521bfdd400260800c5f002da0801c08010fd0dad78801a2783d400d883613400340725640032cc8528001202ae2c001c080847700f93c8056dc0ed000c48b41d8006e0e7acc01de080004f1ae29082340811ed9000d38818c0242d00336080040708828480a80ac1dc0038082083100059c800a08009eb073ef0800858000029dab0ac048039130000a0acf8c0032042268000a08002ab0058bc804a0805e39017470806a080005304926c8090080378d01cfec8038080062faa17cc8018025514005a08006f10315c88022,
  0x8023f9001ba0803c080161300a688813033cfa8022a0534a4021c02344402640bf428b00000480f40800d3f057dd480b6080010d015d60800a0a8c3c006263f56800900800fad0348e8800a0739bc00380b8204f000004801e08009eb1786d8809a080021d01bbf480301cb3e400140b24bc00041d48dc001a08024d70050f08036032e1c002808017a5005574803c0800827002664803c08034a500255c838a080002f08001375db1f10354961a58000801c2280040080b6630005e88014cb3c30004e08002b30b8c4c8034033b640012080b91b00073880660801f49032b4480921e11f8005408068ff0003d0803a0812fe9003dbc8048080007fa3bbac80301f9fbc006e080a7b9004030809c0aec38002a023884008a083c03d0001f0802403f21800120884c2f000034802aa731700012088c0390000bc8012449008001c04b93000384b67000012,
  0x1e15c003e01be200334080005902e63881b80801115014368801803f7e8001009a3c800720809f6d000f548032146050019c08001b1010d888030097008003e0812c47003e6c80a0081b60b00030c80e608009f520611080360d5c4400186687a4000608151630001a8800408022390016208020078320009433a7280108080037100496880a808e3c80008081739b000128801808003df008338804605b41c002408104bf000ad480200800c251dc464806c08044230004b480180809c2b00022c804c086bc870001bc82ca082d87100009083fc08006f100c438805a97ed2c0042072de00002095ad3b00001480160df1d0000cbdd9080050ce0e1800120800cb300352c801040641c00020822913000230801e080004f341c3c802a02ae20002e312174000e08023950a3448800c08000ad023d108030080e80f0007f0800a0372b400300247d4000e,
  0x1b134003a080016f080048101999900500830031000188806008003b90d943880041399e0001e18a29c00320800e35182b00803c080071345c7a88036a2d90c004208016d916c2f8800a1328f40032802120007001be4000181f8f900042080122b193c148014167c2c009431b414001401a54c0052082e2850000f080080752200016080c09b0007bc803c08f0c1f00003c804807d43c01dc080090574085481b408054fd02232c823a0802519011718808a0800f250175bc807404c64c001e08024bb0268a08040a5d62000b40afcc800120801f7507e41480500800aed025864801608004d5003af88134080a3e5000e6080e8080f20f00093081500833a73000150800e0801e0b0013cc802a08000e30289408022063a140036039930005c0b09a80028081eeb10002e880140800ae79ff4608010080035f0800709004741002a0803c29028cec80144ae5940084080067f00fed480d0,
  0x80003b080004f316201003606c12c0032a239d00016083134b00039c8030080118d0146dc803c0800f0b0a0e0c8026080187105a6e0800465bed800060802485024a2c8012098b8a50000188036080396b002f04803867078400226da14800bc080028d08002a5010f9101a8080050b0179408012080094332b71c8048101d9c0012080012500fd3880200800edb004528806a080013301b60c80f8430fcc04ba1db6b001c2080009501b57c800e9c0cd0001e0817cb30003ec802403f40c003608091db0006a0802452b93800ac080c989000b40802a057e4c00021bfda800240800af3017020800a080b65f003d2c80721f582800140801583001d80800a2f6c04000e52e7d0008208e17f9000024807e0801b3b0065d0808c080285b03db98801c06570000c002208001dc3acb68064e08139bd00212c803a080394101aa4880481bbe98001827e26800320805623012e84800c,
  0x49b3c00e4c654840012080008b03ec1080140800cbb00fd48801813bdb800463f5184001e1fbf9000241505b800fe080183700200c8060080157d002fe480b4161e1c0096080035f080040f00746902ac089b79500004083a80800fd30209908016080008b109af480061291c8002a207b64001e0803b9f009df8801e0840e40012085e54d000048803e5519b4011208021d70012a88086080250100dd8c802a080055d0043a8804e08029bf003ed480042fce740020019ffc00222e7ee0006e0b20dc003c02065400665e880000340800e27495168803801c3480028080038b0043c8807e08008051279a480060801ef7008bb0808429e0380056035fb40022080077301333880ec08008ef08ba00805205abf401220967dd300002881d8080207d000c4880080e6938009008173c9000c88836008001f30cf8d881264f4ef400e408157450001f480b2,
  0x77942c000a08a2dc9000018805a08002952c352c802608000a308003b3025aa9007008033ad0806b880020811c230003dc805801bdbc00500800af308288c8016080135717ff8880300806593001908800814741800160802a890233f480269907f000b40e04e8004008113dd000198810440000029a0ee0c2f8080e869000990828a6646ac010c0907bc00f2080005908000832fe301005805b47000060b8e6c00020800065080006b0652c1008e14a1ec0042080b4b500102080020800e590010f4800a4d37a800322c2c8400302597b40084c662540036080385f060d30804c08003770136c8803e0800e873e636c80580804eb3003ad48002027098003408000bf384de080500cbd8002c40802a6500203881b408006bb043ef0840a0cd2a40006080041912431080721424e4001008016190b6bec8006080009d080011b0443a10030080006521ab0080202bd0c000240802011044e5880160806efb001a648048,
  0x8071fb0035808006080824f00281c800408005b300621c801e0802e3906ef70802c100007f0ceca880420800071091994809007bdb400160805563001f9880440855ccd00008080420825cb700038c80ea08034af0014a88154080097104578080a2025584009208001cd039f088058080061171182880249a40a000140aec280078087651f000068804050eba80302577994023e0801a8910e0d880aa1635a400a60b4c78007804bdf80068024f280058b253180050089935b0000288028889b1800260d953400520802b3d01d08880786c8748003208064c70021d48036082f36b000158804208008e9004c04801e08198e9000fc88004080122300bcd0806e033b5400ee0a9ab800387b92a8011aa0585c01a20801c33024c90809208005990045948564a60304002808022e100c714802435f034001408010b11860dc807c080028dd13784805a082a63d000a988026,
  0x7c2c00027e08017a504009c831808095e90033ec806a165000001a08287fb000434807834aa740046080984100b730800e04792400ca08002a53acaa0804e0264cc000608000fb045978802c058a60000c080205f00c4b8802808001eb0800251017689002a020fac0014059c1400284343ac0048086caa90001d480240990fc0084891b7c000c0800259080037700aa4d001208012730074708098156160002e97b954020c0851b5900002c814e047850023060c5b000d806b20000600bdc40003408028f701c75880240803d1b000ab08018081abeb0002a0801a04b07c019c01c944011a0800161079d40800608029d5006d14802001f1e4002a0808a4f00c8e080ba08018fd0021ec80a00abfe4003c080531503600c80240e6a0c0056080164f03520080220aac7c002408006f709002481fe080549d001ba8805c080433704064081a20800295006504827e,
  0x8b07003f003d6d0001c0800ad9004e78805a0808d23001104802c10b154010c30a2b40036080a0f30002288038080831b002558800c08020b1000e20804c08002c50125b8801a0801df9007054802e08003550043f8800c08006c50544e0800208004d50fc64c802890ee8c004223e30800780801d1b058bd8801208065c5017574800e08014750019a88034029fd000120801f010025a4803e094310001c04d2c8004802854800180808d91004638801a0995b400122f56400028081041b001e30802608005950dd054817208030ef00924080cc0804261053088816e080275500495c82c00873ccf000034825e080061f189a7080947d00b8001402e4c000046045a8005608df3c300002c8006080841300878080100800a21003de08098cb7e9000160813c390002c4801e5ad248002c1b5a50000a03ee1400060800c25004c5080442330f8001002b0080054,
  0x8020ed00085080281e2a60007828afd00066080121d008cdc804a13f9100022805a7c006608028d5056b80803e08040df0009dc80460810e170023e883980804fd9004838802e080834d0004d480de080006508000950255310020080006b08000bf034eb101360813ddd002a24841608b6e8d000088802a0800397080049d0042050012080139f013760802408001398c9db8801c080f425001ce080069b9eec00244374e4001e6b2710006e43e74c007c0800f250059f4800c080025702699480620802cb30008e080540800da382410880be0eef2c035c01b6c40006080001d134ed8802a080078d068bdc800a080051544b290801e08168d90001a4804a419c0000640804505033378804e1874f4001408820cf0000bc801c0801b83033c0c8008080095f31e4b4800608e7ac1000020804e5b3d5c000c0804c73000a1c804c0822b830005dc80080800bf500b744806a0a71f001b8020d8000641ed218009edadf5c0276,
  0x800de70d784c810e0805a770019c0800c08000e3056798801c02d09000360353c4003208005154dd520802e11e614004208010f30315c08086124dbc012c0bb7c9100000480781879fc00b8c634bc0048449b14002608037ab0019608028080ed6b00147080a80801645017700803c080833f008e08804e08028510035c481440800f6b00195c80f608312ad0004c8804208017cb0b865c803c0800c83064a4c801a0358b8007c080025906d530800827d840006634021c003a4a0400005c0e31b80268080058112d60880f207fb74003008001990b200c803008007bb01127c80ac18612c0086106370012004c87002c408447010003e880d208f2a65000014804e0a2628002e0802275018a8c80182332d40066d9afd000020800679002d4c8016556f20005aa3949400364a97c0005a01fa1c00240806b9f0040d48032081008d002b608018,
  0x80e203001194808c05b34c00fa080253d005118808008000c508001332f00490010038e38009e02699c00e201f4e8002a0800949700b8480e0080b8b700037c82204f2cb400065d4de800300800107058ff88038081ce190003c8801608007d30998f4804a06d478001208048ef004bf482ee0801da501bf6881205ce3880078080008908000972265c9009a082f7af0000548194,
]

theorem S0 : RSFrame.seg 52999870000000 52999870997254 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110551044105454054510545504404014554511514455154555104545455544505115515514555545504115555015555545555504155155145555555155550155415555555540545454555554555505555154554555555555514555551514555555555555155515545155551555505555155554555555555515555554555455155455505555555555554555555555154554555555555555555145551554115555555515555545554555555115554555555555155555555555555555554555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555555515555555155554545555555555555555555555555555555555555555555555555555555555515555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999869991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52999870000000 52999871000000 52999870997254 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110551044105454054510545504404014554511514455154555104545455544505115515514555545504115555015555545555504155155145555555155550155415555555540545454555554555505555154554555555555514555551514555555555555155515545155551555505555155554555555555515555554555455155455505555555555554555555555154554555555555555555145551554115555555515555545554555555115554555555555155555555555555555554555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555555515555555155554545555555555555555555555555555555555555555555555555555555555515555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999870 * 1000000 ≤ n → n < 52999871 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999870000000 52999869991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999870 <= b) (hhi : b < 52999871) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999870 52999871 RSData.cov b hb hlo hhi
