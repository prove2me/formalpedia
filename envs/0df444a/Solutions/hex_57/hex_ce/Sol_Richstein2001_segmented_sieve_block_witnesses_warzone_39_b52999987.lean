-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999987
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:27.873618+00:00
-- url     : https://prove2.me/submissions/4d8de643-7d5b-4268-ab82-5c951a38db18

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999987. Every even n in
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
  0x4fa400002089898900002c80c60801fa5000d10808408006790801c880040800d3f8532608002b57b24001e0800be106176080183dd5900024080079d005618803c081d4ef0002308054080a17d000818809c08149e900037080fa080cc430004ec800e08000c54c660080120801b4f03aa3c800a08056d5001ed88044274ac0001e070f6c001c08046cf00039c8002080098900926880580800281048e8880ce08003130077bc80f6168f500438025b20002a080dbb900014c8030aedcc4001801ba34000aceb038001408001190d99008036080637d00047c8052080006508001251ffb3100083762a0002808000e30800139032a3100540800059080008b417859001a2aa2d400047a991c004e0809d5b002df0804a2ccd34005a081df77000328800608011634059ac801c0b5d04000c08013270384b4811c05e3c4001c08002830074ac808c080151103db34804832d5e4000a08000f1052a4080540253081610,
  0x801b2f01bad080340800f4f0ca8a880380806737017a08802a0808ecf00b6e48004051ef4006c0801a6901fc8c803208005b3167bc0800a25f26c0012080951700034880bc080357d002270802808064c701134080188d4b30003c080108700b208801408003c70716f080100513f000e04dba3000d8081c3390007608130080de4100150080566021bc038a0800ae5001e408406080157f0fde24800696bce800300801f85022b48800c080988300285080480802ce901e360804e0e61cc003c08001bb08002a5034135000e022130004003ecd00006081f2b50015e480246bc22c0020064e44001e1b1ae000420800175080020b03b3fd005a08009e3110218801808002830d169880065e70e40004b20d1c0050080e375000d24801c080085f199bb480b6c5cc600024087ec77000038815a080061110aa2484a00492f40070080020b12ce4c80fc080006d080024b02dda5010208003010800313024c49003c1bdd700048,
  0x80283d01b53082b202cbb40028a4658c035c08027950042a4801808027550054f480220801f4b00441080ae3a7ed4002a0800463004c808024ac5be80048081a35d0001f88006080060d00540c80245de0dc00600803e81005f64803c08007ed13c02c80204f1aa400121cc16800540324d0000614233c0004080028d013e3c80180cc42c001816827c00600800e75086d9c801e083700900006080b410c6c8000619dc3400360802345012b40802c040ce80058080071fa1d0d8800e1e24440022080f0d9000678804a99cafc003c6b410c005a081b82f000148801c0804fdb02e0e0800c09e6e65000018803e11002c00287386e40056081d567000550800a3c2a6c005408005932d1e9c80600806ac1003534801208006a10067b080180803e11000900802008007bb1dfd408012051cc4060a057498009c080079d06e7908024080055100ab18826c,
  0x29c5b4001e05dd3000dc254358003003d06800a20548c400380801583000f44808e080621d01dbc8810e2c2e3c00500820467001324800a0821b0f00007881f4cf1cf0004002cdf000380373c00018080076d02c030800a162804003203ed9801bc3c4ee000181a1ef0060a080118301209c80200719bc001814f35400a009cc5b300000c80240266c40048080030500f9b4802a081f183000a8080185211f00002197fe40016095be0003e0802cdb0012c4802e02aeb800aa08028130dbe848030037574000a080001fc02e8080240801cf91b33788006080b999003444803005121c001e60bd900006469314000e080139f01d938805408003770221c0802e0800233009f5480b006bb640006028a7800b808000a7015f78800e224bac03300e759c002e893af00012080012526421c803e,
  0x454ba8001408c8689000020801802525000360461bc007608388b7000528806c089b2cf0000c0802009f3800078097810000a0800dd30e1f3c80c80807cdb013c04806412ac14002025c064002a59f990006c080163903c4488160080002bddf418c1402bf658001c080029505c4c080080ae010002a5755c4002e8b5a8001a42ff9e802fa4d71140242030640000a080031d07a16c800208016131c25788028080138b02bbd8803223b6e4015408004a904fac480620800083020d388004c20e8000020280040028080001f080016f240e3500140815d2b001b7c805a080103f004db080105fdb10006e080bd59000244804e081006f000338816c080074b01c86081340800aabbb019880cc08000b50140e081de535ca4021082a154008007db6c000a080184917f55080601843b0003203ce14000a058848001a1dd0bc00fc,
  0x803001000924810e01c09800140805fbd00640080162e3aac003e038128003c4b57e00054171058000c080010100f460800a08017d50a7a6c80180ed84c002c02225c0048080085102ba5c801e0548a80018c7faf800300801ef7029d6880460804d330027e48008080161500916480d006270c020c08b74cd00009482380223bc04220f3ce000160806a8d0026ac80cc08007bb0020dc801226e2180038815068000a0802e3f0249248032080e83100697080061d320c00220804a0f001200800c0c46080026096284005e08021f1013c20800201a5b40024080029301e3ac801eac848800901862c800b8080055d4f6e188098081102d001978801c0800bc30039608018026cd0001248716400a40f7894007e08043f90114b88160080009501ccf884f42418a000ee08061390077dc8038080b2a900280c800a080144d0b55c0803c,
  0x1385ec00040b4864006c3773dc000e6159b0004e84400c00060cc728002808001d30c43988176081b92b0000c48348192154008a08098f5002dc880e40800dff0016a0800a08038a7000abc80060804b6d001080830c08008db06fd988054080010701b3c08002080c4bb0003ac80780876afb000104800a0800829038b08807a9fd78c001e085f063000178804609f6fc0008081b9b90002e4808e7ff950004808007cf01cec080560803d97001a5480b81e5d2402ca81ddd0002a21224400080807d39000214805408051df00be3480dc3371ac003c1c9b6c00625f32f0000c8277c8001e080040701150c801e0807c31001d00802a08037f3001fac805436481400dc080013d030e0484140a407c0026080031d05390880180804a5d000c688004c28020002a08001cf14fc94805c080921500212c80162fecc80054043a40019e080107b01b2648120,
  0x8b0fc021a08057a900633083f2080836f00dedc805208091130005588054094560002a04f254000c08000ad7f8b1c8050439e9400a8080f56b00044c801e08209c300011880480800f9515b1888094080254f0087f0801856616000380803f8b002cb08018159580001c03cdc8002407fe00017c01a3a8000c0800b579d5850807201d87c00a0080078b03c4a480a411b03c0070081961b0004ec814008197bf00139c80e41bc304044e0804b650003c080140809efb00039880700e9358001e0807a5f00027c806215d0d8007670ff14003ed01fb00046080138110584c80a216de80006008212cf0000c0800e150f4c004e0852faf0002f88030c365f800960a718c004608090c500f9f0807e4cf50c00620d5470000ab3943c017a50197800449465e00006541e1c000a0800b4706b280804443b2080006,
  0x4e11000300d0210003417b4e80008086dc8007804c808004c080f94f0039f083bc04f3a801d827433802602000005ca31d8806c08030230007f08010742bf0004a0806d250159c480a60219f0004408003136efd3880640801fd30010808020083f49d00004080941b2658008408004c159d150800608685b700012c801401aaa400b808065210004d480d20447d80036399ccc00140210a4001ed5ede8005a08cca401140adb1c002e0bbbc0006e0834af50001cc81bc08003350800647005175018008002f901b1c481860841a0003c7700f8011e0c64ec009e080199900ac90802e0800a8b0062f4805a08027c50aff20800201de84001e0808819006c2080280bde70000c741fd8003e0c88c400960c67d0003a080183700315c802a08016692019788062080b8cd0004cc800a031b30008c0287c8002a,
  0x801f9115c210800c08092d50009d8803e080842500070c801c043a1c00440804b49009e6c800c01ee74000c0cb4ec000c025b7400820801d89100bf080122aedfc000608024cb012d20803c075fd8001e03a6a4000c080346d003e94801e0801c810019c88008080704f0007788054080d6d9005ea080a60214d40018049dc400303184a40030273b7c002a08000830310b0801e08093730005dc80d21f239000180811239001140808a0816fa500078c8050410b6c00760801aa70385e086fe08abca900008c8072080017569614080280800a31d51cb0805040b710001008000b32a7290800e0801d95003e5c801008000610459fc800e080013d08004cd018de90030120aa80030080017b00a7f880520803d0d06051c800608011f5005f88803634aa540102080008b0721c8805a0875e2d00003c802a89c550001208009250308f480260800aabd34a80802208002235a60e4801e0b8e000008,
  0x802a25061b348018080006d080011b0ecec5007c08001eb080025f007d0500660800161080023b0697f9006e0802335026fd4804e081a60900067080180800a6713f580804c2b14d8000e0488fc003a0801e070072d88066080055707eb34804448cc2c001216816000520d677c00d405c23c0046080089b05419880240802ccb0024c0803e607174054602f6980216549d64010e08150430003d0800a0800313013bfc80061a5ef0004eb8afdc00141a38b4002203ea48000c080067f5d87308090065f7000540800151b2d358800616572c003e3bfce0000c0257f8003ca9fb10003a08316c00180800185028914805a0802011014d188006a74f540018c8c1cc004e080044f0b3fa08080088dd190000a0802a08021350084ec801007458c00a208bb780008072c98000612026c01aa0810a4b0003e8882e0839b2d00052c808a1d1248004c,
  0x83634d0001bc801a09a73000901aa71000d80803c5b007cc0807607aba4001a2022a00028229cb0001a081b8030003448004761964012826746c00a0037b3c002607bf5802e0080f805001ed8800c702ba00072039da40014068a4400601bf814002a04e8c00682080040fc2c2a4800e0903a0002a30a60c0042507238000a080990d00a104800208061b5006a30800c8d2fc8001c2d0420008449d268000e0d0a240004080654b0002c4801a0801951215300801008001b150cd608014086900d00006880300802b4f000dd8801c080242900096080140800fb502483880220a776c0080080094d00bef4811e0803775064188803208149a700361c800a0800c07002a00800608000c10c839480740806b110098bc80641480d4017a080208900b37080f61cf914042e080e66f002bd88028080963d0006d8807e02169c0050,
  0x89a8910000c8803a08001f3080033b00de55001e04810800363be1dc00320846a890003c8801208061ff0071848034028b0c00247210d400420809d6100099081b8081265900010080460800139019bfc801a08000590a6cc08048080059f70523080780800b5d2212408210052c60003c0cf69801a4590ce0022807d45000d295698c0016080156b062dc0805a080029505ee54800e08054fd00e8f0805e02786400240802719001a4c80060870a45000060806803763000520800bb700de6c806c16983c005408000b53f57fc802424a434003c024e040018080010d01856480326b5fe80136888b04008018d42c044e08317ab000150800c4476a8000e10904c001e04d0e0002e080009705f904802c08018ad000d24802a08001c121158881e405ee900068080588d000680814e1217c4007e18676800b605f834000a080062f02b4588012,
  0x80023b39f9c080440800529053348804e78dafc0030080247f001b1480c40e879400324ccc7002e0117510022439759800707990c800321925bc0112080a553001da0805a08046f900aeb481b218504800a20800d8b1ec56c8054670f6c006a0ed828006616b5940042111d38001e4cf794007e080008b01ed808006022a4c000e1a027800240816735000af08022974f1c00240801bbf0c2ed4800c080420702a714803208023dd002a988084080175d027500801e0f027402b208015970048e0841415a61800048b50f000268775440028085c41100003c8048080085f04eb7c800c0dd0ac00789a8b9401080351fc00500803fd3015d948022080575f004f08800203f7e400223279c0003c02407800360809caf0040a4800608006ad022770802a0801da700102c803c080af750013ec810208000e303d800805c,
  0x5a0d14004287c85800cc09edf000a409325cf000038809c09264030000108106080438b00288c828208004d593c300808003b60000040801231113e0880380806ebf0004d8803408003cb00552080120801da5000b0480080806929016ad4804203d618000a07ce24003608000ad1382b880420eda2c0026023a8800b23e05bc004a3be220008ac8dd340048080619d00943c801808001b70136ac8124080006b0dbf24810e10f7e8022e20057401621d7678006e06a5ec000c085e075000044801e08001f7013e5881780842d2d00016883184b94080032081db210008148034083efc3000054804a08021a1006118804cacbd800018079050000e081b5bd001b348042034450000c0809221001928802206339c006e080795d016cb880183009e800720810e07001bf48024080011b18f944800631f4500010080083f126ab0800808b82070000208010,
  0x800071079f10800c082672b0001188082190adc003608025b1001698801e080012508003b30448750032081e27d000128809a0e7dbc002c08009490f5ccc8052080010714e2a8800808008210042588120080975d00057882bc1567b002be083c97d0003e4805c046c7c000608045e3001a9080460f585c0036080c6cd000dc880260d4df40048135df4002e08006f7014a0080540802bf3009eb880560ac634016c08069f7001bcc8062081f3fd0008b0808808001df1e3000800c08033470071e8803c080006d080009d0b7751401208551ff00008480360800257080060700c361004808133c700153080680802011029a8080541c0c5800e408f6a7300005082100a6eb00006082a740172d7f400018008075b900ab0080aa04122400880801993070c5c801402b31c006a10000111c7460800e35639c007c080b04b001b9c801a1173c8002e0800a6f043c74801e1e9240001e0804b4300102c803072cb4c003c,
  0xb8ed401b6085aa63000038801002ab88003c02376000d299ef04001a08009c7005c0881de025b3c01380cfb34013a080886700041880b2a3f5e4003e0801af30078e8818404fbc001a6080068502b5dc806a71f160000e08000a712d0ac800402a39c002c0800971088814803a1ef2d0000c083868007402095001aa08008e90b42b480be080078b7428608074087f0bb00002880120b870c00a00805675000bc480904c78bc00325a7d90024a080c69100192c802a08014cb02023880f8080089f011d58831c03468000ea81cc9c001a080044301ea58801c080114700e640806208011a500206c801e22f9c0005a08002ab08002ef01186500120800f25004b588052080042d21f8f4801808027a70b93c4806c2624f40006057ab000243c775800ec0804333004b50802804b3c00140080032901784081420802e0100231c805008009fd00f8ec8006,
  0x80438d0004c8804e43ff5c0042020538015804764801d42e1d50031008092c300729080080809acf0073c08016083128f0001bc803c0805957001b54801a3c77d8005801bd3800180800259006d9881c401c78000b2080023b2bb4bc800608066e30023d08006080152500ca5c802c034d240036085779d000040801c120318007816c1280008080153d0062a8801e081023d0046cc809a37018800ec081434b00364081ae0810607000234804a0672b0003408b899f000018800e080007f080055701e37d00720810f7300134880b4080229d0f130080ee08224ef0003fc82061695f8024404f5f001d0081767d000ef0801c3f4c38003e4a440c000a0800c5b014448800c10eb10001801c0e0000e58d1dc000a080615b00027080380b18c0000601ecec0042082808b0005f0803608036d1006424803004adec00820800d817d89208078080023308003d70223510026,
  0x2efacc001608344830001f8804203f0cc008402c2a4000e0800c07025f60803c0800e9501b928803c080004908006c506655100421e6f04000c0801f8502ce54801c181adc0050080ed1100215c801e08000a30170c08040ca5540003008003350d362080480800ae50017d08008080290306f4c080a65cf8bc006603586800622a8ef400720814f150029008354080032b00daf880b208ceb8d00006c832008008a50597c481980d3acc001c080024b4a71d4805608019db091120808208006470222b4801802256c000c5e8594001408032ed0413d4805a08009fd07b188801e2231d4003a02cb9800600801613002958805408056b10002a0803c080be15003b58805c0209900058080006d02cb80800c25fa5800020ac9ac006a08e79e30000308020d77e90000c1004a800280803aa900058880480805a5b0015d8801208001eb080028300b67d001a3cec000036080166d000b9c8016,
  0x80161b0455d0803634761c00b408003c7023bec819401d17c01721e2bb00362080bf330008e48034311dfc00860803167008978804615477c001420959c009a080015d77b6b0805608001c907fb74808204c5c000e01000049390500801603fa5c001208be90001a098df40004080b92f001cec8048080380b000474800cc6fc2400840c7c5c0024080007f5ec7ac80260804a8f00077080660806839000e9c81301a1ce4018e0811953001c7881d40811b8100014080ac082b83700010880b01db4c800720443fc008e08073c900ff4880181f1dd8002004fe9800040d2570003808002ab00da20804e0379040028080170f00a74c80180867ced000024803208002390ab3a0801208078dd0044d4814803417c0390acadb4002022bb5c002a06f8a8001008071690046c8802a080123100a92c81b0080085d06bd0c81c83be5fc0050,
  0x18eb60000408009491a8a28800e0804e8b0081d4802e08000d308001a5079f21003008002ab1e7200803008003a901f0e080964c575c01b808006556f52fc800a080065318fe708080080122b155ed0803608003fb08003fd00a0ad015c080eb3900305c82c40800c41001ed48082d70ac000200992000058081560500033080540b63e8001e0828f4f00014480a207d2380018031878001e08016a903b2448072080022d6c4c98802608003b3441e84801206a538001886e1480046036b3400e4080ded70001a4806e08001c1011be8819e7daf3401500803eff0009ec81d408003a100719c8016b5e6180008085b817000038801e08008591c589c802ec4443000240816f0f0009d8803c080521900447080540800233030258801a0800e7d50dc64800a0801d6914be008008080089bce6890807c0804c55001818800c089125900012080da61a1f401ec01ace4006a0800745026e80808c55cfa80078080015b0242988004,
  0x80b683001d348002080006708000c103df41000c08000e901acf880340888c0001296c45c0012080142102eab8808a080015115e124801808157a50024b48056080056500ec78814208001750e4c3c808c0cef54006404d1fc008c08004cd13a63c816c0804177029fc4812807caec0022d5b220001e41754c0024080457d0003848008080da1d00013480a0097d1cf00000c803e080008b02b250800c078728009408020690239108350133090001e5890040132024070005408001d300ca78802a987164001613651800a205ba640012080005308ff40800603d5b40002af4dd000d00802cff006990801808007cf00a0e082120800e2f0076b48190097dac003e08004fd130fa080060813ea100193c804004ab2c0018080e68100525c803c08085db000684806e4f3130000c08000d3034288803008001af12c568803410f3b000c60c92c4001a37e05001c8,
  0x4c1dc0038080076d060f4c803633de2800dc2978a002300803a150095c0800a20ce2c01204682dc000e0277700042080043f0478248054061dbc002408018df0031c4805a3da068000a080413f000c6c80320800b1b3ce470802a08011c5003c34801208001c901a978805e3c8bbc001e087b0c10000c0804e080102b00489c801a080040f068cb0802a0800557ccbdac802a176cc800760805ca700029481223df108054a0802da1018474804a0544100070080076d006db080442ff278002205772c0008080089b0349cc80280800223006edc801e08187ab000168803ea235cc002e2e6f50001410c2e800f608029bf01b2fc810e08184c900026081203e61e00052080658d0003b4802408008bd0047f4802a23c9a00032080645d00a04c80c4080341300050480060801d5300091880a885783800480800f7f276b88801408001b1250420832a08012310036ac8004,
  0x546cc4009a080017f175b3080320800c2f00160481b40d0e0c00424006e0005449c7e800602b44d8006208000bf08000e52d98d5003408019450067748026123640002e04cb5400320860eb7000100802a0d48b400fa0802e3304c6f8812205053c00e803eafc02ea6800500090028390001234790c00640e211c005a08005170280508002107fbc001c927bc4002608008ad04ad9880e208077d5006a1480060801ac9148188806c489120001a0804a8900239c806a08000a70c217880440811c0f00215080b8084afe3000060805002f84002aa72d01400140800209049f94807808043c70013ac8064d005b4000603fc00004e0801c2b06ef7c80660804b1f01fab880ae080dfc00ba01fc98001408009ad0155e0804e10416404a803f264000c08000290800859089f4d00446558c4003c08bdcdd000014800a080121d00e178802a,
  0x800c9d005a8c803608003a9006c88809a08010bb1e4314800c0800115080013d0125ad0050081ec5900097480580809dc300039c81ee08000e501ac6080d80800d01195cb08016084ea7b00003c8018d2a3bc00180800e7d03c17480740882f2500001c80760800e1d001170806c080059300aa288314266f30006008009070024d08078080305b01a5a0800601dca4005208ff10006e241ffc01d2d54590002401ee58001a4d82940016081116d0002e880267fbfac01cc080183b008d54811c083905500029c818a5b9bd8000604c434000e0803b23006670802a19d0d400400800f2900615c8008080597b00073c8028080038b1a0ea480266e18b000340505680290081a75b001d18836a027774001208082b1005af08008098ff2f000020807c080050b0860e8802a080012508001cf01013500184c88c4000c0f7fbc008c08003cb83a5cc8040664b24000820a014000c0719fc0054,
  0x804eb3004a2c815008001cf080039701555500520800c9d8f7c48802a08079a3000444801a3610f000ee25acf400560801fe101725880220802a4f000e7c80184093d400607967040072640e9000d40b4638013e5ad3b40010096d2c0020080092b013de4804e4778b0015603f64c00120800e950431e0806a097edb300000c808004dcbc03220855d8019808003b30050e8801a08237e500082c800a0459900042082a2710001ec809ca137540176027ef8001e9ca5c40010080008908000e302001d000c08029750051fc80a8080ba5f0016bc816808001c18979fc802c08cb0c00e40800b1b007f3c80a6080013d02e9f8800208198e90000dc8084059104005808003fb92fbbc801e87b4f000c248076c0010080015d080020b05a3fd006206d508002a52d65400d0080b26d00bb5c80d418d6fc009a0800e6b0caf988198678d08003208089450001c48030,
  0x56f6d4014a06a318004616dff4009203a7c80012080af2b00b7dc8114080b569001afc8342b2e2f80016a4930400360802635017ee080329b09bc002806a23c001a07cc18001e0815b690000dc803a08000c102fef8800c080efdb0004b080480804165000720801a080a553000f9480040802fdd00c9b4809e6996c803f40bbb000006d2a7c4002a080122b01bc60803c0801edd1894088008696218002a9a872400220800199080035501b48100da080363b07f70c8102265598001277fd34000a2ab790004a0800047046e8c8006080062b058190804c08d7f8003c1089600008080b813001cf0812a0801475123504803c01eb04058408007db02fb7c8016037950002618ed8c006608e948005a51957400100a72ec006e0809ef9000208806c080b947000670800c364c28001603510c00260800935911c208072,
  0x8307bd0001b481f2193be00060100001fa827e0801001e540001401d318008208013f305e854802c08006d9055f848016a50a5000860800b295e8f4c80880e24dc00300800373005bd480900800095b9102480120ed7b000d208000c7080048b0191f500f80808a4f0003dc81720800d13003fd8804806a4280036080147103ffe4806e0801b2f0aa3008028080014b30d4d0807809d5c0003c08016f9010008802408005a739f30080501244e000fcd8c05802c805107802887403580002083a16900028c801c080056502cebc804e1713300072080bee50066b4800e0ef110000c5507f8002a080365300f7b480c415b49c00240800f4f00b33480082079ec003008006fd00233c8054022b5c00240803b2100f35c81720ab270001239990c00141f3e8c001608005510c2538800e0828697000254801e08001e708007e1009b61002402faf80094083932f0001508272,
  0x801583008b1880fa1005e4011c08097510020d48060083b13b00004480400818b4d001e9c813403a08400540800f590011a4814814c5a40008333e0c001608001b105961080a80805b1f0014a0805cda32a8020446a7a003043b93b800140804e9b002e9080160803bd7000aec8002034480004216e2fc000a08000b5080035f067189000e08001d3119df4802215181800140800595005720804c0bc7d800ce049fac0168152da4036408174bb0003e48074080da8d00013c8058ddb6a4002a0679c8003c088550500015080360808885001d7c801a113590000a1079f4001808002590256a4804a97d078000c0a0ea0010204d8f4003008003d701b5e4808e298c200062080017f0a6324814e0800e7d00714081620800a2135829c808408010510ae2f4800e01d8780004082050f000330805c08016450cc3588102080e203002da4807808fd440150,
  0x2a6e84015429775c024078c6840032080658d002350800c08029050047988084028bd0003a08158ed00014480260fb2700028080d195008ac081e0240900024208016bd0aa11c803608f8305000010804c080ca55000198807a080a745009d1c80cc080065504177c801c081208b001a9480ba08004eb00aa40802cb5e038006a040d34001a09302000360800a7ba1c024802a089c60006414197800080fdee800a69d79dc019808018e500cb9483540800449025674843e2604a8002008019ab006208802a04efbc00040ee65c00240800923b778cc8056080315d001978800c9c61000064119da800020804553000ea4801e084ebd700017880785e66d80030bdc86800165a8bbc0056080f791000370801606d79400780271440014080051524c59c808e021f30005608002d7480b5c8066080aa3b00284880067daeb4005a,
  0x802d4d01f3f881d008057610045e881cc080090512c6c0804a0807703001cc480880800dd3331dc480143f621400100802b7b002cac80c608011d1005ce8801a08332ef00013c801e092b780016167cf4000e020d70006008042f1018b50805208099bf000f2480263d2f20000a08006fba7655c800207a2e80010ddc298005a0801a4d039dbc806608003470091c88050082c8c9000b688072443d7c005a368ed00196082345f0012fc83720bca600008080033701bc10803c0800755036ad8801e0801327013204803608523e7000250806008032d1003610806614e864002e0488b8003808059210008d881e01a442800720806d7300031480164966c8005c09c8353000010804c0a91880024053e500078b2e180009015f06000380800ce3004f70800a3a1274001a08009ebbfb468804e14141c00be08008ad00ae30802a080006703933c803e08eb0df00004080a2,
  0x24fdec006208045ef00a21081ec01f5b800160800295008d6c801a0801a21023f48818c59a7c000042482c8000c08006ad0b3e20805a080336b051a2c801e0883c3f0000f080480800bcf04c9e0801407c058000a01bb64016a080cac9001030802e2ee3fc000801aa94002844d024007e0ac818044008000bf8b5788817a2ff7ec001608016f700af3880d81e33d8007a341d7c001c08022210246b4800c080821f003624804a08911001184f248000fe080f4c30013dc8018080063d216944806660dbe8000a08424bd00009c803808004c10343648018711c64000604d4b801cc455d30004e1466f400720804ab1005b508008b01b200018080666100caf0805ed4e6d4000608002e30273d8802c08025cf09e030802e080a3790011f48024080024b08003590240cd00140f4de4002a2349b001fc08043e70024188108080962f0009488258,
  0x107d8c00e2298800002c01d558008e030084003ed9327000280312c0002a01e8f400180e6ff400a4db6844001c080c91100021c800c24111c00a803e724003c08bfec000c080017f4d751c800c080062b3a439480180800e7100cce4801e7a9c400048080052919677080440aed180004082bae9000060800c0800065149508c03008002696eb7888008b74af8006c080358f000f40800a08003b909837c805008091c10055948036081089d0000e08148082b6df0000f080cc08381050001f881220e17fc001c14214c0008080b2f9005384803008b74630000748004081400b0000fc801208005cf0f9420801e08000e5080013901827d011008222550011cc81a4224524049e08009d9041f80802808038b702df30804a05be5c002e0801f4b000e40800e2b7efc001802b66400520963c19000030801ac1a05c004e17c180000a0801b05002a24800c,
  0x89ac6100003080140816d71002d38804208143290027ec802a0803c8505c11080109b5ad0005c6842780012680f0c001e03273800525b99740020098024004e0801b4100345880b4083f2b100055080e802b8c00062080122b0029a48084081594d0030ec814808037a90030fc81ca0dfe10032e3dfbcc005a08004c7020640803e08002bd01a1dc8006080109302fcd8807608083650015b4800e097a30008e0816d7b000abc80da082169d0002e081920a8d34001c886a3400420be680000c080b501000258801e080469d017a0c80720cb7a8003c04d3d00026079ba400341c41540024046cbc000830db74004883ee7400ea0800eef0246a081aa098b48f00001480cc0831a7700068c82760800a49457f78803a080973700798c801e0801ad700d1588002080335f006a4c80400abfe4004808092cb000d5c803c08002ab19161c803c092b440008,
  0x80085fa86f008008080103f004810804c628d58006e08302dd00047c80340813f0d0006cc809608002231b1098804e06c81c0126618900004808692bf00003081c8080586f0010e0828a080089f15f9148264082834500037c805a18b7b000160802333012e048032080b3030005c0803c0806ccb0046d880c608003a900cd2480e409130c00041b855c0024080008307f74c802c080314502d4cc801e0ddb10006c08082810052e880e40800455133210804e0241dc00100eb68c0036b2d8080024080015b42a50080120800edb0072cc8006027ed00024080078b03bfb88018080020b06946880e0080f859002ba8829209c39c013e080359902959883c608022e100f59480260807a7d00b420809408017d513210880de08f1ad5000024801408023270023bc80300800d2d0348dc80120804bd90012b0802408013c30164c88006080023304e05c8034472ca4006008005cf210d5c805608005170038c8807e080033b89fe54805e,
  0x294578001c0809463005c10805a080263500075c80240809395000b94801208018071d1f90807a080a4d500037c805a0800c83001c18803c15323000280816a0900054080c6080044f006ec482640ba6b400380800ed1002bac80040801d210524648008080510700c2b480244813fc0084117ac40004080e3c90000fc820403e1fc02ee1d8878004e080022301d24480181a10cc002001f154009c0499940090043c0c004208004b10114408096a3186c003c0800a3d021e44800a07d898002008002e7008758800c0801951041a7080222e0aac00320f65a8001808016bd005a08803c08029e307bc2080280801ab1025470806208017e102a74c82e6080018d06d20080b008006df00d760814a04ac3c005a0826d8900009881864660640022080cf6500022880120806fe300468c801874910c000811215c001e08003fd0432f8800c11e55000100d6dd00018,
  0x8007570947248030084bfc00702bc6ec00140813997002aac80825cf808012c08004b1004e908056037fe4001e0506a80028080a837002178803e081d2970009ec805e03c7e0002667435c009cbb78fc000608035b7067db08018310d600010061500003897bad000a8080089f4756c080460800e7500363c80060803c3500e05881ac08136c900049081482c0c400134080933d00074881120800a7f0028ec80da08001eb1dfd8081fe08006fb080b9c829e0834dbd000078801808003e55770f8803208866400040800cc7038424803e0518b0001c686778000e0947fc004804163c003a37a088001401e170009408000531f1148800e08ab0d900007481c8080055d9def048004084edc001a0800a9300f820803612cc2c000a0820b910011a0800e01e0040034030c3c035408132402ae08523810000b8801062e6080038,
  0x801d351633e4801c080049d0060cc806c080026508006d3008bbd00144dd22c000c0806265002e7c812c080467b00100484e4021ce400240802e01052be480320801529253e7080540801475074fd880a00851193000108801a08002594504b4822c0800fd30016a48062074be8000c08000ef0459a0802408005d135441880300800175080025101973900520800047080028d0466a50032080d9a5000410801e060004007608005e7020ce8800e080051b011794806a0800599a8fe28800c5baf40001e0802a9d00558c80622ddb40000a1dfd3c0066080008910482080bc08043f10027b88154086a5890000c0808c0802a6b0708688028080024b2ec698800209cdb01000014809608006ad0031d8817e0800377059184804e02af3001bcdd0c5800b008005cf04e458832e0f507c001808066d10003b480020802209134c78800cd2fbb00012080030563ba8c80c6d2ec60000c0895d0500002880120813e0d000b84809608042b5000638800c080f115001ea08066,
  0x8000e306ac8c801e639f90001a523db4004c0823c6b000e34801a0800293014410805401a558007603563401a6080f6ad0002b0813c0802b4f0008e8800e08076c300618480241a302400360803cdf000bd880760887c400300874d3b00012c80123c3be800180819c930000d880060803d9104ea44816a5ddec8005a82634c001c0b4da400320800a9701cb28800c44ea80003a08d4ee10000548036089d60001ec642b400020809e5f008aa0804ea10df400d803507402340800de7001dfc813c470afc00ea08002a52c0460806c1e9678006ecbf494001c576bac000e08006cd6a0a788024dc801000100c0330007e08001bb450a7480c820a2ec001808043e1000b0c80e2a987b001ee08006a303fb1480600803121001aa48102719510000a08003d70044dc80180da0c400a20804e950068e8801e08001c90157ec8080,
  0x780b40030080c2890019bc806811794c005208005f300c2408050080094d002ba0801e060c4c001c0802a8900423c80d205c38800200817d710000b8801e080307900a06c805408027550792bc822c08003b900473481a008069e30089e4808e5641b000fc08112eb00040882e408004bd00ac7080b8726180003620280c0092761f50000c0800f6700566880760a24f8700000c8024080663b00b76c801a0802ff902f7b08016262b9c0026080aa810006b880c673f7a40040080755f000a7480b00a4e5400060ac18000360839a150002d480c0080af57002f6c80ca0800cc700cc0080600800a7513adc08066080033504608c80a80276fc00d2080010f080020b00f18101140d105800e6080006d0342d4803608019cf002ae0802a044764001c0815749000444802a08000291e7440800201fa2400f00802d43003f14800608001fd080021d038831003c0823623000268812c08001df06ad80844e080016f08001c90350ad000c,
  0x8002e32aa3e080140affb1500000880041947f0001a1b3434001608015cd005cd0805c58ccb8002a13034c001e08008a502f8e880640801f0d0c8100801a7a68f4000a08013d5000e8882960756440334080018d01f08c822877f4cc003c080204d0027cc800808004250c910c802e08c06c7000090809208d3c6700007c801262d3f8002a0819c81000e8c801c4cc11c00ba084bfc500013880321ae24c0118099c540002085994b00023080286edfc0003c080003b080031d0435a9002c08013af2dadb080182324c0000c08058ab007558805208000c51923e480383ea48405160803653004a388226123b94000ec21d00004c0620e800865c17e400ba0cf508000c080bcff0001d0802a0807ea70006c48094cb4444003087b61c0012544350003c11b6c8000608048f70151d4801804f914000631b15000364374240048,
  0x22074000866b0b4018a742a28014c08000f1080010f50ab01002e348dd40020080b4c7002564801c0804d83000384802008008e9003d24800c452774000608023830110a880f008008831f2728853a080753b0023fc8072328c90001012a1d00092082709b0005e4801c09355ef00000c8032565670001622be04001a128db0005a1867e4001e080040732d1608064080078b04dc888018b7aab801820825ad100067c802a0806965009cb0808808006d946f800800c08000e90226c8801403fd400040080a03900024080ea080013d08001c90337ed003c08070ed00066c80063c001800063f906c008a08496eb0000a8810e080f65b000c9c8360080c34900039c803c08003291b315c823c080029504997c803c0aa50c003caebcd40004080501b000984802a0802ff500fff080143e28580036038f3c006a08005a70a903880daad16d400e869ea9c00020800f5b3c25408010,
  0x39f0c001e08454e10000d8804211e38c00320800d034d0ff082100800dc70017f0812a376464004e08001cd080024b02778100b01e91600022040e9c0018080075702076c807a080ef1b0024e8809c03fe80003c429b180004080009d1fa7008006080014b022d9480b608005cf013868808e0800b5104d75480380805df1001acc800c0e01740160080006559ea4c834e080224b0140288014051fe0000408011c318a63880506df9b800ba08c6cc00180fb83400280800617028b3c803c080063d4e309c828e080013300c930803e17488c002a081eff1000e20800c0800241d3e56880061558c40028080016f080021d0397ed016805c2ec00020805aa90018f8802e70d274000e080008905296080663224740088093325f00003c80500829731000794801207e100002408000291f5638800608002f91b0b0c8054751fc4007e08108c70010b880e8040ae801142e0e90002a,
  0x800d218662bc815c026a54000608012293662e8802c081e22f0000b0809c0800fd300f818802838a768002608049b5018b9c8012bc48c8001e162ac40058082404001e38dbd0001a0ac47400120800b93008378801208004638f11b480a008027af000a14804a035b4000120b0954008e080016700f4808030bb96e0006608005111dc484826c0814075000a0481ea080e3fb00046881dc0316f00166080dfc7000a2c81f8080004730a7f4803e0801183006808802403e35000040800e4b006138801a106c24008a080101f0462a0800460d18800308c26980014024770004e0806947004fe4805a4147c0002a0800599005b0480161d604000780801dc500cf9080a808004fd005280808055b28000880800313176bb0809e0800d0f15655c802808002cf080050901056d03620822325000260803676b4dc0070084f75300024c803615f738002c0800283081f70802e,
  0x8003050065808028080a0c90001b0801402d9e800100801ef7027528800e902044000a0800277009e8880240803991009570805408001f3007e4880300800665125ef88054100002b09c6c080320856c03000124807204821801e408040db0007b084ce2d2bec00300811225000dd48012080009560d530804a271484001617d150003208059e900031c802806621c006009f63c01081ab9bc000608000ad034bc08110099cc9f00002080c408002c5025f3880200f7508001e081ab8d00033480ae1553c00018081abcd0003b08006592bd4000418b13c001a10b298006c096197500001080840830a99000068800a0855cf70000e480560802dc70818a8800c08005770044f08012235d0c002a0801d7d0073e8800a045e04001434b3ec033c1bd9c400fc0f106402c408000292260dc8058080931f008fdc807e0d9098004e0800d032991b4805a08b926f000018804e,
  0x801e0100be18803c466fd0001c0800a9907f2a88006080c6dd00612c801e064890003c081e3d70000d880200800065031a38806c128a2000040800959006588801208002950508d4800801f6c4000c080dcb500017c801808008bd001c248058119bd4001e0860ed50001b08006276cb40020080543b0010f4807229c6c0017a080285b0008b48048101a7c0046086056900003080080806f2f000f20803a02711400500800443003494809608002b30be1e080160805f47003c0c801408008f9001cb48028b6e0d4003008001e7013d1c81700800653926bcc8048080049300475481ce08016cf052cd085ac7b659800f00489c8000423ce50000c080166f004a888018080259d0040c8804496d040000a0ead8c004e876db00080c465700034080002f149ad88002080307108f5b480120801d0900280080720806475003bcc801c04b27c000601c33800200944541000028800c,
  0x8000c101485080240800329014598801edac69400380bb3dc001c082f32f00027c8006081982b0000d8803606711c0042080013d0156788006151cec004808000833fa26c8038092c89900001c8060080348102734c80544ffe7c006017016400ea08005db3bcf0080d2040034002e64a1000012026bd4000c51dbfc0006080ae490006188018026058001208048b901515c8060d8f06c00960487c8001e0802b8d0154448018080040942b46c802a080013901d8c88030080568902cef880440d86d000a022c770002ad6b50400440800287014bcc8034237a2c003008002e70800511013bb500620810d35000f98800a2d4f2c000208016bd005c30800c3145d8006a3a8564001808008e103216c80300803085004614800208000e5314f3080100800c2f3c237080c008044c90253508476080150b278d948012020260056e080003b2a024c800208007eb96a400800c,
  0x29cd400a00ee2b4008a03481800060807bc7000bdc80aa076438004014d2e800200231b8001e080164f06e1f4804806ca4c002e080026b01cd708050100003569c9b080640804717005598800e080279b00130480b408199f90000c4800c0801ddb0c7ea480100800463130074802a30cfa8003c080c3830027c080ec0802b4b02fa28808205672400900805f650006fc812e01cf5804c202e49c00840f310400060804ac5003c50801608016d914276480128ebc00007a0805f7b0005d4804808462c005872ff84001a04be4800820578f4007e0810a330006a88006080683f000294801e08001610800449016e910048c615c0002608023590037648022245250001808005ab00420080242c5ea8002408008ad00a410801e0d5ad40008080052731ff0480040d821c008408004fd0560c481a01feeec048c08001370800167012f05018608004433916908040,
  0x80166f0790f0805ea61ff40006080178d000b58805ac92c7c00720c10500012037b540018675b04006808061570002748118077d8401aa08000e905f538802408002a504b9608008029cf000422b86d400400833a7500015c805a080037311ac188168021a38028a0808c8f008f6c80d80bd694017a074150008a08119cb00193c80540b929c002e080664700025880140d1e7000520801e01008b44800208016e1000cc8801e08d523900001c80b2c9e08800300800757002238803c08000a30365108098a5cec0001c5e9ea80062080555b0047148046080239501555880a2080393d0044ac80e42bf194000e080468d002ff080d00805d67005550808408004bd64531880e408001990a55a084820811ddd00046c80d67510b0001808a55770000c080081e2f30001e4579dc002a022ea000a210abfc0028d5d40401040806d4f00130c809c,
  0x5bb18002c0800aab286840803a84c9fc01580a525400ea06f44800060818c9700097c801008001910428c4801e0801ec1005460804a0800b99001a74866608004070e8000807808d6e9b00007080460f2cac0012ab61200062d0381400160801dd7002850800208005b3002cbc80d813bd4c004c080016100d4ac80240801c99007b8480a2022e78000605f8740006b2fc80001418e4280042831fbc0076080028d00c948800c0801517336990801816f02000180500d0002a088027900012c803c0802cb301a5a480540801efd009fcc80c208013df0078b8806670141c02e808032b30004f48450049cfc00408ac3b40066208d10005008671e1000170806a080062f4fae5c80320275d8000408754cd000090802608344dd00074c800608005d1023b4881360803209003a8c802408028df000f6c800e080095906965880100803f3d001cc8802601d2c40006,
  0x4e468400220800713007368810208002c519785c8026080031d006f688004080478300042080180801e4f0035108006080035f0178bc80c62ade18002a0801f970141fc802408001fd4edf2c8014080af6d00051480120aba700066080154103e4f4800c51c4340048081490f00112c8004080019141a5f480a401b1e40058a14f3c00b6080055d0042b080f6959e0c006a0800425a437f0809e12db5c00ba080024b00746081ce03ba4c00fc4145fc054c5e631c001608002ef012b88801808005fb00751880180a2018002a917a6c000ca0899c0006518f70004808000a702652080780800c8324d4708012080101f0810b4800c08001a354ad9480300a6d340018083c329000084807408002f50bb4d480400800223423a8c8002117dd8001009b028001843f098001a076354003ab46d800042c288cc00420800581098f58802a08011154407248006,
  0x808e1500377c800408010510036cc8018022b5400260691400004514ab80018963018009608046d301005c800e0800ed56927408124080d9a90001f8801a080f2a700026c803608135f5003398803a080021d00aaac8030080079f064794803201efa000400d8de000420804ce102cc04800c08555430000fc82281214c4012ca5546c061e080085fa5fd208012082397100024c8050034cac002a0349b800160810567004584803e0e3d20006c08002410296c88060263ca8000c08000e90317908018083802f000100801e09274f300001c800a1d73f0006c08000df080010f06ade9002603154c006608005bf04b74080060659ec002a08009a902dbe08028080007f0800301053251003e0808d5b0004e481c224e090002421e9a8008204b51c00180802b4b0005c48138023a54001a08000430cfad080dc046ed800c8d4820804120806f4d001074803007731c0014,
  0x11c604005a02820001043dcce8012c93b960010e08075d1001c54806c1b190c001c15ef64000255f8b00058080276b029f4080544ba7b8003808028f70060b8800a0852b1300003c80680809805007c5480e208000e921660084ec080509f00043880121514c4002c24c66400302dad0c002a13bec80028027b8800240801aad0bc22080324bd184013004f62c01980800449048bac806217d2d8000a0350f4000e08004fd005c7880a208a34c004e0802cef002108802e01df04001e080169f09ff00803e0808dd900c6d4801c081708700027c800601ca40003217b1fc001c08001f308002ef00e82d00200800a851ad9948042024d600022027c8400860d28300036080194502a484800a0839db500039081041cc358063c08034c9063490803c08096650001d8803408000ef02067080268ae65400ba0800a2124f2508096,
  0xa262f5000014808e08005c9090f1880a808000c5039be883aa08008230c88cc80180800b5d013294808806357c0024cdf9bc0008086d505000034804c0804333005814800e0803b81028ec880880434e8002c0869e0000c080e46d003988804c08105d900393080080800f070014208070080002b08006490b1301000c01ec4800480d21f800ae0815e470002048050038b3c002a082cecd000208800a089eab300003c80800800d3d0f1c7c810812ff1c01aa028f9000e8080095f0378c080200290800100b725800086080025f13003c802e0800dcd0049f880387cd39800220802905080c04809008016a90016a480560899815000088812608013f904286c829e1130d000bc08113bd0001b880ca08011a7000f0c802a08006a12166308024080080f010d88805001d8580094080022d0ec0a0803805ca5000040803acd041e988006032e4400140803fdd0023ec804c080007f0800209043a1d003601ee70001e,
  0x8004cf0d4edc808e080efe9001cb080e682969c0196080049d006d388044026dd0009012d93000a81000017d82fc080481444300028101160001e0800e5d0013a4804e0802fc3064de8800e0550c400101199dc00aa0563380004080732b0038d08014080124733cd7880180803ff100d358811204835400c0080074f0027fc80f63a76b8040e7ffa7c001a08f7e80040819288002008036ad07d75881a803169802d008f75eb0000488014080018d08842080962b27dc005a080e7c500110080241d1988000a08008ef00b784802c08018fd06d6ac804e9f72d000b21f8bdc00080b6d4c00100e852400242d7f44009008005511f69ec80140885b230000ac81d22977c800201022480024067720002203bf640030d9d1cc000c080166d00df74803c0e526c003e01af5001980802629000e8081b6,
  0x1ac4c80048038b78018c4a204003cc080065505aae8801c0d06b0003e40fdb4001c080157d0227048036086a943000030800808058bd008cc08330080266f08b120802e08007d397052480a806036c000808009e357259c801c080ef4d00045c801a54b518008867306800260829543000cf480282dac140060080f067003e64801e01a7f0000601bb340018081583500057c80182494d400360850347000138801277a81c00180ebcec004e1c88e8016406f980011a2e282c00640802fb3003ffc81b61d9e98008611e9f4001e0800de7003bf0801201e80c0030054a0c00460cd7400006080352d0020f48024078ec40066022f20009808002650b219080100dd13000ea0809c2b003c24812c08041ab0062048450086386300005480925b4c6000183567100066040984000a08003770219308002,
  0x9ad60700000c80a253cb68009808015490151e8825622095c00c00801c55000f9c804e08226b10001e0805008041e703b9c080840ad7e80190aa9f5801460801c4f013474805a0b20b80234080a39f000cb0801208007f71f91cc800a08009710072d8800c01ede000060ba9cc000203b830006c080201d004fe880482ad348000a08017f3020ea480aa126740003a08355150006b4805412f30c002420267400c203704800160804fb7003d14807e080001d1d3490805a080003b08001250c1fd5039208227d5001148820808145bd00067880240800bcb010e00805408009434cfc68802c080694300110080360826ac70000ec806a08001250806408180c546c0001e080006708003e50333b5004e0800a990051188026080032948149c80040801ead00294c80440800c73012b9c802207b768001208016af02d0e4809e3d8998000a18801c001408003b31003c480182d3c9400180800955b7215c8072,
  0x8022870717c480c408003e50144548006080092f00531080a8080170f0022e080620800665005e4c832e080999b000180804e080035501848c805a0ada30004804b4e00026093017500002c8070080101f05c8bc8008079174008808006a1005ae4802cadee94001608003476bd0308024cc1398011006734801ba02b11c000e04ea58005208002b300d23c804a60a5a00024085a80500011880522bdfac00e602d80801cc0894ec50000908038080041bb4c6a0805277bf14000c033c9c00240d7a6c003e1956e0000c0c6cb800307f4518001c080092b2f54108036032acc00c80800b8d10c90c8256046c0800aa0800dd50ae4fc816208194a70020508046105d5c00ae20701800021a2f0c00180802c3500302c806a294f000014080023b0201e8801e08003fb08005a700959d001c03ad4c002408055fd000edc814a064db80036,
  0x8149ef00012481240800049161de480da08001df1ca99086880f55e00038080050b005b90805e0801835002afc80140801edd00e5dc80180812dbb00054480040a10d7900000c805003c10c00247229bc00220800e1d17e27880120814d730005dc80c083bf8c01a08e12540016b8e0480008036278001003d4b8001808015050b23f8802c08427f10000e0802a080b21f000d3c805e08b00e90000308038d1ea60005a227254004209e9f800281dfe9802d8080006504c68881d2080003b08000a7076e2502121f102000d808039000940afbd8000c06eeb0004808010392351a0807459e8f8000a08007e1a9dba4802002973400160615d80006960aec00f00814c9b001434807803cdbc00020800565209a6880a80b7538001e082501500052c805e25d3d0000608006491d25fc801a0800e87001750803a07c62c008a2895d80002,
  0x800199ba9df0800a713ed4001a0f24b8000408187af0015c08060113a000026183fdc004c08069bb003b1c801ea8d7a0006212cea400242df1ac000c0282bc00220b1bb8001208c02b300002480320817e4300031080580800de722ca4080320800a3900bbe4807c83e05c009008359630000548188080007f094714808e2e0548015c08009e32fefe0803608006a30528cc85180803bf5001f64805a0800907404f50809a048474001452d7f400fc0816bd300019c804002e77c000e08052a5001ca0802423a838000a0a2e0d300000c801801a3dc0032117190005a0877fc002a0802113002b78809408001f3035280808002be80002a8f854c001e080790100247080301a53100082080774100675c800c03a4ac00060805c0b00082880320960a400527abb600002025c7c0010080795700135c801e0801807001200804a,
  0x80670300e24880040814e75000210801808039250095408032086fd4002e0810f73004800801a0bccabd000004801c0809f43006cb4804408042cb000604804808121db00160c808201a628004408004490b621080c035987000340804a0300316881b20800e27002264822815d8bc040808225d9000f1c801c080096b024c848090080202d000894804e3a5f9000120800a314ab80c805408048e500cbc4809e0801183004f788010a7be4800920800d6943b3dc801209102cd00002080820802149001fec80440800fd135571480520874da3000030800274bfac006a08020c3037de8802a0556ec001208143d700096080202c7ce0005208e05c006c0512640038027dc4000c07fe2c0036b02db000b80812db50002408054080836f000408812c0800bb726ea40827e0452a4008e08003a101573880382c946800a613686c006208052db0388b8833cb652b0000a01fdc40086,
  0x2a1a1c02d24963d00028080489b0023a080500800b5700a28080120f99c4001031d0dc00622912c8001008000e344cec8807408000d308000e5013991021a04650c01f408006f70420ec801008008ad0019ec802a028320000e3dea840240080004f035a3480f072a13c00780a164400361e51f8001c080010d1fbc3080a256ec5c001e080019101c3508006080413b00b1e480360386880050081cd930001a8808a0813e7d002b948034083ca1f0000fc801e087617d0001808060ad304000720805a7700a7f4801e08000bf02da2080320fe6a40010080011504950c80300a3051f00000c800e498560004208030b903cfd4806469807c00b60802c9f0005c881ae08008a536ccfc80e6080d09f0062c084c8053330002e0a26fc00120872dd9000030802408002bd009e28806c09645000620808dd30019648016052f2000060206dc00ae08010250072188020,
  0x800b8d004b4c803cc62174000c0b9884002805a474009e1aa890036608021d7008b5481140c67e1f000004801c0830d3f000114803208494c50002c0801c2f2b78002a080b657004fd48024080023b09792c80200800b1b005d5c800c0823f0b00102480160801b7308dfa880085080b8001c13f9200036080397d02d0fc8012080dfd5003690804e080326304257c80681ed2f4002e0800e17056298802a08007131bd98c8164030614016251d238017a61d5b4003c0375dc0022064e78004e08046df018a2c804208054a90004f8814618d12400040800bfb0cf45c81560803db50017e881080800f53007998817a0800061435f248008274e44003608013930a6af880460803037002cdc804a0800943001bc8804c1b7b6000d20aa454003c080a05b00a95c805a0e84d0000e415cb40028143d6c000e065bb80060080003d080018521e519008e0b4fb4006c,
  0x8242400ac0801fa50d8f9c810208002e7664fe08012022794001426fe0c00de083fa450000c880163e6724003e0847b870000b08096192004001e0806305017e88818a06854401328ec170002408080bd00025880080a1ed8000608097430021c48072099998001e08000df0c788c804c79f10400c20802ec10022708034080011904bac8860e0805c4b000794801636a14000148f3308003a0800d4f088374804863e66400c6080003d06a338802a0424bc000208005ad07433080360807b3700adb4800c082aab500008c80b8080006d08001eb07e7bd003c6872640014a43704004e4eb08000580809749002670800e080481d00c3348004080359b00a3148084082475d0000b4807a6df250006a08006173f7554806808001bb00947c80886a8aa400240801a03004284801a0801c190b518080720800427080061f006fed005e0820437000a20812808018b9000a9081c01b44700092,
  0x110500003ad62bf4003e082ad670000d0802202124c00242e0cbc003c0ee88400e0080800f00d76c8016080016f00d020803c08008ef00a0c8803e1446ec001c289ac400840808ce30015b481380800eb900504c8194080004708000596b809d0180dac09c012c080395b0043fc8010a2ab54007a03fe0800c63520cc036c0d01fc0004082c1400480804db3000bf480140811b4003a0e9fd00042c713c400324bed9800040dc020000c082a6ad00025881b608001070229a48024080001727d374807e0803c1f0425b8802a0996b9700000c807e8814480024daa0000050314c2000063a46840022126390011c01f17800a230db1c014a08001fd08004d5007d0101921be2240088084f681000264804801a7fc008443071c0084080050b08e9448008080e2cd00014c8034080560f001a94810824816c00d4,
  0xb42ec0046080098902c4608042907d04006c17868c001ec8ab88002a7174d4001a190640004008028d907f8c0801808c010005a0800e173a083c81a40ef07c00d2199cb004b6080077301601480c6080134f0060a8801a0801b230969dc8042649f4001c00803bff0051c080c0080051503aa40800812fd10001e08260c90000f48016080637f00ded88074080029504f060800c110d5800100803103002e988050080035b012ab8800403918000200800cf1009640809408023a702e008800217102c003014221c00060801727001da880069b3d5c0040081984f000144802c02be4c00103cb75400e00803d970117a4802808003fb00a8548110086f18d0001fc80ba080041bc7c90080c639f35c0348b1391c018c143f6c010c08011f501f9d4816a76472000460800bb9002ed4807808002cf00e58c800e0800119b351d8802208a3c090000cc8002,
  0x801bd707c944806e08003b90dc6e88004080ba2b0030f08044080179f001a68801608492d300045c804208271a30003d8807a876e8c00c0b4c004013808243cd0001c4809c1cecc4008e080008303cf6081dc0cff380394082f35d000840803c08011c501273880240800c4111fd0080189d67d00036967ee4001408003350132bc80ba1d3ac800a6081fc1f0003fc800e035ba0000609c2a79000014808e08963a9000018808a080016f18324c803e080f58300324881180800af12791f8810a08760e500004c80a2138da001da53c1ec0432080621d000a18807c084e23900009080120800101027aec80360800f176ae480800608004a3028c4480500800fb300dc6480b40801a870063ec803a080350901216880b436b6d0002c08002814ba778800c0804dc9001ca0802e77c4b4002a08012bf004f50803808001cd0584008078080ece90001108010082e30f000270801e080e52500135c801802e1ac00780804fa5026b8c8014,
  0x8003971924d0802e08017a504331480300950fd300000c802c08aa04001208010f3007a088034080106901f410806e0809e6f0001848024080464301a2dc80ca0a138800985e359801ec44959002920c14ac003cc1bc9c002a295ce0010ab0291c024cc9bfcc009a02ab400008491dd00004080006d02bed880e48479e000560801e13004abc803c08001618f255c8024057fd4004c0802849034134810e080002f080044918eac100360801931017484801a08004251c5b60802a84b2f4001e0d6db0003c0808b9100495880109412380060080078d037d88804e7d675400844a0ae4065a205da0008608009a900304c810c0805347003abc80560800c6d0333d0802a8949dc00b80807dfb00075c80060802e03011940805406b898000808004e10f52488006080055d049f6c801e080033d01e1c08006080025107892c80b424289c006008000ad080026b01b4f5010c,
  0x4411c0066081374d00066880120800125100a0c80e220697000322fe2c4005a0802027094f58874a080038b235a8c81ce0c1dd8001609db9c0012080082901fc68806c0800d5506d1a080180800b65001ad0801e0800a8553153480087f9ad400660801d53002f488010074298007217db64001a080033b0db2e080663f3c94001c13dbd4003608001d308002810418b1004406ffe8004c08013c3049470803608043cf00f2f4806211576000fa08007550b45dc800e0800df30d15f080720801d3f0017748072080552702c0c88006021fc4005e04d280045809ec1d500001080786324e0000a0800da30ac20c80121944d8002a74cb4400420801d35002c10806205ae2c014e080010772a7708026080003d3a979c80f4046f2c0150955ca4024e080179b01e5008040027780001a20e874001c5715e40002080014b720fb080700354900020,
  0xdd7a94007608016d300bd60800e080894d00455c800401bfb400205017fc00706391140074080266500241c800a2237a00018023f70001e0763bc002a08008db0ef220802c15995801060802861000654801408006fb2139dc802a0800287b99a80802e08ca72d00006c8032080031d1157c0809a0828b97000c2480620800d6909f128803008010850fb378803c080650004c084db6f0000d8803c085442d000060800808bf9000340fb2f8009c7ab2f0067208015bb01b77481ec0801d690451a48006b4a4b80050080109d24374880360763fc000c080142f00842c80120807e2f008260805a08c00e3000094802e0800f530332d0801429c2e8000408001851064a0804e038e8c0036080b56f000b88800841b1c800b4db05e000300e510000040806c1900dfc8801a0ca42c003a2105d0001824a1a0007a082603b000a1c804e08132970004d08006,
  0x804e3701a79c801a32a610009a080198100d7ac802a08000e308001c909d969001e08179ed0008348036064da0005684ddfc005e08008f500640880267fc8ec002a080020b0092a88078091e3c10000388012024d0c007008001d308002d7056ea5005a13413000080b2d2000940800dc9007e18823c08006550d5080813808001a51369908082050d54009208037ab0017988046080061f00e8bc80c6080026b00e2b0803c2042b8009008008f9085b4881b80800d4f26b688809c0802c810a13f080100fa95000260800137080015104339d005858983c0002040c10002a029c3c00b2080006d0312d88050080038f006268818408030d1001b30800e080c3b5002d0480120801ac9036cb0800a08002c547e9a4804408003fd00481c80460802a8b074bf880720805d67014544800601d628000c0812323000120828ace42ec0430080134f11094c806808f2cff00003480728295b800600802e1f0060988028085a28d0000a8800e,
  0x8a4c23000048806808000496dbae8800608008a5cfd00c802208096cb001c68800e0815d310020a4808a081212b000118801809c63801bc08605210000b0814e02e614002431feb4003801d23c003c4d833c00940a5e3d900000c80480804fd9000e94824206233801ae0800f5b00861c80080910b40016080f8ab000150804208007eb06e61c80f2684728000a080a2bb0012fc804a08000c708a4008004024528016408022850042d080b80fdec0000e26f11c005808743030000b4803608000437c58b8808049a4e80016080571f000d2c80085f409400700802e3f00651c802c082552f00074c81000fd70401d008003b901a894801602a828008c25b4d0005a08003730066bc801208eec8002410b370002e0204cc005a01ef000044193528001008075b90046f8804e08002e703db5480c608001198d72f083c208016a900586c813202ab080082,
  0x800397b0e6b880fa0872a1900012c8030084cb4003e07f9b800cc082b17d00010081787a89b00008080004318dc0080105b23600008039790000c080259302655881e4081e9bb00009080f201e35c0232080008b01f78882e20800089080027708253d003c24ec1c00020816b1f0000f880060c526c0028080279b06a224802c466a440012c1aa7000340805707000948802ab5e3240062a9df500048080bfad006c8080280801ca308f0d081dc0876c8b00002880ae515f14015008018770e85bc80700800cf10156fc81680834c5d0000fc807e0800125bbd8b0802c0800a7b065548800c080010f2d6160801c0803c650533888002080017b01415c800a08000fb080028d02685100440a5c7510000088016021594001a0801127009bc8807cdcb5d000ce4742bc0310a27ecc0038080068300a604800a08001cd013650801802f040006e0c79dc003a0801d75001dd081b6080148d091cbc80ae,
  0x29714001c08001fd00837c80300212c4001408341650004848006a831a000580832b7f0000908008080164f07436081ae03ce4c00144b5bcc044e2692800056080e4d3000efc804848f92c002808000d30215348012080019900e250801e08019ed00fccc80b0038a64006c08003f501249c805a0808b5d000698801c039b70000e08031f7000844803a050b20004408003ad0b6fa880400829c4700094880180801a2102d97880c003829800620800c731bcea48028087b473000054801abf4c2000400804fcf007e60801408594801b006b91800fc0531e00010080052700684080020800557d4eb94804820df1c006413022400060801b3b0130f88150080116300ed4881280801e8f001478845403384000e60232cc0024450e2c00d00800b6f00f5948014080edd9000ddc802808001f745c33c80c09a04f400061d89680008084dec10003388048,
  0x169530005a023a0c005a080514700e688831e0eb5b4000c080010d080022d0fce1d0042081104d001290805007e6b000063b00b4008a0f5b1000240800de7001ee8800c08039af0009108078c018400048094a4d900001081367189a4001a08004090301f0804808000bf0800125166c0101800800bb7033b00829a08092f3001acc803409e69400240800a9f045b7c800608000e30427b0800e080175d1e250c808208005bf0c8130809208004fd40b29c8402201b38004820c528002408006651951d08016080186700ede4805a2a6750003001fad0003e03da5400460802f4b002508801e0800025080028319878d0030167fac0006081cdcb000900803008000d3080020b173a6100480803a630446d0802c077ea8000a12c9e4005a079170001e127314007a083cc000220800ef9041a0c8120023de4001a042ed80064080006108001198cf34100e008021b300968081d8080041b07cb908152,
  0x80121d08bdec803c080d873000dcc804e0b123800281ab0f80014a55b40008e080014b00bed480a8080550d0006cc80fc0800dcd0ad31c814008008590dcb4c83000800e751792c481f8080041b005374813e141710007e030d9c000a0800b15043920803c0479b80002029edc001c0205a4001e33297000060802159069abc803c080ad530001748090505d1c008c08029d5001b7480640830d5d00011480ea3d546800a20802e7f002f3480444c684400280847e6d0002c480240800371019194801402485400b80b577c001e0802bf9043560808a0803841003c3c81b008028d9000b348246aca0a00014081b14f0000e880180800c31012008807e0dce7c00d605a3600066082710900030c8062063cb0006007eb50001e08019990128d48030541b5c0028081080500141c80242651dc0068080060702701c806625d2c00012080fdf3003ab48046,
  0x82d9af0003a4822c082d2750009b4807224c780010208020ed002184846a0800af34a639880340800a6706a5c0801e32bd64002a02cfd0001a0548e40028080067f8f2d3480ae01b4b000320729740010080002906d7f4804a08122ab00021880ba54e354003a08441d9000090803e6705ac004004f56c000e0805cdd02a0688082080178d006b04801a0801625003b80801e634814009c08000c163df94814208a97f500001880f603fc0c000e0806f8300a58080480800283009530803608016e500100c80d808095b70089cc809c69bfcc009a04234804b0229848004a27f154000cacd30c001e3021e0009008031db01fc0080060800101029a0480280800df307a1fc8012d52b8000d4080009d0e21a88036080124709f9dc800a081bb83001848800608046c90498cc804e8df33000de080179f036eac8098080095f002914801c038874000e0800c070018d08012,
  0x80335f077dd8806e3635cc000c0992a0900001c80060800175080035503d9290036078994004208000e30d8158803a081058f002cdc800207684000540800f17002438804c080024b4e7c8080500e2720003c4c68c8003017bf280046086bed500009c800c841a34000e30e908001e09135400040803a6d0035648074084ff690001b4803c0800bdd00d1e4801208392b7000080807602ee3c012c0417e401e8080103f0144f48034080f95f001374802c3c412400820a771801d008177c70001a884060814f4d0005ac802a24b9b8003e080118d01e5d4801e091bb0000c0201c80018080184d0210b8805208000e908001750e3d3d003c0c984c002a0805cf9000828802608093c7000334801e08001070de2b0801c836958001408002d70080b0803602cc0c004e0802e070150688070080163d01ca28807e07de2c009808090fd00e4d48070080160700132c802026a70c0030,
  0xa2ba401140801b4700e2ac803a08082310002a0800c08047230176e8803208459d300010c80820419a0001e08031c300606c807408037a300080c800c0710bc00760800a2101f248808a080489b00e124801408084470031f4802e080009708000e3a6bd21006c0814c650019f880500207680058200000b912af884aa5190e4001208220af000cc08026085803f00008c807c01f6a40008080017b06595c80600c133c0022080122900100880c008002830c544880360ae6e4022201dc280056213fa4005a080021d0496d880a8255f88002e0809e95007e0c80540800337046824801e0e4648000208001a3689da48018020be40088080001f2486dc80120870cf9000120801eceec8c003883828c00180803f41000b44800653f4380042080edf700049c802a4aa9e0002808045ad009c30800c0801c1300298885b20803cc7019fbc8294081f85f00033c818c05559c00320826f410000708004,
  0x202540018057d7c0016080153703a458803e0801f75005e8481241e8c34002c0818955000ea4800c0808e7900060480ac08170ef0002c4800808002c502220480460802e19002b20800e0801e070480c480580b04fc0012080023b009e7080500804ac3003430803a0804f6d00072c800208000e50ea9e880d20801d3511e054801608006a30338e885fa0800493020b44805c0800e5d080a2c8012080c28f000b088010a56e58001e0ed144001855e56400200800c730015dc8094050c7c000608004bd06dba8800613881c00a830231c0002082b2650002d880300808fb3000db8802e08022bd0053dc805402d894002404038c003206f818004c08448f10001b08006081ef130013ec800e0497d8004008070ab01258881e23f28ac02a624ed58001e08149e90000d4809a027d68001e080332f021fcc805a08007db0035b880c608012bf005d8481221653c801660803a5b0020348140,
  0x6695c004c13779c001e0e2038001408005d50dfff0802e08593650001a48012080006d08005d1047371003e1f1abc01c07a1b94002a080011b03de00801408003b90225388034080358d00d770805a0c1f740050080006b0242b4803008001bb0800455016595005819ccbc002c619bf400466a16280092080bf5f005464809c02b574061e02b93000dc02fc88000208000ef07de64800a03864000300802291127320802c0813e8b000cb8804cbe8cf00008050a2000180800cb90696d080287a8b60001e080355100f7ec804e0862df700007880c80cd25800ca0806857002f04800c0818a750001ec80324a0af800300285580016080013d1b7014807e081ba000020840a1b0002848178080352d00624c812826efac02a66a9850037c0801a2f001f08804e586adc002408002ab04fbe48018aa0964000202b24000360880c570000c480d8,
  0x2c41d4003e026248000408023a700bdc080062f21f4007e781ab80138094698004e049b9c00720800053080008b1e0049004a0800a8500b954801803065c0010644dfc002408000f1106614802408044a5021b4c800808f344f00001c8090077ecc01aa0806f9d002090840c0810729003618808c2523a00022060d5c00420212b8003c080075103a620804408001f719efb881d2071b8c001a03ce00001c0801ee30124c8802608356050001f4805447989c002408005c9015eb4800a08045490007f880264ba42c001608009a9b0b800800c08002bd091788800643149c000e03c74000c008002b30e2240805a080037100617c804c188db400502cc19401b004192c00e41fa6e4053e46a4f00098080e6f3006980807c0806cb3009f1880180aca880060080024b00982880240808bfd000510800e039674007c9e5be40038,
  0x20ded000669c3324005a080049d0056108024080070901df88802a0800617041cc4806c0803109000e4c80082cafa400ac080055d19eeac808a0eeda00086189cf4000a35a18000081c57f000460805bd5000b7c802c080a56d0046ac81841443b403f240b9e00256082b37300012c8110069d540012672730003408029a1000df8807e079efc000c080096b01a5a4802a0800b1b17ad20807408087a10017c88034080016717c370806c080064712b7a8800e090550500002c802a080475100231880580803497022d288048ad95c8000eb13b8400ac080005905715c80327e97d0000421cd08001a24052c00048a3eac0122080033badbd3880ba10601c053a08004d5003640808e0c70ec0048080074b031c74800c080061f03210c803cab9f84001897e9fc00184a495400486a4874005008006f10b30fc8012080006d043c908046,
  0x806a8701838480720800bb900aff88048028428002649f8dc001208001cf00d13880407eac3800aa01df2c00a01c21140032178390001c080065305251880020bd115f000004804606a8a8000e0803b5f02e244802e01f7d00006d4f2740068080cad9007b64802408005db06665c822608dae0023a0dda5400c21736d801c0548a1800f8080004708000b50c78f90124402390002a0800dd3010b84813e08124b1003c608012080015d0283d480361667700018241920002c0293f8001e77627c0024084bcbf000074803406eba40014080035f004c7c803008039a700278c8036080063d0042288048080121f13d578c05a0830ed70002ec814a588b9002ca708f7c03de44144000420800595541c0c800a14956800365a84cc0140aaff84000a212d78003e080dac300076c800a031d58000e08046c700269c8076,
  0x803dab002eec81dc0800265024f2c80708126340038080050327aea480460806947005e808056081b37f000ae48010080b3c5005154804e523638002408006230a43708038c455e0000a15e15402a208008f50028d884a20800dab00ac4480360802ccf0329b88068503698000a0fd20c002c38470c000c067d84002804497c001403461c004e0d81f000820800a9f00306c8056080aabf0014c0803408018490c6b8880305172a8003e1774c4018a33cf780014087c85f000040804c08d71fb000078802c08001fdaaf630803004caf0004c0800e350ae8e8800e08001cf3b2814802809bc73700000c80022e1978001008003e503adb8801208000b301ef9c806802e97c004602b3c80024080066553da808014080008308000c50632d9005a0802519003e0c80d67b9168013e2a1d0405660823b1b0008f08024082ed2f00008880242c4b20007e08041590126c4801c,
  0x80326303939c83ea9376f8001e0800a4900726c80ae080526d000ab0802c3800a800120801445000b54805a666020002209ad6ad00000c810808003371e420c80360800067080009d0463e10012100024b079554804a158048008a0326e402fa0800a75002360803009bfc001323c854c00480800ddb1789b480040d6e240006080094d002f58800c04cb6000664e22d400e040a7d402e80801a6900211c81900800cb911031c803e0802ea5000e48807e03e774001e0a721000a09e115000540839ba10001c88038019e3800040235b000060a5a14000c66a3bc0006084721f00036080660801e8f0160bc8026229c18004601eef400e00802485000f4c814a0e52c80052a66254001e0804601000408804ea0a5ec00601b6924003e08023f30009b080540805fd50012088010029838004808003550229f8805c0800d8702a4608046,
  0x807f15004bdc804889961400660bf410001e07ff5400180800049080032b079a8d00220810213001080802a9b26440036bcde400056cfd354038498a99400a00890f710000cc80600802c23000ec4800c08125150029dc804e0f3318006e0806ac1009de480400803871000b34801208064f901ce4880442caa1000480800eb73416c0813235f93c007e080136d12f22080880800943049a7083c0080298f01527080360d8c540032080e5cf0001008018098b4e3000010800c658ee80034080103f0822f0803c0801cf301ed3880c60800ac100201c803e0800f47006650800c13961800240800a93d614b0807008051a3023b508006190c5c004a080013302083083e8080c2890089a0801408000a3123f3880120800e5d00779c800c7538e400660824c1f0008f0801e072fd4001c08007cf1c9d34804404d68400343003e40006551280007a08001cf0d4abc80a2140a880046,
  0x8c85000f008024850069908008daad000082080134f01a84480024ba5f8008a0816727000b0c80a8080553d02e964800a1b9180005c1000013cef9f88186086fdcf00003483300c67e401808c302c0240080006106a1d4800a0802501002868803e080080fa9018c8004373c74003805567c003002aac40004082d4c30000cc806e0802ee70a6fd0802a088f5d300001c8006076610000480a7f8001208069b500a9a4804808018c10127d480b4080457d00044480060825339000f00802a08006415a9d5c80620800185026ae885e6087d4f500003c80aa08110e10015b880540800259080044500b621004008010030017a0801801b3900008080031d01b760801808009354628b080100800047093d5080269208dc004019863c0006274ed8002a5b575c000c080010f0f384c80d2329c88006221a8a400a80810bd700438482aa08210df0003c080e01ebb000004081cac30000d880b6,
  0x800a8b084ac080e40809409000208805a0802a130121c484feaefa18003c080fa210011b0801e080109d000f2c809a9ed66000243cae1800680a32e8001606110400620800a9f00e0a880461feaa400b408005d5159d8c80240810d1b0011ac802a30acc8003c08044bf024450800208030230018948078082f01b0001ac8084052c3c000408038d50084fc803c01b0b40066100003b080004909ee090138036438001a0aa33c002208002a54211a080964e054c003c08005ab01001482764e31b001a4025c08023a08002e301ed2c800c01b12c003808001cd035d0480226de8e80036185d3c000201b148001e080017b2610ec805e080094f175aa0802c0802c3500c3e8800cd1afb000d2178ff4001ebdc77000186a936000060801537005f3c80300803209002324804c036d8c003808008a500fcbc803408012d1006c9c80140d8fbc0016,
  0x1e2248006408020e703b9d0805408035bd06e95880360801093532d4c8008080096b009484803c29a78400280802513000654801e4bfe88002c0b8090006a080155f00102c8020080df870007fc806008a4cff00004c801601c2f0004405f8780042036cdc002e089f977000078802c08001990408508022080028706d04480ba080007108000ad9741a9002408002650f20d08090080001308000e51c97d100800aa770001c0804553000618808c080e471003f20805e0b2a9400b408002dd1701b481c27f9d58065c71ef00002e0805e49000e64802008087c500026c8064082097500021c806e080015159eac0801c0440580032040d9c0048080015bddc2b4800a080055d00ca80801e080034708004b1008c6500140811471000b2c800408002817d0ed4802c0808477003e9c80360801f01019bb0801c0802329007ff880680803e2900054880be07ce9c002608180cb00058080a0080096b00354080b040f0a000340844a67000168805c,
  0x807f79005b90801c8bf398000606b34c000e08e810000c080444b04afd8801e0805149004894800c01c604001001e8f400320800503004f40800a914dcc000e080061146ffd0802808007ed511a40808c0807a2d00f3b8806a030744002a08000290bb800808608001cd080052700cb75004604e918008c0802c39000970840c02c8f804dc080024100e180803a0803d330061d4800608002c5085b00803e080004f05e9ac801cb88d2c00028225a8002a088a3d300002c803005cb0c008e0806ae7000498808a080089b89edc480120ee2c0001a08121cd0002848012080474b047a38805a0b3e240046087c42d00010880060800bb701c80c800c08016d9010194800203dd80007808019ab010670804e31fde400aecd22c8001c08002592956e0803c082a155000b28810a08d2a1300001c8090082748b00052c868208003e50462f0807e0e00340026129c98000c08013eb097d50803c,
  0x80187d13f89080020837beb0002d4803a1e0b2800620823fd1000cbc80d202a6700168025a80005208000a32ff03480060d8930004208008ef003fb4808a73333800420b8914000e080286100119880100800b6f03f79880600755b8002c08011ef45bfe08006086634d000074804056c9dc000e09eca804720e5bb400a801f43401d009cc740192168d400004080144d005088802a080060d283c8c804e0d25b801400800d874fbe788034080226312f2a080540800a67004bd88032080064908fe3c80060812ee7000988809a080569b00543c800e0802011016a98802208098f500156c800208eb399000070805a9c9694001c25ad6c004e080d259000348800e7cc6340004080052f0155c4801a5bc370006008003f50243b08070080006d080016102871100c06e1c300518080007f51260083d62e406400367e4f38001408275c50007408040c08f400098,
  0x800185012304803a08372d7000198803c0a7e800024b1b6b8001419ddb000287a49c00012293ea400082e0edc003c080047f8c65cc8054048c040024080617901dbdc8054080276b056dac81fe0daa8001a408004250063c880d608013d5036da480060803a5b0040808006080128f2cabdc80721a4c90000814d2800010cb5620002ad72b0c00786cdfa400480a8e4c0014080007f08000f11a121500340800815061d7c8014080014b013b7c8040085b0c003e080011909e72880043b8050002c08049ab0015e880040809fb30062d080429051fc000c09281f700003c80540800b2d00e2ec81525b11f8026e94029c0038034864019c080d2890064ec810a0800a810056f0843008000d3828750800c1a0d18009c08013ed001140800c19d2c8000e3fc52c001e9e20d00018083dd3b0000e080102356800072081e20f0011dc8036,
  0x9930001040a2f38001ea8559c003610000474021f080b27022f4003e0a1b201000010855209377f100003480640f1c14000608036f7002c888018ddfd18003208000d308001d301b05d0022080775d003120800e096134002408014cb0029e4802808098f9001ee480a20850611000078802608010030433c480100d662c00060816da7001ef08096068ed4006601b5e8001409b7dc900001080fa080035f006d44805a08006a10040688044077ba0000a0811eff0001a480e608000d3080016701e281015c0803a03055a488078083f4f900024880280f0318002a7aed4c005a04038000723f04a4008a0800dd30131888020080039700e978802201eb1c00f0080011508001e70be20d00200ec20c0016080452b00040880848a50d00018080040f07188080e00800ce50388c081929ba40c00d806a75c02be9090d0007608017b901872c806608001331070888006cf3f540020,
  0x3bfd0000808002ef2efd8080120cb5ac00160800455043770803204d9e4003076d914003a1021c8000e0c63c400600802b3d004364802a6a09780064080047f1df100800c82d748001aa9cbd4000a08000c50ae1e080420810d230005c4801802b194002003c104006c8877340072080163d003e90802a0803ec300c4c480308d556400240800b65003bd483067c45a8004626447400080e37ec000c080485502845c804ca651a40074080c88f00385c8022078f90005c096c12900002880d001aef8007807324803664792d401aa08c36bf000018801a0800bb9002d1480a0080041902c04c802c080c6cd000184801e0804219007700803a08057e502055c800c32bd7c001408004ff032d2c8078080406705e0ac801e0800c7315b72080460800dc7002c048024073e240014147f94009a0800595002d30801a073e7401de,
  0x2158ec004e045120023c08080030025e8804e0801aab1a025480766e1ae0000c09f4c8002a0c0354001e080759d0144a8801a053ffc005a08103c3000730800c07c198000a080141b00e8148074081aa3700119c80a601a67000380800347185b00814e53a894019a3556d0007e36b3d4003a08000a701f440803205040400880800a21006a74805419841400a40bc65f3000004847a12030800ae094b8c000c08057c50246ac805e080132d01198880020804e53011bac803c7346b400ae077120001002c4c0000c0802da9000b588006739ee4001a05bbb800240800e3b0145a080120599240010080095f0b3244802408031730006cc803c080019913f3448018030b7c0012086ed190001f88030703ed8001808000b51eae78816e08000fb025b0c83f6080258100153080e4639be801b6080094fd2335480a4080191b002fcc8172,
  0x8ce24c000608008290219f880ee024f3c003e9ba910014e08054e90003e4801e22150800440a16500024080156723b9e8800a081250500024c800c34ba5c001e080000d189c0080440800f430028b8822212685c001008008e10a7094808408000b308000d3111bf500380800593167fd4800a07f518000c70deb0006c08007cd058ba88038097808006c20075000240391b803e208138c70008dc80c80800883006994803a080001f3519c0803e080065301ed9480120801dd70558208016085693b00018c80b608058a300e228805a08029230068b480be920e0800061b9f54007a6703a800c4080a2910003308126053d6c00aa0264100196080265302615481260800683044f28800647a99c007e03f5d00008041920007e1165dc000a080259705ca9080140800f3101037880240818415001ba080460802e390045cc802c049dec0160816c6c0180,
  0x80046336a51c8006080548007609330c002c0d8e740052228c30007e08068b100210c8110080c8dd0073cc81c808000ad080016704f33d008805888400d20635700150080002f7f2c90801e22d01c0018996a140056080022d01ddf881180800e4b0d29d883cc080015bb4ac50801a028dec00720809f8900021880524232940008af543c000c08100c30004cc803c2fb75400540893440028022df400b60800c91145910801c0489d8003c0d9ce000201c4120010e01e1f4005a0800239310790801c1bf7f8002c080021dd5620080240804423000358800c0800b51001ae08040087504d000060813a03365c002408334430002ec801008004e100fbf480082b3a3c002a080019100f0a080480801f510011b08064ce35c800389f9088003401c4d000aa080045d03613c8430032bd400f8080014b08003130177dd00760220e00056,
  0xb817dc00700282e4002a08005cb014148811608054f702335c803408001b702175c801208006f10024908044081dae3000b9880041fbde0000808004072514d080480818d5b0026808006080015106221c820a0801039021f2086de5eb404002a024130001c08006cd002ec8805408002e334fef080149f6508005808018350009d8800e01f0ac002808007572b908c802c08005290078a480042abeec002a5f3208004408001a5023650801008003ad004a708054136368002a0800a99006ffc802671ded8001c080000d1e537080c008202370000908020080025900a5d080422a26b40018080780700028c8024218edc007008234370000fc8110080002520519c81722fc6d000f656124c02fa080114711d510821c0809e3b00346880980805d0502b0b8802408036e90006e080c608004a320027c801e06ddd80016080004f08000b31b80650008080011b00cb9c800609f490005a54d2d4003c,
  0x803c1102b518804a754f6c00c691aac8008213338c00680a3d74006a081cd99000f0080260cac7c0028086a9cf0000fc8090716994000608a11970000188024080052f002f1084a0080521500bbf080a6095432d00000c824e0815995001058823808005ad5ecb4880140800f4d0064d0803a08001e7013614800217e778000a080364d05be2480380800bb70014bc802e04fba8001865a528000e06f8d4002e56d450002441d4c8009252c2a4003408004e10d6134800827446c000c08008bd2887fc806c0813157000a64806602f87001020800b9b07a6fc8046080149f002d00808447c568002a08005fb003c84812808031ed00053c81d89a1a24025e0802159007398829408018eb0309c0800c02a288002c080448300061080940800b51012d388014080006b08002091a98010006056a640036080aaef0005f880a2080201104ac248028080188f013284801a0804a0f0071c08012,
  0x82771b0002e4800a08006d30308b8803008002dd0446e880ce08008e92926e480060859b09000050806c1262480088157698000602801400ae080a4d50038a08042084ea2d0000b4802a17737800bc0eba500180080016102723082ec01e1f8021c0d230000ce16ef940006080178d0024988036080032908003e5007c65004c6742a4000e0800821003d8880a26ac73c001c02433c007e2d06c000ae08319c700009c8020039404006408002e3005eec803c080045d005f648078080001f080085f073f8d00b60800a7500305880d00800779a444f88036bed16c009008002cf0066b480060b7f90001a01c00c000a08000b32191988068020cf800ea080240500122c800a080049d027e108284080b58d000d1880a80801d7d00372881fe080050b03e40480de08001910098c080160800c8357332480080802479090cd4807622b9d80018090c30f000018806c0800a1f4023308020080024b00b3908004,
  0x80335f002df0805a069d5c003e0801ff3001060802ea5f504036022215c00e4080e43b000f3c820a030c18001408002b3086b40807608001f300d7dc8026080f367001378802a08096ef00c4548090022304001c0808f9f000534803e083652f000560804c02b36800200cbe280060080e08f002ba8801608016e51b579c8044adfc0c00900848e4015c0800d0312839c80220800035048e5880062000005b8b444801e080065b01a8b0806803fc2000b208002d704020c80420802ba50c4458803e0923f730000148018886604004e2cdfb0006008045d9025c9083c00836e1d000170830608191ad0007b480240803367001b348016020490000c053e68003cd849e00024080c6a90022c8800c080015d07e900803e08003350fa8a4800a0804c9303b4f0802a03bf1c008a081e5b30003a8800c08006bbb4a11080180808f99005c4080240803df30225488012080221b0120b48030080392505661c8014,
  0x401aa0003408001a313054880380844a1d0001d8802e082e62500039c803c60cfe4007e08003e500d1888026086d2c50001dc807e162d700010080234504c1d0803c020d780008080026b054a48800a08004ff164c9480903ee41c01e208033b900049080d801bb20018a08010251e06fc80360bfbe0010a082826100058482a60829d4d000b80804e025f6c0036080642b000698800a16fc5c003608013190019388024080259307b510803c08250d9000108804a08000df23974c8022036de000020800cb5001474803a1cbaf8004208008ad03057c80248080ec004208023e3008ef88044d123f002dc033388001c0813c87000660809c1900f800180d3278003c03684000380800b9b0038f08028cdae80004e0800823001ee48030080041b79a07c8078945e94001e08054550037c8802c0803ec9000400809a64cd04008c0806251001424802a02c4200028,
  0x36bb8004e080068306522c805c02b9c40046ca90980086080ce6500040c80180808f7100d33c8016080024b08fdc0802c08004eb053cf8802408011ab025ae08010080b747000780800c08007570070388002080363b000c8c800408008c3042dd4801808019b5041f4c802a08005b344d7f8804408003b9092a50801208006791c519c801e3fa9d00004024bb801b26eb6fc03187faef4004064ac04001203ccf0002a05a54c00320803f5f0019a8804688d24400505157bc0082080903700dba8813408068bd01a62081ec185c7801260c256b100000480100800cfb20843480ce25fa800058080dc510003f0800e13dac4000a08002f5080047f00d1a100022cfa14003a5e20d8003002cf88004e1f2f9c00aa03af280040080022d1ebf8882f40fd53002542461a800060800fb301025c80c6074a500010080023908005d1006a5100360805aa10132b48002,
  0x4bd94003c080dbb90004f4801c080020900a5cc8006037b60000c08039fb000708801408000df046fa080120806647015ab4800a08010b1000e2880500809fc100a108807c096b70001208005ab0322448036080089b2580c0803250d2a4001257b438004608001eb023a6c80081fce44001e080006b5a00a0802a06bfa400460800985009000800802d410008e05d12c004208087cb009870823c0801dc50011f8804e080501b002b9c802408bdb89000044803a08008ad020280801a05c1a403846b0824023e422e98001a09cba9d00001c800a080008b0800209077281001e09f42c002a080033b3619b0803204031c002a4476380052080055100d17c80068b0b780078ac9d88001e080028d04239c800809f79c000c08000a3080013919ec0500360e99d8001c084fa7100003080260800c8300332c80960ab6f8055008000a708001d303487901ce080009508000c701a545402608003a13377508004,
  0x80000d08003c7138d01001e0800fa317a37c80289dc344008028028c005221ea30002609c3d4071408002810c4a5481900800641824e5c8096061ad0001269ee2c0006109620002608051c1025de48006021988004801f3880004084f55900003080081d72e0005208014d51446fc801e08025b1002400804208000c717cba4800e032ea0001c080871d010db880420802719000c5480200803ae500094c807c27dd1c0080089c2c900001c800c080413f00f3a4804002b9d4000608000b508000f14291c90014080151100676080b2363aa400021cff18003a92c10c000c101b44000808010c920b904801e8700e0003c39ea580012082573f000dfc801808011d70e47f4803a0800c5b002be0803e0804577002104802208075a100b160802042e960007608031f700591c80d8069dec0582a18f80038008002a10129808058b898f000144263080006,
  0x802b3f0007a0800a029de4002c0f3a9400480805e1300088480460800e3b0048a8803c08024bb003de0803c0812be9000348800e08007730112dc80ee049bf0000608000c108001df05ecbd000c080134f11f4cc8030db1a1c002c08b7545000034806408003f1014db4807473ec7400460801349003468800c08040db02ae40808a08025bd0115ec801a1c9868001021cca80036080232700408c806208417a7000158805808000e9080098900fac90120dc801805c40bb0b0001e08012d13f516c80428025f00026080594b001ba48034080244d07e3248026080149f0015d0805208070ab000b7c809e080469d0031f080180c4460003a088a38500003c806608021fb0037e0805008000c508000fb03dd0100a6080fb4d0006e48038080607901f5ec80060c5dc8002a051d6c003c08003fb04c3e4807608008c37f7880806208002f50209b480041a81c4000808001c11c564c801c080019908c7fc80140804a45000d1c808415656c001e,
  0xdb588005008069f70025a8801608199ff00015c8024080026b080048b006d1500ce0801cc903023880220863f4001808017d500b3dc800808001cf7a65fc814a08000a70231e08036c80d0400180800d551d7de4802a08008dd023d7080d00802c41088cb0810e08004bd01b8048312d8d35003a83b7900002c033ef8003a6f6b4c001e547758002008072670045f8809005d6b80042021754000a08004550036008092093128100001480de08018671c4660800a080092b0018e4807a0b192800360800373078acc801e29c0300072039c04004e080006d15a130803a08032d1016014800e1c23e0003c0802881001a9880280808d5f000198800208017f5018284804208007519d9c70805204b6b40080035e6c001e0800a7b25b2f0800a02547c0066080076d0dffb08026080b82d000f14819e08009f5014c9886003b11b8001601b114000608000f10201908086041af40192,
  0x5e9d04009e0803b710004708034b691a8001886d2580036080009d02dc0c800e0802849019210802884db6000663b661c001223a5100008081013b003020801c0802e37013a588014112900002a080083f003b2481f6080b1e50009c082b4080092f007df88154080300100f030806204870c025008001eb08001f307af6500fe1b8d50003c01b6880024517af000106f1cb0002a3999cc003008001cd01a70c808c0ecedc001e06dda8002208008e901176c804e9951a8008401db80004402a688002a08c14dd00007c80e20800259d1e0208012d6b45c005008031210008ec804016f704002661873002bc55f57800960800ae702cc04806823c4ac037e0800fa70075e081620800fd342c184800a080302306d9f880740800a9903f0e0809a4bcda40084080d42f001c7480260e5028001019b0a8001808006d33b29988030,
  0x87d76b00009c80c00fb5d400180445bc004208018d10090a8806c0c80700012085783b00003c803c080005308004a307704d003230845000520801393029afc80e40255e4003608045ef0012788032295474003668d538015601fd9c028e08000adb0b9c0801008059f3000d2085b208000b3114f6c8020080006720ee64801208121f70007e8802e03cd8c008a080149f067a2880123a9044005c72ccc400160803581000ea08038080028d0c0c10801c080295d0824b88006080856d0026f48008083d90d00005c801c080010729a2ac801e7148280008080457f001768800a080079f2c4d5c80200571fc007008005f3014f04809808053410009ac80be080266500ded88044080013700f970800608320e90000a48066756728008208b94b300003c80e6080008908003e50257390270080208900290884e6565fb40006080727f003df0805ed7703c002007132c004008003a106e91c800602ed88001e,
  0x3d76400180800053164f948024080135d0406448018080ba2b000f6c80020850147000050803a0816f3900033c80aa0800241006d4880400800101016848806608008f99bae9483f23e8e5800a811b7a8008830bc28005c1a59000016080063d90aa048026239c68002203cbdc00120801741007ce0807a0823f9300013c80be08005170178b081520c3dea3000004814a0802eb7000518804e0809a9d00024480340376440042080c88f000270802a640104003ed0f22000580672f0003008008e9004170800608023c900de9c8068376a3c0064417804005c0804e19030ebc822e8c6c3800b408003ad178ff0836c080266f00ad68802e08021f1002f948062021748022808021a102c8a8801819a878001008000896919c88018035328006008c073f000078803008006490263e880240aa340004e0c97ec0020084f4630000448004021b1c001427c76c007c,
  0x8004271d14dc802807ca64007e064ed800b6170d64026e02bb300294080108702638880560b4eec00a20801025001a08801e11275c003a1d0358000c0812d73003d5081f2984dec00f83bb4840082acb468006813c80800482dcea8001c17ce20006e080122b010924802e080099b3454f8805401ee40005c0502880018080f6890004a8804223518c004005088c001e08c238000207ed24000c8d40f4006001d35c001e080265300220080cc0800517006f08800a052014005c08000fb0bdc5c81840804627008c3483860c7b08003a87402c00780801de102c8d48002080024b178f6081cc08046c700c2b8817c080042d0a62b0801c08286510000a880145244b0002e01a4e4002c238a740030055dd4001e080145900afa080580c4dd0003c08004a36f5598802a61d0dc0054,
  0x5b800006e080051b35885c802a5ca2b0008a08006fb13996480060836085000170805a08010850df15480780800b5d59a2b4805e080050b00a170800658233c001a5852500046088914001e100000d08000fb51a609008a08000e926e854802c080046300b084806a021c18007a11399c005e92b90801aa193a3400320c18e00012288f94002a02b4a800b20d81d4011092686404680bcf1401920805ddd00037080d0080037137fdd0801e02b9740024081ccc70002dc804e0801b3b210e7080420827afd00039c80060801a4d00282080242ef9c8000c080011510410080a8080007f08004cf067a71005c322678002a081771100038c801c08057a9013014800808008bd01a7d4802a080025f01bcb8800a08027c5004aac8014249db4015a0b6388000e0249f4001c0800ac111dd5c8048080080f00bf4c801211ffd0000803e0000040390480003e,
  0x808ce90066f080d4080e5a3000668804e0e2f24000408002f50d0e24801408039cd0059e480100801d9f00204c801410559c008408001c9035ee4805435cd64000a0800f9502feb0804402202800d8085d53b0001a88136115b5400c2082b6b1000218813e31badc02141d109c0110564cdc007604633800f8080346d000e3880120811e730008ec802a0f4ab000a84585a0008e0800bcf03cf3c80320801d69001ea080340cd7b8001208007cd02f79c80720805f47011310815c2b8bb800420800e2f078e048042080112d0f7b30815808081530001c080700961e00080080bb430003a0803608adc1500001c8226080055100b14880080800029d4537880a82cdfb8017e0802c0f018f9c81620281580030028608005c0967c5f00001080060803bcb0006a48076061db8009264f204016608025810078a8817408043f1000de0804a02044400420813a990003288004,
  0x80da8d000450800608b7c9d00003c8008080041936da84800c0800b1b03d2d48046080020b00eb50803048663000360a12bc003e04034801f0080008ba322588144080101f005940801e0800a3d01ca94807e0805b010182b8800808007ed0086c8800a080214f013584803201ca80002a080184300422c80660802911000a6081f6576954048832dddc000608325c90006b880280800be91ab5a8804e08009f700498c80b6080035b05d20080ca0805d6700027c803815ef4400180800d010fdb04801008000a3345b04803808109930036348012212788000a16511400d208001f300882080660812afd000aec801a5b45a0004608027b9053a0c805a094b60000e080017f3a981c80420801087034a80807805717000f40802e0101ad48836c080c9eb000690832a1774ec00a23be8a8001a08179fb00061480c00800083063e84805408022db028ae480040802197016104802a0818b15002580808c08004690e5808801c,
  0x9851c006c02e454004008013f918219c802a183b880042041244006c09822c01e608001fd08004ff01203103a808002d7500820801402474800520800269244b24808c0a622c000a072798000c08003d105643080720b790c01da0801b05006cd8817a08149a700021c80680800f0d01f15c800669cb9800a208038e100091c8006081605500104880180903e80016080013d029e5c805408003f5003b64800e031ce8001e0801d3900dcf480280800059084dec801a08eee8001642ee74000e080246b01b010801808025e1005c00809650e784006603324800520808cb1000e1c8042080d211003f608056080010701f13c827c026aac01f8080337f07753c84c219f9e8008830c678002a080074500c9cc801e184188003209694c00a00800c6d039abc80180800287007464801a8ce2e000220800191067bccc0442e4144002e0808209003f788024,
  0x8065e30002f8801208903c004808012b54468e480760c991800380800d55497c18804277da94001808248ff0001b4823425cc1c01240901a1d00003c800c6449f400620804c5500a70880127ddb0c0054080f8810061cc802e081241b0001b08006080def10070d4804e08002a136f82880080802807000fc8801608002a50066fc801ecdb03000a80815043000d2080ae01aebc009e0f654802b808001e7c80978802e3c3d5c00560804879001130808403ecc8005a5e43b4010c2648dc0198080059f04112480ce08005cb32b010810c0801d5d023e088080080080f16aa58807c0800dc90034e080140800e6b00e00880d00823ccf0009788038080f8c900012881180800ceb6055c8800c08002934c22a0803c63814800ae080550d002f6480ce05c990003464423800260800d85028c1c811a0804be5000ab880e403124001260805189007a24803008010c10059fc809608010f31083e88012,
  0x80019100ab8080120c716c00160b7db0001a4a176c003c080004308000bf105b6d005408066b901e8cc805e08000d34c07a080422343cc00320801fbb01bfc8801c02b5000006853f140020087e553000064801c08008db21039c823008021f505244480a0080276b000edc80c896505c00222b7a180014086320000c081fb650009c8812a080083f32366480e40800d1302a06c830601f56000420800851006c84804a08000670b9f3880a60802141000a14817a080c03b003cd8803223498c004203e060006c0801393049a78803c0a00a97000010802a0801159022ce48046080003d03cf908050095810007e7110ec00ac080a22900066c81c808059b100045c80060814c8d000f60801208000e9031884801208029e901768880205dfa58001e02413c004802fc8c013e025370012a6f309c02e2dabd28002c08000c7038c6080480800269005ed0801e18578c0006,
  0xd9ecc00443cbe4c00b8139ddc00240800355020a248002958c880066080010f080013301904d009c14cf840024080260b00a2dc839c080136d00163483240962d4000a080a04f001a28804204efb4000608003fb82a6888042030804006c085396b0000cc805cac6cdc0070080026540ee0480320808747009860804e08116fb0018ec8030dc0544009a08014750032d080062fed3400063c1a58000e080ecf50053cc801008081bb003f9c800e080112d0220c081d2a59dd4001e07c620001a08011f50035848034080474b005a848084080249b02e044801a080013d08006fd01001900040745800014523ef8000428f8900002066b0c0022080008947ff58802c080078d0026508064a11ca8007208010c904a46c80ba0d2390019208000fb00fd5c810e268ef0046a08006f1012a3481f60801c1300093080b690ec54003c0bf36c003044354c0066,
  0xab73bf00000881d460cd60020808037c9046d1083080803701001e408034040a88000e080006708001c10bf2dd00040477e40066055848002c0800f67002870815408015c505c1d881a4267c60000805fc90001c0800011080009718ac6900143be25000040800481007ae8804e085805d0000cc8002080120d005ee880581739b80002087bc130000f4801ec307b8003a2090940062080856d00082080820800b5732616c820640bd1000a00800eed0e829080d41896880030271978003637b53c00960275900100703a700060b5d37001c80800fe900186083720800b3f22ce5480020800607003128801c1d568000020b686c009a080163d158d18800e0803ae10022e4803c02863c008a8133a00048516e5000d8080d89100232080040803a6d00ac9880c82d8108001cb93bb0001e13f86c0032080078b0677f0800c08005654c2a788076,
  0x48060001270a4cc006c08000bf7784ac857803d294024442f6fc00180863a9100002480260800d2b7f9310800405f958003c080076d40995080bc067d78003c0801733003440805808000a7c3bc70800e036afc002802dd7400061523b800b608000830219748082081228f0001f8805608007d30497a4800a07b5b8004a08048f7000784803a7f026000440812f8f0005388016044d540008080fa25000374800c080084100d73c80903d5d7c0604021f6c0074080020b0acbac81ae0800a31236838815647612400aa08022850353988060034778000c080877f0076c0801c100e48002a08004e100459c801809a84e700000c80084116f400a02161d400500800a610028ac80101cf04400025de53000588880c0003c149118001e08003ad18ec94803c0bb23c0032080013d064990807e080bd8f000134802e0800d3f0581888068,
  0x8f479900003c81f411fc740166080049da5be8080fe0802e5700809c803c39854c000c08064c10023a4811e081f547000708800208008dd00b86c82460800ce3001a38822c080018d00a7d08002024034002a08001c103fb78800a027c3c002caec0dc00160f726000620bb5d47000004802293b8c800120801b051d6ab4808a0800313004da08002021f5c0034080085901389c80980840997000214801c080435700303c807e08017ff024ab0806608000c708002e70753b503e007f55c04b0080076d00370c80d8080497300cdac80220800265080028700d2310024dc1f58003e08012534652bc80c0076f4c000a1d2ae8000c2e4e80001a0801885195ab480125322c8003408001ebaedbc0800c08378230004f88026080ed5b00498480520800a6f0cd7e880140a0415100001080a0082dc19000210803208003a900594480640991a400120da700008a080058fcc8a8480480802291001af480440800ceb005bc4809a,
  0x8f1c7b0000108030080709100ae1080d008019fd001530805002a95001d2080080f02334c82540801a6b003214804e49fa780088a8e11800440a5d90004808000951d570081000800af10ed30081ec01a6b80060113628000218afc4001808001a5533e04801801e69400f40803be100050480140805afb01169c800608112a90002188028022fc800d2239a5400542c8b54008c080022d05f50484124fe450005005321001a415d20800460800277012dec8008d6e76c0012080e42300011880184c7b28009408150a30001b080560800b11ba841481720800503025c80801e0f8fc40036421e78005c06dc60006a0800397a50e4c802010000970f8d8c80100800d01003fe4805c08005c900422c80180800eb900efb4805a05365000780d23e0002e0800071080014b0814d5002a0aa61000060e64cc008c029ac4000c0d03f400a0,
  0x5fc2a402760c33a80108080019908006cd00ee390002180006503a02480d2080733d0175d08010089a8070000f08002080230b005174800604be000006abb6ec02ac42c554027009b98c0016b772f000062fa6fc0078080303b08dc848078080044502d0b48072080772d0024c08038081ebf50002308028080040f07f80081340e8808000c0ba6800016078e640062c3eab000220801279008184804a23f3080006081103b004304827c081f11d0006a48046080156726fb38804e0347f4005a080015b08003b303f0d90006059dcc001e038250002408016d31ff4288026065c9c005ec315c000320bcfe4000a047b980024082fed300018081569eae9400aa080092b00898080be0e85e401380815aed00114c80e408012df004d1c8186080045502634080c60801cc90ce154802c02b564003c5fc69c002408006fd163144802ea316400008,
  0x554f0003408002e722b7f8804a3c1dfc00300805cc900302c80163ae2e800740806d4f000be08058080006d08001851577710006080016700e82c8036080dc9f001b48807a080055d003ee48022b09f40001a08001eb09c7ac802a0803af3008f38809c080033700e30080960801807003fdc80cc2ca52c005a08001cf080024b073239006a021b64001e0800a7b57eaa8807e46a9ac07560cf9f000120800ce5006504800c1fc9ec006e08000e308005090168b900100801e07005e68804a0e2534005802f4cc003e207e78001285e094000a080017f015ae080860805029002654800a0812cf7000180801a26049400180807b0100e71c805a2df0580078080040f91f018809c77e0c0005808019db0032d080785ba3a0000c0801349026a48800208024cd001c1c80480804f2502d814808a080009d08004e102f861005808002c5007170800208182cf000d6480960800755137600800c8d971800b81cd6e800d2,
  0x8008dd026234803608008ad03eb00802a06bddc008e5ce7d00002138934007e09709000120901513000034800608000fb08002330277a10012088c78b0000ec807e080010f136e40800a01fbb4000e2425d0031c043938002a1623e406a802033400ba0801ebb0021c0801e08317a5000a14801e14c05800260801aad000c14800664589000120802209004ad4803008003b30040c4800c0edc1c002401a444005e01e99000020902e0900002c801e08058c7012530805e080036db212148048205d6400447e445c002e78f42000240807597000618803c0801b9100e6a0805c1b49b8001e08005bf002a74801208004450069c8804001edc8007e084c2ef00030c805403039c00540800287051b4c8066080002b08000e905901140c8a10fe001720800301692e2c83cc0811fed00014481f2081136b00078080800801f4900ae8080640802d650595f8800e08001af08002cf0118c50006,
  0x812fa3002cf8800a089db55000024805c62cfb4001c025cbc005a187170004a0aa39c00dc0800755008c7c81f208010e7356c4080aa0840b8500035c8094651c8406120800295009de080560741d4002e37b8b8001a233b9c001207d8400088080077301f4108006081ae9900012c8008080047f033ba4807c3ef994001a0803bcb003f88801808180d70001a88006121f040006084ce00060081762f001d60800c0802b3f045f588064080017b7edf808020083f57d000040807e0805413004d4480ae76209800401882c800740801f51015c80800408000ad0800607018289003e080062f00c90480520800c830023e8803808c635f000088801e08028d9005a1c820e0521d0013e163b3c010e080006d080023308aac900f808de78030a0800cbb32bdac80a20804919015f9080b408008bf0ad3b880022592a4004c080299b08f67c8096080329900888080360829e8b00048c803002cd6c00a4,
  0x800d5522e7a4802a352140006c5d83b800020812eb1003fd48094080021d00d2e481080801ead00393c80800801fa503256482ce08213fd000cf081260805e45000a74827601bbb80056a6e95c00400d10f4003003ebd4004e0803ba50016b080c20800fad05a64c802e6693300020310c90000c0803e0f043fe880ac08020c5004da080448321c8001c080038f1478a080085d3dd0002208000352107bc801a0800b6f007168802a080078b2b1254801e02de380036026b3c01904dfff402f408000a712348c800e07269800180203a8002408008bf0171408022080269b0015b4809208032a7001e9884603657a8000608000fb080011501523500140800c9500206c801802ce94007866a8bc003c1e731c001008060cd00a1f480322b860800540809c5f00f7a0802e1c1ed4006c08032f300135c805008012c100133c805a0802f7d001118800c08000a308000b302f081006c,
  0x803367000de0802a19a1e4006811aefc046c15cbc40302080c2b30038e082888085100024c86648002e081d789000c6c8018082aeed0001d480ae08535f3000060803e0881b03000154803c264f1c000a0855480008080a22f0006388010080a4210028688006080313901e834800e080026b2336c08012080040902733480ac15f33c0018d20c8400747015dc0028082386900006c806e0e9b00000406b388000e095b240094080071f0487ec80727ce8d00248080103d001640857c205688003c047210006c080003d1846d8800c4455e000841a96c8002267d3dc001a08006490c96208090070540004c0801b4103226880180800a7f008f58801889ba88005a04eb340030080386f05c094804a2937a00042091dfc006408051110183e48012038d30000c0800f290037c88030086f9530000488038944308009a,
  0x80c5fb00530480023584e0004008004c105d960801408179db0009b8806a02b7ac00cc08007ed1dd2dc804803f71401c4080146b000b24804e0e0588069c216aa0000c243f98001c13e330002a08009ebb60fdc800e080006d9c29e0806008007cf0061a0801c080e017004de8801208540e30000b48026796298009008033eb000638802e082515d0010d4803661ff5000141593c80070080042700b5f8809e0800abd0028cc8028080035905aad4800c0800859a87494801208003ad596f40801a5dd1740004115a6400c003ea840024080f9a300648c805008023a70782e480120800445048d5880240816af9000310802208862d50000e48032038348000a5a519c003c0803ab700e16c80061e897000900816057001230803c09946800361dfb5c0048080154302375480960837ffd0000908080723130001016b7b0000c28bc4800020ef554000a,
  0x6636c001a0801cf90075088004080033585977080c601b8940102038b80005c08049b5000338801608001cf0c0f54802608ae5000120641cc0048080172321270481240800de50ca79482b2080094900729080ea0800419112ddc806808007370040cc8024c74704019c026cdc00120802149003eb8800208011d1310e34801e08004cf022ee8800c034c70008a0806b890024048012d2e888000c5032000066080016f309f4c802a080093500592080600800095019fa08234082b9450006e880be08034c9000dec801208004fd1a1f488060021438000621eab4009067e78c002012c44c018a088d28000e08001eb020cbc8034081d28500021c800e5783380364244ad0008c080b2630009c880a85e8418001e0801e8905b4b4802205c2c800127323840042080059909552080c00803923006ae080120800a3900234c80141a0f140054080020936c9d48064,
  0xb4880004c08011d1038778800c4f55100044080ada10036e8803408002dd011b208018080094f028e30801a028e740016080097103d1708008080008b156bc080181683b000fa0801633000a2c801a0800de5002c38821463a140004e46826402d005b98c033e0800fe900a02880120b3adc00060227d8003005208800100817eb5000228800c0800cf70d1c40803208040db0265ac80a20809da500c21880c008011810014f8801002a918005001f1a80070091f9800140801af3001870802e080130d02de3480900a9ddc001a06d5a0006406487800ec29b000012a08162d10008c480ec054364019c0802683001284800e08019fd001d808058057c3000c6080090558e7ec819a08003fd0fb1d080fa0ea18c01700800e5917af1c8006040090002e080d469003cb480205c828c001620188800680aba58000a02316c009c,
  0x840f850000448010080009d0a7d84800608d17bb00001880147165d0000604b154007203c3400004342c78006008001c9071298802c461120006614b9dc006c05498c006003898402d00853a130000a480600800335008624805a0800ac1002918805e0a36c9b00000c802408145bd0001a4802a08001bb08002cf0091b100060805e7300249c804a044c90001e080815900550c8046080110b0b9928809c08000dfc1f290800208100e10012ac814408005b3665a74812001b524001c082225f00030c80300232ec000c149664004802da2c0044083685700035c812a0572b8011c8b34f0011e902e2c02a20806871000a90817808009770cb22080fe0805e31001afc809c08002ab0066dc8024090f91300001c8022c07b6000de9aaf4c000c08163150003b4800843fd14000ac62e3800a405d6e000460802653002c1c818c080059f0718a4800c080115f00519c8032,
  0xb9fbd404e2218f20000483767800540811087000930801a0801f9d012484807e08002650d1bc08100152340007208008ef0131348036100dd0004a0809539001ae480760817aef000e10805c0800edb019808801201bae400c655266800a619f13400900d0b5400200800b151216dc801e08000b308005d10240e100160790440030080063d002b5c812e080477d000428800a0801517054d2c805006899c024c270fc403960800c0b002140803c087f63f000068800608080db0008748058080079d02649c8002c006f800580800427005058803008003fb01b7388012080469d000c0c805c3f823400a809fbcc000602bcc000820821b9f00027c803c024f6c00540800eb1008a6c807294f068011a080383300414c801e08001f30800259035a19004e080149f000fcc814a082083f000768804e0673a4013877817c003805395c001e07ebe003eedbbb8c0080,
  0xcd80680018086bf4100003880040800a810057c080061f830c00902165f400260391e80018080503f0209c880b40802c4100151080e208000e9034e54802ab1a2180006080080500c66c805a0ab048001a49b944002e08003a11c4058800c299010001e10704c0060083c6050000848108047934069c0807e6700d8e4803c0348e4002408068ed01773c800e0806b95000610808a10f91c003c08028db000de480060e1868002408022f70a53d0807ccc7c0800a208003057e4cbc80080293a400180800eed0042ac80ba080085300b4408052dc02e400f001f464002608f38fb000010801608002a100ea24800e0814c450008788042919a740034273ec4021808297df0000c4802a0803b4502bf48800a080024b00e8bcc062103a20001608001b7032e74807208001fd08005cb007d71007e080dc9900021c8086080010d01676880101d0628005005c9180112,
  0x436b940028080040f004eb480366ab9a80042081af0300177c806808004810bdf04800c12993400100807a230114cc80780801271004b3c80120801421023508805401a2b000022fea3c01c8080028d084fbc8066950f30001e0804ce100031c801e2cf638000c04a18000c608001992a4c9c801c08000130dd8ec803e080017b0c0f40808e08079cd001bcc80444de91c03180be5a4021632aec000160801aff00d05c80aa56aa40001c0815f670006a8802c063610000a0a5e34000c08001a5029afc801e165c78009c080001f132f9080cc080018d011808803808032cf086b28800a213a2c0008085563f000284802e080006d9030d881ca080517900040c80280800373060dd4806e0915b800ee14fba40102080085903fbe88042bcda8c00620878e002ce4ff0ec00b408006cd0c4c5c80500804ac50060048174021d9c01c20adf30000c,
  0x1a6e7c002208064150023b8808a04bad4003208002698f9e00805809c630000808050350005c080640ab858006608068990003848008023b6c009608015cd000b50801608018b303672c8012080003d1e1b6080240802aeb036ca88024036ab0008a080143b029cc4801e64af40012ec5e07c056e08012d10143e8816a10b0ac001e80b988003a08038e3002724805c57ebf4002a08013eb056b18801ec0f6ec00240b5ff4000a8305e0000c080023308005bf00ce59003008000a308000d31641a90026088890900013c80160800c9108a390800e080431f000754803a0ef820001e110964000608007eb014148803c080210d0007e081b00800fef281f408014080078b2f4dd8827008008dd070618801e0801c4f0180ac809c033784008208001cf247d40855a08002f503910c80524f720800440800bcf9863e0801c0812497000738809c08140210001b0801808001fd127ec080ae08003df0f8ea48038,
  0x80632f01384480b21dcbe0000602c5d400180b07540032531f80008408030fb082bb88040145a88006008011fb0133f8800e3e0ce401360800bfb00129080e0080080500b530802a0ac6ac004e080008b020600804803c55000fcba7f2800d0080bbdb00034880de08049690005c4808a042f18015e080016700bd7483ca0801ab903bad8801208008bd003f6c800e09c395b00000880160894e4300002480240800d2d00d944802a080b11f006c308020be73b000060801b55009704800a0822fbb000e108110d90130000ad1f91c000c772bcc006e080588d0067a880220cdcd400aa08196990008f0805409c0e800160841543000174802c022f3c0042090ae2b00002088700806c9b01340080067f3eec005208005fb0b2cb080020242bc01003d06bc0002080f2ef003628806424f4800014080038f3890f8800a080033d0504fc802401af340020,
  0x824a3d000340842c080314500a3d8806006ed88007e09eaf400360800d4f01b8c080060801fe700278c802e0801bef007a5880205216f80096487b1c007608000f1254b8080841dac48001e08012470233dc80240800a490021248018afb1a40006a48938000c08001a5024ea08096080013d012d2c80902e6efc041601d948000a0800b99009e3480120a73d0003c0805e85001848801a3e8c84004008037a906db84801a3b2b50004e0800c890085e480d0080065b003ad482a20cabd0004e08003cb040a8c807e7cfec800282d33d8000e0257fc004c0819d590000e4800e0218d8016608015490d0d7c801403f94400ac0406a4008a05002801b20808c4700dfcc8046167c28003008000b316e9a881a408287470004e0800204a38400460800907050df0801a0850d910002e4803a0805003000fd8808c08085d5000b30807c1b2ef801ca,
  0xe85fc003608003cb08006a1004891003804fea0000408002f90167e8801e08735ef000024801e020160000c0416280024080029300f000800208013930afe1c80280356ac0048d737240006080006d07d550802a088764006c331b84002a08001c106f2d0800c9d67b80134114790003c08000a33820b880241e5ad00024bccdc804c008099bf000e88800c0815d570005108050305f90004811c440006408157e5000828803c691200001855e570017c08005e70912b88192080049d6b5b3480640802b990bfacc8096080009502db40801e07af1c003c0803d7500065480180840ab1000054805608009ef043df08004174f1800360805d790096cc801808004810c1a7c806e080025f0bacd0806616f8ac001813c384002403d4a4000a0cd99800600facf8002003c298000c042740006008000113fea8081600802353130bc08200,
  0x993b3c003c08053f3009c94808408001a32361a480f6080032b0d24d880361f6f3c002e0800d2b008ca0808601c83401bc3b5d5c018c1bc5440006080bc3b004808800a03f96c002c09505c007805108c00542d271c0214c995640116080664d01fa608342089dc6d0000f48034080067f0102e4801208001b10231f080420804ed703ba8480062a7c80005a080dcf900014480300840bc50003b480604fadcc001a01da08007653739c01b082c70400680801a8704627c8006143830000408f0205000018800c03cff0000e080195b004834805a022520000a057dec007808105f50002f4804a3d43f8022083c3880062080224f007ea4800c2159b4003408127250002c480620800d79435e8080881c605001c40800305080035501dc1900e4080009d08000b502d8e10036027e3c00e408008530d226c8294080009d08000c5045e8501440e28340040,
  0x801d95015d58800a083abf70002c48096080110502eea88014054fe0002a080044304a62c8010080ddcb0001a4800e0800371172c10801008003a95e6230809ed3d38c002208540e5000270800c0800ce30120a8807808e5e0500004880080589d8001076567800180813dbf0028f88002b2fc5400040804a870124a480420800af319ec78801408032990631908088080002b0f9600803e37843c00be0b1a3803540815d2b001aa0817a080d88f0020f483481b88a4001a08002ab12deb8800a7c971c002a08008297a10c080440bfea800240df63000046485b8006e0804531018ee48036080630d0081e0802466440800060d13d400101448940026080033b004a2080180800955002cf0800a0479f400620804adb00039880b40800685011170800c0800755459f38802e080f73100051c802c080161500e92480a6346068000c0800017080043f0a26c1406808008510042508046081cce50000e48008,
  0x8000610869c880c4080065b41ce20803c0807d6300031882f4080011b014640813e0805e2b007b24803e4ebe48000c08008336a547080a8080b7d3000be0806408025730053e8805408009e312ab3080a808035510013e0805008007730c1600802a4221d40006025b200034080019104ab38801e0800883003b1c8002080a5e9002618803c08008a524ad8080120800053090e6c8102081196f000208812408010e708f37080443fd1f801e407cbc001826f458c0034080009d043e6c80e608047bf00b5e8827c33c7300070143d90001e050b2c001e0802b4b0cfaf88054054f30001e0807e5500375c8014080d23500039480b8399b4c0072203ef8002045dac8009a08000a302202c801a0800f5b06979080a6080010f0800833010eb5000e01a8280006080643900599c805a092d88008a187e74058e08151510002f88348020d2800220800071cfbc1c8042080007f08000a709c181005a080021d01cc8c8002,
  0x39b34009e08003ad0a0a30811e2044a40726080282101690880ae080b0cb008064807e08017c901a0d0801808002410915c0800e1a6824001e0804109000608802a02644c00100807973001cd4801e1704a8004ad51edc0006080811900a20880286793c80188ae089800ac08090c5004860801401b6b8002415a9f0005214bb24002608029ab000c8080220804627009e1c80080800a7f017f6c802aa02868001e0702f4003a08000e508005f30212b9002035907802ac080097100199082140800eef1a4ca880d40803f0d000d4081a20800e9b3ff69c800c5db6c400120800d010605408032080011b08001a50b311500d20800a670767788052080028d0218c48296080ad5300024880720289fc0028054abc002a0800071080020b02fb21002a08068d100cedc802a7216c800080a00db5000008804208047ed0006ec802808268ab000084801e29eff8003e08f81a300001480f008000a7080015b0d1c2d008a,
  0x976710004e51b9dc0002080226309f47080dc0800971002148814a080059f0100a48188080011b08006c5013ef50030080c895000d3480181c22ec0006097dd80028080008b023208805a080012501055480ea03e4000030bb3620005a0808fad001a4c8096080106900e940801a080b4130092448016221460003c0800f4d131028803c2ad9b0011c080678500a7d8803c080f0f70001c081fc08001bb080048100a63901a40800bcb0b5080803808013ff010a5080e8080025f3e5440801434e428000c0fc4000034080220f005658825208023d502658c813a573880011e080059303e82c800e081ad31000788802e0b35a4002a08002cf1fb648803c2b4d00000e0800509b49274807ecef24800040800e4b4ae260800e0800481006b14804806539c001e37ef88001e08a854005e29a600000e9c35e4000c080082100652c8022095148000e0a01140052a517e8001e,
  0x89d43f00003883e20b1dd4018808007ed00f8d480d6dbe658025472d580002a07027c001e0eeaf00052678bc400120803ebf05a408801208008bd02fd3c801808004810294fc80080802d4304b5ec8024080edf100011c80360800f312ecc70806a080224f00f2dc80060daaf00012080035b0298148030080055d00891c81160f598001e40802f27007e7880fc08001d30204c0808c0801a3513d30880f608002e3080047f00501500301595e400340804f85000834801e080de4d000168802a0a3f8c00383f99d40016080005908004c10c217900fe080017f00b614803009fc4c00be088fde900009080660800a7f02f5ec83b6080011b0bde38803008079cd00c248804e0802c410019b480120899463000058801603ff8400861c78a000a82b87d0001609228c001a0d2cd000122eea34001608006bb0b3e2080020343e4002896618c000801e58c001e0355c00028,
  0x8700d30001088044080009d127a60803a01b68401da80e158027c08006f70729c08348083501d0000f0801e0800c951b042c802a0d01a00002080f071001ebc803008013f90b4344802e08000654198e0804208012cd001b5480b00804465004e348048083e5970004cc803408009f70b637c8012080005304bc60808068722000a21e203c001e0800e7d00436080060800fd9155a4c805437ab1c001c04365c003c080280d003a5c8026b1aed00006058fe400605c8d840322020520020408016af01897881a40dee7001280800b2901a080801e0800b6f00257c800a08003fb010350805677923c00360c6088003a080022d1454648062cb85e00012080328d0015d4801eddaf80002e08022ed12ce7c800e100988001611e3ec001e08072fd000960804e60486c002a08001e70ab09080841c91b800440800a7f0074e080300800617005bc0809c63863800f0,
  0x806b590017e88008a23508000c080341b00a19080b8248e80011c3b7788001e33b26c006405826c034208018b9015fc081b60803ee702630480140803b0300341c804008009a300419480240800e4b03f174802a08000d30b4bd08038081b9e3001ba0801e02cfcc00100809d3100669c8008080173300a4a4802408021e9001f1c826e0827c9b0000f0819a080e2c1002e7c805e05aae0005601ce440004080cf9d0020dc8036165000000201c28c00180278b4001e0808c8f00f3b080820542c40018097fbc002002e144001e0800f9508c1e0802a087346300002c80660800bf5013dc0805a0e86f4020408025bd001cfc81da0806449017d7081260816c9900014c80040804bd9007e0c8024075c0c002a086f0c10001e08018080467f000f30806e02806c004c02dce400680806b2300169c804001bcfc000e388b7000060800cf11cac2c801008034af005ebc801e,
  0x80d28b000760800a24a9d4003008121c1002ae4808408002bd3d203c804808014cb00402c80ae2476f8003c1c7040000c080005908000b51043e90014830680000abdc6e4006e03d630001c08089ef004f68803e080083300715c80280806ca900021c800e093c7d700001080300801c8100d490804c08008db008cb8802c08006f10fa420800a0afd04005a058d58000c22d64000240800611006798801e080002b09180c803008005bf019c8c80060803c1f003f90807e5a1a0401e2080031d2006b081a2080156700eb8c81a408045110003fc812e777cf800ca0800355c2b2cc8038081c47700123480b405731400fa11041800540800277044d6080560720ec006c03454c0082080f1fd0048d880b60800a6300d28c801c08000a7080028d029fad0036843eb800320806e93002b24802408004e108008830035b5000a06ee68003c7934d0001a0802a1301132c808201ad7800ec080018508003550094c10154,
  0x29ed4001a080e383001f308010ab76b00014081177f000b188022080006d03540c801e1d9628002408010a5006360800e099844003008023e30034fc82da022890000c041658004a04aa3400281982ac001a0807b37019300856e21569400f60802027169d88802608d4b0d00007c80960af6c00066080035b004844806c01c244002a0800a4900a4d880040800c2f02b4408030080184d01f320803e025a2c001c080dff3001e9c80028a91b800124f871c0010068f1c000c294e4c001e08040670022b0808605efb4000aaa2a700042080014b0800649013c2d01b208005d5027ea880902ed2480028066a98004a04304c003008005c99cc19c80300800b1500577c802a08004c1025f3082160805cd10010648636080010d116d0880040820e0d000f90801e08812e7000084801a080259f005420800a080dfc700051c806001dcf4001808016a90310d4809e,
  0x20424001e1f79880050273c080066080368f00092c831008283c004202ef98006e0a04a4002408001b1033874805e09a96800544235a0002a0363e4008c0832b0300094c805a080047f068380800a39a1ac00484b1e54018e2e6940003a0e472c01042a9f34007019c9a400200a951400821531e00012080007f060b94806e409a2001da08001cf15633480360679000052082d1ff00021c8144059d5401b60801bc501d988800205683c0018080c46f002dd48022044b500024080004308002513195d9002007f0a8001c080442300051080d808000170fc480c006080008903e36482d2080282102d0b08024cc46480070080083f14e308802adc551c003e01af48040e080e19700545c8312080279b0008f8800a0acac4004a2432b0001c0dba380036168ad40006222cc0004e,
  0x45475800300800295080055d0061f900a20802209099fb4804e0836580030411ca8000c0802d4902526080026a705400e2080dfa3000948805c1500e0000a0802a1d00d854803e08006170050308060080b951000310804608003018a210c81a602cd08008e01c374000c08655c00182d11c4000e4777d80060080240b0009e8809c0808d0100020080100c0c6001e2631afc029e0404a0023608113b700335c801008000e508002690182c500300800b6500296480321c7ed0001008006bb02f010801808002511c7f408050d4dd6000841e1268003628c99c00880acfe4b00000c800608274c70002d0802a080085f01536c808008004090054c4801209f6e8007801bae800fa0804b77003594804a08006f7a0a420806c091439b00002880341c6b6000240800959054888802c0801997000d40805208007bb03633c80b401ef6c01b80805a95005d44830001db7c0028,
  0x802077002394836c0801367040dc4801808024cd052584800860b8dc0036994310001e08f6cc00280801c19035bd4809e08070f90077788048025da8001eb6947c001c3f7af400080252740028afb93c00020816073000b608010080009707d4c0800e080082300b62c801c0a0bcc0026084871b0004a0800c08027af0534f8804e2170f400101c21ec003608063eb000ba081ce08057a9000a8c834a0802c59014c50813e08000c1030fd4829e022a88002c0803347015520801e03f454003a0800c6d01d130802408028490005e880380872983000038807c08059450192c08020080388f0767008036080177b092f3c806c08044d70004cc802402521c00a0ce06dc005a08000610820808018080011b15d8f080120b7e94000c0802a01001164804206663000544e33a80062080032b2f95f4804e182918001ed7db14047a080253d0ea72881ae080028301245c8012,
  0x8b36dd00007082940800137065668802e080d45f00012c809802c48c004c266f94001e5ae418000608010a52c76cc80300800b03001df4804e04452001ec50e758006e080122b2507fc833447dd2c01aa019e900024826b78002408005090097e08008c88df000180808ff9000220801692d804002c044cfc00180bed8dd0000048016081e7e100090080a4080059f007c28809004c678009c03f6a00006501bcc005a0806ddb00f6a080120800463061d0c8076082bca90004b0805005483003ca08000c103e9f480360800be90547b08018472440003c079b7801da,
]

theorem S0 : RSFrame.seg 52999987000000 52999987997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410404004111541114010555500554514450414511155554051550510514414414555055544055451515551551555555555551445555551555555551555555555551555415455555551455551555555551555455455515551445455451555555555550555451555555455455551551555555455555451551555555515511455555551555555455455555555555555555454555555555455555555555555451555555555555455555555551555551551455551555555555411555555555555551551555555455551555551555555555555555455555551551555555505555551551554555551555555455551555545555455555555555555555455555455555555455555555515555554555455555555555551551555555555555551555455455555555555455555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999986991808 0x0 D0 7531 = true := by decide +kernel

theorem F : RSFrame.finOK 52999987000000 52999988000000 52999987997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410404004111541114010555500554514450414511155554051550510514414414555055544055451515551551555555555551445555551555555551555555555551555415455555551455551555555551555455455515551445455451555555555550555451555555455455551551555555455555451551555555515511455555551555555455455555555555555555454555555555455555555555555451555555555555455555555551555551551455551555555555411555555555555551551555555455551555551555555555555555455555551551555555505555551551554555551555555455551555545555455555555555555555455555455555555455555555515555554555455555555555551551555555555555551555455455555555555455555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999987 * 1000000 ≤ n → n < 52999988 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999987000000 52999986991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999987 <= b) (hhi : b < 52999988) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999987 52999988 RSData.cov b hb hlo hhi
