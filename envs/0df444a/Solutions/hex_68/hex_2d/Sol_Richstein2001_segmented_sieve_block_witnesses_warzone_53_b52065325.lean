-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065325
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:00.397876+00:00
-- url     : https://prove2.me/submissions/95ec9c14-7efa-4829-88dd-9621d3826d8a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065325. Every even n in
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
  0x27e14002e080928d000348801e080006b08c67c801e08007c9044250801e0800c310058d48096080013902bf9880fe17997401da026498004604d51406ec08076850008d4801608a6f37000018800608000590800133031dc50002095d0800160800a7b00a13480320802581002b188042080328d005a34803c0838aa700016c80820806d31000fd8802a0801a93007b84800c094e40f00000c801217b4e800185f63e8004408026ef060e80804c09bb549000018800ec67d9c008808003f500906c801e08002dd01b780805a2e75bc00840801b9d0e86d480aa080a94300d6108016127854007808844c002a3645000018080bcb90001b0802a080121f1043ac8018082d2db00066c803206f268002203498c00020800a6f003020801c0805a1701d68880360a29fc000236c8480030080a0e5000cb8801c080fd7b0001e0800c080115f001a28808a0819c3900030c801808027190368dcc014d8cc941632,
  0x80106900d998801e73a88c00480b838c04d608001a300d3708148511080000e50e46c00048cd7bc00cca53aa400080800c0b4c00cc803a0859deb0000c0805a0802965048bc4805608009f51750608042879fc4014813ff2c0050053d8c004808005fb030fac8030bbca84002e07236000080801df5004850813e4a40d4000a08004c1013ec0802a01f68c00243bb524000e21287800420be90c036a09057002640800e3b04b7988152080a1a5000ebc80240800f5b0041d4801001b6b4000e65d940002a14db240034080002f13f32c80500802b9900172c804e03ddd8006c08000b30800139034b51001608059990051cc80861d73e800a008089ef00c2b8807e224f340002080089f092c3880280801e2f0155288030b5f248001401f22001124eb01c004a02f908000c348190003013d5100006,
  0x42fc7c0046156d80001408003fb01e60880d23358dc002e080007108003710415c900900801f9d025f98802c9edb200016080002b0d3284803c080093500cbac804a0b045800960806bef00038c80ea0803a2b0013b880cc0816c8b001ab0801008000e3182c108200769c1000180801a930cfd40801c25cae800082c25b8002808000b3036ee880800859acb0000388004080f82d001da0800c34e8b800123d502400260802d6100183880b82eefa80024081fa350001e080620a2704002817bdac01fa0384f8052208ea9dd00004480220800097045ed0802a0804a39020f6480240803ff1034bfc80020800b1b2f6e70807e08001fd0f101c8006080d9450008088028080010f17f9b880ec080063d005780800c5b886800ca080109100aa04806c12957c01102bfc8400060beeb0003008080e10001f0800a08005cf00357c80382d3eec009cda2154000a08016a90ee020800c,
  0x31214002100f74e001e05ef7e0025208203b300029c81200812a5b000d3c81480800b89232b8480360800fd900d380801401fcb8001008000c10333d8800809a138001808185950027c880103532c8001a080ce650027dc8040080267b0e8194800e595eb800820841c4100059480480803ea1000954801a073640001208002b308c9e4801623271000a208011052020a4803008004ff2aa83c813a08002dd099ab881a208008c30692648128082465500122c82023fb7c001860808f2d00363c81980801b651048d48002553000007073dfa0001a080004f080049d064a8d006403f354004a0800265b745b0802839b640000e09889c00249e5bac00120817b670001a88064080035b1a4810807a26d614002e08086c3000960803e08006fb0195ec8012080007108006850302010046876234000209cfd0016002055000f008017330e84d0827c3db468024e080024b08002590386e50018,
  0x44a50005a0804f91001c6c802e08000b529bbc080e40838edf000678807aa0d14c0136080bcd500aa288078a90128014414b6e0016e05bfa402481ef13c00180803c4f0005fc8006254908007c08000d3b13900802008021e5013240801e1877d4002a0802ba30018d08016083313d000264802607cce801f2093364001c0800257006804805a08016b5097128804a0800c95041b84802e08000f10b18e8800c03822000440809b51006f98801808001bb08001d303e489002e08000b5051a5c82a8080082900997c8252080151700e6a880a0087c14d000048804208091bd0002c480200800223007a44801e05fcf800340d7d3000060800cb300de84800608060790288a8818e7e02740064191d6c003c01eb4c004e0800c2f00a32080080800e35360fd0800409aeb4d000018802a08014b70011dc803607aad8002c08022db0a15708078080038bb9f300802a15ec84006a0800b158b13e8814c,
  0x800acf00689c802a0231580028222b88002a0802543000c848008030bb4006a4923900020317630003405cdd8012008000530da688819208080cb0003b482d80801b6b06aff480182638dc002e0446880014080118d25fb20815c094055d00003880840e83a0001c6a9338003e080c9410039448012080854f00047880160843807000294801834df9400060804ab1001860802008004d50088a080fa37446c005a01b8b80012080567500891c8026023698012c0319d0001007929001080876d0f00018080320801af300594480061fcff00040080d013002eb080ce71d1cc0130081bd3f0011ac830203005000720800493af48f4806c1744f401600800a630053f4801208093b30040b080369d4bd400260800a39057e988076080036d009eac802a0800bfb0e464880120800de549a0ac800e080e95f004b988090080465d01dc98800471c5b00020,
  0x80006505878480240801c730013dc8022081449d00064880300804f7b00133880a8051a0800200230c8000c18239000a0080058f0e1750801e0804859034824803c08003e5494f64804408000a3042e3cc05808030fb00081c800204dbc00058177cf0015e0804f19011164837c0805c3900272480c86ed91c04600809d9f000384800838950c000c123fa4003408063eb001d6480480801e4f01302c802c1c750c00280d8d4400420800241098f40801e522d5c001e08024a1000f18808c0c68b00028080060d0334e08014080028703975880220800f7f049524802a080139f3818a0800e080150b00304c80b208007bb0b66a0808c631558033a0800373004ddc801a0c97a000420ddb94000414688c005008012710697fc81cc24a29c013479619c01740513a400880803a030007bc800e716e6000180533f00016020e2c000c5368a40080,
  0x322be4002c080b7f5003874811a080165527d5b0800a0800e09017c1c800e442ac0004008001af0162c08042051e34001e0834baf0006008024080079f139b188068080fb4d0047a880040801f0f0013e0800c0802c35000978800678bd9c01020801583041c2885ea01a36c006c080d34b001acc805808000d36f10d480540531cc002a04ff20000808031d5009bb08016080c1cd00363c80301483440078981e4c0062203230003608003e500f55c801c080043f35a2c480060800115022260803e0800a39508e44800c080155f001ef48042d46008002408022ed035800800a10f764001e0805c1d007d10802c0255e8002a0809311004ccc803407572c01700800aa9001e8c8228023f5c001608323530000c080b40805a1f00820880c6863a0c0140080032b04034c802e08836bf00003080f208010390018748072036638038e0817a1d0028a48030029ba4000201df080012,
  0x801f39000760801008000bf05b140801208028bb002cac80480cca44004a080266f00140881780aa9580018024bb800180805ae5010398852a08006cd0f665c804008c16eb000024807e0bf718006c349800011a313b2400d208050b7006be880620802a7300098c800c29e4b4001805815c004c093a5c002608011f50cc458800a268e6c00500800257006f94800608001b114582880060c3fc490000048040601c4400360c3180009c08e05e5000048803608011a500c30c80249e289c01282c4e5400040846d2300017480e608002771a585080481edca0005a02bf0c002208001eb0f574880c835517802e25af464022e0800151034fa882a00820b1f0002d880c6d2e5c4008a0803d97009f08800a08111ad000144803e4376c80004081bf910000c0808a0a5534004e0800c5b028b90800c080015b170028801208120df0001a480120800727033570805a,
  0x808cab010f388020259b08003408f910005a240b0400200801f49002fa4801cb8ddfc049467cdbc001c08004a9237564802408025d900095481bc08017230048b481c80809c5f002f7c8048081662b000294802c080025708b564807e085b26500023080720908fc000a089c217000018801236dd040012080003d08000532b4df100686622a00030080036d08cec080420414a40048080013d092b94803c0f355c00dc080370700bacc8002080b8b7000aa8801659ce2c000808a29410000ac8028080030502e8fc8032080362300078880ac081753d0002708062080f3c100583c821008006dfb5c99483a208346210001b8805e2c673c0042080002b05c8c8805a081f6a50000b4808a080002f04e180806e08003c744d6ec809c0830b8700016c808a0800373080043f004e090052080018d018d7480309524c400440217640076083dc09000060802008046cf001d608034080014b8c4a68802a459d140060080028300e4848062,
  0x5cba08004e08186cb0004848010255a14005a20d018000c080037100c3f08008080011b0239c0802a151e040016139140003c0afc3800120585fc000e080a09d0071a8805e08017f300c81c801a2fbb2800ba01db6400540803ae500073480300800b6f03275c806a233538005a0f5a540024080024b00a4f480320476d8005a38ba2400d808d27cf000014818acf9c9002a205344c004601d0a0000c08002cf09fee8802c02c450001c1bbe98006008001bb915888803e080147101912c80300801997002f9c8004080021d0cfaec8030080031303807c80f80801bd900383c836c01c0cc01020800c25024d788010806028001e0787a4000c7129740002d71fd0008a08006650f0d0c800a080003d082a288162080025f64851c802cc6d45400600809cc1000854805e0804897001b90808c08002c500c9e880640804831028350803c,
  0x8002a100b5f08040048a5000a20800f5301187480440800b7b00252480c637fac8019e080084100821c83ba08000d34dfdf8828e080142f02392c80be080039748c9f0804e0800d8b03b13c801e080048b8c8ae8804a080038b004124804608002d7014328800e081aa5300054480220803cf10358c88006080efdb0013d4802408054370004148050051cdc00ba080b3e300019080540aacb89000008800408000e5c8256080380801eef008030801008002870c8550800c01cc0800120807f8d000294805ad9f620005408814f100004880725ec7f4009808001c100c314801e08b9e6300002880a0080b387000e88804e08040a904602c8002080305b00bf68803401bde0009c0828b8f00046880200800b110048f881180816c4f001c98801e08029f3001af480ae02802005360800e87005374823e0811ec90005e880f80800cbb00363880cc050810000a0882be3000054802c0802419001bf4801e08033670726e8802409b5c000760800c5b32e404803e,
  0x2efef80054118e40001611348400360803a6300271880320805567000ff4801e08001f714ba78804603f90c0032080d8a100017882dc40f2e000fc0c4c280094080141b0021c0804408026f500a8c880104730e8000608000719ac7348026036f400088080346d042b708054080645d0012a880320800355012614802a0946100016080377f00fd14800208006fd006ca0809a05a4440006a20720002c080134f000ff88004080109d275d0083ea0800137678fe4810a02cb2800520ab5dc036e080025f24551880400819cc9000498802c0307c00004050bf80030080083f0182b8802c080023308003fb026801002816e8d0008c19d3a8004c080058f3fde00800e0800f07005624804202c92000120800d1307ce7c802208c18790000488006080c2890086ac80020803775047018809644cd340030080051b00ad1480285bc9d400060801471014d008018080060d301d708050,
  0x802b6f0073f88036082ee850001bc803e2495f0000402b6f80014050ec00024265a980058080046300541880b608020630fa49c8052179658009e080556f00fd8484268bd290032825c92000260800fad00232c807e080616f000868802208032090005ac801e08001af00c9a8801e25e24c001a053de80022037d64009016097400f8092bb750000148016019a58004e08097eb002634809e062450002a0641a4001e0811e3d000140803408007c30dc6088048569aa8001a08002f555fa148022080341b01a85080741f1eb800960816ff9000f8c801608070cf00c63080026bd4b400640801885002784801e1efdf800362a41c4002a0800abd2767088002080009552a87c8016080019108003a1045d9902d808021c704dab88088080121f0100088006082c347000204801803cef400740841a2900007c82861de818008c0ff37001ba0a6d2e700000c801a,
  0x8000ad072050806008032c9084a70804c08a86230000188042080bd350003fc800e46b278001c05acc0006e431374019022457402ba08003f10063b080f00219d000b8080014b0b1d80803c080aa6b001188801807e5e8001851a188005a4cc20c001a038fc000d8081517f0001708042328034001621bb20005c57c4a8002802e1b8000e02453c0004213f0c00300802363004a4c801e08005c902fc888062080060d47a064802a08077f300c080803403db7801ca1910a4036008001f70f5c0c84ccbdae6c0110080033b00b774802208021e900fdc88014082660000c0935080036ab9df400289ba504003c083d6a90002f480063c430800200800509004ce8800a08001e708ee3c804e080021d0a1ce8806608053f5025494806c0801a21009f2480148625a400120ad4db3000008805e08d2bb10000248026080c28f002c608004,
  0x8039ef007dcc819c08003b301ae8c80e4043a3400060e8cc800120800a6f0c249c801a080010100fb20800c0800f17096898808e08015b50ee7c4825808f10b100002482ae08001a334a32080ca13d79c0014080c137000b548012046fc000060800925149e9480300a658c001c0801e8909caa4800e04f280014a080214902d37c80220847e81000048805a028e5400ea028da0008013f6a00052080230302688c80120801391009fd8801e08008bd02fcc4803e02d260005a08002f901027c801e040a500034080258d00ae488210134898002a01d3040086080122900d4c880243cda80004c080357b074838806e08069b300355c80f00812f35000e9c812608004bd1e9020859e234a1400246493d4000608004452eeb708038080040f006220801c08042970018a8803808acd1d000058801008474f1000078800e03be4c006c443104001e08009891fa7b8801c0805fd501f3b08020,
  0x366ba8008e080048b004efc804459e15c000a095bb000ce0803e2300163c814a080032b00e8008046080002f349d04802408001190122dc80360803e290048c0801808001df119eb080360800577202734802a0803c01038cd0806808001c1080033501a501027a081a74700081c81140821bcf0000e4802c0801867001ce48106112f80000e0800a310079848034088d1bb00003c800208013ff0223d88060080563f000368800432ed1000440801c2d00af7883480a54880180200000d3eb82880be1b0aec0060080044324dc2c806c613d1c0020b8dbac0040084871b00018c800e0803d7b00c7a880100800265080042700cb89004e080010f012654801e0284d001e8080002b08000b30c63e100d20800419035c3c802a0800107095db8801e08219e300048480523bfa48002c1734b001300d2cf0000c08010c1006df8802c0380200064080080f37db088084021b100044060ea8005a0855fc90000bc80cc081fc7b0014bc827c,
  0x8017ff006c2480b0081b569000284818008132b50031dc8004080b44900633c8080152674009405e2e401f84b359400260276280028080007f029388804a0800b290062a4806a08061f100c210800802924000280eb35000ec080085d019cd880240839c9b0000508072080a0fd0001b48022080a12f002c2882522601fc02461bd128001e45cfe4001208003df021738800253453c001208009050324d080480821fa1000560803601a83c004208002f90408b08010080836500be5080260801e8f074dbc801e08003f5039e98827c096a53100001083780802363000e20801e08040eb0004ac802a0b3bd0000401e978009006427800140800cb3001e80802e39897c000c080011b0ab8c48066082c75f0000c080260800c6101eba4805a0805f09001f4081ae086a0b100003c808c0800fa7003674813e07c0700010080024101d730800608001a30a995c806607c368002a0800071adac6c800e,
  0x80042500c9b48114abe2bc000e080c541006de881a8a4bff8022a3b4ecc0160080c4730059ac80b0217a3c002a0801723001be082f41f32f8007e0281e4002e0802fa5088c20802a50d6fc00080802ccf02e52c800a08015430010688062121e440042080026b284020802e080058f01b60c802a08072f50057f0803c519eb800621e6374008e273618003c08003d100b3a0801202c31c005008008c310d95c80302d278c00be080358d0261c0807e081066d0001d4803838a96401720b013000782677800168035d90000c082da93000a68804408004a302f3f0813002d270035008245dd000b308016080295d022a34803808155d500166c800c3f59ec0006077530000a08a144f000054803e033a40001208002f90fc88480220851e170000488008080236b041a28835e1300bc0014d27b04001e04e5d8001c02ed10004e,
  0x2e8438003c08001eb00c8d08090104c10001e080078d13b2c4804408005951123e4805409eddc004065594400141304ec0022080c3110056288048080136901c3c8804e5d86ac00a833f054064e08003d70057c08032085a47f000194800a086d3190000a88060080028d128b08804ad66cac001c06594c001a08145ed00279880281adf180054084ab33000030800847ba80005402c8180018080fdb7000cb880a20ee7140034049b6c008c49cfcc0006072bd80162508ab4003a154aa0006c080000d08002593a9fc90036080029305991c827808002777cfc3c84cc080499700183c813e32a70800204939e800060801f85000dc48064080a49b0089c48006080006739ae7880501c74c800060800f0703df04801cbe3c5c005c0804aed027bb4802a0eebe8000a084e21b000204804e049188004e31a46c00020b2c78005e,
  0x2ffd00014174f58005e080b0cb000324800e737e7000460800c610087fc800c08027170025bc806c0803413019e54809008000677415f4808008267bb000064803c080008b08000a70c7e35008a34c3b80022080250100905480780eb83c0006080ed1f00019880aa080363b073084821c0c418c0006080e287000f70801eb6fe4c0082080201d000ed0803804a420003408001cf50a3a8806c37fe6000260821740112080a98700015080120800f4301476c80304ec87c00320361a800be0804409004a9480a20872923000078803c080184907b93080300800b6f0412b0803c0800a315a739883180801619001d88809e0711040024423a940010c5ff1c001e0435a8008c080006b532370800c080b80f00042883a00421f800681a7e48003066de58003a04590c002c0346e4001c2fb95c010401ed64000608010f3168fb081380800059073000801c,
  0x8000bf055848824e362eb4003a080e753001ea8801e02130c0036042ff0002a08007db6b7bac801808002ab006e94807286671800320801871000f5c805a0835fad0001d08042d2f2cc02e00806f110043a48038080046316ca748016080b9510011108048080368f000420804a08002dd00acac80060911800004080512501c1b8800203ed14001608012c10b03b8805a08023330d3b2480de05aeb8009e14dcc40012080968f000398800408000ad04b390801e0f687c004edb6fd800c0080069d0072188060084050d000078800e08025cf0015348042828958006418cdb0007a2dc7fc00840801813006a6481d40819db3001574821a08008a5010d88806c0800f25071640806e08002a102a494800a2e9650000c02d9d8002c0328a00094080d9250076c8809cada180005c0804d8d01632880460d7b2c00120800119080013725f5190038100020900da18824c0806faf0026f081c0,
  0x8004c708a7f0808241150400140800dab00c9a48012080004f0a37608022080e6d50005ac8012080035f4eed78804e08056b100a77c800608336bb0007b0807408008bf110698802a0800b9b01253c8034081471900014480140af3240004080e16d00062480660c0210006c472c38003e027a9c0022080ff1d0010c880140800f170e7a3083c0080a3a900355082c4024fe802c80cc6d8003c080006d025e60802c0805527034b388010080038fd08dc880380800c9110641880340800e7d003db0800272af640058070f14002405b71c005a0800683065460800c080094d53ee188050059c18003408000c74e57c0802a080325d000b3480260b6420008a0913c2f0000148016080110b0934208030080040706bd008080197e00018c026eb800e40800e2f040b2081cc0da658003e0f58e400180803d0305abbc80520802327026688809e106c3c00160800be9001ef082f605bf0c008e,
  0x80b999007434800e05328800040819fd500027080380800469033be0802a2777fc001e0b2d90006615c3140016080cd570038e8809c0801c3301b8a080200811d250016a0800a080b41700048c8056080059500dd60803c0800ac1028aa8808408003970b342081068556b4012e0603c8005a60b8fc003c6e54cc004208004cd2807a8805e080863f00b1fc802608037d50005c08016085f8e700006c805416ea4401be3db79002b608006cd09297c80c80d64ec00f008007f702d40c803626f0f8001e08009fd00747480d0080332f000564804801aafc0084082750900057c801e080051107b4388056080008b09f4fc8054328bd400d0080614b011e8c802a45def000ba0801999093bac814a1bf0a8000e0800cf100259c804e224b900046080048b00b13c800202e2e000040800bb7039888807e028704012808036d10090c4832e0800a6f19d850813a080a423003c2c8246,
  0x85988001c02fe20004266d1dc000608035e700183080060209f400aa080217d002530808e080240b019c1480a808008dbd3f0a480120802b990300608024c3f5b8001a0260d4002208013ed008d60800608c88a300003c800e62a308000608002a1016c9c80481a13bc00161804b0004434b4280228080e0530001e8822e080be07002974801c08000c7443bbc80723578a0003c072dc800685411c80132080a175004b1c81d40802c9f0b37748034242f94001ec01d5800680d7698007007771800120821c0700096c800e0803ae5046c48804e08002bd00733c80400aa20b900000c8024080011908003c705c5bd01c408079930074d4802e0800fb306b610806e0800dc7091234809a0803e57006f608012039b34009e080013d0be700800433022802dc062c40003c080abbb000288801a08001b720a97c801e0800449010c48810665a4a4020412a71c01c8,
  0x80010f0455f08096080134f084344803015ab4c008a08000bf22b370800a1cc104005a08003e5008b38808a08007c3002ba480180800a813329f480241c04dc001e208c20001808001f701cb9080320820177000a54800a0803fbf042b288030080a10b000168801e080032b0060cc8014653ca400220827769000450803c0bf328000803b488003a080099b05f064800c081140b00216c807808280f900006c83fe0a56b0001008001851284f08032081104d003a8480760f39000006080529300152480f627dd2800200c55780030cb2ac8022e08000c71396848114a45f6c00e2080005908001330d9da1011c957268003608000b505b4448034080341b000924802677a388002a08033790028b48012080d603001b70806408060f500028880480802af102f5f8800e0947c2300001c801c08018b3114774803c098048d00000c80de080178d13935080f808000a7029980833c080283d03356882e6442fec00f2,
  0x8001cd18fc40801e05d994000c080028106d84c803a0803821006108800e01cb140018080999500d4ec8064279774004a08006b94f09d080240801d3900311880a208013192b334c802aad8a300120034a30000401bf18002608003a107a7ac80420800c0b22ef088064081a5df000b708056083512b00055c80a6080002f3c7ff880e008086f50005a8826a13b0c4029e0fb3b80024080094d1eb280808c0800737022b8880701326a8014c179d1000de0801a2d002c14802208000ad08001cd0165f1007e6800040018082a16f00023480020800fef435bc080789e33b000b80806c730002a08036080305900129c80e6080ac1b000368801006280800b40804e35004620802408008cb0022388036080ae8b00654c8008080543b01280c801e080062f004b2080240861991000038800a0800d8704227c800603edd8000e024cbc00040836499000084810a080c29f000400825208002770b86cc82a00895eff00004c8366,
  0x1068a80002080015108001c901903d003c082e7b3000154801608004c1081c6080306f9f0000200803e050050c0802a06de740054137e5400240387440010080699700c51c800e174c4000366398b4006acd44000038080091d01793083240800fa7002b7885b809b9480022081d4ad000504801e087a9750000d880e614bf9c001c02cd6c00120801d090017d0801808006ad051f00809c080c1db000b28801e08ab7e700006c806e01e53000061088140004bab07c000e08148fd0030808030080026b009e20802a0800419013bf480102918c400ce080003d09e830801c0802629009258802a080060d365cc4802c0807fcf00098c801005ec5c002602d2c000526d9a940102080022d2c30b88174080a69100021085f4080664100d12880d8080cbb900076880120808927013a3480085008ac00460802f410016f880120800dab1212848038080220f052ad4803608009490bb348800c,
  0x8059ff00048080a808019450fb730816e02d0e4035408005e713fb3c80660801b4f007e60801aa8683c000c0889d110000dc80526f8cd00008029ea000a80801297269c908048928600005408035bf0023188148086627b00004881ec080ea4d000930800e08054a9000674803414ccc400140800493014e4c80580800869001a4c803c0809a5500068480060812337000210805609f59c001e53e8c800180a86727000008807e1220b4007006d1ac004407f8640030381c2c0090022afc00120800a6302acb080302932f000242ec4d8003048c86800280800581254fe8801a080119b00130480a60801a7d001ae8862aa05144007a0807685003cb0800a063e040038080775d00051480185f9a5c00040800097017f7c80180800dfd13746c801a3d17d0001608000e935370c80360800b5d3a20188036080201d05f2d4801e01ad90001a080013301a41c809a,
  0x8014b7005224801e22f8e80016ab345c000201a45800109616c8004a0801d09023f2c801e0a74bf7000008800c0813b61000100803a028b3c00620952d19000028800408002ab36cfc080682dc11000660b848400340a3e8400f801cb4c00c602fcc000341cfbd80168081e6a100025881ca02954c0054080276b00929c85bc080004907fddc8014081af0300053c80220803aa9035b98801a038d4c00125d34d0001001e030001808038c90330c080c205f59c00060805617018e3080048898d8001208026c30d758c80540a1454007801e24c0032081548b0000b881d40800d790126a0804c082c24b0002e8800615f72c001810004fd00cbf48164d8e7ac000a0c3f90005a08003df63c0e4804e080378d05c0a0800603603c001a08edd85000020805e080046301578c800c08007db23b46480a80807e9d0079ec802c0fbbf40052,
  0x80a46300d2cc80a208044bd04fb3080bc05cf18002a2b603c00100291e401700801d9f04e934805a0800977002cf0838a08017b30009dc805414e1cc00160e0f88006c0800e090024f080240800d8500af9880a80865a0700022881ce08077590039fc81fa0802f6f018c68801c73ba5000600801d3f0027308026175eec008a0800a9f068a10810c0807c1b0050b8802c080033d104da08024633f6800483bca680118080a0c900016880369c834c00180a257d900000c800e0279e000660801ef700860c80be08000d3020cb88026052a3c000a08009c70591a8801435e390001008003d701689080140805dc7002578805e2c064c003e0800d0308a91081c6284dcc011408001df1c8864821028dd2400e40829b310001a48276080016f0ad4a88140d42538001e08000e33810bc800c3af2ac001c0388ec01040bc3540058386de400ae080121f01d3b8801a,
  0x2019b0001e081e03b0001ac800a0802ff500132080240830b1d0003a880dac233e401aa0815d5700011080e808001b11638c080085e4dd0008e080026908004cf0104dd0096080179b010ba8809e09d3840042083e497000158803c080e1b5000770803a0a9356700000c801a080040f2f1a28802248b25c01ac08006070030ac805e08008f9304b9082705611500038120fa00022867dbc004a080157f18ae28804c082fdc700027080680801b47070a20808208011fb003294801a0801073001f48805e080112d0121a4805a0802a65002ce88002c1b97c00880800b296d11cc81d0080232f004dd4824c081e34700109c803a1b9c48000202cb1c00420800e7d04c2b081380801b55003ac080d608000c108003b30162e5003825583c02ee0800a2151f4288046084b64d00003c80080801e95000bd4800c1926d4002219ad900036080026b0755dc801e0802b69059e08802414142000620795dc00346986640030,
  0x1eb2ac005496dcc400785974c40042081ee1700057880b20803a0305e6a4803ed6bed801203eba08002408000c708003c7018681007808e53a9000010807eb71984005a03bf60000a0800af100c9cc800e08003a1006430800a0800e9b6bc64c80065ee5700032a23974003a0802bf902f1d88048ba7ae80252082e12f0000e48344ac5b0c00360810cb7003950808a080011508001330349ad002810000df2264ac80020804a8f002b28800415be2000f6598df4010464475c00fa0809b59000be8819e02940c00680800335393e3c80100800f2916c23c801e080002908000670570f10006888b4c002c0800b890435ac800a085c6630000d8801e08089b30003248020084a59d00035c800401cfbc003005b9ec0044998914004816f76c00e80806193002fac8506080018d00a780801e0c19e4002a289eb0002e01bec4001e4709b8000c0ae9c00008,
  0x80008b01a9248004079dac00680802051004214802e08054710205c880502bf7f8000408044d700054080ce09ad0c002a025b700102080769f006efc80ac0809a25000c6c8450a8dd0400189a2e7c0020082b64b00006480221d5da00032251d74000a08016a91014a88038080058f03bd08803a095ff8500000c801e8b68a8007a08045d9000604804648aff8000e080095f00d41480420bef28002a02491c007696a938004a0801183014b9c808808094e7008afc825808333670004ec802a09c30000442f13680064295950000c08005950036a8801408f691f000010807e0d9f240018080021d00ca3c8006081c35b0003c8807808003d71f302880c00800a998e7678819c0800b890056d084d401bd3800324f837400100801169000e04801e0800af3002928801e3460bc000e080a2430004908006080d3750002fc80360801b4f01988880100801381006348801a,
  0x800035080008949b44501220801faf02bc7080b40cdb980082080045d04401c8002810560001608000ef0584dc800c0801e2b0749c480080803cf70525d48088081032700135c800ea7c02000ac08099d7000678807e7519bc0018601b240038020d8c007008049190071dc803c0e83bc00ec0814f570003bc80e8081bceb00021c80e608065a50003208168080092501fc7082c4907fd801f8bf409800603a2808000a080067fd134e4801808019b512507c803e0806d31001708803c5a416000880802c2f001590801208046d5004b6c803c087363f00006c802408059e3029eec80180802a1d03ebbc800c080b53f00210c80782600ac00c208003711063d081f2071ca4002e463cb000720806ca1000e348042081125d003fa880020800ce3006b6c80400382ec003c080017f0111548030080158f07161c80060800751002820807408019a308a178802e080089b00650480fc0807aa1003324832c0371fc0078,
  0x8017e900596880180eade8005808029750b1738806e20eb940012300d78000a080092f01536c80cc080f2ff00447c803e080635f000520802e080009d080021d029b4500140801afb1a41f4808e0801c4f016a40832c080158f23b9488072080b3090002fc800a0800259080047f018b7100320802add0012bc829e08063770026d0830808ea75500004080100803b390005a08032080010f0800139026a350004090114100002480180800d3f014d9c805a08002ef029d308084080112d0c5f58804e0800943006204800c0e93f4003e20670800b401c850000c0800527099b7881cc0fbe80001e1549a400140f5fec004608002c50d3bf080260817207002354806401e26400f808126a70003ac80160e6ee0000c55270800440851d9d0000408010189ae00002a50fdc004040062c00c20a845bb00000880546c95f00136080024b00621c802008004690154fc816608054a9000af882f6080187f01d90c810802c4c400f4,
  0x2295b801e664fe5c00241c7a6400280833f370000b480f20838c03000250809408001eb1053d880204c6948002a0800665002c84801c08012b316e894809c04ebdc0024080045d00bb2c80ae0808bd5002dc0813808001f700a5f0834208006fb002eec803c0f423c00180804f2d00df748018081b3310013a48008027d6c0016080074500a878838088c7680066082832d000e24800c03c34400300cb50c00120803a5b0011b08048040c4000042cca48002c081e05b0008e0800a93098400027ed94800540805cc30011e081b61a22ac02a404e384003c08001df5a0f0c805a0803d430096c08092080dda1000e2c801c0801cc90d0b848060024384002a1549b000a276305c00960b83e0012201b35c011e08005813a2f6080ba0801933014f1c801408004e11ff87c803c8f11ac001e0a5d30001e080c665001b5c80280c4e6c000e,
  0x8000c501880080c408000710800359039b59069608001cf1a268c80366066600050080062f1dda40805a0802ee700052c800613c480004c5166480054080dea7000e4081084fabb00002080509f00076c801e08009597fc330800408079c90014888030080a64b002d18801e0800ae70019a480380816505000b5c801602fdf0000e0640ac001204ffd0001208e683300001480940800fad001404803c08021fb01e9cc8018517f2c00800802531009efc801e01f540008a58302400420249b800d00800ae504b91880ce080049d0047748132080014b78878884e60800607059c0c825008024fb03b1b480500802027000ba480900805deb00cd1c8010080c595001284803008008db3b4aa4800e084f74d0002c08034080095f001b78802608ed8400340a0740300000c804e08002f90358f8803c8c8bf0005a08057610043d4801208001f32e7ef8800c0819e67000120800c08043a50007688032080042706bf2c80541a4b7400d2,
  0x43fb04008a10ae400204d69f5801ea084afcb0003e4804215eca00024080dff1000168803020cfb8008408002a501ae50806e44951c003405976c0044080092f3825ac80226cd1a0000808005ad028b50804c0805713000c48800c30c1e0003c0950880080c5a448005a08056f300581c80522aa8f000623d564c00ae050ad0001c9e392801040800e7121a07080a20806e750068b4803402d774013e08016d310e76881346d2220039616942c02324b555000320800065080009d04a9d5001c08003550224f48036029f28000208008bd0359d480e2abb1c0000e078de4004035d1d40032ac8ac0001008021f509e6a080540203e800380800cf1002de880ba093ad7d00001480040800a97005844804262ce38007801dad8002a0801f75027aa4800208008ef0e804080183a1c3000c47ce2b80044,
  0x803635000f04803c0c7444010003251400e008313190000bc800a084b0fb000048801e08039290088ec800e13c370002208000fb0f3c0c80240805245018d748042080122b00bd00805a06f78c0006084348f0003c08014093cbb90000288052080d1b100084c80020c9230007608005950dad3c8062080e375003340805e0867d1100017481e808050a1000404807e0800c31001708835e080552b0021fc8224073a84000cc273ec00a291fa18000608002a101ca44802237882800564e116c002a0802ff500066880342975a00032080089b001a3c800a0888f2d000048807e0800083080013706dcd500140800ae700eda4804c29df3c004208001b703e238806208006f74dafc480720dc1c0003408016f90607f880320801e6d001a74807c51e64c04b0080413301f8fc8038080fa070013cc80300f14240006080260f00b9c08028124a7000482c20e0002008009a315c760800c06eeb8005a,
  0x800c2f0252e4801a080042d005b1080122883d400340805a0100ba248008080042700dec4800abaa7a0006e080092500a0e480c608002a5a39648803a2e24a4007a2520b0008e08006650570cc80740b581c01aa080017b01680880e4080bbdb001930814a083f12100004c81b408008cb0021e48024cab8ac00184c37c400200800d4f05bd9c800408051470029dc809008008e9002afc80480800da3016d64804a170ab0005804d040005c0800f29001028813cb878b001b00800af102d3f0806c125fe800140811c7700221080be08051250059c4801402173c008a58e428005a080035bc1bfa4800c23b84c00b8080080fc0800480f61c9e9000f80826861000220817e08004c127621c821e01c1a8008408052db0018e080281bc2d0001808099ad002520800e08003290250f48066568f48003c03fc4000281110f000f07773f00062080052f203264800c,
  0x80010f010bc08048081d51b000f3080a808521f5000060807a080138b0020748006080111509c9a0800a5cba3400123627a800ae32477400d208019cf0e1a388792080004708000e32486dd00020800061080006d0ae401006c08014750054388036080108500179c80300802f6f07834480420925927000038803cd59460003408002511029a88020056e58002a9cddec001063b49c0090080c18b0092dc801808002a1020b8c80249a63a400306b80ec000814684c0048cca99c00280800cbb2cdd5c80500803c1100d934806a1070280054214a4000021f7a4400280803d1b0043748044080266502026c80600364540018085b83700003480ba0800025508000804808013d5019370806c07c23800d25cfc3c07b40b331c00120ba7f800180800c7300388880300800c610118c8802c16f880001e06ef7400044b363c001e08001339f3c00800c08001bb07f7888012,
  0x8559550000c8801c0800089080012502010100326d07ec006a4dd85800420800ac10947648014080055707a51c80821604b800860955b1900001c825e08005d5111e3081361c3fa4050c08006f70057ec801608000c108000f160c5a100320803b5f01d71c803a03bec8002027e34800300fb2d8003a73277400360d6d88002c214b100052c06ffc00120806a4b01a208805608e6040018080ae5900a5ac801e073b1000640800097018618802a0801c4f178464802602f3a800240803a270012a0811e08002c51ecfe481a608013bb1102a8800a0804a5d0234cc8056067e88001608f319900003c80620807d1b000698808202031c01922dd20001e80805d41000890804608096a7009abc8050081002d004d5481b40800515057a2c80260804903036e3080de080170f0520cc801008a28c900003c8002111a1000480878e7500016080240800377004498805a02f5940036876598001c,
  0x80299b0022dc80d205f7e0024608003ad008f5c80660800119463b0880120800a1f0083cc80341dc3dc00322769e800c603a4e40028080a11b0006cc8018156dec001e59bfb0003208b5040100080010f04ccd480020816699000248800c0840d93000070802e080316701d22c802a088ebd700006080260899d9900008c80120800f6b00d4f08046086f7c00544876d400441581dc022037d22c000e090ba73000038803635f7a401b00801b5902fffc8166083e67d0000c084bc0224b80032080028300e4dc8058080102b00b2a4802a0801693003ba080240801f4b0677288032048b5c00460806bff00025880080800883084f98809a0800aed056cc4800808009c759ccfc805a0802a5506ffe0802808000b3018e70805a0c402c00d20802c81000708803c0be5000030afc920006831a930000608029ed002fec80780814d5500045480400802ddf03303c805c0d240c0132,
  0xc7900000608040bd00cbd4803005db8c003408351eb0007bc805a0800065080013306d129000c08745f30000608042080028103e5ec800c0800095080036d01b4a5001408003cb006eb48064080366b002e2c8032090cc5d00005080340975a9b000018801e0801c2d00bf64800604914000ae0805fe700fcb48024b8d484002c0803a6702896c800c08024f50034c4819e11683005200327300054080062f035da8802649469c00420800223053828802aa334140004077784008c0801d75000e2c8022042000023ccf7df80034080293f06582080329ebfcc001c0800151080017504518d00180810ec5004bcc80960814c8000e039754002202abb8002abe2cb4001a0804a6b0094c0801e0826b2b0008fc80900813c2100065c804208006473a5b6080ac09ca1c10000188024075cc0009295e90c00760804d6503a590802a0800fd30a25dc8006080d8670002d0857002df9000265cc3e40030,
  0x800f25009a14810a0800e5d0e2bd080120813ba3001684800a08017ff1228f8803608002f50433d4801208015290016f8800c64f8f00060080eaeb0063f0800608001f3008184808024d214001e086fd4500014880245b4360004225b604000417187c0006022a58009e083dce500029c8082080058f01549880420800b8d98598c805408003a91a364c810e080004f035d0080020804b310006bc801c08000c5167cc4815208002ef10fae080e80800ac1140f70801e13788c00c60a4088002c107870003003f7d0001601cca40024081cbc70003fc81c426adac033626c6f802ac08001990099d0805a080d4590005a4802a1186b8000a08012b927a3bc800e08196d3000238801c08005290092a0800c080048101e048800e98bf4c004008001a5080022d0334ed006c11b854005a0763e000e4080f7630012a880068f8b9c008c0d6054005808067e500ea84801408d9bef00007481ce,
  0x80993100087081ac085438900033882b80803055002078804cb90cd0003c0800a7b4cebb88032031b1401561e2d38000a080f0bb000324801a04672000220660fc009c0882e050000cc812c0c1cec02fc1ad9f4000c07a62c00bad9a468001602f64c000608001b7080044500acb1006666fd8c002c49281400d80800923002ef4804602733000680903e000be080067f4adc54817c0257540094082ebeb000054806c4dcde4000208000fb08002f9011889009408000130800773168001003c08003c70056b8803c0800455161f70804a3846d4004208001b1287b48806c080061f06ece080a0037920000c08007ed0d1cb8804808a0b8f0000d880560800745b1d61c80f09f4d2400040314dc00f2080251901cc408088200df0005c080fbe300087880060800acf001e2c85022c5308000e08006c500ab4480a00b13e4003008009a90037a48080080887b00240481e4,
  0x65154000cce916c00320b66d8000a083dcc003808019db05b07c8018026974003a081e36d001110808a08091f1000474802a08031270013c880980f18c8001e08244f1000074813c082c13d00012c806c0628bc004a07d518021a2c748c00b622439801501d76e8000602782400b80801319033aec80c001cfd400360800295017b50816408003d7010dd8814e15ebbc00069eeda0003271ce24008eca5ba000061a47ec000681e5680038085e87f000028805408007ed00287080c616bc7c00308c0794016008068d100024c81ca2bc0f000e4244a1800dc519f9000680545e000be08b5bc700002480423e7de0012208000e5031c4c804608000830bd0f0800208002e3af549c801608006fd0061e080303fd2c0002c04aba8016608744bf0000fc800c15d92c00800801ab9000bec803a,
  0x80068501a4fc80020a8cf800128c9c9c0066080058f53c2488024a023a0005408026dd009698800a080042d00fbac8068619b0401785ac8ac00f60315d8000e080120d0783bc8064aef414002c080703900078480646fa8b400240800f4300122481b81991cc043e0a5dc0001c557f88002463a14000620b2d9c002e06e8e0000e0800e9b001f3480a80bac5c009412cf5402000803ec900382c801c08001c947c3348002080068300cfd0802a0602cc0046c3d83000b608029ab0005cc812a084e700006048d5c0018080074f031f44802a01d8e00008085b4ef000070804804a300000a225864000ed4ffb0005a08005ab00596c806408010f102418c822a39c70003cc082c4fd00047881f20800463104f2c801e0800fa300102880700359e8002639c0d400160c9930001808346c30002408036,
  0x80024100d7b48234104114002210cc80007e118dc4008a028e900264297ee8007e080077900d854804405c71c002a08016c3007210800c0800269045ce8801ea841ec00a2053cf8003649a504001603b6a000140801a35030188801c080010100f24080720803637004d7c822e08010250a8c0080c8038bd0012c9d32f801da01ed24007c080036d08006fb00612d00022a2c180040080125f0377b880aa297374000408089570005ac80f60802881035820807407299800120802069000ecc805208006550305708086609ee400580805c3900d3bc809802068c007c159eac0060082ead500018c809e03c3d0004c8ee8b80036308304038016daec00cc97f264003a080028d080051100d20100de04e23400f0082e1770006e480420800c31714f608020080131900992080960801fe7173f2c801e528e380078b74aa80016,
  0x7e4d4008a04a6a0004a080059500740c803c08010251178ec8006082895d0002088040080062b1d059880060890ad90000b48020102db4001e036580007e1b406c0040080286700122480781386b4016e084a8d90000d880900802b970535688048080206500337880440800a1f14ec0083f4020da8002c08000e301e0408016190e2400140cc7040052080bf71003288803e90f98c00182e728400180800a75004b1c801c0802a6b0bb6d4800208006f7003cd0801e08017630431548048080074f07c36481860806b5f00078880fab17a7c00440815c950018ac807e080043f01f16081c808039fb0035f080e42617d8001608000d30800199016a7d00060800097080038f073b91002a080952d009774806c221244003208008dd002bc0801e0821125001144801c080051103513c808c04864c00fa0800c9500e1c080180800ffd540210803202101400dc279e0400b612642801480800089081b888026,
  0x1652f40108080070913bc8480aa05df40000c080597b000cf88004072120005408034af000828800e46a71400420800a3100c2c8804c15f3c00008c6c49000120a957400348346fc0224081422700166c8142080149f02437880ba2afe34029009a69c007c292bb4009c0c7794017c0f5a94000a718b48003013bd3800082f37080084091490011401dbd80054080038f1691c0800a8ca4bc00140800c61018e54809408000719de39c80020aee080030081e2bd00039880286e02080036080327b01eb1c8026077a50003a05b5cc008a08009d90077588158080395b0031e880ca08245c300033c806008183f5000b0480540a373400143590ec006a080003508001b70648c1014ccde6680012045d1c001203c1a0006408006650062b8801a0801c4f0ed5d480ae0840f9100009881f6031b3c0174,
  0x800f170b9358802408012cd007380801408000b5023518802e39c6b4001e01fa40002c52f01800e20800ed1014b2c80d2188d0001440804bdd002e08817c085180027c08123eb0002a8800c0803ebf002dd081000800ae5001b90801402a128000405e440007a0c6586900000480420800b5d0075f881661218b4010a05e2280012318e84002806f444000201ac500028080013d00efa080620805e690013b4803c024f14001c18000171478dc80540611c4000e080056591829880340806b87000780803c080023b0800287013999016812031800364a4ec4031a069f9801180801b7300721880365158a4006008004fd002f6480de08001d33d51808036080e2af0002c48012080bb2d0007b08026c7f09c000c8f06a4003c0803749001b0480640804ac503bab480560801d21047560802a080014b08001a503616500b42f581400182686cc00aea34a28015a,
  0x80006503a6d4809208072f50002808066084b455000304830c0804205005efc81ae02dcc00008a428b0001e08001fd08b98480280801ddb000bf4802a0800c5b0055b080aa08046df003fdc80240de7e4019208001df05965081366c0ffc01a60806bbf000338804608012370a25f4800606714000547a5db800081069b8000a0600cc000c0804bb5023a9c800c52e1a400720800125380ee0802c080299b03b7288066080531d00031c801c0a5c54002a4442d000920a7a440058080927500066c803208016f9001468817413489000840807ea70019b881d4cd0d20009601fb1c007008011c3001e248006066258001e080179508256c805428692c0050080ae8b000db4803c2e1eac0006080082305cd4080ac0a3bd8009e0801b3100333480226315d80030a65a68003e09b6e4025603516001160800df300ba1c81300800cb96865748006,
  0x840840001a0805777006a1c8042080424301d128803636526400100800b5100245480620c95380016080271902aef48012231eb800020800125011e7c804860c0bc003c08001bb7b6d9c806002dc640054080263f000ca4801e08001f70b5b988034080146b12225080300802beb0989108014083f98900012880be03c27c006206204800660b16ec0508644664005a080020900f8e880800801e250fd468800605b09c00180800c9119accc800c0804813003b24801c0804d33003c9c80320801c33001118802a7273c400b808023d5003abc831e080cae500049880020851f1900002c801c08000ad01595480203b8ed4004008007f7008a2481080fc234002404da0c000c08010bb001a0480081405c4002e080009508004a90431d1002c01e9f800340534300002025d44002a08001c9018e788004196830005c080e3c9000c08801e080044544d3ec803c06ad9c0040,
  0x80048b3dec60802608000bf8a74e4803a080353b00c8a080480813adb00015080302a279000500800dd5006e50802801be40002a5d6d5c000c664674005a0800e4b0197a0801402dfe8005e0801915000dec873408075970016c4801608009a30b93b880300709980026080cf7d000154805a08008537012788018080490d00902880a0080155f000be8801a080024108003590097cd001c2b13dc003208e018004664fb0c001e080003b49a4c0802a224e4400141086640012080094d00a16080346b6ef801101100680046080af4f0071f480140802ba30564c4801c0868440018080020b0d971c80b408009c75ccb2c802c58cdec000c1a714c002a03a33000a20c4dff1000004805808a954003845170c005a150698001e080c2030002248040091cd4014602c630002808546250002a082b20627cc009ca90f8c01f21aaba00330,
  0xd1dac0028273f9c02f6d4f17002a008003012bacb080be08025ab0e387482ba0801b730e4200804608da2c003e08000971a5e98808208001a502ccdc801407b9a4003a1ea578001e3e4d7400262a7c10004c5dde48001e0801115000d2c802608000e308000e94561110010080189b0140d08024082f1eb000228804a080015d00b1ac8036081fa4700042880342827e0000808008e9005c9080761f8bdc00620806023002ea08084080022304ca688018081d07500014880225f81dc001e08009ad004428813a0800c5f060524808216e93000380820a41000e80804808015d709f79080b4080094300282885fa25385c0054080a4d5000d4c802808000c70d0bb480420800133080017f147199000209367c006008aec8500001c800601fa48003c080118103e470818a08019a302b11c800208000670c7d08802a08013d9001714803a061530001e3b4bc4004808051890018e4804e05ef380054,
  0x78620001008001af1608c08104080010f080060d00e6a901cc0807f5b002be0827c0801fd3037848807a0801f7b00385c811e0fbc58003208251810006c481901775ac00180804ab1012594800609392dd000018807208262d30001d480ce09b6f801447c6bd0002408055e70345388042054e14001218494000102226600072080025f3f00548030080116f00e04c80e62d8a700022080009707d43c803608052090028208020080089b007c60800a08001b16b162480aa080137b00d68881b01093a8033c082960003608001bb7e1564800a080174100ac208036383d54002a08000ef141ea0820c543f680004045a80000c0800c0700a2a8802a08894400f60f1488001a080c34f002a34801e154df80028080033d92023880060804fb7013a4c80360d3e3000260811b6700070480ac08003b306beec804a05a9080046221d9c008408b16400260a091550000088036,
  0x804bdd02b63c805813a22c008c02f83c001c08008f9001d648002075508000c136150003c033208001c08003710050a080320800eb10936ac805a0814b390001b8800a080f97100021c802a0800a8b0028e0800808009eb03a570805e30777c004aa88bc0020a30668c009605050000ae081159300014c821614b288012475c330001808010210993008006080096b1e8afc802a080010d08001a50cd6210050080043f00b600841201b99c00080800e870016dc800a13384800420846a450002ac807808019b505fff4802cb478ec000a390c48000808001c108001f30157e900b2033834009c0846e400ec0a8b2400041a9bbc011c2385dc005a08c40a3000020808e080c997003534805a080022323e8308050080047f033c7080d0b8f770007a0804e5f0006048028080010708001cf01b9cd00140800d2100ace4805e080214f0015a8804a13409c00360debf80024,
  0x8004e11b1fc080520801df9040b548032082856d000e188028992778008a0dcc44001e08016d30b4708800e6f48bc002803596400180800ec3000ef480840b20d4001808003d75576dc800608000c11beb08802c080010d02432080180bc2300046080468d006c24815808210c017a0802bfd005c808172080016100fb7c80a40801a89003ae4801008003cb164f0481860732a8034a08016af00269c803008024b5093814807608029ed00706880148daca0000a08008a504eb04805a080050b00cd98804a086771100013c80305dcd840034080033d3c53c4803c080dee3001bfc806e080010d080017f27a559004801a188001e0802a130099948024094e59b0000148022033e70009c08001a503a5488036080f94f000174806837dfec005a02f998002e1291ec00a8080108719847481f40f419c002e8b75c80126080163d0047c4802002294c04cc0339cc000c0e33ac0008,
  0x24cf480096931df40002080ac8b0096b88082080051700329480923747b000220801b6b000fcc816e02505000e0080871700a51080dc080101f015b28801e08283790000848044081ddd70002bc80a80804a030011d4834829761401ce081703500129880900f2c18016e4efa0c001c788cf40020080210d00409c8004080208901896c802608045550031f0807ea3b08c006a08d6f810000608042080040f4834ec800c21480c006608484510001c88024080098500375080140a3d18007c0800cb30170d0801a08001df0097f480ac081dc210007d4800c0800d8100135c8054080016f01a64c802a08052e5000690800208031c302a034805202de58009c065a9000360e094c00260802209004258808e0800f0b067e848080082ae210001dc81f00800a2100a83c84580800b7b0e699c808a0806b27000628806a08016a90106a4806008e83c000c1cf4ac006e0809ce90001f0804e38c23c005a,
  0x808951001600801c396048001421caa00072936884008a01a9a8008e2e137c001407616c0036237ef800c008009f5001888810c080103f04bf60807e87d26c01b20801723000e0084600801ab900ccc0804808000c108000ef41dcf100260804e7900860c80160803bf500142880200800bcb0035a880700800dbd1049b8800e08010f1063bd4800408001bb8b0e9c8026089a18d0000288012152c84000c09a9ac007c40d2bc0032080085f029ad08094081b2110000d8801e04fc14003e06cd70007c082b9a50000d8805c08002230c2d8081540801169005028802008007c300a7d880600743f800ae082d4bd00065c803484ac1403080801ec70012ac821c0e8b3401d4b7980c0006ce066800180802ed3043e88800a68988c005a080059908ece08038077b900046080061f0c638480180ac9abf00000c800608048f7000df8800e0a595c00400800977002cdc8012,
  0x177d0c001208027370071d88004023100003e050f0c00c40a5dd400020801fb500bbe8803a49c26c001e08044bd00fd98807a0803ed700418480480800859001ae481545656a402ea080008308000fb024a190012080045500430c800a1f3170002408005c90071b88026080009708000b302f1ed035a08007bb5521e881ae1321440036080014b8faf0080aa0662d4002208007c90053b880201593e80034080364d00144080140717380028202db8005608005d103ddb480a201b32800188ccab8002e2de31c006c080057701389c80f21f2430012008040450402d0805e0b8d4c023a8eb4e0004208132d900354c810e0803e09000900830c580ff80002080029313c4b48036080033d00cc58802e08052a500dc1480b40c55bc00c00801c090b655c803e02f7f80082080055d04d9648056a070f8002a0c79240030080239505e40c800c15cab4001e,
  0x83e38c00380e681c000a08134090000c0810a917c24005431240c0046d1836803d2090e04f00002482580801ce1001bcc80020800209008da0807602f8a40002080534700179080361b93ac0006272258000408245b10007b0807408000c701d97880040824dcf000540800e090606f00001c800c44ab8c0060080044f084f44800a08004c79199988008080060d003f3880280800af300feb8802c08014b7002680802e09b529f00000c80547bdfec004206c9180014036e5000600803be3004f70802216fcbc02ee0e9910003215ab7c001e085b87d000070802208036e301088480620c9fb800b408002651be4a0806408001b71e3d68800e0ad24c004608123d9001ad0800808000b50709a0806c0c23080492431aac0064181974002a080006b080033d09982900420a2d7eb00000c80180800ae704d0dc807e080011b08001c90489d90002425dc40048080133704858c806c,
  0x80075104753880068e0314000820db0c003c6699f4004010bad4000808020fb0024f4801c0800e350338ac800e074080006a98e3bc0006461be0008a0203f4004e0800a7f3a8db0805c1b075800ac08029ab00132080060a788c013808001cd1b090c803e6d4c9800040805fc500b82080421062fc001a0696b8002a03aa3c001208002690066d0805a0371a4017e0802c69028800804e080009d019d348048080393d001aac80bcbb798400c62879500474080dbaf0001a881e03f82d8003c08b8189000070802208035ef04e3fc800cd06ddc00545a237c00020800443026188805e08173330002348008080052f00577c804c0802a5f00d71c802a080e657001770808c0800ddb002eb8803c08000df2c4ca0804e080095f08f8c4807c081485d00072c80244d6d84002435d444000621d77000360e88e40078090f540108,
  0x8a2c7f00003c8036ae64f800540801433001c5080ce19c31c0012455030004808006115029c08060033b80004808146b90000b0803a08021c107254c800c08018e501029c80bc080008906dfc4801c080276d01f08c803e080a7950006b880221c42a400fe04d048000a080340100285c806008005f3080094300267d02ea08005ab0ea0b08414841fb80040510fd8007e02bbcc0116080a1ab00098080780801cf303a970806a08279a100027c8042049f38005a400e2400243e772c000e06476000b2080899b009e64800608016a90018308078089528d0000c08002080085392bef4804037146c001404a234000463f2ac0074058cf400900815da9000184802208012c1097740806c080004309efe88048085578d0001f88006080146f000c0c8014596bac006a080049d7ac9d080140800a9f001c58804c08039eb01a4f080440818efb0007b8807e0804b6501c43c8666044b400124,
  0x8001e702a45c837a0803fdd004d20806a0801c4500114c801409c4ac000c0802e6f0038cc805e08000d308000ef0534910030102690001e168864003c0801e010192248120da8be400a4080080500835c831c0800089080010d3faf5d0036d927500014646aa80010080109d033c4880080826a5f0009c88132080348b00065c801803052400cc0ff3f4006008060e900118c800c08046b100053c80e40800f7f004b9481440806d0d003b8c80820801ba7029b2080240804c2d007038800c080774b006cc080e4096c4150000188090143d4800446475d0001c0801345001d28800608004fd004ee480304c2414000c080d783000f6c804a1a99800052080538f0012fc82ee0e4c0002e20800c89007344803c2aecdc003e02f28800160801ad500540c802602a49000360820dc50000bc805e0800a613c5cb8802c080063d08d43080c6ad1a4c008a039d7000a2080a05700a2948012081683d0009688052,
  0x800679011f0080b80c63f0002016fa90002e080232906e6048020080028100c6f4802808018350292bc803c08008536cfe04801e181ef0036c0800277075a6880b401d2500254278f680024080052900ed80800c052678005a080006508000f10859c5001002733c000c080085d6a46f48012080bab500274880540820af500009080fc0800e3b149bf881ca080e23d001c94800a38c1f0005a080bd9b00069c801a0804f2d00b6c880240aafe0002408000fb08001192d2559005a0801a4d002864807203da00002e02b7dc00980879cc10000c4801c04257c001208fc32f000018800e03b534009608001c1007e7080ba0802f4d00cac482040800cbb038d94812608006bb01a25881ce05aeec0082080332b001428806c0dd5b0000c7299a800184f2378002c080045d00337080160800935011814800e56b8f800046eef20002a080eac7000474800e01ee300088d285200066,
  0x8001bb0d2c68805216809c004208001c902d780805ad27b840014080109103d414800a08001f370995080360262bc0060080074f046f14802c0800f6b2d8dd4801e10aa70029e08108df000954815008100e100387c832a08004a3ba82e081740800191080045502c59900c60800347080035900c6fd015608000fb0a9980800609a8fc0048080f223000294802c08004cf2933cc80120806fd301a5788024057d6000040800a9f023aa8801a08001610d7d14804808030d103c80c801c0806bff01a76c807a0802da900c00880cc080630d008a10800a18336c004408eda5500001c80489823640012080010f0310c08012297a0c0076080060d2beab080b6084213d0002e483f00800445006b2c809008006fb00cf5c809408bc2c0186b36550000c0305880078080c07d0023588008a1fab800280805705002328803008001f3a5fd688060080ce7d0005e880c83f0b480126552c8c0018080010d080016701123500486dc3840036,
  0x800dc904045480340842ae700036c80420800ceb002d00800e0806d3900076480060814ebb000b188022080079f006cb4807408009a9b1a24c806c079a24007e08007bb00515880300b537cb000008808a08292b700071c80120800623003f4080100ca0e00044a41628003a86d6fc006e08003c7021368801c0800d8100135080e6080cc8b0084ec804ca62abc056014116c00e805f61c01e81527dc003030bcd400061ecc20000a08027b300fb648008b0c834001c080041b271cbc80144ab0dc00341ecec4006c489b94003e080075700b120800c08001750ae6e8802808008277abc98800608080ad00308480864f08a00046080042702856c801e45a9c80198080281300583887220802b2700e50c803c080c59b0016dc800a0802597000798801e08004c10054b4802cb95574005a0800101080019901721100340800c8900a2d8802c246890001e0800cb92995fc801611dac80020,
  0x80116f00f44c804608001670155b880147cf8800012080160f001e1c801608004cf022dd080c8080041b0555a080340359b80014637b100076080025701836c80fc8a0dbc005c0581e40210080116904924c816e97a1b8034e10c5ec003a579d68003c08012cd0b00108134a41a2800a80968180072082a0730007cc801008003d717768480360800ac101054880a2080245f00a7c4805402b8fc00486a0194002a2a0f18005a0800a93006eac8014083c7cf0000ac80160802239005f70806005cc10003eb0a05c001008041bf00b73c80c8089e7770000ec807c1c3854003052b71400680801d0900475c80220613380032080b5d50004ac804008015cd0012cc80f60233b801a00800cb3024fc882680802ae3006b58824c0800e7100b6a082160802861000e348078b98164000808038ff02d7e480040986d2d00000c802608160330023e0805208000e5080050b02dc3d0008,
  0x6678e400846b5074003823351c00fa0800eed03c36080ce50dd3c0058089f421000054806c08001516320f480cc576ce400080cc5ee700000480a20804a1d000d3080600800133090f108016080062f0090fc807e0800be904fc08807227cbf40066b9ffe8000e12a0f4001e0e97e0000406c2b8007408197bd00031080c0080ae9b000410837202cfd401560f3820002e0803d0d009114804e08002e30227e880aa02290400400801b7301fc2c80aa08144000483e7710001808002dd03478080160803feb00d2b4800c01f2b4004208eddd50000488056088bd400040805d6d01554c8060146a24014018b65c003008001396d853c80460804e3700c8588012083f95900003c8026030de800d60221f404200803a6d0004d482cc0f344c0042080045d118d20802208033b9015f0c80081730fc002e69cf90000c1980480032,
  0x80e717000b38802e08000fb6b3274803608734ff000060803009e340000e0648a40006098ff80018074f98000615fbbc000a080139d3bbde880360499d4000e083ac010000408028093489100003080660800a9700675c807a174a90001008009f5015c90800608021af0324cc8044081397b0001ac801006c5940032029438002e08646c900006c80323c78880030082ab1d00027880280b2758002a0802cdb0041f48012080010705313080c639231c001402fcec01189e0f340188232bec00a6332910045c22e0a8024c01f08000300800cb3067b60800812a270000408085a501333880020eed8c00f60802b9900b978800c0800b29001700804e08005ab45f9ac806608009a95c53a880101b79c8005408001b70b0910802a083816b00033c8008036f0400120924411000028803408068ef0043e0803e08019db0e2da4802408048a10009ec8028,
  0x1db5c006e08351770005c080580800649025530801e08038a703fa5c803c0801471067e6c800808023270d94b480427dfeb8005a13977400b40800c11008ef4811e0faf5005a2080771d005824802a4794c8002406cf70001e8f221c0004080025901812c800e56d6d000167273ec00720800d0f035d60806ca8832800f008000530c98288114080051b0126c0810e084e6550000fc80201d315c000c08007452f4ddc8024266abc00060c6a580012080ed4100619c800c39db1c004c0800035216eac80a8085131d00014480140800493013fac80422e6d680046080031d7551cc80b0043904000a026ef8024e37d8cc0028080056506410485d60802e7f001a70804e1920cc00500bb05e5000004803c048734000608183d900013080540a745800841881e000b2080051700b0dc801409cf740034025254003802605c002a,
  0x800c4104cab880080803c4f045b48801e344cb40004080023908deac806e894b78002a2ce2f400ba08001fd735460800a0567fc0008990a640100022644008a080015108001c901627901820800fef012e2482d008068710020cc82589bfd7c00cc197e3c00160820b0004eb2cbb40026080403f0193e8803c247750002a0801da5005da480b23682380018047f58002c0808675001030802203149400240800d211b650480020d1560000c08004b10c0ec8803408157e5000420801236b55c00601b30240024b95464005a0801cf30c75c080d8b8af10006c08011a70026b8836805bfb8035408078a10091c08132080127d000de480280ec184001e083f68b00015080480800115014dc0804a08472a3000044801c08572d700018c802a4ddc60003c08019a30298688042082b325000a1480120800761002700800608015251d1f9c801e081adef000fa8804e,
  0x80b6ed000cb080340b56f80008492f880034080002908004250726f10014ce312800340803b81006300801a35234c00ca0800e4b264198800808002f502381882aa080135d001464825a082dbc90002208084026a58038465a110001208001eb00cc1480a80800aed08005c80042531340012069450001e08125b900014480300302dc0084080083f007a34801a0801bd700152880100953fdf00001880060801c9901370480180812c2f000fe480380800139010d2480400802f0902cc4c80c60bafc000500807255000ca080160b247c0024080076d45702c8012080cde5000588805436efa0007a080011900e7c480180800a7f00227c80340807591003bc4806686da380026083fb4d0000dc80401168ec0366088133d000030846a0800ae700253480044dc9f4004208051890058b08056ac6ad400129226400048080085300bd10804609315c002a0801159013d10812c08000d345ff488030,
  0xa7f14043008360d700027c804e0800649007278803260eeb400de603d480108080004f295f588136080015d05c5d480425e28b8001a5a7bac0028070ecc00300871d40020219a940052082899d000180804208001cf00cfb4807a080b4c10043588034820fe0003005dfc0008c241be801360801e170025bc809804b544003a080006d08001151d6a79001402d5f00016028bfc00382b666c015adbba60031a080007f08000e90355f500de13691000340b53f8000c090efe3000030800e080819b000d4c80040a65240074080fa250010948040080095935fa54802608010a3309f088034080089b19413082ee080096b0720b480f04cac7c002a278e2000420801d7d0107348078080028d27da1c80c80801d71001694803c02c0ec000c082b17700076480460d6a40005608046270028248034081984003e431a100052080032900f90c800e,
  0x3362cc00780836193000784821a01a9a000080800cc700d5b0806604441c006408027c1002814802016403c00840d3abc004c08374e300030c806c0804a1d002514800221bec0009008007e10576e0805807da900038173780003c08000e308003290112190042157f4c002e1f07e8000c0808fb7000330800602ea94001419fcc400402799fc00f04fedec0696080042d3a0350834a0800b15031a9c803604ce700054304a48001033d758002608004fd02a7e4800a08000a308000ad08bc09003201abfc0006080011508007d30133e900160800295019884800e0804255031af0800408145f9000ee8800c2229f0001e080007f07af948044080174103cd94801608022870a51e0803c038658002608002332b90c480ba261968003c09578cd00001080b2b6d2c40048b7bcc40036080038f043830804a1720f400760807f610068108068069b00004e,
  0x8758170000c08006083f46100006c802c875d6400100800b1b044bbc80380806bbf00136c80be27a890002408067cd009ee88036081381f0021e480720802429003618800c885720005008132e9000a0080a80809a610003b080403c585000a8080181d003a20838602b1a4002491b85c000a08000530872b8806e08012290028cc811ec36c6000500802717002ec080a8080082902f87080168a402c000e080014b1721d880c409d6e001441eb7780138081a0cf0008e880c2085752700032c80040ab302b00000c805a32a7c80078080079d0162a880e0cc68c80024113cb0003638bdcc0016297258003608e8e4002a0847755000168802c130b40002808c25000560805c3900044c80d00fb8d4005c02272c00b8081ffa500008481861fe930010a080fee900481c83220e2db8000c030180004e080392500f6e4804408006fb018e0c800c,
  0x8263b90000788080035018004602316c0002090038004008005575a1c38805a08017d500552c80360a2618000e05d2e4017a085cabb000118801c08000a30543f081320804c0d00e73c82880800f0700bbec82429052b800180279c800b4022820005a082b5c100005c80422abd68003402bc800030080009d080010f038d61026608dc44001008008f50cbe448044080011908001cf0325950042c54e48003a01c3d40066b04d68008008004693e98b8802e080156b001764803e0807dbf0025d08048082c70b0006808060087b43d000040800c038888001c1c92900006087386d000174808608002a100f538802a080043f0085fc800c08076f1002a2c804608025cd000a2084b87cc13001b0080e6830004d0802e4c0524002c037cac0012080018d08004bd01fa1900a00803a51039648800c05c5e00038080050b03ef90804208f510b00004c80ae080850d00b7d08178080110523b6e08030,
  0x800a9700aab480524c981800aa080088301097c87ec100001308000bf3eca4d008a081762f000388801e080bea90040dc801e081a62f0011608004080024b03f1988006080079f0234e4802a0800ac14b421880a80800239265c08804808010f30016f8804a2d9df4000659d0f8001621db3c00025ae608001c08021b300c330804e086174d0001a480900801fff00b1248042080017f02ffd0803e7f528c001c080096b00f564802a0808e79000a98804235b3ec0024156a8c0056080fda9003d9081b609868c058808025ab00aa54805e083c5d10005e8806009ee0d70000188032030554003633d648004003d878003cc18750003c0284b8000c08022f703c300802405f2f8003c080010d080016f1a0041001e929eec003e08769800460c9b4c00a201b1080104080023b0403908036070b04001808001eb019bc4800a08016db0027008050080067900aa2080162575440006,
  0x96b0400c6102f18001408083dd00f680809008017bf000b60801c2321e8000e0801e2b0813f4803008001af01286c802e04ee70003232ac14002809d8fb100000c801e08092d700dc20804808008410258f080860801ce10027448030080ba5300014c815c0712dc023e021990000e10d0cc0078037c7c04209713ec0126080472f009ba88046080529d007254800c02a6fc006c106fd4001e0278a0002a0487ec006e12c9b0009a080a7b1004584808012112400281ac85c00080800295005e248046080046304a5b0802a030384008a619608002a216bf400060800d851162988024056880002c6ecfd8002208000c108000c7013c45006208005931e60e08004021948002610a38c007011e8840032080e6ef00351880240238c0003a0804c0f00e124801e032f700048080082900a500804a05cb6c00d8,
  0x8005fb75e4f0802022f570001e08013450071ec80b2081d93f001b308054080024b20e728800e0344fc00f0127fe40006080014b09dfa0801c01f4e800660838ce900005480362db670022a080035b6ba5ec856e05b74000aa05f414002a08030c700a8088004080049d0079b08020080591b00a550802817ef800018080001d080026b443eb1003c13a928001e31fb9c0050023d7c002e0817cad0010e080ae0802b6d0007d4802c08001bb057b9c8028081841500009c80064b55b00036083a90100011480240800281077e2c802408032d108c42480a439100400280808d0b00575480143d9afc0006082ebdd0006b880660208f4001074db4c0074080202701148c8036184328021c0369d001baa2876c03ea0801565002fe8803008087170035e8801408017770c9680810208291c700050c800a3e76d800020800aa92fb64c801ec45ce8002808006bb23656880d2,
  0x800035334cd08012080169f02eba48084403e7c00e808f22c0048081b6850000cc80680800c91218bfc80c04a64ec001209282df0000108040080215b0df3b0804e05a924000e0526b8018cd08a400174080210d02bc1885140802e97001230803c08004c102fc288008043328005e09b13c001206eb3800383a4458008808011a1001c08802408001b7460500800c080146b00cd98800c080017b3e2cb080303f6570003017d9f0000208082d500426480121b6f9800181a1398002e080944b00021c808a0387d8000e19721c00160f120000d2080320900287481d69dd6f001200cc4f000e4081f1110013d88064cb79600140081f55500032080e80800bcf0032708024104c2800380802e93001c2880400804aed000558807e08087a9002c94809c08000e308001e7010b6d023c0802a4f000ae4802408010bb00505480a60800f4f06e7d880e6081b16300073c802e,
  0x8000c14fa1388010080035900a7e8803e0800083073d8480fa08000a706e988801e0800779023a3c8224991f6400342f5c74005c0de2fc04a808003fd2241fc804e0202f8005a0800c73072f8480920800f7f001870802227660c000808003d13ec8e4801e08018c7014e6080768711ac001a080010710b64080580e3250001252704c000e0800a931a7ef080dc026448000e0814021000134804602943000065c88b4004e0800a39308778813408007090271a0801290e18c0040036414016428e55c00340800c61002904800208019b510758881c2021334030a66bbb00284080236b0bb4f8800408003d700ac20802008033070013608040080006b08000a3029821008008010a300b020808291f6ec003208004a9004a98802e305f04000e0800bb9238e40801c080125f004308802c0959300024083ca8d000578809a0833497000444801e0813b2f000948800e22ed940066,
  0x80025710316c80423806a8001c0804a5701bd20800e1d4e84001e0590c8000c045ad0049201db3400c61ebb40000c0812f35001cb8807e21758c001c0800f6b004f2c805c10fc84008e0379e00060082d3ef000ae0803c080062b003ca880485686c8008c08007c91363c081d4107a0800842613d00070081962d000090800c080016708c8f880422d78b4006c061614000c08002ef02d0b4804e08048e500c948802008427cd0004d8800a080283100b3c4801408005ab03898c80be08150a70000f0811608008db0076c4829463fb74032e080391d00ca20802a0800067080052f06cd5d0014896a8c002e0800a97357d988002028984001c0800c83005604819408004a903788c809c08061cd00fe9c80cc080c3650001e4806c0d85ec0060d7f3ec0022793ba8002a08057ef0178448008080dd6f00036480280800d3f4c46c4801e03325800305a4e480020,
  0x800a3907128c81162c9ba80036547334002422920400840800cc74ef8cc81de0809995000b10824008011a5053f108032abf7c400300d0d8c00060800139080017f0ab701001607281c000e0803ff1002c0880180523e8002a0a5e2400668458b8007e0802047068ddc802849fadc026491b054009e03aec8004808003e52dbd388040409f68002c044590003608013ff07db84801c6fea3c001482aa8c003c0800151080040701e06501a808007cd02db6480120c8dd8007a26f284004c08000530d10c48086080006709d8e080280827ad50002108014080078d9168688018080002931bb7880180800fa70072b880b2078c6c00c80f08d400120800e9b0184f0805a0801c8d001eec801608084470006908096080c9050007bc80e6027448005e0801b59000c8481a408743350000cc8128080023903c424800a0800de501ce3080260800a97007244800a0815787000cf0801a,
  0x80020900960080900da22001760800b9b04b0a4807802f4dc016c08d444002099f8e4002e0d1f100086080121f001724816c938e44003c082c9830001bc800c035d5400c60801307002d90800c0800c73229ea8800e0f5fa4013608e2f0002408030d100c468805c08071d100b470803a01a52c004a0800e170138888210080071301ea58805808047a500304880140a3750001e09cce8500001480160b18b8003008000ad02122880c008005cf878c88818e08002e79981bc816c0802333000b1c800808008cb05ed24803a08001f316521080020802e5b000944801c26dcfc006208032e9000bf080a2081289b00033480300802e97001cb480160804e850376e080120fb79c000c081c54f000b7c8014471904009a22f90802ee08032b700ca74801808003d1097764805c08014452019bc805e08011ef097cc8804208015650caa1c8054080f2b10007d4800e0800bb70184008022095e9b700000c80e4,
  0x3b6778001e14694c0024096c0c008a080007f080049302f431004808000fb9097208006080041b0052bc803008001fd0800665007855007408006f102ae8480101a2854012e080e8e100035080780800be100b6608016080ce47000e1c801e07cd280038080483101718881ec082704300043082280fb56000960801d95002bcc801801f0b4005e0801b410213d8800602dcfc0018057c0c00301818fc000c0ef70c001a0878aab000020801604b38400ae61ff6802c43269100152145a3c00821af65800120805f3500a0d48038028864000406cb1c0090080036d1ec3fc80561de000007e02d9f40028305c7c001e0536b800725ee7ec00148b74940054080115f0087ac802e08184fd001ae88386081f6ff0003348004081961b000174803c08003fb014db480380364fc0018021914001c6fdd4c00b608054a9006e68804c,
  0x13086c000e11189804665c7114010208006fd012b58805c083833b000140812a0800eed00165c807a08064c90017488058080521f035178802c0e2570002808021c1000ae0805008006d9014800809446327800080822481000b988142020814000c08001c90bd14480a808001a300d8cc8008023a3400185131cc000aa279f80044cc920000160800a31005034800c27b6dc009e025780018404eb8801580803e2304502881de080a05b001b548002080066505204882ec1933500042080c7d5001ee48114086dd3b0000248012080018d3f9a20802431c458003e0802ce90005b480120671f800360800eb7101c0c80fc8c40f400946b64cc002a12b9580030080049d005b088032081736f0013f48016080b819000a3880440800ad9954620805a0bc5623000004806a15e148002aca6c8c000e17241802ac0801e71003470801809356fb000020804c,
  0x80008b040a04803c08033d303a6d48014080041900836c806a0801ef70074d080560ade94003ad44a50000c080003508000b3044779002c08004a90038c0804e04186c00061c650800882aade8001e0805da9014b5c8056080145930322080520818fc10000cc809879585c00761a0b20004e0810b9500189c80180803df30013bc8006080074b03004880e00a293800d60804b3b00158480600ebaf402722e9988028008008230264a8828407d710004ea0e26c001602e098002486d8a0005008022b7019dc0804e1674c4000a08005cf312e10801a1fdbe40022082f1730001c88020080f689000118802a0801b23001bac80100ab8340056943d78004608002f5156f84801e1214d0006c080ace7002b08804405f4b0001c08136250004988038073598018002295800040800d3d1687e08066080023342e5d4807e08001c9045ee8803601acf40024,
  0x8003f108004ff003ec1009c028bb800903fa898002e242fac0032080038b07073880228b7f1c003078e42401d40801d230078b480180802f4b00c9248038080078d05693c801c5cd51c0038156e240210080358107390481ce080854b004688802209588c001e08341800d8080078b0031c880060a896c0044080032b1acb3c8046085bf390001f880c208002e78ba71c81cc0812a9900312c8200080919d01087c8036081d4d100008080280d851000140805bd5001fa88096083966d00045480c408018d90023f4807445dbd4002808014b708889c8072112878000808003c7054ab8800a0af02c004e080014b618bb88014080024b00a91080180800d0301a620800601e67c003c01bc4c008a080172703929881420801c731769348036298b1800900821c3100046880f207365400d0081362700276c800c08000530d94f480200800d0f00185c802a0802e250249f8824c58c1300376,
  0x800b930014c08064c147180074080363100265080040801b5900586880242b16400042080001d080003b159a15007808092c30022ec80fe08007272bcc7080ea5762fc00880803c8501ddcc804a9e2da80028b285e8000228945c0016030498008c1ea940001e22ee8c00820800757056d008066080107b0c285c8008032bac001c08002cf6aa8ec80e002b12c0028080018d00fc248030a146b4003208080150066688012080073780571480286fb27400300807597012f6c8104080984100040c85c80217ec019a08015290028e8800408016d3003f908024080564b000af8800208006f10d4b34800408018df0036e4800e087d000042080b58d000214800a406db80014084d509000040800408001af8826a88024080006d0321f080c8896320003a075c3c005a080685d005ad8818e08001b102be44802a08069e5008428803454d4a0000e07d174002202c7000020,
  0x845b390003fc801408036bb03ad5480340b86ec012e0633e8047808d3add000018804a0804ec1004814803c08011ab000db48148106b0c00b60800e9500554080060807f190009a4806a08001eb34c32080260801a0522936c808808001370216b4803608008410055f8801a05ea8c000408039290009fc802ad30398004e171ffc010a24ebe8003c0801ad5015ee0800408012b90051d8804e08006d9041fdc800e11eca000468d06cc00120804df9011550807a1c2ecc009c08001c1937de486d6081354d0003488030102dc8005a3300fc002c080015d039c1c8010081f4ed0000e4800c05463c000216d3f00042080016702f714801e080044f05867080280946e000061091940030097fd4004e8e3758000eb4406c001802665c0088060b040032034ac8001c08011390013e080320a3ce4010008004bd2c045480320800b4700254884ec,
  0x7394600012080142109637480e827870c0050168bb400407728e4002a08169e700151880080816f930013b88484049ce0005008029a1000b80801c08002ef3e57b8800c15e850008c080e2d90072688072084027d0000748072ab62300030080006b27aab0804808009251060a0802a0b58bc009c0801231070c24805e080aa47000978801e01bb0400600809007003c3c80da0213f800180823f630002d8800c0fdc60005808001af08002770798f1003208273f10000748066080341b005cc081e610ff04000a080170f1624208012b5a3dc037417aae401560ddb28003a100015d1d727c80242904540146080f5030003a08088080071f0654f080201f97f00034047a78008043a588003425b54000120800821001cbc802408077b30020dc80180807781009a148062166de0000a08019b1089cc4800808014b1004a5c80220e9f28019a1b6acc00d0,
  0x8003fb014e58832e080080530191480360804c790008a08084081763b00028880120fa20c003c100001dca3764801408011d7028cfc802a13ae00003608008bd00820c800c03bac4004608003732bfe30800208d666f00001c805201d328001228fb9c001e52f668004499692000d604e57c00301a33f400980803c1f00202c800606fce8003408011ef03d8308008d0142000460800295021174807a0800577004a2080340e9c88006ed451bc000608016bd23f7d080340800d8d001488806e1c8904004c0e448c001e2a733801d052ba8801a208003cb06a914834a0f284000460804d410038dc800c0869d63000174807262f208012e2ea1bc01ea081b1ff00034880801c4bb80048080103f00da4880180805cd700081880ae0ecfbc0016080000b2673c0804a08908b900005c8022080094fbeff0881040800d87819320804c0800a630048788014,
  0x80063d03bfec801e365ba0005a080363b0006f481061c7a6002223bc8a4006e01a7400078087c70000c08bdb350000288012080009d099ecc8010023304007808530270002ac800e0a1b79d000008800a919314000e0b0878002e0888267000084801e0801bc501a46080240801bbf0099a8806e0808077016e4480c60800dff377b10802a01bd34001208004b103fc88806c08018b3025c608054287f18010e0804061005554804c5465dc02780802f830079b480100830c7f00011480ce6f0b1802d6433ab40028022bb400de08000fb0250e080322238f4007e08008ad00f100809c080007108001c902798900460800c610081fc800e570c2000400800049053d608002080b46b005c3c80463a947000600807cf70013b0806208201fd0008a4800a0ce628008c0800955002c20802e064ac400ec08000892b870c8022080c047008f588056080038bc25de48018080a5a700b9748492,
  0x805cbd003084800810c63402d60800dd32950a882400801c3d03c48880040800aab017b2080180805147003a50800e0820c7100022480780894dc0190080154126c96480303a8504000e08024050169e8801203f4c4007608000710f4998801e08007570066e480a40813e97000d04801c271b6c000c08070330005348024072eac003c0340bc005c0803e4105ec9c808808064c90012b480420806c8f002118809c0804faf011b2080da0835a730000a480c465a5dc02ea0802c3500695081ea080094900254480840ca32c001a042d400036080f751000e14802a08005cb519e80801c582f4800d4084bcbf0000e0810204960400240862be1000214801e01dc780028080009508001514fb4c9000c044f70003e01e214007608007cf575148802a3d34c400420800655043a70809808114dd000dc080ca080ddcb000f0c800608007db006060801a0cc97c004601bba001980805d130006f083aa,
  0x815bb90021c480960c246800280d4c58002403dfe0001406b788001e0800f9501da4c801c080015100ce4c80024a11400034081f2050000d8800808125150029188064080642b025f80800c080022d080023b00e869005a46faac004e08077f900cbe880d40803e3300185080de08007c9141a3c8040275afc0024253e0c003203c4e800580800bcb4e1f0880300814d71003408806c080650b00a7a0806004b360008a08039b3046be4817a080009d08001cf034ff9003c0802665000960800e0807ca300a304805a0800e75001b50820808003370ee3808186084009f0001748216100004303c01880181594c800023d90240024058fac00360299600036038614005e4f5048009205980400282430e4016e3b4858000e0803481000f04804827c34c003c042dc4008208004fd30e940804a094bf4005a4929680030082b2b30001a8800c080035f014200802e,
  0x8000c1080030103b015000c117574000a0320a000441f7a38000608c12610000348046080067f7ba680802c08035a1000628806608bdf2b000014806c03544c00de09f53801a40dfe8000f001d9200084077d88007046510800540800185080046900c57100060360840024080979300099c801e08000170800025b1cd81003e01a354002e08086c50070c88074080052f035b408216080161303b194821c138c44016e9a8e80009408147190004f8803011bea8001408018a700091080480801efd003ec080580803e65004fb0802a06c90c002a08007511242a880300805bc90068b8806c0cf7b0000e080bdd1000784800408056e702c16c801824524400060809301001c5080420800f170088d4803cb275ec0018c05dfc0066044ef800980a76c9700000880dc03e8b0001a89e7cc00ac08008e90d4904802023efb405b232f3c0025808004b10c0df08036,
  0x805c870032b8823a62405406021dcc600012080003d0b95b48004080143b09302480060460c80026080c461007c6c807e0803d1f0003a080060837c4500033480300c7a3c000c0800e3502a10c80120813c0d0015288036080441700074c801c0801d4b0102fc801e080177704fe48807a0c3fc4006a41e6b0000e080344500050c804e0845d430003e88052072414007a080028d039200802808b09d1000030800608045130005dc804a071350000406e958002a49ed1400a42498540094082d14b00063c813e2406a801ec080102b000db0805c0801763000bf8802808002ef098088802608072ef0078a480124e608800de080223900244c81a408406db00010c81c0a472ac004a0801ebb025fa080f60801edd07c844801c0800cf177b0a48018080074f0044648026136b40003c08687b5000028807808000a3080059f02db690040080a987003498801a08ed8c0022080008b3e2aa080320806bdb001afc8018,
  0x7cd81400540821d97000bdc80800654d4000cab72ac00e2081421f002aa88030080ba17000228800c0800d69003840801e100010109798c801408003f5596e248054d4cb54007202fc5000ac08004c100a39880801def28004686a99c0006d3aca0007e08001190c068481c20800277185a60824202baec00420801f9d0118a880420808a850140148004089e0e7000054806e080063d00787080820807a9300af44802c080afcf00be04802208005d5003210806c0d4148004e059304002c08096d300802c80940ffb7c00d402a05c0100080097700192c81b008000c702e734817c11b44400362a6970000608006b90021348096221438000c08006df034720800a08001371d7b7c8050084439b00004c804c9f204c00f0084e9770002f4802a22b5a0004409e52ed000008802408022e10ee99080361ba3c4001e5c0998004007ac2800300801e07002b988018,
  0x80bd1900087c80aa085e12f000170800608053f300b644801608012b3001a8880080800097021f988064080eaf50014a0806e08000e306ee9c81bc07173402d0084866d0000d481e62c722000a80800df3019030824005ac10002e08004550068c4800c0802b6900eff480380a712c000ab50c380066081671100021c80020801525000c28800a0800a63065c7c80600800301007d4c800ea25618001c085b0510001e08044081f4770004788004080048100ed908042068f34001816170c000cbed4b400ea080011bb90c1080060801147028fd480420801b2f0286e080020902941000044806c0804f250227cc801c0583440066080003d080005325da01001e2b79c400c8080251305605485029d6d1000aa96a6b400280803bd70074dc800208018df0017088030087718004687fbac0006080025900909080a40a6358005805b7e800140659f002920e193c001eb845b0002a,
  0x502b800190080002fa0e5a08110080003d080015165914100fa0800761018eac8066080079d93a98080143a19380082050c7c00500808cf3001e7c8078080181d002e3480780b3c8401ec0837e410006748046080af6d00237080380802c2f002300802821c4b00084147228005a09cd5c007a0b2000006c0261c8001c0937b00002080014b08001f7029985003a081499900025880320fa5dc003c080153d000f648016088d700066080a09900726c8054080135d0f7d7c80020800a1f1e8db880a8080cd63005018829808001151510c883ea08100c30002ac81340805243000ea4804608007c941d990801e09bdfd900000c802405f96400c206df28004c080539f0024f08140080003b08000470536f1001020c610003601b7a4003c0a185c003804a144003c2a867400040802add003abc80060800b11002430802608068ff00d03c801208003cb3a3d608078b5dc90000a0508d400cc,
  0x80438b00c324823c8c9ee401bc10109c008e08034450046c8802c0803001000830809a0803c35009c24800608007db01839080920801b3100a67c8034416814006e0801fbb004918803a3bcf04007206e2b0001a05b2ac001e080006b03c28080fa080103d0013ec8032087988000408083a7001020807208000c7194cc4801e080033b8f6400806808003b3209c90801c218ec8006e04f63c01720d82e800fe0819f5b000ee4800408002dd54ee2c833e0805179010fd8823e4285d400fc080877f0001d4802408001010bfa5480d208003b9024b58800e080008301e4dc8006080283f0e0bf0802a0802be7001f3c8030099a07100001480120236f8000c08023950008c080a83430d0001e0800e9500167c80343f951c00540800167193b54801e11efc8004a8832d4000a0b18400048080008908002a10a27b1009823a80000420817340034080e81900012c802646dd3801a4,
  0x800241080062f00b671003c0800ef93a8ee88024805830000e0800edb01669480100801079082344803c39db0c004e08000fb17d300801a080043f00c77c801604812000180804cfd00bbb0805a0800a9306771c802408006fb312fcc800e080025708004b100ce49001024a248001201cf14015e089635b0000f8807c080012508ac608030080aba7008700808c080637d00c2388046081d1070003fc82f6080020b124db08412bbbffc006e32c5300018092ea290000408004ad6d180158045868001208055fd0026d4801801b95c002420650c001c103a94001409b45c002e0a4250005ac0111c006202b7a8004c08000d308c3a081aa148a040008081215d002264801e080091d048680800a0a9764002608003010074e0806608011a5002ce48088080204d000f24800601aa7800680802d4d0301e8800c969a10000a08f4f6700003c800e5b1060003612c3140130,
  0x4b6bec005e019d28011c25921002e2080f70f0030d4801e07ee500018080a7c9000e00804c26725800cc67b3f0001801a0a0008c08016bd0340d8800a49527c000c04b0b40014080552b0071fc803408010c108895c803c06d6ec0012234c90001896f90000b00801a690040608022aca2a4000608134bf0000f080120e7864003c0c13bc0018081e7af000fe4802a0800b6f23eef08024080433700034880bc0765d0000c0431480328080768b009108802c5114b000120948dc5000014801c08085cd001434806608000fb08001f7041a790002084ffed00009485a06f264400240291c400e2080038f50be4880300800ce3157848800808005ab034328800a1a3de4001802aaa400080a3e74006004f7fc0084080307908b04c802a7099d800580802987065838812c080002f08000ef143bb10020479ab000ee0808d91008e448012,
  0x800971010fa483d8080035f0099e480380800049080098f03974d005e080033500f3a88006080002511cb8c801e080089f0ac080800e78ffd4000a0ffb1000060c3e4c004e0806409000498802001f1f8001e0ad0840018089f2c300005c803608013bb0145108018080bd950018e08006089149500002c80180801ebb0013fc8006082026700024880a27d977c008e08017e10ed858816a2fe594006001e8fc00e402e114004c106bb40272178ae001bc0a6e880094080629500f240812c0293580012082d2bd0005dc80a808063ef005bec80029f8cb0000a069ec4000248cde8003c0800233192160801c0800d85051c488014bb378000043f3558006e0800133080037303a93d004cd7ae4c00201097a400120801d75001ea0803a14999400deb0991000260bf92c0022042d2000a808003a908003b300591102660802db300262c82bc2607cc0014,
  0x800125013bfc80060806e8100412880200801fff0224a880100e11f80006073b3c00420800035080025f0e7f1900120278ac00b42599ec004808002dd00d7dc802663caf0004c080ebfd006dc8813a036e5400720800bc304db6083000799a001fc0800b11038958802a38ab1c00360800059080013d9498d900060a008c006c0a9f4a900000c80420ced0000600809ac7002940800e093f4c003c08064f7000364800a42a1b8001820a258005408124790009c0806662304c0018170f1c000601e6a8003808006ad00b158801e0b33440180080060d005cec807e0801b91059a108018080d709000c20801c1b7bd800b008335e30002c88010170658004e02c82c00c00802ddf05bbcc802c080037100fca4802808001c108007ed00b4fd00240818bdd0002ac80740f1f540004080156700204c80080815f6b000164801603d530006008030df001590817a04320c03cc,
  0x8000e508002d70231cd003212647000120361ac003608002f90054e0800c23ca38000408098dd000180802483c118002402643000080812a87000160805212000c0002091ec8004608101870005ac801a0add88000a05acb400660800ae50304f8800e0c0eaf1000004802e10000070800071c1c321006e080410b000e9c802858c884009e0803e65031c7880480801c81042338810808036530243088256095386b00000c827e42a9f0000a6fcffc00180824ddf00018c804a0804c73014858800c08100b7000c80819e0c2914001c34d6640006080055d0f7500801e0801c8d009744804808013df0bf16c807201ec90007e0801279003f0c803e0819f15000718801008001df7face8802a06d704005a0807e7d004fb0802c1d484800ee08003d708004fd0075b50264080047fba4584810a08009891374a0801e0ad3cc017a08599000be08007c901b4ec8164080201d141164808a08bd9b30000688052,
  0xb4a200036080013311250c8002080017501f090802202fc94002604eee000ba1539ec000c080fc41003584803a09b1600024039df8001401f0d0003c21782800221bd65c001a0dfe40008201d5bc0008080204d00358c807e089810006a0809f53000a5c80360800d8b005c1080020801de1082fdc80940800107cd3134803c518424000c0800af1028bcc800c0800827006fe4800608115ff0027f0805c44e6e8006408001150357f080125e4c4c003e536e70009ad3de7405d0097a75700000c802608005e737415080460213cc0014222af4000c0865dc004604f4b8000cc26ca00056080070905b0f4806608002f5016ad880c0096998014e4d6db40014080e1e5000a0c804c0805d05000a74802408082f100d854808c02293400165010000092296624006608023f30045b080820800119b7cec4803c,
  0x8013d5008f5c80460800527017c2880300800ad90059b88014100006508fea080cc0821de7000388807e1affb4022808002a100611c817459faa4001e087c1530000888064080052f0146d0805008005c9005650807e080119b36a634801608001990b8b78806c0800b93002610802a08000f1010eb4816a5ea55800100802185000dc8800e678034004c5d081c001a080074f00d780813c0800e2701f8d880663335ac00800803b030262b4814e27bee0002608005fb03164c84203fa1a400d8044d8c003aba5730001208006ad09809480cc1e4dc400420839b8d0000f080320800e9b0a20bc8018027e540094069b34004e135498000c080031308004930048c100020cfb8c005a0a8b3af0000088028083a279000048801a0801ae3002e7c808a0f96b0002216cd3400080a02f7f000014809a08013bb043338817a08001eb011c34803c35ced4047008047050011ec800c10e35c02f2,
  0x804b43002dcc80020805761004378802e16e48c007a06783800240bf2f002fa080067900481c828c03024c00140807d330049dc805208014751e01c88014a9a930000a08004430095dc80060b3790003008768d30000308006068ab4002410eec4000ec7228004f6085fedf00011480d20800175009bd080080800b65004360800a1154dc0014083064f000074800c05543c001e0806cf50007108028118e0000180813d33002250801808275b1000720800804ac90008a080046901166c800c0452cc00780785b4004e080022d133df880ac080eb07000780800e394d540108093dac016c082d2e7000054840208006650a9de8805c080185500e7408036080187707747480240959475000014800a08000072eb828801e3e439c00c2080002b0800137286d49006006c3b801540800aa9093030806c080202901b978804a10d6ec00460835a8b0004088128a8b9d8002a,
  0x800a7b223be4804214ffa00008085dc590000d08060167050001c0800dbd00e9b8819808345b900007880c022def802f408001df8310c0811008000894db2a0805a08040870019dc80660800d130554e0807e0804c5500a87c801601eca800fcae61800012285474000c01ca04001ab2f27000f408096d1000b88812202679400160802fb300085880140e7fd0001e080009d2cc0b480362234d8004628af1c012ed0750000360a02ac001c0800bc321fc6c805001dddc003a08004451fd53880660804a1d045ec480e60801fd312293083a208016b51a9f7481840801d4100396c800e07d858000a01b9240074229444005e050a9000120800c9503de9c802a080002908002b349b28940060800a6105139c8078020ea400485098a40206080003542fb8080fc0806073000538801008012df00ea788006080015b00a9bc807408000671432b480120531d00022,
  0x8ddcd70000508018080385f0004a08030271c00005805cdf0000808023c9000f408066025b34000408000b5080018d02ce75005008096a9003f8c80180bb5ec00180b42d4035a0844aa30003e8823805c598015e0a970c01bc617f0c00a808001a3059dbc80760378d8000e083c2a700055480240716a40018080d7cb00106480341102a40018080266f03b4b4809c23e794003008622670000248006595cc80048c84498007208001eb08004810083dd00240801ea108ed64806c080136d00d7f48014030b54016c2d0264034a77bc600102082364d00031c8046d39170008c09c6e800a20803095001fc48010080011503ddc4804e189a080014043510019c0806863000f78803e082016d000f1c80dc18f6e4000c0809f890007a4805601f72000f0032f0000160803aeb002f7c804e0206e800320f11bc00721731500046,
  0x8008f58a489080440800445085f1882f8081a0f30002e882640800d2d006cf08014080097709aa1880120800989009f7c80340805c1d0028748018033c240020080101f0058fc803008056ad00653c80244f918c00a608001f7080031d00caf900180802cff058b788038084211b00011880ea7fd72c007e0bb5580046081c1b7001464800e04780000b2080321d001254808a082a94d000ac881d40800e350074a0800208007db08582c8066034510001208130e100067c801c1e3c8400680d62bc002408005a700be7c804608046e50268b0811c107c180076024fcc0008247e5c01d8085579b00003c80b40802051030534825a080032b01de90801601c89c000e08017e11887288024092080000402dc18003e08014590025e48052080462700295881fe02b82401a40803335002c64814c08000a3080024b0227e500100658ec004e01bcc0000c08044ab000708804e03900c0038080ba250004848006,
  0x800dff0814b88136032e2c000806cacc0012082457b00057880a00800e090966188008371d28001e027194002a080406702ec4880282e0068000c081d5870000c080061e2c0400240223d400120265c8004e0801345000bf48072080d2470003d8809e080073700529c80d2d311280034080127d0f9900801e08896d100005480928cb220008a0804205001fac802a0cf968001604ef24002a01f728012c065a60031208005c908837482a808007134e9fbc80a0915744002616ae60005405a4b800660ebacc00301a6bcc00d802dacc0006139510001e0809aff006c8c80fa0808609007860800642dd1c000c677a84001e091ec0001e08032630019d480da4af8d0002a080d8ad00299c810e0801741048aa0805208020690801cc80121d9aa801fa7f8b44001608001cf018d0880540b217000f0,
  0x8bf849000024802a493158006e022a240012080204d005a588006081e64d0010fc800607e4f000040d6bd8003808002bd02f648801e8437e40030137a44010e080002557cd00800c081b14900110880720802a5f001474826a03749001e008028510048b080120801f0d00aa3c80400d694400ec08046a900c65c83900c47ec01140800b290042d4805e18c030004e08213e30000b48048096b2b30000248020080116300d7e4802e0801271002418801208033a30017dc80180b838c007403d6ac007008085a30152ac80d2081447f000ca8802a080147500384c801a08008db0afc608004084dad100004880242bca10001a0807225001214801c08069650003cc801a100004f39401080340800295237a0880362ae3ac0044025f04006608007cf0052188154084e47300006080060800061080013305768500540514d4003216b0b8002e080001d0921e4802c0691b404d24d75d00344,
  0x80269f0462c0802c02efd8007608000ad08002bd02f6ad002002decc001e0800449873a0080300807d4d000e608072080564d00126480403ba4a400540801d210cd23c85a20801afb088b1081840800d55018e2881a6081e2f5000eb4803046e2e400a292cf680004a814d0001a02e1840054082f4bf00032c8028100015b00ddc4803e0b9e8800be103254001408024dd11662480280936df500003c8002080008308001fd252cd1001c2401f8002a0804bdf0031bc802a080038b0060f0801804b4e0000236748c000c124c6c00109e610c002a0548d0003608003b30080f4805001ff94006c0815e3b001c9484c0083408d000264801e08001c93f9f90849e080004f065964800208004932510f080280801b0500a26080e60801f99002c44801c54b7e4002a080124100f79880080800c5f0113c88004085fba5000090800e23715400520854d00014095b633000028801808006c5237838805e,
  0x32ee14003a1518f00084083fa8b000048823a0a8e7c02ba0800065080017b688e4100220445bc0038625ffc00160800871049fe0806c08001010d9f0880200a59b80058d15a88006e18167c001825c09400220801bd70f47888018100009d86932880560808b5d0001e4801806d9dc0010d15854011a11677800020cd34c000c35c7a4009608037f30305608100162ba00152081402f002c5480a215b918000c7a776000160764dc00505fbb8c004c080069d005424800cbc571c009c01a3f4005c8b6ce401d80bff6400060802905033558800c0800ec313d76080fe0801ecb000f4481842cebb401dc2f9b24035e0800713070c388054100002b080005907f5c10044080142107ad688048080a32b001778800a43bb7c000834820c000a080024b0550b080600804f7b008a3080503ceb90000c020288001c,
  0x800517495280800c3e9e2800161edd64004e01b120006c08fa18009607107c0038080041b0036a4800408347170000cc80481d6d0c0072080037100a17081620305f4023a08044f9016998803808002698fd7b8806c5fe1b000486defe000060801fd3013c04800c0640c400160906cfd00003080380800551009e20803c080038f09819881b60802e0d00429480b812af7400060d4e80003824637000d007a9d0004e0eb10401520800c776386f0800619106c000495bb9c00ba08001b17f7688801a0bc714034015891c0050123d6c002a0800c5b0b380080180802c8103df70802408047390039e880067d8b740054080130d0a4a1c80040804c4b016a0480060a5cc0001e0853fe7000054802c5ddc64004241a6280040082262500085880380813ae30000f880460800d0f0017dc82a80a4a14012c15ee940030,
  0xb3fd0022a11a0ec029e08009490559e081f80f85b0006e10595c0048080817f01171c8060080bc33000974801208016d90033a0804c0857e9b0000488036081b6e90016ec8042c1cd28005604e6c4001c08003050153548126080049300e8c8811408035bf03c900802c01e41800ba027cd40018acdb0c002a22d050008807fda001b608006a105241c806608000350605b8801e08047fb01c76480a20834af5000498800c080637d0030f0800808000d3019ac08060080178d1453008042084a92900013480ae06e4a00222080cb5300124c81fc08017b900123c8182041de00022080166f02ed6480200897a40018241d74000408008590518f480b418a26c0056035050000c5899b8001e08076210019b4800c02203c00060801d7500a238800a080028d080035900732d002a01df10003e25963c0238080010108002c500f7bd002007c4a4003008007f72aefcc8012,
  0x8053470016c482a4639d8c0038080011508001bb00eec5000a083e46b000060804224d9d4003c0800133080032b0203dd0008083935b00004c80345072c4002a11e5480026080d433000424809008012fd04567c816e08008230207b0807008a681100003081fa082206900073c80880800e87001014801808108950006b48014081984f00019c807071442c00aa080b599002120804004c260000808025e1001c308094037938004808009c733d0f88024080469d000330803e878f84000a0800047080064d07cec1004a0800a93010de483d0080009708005ad0201fd00440800d4f0ca394807008008bf4d5cec801802949c005a0a05c0001a081307f0004c480e808002c502459480bc74253400220800043366c00827208222550007e480f408130b700051c80261442c8006cb05f9000300804771001f3080160817ee100111c802c0807a7d00083c806a0802441032988800808003d10230388022218afc000c6dafac0008355aec0016,
  0x8002592cbf2c803c03153c00680801f67001f4c801e080042d00a7c0800606281c001008000b508003370c6ad50008856fac000c63aa9c004e080332b0024d0807c0900a800c6bf322c000e0804cf300595080300800fa70119f080a008a5e71000030800c03f2b8017c08004d50191808136080169f001aac82c0075a5401308f8704006203bfb00012091afd70000448046080007f01d1c080d854a53000443321c80030238408005208004ff0ba95480020803f5f02a98080180809e6f000dd0800a37c1dc00480801169002274800e080b381000d90802231137c002a0800a930055c880200801855000c38811444bc7002980274e00006082fd35000174801a088f8eb000020801c798a08001210efb4003208078fb00046080a80818679001d5080420a2d0c00541873ac000622fdd8005e082ef7f00009c80b00e8c7c005e134a00022a,
  0xd49804007c0863a6d000204802a02e188001245408c000c01fa4c009c08276f70000b4800c0800dff0165fc8042bf65380096080229f011e8c80209939640022044b0800120803ae106297c80387fd9fc000a0800115012bd080ea08015c10017c480020809fa3001bc8800a080cde5003b94801815d404001408084770019948052028a2800c60b7c6c00d46166c400346870fc001407efc4003c0a5554001c08000613e153487fa024460000636eef4001e0a1938004c08005511d9a0081204af640004e080f34006c46a454002c0b365c001608103f9003fd880060808867002bd4802a066b8800020bf8040018080a22f000484800c0800e7100c454800c082c34700020c80ac080275301434c801208327d700028880309a8be80012371dfc000e082b3cd000068803c098e779000010800a080986b000954800c,
  0x387100024067b88000c02eed000780256a0000a080fe95000c24800601f9800042081e149001044801a080dcf900750880183e7ec80018085666300005880fa0eee2406306e493c00122472f0000240bbec004e1e055000160800115049a4c80060801f4901df5880b0080069d00344880d201ca9c00460800137076e7880a80800fe94dd9a8806ed5e654001e08012790062e080580cae90003e02b2a400240800a3d002adc80160800277245b80800c080178d02845880240ac560001e08004e10159e480320805bf3006580800c0801cb502528880540808ca70007c0803c0e702800d60800e7503c714803e08203b30000a08090080029504a800821c08020ab0b690884ec06ecb001442acd88007c080040702055080120801ddb0af71c8020652e040034251a3c003805c40400580b65d4000c080445901d1b48036059400000e,
  0x8005f35ee750800e0714f4007e51812800120800137120fbc80700868c8d00003c80ea80a600004a08351430000f48018068864003c080d87300037c803c080032b08bf6480100200f4008407da3c00b4081eedb000384800e027760011426f27800721f7cd40114080630500026c8018040994000a0801e0b013de8801a08014d5026ee4806408006d90d1f4c802a08006a100a248806208018b301c1ec803c080361100067c802808001677aa8dc80180800fbb0faa0480060800977016170804e0801e4d000ccc8002505eb000460805d3d000d5c80a2080141b000ea083180808bf70025b082400cd230002608da1c00cc082ccd700014c80be0800dd503795080c013aeb0026a3ae204002602c470001e081286b00238c8012080be270067d0801e04141c00060807a6500c33880060801d0905e394802a16a9f8006c06d3d000663ee5ec001005937c001a,
  0x8043370027f880421500f402340802fdd00bf8c800408003c7010b9c801808058df006ec480421675500002084a18500015483480800233007ef480960800a751c3db081fe18bfb4000a0805a170010e0800e0801c73005414801c0ac339300000c803276b11800340807af901974080121fba5c0020879d7c004cb3130c0066064218004808006fb189be88212bffe1c021608033fd000c88802240695c0006080042d2641f880380b4ded5000008804c08001330452408012080028d08002d700a165001a878498004e02ffcc00460411c002901ae520015a13c494001ab979b8000a1a41a400a808036370378e480383949fc00601f66ac006408002f5007b0c8002080275500392880660801cf90c947c8030080127d0024d4804e08005b312f7f0805808c8ff3000060816406564800280800dbd3aa658816808006d306b0e880e40235b0018c0806ef30006a88354,
  0x811ccb00097880120800b890466ec80027b3e90009a22b084008609a670006a0801e3d0cd2b4801a559bf8006408067cd0171c0805a0e3f0400ba0317b80080062ba8002261356c008017eae40058cf53f4010a152e100064029bc8001aa25fbc00460808680008cfda18000408035ef000930804222d214005402a50400320915207000020801e080078b028e34808801c404026608001cd0a793881de0394a4011c0801c3300ab1c8184080005309d9ec80ba0801f91007db8804a08030bf00121c801e0800407034fe8800c081d9c300025080940800ae707fb18801e0b927400440800611089864801c05db1c000e080042d0780b0801c4acce8003008032e90030d88050080264b001a98800c0802ba300dca0801c370998005a56a12c00180832a400380806811006274800c0801f4906953c80160817905000210805c,
  0x8000c101c980803008066cd000ea08038080eec100121080600802ce1020f308052be2ccc0002401a68001e080a8c70013f4806a08009430135d880680800d69001708803608005cf00adcc8006080065305b9d080360809e530032e4800a0b6af000ce1f6984005e08038530035b8808c080020902f200805408bf48017209ea240024b4fabc080408002dd01539c8002080066500476080340a6458002408151270002d08036046404002c580b5c00240d44340010080011b00fce480080c4f1c0010098eeeb00000c8056054d58004801aa28005808444c70002588032080033700701c80221f0f800026080015d04297c8012450b50006c080153702648880608532f800361557ec01720800355af9cf8800201fedc0018080061f0f7fb4803c0bde2c005413ac74019e08f9d19000038804808024bb003668856e294b1c000e0af5d0004c,
  0x81261900085880c68a3504000c080be25000cfc800604b7c8000c08002870a9650804808005e70dbea08012728724005a080031d0162d8805c274730007008564c1000030800e080b1f1001ba4804c0800551004eb4801a080501d0033b8801286a25c000a03eb5000060808cb100141c801e08004931c4a4880ce04962402dc080013d0164fc80342542440036080d0e7008be0800c1b1818009008001b73a43e880ae08009fd0fb064819e0c2a90000c080377f012888800e08012b5000be48028020cdc000e119c90000a08000590289448026080bd710005f08078080050904ef20804e0998d400b408911030000ac808e08006d3268a4080680800cf1001390802e0800527003cb4864e0805beb0186a880080882a77000068800c08f289d000010806c0800d21045188805850c418000222b64400120800083488960801e161f84003417d18c009c9db63c009808007b53ab164800a,
  0x8001f73198c080323c121c00d67fb4b0003215160400100800493003a448024080092f2e8c84803c081ad400260801085000ee08052084b640332a64a5802680f9a0801d00803d330005f880a80800ec300372880b43403f0000c0800b2d04e7a88010080129700ef288054077c10001e08004eba47a5c800808000c5021cdc808a0824e81000fd0801e089bcc0096b2502800040800047080041b034d4100120801a8907f5e4800c0348cc007404704400880800a39002f6480a4028c0c008e08063ef0044e8800c082581700033080020800e57001d6c803c0bc2845000004804008019b1009a14800c675ffc010208004cd006768821208aae2700001c823a089ba002640801da7004d08800418d3b000720808a77000954800c080022d2024ac800e08066b90007e8802481a8d0004e36fe4400822f10f0001e1349c400722fac300006080b4650004bc8036,
  0x802b4b063b808004072b58003c080010d080011903bd01002cb76d4801fe94afa4014a08018d1004a48810245043400160801ba700085880123e100c004a08001f70ed010802e08007096ef58c8012080a4ff002b5080024ba4ec003c0803263000ba480400808e690002f4809c0801ae3003444801e0808119004740800e03313c0022183a20000608002331cc3148038082d0c000c0802ce9014fe4801c080004308005090b598d002a080817f002f408198043cb0055a080092538e834808e080163900cfc08020096880000a01a4e4003c08020b1000abc806c094344007470f93c0124080011b080016106237d00020529880106080027707b8dc8054197124002c0800bcb009c348010098ab4000e0804c5501d12080280802a65080790800801f7c0001e08006f75298ec803403650400029439d800063ac76c00f004d2c400360800a2100274080180801de10024508028,
  0x80040f14b2d0800408024fb023b988098080055105ad48803a0800407064a1c800208002a10145a080f0080204d010180802a09cb2c004c8502fc0066080051108005e700313901261c0bb4004407d5fc001608f7c7b000018801257fb4c007a08000f115e0908012d9cd540042afc6a801ea70b7440032079370003408032ed009858809608001e70dd43c80200802c4102be3481d20803821005b388216081bff70000cc801a22c678009c50a0400040080006b080079d02a9c10084080010d0997c8808c01d1a0001801ab10004c1b910800300a477801260804fb7003bdc81d408015cd002bd4802a0800e5903e9d0809e0846f2500017c801808051b901557480100913d4000805c354005a080abc500056081b06a2200001c02a858004a085ea9f00007c829e083c5801a609f85c0022080e035000468800e0838f3f00046c802a106228000608154fd00058c8036,
  0x19c4801e6030f7c00063153e000106e2f80003e06635c009c0804e0501a924809a1497a80066069324003206fc28003608f834005e08031a90687c0803e080028708002950065bd002e080015d0160f8802cb717500022065ebc00ba269298006019b108005402db700008081eeef00152084ce08836090000d48118d7784c014002aa8400128d77500058041940007a08001a308004c10174950016080014b10ede0802a02a444009050ff4c000601bde00006d2729c002a38f640000c08002dd21ca08807208010a500869480248faa14004251b7d8003c08000350b5680811c08000b301edb880180f8d58007e0d315c0270080e83d000854846e5e5d6000c4059b080002071b4c004608003b302aaf88018043a88004e03252c004808b6a4006002637c000e,
  0x3db948004e0a60ea500000c804407ebbc0270da2dcc0154081649300303c808a0801b250a60388120088e78000c081ee93000420804229d504001408040df000c7c808808018eb00171c800e04bae800d20807fb500e92c80040cb88c0066080222b127b308014080096b7399188004080062f005a6080380800fad130bb08036578a34005208004250259e081ac081c45f000358814408f6ec5000040806603512c001c080010700ecac81d6141ad00246081bd0d00041c816c82a9dc00b0080885100bd0480240a7a1c0004080010101e6e4801808e7c8f00002480420cc43800180800cbb0c1de88048080078b094458801e04c89c0062080170f27734880fa080002f059a3c8036d860780030385068021c02f0d000320cbdf4000c185f2c00060800d3f26d14880c008086a70003e88012026f74006614b798015c349820001008002771d97c08224,
  0x80efe100032080041556b800385dafe80004080036d004320802604bff4000c08026d509f25c800a080017b152f8880b00800f7f007918821c0800b2d0ee25080480210800048080108743e5b080647d365800ae08078d3000504805c0806b27015a7c801808031610009bc807c08007d3010c2c80fcd0c10403200801c4b03e60c80360801583042878807647eb0c001e0800d1f0026a0804ea7e6bc001408276170000648142091fd5b000048822e080015b2b8d74805008c1a400541bd06c000a0801529000de0809008001b7011100803803b9500018074aa000487197b0000408013ff01603880320800a85004e94808808da31b00003c80780800a393af0d4802a08000d303fe7080022bbacc001808000c502dcdc802a05f578010208109f700022c80360b5df800341fd49000540d2e58000608024a1055194800604c1d0023008000e30800679013511014a0800af33feddc8022,
  0x1f3d40026080038f39c7188070209bc800389bdb9801da080116f221fcc806a01dca0001e11a35400c008021730016448180080cb59001bb480ec02420c005a080026501e668834206121c001e0800c410036f880180b3d18100000880541af74000100800167ccc7e080481785900032080095900431c80405f4a8c00320c612800b41ccae0001c0887dbd000138809c080006109dfb0802a2f56d40072081918007e08041b7017afc800e0801f4b010ca080761d5404001208000a308002e708dbd1015208040a300068c802801c0140020ae0844003a08136430006d880604e7098001a081bc1300049c80900ba02ef000004841846d48400060800b8900b358806808021fb01ce98803a080062f00882c82580501cc01a60801c8100a28880b20827e99000294802c0818a310017e48046352a10000e5c41640004080015d037a7c80021ac3c80024,
  0x803a3101f504805e080247d000cf082ae0820db5001414818a0ebc2001523cfbd401b002681c011825a7540132081cf0100052880087ce02800280806e9500067880360806bef00060c803c0801f01007a4c803208021f10994a0800a0849bad0000e480244b9264000c080bd410003fc8002030dd8002408f6e000660325dc0036206dc8001808003c7009fb8804008001b1012678800208022030127c4801c0bb73400f2b3b77800040802beb0009308216080044f0f5fac84c2080122905d660804e0f49bc00500802f57007ba4803408048e500ddf4804409308c001e083a5310006e8800c08077d50064a0809608001a300efec80123303d000040dc1880002080f971000194801c0824701000084809e063b50001204b45400480a2454001208036af008288819c95718000325d78ac006c186b440024160f3c0018cb02940004,
  0x8cfddb0000248056339a18008208009ef6934a4800e01fe0800840816529000410803c080006b022858802808011454106b8803205125c008208020b105d0c08020080028d027d0084900803941004ce08012062cac007a0800db701740880400838d0500049880380800fef4ac7e880480805a130064b8802a0280fc0094080097103f1bc802408001d3080024b009835002a0800065080020b02cf110018072300001204298400da080030500f5c88310096f63100001880322bd594002e0cded8002a080064d57a59c8038081f51f0009dc80d654199800960800c2f0134dc8452be5088000402ca0000140d6a18003c0396a0003c73da58000c08009851501708022184164000c1ae35c009e08002bd0645e8800408006f7002af080301ab530002008017d5004190801608229a30000fc8030080612d000f2480a80800347080068500594d00a4080063d046cac80e2080045517aa9880500807d8f017b88801e,
  0x800cb5004ce4802e0816843000600800821dc900052bb509c0006080079f079a40800e080079d05f98c806a20cd30003c3a900800680802a800400494b800020800167016e2c80ee0800269138888833808003f500ba2880e2093690f00002481f408004cd2863dc80f008077e10002848144047e0c007e1f9948000408007c9007fe0803c08003f100649880081318e800400800cf105a0a880143a2e9000180f43c00066082218f000514805e080008b080020b0bae8900ba1eae24001e080006599fd68803008001193f9df88078035dd800201d12a800541465d0010008000490fc3f0800ece5f4c02980808963000e94803c080151f2707d482ae080019104d0b08078080091d0a4b4082926d665c0264080007f8156c4800605494800360803703006924804e08000c722f440801408002770c4cd8801e374c8c000627fd9000164f446c00260805e1b0003f8800a,
  0x35ef4001e0800107025ae0800c0800713185c1880300a03251000008801e080348b00442c803408113db0043bc805408006fd29e86c8062064dd800b208050a101287c82960f5098002422d2000018722650002a0800265008b1c804603be50004a32290c00181eead400520803d190005b8801481eea00004080015192cd78805408007c302163080c00801c8b00db9080243a66c8001402bac0001e08142750001f48054043ffc00760800b3f193bf08042869ff40218080089f012bd482b60800359009f90825e08004cf009dec80aa0800a9f88d2c0802808186d10014708054084da370001c8804808008410084a8805c083f85d0000808058080116300dc5080121d9bbc0054080ff400240818761001e84802a080050b68cec880300803a6d003a38800652d4cc00080807b7700151480a26746c8001e12557c001c0800251245dcc801ab83000003c0207680096,
  0x8519ef00003880220312e400500c6762d000004802a037390001c080ad4500031880600427c800420800cfb0028a4808003196400164af1d800187eb2f8007a08a4ef10000648078445b4c000c38062c001608071ef0015f080140800b93159658801c081390d0002108008080079d05d98083fc0247480082080033b045d44802c1b1514001e08009f51a0110804053559000600a93500014553ca800040805747031980800c44c208000805bef800d601a12401be0864117000070809640db2402280806b050014b4802a8a8260004e40252c003408003f509e54480600940437000024802ad2016802ac07287001a008002c5377d50804601ce6c002a080037300fb108024031908006e080033b03d8ac8036019e40003402d40800320801ac900128c812a0800869001e60818c08002f5055c3883800808a770006c88036,
  0x80064903ee40805255bef40006854d90005608000954d323c802e0520080020080061109da68801c080092b007cb080720ca1dc00080a8974001008034130382748104069a54000a9c6a20006008250e70002a083560800eb9000f3482141adf2401d0037a0c022c08001c92a18cc80d40800871001cc480460800061034fe08020174820004639a6ec00324bc370000608035d501ca84803a080050b002cd0800e130d74000a0806a370096c0800208001eb11745480760801b55000b1080080800c6d4c1bc0801608000e30a5bdc802a5ddec000320806e7500c0f4801c13fe5400080800427009434803608004eb2f44e880be039ce40014085624900004480ae080c8db000298807e080049300707c826808091f300605480a40850f53000214810e0800cbb0053f8828e10006c032e08018550def00803208202930002fc80940937740014074f2c000a237eb80008,
  0xe6010004a3e528c004670935000300801a2f00b6d0802c1ae3d8008a5f491400240802875002b54802e024840002608002dd00971c810e08075250017f8804c0800161449dc0800205cfe4002a1413b8001c038c700044080067f024e38802408064210018a0805802289000020839f61000124804233db280052080058f0048248038080051b08e94c806a0817161001440800e51b9b4009608004451c1b58800a03bfac01500802c39000bdc80320800e1d1098e08024033ec8005204c5fc0002ce30f00006180000b15b38c801808095e900b1f48216080069d0052888564081313b00374081740809053007a0880d008006cd0132d8800c0800565009060802a08003c70df44c8012080d6a5000708801e09e3040012080139300a8d880180800a3d04630880200301b80012022c9c00580800209014514800c084da97000204801e0802a1d00a4d0803e25ce1c00ba,
  0x86a7bd0000c8804804398800120805e2101241c803c03839c00a008001af080040901755d000c0808a850001ec8008080558500feec801e8b88c800121ade7400540b53e400340802fe703d224811c08005d1020fec8006096f6eb0000208010684fc000200aab00001203c334001803332c003a2295d8003294358c01962714e80020080189d0020f8868a0d4c8c00183f5aec001608000bf08004250151f90044084ca350001d080c4cef6b8003c080cb63000210801e0801e890018548014083b2f30000bc8054415bbc00480801d9500085c800c112184004c08033b90004d4802a025710006e02b71400220804f75002910801a02312c000a0801b5903a728803c080289f0557d080c22872f4000408012b50020ac801a042af000362e628c00600d308400100800a81034f4480120803ae50006c0807808003f504c350802a08000c1030e948756,
  0x7a804003c0800f0700efe4801608009ef02de1081e008038e306cb1080c201ce2c00c67470a0026e01bd5c0108022a1c000e08001eb038168808aacfae4004808077b9000b24800a01b660002008001252befa0800a080b0690006e4802c82fde40034080564d01110c802008005db00551c8046a80e40010e0803ee10016ec82ae0812d61000298804008052ab00757880204e0a8800420b4b540022080007f01f140806e17112400360841f4d000338800a08005bf009c6c805a095a871000030805a080508300108c801e4c2e40001e08000b5080010d05a02500060801a17002598804217bbb4007a264b00002a0821a91000d9c806007a4a4000474c33400380800035a56e8c80b8084cfc0578285044002808018c7129d5c800608069a3005a78800824de68000a08007ed1cfc448056080e6bd0003f880ee098d42900000c80e40800ab5004b3c81b60803b7b05e0088098,
  0xf2858000a50e464002409b82c002a08001915acfa8800208529c10000a480105c1114000c08a480100003c80260805683006b60800c06e07801567009fc00b402ffec0046057bb8002608c502300001480300c2a44002a01e39800be1fbe7c00540cc23400aa0802029004fd0809019475001241208b8007a5074940024727744004c080903700033c80500811b0d00011c81aa08026ef07f94082ce08d2dc001e080ba65002da880e60805219000b3c802402351c0064081ddeb001b24808c28cde4014806276c0060047ae4000608054eb02e1e8804e0802b6f002c94800208010c92cfa988054369350007c0800af312a6f88032081cfdf0000ac802a0794e000068e2f4c00220800b8d00c570804e08001330e6d6c806614dd3800541d4e40004a031cdc01f60801517001140814a0d80fc002c,
  0x80011922d1f4802e0802d3b07a0d0800217cf840012ad24d800040800757001f80802c0802abb0d00a8803c08004a901f3f0805e08035bd00590480fc08047390004148240080260b07722c800c081b57d0016d4800211ca20000a08000b501b8ac802c080157f002f2c8054080b8d500128c8016082fa5b00006080420800ae5002634806e052e4000a2080076100ab1c8166028050032a0806ee300c8dc8044ae125c00100800d032d5f7c800e49ea78000c081dca50002808004080046906c078805a1ac9ac00bc68f354001e050b70003c06672800240800185080028701c011007e0803dc9056b0480a0080042d02ab4c8056080088303e918803c08010f300f050801208032e9000844819e08000171d9210815c022538012a08066410013d480a40801a891d94f480120800e5d10b0f8803a080039700bcf480360805827003af88074080085d001d908070081216d0002d084220800e3b003694807cb66eec0012624d50005c,
  0xbbd708003a2922cc000c082e2c700029480481b930c00de0ed4b001761180c4000a081c415000090810a0783ec00e20383880258094548002008003010224688030080390104cbf8802a08038b700c734800aa020c0008a080018541f3ac800c0800c610028448014b75bfc047e233fd0001a3bfc8c00b408072c7005314803408003d702d8348044080dc3f003fa4800408632650000548026d86710002a08009250ef06c806a36e9b80036080079d56b34480b6082fc9b0000d0804660009c0132080d8110027608228080280d03fc90802024d3f00004080227f023268800612e994004a01df1800069549dc001808058bd004acc800c1100bc014a04f10001de029574027608041bf007cf8818c08007c30309c0803c5a9f18002c080580f009430800c037b680084080b03f000ad08030036bf0004808050e3000620802a,
  0x80988100b2ec801a0834129000880801c0a15f800aa08013eb006c7c803008019a91931748036081da7d00014880a8544a68004e08654c0214020604038c08002a501c7b4802a5dc908002e080013d0117b4803e1bed100028080001d080002f097681007a080050900569cc08a08001cd01ec5880b8080010106ade8804e08000430361ec803808026f50044cc802ed80960002401e43800feb2836401180800935001a94801808017b300917480540800df30393e4801e27c288003c08001b104b72080080b8330003001a170003c08011c50c9788803c080009d08000f101b8c100787879d000b4a4c8a800b808000fb0a71a880ce08001b11a2e6483900801511008d7c801c2e5f9c003808004070088fc8058080943f000bdc806c09c8c4001e08009250753f0804422d5d802020801e49008f1c8014104704005a0800cfb156f68805808010850c0fa8805008002ef00584880220a2bdc900000c8056,
  0x806e3b0026208012080d9a5000a0c802a080017b010f18801208000a308004b102732d009a424c500168080045d0f3d8080200801a2109ff4080240803ec500fc58804e092e59f00002c801608006830101d08066aef53400260381580018b072a800540802113000d40807802c05000063e83cc001c080161500282c8044080017f00c56c8048055ffc0060080569b0057d4802e0801feb001f98809c0800191014be0802a0804a81000bc4803e08001af080032b00f771001e252cd40088082adf100092480e00800527bf2e4c84d801fadc016e226848003608071d101b3e48006057e4000023cdab4000608030d7002150801601e38400da0800bf588b55080060800f9503d4cc805a0f07f0001c031488000c08008ef006fc0801a080df5500060480f0080880300e9fc800c133f3c0030349a2c005e0f8c5800f60a2abc00180801bf70018fc80322e29880012084339d0001248010,
  0x8010e7084ec4805c08036d101d434805494dc9c004e08004810040c0801015cba0001e23bb54012e080051700827880124e0bbc00fc1173bc00404e018c000e080023b00f2f08010082950001e0801c811111a4803c59e284000e0802921052060809c1506b80006092f1d5000014801c04b18c00321c19000180080160900220082a00805c1d0014c082d008000bf09fca081440d5a78002860577800a401ab000042080332501ad34804c34221c0036060828000c05c7600014afb2980018080900d000ea88004023100007259d294000c080801d0001ec80061de9080018080352d0007c88038091f041000028803c080025f0dbce080180a31f00004085ce8d000228804208026ad038f64802408091f9000ec4815c02da2c00c20949a0021a349c5c01080804549008244812604f7d0025e08007db00597c801a,
  0x198d2c000c082464100086480320b1c28001c08020510dc14080de0beaf4015c0801ecb052134811a085bb97000198801a4d73ec0036090bddb0000388084080259f069fb080303456d0003c08002399956c8802e1075ec002404800c0062093a1003580800d2d001380823c080002f08000d31a61e9001e0a0f0ef000014801e080026b023050801604992c001a523b70016e02ac1c001208009fd00763080524b9c6c001211f4a8000c05ef5000d20800b1b014c7c809ec62e700132082df2500066480060800ce3002e008064457488001a081e1850003ac805e080048b8246e8803c0809f430024f080785a13200006080224f01f0a480667ebef8000c042cf0009c08013370965288582621204004a08005cb3c5f20804c0800fad140b688020029a58003c020d70003a08003350726b4809e0e85a0002802763000329ed2b40118,
  0x1b5c40212081bfa90010488028080148d066e88801e01cddc000c,
]

theorem S0 : RSFrame.seg 52065325000000 52065325997986 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114014154550045514455554510515514515114555555554455554555554515545114555515555555554104544515514555555554555515514555555514514555554555515544514515554554555554554554555515555554504515555514555554554514155515555514554554555514555555514514554515555514554554555555515555515515555554555555555555554555554515555554555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555554555555555555555555555554555555555555555555555555555555555555555555155555555555555555555555555515515555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065324991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52065325000000 52065326000000 52065325997986 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114014154550045514455554510515514515114555555554455554555554515545114555515555555554104544515514555555554555515514555555514514555554555515544514515554554555554554554555515555554504515555514555554554514155515555514554554555514555555514514554515555514554554555555515555515515555554555555555555554555554515555554555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555554555555555555555555555554555555555555555555555555555555555555555555155555555555555555555555555515515555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065325 * 1000000 ≤ n → n < 52065326 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065325000000 52065324991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065325 <= b) (hhi : b < 52065326) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065325 52065326 RSData.cov b hb hlo hhi
