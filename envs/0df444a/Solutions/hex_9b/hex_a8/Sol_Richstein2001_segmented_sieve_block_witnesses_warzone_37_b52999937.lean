-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999937
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:04.463813+00:00
-- url     : https://prove2.me/submissions/7a134eb6-f805-40ec-b408-2420100f1c87

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999937. Every even n in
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
  0x50b44000ae0801ab1000e7c8014023c2c001008026690cbd8480b602ce70003c055d980030047918000a0e0ae4001e08001df00c978802008259c9000a28804e08774b9000034802e08000ef0a251080360800095080011b0378e5000c7c671c0032080033d0a17e8800c089d100088080041b00984080de08013490012fc81041ec7c4018408003133ef0ac84c403b29c02320806ac10071e880200819585000e08806608d717900001c8012d27c5800880800d8d09b29880060af7ac000e216620006009259c50000208042080060d0dcd5c80040800e0900123c80180807cf700d4f4800608029e3000558800807e18800060800eb900f56c8034080016f23f42480180803c0d002a9c80360801025553de880548152500020199cd00028523bc000060810159001fa480965dc258002a080046912eb74804808006f7007bcc8032ae61c00012080099b0eeccc802a0803ec3058d389628,
  0x136a4c00320801543036400800c08193450012e880300801319049588804c036570000e056da400641966a40056080023315e0e080b40873fab0000b8801008085fd005f2880440801a3f00209080640df93801ce0e0a9c01b6244380038002458000fa08016f7000a5c805045a14401a429f5ac0030080025f00b4d4802485742c004808eb34005e3bbb30003808000670800071074cc1002a0c52dc00060807a15009520802e097a1c004e1853280030080dcb5005988804e0818c7f0008dc80900800d2b15c24c801a84f26800521fa07c00c842af7c00280664a400c208013430633b084ea080a745003b7c827ec97340004008000830800101043ec100302e4ca000300805e4500078080540d83a80006080275f000e4c80180805b49001fd4800e0225800006080224b015454803608069a3000d888042087e79f0000c48018080052f01361c800a,
  0xe9784001a060170000a0800cb501038c8006080051b0199508092443c84012c08004e105c24c812c0287bc00d608000b583cc70822408759801a20800fd102edc4835c08120df001aa4800a08007e10020588012ba05ac00180800aed001bcc80240adab40074080283d002f2480180801e2500772c808208007459bf3a0801a082ccbf0000ac800405a72c0038080074b08ff2c80e2040470004808adf7d000060802a0802bcd00057c801203b778003e3aae9c007202eb68002a080540d030214804e6fc50800520800095061c7480500801aff0017fc8066c85b980802630c3c000201dd4000780800a930038308004082a1130000d880180807beb001d5880060e4cfc001a08213cb0011c880420552940058080074f0366cc8024083ad030000848032080f359001d488010080061fb50d8880080386c800d6099c6ff00000c8006c9e310000202d6f40094,
  0x1160d0001a0800a57005a1c80060800ec3096550804005b6b00086081077d002bcc801e5e8d58000609b96c000408005030096e480b0733b94007e0817cb30001b880b23ca9d4015e1553c800343c6f9000140803e3302226880580904c800900811cff0008b8803e019f1c001013d2ec000e0ace80008801df100054080060d0498a8804a0800371006a8480220a9890003e0839ca900031480ba08000c12f3f00800a08005bf959e448078045b64002c099cac00220801a0317f3a0800c0806217000258805c08405b9000130838405cd8800c4080102103c600800c080b4b500bdd880780800469115f08805a0902e4500003c81d608017f502640881260800f2500d5a480fa080040f67a9e880360800a7b0d5bdc809c01c374001a03d1800016080078b13062c80320eb970000c0801517020d8880a60d3f2c002029c8b4000a0d89a8005a,
  0x803c650009f4805a01cda800240517c0000a0800167080092300b785000e0213d0005808040f903fd20803808004a35536308066070a44000a1239f00012081753d0014f48132072e88003cca02f0004a0807d390010fc802e2b96e0001a05b57c00400466d400080800dd334daac81ae0800101011a008152080019913b76c860c04546c002e0f84d8000608013910012fc800e080020b011b40809c023d98000c08031c7001ed08088080055d012ba080360700740012080002b10059080a80256800048dc4f10002c0884a09000058802842d8d800500800949002398801008002333a7c5880200812db50008a880060f326c00dc0800abda1c6048020083d5a100015480f04644ac00be02230802e2064b240344080146f001e9480ae082940004008007eb4434c0804e0e121c0078c788dc00b40e5d1c003e080013708007ed00d9110010,
  0x8002ab080055700c50500120800dbd0a63388008080021d052a48802208001a5027fe4803c0241ec000c01be4c001e1677d80036056ab40006081497d0000c080420800083080033b0adfad005012b024003c080402101d2f4800417dd2c001e09c66000300800f4d2f430080d2080650b00239480ec080138130b0d4813c07686c0008033c94006408722170000848042080085d00a2f08086b9eef400661d4e78000608046df0032b4804608098b100b040803c533a18002c0c54b0000601da4c000a08032b300cb708062082f32f0004b4801ea75e5000040803a270411488024de0f0000180800469010350803c08018ad006d98801e080ab730018e4804e080125f07698083a4451918054608000f1086134803a6e6a18000c080cbff000360801e08118fd00015c80246f7f2c0042bd9b58001e080127345480c803015b0f4001218fb28000c8679c00002,
  0x800d1f034db88014056500009c1b71c80066080309100642480480805d47000cec805440f60c00360800e2121eba880a02d62b8009808004810280b880107a410800021a713400a60caab8002a080010d012ad4803208000f101004080c606145c00de082ab5f00048880046e0a3000625dc0ec002a080025f0cf4e8807202b48c02f407685c03000802c9300613c803a0f9d080050080a4630001b8803c080013d051400800a08002d70ec8748036019f8000060796bc001e080052933844880685b1858001808f48800340808119006450800c08000c70c0a6880300801c4b091488802a0807cdb008904803e08019ab005948821601feac002e1000013c54c00802c080011908001510540f900040d94a000120814ccf0001a4811a64e2280008080035500485880b8080585b001e18804408062fb0004c0818c080513500749882f273cd7c015e0801e13107dc88046,
  0x8003df00d7e4800a0801bc5015150805a515f9400f208010790105b8800a0807f33002cc480ae3497b8006008d798003208040db04ac2c8078035bc4001c080020901e63c80020e7ce8009a08000c7080018511b11d001202796000600800ffb03efa0806e08003fd02482c81b0063b8c0016460308000c080cf61008e20801e022d04004a080d06f0003d08010be2bd0005a1f860c0006086099d0000f0802c0811c710003388040146e08002a5ba4b400a808001a500b85c809211d1f0007e5addcc01a208029d703519080d20800a572d6834803806c6ac000608000c10db47080640800c0b04c6088126081bad3001a34813e08001df036a20804208001cf012e0483ea0804a89008ef8800c080e1b50001b080260296e4006408004e11eec0480720800f6b012dc88060080a42300034880140824bfb000910800a08171b900021c802c08453ef0002a4801805faec00540bd6ac0052,
  0x8256f900031c806c08418e700011c808a08260810007a880a008268870008e880320d6aec001e082d4190002a88064080102b01fc2080262cd5b4002e080007104a3b8802c0575e0000608003e500924480040801b591ee1cc802408008e11319f4802499960c0068080edd9006244804c080046900c8648080081b9e30001848054080a30100056c80b20804fd900034880c6080268f00b94c82ca08002bd19e888851208065c5006784801e080006d0800119049599005a0a2e4eb0000148012080564b000df0801e13d88400821730100038054b80001008031db0032a080180801c1306ed3080c8080e4710025608040080157f0343e0800e4573540016080728f000288800e080056500504480780409b40022021b58003003d6f8000cd7649000a821444000860838cfb00007c801008041930022ec806e036d58003604ac840010a24a04006e08008dd02143080e40767380450789d780222,
  0x8014b700550880e64febe40034b9c60400cc01af6400680805d0b02095c800c0cf60400421d53d0001821c5c0001008002bd08003f500816100a80816735002190802a0dd8ec034a0800871004298803c080028706e4d080c6080024bc1604c82344ecc2c02160802479042d70805a0267d4000408024fb065154800c0808b57002bec80300a1304002a28d4d8001a03109c00163ea4f80012080032b0332ac802a0edcf0001e505d7c0026080eb09000488804e0800dc706e2b4813009a69ed00000c80781a8c1400120805123000348800c0800b51023940800663a08c002c0808c7b003434804c080374f000b64806808020291086ec801e08026cb002ed8802e0800d01063fe480061aa03000b4100001f255b8881020800ddb001f8c83c6d50fd8030c08281690000c08066080062b2c3724804a08008f51a67e0806c085152f000068801208006fb22d65c800a081da6d0002d0800e,
  0x802eb1024c0080b408001751fe3a8817c08007f71a9a20834e0800ac101302482c40801da5070b7c803408111fb00495c804e3d1ec8000c08010b1001fe0802ad1d8040048080006b08000b5b4609d000812781c001208022f7000a2880120367b4000a087fd7700009080562a06dc007c0805705005b5c80f222233800ca1524b4004808097f7000444801808002390f39848014a5bddc00180803d9100264480480809b6300040c80220800107015138801a0834af900005c801c0847f7d000264803e4a58a0004001e720007e080298f07c7ac80322fc440076608000e901956c801e0801e2b02ab88801a02915c002e0800083032208802a172c8c001a081bded00016080de3078d4002a080006b080025f0768d1006004dbd000061c34ec004c080434f003e9480a20800259012f788074084b6bb000080809a0801edd000e34802611a800007c0801c3314afa88008080c437000698801c0803dab01b6c0800c,
  0x3a8e28008c2bea3000280565e000480b49300038037de000361ef50c002866d9bc006e080545300b378801c080a70f003cf080020815677002ac4802a08150df000b98803c0801b2f0cbbc0805a0c115c00429d3528005a115774001e08104cb0007a880540830df1000070802802aea000622f6cd40078081f6cd00029c834e81df100330417e30004008456fd000390800608033670080c480088b0b740034080069d0764ac80780800e3500708c8092080277f003958804e08000b3080031d09ae8d0054085018300021480280800053031dc48008080044900440c807008090170001bc8014080d42f0001fc807802992c00ba296d680004872ac000665832b400600802e39010be480085d82040064c10344000208007b59b4a888070080040f018528800c080015108002230f6ba1000e0837aed0004848052174c60001208013f901620c800208000710e2478807c,
  0x58382800240806c190003808058080024b00b49080780802d43000de0822808a5e3f000030810804848004b20806bbf00060480d636bf70000808000ad023120801608024790026948024080142f046dac80261062a0006606557c003029ec240022080170f1cb030803e0804ea102680c801807a234000c08005117b7ba480704fbe940044381bd4004e02bad8000a08008bf00246c801e0d6cf8008ccd3600002404d6a8001e563f54001c0800191269ba4803e2df5d8007c081cc9700051080720b733c0426046c20037e1800007080004963d705001a1cf7b0002e08089d1002ae4805c0838ab50000a48030286784005e069e4000080cc950001208295670001f4802a084f5b3000058801c0801e4d053e80801401e7a800c008011ef0017188010083ba9b0005e88002025ea4002a5d5aa0009608038e1003ecc803a0ac440003c,
  0x80013700f12c806c080038f0f0abc81a608081bb00ae3882ca377bf4020409c154b0000148174313a8c004c08012530011ac807208006470049f8805608056750023548006080287500f9408006d62824000c08007e15bbd6c801e8870e0006605af4c003a0b77e0004e0800dd529c19c800c080050902cb2c805008a92c100005c80520807f13002598805a080429100714c80540d955400780800035075654802c710bb4004e080028700c5f8800a080024b020f1c801e0995e801440800c910307b0807265ef44069e11fc30001e823e7c00643c4be40020080336b007e3480060808e8d005aa080ac080a03f0034c8800c080597b000630804208001c108001cd0277a5002a0534d8008008e058003c080075528d660806c0805c330050f8800c082e04b000af080280a7ee00032c8790400120aef3450000088066081b7af00008c8004122cdc001a0800dff003bb0800a080cbc300038480da,
  0x8062ff001c8c8044082eb79000304809c081f4ef0002148006080078b007f2880300a2120f000008801008017092a87d881b89f3b1800060838fbf00049480225ee198002c051b0000d00809287001c20803e057f74000a08001cf00b5b0804e08000c508000ef02259d000249f210002e0826b5700006c81045da604002e0aa790004e042b0401ec05ca240140080008354899c831602a2d000380a3520002a4dc4dc00300800851003e44801e08004d5002f30803c2eec0800e808056150004688026080064102ebbc82a0037b44000c92db840046032e980006066e7c0030080002f05b29c8020087ebcf00017c804e080611b00077080188c090000942ba1d8001e080059f008cdc8044080064702720c802ad33c4000b220b37400140dda5c00160807c49001d88805a08488ad0000b480c01098cc00080800a997e1184800408009230254348150,
  0x1c93c001208002f503c4c0803a02178c00140b212400660801c09003d788012080cb530004c4806c2b0c84001e08002950061608004c04098000c0580800038080001f332750802208003ad0091d4805a189fa80032054c340004080316d0008dc838a08001af08002e3022189000e13d34400068115700018107240002a08012af002d1480160800d4f0b6dc0802a080a8290046d4801838f46c004a08335410007d880240800a9f01e920809c1b8738006a4e64d4062602c6a80012080a6f70012c480160814ca70004988038037b680048081d6e7000e18800a0888abf000024807e173a78005a0800259060c24801a01ae4000280861b3b00015080b408003cb0042d8801408002ab127a60806a080326300111c806e02233000e80f6d20001a0802a2500692c801e3b43b00054080de9d001358807002ede800ec08001eb080025902ef910202081d13100066c8294,
  0x80060d00a67480060800b3f0025c8804e0801c81011064807e0811fcf000a208014080b8b70003f8806409ed30001e080238309bebc801a08031ed00484080360800c77034e3480d60803611018918807e08182cf0017f482481645fc002a0807ba1000f6880a80800d0118dd188156080015b080019101040d033c0821b5f0011fc800c080062365200480720825ec500029880182c4bc800ba0801fb50008b480a608007bb008808801e0801ca3000d8c800608001cf159d20808408058f1017388803cc703200044080630d0277b88054080b1110002f0801ccb89f8006c03066000800800815007ae081ea0802da1090054801e0878ec50000308024081ae670001088072064ac4002c0f62240024081649300208c806a0a4370002408011050339788054082332d0000c0803808015bb03791081a208035710199a484da0818b6500043880868b6a44000acbdeb8002625d60c001270a3c8004008020e304c998800808010f1068e28802a,
  0x803fbf01f194802c080102b00504480301ef5cc005a08000bf45a0c080fa08a8661000054801a0800871005b8885860cc77400029652b8007e080021d537064801e1a68f0003a0805b2b000abc80f008003710398f4809808066410184ac8018080e0c001c0801cb5000f6c8122080a9df000860802ea574ac000208009770bf54080040c3b5800240800f31273f3080180844f2d0000c0803811ec700070080b569000630808c0802d9d0215c88006081c8bb00043c801e2e31b0012c0e5d7801920b40dc000c0fd7e4000a08000bf080015d0150a9001208001cd00e8bc81e2080828100458083c008155f3001100803a08025f9015cfc801408035090104b48036100002b43b608803a03f9cc0030080d2470033cc802c2b43ec001c02631c001208004a39521d0802001d8f0004801c6a000044f9c6800d20800a1f11e6d480240800c250016a4807e079d100066080a6cd006c548150,
  0x800925027f648094082f78b000a1480020894e800960800e1d001484806a098ef8003e3c53fc004e0cf74000fc085efe1000028840e081517f00022c80340800115037974802c2d53cc001e08002f533ce50806a5eba14000c7a50740038045374002a07cd80005208051f7004914802a12b9580056887aac0016080ab89000f308006623c9401462bf708002e08302db000a8c800c0ab2b5700000c80387fab94009a0806db700210080b008049690011e081a8842370010404a43800be0809ce90006848152080024122283882d00ea26800040805989001080800e08001191575ec800c080022330fa34803a0978aff00001881c408033cb02afd080cc0208d800040829d8b0001b0801e0807e91001cbc802065b6fc005a01ec8000520800b29077e8c802a10001010784c8800608075d90022ec803608000f108004a901e5110030080268f057bd08024054bb800de,
  0x8d88c500007c80460815a0f00012080600a9c20000810f4900184a0660800e40800a99002880819e6b792400080821f190000dc801c080012507710c804a08015290063b880120801c191a5edc803608415030002388028231168005008003a9336748822011e788035c08003ad00d450801008a7ddd00003080b0876d10004e0800101080040901c2a54046083eeb1000588805c080003d0e0e7080040c56b80014172ea0001e08047bf001604803a0800269030f9080aa04a66c005208009fd132c18800e0804a5d00254c8006080011b080016700e051004c08003f50142f880028d27a40066024fe8006a080038b0068c4819808258a300024c811a080201117b0b0819832f7c0028a081ddbb0007f48082080715f008e68800249d20c00340539dc0002314a28005a2276ec00a8190dec0138023d94001c08004b1054f0c80780801ab90083ac804e1fef000002037174003c,
  0x82c2d500014c801002424c005446bd5c0002080dc51000d908030067f90006a1e1aac001405525c00182a18ac008808034e101abec801405d71c004c14dcfc005a080132d0fbc40803202023c015068ee94006c094e64014e0354d8002a0800e3b00147c801a08a34000ea0dbadc00a003dc7400180eb9d40054080036d00ae3c84b03658ec0032b2fe50004e81c52c0004080692900699c8008058564000609a9d000180802a0100d3a0804608ab7e700002480080801391004eac800a08001670a72b0803c07762800fc43110000120e4ad4003e08029ed00176080fa113d9c0300081273f00012c8044ae3e0c002408006d30138a4800608000df080035b04d9910012081af030000c480180c5987100000480c0a93b140040080169f00285c802c0805b1f00badc804203e7e0004808002b300b5908012,
  0x7a3820001208024af0007a48146080477d0047508004080a0db0010c8800e08051a101b374801008008dd19a66480060802e7f091f208006080491f00783c801809642c0018465bdc009c0f02f400320812ed7002b78800408000f10831f0802a16b3cc00a80800151140afc8002116c78001c628fb0000e080211300070c80760803161000708800eb153cc0060170534005e080031d18e1f0801e02eb2401500800347028b5483f603ccd800e4083b42b0000c0821004ae2000445b1d5800723f20e40042129bb0002408000bf08b16880100809395000618806e151ea400120800aa92d7628803c080017502eaf0807e1007ec001eb21f78007c08002ef02a5a080860800dab07a9ec80de080685d0009b88004080c541000e7080aa080009506946480360809b170058d0800c081ab01000d78807e3800a40016c3e6d0012e08001df054f34803a080040f184b008032,
  0x1369e8001008048b9003e588090080d2fd002fb880084975d8001e01adf4000a08000a301ec78800205c21c0006080bb9d007d7880340804fa500a2c08084081982b000138806c081102d001b6080387fc3900064070a280068080667300a418809c091bf03000020808e3b87c400500727cc07f81c604c009a0800c891b2ac080120816793001bfc800205d8d80006a0472c001808008510042d4801202d548001c023a0000ae15b5140012080006d0800241039181008a0814615000b048048080146b0227948012080121f0124f88062080003d08003b907471d000a0800527067860800e08510050001348084080164f019c54804c08000bf0b589c803c0344f400c8080074f01d72c80a808296c300089c81c80800107032c8c82340c9ed2b000004841405a9ac00060802ec1033a60804c01f18800380abfb8003a01f584000c03d914003c0801d950fd5fc804431e2d40016,
  0x4a7aac008e08002815fc580800e080326b07b8bc801e080058f0c917880d20855b0500007480120b70e0003c0801b410078e88016080206300d95c8036086d96f000030805c0800e3502f73880163489b4007a080080f0047f8816c080043f050e20807208006f72596d4822e08010253fd4a0811c10142800cc080036d18c250837008001df080045501023100d8b25900008a19b3e4001408012cd028d2c804c080191b00570c80060cf42000060799140014080f94f00076c8012069698000a0800083080010f0ff265000e1ac1c8003a0800e59047ff480020991e5b000020806a084a64500005480140802a9d00121c80ae080145907ae28804e0801b47003764805408041bd000b5c802408147c70002bc800c080963d00bd04803004d9a4005463af3402b657207002ac080283f02650885100803f41000588800205bc0c0012080540d002ab0801e0fac64002215fc9000420b0a24001462a9640006,
  0xc4e3001a417e03800680429e8017408575b1000130807e08002836a3d6c80e4080ddfb0002fc818c080199900b4948004080782b01662c800c083cda900003c80480801aa7003a748056080132702330880280804fa9002ad8800c08026f5000a508036082d1c00a408005090d996c80ca085c12900025884640817891000e80801c061ab8000c080027733e070801a08128bf00152c800408016bd0018e4802408000f1080048103986500266896e0000603361400820805ebb00417081f40803c0d0014a8801211206c001c058fd40032be1a68002801d9e800360801bf7002bbc804a04c85800ea081c2a10001fc808e080049d00970880060804859000ce48014081a60900033480722e4830001c480f1800bc02b8e000360b168c00420800bdd0d27d080520226d400480826cef00053480f0080013d05367c8546081ad050004508008080103d04d00080f00800fd90057a080100800239b96a008032,
  0x80ce0b000c44805a0804e5f01961880340be560002a082de1b0008c4802408012d10cf15c805a08324d10000f080b608004193534ec83dc080017ba799dc803608551ab0000c0800e08009890055c48010082006300057c8018080f3410022d4811a034620000c080015108002a50570d90002080009d0299ec807608008c30cd4e8803008007ed00502882e4080483d003f7080120800aed3c0e2c801e0800b030039b0805e08009e300b39480380801d1b0463c4800409e1540134080279501e6a480120668b000ae080557900c04c803407f2fc007408015c501122480ac080030516590c807a6133d8022c080179b00f00080308e3fe0002c50a06800060804ad5000f04802208013d9003888814a080246b00240c800201e3e0001c0800557047bc8805a080040700600c80426c5c70002c084e93700029880341051b0008a094d70100000c8002319108000408000e50752d080329e7cac000c0a7404007009f5a7300000c8042,
  0x595b0010405cf08002808000950800373050b6900a2221f94059c17581400a20800f6b00110880360800161061d54800608002393d9b40803c0fd8b8001c080007f0800509024ff100720805c39000d2c800201c0580010080125342727880b40847f030001e0802c574f78004c04ad30003e0e276c00d00801ab113761c80020af03000283b5d4000020800f290057f4803608003b9005590803408df6f7000078804a0329e400940ea9b4001e08042b50019b0812808000e508002cf08cb61002e081e1070003b48086aeb008009009ed880106082a5ed000114807804cc44041434709400180814687000b3480125143200044463ee800ba08005f3142fcc802e082178100025880200a02c2d000008810008097b1000f18824834f7c800ba01f88c005a080df09007510805a0802077001cb4804064c5fc00f8083114d0001f4801608000e507d40080140a5d78004e,
  0xbb0b040078080475d000c5c805a0809e87008888800412d11000a808000f10f5be080120842ded0000fc8006052fb0015c08016d30f8b98801e7ccbcc000808002ef47d4ac800a08003e500aed8806c0315000024130368008a080085d0099248024080023b19290c80d208002330ee008802ac4d844020008d865f00001c81360403c8000c1879e000563abd1c000c2c51cc04c2080e1cb001fb880b4082bd05000370808e081977500231c80121e2670000c08ebf130000488060081e2f5000498803e080775f0013c4801608000a308000b34ba0b100500cb83000b2255abc003c08055ed0017ac800e0805fa10007188064021db0000e083cd2700007c8186cbfe28006a08156950001748030080003b08001396c435d005c08e5cc100005c801ccf63e4004208005db058ec0800c08000470f688880c6080000b23d36c800e074980001218284c002a10799800103867a8000c,
  0xb217400ac080004736b40c801208038c900a7d0802c59615800be08000671ef3e4803c0802e03001f14803808002a110b454800c087b965000044800c087b0a10000c48012201580003a08005ab0f6fcc80141e56540028080af4f0025448018449f64002401edd4002a0824403000f18801e1720a40032082978300023880580800c2f00313880201c79f8001617ac840080100028301b9c4800a080fee90003d88024174bd0001e01e2dc002408000df080011502fb8d001208038a7002538800c038910003c0c45a8006e0801ad50825bc805a0801345001198804c08000490800095724c51007a0efd5c008e24b04000e408050c901def880f008025ab00c9488104080008904de7083002fe31002e80b1140003602870c0028080022317040c805a0895341000090804201beac00088bba9c00241387dc00700b69f4003e0801cb7012ab880780230380006,
  0x801459030f48806e08206d1000d0c80d009d46400420dd3e800140800137080019100bb110082080062b0084b480063a2960005c037508004208033d303008c80183884a400480800ed50e182c80300e7e74006c04847c0048022c84006408002d72160fc800c092ed4003608051490118b080020800cf100e8e4801896de2c005e89df600032080be79000d4c80a0080c83900224485544308ac013c89b7c4025a080044532f8488012080545f000efc8006048a88002e080d159000384802c0804193002534802e080050903f04880320973593000014800a01fef00018239040004a0802263003c048016080076d575d0080b4080057703d158800c0800959d1d7808042087342f000174805c08001a5026b9c801c08081a7005f7c800c8a7e9c000208003cb0265d0801c0800bcb011058800e081d75f0009f4800608007792e6990801c08006537b142880ec080768b00218083121fd9fc0528,
  0x5c9f7c000e43a4d00006a0ce7c003a0800dd30499b0802a080041938025c80145892ec003a08006d300da4080540801b55000cd8801a0800b8d00b1d4802a139cf0001809b2600010020940005c08039410017f880340807c370004e0806e08037c906b96c803a0801b650030f08014080114507e808801e0c703c0058080147101f73480b407cb3c000e152158001e08029ed0019fc8030080366d0007648016080003d03b2b080322619740060080276d0195dc8018d864e4001c080074f066c54801408036cd000844807801bb740076081420000208020ed0007c480700800e59052e9c802c0e17cc0034d74d4400140808a7700ea74800a0800337072d8080500ebd2000640801d090070f8800250584c006c080090500e0748066b25ad0003a080035f15bae480b6062a50004e0e0e84003408003b30497c480080fad8406cc2d472c0046,
  0x826e37000c548068080292300425c800c0a3894004c080059301755c802613502000180801a21022a90801c0800e6b0677288062080373f00088c8022073e30005ca617c80010102318001e4315d4005c0881fe300016480460800c91001ea8801e642b9401164116d00540041ad0001e0954d7d00003480460800251080028300b4a9003c08020b107047080180801b05019e00806611aef40078bd6924003c08000bf0a878c803c73ad8401c201ca700068081c8bf001300800608195e9000c1c801609b7e2b00001880060805b670022148036080314b0097b0800201b94c0018034dcc000608015670994f0801207dbc4002a2cf93800240800883135d30801c1c3cc80032107414002a043ee0002a07438400cadc4b680036080080f061d948074084820500007c826213fc20031ea2dddc00203f803c04061bb2f80006,
  0x9e8dbc00248e7dbc000c082fc40042c2a260000c0c6a480046080079d1571c4805408032b701de2c809e152c68000c35e9c0001003be2000487475d0004e08000ef080011905319d00bc0f71b400ea0801d1b07da0880780ae0b1100000881ba0800db730ae8481947e2ccc04382537fc000608003b3015fa0800406b5c8009c01a2e000062b99a4000208157990002b0802808087b300048080bc499c88003408006f76a3c20805a080179f0a29e4801e060b7000480800f3100ed608008035db0001608005b3010b84816499bd44003a329f58006e0ba7e0f0000048018063604006003f9c400061effb000460801e2b001c14802408b67e500003c8032080028d036f88801e2752540004aaec5c00080800ae7001cdc8012080028100da20810c08025f70031688786140fac0068120dfc00960801079000e00800a,
  0x8001a500d3e4811e0425e800d808030d101abf881040804f49001720803a0800ad9394f44807a08007bb2506e8803449ffb0002008009a30841f0807c345fd801a01133f80064080011b08002bd0241b103c60800cbb00f654804e8a5118006e05e35400de0372d0006408008f58237288026082773f000a9c800608005cb0173f0803c0801003010d1880420806efb017c3c805a0c8780005a24d54c00402f750400c21099280066087ce8b00008c811a05748800280445f800140800239012350800c0817d0b000158802208000832d2e8c80745f027c012a453ee80060081d36b000a0880c008023030decd88008829e88002e45e0c4007851753c041a041b98005408064670011408056080015b75622c803002b564005a08011a50dbe80806a093474011a08006f14c3998817c080004708000c12b9a81001808149ef0001d0804602eadc006e0800779279e4880d2,
  0x80358f0303fc804409800c0012251c50000cd0a73800280806f9b000a98802a0801159116db4800608005110152e880d4080038f0a606081c0270f60000810421000100801f1b04e030801208019ed00177c800608000656bad808014044c9800ba08181030002fc827a080249b012bd080062ed79c0012082a64f0000c0808408005ad00cb88806807f2e80022146bec00f808008ad001bbc82980800c110144fc800e0808ecf001598801e08025430df0cc800a08004810108a8801e08003cb165024800c1b40a400209bbfac000a281190005a66195c0008080574d014d348078080131900939484da08010930029c8801c08000c50847b0801813a8e00006080017f09db84802c0ce614001808180110008a4800c2d256c008e0800115782c588132cecae4000c05454c000854a2c40096060be0008e5f61e400441263d4000a080215f0121f880aa,
  0x781a4c001a0831a81000928805a080163901783c80fc08003290881e4802a080017501ef3880f08196e801480800727008ef88014087cbc700005080160800b89007e6c803c0800eb155f584801a137288000406c2d00006705c840066618d9800aa08003d721014c8016c8e1e8003008045f50061f8803608003370073d4804208000a30800251028de9004e4ebf640018084fb2500024c81920804c21019158824e0803c1702368482202a70440002080100f017bd8804008000b508003e508ad390068082112700012880a6668fc4003c03aa1c0080024254004e2d52a8003c025990008408011a702480880600851935000218807c080048b1b8fd08048081762d0000c08014151d38002e08000b5350b74806ec40220005a170cb400940800a850049a4800211b480005817583000ec080564d000b0881a2a706f4064a082ca91000620801208002e3012e44800c0965d40034,
  0x80a07500184881b8080aa150014a880c40be9b00014049958001208146e90021a4804208015c100d4c0804c0359580086550ed40012bb13d8000a5ed4e40032244e8000308361200016049e2400140629fc002a182ac800e4080063d003df08052080003515de248126a488c000f00863dc900006083b60800335ce5aec8108080092b1b3b44806a59f9d0000e08013ff0112cc802a0804b0b0012e0807c0805a7700811880d2176e4400b408002dd0322148054080079d3e406c801a0d13c000180db110003c0800a7f10d0c88070080014bcd4e6880421ca0340032204130003408009850473e8805001fb8800120f60f400ac080017f080018504d70d001a08027ef004778809c0802519000fe08010d90bc00012c5958c007208007d30036a8808a080079f57e7848050194d94020a080787701493083a2633884000a0804601008ad8801e,
  0x80002f080006b0b4fc1040a080013908001df00ea4500462e18e000960764dc00140bfa94000a080016f0bcb68802023d748003608a602d0000ac800a08090fd0001c8808c0802737009fa08006168844009cc695bc002a0388a8002802494800480673380078080006508000fb70210900b40802a5f007d10801410049801e6080020957362c816c38171400c608008cb18a6f882d8080510b000938808e37e264006c083a6430001a4820a080094d00f600800807e3b0002a3bdc4400240803b390004e4807e0801bbf001d48803c08009434a13a080302150800016238f440032b1b170006a0840f430000b48036080eb00026083ba1d00004c802408029e300f5fc8036080aced006010802e09858c037208002d7114f90824605e554000808009f518766c805a51496000222d2d8400501a270c003c0802c410061fc8042080017b080044901c341005a080cf370009ec8202,
  0xa8c7c007e0800029080008b117ce101ec19145801ce04231c0022272aa800022d800c002208007730a4460801a16969400341df6f4003219eb2000701c3d40030c0800cb3486888805408000131309808020080059f003d408018083372b0000d0806a0803059007404801408003e50be9c4801e193138012a082d625000174800c03186c01a40802dc702d03c82b40803bd704bd54802a0818e8f0003088018c472880040038328000608103ed001ac48032024de8007e0800d010afebc8022081ce190003a880180805e57010de88066225c84004408105cd001d6c803008118b5000244803070022c0108b1c304001c0807d0900558c84321d55180038082d3cb0002a880040801ab91f18e080261964cc0028083db2900009c801a055df0007e080103f00ddbc800408044fb000a5c809808f0e230000148016052290003c024a380044080187d13d5308058,
  0x7e9290007e08006df01e7b480040800cb5002f34801e4448d0001a082a5bd00011c804c08002e30091748012183ae00006081f5b500018c80660370c8003c0800599041370802001b05000281e7200000202fd34004c6a485c00122451c0008408088d3000528803e03f39400462cee9000300803ebf0011d0800c0448f80002080148d10f1fc804c08008e900b7fc804e080011515d0808024080059f0294a8808a04a88c00e4080010d05f76c8186036510027008016c324c51080540225a8002008013492a98d88012080015d0c0dcc80224ede6000502b528000280ad55004da06744c006815e7a4003602a8c0000a088802500014480324272e8000672fcec00163bfd30000811d5800028080132d1f1010802c0340d800300b51f8006ca7caa00028080102504bed080021f1b0c0018,
  0xa843ac01ea02779800066e1dbc000202f1980012085153300014c8006080022d044248800a08156c70000e480b002455400fcb5a90c00dc1bd3bc00660803577004788802608008697739ec80762d6db0001208000f101542c80501ff1d40034080062f05efec8032082e127000320802808002ef402270836e0805da9006ecc83b803c99c0036080bd350030a8800e03cc4c002a0803215001a6880702b93080008080021d7f0dc880289a5fd80030080594501e3d8802408000b582df40809616fd9400300806db100f804807e0803b9f0006d8806e080078d005f6c804c19c20c001401cc840060083e7ad0002bc8004095f04002c58e51400420800fa71120b8801e080007f08000d306037d00a8080114700833c80602f104403d808002ab06dda482e20800283005d98802808001a3562bd8808444fe200030080001f1b3f00802a0a1466f00000c804405125c020a,
  0xb5d09400060801e890010e08138501930049413c358001003eb9800080801511037b588042080004f08000674833f5001e089defd000088800689ba8400040800cc7009d2c801a080007108004a9044891002808008cb01af40800208003b90a541c804e08603410000a0802a08009f517701c8154080067f26349c80920801df513580081ae0800de70089ac81b00826d890000b4803204fa60001e0886d43000064804608019c708c9888050130718006c20c4e0004c42397800a801ba980354080008b15b310801a0800377004e34801e08035510024e0802808002950062708020080445100043080520801aab00282c80c6050520000208005ab008b3480be08000ef0456608080083bea90001a0809c080067f0081988018080af8b002b88808808005db1ae3c8803c0800c95002b5080ce0800b990016cc80240802a5f09e2dc8028021804009e08076210016008060080127d00274080100866a0007a028c54004204e008019e,
  0x806221022b84803808000e50506cc803008013f900172c80160800c5b005be0801808013af1e1e90817002243000600503900186081454500179c80be4412280002080b8eb0077ec800a2507100012040b84004a0528f800069c24c4005e085d70002008000e508001a30174b100240803a27013da8800a080210d08ab4c80366e0b3800d808005810098588012102c9c00ba08001c9080025909b3a102ae080332500053c83040800119dd5bb48008666d0400282d6f540066208b3000440800c6101b69880041bb1c0000e542e24015a08000610aef908060080051b01f3b0808c8ab3f800ae0db5b4004208014b1002878803a3e562c000c0cf6fc0044083c701000044801e1f6898002a103a9c000c080079d0270f48082080022d122cb880601bfee80056080d0130028ac801c0e9b2c02f4a4733c01fa0804061020138801c0807fc30048c0802a,
  0x801b050055f880441a07b0001e2e7ddc004c39e0dc002a219dc8005002f6480016031c4400628aca280018080541900d108802808000531d8e4880300805d41000558807408026ad0695b0807c08002a100f018817408000d308004bd0122d1002602e364004608002590c1de882a0099528048c0821e0b0001208156081adf500021c801416a83c00120800a630026c8800c0801a6b003c5080180a9960001e0803fad00a55c80185b943c0006145828002808001e70103c8802c080172700260080700d5de000a40b4748009a09adac001820ce1400120803c4f039030802608bd80900002c805463551c002404052c00423803f0001018849000260801e4d01891c805a0801f39016a5080060800e3b0025548040080266f000d448002081120d003b6080786411d0007c08003d10800665003d39008c080326300566085aa1c3a3400500b360c0028,
  0x80723b0071288054a00440005cb2212800a0080051709ee9880800873bd9000148801228427c003a09045000320e13dc000408856c003cca8414000608005990a0d4080c20811a73003b8c801e080014b02398082380f6810026a0c7cbc0360080061f01722c80483b5494001a08005f30120e88036067c8400240309bc009a080c0b5000210801408000655a7b28805e99b154002a053d18008408002a505595080304db890000e08150610001c48054080d171005e8480600803b9b00f134806a08002770074b880120800c071afb5c801a03418000100800cfb035520805027e0c000d203e8dc00544e4f3400780882a5d00003480e21aa54000c80807ed3000cd0812c0804c1b011cd881b6080137b0fa9ac85e6080018d08001cf07a521000608041b70029dc80800800aa901b34c801c1bf7740008080036d00da14802808028bd00084c801815e4b4002a,
  0x800af10685ec8008756914005e08035bf0038e8807e080011508003f10422f50050080472900979c802e0fdfe000320800fa302f02c800a030648004e086d3c001a6eb8c8002a080188f00995c8004cd932c004a3a9f48000640e9f40442080088394d7d880607c9db8000208020b902f0d48012c63950001c0802b9700091880aa1075f402687509fc001a08c96000160817bcf0000cc8140121d3c00781e34dc020e0800c5f0862088014082171f001100800c65e438003407ae80000c022968004a080c595000914802a28f280005414c528001c0800107020a6080424a3de400660804207000690802a0828acb0000fc8038080b2ff005d14822808010bb04e46c836a1d40a8002c080006510021080101cd55000180803bff01fec0800601b78c00260800347018c988060096868000408006b90f52e0806008015f728d760803c,
  0x8002e7046c80808c0807ba9000a2880040801b47009660831e98fc3400620807781000320806c080507100b3488028080266900bb38803c3bdcc00036080006108001853773f5002a08029ed000c0081400802e03009c80825e082e37f00008c80120971e000480a59b0004eb5637c008808787c0008080100f01175c804c6f4314005a0804705036d98804801f5180062080132d0478e4805e08005db537eb88074036a3000180800f170010a080420f00f400a21e651800c6088c83f00007c804608be00008c08133910004e8802e0a70ccd00000c80080809ab7001dcc80882d2acc000c08f30400301092cc003e328868004608001c100cc248084083212f0001bc801e082952b00010883860815f230001e4801e08010f300c6e0807c0897a8009c043b900068097993500002081d808013870a54b0819a080473903c67c80cc08004fd00c07c80120800e7100a7c0802869ce1000c6,
  0x8024bb000d44800816d6ec001201d9980028024c4800300802443001a28801408000e30e1c208084080165507e388801e4db64c005401abdc007803466c001e080684d0149a8807203ba2c005e08010fd02cb088230080023b0e9df880062ebb44001011ef8c000803780400300a3d5400d0082920100009c803801aa4c0036080623b000c10802e31eedc00300800133012ccc800208004271e1d30807608007c900e1e4800c4a31e4005408123d3000dec80686d5a94037c7961f400c2081a74700024880be080028d03e61c80fe120a40028008904000c80800b3f00fc708010080ca4b0048f0800e0800b6f150fbc802e1316e8000c0800b2910fe00803e082dabb0002fc806c859d8c0052080260b000a988026080036d02a9f4803c0800823b4b48c801e080155f0bb7d88046080047f017cdc8026080062302b090811a69896c00a00800509004f74801e,
  0xcf358000c49e080007c08081df00bcb8802c080010f316ed0801808001df07fc00802a0bc83c001e08063e9001690807c0800281030468801408028d9012cb0805a089866900002c8004087d26100002480260800aed0097b8801e1dcd7404c87ed96c00040800b8d417bc4803c080187103b1548006859dd0002436274801b6b1f4740032084771700017880ba08018550016fc80400800107080027702a0b5002a08001911c22d0801204b1ec003c0802a2500a8cc81fa0802a8b00440080a0081911100084080560801d9904973c80302cb46c0004080d94f0037448014c0f844001262f66000700801a17027480813808001df12e130804e08001e700d86c803202239000287bc24000320a170400b2080011508002a50502f900680800ae5030f68817808078dd00dea880c00800eb700c6d8801e095018d00000c8050124de4001e6d67e00010080006d083880801a13fcac04de6962700072,
  0x1439f00042ba91540034b8d2140012080033d31a1008002080cb350041a480340272ac00080802be701c81480ca08006d32e61d080800ce5d000a00800d2d001170801a0880b1300012480462435d0021e0800d2b002d6483cc037c4c0046039270002408014b70359b8802a04b924003c03a0d4002608002770f31d080b8080023b0149408024080138b00961880380807eb9001c888058080004f0c52988096080f13d0002348006082666b000120806008140dd0012608042799f1400aa080035908003f1004859003c070f3000540800f7f03e2e8804e0809a4f00085480580801945001f2c802004df9c007e080059f05dda080a208098410018c4801e02602000040801f91000fd8801e489e7c003c05c1cc00780808699002dfc8032085637b0000d0807c1ebaa800f6080326f06bdcc81020806d270006d88042057edc025e08001d33c073881aa0835d8f0003fc80021a78f0009c,
  0x80beb70075a0803a9f2c3400c608059b30083a080720e9dfc007a0ca0e80058080a603000798800c087f3f10000c0808008054e90065c0805208000c50a4f3483d211896800bc41708001b008062210225a0812c08001eb080031d01b179003cd003300042080696b0019e4804c08000c1163c5c803cb1c2c40018025494011a07d2f8002a08025810035c4805c8271f4004e6d89d0005808002d7035700807208001eb19fddc80060800083080009d0ff2d100140804c0d002c38802254480c002c080531d0208048024080008b721f2480b4718b14001c03396c004e08002590163c880440800a49567bc084307d04600012132294047011caa4005804cac400082b41ac003a083d6870000488038027d48001e0804e9b009dcc803a080099b9361688044080a1a5000a00800a11423400660800ef906b820802408078590068e880e00670d80070db73c80014,
  0x800e4b10cb5480421c360800f802cfc8000415e9a001020803eef0007bc811614fd100214292908020044cfd800521a90c4014a174c9002de0392840016aeefe800140825e53000140801808008f508b5508022080adc300054c80e00842d400060855ae3000200802215945c00140804253000ac4802e08098bf0013f8807808006fd0269888054080025f00ca20800208db8400be0800301737520802621b8cc002a08007b5454780802412a868003a080a70f00048c80a2095880019a08bc31700008c86660806bbd017680800608df7ed000044810808005fb0173bc806021149c0004080824900096c803c08093a70012cc805a080246b04ef90803808146b900010080040803263031488803e1f2f34002a08051f701bda8801c0cc15000cc08145bd0009a880089ca348003a0f6aa4003c08002ef0329c4801207b9d800180800a93c5a6a88014,
  0x8000c50800101143b7500180ca8cc003c1eb82c003608000ef080058102f689000c85c8c000a208006b900f3548192056418002c0800fb3010780801004b7e00026074bcc00ba0803c0d00b1e080ea080026902753c82aa080023368b548801408243000288dc000006e08e658b0000448024055604008208001250342d880080389980048053188001211ed840034081316f0006cc8012080025f11b1e8802a080040fb56a1c8062080467b00bff0808208008c30e63dc8096080007f11b140807873581000f008000a704c6508356124d9c03a00805ca700adac81ce0800805002748802a08001c100a4f48026100003b080006d05d0c9001665462400440d507c002408006fb00dcac80040801475000fcc80022eeec00028080601100b730800e08006ad1fe7dc80241e96340018440eac003608001c97f6f308010118770002a1b51fc0026680e9000421c48940028,
  0x4c398000c0080020b013b00835a87de24004201ff380054080069d7f91a08006080cbff00129c800e2342f800a20803f5f03b18c800a3625e0001408160b1000f28803416df70001a080028100b04480540800b8900cd0c80300f6a540066218a38001207f10c00220ceee000363cc21c007e08002a120a948808c085691b0000e08090080017b084700800c2d971802dc0801549014ad0831808d500003008022750030a080420d1df4007808121a5002a7c804806e7bc000408004a300f93c801a080393d0038e0800a0eec8c002a03d9f800560968cc000c0802d3b00be6480dc0b7b4c01207f3d4c002ad4bae800121b4a3400420801b910a9a40804208000e312096c8018080061109c24c81a0083b4df00044c81f8080250100a7fc802e080001108000e5135601003c8158080048030678004808ac1800380802fdb0033688046,
  0x8000e901c1b8802408000c5226b00807e70d124000e082501500063880160800dbd024144801408000f1b427c4805a0800b8d0186a080a28d3584029e039d2000960800aed001b5480202c4a9c0004081be1100009c8018088244500006c800c08007db02412c803c20145c0008212c74001e08001c108d260808a08033070774ac8124274efc00c045177c01d4081272100020481ec080ad5f005994802608008dd00413880760800035080018d09458500327b0ef8004602c0c400263705b0000603a18c00400812445000f2480320805dfd01bd6080060fe2840042081b5003f49e782800e60417f4000c07b31400428b1b40000a29ebcc00080822fb1000ddc8046080009708008e901a191015889fc2002380803571005190803c083795700061880020800e350298cc80d8080064d03829c80c04baec400fa08004c7050af08018a10ee0001e0800257937f148072,
  0x34ae2c00620731980264080100300fd7081420800eed0010d4805c86727400100d96d400080d4324001608000e90108d880b6082dbe10009dc80760809b2700546080300800223008c40804808413d10000f0800801fa60006008023630783a081e6080545500242c8172082410011c08001c1034798801206640c0058889f14002c24baac004e08051d3000490800a0800083080047f01c77d0032071d380034080f25f0002708096855384001808010f303b0f480ae0801633005bf8805c035960011807f7d001169fc8a4001208002870087a080b40b25e800a8080033b00e3d880100800115582d088006af260c003c080089b0026ac8054080539f03012c801e186ea00044420ad8012a08000951fb7748260037f84019c498c8400f2047ff800421b158c00781e1f24005e02e278001a08452e90000c4804204d480001c,
  0x5dd318005e08025730014c4808c0800883007cfc822208007270036e083d2222b0c00c008065c500163c80be0d4ac000c608008c34b8004803c08002ab0334ec802474f67c006805e7240016080c8930012a880600800ad9223d28803c08053410003c08078080004705c490806e2e7804003a08003a108004a300738100140801ea10009588016080193100da348090080854f00054c804e080011906be5080a80800101698160800808003b3006bf0803484514800203a3318000a0e6364005c08027a7002bb4804608046d50015f08030080006d080042503aef1001a0800869006b14802a0801f97002878806c4da9700234be017805a608030d700093481064650f00030080004708e0b08054080e869006228800808000170c4888800a080003d0c2fc480260805c47015da8802e08066310012e4800805350400160ded8000440806b0f0002388064080010d067a1080060800611012774805408002b301cddc8024081577b0000cc800c,
  0x800d3f0d57d8800608001990eb604804008004e1005cac803208064c7019b08803a08016ed0019748032479450047e0800251107c7c82cc059534007e0bcba000060802b6f035854800a080668b001e00803602784c007e08000a703dba880300944e800ea0800f2901389c808c0bedb4007002acfc001e5522d0003227767c00640801d53014db48090080006d08002950682450038cb2e1c007e0800be90034588048d7c818004e080052917983c801e4142900052080ce6500530482d606dd40020a08002e3024c84814402426400f810045c013276f6f0004608047390098ac80140800f17101d948018080552b00691c800c0800463085ce480540808ba90004648028081cab3000084800210000c74953b88048080c03b000b98800a08007e1069bac805c103d24004608003b90234f0806203439c00be08004d501c3508020146ed000245665a800160daf940002,
  0x1fad94000426bc4400720307200024080025708005e70066190072187b9c00322bfc10006c0d98c800520800265051d8c802a0800107c59d00802c08002d76c5a38802435afe00024041ac80052370d9402400815ad900033c837208001853e53508036080017b061e6c8026082f30300060880280800ab500fc188066cafa340168080041b6bfd0c80f002cbd4005608004eb0f3160809608015170020bc80124f99700022096202300000c802408125a1000984804a2bc9f0000c40bfe8003608e725100001c803608000a305288080480806ddb0004d08088068e2001ac08026c30007d8807217770c02380ae9fc005008017d50038cc801e08029c30c13b880461d67e4000808294850002d480160801ab10089d080540801e0b123e888014a4fa40004e08009350e1ddc8096081744f0026188034020370005a428e2c001e070b600006b85b64000e,
  0x81576d000198801a08058a3000344801051972c006e080f40900276881181caa7801940a71fc700001080280eaf0000201cdcc000b208032f9081a14805a0807ebb004c388014080264b042880801008010bb4d3e20801818fff00020080254f028550802842ac20001255d2a4002c4e4a9c001e0dfeb8002a08003d17399948012080cbd5002c90801004c8f000c2081034500020c801c100001339eacc801208000b508000ef01f41100b4080a49b00031880140a32e000220802d8900192c80420808f800c20803b59003344801008001f301f8cc80a20800923045510825a1a749c05f20223680018dcaad800500b09fa1000008801804c358003a0803f7900468c802094c48c000a08012230f55b080200809c2b000170804e0800233080047f00a28d00a808072c700319c8102080030119f5e0805208fabb900003c80180f6f84001e080be93002610800e2c7574004808036ad06064480cc,
  0x5842a800283fb5c800260806b390004e480160838b1900024080ae081275b003cfc80200894d0500008c8046080899500106881406d292800cc081cf8d00020080361324cc004c08016330024e480060800dc704d2b080fe2bf31c004c084bca100003c81d42c57dc04bc08004ebb1b6c4c05a08048a10007f8800202f0fc003a04353000180317a0003c0800cbb0b59f8807e0801c4f0dbb64801208007bb03d2a8801e2753ac000208018ad00c5f8800c080035902dd90805a081505f00022c828c5d42cc00680f3b6c00060801073003428800a082239f000bac801a080357d000500800c082238b00015880120800f0b4d5594801805593c002808000d305199c80ce08007f701af6880848d5f60000a08002f90f3024800808021fb0670ac801c0ac194002a0800e1d003390802a1567d4007a17dbc801320967e404e488d4240012024a68002a0801511000bdc8096,
  0x800e350048c0806c08000c507a98880ce0274f4041208000c108003f102203901766b8a84000608019c70028f08034080001d0cb658807a1901b4002e080590301033880140800377211b5080280800493011d00804e086f6d9000024805c0814b87000eec8016931f8000600fe7c000d4083030d000118801e080aed10001f480526c118800aa0801f4b00482c804e7f28f80004515ac0000e06898c002a080a5dd0002308054157b28007e490c64000c080138100f12480c40808893000c3c800608376570001808036081eb5f0018fc80c0084a5310000b480c8038b1c0552080169f008920804c06a7880002080b50f0033f4801e5b7cc8006408037c9065040801e082326d0012fc806c0271a4006e08000c5043e50805e17b79400025ee91002b60325ec00060803a2700fdc8801e0ae8ac00380800a7501372c8018080286700a87c801008005f3014244801201e2280038,
  0x808245000bec80b29d657800301000223006978805c08da81f00008080700800529003d20809c080729500d188804e0800443031cbc800608003e56c9840808608002f5005c7480fa082c0c300024082640804c990009d8836e0800935273ba4813c0802441004f44801a080179b1a58b0803402f2c8001a081f8cd0008448016080325900412880b47f47c000444ff20800180d4518001e1613d400247bc95c00463fd968000c3706e0008c14b3d80112080085f2a6d8c80e6083398025c08000fb080038b01d521004a08583fd000044802e7e6f9000480800d2d039120801203fb34000e2940e0002e08001eb00be4480180800e7d0056ac800c080025f120d5c800e1b71e000242a6e38000608095090055b480a80eb18c002a0800265559628804608477d300003c82f00800f595226f4801e080015109d880801e028904001e0800b032c1ad8810204301c001c05ab340006,
  0x80062f014874802a08009a3005a9080124ff4f4004208004eb0061c880360800cf71e31148012035d1800500866a97000028842c072340031c08026ef038e38800608001bb0a779c80780800427015054802612c4c0004608064f70008c4804808057af000dd4800203536000b203f8f4001251cee800aa18f9ec007208005d1005660800a0800e1d52566c801e753b700020090a57b000010804c08001250138a880080800aab00a798804602b0a4003e055be000be07b87c008c071764000c0801f6714e874804834369400040802ae30019a4803808005ad004a8c806a15f5b800c00804e85001ae8824e629a2c024c0800eb700bd748334080067f08280c80620801a2d06f758800a08012b934f374805a080e1cb0005d08002080064da6520c80221196e80044081a9f90012e080160b36ac0086080205f022d38804c08000bf080018d0b6371003202a0ac004004c8e40038,
  0x8002b300c93c8006341568004208718430000b480a8082b5490004d48006280308003208006f1007dbc805801cac4011a244a4003c001c2c0001408135a90000f88108116618001608000a701719c80c013137c001a080018d00a648803608007bb008dec801c02565c005408022b70428348006080ca93005cd0806238e17400240800b6504e79c803c212684001208165ef000148804208000a78296248034081af5300029480780800a6f67b54c82fcd44afc0006273a58001e0805f35000d34807009e7240078080247900e7fc80200a1bf4020408004eb01c804821008268ab00025c800424024c00a207f5d8009c08003b902fa30816a8b344400b20804b59003c78802a1c22dc00620800083080010702c601402808006b9003570805002fb700070080015b012c908116088679d0000dc80f00641cc001247440000240805aa30008d8801e0307cc001c,
  0xd0a074005830891c00061ab290005c0802f6f000e38801c080114702a00084d04b7c600130080007f080037102c401004e0e87ac002604d738001e0800a8b2b8fa4802a0800e17078b08803c083a1b90000b0804c121188002408000c10ffc9080140802881000ec8801023773800900801a5104d868805077f5a80046154c740074082875100024480280806f83000474801808039bf00957c804ad467e0001691b23400780320dc013a080059500437081440cbd0802dc08007db00e6f0802808040eb003480802c080158f007b088010c36a68005c081412f0000d080103c3c9001b008005bf003ed080c601f1c4003808001010f7514823a01b8e0000a08004eb008f4c80780cb0c40030d13994003240cdc8000c6ec38000400800b5700450080240a6e48004428cc90001208d57f7000014804608000b335b380806e7c987c0058,
  0x8000711068f880d60807aed00093c80de080151700438080cc4db8a800380800133394b0880280801aad0c04688032aeeb24001c033564005608034e103b8608004080125f03d938805621d96c006004c144001c1cf29c00684cb44c0016080013d08001c100b4a90074806bf0001c724ed800020811d4f0018ec80280805d4f003ffc80500800fef006d9c801c1ff9ec00d40835cc003608069c1001d6880540c46100084046d98027008001c903b46884b408002650404a0805012784000060578e4000408001c100d65c804208001eb028728801218dc8c001e0800209080061f009bb900420800d1f0c408c80144ee0fc005e0805b49000ae08002080458f000d7c8180088abd70000448040085448b0002dc807802b59c001e0801db3071f10800c56e51800686096880010080c8e7003f18804a3a54b400ba080138100452080880802e3903bb50812e084773b0000bc8084,
  0x33ffc002a0828b5500016881680800b6f1b4608802c0805f65000e00806c783a88010008004cd077ce8811008000bf77fee880586c4db8071c080283f013ea08010080130d0a1a0080300809275000ba080600800a3d049ce08050089703300004080540803835000458801c3af02000080321b000340806fbb002c88801e0803bb700fd5c807a07ade800100836b71000678800e1d3c5c006a01ac28002c0800b890c3a108012080011b017e6c80a202afc80070053118001e080364d0005348024039f6c0054080a23100420c80680800a6115f26c809a3683e8002a05c52c001e0f34380068080425305130880180802ec3000e0882820d2754029e0bfc28026cd507d0000404cc6800500800277169e3880160d659c002c4eb99c00104138a4006641fda80014057190001ccd0de8000e02666c00460803eef01d0708014,
  0x786b8045a086632900005483440800d550123f480180836e71000074801c080025908003350174cd001a080904f001840800c0802bcd0275388034080009513e3c080060806899017f4c80360801e070311e8801e0802a6b0009b4806cbe82dc0102d8e1f0001833fc00001a080129700778c80100230ac000e024cd0007e03304c000a08005fb313680801a19bf2c007808cc289000014800c01e64400a2080006d41e000803008bb1f900002080c40a8f7802ac3407400020034880046e0805b79002a1480a608005113b9b988026080202d0007f480120853d53000208801e0827c9b0006a4807608004ff8a1a40803c080019908001a50fa129000c07ca1000628ecfac0054085216300007480480800fe91cfe1480360803623039a18800c0800175103510801e080081503fa0c8048080065b8383b4802e080094d00325880a20381e4003e0613b80016081cbe3000204805a081091b0001088006080010f00d6748030,
  0x8004eb0036548056094c06b0000108054081ef6b00021880420804d2f0014e48006080b33f000398801221bf3c0046080d235001968804821955800200807d1b00f54880dc042e4000300800dd304e2a08030080001108000b52abb810020080029507c24080a80805dd3025ed080181c334003cc0800aed6123c8801c1949d0001e0800cbb646764809201b250001608020890d5714804e08033c1001cc8801a0201a40078080239500360480180800d211cfc1c83ee080029503ac9880b07a415800121bb95c0010086034f00009c80062802a8000c080045d10bbd080b00800bdd06fad0802e1815cc0026aa1ef800460807861014ea4805a0960180008080378d008cc8804e107d14006a02e72800382f6a98001290fbcc005208001af0926d0801408000a76dd698804e0803d9100e4ec80340851d6700030c807219b840002c08087c7001df8816c08002e300ed90806e08000ef0415c4804e,
  0x7757e800c82cf7280094080005308003cb0a2c0100300e7ae000f20811da10012c48154719a0c00422b48b0004a0801bd7028e2c806408151bd0002c480560a57b8001608000d305229c80720801d950ff138809c080067f51234081080809fc10057f08176080011501ae0480ae031ac801ae080116f0049ec800c9bccf4006c080062b01c17c802008006078f6ad480069e2ff000b4061f5800360e89fc0100b4d05c01b2c82d6801360803c53000f54804408017770020a4804e080cca70010b880b817e158009232864c001c0328bc000202a5f80040080095f0018488038024fb80030740c68004606a92c002a080013d1caef881da01a9ac02c4257c94000c080d6d900033c800e080259d0029f880061e59a4009609b2521000020802e0dfd0400200803541000c4c8076080030100e178811c08017b917d76080a61737fc033c,
  0x80013d05a7cc803629022800f01edec800ca0801cb5006cfc8188080568f00491c81ba0800f6703384081bc08076b700b0588050025ce8003455e24003ba16fa640006044ac00062080187f0e705c80460820b690000908084180c18000e08256310003dc807217a08800480bfe780096080228501b22480042c111400060837bd70000788002080009d0c8734800c01d29c005a0800b6f1c53e88010019ed801021ef35400140803cd106286480360809f000a608009f50117e4804a080156708b73080ca082557300006c81ee0800469c40fc08042080044f02b7a4803a080062f02491880208604b800420801393000e24812c0897ec0292036e580038364c180018080260b0010d8801e150a6c004201f8e80058092131b000018802a16629c009c03906c001e08010e70ace9080ea081e0e90012e4800862e82c004808016db06835c8082,
  0x8029bf086394802c0a96fc00120822f25000df0804646a16c02ba0806b8900145081803345d00010081087d000e10803e080e189001034801c080d9f7005514800816211c002e802fb00090153ed0000608165130015e48090146904002a7ce390002008174c500065080ca080892d0004bc803611fbb000660802fed08e38c808c082865d00008c80a00800f4f06140480c2080125f018c08805a0801feb16981c801824338c008208001c1023d60c1380248100020388a50015a0252e4039c08139970000fc8038080472f001634804608007370054a8809008005a7011b38805c08ec700012a67cbc00a6080177709c300801804b750003808150a30002e0802e114e0400420802ce3004380803c08000c508001cf052a59400201cd44003408000a70569c4800e070780002a0801591015f04800c0802077015994803c0800e2f06810480ac0d8384001a080413b00b3b08036,
  0xf35f0000c0801c730041c880120d31d400180aa5240084080132d3f08e48040080019906173480380808153005c74807e0802831001130801e6140540076534d08004861bf48000e0804297050ef48024256dcc003007224400040801ee3098b44801215ee38006234108c00060c8a580042068e0c003a2a420000180bee30003e081af8d000bbc802202c85004340804451002518801254238c000a01d7f0003c0800cf104cbd880443b9c50017204059c003029c18400183b9a6c003e0f03800010269b20006208019a900dc9c80220823641000a08807a1568fc0112145a40013a0847fd500022c8048120c5c00460801ae30008d0801808000df1a358080c001fe00005073096000400810b55001ce0803c13a1180032080011b5b7a7c81a2099240030808012df037d308052,
  0x8014b128efd88012080026500858cc03606e50800620989311000014805815441c001850e40400121f30b0007202becc00e6088630b00010080760801a350078fc866816b85c001cbbf56c003e08050d50015d0804c08975df0000488018080e4c700010880c61a4b7c00443368bc001e0c09f80010212808001a4e43dc001c0800de700c14480422b417800180802ce90b1e58800e0209bc0042080222b00eae8806a02175c005a13e2100012084606f00006c806e020230000612f49c009c080f58d0004dc80220ceb380054080033b005a6080321ee80c000608304870005908016093e04001e081ef3d00034880180800d012c5ff880ba0805b67006414803c05b0a40276080059fc70b0085044a8728001208075d901503c807a088e7f50000e08018ce09300042a80fbc0006080010702d820808410a3180024,
  0x3d26c00600a5b3400320800083080009d1e24810292080e257003d8c85162c8a10001808004a91d40008006080065302481c8080080119b00ac7c800c3c8cd4005a08039eb00149880300802eb7000b08802408081bb00448080c408001eb0120788096397f5c003004f53c0024087ba5100005481101ce74c000c69d2ec00c6080021d00b720809a080b819004674803208029a7000968805e6dc2b4008407515c005010000ef03604c805a08bd3000340803a1506f468807a081081100016480220803c35002d30804a088834b0000448222080924100ec38802a080101f07d6a480dc080023930a1c48012a2fca8004a01e2fc006608e6d4100003880647c6620000e08017e902333c80040802e25007a4c80b008056f30181c4802a080188f221d9880181dd358000433ee50001e080118d046b9c80240b9124009210aba800b46629c0008408527ad000068802e080264b007f8c802a,
  0x80d103000188800c0802bfd049070801e64f6f4001e33a56800d201f7d40028020b5c011a0825e9b00009080629195ec0012080cf4d00326880c4080016f03d9e0801258e6cc00564014d00070082aedd0000f0800808007731d8ca0804c08133f70003a8801a0836a570001048058080dae9000a2c800222af6000641540c8003e01ccc4002a252c3800eaaa1634025e08068ef005f1885560ddf04002c0d5e14006a08004431e1860801808bbd6b0000908038080da71008200806c0ad88a5000008805e1bb8bc008a08003ad279138800ea752dc0004086aba10000248072279bd000380829339000b20800ac50154002408000d30b22e48054025e240002080107301a3d8801608007e1010e248042270048008c470e100090090a2a500001080346a714800125c29740012080c1810003c08030100003b5bfda0800e08069e30028ac8010,
  0x800abd0134fc802a08009f7021668803a08042e3009984802008001df00a15c802408008dd01464480700803dc90015548066080040705d780804e08030a30006cc8048080035924c24c80c60811227000ac8808a13401c000c02943c0158080152b0014bc804c0809fc700326480e008008bd0125bc809c097ff4022851338c042603e9c0003a08276b3000114801a0813ddb000c2880220d9fd4008c1375240016d0053000260827343000f348010058e0c0072080005308000670e0041000c0802581003348801e687774003208005173a85a88006080065b07c934800c63eb64004208008f50022a0800401f848002a08007c902b80c804408058c700a4d481ea08003558a31c8801a0865acb00005c8154112b0c00de0800209080023b00d8910054035da8001208118510015b481ec0800d79040df484ac1ead84002808001a32298cc802c03766c00360800067080037304d781001e0956e0b00002c80100813af500063c800e,
  0x20d74000c080b2c700b914807208001f708e60080060f634c00485677cc001c0dc10402c031cb2c0288080335b00055c809619baf0000605a0ec000c080090703b4d4801e1b62500028c9e6400030084dafb0000608018332fd000a25392a4002601a7a0002e538efc00ae093fd800e40801567002b208008036550003c080045d0273b880881e5e98002c02fa7000889de1e00078c6b67000540939f0f00001882f4088d2fb000060842c0800d0f01f2d8800208084910031e4807e0f395800a808009e30035d8802a044c8c004e0db838001808002d70063e8802a0800cb501220c8010144aec00020800a630020e0802e0812671000fe4802a1009500026335ee4000a0803b23003e7080240801c81023bc880260d582400120803aa9000938808402333000520803445016d3480060814f810009608032,
  0x228080190080009508000a7670369004a0ba2e770000048036bab948005403332000280800107484650800c01f1b8006e15bc8c003cd3cfdc007208000d37902408024089413900005880400800373005f58802c08d3945000020803c08002dd1df168807603125401b608c66bb0000308014080078b0fc53880280ba0780068080930b001f88802808042dd03b6e8803e02ab8c01540b76540312060810029408000710800161062a4900b4080069d055aa0800202f5dc000a0740e8009e561ae40046080457d03b100800e031a2c00122b25c0000a23055c0002021838001e08008db1012b4801e080e7c5001d9080420264bc00520800265008fb880140878d3300002080425705b4003cd687f400660800d21004678801884bf68004e0253fc000a08033b9001098803e080d1c3004e2c801c083166300014480fc0804787005484801e08071d101c7d0822a,
  0x85a00d00005480360800a39001da0804809687000129f227400680800191560b4c8006615230002a0822327000a3c804e969460008e24fcfc0048160f5c00960800dab02b6988002080793900054480120810f330008e080ee30c21c015e061d78057601e434000408000ad021054802a66078000060805fa10022ec8054080790700a20c80141d199400dc04c58400240803161007b84812c1a10e4004a108ed8005e07e51c002c042b9c006008b1f2900005c806004bcd4001e028f88007c08e63e9000030803e47d9d4000a080006b1a1c60802a2b2f240006153300000c080fc430029b880720800f7f0e670c803882038401265a666800720800f4d1107ac80400800259043494808a081321f0002d086f26a95c400220417780026025b340004763074001e08001af08002930122590018ccbce80020,
  0x80115f001ed0804008012312e605080140801877017b5880b4080039700efc080300801de10155e080040a25880006080040fa4ec8c8032080066527a678809008014e7027f68804c050550005c316858000a080109d0058a4802a05781001b20e7334007e0801a7b00241081d20806a93005d8480680ec10400d208059990056a8840265d9d40084080139d03f4fc80be01df7000320808c17001e2c803a08000710d2168807808009a9161c2880140808d79000aa0805204ac340014091e03d000044800a08047cb029640801252128c002a08000f1080021d03ad8900120802135004d1c800e08011a1001a08803a0804fff0027fc804204e9f0002a080025905ee848036080207d00cff0807e080068308b95c849402869c00420feeb8003c0806377013b10802211ab04004408392b10002e48066151d1800129da594000a04dee000a40801cf3000f6880b20be50c0134062c140040,
  0x80cef5000780804a08002958999a480184a4cf4000a08296a70002b8803e08059bd00710c80820a9d5800c836350801ea080cc2b007d64800cb5fdf400440800287010cfc80281afcac002c08086d10002d481320802089008f4883cc080238f039c80800a08020ed01a8bc801e081d74100009080300801dc5000c308020080027700865080ee080065b8eb08480e00464b400a60809a4b001338804e029c94009659ade00002080096b1a00cc807c57e66400269716d8002a08bd8c001c0806c73000b64801201bdc8002008084ef01251880525563a400ec0803cc70004c4817e0800dc9033f30805a05154c04800806e1700068480322191180024048cb0002802148000360234b400900801a890b649c80020e2e5000280800a7500816080720801fb5018414801a023668000c2e8850006008036bb0184f0809602d0c4002a080085f1a49b08030,
  0x108164003c8884340058080170f00141c8014080044f048c0480d60800a8172f18081b80803d6f03209080be08026ad004c1480f6036ac801ec0800097080049307bed1000e44b77400900810a8300126483c6276ef8000408001850e5200803c0800359115f6880c8086395500006880160828093000b04808601d0c000603052000034b7fa68001403d2d0002ebaedcc001408062db00211c8034080042505a12c803c25f5e400080edf4c00161f7d90006808023ef00bf00801e0813811002fa4804608095ad000558838c07f22002ec0800101745428800c23bd70001207a9f4003208e2ed900002880ee0800a990e6c7c802a0803463000f7880de01b8c401ce08511a9000120801425c4a80018069db80006a28aac00240800f25030ee4801e08161830007a8802a08008cb2164dc801008a1c8f00008480020800edb2dd3408064a94ef80036020d240006,
  0x80083f4a3c74800c080232700586c8094080195100a62c82fa20dbe801b808047870005d88052040a04006c083006d00006c806008373c01fe0a3230006e04f46c00180454cc003c0800515003154803a718068001e1cd004000208004eb1a97988088440478000e0c5a189000004801c078c6c002c0804c610008e480240800083117c04802a080624b0027a0803c0d7878000c080006103d0f0803601f20401cc2042f400660800199c8c5808026022fdc0090466564006c293344001608000df1606b080060800095080028707b32500d4098864017e13b12002e206bcc4012608001df04a4f0c014080ff7f0000f880180801b91023428800c0805c0f007b2080120914b400180800c9501681c801c0801c33036aec80140800e4b00c9f48096080000d08002e76d600100221edca4000e169e200070080015112444080900813a03000de08050196f000042,
  0x22225c01f8080017f037e448190080c1c300014480260800611b83c78802e08038ff0005ac802c05ce34001c081395100012c800c0a7dfc00064cfea80072080219502ab4c802408bc5c005a0801499273d68801e06a35c00ae624090000808008e904c040801c0802501080028807a07d30c006601dae8006c081841500037082dc0801a350039888282080ca0900900480220c0f90001801fd400060080020b0ae0008020080134902404080dc058728004e080157f000f54801a032cd8002808022e5019d5880360498fc0072080041b025cf8803845d0d801d80800c830f2b98801217349c0002bcac50003404eca8000c08023b112c210804e284acc003008000f1080032b081aed004e7e9f18001a08001855f2a9c80540577f40186096acb30000108018080023b02bbe080520896b39000024802c134e3c00ca082b900102316d940020,
  0x14ff68002a02e1e4002a0b00f0004e0e28c401fec700d80198080bb8012608160a900020c8076080040f021b10801405f488001c0803127000750804a03a4d400162398b0004408091f10121588370081556f002dd88006432564002a0809d01004f388018080043f5f18b8800827c27800520804d0500447c801401bb44000408031a90095f4805aa0272000183bab70002a37ffbc0168080037701bb1c81dc0803445002ddc804e08044d70005688006080d43b00511481aa2d4ee8005209a71a900000c80620800be9007df0817e0803b2d001a4c805c0800de501690c809604da500010052530003c080096b073cf8801208095090001ec804a0800529011c808034080010700ec2880a40a6ea39000010827a01b264001a0880a800462c5b24007202380800240800ceb0750f0807e03075c0030030d14009825110400d8,
  0x800dc9535114800a402ed0004eb565e400203f1d8400240b8fdc0084080f51700157c805404ffe4000a080078d0488e880120c93fc001e2eab3800b406cea000500ad080005808219eb0000f0806808083ed00d100802e08000e908001cf011bd500020800dd34d1c20807e2399a400420dde60004e19dfec004e0800029080058f0597b9001c086c2ed0001508084080017b2134c8802608011690010ac80c0042d4c04140605ec02d4080a24d0003cc80560800bcb0017608006093468700001480820800265006f908020d546900010030d50004202601c002408010513378cc801e0801087016ff88048086a2e90000a8812c5abd000084080095909cfa88092080055d8ee98c800c0fbaec0034047064001e06a45800180800bb914a4f880020800515004934803ac07b30000e08979f300001c8042084005d000110808808086e901254080440803bf50016d88060,
  0x8013371ed638802c0800cb9007d20803a080788b0023ac80480800b1b00dbfc81b22d81c8000a08004c119d01c805044b564005e06d1e8000608000617443b48038082ad1f000c0480061592800040472800008c0802ec10009e8803608012370045dc804608001c90db870806608004e105d69c81b207f340026a25b84401c008d136b00003c817c0801b47006dc4805208008c30192908024334e480078080a52900067880320bee04005a085e657000080800a01c914001e080007f08000c509333100c00848c2f0000f0804e080fd19001854809635cb9800480803c01060a688048083e9ed00013880260811be70001cc806408001f702ee3c8014082101900107c80481538d4002409703c00240805c75000efc804608018ad0046e080f808004d51ba4508078080015b10ab0080761962fc00bc2bc78400520804d590144d8856c0978b6b000020814203d7ac000e0801c7300bd80802e17febc0020,
  0x1331d0001a4f901c008208013af028f98800608000c1024a2c803c0941c400540807af500e154804a178828004c08804b5000060801a0800c11091b7c80760800d1312a500804808002830fc210802c155668005a08002410800883006c4d00d0082fd3500066c830808002ab89d164815a0aef00020c0800dab17a7d880700acf08002c0801d6300af7080d80800565019a00801c2098080036080024100ba6c800c080075100cffc80240295a4001e6a4640000c1dd3480002080245f099fdc80d80e275c0034080001d1408ec803e1e9530000688bc4c001c0222b401e202ac8801da0801fa50ab05c80880bcafc000e2a4d680036236ccc005e08000e311a00080380807eeb0017b08088080011514b980817008005812181e084a20801d41051e94800c08013c3000ec480d2080002b05e560800e14a82c003c080046300a13c802493b6ec0016089e5ab0000488030,
  0x8002933116a0803c039768007e080001f86d12c80380801f0d025204802208c4a8005c08000170800047adbc410192552914015a0a3a8800b6db4e94002298a9d80014071870005a16156400460800a990ba5108080357070020a0b268401b44d9acc00686d1dc40058080296905eb9c8006028458002009390150000288004080008b08000c5a0f201018c080074b015b5880080877f4d0001a880780800593ceb86880040800089023760803808010253237b0809a2fea9400020721a8004c10bc60009808002413a99308684d16b180036080050ba0264c805e0800be900edc0801e08001f702b74c801a08053f5000dd08024bf55b800ac080033b05133080086de3e0001e0800bcb1dd4f480a0080363701aff4800c08e1d270000248032082c671000068804c0808939000990803ccf7c38002a08105a1001be4801e080007f080061f02bcc9002a08001df03189c803c08004cd43872c8006,
  0x8051470072148028080f6350008c4813a0accc000c008008511a3e4080100801c81009ba0800c0e2c6800120801a2106e4248086080007f14d93880460e754c000608026b301644080080587900010080003d080024b103231004a1333c400422c35e800e20800095080019106165d01760b462e50000088024080002b055f008040080015b514080806008003370092408044080503f000418802a189d7c00820802db30041a080a80800833d72ef0857e08000951ac09c800a08463d5000180801a08003b301165c8028080023307911c8002d479b8003a08065a10033cc807a08000c70131b080a0080056500cb1080266d8c4c00fa042f90000e90f8b4001e08012fd016ca8805a0d841c00460cc1680012081157f000324802008009a36ff05c8042080109d009470801603f7bc003e080045d0211e8800a041814006203d03000fa080007f37f92c809608000ad0344108138080004f08003b3087481002c0a19ce90000088004,
  0x3ecc8001208933fb000104801808bcdc002e08008e919e1c8801408000a308001e7019f010064080001f7b8bf8802602368c00a003d5fc00200ec414006c0a9d5c014e080b467004f688168081317100013880e608018c7000af4804e1f6e4000780802c390005f0803026d070011e03114c015008111e900012c80980802ff500112c80842ff024007ca2a6a40032080a02100ce00801008022250bc2e0801241358c00081dfe84003c157534001661bd98000209109b100004c80a8080c911002564810208466ed000050800a0835cad0004ec80aa080b2b7006ba8818608030230131b4805a0801d7b037a788228081bdc1000f6880280329b8004e01cfd40018080a07900ad948030026cf4003208017410a196880a601c1f400381bffdc00100803c8901c32c8048475104004ea06b30002a7dd36c007808068ed0055d4821c08044d701b0848128,
  0xdcb68001ec4bf1c0072080025133318880042f9c1000480802195002ee0805a080454100047480666d6020016e08004430d50cc834808007cd00273c832c080064d0935bc8046080125f0d8090805c8f40e800484374c8005e08002334be85c811a2ac0d8000208002690d81ac80280eec74001e5ca588003e14fad40018895f84001620000053a2d5080200803bc30005b0803008027ef0299f08066080c6550002d4800a01bc9000140df5380006080010f080028300e03d00640801feb00f93c802008006850260fc8012080006b090bb0802208249710011f4803008176f5000a8c800e0800bfb006e908006039bfc00d0080ecd700075c82c008052c30031f483dc025a1c00c00a60bc00080800d4f021494803007ccac005e08009ef0ffe4080120801ae30097a480120ddc58007a0816b7d00247c801208067df00f5e080102559c0008a0800b6f0239f480605d6b4c004a,
  0x38e44003e03a520023a6bae2c00580800a6f01cb6c86d80800a7502709c803c0802501000b04800c14cd24001eb69c4000020fc85c000a081aa110000a8800e080017b1a69e48004080108500f4bc804809ddba100000c80361018f80096080062b12d6748054040be4001a080099b0e9f00804608e1cd1000024800c02547c0008021104002a08010033d7408805a08074b701241c802a080672700b9b08030080154900a4b080d05578b00038273280018008023030aa080805e080993b0002c488161da6d80006080201b002fac800c7623fc001803eb1400060800d2d87f528803c080bc1d0012c0800e1e85c40030080051b013624802a081b2a500029080280800e2700cf6080a418dad80010080fe5f00178880320c99b9500000480040802285000f24802011060c005e0859617000210805608dc8b3000014809408003e503a374800e080002b07106080941a15580050,
  0x38d6e0002a08015f7001e2c80904ebe9400fa081c26700010883f6080045d0bc2a4802a0801d89007068807e080351d0006cc80140800623003124803c19774c00120508d8001009929cb000018803008000e30322388002080ca07000284807e08000473ada6880043c01b0006c081234d0007388044080bb2d0034d08012081231f0004f480180800be1728dd4800608029a701dc30803401e25802060800923008b3c801801d6e40024462334003608079cf00f2d88012093575d0000148102080dcc7006070808e17802c017608004e101346885620801ca5041004809c41fea4000605a2a000080800b1b04201080480801733003f40800608016d300553c800408000df36d68c804a023a380016093f6c003608008270183008080080004304fa00803c0f50f80024080bc3b000440804801e7d00070080f9a3000150800c080217d0034c8804a080113900228480040ed90c0012080609d01f7e8804e,
  0x800aed2cc4b48062080c18d000a9080540818427000e98801c08238fd0002d0803008000b358d910809c08004c1027a988060085fac1000078804808000fb08001cf01cd59008a080089b008c64803e0acac802b80aa9c803b80a5168001e080037708a084804a080020908d878801277daac000608030fd0216f880460800fad00143480244eacd40072080056502a84082040ef86800e408078d9002b50804233684c0018080406d00f63c80060800095056550800e080d9b50001e4808212b610006e08031610124cc802a09c76000120808cad0003a4801619431000380244a0007c3318a8010a0d00ac00180802da100367c801808048cd00059c8066080f20f000488801808083b9005ab8818c0519a0018408fa64b000048809004b3780026080056500d304806c0be8883000004800602586800180636880124376770003601ad0c000e09f6bf10000088040025cc80014,
  0x80094f3cd2fc800c080019903c65480120800a85001920802c0805c51001e08806c0859e3d0000508354217ad8048a066504001408ed0c001208006bb0fcc68805a687424002eac3e4800900800c4100af08803c08000b308000c7667f81002054f2c000227c58f4003c231474001a08111df0044f08094083d7ef00010880060808a8500026480382bd6d4002423a6040034082f3e900006c80f0098cd9900000c808c08007c918eb04801e08c6c3b000068800a080059f0e1d7480023da1700010020a300018080060700e520804408004810164c8802a0800f430a2fd48088080094d004fec80c60800bf50121c88092087a5e100014c817802a33c019a28b220021c080263f019e8882dc0e2f70004e0800283078f14801e08005b3004718800c0d6340000c082380f0012c880220800fb300acd4800c08006a10077c48012024fa8002aa87e9c008a080224f000e40801808003fb00beb0804e,
  0x8002cf02fe8c800e080244d000a5880cc080440b0177e081d40a6fb801860800ce5002ecc804608003c70050a08002054acc0024080924700136c80166f0018002a2db13c000c02bc740042080b9ef00ade8802a01c1dc005a080011505ed1080080800043050aa0801c07aad8002a1e1a0400980bde440052080010709a980804a038ec4013008013c323c21482b4087ebb900003481180800b039614c482f6173828001cad3e50001e08091c900ce7c801208021af00dfb0812608376d300045c80123000003d80400801e03b394003c04b1a4009e894370002a14675c00820800de7002aa880960800c9d001c5c8020080025f3b0ecc800c034064002e11d168000e51bcbc0042080132717bb28801e08008ef1b493c80280800a6739858c809e078970004852e220005e0800409056eec80c8086343100019480300800e710014ec801c787fbc0030,
  0x3974ac00081e57c4002e595d70020408003f10fd45882601386c8000c080071300cad08040054630001e08001191b087c800e0801db300305880040800185d40a90808408001b700b418800601b33c004e0803ebf000de0814a0a5891100000c802a08003fd09df08800e38150c00640801327013e2480140801a05001d14804e08000e931d590803c146008005a08003ad00b1ec802403c854001008007ed0860ac802c6a4c2c00840801e13099bec80220f48d80078080277f0006d882540800c311e85c080480804541001550820e0f153c00ba08070570007e0822e08de0430000248006096c18001a02f3240028d796f400063050e800081a522800900800d0f46e938802a09690400182443dc005208004c100951080120800c5b02a5f480481653b4001415a964004609148802de0ce18c5000004832a080071f00ffb88042488a640040,
  0x8010c90084e4801235334000680801e2f0156b080ba080024b0ee4ec803408010fd00119480121002f00060217a7000140804bbb03b73880a008031190178c887b00f78180006088104002a0800e6b014e3880080800d1303993880606ec188001008000652404c8801402bd90000a32d9e400080f6a240048080438b002224806608012fd002dd080580800397506f40803e080110b07b3c480160801693001218805408002c543e4b0801e080553d0003e4801e038e3800d408000c7304030805e08006fb077eec804a03440000482db770000c0802cef009388801208003b302be4480220dea50000e98fa340024080f23b0002a480ae08008ef001c90801e0801a21048e0c804c4e6f0c00ea0805080426080002508001b106f415004425c4e4004804a344001e0812c71000668801808188330002488054031c70006408baba70000a8800e247eec000609a08f90000208052,
  0x9a7130006208002090449b4806002881400540493fc0108518b34035802f19c041c28eca4001c0800529756cfc800e080880300fab880a20803bd1001124803cb6dbb4002832a7d400180800fe92f733c80840816ecd0000b4800c080042514e56c8038022aa4002e10b8d000680800985008fe080060800a8b001c4c801c08003e50055ec80267bf11000220804643006d8c801808002830f8b2c80900260dc00420e53c801b8081fd77000088803c08005c9014ab08048063100004657752401262f38f8017c080af33000310807279260404840804d8101305c80424ab8c00050035660008a1bebfc001808293c5000964803a08004090117d8801202b88400020809dc30026c08016080289700441c80060808a0b0006a8800203f7dc00160801bc506aae8804208015c1094d4c8086080120d004b68804e036484005827b73c000c,
  0x801541007c5c83fc08062e9005c4c8006080015d00def0801a080251302254c800c0800b7b01d40480700800f0d1b53f4800e08011a70a8b98800608119330030a4803c35fb64001005e4ac036808054df0024d4810e0488a8006c1dcfe0004e04091c00425d6940000402be480006091e6c000e02c93000280803daf02124080060804c2d000ffc8026080d45f0008688042080085d04f6c480e20922e0001e08016692833748012070d4000200801bf7001000801808054f70020f08046080015b013944803e0803437003ea880640aaa0002a60800f4308efa4838a0217200234019ff8001a08003e50112cc80e208002830b07c0800c01ef18003208005a7003e24801008f95bd000054800210c8e000360802e03084334801e0a16c47000008804608000895581d48024080044308ae94800e08004cd00c06880400851b8002c080139f00175080880801d3f162ea08020205b200028,
  0x5d310001e093994001008058c1013b548018080292301af34801890db3c008c0801a11000bbc80520800cb51af958808a7f16dc006608010c1001de88054080398b0010b08032ca03040052080027700e448804ea43d54000608002b35f9d00800808068c50030d0806a2748b4003808017950180ac80060804eb50003208054080e97b000598804c61d82001d0080210d016dc082a60804333000fc48096086648001e14020c006001fbec02dc0b1094018401dc94001e08018d700d170801a0797e4000a0210a8008c0c1310000608008bd00fdac80461de278002a080d69d003f6c8062100040002a0803dcf002f3c803a0711d80012084449d00033c800e11e9b8004e081bcb30013c4802a080062bd86cb880b2080006b08001eb06b2750002195c200010743ac0000cae2ec80018086b080006080d85500030c802c0d28bc0040,
  0x800a390043b480301171640030080189b000a1c809c0a1524004c08003971ae88481340809469007aec80660e8fd0021c0806a2b00809884c83061a8000411cfa000146905f8002808014d50c4128805a0804043003204800e0800fa10376a8802e08450ad000054803c0f93fc000c08148d3000294804408000ef080016f01d7bd002e88003800364ca03400b0082684003a8290080030024f1800300996a800663959f4002a0817d970000a88012053f340002080bcb9001ac080c40855e8f00010880ea080078d019cec8002080064d0b6ba0805e0800b8d0ed174800608002a500931880380809e2d00174880540801b9d0dbc80800a180a4401460802ff5007c6080e8080005308000a70a4cd1033ec8578401f601dd7801580801d6300df2880460800af1001ca4801e0803f91000ab0807408006531121d8803c1878d00004080023900fcd8803808140e9002c7880180a1ed8003c,
  0x8000a707e57c807a446c7804da24bb3c004202e900001c01fc3800022252a4004608001330800137332e09001e0800d2100137480c2080191b000ff8803608003350250c48010075bc4004401d42c016008f12a100005480380800fd312ea9480820caad00098b7800000c4081a6bf0010c88020080063d0d09588058039018000e081e4f30002d4800608006b9066920802e085bcf10002dc80240800ac1002904800c3c4134007806ff6c003008008ef00792c8032aab630019c08000e50225a8827c01f44000d8758a30036608000ef49e504804409251e3000044801c080037707e8c48050122a8c00b4080094d007bac807c08063c10019d48008080aa4700148480120800a211423f0801e09c6bc001e0956c8002a0803d0d0201ec80106f2bbc00360e0328003e08004eb05b58c8004050544000e0801ac90078f8804608010250100ec807e080042d43eff0800e,
  0x8006a30253c4808a0804e9b0006b8801208002a1147254800a090b8650000308032024de400362e48400010080006108001c102af6100542cd5e8007a0800ec30066f4804008001f3050cc480c808015f700388c805208001a35c58f080a20988a9100000c808c029bb400067a5ec80024026ea001a8c119d000ea54eab4018c15e46c003e422728000c3ad5d0001c080147500a75881f4069050006408090c500061880860315ac00ba080076d0213b880fc08005570087b0800643ccb4004208009f50066e080a69ba4ec00a2080465d009390802408005039a795880742b83e000180f1010002e12e85c004a03ef0000240a1ff80022080071306bed4810a17bd20001c1140780362080030503af9c80360800fb3020e28800c08000e30454a0800a0804b7700bd8480128d136800480800e3b5ad0088018d88e38006e2e88140070,
  0x858cf10001a48036081e977000198801e2fd2ac001802c8740002080023b01c6d8804e03d7a40016080002f08001c9144d81010808066970247b08014049c5800308facf800341c848000f808006fb1cd3f080b408004c1008848808808003130107b880900805fc50043988186080087108844c80a207774800080929a8003a08011a526c1cc81ce5bb49801860803b5901707c82040804c010059048002080008908001af025991002a2e448c002a06b4880030080078d002998806008001fd080021d02ebb900642de760001a01f1cc0006775e20006401ff68022ac7af44003010a0140052080009507068080420800aa96c54e4800808009c7040f6480ba025a480096080045d004a44803004c27c0034bc78dc013408001f70800233086fbd0028081689700039c8030080b3e100891c802615a76000109fe4000008268a5002ce032154023418acd40008,
  0x33dfc00280800c61020334801a0801e4d18a060801203c694002221cf180012bcb0ec007210d9d00080083d3d5000350806a0385d400a254dff80014cecc50004e080157d12af04800a08036b90033c0800e0805ba3002c6c801c043ddc00320823263000398812620c53c005e05ef8003ea0805383000b7c80480f85bc009e01f360001809e630005e179b44003c074214004801f3ec003e0ed4700058d875c0002a080025103c504807ab7a5380006058ad40018a6d99c003c08038cf06fc1480a81abaa401a202b11000ea214b6c002613b49000120800f673040e4800a1caa4800140a9150001e18ba14006c091c2401420b5608004a672614037e1203580156d5f4940022c90eb800420814ecf0021848018086815b0000248060,
  0x80150b2135a080186e547006b40803229016ae880180800241080097700658900ae164a0c000c0800d79007fa48050083da7d00050c801e046018000408002bd0c80408020080120d03ae80806c0800e87071d5880cc01c9700046530d0c00084ec53c010208004fd99d7b08048080035f0127a08028080024b007ad0803008011ab3918f080420818aff000dec807804140c00ce081cedd0000a080a20800da30075ac80460836451000090803e7893f4003c080017508004810293e5001cb1f654007e0efce80014080562f0052008174085a7730002f880a0023c580036080061f03c36c811c080af57005d4c834c0a875b100000c80060409500056773b94008a08010690038b080a808223cd000c808018075950001c080a5d9002e08802a08001c943500c805a080016714fd90817a37d10c019a01f1680168085d75d00014881f00804831009ac8800208004c1080064d003d050078051dc4007c023a840014,
  0x4e5d4000180801de103fef0803a0800d1f0014ac807e026e20003c1ed3f800b6080676f0026fc803a080201d0022688038a84f28001c5459a000320801999001b74803008029ed0184ac80844237c4003c3296a40058080296906b094800c080089f07ac6480264f99a800847cd2c0016608000ad08a53481a6081e455000088843e91ea3c01560806c35002a80801c0703680054080061100486080120801241011a6c803c1b64bc003c06983400480c1794002a0822b4d000be8804a0800b5d001d148022080cf4d0021f08032d2781c004c0d42a4004a1bd1c0000c08001670315e8800408086c3000420801808008050139b08044051658010e080588d0289c48004080023b0ec6c4804e080004733bbc880620800067022b14805a45c3b00046b2d70c003208037450008c0805e3b8194006830ca240040094d57d00000c800602d7980024,
  0x8005ab01b11c801646c9800060080001f5ee84080840800dfd012a088026249c1c01680800c5f02498c803a081cd290000d88014080361102860080100801fff003ba0801e08000fb58671c809008001d301dab4808c0800a6f131f5c803408016db09cc8480de264d98007e25a31c027009f5b4d00000c811415114c01d00803085000bd48096080077905daa8801e08055c9002e3c80123ae4b8012a080289f003e4c803e0617380094c32d6001fa080f5f9000c2c8036433cc0003c532c78005236a524000c080029508005b30074c500804a728400460800b47325500801208006850026c4807e080006d08001c907aca1037a8cd074003a08089d1002208801290c234002a080002908002e328f801003c39205800080800923001fb880340800ceb0053d08074080040f0299a88004080006b357de0809c0804bb3025188801a080265900e14480d8081dbbb00150480300802c2308342c8112080174114538081c8080093502ea708098,
  0x87c8250000b0801603366c00020800607038060802e9e8e2400500805a85004fdc808208028d50008a0803c01e64800c00801df9027b2880cc167f70012c080a21300a18883d4080214100097080902f90f0007c7ba66800120800083080010d44334d0090156e3400ea080388f002be08018110f10001208044ab0010a4806e08008833f4670806408007556d738880020806647000af4806c1fcd54003c04987c0096049c28008e01b50400567e58a0000c1578b800363b43bc002e08002ddd3950080500550a000ac0800859007998813408915fd0000a0800a0800067080044302952d000c087c675000024800802867c0030087c32500018480220857f41000240806c080010107ce48815687c1ec016a1c2b9805947af2c000602ce18000180800745002650802e08005ad0039fc80200801ab108eef4800a0816f9d0005a0804a08071630011248012080084108009eb001b99001e,
  0x80bdef00045c81b031f32c0008080217d004cfc8532045f0000bc080008906e3488022174b4c00629cb480002a080395b00066480640800089080023303bab5002c2b9b94002203db4800620cca9c004e080fa3f0008f8802e087d4400440806ac9004c24801c15eba4007a080bcf30012588024125630002a096e965000014807c02e4f4005a0800c950026d080060803e11014fdc800c0806ff7011a8480260800277006c20801e6763e400300800623036b6c802a753910001808002811271808010af032000f808090250002f080405ec5f0029008122e70006508036435f2c0042081b01f001e2080100814765000540804a037bd4019e080092b0257f080280801c2d00fc608254080775f0125a8812c30e020003407b8b80014080038f019190801c08b6ed30000488074d572b000280800fe90bcd608006080139f00a80c800e080ba0d005548821c2209400018,
  0x9d2498000e0a7d04001e0801cc907768080240800a49056e2880360877bb50000d480c40590c4000c080044908004e100cffd002008011fb079c4c8046080f269002ca080260803ee100863c803a0801d9f02bf20806859cc50004e12bb040028349d040056088f4800040801085003630810a080135707b6d4800a1ac2380066080038f01b3b48086b9d5b0005a0802e7f02dc64800a0800b570014b880061b1944001808200f9000ad4805408041cb001b3c801a0b91100384080a43b006ad882d602b4e4000405f01c000e08005ad04ab88803408002830ca350800e080078b072d9c802e11f148006c08014450063c0802a0803ca70535d4802608004690f8120801608000a32e6ddc805008000d301930c80364730f800a00871980030a231f800140801db3000fe080880801a890604b0803c1686a8003c08d3e1f00006080780800dc758c0b0802a01ea8c004a0820843000dd8803a,
  0x800f314b5b8c805c48b6e400940f399c009c0801b6500231c80186098940014020084007e08028df09072880180c4688000c080013d0412c08072ae97f4008e08037f3004ec08122081213f00161c8270081138100214c82ee0800c9d00314080642cef68003c16b00000060800c6d047ff4803c080066500362480200bd46c004c080007f0a77e4804208005bf005e20801208366400b05c4b3c0046080a90008408009a308590880080fe0f8004601afdc00cc0800c11526b548008c074fc0004080acd900060c8038080130d00323c8030737dc4003403f2dc000820a89c00e8cdbcfc009806127c00b4107c24013eb4aff007380a016000180800f5b0059308016449b4400060b83080012085c18f000084803c08032c906392480246b5764002403e5bc001e1c9530002c0c51080010,
  0x80254b011af880523ce10c00080b4bcc003a028b30006808009a30065208010049800006e080298f00130c807c314d6c0006080431f000420806e03f16c000a02e3500066080035509abb4806626d138005c0939c31000020814808000a71bbeb081a41326480354080198100a1a081be08051df00c56c800c0850eb7000254801695c16000260800301011aac80a809f3e8b00001480580248f400240814225000594806e56c090007c031ed8005c080025902be808072080bae30001ac81300801ab1142d94801a080020908003e500ec79003a08ad44001e0b3d18002a0808a23000edc803226726000126490dc001038fbec002c0f13640148180000d98d564817c0e19ec030401f4c400c608000f1080011502fe690134080113901dc8080c408054eb00244880084765d8002ac56b84002839861c003c08000b502a78c801a0976580052,
  0x80a94300d2088016083a55f000084804208000d301e9d880320802753007bd48040080470f000f24800e06e768001e0803dc90011fc81ae0800047130d70806e08008db301e9485b001e54c001430c3dc000408001cd00a1648014063b440036080177b0caf90800c1f6bb80094187c5000261ee8e401860800083080023911e389000413149000380800067060e0080cc080748d005dc88040295bd8001a0f809c0040080017b08002b304ca9500480800527025a1c800c041d2400060802287002280800637b1ec0032069dd00010080e8bd0011d0800e080223100526480580962997000024806605f478003008001f701f1e880060f9ad400ec0800de70013e483c608000e508001252ad11901ae086eaad00003c80a20825c43000c7880306d5a38000c080017b484e90805c23cdb8001c154f800002080377f028ae4803a0b1d98008c08513000160ae7140032080040f15d2208024,
  0x80f85900015c80780800cb90017948020080c7bb0002bc804608007d3006c4880801be5280414c2fa40008299201c000c080092b01eedc80140802c810031dc800608007550027b0807608005db04a7848018080609d0009e48024080005312dddc8036080079d00246080269049940084080538f0006348012080005904a03882881f2998002808008ad06e958805c09d2b0001c0805f35000378805c0807b1d00046080040800e090091f88030021e28001205ccc4000cbe1394001e73b9c00048080006502343080a424cc8800160800067080006b0e6a3d000c080132702951480260800b57610c88800a03fd2c00120800c1109ab60804a9f314c009408001c10573b481ee0612e80268053fe8010802b068002c08000f1080017b033bb1000c06dda800362c9ddc0046100001108000718ebb41003c03d6380008795c080030081e34f00188880ac080059f0a5d808006085ddf1000114800e,
  0x193ec0000e080017b474a34802e14ec380018080008308002930ce9890036080850d015ffc806e5a3af0001c080061f14a25880541235d0007201ce0c00140861e1f00007c807208030d105a100861802f1b000100739500002081aa9b000eec8034080023917331c802a08008bf8b0050803c0801a35001e4880500257f801b408001eb1612508062363b14004c0802fed00159c806082af640036128988006e08483b50002148010080380501971c80aa1d3be80078080521b015fb8819808001bb02e868802e080052921015c80780800053080009507ae5d004401fe4c002406f4fc00465a5d9000020818a7b000154800402c64c00f0080089f369f3c80540205ec002408063410075b480360806dcf001f38807e08001bb022d048042996948002c08024fb00629082ee0ad0b4013c08002950a7cc480080b320c00821331b800181deff800a2080386501ff5c8018,
  0x80051bb8f3b0801e01ead4001e080069d10fcf880062473d400862d41e001ae0807577006f0c82720238a0017804af7000ae080a373000f9c82a208773e10000d0800608097d900f46c801608003290614b88090080257307a538803608003975a110480060cb280001a0802795006acc80280800e35001734800e144b20002e0801d7103a494803208015bb00302080a008005991c03e0801408000e936c338803c476e4000480810903004eb08196080082300f3b4800208015c1048080809a816d440060080006b09888c81347eaf8401da06d63001141f31180052671a240014273224000a0815065001248801e1f99ec002c104534002e0ca4b8006e401e4c00ca5c347800c62cefd40072d3de6800420801a2f07c68c801208007791a4150804808004690221a080de08030fb00078c8098025084029a0800f53107fc080160800b0301fee4802a,
  0x80228504d4648066033ec80004080003508000b51173c1003c0800d033197e88014104f2000940368e80032027c440258078ee403646bc6dc005c0a89ec01f208818002dc290ae8000c0805d6502aa108004080008b2b381880060803b81014d548006080074521ec108012043a4c0014080746b0003c48022194a00001a0876e3b000034800a08032f9000a0880062edb7400360800edb00fe40802a0800dbd5959d4800c080103f04c1ac80261ffdd8001e0ffadc00be080b5a3000a50833e02b0ac038e0547680002db4814004801cde400120802f5700ef808016965d9c0008026974001c08cb7c700003c800c7084a4001e6f3258004e080008b5e3a1c802cab4634001e08018f5003b08805a08000714ab87480400636cc009c570dbc005a1bc79800440800061080015d4f7f61004210c1d400ac08001df0282e4802a,
  0x140a84001a080c2ff00755880d20bd3bc03fa53db400054682c08002a21d974004268664000846f9768007408002a10b341080d216061c025e1e761000100487b0000208005810046fc802a08045c70085a8804c080003b080007f0695a100120800bcb0683c48020035f8400b20465d8000e080091d0789d4801e07ba40006408020ed00b718801409b0900148432240004e08009eb00287480200808c9f004f9c805a08001852561b080280800047080015125c921002a08004ebc0ed0c80141becb400b2080068519668080900801b550312608062080431f000c4c86fa86e338004a0803c29048cd4803001a66c005404094c0022080b729000318801e054174002a3bf538002a08089fb0003b48014038aec00066991d0000c082d3ef0007a880ac0800c9104cec0800608032290112d4801809086400080800dc700bedc80040290ac002c,
  0x20b10801720a221e500000c80080246640682022ef0002c080037700d83881ce080199704f49c800478ccb40042080a9eb000810801404a9680006082946d00085c804e0801a350260e08018080db3b0004d0804cbb3ae8000e086162700014c802443ea2400040801c2701a13c805c080295d00de74801c0607740024991e54004a0f1520008e030654001210e2a000209a63600046158214007e94e828010403f4d0028008052a5001590840402018800a62eb1ec002604d650000a2cf2d400320806c8300e1f8803408070a50012908006080236b0016bc806608004a900301881640801cf3005110807208018b307bc04801008008a503a4c480785c28b4002a080010708001332da1b90050080003d04e8688018aff56800580800e950094088026099a2f9000014800a0800c0b0f55c880de6ff09c008008008f506331c802a08022870205788016,
  0x8002f908004cd004dc5009c0800577002f048066080004308000594bb40100a80208b0002401dfb800421e65f4001209fcc0002008062a5000280809408089510003d8802008025ab008638803a0d260c003e041fc8004008009eb0021d8802603139c00b209b02800e4080ae230023708056081a6c000a08033ad055dd08008273820006032bbe00024080ee490048e88102080629f0032748016211f980024b7dc2000660803c8500d3bc84a63c6fc803a0080120d06f5b880c80800ab534ded880b808001c9017ce88018b44f68003c0800d873aa760800c1d09e8000e080033500e80480240824d690001cc80160800133adcda8809846b8c8004e0c24553000004801043349400060444c0005a08001c1c5cf04801a07820800040800043858ab08012359a3c001408003d707255c805a080336b010d5080ac080044921073880ba082825b0005dc800801b62c0006,
  0x8004fd03b43c805407c08c000e1744c004064aad14002a080052f0034e08012080f72d000ad480260800301080035f00bf9100300fba7000420dcfcc008a0873b8002e0800fa1005ed4806608000fb2fc01080cc08003f5d1827880aa08018670123ec80d001c8240008157afc00220802737000750801e62816400180802da100177c80200cee3c00180749cc005a0e1e20009604445c009c08028df07ae04803408009490124a48254080a9930002248534024e8c002a0802ce9002230800a08002930452dc808a090fd8003c9a2630000c08126a700253880122c2e3c00200800089070c1c804240dd7000fa0800cb55b731c801e21486000060802b2700705c801e0801bd1003fa8808a0820795000174808a698610002c5b95b80006080015d8a5f0c80540800cb3422204806008006fd36f4fc80900906f1f000044804c8160b400c80e257c046c,
  0x1bd8c00c00800bb70037d48132045ae002a034bde0014a08004bd0c240c804e080022d08003e5006ff10074090368002e08000899bfb2c80180800b7b008ff4806803fab4001e08010fd053b708042082455d0001dc801c08064750002f480440800115096dac80de0800f47329cf0804e3b0d94001608b6713000018802001ce980058927a6800144ecb30037608aa027000084807456e414012a242e980006b14d1c001e7442a0007a080049d19af14803008073c100034c807c08002c50800647007fd502002f57d401a2064bf0002a0ea0fc00420804fbb013038802a080045502183480061e8a180014097e915000010805e0800aab00251480200d11a40060080034702d424812a089460012e08000b50c96bc800a37e5100014027e4801b00806d31006698810008036bb002448802a080366d00e57480180800095080015b03acbd0044696dfc008a0802033001a188022,
  0x82d937000050807c0801f3900fd68818608065ad0073d483d826c27400c2081f2a1000e68804e080118105c42c800a08006490155b8810236f594000e0808fd50014f88012b5f5a400a20aacc0005a083416f00031c803a0840cd3000078802608097370006ac807008046c7004d1c801808a893d000024813e0c2dc000620809c11000b54800a07b048009e0802419072bd4801808012b500b42c81840995ac00de09f9d80182205a8400340803e870084e480aa086265d00002882dc2395c0020a028324001e080c455004cf08006080016703037c80640803feb000ce48018083760100060c8026074da00066109b9400400233dc00060ca6f80090043158000e080134901eae481b6144a6001c6080060d013d64801214adb0001a08019b50152ec80160802c7700f870801e01d04c002047a044003015b38c009451b4b4007a047b58000a,
  0x80005324acac81a805a8dc00ae8184a8000c0825dcb0001e0804a080164f1aa67c80281edb8400744ffeac004808033d300419c808a175250022601ed5c00082613d4001001e24c00240800053047f7c808403cfcc007e08006f7258fa8801a724bac002e08006fb007d28808003132800180b45c4100000881000800f7f001de880326c39ac001e080345700150880340800427058f20806804ad1001e616475c00dc08004190061bc81ac0765a40142080060d0107708026026f8c000a739170003c072648003607590c003c7a22fc005c036bd400ba080250701565881440263c0014a2a6f8c0058114774000208466800d008016f7001ae8801e08d00f300006c802408a67cb000024803e0802db300cd2881260800fd30c3d548058080010d080014b22bbad002ab3cfe8000e080ca4b00188c805443df0c008a,
  0x2acf900014369238000aae786c009e080f95f001118819819755803fa0842895000054816408035c3004724800a0668580024085dd010000f0804a06a474002290ab18007848bfb80014131c6000060803fbf002a74800408014b100222c800e2b2b3000124d06fc005e0d2b1000540805dfd00397880180800e590157f8807805e1e80078080023b48b538800c54f480001a037c94028c080042700f7d4803e080149f008fc8806408000df02c4f0804e080314500330c806208000ad08005090497f100660800529046bc4814208004a91c6a4080861c02c4000a0f49e0004208024dd015b4c80b0036f4c00b4080285b02f29c80cc082efcf00082c8256080dae90001b080e60863ce300007480100802d610034d4801a1a90b00012871ab4008a080044901bf58808208145bd0000b4800c080017f9b097c801a08001cf01fbb8808208705401da6badb00206,
  0x17a9300110035090024608007ed18064481d4081f34042608706790001f0800a0800f5900135c80060809ce900d4d0800c08008f9005b98800c0c4aa000380807a9f006310800c0867b7d000038803a080097100551480360805227008fb8801a04d7ec001630bc58008401b1b0001a2a50e4001ebd1d20011a08003b900496480ca0a62a8000604095c001e052710000c084920100019880d8080319100bf588014080d0a3000c2081c8064a9002a608021e50234bc8094080253105616c831a08000c108001bb20c939009008053f50335388016080111500218480302ad07400065246100008354ce0002418e888001e080122315705480340805fc500387c805a08001b100bb80803cd8e7a800440800e6b040580805208003c703b04c804a0f068800d0022848001e08011c5001e6c807e04a550010e084626500008481b202d2f0004c06d7280024,
  0x8013670e70f4814a0802add000a2880162449a4002408015bb02fa3c802a0800053787bc080480813b2b000330806c0802983009588809808042d302f7f88138081251d000658826808019db0165a8804a08756bf00010c80a80801885004ffc80a6080158310e2e880ba285d7401320c2a60001801e450006c0800ae75640188012080048b01dd6c802009b32c004618b9b8000608121930002648020080a8c70002bc801c1e3984002c113714004808097f700e5fc8024081c8350001048054800e540342080319f04c82884260800b570763f4809408017f5001614801a080184306ac6080580c8670003e0dd3fc000402067c0020504934000c07703c002408299830006d48016d034a000d2080033d00cd14801e0800de725170080120800d8b00450c8024081f10f000ccc801808874c00d808001859c78b4802408b65e500003c80028592680028081152d00085880060c01a400de,
  0x80207d0007a080947fdaa8001469b6b000788073e0001c08002576f5ce8805c03c3d00010088c3470000908032615e14027a6c325800801fb148008a089785f00001c814208001f71354208072057b4c0036080055d58cb30802c081294300189880be0801e2b0011048104096b7402c808080f500069c802684cb98001208078d3000d34803408020b105fdcc80140806b870003f480c4080963100c30c8078080616f000324803e080025f0b13508022080011b022eb48006080a7ed0014a0801e0801b9d009b648032080064720620082c4a423b8028208003770213f4801608000df080074b013ea9002a096c57700000c804a080b345005060801e08001a3744d9480cc8807e4001e0800511007e70804213d4bc0022345c4800020807c670047fc8064080d97900312c8060a2231c002a080018d033198800c8099d000241044d8004e3470340078080332500051c80780811d110026048098,
  0x803a4002a02baf002d6080061703cfc4829a0801c1901111080a80800665048aa0806c08013af3095088004ca4d00008c0cae88004c07e45000300805029000990805c0bb058003a1e1e6c005408014b700b54480600e4f9c0032025838002a1118cc0040265074003c08001990101ac80422720b8001e124224002c082283b0004fc80102e4b2c000c08002b3032274801e080123701bde080f86102b0009a080399b05627480aa2cd11800fa080006b080015d029485000608004d51a092881ca080bfdd00088c801608058b50271c8815e4dd49c0436097140000e01d8f40084949b740036080184d0211d0804203265c00580802aeb006f3c803e14a38000360b5c6c00160800419b9d5e880a2088fd4000c0806b890199bc80920800c9d017cc8801e098a44004008446b30000cc8050279d6c006405103c0032,
  0x8008c31d6f14803001af840048080260b00204481300809c4d00386480620809c5f0002e08208057f90001216dba4009676db800062080128f00103c81aa0800a973c38c8800a080153d2b4bbc807451fe140022080619d002628801408001df08b30082b205642c02700801fa5000a9c8052084c74b000078800810b778000c08005ab0081b0800c0801a11008bb8800c0803091004b40801008007e1053160806697da540024439ee4001e0801a87062d3080660930e4002a08057a1000990802408007bb00fa08804a44854c021a08034e1001c208030081a7d70000c080c2080be8d0003648462050788003c0800d4f004f00804008043e1000a808006080048100d4c4804e0f940800381cd1c800465a7df400480583a40048080b4dd004c44800c080055101af948060080201100396c800c0810dff002d2480621a7548003c1df8d0001cd8fdc8004208001d300906c8038,
  0x113c040036101eb003d408002e3024448800c0bf9b000280803821000fc0802602d74c001e08052a500c998801c081802b000f008054080016118b2388036035c340230052fc401e608011fb02bc408028131f10000608020ef00873c806c080303b03fe64802a080017f01015880b60861db700019480c40dbb7c00501107f40016080ac150005288054089f25d000030804a080215900182c802e0b92200050081c43b0001c0805a23eacc00b20800a9f00292882f40886dcd0000c0806e0ca28c000629eec8003c08001c101d5a0801001e3c0006e0801f0d01cd2c81120803c89000e408044417cb8003a08002d7009c5480d406512c002872defc0372983aa800260808951000524801c08039410004ec804802ba7c006208007cd020530809601ebcc001e08004b10ce3d880040901e0001a0821f7d000104800c127bac000a0800f4f0312c08026,
  0x8004e11ed8688040084820f0000a8801e08000fb1860548204080010103dd4c811a0800083080016f2b85a100080325f0003a08003974bdf148006086f40700003080140231c8003008005c9009e0880d208031670100e48028080441700063c82b4080a10b002d1c81dacefde801082c09a8001c0c5df000080800ae5004c6080400d69e0006208028d9000794805aca21780070080b3cb008748804e3236c400500800de74e12a480280801d4b00b7848044080181301132c8048080062b01502c801608007c305689880a82e7e08003e1b2dd40102080019942c77881c60b532c001808839f900009c80b646f7800004086b00f0000488038035db8002203a8fc006c08053ab00374480c60800d8d00276080960800c0700990c815216df3001260856cc0118080121d0e322c814608026ad028478809c08016e505b370803601fba400960574e8004007d9e8006c14e1a00012,
  0x80a2bb009790800a088554000c14ad8c0032080a54300098080308e756000a016dbe0005c08030d7061408819808062ad0260488082d57c4400f2080006b0399d080466943ec00c012ef0400428fe080009017e020001e080738100a32c804401a014008e08010510bf280803602247c005a080006b05ca6080aa03721400181a987c00b208006530036d880a208016af0e7f3c8150192ad4011036f07400400800f5b03e9dc80a40802fa500ac7c8096080b11d007280801e0bdd0c015608006490090888298080051b048978806c0aee10015e1f0a44001c01a70c004e3456000002028d5c00120254780040080058101ecd8803808002b300b63880220802c7700171c809ead6d5800540800425015ac08006067fac00649ea354005018f1dc000a080191b067098801e9071940002080ad53004ef88030,
  0x802615001fa4800e08592800060802ba502e0f4802a080a075005f3880600c6e680006080033500679c803c080585500031c804e0806fbb00e188800c4e7cf00040080b9d1006390802a09027c0018047cf40036080059f903b408014c316480006080025932365c806008008e900193c802a0800c1100563880120801aab005c6c8058178e0c00b603a0e801981b5db80022083c8510002dc80a240f680004e99dc7400020213a0001e080ec4d00022c804c08096e50010a480a2be879801164fbd840028080227500e40c800c065dfc004e1de81800a80800599002fb882546a7e60008a02203400a80804d95003304812a7b994800ce9f934400040d0e84004a080023b0ee8d08028080092f1c06e0800c08054610017588042078bf4004a0800047211d9082b2082351300014c82040829935000104800c080554f001a8c80340a92be900000c801a,
  0x800107796ae88092081964900017c805a49caf0002a2cffcc00520806c5f0019988108089925d0000188158080222b0014f880be0319bc00126d4d180008a7c428002a0800427017084803c080068505927c802a0cbeb8000c02cc3000100803f65007530804a080098506b3d4819608001cd080051b01ae510170154a90044408066410034a88004080010d089280808a16644c00087a209c001c55007400380802d890028fc8022a56510002a5e75a400e00832b0d00005c802e080003508001fd16e90100540800463008508808c21f2c0000a0800d4f21b34c8024084505300003c80084b738400ae704ae800160812aff000c24800e0800371006c1080ba13610c001c0a20cc00b01c2f3400520800e87034f8080841fd77800f60801aa71a51ac803ccb99ac002a080004f08000fbd4f94107aa0800dd501734c806e08022db053dd080120822a6b000514803406c81c0030,
  0x100003b13c6508050d2de10002a02bbec003a08004b1004bd88140cb9e5802f4bf4b80043808119ad000c50806004c1300070080ce0b0034b0803808006d9011c00800ad17cb40006086023300006080780805e49002e508012061614002a080028d08002f9022f99004e08007c900258c802417ef2c00740805f270234ac803c04aa040024428bb40052080132705341880020853855000284805e203538002008157e500264880700800bb739bcb880129f8e2c003208ae1df0000a0804e080fa4002e11d1380012080019904334480420801bc50134408002080cd0900454c800467b57c00720850e55000030805406511803e408007eb0163e0827008000b55ee90080140a5f0e500000880a6251c9400380800e1d0029ec801c08017a508c37c80080803fdd005b7c8012081112b002f908018089f977000080802408018b300a41880342bbc9000a2b4f4d4003805d074006a,
  0x967ec00420814e2d00114080440800e2100c908800634287400460806859002a608018073c500060080028d008490800e0801357006b84801293a85000280815ad9000960808a11f214000c080548f003714802a08036d10022e080380801cc9034c70809a61238400b0819344001808000e304d614800c406f9c009a080006d0800119065e21008cb15a3800280804d0500031883f80800ce326e088815002be580414123d000042080981500017c801e0801fe102fbc0800403e688000e081941b0009d4802e17d840003c08037c9000978804e0808e7f00930c80062255a00018025e300024086dfb70000a880363a0ca4000c0966565000024801e2245c8004a0c6c0400727916f00094634db8008c0803e63014b90800408001bb08d7f880e4080001308000fb99ac21001a0c483c700000480e8080024108002870148d50044096fa4000a628ec000602bc9800018,
  0x20231c000a0800fe90f0f00803021a1a0014678a57c003c080489b00534480280804df9000d44802699c10000ba0aebfc006a080005308000e30dd6e9006e0a133c018a057f1802d6be5da401e608003470130b0800c080013d035f2880ce0381a40036045050000c0800af32c624880060b4dfc005e083b3b90005d0805a080014b010a94801808192130008dc8050024e2c002a022bc8001e0810ca90037dc80ae0802b31094d20800a08000ef080059901973500aa08013870010788162b9d6040096080003d0aaa68800408008cb00408080de0834ed30005f4800805149c0156088bcb5000098804c167970004e0802cb70096cc8018080071f38efa4802619f2f8014a08009f7d1bce480ee01bd68021295aee400c008ec3ef000014805217f820003e44fec4007208093dd000340805208026c90006cc80860869001000110810c101d18028a0806f8f001e048010,
  0x5c9ae400560807f610006688126080832900133c84322e0148001008068e1000fd8800801e51800a078b178001205085c000c55c9ec0024089dee900009c802c112acc02640864577000184804608028f70826f880085f9188001608012b90017dc802c16e23c000cb7c17c00acc51f6c00961ed00800020a958c00a6be0a2800a2080011530f54c8008080037301a7d4804808afa4001c080143b02178c801e081afdd0001e080c0ab8ee000600800ce3031f208068044ff0001c080015d117a3880fc0800107080035f0620a10350c268c0001e08001cd24082480d208009250317e08066307964012408079f300077480320e46b8010208060bf000584800a08001cd3dc2908020056050006a0801613095de481b8139e1c001608d660003e080254b0c2944800495ccc4002a08003df0225d8809e824cfc00f41c002c0008,
  0x39a9c80024080058f003a20801e080013976634480120378000036080e01700081c80325b7f3001ce39a4e400244ef19c003a0801345122b0880200801f49014c08800a0a350c0018080015b08002a500e97d003808bbdc01da080013d01b5f0807e8fdf7c006c080009708acc480100804fbb006d8c803c0801ec700e2ec8018080286700dbe4801a1c6220001c076d58005a1f45d400484b90b40054041f04015872881c02860815d93000a80825e0806781000d148018080e40100024c807202a45000d20800821051bc4801208131cb000528806e024af400305b0dcc0016041280012e057f5c003c21da14003408003770b4c2480680805df100097c80060803899001448801c08014b1008af0805608993a30000448066082df790002a8811208024af00090c80aa080021d010ac0801269529c00709772d400565d8810003608047cb0040048118,
  0x801fe70010e0803c08007cf0135d88030080014b0169f8803e16e43c001606cd20001a0801d4b00199c80100a593c001e127650006c56f598002ad760ac00120800b2d008dc0805a0818f3500069c8012080016f0101588030038ad80018d770d8005c06c460007e065a2c003639858800b20800a13002a5480740803ab700586480468a47a003180800a8b008d9081ce07638c0020080e3e1000724801e08f828005e5464bc00ec0d969c002202ab4000068ede2c001e11fad800722b452c026c1f0364001808002ef0081648010098874007224a998017c080fa07005ab0801c080100300976880080800469007498801e080719500089c800408017770025d4802608030c7009e488108046268003c02333000a608161710016448020080202d001454804202572001f82b8d300300383bf00004,
  0x241ee0003039d700005e08949b500006c80120767a00026026cfc0070080035b0425f4842c01eb1c014a08320b70000d8807208007375051648032080030500c5c080306e3a2000660ab29c00164a0a1800363a341c000c034314003e08253490007d8804e080024b00a154805a080289f047f18805e0804ed100e1e48008050a44001c18e2140014080341b00148c800cc1193c002a0803d3f024f80800608000710435bc806c08003df00e8b4800c0806c2b01c2148022941940001455a188009c087e6008280801f67003c1080a25a7c4c005808003d745df14803cc3f63c00420802e6f0007e080382785300034c012a800480216a80012315abc001e0800dab003438801a08343bd00014c80240808f150039c4804e0dd5c0000a08019c702e14c801a555cb8000c08013ff01b3a08004025728008a08010930029348012,
  0xe0fe4008a08079070018508030080092b010310801cba6048000cdd89200012188664004808a547b00003c80180800a49005a54801e09e9400014080ca5b0004e8801008004630035e88012080076d014cc480ba080d28b000ba08132080041903eae4840a01a678000a40a73c0062093f1b10000108028080157d00174082b80800455009f308212309fc4004616c860002c07f9480016080142f05e314801208577090000d8803e08003050285ec803c080006720ff24803003e55400240368b4004806fcac000409e583300000c80bc0dc18400820800515005238810e0216b400444236dc00760814c81000138803e899b1c00d00800427010a1c801408020ff0009d4804208055510018d08072082713100039480360800ddb345f208094080009728c968817c054b00000c080690d00044880240831a5900056081d80800bcf00627080124aa3fc00180826315001014809e,
  0xa502dc0056081fba10000a0803008000b305e0008010080017b038760800608023950598bc802c76a8b400120813c790002388030080254f006f68802a081ac4700010c8012080015d77c680807808245c300023082081e4380049446f2680226082405b000b1c812006237c008c46f7e4001201eb50000c6e67e8003a241af4003848bddc0012083ff1d0000d08046080ec5100011480060800b156b824880240801c4f0025b0802648b324003c22376c0010c0b274001a0357080010122118001808005cb9af18880b001e98800cc0e8e10008808001cd12192080804f49e00040080364f0190e082c60e21b401540800a9f0045b482780802345020f8c822e0800b1b1776a080940c19f8010413ce500078080193300aa00801c080028d1ccc38801a080028701ea24801e0f72b8001204caec001606dfc80006080004708000591a8705002c,
  0x62148007805c928001208003d1003ad4804e08008ef0097c880360803c8900389480660800065c68be08014133fe8003606fab400880347ac000e08005f300dd60802a08012b902734480220807b8b0037f8800631aa24003c080040f0289ec80960807d1b013998803001c938000c3e70600032082589d0000648022479c28003253905c002e08018eb028668809616f38c00080a98ec006a858eb80234080116317eb00874a080018505096480181fb02400020891dcb0000c8800cd01c60003a080106900cbac802c0803edb049fb4801204df900066080393d00890c801001a4b400265ef528000c08009d90161208012080565d01f5ec808208000490800709049339009608001392317bc806e0439700006dda094001816e9040060080480b003a54801c0800f0b001524800808000ef8b379c805208005770042788044080050b30afc0807808005ad036dd08022,
  0xb5c588001c0801ebb15d2c08020080266901e700802e37ff8c00120800a63114480825a0801c4f03a12482080805fe7023dfc8018080118d003dbc80900800e7104b39c825e080f63500039082b80d494000261d8dfc006439f38400386888ac0006030c50001808044ab01318080040808a1900109880200802cad00a118802a0806187002324801008001fd0800223055825009c080202d00786c8014081bae7001804801808022730034ac802808002e70834fc8020108f74007020fc34000208aeab1000040802209b421700000c803207392801802314e8003a080b7c10001a4800e75fc5800280800fd100838880542d501000d2ccb964003c0812095001ac4800e080009d080013902fee90016080032b00659480aa101ea8004e53c8dc04860219d001200801b910030d0812c0801aa70042f88046080062f075f9c8078080061f00894c802a19ffc8000e4a0a1c009c09db8550000148016,
  0x8003c70415d4801208000e9080016102e519000c0802309055f80802008044db002cc0809c091964d000028800cc07490008808002cf08e92080560806d31004354801cc6f8ac0062080fc290002088054082c24b0001d0805ed6a9040068022d54002a080917b00121080f008004c705d77081720800139012e7c8012084dcd5000048804e08044a5000fb4801e08080bd000e1080e0096010002e0800d8101118480c887094c054408082bd00daf4802c0802069001bdc803008005f3069244804e08006a1009e688010dbcb8800306a79e800ec080059505b73080283e4fc00042da589c002408079ab01020c802a08014a100dce0803208004cd6a96c48064185a6c00fc08002dd26efd4801208006bb232ae880c0100128005617eae4000c2e3b4c00780800cb500697c8012680000279cd2cc0040800f5300dff8805434b9f0001e09b46c00146e0dec002a080136d0b5978804002e1280050,
  0x9acd40050023224002408177dd000304802268748001140800bcf0099a8838408033f10008d0810a080163906b95480ea0dc228006a9ddd0c004a0800611006800803008015110027e0801650dfe400d80816a9500030c80020f7640002a5bb1b40006080a7bf00172080342f9d1800380802a5f021aa880ac0800c119bca3080780804bd90003c0803008004b1ad92208066080d94f0043448030080828100036c80860844c1700003880062596fc01f6080035500843083a2084945700003c802008083dd00484c800616cc60000a0f16a400383166ac0040562464003e08086630037a080040a9e7800ae08011c3005ff4830e080031313ef208022080235100333c801e0805f47000ae080501b4a0000106d6e60008a08045ef002124801e08001eb0e5770800e9846dc00429c143000060802635000d4c802406cb74003a71c3b80020761b780016,
  0x80808f0031c88002d2510400121cf540007001c3e000480206d000380657a0003608086b7001aec80760803745000ca8826c0801d530007d083fcc98b2800dc08003b90241808018248fd0006c08000672dad5880060804229000d14801e08023b10c37b0800e0800185052994802e1e21d80068080017f00cc28806a0801e8f02ac84800208002230093d08016080143b0533dc80e427360c010401c46c0066080129702b708802451920000060801db7146444807c260874003801f62400101719fc004e08000675596b08074d7ed78021a098202300000c81340800061129e5480fa08000650245b8805c3600e00012588af4008e0caaa00060080539501c560806608000c108000e301a9dd020a0801a030009c0810408003b900b18880240917661000010800c1d9ae8006405d75000480801d690015008062c82e0400a00802afb00acbc80980809c0100142c8010,
  0x80072712a12c8024b51e2400180cee0c002e080007108000c10bf4c1005405b03800600802b550014b88006644bbc00320a44b05000008800415366000600800049080010f301f21003c2477e8001a0d8b440036c089680010080286700124880f0080448f0026e8800cc8d2d0004e11f3dc00fc08021af00075c808008026400780934243000014804008008bd152274800608004ffbf67608120080ac570007e080501d6980000608069b5000d9c863008059030004e480ae01dc08002e08456970000fc800caeff24000209f94000461bfe94001478cb3c00580825763000294805cc8df6400280250740024081572d00134480665f424000c6080a6930006fc8042139410000e0580b4002e7e31f80044049db00046080595700fa5c80aa080382100247080be080187100c18c8078021eac0014074dd40048080a715003e248022,
  0x80024b00891c817606afe8001c08568e50000c081ac8c90d800280829767000ac8826a040e2400067c1fe80014086517d000170803608126ad00034c801e080146f01391880600800bb70162e8801e0cfcd40036b4a480002e080006b03723c802690a2c8012a09c7d401bc1fb1bc001a080018d08001df0c4f190030426e08000c08004817a972080a864b5f0002408001332024f8802408015c500de8080040803f590159a880241f03b00462080082928cefc804283b1b80024080a5c500cba0804a7b9a4c003408002ab01b4a48144525e94009087504c002a0c45180080081b97d000fb88036d566ec00a208012410099f8800a0800dfd00f87c808c08011a535c5f480a80802b99001a0c800c08034d300077c801008001cd01854c800e0310e8001c080bc3b0026d0802008003df049f90806a195fb400440804bbb005774802804d214008c08015b5019c04866c,
  0x8017230010a480c60800859001c50808c080052f0b372880dc225c00003214245c001608005b31d2ef0801405a6b8003a088839d00009c8138,
]

theorem S0 : RSFrame.seg 52999937000000 52999937997874 0x410400000110500114000114100000414410014410104104010410110004414004504004504004010514514510404544150155004545140410515504115504151141114414054511514405555514555515515515554555541555504155555554515555555554545555454554555545115555555115545515555555554515515555554554515545515554555555551514554555555515555454555155555555555554545514555115554554515555515515555554555155555555555155555555555515555555515514555555554555555555555545515551545515555555555555555545551555515555555555555555555555555555515555555554555555555555155555555555555554555515555555554555545515555155555554545555555555555555554155555515515555514555555515555555555555515555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999936991808 0x0 D0 7653 = true := by decide +kernel

theorem F : RSFrame.finOK 52999937000000 52999938000000 52999937997874 0x410400000110500114000114100000414410014410104104010410110004414004504004504004010514514510404544150155004545140410515504115504151141114414054511514405555514555515515515554555541555504155555554515555555554545555454554555545115555555115545515555555554515515555554554515545515554555555551514554555555515555454555155555555555554545514555115554554515555515515555554555155555555555155555555555515555555515514555555554555555555555545515551545515555555555555555545551555515555555555555555555555555555515555555554555555555555155555555555555554555515555555554555545515555155555554545555555555555555554155555515515555514555555515555555555555515555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999937 * 1000000 ≤ n → n < 52999938 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999937000000 52999936991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999937 <= b) (hhi : b < 52999938) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999937 52999938 RSData.cov b hb hlo hhi
