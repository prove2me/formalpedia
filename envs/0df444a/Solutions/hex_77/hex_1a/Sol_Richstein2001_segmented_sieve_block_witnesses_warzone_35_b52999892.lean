-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999892
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:39.293205+00:00
-- url     : https://prove2.me/submissions/0e435a2a-e76c-41de-80c1-919ee077e2f3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999892. Every even n in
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
  0x6f368000cc08004a300423880ca0574ec01d60801f7b001808806a08016eb002ea4808408004cd02bc2c80660802011178b0080120802069007ca4801a0804a5d000b38801079bfd8001a025c24002a08002d708007e100760100a20806ebf019c7c80181b9a84007c3e47a400f010ff8c00061902780038081e58f0004a8814e0a041c04760801ab102585082a60802fd100928c8006081d4b900051880180889e8002a081178b00010480046809040044102ecc001c080003db36fdc80204d6a4401066a4ac00060100003508000593ed001003e1362340016467388007e07fb0c0030080161910452c801a261de8008808006f15d310880365a7be400060800097069b408048103b9000ce11c494000472c1d4000c084a1d30001bc804208135af0000f080980801e8f171140804c5e291800365cd3cc0014080817f0029d4808818399c1606,
  0x80045d0050dc808a06bad800387f34f800242b273000487294c0005208068e1006474800e058580000608000c5080015d0cfd7d00be0807bf1006198803208283b500005c811808021b3156f24809c81d29c006208047510136588052080009513787480c2390d40005e0800185080041b00cce5003c080127902073c802008028f70034e4802a08007511beb2880fc36a480005e08011690fae3c805608060f5005228806c02b6c0015004bda0000a0a925fb00000c80e680f54002bcc57c48004a08122f9000b6c806604b458004021f288000e8027a4003408008334a2854801e0227880042083d33900012c8072080010f080020b0323410074080042737fbb880182074580424081008d0011a080060874d130000b480206bbaa400420801ef718c0d0800a7b129c00660800511008250806e4832bc000a0fbf40005c8575580064080010d0c93c0814008000bf080014b02ec410060,
  0x82162f0000e8803401fb30004e51738c00241da60c004208005090d027880505a593800300800ce50379b88090080015d1700388016080065b00ec94803c0815c8b00033c806e3f099806841154000196b7daac000608003f1de0d9880120800175029fac807a080008b03d4b0802403fb38000a0d21a400b6649b680030027448000a7f506c003208025cd002ad08012080060701811c800c87d69c000408b12f500002481207bed24001e08554cb00003080662567f40054130884000cc9c0840018080029507557c801472859c001013ccd400ae3a6770001e0e36dc00320802e2d01f0f080ba080033d0ebeec80122abbe8000a1774d4005a038eb000900848f070001b0802645fd1c007c0800335a2a41c82d808006a3299d04823202d1c801083bdc18003c0806ffd000210801e32022c000c,
  0x800425015cd880261bea74000c081f2cb000d6c801e0241b8001e039f8c007e1585600028081ebe10013b0802c0800841241f488058080388f014e98803c0803bb9055b30803c3f50b8007e0800fb502f8ec802a035ef8001e4ebf4c004a02fee800400ea52800020800419003ebc801608032b300094880aa9a0f9400ba08035e706f1c0823208002779a1ba48116080751f000830800a08534b30002ac80246bc634000808027c503c34480281412f405d04467cc0120cf2eec004a0803d43020600808408000fb0119c8800405d0f0004a57b03c000c073844001c085a2a70002048038081b4f10005bc80525e558800c8681fc8007208021950111048012080510700a7e0804c7011a800540810fd90013e08008080031d0405108040080dccf000e7080560804e85028d0c804008004eb039294805403e46c00d4080f5830065cc803c02cd940012,
  0xabd29900000881c2183fdc0022878b50004216f95c00060a3a40000e0568b4001003d56c000e2a28e800100c7ba8003c0800727012510800608003a1007bfc80a8088192b0000e4800202d41000042e9a580024080dd35003de0814414869800440801511024fd0817801e120003e03a91c012ada901001c40804a41007aa881aed46034002655b6a000181be170004650127c006005973c00067dc298005408b94ad00003080200804d000660ef24c000607c8c800ac080002f08005990ddb810050080b92f000820805208146870011648150080048b055be4804a080013d068228801e241c540028080059305e2e480260837d45000230810620f244041c3bb214034e08002f5009790801808002a1280720803a0ed23400080df3cc00820800a4902c80880145ccc90005814d9c00024,
  0x9e3340006060e40006e3915c4001008005032826fc800201e4c000700bade000420c60fc003e0801271010ee0808e0c31ec032635aea8004e0804fdb00bd5c8016ab7890001208202930008f4801e0800529004950800c046ed800026d0334000c21c9f400b40bb030900000480820803c01004f50815c0807c490003d882306d1be8001e21aa14003c29c47c0048082dbc008a08015f7128240802a01a62c00101683fc01d005302400300357bc00460862f630000c08038987ad00004080050b06be0880200cd178000a1b384c0006080082900bec8801208007ed0461648042532ec000500958999000020810e08f3ec01e6080096b02fd28814826f17800140876cf30001008010080890b000360809008007090069c0803601e54c005a275160008a08007c9424f1480d4080139d001b3481e6,
  0x8001cf017f70808a6a8c0c003e080015b08002330ab5e100fc08007377bb468803c0804ccd02a95080ba033434003c0b780c002a0800049612830807214b67c000a54c0a8004e28926c005a0807b17003d98803cb7c75000320c8a7c001c037e24019408053230064e4850e13e9f0000208027c1069bcc800a8e4b08004401a4700046080038b07fb3c801e05f538004808001a5061ff8800c0800089028e0080200801ce11bab4080dc2c773800540248a000180929245000030801a5c553400666d80d0001e04b62c00280801bd111c57482a6080332b01bc78800e08002cf005a2c8006080044f00629080a0080062f0084f08038080d1b10006808060122b4000340800b5137fb78808a0800b6f0070bc802008006652e211c8048080cf3700064c8064080014b0ba2c4801a0802849003908800c08002f9067be0800abf5aac03da08018c700299880a20724fc0184,
  0x800e4b012b8c8010080797300144c8036080b8a500b4c080020d1434000c1c01540016080bc9900019881280eaf38013016a4d800140817e310016608004335898006ecb65dc00060215b002b216aa74005e0800e95005f708006080022d02052c807e080ad0500025880620862940132080123700746082a40207d8006c079bc000140813b2900012880880814563001db8800e03b1a4006408000ef8ca27c800608345bf000828804a43fe440046080b32700646881bc8739000014080078b009748800a01e5ac0038b11ec40006699b680022080052f0800607003bf5003808052b1001c9480ba08000d306e320c02209648c014a080113902a1f881dc232df0025865efa001ce080c7a5001f3c8006080008b08000fb03ffb900220800359d4f16c8024081482b000a44809208001c100eaf88004080007f289080801e1e9234001e08009e326c65880065127840006,
  0x80002b310b7c801e08a05000820800a8b1d433c8008081d59100008c81b608002d70d553080360800923032d2c803c9e986c003408048790022bc8072020f4000540800481087e588024080422300075080140809ba700293881c808003f10a92f8810c0800305325e00802608c7fd500001480580805eaf000f6c80063acf6800ea08112550018cc800e06a9180322080011b01218c801208020a1001320809e0805d470082b480640877e9700003c809608006fd65a9f080680802719008c60801e080230300172c802e0800ec3058908804808025cd003f18817c044080012c0470980042083aad500019480c40800ceb08b1f480b40836d9d0000fc820c0800a7b1b4fb4804c04a33400120395a00060080074f0f6420807417b23801c021d2d8003808021f501938880060802f7d01802c800601a3b0002a0801f3904447480280800683b552dc801a0b701e300000880042b989000a80800241023a0080480801cf9000c908452,
  0x3ee558009c01d8a0008202ad2c011a1db0c8003e06ee7c004608013870efca08062084f4350001cc802a80409800a801a018001e020d1401026bf67802dc0800c4125eb8081ea08003d101c7dc80c0ae95dc00020803ae5020248808221b3f40018080e2c1000d74800e2ed9d8002e08004693e757c80420800c730036788090089bb150000188014080023b080043f009191004202f3d4007c36df8c001abfbf0000a60800025080008b4a27ad000e080457f0040188096080bf8700284c803a05b458018e082077d000104803acc2cb8000e0851f6700016480ee083e3d10004b080120800c9d2408ac804a1e1eb800280800259080040f01282900b029ab68005a0ea5cc001e08001b12d97d8839408000e56206708258cf4440006008003a1214f80804408203a10013e8801ea4de44001608001b103c2d08032080040f0104b4801c0805197001074801a0800679004ac0808a,
  0x762e70000c1913e800a8082db8004846432800f814da88007e1aca0400d62ee42005d802bc3000ae0808551008e04801008011830407c4805a08007e10045c080320806fbb00407c80280800b8d03e6948024086da5d00002480620800e7512c38080100800185013da0800e1a48a40052915a200008081a8b700025081ae08059db007eb4805c08005cf250b2c80040800f0b001404800608000b5080014b17e99900066f9a14002a128b68005608001a301379c802e26b200001a080061104130c80181274b4003a0818aa300073881100f510801960800ddb0086c480e6100007f3598f0814e08120b30000cc80ce11d5c800fa08005a700e8bc8032097180016c08024d903844881c808002570295688008080e0d5000428800601c7e4009a032b080042a1325c000e040b0800be0580740006914760002604e38c00e2037b30011c,
  0x5d75c00f20800a99002968802a08011a7001e1c814808001cd0116ac815e5ce1a802100800d3d001d98831c0fc0f0001e581364001202f9100062080006705d0d4808252df28000c0806fbf0009f080060800f4d017a9c8056456bc8001c021d2000440802d430022d8803c080013d059f60811a080049301ac248028327204004815a4340044080096b1427548046080048b00b5c8802608018c7016e04801e334e10001c0802a73000678802c0803a270033a0804202fa7c004208007c9002978813c080004908004a903552102e20800eb902964c8458085f4f700006480a8321ddc000a77a468001a0802e2500cefc8010080b047001374805c085e445000044800c080a9400365b35f80066080296500ab04804608000110f9060804e0727ec007e08000e308000e51337e900a412be00001008001df019620801a09fe82d00001480a2026dc8004608009350312b4804408001010291448052,
  0x800971c0e7c0803627a85400080806c67002b54802a08aaf0001c081f111000198804405ff50008e521ae400780d3cec00064c8018003202c80400165e5948002a060d14002a08001c90d32608018080016708001d314241100180800745039780808a0802e370021fc8048d10ebc003001a52c0036080007f08000a3062e51000e1e07cc00ae0ea93801ce08034f100103c806a08012230117d881100841cc900014880be08024050655bc817c08017c9003a9c801608004a30c75a880ba080d94500111c806208001c1009cb08072080156b026594805209da46300001880626e32ac00b20807057007080804e0808f8d00024c807a08005cb08d4f0803c05fa280052a0b90c0224187bbc0070090587b000054806008175e100230482a008006c500d32c8072080b639004f68801eda355c000e7896d00034037758003275128c000c4d8f340006080e0e3000680800a,
  0x8003c700fcfc8066081014b0001e0803e080384b010bd480125ab680017e0800083077e148038081271500049481305e916402c606188800128ad5f4000a080188f003ed080180810d1b000cc08024293538009e0f603400402f610c005c115514006c0ee7bc001c08009e304aa2480da0801a21028340801608001f300c59480960beed801bc08010c9012bd0803c04b588016e084566500003c805c0801ee300179c801208003b9003d40801e080f04700157c8034082835d0000cc806e08002a508003a1021ec1002a080010d0267bc802e080143b033450800c0c71b800ba134ea40002080043f024b80801608000e3080031301eabd0008040fc4007803997c009a0800c11031620800eb18dbc020408213cb000074812c08062d701e1c482160b22b49000008832401ba90000c0801bd70097e880b8226458000608010fd003f6c805408161f90000e480a2080d979002670800c0a00c05000018806c,
  0x1c56480024080d7110002d080685cdf20004c5b2318006608000c504686c8026080007f080013376ddb1001e08014bd001f548094080090700291c8006080028308006cd0060c1003805591000220b73e401a40802bbd00815480cc09cd02d00000c8164081b9530003dc80f402ae640018065de403a4082d8c003608005cf26cf38808e0803cc7023604801408018ad01d7a4805408070e50106cc80d808006a3011d64800c080425b000ca4801e1118a800100811ce30001f8801e080760300054c805c080006534dadc80340800eb1049a6480083f51ec003408004e101422c8030773db40086080474b0325e881800801763006e1880341af22000140ec79800b461805001f20804409000a84800a0815ad90010c880060802c8708ee6c80900800f170b3454807a093aa1d000028803a08015b506009c801e02f778001e0800335007bcc8212caa7f801da08a4bb500001c803a0801319242700806617547c0024,
  0x306a800f26eef240256cd74d8028401c220000a0a128c00080806d0f015194804e1ddb60000c0754b8002a04ca8c001c0804c4b00a4c4804a080020900cef88004080079d325da0805a080050b005b448104082a6c005e0801181005e08804e0dd2d4019a083fbe10003e880be080094f38c8a480f008006079bafb4804804c49400560280c0002408043390397b880240884edd0000508018219e00000a08011a5014cac80120897b2f0000188060081afa500073880201f69b80078101f08002209971d1000024802c080715d0131e4805208031d500e5388104082c75300037081f6085270500027c822213776002cc08019930012f88072081aa7100016c801843f45c0012065db00084081467b0006088060080fdeb0000e8801008010f102a6d88026080199903b10480880814cc9000864803c0800ce34e1b6c80c20402d0005a0801813000ea48034b621ac001e,
  0x412b00218080006708000a70459e1007227fc8c03e419b434016e087497100002880be827cc4002608057b50010f080880e9c40000601d0c4003608010852dfc4880300d3878001a080004717e37c800a152a600006042b34001e1b18a80044027a70000a182f9400200802f450015bc802e0800167011b20803c081a20d000258802a08000c50428ac800801a57c024c080a29b0004e480cc0800e9b22387c804c7634c402160800a39002190815e08d884031601b2b80164080835d0027a0800a09a3d40006080023301b6008006cb30f400120800373042e10800c08004075945e8802c22f9600040080019107956080020800a3115e62c80288b464c000e0808803001b10804e080abbb0002cc8070087cfbd00006c825408043cf000514801e0801d5d000f50800c82d7f8001209292a700001480be080005308001011251d9001407a71000dca6fd880120,
  0x2d53b400d608524410000308188366640006c8f56a8004810998800d208002a103c9ec80360717680004113ac000c0080003d080013932c1c1005408026290d9d58804407a0b00006d84a84000a08053450235b0807a080694f01dfec804608001c901f770800808095bd00d760801601f02c000e082be2500008880a0080004708001eb1172e9001a02416c0036080050303111880227270140402081e3ad000db08320080061f459d70801e09226e700001c80180892807000034804c086094001a080398b0007a8801208007ed8b951c80ea022900003a0801b8300173480629643e800e208003fb01b57c816e06d038002a080018503326480260801b9d01dc188054a3b020000a5aa02c002424e0dc005c08002b30317fc8034080b5fd0001d48024080013307f38c803e08a555d0000208042b3b1bc00ae0495400016082bf8100006c800661eb58002c080094d0899f08130,
  0x807a5f00028880240893aa500012080b608005650fbedc8016ad22d8004e08009fd0029048030081da5f0004d4801a03f6b800f008001912b7458801c819780009e08016bd2a9c3480121f10e000060800c2f0021a4805e080036d008508816a082fdd300008c86c62563480060080010d080033b045f39001608000a303b79c801a0805671000c38802e1b87b4001208000e321ecb8806608da5c00140801b4f012acc801208019db0b2c40803a0823fb10000b4801408001c90111ac800c0816d75001774802808044d700207c80f008009850061ec801e080011b1ca5e080420238a4001e02d4e0004a0b4ee40030080489701b54480040231fc001e6e9778005a69a8cc004230999000200b3b7000ac0800151d2670880680800a6f002438800408007735e2a80802a080cd1500446480d25f4b5800724cd304006e0ff7e802020804723018d8c82ee080007f03e388806007e5580056,
  0x800e4b0912308032080011b0606bc801829956c00a8080079d02ce2481fc080033b00641482ca1770c000a408c79800241510f0001808001cf0ec0808052080006505a7bc800e0802159003040801e0802c0f02749480180883bf900004c80720814111000130800c08038c5040c88801c0bfb200042089afa900006c806e08033a10005c08024cc8a2800040800745070470800257e5f400180804d9502bcfc807223daa8006a020afc0056149df8001e0ccb3c01a21188a8018808004eb005de881862a5abc000408010a5006bf480960811f87000d68801408089d1009fa08046624b1c001e08049df0005b8810408030ef001eb083160872c2b00009c80140802113059134801e0a808000220801bd100249c80140800fb3232844805408008ef019b6480a271b408003a0800c5b4af244803c080135d000b9480740cb6e4000c080c4f7000adc8004080067f0949d4800e082475d0002c880b8,
  0xd880000220800c9d004d64802605c030000c0370180094080006d16413080900767d000420abdec008601df80006ca7af38013603f48c00e608200270002b0837c08305270001f8817a08000890341c481fa083e6ab0000b0802a080008908002bd01b635006c0806d3900db44802a02d91000222234c40008924c04002808276400260235a0002250196c0072ae7e4800182059f80012080006da23fb48030a8be8c0024080050b02c904808c08029d5000fa4801006822c0062080033508f600801608002810654b480fc081d2c0246081c4a1000db0822e0f5904000c3861e4001e01d820004408001eb021f28800c08078e500160080729304b4007e080065b022660805e08006d90ee3bc80a402915c00342ccf1c0300080640100525c808a2392e0000e01ef0400062b3888001c0321c00048,
  0x800b6f04c8cc800e0c46a0002a0807d75002494800a0800c5b025bd88030080078d029958803e01ec2c0010a8276c0044088f01500011c800a068760000e13961c006005f42c005408bf033000074820ebb1f4001be61cb1c004c08017b3000dd481e8080c24d000134828e080122b4390c080642e9f98001a056a5c001008009ef02eb9c808a186810003810d120001008002390abc0080140dec28006a0827e4b0006cc803c08001cf080040f0133bd00506d45fc00a06d8abc002a036d980006029604007a023ca80054066a10004c047b08001405023000520803c6b0074948242248b2800ae3c74bc057c0800347024ca4801608003b300df9880f29326d4001c080024118be748044082d331000074802808002397c179c801e08007d3049968800c0800871c25b00803008036af011ca0801a617e9c001c8e89cc001a,
  0x821418006c08027b3050a00802a1ac5ec00324497f800102736d8000c08003ad01b5d0800c0867eb5000048803c107b8000320351f4002e13e24004be0804ea10195ac803a0b06d0000c080002508000350773b90042a0989c000e0301a8004c08193e7000180800c204978000281698c002a080003508002dd0a12d100100811f630011d080ae0bcf6400c8108b54002293f9c0003c080565f032568801e0802f7d00f8f4836608007bb29b1408002133b5c0036cc93d000ea08012230fcfec802e0801e1701092080149a3ef800240803e1d054a1080f401c5a80114080081500b2208162080017b0553ec809008016db055c1480cc02b59c0098080529d0221d480ba0800b8903f2008018556970009c3bf4e801600801c7319819881e80800bdd6c7d48805a08000e9023474803a0846f63000120803c0ad23801d6080037168dacc8016047a90008a,
  0x80049d00ca208012339b3403a8042b4c005008018e5000c3480e2071bc8001a080bfcf000bcc804e0801741001238802a03f28c008a070ed0011808000bf13e5a0806008263cb000120824c6c5358005008005d5059e788006083b2d900007c8048415d84000a8da1580002497a04004608024670a9db8806c08001cf080025f0375f10030080023904bed080c20809f9100025c801c0861d4700021c8002a70110001c08113e300025880361a83140042268ab8004ac1c7b400360801f9900aee8802a085bc4003c080217d01a19480e8080107909c15c802001a7dc013202edd8013e01b7b400f60c10600102060f8c00d868f8fc03fc0803fe9000fbc800a08efa0d000060800c080644f00025880080844dc5000068800a080166f017f9480060803ab700bb38801229d1440024d94c1c008c0806443004f1c80423277d0000408000f102b3388018,
  0x1e91540084080102b22d9b4806c0b355400fa08db40024008002770123c08050dc5ee0007e51352c00100804a45000654800e139c48004ec8d6d40006080083f00c040804c5c02980006080833f00254480c808002330141f480ca15b688029a0803e81000e64810e0805b4b003c18802c082647f000130803c080d1410025e8800a3f80c4000208000473d3e408006082920100044c805a080fa43000280801e08047bf00166c8030080193309a67c808408003a10800493005655001ea59e20005e08013c310932c800e17a538009008001f30b2918800a08034ff04fe6c8002080147506fad08012a4515c0012080016703bc1880280801a2d0016088032080d38700017c801e08002654ce208808a24e3bc003665fbb800ba08003f5271f2481f0517bfc018c080c8ed000564827608006a1080095900258100320807ebb0089e4801848cf940006080032900faa0802a080011b013cc4800a800aa8000c,
  0x87834006816087c00040801d39000a2c802a080023bca5fa8800e5c689c00041172ac00420807c31012c90801808001af012d80800e0628e4000a0594f000061cc0a4003e4fa1c8033403d0e000900801acf022140803c080fb0f000288801208002ef0129b4800808019fd00f15480762bdb38007e03bc64000e09dc900018080020b73642080820802ff502b02c81c808001910f398483c60801dd7000840801441f3a8004c080683b0061808002988214000664c630002208001010ca0d4801e080aa830009f0800208005ab0a97d4807e08001bb0ae5b0806cc2f5b8005408003f1029c90802402fea8004014f688008a080cb35004074802008368330001ac808a080062b06d4c08034529e4800920807d5300d8dc81e4185814003804bf7c004c0545f400320801ca3158180800408005ad01ad18803203809c00b80e1a5c00c8,
  0x8004b10352b08032086a68700005c8036085bb290001a08016400704002610bf380034080014b00e4c08002161b8400605ba35c01e408056b1000e7c8050080016790826c800c08269a1000ddc809c0831bfd00035c80cc092e24006c12e36c001062568c002411fd54004a080146f001fe881960acf8c01a006142c029208006c5002358800608061b5001674801ec4d580003008110f5000360813408007db0025a8802a080357100979480840bf25150000048006080329903a250800c080890b0003088034469590002c08008bd0592e88028181908000e46b48400b440639c0094080c59500012c804e0805eb70062a0804808000ef32a0f0803c080028d067188803608000b50260c4811408005ab53de64822408156d700047c80d808001eb018d84824c03a48402a60e6de8003a0718d4001e0803c350004c880180801b651a833880bc08015f7036a1080360824425000b248010,
  0x8798bb000034802408002393644fc80462d4e78005c0800d0f020cb08012023c2c0060080024b008f9c8180081cdf30003c481a8050304014c080253d00392c800408001d312bb2c8006038bb0006e080025700c95c8004080463902609480240807d3f00204c801a08002cf006590801eaa763400f00801a350026d4803005c30c041e5355780080bcfae80022082d4d500009c801806795c000c5bd5ec0054830ebc002c083b1e30000c4801802017c00780807b190006bc808e0894c21000030831e085d4ed00009c8066790728004208001990800239055795000eae42b80078080c893000818800a01c7340012080016701e06080660a1b8d900000c80560809b1d005398800a8bbce4000874111c00540802e3705798c8084081043900010c80b20827397000450825a0800fa70e2cb48024082f7490000648028080635f0028148032d0bec004a808081b3000bd08048088808d0001208078,
  0xc012c400b40cbccc001e080119b044d5880341db020003c01d838003c01f47000420809c970038f4804ec30d50017c0800455005468808e451adc00c82d50b4001e080183b266290809408000c503f348801e08005ab07e3cc808c0815cd700096480b40800ab50f428c808e0f87f002fc0fe28802d028d428001e08266f90001ac80420814099000118802808000fb08003130173b9000802c8180022039b7c000805981c0022080132701e7e0804e080345701421480841858ec005605f4b000c6233cbc005208002e70800955005be10026d7f7d4000487156c007e03f690035408255a90001688158022bb8000406c9f0002a06660c0002080d643004b688010080047f0dbb888018042d980006080443b010ee48090080588d000b94831808117f7001b3c80300800e9b0040d480260802e0d01ce80801808011d7004c70801002e590007a,
  0x800977001d7080a20800641004614802a0800bb7071898809c08005d5006840810e5ab0940138080009d08001bb02646d00f2093ef00034a6720800e40946e00078080205102ee9080f008007bb013b90801a01ae54000c06dcf4001801a6cc0078131804006a60f9f001a60dea0c01200801163003d7c81441da7dc009039b86c003603e89000d243f69c00340aad54003c08001670ca10480060800c955d372080b4316b1800540801f9d17d2d0800806a9c00058080c5a70004b08206261274005e2012e800060909dbd000024802401bc3c0032032170004e0802881001ebc81ea08004ff857ee080bc08006a1473a88805201b084000608020ef001818815e32ae8c03760dce900054a75608003c027390001e2917bc00209cb24c003004843c000c16ad14003008001af4a50e48018,
  0xb5490010260bd1c024627b600005a08acce50000a4802e230cd0005a080096b013164800c080015b0adab480c6081d9b7000528826c15cd4001ce8694ec003a050370003008000c708001390a03b1002008004812264b080280810b830003c0807808005cb0035708018400c20001e08173210002648018080024b0d8174800c71172c000805570c000cb8dddc001c080468d020d6c80608b2474005409aaee300000c802408013df0f8d9c8012080098f001c38801a8eb18400160802add00bce88032080165504269480040801ba7001e9c800e0800241c1780080dc08483b50000a8803808005117d5838804c66e7c0003c080008b0679f8804817f658000c085b0f3000060801208002572064b4818e08004258e59e082888e5730000a84f0fc000cc2a45c000c1b21840002100448003a2981c4000c0309b4001e43a4c000083931d00010,
  0x8016c3000fd4817a114e30004607896c00a201f08000607ec0c00072080068514558480240800071062214801201b1b000240803bb90123a880069470dc007a0803eff001688822208000e90d469c855208000432d62c08034081c58b0019988050277e080024353e100006080cac9006ca4802208042d30052e0800c0801b230b2368800e1363c4000a0816c39002868802604c30c002808bfff3000024800c10c47c00260804ded01715880460366cc00120ae948001e08129d30035348030022a7c001e0db630002a08080ab0161ac800e08010030573e08040086b149000060803e08004e1010dec80160800dcd1bd33880120801afb103d94801808006233c7cbc81b89ad12c006008d81b100006481f8083c78d000074809408029870923648186081f03900075080240802e010b99b88014061460002e081c80b0011f4803c026664000e0834cfd0008b080d205126c007e,
  0x638988006208036bb005684803a202fb000960800f6b031164802a08754f7000030800c08001a30800283009439006208011392dcafc80464f9a28000894f2c800840fe87000d80801b83002960800c0801a7b006e78801e0868a7f0000dc805208008c30b500880500800f5b00c57882220810e65000f74800a08001b710d6d08060bad350001409d4ca100000880120800cbb03741482a008159c10000c480d80443cc001209d271700001080340ed648006c0830cc500009080781292a00018080013d06777080d2080017b0101ac8026224480000ad947fc0066080160f021ae0802a2decc400543a551c01460c38a80456a483fc00ae080078b00cd90802e0801e71010c748026358088000a08005cb005bec802a0802a13000900802459edb8000c0801a6b0008a080244f83d8002c08000474d0000803009be60004e02abec0010838d4c00420801d4b003660800e,
  0x43d6bc001c0800f5b0326f480a4085659100004480a63283e000b60818d090003148024192f64004808040db00058c8016081dcab00015080de083066b00011480360801e8f001a888086bdbe64000c080158f002bb4806c024ee4003cbd74e4002e080010708004b10111d9004a04fdcc001e0c9db8002e0e5fbc001e8dcdb0055e09598f300002481861001b800080800a930fa9888046080a2070007bc803e08a4f00006054f2c002a08000b301c2508048080067920e280802a080563f0132d4802838880c001408011c500127480b4032da40108080024101e70480660802231008890806408c5f9b000078804e13c10400a208016a9010158800e0216340018082463d0006ec802e621d200036035ed4003606efe8007a080901700284c80120cf770009c08000df02e958800a4caa240374080018508001c900e1ad0364030bc4001208098c300ea908024,
  0x80042d00b94c800c01c67400265a7180009008002417302e0802803fb700008080037307d000802aa5831400883e8b24006608001c901c2f080a208095090062c480ba0800cf702b668801803cfd8062c08247af00013080be1b19140044081d4ad000104800a080002506baa8800c080033b00cd208020103d60001e080003508000611c9e95001c09e45400080800fa12f713c801c02d864001a08027c10055d080121fb9dc001c01cd04000e0806217001f488004080098910aa3080d208047990076bc80924679a80024a28e60002a080e9e70015dc80fa0800b470023e8814c0804bdd004cc0802808052090090f08030080010f080011b0c1d11006c065568000c08179050013e080f60804679000ef480020801acf108bf08058b986800156124a94043208029ed018ff0801e0d8e94006e080727700e728801e08200b30015c4803a13b3780020c196b8011808000ef080025f068fe90026,
  0x80028d01f5b0803c85b9c8005a08045c700178c8010080013d06813c8026dc7c680064080041b01c7d080206c73700048080003b08002bd03dc0100302d8660005e0ebc8c003808005b3030c8c804008b486f000054800608024cb0d3338805c080040900a790802e0e96f4000c24c174007a04e2f8003006c86800a008001cd0800277077bc9010e1b905400020816e9b0003f8802a2206cc006a0801a510221a081e20801a8906607482e20426f80052080004908002f9156475006c08016ed000e4c803008214cd0001d4803208100010000f8807c08011a1416fa08042081cbe300039c81620882bbf000048802a08007ed00606c805466228c000caaff640002080434f0013c0806c0576e800b8568d28000825ae78001e0810d1b0001848012251368002a08034c90031dc80640802f11049b6c801a0fabf800460935c4000c08061c700189c802c0800fe9009fd480f608007730139708076,
  0xd1b90001810e58000220ba62400020800305037b388012080bb690041e48076028b18003602b404002c01ff9c001e7d80b8008ed31ae4047c080061f0026748042080150b0026b0809c089bca50000c883b474e81001080810f570017e0805808006c500ad70800c059f2800666118ec0014197264002259112000361e35940060080156b2b2bdc801a0800151666280801008003a900bd608012708aa40024142464000608000b33116b8800c0801db70b7810801a0801369016b1480060801a7d00b47080220804eb30148ec803c607f8c008c0803b230074b48066b09e1000a20800fbb0648ec802e0e6fd0006608016b5001a04804e080033b7f96388018080013701d9b88024080766f000210801859c340007e66a1f401da08e45d50000308098094ba002a4100001315da8880ae0801c33004af4829a19e0d800260800a310fab748006,
  0x80064161bb8886da6d9754006c08b10d100001c80460b87d000602024d000327ae864000c7db48c0052080006b08000bf095a91001e080144500a7f4802a05f10000300801e0b0199208008080024b0800463011ad100480f920000344b60d8006cbff1c0001e0800101116f7c80ba0857b27000090806802d7c0001c04d8c8001403d220000c035a2800760823687000294804402e15c00060ea848009a08000c50800265017455000208155e3002e90801601f6d40020dbea640042030ca000ae0800c11015334803a0802b8d02f7f080200cb990000a028a04010a08dfb8037c0800c890181b08120080019903dd10817a0832ef300075c8126043e30000202efe4004e05ac10000a18f234007e080014b0800409022bc100500804c7300d720800653e85c004e0802d6508e1a8801c08011630828c0814c01f1c800ac08062fb0010b08050,
  0x36ec4004e68a8400026080a56100422c8004d94904001a0806c2b00f20880405d2328001808007370079c88014bdafa0003c080087103cfe8807e08022bd00c13c8090080023b02f7948078080161b233cec803c0803469001fc48046080025f02d648807e0802b3108256c81fa08b6af100002880700808df7002928813808000c108001156741d9004208064c901c50c849206063000180feac000724fd39400d4080025100e86c808e081e63d0000d880200218d800281e69d800680687f800460801b23007d7c800208011a1001018800c04ab9000480800935005180801e0874fe10000c48036055a6800060830ddf0000d480540829b3100007c800a08310cd000150807208003b9579444801a303a78001e537c2c013c5953d400a4217afc001808092470029ec801608005fb3895208038080244d002ad0809034b950002e68856c006e22a1c8001c08002410067e0800c,
  0x314e0800122648c4003c08013ed0216fc803e0b3fb00094080006b151ab8802c08000ad08004cf02885105d4080b15b0026b882ea0c4c8400300801349002c0c8004086f65b0000fc8012080006706d6c880440802881000b00805404997800160831ff90007a48018080913d0002ac800608ac2eb000030803808005a70d5e80802a37a534007606edc0004406f68800542f135000481000029292b8080280a9c50007e6e175c000208001c1011dd0802813e4200002080fc9b000404801c4af81400a2080f4ed00012080925b4e24000a08002cf15fb58801e93330c007a0525c8004e02f134010808008690071ec86dc01bc24003018000111f7ea4c192519c30002cd37c6800100800e9b03dc988018080204d0055988012082521300042c801a0805a7f0004d080184c7360002408077ad00c92880460800db700273c80180800d1300858c806203d978005e,
  0x80079f00f91c801e08fa08000c08004bd087fa0800a08026d50b313c8012025518009c0856263000030815208007d3785c7480060814400070275a600030156600000e04160c000c1ec9bc006a0800bcb06961880080806c3100d198809c08eff7d000010806a08015650449948002080020b0800241018c39002a06351401784fa0c4008a08002dd655f8080920800107092c8c8010037974002a5de9e800120809cbb000c6c800e080033b00e00880120800d3d00e4ec800c080980b00d2448060080316100772480b22393b801dc0800fa3022c70843e94118c002a1b67c0008408004ff005218810e046f4c001208002b31deaa880524f008c000601c7280026a79e1c0010080268300123c801e04b060004414e9580016a367dc005412aa64001808098410004a4802a080023b080028d013bc100bc0801391060548804e080b6e10009748004b091e4007e,
  0x810b0001c023bc800980800283010e288004080cff1000300801a0925441000014811208107d10001c8808090f9f8007e26600c003c4ac8b4008208039830265b0807a01d72c000c0474ac02d0a4fc9c001c2edd6c000c58173c0042080d38700165080020803ae1001054809a080010d0396d8800e0804531001cf4802e08d600012608184fd0000cc808402be6c0314ce08940190c22ecc004808026150bf34c801e042a68006e080099b10c3f4810201d008008e02da8c00620a47e800842190d000fa0800e2f2fa594804e08003351113c08108083426d000330800215121c001eb183b00060080085fba0950806c0c00c8001e0800aab0494ec803c0800de50018f480460919fff00001880c24301e4001e5cd4a80088080ddfb0005888072086454011440b4bc0452080013d0130b8801c085b96d0002a08056,
  0x801ebb0289e0825a27f59c018a08000e9011358809608230e900015c806208072550036c8800c0478f00022042bf4002408003d7006fe4801a08001af08001c1021071000c363de8002a51164c019013ac3400bc01efec000650fd80000a081520500062480481f6bfc002a08006ad1119d8806e0801d95001bc4802454e7ac00180800c83051f9480d008005bf4f1064801e2a1098008a4cea74017c41431401960806f8f000660800eafc2bc004030ed5400420814263000c00802a139fd4017008026b3016c3483100800a9f009dec804e08459d30000f0802c08037f101098880244baeb0001c0852d7b0000a8801a08070ab014f848060084165100010480f408001d304233c817c085929100023c838a0803b7b000f50801c506208000c30fc000072087fcc000e29dd00000408013eb18d188801e0800d0f00267c800808009c701eeec800a083ceb10000788014,
  0x8bccc001c0800b650018e480543a64c4001202a648002a080073701fa648012080006574bda08050083a861000280809a1147a4000808000a74fc3f480480804177001f0c81120800be10ce4488092081406500010c82a40453e400140891abf0000dc801827cfd4012ac9fe7001dc03ec6801c808036ad000cb880d82d5618017a076064000a2822d0000c0800c0b016e1880788dea78000e04cd5c007208013670027c8802804dc280006082218d0010d480060801d23002d008002080863f0001fc80d0499ecc000c08002e71d0c4c80060824943000b5880202ed4e80022aedaf4001ed4035800540824d2b0007b080a40803e2f0008f8817a08004c77753e48082080300d002fd081585f43e000e248e96400840808b9300980480bc080059302a74c801c354b4c000608004cd39adb880260c2764005808045530189fc819408020c5002ccc818a,
  0x8001c900a2fc800e09c8d31000008804c0819d2900009080b01509500034508698017a08003c7421a94814c08040f902898480340812b3b000a44803802b0ac0070c5d534002a073ef0000608130af00210c8026081ba190006c8802208007f7006834806e62fe880006d6d324002e5c3d30001e0ccd74004e0802803028c38808c577ca000c0020560006a0800c8300c33c802608007cd027200801008014b11dbda080080803f0b00067081320802c23000a4c81300865b93000054811a08010030017b884f4bc3a50007022d1f000320c7afc001c8f1c3c001a52dcc00010227b20001a0803623001b9480b2080021d006fa8801e0801ad5002cf480740800925003a24801c083649f0001ec80a8080110b065ff4808a080019902bab880f2083dec00360819b0b000a1880460802f0b01e81c800608001e75f532080d4bd1778000607e2ec0024080346300f11c8024,
  0x803229025eb8801e080e7c500017c801608000e9018b40803e08c21f100007c801008000b502e73480360890a090000488006933744000e080241902f890801825f6a00070080321700690080120d2b94006808003cb545404801e08007c3029b708006327bb4001036797400d2053400006e080071f00279480640801127023b8c8024080008b452e8c801408002dd0056cc80ac0800259a1d1ec81142bdafc01a402201403800c013c009408009eb006f3c8206b053100028108ba0000c100003d9b686880020803373001d54807208010bb03e4a0802e09806df00000c802c0800e876a41c48066080074f0091a080480800cb30eca70809c0800bfb01e2c8802e077ff4003608002390309f0802c0caf2801840800ed10bc430803c0801c13041f2880140801ead00df708004043248000e028844001849589c029a0e4a5801da080125f02bd8c806006eb1c006408185e10010748024,
  0x80239509ccc480060e9080003c0a6588003a137d6c00504edd54002e030a680038080050b02d2388024224f20001c0801835003168802c15c5b0000617bf5400709f962401ca0800dc704b71080d807f7e000120804eaf01001c807e23330000b80508b001460809bcb00289c851408007c3026c7c80140806ffd0104d4800407848c001254d008000c080175d07f230801a01e7ac002e08000a70b8e6080260bbbbe3000004803c0818fad0009f48006343390004609c2c40014080efc5000c2c800403b724004e5ef7b8003e080398300d9cc800c01cfdc00060bebb80004084a75300003080ae08047c300069c80660800239086cb880f2caa1dc005a3006d0003a086e84f00012c8050323534007008002a500a074801408001611b6b14803008000ad080017f019eed00820800b3f03a89084e208c6eed00001482560874b6f000060805c,
  0x95a1a800a2080082300206c80466d9ea80008509318002810b49800f608014e7001bfc80300f7e84008c05f39c01ce0801ec100aeb88024068fb0005e082569f0000cc8140080351d00d15482d605a988019e094ffcb00002c801208004bd068fc8802808c3a090000188030c20178003e080663b001a6c800a2f69b8008a080107903780c80ea1c15e0002608318eb000074804c0806c190007a480360802359004590802074fcb000060a0210b00001480760800ae5002688800210a0cc002808029d50008ac8008080a715001cb48004080007f080015b0716350048486b94005008a95c100004c807c101b1401ec08000970322bc80908412cc019808097430001bc807e04de2000ae03e6dc024601dc88021c0800599ace0008012080224b000aec80208ec924003c081ca4700100c8006080993100f118809a080872f0004bc801a080019100e15080040889dc7000048800e,
  0xbe048003c0803e1103b87085440803af30129a8802c1437700004080677900bc2880020810e890008fc8004080025700d3748036080017500b3d0800208025bd03ebfc807c080025102dc0c800ec470a8001e0c5b240028652ddc005013a8b4002e080158305cc708018081b0770000c08084046758004e4880f40066196770000208053f500b56480dc10c95c00080800277008ffc81486b859c00202050e4000a0810a7b004920803c08002f54125a8804408002ab00eb608048080003b35525080040441180086086772100016c802e0801cf3000ba08050080010f037580814e080043f47b68c80320800133080038f05b58100ca0802db305733c801245bcb800980800101035a9880e4165130006009532c300001080b408072cd0003b882260800d0300144c80e00815f5300012480fc030584016c0de5f40006080319100f3c0804808008290105f080300800097060db0802608001df01103c801e,
  0x80166d02143c80240b5a54008208072190007f8801e01c4940030080038f81521480200800805013a74800c1433b400121e16d000400816579001cb08006080636d0071ac80260fa598009a0800eb1006b04808a132f9000501ad790032808000c7048ea08050161680005236450c004e0255c0001a0800295006bd4804202b04800120486a401e62d06c802d008050a100f69880f60e62e400160577e0003c0363d800620807d3b00076c80e82910fc002a16ab800018050a300018082a451000120806c08010af018b28800c0901efd000030803e0801b41001604805e08000530c5ef8800e17572c000609b45000280e2980000e085327900009480ac08020e70551648006080002b245400804e413c9400065848680042080094300452480c20a36f0033a16f3140002080064d04e38880705c69880008,
  0x817b5d000a68802408028130508208020d50be00016080009708000ef29145d003230b7b00030c7f4b0007008003fb009d5080063fd284004e0803ad50302b88014080033d00ad008090080151f003e2080d8080028101831080780800d3f04dfc0804c08001cf00a5488060add6a8007a2ec48402440801529000e0482d60800aed082a4080140801cb50029f8802208001390acdf4822e080003b08000891308a90216080010d08001610fab8500180800a49005bd4801e03c36000200800287148a2080ae92c4a400180420d4000605f198004c020850002c0c0538003608038410191ec80960800283098b00803c01cd78001e08069bb0006d48034030ad4003608001371403588320db55a801a8080025f008cb88074088d000120485fc00006d4f27c00220836c5f000330800206b6ec000a080160712d968803808007b500cc88803a2920140432083084d00051080320868323000184800c,
  0x31428002a17928c00967db2a8004e1c9adc00440800685002d148036080006d52ede8801c087f41b000150805602087c003c0c97b400c4080132700131480240a251c00ea0802a5f0028f881b80a265801840801e1700b0d0801e0801d991333a48012152f70002c080017b080044900c9f900600806c59005488804008011c30e2818805412eeb000cc140838001a16af3c002208003b970e9c08006d2c74400208420ec000aadd720003608456f7000054805a0951c000121af7cc00262a2510005208073c900f0248026041e6000fa0800b1b00de6c807208001c108002ab0481090026080067f01aeac8394080144d00336c8038080041b01254485e2080001f3354a080182b4ed000361bc98c00520ffd200002122d4c001c167c7c00781778ac001408044f90153c48034080044f087d2c803c08146b90009fc805c080775d00637c8046,
  0x94780800260802ba3000c8c8012080128f078848808e080986f0033248096089aaff000090803008018df069c30800e08052c300046480180801d9f0016dc80ca082d553000870823008001cf020e9082ca08006a3017b7c838e084049b0000c0801a080bf0b0001f4807809efd4001c0252b4003c371ae4002c080038b13c1a4801c1084d40026c1e730004608026dd0c987c801eb827f800c2080292301f49c80480800fd931ba948024b6821c00400800773d3aafc8026080002b13d0608028080370700783080120800be1074bbc803c02fc4c00087d446c0022080019104fc20801208088670005dc802a080068500f048801e08003ad012204800c0389c40032037090001c1fde6800a8075cd800d2a506cc00c008003f103966c80bc022f9c021a0800269070308802c0dee80024c0807e91000e3880ae0800a67004e8c822e52e2b0002808032ad00c420806c080351d037ed88048,
  0x801f9900a3a880c410000295acc30800c080042702fd78812001d4180038025e58001203346c00302d1b94015604bb08010c3feee006240802113003738800c09348000122841cc00140886cc90001248046041658001208003cb0aa94c802a08004ff0097b080029694c400060c89600066b4a7cc000608f4c8002a08000e30221b4800a080162500e6a0803208003b90639d480d6080094f013c508128125980002a2e6fc40034080052920f7cc8036081564f000198803281de44007808006410ec5b481da08003590aeaf0805a0769ac00dc0545640150bd79a40138082030900030c8032083fd0d0000508046081865900146482c42f23ec001a08008f5004078806408033350110a080560803d1b000d3480d20800c0b0014f080180800059101aa0802e08104cb0044ac802a0800407005bb0807408129b5000bd8808e0a04c4001408011c300cd64805e,
  0x80746b0037dc800a080016f01f60880365658fc00564dd82000a813f1300118080127d002220806816f8100070100e9005b48942c80006080143303730c801c0800293008cf480c0283494009e0f95980042067c0c006a039f3000a8047a60000c01ccc8000802c1980084647b70002209cdabf00000c803201d48800402c8ae8004808fc28003e080008b08002a50f6335005808000176228fc80480356040062080fae70006b880640804787003b108018080dfc3002b8080420803fad008bec80146aa9140046080e34d00016881261d910c032a0941580180080191517782880380801b6b0057c8803a080015d080017f06fb7d01c20b664000e6080750700e80c8012c982900048621d40002417dc680004409470001a08001fd1d758480fc080021d5879ec80185d0be40018080314b02096c8004080075706b43c8032,
  0x803b7b0014d4804005891400128281b000020800f0d016f04804e2bc9100018080408700592080820816f370002ac803808013f9000c1c80900800409277b0481fe1613f0045009f949900001080100804b1300525080440873445000058800a0800337006d44802a724ce0007e0808a4100af8c81bc6cd674002638b96000240207f800100cbec8000e01d7740016080050b075f30800e080020b028d6c801010269c00123e943000502f5d90009a08000e937b63c80d20aa1d800ba081df990003b4807208011690018c0804408001df7cca18810c080041b08006f7006de105901b5f000030080112738f0e0801c5514d8002408002410836a0801802925000321b3544003408001bb14c88c804a080103d000f70800a08009891845b480ce08001330505a0802a080836900253480340a2dc2d00000c8026080269f0017088058080036d65c6888026080c7d5004bac801001d0dc0038,
  0x80496d0011f48020626ccc007679ed68000c08004251152608026080011900cfdc80340ac74c0012081357f0002b880422bf86c00540800617019524800e080033700c50080c408107ef000468802a0800a31004e0c819e08074a7002838813e082cc570004d4809e0803d8502adf0810c05f9e8019a080d0150014a48054024b9c000c024634007608003adb4fcd8803e1b9b540010080003504464c805a08003b30453a8805c08001c93843d080c091b6b0000a080514903699c807808060bb001ddc8038080010108003cb066c75019c0800f430130148104080079d49b88c803408003a9005c04801e0605280030080033d030378807a840994002859cf3400cc082388d000d4483240802e6f004e9c81fe11d13800240804bb30113708144080c5470055f8803e3148e4002208003010a9de8800e5fbea4002a5301680024582af00022080026908002870107dd001a08000a316dc0880a0080013303acc88062,
  0x3eaa10006408002e701087880a8080033b00892880269108ac0016054de00026080008902d49c801e080389902ea688016027864007408006fd1ff594802201fb00002408002935fba5880c85731880052080477d00102c802a499d10002008000c502f9f080129316f40012080055d097018801808033d30095988012b3da6400420814cff000d108010048090004e080321700c96c802608013bb0068d8803c0203f00066080259701351c808ed2e0b8005a07fc5c02722a4e50001e71488c005283ded000260801565009de483cc03967c011a0877005000088802814b18801ee021574000c03fc140016080013308008bd00c4f900020400f40022a0b12000066f75cc00060450d8008a0b6a54001a08010a3265b4080b235289c002497f7f4005408004a90c2d3c801a080116f005e7881ae054e7c003c,
  0x50dac003405c43c00420803cdf001ff8801808010730810788030048fa800440800e21010e20800a04ce6c0020054ed40336080115f1977e0800604391c0028080184d091e548018080a673002154802a08000b303b9408008401b100010c38910001e6b86d4000c0802867040bb48008081215d0002548016080222b0c7380802c8420780012080013d0c823c81606ee764049a08c33830000708138023fe000720826aeb000a34800a0831d4b00040880360860c55000054807a082513f000a88802e080041b00cd14805402061c001a080006702d5f0800c72e2a80034080035b4c7850806c3c4578005631123400100888dff000024801808015c5001a1c809c08099cb00018c8030552a74003c03927c00420800295014a4880e6074a34000c081a37100094c802a0f4270004801ba6005ec129738003c080314b0186f080780801ae31b3d208158,
  0x4d4a8007a0a24ac01a2047550005a080b68300060c80ce137aa000480800f67011d5080120800c2f09cf6480a608003710055208008c65ad0004608000a309021c8006297558005a081e67d001674804acd5df0001296355c01d804f194010ec2a0c001ce65298c00320814e8b000ec080220e7ef400860800199049670801008045490067b081ec031c6800d40603700030080010f08001c1027bf1009a29c9ac0012080121f00925880c808005c90800925002a2901660801b7f003f0c809eb52b800036080069d02dd9480120c46d0008a08543d1000044800c08000f108003df03b705006409f5c4005009a543b000014801c0801b9d000e64805a08005db01b3308042080946900cdbc804a14910801b008004ff014bb8801c0811905003e408078056fd0001e08161050002ac801e7f4e0801461ccffc0144080085f09154c80160808717006c4881803b1408001a,
  0x80018d30aa5c803c080172313f3948034080076d002664802a75f408003c035f10001408014b100141880100803635013b78801e080230900396c80ae10adf0001812e16000203152e0005e085e9c00c208005816f1d60808205c3ac002c0820f0b0000748016080247d01d68880b408016e5020f1080c608003cb08005510045e5019808001a308bd1c819828aacc02520833ecb00006080c673fe2400f211b4500012046f64004e0802b9901a390805a0801c810018048042c9cf8800600800989020e1881e006f518002a1f83a4001c080022d04df1c801406fb6c00be0802363000bb8802c0801c8b005930800408004eb1034b880240800665009a208018027f30000c038dd8008011ca280142a98e040378080841100032480de082904d00007880de081413d0002ac807aa74b68006a0838305000474804a0801421185570804c0800c9589d708800ed80c14003a,
  0x800c8900ae0480ee040998006e080009d0219448016080008b0371108020080a397001010802e0801f0d04392c800e4954e800060801b41010cac80160503a000b608033790006748010080785900972c8008085b87700004c8016080046321469880140802d1d001450801e023a8c008e090a9800420801d69040dac80ae05d9780206741f440624081857d00128c80c0080030174014c8046080a52b008d4880120800515019a1c806c21dbe4002c0804ccd009cc480a8cfdc3400106dd73c00320856b630000708052080010f8855f4804a4473b8000a080082912bb74808009b665500001c8010cb7cfc002008000e90800185050add001c02c544001a01e5f8000a03522c00c208546cb000040808e028e9c0012080035f006c0081d60802e0d000db4825e06672804a4080078b002450803a380000394d5f4801208000df08002390a6c390018518e680002080fa7b000d5481080ace4c000c,
  0x8a92c50000b8804e081b0250001f48070080be070002dc809208007cd5cb37882c80804d950016f8801e0685ec000c080cf6d002124804208005ab00531080180b4a8000122ca02400140425a400640fefc403aa032f38012c4eea40002201d544002425995c002c08004699319f4803a08016ed001068801e0378fc00080809faf00b6cc8066082bc79000230801c0802beb027018803c080009d08000b3027ea1005a0e48940020024be4000c0800c070047fc80660802f0b08fab880240809f6d000c80808e591bac003c088b52f0000cc816a02bbc8002e080325d00d32c82c41df60400380462d4042c0b4214006a0819f850004c880682387f8001e0ac7b40052064128007232316c001802d6240060154d9400320800a39002470803c0801ae3005c38809a07101c00840c4a34002cdbfdac000608373db0000588012,
  0x8022a30c6f6084a608035c300452c832e1ff668015006340800180811f890001f8800e08f1a2f00001c80120613280022121be4000806aed400240319dc001e082920f000070806018383000400802ecd0012f0804a7264b4003c198eec00c0080153d0014ec80104ec4740002081eedb0009a0800a030d8c0006815400000c588798001208000e9012c54808c0806719000314811823e8b4021608033eb00e6708140022c3000780800cfb020ae08418a1d6f0003e080013303298c806c103a7400044169f4004242063000c65c9dfc002a08016b50ea330801e0d454400200800599051904800a080134533f42080440806d990007a8805a026804000a08000c1080034701b9910032222784002208009e30e04a8801e080b6e30028bc806e085a4570000b0801208034f1000a0480662dc2e00022156ec40020059ccc0192,
  0x5ceec000020828d1700014c801283ceb8000c04868000760806e030038ac801422a7ac00f03636ec00dc0807de900117c801e0800c91838368801e0804d0f0179048002080c9eb008ee8807c08000e9023ee08014ab3458001608001f305ed94800e082e32700031080220802b3d0005c4801a0804a8100df28803a080032900978c808c0407b40060080a2d7003bfc8024081d03b00142c854694151800b80826261000828803e02402c00f00b575c00220467b80164dba88000461953fc001201bc90002408000e902f5388012270714002a0816c6300015080720805e13000264807e080d945000510801808002952f5e008006d2c5040032075e50003a083a4c5000444809c085dedd00009c802c1795ac003a08016bd008598800e332c74004e04b6a00052471f3c001e08003a100f1808050410720003c080006b08002cf028d6900420639340022,
  0xaaf650003c0809185009d188040080093500817880083aa22800525a04d400b008015c100a3cc80160801181004308804409012b100001080b8c18e4000567a747c023e080059f0038e880b4080abaf00027080b408010fd00c4c88012cc8cc4004e08b0a170000a8802008470dd0002a8800c080c24b005d508010080015b097a10809c065c580086080386f0007fc8162080021d08868881ae0800ffd002cf480e610000610952a080120808c9f0013c4801e082e8f5000a00800c83ebc80010081c391000138807808005a7003d38804a300e74004608008830ac5d8810a90b6fc001825c78c002e08059d10012d8802a080435700198c8014157f84005e0800a7f02e26080080800abd0055d0804e22702c00220522f005e208005fb005d84801e0824ac90004b0811c11d458001808027730db398800a08000ef055f5c8020080082132ff14808e0804393054f48805a080010708002a5041db5003208000291d4e0080a0,
  0x2c8500044080009708000f111276900340865fb900024080563685340028080081548cb7c8188080004304ae8482520808eab0087108060080002f08000e90873710004080b755000198803019fb480066080025900bab4801408004d5008a64800a080011508003d101c921003828631000040ab2b8004223607c0002077ea001722d4bcc01dc0c40867000004822208003b33e3900801008000ef05fbe0803227700400160c009000602a9390001408003552cf2588070080800b011f588144081b149000600803808029a10a7b708076081c8610002ac80c8080b7c100203c80161bd7580030080a4e10028388002080015b06f284804608000bf0ff7f88408348f18001408176030020c0802e0801c4f0a346480680821d4000c02363c00d008052190005c480de08064030035a0824e2318cc00787ecf1400f4676c8c006608008cb00b9a08036054b7c001a0806fcb0125c0807808000d30a6f908030,
  0x80a7b100ae94804004acac006e08079910014188390080dc0d000118807008002e3005358800661401c010e082407f0001b080140800a85216328801008001cf0547f88044958c40003a080640100416480cc7e159c00082088c4002408001f70a581480a08d692400a4020414001c081f55f000294802c080461301e7f482bc0800d3d06db9c80140db45400a8030a24007608015c1068f88804a080035b00b3e4802e080052f177f7880020d19b40046b1049800660800eb93506ac802408000e3024b1c804a08000b31069c0803c029a0800a87ff088001e0829fe100005c80580930acf00003c8048080491f00075c81b8081aaad00022c811491ac2c022605dee800063425ac005a080006d02dd38804408005cf8122d082f844b7a00104080ad450025188012080016102b96c8016080047f006ac880380802b3f000a8880420a172c0004080059f00c26480060809f9500240080a8,
  0xf2304004a08011690051e8802a0833f8500028c8060098d140046646c9800480814065002538812e057a24011808017d5003024807e09c630001e084871b00030c81402efe64015408064750004ec833e080035f3605b081300804f81023310807e0349a400180800dfd007794800808018070f074c80645c679c002408003712bc9bc808c08053fb033e0c80060806d4f0002c080400810409002f40801ac14aec002408008050021ac80341d57ac004e2001c0002008052bb002d8081368558c401340832353000064814208057d10005888056ab6dcc007e081c579000080801004cc2000a4bf1e38015c0ab3a0002acb2a5403d208038e300acb8803a064cbc001e0dfcc80012080808d000a748060145d7c0008080718300041c801c08128e100030c811a0da53800f80802fed0024b88058205e780042080127d00144c803c05b3d40014,
  0x949e78009202870c031808002b305d50c8022080102b00fcf080423348fc0012080890b00d3088050ca71f8000408008db35d9c08122191984011808019db0f2fac8098080b1d30072ac80460801271067410800e01c474001e08005cf01aa98806608003591d340482da0851637000078803601a934001208028130020288170080134307a828801c087473d000030800608005f30039cc801208007790066608006b023bc002426ae7c000e262d5000360808cc500179c8048080da3f00349c80d26ca37000e40805e7300320882460475dc00d0082509700051c801e5d2b200002080004f08002a508930d400a281598000e080047f0079e4813809e49401b608017ff02b8b083cc0800c83001748800408002c502ae70806c0814e130001988038080892d000f98804c0b5bf0001208040210005ac80240800acf03a0ec80062f56c8002608043ed005f24803a08007f70942788008b51d080046,
  0xf4a2400a8114c4c008e080c8570028c8806608023ad09558c813e056c70014a08019ed01c67483604285bc013e080041b08005570064e1007417bb9800e8080a7bf000618806c08008e905e950801e01c98c00aa0d6840001803a0d0003008023bf002710801608041cb0008dc800c0319ec003891d714001e08028070094c080040800685003e8880320800dab03dcf480040a2b4c000e0804813004ed08070080065b1c0b908152071f8c01f605e8c000620c709400c003916c0120272e34003c0d3a6c02dc25585c015a0804273006d388078084bc3d000078802c59aef00006081300f000e248016085da450001388014099cb000240e9be80022c9a3bc002008092d700bca4801c49f7ac000c0800e590820a4805a0878c9100006080240815d2b002418801e080016f06bb5c800c080269f000d7480060800301037098803208029650007fc80d6,
  0x80033500e154807e080003508003e517bf21009c0841837000138808602277400ac02135401d62dc00803ca55206c00180310a4009c0800481005ba4802a08001bb04ba988014109160002408114dd00021880720803f7d004964805208007130033f080b0203ff000461c6e8400140811ddd0002e480222d07c8000e0482d4000a08544850000a8800e0813e0d0021948006264d60002a080292309f4ac800405d72c00500221fc002808046c901a2a4802614774800960800d3d06d9248034080470502e134805a082603b000c0080080800ffd002150849208009ad077594845408008834b4e0c801e0e46d8007a0801ad7060d848030dd76c4002a080e6570034c0806a08068390004448020099ff8100001480161fc500004e02bd04003267160000528fcc4c00080207ec0016080025f066de0803c08065710011e8801a257774003c5e6cc4000c,
  0x52cc9800445f3f3000460801cc900381c800208008c300e86080580805171004410803e02da0400282326ec007808009ad18a6a480da080050b005d80804c080103d0179e880fe080033d04b8cc800a0800053080017b0a73e900320800425009b84802e080032b08005db00b86900480800e71001f68801e08075fb0070bc800c01ddfc003238389000880800397010d40804a0cf164010c2ed1b402de080028308003fb01b729018a080562f006d8c80980b3b3c002a0808509001ac08046037374000c08000a3031f44801e873720001a08030bf000794805828f674000c0a7ea401081ff2cc00c80b34c400d01fdfac0092080aa39002180816008001192d9240800808127a300065080fc080002f080052708fcc900b4427570000c08052c3036d48801c0c5d0000e41cc9c800ec08008bd001a208088080017b15c390806216b59c004232f15800300802c5700c6288016080821f007e6c8030,
  0x80028700b2c0804602eeb400aa08001250260208018057190002e080094d088e3c813a20f360004c13a26800080801a7d019238803608373eb000044800c088f9c00404be9c400240801ecb0083648060080d981000564800252cc48004e60910408200816ac30029f4808c4d7f4c005a0a5a000058080059f0082b0800c02e248007a0801b6b00259c806a0661b0000c01d8f800860408340022021d3800365a438c0030080201d00911480200809cd70028fc803c0a7cd4000a4e351000120800b290022748002080040f445eb88046080006d15ef94804808009eb07c05c803608018e503dbc080740800a57079da880402f3238008c04ea40004c080009502227880a408b160037201afcc018608020b105a5f080820803cdf00146480328260b800a0080158f14eb78801e3ceb1400200294ec00960800d8d0057e08034,
  0x8f3c130000248032084a4cb0002688070080010f00e2688066099043900000c8044cb410c003408003c71f0a1c808a080433300043880120804e9b0010bc80fc2b8c0c002a0298c801642af6b0054008006d3008f30800a080b729001ca48044085e1c00280badec002c08b0fa700001c82220801f3903f3b8805e05063400065b96e00080bca82000240800125080024100d8890102080a80b005b24806a08059db015f00801e02b1640006081d3f50004c8804e08000e3080018d04334500021a3818000a0800a930021e48068a743dc001887037c000a080834100afb0802608b3cd70000148052080015b04bc00803008000df048c608012285ef400840fe2a4017a1a0580006009e940057627c594000208000e51782d080240ee2c800280408a800140802e79079db0801e083bdbf0000dc80785b507c0054080026500ed2c80287482b400180856e490001bc803e,
  0x8003c7069ff0803e080134931fe94801e0808e8004c346a40002402cbf800260800b030029fc800a263868002a07817400ba041af0000e08081c7000254804608017f3004c088038080a4c50002a8800a01ad9c005a0800125120cf0804808000c70495608006094aaf700000c801808002ab019c5c8012080b53f000f00803e0c5b6ff000004805208010e70ea2a0802cd012d8006a0800295023acc80e008ea5570000348124d5aee400c01b294c0122026d580742615b3400e0043ec40042348e60003c080061100f11880400b5548000e5f6dac00460ac98000500c40a000220c6aec000c080159b00ad94805003d034000441187c002c2eb68c001602407800080800a7b0934e8802807fb18000c0800043080006508d421000e03f134006608466690001b88018080062b8eb998817208000b5033f9c80381cdf2c001c,
  0x4a836800204c14b800640800061bd55b080141e41780046080019908003b901f02d000c0807c6700f2648128080040900aacc802201e1500096080499701a6dc80060808e25000fa880680801ebb00636880301fec58001e08345d30001cc800c0793ac0010080715901623c8014062f3c0022080080518ff48803208083b9001294821c0613ac02fa020858002208ce6b3000024804808001c103b1b4807803ac8c00260ed448008808117670001c880d863a8a80014081cf0f001cc0806c021d58007e043a2c003605c60000220834ee3000114801e080109313fc80808a041244001e0804fbb0004b0802a1eae6c002a16ed6800380805aa1015d8880300809103006098805a1236d401920826beb0000a083de2370bc00bea97388002a080015b019b0c807a3d10e0018c08002bd02f5588072081c74500013c802e08003050ee908802001c2e8001c,
  0x16a8e0001e082d2a700008480062a4428000e0800679070e5c803c08087dd0009f4816c080188f000ccc804814f2bc002a05203800320481dc01d41b60ac0012080095f98eaa880345ab13000080800059080048109dea1403c0809f7d00401880220d820400060812805000318802a0801837001d4c80bc0b8bac015a08001df2a3288813408001af1deb5082080800049089e20815208da04700006480781c5b740094080307900af7483d856f184002a08023f3004e60800e024d3c001013c29c00060db67800181b95e80038a2a5f800ae08051a1000404803029942c004808089270006ac80064e8ea00012759d64000a080015102a94880060322a4000e080116902bd00802a33f2d401b6034540005223ad5c00300802aeb076b3c803e0d78c000160801b0503930c8020084ad4700010c82440801f3900c39c84280247c40082,
  0x80222102825080a89b4320008808005770052b080b408044bd01a23882704630f8000c0801eef0f97b080262a62fc001c080003b080016104b5dd00440800e3b3e0474801e8dd6880004021ba000020801acf0c18ac80a808092c300045480b26900780008045578061c021960002602024c0046080005908001250827590032081089d00017c8048036fbc001208000a308000c702d7d1002854f42000300b20800036021834006e048668013e0bf1bc00de5954000016081028300302480060cbe0800180800313006cd880d24fb72c000e084016f0000588006092cdc70000348010080098f42c264802a080cbd50001f8807e080014b0e2f5c80600813240006080008b22cd10803018a710001e08082b500057c802c081801700223c80ac1721dc0032a50220002808742d300009081208041b0020601cf84024403a3a400020807fcd0081e880ac,
  0x8ba37100004c803004eeb400820800e3b2b3a108042080346900539480180787d4002a0320e800360db324000202163800b41b5030008e097173700000c808008a957300008c80ea08010f300158082881f53d005880804ccd0005608010080b23f00024080260d2f34003a0e1780000c215a7800926f8764000448da04001e230d000078250290002a08004630325a48060c1b45c003006e61c000e80068000e407bef80022081825d001704803835096c005408063170089d4800408031f7003a8c801e51bd4800062cf034000608000890537008048080ba17003a50801a3d33040022308448002408004935ab5b08066021bc40050081aa4d00058c8046364f98009e01adbc0280a92984005c08f812f00006482021206c000600810391001e0080540800761329a1880080497a8000c,
  0x384bb000100b58f000f20800e3500786480700801fb50084cc803e2111b000100800db71981b08048080011500f600805c0c6d88006c08061cd000a30808a22e03401d8132684000201a678005891a6e8003c01b480002a0971dc00d803f084010e080006b1b8fa0805a080022339975c8044080468101e554829a0800f07001b108054094648001e08274f10002d4805e08027e30a4c10804408008e95a9268800a0805df100c42c80541013340014080294700982c806408ac8401b808047fb0070cc82a60804be301b56080700800a3d004f80804408003131716688034080c6f10095d08054080758b0032e8802045f3f80148081dcad000948801808029bf01084880262a4d740028080017f080020b0d9ddd00c00805c4b00147c81b019e24c010a087b31f000028802808024d9027b28811a0885ea700002480140879187000094802ed91490001ad1bbd400404c5a440074,
  0x80006b08000710a1541013603e01c000e080eef1003308801208019931ee87c80121e32f0001608006ad025fec80065c73d8008404fbf000360802c77020ff480500808e51008524801208009f502d800804c10615800360802507001a34805601f69002500800515049a7081020e1f6c00b0b525bc003008086a70004dc800c08008cb00307480820800c2f0116d085220800e5d47bf14801e16d4300002081040b00076c803008012bf0053bc8028080172700618c8006080069d01bc308044035e88001c3ed4b0001802eda00068020fb0003609467ef00001c803c0819ee50002fc801e0803cd1007ff0800a09da3400780999b0d00000c802a0321a800da0354a40238be7814003205f410002208055a902e07480360805e07001560802408007db00364880320caafc01800800a6388f85c8192080051100acd0800c027c08004c08050ef003d20812e08c96f1000014811a,
  0x8002090501a480220c7518003614f1e4002a0800b93539b98801ea03d0400120e15e8005c2ec430000c0804c9900c80881c808002d70061e8807cc7f9b0000c080ec0b00037880d203a02c0024364fd4017c08022e1098c2483ba08004eb06f9e08022080d24700630c8018587f94007802ba4c0062080189d012ae8803004950800160815cad002454805a080019108002f90146b9003c14dfc0002a043e2400260832b930000a080160af14c0008080232f015554801c08022bd02946c818297166801b416a940002c03f988005eab285c00140802b33037bdc8034250c740036080044f069ed080300804e53001ad0801a08005110084a4800409486cf00000c80206d343c006408002b39fbe14800e0800c7300eff0807008016eb0136508002165f34003a081b64f000168806208013690035e48054189a64010c0803f7900ee5c8188080f35900196c82e2,
  0xf612000320816033000d3c809a08388bd000738802a04f0ec008a4c49a0005a72d674003e08000df080037301d51101720803e7705bd4c80026aedd8008408002cf005d8081fe0880f03000044858208032ad008a8080040e85d8001e080012502b5e4815e080028776e9808024049e8800640801c2d088bf0802c0354b80018031598001e08054410006ac802e134970000c0804bd90076988002b626c40034080028108031c80060802e9d012840800c08126a70013c880840822b97001020807819ea500018080009514f58080d899d6b000ba1eb5a4012c080037701811480c608004eb078a68807e086db1f0001bc800808015f700af0c805a0803835001d78800c0f2ea000600800283c2bd2080900214c003000811629001840814a02fb6400f010171c00280826cbd0000848062080ddc50011a8810e0869ca700008c801c080850900039c8108080d0c10071f48002138bb00042,
  0x2469000120954e400080800e7d15160c812020cc6c00223c8ec800140842deb0003b0802808004190bd540800c080018501834880c20800d1f001124802408bfa17000034811e081b353001860809e1bfd0c004213afe0000408004090155e8804a080d117001d148006027968006468ee90002a085838500003c802c080004f08000b3044295000a08011d7047eb08018080015b04ba808024080ba7f002958801208016d9011c34800653a79800fe2307ec003a0237a8003c080003508000c7099a2100500800061080018530e08101a40f971806d60800053080006d51273d002c08009f70635bc8004080723b00e64c800c23f6f4004ec4414800900805f2701d6e880740800dd50062f0805e0800c41124b6c80480800db726ff4c800e0a15411000008800655202c000aae8f880038080927d002b48800c08097d30005e0800c0b486610000088036080dd530001dc80220800617010a2880501876b8001608000b371c4fc8096,
  0x80006d17a6ec807c080427300bd8480540745bc0006081a91b0001c8802c0803c4300125080282df4200084080349101ee88809e05098400423cfad800120affc40016081abff0011b8802c08008410029b0807208000c108000d39a8b45001e0ee5d0004e4b6eb400540890f7100001c803608b4d3f000020802e030aec00420b43c001e2082894b0000bc801c08004099778a481ce028f68048808251830002488082023394010a08001b1692480800c08020890051688094142740000c08023330007f8805408264e500018080140801ba70012688028347b6800a4080008b02114080640806a3d001e4880320683fc00521b4b30000c044c580026043e7c007208eab770000388006080179f129d64807017610c001a080ff49005068802a0801b2300f08c80520800f7f004b9080a22e04f4007208004c10591a8800208034c903cbcc84540800529048f3c81be4a26400028,
  0x811c03001b5480dada54900016081aef1000804804a0803df30120d0802ab5a824008a0a6b38000a07260c003e0d5f9800360bf0ec000a0801025000f488090080059f028a58805a0201cc000e17dae805520c578c00f01b7504005806eb4400420800335028bf08002080102b02213c80047d38ec00600802cad00099c801e051f18001807f308000e273f14003408006dfbaee7480e6343ac8003c08025e1008cf080de086313900019480a60805413000af880b60800e870deddc80340800f47002a0c800c0800b23076af4801e07f4a00024464ad80008069ea800643213000564080094300e02881f40e9f90001608114c5002c4c80180800161031b6c801203e19000020800e57004064805424161c002a03f2f000ac0801565005ec8800608b94050000848024080c59b0003e48008080064d00a4d4802a3208400006,
  0x31044c001a0f2d8000720899ec0006777410006408201770016688006213e4c002c761d5c000c08005cb0167ec80520800925185f28810416d7e0001c0806fd70034f881580fc93805ee37a2ac002e080003d08001cd07ab810014259988002e0a5084005a93076800e40dc08000240800d810a07e880020802d61019c6c80180804b07000ac4802e4400e800ea080055d2ccc04802c0423f40004069a44004e256ea80062119a4c014a026f80009001be600082080029307938c813413f1140034048edc00a22835d801f408000bf01e3e0809a19fb6c0084081412b00012c8192075f0000501bf22000a00800b9b085aa08002a9b6940018080101f0023bc81420804a87000618805008001bb09f4488046080d03d00288c8008104ad4002a081f9db0002f8801c08018f50a626080920801051009cac81cc,
  0x13172000826146dc001247542800800fed680046082a83900006c805c08009f563511480be080258d0489188008081d8cf00008880360802c77000bfc8096627c10040c080328d051048803e032564005a08a78bb000028809414df60002008007cd06b4e08094019ea800020b4d0c00e83aaa6c00380810e7f00115c802e08015410d5f78806c080008305ac0080a80e6550003c0800aa97556e8800e08000a302aa8480040800241011e74800e080269b0265288046080032b080038b012b95001a0895a91000098800601da2c0024080007f080035f01cafd027a01daf00530022c1001f008006f70b82f080182a2580003c4540c8001a08027350506148024d3b34c00280800119365c94804a0224d8005a0a73240052080062f04a010802abca7a4006c080bfb90001a4802a08003a1012210807a030b4400060801a210441b0804033615000140a1ae25000008803a,
  0x8001991647c0803608005e702793c807e08000712893f880fc38706000ba0d66ec031810000e5031bb480183d977c0062080032b01e62880480801fd3010dc8805408021490238d0803608040eb003ab4803008001b100a0dc80160be9c800123e709c00c008007c9001f44805c35f7740060af0e740054061f5400100805b4b002454805047af7c001208f4500036129ab400605ba3bc000a08007ed00327080744b744800a601dfc400d42497dc00c417952c00f2080260b000cf880960f46b4032e071220015885e9b0020208029a101229480260b5720001801f51000220659c4000604596000300800239322200801a2b95ac00721687e801d808007e1454128802c05de60008408000f10c230880188a5248003a0800107046074800608032cb03d99880660800a49020184802a0327d80014,
  0x6e22600170246340004608002f5004fbc801825fe3c0008020ddc001608052c9001f388032298bec004c0800a7b08eb54803e2d8a7002200803d91000db08170080cc890033b083729376840024080f60d0002bc800c080a4230005fc806408037f10136bc801a13dbf000160878fe30000b4803e0cc428000c080a32b001ed08168021d60002e08049ab0006cc80ae0802b690a8648806c64e0900006319e9c0024085061b000174807208064c70240d880600828eef0007688090080398b0099a8812259a94c002201f350000603a8e40006081e649000288800801e838004c08d359100003080ec58316801480800859056da8801a08058c1000934800a080078d91bfc0800c128ec80036c90fe4004e0801ab9097620804401fb08001c075de00158b25010019c08887e9000138801a0806bff00071c800c080092f1545c4803a0800b8d2d8a48803c,
  0x80006d27caf88390202ab8001a08009e36d41ec80fc08010f30276c480101a4bc4001a11516800360805e7300041c801e08040b1033a708004086dd8005cb08310003008002c5ac937080700229b000d896e10000260802c87000d7c8006081f6330000b880540800a752ca20080482f7790008a080187d0100dc808256ef3800420805471003a748062050cf000ba19bf640004080025710ab7480660804ccd008358801e0802f4500dd4c80600800377c82f4482c02840fc01ea083e9390000a880121f71fc00140c8e64004202e68800a0025638002a080036d00a08c81b80800d3f00d87c80c61b3e180138251818011a18f01400820801d41002010803808000b3211c008010080050903d1a0803628aae400742a3acc002e77ea70003e0a89ac002e0800821017388809008000fb080033503fa6900141b01f000b20840e40186,
  0x800e1734bf94804e08009a903742080280428d000740a3f7801a408019b509212080040805617003018816e08094e1000bdc803c1f5e04000608001c1018f18801808162d90001c8805c19cfd0003608009c70096a4800a0801d2108c850800e024cc4003603df58001608372c500072c80140800277042d0c807202e3d000101ed710007408060df000cf8803c08004a908005f3007fd1004608005cb5745cc81620804465015fc085ae81b0fc00600801f9d025d54804e152c18000c08019db000d3080b83aad00014cc3e58800361a31a40004073a94001a08000890800407095141001213eecc000a08008bf004248801218dcec004e080061f585d38801ab591b4001c5fb8e4002408000bf07d7fc8006067fc800247e0cc000546d8b28004e0873ce70001bc8030080e70500021c800811db6c000c042be400640800b7b223044805a0800acf0a264880c0,
  0x8315c0000c0f4598009c06b210002a1a73c4004c0883a6100015c80b40808b9100627c802a4e0048020608014e714f68c828c08002f500d2b480020807163000da080062edb34004608809a70000d880b003a5b800063b6dd4005a0df8b801300802851038b9883922e1a34004008276f700050480201224f40060080551b005c6c803008002e3006fd48004c57b94002608dc1ab0000508012080017f06625c803426fafc000e08065e300068880ee080acf700075c802adb3318000e02431c01000471fc0018086bc7500006c803e080085d00343080703ee5f0018e094d0ad00001480f002932400ae08fe78001c0807eeb0158a08006080134f015bf48056ccee780022080b3ed004a04801e08000350800095059f2900421664c4004e16dbf8000214d3740112080035f0431a0805008003fd066c80859833b49000140892d80036,
  0x806943001bf88012208c0c008208017950d23f080540801a6b0028088038023ff800220302f400441c9fe401420800de77c3428803805dcb8004246acb40010080c509000dd4804e0c4308003e39f4f400940812ac70006b48168856404021c0ce73c001480488400180237dc0052080ff65000150801a953a94000408287e100008481ac0a4bac002a08044ab0028588082268bb403ba01eab0001a0823125000214802e08003e505b2c0806c01bc48002c08016a916d9308048080e46d004300801e0801349002d94803009dcfc00300802a890ad96c80160800fe90805c88008d08388001c08054eb016470806e6094b4003608011390060288052080382103927c80e401b9e400080800989768374802a0f8588004e037ec40046080178d02f0d0800e3f5704003601f5e800cc80d610000608382af0001ac8072,
  0x8051c10198e8802a08011a7146e2480340804b6d00108c8044080028300df3c8084cb1b8400b2d796e800427f377c005c08000670800107041105004008087c5000f6c8006080149f0010e08032030c64004616bcf00066346404010a0805395002e70802469b908001e24e584071216513801e8080321d0151b8802833b688006c10000174d6250804805e7a0001a0803383006f14801e0555d0008208000959cfbac80180800eb9001cbc8014080121d0029bc800c0837b230000948004080c5db000174801468881c001608004cd011b20800c08001e7080020b019f090044080049307ae40802a027a1c0034080409102c03480e60800fef00177880ae08006550074bc805a0803d1f0007d8810608006a127888c803e0801d630115a0801608004a314f0c4811c8c4cec02aa6d2f18015207878400340829ce100012c80300800d85005e14804a080033708003e50063e9007604f1dc002a05dbe80008,
  0x4ab9d8021a3e9fc4000c9522fc000e08003d1cfe65080120a865c0030081cbaf00010480dc0a50b40248065ec40090080ee4f0036bc810808011a511b9c480dc8939640006080122b002070802a1a0f040008c4d2c4000408030fb002d8480080807f790039948084080963b00065c80600800b57002b4c801608021e90bacc080ae5d1e24006c080b4f7000c54801a0232780090429e68001c08041bf00348080d4080064950ee3880a6080a8b500660c823c0a571c0436021618006e080282100370c8010d25184001a0801d7100606880ac128ca0000225c5040010080b6ef001cd480a419082c001c080015d0b3ea4803e1b7d000024062c780054080062f36aa50802e04761c0048080064d09bcac8114893a6c001a0510f8000a08007eb00f9cc801e08003f1037ae88006023154003e033bb000460923040026,
  0xaaacc0042407910000e08f55400160801e4f00dfc880120827b590000cc803e0bdc9801260800b47005b9c8034080055d0033cc846e6771d800300805b87000678809210909c005208002e76e84d080660800b99001d04804409ff663000014801802482c000a0800161015eb8803808006b90714f8801e0997b4004e3c3cd0005a444f6400226609a8014c3a70c0017808001a309a0b08104080b6b1005bb8800c0801cb700b35080246ff8f8002e080035904053c809608011a700c660802c080ed5b002b1880460800dff0733148428098de1900001c803c08073ab0131bc80700a3a41900000c8086082501b000448801608014bd062ebc803c08449c900030c802a02aab000f627c8f400aa0805afb00b690803c0805e390120c88034080115f0116708018080673701d580800801a2f000ac080017f0c31c8803c08226b1000420805401edc8008c08004b1035ce0804c28f8780038,
  0x66f6fc00b6080094f006f088058080013d013a88812e08438e30000ec80424b1ef8000c080877100d610805808019cf154b0080362fd7ec0050085b1d700007c80120ba13000041259b8006c0800c415ec2f0824e37b97c00940800035080013704da6d40f07436dc0144a7c0ac011c0801d9508172482aa5a7a58005a080016730b484801258ad60002c0bd5f800240b584000187b82d0001207423400360801867007f0080b4080737f000568800a080a141001c14803008014b103098480242e8c24003208a53fb00005881b0080cb1700534881c2080009daee32c819e080eaad000ce88054080786d00103080880800a210044a0804e05117400085fda8401620801cc90011b0801008001fd446d3080a8080136d40644080b01cbf20019608006d307f38c810e200000b79ccc8803cb8092000080805a2f0012d0801001a0700018081967b0014408020026c000016,
  0x9ed7c00c0081510f0017ec800c080045d026e04805408078590007c48034080025f0c6264805c04684404cc080020b0160bc800e59b930000a08069c5003ef4802c08051470051bc80100269340068022d7401382464cc001c18174c003c080d29d003a148054330114002a0801e4901bee8801e0800883001f74800e58000028f0beac02ec0a86c007e1370b8004a07d55400061419280064100001308000674860c1005421244800960815ea70000fc806208488d100003880a6080075102ee2480f008005ad02244c802008024c500cb0c808a08005290343e8806a04c8540014140c2c000a0807f430003a8855408017f5001750804008000670800427055fb100083255a00028080ed650002d080302c28f0000e0801c9900199c806a08006fbd48440803e098fe4007008022bd00114c801439b1a400424ef74800660800fef05b70c802808001cf034cec802a812d180102,
  0xd9a52c001208000fb08002b3032fa10002442e440064080ae8f00078c8012080e377002c1080a2682ca4001a0838dbb000178802e0800fbb0548dc8038080a33100cf448058080160900204c801a3459c800c65da18400fc282fa4026211160000c2080a001000b848540082549900014c803a080f0a9003048803c08074b90002d0800c0800191080026b01e3a9001408fe0f5000010800a0804bdd02a2ac80420813b6d000c18802a15831c005c03baac0016080003d8ea700801e0816f130003b48038412ef4001c041034000208065b9000cf8807608b884009207c16800420208b402c40887eb3000034802e0804b4300462080082ab1d000765dd824007808000c5724584808003fbbc006008018a70bab8c80dc0da43c001847691c0066080039701be408018086755b000090803c229ab8003006ad280012080326b001e3c802008008150035b4802e0800be1026538834a,
  0x542d44004c04e6e400c20a3eeb9000008801e084050d00031c80460800bcb0060f081e061a8b003c808008e9007d00829208007734b627c80ae36c7800006988c5c004205f8b00012c4308c001a488978002a08c863900008c80040367ec001808000530d36a4801436fc640042080014b635120806c080044304f558807e08002593b5c4c8070080060730f78c80b60827d4b0002c08010080187d12c120800208ee597000064800c085119700032c800608014d50191c880043e7090009c10360800c864ffd800ea080026b03775480c608002cf01e028835a12bc5c02b808006c50724dc8144272cbc0010080521b0003cc804208077c5008d188018241c680012367b9c004208001f7a559a080500818a8700010080c020c380000a08004cd00e13c801e1afe50008408096a90036188006037f44007208348ef0001f8801202619c003278f9100016,
  0x1a90f0005a02379400e408017c903fac480cc081077700151482f4370aa403420817dfd0007f0802a093484003a08037c902e4e88012080083f00a62c80840800d21089484803c08005c92243c480380810097000134802e0807bfd001f08800608007572a4e3c809069cb1c0018080096b00816c805a081e2f5000c48801aa3c354000408d564001a5ed858004e0801bc0046080138709ec1080061262dc000c0459fc0012080092f005178801a2aea1c00180c9014002e09886800540805f5701ca4082ae0809b770002fc82f805628c003c083837100015c804a064e98001814a1e800420e6b24006a2e46a00206080bdd1000b4480ee08129e5001068800e080015d00aabc8042085d3f10000288018080682d00f51880580800a1f2de928803c225f00003024cde00014a5953800284cfba80030082383700109880420802d61000d8c8008,
  0x80017501a7908038443b60002808004e1048810801e080205f0007748054080035918ab248038080bc230005e4801c0c26040006b799d8001e0845f05000504802a080037108003a1010d89008408071ad01e720803208536e100010c805238b848000e33cf1c00100801d6900110480420825f1f000528803602aec4003818b26c001c2d7794006608d108027e15c61c00822a79c8015008011fb002598836008088eb0006a880d2080025f0062dc801e0808d3700b1d8800208087b300c65c801e0800455438e38801808008299f47a8801e303b8c00d20b60180094080049d9d4ac0803c080024b0aabf8800c190710001e034f8c003808003d12125dc80c6107518001e04137400160800fd3001ef080c208002c500ee3c8046080004924de0080500a37200094ce21b80020b5d7c8009c0808cc50010408012080e789003ed480181ac29c0024080003508000e34f688d002a,
  0x19dee00018080006502cd9080a20800727007224802608003fb0d9d2080e20888e40018d5e43c002a2695f800147d34d000160800989085c2c809e021ae800400240a8005a732b7c000e080059f08008050031b905fe080079d2249c4807a080d2350002388166ccc2f400620c34d8000a080039701be7c801e0800c5b17905880aa080013d55e31c803c10304c00b2039df8002081e098000a08022ed01395c800e080059900e348804c080bbdb002670808608098bf000364800601b0f80070080c7ff0002b88104086ce87000070800608149170005fc800c08032a704fb64801608446390000608002080015b08007bb01292d005408033a300be34800608050c9000c28805e082552f0001ec80c0080da3f00012c806e08052c90095b0834825738003880815ec50006f080180915c0000c080065b06aab88008060cb800f40effd0007402ce7800360819b7d0004b480485c05cc005e,
  0x800b47002bb880120f4934000a8d86a000025adcac001e0801b310543e083fc040d1802ec08000ad0c34b08044080128f00f3c8808408000e90c3640808402b26800c0b59468000408005a70c38d0803601c86c000c162864006873325c0052080af8b000258801204454400420800e5d3b2dd0801a0800c61009e0c801e080011b08004c70251210040083f4ed000060807251f714012e080114502f260801608023530006e4800208008210c2cb080180802add04bb80807c02353800300801675001ab88048080187700bb98802601d90c01d8080e1fd000abc80122cd288000cd547a0003e11b7cc015a11337000a4b7beb802d067fbf801440809fdf000440818008102bf0020c0800a080041b0059f4802408000fb168cb480380f811c0036405b48000c02d550003c0804813038f18807c080037310ec0080080800283006e9080a62a027c0042,
  0x274c7000c4ce95c8005c04703001d808000d308000e505754102060801ae3001904801608000b30fe208802626b03c000c2d8d640036298fa8003c02d2c000465ac81c005a080013d077d00801a08001f301806480100800083080013902f5bd031809045cf00005481a401f074006e080098f004918802a081507f000e3c801e080359b00050880886566e8004e02b1ac0050080062fa13c44800c0806983000f14803c0801b6501b364800c08011154ba724801204411000fa08003f10045248012080334100b6b8837208001cd080022301a005008aae546000240802221001728801a080002f080011507fe7d0012080118d048a00803c0fd5f8009c080018d00e450800408016ed02fb0880501814f8000409852000aa22c46c006a080356f052f38804a537a7c0042a22260003c224518004208105f50017b48100075e7c006804382c0012bd485000d00804409043170805c,
  0x800481080096b00331100760808bd9001aac807a11b2d0024c15f20800fc0801da717a800851c2c96680060080836500027880040e8b00002a0815eb7001e0c808a0873ceb000108800608071c900bb14801e0f7c5000020803ae50003d4811807bf84000c883e6c001e0801a69024618808a08a4bc00300804b0d003324801a4d722000100811015002d00803608cd49b0000248054088240500008480200a8b74000452f104002c1101dc0010be539c00ea08002513dc428802a08006f101cc14809e8fd668002803e658000c08a2a000140de9b8007c080002908000ef0b8141001a08071d1004dbc809439dbfc025a0800305030bb0837c08c9b29000018802008100610006e8804c0800a1f00d7a0800c0802285004ab880240a2600003e08406a30003348030092cfa1000034801e08018f50251f8800c0800bdd1218d0801e4edf7c000a08000a708000c70ceb8100624b39c40006,
  0x80972b0002f8801e1b740c00a008000670a8624800e08022e5041390802e0800a9903258c80180edc54002408004cf006324806e731ae0000c078c38001c020670001e0800a6f260dcc80f208008050058f0802e08170db0026f4807a081b5f90000a08022080276d00f81c837a4c54e800940ca200004408009491b3e38801e081ca8d0003d480346f98c400080803dab000884805a04de9005800800455024690800c08165ef000708800c50b560006609477c005a054360002667fae40042080115f005950807c08484c10001f8802008001cd189b18801e1f9cac007c03b58c001aa656b00004b29de800180805bf1009198800c080015b06ace080e0081f6570000e0802a08000dfdd794480d613b8a0000608002f512285c8048080173300e70c8030080636700056480140659b4005aa4f1c8004e0867d3f00002c804c08044170037ec8026032ab8000c,
  0x2a0a9400120a64e000225317740026080010f681230800a08333170000b4801e0800017080002b0ea9c100360800e6b001e9c808ab02140000808a21ab0000508028080cb870005a080540801f9100b62880e408021dd05937080420804bdf01bda4800c08056d5016404800c02034c000c0801ab900b274805a1467f0000e4292d40028bb2c6c00180826b370000e48038050ccc0064080114700690c80fc080050b0060548366080006d0800199264fa900904399680042080017b010eb4811a023e80002a0803dc9001fec83000800a97010e0c808406dbfc0008188984002a08001f3009bc08082080089b0d5b04801a0427e8002a14ead400600805e0d00047c801eab398800600809995001f48809a079974002002d5140040080d6a5005ea480440822f9f00025480420598e8005208008e103b48480680803f6700070482ee118178003a17ecd400200802bf3038d148006,
  0x80056505c03480660800137011e2080500ef540003c08023450013e880100801aff098f588002d5298c000c1ef3f4005e08007730800821002d31020a08022e1141c8483fc080083304fac4802c0806ff5000304835a17b5f80058080150512469880020807ea700b3e480ca08004c1040230801e0800aab002cdc80120bc31000020800c31002b948054030d9400361ef30800060a0cac00482b2a6400188561740064080025f6f8d2480240806fcb0007bc803c0801cf30587dc802c247d14009a0805b79005478801e9ea57c00140526cc000a08156770008a080200786e00048324590002808001eb14d1808042081842b0005ac80ec080024b00803c804c02547c00260808927000ac0805401bb78002a080222b032aac8738084326d000074806008072d7009cec8028080393d0059dc80b402948400020629a800120800c8900cefc805408003730123c480d008e5e40014,
  0x2ce80c00240802cb7000a5c80060800977002ee0805408a7b31000018800607b624000e08005c900629080120379f4007e87071000180bffc0000a0800de7009294801e2628f0001a0801ef7000f4c802408527bd0000a48012749dd000420800cbb001ce481860800b47010c4080d8933ef001e601ddbc003407968c000c0f3dbc006018b85c002a080661d01299080243c664800c213e6dc001e9f2e18006a08007eb022adc802cc3ec5c024c0800071060cd482e8620074000a0800047080024b08880100300d10a0005a21dfec00483e06f400423769c8005c08ffcd30000208210194b0000281c9cb0000c16aef800485a514800600801d6908fa4880180800377470b3880b008010e709af888004374430003008000830256b0802a02307c00321757f80010080195b02ccb880440397f00022,
  0x8106310002bc80fc0adfec003a0802e03000ff0802c3f97780018192c98000adb5ebc000e076678004c1b3a8000fe0839cb900022c845c02a1dc004608002d700ccc0800208278510004248016080289f010890810208013bb16dfdc800c03836400301491b400260801bf700a3a8812435bb0000aa02068400180802f81000b24802e080004309f060802c01cac800223297b40066080006104d50880960d44cc00da08010c907644880f6031ea4001e0801777009610805e0883dd90000848002080006b0c7e7080403216900012080a58500051c8030100001d0ee50c802a08000f1035f88806c0800f470b52c0801e08010930dc8fc803008121c1000c0c80200be65400460e5c6800e608000c508002bd0449e54118135eac0066080062f06069080de096e82100000c813e0812c710033d88014080565d012d1080a8080017501ac208028080267b0040b080500801b0059e,
  0x5a574800f0079f98001a11059400640438b400200819a3b00011c802a0812aff0009c8800608002dd0129948064082c0bd0000b481d6038d3802460801ebb05e79c801c0807d45003bc48062498e6000780800137090050805a4fac6c00a006b37c02ae46f660003080fec00042036ae4001e0802a550c8380801603053400a83c0e7c001409c97c004006ff0c002a0644b80006081a1230000b4808a0800d0f01f758804a0816f9d000b8480060702e8002208023c901a40c8042080006d08002e304ae8100fc080042700700880729f4fa401da080fed700021082be0800313016ddc8014329024003025567c003608a47d30000808024081c8a7000088805e08052eb001404805a080bc6f001d5880b602a6f401000800a9f2c112c800e08001bb0178c082d4080bd9b001b1880c00808f450006188008080008b080051105e4090010080220f027348800e08006d90415048048,
  0x800c2500874080182b3fd00172086a8400185f6c7c017a04cc980062389cec00de08005090039f8804839ec1804560806fa3003ca4814a08002dd01fc2880700801f51011c28801802fe08003c08011a700e07080060804ecd0004bc80360801b590d3ea880066d4c1c00060e3760004a6029540006020a800016080137b002acc80de0218580054c9ed90003e209d4c017a08001d3082a80815a040b8400620229d8000611b1b40022b2582800260340e4000a919f3800149d4770000a08009710b64cc8012080047f02425880b008013ed0286888022080008903042c809008006f11130048006058878000c0800b89005730807203bbbc00c60803f67043c20807e08041330021cc824008002e3014afc804e085c7850001c8804808000f119c7b880060844c350000b480440845a610002a480a208001b700faa080e80927a3500003080fc,
  0xa81ec000e71084800041642e0018c084bab100022880aab98844036409851c500000c807a050be800fa0801fff13e234800e024148000602d22c005e080062b006a2080020e3f440048600764000a080ca8d008ce88032483d1c001015bacc002a08002830b6760800e02c75c001008114710001a48020080282107bcec80420802983003fe0809a080240b02ec74802a08002c500f228800e08190210001dc80668e56700016080033b0412a480a8080002f08000b325353d04c257d8f0047008062ff0005b0801c0498a80030063c18000e080044301a7bc801801fae4002a4a2a18001808336a7000128801c29cf1000120801c2b00407480620800f4d06573880e2080692f001d7c80303890940032080008308000890ad6010042080267b009c4c8022036408008c739c6000120800e270dd7ac8040053e14013a02ee38000608240cd000094801e,
  0x801d1b0137c4805c081e1af000334803a08199070008888014080089b741d60802478fd7800900805701002d08800615cefc001208001610c9a5880300800233065f68800ac7322400082424d400e801e7bc001e0800c410fc5588078080827b007968809e1bf854003408011fb1bd8848036080038f032328804a0800fa100207482ee084b50b000298816c155850003c0802f41003bb8813403b330018007105000ba081a5eb00035c80160bfc1000a2080401b000eac801a0801db300110880720802cff00a87c800405c12400b00809c11000344809a0819d21000318803e0800bcf115774805e3ad940003008001b70800223010b61006c100001d2101388062080e84b000e54803c060eec001008004c100a73480a80226a400200838b6f0000d48268af995c002a0803263001668803c08000130800139105d8100061589640018080341b00132c80326f70600030501b80006408003350ea588805a,
  0x8003b35a495880100800337010818800e080102b481ccc800aa2ce8800020800cbb37722480763f6bb80020080161900a7f880460800239045894800e0800b231b098080760801169002ed480660827cbb0004f8800808141a3001a08804603167400300800115080018d0ed775003c0807877000d5c805a080118d1dbaa08018272550006e0801c19003484802e868b480018080cec9000228802408005270de6c0808c157408008e080032922a994808a080d1d7000528805008010f10056688144080b5790010d0833a081aa73000654808004bc4c00e20800b99085de88410520b28003a87f504001a176230009006af10001e0846c3300023c800a02f820008a080015b162f248078080041b00d9bc80300802b3300ffe4802a02bf9800260200b4005a33fb680022343a4c0048068064001211c4900026022a7400340800b89014c3480b42e1e4401860801a11005e6881aa,
  0x8000c5355584805408948f100006c80385cc7a400cc0a4ffc00180802cdb0005fc8006595af8008808505f100007881940801159070c00847208001d302841c804408dc34012c080091d00ace4806ca4a70c001063336c009608006f7015378804e0804d950004bc80ce01d660000a1b0ffc006808019ab101ee4800a080c83f000b28802008064090002c8805e07c0d40096080006508001510b4fc100c008003b301dc40800e03b594001c0800259019404807a080abf5002a68809008111fd001558802a080283d04220c80b408f934f0000648016081b7cd00033080a8080cd510001e081e2080098f001fc4800a0800595a8dbd8872201cbbc0018228ebc002a084c9630001008018080047f052570801008134c300015080e00800cb3013390800a080049303f5dc8050710c9c006a53dbe800147a9e400004080124743cb18807408006d915e150800402e3c8001411b0a0001608050530080ac8026,
  0x5bef3c0008080020b02938c8004080293f00096c802a08016a90130c8802608004d50d18b480a80802b3d0012d4802a03aac80048080a1fb0006c880540811813000620801e0428b4007208018b900634083900800d1f00862081aa203f3c027402d26400c8029564005e06f738003e3ae914000408aba2500002480ae100001308000492aa6c9004408010790084d0803a10542c00060800de50145b080ae08065f300c8048002080637f001e50800c13aa2800660801025002cbc803a4702f800080808bd9000668800a0abfcc002a080042700e280808c0815aed000c3884cc0800c8311d870803608003290358bc80560372f8003a0802b97009a2c805408004ff039f54803808075b9000a0c80d2058538005e113c4c001a059bb80006c54fc4002203e47800063c243c0032080037304a758805e081fbeb000084806605e0b0008616ab9c000a080025f033ed08006,
  0x8069d3001e188032bfb6cc004c084da1300021c8086080022d11b190806a080004907146c80080277dc02dc08001a500f5b4800a0826e000300800db7559c80802a075fe400c2080663b01bfe881c8080049d0099e8806408000df022dd0802008be50001c0800a7f5901788036177eac002608130c10013a0801c080036d004f3880300657d8000604083c002c0800b230022f480103edf84000e0801807000ff88022080540d002d5481100801d8900708481085a842c00c40803761014ebc805695e840001e0800eed09c4dc800a08006550087f08072080759d002de4801208061870005b880d40802ba500a54080104754a00432100e0c0120080191502f61c802a080187f06b2f88008082c159000218800c41c000001c279be8005608809c001608018c70073508002226504010c0800b7b0087b4800e080157d342428801c408180003809c9a47000010800c08012df0026488082,
  0x6ad74005e0806341001ce08210080436900c6008120080c3ad000b4080142d0b1800122ac56c00841ca32c003402e76400120800511027f6080443a451800a00800d1f0a468880a208009a9983514828a69ab40004e0f9e2c0024083a60f00004c8064178f4400920803f5900d25080a20801b910ef3248066080277300b7e0806a085854004e082368d00063081260803ab7006114831408353bf00058c80b2080013904cf9880380c26f8005e04ca4c0056080555b0023c0803a2c2bb4003e0800be15a1a3080062c4aac003402ae1c007e04d460000e69d48401a206ae00000c08002a13ed04880b6080d4f90011748046058dd000740818b290014c8812a081c3ed00051c80aa08055c90040a0806607117403ea0800b7b01d2c0800a44b7c40060b8a1cc002408059ff01b3e480540acfec003208007d311df98801e08000b3080037107893500e2,
  0x206b200006080031d93e784802003752c00300630ec00be29bf08002c0ee72000ba0800a9712b7f480900800a8b00991c80300803e110013e4801c08003b3003c3c801808014cb009cb480128f05e00002083f04700020c800a02890800063e5a940018050b5c0018080c5d700015c80360802a9d0043b080063cba9c01c2824820026426d2e8008c08005152c3a808424bb2ee8011c1a0800001808015cd0208d08004023a48005a01cac40050080069d021ff4803408b0731000024803208358b10001a8800695f0240028080229f006b1c80120801df90a126880200808843000b18805e080003b08004b1040be500140800bfb01ab6481c00a7313100000c80140801bc500371c810e0800e1d015140816808016f7140a1080c4744fd8000e0829f330003dc801608005a7021ba0828808011d101fc508002081925f00025480640800dc9025b6c8038080150b06160c80300d13d4000c,
  0x8006a1002d548026080264b0074c880522366dc0042902b800002bc8634006658795000280800a3900bca080440806fd7001918801c080016704db208086254bf400100802b5507c77c803c08035c30029f48002af0228005a6d8a9c0142662f400038ab0ef000ac0801d1b0032888030080001f1d1e88803001e73801ee0806b9300c9bc808808013810025a480f0ad4ccc003c0803b4500170482e416768402ca08007eb0a5ea880161f58dc010e08018d1000e70802620f3e40070080327707992c80060801127059bc880120806db700543c807a08000e908003970488010012080107900a90c80220805f65000648801208000b5032e74800e0800e3b4103a8801e080022d09b2fc807e0800dff08caa0800a08005d1057e048050080074500adfc800a6842280020436af800940800bfb0744f082240872d190000588564021be000700800065080006798940100440800fad13eb98801608000ad080023304860d0036,
  0x8006170046c88030ba9498004887a578001e09089400f008031ed00272480140800133398dac80341b73ec0116478600001808014a1001570800a0423b400ae08eaf8f000060802c080f827004fb881c060ad8802de05c28400ee0801ad70063f08014080307d001d9883fc1b4df00010108990000c3b0628002c08741dd0000408012617bf400420805e3101f418800c0804d8d001180807604533c00920d141000400d01700024085ff170001f8803c02aab00054afea08001a29c7f400b213f950009208706810000ac80ca0e70180012080049d9f447c80360802db30114a8809206442c000a0800397367410802011d3700198a1e600000a08002bd012f248032080247903a2888040b1643801a498d9c0016a083b0f30001fc83b26567d800e63a0fac01da92f70800060331e40004,
  0x8005a7020dfc8006080259f026550800e0803bd100e564800c08000b508000c75838c500300377a400ac08107510001a4802a0804f1900d350804408013d9011648805208005d110641c80e44ce92400f20a0b9802fe080403f035cac800c5669f4002a0401d00044080269b0a7648802a38ffe4002408004cd004724804c0804297000b1c806c080060d010efc803808066290019548040080d5910036cc808c06709c0070370bfc006e025a78001c056d00003808068b100289080360800617d4fda4806c0597f40016080abc10002a08026081fb3d000d0c83400b65d4006e061ee8000c080050308cea08072081594d0000c4803c0801d8700175480ccab8ddc0228848c240046706d1000180800985001ce0813801e690003e0800b1106f3148066755df8001208052a5001bc48016a60818000608001bb08001cf01e565002c0806ccb00043c804008028f7076f74804a080ed790027e0810c,
  0x9e02400006080089b077e6c80700802eb10732e48008080378d01595c8010081a4650006fc801808030bf01203c805608041e700b00880420801b41011cec81260d10780028080139100fd0882cc080c4a5003250801c08000a7279d08801803ab780042081a42b00018c801a08013c32d7f70806c080eaeb000188801e129fdc0052bf6598013e081c7cf0002dc8008080002b0fd3f48030029ca4002e0804541006a50848601c2cc00301f6134000e04cdf8002e2c16cc00444882c4000c0dbfc4001c09cb50500000c8042080354100b01083669d7874006e08006650332f8801e0805d95000bec80060733c0000c08034f1000458800c64c9300042080114500cd64808a0ab44eb0000088106af8cb40122080df2b003638800a4d7dbc003208015410016d080180864d0f000100811408003350800409006ce9003a05b3d400140813e77000d5480fa08002a14faec8803808034690627e8805e,
  0x3a7618002208000df1c40ac80320800b9b004090805aaf9ef400220842b8000c1568a0006608002a525ad84801a08055970003e0800a08003b30dacc4802a081c891000348807a0801f0f00099480bab62ed000b808000f101e2a0854e081a147000dfc826ad138d000166f1cec0030058974005a08016f90089108038080035b0228408058a80e700006a0ec3c0054d80594002a080050900433880081cfa78000a2733fc00320ac0000070080a8c70003608024801df8000e052f240058809d240038080343700e03c801809e0e401380405d402260800e2700345080180800061dd238080020800a1f0030d4804003aaf4003c08028db008b8c804a08005fb8bb950800608703570001b48006064438007c0802b330106208078189f30017c02e6d8043c08004a938e68080140800577101d88806408168df000450802a93aa1c003e,
  0x800529006a4880780807af9000628801812681801f802f6680058d76dd8003202155c002805c0940048080195b001a34801408002ab0b544480fa12e568000808036cd005d98802a0d5de4008e01ddd800e04f9f28007e1076bc01a406358402a6080076d0272a880340817edb00015080120823a2f00093c8026081230b0011808028080a2c50004b0802a080006b049a9480f6a297b0001808006530edcc0813e01e4ec004446ed24000a50b698000c08002a5080037100b31100c20802c39003b4480120803c170017f8810e080009505d4248084080357100c11c803a0800acf17781080026adb94004037a6340266080017f029b00860a10e78c000e0975fc30000108030080006b1035108046080040f0b6274801208008e100ad40801808000e919b7b0809208e5d4003406bf1c004e08041bf002118803e08928fd000104800c080013908001af044705005a07246000e4,
  0x816ec10007008058081ed850000f0805a0800a9300b52c86ea08011f5001518802c0800dfd01055080280802e3900966080080801dd70240d0801242c7dc001e03ee9000048b1b9800140800cb3059c8080041f4688001e01c89c0018057ffc008c0800cb900533c808e0800985050fb8802408002a175a17080180dfda0004aa4aab400a2081497d0003e8803063d1f800821b9984001a0800a1f002690802207db7401680804fb7005e2c80561359b00036080536300a2dc80349119dc002a433c98015008131cb000378845c151dd000420800a8b0026ac803c67ec9c0066020ec80014155ec0002a070564003c11c98c000408078ad00d62c80020823bb7000208812a081dd3d00027c80320b717000540803445004d68802a08004ff01642480c672a438003c8450b0006629b0fc006a0800d55006f908054d1d1680050,
  0x1cdc9800460713f4004e049fe0003ca0645800060804c8d012144801815cf54003c1a95ec00ae0424680032081fe6100065c803c4cda7c001c08000e3032c1c800e08012bf00ad0880a808011c5096608804c0f2880001a4e544c000608001af009ec081f8372790003007ee90005808007e12d12c080080803d790391f08136bdf774023a080509300075083ce0828e190000ec806c080008308006c502f0bd00400375e4005608023090007d0806408000495a2b98800e5356cc000605a64000d2081841500148c801c08161270013bc804a080037301e850803a08631c002a08172630004c8800c0800a67002070803ca679880014080ac270046d080400f77d0000c11839800789ae9a800b62e4854006602da90000a080170f004644817008cd1c003c08003f5080052700763d002e118728000c62a39000500403d00048,
  0xd71bd4001808009eb16812480a608004a300a51881b80800abd046f58802a08004a902c1dc80820800a6392f6d0802a08006414c407c806e125920000c034c180090408c280054080612d023fc0801c4795c8000c05c7f0004e0800053079a04802a080093501d280803e080a85f0002b480f0080026b014cd4824a081827b0002d080aa034544006c080239500ce3c800a0800dbd02b23080180800445050520807806d3b0000608020470c61bc80360803f5900f0d8804409fbf0005a090e8400c60840e8f0000d08036ca67e405e80800373227c2c8024080819d0018c480580800fbb11463c8018080183b07868480020800277301c48807e080064901930c805a080074b5b9168804008001751a4f18801825fd88005c0809743002030804008001d300c4508036bea52c005a087611b000090801827cc60000804f510009608000b508000df01967d00d0080004708001df0c3aa5002010f5f4000a08004810489908014,
  0x81980b0002fc804680c9a00008080205100e4d0801c08002cf0065b880ae08003c70fff248024080006706d344802a080013d08005d10157e10012080028d059c04802a6ff7f8004ec2dc9c002a088822b000138803c080002b056ac0802a0870a0f00018c800e080386f009e50800c13d878001c0ccc000020080007102e0408094026568019e080249b0046bc80b002a71c00dc08006df129c3c84580805e57000e9c800408008e9a60614803804928c0046a603b0008608004fd0242b4803a02fbb00074081059d0039988006080035500db0480ee08014e700bdc08080080005305c6c081cc080013708001990c7a8900860806557012c2c800a08040a90004088054080101f02dea0802a080008b07d85c800ed03850002808001850335a08014080e2bb000c688054080359b0124708004380688007411942000b806cab00170087d7000a00d935000e4a9768800d21b1134014c081484015c,
  0x801ff3003324807a08007510036c880a60801b59041ba480b61eb2d0005208003730043a4802c0248d4004209ff0c3000010800a080062306b67c8068080d97900257c80468590e0000c08000e502afa880306eac78000e084af9f00020c8046080f599002c40800802ce7001361cc9740044382594036002b7e40166030cf0008c08001392aba9881cc1ef00001b8080006d27547080be3d97940044032c0c009c080020b0109c4801c0bb9140006407250001e3f5754000e01cf2800161381bc006808129d900031480042c3ab4002a95b4a00014086e353000068803a080c4f100147c801a080041940843080ba08000e301a864807e4818e001bc08000c70d9778855e49ca24002a08156c70003e880a02bfcc800180802a7301d328803208001915b16a48028080080f00768c801e0b3328007e02a594002c0232dc003c,
  0x34dac009c080006d03540c800e0800d81002ea8801ca89d50006c13705800c0025b480080055c88011e16c3ec027008028d9001d7c801a08a8a8001202c62c001c135f9c0014a6660c005a0800713002ad0802251270c0086b3f78000820806c91001f7480180f7b54003e080057782a6b08022083e9890001d480560801f9100626081b602de8402500801c8d0445ec80bc0449d40006080222b097cf0807c01a2680042080018d080042d037ca50006080007f0800095855859002c67b1d00004081234d0004f880b619e06401aa080009708000c102ba49008a080011b02c4a480ba43dba00112283374012e4c46e0000402542800240800985dd2890802606acc4002a4055b0005e080004908002870e3425001822751400f60b77680062074e6c0028193f74001e08008a5056d48801a258ac4051a0804a410074a08012,
  0x8088eb00194480c601bb7000c8080314b00488080b2020e4401dc0db53c000406f2640036020eb00026080063d00e524800a08005d500bc7080f23d367c01fe08019810b7b30806a62b734001e6c8e200056084de750000948006080023b018128805e0d071c006c08048a1000d4480560803b030064a882c80800959003f48800c08005cb305100802a15602400300803e0500999c803c08001338b61c48030081b00500128480020801f7b002ff080527ccfbc0042080077317a048802c080bfe30034f080d0606330003c08156610004088002039c94054c09a9fc001208710630001588034080009508000a30566d1001e0ec43c0026080214105d5688096266504002a0802aeb01a3388046119ff4000e319400005808007ed0163b0801401f0d80034071f4000540800a670d3c0883680256e8002a0800e27001744805a08001d300ae40805201dab40030,
  0x325180096080071f123fac801c65160c00020807079000620802a259db400ba0805bc90014788064c8c0d00276159a1401860342d8000208013f3001fc480161110a8009e0273dc000a09985800500c1748001e080082306776c80242fbd6c001621c6180044080102b033880802a0800665008df4821613550001d453d54801140800d01001370800c07956800580800617007728808c29a5f0006008015b500301080400856719000090800608078d9008934809c0809ca30050dc800c0804efb00081c80420801f1b001c50805a0ff2f400ae08004e15e1760833208002e348fb84802808014a102153480261bc620007008086a50038408002080ea190003a48082a17e28005008008ef02a0e8807001e768022408007f791939080ba6b46f4001608009250597908032080aced003fd480400b04e4000e080db850004d0807c2d42a8001e,
  0x8df43b00007881d608002bd04487c80041d6124000e08006fb043b28809608000e908002ef02abb500460800281080033d01bf9100140818c7100053880fa080b0cb006a5c836c0c8c7c00c6080011516c230805008131b3000890800601db94000ab74ef0000c05a8e8002c080006d04e760805a04eea4007e08003e525337080b208001a306b85c803ccd3014001a1f89e0003a1da4ec008c01ca7400060803ffd01d4f8802a605734001c576fe400141738f400be249d68001808145f9000858801208001b71670c4806208a9b2900004082a008084e3009880841e081acad0002f4803809b6a400120800b991eb170800a66b10c00eaa82ec8024008cebf9000018802008021f50410788066c3f19c00760819fb10000f0800e964d84003c238e74003a080146f00e6e8808a0801feb0113dc802c04168c004608005db09d1d08006087ecd700012c801419d87c002a,
  0x1b11000ea08087c5001a9c801e080087101a5c0804607cbfc007e0800bdd003678801a12aad4005408002ab01be9c808a0801d4b03584880940800a3d00852080500802a1300e38080222e731c003608019ed0093f0824e331b44035408010790088f4801c08587b300023480505612cc0018dd1e8c0076085519b000168808ccbae80007cbb894800500a1536f00000880040528600056080526d010e04802e362fb80014545dd0003a022e24001e0800175080026b0108010036080019908001af021b1d00260a29b8002a700f9c017207b0f000a20a6f2bb00000c80d808001fd1038e481da08013d9198258806ea93484010c08036af00303c81380805c6f003a44804208000a3080035f06c481002c8443b800f60805cc900062c80184b158c00460d1e8000cc081c1b7001c38800e023134003c4f7894002a279e00003a0800af10062f4802608000df4ae8408154,
  0x80aefd000384804e051f0002dc69c2880080080116f007718800608a3d3500002c8006080037702ff3080a8085119300022081b4080017f0a630882940804955003330804a2923ac0006080422f0026508006080043f005e24801e0802ee706998880280800161080019904b07900320809caf00b6e480309ce1ec000a0805347018b40802a0802d07010374805c08010fd00146c801208006bba253508012361e34000c464c2c0076080486b0014e88006bf954400380806b570091dc800a08000e975c858803e08007735043ac804ed073c0002ac1f84c00c40801fbb001ca481b01a5b6c0134205424001608505430000f0817401d1d805a608059750002dc808cacc5a40004080790100174c8020038614001e080ae59005b60804210c534000c036aac00700800b47006e94801808903370000248006080007f1d221880080a236800060808e7500028c80180800bfb2c3b1c80160a55d00050,
  0x808095003ee0800a0802ff900063c80267f01c00064055398023c080107b00760085ac0823d3d000368804005a858000608003b9013014800601a3100036c5c70c004205a9600008540af000465ab2740042ae540000060c28bc00aa01bda000640811c800140e78b0001e06994c001c080085d08b6ec807e081aa550005408038a0127000520890cfd00006c80140800cfb0379ac8034080011900cdbc804a08071e100b038800a080353b00078c801a0c7e40007e09ec1400220806475008280804e02fd9c0012080006b0279c0829c93252802c20fd8fc0474080ac5b0076448012080058101de68802022d908009c080035bcf1e808022080028700d68c801a14a898000a08004bd029d248032080002f080024140e611001c0802291000738801a0822fe100043c803608055670011688024023210003026a97000120257ec0028,
  0x8024a100660480647341cc000c050f64000208005c9007b08800a080025f01c0ec804e08052270161e8801e08081bb000fb48020080329f00056c8028080fa5100039c80069e019000145b7518000c0801bc503f7f080a0080087171ccd0804407fb58003402ca6000300800d55109980801a47b484000a2efed800240800c250199b0808c0d71b8004e910184062e08005ad00bd60806264f40c002a6f52e8002260006c010a061210002202352c003c08005c900bf4c801401cdb400460800095080035901da0100180802e3f0394b080546f8a48001e080a43b009414808c06346401480800355011b5c80680800151080017b026fcd0010103e0c002608009d9012b0880041d64000042080312d080cf4802a08000532007d880620344d4001020c36400183239ac001a080009d026060803c0800a13007a4880547468c0000a0303b40086,
  0x802d9d0016f8811608016a9000a7c808408011a10013c4800a38e8c00020a29c800076080051b0a0e9c81a608007d34706d88060080004f037b3880180f3d5800280898f80014233e60004c080185500847880420803f790008f4802c08561f500032c80fa08024d70073088164096d4d1000010806a0800cfb16cd1c82fa04d02802e2080187d00dd7c803e0a5e953000008806c080011b03e5d080641f21380008113b480036081273900344c802e08002230346b0805002b8500034044ef800c2226acc00420800ceb1e6fe0801c8cafa800362b2dec004805685c003c08001bb00f6248026080931900eea8800608261d700025c8024080c307000134802802bf7400bc11f08400b237c4b805000820903000d4881fe08003b90088cc80a20803775041af881fe0804dc90009ac800c073b94006a08005950bdd80800c08012cd21b778801208004d5004a4c8026041908001e,
  0x80585b0045b48036d66b78008408000b511940082160c9abc02420a6aa790000108066065dac0006080018d00d0488016c3ee8c00120800eb1010f6880320806dc3009e5c80220801231025c80803c1000011b6a3d8807e51a734002603284000d6080036d01e93c822219c5f0002a08011a7021bc481ec14201400260800089080010139a379003c0800191315e208036029fe4001208001eb01cd50800a080101f0012b4801a01a458001e7ddf4c005a0871edb0000b88034650a90005c0801b23004f588030d638c800dc0800a7b1b5b208044b9e8e8005e080019100aa0482a832d6a4003008005cb003bec8016387540006e080035501334c801608065f30049f880ba0800d1f001a7c8086082f3a10001488490c6370800420fd0ec003e08adb8001c08001d35549a0801a11525c0040080ce8f0002c4801e080d4270026d0803c08009770d8be880b003d2580088,
  0x8a3f4000820803209026d54805c08f2fc001c7731840012082c93b0001f8808c0cbf50001085b630003610611c001407ac84005a0800dc7158c088112081ef1700060c823c2b5004007608003357a6ee08002058754004e08000c5080026b136b81000c0800985004778804e28b574006a08033cb022458807a0924b37000014848604b458000c080821f0092e0806408026c900a1b88012043b3c00380ae73c001c082bd0f00051c80023e2688000a0367d4000eb02da8002e4cb6cc003205b228002814f4a8004ec42e64003008016ed02439c819a08001b108001df04c38901da42335c020451e3d4008e080d16b008a00802008001a5252f40801c08101ab0001088012080230900111c80180831a570003cc806e107e8800760801c2d0f9084801a02dab8001e0270040022080004f08000c538c2990006080142f0a90a4805408021f100798c8048,
  0x81ca690007cc802448a0f4001e08046d3004328806003ff98003ca59a6000040803445008508800802bbc800340fe820007808006110d3bf080300800d81009db08048080a10b0001808006080112d1ffa7c801e0800425010518803c31ca400054367f98006c2424c000080803095032b90801e080760301381c8028080413f003ffc801e080635f020058813e080ebdf006f0c802a080161b0043088104082c5f7000410800a0b27dc0044080275f00fe848010502cd4008c023a9400be0800ab500e940810e34772405d0080007f031a9480b4cebbb400268cc7b0001e080e3110055dc80041eac8c002601f9c0008a089f6c00280803307001284800e7c55c0001226ab6c006c17ef1c0012080004f08001010cc0a10048081580f00055080a20800d8b2be64c801008093f7001614804a33131800102840b8002c08dd7d100002080060801a4d0019cc802a,
  0x4cc5c0044080a00d002b6480225f67600078080402504c050802608007c921a8048072268300001e0c253c000608000bf26a688808e46791c00381f384c001e08000ef046bd08052051dec001402f42c00180800101080011901682d007c08195130000e4803c97dbd4003c0264b404bc49f32c03fc4bc24c00cc08000f108005bf00f2ad01088cd03c00020e759000040230b8000802d8c8005a1bfdcc000608026530b1478800c0800043080010d0cda01000c0800925020278807e080016f75809c806008a1bab00007c8012035398001e05450c000a08015c527b808807808099fb000378800824b008006c1840a0006602a36400040801ad50d30d480143607c400040802f83000f6c8002a597180004080166f001e908068083d0eb000400801e088a81700001c80a00804bb302e6a4807a0801d5302887082c80800ad9aaf40081f408093dd001c28843e,
  0x29ee0003c95b9080018080008b080020b101c59007e0630e401fa08030910149388102828fc401120800295074a60800602a18c0006080534b00ae7880080e5bb8001c08000fb72fd80805ac85d34000c080690100654c80261a4b1800782cce2802080802e5b026ef882940288c0001e321b94005c055a2400307b59440022081cb0d000318800e080013d0e376480b808000d3319d64806e022340002a02dd6c001e0a85b000460374f40054080616f01b75c806e0804dfb010b20809c0801bd9030d2880ea73676c0072087a10006417d28800c840a8e800e8706f08010254ef1c000621b98800140809acf00319080240c6a780046081876f001fec81a0020ecc03700800095080010f0e4a5d00260b749001c612fe4c01c8080116f0011648014027d24001808008ef00203c80160320100042,
  0x14dd740042080ca9d00673883f259a3040010706eb4008a100003d97ee708008080040f00e1a0800c0809e2d0003f880640806e9f01e2408254080c9bf000928834e2f5b4c002808038c900645c801403361400100800c5b034044800247eea000060800d1300acac802405f2f4000605960000ac08001af08d858800c0750f0005008005bf0029f0801c7043b8001208030cb0125ac801e029748007808011e70460c8803c08007cf07aa30804a01dfb4003a100001f0800097406db9008a080051504167c800c28cee4007408003cb10eefc8016023e38000e0815c7d001084804c03ca8c00f808055e700ab1480de080010128124881b09769a802085dce28002a080384100342c8006080063d035fe88026038a5c007c21efc400ec04c18403a801f534004e0801d95006c50800c080c997002bd8801c08000a7063a2080780800481008cd0802a08542b100018c801e,
  0x27eebc00ea024a2000060400ec0012080252700d47080060801f670144cc8008c9360400349f17ac00560800d87096a00800a03ea6c000c0c8db4009c080018508001a50221050006087b3dd000090801408007cf3455388024081f363000aa0804e147c3403f40804a8900099c80680813bbf000494801002c0c4002a086e147000138804808008c3003288801a080574d007d8c800463cc6c000e07727000240224a800cc02a9d002e8052340003008002a5080033b00956102a00d9720001605fc640096098a765000018802401e780002c080472f00b34880100802b7b00ef88801e076c140008080374500327480103f1d7c01260808bbb006ff080668c247c003cad1d44000e08316250009708058ba9cc000bc080014bd44c98801624ad04000606e4f0006e3724b4008e08006c5038478800e08009fd00425c80283584340030,
  0x8005db29ee4880185b3f6800ae080003b08004490dcc8d004808000b520cf9480380803a5b0049348072023d0800240517c0001c0800a6f4fcb1880420801a3f013584817a22a4f002061a7e4403780800c9501101480403dd9c400200805a5b0015c480280811a4d0027e480060800049120b88805c01f840003a0800463475c5c80e60804b7700208080a008006a11b8dc080120800065108504801a203fd800580b0aa80122080327b004d548114a17274009c080d9450024c4803a0800abd015d2080300bf04000cc080f2ff004a2880301003680006043adc002c080048b007444802a0801613031930800406eda8004808009070168788066080548f003654818e20e6d001922caa3400481293f400c4235e9c009e235af8009c08001e701e7a080420806fd300058c80520802d890490c8800c02a660007204b684001808697270002048026080036d011e408406,
  0x800d2b014044802e080002508000df200689007a35e724003a08e11d900003080320803e2301a32c81560344e0014e080b31100123c83de0800bc31c9188800e082b0f100005c80046c97a4001e080016f044cb8800c0800a8b8084108038081c0190000a0800a01fa7c0050023c44000c080ff710046c48082080082701b090805c080491900ea0880b434c7f00024082552f0000c8804639f4a4001e1c16a0011c0808ac70038d880220801127000d8c8338c038cc001c08004e1bf895c80a4084d0a700029c806c0800c8900190480a0443bec00c8084c3a500019483d2080018d0095d8803002b738003408066730023a08018b22ed000a84cec60004e08008e15f1e648044084c96f000164800c081b14000a0819a4d0000f080085a8f0000ca0800a3d022ca4803c080552b01f0a4800c080206306f17480bc15895c015c0c3404013208001cd00cfb88010080116f05c5f8800c03de30000c,
  0x9c618003251cb14002e087cb6b0000d880b4080283d000900804808a5700008353c6000040599b8002005ac9800362b59c401680800e6b01a924816ebe90000130180001115c5a08146488b9c0036044ac800280cf5e8020c080bcab00124080ca0820b4f00050482b201c968007e0841d050001a4802a08001df3eee48803c01de80006e0c526c003a0803c1100f690805002783000180480a0000a08018d1005d3c80621398f80024bf2e40000c08000712a50f8801ed9277c000a0800ceb02401883ec0800b2d002200814eb1d7f4010a5b5fb00024080079d00af78804612d7ac002007067c004208141290001d8808e31ac7c003c0802605049df48032080855d0035c081d40a550801ce0800e1d00431c8022b9f238001e080028d08002cf03ad35000601cc50002608245b10000c4801003cbac0008,
  0x622cf8000c08163f9000120802a026e14000ebecbb000be41fbec005407aa9c014c08006f720aca480940800679475134801a0800167013ec8802e08005b309ce948054080ee67006744804808f82c01560801ab9010368852e103cec00d8080070905c2d480140b87740022047be0008608043e103b354804243829000100800185015c90801e09dbcc001e0801db30014e8804a5ab314008408000ad080010f0a454d0018342e2c003c0801c99001604803c0802b99005f6c805a725e1800060802ab900bfa4805a080025900e3a8809a2805840008080d493000454801e0801025001898804653804400d80801525000f0c802408016750d4d84802608109030002c882aa080db8500060c833ea3c5f8006a08003f10146f48078080020b02277c80cc080106905fe5c801a08003d108007eb0061a9004e080415900ea048118257e8c000c07d8d4002cada664001e0801885227660801c,
  0x802d1d0662588038c8cb8800ac6fe730005008283b5000910805e46a8a400080805e8500fca4801e4fa7c8002e03f9fc002c43fb7c0006d918880084080079f01c0c08040745ec0002608068ed00a414801c080014b3063e4800808003ad3b503480480800137a71d0481e0080612d00033480828f4dc8002a080010d080019117c34d00385682ec0024176714001c0800943004bfc804481a844003a080099b146808812808387c70002c885e208bb1e700008c80c0080308503c50c803c0803bd100595c80121bcf8800160806d0f00138c800c22a61c001808004196ea9e4801a08ddda70000408028a6359000180800049059dc0800c2be738001e0800c5f00e844802c9c88b4000a081b5690001808024,
]

theorem S0 : RSFrame.seg 52999892000000 52999892997952 0x410400000110504114000115105001554411155410104144100144111455450004115500554104155144515555451554455155514104144555554555155555154515555554515555555545555555555555545555155555545545545555545555555515555554155545555555555555555155555555555555555555545555555545555555555555155555555155555555555155555555555545555555555555555555555555555555555545555544555555555155545555555545555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999891991808 0x0 D0 7586 = true := by decide +kernel

theorem F : RSFrame.finOK 52999892000000 52999893000000 52999892997952 0x410400000110504114000115105001554411155410104144100144111455450004115500554104155144515555451554455155514104144555554555155555154515555554515555555545555555555555545555155555545545545555545555555515555554155545555555555555555155555555555555555555545555555545555555555555155555555155555555555155555555555545555555555555555555555555555555555545555544555555555155545555555545555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999892 * 1000000 ≤ n → n < 52999893 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999892000000 52999891991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999892 <= b) (hhi : b < 52999893) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999892 52999893 RSData.cov b hb hlo hhi
