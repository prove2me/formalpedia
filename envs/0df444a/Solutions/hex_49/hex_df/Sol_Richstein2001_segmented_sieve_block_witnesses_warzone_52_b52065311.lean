-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065311
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:54:52.591079+00:00
-- url     : https://prove2.me/submissions/405aecdf-6fd6-4e34-b87f-53653eea6b6c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065311. Every even n in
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
  0x8000df080013d06c8d1000e66bb94001608007bb012228800e034a3c00be936990001e08004a9060f0c806c01a0c400420800dd301d658800c08020270010e080362162c4004a091bf1f00002080460802db30422c4805408012bf00b754805005b654000a03b2c8007808019cf00b7d8801208783400ea05a3300690080030103099080c202a1b400a035481c000208011fb020648804608003cb08003fb0097a5000c328134007e0803daf006198803e080c98f000154803a216468002c080002b99e140802e0814c5f000114800e0316d800640800049080009d24000100080801307001270800a0800e6b001cd48096182130003e080125f006de4800633a0e80006080040f02593480901bc8d4000c04d0bc00c001ee4400300cdd0c001c08004a31978a4803e2878f00048059cc000c4024f48000e081fd6900016c800c080151700658480280d21ec161e,
  0x361f200050080913d0009408022204ad4000c08002a108004c100750d02300800301ba42f4800a08a147700009080cc5e2dc800cc0813a6b00054080382ce91000460800bb909936c800c0e345400480808eab00039c80203ed07c000a08003df9298f8809e08019c70134b48048477fdc004e53cfe000880801fd300b2b0804808001b708003f1010a4100020802bf900052480ee08005d5223260800204b86c050a6ed62800a293318402d081f50c005e08f838001403e6000016080050b050e7480180800065080017b08685d00326b2640001c038b3800b0ab98f8001608008e92312ac8018086371500018c80241f575c001214e320003e080013d019244807608004cf7fe918800c10f4a00062a2f9ec00047dc34c0012261330005c080017b05751880a218433c000408022e501da3c803c350f6400062809c8001208084af006c3c802a,
  0x80016f08001af1475610136080f5b10002c48002c38c90004e080025f080035500d6b5002e0dd3b8002c08136fd0014e080ac056e08003801fb58019008191b9000438802c6869e0000a3f2ff4004e1c3fb000060837ca90004bc80749cac6c002208000c108000c7046e49003e0804e05001f5480ea08006070038a880640800a390073e086080800cf700265080280717c00072026ba400b4080016f00de8480380b902f3000004800a080052f50bbf0800208012b9030c14805402508400042593bc002003f91c000a0800a130026e8804a081cc130007f480a808095390042148148080022d023d0c802a08071cb000720801e3ed90c0032080ee63000b808028080026b0064b0800809a060001e0830631000064800c069304000c080434f00109480460aef78008c08042850431b080b408007b52ae5e884540801567002100801a0f635c006608011d11c52008078081d7910018b080468375340012,
  0x80033d05b9e8803c0800a7b0049908012029cd400046cf3b4002c080009d08000a714e01d0036081a4790005c08102081343500139c801c7c32840024080f70f002e5c801e08072d70051008062035374000a179358001e08acdb70000cc80081bd474009489b1f400840800df308c15480325e526800ac080001f1f43d083a208008f5cf47c4823c0804fff00293c804601d7d8005a080010f0236c4800e0800065080065304e8f9001835d418003a080563f020cc4815e08002095b0748806408028f70011d0802652d3b4002a021f7000d6043d34012c0804b130007ec8008bf7874001c0801f85165e7c800848ffec00543eb9ac000608100510001008130080011b056b20804401bf58003a0840787000264801a07f81000ee0c8b5c01c408048f700479c838a7cf9480046719b5c003008be40300008480c006398400623623f8000a08879df0000cc804a,
  0x58c0400960ce7800360080153d00acc085a0023d8000361de8d4004608001f3080021d0176e9000c026790001e1a1c84001a0800e2100230080280abbd000800800293021fd0801e01a0bc003608000fb029fc8805802d348002a0801d7b00c0cc804208000c7484f8080201bcec000400802e330006c0800843d5d0000a6520ec001e08003a1034b60801e08005e7014b4480125fdc00003208002bd00e90c804008000fb01e684801e12d62000ae080747b010d048086080069d17cf08809c0800067044bc082aa44fafc021260beb8049e0803dcf000484805808000253602f4801208002ab006228802a01fcd400800807de900dc6c801e0e313800181593c8000a1594bc004e08000bf03dba88036080213503057c800e0b0840003c1900b8000a0805b9702b83c800c01bb34004e08aa800018081a8c30001508012084bf8900012c8002,
  0x8011a7008a0c80bc36cc64000c0804645013ed4801c080002b0dcee48386080ba7d005500800a0390e40036080027701ed80803c0801c3300100880bc0800dcd003c70806c080085d0a15b8803c08010a5007940810e0800251080033500f9ed005e0843403000048801e0801297007b3c800e0818b590000d080060ed14c00460a21380024084c1110000f0803c080059f00a1b88020080215b00092880c4083f77f0005d0807430e488005a020c5c002408043b500193c8334c74d54029c02439401240800823068cf482a20800709005a208022080133700143480a20c64f8003e080a42300273480240801e8f000de4802a1f8c40003027c2600004080006d039d0880060802c77006a8c801e34d9d0006ebbb164001e5bf198000a0800829013374801a0a5c100010080017b03d1d080540800071b5b8e88012080085d013f2c8006080094db83128807ea39bb4000808025b1000fc4801e080166f001b1080a2,
  0x65e018000c0801bd70383f08004040fc800140815ccd000d00801602fd3c00720f0e70004e06573c00661436e8001e05e6d40030080e84b0004a4801e216990003c05dfd801140801949096090867808003f5008e2080f00800e950cf9c08038080a993001630801826e2a0007e08030fd00080c80180220fc00e410b3ec0016080169f019380800e4ef5a40054235fe4001c08f895900003c80080575240046081460f001db8805c05eb500046083b2d9000474802a08003012868f0801a08002810186ec8010081a863000aec801a080dd150004d88030408338003c041210009a54b0f4006e08003cb021aa080244a9768006a93486c0086080024b010f788138080095500ae3880480a84177000008801c475680008c0800c257b79d88012487bf4005a08001c9063f70807207505c000c0762d400c60800c83024118821a,
  0x8005c90031408010080d12f0014a0808a080b4770023f4804a08001bb580a7880480a6c5f7000008800a08024af004af48006080ab0d0021488002083963d00007c8052080007f08001611d1f610038303130000a0806dcf001554801e08002cf5726a0801e11897400320d0fc0002832a8700008080092b00eea080520801f97004f74801e01fe0000020c2cd4000601e310005a922dfc00700800167024b9480960802f8100069080120801381111d8c803e02aad000e808195e900024081221dfffc067e080f0670005808040080102500f30080600815d370000c080120a4aec100000c8006057c30003e08041090018c480220dc5300014080064d11cd9880580c5478002408003d700b910800208043ed01354c802a080ad650016288010080100f4005a8801e0800d8101fe54803808001d301456c80e40800f59005b3480160db378005a01a40c0032084400f00020080300847ea300026080160801d09000f848116,
  0x80010100f9b880a60810f5700036c8006080002529220080200803533008a40804208002f908b2bc80222e82e80038085317100021880160bee9c0054080202700183c804a0802c6901e2208034080017b01d268801ed867ec002c0d6424001c2f685c007a0882c8004608542f500011480c64742a001a4163c38003e080017f103d24806c0c199c04cc080011b024c0c804a080bc33000658805e08006cd00234c80d41a25ac00120ed1d0007c08000e5017d4880060893abd0000248164080032900578c8010080069d03e3dc801e04d058003204f63c005a2a535000520800b1500231c8066080132d0010208038082db0300005080403f9ab0006e0c80ec018a08014b1001200821609e61c002023000c0018035ce4001e0817e5b0001a880660804a2300850c804006ce04052802cebc000e56bd30001e0801387001a8c80360ba3080084,
  0x80141b00571880a208006adc261cc800e1fed2800100c46080062080fc9b00056c80100829503000084802408003c700495c801e0ea9c0001808229330006f080122d2acc001e0219f00026080004f09e2dc808277b32000360800cb300174c804a0e156001b01ec080000c08014e70162288508080a4690009d8801e0800c070083f48050600734001608b34dd000030805c0801327001df88022080103f06209480ba08d9417000060807e0800175080042d01fd4d00081314f4000c08017f5000adc80700f233400260769d0014208021490033e4801a080297507ea7880460800fa30bb944803208007132aeae8801e35300c007803f5cc0006080501b011fb0806a0b8ac40170080250700304c8124080316d00738c800c3a7964002a0800ae542cfd8806c6d095000320801d9900540480a2080485b00206880c618ed4400b408b78cf00009481f6080137b0e4d08817008032590179c880d8,
  0x801d390014c48032037a18015c93d850003a0332ac008a0802b6d001038802089a4b8000c08052450097d0800608289af0001248042080668901fb2080b40800529002b8880a00833dff0004f8804e080041b02ed1c801e7c58a0004808017d5000ed0808c080019100afd880460802f4503189c818028e60c008c26005400e20417f0003c080005908000bf1df7d9002482df7000780802ed3046aa080ae1eb76c00f60b452800bc080017b08001df013661006a01f5fc0038080229f005974800a06b418000265f68c003a081357f0000f08080031f70000626261c00544eaa8c004c08000d308001cd06a495000e0814ebb0007d8804008081890001c8802008173d700014880460801003014d6c804e13c980012206050c028808003a101a504816c08450403560602f8000a50844c006002edf40062082f61500043081560c56ca900000480220804b5900bee0803c,
  0x8180d700075c80020801c990033688028021e58004e8179bc0036033150002a0804255016b24804e8632e00048bbbe700054430ed8002a0808e73001f2c8044080128f00142c800c0800943009d9480dc2ca90c011001f19c012c03ad6c021c080509300d22c8064080013901785c80660964c8002408123d90000f0800207c6f40034080028761929c804202a300001806c0f00104036ab8006a0b91cc00544cd2bc0008082e4590000948082654ee8002608137f50006a48058080223108a1a48090080042d2123c4801a0800e2f0018e8805202798400ea082a75d000090801a16c6dc005a08003c71a051880520800f6b0082ec8152471940016c0805e1b000678801a080079f077ccc800a08000c5020b20804ecf4c4400f003f75c008408050350061bc8476080b633005db080520801c550075b4806e0801c270760d08042080adc3009fec8040,
  0x813931003f2880160800c1107209c802c08017cb08db5c800a08006b900bb508018077ca00002080005912de8c80364693f00040085287100009080140c0ea80064080012508001750621c1002a08390c50004ec8026093f61f000020801e08055f300899c800408252530004a4802008032350024ec802408000a30800133094da5002a071180000a020b740012028cf800fe108f8c001e055b10027c0800779080079d002dc90198080103d125eb882ee16712c00a2080497300129881f808004c740dd88805808001850800241010d290024042ba0005404057800380803c85000aa8807c0a31d00008080112d3109c0803a07e9cc0060080a0010008c4800608000e3052f80801e0e1ce4005a68f7900002083cadf00004c80460801a6b035a00801204e534002c08001fd08004d50080ed0022080572302d24080321f30dc000602fb10000a0319bc000e0800407c6c760800a01f434003808049df01cb1480b8,
  0x803eb9004158800626433c001e080064704ad30803e0800095080017f0b9b25001c0589bc0008b30b240052066288005c668350000a08003d7004734801a294328005a02530c016c01e59400a208dcd8004408002d7004ed0801e7c5d3c001ea36fa800109a7c88003222e5bc019e0a9408028602a66c03fe050a50002208007d305bb3c806008001e7080028d01629d0020039d6c001c08001a308003e5037add00120b14b0000e08006b90464a48006038a880004080ddc5002ca08066080094f005874801a5c26a00012244e04000604a1b0003a081912d0000fc808c0800a310081d4805208000e50b3640833823bc30002a0800089080017b02d6a50046080da3f000a50805a08027a700576c804808782230000cc8534686f0400260822dcf000518801c2d0b4000260790e4004c080015b045e7c80421b56e8002c080143307628080cc,
  0x80325d00bbd8800442c630006e75956c001804f56400fc033c94004c080d96d000474802c080d783002984800a080006d62fe68811411db4000bc26b2c80442143394001425327c0024080e94b00028480580802fab001ee480021c1fe00024080031d2f2358801e0815be1001b1c80820801709002148800c02fa0000a26e73fc001a269cd8000a0800a1f0b2c8c80360800af31b7728801403c76000720833bc00540804801002cd4816e08025b1056878800a0800be1002b8c809210000254a5dc08010080003b03e7608050080055140538080707f7220009604b96c00562332a80010080094d0178088056092c0590000148106080149f003c90810e1fc02c009832ec4c04f2080448f0080c08166080059907e0fc811a221640008008007e1031f40803608037f300718c80240802e0704a3cc802208015f70048188012274ee4003208000c501e1408004,
  0xd7598003c02478000d4080fdb7000e4880760819be900027c80740470bc0028029a3c01440a227c02e25b9a28007a08885c00a20803085009370806008021e90883108022126414004402dcac003c083e4a100049480241b52dc00340615e4000e09569eb0000208030080008908002b3019c01015a0287dc029a08000e5080074f01c1b900960366fc000808421cf00004c801e08042c50179608010080044f0f8b80800e553454001c0801d69004344800ed309900064080a29b0043c8804a6ba6c402bc080188f0009b482581b9564019208003fd3a82e880302462e800140803fe901cba08006107294009c04171c0034088b93d00009c8020080092f04b404804208134c30032f0801e47b454000c7e8b54002a0812671000548802e0800f7f01101c80321752c800540203600042975d4c00160806a070014108056081268b0006bc8006,
  0x46fab8000c0233d00018081cb07000240812e7006ac006c0ba26c04a20853f8003608030d700444c807a080026b0800329005cf9000c081880b0020b080769cec1c002a8cbcb000268f8a2c008e49417800123e37e4012c04bb04006e084b3b5000050811a335d1c004c08002cf00b2148036080040f01018880ec0800907687940800c08a1471000028809a02afcc00ba6a77000008626d7002680314a00074205f58000a08005cb003d2c8012080792b003f008074271b080078082a1e50008a883c00800c5f005498812c0804561004cd0800408007bb064608803c0801813019e30801a2c6324004c094169d00003c800808002f90438a48096080154303ae28801008003e504fc0880a808117d10004f880320805b1900bc14806a0d3020002a117dbc00ea18dba8020c08015670945a08018080227f0011b080c45a24a8000c138210000c,
  0x80065542f550800651f1fc00641a2e9c00f00b316c00c203eee80142080002916dc1c82340800c0b10ccd4838c0801a17002c6c800c080d29d0001dc802e01b6c00048476790000608017ff0044dc8024030c6c000808008271f0a6c80ca0803dab00d3c88060080cff7000528800849cd68002e5b3d7c002410f64400680804be300128c808a0206e000060cef5c007e0802f8303336880b20764ac001a139940009066cbe0000a7ff11c003c505e0c0038080cd150063f48042030820001c080169f09e08881f40800fb300ad80826408026590ea2a881da0444f40252080023302f5a0806c57e888003008030e500497880520802bf3080304809008165470000fc800605c508005c0800083080027701cee10006080e92d00278c808208092e7000630805099ffb0005e389184003c08003b901b9b48012841ae80030b6e6680018,
  0x5ba07801903c8418000604b5c40104082cf170001dc800404edd4000c0515f400360800eb1007ea8812213105c0012025450003c083a4d10005f8803008244330004d88016080230304fbe48008305e6c003002860c007208049ab002518809408038cf06f270800c6eabe800660691740024080083300783c801e080018d030a98804a0800c610f331c830c08006f7035fb4841e080016103a5608066080130d0366b4801402e6e4004608004630801608030083152500024080cc08a59490000188030080122901d448808408018b9002c40804e08030b902a1d4800c7d00f4003c01b4440008080125f0038548030083791b00059c8036080397d0011c8807008000ef02abb8801e224cac00620807321000218803008026c9051bf881362e647c004408001b70085b48048956a14001e04cb5800580800853009c78802a3b228400200805da3005f9c802a0919a00018,
  0x80194502f35c82f208018df004c20819a081cafb0003f480100a92dc300000c8014086516100003480460800b51006378808675089c00ca080420500db18808a7c9104003c080f8a10002f4801e121ad0000c02d91800420800025b8725c803e0824839000388804ece1ddc009a08004c7031b488026080670300167c80120800133080019103a0e900040801a17001110801e069b1c00320c74b00018081b2db000340816808023830d06d08564080164f00b968800a03feac0176080028325734880480800c110082d880460800f4d00aa34800601d1000066080206903ff6c80e408002f9006a2c803048eb1400540802c0f00917480329bbd0000160806e3300051c80600801843001dc4807a9ef9e0001220461c003c08040f70099ac80ee0728e80038086add7000038802e0853b3f00012c800c01bffc0002b84740006a08006d301f0a480c60bc2e0023c058598029e0800d8d00201c81ca,
  0xa0b840028408030ef003d7882fe08018e513eb1c8114644a9c00a4562fdc00120800133011408802809ef8800088c5bb800160800427006204805a0801835009a68800203e024000a12f69000140800bcb05b7f880368efa7400842bbf4c009a04110001f80f5610021201bb54000608069a30005e0800404a47800020802b4f02deec800408068ef015e0480440810c3d00126480b2080009db60ee083ec08023c9006e3880ea080033d012bfc80060311d8001008001fd553908800c0810c8d0009f080202a6e900024023fc800041127a0001402d248006a67ee040018082b931000084807408002ef005b54803a08030290009a8802008014e3004ad88028081e45d000258806e01a39c003c081bab1000f8c80b2080385700e910801a01e70c0004080001d0f4b0c80360801ead0022f880500816741000b7881d4081f4150000a0816c080013362302880c2,
  0x8004457e607480d0227e44004201f788001ed72d4c00420800025080013d563b0900aa08003df01edcc8058080876b008bbc803208003b368a610801e0bc74fb00000480104261ec001e0802be7007908801e15bc640056019d30002e136f14003e0800c4104c2f88028080013908002690201d901a008013690087f880185229c800c409981005ba442a2c0024d47bb40076080f043003858809004f0f800380807f6d004f4880185c3fa8001e0803fcd003224806408002ab07707c805a080017f08002f9063751003008967330000f08036080715f01c7ac802c119a14009c08013ed00146c804209e93000285256c0011008007454e0ce080dc080cf190049f8800c0fe61000181000067307c20807408006a1875cd880280809a9d006b88801408098fb0023c080301ec8e000301000011080007192fe01003cd4195800ae46987c0024083517700017c809a080119b35ff10804ed8e5a4002a,
  0x1ab5780084080151101f680802ab7a53c003c08001191a5524803285e3b0007e02d284002aa92400020801ca70002608d52400240800397003efc801808004490534ac800a080dbcd00109880720800493a70ab480b4083d8230000e48048456b64006c08038c5000444800608dfcab0000188054389c7000c063999004dc080f5b1000ea8802233948c005a095580002a07bfe400bc022b7c006a080069d0db8a08002a4be7400acb91a7400020e3c80005a0802f29063f44801208002dd080042700824900160800b8d04b0e480f808f265d00005c802809e9b4700000c800638c0d0005607b10c00c4080c0d9003f84803e080830b0005808046028a1c01ac09f9595000014808a58b368018a08030fd000edc81e8080512500044c819008015830167c481400800e8f002ecc803c081cc490018c48034080094f0072cc806008002f51b4e0c804205c6a00032,
  0x8006cd0132408052080386500042c80c64ce0f0000e080a71500bd1c800a080e09f00012080080803a6300c1f080780890787000020801c01d088001201d994002c18986c0016c108000198c181b004fe0801ca50ba054827001b90c00126ec130002a04a5d4003853a584008a08003b3047ca8800c0800593006c20801e1cc3ac00180831e41000124805808177b30015fc803813a954002a0a1e00003a080364d0755c4800e0a057a7000010800a7eaa640014080048b010e1c804208000a70cee908028045720006e4e4a74001812ef5c00c40a6adc003808021e9001354819e019de000480800191022330809408010872919d8813a0822b67000f04852008009a90718ec80080802443028c3c8046080a033001968802a08010a5106974804208021e50012c0802a032cf400801f8a24002a080247f0cdd78801e082975f00038c802a02bcb80040,
  0x30a8e40032019a6000100800061314340821608005270198548006080012506f2e880141988e00166080970f005cf4807408008bd2d227c8012080a69900023880700803dbb062538817c0316300244080061f00b68883ba08001750474e480020807baf007c10802835796000023ae89c00240801021191a94802a08000437808c0800408277f70001f8800e82831c00221ac9e8003e0800649011bcc8006041690006408033f1001ab8826408000f1513cc08008079f9000040652f800a808015371737a880140801697003cb080240802a8300153880960801d69000b748024080232f086354801e08021dd002308807608000e3647b14809c0800e570158dc80aa080db73000bc08366178de401ce01b9b8005e0df83c001208006853366d88008082c3cf0002a88072039f64000a027ff0009033ee50006e31c6ac000c0a1b6c00640298ec00840d980c0026,
  0xe2fd000fc0a41c800120800eb70b701c8048081f13900026c80120846db9000080801008d060000608000a70273e48008749bfc000a01d49000b408000fb202bd8805a0807c1900033c80061b040800a4af864000ea03123400521e8208000e02cd2c011a729ef801c0080065b01cde886440800709005350806a1e5c040054083fde10001d480560a2e6c500000880240805fd5006580800a01fdac00c637c92000023fd4bc007e08000711184608012081212b000d1c801008798400301bb97c000c5e12d4007e08002bd011418800808012cd00b3c8805a0809d97000b3c8040a0b42c01341bd514009401b0b4000cc5484c00180663e4001402048c002408016190c60d4800c080067911539c805208002d7080032b00e5210026024494005808021490785648018080094d005c4c8012084cc210000308032086f13d0000ec8034,
  0x7831000ee08004cd03549c80380827d630005d480180858f5500021480307ca4d4015c08067370007cc808e080857b0001e08014877238002808051df0257888068d865480100080046906a33880e6dbe674017e0878bb90000308020cc6df001328b991c003408031ed00a11c80d808000490a3b848042102810007e080139d00b07c817c080284900088481a209b2bb7000018803c0800a630b1720806008013c300c72080082115700012080098f01e2bc800c08001190d8a3480120800af30027b0800a0800d870025bc811016cacc00ee080a38700e6a0803c0801723000bb8803e5bd854001e080eb6f00191080a01042b0038a0801e7100384c80f60803c35000e70800e13519c001e0d8f8800660805f770163dc8090579e2c004e08007c98f2850800608560e300023c800a080f0bf000b70802a080006708002510a51a500e608009850022108072080136d104b3c801cac329c005a0a0ec00038,
  0x8048190137fc80d2080002f0800071194f01000408754990000a8803c0801d3518a08080060801f6709c684802408984400060804d05014460805c021c98002806dcf80008088298000a0800265007ddc809608002336b050880080892e800480820851000c58801e0fc13400040daf4c00300d17fc0024d92a14005c7e3bb4014a5a09100040080006708000a30339910042cf600c00320fe1c800fa080b9e700030c806e08003a92e1f0881ec4ec9200064c5dc78005a958af400c00800cfb45fa2c829002aea4004608091db00ab18802608028ed013924808e0572100008080074bbb2ac0805e297414001402afd4002e01bd80001e0a2668d00000c80020802d4901d24080964d6f84003608000894dc9088018479ee80034080911300825080ae080084102c0f483000800fd9000ffc81fa08001330325c080a008010a52233808036028a940002,
  0x801d3f007ef080a4138e980066080022d0211ac8072053c98005e043f14002a080021d00b328806c080046901e8d0801208005510a21d48062391288000a05d594002008000610a4b6480540802267003fc4803a1437a80468108858051c08044fb0123f0800229dca4004008219f10003e480080830e8900020c80340800223019374803208000a70800101042d91001202825c004c08001f32d98dc8006b118480074038680003c02118800220823099001224803c0804f91021384802c01cbbc001808003c7019aec80a60809cc1005958803647f99400140848c250002fc800a612b7000201678f0001e035ddc00a0080380b0026c48042080f7a500357080320804fdb00422c8048d39ad40060080067917aa648142025878006e080477d0009ec803c10000290961f4808a0802b3d005390814408045ef000cb88078062ac8010e03fe8c044208004bd071628801a,
  0x5e65a4005e0803f8b04ec48801e0800469022bcc801a08c6a8005818e4d800120800907013bb4802a080021d0139808084aa7768006808242e1000998807014f028003208112270001f480a81065ac0016080020b00df9884da08003a905c78480740cf70c0006085ed270000408090080002f6ff820800c0832281000398800c080c59b004810800a08948670000cc80068e0410001ab7ea34000a21f5b80018080177b22c458802c08004a350fc00802a081247500041c800a08053f3000f1880a40a2322b000010828c0800e595ffb688002191ee4011e0478f800f0087f1e70000a880185d43f80006088fcb100006c802c027c64000c0b690c002404e37c043605521800ea084a3a70003cc81a0080285b000a54801808e226500004c801c08156f1002ae480ae080098525d6a080260800af301196c800a0827fbb0001808008c084100036028fac007208004450187608028,
  0x80599f000684805a080468d00e5508062080050b06c33480060800277276f8080644fbc480014080546d009cd080fa080092300c03c83683343ac00be080004908000b505c491002c1b79b800100802a5502a918803619284c001e0441900038080353b0006408028080529d000ff080269beaa4002e04e198001a080016f08004c100c22500760bf3b8028e08008830053dc80ba080091d07a1188038080139100323880360f542c001802c93c007008002f91dc2bc80421ca868000207be2c003071005c005e076fc800e0080161903ae98834038164801da08010c002c0800971002cd48022080135d0524e8805a0800a857219bc801e08cb16b0000488020080be6f0042388012271c4c002a08013570162d08072080da3f000f1c80340800a99cfc18c8020080c09b003134801e0801b310026d88024080020b0e234080703418e000aa08001372a605c810e5b24d0026e0805bfd006abc8020,
  0x8074fb0166a88178080102b007b4881c20805b79020544800808000e308001a5010ffd005408833e100002c802808001cf08003d70096e500080387d4006402e734000c0dbf84000814e5c4003609b215b000020803008027c10009808196080a135000324802c08006c5009d2480ca08004070f15d8801e1360a400360fb640007a080115902722c81560800e2f010de080d80808bbb0061f081183dcbc000a2111ffc002020b484004e35eee0023208004a300c5f4818e0202600064428f880044076a30004603bfac009c08031c7000c24800e46c55000820fc504000e08c3900034250398000e05c27c0064ba699c001e082aae5000af88050080004303e1c8803608004ff05135c806408021af008cc483329dacb000162db5ec007a1a46b00022c2e38c004a0800b471e8dc8801c080020901de20806c0800251097db8801a42091c0028,
  0x1a4cc0002082bc970002608028cdf3b0000ebb1b84000c084622f000064805408004cd0800617007cf5002e08022bd007e1880de08001e701c38c815e34006000280837337000270808c0b1d8803360800833008bf484b6025760002201b5c40006080011907c830801e08003552eb33c80726f6db00012082c05300017480bc0342c40036080157f0c3ad8800408003e58cac60800e080050900365c8060088bac004c024594005a032f88009208021dd077d44800a080a5d9001680801201f5e4009612d17000246ed3780024021a200062080456100171480340255e40020082533d00040c80d8114c74002a93b57001420803bd1034a048174086235700005481c20804eaf00204080180288f0003e080b71d0053fc8078080072700431c802ac25fd000120208dc006408310e100029480440805671000434813608011fb005a3080680556a001ec,
  0x800a8b03e07c801a0800f0d01f9c0802a080017b01db3c80ca09bbf8010a0800101a7001481ba0807895014eb08036099ec4000e1a198800240810cff00040082c207d064002c27bd140028031a9400c60800b9b0571388002080377f005e94801c080092f0020ac80420800599005658806e08035d5001c3c813002004c001a08029d50008a8800a08004a384cf548020580cdc006c08012731509bc8022080006b1fef48804e04d3640036080042501866080080806751001b50832a08020ab0017b480646ff96c000602d648005ac3531c001818e724003808003010b7a9480900805d190055c480fc16055c03660800c616bfd1080be162c3c002c04c7e4000a1c4898000c0800f7f12255080120800373195c9c8056435fa00064081c9330001c8804e1786d4003238aaa8000a08001bb0800259041725004e0830a91000078800808011e7005138807c08009d9003ba0801e,
  0x8002094196408026080010108001cd0134d50028023ba400c009e46c900000c803c0801da5001adc804e170d90008608088510001ac802eaf68d8006e080008301b4f4800c14ebbc0010080006506b3c4800c06d86c000e039860006008001f3009a6080341224a8000c0800aab0317a08032038044009a08ec339000018811a080027700af8c802680f2d800040801c730e5080803008122ab0001e0805a08021951336d4802a0837d030003d8802008034f1000ad8802e11ce5c04b208001df007c1882c8080bf71000468803249e124001009eafc000c1dac9c00389a2bfc00160800251021930800e0800da300a4e4801e08014450cfec880d60728dc001808018c112cef4804e08000ad61d280801e79ded4000c40a30400600b0fac000e08012cd016cd08046a1de04001408073e7003cd4804212570800f408071c300c4b0804e080003d08004e105abf502e4075c4c00ac,
  0x6558600050080002908000e92cd80100480800923d415f0802e08748c0024080004908004c107794d016807e2c400328cc3d800c661c36402bc08063eb00450c8062090eb1100005080a2080187d01594c808243e318003e0802a2503409c803011293c000a0807a5f00169881d6ba8d8c001c08025d900b1e480c22f92d0001e79762c007c02e71c00840803a5b0017ac800e081b3890003688064080008b02ecb0810a11f60c01660801fb5000b10801808001f700cf008020809ec0003c080038f10310880d608000e33571d4802008004fd0b8754801608000ef011d30803808a3e97000040801008010af01e060801e081045d001c74801e080228501ba3880082f18c800c40803f59005c10826c0802e79000778801e28de64003408002e30d76f4801808008590075fc8056080013d1e048880660f70c403720809161008f688064080069d00bac081b8095e300120080551b01aa70801c4de068000c,
  0x80169f00e70481542d9aec00c6a30d88001410df2000166d068c001e080016f080017b03838900a2080026501077c806c272964020a02c02800384ae148004c08000d304c5c0805a08000e99c707481161b442000060804f67000ecc800c08091ed00143c807208000ad0312e8801c083afff00006080020803f0b0006dc80a80800059109444803a141f18036e0803091005ffc808202f718004a859e1400480821e2f00013c806408010850e894480600800065080025f076c8d0020080388f00531481000864883000024800e0804f8500eb7080a60808231003e4c8002080080f006c2081241c10b801a0086bb6900003880220802f75053bd481100800e9b020a8c803008003470072a4800a0805d55019ec0806e0800ac11adb0c80ba080254b001150802a08029c3005ce481d8080290301af64812808049ab0008a480a6042e100008080aca90050c0800c0802b7b00fab88046080070912b8d4801e0800a13008ee08006042dec005a,
  0x803373015450808410000174e8c5880d80800757249468809c08021b30273c0801e081a2c0116113f380016080020b63f8f4804e0800595013b3080980809ef50045e080fa080035b027a1481dc32e9fc0040da5f1401bc063a2c00e0b610c400420806929009868807c081faab00150080207faa4000300800acf00d46080580802b1309759081920801f9700836480420800709005ec8802408009053bbd40802c0f0e6800460216b4004a0a8d79d00000880a292d5e4007c080114503decc80980803109012d048082080007105935880680798f800121490cc00e808034ff0007a4800e081843100080880341b32d0002608247f10001e480c437e654000608000b50c0990802c081516d0000f88114080cdd3001c7080c0080061703e9508082834c2400e6047920013c08049e501f4b880b63ffebc0090080247d000d94801e0845f370003a080ea08008f900265480360232a003d2,
  0x1723080018023f88003e0e6d34019c08007d3a07b7482120826c2700040082ce080001f900c5481a6369538004e0800b03022f24801e08018eb0526c0801204fc340064cf5394002474e41c003007356c00440801b73034a6c807014a24c003c0805f35004a04800c1bf9e4006e679e88014e02991c0042094cb0d00001880306ed708000208009f700a96480780800e5d00877c809a0bda500024080205f03fdf880ae080c4a50017c4801a08001eb62e92885461397a400e448bfb40012085698d0000a0801c0800b9900c318800614c6dc002604bd90005ac7988c000a0dc368002a081192f0000fc800e028748016e080801500590c801008002a1284484800e100001d08001610c6b01000a08006a30025148068b4f05c0082026148001e24dc5c000c0800d2d55e9fc80b60f1b38003a08004c12a608480301d2614002a,
  0x8092c30004188010080041908f448800e0800e2708444c80600806fe300e89c805a50dbc8000c078f500012080ba07009f44800408c12bb000084800208595e50001a08012080098912085c81061d8fb0001a080091d066db4803c0800eb70026d4827408024f703ca7480fc26b524004a08001f708008e1009b91003c08009a30039288004c8aab0006810a5c0004e23779c001203bf000048913bb0000c080378d0008f880de0800d8500ad14808208025810067388008080059f1060188084080428903718080280800053094650803803ee4003e278498c00ae083cfa3000120801808516b30003908020080265300af90800a0801273003894800e0800de5007600805e07a39400080642bc00580886a4000e5cb1480076080729b00cbac80a816e9fc000e0801e2f00ab508012081a19700067c807c080618b0016d480f8080236300fb748160080238301a85c80080a7494000a0800761030420800c,
  0x807d54000604ab28001c0800071075c9080660800c9d1e0fb4802a08006a101c59082f602579c00360800d3d049f18801808037d50018e880180251a8003408002417a2a70808c083cec50000b881f2080263f030c7480b20658b0000c2781780006080076d022dc4801a1ff8c8002406865000580800151035400801a083f0a30000c4802274bde800960a31e8d00000c83a40805c7d00097480700801e71000eac81aa080e1e5005d608020080006708001d30681a1000405cc28002c2dff400022080150500ab0c8002080461300b278804e08000f1202774808224c528002408000c113bab0806e0800655009794804008ad54b0000cc80a80800409006054805a080142f00195083563795bc003c080227f03e5648054569b84002a0802b6f000af080520a23e4047401d01c003e0af90c30000088094075060006c17ee18000e08000a30639ec8006036a60001c0929580068,
  0x8055b7026c8881622820fc004208004d507dd30801469b4b800484d2a38002204de14000816372c001c08001cf74aedc803e0801c09001850820a081bbef000bd4804c080059501ae1481c4080160900207480240801f510296b48004080064707ceb480a8080041b08007c30047f500d4080276b001594830004ac54007c0ed8c400aa222f38003a087fa090000cc81a002a2a40016525fa80030aa6178000c08005992bc230800e2f79a4008208011d10037b080180803ea100054080140801e8f02412880520802c3501ad9c807a08011e700b98082220801e2b0ad224802a0800089080027704d73900b208009890017948048095f4c00e6080269b03a408803004c558001008016130079f880a80808911003eb8808a080137b007cec806608003fd55423880601302a8042002128800444e2f90003a1a8e0c0002116708003c080546100b300803c08009598ed2888006080154300dd9c8024,
  0x884487000054808c1114b40034036d440012080001f0800281473401000c08c0280048080040702158880ba0800a1f00489c8018248b2c005008042610029fc80589d04f40036729cd800cc0800d3d0016208158467150011e083d3e50000e4833633d3f8008a74cb14013808004810bcbec8014961414004007bbac006e0800653020200807207f56400482f5954003403588c005c0809ab700201480dc08201e900087c804e09613801467c73540036080738d0067a0800c0909fb1000038802208003b3017e7480840803805005dfc80860800dab009c7080040937b270000188002080028336f86c801215088000be08007450f534c800e08008c316bd88807e0803b210042dc809c1af6740054081b7bd0000bc80480800f292986b4801808005a7004cfc810208000d3048988810e06185c019c080125301ef84804a1e96e0008e39833400a20801c3d0114008024,
  0x80a6cd000214855208001d3080040f02654100ee116c0400da0801607000d70801c0800283015b888006082066300027c803808111830016948016599eb00006068dfc00420303c0000e1274e400226b0ca0001a25d7c4007208012af059d88802808ff12d000018800c097da0005408005d100484880020804df901688c802208001370177308012068c6400fc7fd784003c093204006e08003a100448080420bcc8c04800800f59000fec80d209df5c1000008840808003559301d8809c08097d3009fb080181549a00006086ca01000104800a080fde5000b40800c0800bf509e568803008006d301e70880080801d87002428801e0808425000cf4802871fd0c001e08c965900003080720c2ae4009c17469c0032080094f0ce6f080220735fc001e13ebd0003003bb50007208874c001e2cb8f000540800755042138800608057a9000dbc80920801da7002828803a,
  0x6d11c03a208002dd08005cb00634900387b444800c008061cd000758802262904c001a08001eb4d66b0800a080077320a51c8020081f7cb000a54801008042970032048054080085d002d2480fc0800a6f00435c803c080792b0008c480180ae324001a7510600010080000b08000bf2b818100080800c95196670805a08017a500118c801008004813b93948044064804000c084a20100038c8198100003b12133c8532080179b02eff881ec0800151080028700c631000608001af0d13948032034c600034079ae8003808017950045f8804608012c113614c8020080dc390026d4801208074dd005ab8800c0800a314e3040801c08001df10a328801816da48003c08001330b20e08098080a6cf0090d080040800737016608801a04da7c002488f874005856b554000c080925700038480440802f6f002164802a0800ab503fbd8801c082cd190006f080a2034a94003278651800de080146f00181c805a1cfeb8021c666880010e,
  0x8001fd080037301be7d0020077c8c008208021970008b88002080214900202c836c15c5fc000a0800923002c88802c08029c300acc080220800d0309105c801808012310132b4803808007790082f4806a0823b150005e8807e08013932202cc801208001d308003b90094c90048080481d0004388044020450007808001df007d6080520301ec005c68c4ac000a08022870011108060080033b00f390810808000fb011220805008000e507a500813c0821b9b00130884200802c9f0006a880ba05d3cc00e4080052f004494801a0314c800280801d39002208813e09d80c003e0802d65004d90801005ebf00018044f4000260f9afc008a0800301ad96208016080011501d55c801e08003d70054a8801a08012df049d9c803c08193db0000ac80362914a0004808014b70069d0803a080026b17d114806e0801fb5001e8080780c5230002a085675f000074801c0519e400500800abd1d17dc814a081755d0004d0819c1e3258022e,
  0x80044904c0cc814408064430195ec800409b6da500000c802a1e9a38004e08177400fc0800dc9084c9c80a408314d100037c80cc0800e7156b3c480fc1000053121984c0160be29000120805a1700092480261e8ba0002a08003e504531c802218e5c8000607eaa4002a08011c3005ad8806208012b9107df480e808019fd000c0c82f002b2440172080260b00135080080dd600001c03c16800120802d7100216c802c148c1c00c429849400960800b65007bd8821c8bd16000c008001f71766a08098344210000608007db0250ac80160800ae7128fb8805008069b30014c8800c08040a300404080843ddfc8004002e008000e0af4d4002e818340002c09f5709000008802a08004e104f96c807208006f70257508016080274d000834803012990c0032080b1a90032c080040804d2901d8988032082b6610004ac80d8043d6c01aa0803d2100383082a60272e4001c,
  0x802ba90067d08024471f0800520800b8978e2ec814a08cc19d00003080b00817c630001108174080049d105658807c6633f000ae01c31400480aeb640002080032900cbe080ac5151d801800be7b803c608bc5ff00006c807408001fd01214c800c080015b012d6c802a0803e57000d88806a0ab39c002a2f76c000080800ceb002990801852e500001238dbbc00342a87b4003c04b14400ba0633a800080809985000cb880040213f000260751ac003c5768cc00480eea5400d808008ad0592e480424ee528024cae1d3000160805da3004c7480064ee8c8006c97b9c00036429a5c00440817bcf0004c4800c08009a9331e34803473ce840018058c44006644499000320801a6b00bedc823410d84c029a6eb630003a5d2f04004208077b90012188068080082901fe388034b0dba000aa,
  0x8208cf0001c080280803aa901e7b0804408273730002a8812a20000079bf79c800c1d8a1c0080296b94026e080007f022920826408012cd00ce58806e08043bd002f24800a039e580056069f94000407c674001a0800049080006d092c810072080969d00d814803c080e0d500014c8078080118d2714a480c0080059f077974811e044e0800f24a416c006a081d86f000fc0807e0851b810000fc805068873c004208001370701208078879dd000180800269070d80800a081040b00015c804e080055d7b7e30802a0906fc01860802db502877080aa02593c0252080293f013d7881e4308190009808023c5002380801e02749400581d82e4002406fb0400020800493080079d0033690072408d0c003a08003cb04c2f080848931480054256ec0026408038530722b880200a2a3e30000088048094ac800900804115019e68803c2ffc3000244b4ce80022080adf300423c801a,
  0x80074b04a160807a08eeeb9000064809a0801edd01e8b8818e080080500417482924f0c68002a080016f073164801418b9fc0046080013304413080060800a8500849c800c0802a9d00120c80c88d9c44009408088d30048fc801a08000bf08000f11a0321002465fd38001c080064d053760803611b16401160e0d580048028df80070080012504a41880ce908a44014a0231b800d00800e1704816880320800d010043ac8028080013708001c103885d00020801b41009470804e080099b0018f4805a080388f0178c081720802fcf023964836c08424d30002c480060800e87034ff880264c72cc00483adcfc001220aa18005a080f23300014c806a0804c570231f080080803d7b0009a0800a2902ec0012080244101e2588144786a20017c080138b0023d881c03b9988013401cac0001808006c501cbd080061e116c00160800b992a8d1880020b2edc0060100008b46b61c801c082a3ad0002f4800e,
  0x4224400a20806dcf001478801808002a503e7c8808a9bad9c001009627c100000c800e031ac8004c08007450082b080020458e4003051080c00cc1e9c64012a58386000a42102f80288027a5802d608002e703a76c818c0800e09004064805e028788000c1b8190004409d478000c0819b730014f0803a09bc04005a06ac080006328434006c080b5bb000174800c083e70d00006c8072080094f03a128802a080106900846c803e1431c800065a016400a001c8b4003c080015b70866c800608001e796b868805452d10000840706980014021bb0002a1ea95400460c513000240800071036f48800608022250057248060080110503a50c8008906e3c01d20801fb5000f18803c080201d0008d0802401f7e8000803dcd8002210000172e79dc803207ac500046535dc40006081b9dd0000d8803c,
  0x8eb2a40024081593b0002a480104b3ec40074487984046808000830d775c8262080016700eb8080320c05a9d00000480360802cff0188f0801c080006525c6c88054080103f006f3080800801af30194f0804c2b3038000e0801343007afc803a069bb8003208002b3aa5744805a5c8730002a08003291616848016080d23b000e70804230000036f4c94809608003f50079e080501a8240002808004b1003b10801e2e811400121085d0001a0447a400e20800827028a28801242678c007808009f5009f84800c08084f7004f74800c02e9d4002007997c025c080074f0072e484a00800ae5058ce4802e38ebc0002a385dc4008428776c003002c22c00b4080090731f4ac815c08046430213fc80ae0951bd300001880800806629000d48800cb611d0003a0802353000fb48014080047f1ef604803ab80c200002080835700d73c803408007cf06627c800c01a46c0068,
  0x240180008328508001605c634012c5853cc00620a7c200258080083f00455081420800337050c1c80720801669053568800e03c6ac0018024434001c0800053080017f06273d0012080095f0199208090080050b303000800207604c0046021ab000380808405000500801c0843a8001e08090370002f48018060e04002a08003e50d618880180802e7f0004c8804a02fdd401aa08245c300035081e608016eb004b2c83e40806c1900060481b008000fb13c6048052404148006c080006108000a3214981003c01b43800120805dfd003ffc8066080157d01ea68800c08000d37488008036080e6e9000984803802d314000a072b700006082227d0005dc80b6058ec80082080d8ad00075c80c814ce94001c0efc0400140834140058080017508002570137950084093a44001402b7b400720800101032860807c0800a7f006b28800612387c0006080173300591080b6,
  0x806ef9000d50801409eac3700000880c6080357d00072480340419040012b31750006007d670002c8087d800944380f003fc0834ed700007880ea0801fe1009234800e02f708002408000891a92408060250580008408012790094588042721b8c003608100c30000f8802e6de9cc0020080026b04dddc80402edd3c005a080b7290092e880680801a3f074b2880ba084c8fd00009480cc8ff0bc000a2c9c5800a289f5bc006c080010d213dd48014d209940004025494002a9405a80044081f159000160804810cc9000d2080b5af0011a48108080009d0a690481fe0801d41001760804c06901802ae0800e271d941c803440cf44000608153e50000d880a21c5624001e0800a810024188050080f0cb0003e8802296f6fc002c080061f042514800c0802d1f0252c48072081057f000740805a2c800c01a802967c0236080118d061ed0804c,
  0x1cb34002aa0b388019e084e6550002b48004080556f004884807e080009d08000e90deac9001e0838e030001d4807e375690009808020c5000e0080060803f8b00734c800c0803037001d9c800a080007f06baa88026080abc5003274801e3afdc0005a08183250000ac8028080c36500258c800208002b308928880644f1eb00012082121100009c809608047bf03a6e080f60861775000054826a08011813c7fe082c60807303014e0c80160800923004ab8800e43c01c005aa9f3e800ac0800065080035b125e8102ba0930c400fc080068502650c800a08002dd012c0080120853ae5000054806603b3d000182b13a0002609b134003c0811fc000c5bc694002808001f7007f5c8018080abf5000264805410b4bc003c080065507190480ce0595a800541131a00024080b03f0036088006080064900598480460806929020f4080741bafa800540b927000a0a5aa70024c08054eb02efc88174,
  0x80088303c844807c080007f0d0fa4801e085c9ab0000608042080698900024c8042081cafb000d388072080281300554480248a76bc00300802383005094800c08000b50b076c806c0246840032080b6e10002688474068db0020499f03801ec0801fe70758f080540800d85001468801c080305b00345080080802cb7001180801c0801ce10a540880181b40380006bf6eec007e08003cbc6a8f08012080472f002a84803c08006b90256a4805c080033d0341e4800a0276a8001e080025700a374801208e193b000018804e3504e400b608018490223c0804808019310102d0808208034f10024fc8006552c600066ad0d3c0024080017b0b5a4c802408009ad0f987c80e6080451101422881c276c4a402880800c250082948016080394d0043c8802405ae10001e080356500bd9c800c080c1cd00831c80420800a9f0050b8803c08d9ae1000060801808006f701e1b080022b45fc000a98c2380038848bb801b6,
  0x80aa3900265880380293480076024c3c006c08002a1048fe4800e0b60ffd0000088004080bf93000360801409d4d690000088024090454f00001080960801499001abc8094093ad4009e02206002fa58d31400e816932c00ea080a2070026b880180800761028cc8800608054fd000d4480180804177045744800208027b9009878802208001cf00fe348014ca50dc001e08008ef1916f080840800cb900ffc88102080161900136c8384027d4c0028c75654001e0fa11000181630e0004e08001df080020b0b43fd005a0801a690011d0803201985c003408011a702efd48032279fa002c4080071308008f90024b90294080001f108970800c08007cd06be488010082b1bd00091880180800295008a1880020803b7b0608bc80b80801e1700861c800c0b39ac002c08017f3000b8c802e381cd8001416fb200036706d44002e0804061000ac8800c08010000020800199080026b00fd4d004c04c7340008,
  0x1110cc00602ee9240050080160f00404c808e08045bb000540803008002f90050a080260802e37000af4800a080058100360080780800a67001c50805a080259d003e7c800c080013708433c8002080c22f009a40801052d220001a170bfc0036082895d000880802219311c0456077190018802b580000a08024b5000c9c808608000a338db20810e09b23a100001c803608003d70800923004899008a080007f080018502be9500580800b7b00c534805a084ee0b000060800c0800829004c688032168bcc00a0028bcc00320800b9b048940807c039b8800905097d80006080041b08bc5c800e227300001808008690096d08078297e20004c0d0d88003608057e50016a4802008001bb0086e4806a0fe088002c080503f01283080ee27698401dc116294015a080378d029a48816412d5e00370080006702aa80804843761000120803eff0008ac8032412468005406b1400004,
  0x80374f0052ec816a0802c35004178801c080574d0007208020080049d03aca0805e0825baf0001bc803855693c0090258f44002209e3700086080099ba7b3fc8322020ac000241399f8000e0462c4001008075fb0004ec80b478279c004808012b90ccb04806e042ae80024086ae0007e107c9c00d61569d801d0080050300339883ac080019102370080260797840004080074f007a64800e0805029001ff0800c08002ef11681880402a3e2800120801fff006594801e0ddad800020fbd7c0022080199700129080540cd8d800620800043080029508c0b5024c08029e9000a7c8004027474009e01eb1800a8080030102e2b8801011191800440bd770000a080665b003f9c801210fba800b6758f84003a0803b030057a88048755c58002a0802fdd071ab480440c9cd47000004811a0271b8036c0806155004880800c09efa80016,
  0x80d6ed00014480e408002b301181482d80802069001ffc80d6905a4800267cbd0c001808f24c00280800977036bc4803009867c008408226f1000a74808c0800815115f348022030a0801fe03f42c01ee08000253f23e080c0080f4130007608120087585d000020804205922400040804d4100e8d4807e08441a3000138800c144600008c411fb8005438b240000401d8c8000c0802d9d00366080d2022704007808002f500ea24808c080109301cbc481de0802b3f01d7d880140800c836aa890800c97290800f450367000f008017cb0a8a5081fed20fe400a45e37b400e20866c67000048808a0800c7703d4c480ec0800bf50b1644814e745320001e0801609002a0c801203bc40000e08143e100011c804e0a202fb000008801e0861ceb00002c805a08009710045b8805a0800b3f1f285c81360806a3d002b088066d4256c026c0809017000c648096735388005e,
  0x5af3c0050164a2c005408005bf086cec800612e4b80046082d9550000b4806608036af05f250860c080010708003f502fc89020a080206300a94480020abce000060800959020c9c80721c5550001808014d5000d00802a07934c001e9618b00058080377500b340800e0e22f40012080a4d100028080120800b89003a9c801e0374e000285bcfb0005a093da400180da8bc00a808000590b5464806e080004903ebc080340800a6300e2f880202e9f480288080135d003608829e08002a132a4a480200800a1f148b1c807208aa78000c4a8b70006408008adc5c9e880fc0800f4f00e130810408006d300b468819608072170007ec800608018ad0302d0802c14f338000a08c22c0038550814009057e1ec00ca0e1000005a08596f900021c80140800d03002fbc8082b34a20005008013eb008480800a0bd90c000e081f7bf0000d0807808003b3003fe0803a,
  0x800f0b116d1080160fbf040176080022d013c5882b01e7c6801ce05195400f608001371cbe70831a0800e170020848036042a300022080017f131b748026bc7dc0001225017400be0801a6b017220808c239b880036b34cec0024081e07f0000a48024080180700d484801c3df5e4000608050d500feb8806e70a8cc0046039f6000024eefe4003c0800cb30987c48096088f491000028801c080021d0136808098080010705695080bea23a14006615fc78002408064f90062408188a45f10017e1cdb1400260807ded006b0880a201e5d40096079f78008e080285d03af2c803608053990003f08284043408002a08133f70014e4804235c9b000126933bc00ac329fc40030331a340038060794003a08001330374708080080029500e150801204006c00640b6664011c0307f4001020ab040048,
  0x80179f000bcc85a008000d3029c5c8054080121d1102e48072246a88002e0245dc000e080160f0025f0801830b0e0000a04265400120800727224a48814a08001c100b96480300c624c000c080ba79000384802a379d880084082e8490000c080060800eb7024dec801208017950077d080060804f2501026c8044d4b9fc001c277914003e70a618005802c62800186109c8008c08003d71e8450804e084bcc00640800971005e14803808027a7029d1c80360800083080032901fc9100a008321f100051084a6081313b003f4c83820800043080016136ee810140080759d000a008054272348006015aec8006c08007450e5b40801009af200056d9315400040cb4540006081286b0010e0800e08002cf08005ad00bef5001208004630033a08058021750000c08072110005b8801227eafc000c33218400080307dc001c0ef28c000e08009eb019808801c1509000008,
  0x8005d5106d80802e0801b25008afc812209d4e000be1232340288080031d9fd584815008000a708001bb01ee7d0072081a60900009080ea0b754c002008022a3003d0c803a0807f33000a6880029eff9c00ae0804fd9004e58802a080554f00454c802208001d308049080a80800713046200805c08303800240802b99004100801c080012596d75880f209ebd7f0000148012041bc000d20806601006c64801e55d0e000660800e752b3d24800a102c00000209a5ac00c408002f503f024802c025d44007e08001f73dbbe0805a080a9b100486482980929d3300000c80ce0800a31002060802821d5f0002c231148008a08126410002e48036394eb8001208000ad8279448034b0d234009c0b8e84002a0800bdd008820801401e9b8006a503ab4000c08cba6700003c805a080076d0081d8802c0801a2f0014c080c40800a2104b258806c081b65f0017a080380f00d0019808154d5001b4081b6,
  0x5e0ec03ec08010e704bc2c8028a417d4016e104820000808008bf07fab08036019bac002a080089f63d6d0808a06fc9400160c71100038d06e200030080008b0fc1008004813e2800120806e2900030c80329d7290003c080235305138880124c8d64000a0800449259440807a17ba7400160391e000b0081d9b70001c08028080931100db9082b41326f8003408004250cc960800208e005900004c8072457af802200811c2300037883680800509248648802208003052c6304802008011fb06ca34804e0cf808007802c198000a080102501284c80680808bbb00073c80060803857060da880100c10f80072584a0c000c0807a5f0004ec80aa080295d002e188064080087101b3f0800808005990036208010027b4000060802ff9059e5c803e081710d00035880647e96f00084c6e2f800bc08047a5000a90803c0b8408006c0805ad3008f208090,
  0x54258006e08008bd0046f480c6147890001008a8d0003e05565400820453300014081ae03001d38801e4f1564000a080015b080015d137ec9002a08390d9000054801e08009890029e8801e0a4e29d00000c8024103e3c002a0800047da223080200942cf3000010801008075250007b0801a063eec002808333c100063c813430a8d40052080e071000120805a0802db300e99480185a6ce402360715f002f20ef3040320a3f324003604138000b2080059f003624803c08003f5013e0c802c12a75c003008006ad09df7c80600804e2b006a4c80220400f8001a08002950bcaa480480802ba30006a4803619e5a8001e01f78c00400d803c004808008dd3f438c80543800003bf0a24801e080023b00a8a88006080609d000bf480861a8130002e0820dc100021c808a20b8000054208f98017a0800a3d00fb7c81f2095e8000e6019d7400e8,
  0x81daf70004a8800c0800b1b01acc080820806fe900111c8062083457700015880840801ab101ed70805a11be44001c080097100518481ec0801f9103780c8144080038b0048fc8018096dbc00020805633006c708096080475d02141c812a086155900003080388d970000ea08000ef080042504cb4d00ca29731800e4080076d0ba51080a41303e8000c19d2d0001c0801d75000e2880020800fd90033dc805a12e68000e4047fc80046080da050059f4803c066a74013409af2400120e0ca803b808009770154c8802a0d3aac00507d411c005808008836692ac8002080040901e4308010322d70003e08001390c7c54804608000d314f6b880cc0800649049950815e0802db50006748132080046300d930801c08012c133bc58803c0816a0b000180802007e7c0001809d5a63000010800a0800b0300543c80380801d2100085c81f208038710033c884421c4acc0006386c58004e08000b502f22c80a2,
  0x5b32cc002a08151db001a2880300800e5708f0e880029e59dc006c0814491000ba483ea0b6701b000008810608001bb080023b0091d5003008008f9013f2c808a0ce56800bc033bb00124b6eab8000c080044f067170800201d2b4001e027d10005834d2200032da9114006608003e50d89b0809408000890b5368800c08000e506b7308030937350004218a01400aa12a3280048503188004008017f5031e78802408000a3080035503246100081f0390001e08001cf012c7480d608015d702f17880a80802501000ac8800208016b500881c85d01fa05401620248f000040800c25005658808c08022870008b0802808049e1000900802a080009d034e54800c0811b630000fc8038cc35a4000a0910cc300003080a4194e580016bedd6c00420443b8002a19a5ec019808a6a6500003c80300714540006057ee8000e48a294003c0801bd10039a4801e,
  0x1a03400360800cc700184880d4337340008e0815be1000c8480060800bdd75a60880060800acf0f7fd480180815f7f002304800608072e3001bf0801a08007ed01f52c80280800b470e667c802a080003d0545e88014027cd0005a07760c00a8080654d01bf1c8030081a1070003dc819218062800d608039bb0007a4801e08009590179a0800608052a50017ac808a02334000062f4954007e48a4b8007a08005b302968483960216880034080002b0b5e9080262a84ec0022080008b08000bf0344a1001e082682b00018c8078080003d08002d7199c45002c1fd58400100868f570000248018080033d00c48c801e0254d0010e080055700435c80ec03bcfc01fe195ee0001208bc69b00001c8046ba4c5000560c856ab00000480460800a5788b438800c1d9520006c080bce10002e8801808005f3029898805c0801c09016960815c08090c5000cc88010058a28000208001d3016c9c800a057b7000d2,
  0x8003770351788014361030000608000b30bcd1480360801fbb00c2a880247332b0003a0801e170009fc8006256cb00050080003504a4b0802a14986c001204fbb8008e023d0c002a0802db5002ad88008080013d014d9880a8022a1802d408007795e0da080c0019ce000428ca5dc00366cb4f00006080067913ee94830608002390d8dc88074080e837000af0800c0800a21019108800620390c016e081aaf7000130800609ca4d900001480280339b400e6a5c3c800e86262c80012082665f0004ec800c05127c00620867465000028803c08002cf01658080ac08004a33f4b1880440810a6f00122080160f438c00060818280104063f200024823618000a080222b01e5c4803286d160001002b980002a08000b5078d14820a0800e2f64e5e880500802e1902b8e8803c08012c106790080540800f0d0282c8827006bf6804080fb048000a,
  0x801aab003a1c80640800fef008f648048081790f002184801e08000c5053ef8802608196430015c48264c7b3d4010256df20001003f3c000180800355011cd0803c08001750709f8802408085fd00d6508060288390003c080010f1c84c88012234da4007a080023308003cb00f5010058046650001819ba200066080164502d36c80c20805e3902303082ac121108001c080296f001a40803e39a24400420807f4b0002c08060080002f073480800a47397c00300a36bc006e01d2d0000a082f9530002ac80300800c9d007a94804805250c00060839ddb00036080060801b310b50148012080169f0109b0803008000b508001012adb91001e0800049080009740e69d40a44570b4005808008834a2854822e080098906bd0081e80800265022b10811a08142190016e4816219c7c8000a1ac184003808017ff00562c809a08007eb2a0180801e08003fb2f56a4803c1eadf400a431acec031017e3ec0006,
  0x8002950e6c38801c08002238b29f0826ad2bf4c00ec080887b005584803a0800fa3029eb080440802bcd02f0a88084ccd060001c078bb80072080058100753c81c808072950036248482044fb0001208001e759254c8030092c4c7000014804e01ea30001e30ced400520abf900002084fc400120800bfb0046788004060b40003c506238002c01ccd0007827e800000c080006708001a50577d9407608001b1819fcc805008010f3237af4805a080029306f8688052080647500ec7c80300353c400ce073fd8003610a1d40004198c84001208174e50000f0801e0b3ed40018080011901545c80262430e8008a080121d02ffbc80300804511029f0c80163e1d68001e080006703143480f0080049dc40914808a05bf38003808011a70041088022081997b0004a481760823c9500026880a80803e23028ac882ac04c5a000a850e730020a08167ad0001fc8018,
  0x3f7d1c0042aec7500098083eec30000a0809a20b3bc003c02096400180823e2d0004a480780800ac10115148024044fdc018e0818ebf00065081e608004a95502ac8034953bd403a2447d98007a080011908001cf00efb5001632ba580032080030134028c8042d362b0001c03613800325c8c24007c09a6ec009e080fb470055a0805e547f14001808017bf003ec4804803da04008440980c00f608004430040508014080649f009ff880240804133000380803008017410303208024080076d005518806008137e30009088118254cb8005408006f13b4e40802a08000e908001b702d21d0228bdf4a4023c0802a1d000ae4831c08152bf00083480660810dcb002d6080ce09029c004c08e235d00006c8062af5e6800121e0c94006601fd0800340800047080006b0fae91001208003df06c18c8026152a2000a80804b85001df08088080006108000e3045c01002608195590005d48096,
  0x8063e9022f6880321426240034083f7970003fc80080802e3f0344d4801e11e7f0000c07d2a8004808001859499d8801c0586b000200801b9103b690804c080078d00d4e88032040e04002a081d3cf000a00803008007db004be0818a08008db09291c834e2e09b0019a029e6c00060821d790001308018098c8000040800c77223248801a07d644003608001f700f3c880100382680050080060d25247880341ffb30001202c88c0054db6dbc0032360f80000c0800d8b002f68806012c2a800d61e1ac403f20ca4a8012c081ee89001240822e0b49d4002a0800d2b05e610804608000c502a114804a08002ef094f10800c0800b47001dd880f008018c700c5f8800406aa700042080026922fc2c801888ebac007e0800805014dc0801408001fd163b68804e08005d1004c6c802e0800503005160803c08094630078a880540789000014083cedb0000688022,
  0x80729b00a81c800c080033d0699ec80666a1cc800340800565852660800e40ac9c000c080079d0c789480125a4028013248c64c0204080327b00a834816c08a414001443e8cc002e08008e929b440804e080119b2c45c4800c08682430000b4800c145f440066080015b051a98808a083f11900006c802a08006fd0071408068085450011233521401b8d0fbbc00a009a11c009c0936edf00000c8098a8884c0030735d6c0034080052f00576c803008008ad18a6448002901d98004e0475c4004606e6a0002a02edc4000c080f821003f3c805c08006411bec2480d208015d70160e8804e080057742013c81240805149015b6480d8080094f006edc83c208023ef012280803a08012230b9604802a5f49d8003810e838001862939800060802d1f04f59480220813429000648802008aabcf00003880900801df5000cc880340800025276000809e04ad7c029e,
  0x1ec21c01bcd1994c04ce030618001a02f5540066080085f004fd8802a0801499008c54800c02f45c002e08004a30e6a00804a09e5cc004008114bb001d348050081662b0000f48066080059300c080801208364d3000124801e2eef20000c08005650a52f8801808005c901805880047f0770009c08184c700040880c80398d8004208058b50074cc800408004fd09cf84801808002cf03e22c805c080179b00215c83d808cef0500005c803a985bf0003201c63c019805350c00d0094ddc012608000290800065373b91007e01aa3c000e080c8d5001f48803408000a333ff30801e7d289c007e080017f0142f8804a5d54ec00b41143140030134e64001c0aadfc004e0800977075c1880a4081198900034080960d426400429be0f0000a287304003609598ad0000308030080026b00663081ee07c69403c4080050b06d6d4800e0800107080015d03a8510042,
  0x182ac000540802f83000828804808000ad214e18800c0801a511b1650800c080396b000f48809c0828ba70005a0801808020b9006510801e08005991c75ec8012114c900078080d67b0002a0803008000831cb9c080143e8bb800b42605700018be39000046086d84002408026c3001be4802002c03c004c09667e300000c80060800b470c12a8802c083dec70000b0807208002a10c7804803008054f7000f8c803c0336bc02ce0800e870ffdc8815610980c003006b5d4012e0800a9f229cf0802238099400080805d1700ab4c81a208003c7a2280880da0803acd000a7c800a080048b01d9d08084080088301c278806612c69c014a06dc08012c022cb000020800905001fb48012291658001e08e537f00002c80160800d69001080800e04744c001608010fd001338800e16478c00360667900118034c800050761660004805e8d00018080064901ec208022,
  0xb0653c007008008ef00ebd48056080002b10f748806c09cb5d7000010804c080204703fa6880b0958288003c621880000408b271d00001880422cc70c00900bbefc001a08001a30d3d6080288f52f0000e1dc44400a60b8038007808036610740b880d2080416b001734837e0f6d680122132e9c008a080a81d001000817e34c5cc00a80803145000534809808006fd207d34807608149b1001ea880123092c4003208000ad0398508016031aac000c080d3c9001524800e01c7b0005a11fdf40016163b9000140803e770005c8805408001cd08001cf026301004008001a501f380802a6a872c00aa080092f01d1c8803a0803653027504800e01d1b800342826600024080062f1d9958800c084289900018080200801c3d031e4080181b1c3000ea08009e31ad44c81aa72138803fc7867d002ee080532300511480060812157002138801e152cd40046,
  0x3d2d1c004005fae400501e63f400340802573026304800e17e4c8005e0902cb3000024803289a47800220ac837500000c80442dcf94013e0800427267dd082aac086f402f0080139d002e4c80a008000c1057aec802a9591a8000e2533b4008e020670000e08012fd00ca04800a09318000180217b0007423a908000a080867d00144c801a080052700c620803408287a7000498806208000c71b8f3c80b208002a502103080660d4f94003c29895c01340802a010391f480880c7af4001a08005f367f1608072170a44005a3baab8004091672801c20290dc0522080107b402b40804815fcf0001208308cb00006c803e089add70000d08024081482b0011a880360b33d400300800239013a5c80340800509296e148062127d30003008019cf08c4b0807001cb30004808001bb35da808026089854001e29dae800d2,
  0x800d3f06458480260804813000cd0804e031dcc009a17b20000140837b670003688046081ebbf00122480b605d860001209baf0700001c827c08541404da30485002bc7c3b480018080049327664880060804f190168b4804e08015970eebc0801e080f80b0002f4801e080275f002748800c0800175010d10801e081b655000384801801d36400c80913640018081354d00343c802208030fd005f40805c0801ab10008d8805408058ff022de080060b132c007c48216c003c080016700c744800c0800581012bc4802c1855dc00060806e330006b8801208dca510000748078085e340024080092f7737a4811208018d9007248803c86a270009c08006232318e883aa03aaa401c22fea200052d0025400723ae3a8001a0c23f4900000480180b027c00340800dc904eb4c80fc2173ec00060800b3f0026588072080fb750031bc82120803a31001300807e08033ad05dd6c8024,
  0x802fc300156c800c42488400ccb67d5c00e408010691ed7ac80020231d000420bd07402fa08228bb000248817411ddd000a008005ab00c81080800800fb5000fb0808201976400aa080042701373880ac29fa000116080033b0c527c81ce1c424800040800805015510807a08f2dc002209fcd8008a08048070262ec80088dba94001e080010100fed8800a4b639c000e0b5fc71000008804c0826ec70000f0804e08001af141e34805a0800d4f0bd780800293d064001e080821f00d84080220427a4001212ecb800c008217810000d881d6080118108f2f48024416234061c08015252b673480121de878003008000c1745ba880260c3edb700000480460901fd1000030801e01e45c002c476ce4006c567afc007c049cec001469f3a40004700df400060800f6b002e50804e08023a709f15c800208000ef08001c1143331003015ab70000a,
  0x3ac6400180852e3d000044814a0800233031c28802e0d562400360fcdb000060800823001dc48096beaf28006c080030505fc40802aa2051c00202d8134002e08002591019d0808c2dd5080006036e4400d201d0780316080c3d10005f480082dd96400240c0c1c001801b9c4005202b530007e1c256400128746b000ea4ec8f400067ed9b00002080009502dcbc80821ef258001e08006bb899e1480c60922e000ea080134301995c80b00806b7500083c80ca080ebab00124880bc087eb45000020807c080004308006d306f70900500808b13001d6880348566e00050080006108001a50d4b01033c49b928001008001b1080023300f469002a0825865000744806e08000fb08002f5012a4900ee0400d400cc0801fa500428481280800ae7004184802a080493700046080124a38ac0010043a34008cc053840036024b98004008001a304fd288006,
  0x8059d100516c83ce5bcd48003608887e90000748070082f07d00008480aa081412f0005f880100db3a800122b9a04002c0807a4b014554802e080003d08000891eabc10068d76d70002808052c7002ca0805ad1367c002007003c001008061cd0005dc806808070f900289c80540807af90032fc805e27d8180020988ee800be0807267003cfc804402741c00e802fd24001e08024a1000a0880680803d1b0051f8805403233002c2225aa403cc075d8c00721c49d000123e352c000c080067f004f14800e0892807000038800653605c00369a154000dc04b978000e08015371f274c80b49009a4003c082171f000a94816e0803eb90039108028161820000c08001e70eba28800c08002330083d0806e1e07ac007e2bc768019e08086410001ac82045bb01401ea080094901c1408042080110500426c8006081dc0b0004b08030080031d00d710807a,
  0x8064030008b8802c080978700263080844ae7f803a8208708012408009550a22d0801e08b01e5000084803c124f74006e08057890006808016885564000e03e63800066d648c000608039a1001ae0801e0dbb14002a0803b21004070805a0a415c000a2c33b800205d2ab8000a0ce934008c0801433001bac849808011d700cbfc804601e5a00030080acbd0042c0800e080062f01078c80063a71c8002250ad1400601e26f40050081fcd50005a4801e3eec180010469548003c6397e00012080044300f36c8042b261e8007a694ccc009008004eb003784845a090210000608027d10008f4801817d354002413bb1c002c084672f000044804c06d554000e8636600010080043f2c328080085243f0002e08338d10003e4807e025ba8000608001fd076ee48002433928005a080c88d000ebc8070,
  0x24913c03be08126d7003660802c02b3e800061524440004080433700d89c80420859d070000f0803e1af2dc002804740c0078080026b00f2f4800c04a79c008014b38400c408019ab005ff4801a08018c71528a0801c08007d3212ad88012a4964c003008011ef0829448002080078b5fe420809006e6c000fa0800a997a310c80e0111a4c032a03d4380432b8ccc400e4080006d080015b0268550028367eb4001408004090378d48046081844500070880500800b9b00336880040e90a00018689310003c0771d8000c08002a10178e0800e0840b250001948028099fe40054080230300e6ac8042019ba8000837f718002808039ef00055880802726f8009a080033701c17c801804e12c0018c4f08c0008080b5ab0005b48028cf579c027008000b3072c0c80ba0cc420002c0800925001d78801c080166900213080020336740022,
  0x49f6c8005008007450812d8804e08002ab021634801c08030ef003084805c08004450d6cb4804c10274400020800b5d38c2a080042c4558002408008f5220a108014081a30f0003988012049004005208001d3385fe080140819c1b0002f880640800cb5008430803208300a100008c803608298f30003a0809408780110000d8807e2febfc005aa1da080002080002f0fdebc806c1f4d44036a0c44e804c2092922f00003c80720803901049d7080260800d810307cc800a08038210030308012080077927fbdc80680800fad46f1bc80040828da100009c80b0483854002215aad0007ea97b2c008c08008c30023ec8024d643cc0078080663b000884802a080045d1d89d08016081e7f70004a4801a0809d2d0009b0805406ca5800ee0802197001494800820416c0004080187d0099b4800ebb0948007ccc474000260943c4700001480a20802b310b033080d2082701d000d7c83ac03de84008c,
  0x8cb560003808090e90086b0804e0800bf50129c48054080e1cb00149c801008005bf0ad544804a0801ac9052e38801c2a6c00008408009850a9c98815c49b9c001ee0800ceb001454802460a48c002a080124101afa880307ed76800340800a6702610080500800e8f0016608030080046300be00801808073f300e05080540808a0b005c9882623187a401380aef24012e1686580016bcfde400064b8ca0001808051e300eaf0808a08007450691ec809e0801efd000aa080ac0ced1801aa346a7c002415795c000e0801a3500d2d08018081a3f3000c2080248c2ee8000603691c006c4e00f4000608027d1008f18807208019ed04b044800a08002f5041250803208010f101fa5c801008009770029dc810404772c01000800a9300603c81d008009253f03bc83d80285940052080902500261080ba3cc42c0018080002fb5113c80360803be3004260807e080b0cb0003cc801e,
  0x83f96d0000ac8054042afc004883dcf400824474b0004e09d91400b04e79dc00a86ad3b40046040f980618080026b00fc488038080319f0554f8809a0ea5ac00140800a850036448042c6071800180806b2700024880ba1d04a4002a08003a9055dc0801e080ea35001f54800a704310000c5074f800c008033a3060cd8806e552fec000a020c5800604c34e8001208002bd810354805c6c436400220804801005658810e5f6dcc00540806ffd012324803e0800d21007c8880288eef18006c08b3e0045c31ae08004a08004c70052b48004272c4c0026080025f6ba580801821325000909e86700016080268f0277a480fc080177700357c81b0d91664004e08003f1004b9080320afccc0030080ae490012d480903467ec00180805149003e8480060830979000790801e075e9c000608028bb003bd88004,
  0x812f49003aac807205f6c8018456037001b66f525c001808004a9043d4c803c080179f106be4801a0800fe90ece7880300a90bcd0000088010be5d68001a268b1c001202ad90024a0800419324a4480d208014710401e8801a38fb1c002a081e4070003d08012080062b2c7ff4801c08a69130000548092080ad650003b08018ab57a00054080721901bfe8805207f20c00ae6ddb0800b603302c005402e6b400a008002ef0f588c809c0232bc02dea17790005e15812400720800e1d2457908078081396f0028e081460334e4028c0a9344014a08001eb44db5880440801337005ba0800cd10588003408009892a19e080020800b29218eac803008000a715fa0c803443adfc0054080035b00c09c809049e72c00028bc148005802b87800300f6d380002031d0c000608022a302a39880ae0809ebd00cd34801e098b70100001080a2,
  0x8002650c1de8806c1955a0006e080025f00607c8004081ecbf000a2c80120cb7d800060831fcd0001ec80fe79a41000e40804357002be880fa080028708004b100da3504a412e8a400d8cac374003215eba80010080006708003fb02f5f9001e021624002017674c004608162490002108050080555102437082a408016af0024a880b00813b95000ea88010080ba29000168802c08000f1080032b045851001860dae0000a0bc04c000208008dd13fe9880220800fa10135fc801e08051a1015be8806208126f700016480300969c400b408052c7034f6c800a0803f8b00250880d208052130099848032080011b080016f1a0fe1008408026cb000e488292080002bba35c480a44043d4005808593e10002ac8006082bd870008108014082922b000538801631b12c0008080079d036fbc8066059740001e5e33dc009a080028d01a0d0815001ee1001da1665b400120852ea10001f88044080082901a950803c02f878001e,
  0x8017cb0017d4808a0839f8001608019c703d82480020801e2b005198807008000e5965b08805408002bd3d28d0801a03efec0058051024003808005c9371f84808e0807039005fa08096080186700920480660912d8001e582ad4000c03f75c0006080074f27d87880140b612000e8067350001e2258ac00140210a400060553600082080229d002664805a08002770ab0d8802004d1e80216080518f010c04801c75ce0400120806be100db60804812aef000420805deb00039c8092b46218004e080138b0118c4847a08003cb00b188801006cbb80054080223900309080060802cff00368480240845bab0001a480a8085adb50000fc8036080010122818080067c45440014080059301aac48192080a37b0002a880220f8acc007408b8229000014805208017f5002bf88020270de800280801c09000d08802c0800a67004870804008001b1022ef0801a05afc40022,
  0x80024b03ea1c80520800bfb1aacf0806284e02c04a8081c9f900060c80f87bec7400f008000d356c8cc806c26ba0c0010080204d000c3c80080740b4002a020fb000a8080241700c280800612cc74009c080008308000df04384d002e0801093015ae0805a166584005ac36f180072080037101f86c802421ec4c005a0800119015018800c080041900588080420820fa5000d8c8024080ae8f00023481267b319800140db4400124080003b0800821063679003e0804bbf002a2c838e0804c21011820823c080040f08005b3004479001802d63800180f3ff800461b35f4009e025940001808026dd001f3080a6080032b00db2480aa08005a7007a30808208004e10a75bc8138080027706c6cc800296ff38000a080cce50001bc800e01b9080016080017f8510c4801209160a5000018803e0800859001c0c80d608001c100ca508104238928015408004b103126080aa0805917002bc481260800b65ae87808372,
  0x8000ad04f58480200802aeb003524800a0800d81016a40805a08880c0012080694901c488804e83d72c001e0800d0f01a310804a0801367000b5c8004080076d10d3f480360803b9f0010c88024080961f000cc080ce08082cf002f548018080e66f000d2480247f95dc0004048bc4000609915d3000018804e0ef2d400a822dd3c009e08000b3080010f0409d10156081abcd00085c81cc0247d40356058a800300080099b05a080800c0ee9d8001c100004747c8508006b6198400d20804c33032e808036a32c840006083d9f10002b8800e02754400480679340006088b3d90000508022081da8f000bc48038080040f00678480043c0bac00420801b7316797080020800d0113cfe48016039d2000140809bbd000548803a1ea86c00420800b11008f40805a080069d04917c81c41a8d6c0028080184d0031ec806e9289e800342d21300048080062b6d9aa0805408161d70000a88002,
  0x81036d00010880728422140002912a30002a03ff74005808067bd000fb481620807f39008aa8820c0800595011ed08018056aa0000c11ad58004008ae99700001880a408000490800883046701019808013f300235081c0080029300ab30810a16685c00040800c8300942c806608019b1001ab8802001e9c800c40801edd034fe0800c0831f39000078800e024034001e537010002e0800347013ac48086082adb7000058802e73080c006c388e3c00c20800b2d001d3082dc387f880108449d8800a608005ad28fb84801e08ed4000120802bbd0013bc8074a774b4001608001378b6398806c09735000f64778ac005623052802d05b08380004100a700018054840004ad11af4003407433400063a31580068025408001808031ed001d988028080004f030a68800c0622500012ade7f4008c469e140040,
  0x8099470008f4802008069a3000bcc805809820d700000c80a208059e901add88072040cbc001a329ec0002a080080f008f2c8066080017f404e6082202a9ba000242115a800080801ad705ff38800c08ce3000280bdd2001dc08002a17634c8843c08020330304b080444678d8000c8b8b50006a0800f5300fbf4802a0a5b580012080020b0c8424801e0838c7b00007880263b122c00480803afd0033f480040835b070001d480060833dc30000788068a56878006c08013c300199080460809073005754807e0800167080038b00a5a90066080745d00191481b054fcfc001a080015b03c688804808007731466a8801c294300003e0801f1b029d7480460800257080038f01cbd900144631b000305b0c3000360801e6d00103c801c080179b01613482ba08055ed0341388046080110b00381c80200a669403960384200010080008b3542408006080a87d000a8c8066573b28003c58a3d0000c,
  0x80172701997c839c08020a1010eac80a208055b702591880400d33f800060801f510070448012259008001413edc0003c08012c102f9f8802e08000a3015e1c8036080014b01728080366aa394001e0801181001f9880800769a8001808087bb00ada880d67545240048080170906e514808a08006070388f8800c0801223017340803608000ad029afc80080801c1900109c80420800167298ac08004080632f000b5880060febec004a0ddfd80012021bec002203e01000540800e090a1208805405c9a000240807e610005588042089d7d5000054805608040f7012bd88292080062320a804833e028268024a0803fad00054c8006d62f180048080017fa120f88164cbee10006408263d7000fd880366153fc0006080ada10017d0802c08a0c8002401c450005e080094d0187d480480800a13580d1c800808000e5084554802a08029870a98408006039b0c004864aedc004c,
  0x8007610381b0803c100002b614f0880660800647003efc80100e228400301f9e0c00860802e9d000fe0800a08018a7053004800c6d314c0038080045d009664805808000bf1cc4ac8042128df0005008001df15d070807601dbec007435a1fc000a0800af30cab788018ad91d800200800dd30228e8803a081eb390014f480982e631c002e0da958004404e97007cc070ae800060800dbd75509480308cb44c002a0806dc100151880085250c80048080582b003ae8807008042230008588038339e980040100001d19c3f8803c01d43000140802a130006e8802a082640500101c803a15552000a80816d39001b308066080c7f900081c8032080c1e1000160802e08002a1153ffc806e0adf08000608018c100268c8064080018d0451a4801408002ab4c727c800608135cd00032080520800dff0a953c800c24e9ac019a08016c3008fb080c608010a520c24c8028080fc2900051c83e0,
  0x80022d434480801804435000040930855000018802403030002de08089c3002bb4803008000d3012e4481b608026d50026c8825e281b64031e0800455003880801c0808bf7000ca880202d7078001c0805d3100e5b080260800565021fbc801604c428000c08023830309c080480596d0005a02e4c40018083350f00032480140610540016080034749324880500815cb9000758800a0803e6301c41c801e0800a1304b4388030193b4800540800115014880800c08c1aef00001880860800f7f1eb1c4803c0801fb5000f0481240800959126ccc806e0801d9504e5c08036080031313addc80224ce090006011ac30001408067810036b88006080472900a4ec807c080008ba02084803002beb4001201c7a0004408047cb00150880460834e400d4019ba40028080058f021e948260afc96c04140800bfb003f94810208062170002f8801c7a43f00018080c06500084080ba0800e210019bc800e,
  0x24c6c008605b67000ba046b4400902b474400840824a4b00015485440801fe106c234800e08068c5001f10808a05bcfc00a208000c133bdb8803c0804735020900803c0817015000ff8801c0cff30001e214c74004e0852721000048801e083e3d10000848066080059f008bb080540801aad007c98800808000b30495888082080cb050021cc802008032b30146d48018471704000a08023ad0010b0802464f78800780904c80078093c180012096fe7f00000c80142c401c008a08748800360231d4003a875568008c08011ab003a3080a6080156500b06481b0080c8db0006cc8390022fa4015c336d14002008042530429a4800a0802db30145f880480e42e80158084e6b300005880240800e21004670804c64cff8002a0789fc00445238d4001e0801d4b000aa0800c2b91a800300800c95006838803019dfa8000a10ec54001a,
  0x800a3d6541a080461c8654003c08001150e3d24801218bb380048080109302adf88030080a30900991881a608056150009bc802858f8fc00380632540012192da80052080112d218cac802c080dde700316c80105305d4006e0800f950069a080545386e8011210fa1c03720ec4f0042c02d138003e08061b5001504801c08019450d56e480601785b40056080017513a6788004444450003c0800d0f05cd188054080759d002370800644a93c00141f66dc002412bc5400665a6e3800060804229003f448028080003d5018dc80b61237c0001808006a1035cb0802408001af0aa438801e08024c5000e24800c5f9954008a05bd600048061730000c0d8ed8003c08002592abcc0801c0800fe900d9988014090d03b000020806009aee0d00002080ba08216f700032c80d62a4c80001a08549850001b480280ab96c001e53c34000d2,
  0x80d5490046b080060924fc002416ce0c003e0317600006049744001008009ad48de6c8074adc384002a080983b00a418801208003a9003e6c805208002c518ec7080f6027384016a3ad77000480988f270000208082b113bc002412122406b44be6f40008081ff1b0017a480c6023f500028080007f285780804a0801f0d0e3084805463c73c002808079d901341c800e0e6af800061137dc000c0805ea5000b54803426cc04001e0802add075810802408001c9029988802a080968f001a7c802a080146f2b9920801404b2c800880ec8f8001a43afd4005a080011500ce00803682ce5c00222c22f000500b8310005813380002f00803ab70003e080f62180e402d04b4ab400f608016db00cea88024c7c720002a0523cc00100808ebd00027c801808032d1001bb4804e46d52000303fa8c000b0,
  0x83a98b0004708022080100f2834c4802ab32518001e08000b308000ef102b4d00440e154400220cc69000262579d404c2080057791d0608132030ca4004003ec340090080a32b005cf4803e080158f002b60801808058bd00b0f08078080033b00c880807e14c39c002e08002dd074fb8803c033450009008004bd00687080181000061139320800e08016a9000d3c802e05c178001e08002c50de84c803603dd4000960800305130b9c803c0827e8d0000e480420812f790021788014028a30002a0d75b40066083b7d90006d080348465b8010a08006df07572480bedbce28013a0c469c0184036834002a08038530021d8826c3c25f002ec0800be1001398811a080099b001b3c800e0804a41001768801e03ba5c000c0802d4301d164802808001b7825924802a05e1d0000805f500007808000a7201a70800a1446b4004a08005032f2898801808010c10013588064,
  0x8002cf222ce8802208061c9006dd48012584dc0003808126530000d0801608013ed004a4c8002db4d20001608055b700059480ea0801723002820802c7f1b78003caa2130006408009d9012ee8808401d7000014032e48004e32b7e400160800557037ef0801e361a1c00243404f4003e08206f90003d0802ec6854400200801a2d000fdc8216080035b214178816808008e1d3616882f4132c70001c0823e8b0006488006b16f6c00249ae4bc0054080d86700336c80380801777003f34801e4d4e50008408018c10010a8800c08005a715b390800a080071306ecdc80260804289007bb0817a0634fc00be7443c0004e2e578c006876f3ac00dc080021d06b3c4801e15d6e0000c08039410028088014438860002e08007eb0a6824804e080259d01d98880ae088586700002480960c7620006e020e0c002a20101000881267e00068,
  0x47f8c00e20801319006210821e0eb654014808eb30f00006c804a17353000760803865004074802603e04800360a7fa401ce080042d01a1b080180800371dbb38080161b033c001e08014990bd768803c0801c090637e0800c092f4cd00001880300b4e880192080e7df00015c80380806b2300095c8036bb1a38000aad98ec0048580f44001e080003508002691ddd3900080800209064fb88156081c66900046484140802479000ae480c41286ac009208605dd000028802816834800a80801a7b001a288060afaad8000e08002f5080038f00a0ad0036080d36900011080521c02cc00060808cab0005a080e4c9adb800860c96f400300801433001c34804e056a700048080010d035d4080a81800011218470801608047cb044a8480180803b59016704807e6595c8000e0805afd005c248040534f2400f01082ac071c01f91c008208001af017b20802a080a59700d32c8032,
  0x8029c30043d8803408005bfade8f080542a0d08002c08018d700c1d082a417c748008c08015830210b080242226f8005808002c5006fa8809602fa840174084146d00021c804e2053f8002008041cb0145788022040734008608c1a0f00005880241a8810001e46facc009a080006704d9a08084080015d01df88800808084f1002728804808026f500a6188078080010101e89880948e326002de0a5e3c025075e3f400380800cbb5d463480ee0617e8001e474054000e3379a0001e0800e8f0402bc80160800853006f78800635aa5c002c34e95c0004907d1c008c0456940016092478000e08000c108004b101b08d006a080089b0081d8803c080055d525c6081040805f6500534880e8080a5e3000d38806c0800b5d79e4b0804409e34b500000881120587ac007402f7bc0004080768b0071dc801a1de1e0006a0893bef00002481b220201800ea,
  0x80444b0005d4801608002957e4500801208016d305ff4c803c08000ef00ec1c8006038b680050080162508f038800608001f3037244803019cd6c0040193ca4000808001f72da0648066863590000a0813997000894808a08007c30224e8803e08000e5080010f0adcd5006c08013ff0040c480a80ca831f00000480ac02522403a4cfd994001c080433902612483d4080161301ac5c8046219378002608064c1002e0c80101d7e1c001a0800d2d2058c880362f5c6400104bcef4006c08005d102553c800608201fd00010880c2030c2c000a08090070051f080900801d2100ed90801a08002e70372ec80480e610400280802a2f000fb480980800223080035500e1ad01020801639017e58807074b638001a8585fc009c0801acf001f0c8042080166d1b91a881a20a3a1f100000c8042bfc3100018080051b0d5b40800208206e1000154819828a90c00280974d7500000c817601fa300058080beb5001c208044,
  0x8004bdd5a6d8801608001510411b480300802e93001d4c801e08043eb00b9a0800e2bc9cc004e0800aab010b88810008001af051f48808c08142e100049080480801c2d0fdfc080a2080cdf70002848006084cd930001d08004135f780062092523300001480ca1e1dd0014074749000580800089080028301bc61005401f48800aa4b84ac0046080110b000ee8811c34eca000e81df1f0045e08036cd00211c80460800923003978801a0800137080035f01738d0004084ebdb00008480140802af102ecc4807801d39c004c0807f1900a914809001d63400921c9778001278186400120800713043f30801c25f7b8001e0331ec001a0805d4f00279880420802ab90044d480822738a00014252218004623fa3c003008001fd01268482d68bc920000eb05904002a08029ab048fd0805808004090742808014159ff80060025088001e086e1b50000d48006aaff500012,
  0x42a2400040802e6f01248c800208009a3015b90806a08528c700003c800c0678fc005018584c01cc619b8400ec0801d210007f4808e0802f0900a1b8844c0800257d6132080b20803d7302c9f480a40df744002e0801a351a46d8802c6667c0003a08531a900003c80265fc500001608001e7012d2c801407b1c40016205380005ac998f40012020f58005c1969300028080017b2c3ca0800268eed40058080020b01911c81ec127704023408a2fef0000248002031cb8000c0807b77011690801c08003554dacd8800208443b70000bc804e0d1218058008004ff8bc9f8800e0800b2d0017bc8012085da8b00002880360800c914f71ec8010080040902358c808443587c0032089752b000080801e082905d0004ac80820800a61677ac080321200c4000a077b980002081251500130480880801b370f756c801e0801aab0edaf8802ab20254009608012973b05088008,
  0x954480012080015d029724803e08004cf003098802a0803a5b0207d480be0e773800d401a2d00432329944027c080157f01d21c81aa080013901df608016080ecd700015c8002080031305d8f0807c05dbb8000c0805f3b0187e0801e2b76f4002606adf8002208005c900c624805c28685c000405b9ec005a08052270008a0802c3106b8001c0808153000c30808a0800d8d04791c803e08003973a034080120809d3100807480400800ffd015b7c800c08001a5080037100cda5004e0802f05004968804208005b3c6c414802a080074f00c21080c0080990d00255080b4082d3410001988200080025100b13880b20810e770000fc800c08004ff1cc8cc800e08015c1282250801608017ff0bc304800c08005cf2ea8a480de215c1000f0080300d00fc9080d2080170f00d46481580208fc001e518e600070080085904d1c080200808231009e00804e08007d328099c800c0b86ac006c080501d00e68c80940800b6f00d4f481b8,
  0x3899000c008026c9008110805209a43ef00000c803c1ca064000208082330055108042060c3400520810d9b00019880300828615000168801e088d8e100012c80300800ae545a794800c08394fd0000b4803e09c126f00000880580800bfb3c3f488012c86c64001e945a08003608017b30059dc817008080e700931c82fa08008593b66a8804c08000ef0ac290800c02aaf800180800125080018d0757090014555400001008002bd781fe080300801ef703198080965096ac001e0802d07020688800c0801357001e0080262422ac004c080103f3fcfcc838c0458240016034ab80006080004906cd2c800803075400402430fc005c04033400102d4a4c00ae048d98003608007ed1404b4800c0801e01024b1c800c08002f9006024805a23104800740801f75013270800608000d3107b6c80400807e2f015fb480200801a05043ea4808e4830d800620803611030fd4809608005c90035488028,
  0x1d4a80302bc73440160080009d0aa5bc81e00a64f401b242092000280801d350d095080180ab420005c0198080018080582d001d48806008004095fefb8800ac622ec00f60818d6d000e888048089d26d0000188008080191b0b8178804608000e537710c8012550b780068a975a8002a08096310073f4800a242550004a4ba2f400dc08008a50ae5f480ec020a04024c3fdb7c0114080ea5f0044cc8136080004f080060702ee6101dc04748800d20804a390013b4806a08024dd001950801408000b30cf058806c0801b7307cf908004080661d015708800c080085d037dd08054082d4d50000a8802050c4b800840801a1700376080c60801b9d000c1c802205691000181931a000600bd960005408017a500823880480803f7d013128802a0811449001014800cb9ea1c00780857b830000cc801a07de880324080698301ffd080d80884fd70000a080fc080546b01d9c8809c,
  0x800623003db0801201dfc40002080399b01cda8803c0804243027a308010bed5b00020025d50002a72115c001c9edb9400c606502800480fb658008608006f100200c80600800d8702a04480ee08018b90cb4008032082477b000ac481aa0a6800f00000880a8053518000c09f0a00762080119b00cefc80100212dc00024dd238003c0800161079780804c080962f0004f880660803a6700120c802a6c6eb80006081b7130009fc802408001e701d78480062d3a98000c028e3000080800035198340803001a2a0000c519028004802f8b80076bb04f400da0c8d580010082bbdf00010880260ca0953000004801c650f7c00489a27bc0026080022300cc8880280800175046758801ece46cc000208020ed00dac880ac3a70700014080009d01ef58800408009a300a2008036080cc4d0002f48030331ecc007a034ac000dc,
  0x24addc0026035408001e22327400e42177b400164e18a8001408059030004108030081807d0007f0801e124a3c001816a264005a515e90008208103e500045c8014024cf40076080028dcaa6e881bc080013d0800371024c01007408009a30089088030089a5910000988006080cec900250c8040285c9c004208038210022088074080080f030340821a08000e955928482ea080107b001e5880be0901bc001e03d500003803a07000dc080071f0135d8803e456aac005a0800f0d36fdd880460b8be400200801d6307098480060800191080038b0214d10028080063dd38d80800c61c908000c0803c710018f0802c01dcf800368861b4005a01a698004e0800043080008b0cf29d007008708d9000054875e03572001360821ea50001bc800208000b3049b108004b518380014146c00001c4ff398002008009c704dab8800401ff80000e01f574000a,
  0x128a14006a019d280086080ebb100364480280869dc003e090970016208055b1011a74823449edcc005e019f980014080370702aa408016080207d04b9b480260800e090018f8802808145c90005e88026456b2c004635976000020814ae9002aec801e08112b1000b6080ca08be5400ba05d04801f20825f7500006c81ce083a475000078804e0800b5121603c80380800b8d0014ec80be0823aad000570812002f550003c08030bf03eb38803208007db26be7c803c080cb090020fc80120862d6b00002881d804a778006e0808c5d0056bc803033f284006c04f75c00166278e8000e100002f7113ec80241b56fc005408013bb006b7480300fa354003a03a6380002080d85500254c800608165130004b880d60800b15044bd4801e078f30024608911bf00002484c20829ef30009c0806608041bf00cbdc8038320adc0022b6844000320800a6149ac6c8094,
  0x4437c000208005ad0f7978801c08035c304ba508030084c417000090804802ca600170080483d03670080781f1b10001008000bf0447308018084a9290000c0801e08006a100408c803e8d8e48001e1b7b6400520805363002d18802a08538ab00006c80240800cbb029b44802a667158003001c0980020080f5cf001a0880e2cfd4dc00fe080098f0d4248804e7df1a40070a1073c045e0808f4b000320803a26202c000e080025700d31080580800125167a6080360806a370002f480ba08000b549f9808032080151113cd24809a3cbfe8000e08001af08860c802434d5cc0024cfebe4003aa1d1680036b3a264007e1334a0002c08001bb01067880521c1c1c0060080076162f21480f00c3bf4019411806c009a080877f00dcf881f8080329f00a308800201d74c003a080033d02bb0080081cc2d0000a8d462c005c11d25c0114,
  0x8002570085b080843849d8002009e4e8010e0828fb500007c800c513454001243655000064d3fd4000608414f7000058805a0805449000c04801284e320005208029470016d480120848d430004688008080ab050018888004080014b394c80802c08018b306f5a880180800ae5002de880240927f8d00001081000e31f000689ed2600024080001d12a988877e1dad7400aa1c9d3800122532940064080049d00981c800808006fb03d2ec800608010bb37b1c0800a2635bc0012080204d00565880061ac154007e080259f003300801e0869cdd000024801208001fd1b402080085296d0006401fe7800e6080106909bd5c80482b441c00be08018d90018f0806c04aad80014080d3fd000410800c084e08003c5f422000340832ab50000a8805a02274c00e60810dcb003b68846e0810d210002d4824008004d5011ee48006080040700497080700800c830120f08012,
  0x80049300f6908002086524500007c8064080033b10a55c8006772cc800140822391000a9080362c17fc001208005810b6620808a0800059080007f0382cd0016080bd9b005820800e0810957000e0c804e08000df08001fd02cdb900607af4c800040800b3f00d6e081860800f5300414c84fe59cdd801f456dbf0003c080011900cd28800c08006b9007820804e08660fb000064801e08002f9af52a8805253d4ec00380807f5b00b03c803408156230000b4802608000df017e40802a10c304000a0800043080025106f88900c62ad6ec0074475804000a664c50008c0800b2300248880600860fe3000028801e080134524f7ac800a091b18008c080003b05b4f0801808e400500002081081bac90004208016750108948022080023b024138800e08097cd00077c802e067ad0001808005651558e0801a022a5400be9268b000ae06017406480800281066fe4811a064dd00120080042511d4b0800c080109300af088024,
  0xa7c7c00200e3a1c006c0dcf9400700f95c4006e0a4d08001808129d30003288030cdc1a8001e0800d81040fac803a066fa8005a3e85b4002a0471600044081095d0032c8801c080299b053460800208006df03373480040d06d4004458cfe4000a08017b903049880480314580006078bf40414080036d074f1c8038024dc401240800761106dc4803c085c1a90000fc8012035ca0003e03e87c051a0203d0001e0806e9f000bc4804a057e60000c0800653007628800a083ff1d0000fc801a146cc00004080102100a068801a64f5dc005a08004ff11e090807c0800c0b2b0d58804e08023090120cc802007220c003c0c3fd4006c080e753002444801c080007105b46480e00804e3500d474818a1144e0027c08100030006d884b608df99d00003c80300817f9f0001bc80680c266c006c0800b031d8ae4806c0815203000f948016,
  0x19f1c00340800e1d0305ac80541ca97c00380db844003408001bb041094800869b414003a08067bd001a28800c08093a70022b080543523080030665988002008086e900024880d8069668002a08072d900ade48012021d4000d047aa200006080428301779c844c082a96b0001dc8204081307f000d8480220354f0000808075b5010960803a0800b570025bc801e08003fd169950803c08021730bbf08803018aff8004a0814ce700019c808201a88001ac52488800043a1820004211664c00020daff8001c0afe6000320800dbd0b154481060800c31551eb08008081d4910015e0801808008830b1e30800438eea80048631fc800020856b63000034801606d158004a0255d4002e080c623002a7880120358d408720803e1d055130800a0800989007b24801e0e48a0000e0802419001f9c8018ae104c002a08001190119008022,
  0x80245f005880805408049e7003378807208407e9000054801e01d838000c77f5e00018080553900099080900800c2f00e07080c6080007f1307f480720642600204086d6cf000168824208005a71988e4800c759d24000a08001151bda288098080010f0800515011589002a07b52c024c0801085005c0c8028098dec5000024816e045c600024080161504f5788012093bc0b00000c80623ee6d0000a08070bb000dd48026305710003c081c117001cd8806609aa0f700001481660801f910978c080d8083b6e90002708072264324003e08017cb001630800a080041b00882c800e08001f31c4600800602d244003008228d90000a480b40800edb0011548034080006d02e9148066080033500b0e882ae081016b0003dc80040800833024c54801e0807dcb00a638834a3fc0ec010c88c4dc02b444725c005a0897d000060801bd70110448016080092b002778800607f80c002008a54ff00008c805a0803509002e188012,
  0x20e7a0000608005950040ec80b40807b71007224803e080535d018ef08034427488005a4a225400120828d170001b0802a0a4898700000c8008087f4e7000074803c10e734000c0bf069d0000048040051684006805c974001c08001370259a4803e1b6a780240083b2610004e8803608000b5017114820e654810002410372801163fba3401660801307003ed0826aa231ec003608018070038d0800c026928001208003a1008e14801a0919000006091edc001083c994006c080074f010bcc801a080043f04f568803c08001cf017dd0806468cf280014342220004e08002dd0290b480660801b2f00add880180800a85b18df8805e082524033ecb9db0018cae1bc80048b13898011a08000970e605c81ec023abc002808001a5014a6c80380800a756d162c806c08b5729000034800a0801003004710800e0800de7001de480c4080181d000b1c8006,
  0x38d78c00480e8bfc0036029598015c080637700a8f080ce08439e100020c80240800ed500495480460818a9d00240081580800e75002ed0817806456000f00800359022c8080ba0804a39001644801e0800251021cf081200804c670077708036cd27bc001e080e4230040f880500d2dd8008408024dd00a6c0806008039eb054380803608015b52060bc801e09e2480060080015b296d2881984f9238007008003d7007ff880b60800f4701e7b4801e1c0760004e08002d7038aa48084080043f08e5dc8034080392f00081c80383d1e04001c086f7eb00006c803e08060230025d0803001d6b002b801ca60009a080107b01313480a214c058000e06d184008808163c002a08000ef0986b8804e060edc0008669a64006a01eee8030808098cf006658814408001c93f97d0802e1f962c001e077178000c080006d0d2c60805031d200000c082e59d0000b88064,
  0x8033250687cc80501a156c0016080064911c3b880423ef3340002daae30001808106c7000160811e0bac0c00aa5f875002b20c0ddc01c0158544002c675de40066084c259000278806a420c0c002a0977a00042ade104003892d4f4001208001330800137015ed900821d66340044216c2c003a0800a81007d5880420891d7700006c8030080205f083d6c80da08005c900e29080b204a16c00240804dd701cefc801e078558008c3a249000400b6bb001d610630c039c08477470001fc80940800d2b189ffc801283c280003603acbc000c09115b900002480062674b0007a080120d09d154802a028198002888774800da19007c00a008000b312c5f480200805c29004604801802771c0004161274002005989c01b60325c001b67339e4000a0729c000082a47b00046,
  0x86a4e3000114801208075f5001080802008005090481408004c59148000c080580d00ee20801208073c100372c807408394e7000304803c08005c902c23c806057899c00280800a7fb845d480ea3ec868006c467220018c02e668002a080020b00a974805c080326b002354803003fdcc006c02f59c003c08014e3251a6480361f42a000300800c2f0049c082460809efb00395c817408010210201c4805a0278c80102a9394c00d8080011b10c10c8010080003b0aa72480360800cbb0993a8800c080010fc321c0806e080340100044c803a080151f00c0f0808c0819b2f0002688124082d6a30002d0805a1064f4000e0800025c42440823814cc70005a080f4a3000bc480060a5390003c508ab800420803a1f011ed4802cc21a4c02da0801d7b0349f88098106378011202d90c00080800e59005d1480340800d130f311480a83df074003e10f1f00018086bfdd000040808e,
  0x8005e7c2c4f88012080020b00e864800a0800455014340802a113e5c001808028070a5414800c04536c000e061388002299e58c007a083450002a08009070e0014801c080187f0a6b6c800c71700c00de080044f02c85083b0904df001ce082824f00026c81da11e9c001e0c4e80000040803b1b0006488020080092b0061588030081e38b0000b88022080430f0060e480120494d0001e080002b08002ab069d5d001801fee40006a7d708002001e9e80058071d180090083091900094880ae0804c6101625480204ca32400ae0802ccb004eb0802808004810290a080ea08702a30000548072080425300103880d208018ad002d848012080060d0050a0821c08000df080016101ef7901760812e41000964801208000bf014bd8803c08016190012a08042284134037010340400fc080026b02be6c800844dd6c00c0055f3c00b204dbb00020080082301b17080c62634040010,
  0x8148f300070880086cbc4800661118a4001c0800ad900e7fc80ba75c2100014080029500d2b880040801391249de0800256827c000a01d17800c80802cad010a1880120837a6b000464806a080009d09b88080540802dc7026ec8800278a85c007008913d300006c802a046fe0007412a0e802820fa0fc00061a90f800160804333048774802a08447d9000108800608159cb0000e48096080068501dd908038080332f00c980804e08034190739dc800a02127000420801e8f001d7c80061000035196440800608038210051cc80840800397228264805c08003cb03d75480100385a4000c0801f510143f4804e95a060009e0b9b27500000480100ac1b9900000c80c208001cf3376c081060813a03001a7c838c0800199080031d00bb65002e0800ec3004440806c08114710021d880bc080377f01153083960b00e400a27b0e80001c0800bdd899238801a08917a50000348058346974003c080e1c1004d04807a,
  0x84f897000074803a080004f08002093519c1000801e9d0002a08053fb0037dc803a08012df062f88801a080300d03946c80069a4f98001e075ddc008218a7b8002c6cfb900010231810001e18432c003c0800095017a8481020802f4100754880e602a3f4013008006f16ea60c80480800fa10073a4800e04c76000480801951001db08096080060d141cd480900808077003c5c83c6271618021c08001d3027740800c0803121042628803002e7480046071a84000e4aa860004006f2a000060fd1ac00622aff70004208005e75d69f48040763dac0042080b6b1006558800c966630002c0a907800040374d0001a0816a950003dc823804649400f208003d7831ab880b408015d70144a0801002b5c0003c1a96b80008080006d2a31a8801e080b50100013c80100364bc00f80800329413594800a080019941b66886b60804dcf004d6c800a,
  0xe9ac0000c0895b4f00004880b420000034f2e40802a080067900270c80261a402000060a98f40028c276cc026c0800641029e0c807208026c90456e885762c3e04000a832908003008038e1001788802a01bbac00120604b0002a100004337dafc8002080149f001b28804808203cf000188802e42ee7400d20801ddb0053e8801e399054005a0804adb000e8880ae08094a50001d48014081e4a3000194805808007f74929b4805a08019db009cf0805c6f3ae80010134c28000e0800b5101934c80c6082282f001250801c0801f4b0305e8804e1a2254002c099644008801c8840180092eda3000024801a023380006608eff3b00001480301d705c000a08007b50491408014080ff8b004528805201d0c400780aad84000e0a66cc3000008803a028524025807c20c0380038bfc004008001af00a164809801b214001212ffb0001e,
  0x1120ec065408036530083f4803e0812c530007b8804808019a317c798803c08007c902b0d0801c37ee88000821d9780072080057700a4d480420800abd45a9c080401deec0004208135c50032dc808a08032cb0004c8803e080074b006d24802a01fef8000a0801dd700708c804404ce8c00ae08d14f50000208036077534000c0800c3100517c807015675c0236848110004c9dab68001a0800f4700f9c48048084f6bb00020c8172080137b02f3108038cfc6e0000a080141b0eb14c805637322000dc080570b018a0881340c6b80013c0804e8b0003d88032080025108003a1008b3d000c08001071cb9ac803c097342b00001482620809d5b0022b080480800955029640801e080c937008acc801a080280302b0f080ac08184150017e882d249552c017408064390008bc801cd49cf40008080df690035fc8040056d54004e104298003e1555c4005a1ceb6800401c3a88000c,
  0x2217c02120800af10032c0815a19ddcc003208009c70e3378800a1b51fc00140863bc001608013bb26fc40801a0800eb7001444802414074c004008000711beed4821e08734d10000c8809a17013c0222080052f00c03080bc4cd618000c08002ab005780802808001af13b0f08054086175d00010880c201f564008e0802c9f009678802c080035508006850090d10028021b4000140802653007e2880240800ffd111bb0806418ee08003e42934c0052080085d0027788236080049d05be14819201a1c800b408000e91c7dd08178368700000e25247c000c024d6c00c40807ce5001554808404c1dc004e080091d30732080180832f39000270807202cdfc002008005c9004fc4802a080064180d6c8805208043270019448050081d765001304806408079cd000b3480740802b33059e0c803a080051bbbecf081560804ded003a5c804a134e70001c031ff8004408016af0cb11080fa,
  0x8050770043588016080894d005bd480480800277005d3c8038042ff40016166290003e01d50c005a12d600014803cb70001201dd6c00d40c8d975000004806a080e2c9000d50803cd6c93800740800b110f71f080180801471000c4081b008058d300d52081b0513680001c0801bd10a561880120802add0bc87480b40800a3900ed0c801e0800139011b80805a01e1ec000c04a2a4007a08002e7006ac080a007e78001a001c9400286080052942abb480360800dab115488802008f34b100002880a0080072701bdc880727dbcbc00a4080546d006394801608002810258f0801e0800313095ed4800e0a3ec80018084cecb00017880a20846bb90000648172627b4000c008006d9018b4081320800059035bd4808c0c52bc3000004802e1310880074273800000c0803c3505b3e880580811fed000f78803e381a54003008008f90245cc801e08000650350208040080024b016ce0801e,
  0x8000ad0596dc800e08d808003a0800c119afaac8038080bf3300038c80340535d4003e08006fd057be0810208008bd04129480660860f7f000110802402496801960801669072e64803c080aa3b00024c80680c0b7bb0000048126080850900027880c00813b3d0007e8803aa0d154001e080012538b6f880a229064c001e2903b8002408004e105c67081741d1c1802360800a8b013e7c829a0498c8000a080042d376f14801e0803f5f000af88012081459d00033c8012729ed000086cd420005e08008f940544480625ea920002208000c1080025908a74500420807af5001c98808c07378000661f9cf4000a08d9e05000060805608006fbb5590480187b3e6c006c126b8c003a1c5e2800480800233067f98812608003b300858c804a01e47800ae080121d121e1c826a184d1800a00807f63004e4880cc08000e510ec0083920800bfb026aa48004025b9c001222b2d00014,
  0x200000792d4d4801e0800455036060804808017f300d71080080802141000a00801608003a9011f0481dc1da7fc000c08324cb0002e4803408306730000fc800c760bcc00249980040014082bf6d0000648012080052f24da3080541b2d28008a0327bc0070059cdc003c08000c701209c806c08010f346b504813408005a70c99948172080088300e958804a081b6e900103c8156081227b00027881cc0503a0013e01cbe4005a341370006e08067cd002eb48042040cd0001008bae93000030802c080038f08004c100aa6900066b3774002801d094002608017ff000a10803c0d8ef8014aca6c340006082825b00063880840800a6f38b99080220849b7d0000e480360364e0001e23c784009c09dca4006c08151270000fc80d802cf040218084bc6b00004482bc0802ff9013014808c0809f8900034c80ae08000c1015808801eca6f0400460800593003780801412f9b800ca,
  0xc5c1e40248aca2dc00be08000f104f7288066080074f28d994804e0800de7186300800208000891585c4800408004a300867c8026080017b789cc8801c0800061cb0d9080203442900052080166f005e44802c0801aab001174804014f82c005c080148d001e9480300bff8f3000004802a03686800460803cf700a0d4833808015110011cc855cd418f4008c08000fb012e44803c0812c49000c948084800fec00160804d0f00ddd0801e08016751ed0a4801a061120003404cc6800120891840030080103d000e7c8024085b0c008001ae6c0010081dcc5000144802a0801cb7002f58800267884400300e540c002202d630000e0804dc90010dc804608009a30d9c988032175f1c0064026544015e032180025e0804adb00dea482040805e2700a0dc801c13bb94001a0800e0972c610816e08304930008fc817e0801127001f98802408004d5010530801e082206900006c800c,
  0x81ca530014ec80a20801aa70012d0837e17093c001619543800182ec5d80018820db8001ed0c7f400d8c586440194025d4400280807a57000264800c08000a70a80fc803c0809b1d0028148008080f67f00352c80b8080240b00d10480300808c5d00e394800e0801e4d02bcd8804e044d1400460801fbb000e70802a89b614001e080099b006960804a081d8e7000f94800c0800e17004d6c805208024a10d9bf08062080023906a8ec802a0adf7800600809e51000ab8834c080013318486081880b3ed001b40800be1001338805a08148fd00263481d60800493035ae8821408011690013e0807a0803bb9000644801c0800fb3000e94802a671be000086c57b0000608016af00535480041a02bc000c080f44b000204802608b165b00003880121b6cdc00220473d0000e0808c9f00025c80ac03d374004a0803037004898803a6b498401e0080243d0065ac819a6131800106,
  0x67b304007808000e9037f04800a0802c81001c0880500801433390a2885040820cc5000d608166c4226400d4035744013815f4540130083442300027c802408030e5000b4c803809d2e8300001480120808771003080803c1aa0e80028081604b0013688002038284000c060f5c001e2795600160080100f097f20801208002dd080040f0077ad00080f643c004608005a70bf22080ae052f14001211d8a0003c0e8998004408002650114e0814208001f30e00ac81ec0803b8105d20481023e9a00013808003b302cc1081f20800ec305735480c6a988a0004ebe245c001a080438d03829080300340100006081573d00013c802a0804df900235080120800be1210cec801008016b50054e4804a0225c800960f2d2c0082080014b04a928801458d7a000a2080156500544c80120cef48002e102f3c0072080ede300076880b0080052f05ce48806c08635210000808276,
  0x8001a5011440800c0806f1f002078812408024af0d0e60815208005154e623c833608003130561b082d4a3963800840806dcf0032a0800c080166900c0488066082cbdf0002048038080027704b5b48028081f14100111c80360800455150150806008053870002d0802c080356f003de880b208016a9000cfc80085085ac00300803bad006f4c80181b2a3400be080055d15a0c880300800f43057a08803c077a600032080952d0109b4804842c16c00c40820a1100126c80320811fdd0001c081540802fdd019a88817c04b0e0001601b60c0014c33764003c03c35c001e080261501aab881ce768304031607b4500134080385300200880362bcdb4001e090e643000040809a0802d4d01e78c800c01eb0400480800595003144809603643800420800a630558e48002085f155000050807c4eeb6800ba08000b3150d74802a0800e7103a7d0801a08000710d9c6c803c0800223006ca4801017ae7c002c,
  0x8000b502382c806e080193108d328800c080103f33824082d41dd978004a08083b1006c2c8096023b780006080795700029c801c080184d01f32c801a0bd460002875a65000360800745042e348032213d4000422a50d4003c05d80c0028055eb400780801a3501ad0c801e01fe18003808108cd000bd880f00824b1d00050880e2458ae400c208b34c1000070800409b6f7100001880420800f4700c48c802c389534003c5fb90400d208001fd07a450856808023330dede080de80acfc003608006a100cac88020080d55f0020f880b2c6dd9400140821535000b3c801608061b5004ec080c80897b00078029540003a080205f02a83480660800b3f066300801e080013d152cdc803046f1dc0092080ea43000ac0800a01a6f400bc320e94004c084575b000174800204d2d800300858f0f000238802e0a7ec7500000c80080703f4003001deac0096,
  0x791830007e1710c4001c3bfd84002a0ad1d800020805c75001a8c8034080bb6d00807c803c0432fc00502a0734002e080904f00787880129233dc0038082637b00022c80066f9a78004608005fb004e0c803205025800900800ed50b7148804c02f760003004878001d608004bd248d34813237925001ae080030102d0e4801a0344e000a00800eed03eee080aa0f894400340800b15017694800c081675d0002f4800e0d1f9000840204b8001c080fd9900039080180853dfb00024080ce1ef05c01240804c0700c24c829c8b70ec00360806971000908800a86fd240098d62fec00462b5be8004a0801fff0042ac80520804997000690801e08004ff0120fc800e04578800be3debdc0012110e0800300802e0d002e6880080a6c1802280804ea1001e28802a034b8c00b231c2c00008080019115c3b080be,
  0x1f5d64015a0800b23018bb8820428ea800162080028108002f5012ef50048ace84c03c03de12c004408a86c00182d778c00e45c4c3400160800a9f1a6100800217f89c004e0949600012080002b08000a7658b65006c10000c101333c808e0d5d680002080095915e65c804208012c102b6c0800c091d44300002880280808aa300115880863786d4000a1468680012080003d0800047c33f25000608553cd000048800e08000fb080026902e845001c080a76f00030c80ae720618036c080102101c980802a32442c006205b4c8003c058bb0003003ea10007e08001f302d2cc80f403d32c001a0802c8702b018806c08b059d000020802e5b8dd40032053620000a0609cc0060083c1390000cc809c0c24fc0050101c24002a81da60013c0803c4f006be8820408000e50521a080261ce22c01480760d401ac080c8ef0017a48316190b000038,
  0x8019b5177738804e080055701e6e480e408400ff0004ec812608030cb00814883b608000df058abc80a80873e0500002c80f0080043f44558c805a08013c30018688024080110b1175f080700800cf701c4d080b69dea34002802499c0014080143303dbf48006080025f52ac00801e080308502ac7c803c0801543000d6c800402a5ac00380802e1f0007b4802216e5d000140842ded000358808811d82800146007f000ac08250eb000e88806c08002a502bb00804a1e3e5c00c408047dd0091a482a208050c90048e0805a0efdac002808000f10b96c4816802622c02d8085ca190001548186080062f0090b08018080091d0354a08042081a98f000244806408003970047f48018080037102d96c80440808717006a4c805808032cb03339c803c186e4c00188bf65c003244ed6000101fd1000002080061100465480060800a6300caf08016080c7310001a480b60c641800a60494f40036188d600032,
  0x1edbfc004e1909b001f45fb0b8011a08008210179ec804606ce88000c01dc70002c8b9ec8002408009590048b080060801c81008ee48040028854008c08054a900403c81ae06ea30008c09fcfb7000008800408004ff0141308014080821f000c8880520c2ed40026126008001e03dabc001e0800f4f0016c0801e080857b00338c802e7b3588004e2070840110080c1e100084482e2ce9e48003a08002c5cdc56c80300808dd900f984801844883c000608000a36510d8c03295542c010e080267b0245f880f6080e695005f9c81cc10056c00180802b4b00a13480320833565000200807c26c298001a05479400780801b230166e48010080f209000aec8108080040f0249fc8006080281f0024a8803602f5a4003801aa74003c1408f4003a0415200026080321702f74c80120806bef0017f080c007d2d0005e0806c9b013a94810e,
  0x8024d902575880260535f400e4080069d04b514800a08091c90018608002026af400700800b472c133c801205b0f8002a080064d008b5c80240856f650000b480c601fbf0000c080008308001b70612d90054080021d08002dd0127b1000e0811525001e7480b8080794b0037748122124ea00484082d09d0004f8800608006cd00cd2c8024080010d0774fc8002150bc000348fef6801dc080184304b46080120801ab90b3774800a08003d7004848806635a69c000e33eb0001a208026c9000d44812e0296e00004080f071000138808c61cb4000dc08002a10de1f88002080008908000f1207e85000a0800b2d2f28308048080004308004250f31e1001e08001cd00db8480922e62800016080130700120c800e080166f00884880061e35d4002208082b1001f0880780860efb0000d8824224628400421d5eb004bc08521e10001188022a03c2c000e766828001608019790184d480667186e0004e0800bcf1356b4800c,
  0x80ca69001224803e0507a0001e09a39db00001c802e08000c717ad688086080121f16724c82f40801f0d00436c8076080112d0010f884520801ac900115c804608001cd3bf2f88024080093510bb70801e8d2034000208016bd004f70803a08011f50050dc8036080b903008af080320812f910002b4801c0800053087edc8074031c9400420813129000c98806a6feab400189a7a9c0018080008b06a494800608bce19000018801a08042cb0054c4802208042890009f08030020b5000480823a590002a08006b352cc0044080431f00bc8c804630ec4000cc0842fe3000468800808020b900e948801c0800a935c4de08014080064ddb3e788048080f2a7000118821a41c24400b008000d302c6d4805e0800529002c58805c080016f009a608468019db001867ca11c00100800955013c44804e080100f007b188026080376103d6e480120801a110111f880361b352c000a08016d30a96f88002089187300002c803a080ad650011a0800c,
  0xc9b4500448080011b011760805aced024001208012713a1e38803608003b3031cbc802604c270001c043a28002c9f7700000a08003df0056ac80484838dc010e08057d3004bc080540800aa900a00880b608013691423dc801804a29c0022081641b00121880326dbf440054980c44003a08005c90a3ea8800e0801a8901186c800408007455699ac80320800bfb012e50800c0804253000398801608250870002dc806608016970053a080680802795009e3080ac080dcbd006b58803c40b0000152041e1c013608000e301665081b024e73006720cb73c004830d23c000870b19c001801e21400360802e7902f8d080060803cf1019b64800a08001b10e85f0802c261478000a03ad640054077e8c0006046d10003244bf6c00063829c0000a081a459000d14805608007458a8900807626937c005c480904008402ab2c00dc,
  0x80079d0032b8801e0a76c400660800101080015d14c491000c08006d9538fc880380801d090224d880360837bcd000164807024bd840044025564002e08003050800737007c09008408005fb03a4d0803681ac440008081338100270480060f07e8002208002d7025fa480200800137146f1480b203cea002be027da400620ceb6000520d2774006801fc6400184358bc002e08006a3018960815ea8d54c02b2ba8c000022086b8e700002480300801c2713796480840802b6f01899c801202d87000c211d9a4002852d5d4000e241840000602190400c617b1f800a008131530003188042087c540066573ac800264d624c013208238eb0002388024080006b02b2a08082068ed40032523a7800cc08114eb0006a0801c020a1801881b4ca8001c080008308004e101f621006008002511148a0801e178b3c00e63adc780114,
  0x80be5b00071c8012080b26d0005988034080033708004a900d891003c42f5b800b4674a3001ac0806629024e188070022128003c08000b5a34b2080a4081f49f000278801c08614dd0000608008080315d0084d0801e0804f6d0018748036824fc800400859c800ae1fb654003252ea2800c608021fb003a84821408009239630b4825808003c70bf67c8074080016708003f501091d001e2718e0004008007090034e080200802e930193a081b408000671f18c8800c149be00008080de3b0014508034080486b0003a8802408000b302dc60806808e428f00001080240801529002098800a06123c00aa0800a9f01a8a0820e0587f4004a96155000042dd668008c026e90002e0802ccf0b0214808633684800161c563c0008090555100001c80f004783c006c08000ef080051101e3ad020a08bee00048180001d08a8f0829a1a03ec00160380d000ba080064d04d85c80b055bde40022,
  0x71b7c0042080f18d000550801c03145800601a44c800240f78f000020811a9100032c80e4080006108001b13330ed000c0801ce1000afc801c0806ee90141cc801208057a101a61080060832c4b0005ac8072366ae0011408097a5002ce882b8172cf8035604346c0030a0adc4010002328c005c057cc4008e02da9800e4060ae000981011d000b4022ca8004e03fd54000c8a2ffc001c04caf4000e0a18400006216d94001e0320c80094080013903ff30807ed4118c00d20800593002cd080b00800ed1001c7081f8080134511ae6080a6080086907e48c802a080050b015840821808000bf08001af0567b1014a0992a4029408024dd05e63480840a0ea4b00001480343e1aa400420810a75003ea0800208015c5041bf4800402dccc00120690300008080003b1b30a08022080c27d00087c80069f24f0003006a710007a,
  0x80136d00b9e0800c0808a230002f88004080097100a680801408004cf003d58801e080b141001864801e08000c126ffe0803c8105a8005a0808e01000f7c80c4084d1400bc0813435000574804c429f84001897caf4001a08007130550e8825c08078d300b10082220bccc400da09b308004860fbd800be0801f0d0035f4800e0800e6b13886081380800463035750803629b06400d69b4e2802000800a8ba658d880166f4d1c0006082fe4b0004e080841e0528000803da3800487c5088004e0800e71004864802e0803f4100768080ba080219700d05c80180800f67006f84801e3e4960008620837c01bc24ec5402be40e62000dc080983b0015a8800e08348dd0002848036748b2000a61a9034003808004d50385ac816e0805297008278801e080ae4d00b0a4804608000290800053189c01003e01fe2c0066083cc13000148802e08028f7046a64801e7845600086,
  0x2df164002ec5490000680a9c3000400866bfb000150800e6494bc00341555d4006c0800409010dac80e601a2d8042a08003296cc1bc80027c687000ac080319f006198806e01b8bc004e0c3aa002d0082d66500014080220785ac000e196de0000408002ab08003a1017aa9002008100a3002888804c924780001e080597500c594802004535c0046080096b0028988042336a74002463a794003008006111079c480565f07a000b40810d270000e8809002ecd800c408d77a100003080a40386680046acfe3c001e092580004202d414034204444803ea080011b0a41e480361907b800320cefe4000c02d44c001e0806779000280804e08008ad1e46c4802a48823000400800ffd003c9080304cb690017c0943315000038801218743c003408026dd021c6c80d8080de6d00072c80180800fd3001d948056,
  0x8222df0006fc805a1cd2b0005612e4ac00520804fd9037aa0800c0809ca3001f988030082a347000438806ec7e3a400b2087599d000048836036e898018eb34d04000c0801f9107daec80060800a97001af8807e080132d00247480b40499dc00b80cb13c0020c56e9401720802a830022b082a208007ed001f9c800403cf6c002a087e5870000f08002080253d013e4c800c08004ff4cf73c800a9370e0001e028b6c00860800281046a1880220800d792915c48048080016728a19c80e016dc24002a08001c909a01080640802e2d09fd0880da081738300108480ac06cda40260060e5c004c0831ead00014480aa0d727000220805e750133a48038080062f4fff6c801c0804f0700045c80080800d4f77eb4c803a031d40014608002b301a984817a080430f02f0c080f60c35740010124c8c009608028c1001de8802c088c7f10000b080fa0800d21015c9c8048080265301971c8068,
  0x3021fc018203c81801ea081e4e500017481f40839d0700007480606b2bbc004c081101d003354807808000a326ad2c801808074410009b4802608008e17d6eb88042080e3e100504482f40dadbc00cc08009fd002464805a097b09f000020801008009491b96c08036086ab29000024803c14c7cc00200800a3100d30480220435780042080206300074480540ef52c0012cfccd8001a806af400a6080004308002411d60e9002408048b9000b40803c0800a390143e880026a0cb40052080ff85001e60807e0803379000bf4803085737c007e23563800b008032290014788246058c84011a082fd2b00074884d4080457d008200803a080229f00870c800608008bd01218080240802e790007f880080809ab700294880ca0800427010554806e080af57007378802a085ac8b00013c8142b55f6000080813f6d000490803a0802f5700099c803e1620200024080398b03e3a8801660b01c004808014cb000d14803c,
  0x942680010150f18003c08005e7044340800208005cf005a94807e0811f87000340800c2d273800ea0801445124a7480b4064fc403a25f6648001008c444700007880500802813000cf880a22d9bbc0198080144d00b7ac80041cfadc001e080017b080033d041bb1004e047dfc002a08005c911a3c08006080035b0074f4800c080112736c4bc80240800f250e5af4801e0816f9f0004088020080077902eec88354080540d020830807e0813ef100119c807e0809f370004288022114ce40032088f429000070804c08001b7030558810a17735c00940800b8d8ea4b48018057e640012080007f080041b0444a9006c1a523000060eb2cc00080813d2d00211c8058064cbc006e0871a73000028807c4a7150001427dc28007e0800b7b043594801208041ab00f4b880e808001f702dbb8801e080130d0067d48012080089b38bba8800c1b4fe0001e080efb30021fc801408013ff005dd4801632de70005a,
  0x20a264000e88b98800121295bc005a0e263000220fc93c0042081d3f50007f88014252ce0005408003df00b8e880242797f0003a40c32c04da108b28001802e5480030056b38000808002e700e3a88034da2f800002083a199000254804605b2f000140802b27001d788012145fc4006608267e30000988006081d7550001f4808208000b318f498804408075a7001640821608073210009bc80dc080562f0051848002,
]

theorem S0 : RSFrame.seg 52065311000000 52065311997766 0x410504104114544155145115145041555515114555544145151545154454115104555555555155515145555555545555555154145555544555554505155555155544545555515515555155555555545555545555515555155555155515045555555555555555554155555155555555555155515555555541555554155555545544555155555515555145545155555555515555545555555555555155145555515545554545155515555155545155515155555555545555555555155155515555155545555545155555155150555155155555555515515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065310991808 0x0 D0 7523 = true := by decide +kernel

theorem F : RSFrame.finOK 52065311000000 52065312000000 52065311997766 0x410504104114544155145115145041555515114555544145151545154454115104555555555155515145555555545555555154145555544555554505155555155544545555515515555155555555545555545555515555155555155515045555555555555555554155555155555555555155515555555541555554155555545544555155555515555145545155555555515555545555555555555155145555515545554545155515555155545155515155555555545555555555155155515555155545555545155555155150555155155555555515515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065311 * 1000000 ≤ n → n < 52065312 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065311000000 52065310991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065311 <= b) (hhi : b < 52065312) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065311 52065312 RSData.cov b hb hlo hhi
