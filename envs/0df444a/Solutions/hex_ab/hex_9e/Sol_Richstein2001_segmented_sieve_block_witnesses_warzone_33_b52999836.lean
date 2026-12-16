-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999836
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:27.80894+00:00
-- url     : https://prove2.me/submissions/4344d000-ebdb-45e2-9ab3-021791d4eef9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999836. Every even n in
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
  0xa008c004a0804819012d0080100d43a0000207544c000a2c9a18003008000350b1198801208e66a500006c803801f3cc001ca6f0bc000813bd0c00c07b97e4003a08001073a46e8806c0803e11001d40807e080009d08002ab01de8d00aa0241f0009008002693b1110811209ca76100000c80200891b7f0000ac809a08023dd003a388020080475d00539880360f2af4000a02b84804ac6417200018080033d00c1f080d6080032b044a6c80660806fd30129a881b80898f57000028804608001a503e45480120800abd27cfa8800c080006bc27cc080a4172e08005401a39000ac0800059044d18800208162ef00029c801608007551eaab8801402e6a0005e89eaac000c191a5400540800cbb02615480180c17c4002015fe14009008016db10f084803601ce88000a31290c000e167408002e09096c000c080035502e3ec806e8f14481618,
  0x8006552c440c80520802ab909427880960803e87001914801808005033a331480441e93a400480808e910013e480460800b570c7b18804e074e7400380b71f400160809b93003390803008001c1009630802019e6500076020844077608049e5020308807c0816a6b0001808026119fa400520800095cb75d0806c01cea8000240799c00460853443000288803c41df90001208000a30229d4808408001a308001c1018a5d001e080db85000108803008001b708002f9009679003e08004c100433480703c9c3c002c15b614006086152c00581a169c003e22c2b80004536640003824e1700010080003b08003fd0548d100305f6d30000608005b300b97c8032081eb5f0001a08004256de80018cfa9c800a208002d70200f480141aebac002e0802275007620801808006491ebc10807806c24000600294000494080067f00314880ca01cc2c00420801d990083408096,
  0x80185c000a2ed4300024080c92f004638802c085152d00013080b201e924000808002dd01613c802a080d991003868809408054df0109208402080017f08001990802a5006c080134f2651f4803008002930f918c800e081bd800180800047080006175d6a900820464f4001a04e2e0000a08000f1053484806e08a170003a08004c7013a04808cc63e54040c0880c81000054809208008292930c8802e0809bc500918c8002167938003c0827d2d0000b08010080183b001f50800608000b508000df01cc75006ca05fcc003c0b0c640026026318006cc95350001808020b902c540802438ef5800240800347d6f0d0802e08002f502f97c80780801183001d4c803208012b900a280858e1bd114005208005d511604080800800abd336640805807cfb002d8260360002208045af00698480141a221c006a081317b0004208024080013301e9488032aee6e400040b9a54001a8185780036,
  0x8001f70f4dd0800e4932740006080055d004ee8803c08005d5004b50800a080001f08004e10d9ecd00e626ef300046080015108c064800208004cd0077e0801e080417b00087480121edac00154080392900133880661af37c008a08007616cb358805408004c70045f0801e08002b3080035f01731d0014065bc40090146bc4017e0800a81045510849a5cac8c009602ef700010080063d3247b0804265133c00203bbbd4002e0800449132990800e0b8b76b000004802a085305f000080804275da8c000a0846b47000078802a080094d17d60c80320800191080046301687102aa0801a7d0367d4805008dd681000044801c100001f1f93ec801e153978002a199eb40060081b6d300029481ee3935180006080020907d4c480040829b93000684801808000a7017e1480f20af19000c61b52cc00a20800301080038b0272e1013e1c384401f6080095904f5d8803c08000171cf200c00c02fa7800261963c4000c,
  0x22e074009c4fd854003a0802bcd00e5e0800208129430001948010081a63900012c801204636800140221b000160818a430000b48230080107b0071fc801e0af708000c080011b057f5080c00809fc1002b30805a0848a8700004c858c080068501bb1c801e080d82500442880240ef8800054081756d0000a8809c0baae000780800fb3008d908032080045d30f0d48034080703300429c803e0803be3001178802e0803b8900245480082c6a44000a3c6348005a03b10c001a08005c92ab300800a080020927bae48062085d379000038801e082e61f00014c80f60800e3500800080340814f39000168807804792800c2ab397c00040802b99005d24800e0817aa300010080700800fb50055e08008080074f0037d0801c0800a7f2f07d8804a081df7700016c801c0800b7b1b144c833605766001ca0800f430ae17c8250080377f00171c80da2d654800520efafc006e0e9f78003a081a42b0009cc808a,
  0xcd1e10003c080074540ce688052080010d080015d01799500500801c3d00ed1c80ac0800af318206481160971300294082b9a9000938815408017d508598080200809199000a4080460800fe9002fc4809e080123700c3c8803a2f3a0c005c0d47c4002a047d68003a098c4c0138080b49d00093c8032080478300193080647db698006e174eb4002a089cef90000e8806c051aa0002e08005ab016dc4800e08003d10935c88066080aa17001244802e0aadc0004408009f5da20b880240c4570004c080ddcf00016882f620b51c000a0e79d8001808004691fb5b8802088395800180801fa5049be880060881fa700013c8004046f2c007a080008308001c92ad0f100340805fd5020a1881100804031001e5881ea08111d300017480ec0d8f7c0036080616f0174508004080017f080020b00d219002a08091d9001af4826a147d2000b00810ed9000700809c19151801062ed244001e15b280001a,
  0x1a46fc00060822b9d000168807222b9fc00328b16f000f4094471f00001884080806443019398803e42556c001c029004003e0841197000338816609fccc002a02a7080008080016f33b5a8824408002cf007170810875ff600014af2448000407cef0006002ea100014093bc8007e084386b000064802a71f5b800963d56a40012063f88005408036e300340080100880e0001208002f508006a30070ed001831eaa4007a8df208001c080614b0004e0803c0e41c800440a92e000300800617093b008006081ec7f00162485140800d2b0f723c805408000a70585e480021fbda0001808f3500004204a0800240802e390109e08012080290300660c83f001da24000e080eb3f000380800a0803901001b9c802c02360c000c07e784001c0809413003dec805a0821085000b10807408f09af000058803608335b70001fc8096,
  0x8007c300381c8062080028773ef2082a4081008d000318839ebf5bf4002e08070a50092408012080179f0a1bec80060800f530019b0804e080cd15002afc8098080030500998c807e476968002213fe9c0086a271f800220800cf7058a4c80240247a4003c083a00d000084805c08136e5002404801c11ae6400208701f40018080637100df9c801e0800ed10364288024080025157a49080660cc72400120800167098da0800a1d1924004e14b5f00050080010d07fab084240cf0d8006808008690366b88372080d1d50003a4807e08012cd1776688016092f3d300002480380294c400100882885000024803c0803fd30076ec80321b3bc000640800bdd0044b8801a4e57dc00400939bcd00000c80060b8a8800142b2f500028080008b01f2c0807a0800a6f0214dc807006a0d4006c086d0b70000e4804208700a50001b0803cb60d48003c080017b0404a0802c0d82f80052,
  0xdacb50007eaad69c000c0e09f4003801af4400060828400022c17f7c000647619000063a3f2c000e0800dbd004d98802e30717c003008003a1007ac480140900d4b00002c8010022644003808063d90003d4803404d5ec0096100002b106ec0803c45f828000286c85400c60800f4d01ac18804c2427600186080102b0053dc80ccb1798c000208a12c700003880280378a8004a22b56c06400801d7b000abc81140800a7b00f3548080080089f01454c80dc71682c001202e950002a0800581010b84801401bdcc00241d52ec00060804ecd019c40802e149a9c000e0800949b1fcf88006053714000a0d0638009e0805d4f012a1c802a080a1c3000208800a08004cf00380480660800a3900d1288044080322900343080d2080148d00440c802a0804a6b005468803408087a90003f080680803cc7000e808082080674500060c818c,
  0x593f38001e080032b007acc804e08005c90041f08040080858700ed9080300855015000030806609c084001e224dd8003002f3e8000208923400ae081348d0003c8801608000e30e35bc803e080411500c820804c0800133080023901540901d008268ab000098811891d89800e44b6090007a088251100002c807e080885100634081ae368b44022a091f30013c020ec8007a080276d0026d48064083c51d00003c801e08000c102436080500800355021e80800c27d708001608006650279248038083fb5f0000dc805a083e3710000c8803c08019a901f360807c72a578000e0dbeb40046080003b080035f06120100360800f0b0011ac803003a674000cd9058400600800223486eac8002052cd80012852dcc0034af85340116137c6000c0080028308002e300c261006c080032b0106d887b41000017080003b1627e100140a13380054080a0ab0014b0802e2bee7c002c080144502db248046,
  0x801d4b00524c80b206f85800f01e81480048080125f2874a8801e52b6b407e80802fdd004c3c808e0802e0d00393080080801d9501cd00801808007cd040550802808174070010808014238978003008016bd01e98880529830940014081e61f00014c8030084059500035c802808027370bec44803208005bf0087c88048080f23b001b3880340803509043560811408001cf03dc9880200800d8d045cf880280800493017bf8803c0804a89000330800c03a6080008c05978002e08000e5080010d155455004232f9e8004e080040915ad7c8030080006d02f724829608067ab0013408028081c2830010b0802a38c40c002c080452b027dfc85b00f3fb40014020e9c00061c8d10003c08018550048f88012b0d3c400220806ff10027f08080080009d08000e909ae71001c14758800020801ad7054a4c8034c0f99c01b608003df3cf3c080080860a1b0000b0803c08009550018b8800a08005ad00be748002269120000c,
  0x8008db027f2880240801537019de080725aa9ac002408007f70340c48018083408b0000bc804c0cae6c004a0806647001af883e4224ab002800321f0015e080630500086c804c0f5424004e12d62000020803413042eb48016080804b0006f0806608037f3014f0480182ddbb400020812bbd002d5080040800b8905a8b88074290e00012a2a2fdc002c035074003c08005510115c4801c02a1d400440cc4e40070037794000215cf08001caf9b00004a0806475003f04802408000b303091c81e0080ef2f001c84813e080e2ff001688844e089befd00003c8008083afff0002d481b002e9dc0028082b439000834801e0800137015450802099fd10004e082ca53000604801c0c519c002a080025731f3088012081d36900141c8006632fe80024057210005c0cd22800160843b5300009c8068215bfc00a2c2a4e800180852d83000098801e,
  0x800065460d808034180be8047c029920001e0856b0f00014c80420800de700c6a0802e080094f089b8c800e0806a8d004dc88052080009508cb2c8018579204008004ee14000625f5c80046080485b0013bc8038080228500ebfc8046080076d0157808062128bc40024080003509260cc1fe028bc800900807ba100f0f880822df6e4001e080020942d548807e080071315e13c802c057c640042080033b0254c08004080015b080038f03b47900c0080038b01b3188036649764004808000e9080044902d38500300803d9d00489c803e0808699000be0804e24271c00240e2e7c00040800373b19d5c84620a8390006808a466500002080ba0802669000b5483460d8ba000ea054924002a08009710ada78800e05309c006a0c65b8006e08028bd00d72c800a08076b7000fd880728303f4002a080001f25fda08030080443f013140800e06a78c00300802ecd025184801edcfe380030,
  0x4333f0003408044db004e78807208000950570b4800e0999e802f408054eb0061a0812608018d10073c4812c080085f002c2c809c867c8c00040804c1b02fbbc801e08003472d18008024c6c4c8002a0800067080008902f6ad001208000c105b440801a09bc6c100001c800a20e698003c0801f49159d80803c01b40800540814cf50008a081e2068f240012086018b000038806408022e1004b908036080421f05444480420802e85002dc080500808d9b0005e080ac0803173000e88824c2342700006080442900e274806c0800529010dac805c08002870090bc80220802e3f00b730809808027770744a080343055f800060ad394007e080081510b390802408007e101399880ea0800e1d002d6c804a0b7e0000600800097369a4080540800d8b0014a880ca0c6ffc00ea0831fbd000270806008063c1000a50805008002ef3312b080b208010f303e76c80aa2d6638004c06948000560962fc50000148018081354d0006948012,
  0x80003b939dd4800e0529e8000c01a4d0004601ac64005402f604042608011ab17ecb080660472ec00120800053030840803e0808ecf00039480840497a4004210000ad0ae038802a089624000c5e2c0400ae1a81b0000c02262800220801a2f000a7480e408000c508912482720803c430032988036081db6f0002248016124a7000325eaf44008208000ef09f25880384044f80022095c7d300000c80808f56e400c4166ecc01880806467000e9c81f8080326f000acc824008dc7e700001480042325cc00120800713002a008002d18dfc009a036168000c08000ad0248108018200b80000e08024a100475c805e02f3b8000c080029309ec1080440800a13001ef880820cbae4000802b4e40046161c28000e1bcf1c007e0800e9b00dcf084444b9908006008003f50e08788010080037100463880120b628c00aa,
  0x80030100dee4802621edb0005e0800be1002dcc807403e3a401720803659000df8806805a7180078142cb8005208000e508001e700fbc500140d9004001024b01c003608006d90120f08012127554002a0802e9700f7688240087b36500007880440802bf9000850803c272198001808148990002d8804c0f8af0018c075e88027208016150054748190625aac000c1641b40032083ffd7000068805a080064928433c8070044b440006061e1800300803f4100055880564d3efc001cd9b66c00020e0230001e0809d970017cc802805483400600b53740170bb445c002a0802f75000eb08054048c28003c08210dd000f7081000800d8b00d110805c1755c800b409384a5000010801e08000c596bbb480c45ada04002a080033d1b73f88050080489b001b58808a0800fa100802c804c04f49400a80408cc036c6226bc00f0,
  0x84008000a084c01b00021c802c08001a501351c805a3aa55800180804a39020e88800c1ff400001e0804fff00580c80040801f9d0597e48108081764500018c802c080c8390002ec804608d81f700001881a6397054004e026aa000060803379000aac808208017950184508042080038b02e74c8038080010d051644800a08000478509f8805408012b50281a0839208000f11ac1ac829a084d80d0002d8801c08000130d0710801a08013270ea134802a08005810eed1880520a653c004e08007db017ef88036031104002408001396c8a548068600764009c0800edb004f9c80700225e400060801ab9073da0811a23940c002a050b08000208001cf01a41c804208003d7128770800a08000610cf4a480140800427190064803a08003a92362e08048058e30008a0802a1d0bcd0c81a60800679b16110804808017bf0021e0800a0801511089034815c080085d4f98cc801e08002391ab96880488b762800b025eae80016,
  0xca864001e324dd0005e5692140024d07d840018080fef500044480140800e170f97948042085bb970000508058081c8df00012080b628fb04002806df74007a229af0000a080ad81002694805608d890000430f648001204a04c00780807e7900bcac80c00800a49088df480200c1424011e1e73c8003e05cf5400580856fcb0000b4806c080049d09246c817c080067901f3f484020e813801da56a80c001608006a3011418804a1057b40064080712100c564801e082550100012080bc0809287000f9880340c80400032080f8d7000214809a01dfb8003c0800067035790802c061e9800120801163006a7c801c5f423400560973a1900001080a00800581007e308018080024b33186080a4052b080046048bf40096080571f0173a0801413b5a8017808013af002748841408001df39f2a08282080684d0052d480120de3480008,
  0x81548b0014a4801c08000e337f8b4800208001eb108668800408011a136b100800c080f08f000438800c0801fe1003870804205c3f40006080014b00cfc0802c0807c1b00ae08811e40faac017c0800e710062ec823e08534c7000318801408003fd08b3f080160801f0d047004800c08009f5128bec802a4538e8025e080014b00c9cc82789f56cc002e0beb300042282d5c002c080644f000e14800a08017b311448080a416ae2800baaded5c00520800ed5051ae0800e08006a10028548012080343701622080424d7e140022de100800240297900020350390000408126890031688092640b2c007c08008291d2ca480cc02589c01ec080004908001df07dd85014c08011ef1bbf3c8376080018d04951880e6083fff5000044806608017cb0a4060800408b90800260ae7e4008a02d2f8005402b2d0001e796964007816456c00900dce0400061ba4f80006,
  0x801bc5007ab881860813d930026c4817a15c318040e02bbe400180fcedc0198080041b0b1d8c804e02169000242bc968008a0802e2500219c801a0800409005b6080240805a4d00cbd880062a7e5c0084080c17b000544803a0800233193e3080a4080041954956880640802159029e808026a74794002e080277707f548800e3920d400100c7d04003e5ac760002a0801bd1007a7480060806781000f40801606bdb40072080052700963080c608001b101e54cc01409f7b4001208000f101001881660800b2d003fb4802c08006172f4f8c813e083b3d70002f880fa08000e50835a480020bccc0001622e5f4002c08010a347f06c80902fd6bc01c801dd640048080044f6b6f84800c0aa704006a684e100018aa53e000260985c5d000014810e08004a92fa8c88070500f5800801c6358009615cfd40004080766901068c801eacd7780032,
  0x86c8cf00018c808a080035b9e44b0806003f2d000500800d692be9b08052080003d03b75480f83fce14019c0805d050030fc80c2080003d1958e081f008000670b5680815c08007d30a2228803e5b8c040030081136500049480040373bc008a08133cd000690817c08f548001e3b778400361060f000400541b000ea080268f01350c804e935940000208004250800443004ba50042080009501a55880160801885003a5c80148c6c5c004e083cb51000098802208458d100015c81ce0253f802f4080007f05190080080800b6504def0814e08089b3012d5c816a0896f89000080801e23083c004e0464a8003c080612d0044f0801e02c7340168080033500fd6c800c080f5b7000224807e08a7e850000508028080029500a8c080a4d4f2a800060800fa3001f7c803608002a50800301005e01002208005b30358ec807808015412dde0c803c0825741000c24803e2b8ba800a00800dfd001158800e08122390000f4803a,
  0x46e24004402b36400240810bbb003ea480100d07dc0012bbc8c0005c01a018000a08015d7033c84805a08003e5022ec0804a4eda0c000678afa0001c3f6f48001e6a88f400061b216000a45508f800040805f11003150802a7511940006081c1d10004b0806c518148003e08006a1225344805a0768b8001801e45800047cd7300048080d405001860802a09fb3401820648f8033a0800af300b0c48450080204d016efc805c080038f08816c802a080095f002888803c0809e3b0005908010080bab5002eb0800e03086c0016083a8eb0000d8800808003050134c8803c08e2a21000040801208002f90357dc80641bc36c004e131fe8005608003595449f4802e08004e108007610040b100b486edb8004408016970156408016080309102c844802636e2a8001e0802afb0037f48042084685300003880120b3f6c011e1e0a080042,
  0x8000134ac6948032080281b00183880229b58cc000e09ff58004208085eb00195480280801fa500c1bc8072080006d04fc208090080016f072fc080201f3f00000627d15c000c081a4dd002294801251df880064315c900186080289704a8bc8378088fe25000024801410e9f400540caabf900000482bc0801459043b6c817002a454008a4c0c88001e470ef4000a39ca080002080017b3519ac802a2f7e9000121052d4001603ec400012065cac002c08ec54000a91e870010e0800e8f392b7480060803fd300fe88800e080904f00106c801e1227b0001ec9a21c002e7384f8006e08c75cb0000148016080122b0048908056080017509ec5c802a08001c902f7b08126080249b00456480124ea42004ce0800bb924571c830408013af000b948012238698001208008f90158c4802c3862640058080069d0185ac8042671f58002a,
  0x4614800100804e79026988807a080014ba5e86c80220800a3103de90801285b0540030826af4003020ddec002cc5d40c0028080015b1821cc803e080042d24422880baccf70400ca0801db3068a00820008074e1006200847203b9f4008a10bbe80020344a38002408ca800006081180d00065c80c40809f3b00774c803c1dd3b4005a0810a830003c0800e0801edd00188c800a2ad83000e403c888000c08001252dafb08026231a1c001608010690015788042557904001408044d7009a24800c08c27c00700805e750008c4803219df9000300803c5b02a290808a08033f103dfcc801c5329a4009c03321c001a08e0783000028803a094ab5d00000c831a08009e30021b0819c031368010208059ed002994820a0805921021ba080720800a61015624805608011f5013210806c036c28001c4198800026080862100cdac8036080e1250003688076,
  0x6f4fe4000405ec5c008c080771d0006d4800c304774008436b8b400a03d0f5c010a082f580004080d3c9000180801a082794700037c803474aedc00d404d324017a01c868020208484010001bc810a11251000e8a9b420003e140b6c00a8b85a34002e080033507561880c202ae8c001208a3b3500005080ca1197540012080d01f0003488068080090700239880820ac4fc100000c80060805ced00f70880aa08001e77da08c802809d29c00360a5d380026bc4074003a054588002a080022d022eb4803802091400ae0800a396ca388873208014cb000c64804c080be7900936c80680b5d540006083def1000050802808000b503a3e0801208007ed27dd1c8060497b44001e0603c0002c08134ff002ab880180544a800c6080cb090003ac800a080007f02e24880140ff370004002a690003c080083301ff988008,
  0x32ca280006080078b0025e48726080025f04f790800c9cbcc8005808000e3191568800e081ff2b0001dc800a03016800060807a9b0176c48044c5fd5c0028081ec310005348092027230000a08008836e2df4803c09d08c00060219a8006608005b302148c801e0f327000440800335004da8807ca8e610004e0b424c000802e5040066acd138006403cf900026c4d5c4000a9cf090004808011c53f07e0800c0803605001ff8803037d268000c080732101a9d0801e02f3c4002c03aa74001808069f700025c806408025bd005fc4803802167c00be080033b067a28804836b11800300800ffb000f48825e08ac76300006c860e08004b10508f080240800c41012cc88046158d6c002a8eb378001a0f0fc4006432f69400741d8c3c003a080013702211080080800f4f0023008004cd1118001e08001c901479c8050,
  0x800355169b88820e0b4fb4003001ea5c00740801b25000a04807e08001e70087c8801608769c3000084801e0b2c200026d8feb4000c291fac000ad095780024ac8a20002c1d12c8004e0d6574001e0800ceb742570801e080285b00f85c80b4815434004e0307100004795f7800120805da90279fc807205b6e000260817bcf00059c80585aa4c4008a086347900003083180800655006ea083ae083c71b00017480420800923055b0081640807bf100185880960802905026a4c8006080002508000fb063b01004008002b34006808074080252701b3c8804e08093d7007d2c8010080690b0008dc801a0800d8b01083880a201e484001c0800b7bacae2c80260463600010080033d035940808a98b83c001a08011c30017688010080026b13a6b8804e4f0c8c003851b194000683c8c000940803a2b011358808005d63800308e833800880800f3101d1488050,
  0x2e815c003e033310001c081869500019880541ffdd000062504ac00680800c890952dc800a0646800030080071f082aa0800831b3d000041e0ee8008a08007ed0057e4815e4c93e80082041e7400f20801343001970844804dc40003808202670005b0805a73861c000a082ea510001c8800808013ed12863880160f096c0018080295d0b95448036080052f1d9550802a14406c00140ae0140022080059304365080f0c85590003e04165400ae080245f04e6e8813e38a97400340891e4007401e49c003608003d702960081200840f8500004080ca61f1c4004e08015cd001050803c34f27800a20802c9f001254804a08007ed1015c0804608a9c5d00005480021562b0005e3661ec00620801cb70079d08028080044f0086a080ce0800c6d00493c802a699650003009b52cf00001083220800be9020f9481f8030d14019a,
  0x818eb7000e2c809c0842b510000bc80901bf5cc020801e57c016a21fb6000a2080f4990008748094a07f1c011a080006108001cd23d901001a5bcb7c0072080992900176880340809caf001980803203896c001e034de0006abd3abc00f205a908021403b400001408007270033e8800608008270a272480283cea24004808038990067448066107be00036622dc4024e080bfdd002938817404dcb00214080125f0011b88042392454003208097cd006aa0803615d304000c080285d00c764803c397924003a023b500012073bcc004808031f70244d4802408089270039fc80741db96c000a08008f90bc20881f42e6bb0016c08012531d2368811c650140031e080024108003010184fd007808d43c013e4e5f08005a08e82f500004c8004080fb8f00213c806c0814441000294802a080091d002bb0802a080371b00e3f480c2057de80046,
  0x8004c701797885140800257983c708006080016f3e5fbc800c83cc1c0048080465d00144c808a08616c30001f880380804229005588802a080534b01b1ac801201cae0002a03eabc004804a98c0066052ed0001008002c5013fb0800e7807c4000401cb54002c0800d3f3ac33c80300334b4002a08013d5026ce080e80aef3000602eb99001bc0822fb1000b58800808082cf012b1883dc08001a5dc2d50833e08004eb00dcdc8016086a2a10001088024080b2fd003120805c080483d03cc58800434de200008082d9af000610800620fb1c0036080ac37000f68803c841420000a026f04001a0800f6b0445188142080a0b700954c8068023b64005e080b6630020888002080213500aec480520801d7b0028e0800c0800529162018809008008dd1bc88881320800565008b5c804eb65b7800c00669a800c80800c070016d8803c080002508002654101a1000a080fe09000e7c80a8a0068c00b0,
  0x808d37002c74801208ca6b700003880340357000020201f40005808043f10352508002087670300002c800a0918d8002a086de37000174803208038ff0029c0804c080050b0720d8803c2dfa50001208042e3009804803808029e90012f480222805a8006008012cd14e3c880c608030fb00159c83ea0800b9b02c3e8800e0847e7b000034803c083823d000134804c0939fc008c103a6c005408124b50001948028074bec0098080f4550021ac803409b28c003065043c028e080095501bc488212d774fc006008005c9022d6c8058bd45e4002a1f950000262531ec002a0800f4d0f1ae0805849c2f0001805a480000608b53b7000084800e0756b8000c0800b510437c080ba06fd4c010274d898002a1ad3bc03820761d0000c080119b169608809e08001330577ac80220803e05000af8803e038d94001008000890315248018080012508add480aa,
  0x800f4f003c88806408000e9080018d1517a1009e42ec6c01425749e0000c3ea978001e0abf2400180ed8040002160eb8008a1ada5400100441e4007eba15a800a4b83720032a0a9b7c03be5ae6d00048080026b861d80800608009e300648c80182d50c4000605e9980014080022d00a550808408001a3024fe88094080766f0014a08018080047f046cb0807208001eb0097bc80366cdda000141a3ba800240807603001730810608003f104b0b4805c0801003009d24802408002e70053b4804c7b321c001a0802e0701e208801813d018000401ce600060080090705aba08054ab2e680006096185500000c8006dd9460005a08000b50ff7bc804e16b45000c808ae115000080824a080496d02f25c81b208010c1048b18816e0800b03199144801008005fb05562c802a082a5800800809d3d005ed88408080a9310002488024080e0710017e0802a,
  0xbc2d400420801c27030c7880800ab6c80034053ac00036081c3c9000bac80120803d9701305080121dc0f400362cade0005a080029500a89c804a0bacc8011e080311902ebb4810490f85c01144cb8140040023a540054205c5c005c080006b627c1c80520810631000138804808041590393a880bc0801b9d001ee0802a26b48c00943b3cac00740c12ec00fa01c2d8002c080299b0093b080e808006c51162e08150a2fe4000bc08008bf0c3a588004046a40008c0818cc5000c2880de595e040400d42c74004a400a98001e0562640006083887f0000b08018aac92000060814c230004ac8034100001dd4b8cc801816c464004e081131d00156080260c2bb4008a246dc00070080006708000a30dff210030083f163000180807e0827d4b0009e4800815fd34001e1a9ff800b22780940020086cc170000748096,
  0x8002dd23e5c4805208034d3020ac080fc080207d00bf2885ee0800cfb00dd1c80560800fa1003440800604d5640024080142f000b54804e07655000240d67780024080127921aac08066240764002810596c00620802e9d001d608016020bec0104080438d0010e4806a080024b0e8668803c08038dd007fe0802c08001eb04f0a8803a080006d13ccd4800e0870285000178803608212e9000f5c805a0800a757ef548802a27de7c0004080006530072c806e08068d101d6e0806a08023ef0093e4800c022fd400140801e2b006d34801c60b10c003204de90001e08004c70259f4802a02cc60002409063800063f79cc005a08000890531f88102080061100cd94814a08052c9000740804c08116fb000138805008002dd0bc3f880601983c8009c080329901cd9080f01c5bb001ce33dedc003c080006b051f5c817e0805e6900c5a0808610f6fc00f00800bb901d80480ac0f86c40018,
  0x2435400240800d690010a48014335d4c003c088004000c313c6c007008002e73baf54800608002a106c6608002080228700956c800602a7f000720ee6e4001208004d501038880348179e000121e77c4005008ec4c0018081f8fd0000f4802209834e1000018801a080f7910005cc804208012af0541f0803008002bd03e4d0820808003cb00eb8080920daec405c807d79c00081b6574004608004cf9c9f908014080690b015c88803408000df301b60802408013eb05d6d8800208082f900b044802808013df009ce4804e29b9680014036ec0003c0806631007508813e39608c00660800029080010f08458100540814c8d001538804c1c7dc000260d0b04003458be34011a080a5fb002958807e08002810694448048088611d0000b4803c080089f00279c80200806dc10058248034081494b00069c8060080074500369c80ae08000a301797080260c669210000048006080204d00ab88802a,
  0x7e3214004208005b301372080460800fe905928c801e08006c50049f8800e08000672febc4807008004c14cb3e480240800083080010d0cb995013a08075d10005e0801814d670003c3f4ee80028083db6b00010880b661a56c009a059e080008056858002e0800737005f7c809804dbfc00be0807eb900087086120800443004eb4800608004c7006cc080980803ea10008308006100007f1fb44c800a0800251061230800608003730800493012f25000e5adf280036061ec400244f7d040070080038f2c21948062082aaaf000a7080180800af1010940805208012c103ac2c801a0d33d8000c0803ec50011f0800c256298003cd295c000280800035080003b1831b1006027fe70001e7a1ad4000e0805cbf00042880a808002954f572880420872cbf00002c80880e9cac0026080bbcf00224880460566dc00b429efec03900808cab00bb74852e238cc800200800c5f022748801001c6080006,
  0x8003fd0110548076080e5a50007c8805c08b8c7500004080120cd75c00580800fd90a5654805a080083f0138a884b201f10c001e0800283016a388066353564004e096f73b000010801c0801e2f00e9e8802a01e0fc0008080be090045c480b4026e940016232500008c080137b01dcc880063959fc0016024f90002c032b48004e02347c002a08000f10800223010aa90006026f0c00041178340032049e5000460a743c00263a6d78006c080017501e8c081bc08003d7008a588126080363b0011fc8022afdad8000603e0c4000c08008230080ac803c0251ac005c08016e1013b1c815c080134f0c7f4c804008012af00eb2c8126080051b00d560804214dfcc00540801ff301c53c80020801e4d0018b0849e080b65900041c8016080096b05e728806e01f654004008072fd0052a4800622c1a0001209a2af3000024803008007f7a6f6bc804803c84c0014,
  0xab02c00040808ad10144e4808615f25000360587fc003a080195b0c837080143a5bd8003c23b9f0001208021f102798c802a0800d87002828804002aee8004e08027350008f4816a080033502e708831e19f79c026242c198000860c2c8003007b488001008000172ff7188036080003b10b05480241e4e240014080189d020374802e02d780008044e8800280153480001a08021c1113984803c043f3c00280801d39086634804214be000002080026b006b2c807613551000300800049351f30809c080295d006a98800808185f50001488420a029880150c519980004080595d000480801a04aa44003c05614c000a0d104000121f731c001a083ee80028080801500ab48807e07437c0006080010108006f100eb51007a08164e700023c80340e5c5c00c60800a75334d8880d80802803021df880fc0800011166980800e,
  0x5ae0c003c080040f0a1ad4802254b178001202baac005c08022a30162bc804218e698001002e2d8006c0800397008d30800811512001d806a8900302080b3f90022548436080007103a200801e09b2bc0062267d000048215a70001c08011d1235308801807a358006e0805a010198f4801c08002650722048020324cdc000a05c5e00062080472300094c800a0800e5d540ee880a80802f0909c34880180762d8002a094788d00000c802408001cf089ea4802608007510ffce0801008032c901e540802c0f9f68002a08037a3005c6c809a080153d15d4a0812c0802cdb001278814a0f5bec02c61683c80018219ec80006082975f0002748022080112d3ece088018028ba8003c0804de10036c080b40803037001b7880086b069800c608000b5080076d01edcd034c0807075008664808a712d70002c9559280004119010003808015111fa3c0807e,
  0x21744002a080025122a6d0802c9fbf9800a0080026b01cfc8805a04038c031808005c917361c80b608011ef2f17d880780a6858004652e36c00560800b11041840801008338f9000060800814ac10001208009e34ad6ac8072080843b00668880580f4d8800140801505004070801c08000e93bcbf880840552f00032080052701aad48010080006d0f3a7480920805f99000e98802402300000b21133dc0020b0e3fc005802568c003e0814a1d0023f0801e195cbc01a208007d30023d080720daa9c0044021a3400580800bb70a01ac801808999d300002480c8082d7630000c4842a080024b019380811c01be380016025c14003008095270001d480961bd170007a02a33400a88c60bc006a6c523800ae080015d215dfc800210c798002234a7e4000e0800d8b0044f8800c0800aed0048e0801e08fd7f900005c807c1f7fdc0014,
  0x80013300c684819251082802a814f78801f642efc402581c53e4002cc3031c00960800805070ad88082080134500e994802c080078d9017a48006468a60003c0aee78003c201fd0005212e904001e2e4af0001408030910075f8801e080037100440c804808040bd01296480060801871000a90805a62209c000c0af6cc001801f5d4001c0e68140006b30bb0001a080121f00511c80060800cb536281080120735bc002210a448015204559c023408061ff00142c8180d6b1fc00161963b000320801639007e7c80040afb3c004e08003710800685009d690032080687100635c800c73dbf400040464dc00840bd81c008008169fd00013480100802ea507e114801a01aba800ca08026cb000e7c800cd21fec001a0800e210586d880900ff72801660867da10000fc81521b8c0800b227d7340108,
  0x8009e3028930804c08002811d44f8803c080001d26598081b802e310009a049404000808048ef0207a4802822206c027c080260b0005f484dc01d4a4005808003a902934c80545c7b4c00144105fc001c03f9b40032b56390000c03c0e8001e08141d900025480a85be2ec0006334100003608a2149000034800a21d980000c08a9b13000048803008000df0195188020054e3800820800871049794810a080044900b45080b20350dc04c4026edc008e0552a801a6093220900002c81482c883c0014080f78700481c80a82fe4bc004891a5dc002a22d330000a081870700069c8002387478001819e6880042376fdc000a0806295009db0806008051b90002d0801e0804faf000f3c804a08009a301a800805e08007cf17949c806815e11c0028119304007808016970a18bc80022026d0000a8e2bac0060,
  0x40483c005e08015bb03565880f69c2394008c0800137044bf4800c081357d0004c48066b56a200042929e8400a2a80bd8028c5d1e00030e07e1ac01cc080037100c2948036100aa0000208002b300dc648012353758002a0814f3b00076c80640a54ec006c081898500015c802c0802e070030f48088042d5c00540800d3d0102e4801a5d0f80001603384c001808003470539348012026d00000c080a83b002658806008000e3080011902fb99008c080038f0b3a108186080080594906c805408000650a426c8258021a9c0252034b6802d00869e75000058801e05ba8c000c052e7c001c882dbc0096099c90009801f1800022080d9f100069c80140821b9b000124801e0809725004b88800a0800239080038b008e154006080020b00cdc8800c026ee0005a3f7704003c080944b00174c808a02f3a0000c074aa800060803d2d0036e48056,
  0x80258d01456881d62ce18c00c0081c4a1001b4481da08012af004478801c08000b30224a0806608016150073ec80968fa8e8003808000b50174f880280809aff003c788012080d745000b6480180227dc002a08023c90017408008080095f04e55080463fbf1c00060803cdf0030d8800e38d65c007064a19c00da1c8a8804920883fc300001c803a08246b50000f081ec080078b24b838802601b7240070087e947000054801e030210003859da60007208038d701f33c803a080397900a398800c08523e7000030808a0346d4002011c8dc003408000b345ed0c801a61a6c0001803fa90004008002810ca9b080862675e4001638b188000808005510aa798801cd52730001224639c003202d928005208001610800407040d1d001208001f749c4408050080094f0e0260802e084f8310002f4801e40129800900803daf000468801808017e9153f1880082226f80012,
  0x65c034035c387a84049621ea900050199cd0000a0270e40006042450003c091ed8003e0815bab000f5c801208004090096c88058080026904f1b8806801dea8007e3d3e74002803c81c00502eb76c00181a9fcc000c0801d9f00919480c60800161080062b01aca9003a023424008010000298f9674800a04f6b0001e619d1c003607bee800440800115037820803409679800d8ab019800500e4ff8008e0232bc0066da25c0003008000df08004b1043261012208034570066bc81a808011ab03144c80320805fc50005f88060037f78003408000171a58c08092108814022c0a212c007205742002cc03f928018408007733bf1c0801e086f40300018c803caaa36c001a0801e0b000928801e04b0f40040080006b3d79348014080322904aa948016080a105008e688044a516c0004e74174c0076,
  0x83bf7b0004f48060081c7630000dc8096072b50000408001c10099a8801808001bb08001d307d779015e0643c40228080041b6a98d480124bfe68000a08072cd002fdc80240802b9900530480120aa1480056080061f019d3c804c35c88c0036080279b0018a8801808f7edd00001881f40800b8d006be081660400ec004e080518f0073f8805602a4dc0012080b0690005d8801063c558001a02aab400643c0e34004e080055d055fb0814c0800655002e8880649e8170057295f15c0036086bdbb000040803a0807d8d00855c80481eabb40048081057f000174801a08011c50269f880760ad004001a90f6580010080013301c278805c080197908a0808096080071309c40c8012080026523be50805e080041b2fb3ec805408002a5398ae48072042c18007e093bfdf00000c8002080013d080050301bd29002a0f249400060800ceb00146880220969e4005a0800683bbc7d0809860e7e000a6,
  0x8034bb001b4480661da86800480b1388003653cb240162080041900b39881a4080055717b2d0801236bf3c001617118000020d1f3c000a06f138003c237930000e0800fef0011d480dc0232d4001e08083d700eb2080360800e4b0166bc80560800fb3006878807e10c484016608002b3006f0081c40a49ecf000008812a561e640020080269b0257fc80e20803d85011b20803208030fb058c3c823208006a103ab78811a0843f7900011480d22e6c80007e08022030381e4804e080846100022880604f48080056080718300508c80b49db034002a080028d44c84080100e8320000e05000c003c080139d0335ec80120259b8005a14288c001e08024d90014c88066051334001c06e244003e17c3c800480801e2f007d1881a28b8234000620d7980002080018d08001cd00a99d00a01f6e54015e042ce802800ed828000e,
  0x800175023cd0803c0802b4b05d138800802a03800060ce06c0058080c42d00573c8066080001d0d35008068215a50003403cbb800485440c8007a0611e4000a0bb3b003c6080f7f1000d5c8008150c1c000a0800035048d808056498eec002808041770014ac81627017c004880806c77009110803488d448000e080127d000f4c8030086a71d00011c802808341f300008480aa08111e5000178804e0801567190fdc8046080004f0f0000800e0826f53000494802e080ebab0002588020515878001c08035b700087080081fa30000460800fa30cf8f4800c08000950ab9b4801423314c00480808a5b0005a48084080a8b50066ac80120c156800524a74740212080215f016cd080040800293441b5880200802d07014f788034080062f11010080420808687000534804a89eeb802f81921c802e23c15cc00960800f25012d68800c15e4f0002404f2480002,
  0xb13dc0028c6b394006e080017b00d9d0800c080db6b0003f880340256b0003608016d303d1dc80420800097779760803608026d50cda4c805c01b01c001605805001502502f00054080008b05aaf8806608002e700894c8050be73fc00581c608c000c08a71170000cc806e4cfe0800180805383015de8801e068c1400041a0394004e080019908003fd0213190014080011901a680800408009a30067f8805408559f7000030803208111d300021480100df95c010808003f105eb9c831a02504802fe080039700507c804a26cae800700610680026382984001c5bb24c005a080280d0009608062080028700b5648046080032914ae70801402f34800dc08000490de390809672ab840084081603d001dc4808ada48580018063408001208000ef1a89d4804416c68400720800119040618806c08064a301dbf080700801183024990802a2a3b4c0006,
  0x800455693c3880240833ddf000080800c08001851f02e881260805347001dfc841430d58c048c081eac9000374801608020c30006f08086080085f0267ac80060809d2d000598807c08000c11ff920801e089b4410000248006a6b0480012080025f1075148062080204d00c670808e080d70900093c801e08016af0024788024917790001ec0255c000c080006b0d0aac80184ab13400080816da100020c800a081fe7f0011b8808c080018d08001c9025ed10028080051136f54080085f9ab0001c080007f043218806643478400020280e800c40800e3500a4a0810a3964c40076080023b086ee0806c08008e9003138802025b7e8008821b658000c08047ed0010e0801e114c0c0018080006b080012536d35d009c659c9400660921d9b000030808c0214b8004801f85801da04654c017408025930009c484320841e1b000058812008000950b87988052084363300009c805a08169d300039080060800b151b885c8014,
  0x1acac00b601cd78013e5a6acc003c080128f2f8dd48048080029523bf9480102446440018080a8a90004a48066080017f7b6f18801e93a6ec001a0801afb000e38803c08004c730c0a0802808014b70a1a9080320801e0717e42c8030d9ebd400640800f25006ffc802a7ba89000440a2ce85000008802a083bfd70003ac8078080017b079e14808408018550016f4802a027988001e0801d53002764807e5e529003460805dc7000a748342080341b008100823a8a99b400780801db7001e84800608006fd916c508066dab7f400080812d87000f7c80060b0d68003004fb38002a08006a13e37ac802e143ef8000c080016f02ef80800818533000940813480014080013909f4608010080006508001c117f401002c5b18e800040801a1700162080320453a4003077630c00280e0b14003e01a2f0010e080049d01ec1480304a63fc002a0802f81001fc0803c,
  0x805975000f808024cee238003c080099b008e40801c143808002402f340002a0801b8300648c800837060c002208000e90e6958805c08004eb3407e08012112cdc002a1d483800041141e0006e080501b005674802e93d2d801140800355032a0080020801c13013c3480d008068c5005154808002068c032a065b18002a07293400580801b65003dbc80020800c258f98008018080517900085080361a3ddc0064b1fbc4009c0808a4900aaac80c840d794027c0f265c012c8d762400220800ae7001ec080121cc6bc00c008037df01d9648006080404500ed30802a08044a5000bac801215fd38003c080524500d3e0801e1b6444000819985c002e0803e0f0005588024080001d08001cd2a05d100a4080008b09c87880760e2e6c00de08018d90161408062034784003a08013f3069258803ecd655c002a08710870000f8815408004a90083d0843e,
  0xa495d400b408000c708001f301854d00300827d2d000354803c08c5d4f0000548006080006d080009529afc100420816a2300012c8048549654007a0653680004080e053000390800c63dd280098080c9790038a8842c0802501017930853e0800c2505301c803c1166dc000c08010790dfe9c806c023a9c0012080279504d8c8800208036af0077a4800c1ed63c000a080062b6a0728800e0801a870238dc8034a81fec00620801231179b10801008000b308000ef7743f10074080b3a500188880360a2f64007c080061788224c802a08004fd008bb0801e08016f70056f48002289a30004e0a171cf000014803c08003350189348058476fdc032a08007b500b20880660ab39c0084080204d11f69484e008000590dfd7c803e7e174800760801d1b08daa4802c0a374400541292a40048062ee40036080a535000380800615da24004e08040db00081880220803dc90017c48006080007f0215288074080022302ff208090,
  0x805ced007dd880220800dcd00672c80240800dab02febc8066aff5f0003e9828dc025e08001eb0434488138205e6803040802f6f0015c080140801b65044f08801608013ff00234c800608008bd0d3c20801e220e0c0032080006508001850580c10070080002508000472150a100300800a812faa80800c0456d8001a0514f4001e080021d0544188108251dc80012038374007606d578023625b10c055e032e70002e080083300339c80860800a1f0073d880fc91dcf0004e428c6c0004b93b2c000c08013d9095f94803c080548f024a8c800e04dc00004807ed10003c0de4b80072080e1e500196c807c47d0b40054055b84002002aa9c00880800dc714c90480021141a0001c4c56a800da05da04000a0800059109c20c09c0629b800380800ae724b55880460800067080025f0337d5005a0820c95000528805402ac9000121158840030,
  0x80038f080071f0068a1001a1f9b44007e01aa70005406aa98015a092e7401680816b7d0006848338080224f00e4ec80880800f95244bfc80685a847c001008007bb00588c80180802029000a2c800c021084003e0800a63002830806cd040a800b40800ec32235d0809058f850006a03519c0012025db8002a0808225003624802c08118b5000a24807808003f51e13948022080132700d578821808017ff004e28803c63a310001c0785e80002026e9c001208001070b75f0806608efc3300004c80120801af3088820802e08000ef1011b4802c080556f000b6c800a080908b00229880200801c4f072f5881500839b290001b880580800f1705b54880c8080025900a7d8828e08026ad008ce481327ba0d80252080215902575c80340ac569900000c804a292a68001602781c00300935ac001874ec74000608675eb0002108002082946d00094c80ca08000df0a64888030080181301eca88008,
  0x8007b5089bb080060801d2100447c800c855174000808012970042ac8060325c9c006a239358004e1384ec026c02fbe4002a2c38a0005808005d184f09080183861000062080139f00247c8012080022dcb0588802a080139d004b1480760802ec1003eb88032082664004c080099b02786480068d2250002686f96c004208004d50800599006d01004e08010af107c0c810c08c6f40104139f0c044e08006c50143b880140800347041a80808e05efbc0056080009d017ae881485175d8002a08029ab04446c800e172928003a7b5d0c003855c63c00ba052d6000f6080033d13f09c80220800623016fb080721587e400322855a800a6082629300054c800e086c8000040817077000108804209a44c0006083196d0001c88050131fd8001208024d904c594801c47bbfc01f8563454002c9f15ec0016083235f000348800c,
  0x84b3fb00005880b21f5c3c026a13bb40033c0800551a1458881d008005f309c30880c47b3ba0001a34142c0046152fa0002c0801cf90010a88004997800002a62f49c0026080010f0bfba0806c08000fb042fb8804e0f680c008855d31c00120803afd00271880385b6768000608086e90001c480be0801c81001d408012080075100f7148002080068335250880cc83a1000016028dac00080801a0500ea14800c0825a630000dc801208ced19000038804c0809991000f30800e53e6c4007e0848aa900027881da08013af160ccc80ca162150015209663400de06469000f4513528006e7688e4004208000a308003350346490018080d289003338801c541980000cb8d208002408000ad02ac608054857ef800123bee5400243d6c44003886dfec002e080002b0954c080fc080007181d90884a61d06d4001208003e500dd188034,
  0x857aeb0002448022d2360000500800c07018aa081c208aff4029408025ab00397c8036082bcfd0001788010082022b000228802c024af000280802a1301cf8080480800089730410800808000e508003350549a10022080061106eea48030080477d00594c800c0e6d24001212de0000140800167080021d01ad3900300802ce1079bc880520ded8c00142512b4000a04e408000e080069d006c1c80d605a570002403337800080567b80052080109d4a8df4806c0a409401b6080047f004470803c080000b379e4880446a1d7005401f38100222021b2c00c4080247f002b4480680800ffb021c1c800408073ab00d44c80380801f9d004ff48028082452d000f0c8020083c2ff00026c801608000e508004fd00fe41002608012af00332c80823338d000300868833000090801a08068b101e434804208018e5016dc8800a0807e73000474803c0849b070000b4802008007cd003f1c8082058ff8005008002cf006bd88138,
  0x200a1800323395740082080094d7727d08048b9a2400032080042d00e3cc800a094e180054080da050001208036080007103c48c8044ae35e4039008009e305991480340800407061f7480384edacc001c01b21c00180a4eec00301b5634007a57ee18001c043bc0004808004e11143308038080010101bac08052081be9900021c8002088d0800d008008050b0838802004a27800466f801c0026118be0000408057a10002e880b403c75000a808000590be7a0801e03dd7c00620910a0001e86bc94002221e5e0009008015d70049808108084c1b9000390800c08035410256c8809e0802965000754803a0801597001ab8801e08013eb00a2e4803e06e0300006080105117a374800c082e0bb00008c800a08088d3007008803c08003fd07b0c08012080017501260c800e032800000a08060bf004b248002080636d00e90880d0080018d08001d301b7090602,
  0x1a9404004608006f70626a08030080222100b700801e06b844003024606c008c0800c0b6a64cc812010afd4012c0801c3d09b734803404a664004408013df04532c84420cec40000e0805f11000274800a0800d2b011190805c080045d0f9238800a3f5c94003803ac3c00344e76ec005c087c6fd0000ec806c080098f04b5e4813e083d9850000a08058064950002008005d500505080162dd2cc005a08825d100009080660621fc00145262a4009a035e6800245c78a003060800ffd15ad9480e0080080f0037ac803c9536b4003a087e88006e09f7ced000014808e41ba70008a08114eb000654808604331001963af8cc00fe12b668002808000490ab8e8800e080469d000494809c083db130001348004117f5400182b82dc00141645b400ee4b63d8006e0806f6100913c837e0bc7d00012080103f112e04800a,
  0x816d3900078c80380816d7b00143c80580802bfd00123c815838473c01b402cba4000e73413800100800305276228801e0706a4001801ce540062080da7b000118805808010733507a880020803a03020e7c8004080009d08000bf06504d00a80804121001f8c802a08010bb47365880240800e9b0159f08018080005343050080c61b7fa400a20ef910001e08070f9000f548038080022308003e5009615005a08076c30153b080720265540040080118d00285c828a0800713470e8880ac080031d2af300802c029ca8003a5192dc000c080058f052fa4802c0a529c002a0802635023f508066080373f00172c808408324a900020c83160800c2f4befd0814008d226b0000708090080214f01e3b080340801c73024b5880200b41533000008803a049d7c0032080019100c71080480874915000040800c080035b08006230045c900b8080568d0008b8802a02169c00900800773003e7c800e0800511c0c608806005e3780088cdfcf80176,
  0x80003b08000d353a9010054025a280002a17f14008a1890400120bdfb0000f41df2380320080274d00d3a880cc28774000280b0af000920800469004474804c083c8b900012c8018080958f001a4c80720800b7b0fc2a0800c135d08012e08013bb025e74805235857800b0dae55800900b6b7b900000880460800449073644801814532c002c08012470074b4801e0802ac5005788801c08066f500e10080260802eeb00555480220800f1703cdb080de087f0ab000084809c08064c7000a8c84c8081a05f00197480380effec003a0802c090220f88036080c0910003548012080033504864880c6080267b004644800e0dc3d00024080038f00974880ae0801d1b0046cc801c080036d00855c809e03fba800844619500022080481d005b7480bc0815871001d8c801c080032900639c803e08332330002c080acbbc2a80006080a9a30006cc813408001c903d88c825e02f3a8021c16e3800082,
  0x1bc3fc000e0801025487c10800a0815e2100089480380800d69293eb4803a080eb9d001d2880143c00700078080094307946080100800a6f49050080ae3c444c0006080018d00a128800608002e702f514801208006b913af588002081473d000d7c801c9a9014001e0823a430012f080aaa88aac001608010690543f08054080009d062ce8801403e0e0002e04d91c002609fdff500000880340887eed0000308018cb62200048c59130002001ba700076314fac0096080f06b0007f882700801ec5063378800e080063d012c04814208045310009d88020529e88002a0858fd30000a48046080085f019a58810208001670191ac803c0789b4000608008530bea70800ec3e73400122ade10005e021dd400e6100004984b67880720218440006080028d0070188028080307d006fd88014080025900ade0809c308518004e862894003c08014e300377c81600b9424008a,
  0x81b33100018480220800d690100b0801806066000420a4ae2b00000c807e080024102112080240801915003318802a08001a30744e4804818f0cc00620836f5f0000d081b008029ed0607d081b413099800442d3d60009a080037308e1c48012c11178003001b8e8003c080092b027d5080741cb478002803451800380812fe50000c88028080010180cf2880aa3e380c014a0e3cb00028080018501ef0081ac08008590118e880fa080741500365480cc1e7854006c0800107632ff4801e080094d002c88800ed2af94001c6dd22c006e08000e302b6188030080e58b0024b8800c0804b7700e0208210080cbc3006040820256469c0032080add500059880420800841004c048076290958001408000e9047e4080100800dc702a2a08012087c4ad000174801e286740003008003970f10e0805c080177b00cb188468437768017a08001910288ec800c0800ab50c6a0c800405259c003c,
  0x801b4104d03480b0083868100010c823e0800449017c408246084318f00003c802a08057070004e0800c080485b017b98801e08005d500717c8038036cf4002a08003050097a8809c2bc2b0000c080b98d0004d8800c356e60003408020631657f880300802cef0546d88008095998005808d9e890000188050113fa80070082d0cb00016880860801d09000a7c81c0080074b72560480fc0801085002004802408355990001a4802c080395b0043cc804202e090001e11fb0c00480c4e74004e026ae8001e080003b70cf4c808aab273800840809bc50009b08054080df69006cc8801e0800185080033b0114bd019804ce74031608016cf06bf70801e01aed400200803991012cbc80a019dc1c000e080078dbfc828801e08030fd009034808208198bf000288801e08015b5227514803e08089ef00d2a08012080094d0086a48010080ace700138c80541b48e401be6690c8004208073030001f4803c08e15c0234,
  0x23c40049e080012504973482e24d24400080d870c0005a08001a508002ef04f63d00121dc6c8007008000d332f988802c031090001c080f2b9002538801e0806c8f000534801a0800bc30270988060080069d52f0188018080243d002e7880063c7ab4002e16e270003008002cf1b3930800208035ef039cc480540800bb705956c8010064bcc001e1689d80014a443e0009a08003d7004104820c080992900098c83540800bf5010a5481b00800287008a64817202395800e60800f7f213304801002667c00060800737274f50803249501c005a0f2f180006081a5df0000dc80340829e9700036c80140804483028234803c0800581005b9c80580a00140030183054002a080044310b8a0801e64e45c00480800f6b01c1ac80260ca558002808000c7c5b188809010bdf8001a0817bbd000e9c80047e191400620aee18005208005ab9e453484349f536c0058,
  0x8077ad000984800201d2a8002808019ed046ea88050080c92f000128800604c34c003c0db484005a0801faf0263e080c6080026930c0048042136310001209bd8e500001c802e12735000f67a8bfc004e082057500028880b0080612d00042880042b60e0007a2e1cbc0022080156513b5b8803c080075500b250842005e4d0024801e2e0007001d100004a0831bc100019c802e4aa6f000d2080230905b82480120803307004d2880a208003012307e4802c0317bc004212d388003a0809caf0005c4800e08000f1696058804c0800bf5005100805008006d3013960801608003b301b2c4806e037e38004e5181d400280412a40048045114000c08136bd001d64803252e520007808029d500da3080300802c2f017cf0803c83b198000c080005904b08080060803cf100191c808401ef64004005519401b627af8000500800e1d0016608190,
  0x2f8944005408494d700009c8084080006102f27480029f7510001e3c517400300800101030e44814a080055d14d98081180800ceb09b730803e18698c01e05ad4ec0046083169900010881048e3d80033c0e76f80030080210d000c28803617941c000601b01000400801e0701e150806c22dc8800300803f650006788036195774001e0b7510005a08021f501f56c804e08000e508002b3017e81008a0f663c001e08fc36d0000308060080a9850092108038037f00003a0800e4b07b12c802a428e98000c03c42000240833a2b0000d8809c01b42001f80802333059370804288bdd40026080332f000ce0802e0620f400320800313008c208006050e54001009b424000e5298f80028487ed800440814f8f000e008064080e3c900046884e82af748026805d978005a0802ec1001c2c80320805c2f000e80803008587750001a0800a,
  0x800371009f0c8002081f2fb00023880302e1588010634b42c00720800359239f58800e080d27f00037c81240811abb00024c81be4d7da801cc08005d502490080020807aa10002fc807e34e80000160802d7100f6548296059de800fc508df0010ea9c24c009a10bea00020a96460004017c2e000120800049080006d193ddd0038080028308fb54806a080329f0013688042119c34000c080049d02c43c805008007c3078acc80061ffa50000c08004430159288130080083f029628808a03218401e0080b1790002ac85769f0d0800aa15b0bc002a080014b08006fd00e5f1000c08001250a1738804c080006b049b60800e0807e9b0041d4807e348398001808a9331000098800a0804f7500eafc80127130a0003208070630004dc8066080664d0004d080420800949006d248018082e74b0000d48018ae78f4000408000c508001b107c49500bc08032290008d48040741114001a0800527003f98809a,
  0x8007c9cf14f48056080002b0cb200801608000c737932c801e080094304258884a474199000fe0812ea70001948004082452f0004a4803e0808cc500041080400800d03004e3080868103a400f008233ff00011c827008019491068ec807606f88800120230f40020043f94001e2a4798004803e7080010080013d602148800c0801a510013b080121cedbc006002a0cc001a0803acd036e48802a02623400e2027000000c36832800681a333804f608223cd00023480f6020940000e08001bb29260c8010066864000208000a3060b008046080069d00e3648012a9f290004e0801a89002ebc802c0898beb00001c80660833a8d0008f0814e080009d08000fb08652d01da081b14b00054080620b43ac00044e92dc0038080059fa27f4c8048080083f02561c804e0800fbb001298801e100001d9b6fcc80720800599005d888018081e977000508802a080008908000ef2a2f25000a080017500a6e0802a,
  0x6f1e000060800ceb07f344808c07bcec0010019fec006896c284002a102908002831a71800623dd1d4000a034d70008402d7f800480800281028ab88078080003d08000c503ab190026080406702dd3480225190d80018080202701d4a880600266b8002408008e9006180803e691de4002e1d9718000c0801105005370803601af64003c18c6fc01d4057f0c001a4368b000401573500044081ea430000c8801e4bda84004e1569b000ae40af140132080077901751082940a776802f208842630000cc807e0800115080036d07819900205da5e8002a371104006c224494000a08024850313f8801421d180002208032cf0309b4804201a748006c08033cb004b608020a0a9600028080007f080080f02c791003e1341bc003a0d7fa0006c702348004a080042500fa4c807809925400ac,
  0x800281254c70800c08097f70001c880e608263cf000304800a25c488006c0801cf3025f80813846a7900020080076d005770804e080163d00109c801c64dfac005a2f0c8800440800133c19dc081b44ffbd8056a08000ad05dbc480440804f401a427aef4006408005150032ac800601fda0001429d4180010080438d0055c8803012d30800180803c5b0051d8801a961bdc0034080747b002f948012080f60b0015488032acb554003c14d1cc001e080e7fb0001108018080955f001c008048ca0f700010080611b002670800c0c5f28002408001f7732ed08074080b1d30008f88006080fe9f000104803408047b104afdc8044080215f00b3ec80342c975400260802d43014de88120080046900fae8826401a950028e0520b400a06de024032008026830013cc801c08151c3000f6c806608060e90005d0802408001cf08005e7011b99003208006850d447c800402223c004e,
  0x8206e100052c801061230c0006055f20001ad30edc004e08177000700837f850000f0807a2166d4001c08010bb0284c4804a0998300010b5653000440a9bc3100000880280bb308000c080015d01cb60808c0800a850039f8806c21965001f0080033d0064b081ca34357c0028080009703ee148012081b133000348801e080d77b0016bc801804836c0036089310008401f3380008080219501626880881bf8e800320447d40046080003d080019103e4d900d8080ce7b001f68806e08ba9c01480800bdd1496c480380222ac005a08142b10007e880b808003f100bfe8803e0800377059efc826a78d0b8004648cce400062e9440001a08000ad03bdbc806c95ff5400ae080be07000308804808063eb0009f88040051168002a09e0340002091d29f000010803c0874291000088805202f2d40006454818001e08029210409d4801e,
  0xe14a4006608002b304594881ce083576d0004d4811408027c50067bc80420801319003d208012080160f001b84801e08167ad0018c080308f84a001b6080585b0006e4821608005ad037f9880080800df3505258805808edb8001808e0071000018803e080085300c22c802408346f300017c8018c8fbc4004e01be780048080149f006bc880420801c3306ded4826a08789730000e08054080110503ce1882dc10000175c7400805a0b6894001e080018d081c50801e41c2e400580a4ff4004e081b005001158805a0804a7d00182480089b89ac00640803d43013aac800c08035a1005ab4800848beb400d6080094900211880787025280114080062b9781b081261721ac01be3ebaf8008e0872ccb0001a4804a0801229012f28804e041cfc008208843670000d8807a08000e50672ec80b80802fed000ccc803c0800dc7044c94836201adf8002e0801e2f0646a4803e198580003c080028302bec8801e,
  0x43d74034208013c3056ab0811e0800eb705f0948012981450013414c968000a115a9400020800cf7084890802e083c9670000e4800c0809ba1001734802c0d5f940042066440002808012710028508014c6d3880022303ccc0024082f04b00012c804ea50f6000140a4cabd00000883ac08002e77c752080b4385638002a06d86c000e080028d1ae19880301000599046678803c0800053080017b02f471007008020470028b0831a08024f500372482160804549000df0801c08022b709bb68801258899c002a21ed00000e0813b490000f4801e0bd45800420800eb154572c801817293c00040800c95027c3c81320800fbb0042d8804e026c94003201a278010c080044501a1308116081a07d00086c80060800dc7002de8809408000651dd570803c53980800504ab6d80028031548000208044a1023284801e0273c8003ab92a7c004e0290b80012,
  0x82513f0001c880420801529059cc480d243a10001bc1678c8004408005db09d30080580801915001b9080741f5b9800541e1340007008024d90b14e080e0080e327004160804608173a70000e4802c08003730330d480161c6dd0002608073ab00a7ec8072086fea70001a0802a0800ae511f0848006080011508001610af28100a80803c530277d0807c08003370049c88188080f20f000b488114080251901b800844a06c8ec0016099fc000140802e970023c88040080095508c2c880b00800ce3027e98804008027550305b8803cb7c6c0000e08001a3019fc4806a080032b028bf0809c0840e8f000348800c03ea00000c08012970261788008080119b002c18800a0800b1b001a94801a080079f01b8b0808e0800061080008ba17445008a080148d02f52080e008081a70084a080649e2f38000608427f10000cc802a080501d003228800e0800a1f168b84805460241400280694bc019208000a303cb4080e0081ccd500188080d808040a30144b080ae,
  0x917724004e080134313f05080d2086140500005480360f1ec00002080ac9d0039a4801c0800425003c0c8002080010d080014b00da81001e0802c2f006074807c080417b01f41c80b0059594003a1f8978006208060650004c480220b4090012808005f308005fb004e21003408c9a8d00001880ec068660009a3dc20c00b6123440040210001cd00a92480ea0801e8900ffb8806c09157000b20800329015edc80500800119688bac8066b56840000a0805e2d0053c48012030a9800180804121001368802c85b7000046239d84005a080040f00cb40800608149d5000c0c80541f98b4003c0805c47006ec4814c081cd9b000884819e9e33c000060808a850036c480280800eb91958ac801208033c10183c0802402f2f8001e08010b1024c548026088010000a1724ac00427d91a8000c0800db77740c0803609954c00300801993001c44806e0873080178083cb330005e88180,
  0x410000016376b9c006c02952c002a08001cf0387a88050157ca80012080003d14f21c805408abfc00d646ee1000b0468410003601bcdc002a080013d035ed0806c080050b13055880dc0c61e00146080023300c61c84f23209b00064062a4800180803335002bc88018080f0d3000318801808069290021a880020800ad90ab85c8054080041900787c800a020c58004a080025916d98c800a407b5000380800713003640808832f970002c081b4cd000e1880725ce85c00282edf1c002a0800ce3150b7080386b3960001603df1400300814c390005dc80cc080011570a91c8096080443f009870809c08005ab00511880e0802bf803120819bdd0003ac8084080e66300018482ce0809fb3003570808009fe45700001080100814f81000cf0806c178d280050080040f4e5b58802a086d96900005c80ee0801d2108abe8803008199f30007f8801408000d308002a1045881000a,
  0x1e969c0008080d71500010c80100265bc0036080159700649880324602d402d61c5ad80202218e2c0258080254f04a88c809808006c5005e1c8058081d86900197480200826c2900028c802e0602e800b605c014003a1b1f98004a0522bc00467a737800360805281019aac809608000c108000c503a921000644d33c0044c9bb24001eb7619000a80c9e000084076648002a07f114004608037f3000a38803c400aa000120e1e7c00320470d800480b290b100000880e40800f950037c0801c0865c77000168802629c06c00245f07c4004e09879801b4709a10006608044d70047f480ae08000e3080048b042a3901340801cb5005ce082bc5a3be800c6080038f0250bc802a089b6801d402d96000120807c73000594800c29bbfc00fe08db9950000388054080134f01d180800c02be58003a08003370589d4807a,
  0x801505252410806c08025310023d8808808007f7057c788002303c5c0016247e18002a13836c00aa080a033000d9082ac3a0a08002a0801a9300125c80a012ef9400320802f51000a00802208004810033b48026080952d00149080d208007cf00c8ec8006080096b051740802a0814009001f04805203b2c8008c08000490800083097011004e471cc4000408607c03d805e6d4006e08001cd0d3780801608006550029f4802a872400000c08c81d900001880f80b4ef800781f0af80028082c5a3000138809e08bf25d000014804608009fd5f4e70824893ede0000656011c00282c2af4003208003b90082a08058047490004808000250866a0809e0805d3d00374c823a08107690001108016081b42b0018248048080d37b0042b48048080060d0746c4801a02db90006408001eb0516a8800208720af0000bc80be08007ed002dd88012080086910e654800c0803b390010448006080179b000c608006,
  0x807a050159e8801048db48008c0880add0000708046041e4400ce0800427009ad881ba0825b13000144801a68800000163f74c400180818f6d000774810e0807c190037f880420801139000dd4800808021a1000e5480ba08177b3001a8081ae6ee8fc002c2ce36c002a11ad280018220738008a08001b703889480c0081c8c10016fc821008007e108bc34801c025ddc002a08327e3000048806c0801d7d033db080d40801b8310683882fe15f42c001808019ab02b07480240800191015e1c800608007cf152e38806807595800100800b47024618800e08000e5cc1774807e0801ebb082d00807e0800989005e9c80485cd854003a08000bf10ef00808c0800649106738804808003fb00b668806a08001df0422dc8054080042d096eac801e08006170026a0808a2b43dc005408008ef08f2a4803c0c414c002c080183700280481c608061550027188198080b8cd000348801209e19f100000c805c077aec0036,
  0x80303b00e54480f6080037700a14084d6081177100038c80242d817c00240b05f4001e03a4a8008a47a094001804207400120800239080024b0074e1001c08015111423f8804290624c0012300000367848080d20804d05001a1c801a08024d9001438802a080ca4b0038cc80fc0cbc1c1000004813e080492b0003208046dc67ac002c0800337080036d007605000a08009e301927880120800841503eec80420800bb7103d4080847be8c8001208065710262bc803226d550004c583668003202d88c0004080062f030aec80420802965071a78806e07a414000405918400d483abe4002a0804e37019918840808029e902c098804c083f1310001e0824207072c01903ed44400c00800b7b4cae14800e080021d01172080a8080146b003790800a080535d000b94803205fdc800480802cb300ecc88046088bb9700006c80368a5e50007208083b900093c800849b934007c08003c708005650095dd000e,
  0xa0f0f000220810213000114807808035ef001674804208004cfa462088002080074f009a34802a08015411e2d208028c2c9d0006202959c003a08005d5020508801204ba4400b0080067908bb4c80280800acf385fbc810e08005c92bc8d88086158a2c00ac199a4c00840466ec0120080035f56861480c208422590003c8809408f1df3000030806e080483100031c802a270ee0004e4c870c00060804a45000338804c21b8200068080061f002590803607517c064008021e9000a7480849ddb440030432144001208019930650b880080840e130000388010080539f001008801a080142f005294800c085d97300004c800690653000180539e000480820cb70001f0802e4e447c00440800f53062cec80340801a87003ffc80f281cbe00106080103d006d44809007f8e4001e08078bf014bf8804a08142e100070c80061f13a80066081bd1b00049c800a08006b90859088126,
  0x8001d30762a08016020c640062045790000ab89854002a03bb38002a17ca6c037e3167e8000e56a134000a0800655017d78803e09f1040162aae3d8010604e0fc007206be3800720893db1000024814c15c034001e0808819000320817a08016a900261480f6080276b000b80802808000e904da90804a08049ab035734801e0801391183520800401d3b8008a0800b9b00a1f480d20817aef0014a0810408328e7000848803a08008c334194c80b402ef5c000208006c55dff98802abb607c01ce02120800461ad9e400e6248710024c0862f27000058805219518c003088cc5c0006080a001000c18800e0805d17002ad480703dcf8c0042dbe7780012080dcf9000c9c806e3762b800b4080152519fd6081f608055850021fc804e0801543001488801456e6100070071250008c0818e030000c8821c08013431351008348,
  0x808351001704825808027b900080480260b5d6000701aae40001a0b710c002e0800d2b2dcbd0802c080032b8da288800c08025ab0015408018061250009c080b71d000e38803664b0ac001008015b5000b7c8026082a80000408006d3192e5880260f0604010e080690b00181080120844ab900041c8034080022d1f098c8096080021d029928805a0800e7d001fa4805c08467410000a481f0080e189001674802089af1c005412fe3c004e08041bf000ce885700a28fa9000008802e17082c000e087d8990000d0801e125b940004028434007a08000b52130b8808208000e9022d94801e08009716d7838804801f098003c0800c5f004410801228161c005a035598001408194e9000730801608093dd002c7c80500c7677f000004802a1753f0017808003a1073aa0800c03613800120805f3b004a4c80661103e800301e895800020807e9100326c805208f27710000308038,
  0x1da6d8001408084e30002f080240800281006158809a0802065025584801202ba10006c267d9800660857791000114803e04477000c4080557900070880780800bcf007f08803e18a79c00782fd6c40016059ca0001465c528001c2c928000620837340048080a759007144806a080d27f002568810a080006d95f53480641a81c40024a7cb14013808306cb000054815c0814ab300021c809e5885f002500800443003ed0815c082777b00031880c20811da100137c804208008151c6af0801e0802f0b007e8c802a035de000281f923000fe05bfdc00420801d090246d0806c081886b00086880221a955c001e1547880020080410b01b0b880220807d4500027c80b008017a50a349c811808098dd0004a4812c08010870e4fcc80c60813b790027c080020804a7d041c14800608000592361d0800422dec80330145de800260817e45001c04804217b43800ee,
  0x8041ab027168806e03a5040300080042d1e80b4800619b3e000960a314400043e03340042544ff8000208002ef01e85c808a080acab0030d0801e08033070029e4802e08019b50731e8801a09a00c900001480d00805815025b6c800c08011630062ac80440808fb700039480cc08002b3080035b0111750010080047f033c5480840adfac000c08001d317afb480c6080040902472080024ceca400a60801181001dd080540800ffb1d1eb8802a08063c500996c80fe1f2c3800060800a939e9d1c806aa1f928001e0805171000654804886aa14000201e248005808004ff01d95880e604bf4c00160800095080009d01830100300308a000420800a8130971480540c9e04001a321ec000040801d3900e508803e01f37c0012038ae800a003e868001a0805da9001394800a7a5d100054148ab800145efdc001ae07ecb40452081c2010005c0811a081e835001324809a,
  0x89516b00002480080be3a25000004800c080ce7d00013c804208000e3025af88084080059901eee0800c06acb8001208026350155fc808a0802719058d908046080095f0035ac800c1ae6d4003c080018500b9ac806e0b8738004202cd64003c08013f30cb5e4800608003f510db308006020594000a554d30005c5473e8001c0801a3506b1c080de945c9c017a086b51f0000f08014080116f00a028806609ab7c002a0800ce30241b8809c042b30002a085f93f0001b480243534a400420812721001af0829a05eb6400f00800d1f7e9dac81da0807dbf00b63880a008003f1080055100b179001202fb2c001208000efcda46080660802f1100156c804855dd9c007e04c6f800260634c400c4639c9c00420802287038a908102082301b0000cc817607348000c69cc214004e081c9f90004e8801e39c974001608032c906ba308020bb285000340801c2702011883c0,
  0xae42ec002e080023b01555880ae087e7f300006c806208004431a6968818a06da7c03bc0801d390217dc80be0c1b6002ba0e61340004080129701e93c800c8c0a6c004e0808acd0001b0806e023fbc007e251338003488f770002c2097b800040800407023c7080060800e9501643480321e5c60000a026d0c0008081a2eb0002ec80240828759000e2c804c88d85c011c184d5c0046039ca8001a08248c003cdc97ec007c080348b00bea4803cdc9284009824be7c0082084d4f500025881260827dff0007a48546054f30016e042c0c001e080023302a378802c20f5000036080151715ff44802a3a0ac0000a0802a13000654800e0820a2500025080d684b7e400a405cdf400100800277013f44803e0800a391344808012080273502732c80a2080a8b50010188018080032b007a48800451606000023fc35c0004,
  0x8003055b333481680801b7f0418cc828808013270049ac80229af9f8004e0edec4008a5d41e8017c6116b0009a846ec4001a0ab9c8001c01a91000b00801073084b508022066dec0020080188f158f248054080cd5700022c8028081109300141c802608021e5002338805a01f00c0082080f4ed000c9080f0080b1bf00045081c2080009708000fb06cead006c0800161080044501fbe5000e0e4ed80094ba2df00014179de800300803d73007058804e02165c0006053780001e080033d0636d4803008052db00216480bea6cd5800c008001f701ff3884ce047b5c00443ad5dc00701a46840038080263b000adc801808e66c00060d1b78003a034b9c0002081770d002440800c81eaf8001c08000474b7e9080bc584408005a0365b400220204000006081268900057c8020080362304f20480120803059001a30800c07c808002a,
  0x872ac010e08051a301bfc0803608442930002ac801e08003e51927f8818611a3cc0026253b40003008e03d100002080180802fdd00475080c40857a570000a886cc0d5ff0001a08002dd09376c80120836011000068805a08002a561070c803c22cfe4001608058d5006f608008390a9000480801139002740802802a9f0003808000ef7aff808084943da80034080213503717080080b2f00004608003a100c09c801a0ef8c0001008001af01a6a08080086d5ef0001a08016063d140018080326b000b348086941de8000a080acaf0001bc80b023ab2400104a7f6c00541233cc00140804d6b00fa54801e08001f30073b8801008ab1a50000188078081095b000828806202eabc001c08002651823c4802c073cfc0030080b5fd000d6480d8bbb02c00a0091f17700002481762f3b8801420800ffd02e05c803208317e9000130800a0800c1103c36c80242b596c005c,
  0x800bcf91ab208018180000b877d10802a08009d938a1bc809808058c7001a8480126fcc280004080355100ae0080080800e71001b50801008001fd0091b080020803fbf0009748058080233501dae480360322b0002619616c01061e3ac8002a071cac001221de60003049278000a808000650d7e50805002939003ae080138b0010cc8016d3a9e8000608002ab18f0e4800601a7300036064ddc005408000e308001a30a8aed00120800133014b68800c6717600062301754002205c2f800240802b8d0011d08036081a569001ee48024080091d02969482f60821aff00025080ae132cbc01a201c2f0005083e6900018080035f02f540805801b1b0009602046c00080801981008804802a0811cb3000100804c02eff800960800e090397a4802a551298003e0800e950048648010080040f009c6c8014a2ccdc002802e23c001e089a3ed000108801e,
  0x256628027412579000bcc7080800040805341011790806008072c700825080140806b11007c88802208003d1011c94809e081595b0003b882e20804fb7000ba4809a026c1000bc0800ed11bc38880120859b8d00006480220801675007b30806008003ad1fe6908068080d013000400801008092d7005460800c0367c80020330188000a080031d3d1eec812601ac2801d60814ee50000ec82be0800a97014000804e6e2984002e0800397005e08803210639400220800af30d6f20807a99d0f4007018c33c006e0801273017dd08256022f74018608001c913c51880200800d4f1810b880160800b7b0082a4806c020874001a0817d23001580801e0801acf004bc4801657bc280018682668006c08028d9022d1080120800dd52aef0485d208053fb023d98800a080e46d000384804a042f20001cb1b8380020afc5b801860801b2513c2a482520b8778003c0674000010,
  0x821e83000628804608000c108001fd095c3500140436240016022e48000208067910096ac801605cfb8008ab89c44000c74739c00620800eef0072c88034084233b0002408038033c7000360801271000fac81e40800251007a7c824e0801c3d00d90081ec080232f001888820808004a9bf84e880300e86080092a3bdf40060210b9c000a18aec0002c83eef800cc0800c833be8b0805e0809a75000234801203c2d000080800265042020802e08191ff00108c807208018c70d2720808c0800cf75c5048800a0800d3d662184804a0803cbf0015a080280367b000d24faacc0128080229d008524850203f5e8000c0803aeb010f80803262d0bc00127d58e800400832b99000048801e021414009671469000a40801091028aa880825e81bc000e0d206800580800cfb2061d88018080028703823880260832d1300013c80700807d530003e4800e08071510086808024,
  0x829a3700056083b208c364000206092800be08025e100d4948002d4c198004e081040b0056a480580803f9100dc5c81d00800d550071b480a2080ae4d0002188018320368001608006557bcfb48048083546500015c80128be3180002069b6c006a080243d0383a080020800133046ec4804608006d9087c3081b6081cfe500008480a20800cbb0088e0800208001c901181c800c0800065280cdc80460847dad0002e88036916d0400200800eed03307c807c0362ac001a080040f0406a080300801345029480824a08002f90800727009355043808003df0a4d0c806c11fb7400562bf2f800d8080592100d8f880300824cb30003f880120808477001cac8016085be490001c880260805d19003fd4801208003a1023158800608003b302a20c8018080052f12fd3c801e08002094772908018986080005808000c508003050462310098502a60008e4ed35c007e0802e1f001068803e032b4c004e0803d7b003f7080a8094b20003c,
  0x80011b02a984801a080336707cdf88064049020000e18b3bc0054080030506c3bc809a5f7b580378032d480014080957500695085a003b0b000a2080079f13885c80160801343000c6080081178b0000602b1fc0006be29f80022080019100f8c4805c08006bbc595cc800c53b82c001c080047f003da4802a0816c870002b880025ba79400540800b3f00881c800a3c451800060ef274001acd0528003a3a185c0018080015b053d3c80baa11d80000e29f65c0034080286100b3ac800e08002dd0064608024884c48001208cd04001e030d48003408000a3713c108074080af750003e880165585940074087a5c70000c48018271e5c00640287c4025a15d9880082d34f1c001a118690001c02143800980801ebb0008988004080035b004c808054080009d08001f706b0e900420800049046cd480803de074005a,
  0x8000c1080013702a06d0008080083f00f0748016080295d01b1208002080b9470012dc80246ec924001608019a301a83880360298d400fed98040002a080b1790006a4801c099143d00000c866e0800f4d0cebd8823408042b500b6f0804208011810114dc804c0800d8b710a848096080020902fc88801809b9b770000188006080280d01d7cc804407d8e4002e08036530090a880180800737031ea8800204310c000a08000ef1683c0800e0800c9503c404806a096a500018085fe0006208023bf000e3c806c08004450355fc80580a86fc000e0803f410006e8800a697824003271054000a008014d5105c0081c8660f9005ba13bf1c003a08046d502dcd8800c08004812c7d50804401b388002e08002a508b374800608003b9008280809c080491f0035e880120800c89006b64800e06be4800c040aed800100800373061d2880020802353045e9c80a8080042700eaec800c08014e7005374804608000e508001a5013711002a,
  0x2172c0018080069d0085bc823a644238005c080001d080003b1cf341001801af50003032797002262486f40318064044003827671c00040b80bc001401bd9c001226743000660ff724006a04317000bc16e9e80034080006d79d79080680b6ba0005491f4c800d2080def1002fec80220800ad9001530801e080276d00804c808c0cccc4000c036dc4001c0806b5700027c800c0800f07000f54805a08003d12564a08032223d2c01b60804ac500e4d0849e08089ef0002fc80a023bb9c00b009e5501000014803c836cec003a07fa2800ec0822bbf00061080100e9430001e0800fe9067df4801201cb3000c002f2b0000c17bbd800840803a6701ab5080381e4f600022aa09f400ce08008512254c08034873fa800240bb2f0000e08026c004e080076d48d6b8807c0800779017a608042,
  0xa7fdc004e0800679028230805a0dd25c000e02096000100806179000f008014159ed80046080035f0ca29c80080b5ef4002a08dd675000028809a08020b900129c82480804c1b0022b480d624c5b800240471f0006008004c1ba6cf080140816103000bf880185df358001e82688c00fc08015cd000d34812008013c300451480d83fbc140028080013d5cd084801a79d6f0003c0801acf00b79880468d7df4004e080d8e90045f080840800f67001248804808012531f6c0883a4080504501fb5080400804db100153080061284fc006008000972a4fa4808c02d794013608008db1b9360807808006b9003750c1740864d7d0000a880e4080002bd5a98080360800685006c24810408029650015448024080092b00472c805a0800209160fd080300af7b000420800d8d1aecac80240800449004de48012109c40002208024f501afc4805c080cc1900138480c61be228001c08005b33048008072,
  0x12bde8001c0800251020760801e0437c400e008004090064e4814808051b900b9c4816a0802c77003400803a0801835066d5c804808004190a9d34801a11c3f80048080cd630001888574080246b004e90802a082bad70008ac80500801bd1081394801608007d33f849080201727f0006a3ae24c000e322100001e08002931dff8c800608003df011dc880960e67bc001e5e8df0002808011ab03570080a8465ed0002c0803ec90133b8804e34b034002a1e1c7800160b97fc002408018c711b1c480501c477400168ef728000c06ed9000246a4118001202df540074076fc400720228e800ac01ba8000b608033cb002524800a02be00005a0801e0b000f5480fc080023b23331c81161db5e8054408015c10041a0802ca3a76800900802273012ba8804614456400500b2a9c002a08001fd05ec18800a080223103bcf48084,
  0x80015d078550801ec1ef44007208008db397a3082042dbc4802b608001df03f66c807e0c1f20004e0975b400207cefac0048698c0c0046814c68001e08006ad10b66c807a0801849291b38801003d6f8000c8f190001a61146a4001001dd6c007a0800727002de0801c0800257093468804a0800bb909b7f4822608cf3d9000048808a10df7c00200802345004b4c80ae04bc68002a0800943001b9480d201aae00048080065b08007db003cd1000a08883c000610adf0001e0803c6b0004bc80b07ea27400e2080009704899082f0081e3ad000110808403e4f8018a0ba2dc007208003e5096750806c0804d050067988002c8ffec003404ec540056080150504e200810e039454022e08151bd0005a8800c71cd70000403dae80024080004908000e3b46ae10054081453900049880bc4e290000240b5b68005e080c2530008648032,
  0x8001af00e57480b608000950744f881021b4f0401180800e5914f7e480500bc87c009a08099fb000570805a08054eb00260482e8080a39f0079bc806e080a283004a9081f00805077009030815c08001390213a88200273de8001c670920003c08024f7018bb88020080a913009598804277d4f4005a0542900054080b03f000178800408039010105c0806608008ad226f148012080005902bd70801860e3a000aa08006c5167b7c808a080700f000c088030080025701c5f8801808298d5000068801e2f552c003a0dcfc80008082345f000188805e0806439024ccc80081dfc2c009415eb8c001a080112d1f2bc0801c01f78800740803ed703632080180ac79002108bebb00030204df0007c0812947000378803278c6ec005208000e903909080540800c2f0f496880240837ce500060080320c0034005e08037f1051de0803e19eb8c01120802333080f4081260803637029fac8002,
  0xb040b0002a08075f5000a6484da08018d900e3c8803a083131b00021c801e08000830ce83880c008034e10051a8802a0aa35ab00000c80120800a6f0414c0800c088f98000e0849a0b00004480221f2be80060481b7800660817ec30012fc8054080619d013d34800e2bee38003c06a1000384080871f001a78800408042970049b0806e07b434002e3a3758000e026614002e0800e8f0018c080cc767f880092080337300469c8126336158026403833000420800283009fec8028080003b09bc1c80900801a05080a2480324d0708001c027720005a0802c59050f048006080031d080048b00d1a101440e03280012080138109a164808a361c20005a0ca7dc00a4aa534c008e2bd358001419dea0001001c200008c042ba8000450b6e0006e0812b69000b0c801c08020ab01ff8c8030d11ce4002a0802b6f000eb880060800b570aa7248084,
  0x80010131f070800c04d34800220896f53000084807e0e2818000e02101c00a0203754003e0802897057da0801608023c9030c0c8030879aec001e377328003c08073c900852080665d5904007e0802441001848801a080157f001334801e080006d0800095027cc9001c08019cf0b2e9080261215ec00460800425069e8880300803ba5060be8802a080311905724c80c20800c5b017ae0804c08f2c8008601bc640076305e500074236738037202a454005a3494f001c019047002d2081224d000424803a080538f01480880060800d550cdb9c80300824e3300009c80a20803ad50582a8802c0819991000350800c01f01800a208008db0bcd1c80a2080004f080018d2c0a51000a081ef1700015c802462b1dc005408004098b0adc800805a734003a2455680026080768501269480160510900072431a3c000622e66000300806a6700c480801406cd4800b4,
  0x801d630010688108095a217000018801e080a4b90002f4809c088fa9100012c82eed5cd9801523fad14004808000610286f4804807db340124029db4007e9b37f000440f14a800049860a000ba06657c010a08005a70499b88006c1eb84003605e4e00004080015d076008801e080671f001b54800e0802a83001300801e080654b002704808a076d9000460801afb0008ac80ea08010f100b43080c8082b97f00034081e4081c7e30003d881e20804db100c184801c08008290a8ef4810a08035ef0068988268086d55500016880089713d8004809ff880030035d0800700832ea900007880a8080008315ffa880de02009400260800fef00ffe0801e080018d080035501015d0072c59d40002e081f493001134802a737490002a082661b000c54807808001d3250a7c8006265140001a08002dd8c4514803004ecec02ee080247902093081f0033f300320248cf00090,
  0x8014b117a0d480120829155000058802e0800455022be4801802586c0014080018501997c801e08044290008f8801e0800a6100a27480163a07a0001e0806a8700099c81740800ffb01509c800c0800bcf178ac4804e0d3758008005afc80058074b98003202602c02e0d2f264046e0dedf8000c38a900000c24dff80026080186700bf5480b80800a63002afc800e0ef810000c0454480036080064d0d94248004080e639000444800204bc80001c359d48002001b4180016080013303c5ac80026b38d80012bfd55400060727880016080092b07ca4c8086080013900cd308054080058f00ba288066080446500277480480b03bc00660800a312814e0803c03d2080030326b2800060805f110018ac801e952580002a5180ec00368a4b4000120800b0300718c8012051fb8003c02cb0000180802e7f0026b0813c,
  0x80060d26a618800208007610083a4800c62c2f400e404234c000c035744000c0802a8905f3e4802408c744001e0803b1b05db60800a0800679008d548072080149f067308801408006df00d9c0805a03d384000a081c58500175880b425a4300032397c3c00220fe2f8011008009eb0fec18800c08008839b30f0815a08828830001148002080142f04382880040830d570001b080440c33f8004c0a41300032080e43b0005cc802e08039dd00303080560800a7516df1480040813df900015c800e0800c9d00d9408004c9d488003e0801d7100787c805a080ba5f003308856208028f702b5cc80080801343009f74804e0809f8900d47880220819063000144803808471e300004480460808b57000b88802c0a2880002a153b9c00460c4b60000608013eb05cc4c8096b6f6e80012080096b0abd44812608340e1000468803c080026b05388081f415cd88002e30345c000e0808eb100a7608102,
  0x80033531cf9481a402886400cc08095f9000374800c02008c0004080363500063c801e083a67f0000608054723e58002a4f68cc0012c32a00008a0c8c9400140800409b5133c805e0258d800600819f33001608800c0801337348030802008029030166d0807c429d08001e10b6e40096087101700009080386280600178ab1cb00090124410005053ff9000600808ed300041080d20f044c011281073801d6158fd4013e0790c0007608003df09e124800806baac00f00800067044ec480ae09de7a7000008800c080bff3002870805e08001df2af6cc802c6a6a5c000a0f823800200800fb315d708804c0801393003cf0804e594b7c000c071cdc00e608005b31e56908016080279d0098ac800c08021fb03b3ac80540c813c016801b5ac01b8080041b02e38482f2081446700306082b208009490ab0e480203e4d1c0022,
  0x8c2b400be044f40003c08000e90bca18802a08021e500a9a4804429ed2c00241ba34c0024080106900104c800abc6a780008080377500ecf880100804bf10016c8805c0800935006d6080a00803f3b0005a0811654028c01c228a2f0005e080c9eb008b2c800ca749e40014725dec00400801727001c8c802c2e888c00344d742c0056080a27d0007a8805a0800d0100fb2c80b4de10ac015c020eac030c01bd04002e080f9710008408008055b70003408003df02287880384062f80022080060d00a0a4806008008590227f480f208245b1000070804c08074b10024a880965793b40074109ff4004e0806df701b77880fa0412a400660800e3b11c7a8804208002ab008a84801e13c6f8000c01a850000601eeac004808008dd00846c805058613c008208016cf09bcd0801208042230036e480380800167bb8b3c807e081ef1300154081f2,
  0x920dd8026a0887edb00011480e0081848d00128c80280800527008a248038076a6c000605f0680178555ca8004808dee800da08001df0327bc812c0800eb102df14805208026ef019ff880a2454d1c00541c2864013a0807edf00159880062aebf4005ebf5d7000922b4b6c00f00805c090007548156080838f007c6080d21799a401da6c240800240800011080007faca80100220571bc00186b7edc000c0800e8702eb6c804e11a8b800140804bcb008ad0802e2ca504004408033ad015a64802802067c001a123d180010065628002408000a70299a0804e056c4c003c2362ec01b2080738100c54881c0080094978ab1880440800a7515d960800ca5b51801c0080511700073882640800469be1400808001d3000078080062f007ab080228befcc00380800b2d0033d4802e08004bd03f300800e4b266c0028050d24002c,
  0x888b000340803835008358802a080e6ef0033b480e6181a98006a08018fd0e2cd48338272a3400d60d4958002c0232c0001208160870001cc80a00a968c00440c57ba900000480ac08019ed095664810208b637b00001880060b619c000608000e50169e0802a08006bb01f2e4802a40000035677e88008081fe8b0004a8800c0587b0004240971400040806b39002c94803208197c9000d60804208000bf8236c483d6080e6b70015f081e6080035f096444811c0ff6dc00423cf008012408018b30014a0809e080933b000a9c802a08078d300023080128f7ea40018b6c924000a08000f16ff25880060d791c0086080c86b0006b08070094475500003081460802f0900215c802a08034f1069a1080280801069005880804e08019cf000ce4802627f38800600800abd00551880060803cc700062c803c0800a49020d64806440afc40036081c83500072080c86baaf000ba08045d902ba84800a,
  0x542f24005e023b3803020821d3300031c81d2080ddcf0059408006bd6c6c003206667000d60801a2d009174801a166750000a080149f0033cc804a08016cf003478803c021bf0003c082392d0008a880067b42c4000c08035bf009974804c0803d1b007b6c801808000ad1692b480622524e8002a01d23c008805298c0138d924d4009608005bf07cb788054080065517880080ba08000b31d0b8c804a080096b0bb08881120802c3500318c811002addc01ae080095575edd8825a08a46f900005c8052028b00003808000b3048530805208004fd28f9a4802a52477800440808bf7001930801e080040f01fe448046097dd37000018806e0828e4300029c80161eaa40001a0804a4100e4d4804e0845f1d000110805a4aa9a400d68099d000e60800be101376c80c408015bb1111d480ba0800f95001cc880a4b38c00002e095ca4900000c80800800b1b00359c80765cdf780014,
  0x8005cf777d44801410000ef0348a4800404431c002408001af00876c8006080018daa424080260819c8700084480d20827c9b000130802402076800423008cc00160812487000948801261263c00c8957fa4008a080028d007750803605344c007e08000f104c778807c08002ef010e3080060a0404007208001f30075c080380867de10000b08354a1ccc8005e080002943203c80540800035080015b11e10500480805623006c84804404e0bc00101022f4001208010b1007fc8808a08000d32c61cc80320822591000eb0811a0804c8d000524803a0267780078080e3270008e8806c4f8d800060993240037a029efc000408005c90034ec800e44c518001008035a1010ae8801a0800e9500db2c801c080013908934c800808195850017fc80160852ba3000060802aac3df400320801391268be8803c0809feb00089080882c06a0001408003970359f8800a083e0330001a480a80802ec10021248038,
  0xb66db000a210a0cc0016080001d10f320806608b446300009c80720803cd1003690800cd5fe5802ac01b9c000a40b3438000cdb93e0003c080bcf3006e78804808000a708000c702e229008a02b3cc0012080403f001520801e088444300004c800c083030d00053c803003961400064234600036418ae4001e08010850844788004d5b07001340af02800160365340012080042d02b818800801ee0800160808ee70004748020080188f02596c801e083747b000340824001d6c00264080035512b0d8800408112370018f0805402350800360800e8f044634805a02512800020c9b9c0022394ce0004a080078d2ee7c480429e07e80040023298003e0bae70700000480b8080004f080018d27942d00fc08009ef08bf7480203664f40016080384b002718800608010bb49490480b64fbe00012017f0c001c0082863d0000c080e008000bf20d680835e,
  0x5642800b20808e750002dc8176080438d0180e884440800e596b1dd0808a1fd1ac005a04a438002a08b1c0500002c801c086ee430000e480a808020b90896ac803208044830005c8803cb23450000c392ab80102080363b01994c805a080028708003f5006fe10076080087100363c802408e08c005408028ed0050348054aef06c00200570740018080067f34864480040802c57045e9480060800a9702584880a208044590025bc8036080465d002b38808c02da90043c3f769801da0800f5322af34800c1f8d74002c066e8c000c033824001e456820030c09021800549c11e0002e0805e7500102c804a04bdf000300812b11000430805808001995d11a080020861e1f0000bc800c07fd5c0036cd1668005e0801d4b002244807e411960004808441410000f0804e0326c40018b4611400780391ec043815ecc400c80822937000ae48042,
  0x8a491700003c811a08ac18017a3c0e4c0050019f3c0406498c4800aa08002bd1e779c80540802b99000cc480ee080121d006fc081e208003737d368480060802273097f9080160800e4b0417fc800803efbc001c1a02ec003208006d300209880102bac58001808001fdcae708801a080164f010db480120800679003e90801c03dba8006e08057a900c74c802208014cb152dd8800e0801343001de483a6057b10000696ff540036bc1e88001a1fc03c004208002f5006f80804c4a4b88005408008db05784080800f254002d6080016101c75c8214ab983400b4080070901110c806c14684400560801ab1021080801c080fb1b0001f880260800955005384801c08023950cf6b480421e8c400014033ad80010200148001e096b040026080185521fdd08048ab1ee000360801639002c8c8012c2a9d0004208016f7015d94801601e960008c,
  0x8002511c9878801e0801fe7000ce4802a0806c7300046880082e4de800461c12a4002c08007bb007dcc802208001bb07cc8081040b712800040820a19000630801a09b210700001c80044d8434006e20c908000a0577bc0002080003508000c5b456c100ae08da9c002a0800e2f3e7bf08570080159b023470820a5c140c016e08009ad032140800a0acfbc001e0800fe90f2df0807808015bb00168080200820c000de7afe9c003603a05800ca08003f500495c802adb80700032496cc4000aa74c7800060424ec002408006d305f9348036095dd800240801433000ed08024080035b0161e880121a12dc002001de840034285174001e0801085052aa0801e12774c003e08001af059288800a08052db0050ac801a080067f010ae0801c3a6368004208001fd0076448024dbae0c00140800551002fbc801608082090009a8801e083bd890001d48030,
  0x1595dc00120ac488000e0800b9910ed6480242ba1340016081ed6d0017e8803022e3d800060804a3900126c8024080076d009e348048086bd2f000024800c69b31c007e0806f8f0158108078097fe000a8080094f0058b08048080017b52a58083d807fbf00360084439300015081c207cdc4002a080078d0442c8803c0801999023dc080360857b7b00006c8014d28adc001e0e1530003c0804067002d58802404759000ea0fe8dc001889a32c006625bf20001808009a90b23d08012082c509000184804c0800b9b02625c800274eff000e4080425b0083c882520808dcb000454801008010e7001cec8054080095900ee1481821a7208019c080008905eb0081260873d830001bc828a38e6a0001e0837e4100011c80040803cdf0065dc803e08232c7000e6080160800409003a748042080080f0fe91080920f2b6c001c0803c29001cbc803c08003d10da1e4806008011a704e66c802a,
  0x800f5b07ed04802e38dff0003608008bd5bb87c803c17de94003c1424340200060874001808028db008e848036509528002208003f11964ac8026080006b848fc8802202bac400cc08005d101413c80920800223080036d00d76903a608145bd00036c81ce1cd4000048080013300fb70804808037df0042608042080050901200c8018080090528ec6c805a301338000808004818fa058808a06cc14007207ba30001e08000350f173c805a0801b59000b80802e08001cd09135c80142d22c4001201b60800220834ecd00009c80383d441c002e08032ad000768827e32a554004e080247d00f370821408023330021d88206022f4c02e80803599000acc802408000c53c472c800408003b310bb4c802c0ad63c004629d2280032361cac003c05ad3c0010283e84009071e524004a08000ad08000ef037859001225c3e4000a0802923019d70802a08005e7028d4c8030,
  0x17ad14001e08009c7006f788096080838f00393c805651d4300028664ce0007e17e16400a401f44400160f7170005c08000fb08001e70202b900461d7a8c000c22fc8c003031332c00080b79bc001e081374b00011883d830b4b802680f4e48011601cdbc013c0808d7900618c8026080c149003ed8801c0800c310a1f40804e25a16c000231a42000040819a800960801807004c448096080010700d8c080380800fd9009bf0801c2441e8007207ef6c007a1696c0003c0803581051328803c03fdd0005e23efa40096080c88f001de880562224e40006080188f0140f0805e081770d0000fc804a548ba004080800a750cfad082ec81a578006e0a5bd40052080214f0046c8803208074a7009f4c800408bbc63000054801202ce68001e1936bc006608038a70370e0803208068c500065c80062058500012,
  0x80001130f6d88014080698300212080346bc7d8005a8c3cac00b6086c1cf000098800a080650b0021cc82ba0801c45040bb080ac0f325800180800ce304d028800c027ab000681346e000120801a7b0ba5fc8166080073700a41083142327c801ec0800bcb0041f0805a080091d14747c801e080002908001750ca581003c080096b1b34888078090bc1700002880220e049c004e08036e30184c88006080013301760480983345640072569a68008a0800aed001ad4801004788c000c09c9b4004808021970a5fcc800c080085303bba480180802443000a5c8024082a6d10002c48026216da000a60800a8b002a5480662510e8008408003054a97c081e258e3ec008802b9bc003c080062f003174805c070d6c0084083311b0000a4810073385402c408041f300044481760805293000940800608002d7098384801608099bf0025f8801406496000480dbef000300c06700016,
  0x76c128009c0793b000da080092f01c43c800408000d308001c9015115001e08010a30097c880560801d630013948010034b3c001e0803b81050e508050416e900046080545300039c801a08001cf00f550802808000a7abd920801224a41c00560801f51000e9080460811c5d0028d480360494b80042080127d0749c480e40633cc00bc08000c501bcec81bc08128d7002d94810e64ac00016207b56c0432080661d019778801c08003df0221a0803008ac7c30000c080540800b57003618800231989400d60800565003a08806e05a5840010080103d00ba3c800e08025ab05a79080640800185080043f02ab5900667649f4006c0800259749964800c0801e4d02565c8048291534002404c1ac006e2355e80036351154012008028ed00161c8064376fa4002a08006d90064b0800608013ff25aa0c803c059eec00240804e67008754803c080125f004bcc800608006cdc1818080181c3c500024,
  0x800e270012c4804209ce60014e080556f0358ec815c080bdef000564801e0269d0000c08f2e5500004880bc080006d02224084d80800ce515d29081b608000d304c83c80200802add00193c803013762c001808005e7011614801c01c41c000e03f880005a081f8c70004848028136b8400120801021009798808028d318000c0810b89004b40800a080236303414c804e4e6510006208116030001fc801636a1a0009ed7c194000a08004bd009b70805c18e638004e02fb5401da30dd4801b6bdc11c028ea36dc001809a4bc0000c08006d380b678803a08006f128de8c804808015f7015fcc80360800a579feaa880300801c99055e78801e0800ae701ed148014080038f4198248046d34688005a080083f085554802a01ede0004276938c00f2095c0802f40800b9b0040f080462333640002080002b080043f0c76014016528084002a16ea80003c,
  0x8010a50156d080ee3a413c004802745c002a08001750fc690807a63d6cc001c08001bb1147a4801228000036febe0802a07ba44006e3e9d700028159120007409c6b8004c080470f029520803c0800469046068801808038cf0070c8801a05cdac003a44fd30005c0806bdb000a48808a08019a3001174810c08004bd12591c802ccc553c000408ba6cd000024800e036770000c39806800b208007cf09753c80600800f2500159c80e6080074b06f81880280800529010d588728080009d0d7cf880e42c26c00010080010f08001e701062100089531500034080064d0038e8801e0801f0d0064d4803c18b4fc001e088f6f9000048804e0802a4f00150c800855cea4005408010a3013ab48096080521f0255e8801c65bb00000c20ffe8000662b254001839bd6c0008080029308004450092fd0042029128001602dd5c00c2067738001c035c7000e6,
  0x1c06c80068027208003021b9980028080038b616098803c080008908005fb022dd1002008007d30102d080303e72900030080055d08007f7002c91002439e948005a066014009008c9bdd000034801608003e5058cc8800270a66c00e84be6ac008c080cb170004e4800475d6d400543fefdc002a0a222800c862cae8034e0ce28401e00eafc4011a0800b1b02c618803a08017952b311c802c0cd19290000048046269a60002403379800201c73a8000c292900003a080013d080015d00be5d006c02466c004408033b9031b5c801688b30000b4b29a58001e0800ef901da9c801201a988001e1d210400060800bc30b58308008100002b719ea0806676e35c00283d551c0006080022d00bec8803c0800515157d40806608402f5000054815204727003ca0e20a400320800bcf7d45d8803a0803f3b0045b480600842517000054801a,
  0x8191ff001580800a080e2f300048c80067bb5e0009008000470474c0800c080010f38fd18806e08023ef00212c81fc080a7450028a4806c0803d33020634800823193400400d821c01220803be10075b881980800d7904a0388186080017b031d4482be08612730000d0801027a050003842b02000a0033c60000630a8cc003c0800e270260348020080368f0051c4802e08094630033008048080015110b7b0805a54711c000208003cb0207e880120496c4005e080e8ed004668804284777c003617a498005008030df0016d8804c080023308003a901a311000c08008bd00d938806c080007f3e544080660800593005c34803e071ab8000608416650000dc8048081ec7300021480460800ffb14f6d0801208030fb092d24802a282e580062080042d27eee48054081885f00052c821acf7188049e08ccaf9000024800808c1bad00002c8010082f9e3000204803214a478014e0804969002004802a08399110002888018,
  0x8001150800133141595000e0818e630019488016080024b00b3c481d6080598900073082462e171c00060834e67000058801e070bec00ba0801f7508e1c8800adb27cc00120859daf00003080060805c0b013854804208149f30000c080062db8ec006614e9f8001e0805a5b025644809c08001010c66e4800e1ddb6801920816fff00133c80b20806d000380800313063760825208002659b8c0480460cf630000c8239380050276cb800241146d00022081908b001fec8014097eec000a080017f0331b080180804813003a80802a08148ff0024548030080043f79938c806608001f76d92008054dd2c3800360801f97000864801403557c006473db14044c2268a4024608008f9006388805e096516300000c800e67ae000250080001f105ae080f20801ad7019ebc801c24048c003e0378f8001e08079930002cc805808c1e7700003c805403b094001a080026549250080c0,
  0x801ab1007b6880480809041002ff880840801faf00218085280808225000cb080a608008692913848194080050b05dc94804206ecc80006080121f011c548064b8092c000608000b5058458803c05e1a0003c08005db773d78804408004eb0072e08006293edc002403f73c00be0cc8d000c0080031300a350801e2a963c008002a7240016080138b000c7880f008006b9003858800c0c1d700006113b2c00320800151173540803cae3b48003409ea60010a122774012c080594b019a748552080042502003080ae0d081c000a0c6120003c9d62d800081652480046080490d00efac80240802cff05f544811a8f63d000d27131e40012080992900082880840ac800001e089990b0000b480500809bf9000a64801e1321a800360800b8901222c802e08003d17f42208002080ac15001214800a854fe80042082eefb000144803c080cdd30001ec8024,
  0x8095050007c0809613f5a4001668bde80078080017506448880180d0848002408001b11c3e00800c080392f01b5e8800208015c106d6cc804e0853d55000058801c08001e7065c70809e0807721002fd4803608006490168b880300c1b88005208007090c7cd4804208338cf0002a080c201fe3401ba03b92800607e4c08017408000e91af940864208273f10001d480140802cdb00052c80222d507000241feb280008081c4390000b8802a08003710ab19c80423c60e0000a08008293654848062c84068002a087a20f0000dc8012080657d000a10807c08008dba3c0688062027a9c0012080015b080026500bab1002e935004000608125e7000ca8811608005d102c17c801e0800623004ea0802448f8f8001c53e6e00074081002d0021f8807219e46400240840740046080127100ba008086080033500705480480633140042202ba00030950680006008206270004408054,
  0x8001bb0140a8808a080092502a42480dc080753d00b5748006080616f002cd0800c3008b800aa0991785000014807c3a6cd401f8037914009208006b9008de8803c080118d0a01208042080668b0008848340084e64016808017e900a3448044090efc009008111470006ac8042080166d009a60800a080195b0014648032080095f377eb8808a01ad8c00160e37d8001808119cb00031880081add18000608025970006648138080011969ca6c800c0840df50000ac800c08511430000bc802e08001cd00b9a08078080004f8cc2b0802a0245c40044080142116f684808e08001f70414188014080076d10f670801c10ff6800080802519058e88804276aefc0006081ee110002f8800a189c3c001208000bf08000e351a14100020800eb756dd1c805e0801da7004980800e04c9fc0054080015b88efac804208002330198c8832e080fabd0002ac83e0154e04002e93c240001e568d1c000e028f880054,
  0x805045000a2c8012176d900030080b3e100ba90800e040b44001c19de5c002408011e7021e4c80b00abcc40028080059300a044803c0815cad0016a48030061dc4004e0800191083a908002060d6400a808066b5001b94803408004bd08004d500321d000c03981c00420893c4d0000788044191cb000e203a28400a4c3e884045a080032b01287080f6293ab400682fd04c001c9176340020023fa4000a18cfa800140800233043900800a0d644c0006180960001a0ee58c012a639b580156080130701194c8038080636d00026c8028080e80f00030c807ac9b8480012724034001c16cd7c0042080013908001c9040d29001408037f70004f0804e04ff3c02c2092fc1700003080e6080570b000694800602ea48006a9e073c00083aa66c00220800a97012ff0800808003c73bdbc0802208019ab0028ec80600ba6e4004a,
  0x4ac68002a08b3d7f000044803a0277e0001808004bd044a90801808006bb004200802a0800d6941517c8018651bdc0024080b8070004ec80360dc18800800801ec50429888012025ef4000c04541c00700800abd6f746480320839d5d000068801002221800080800c6d10d6988016c8409c0036080af5d005b8084ca028b04000c08041e700746c80102da614002005565400b201d4f000ea6ecff4026a080007f080008904b259003208004cf00501480b4023b54007008000bf05655c8006271830001e39a23c006808005d50111a4802a3e84f0001e1082bc00722fc57000280802e19000660800e04a9bc000c04d9ec001c0494c40024080011b40f6a48006080040f127b6080781e747000800800397044e7081ce06a9040420081cdf300042480de09bca7f00000881e6080c95f0004ac8060cdee4400a808019490142048034,
  0x800fa30bf6bc806403a944002a5e432800302d36d8006c02f01000c8080094f0019408180092eda700004083940800373034188834409dc2c9000010801c035d48006008029830a510880021f34d400280401dc00260aa2747000008804c0e4d200006080059f0241bc800e3d28c800461edbfc002cd5e8cc007e0817c5d001da88004080c0b30093f080cc080b0e9001c088080288c28005496b1b0001208007cd2b24ac802e0800185023d9080b60e7284025808016250037b483ba0800bcb00ea8080280c39f00068937ae000364c37fc0046080059300cf488026080096b002c9c800408000e51740b4801208078790002708006080146b01e63c801402848400100a8eeff00000c80bc0804a5700c86c802a082fda30001d080c60806ef3000bec82c8aa84f40012d0f0b000080800859005c80801e08727a30000dc80160800089075e2880301fc9f800c8,
  0x80022395320880bc0808c47000b9081fe0800e2f01b5e4800a0803b230007808036156b04005a0818a9d0008a0800608050030085d4800e08023b102c188802808005bf010878801a0800191714f44803a07a64000720801319000cfc82e408033a100158c803a080026506d560802608012d100145c801008006fb0143dc801872c6fc007a29261002a00223f000ba605f5c001e04912000060804d810023cc8054032aec00a60800de5338ca080364cb20400900800aa904e6fc8042080751f0028b0803606a62c000c0ba51c0024080018d080033b02dbf5000e130048004008021e5020e98809208018130eb69c83420809e5100d88080c408203d1000408801208011810407ac806c080458f002b5c818e172ea001f6d5cc6c0086080d8f5000e4880820800089045aa4806c7af964000207d2d8001e23f5c40082027c4800080800d3d003f58805a08207e9000184801e080277f010d988012,
  0x595aec00300300c400166790f801b808005c9bb6c788064027420003208dbab100006481240800053080018d02bbb5000204ab7000040981a80096080112700a5e4801a0802b33013cd8805808004ff00f7688002080486d000544836c07240c025608f4ff30000308006080061700ebd4806843fbf4001008256b5000b348030a659840012487290003208e1e9b000014806c08058c701371480180812c1f0005fc801001d79c008cabf58400420c9f28025ca30f5001a008002b3074ff0800610976c00700f38dc008008034a500044c80c0c186f400fc051dcc000a0800ad90f54188024080006508000710a4d31000c0850f45000048801402ddd0007098ea7000800800e1d04ca3080e808004fd1a19c08096080048100edb480600800757499404820c7c5e8c002e080e9b900186080140801da7006928802808000676952088050080018d080025f00ee490072080f0a300041c80ee,
  0x8009a900a730803684077c000402fbbc000609fbd0007208010fd0097ec818608008dd207c6080140802e0d02dc88801808fa6800667e29fc00b404ac8c02b2080c0650002f0806a234e34001408000b30800101078cbd03b80abdf8300000c81ac8df9dc003408302fb000864801408c6ddf00002c8052080eaf500199880260801d210354a4801e0205f000160800b5d0035dc800808009ef002204801008002a103d08c80020800167015b3080284c2c00000210cd14006034253c003408000e308000e5016a1d008412d65c001a043118001e11afdc006a088f1530001088078a0edc800420801ec1007bfc8144080c8dd0003e480bcbc063c016831994c00c4082d4b70004a4801a0226a8007c080188f013d1080420800a7503606c8134081bf2f00011c803a0806c9b00069081920f5ea4000819df5c00460807a5f003570802c316ef800780b07680042,
  0x1267a4001e0800059080040f03031901380c4a5801a0080026b0158f88516080045501a6bc802a5d4538002e0802e6f075174803e080010d08a070800a02d3fc003c03438c00c6374b380006372a8c000808006f703f644800c0801f990007ac804e04146800786e478800700f4cc800320fb38400a8081c98d0019c48060080096b75ebcc80240807a1b0004548030082daf700010c8016285990001209d77c002a08028510062288032080962f00043c8022080059f57dfb080180808f1d000900809808001af009950803ab5337400060992d0009c3c5928001239a014004e0250080008165ec800fa0801d871c30148476038d3802c40801a031fdf2080b4ca8ab800220575640048076b6c006e080130d00b468800404bfc00006105d8c0006080574d02c08880180805563000738803c084137d00030080302f14e00008,
  0x802d3b000ac483c045a3cc002e08006fd2e89c08050081075d0015e0801e05b8c400521448400030082a28f0001e080260800edb0018dc80400c67bc001e279d3800062d5cf40024080109d19d49c80120505e000420391bc001e068820000607628400240802c17001be4800c196e2400140d5c5c00b206db78005a08003b304194c8084089131500008480320f8d880046080075700716480620800c91018538800c080115f0057a080ee0710ac006208003f508bc0080e208002f900a68c804452e7b4031c1eca14014002d074007c08010bb06ac14809e1a7278000a08034c9002634808a08489cd000060805608000890ba62c80c627bd6801f0080098f005e6880c8267fb800c408001330109b0804e3a907400087316bc003c06719c003c08217bb0015a48016da4c4800020227d4002e08003ad010158805a,
  0x800a810ae83c804c08098b100027c804208032b30004c8802c0800dfd073a208006082c97d000094800608716e90000c8801c090e7c900003080320800c83514d8c802a08013ff02d938801e080028308008e9007a45005215ca0800fc08002a5301a4082a808016d303a49081c60806fe9014664804a0200500060054df001ba08059b300783c8270028bfc00ba08128390025f880622cf82400060807c1b00da38802e0800089080010f1e7c75001407068400520801e2f00d410800806c340001e08262390003d480044988f4001a0e86e80012080977f004334800406b76c009c01dafc002424b49c0038081333300010480a811ede4005408014d501aabc817417eedc00d84e53a4000a0812479000168801e42156c005089cd4400040810ab900105c80244458cc0030bc3d3c0032080118d245bd8802e081b1210007ec80506dcbac006402b4ac00fe0806d930164f8825e,
  0x80108517f71880a4080bdb30018808106837aa4003c080007f0800115763165003c08037750196448008087fc5d00013c80820ce610020a080ce2f00834c85a602de10001249e6b4000e080002b057cd0800a0f996c00088c945c004008003d70193a4801a050168003008008db09b91880fa07c8b400d208008e97c080080020e248c00280818a3f0001a4801208026b3000fd880320801795263404803c209adc001e0800095080055703a4f1002403f2a800cc6f51b000789093a001183e7390003e08015251ea6548018122804002e0dfdb8004a080153701f8dc8030080085d308ddc80940800427014b2c804a896888002e080004f04ebc482a0080359b000e3482cc08305030005ec800a0a99b0004a0800a8b09857c806626d530005a054ebc004e41c0c00058080085f004830802a220374002a04f1e8004212440400785b9a6402f0,
  0x80166900d0508108080002b080011b063001002a3ccb7c015e080a2b300c65082382a768000425e96a401beb64580002e080043f08005ad009d45003c080a72d0005dc800808043e100190c8048acc9840012670f58002a080152b004f9c800c083bd2500013c80342d6294000e0863d19000038802e05484c00060821839000a50802a0ac9bc0002080a22900c028801e2881f4004c34c5240014094f57500001480644cb7ec0188080130d00223c81de0c9e2800b603b14c01b60800223162b5083d20a2af4005e080136d002370802a0800a1f00251480060801e8917a3908078d1d8a0002c030068003abdaadc005a0910e0005c080016700d258807808001cf01680880360807edf000f4480100822e7d0001148030080051503d1048042b5513800140851cf100016080160800407005a3c805408004fd21bfdc800608175f3000780807a080a2a9009b9c808a0274e80058,
  0xcd7c40014088804000a1914600066100009515e27480cc0800d552ac2648038080db430005bc802e0800dc909de9080c608043e702becc804a031c3000160800c4102730c8162080079d02c46080c27fe4ac00ac0804b3b00045c803808007d3b5956480280d1c7c000c04e684002073f5d40042080db850002f8801cba68d0011c0711c801f28ca26c0264175ef401a408092a100351482a0080362300470c801808007e100860c803408b3c7d00003c802c2608c4000a08018c700f6c0800e3cda9c0028b207f4003208014e70310d08022037b6c001e50c1300002082b2a900005c802e031dd0003c05a25800140806e950012708082034b0c006642ee200006125d84007e08022b701bf7880180598c8007208003b30104348098a22e1c02f828a5bc002c0327ac00640806191007f74800c0800445468624804e,
  0x39b1e400d85b4214010a080112d002068800a1f7de400241980840008082808d0000a48018080f7510009148006081d891000d308022061f8c000c080169316c65c80080800bdd00337480600234f4004208002bd00e18080300484a0001c08a51f1000078803e08016250022f4800a084ac800a208008c3008c1c8044051b8c004802618c004208109750002a880b8b43be801fab7a304036608005270340a880400cccd8007e080094f00e04c803215c3b80136080417704509c805001ca0c00a8083ab8500068c804608013490181808090080041915e7608114241998002a91521c007208000b502d6008032035bb400300800a63001cdc8078081dfed00028c802e0800125021e70801a839ca4000a09c738008615341c01ce08002a509f10083240800d873df808805a38c9ec002e08016090b9208803c08017e1042f9080140804459005f788016,
  0x800fa7428838801208001d30ce37c802608001b70110a880fc66c2f000060805df100034c8016206598007235f9ac0026166eb8000a080655700054c800608000df080031302e099000c08001a3009c908018080564d0073e0801a08077ad000d84805208003770afba88080080147501344880b808000f10125b880380805b0f000758805e04e5940044a5a45c02500a45bc01c20806b2d0036c080b405a7c800360802b27002f4c807808029d500060c8050bc36cc000408015491006d480420800f590243908078022f20008c6295d8000a080058f024aec807e24a54800800801f1b002b7880120803b9f006d9c803c080bd1d001d748078080085d28b7fc808419ee74008a5dc5500094418e1800027b6a9c00ac024dd4001a0800a7b003aa880540292d001980803dc1039080818a02e2240044080027790c2b48024080383300092c801619311003d84efe400012,
  0x8b07e9000020801233da140066080066500b7d080064b9664004808079b7005624803a3a6560005a0303cc007808000a308000ad07abd50068080dd6900328480280800b8d0859ec8308082f28100080c803c075f440022080214113497080500801e07001330805e08044d700366c804816973400025814e000342020980014080020b007430807808ab73d000020807808036af001e7081680801cc901fee0815a080017b312cfc8030080236b111bac803e080032b008cf0806c08072b3000ad882bc0789c00078089bb0000e0819b2f0000c4801c0801d71008b74800208006831471b8800c080099b0023e08022080635f00032480360800745016830804808006ad004e6080080800e4b2ed4d080760808d3700533481ac0e2afc048a033e28002a1eed54000c22b1d400542b1cc4001a08007579f6f7080220b08140098a212dc00c608053f3002d708126d8925c004e06c09800b8,
  0x2e8e9c00a8326bcc001c98ae7c00325f03c000723895c4017a786f28001c642b70004409c0580040125fb800d401c580004c01fd88002a0800e270129fc800208006b900c7f08006064ec400400807f4300f71480268bbe4800e2034e9c001a080156502614080ae080073700485c822c080010d0eaa5c83380800e21010034807008024b507cbb480120bdc78000e0301ac00104060ec005c0806971001504801c080b69b002ed4803e08002bd3de73080040802d71004098809e080629b00118c801002b1f4009008017230f123c801e08043eb03459082ba081dab30000dc802802e734000c08000ef95bb9c80320801945130490800ca34b780024083aeef000410803a0800b9b0f67bc8060083408b00042c803608fa9000140800a930147c880460800f170022a480f00805f7b000da4805a16b49802d004402801d008018fd000fb88084,
  0x8007f712bb2c8362080144d008ce0802208008c370b98480360804c57002010800c06b5c800260800269173ee4803ca57dcc002e08055270297a8800603c90c000e08032b30034708064037158004805b8d800320800175268acc80be08006b9030e58818801c07802aa4b711c0194026bf4003605dfa0001608118db00060c801e04d4d800b0080006108000b3655d39007208001c1014504807801e544004e080002f099e48801c4d69d00030d6a070006606327c0048080163300123c80980b8a5400a8a12904000a2b33e0008008362c30000a080e860c3f001706b5c1000be046014004e084e5ab0002288060515c2803d80b91a8002017e148001628f1ac000c08105f100153c80aa08006a3146ed0801c1a5a58003820b528011e080050312ae8480441399dc002e0802d1f00178880c21ef9ac000c,
  0x800b9b34afa08020080529d00f5e08006080023b013f248094080230b03f9848108080d52300033c8030080026502ec5c800c080f8e70037bc801208010850201c0801204562400ae080026900a440808c2ed078011801c2a80020144c88004c29bda0002c151f4801f062b3f8007808001a3067f98800208e271d00002c807808005d100895c80240bba1400160800d3d007e908032089b08d00006480280800a970165e480503b20f401fe1acd40037255662400a808003298a5e6c805e0b76f000180800577003f60808c080095f003c5880400801979019428804e03c6540026081eaf7000260802202bc5c003c026ba400420892bcd000060809c0801bbf033a088024080011b03cd20806e09a7e4d000014806408085a500db9c80620a875630000088046091ebd7000024801a0807c8b015ef880ea080169f0013648114a3f7fc008a048808003408258770000c080743e8b68003a,
  0x80137b0073a88006080bc1d000154802208007f7005e0880060dfb24000208006b9019a18801e08026c9004504803408027e30006848042080007102ae40803008145c9000660803e08160730001cc805a0894b8b000050805a0814a2b000cbc83420800c611653e881120800d3f01830c825a08001153de460803408000c5032148809208000b503fff4802e081012f005508801e0bf1b4004e0800b570a2720800c08008dd00de1880a4512f0000040800a93360738801a080142117408c808208015490129c08032080443f0103fc80c40a23cc00c21171300016084630300021c80c008002870166ec803c02823c000c58581c001a08284ad0000a0801e1e84bc0030069d4c00880f3414004ad38ee0019635e53c0026a6ee68007e08042d300873480700800b2d038ff4800e6d361000e4081516100014884fc36e1f0002007b610004858fe20006c08018a701f838802a05057c000a,
  0x80b5af0010948030080069d2004f48046080057712e9b8802c080030174ebb080ba2b0f840138b4e414012a3ae0a8007a0ed73c00582bc62c011c214f34011e04542000684f5770010809071cb00004081689abf70007e1059f4002808395fb00009c8008b1421c002e05d19800362cd18c006c08000c1298a4c805c0806607005f2c802408dc61500004c801608176e3000168801208958c00180ef814000610483800843e8e600168080f6790013b0800c086a3d900010886900800eb700e4a8803801a228000605598400220801e4f015588800206c1240022080051b1259108018081f2fb0002a080140a5a4c5000008803697eb8c000a069888026c08000a3080014b028ee10030080125f0053c0801e0801517329434801c080c7e1000dbc8014028184004208018f5011aa080720817041000df4804208004b175c0988064080011508003470117910014,
  0x27571800120801733004df480ce0a1288001296dabc004c0800ed1010c8c809c080a4e100084c80082dfd24001c0801c5515f144807208003e509e47880261e890c0010240b4c003c080017b1fd97c806008000b30800287019495017cc6c88c006008071870133e4816c0975e400d80800065080012504ceb500de02e6c80110299ba800780805d17000958806c940990008827e100000e09f53c001e08003710242f88070080055708005e7007669000808155dd00014881960800da301e4bc805004319c000c080010d1d077c8004088637700009c8008097024001e2c798000d0080062bc1296080fc2ed328017a6f8ed400a2080259d0088b08290cf5110014e0800a7500e82c8024b99f940054080010d0800175017815001e097c459000018804e080947b00c06c803608012d10125408086080159700c194806602a5f800b2288054002c08044bf0089b4801e024290001e,
  0x3a8da400240802a6b0053ac806e08137c3003a4880d20806b2d002ef4801c936c6c002a081fb3d000528800e0800a13a422148012080da77000158812408005035bdd6080e637f18c02ca145c0000229a2bac005c1c7c9c000a090d435000030802403b08800e60807669006b44808e08007cf02d0c080320837a1d000194819c0a7ab400360800f4301591880500a6546f000008807c081b3fb0004e0809e0261c400fc6d81cc0198080f0e3000154804608003d70644108126123a14000890c5140030080ea71000f8c800a080004f080015d0479a100482f079000300800257007710806e76f62401020813643000bb080c0086f83b000050805e041004002c080ba5f006c74802808036cd00e5bc810810ffec00a80802965000b7c80306252e400ba080017b01e2b8801e08001a30800377041815009e080c0bb00110082580801ea1027bb0815a031b6c00d402a31400404d94fc007e,
  0xa9eb40000e08ac25900004c808279b960006008f8227000060805a0802807001c1482f044508402aa4382880020ac0538001e9b171c0024080107931cacc805815492c0018037dc40030200d3c000cb0da5c001a33a7f800540c308000700f8ee0001a0805c77008b2480a20aae837000008802408005ab031c60801604c3ec003e1b239800780805f7b00060881ce5b300c02fe0b6670045075da70006c25d9b800085a03e8003008000539248f8801008007610f5538801208673c00020800e8700838080360801e0b0ffdc4803c3c1d440024081ecdd000364801c08001250175bc808c0c3b140046029e08003c08046f900060080300801b2f02b0208030086940007208012bf003d14812e080011b0b060081967fdd0c000208027e30007708006955ab4002a081a273000cd0803c080221b000b18805e,
  0x801237004d60803601d6bc00600800a8b019e5c803c1742d40006080115f002410803624b03c001e08489fb000058806011d21805d09a40f8019c08003f119c4d081a408034e1003eb88018081ef770001c88020080035b080038f0068390016080d141002afc80140e369c00280805789011fac80260c95180012080085919e1cc803403080400a80f3924004808000977d139c804a905098002408162c50008c0801812937000a808010c90025c080460800f0b0035c48030080026501665c802a0803d9104008083800800cf104d6808004b386080066071f4c00120800617b7b8c880440800ddb009b008094081505f003438805c080091d06c02080c6aba54400460b08f800380800409120ba8803c078e20003008257b9000940809c08185cb00026880180800e6b08429880100801aa70025c880f0082e5cd0000a880180800c89022c98802a08009d9002b8c80f6080dc6100016881b2080cc89006ea48022,
  0x22a6dc005a1921200008081ea6f000d90800a0805fbd000e04803c03855c00680801ec100971c802e030d08000607fa64003c0800ce300c3248008033044001e0800d870440788010246e5800b403618001b008002cf21462080d42c3f68006638caa400220800abd02bf6880f0080402105005880200803bf50041c8809608026d5006644805208009f7005418801408004ff003850803a0f7bfc0348080003b08000ad045ead00da0801ad50fbaf88010dc708801400800233018d78800a080004326e35c80060801867034698803208007c3433bf480180917c1100004c800a08000e503e3d0809c13abc80068106588001e080a6c1005d1c8024206cb4005208000832769008168080000d582db08138032940005a56c33400140b27ec0028083326f000054805401d0f4005a08024b5007cc8800e080016f00acdc804c080404300f534800c06750c002008883e500001c8006,
  0x80010f2cee6c8030086246d0000848020080398301a3ec8022080188500273080260801aff01d42c800634c7c80028027888009833119800c60e4374000a3a7d78000e080150b001534802e8e0b00003608043390010148012080043f14f550812c08000c11132f880c6083a6b700006c80fe01c310005a081097f0003c4819c080243d00072c82d815b03c014a0800269009f208028080042d00dad0803008002e723bef0801208002ab0066b4803e0801f0d001bd080120800dfd012a6480460812b7b0020a0803e1720dc001c080005908000ef150bc50096068b80002008003590878c0804674f52c00a810001670155ac817c1587340022080098f6a5198800608026350db96c8072080396b02a4f88026080351d036b8c805208007ed0022f880d803529800e60657c4007e0bc3b000c4080020967180880e677abb404a801f01400320a9b53100000880120801613000b54800a08076b5001590801e,
  0x1d09c067c08004c70accec80860801f9d0009f8804c08001a5b83350800e03c88c0010,
]

theorem S0 : RSFrame.seg 52999836000000 52999836998234 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114151040404411150511404015410104441551515441014414504505455514541551510551555455514515451455551555515555555555555555555555555555555554555515555555555555454555555555554555555555555555555555551554555555555555555555551555555554551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999835991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52999836000000 52999837000000 52999836998234 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114151040404411150511404015410104441551515441014414504505455514541551510551555455514515451455551555515555555555555555555555555555555554555515555555555555454555555555554555555555555555555555551554555555555555555555551555555554551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999836 * 1000000 ≤ n → n < 52999837 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999836000000 52999835991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999836 <= b) (hhi : b < 52999837) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999836 52999837 RSData.cov b hb hlo hhi
