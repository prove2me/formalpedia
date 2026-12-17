-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065402
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:40.808099+00:00
-- url     : https://prove2.me/submissions/ee451a59-ea97-419d-b223-a0cb0a103fe5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065402. Every even n in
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
  0x31d8800260b7944003009ba7c00060a5debb0000108010080033d00cb70800e039be4012a0800e7501b180803808005c9003b3080069abb8c004208007eb00a280800c050a98007608004cd00648c801e831e40002a56373c00c8080bb27000304804e06ff400012c464bc00340876cc000208022210d4090803a080021d6cf78c8194084703f0000348636052498022208017f300ad0c802801a0f4000813ac14004008000df08001011caba500264333e8001c0801591001380800c890e68002a13c5fc0012080068300dc5080267c6bdc00643b8c1400360803f67006cf080380805125003100807e05a83c0006080071f774818800a08ce2db00003c80544a465400124e39d800201bc57800223e26a40018019c2c000808129af00035c80222fb410002c08002ef075748800a0314940096080048b017a1895c0,
  0x365bc000a0800e5704fcf8801a7a22740018d6716400aed74988000c0801ef708b180800a0800bb90088d48074067c3c00dc08000591cce9c80540800dc953160c805016adec077201c020002a080b11f001bfc803c08015f71b19a4806008378e900024c800e08008a500486880ba10ecf4004003543c0002610400007e08004eb0286f4801c08059f50012b4800e0685f0001c26fa48015e365c54003008001cd10b1f4802e0800095022500801e08069d300042c801a080a14100037080124a807c00b80c8cc400200bfa74700000480127d6998000a209e4400382896c4000408004ff074ebc805a38a228002602df64001e0800a1f008110800a78eed4002c0810d810000d480649aa3f4018e1ab78002f8080e22b0005d08314162b780076080069d00d164818c0802a2f013e3c8030348ef400120800115080011b016621000c,
  0x8002a500b440800c1c5d78005a080032b01300c8040231d2c003e0bafb800f40818ffd00075080500803cbf000bf0800408013d501f7888002080538f002a94801ecd6a680022035b2c00260801fa5000998800c98e480001c0800829026988802635d64400040878e050000fc80183938f4003216106000601cfbe000280805e2b011cd080180802a730ac0e0800608007f700341480262871f80048c1998800060affb4006c080b6470002248016025e1800e6080048102509487f0a83564003e08004e1005e0080460800e091b0414804208000c5059970805408005cb0060a8802420d000003606993c00065cd078003002836800240644a000061ecfe4000808001df008024801008009d904e09c80124d1d80003e0801c2d00745c801c0d8894001e31b6f00008080028d068d80803a08006a3259ecc801a080095f1b2d388036,
  0xd980c002008023a700580c803601dad00058080010f2322c0800808001b1091910804e0801ecb0032548010217d4c001245a050002483da08001a08001cf560bc480460685f8006008005e701588880bc081d9ef000430805a08220670000a48078c7f0ac025e3df79006de0a9e7c0102080335b003110800451d968001208002ef005094801a0800cf1008050800c089e1800220314c40018b9a50400982784a400220943ebd000030801208023bf0023f480080614a4001604f2f00008080060d01f9a080180800a492592b0801c080259d000978809c080016101da00805408235b10012d88056968cbc0034082503700030c804e080052f0800565003e29003c5904f000480825eb50001e0802a08046d301fb54802a08004a95c40d880625aa814009408123dd0005dc803003240c00ea08086b70009a880f661460405de08001cd0ce9f0810c9911e8002c,
  0x1c45c004660147000180800b9301f440804e08039910040ec800e7ed86800302deba800340e82c000380b09f00012c972ec00180800b1b0130f4805a10d88802042e3cc005f20801ef70d05fc800291f088001e0514ac0024411c6400541d7854002e080010108008db0114f1001a15c2a400584a195400028eac68001c080013d0800301010711006c08004c7063768800c01cbc0001403399800060272240066ce234000640803a310622c8800e080880300720480362f2fd00004080010765980880d807eca8005408000ef0800281018cf10014b3be080028080d4dd006078803015c5e800961f6b0c0036068d60003c080025108003e500ea1905f68f670402b00803bad00f774803809d2bc00120d25a800880806601000af8803e055744002a0801ad5000bc8803008038b705d45880224d51c40054,
  0x25a6a0001408206590004488022080050b0049ec81d0080665b01c904800a0809ac30002408060080022323d90080c2a20e3c006408e430d00005481b6569f2800180ec4a8001a0802d610227a4808a080213500187080045bb40800200809241000308803630f7ac0132808ac8021a0c7a6400a207dac00074080293f0338d88052119b8c004e0800d55068bc88072080a3e50082a4806808003290f8c9c80f408423f700008481d481ee4400200807835010c54802a0800ffb037cc08012080166d1769bc80240e1c64001008004491fbdec804208492a30002d0806c17aa68006e080152b06a92481bc30aec4001208043b500082080220800649002c1c8060103efc002c080ff4900083c829a52cc90015428b1f801b00800049080008b0331c90024060000003601bc6c006c080a23100120c808a082501b001098804a080485501006c8070080279d00066c806008002f92c301c80bc,
  0x9273f900002082ee668f7402d0020ca4005808007bb40a3ac802a080109d03b3a0801a0800443003584800408001c1083b5c801a08276fb0002308012081a9570004fc8036081a7470002e08064080204d001398802a080148d0017dc808a93beb000d45db888008808030b905c7d8805a7571640008080c65500171481ec080229d000cbc803a389bc8001a080088300fcac80100817e330000b4800c5f3f04000c08000b3080014b04020d004a080008b08000fb49cfd100700804417000c30835408005bf061db8833e434584011e080002f08003b90a7611000e0802e6f001f1c802a08002830cbba0801c0808c1d0003d8800c2501d0000e78e21c002e10a508001e080c0b500294c80365de1300060459ab0001a09aeac004e092df19000020800c0800a9f0016a881540802c590005a080bc01dff8009008188a50002c8825e0802f7d01cb148016080018dd92060801208025e100fe9480500884ce30000c480a6081345d0006308078,
  0x5ca738060208028130017a48004082f5c0038080244d00677c809608009490d97c08010080008b3394208030126840002608199f3001dec80220800a1f01b6f0802c9a13080052080120d01ef3c80200414ac000c02f7640006664810007c080abd30001988060080122900b928800c08088ed007380803e0760dc001c01d0ac00ec0f8f24001605737800020e6a340070080004f4e353480960801f01001698800e0267c4002208005cb002838848e4156b4002a0898a8300002880180806fcd0003c8806a099084004a329d70001201aac4005a75f038038408000ef0fff7080300800fb500ff50800408002dd02fa48801e04f014001a34ad2800e40849700034080387d0012488080080153d0012888016a6a5a4002a030df800120e61cc00306c911400600622bc001408430400b2080b5bb001f98805c,
  0x917e74035408019810d44cc805c06620c002a124b50003c04d67800b808039230004c8800c0801ae3001b3080120800e09022cd480020800f7f0165088016093283500002480780804f670006fc8014080089b001d2c800608051c10068f8801808020ff152a88803c08045bb01345080880816ee3002c40801a8cca7c000440ef24000202ad00001e28362400b810754406260801835003668800c080018d229f7080120810489000fa4801e2e28b000c4259f3800b00800f17365038815651f71c00c64678f0001c08016930975d8800e0800ef90d7a4c8006024230000403e0e800020801d35003224802808b2e6100005480560805ffb0068d880186541880022080476f005b5c804208009fd0aea508054911c58000608018a7010c44803005748c00480800623005994801808000df56916c808c0669bc005a0801a3f04a690805208234b90001a48294387804001e,
  0x844d430001708186080365300101c803acd23300044071db8019805cc680082028584010436178400640801741004374800c080061700f294808c38a3c400c601be480070080a6bb00d9f8815c0315f000422c08140042080086901f42880020b8adbd000004808408ea84009608046cf0011f080420330f400160800841056dc0807a0801c2b000de4801c08001bb2aa11c816a1060c0046804b6b0006002867000a6c4344c003c0801d7500d17c801201c6680012080013702ea7c80260801d7b000d8880060801ee30b5d8480600d924c00300840a7d00007c808486e71401201a905400600fc9dc000a080059571ae108018231d2000840219a800442d1af000fa643ca400240a981f300000c80382a623c000a01bf3000261b2fd40004807b6400f00800751004224840808162c50000fc8054,
  0x80ade70003bc800609a858003c0801e070858e08040080038b0263a0812663f03c00c80800083095a04809a0849c93000030802641ddcc00760802fed010b788162083312500009c804e025b4803dec478a402a6080044352c350800e0811f8d0001948012080093501abd0801208001191a9bc4805458a53c0012080002f0659008018085b835000070800a08007bb00687c80802b1dd40048080015d1cd4f480187c7114003c17a9f40010cb853c003208001d36a6a0080060800509a4c5f4800408000a308004c101611d0036080007f080009d04b181001408008ef01c358801e321ddc00060f80b000ea08f7e7f00001c802a08002a100638880540801f670556c08012022274009c080221b001364815a14e5f0003808111790001408046c310a40048119f1c003890beac0064081a995000684800c01e654006c127944001a1b777800766f9e34008c0803f0b0057a4811a,
  0x42b2400760502800018080120d209070800608006532e9a6480360801d6304fbd8801e080446501a544805a02fda80026cb9f24056e4e89400002080016102d70c80cc080022304f1cc806408007db02ab1c814008018fd00e1a4801e1f84a0000a0809f430002dc801a705d480040081e5b1000df8802408004070ad1f0821208010bb00462480540801edd166fdc80183783d4000609c238000c042310003002ca5000040fc708003e1e3cbc0010b24bd4002008001c103afe4801c0b520c006c083edef0000548090081bbd700050480c00867cbd000054804206691801d607939c008a0837e5f000248805208004bd0a38cc817602b6b8028e072a34007e0814cd10001308022080064947c85c81d008f5c9300001c80d2080a3a90002d88034080080f736b608096087b640018080016700aca4800208002830800c080520854e6300006c80500800265007874800c,
  0x801cb500306c800c0966cc001e091398000e080095f802edc809a028608005628577c004e08001bb016a60826e0800f4f0051e480325e0de0005808022910023d08288163e60001208007d30042b481ee080038f008ea08042068c84004014da8c00025abbb8000608086f5004bdc801e03d630006662a01c01f208021e5000aa0802208314650000cc802408005ad02c22c811608016db0010e8804603467401920800d814d8c08803c5ebb400032130c5400367ed990002808036d10080a0806e4120b400d0080392f00c39c83da080b49d00337080040801a3f000b8880063efb44003208739bb0000e8800c0841a170000a080ea08000e3011ee4802208009f705479880384af57800ae1ef8bc002208daf8004408003e511f2108028036f60014c081276100024881560801d7d001aec80821d8458005001d4f8009a9cfa8c002c,
  0x809985003a9c801e02b0d8000a0800a6f064d9481a6080e0030001b88066082fe510000a4810002d71400549dc7c40410038404003a082d701000a5080020a9f64003a08eb480044080366d0027d0802e0800ed1008454800608005cf136668805008005291259f880340801951005520823c080017f020fd880d608008bd0354fc80fe0802d4d0072808012355cdc003caa7b5c005e0c91c80026090356b00002c802a08011a5060628807808002ab03452880420c9f2c002204af7000600807c190013b080180199e000aa080bf5f00077c802e06711000506c49900594080035b02009880162cc96400260800e57003af0805ec2e1dc003009d224000c080014b0e736c80120800f0b4c9758803622b63c0006080007108003d70376e1005a081485d000564809808099fb00bce48010557fac000e08011d1005e0080fa08001e708002e702fc3500e6080038b01a44081420800fa100177c8018,
  0x1dd3fc00420920b8002a21858c003e0812931000608806a082687f0000b4802c055864003a08001eb08004e1012bb901222a1c0c00a003782401220c80c000fc17df38000a086665f0001ec804208007cd158b50801237917c00720c9a080060091b7110000188122080233500730c804039237c014c3d4d1c016e080009d186cd081ce08061c701993c822608040db000b58800885d6f80058ce0778007e080bc6f002124802c080529d02078c80100803db501ec548056080193300309880043a5f60004a0803b21004ce4800c0800f0d1162dc80be0803c43000618800c0807dbd00252080309f6b40004e59c79c00680fb72c02089ac08c020ab20d70004a084aba300019c8106b2f890005c08332330001e880340800b9b001410800897c820008e08a41400b0231874010202cea0005e0a716c000808010733a4abc8030,
  0x5776c000c7e3de4004e85b9a00040472fe000500801aa7026d80803a0812f3100300c8068c32cbc0094020f64005001f15402b208000c5038ed081e66817240010080107902e04480120800281237f00804e08008bf011544813ec51e8804a608602770000348006020110001215c74c000a9c9a0800120ad7b40018080011b019854804e5f5c380020080102109ce98801e32b30c00043d36a4007a08000e30800107112331003a43ad84006808072d700149c80b22eccc8000c08151610001b08006da8a3400020c99a0004008030d7010ce08026080006b06961480120f46f000160801b5900135c80bcd24cf400660e0d40009608102fd00128c877408089ff006a5480300800e5d3f9cdc800c08001eb44a28c801c135b040048b7341401203c2ed4003e082fcb10000508028a0d5200054106758001e,
  0x18e5b0001a081333d0014bc8064080446f00e5a480860264c800280836d63000198800c080025f1b0ba080320815b1d0005a480e202bbd800660800f7f00105c806c080a12f00030c828a06eb40007c0849efb0002b880360b7bac000e2c23c0007002e1a0008a081465100057c80200b152c000a1c51f8001a082e49900017c808408018df203024812a50a07802dc080152b002d308056cde88c00365146a80042080118d02effc801807a0d4002a080028112bcf08012081b3e90001b4804e0806e95001810804608108170001a480260314d800a008070c3000a98802a2914a404f40801997000d54802a04d698001c08000ef08002cf0450910002080023308002e301589d007208017330049b880185c8ee8000404c35000300801d3f000e10800c08568430001c8813e0843c5d0001a4820c08f2243000044813034faac0042092760000808005d505daf0806a2c538c0014,
  0x81da610013a4801a08033a101e4f080340800d8501a748803c0f249001a608077ef001e948012c01340004008e8c001d008c966500002080220800d8d753bc480140801543008d9480520800137033690801e08006fb038514806008000e30fdd7c802608002b302f01880a6081d4b9000f9c804e0935a0000608107ab00042c802a14208000021757cc007e080297500ad80805203b844005c01febc045408001371fc2b480bc080da0b003194802acb59d00012046a54001608002650401a0804a0802a8301b28c80469f7d400102212db40122d6fb38001608000e3015e4c80380800e7100c9a4808e0819fd30002408020249700007c0801a2f06751880600484c80032080048b0051dc807808ed55100001c8118080d4050006e4815e0800185009878842408012470f9cc0802c0804f6d00a718807215d5d400281cfbb4004408005f3035df4804834898c002e076ec00018,
  0x4f59ec00cc124d44013608073c900bf288086080071300262c80420800833006b7880c008004c702aa5880e408004cd0069108570094390001609bcf400022b8be0001c08000f17671d8801a4ccf9400640801a7d0410348020080521900bd4c80d6080090500a74080ba08343c000e0801ebb062030801c08030df0012a8801e08006b9005a24808a080683901c4588008097268005208000895312f480260203d800526815dc00c03a958401e6ac60680002238534002808002f900ad34805c08002b329c0a480160aa4000026097be0100001c807e0827d25000188800c742520002a79cc0c00940a4d6c006c0801ddb043a6481b2080050923b7d880a20800a61023e3c8012053c8000609babc0002a080001310a89c81d4024dac01b0728abc004001af64011c12c484002e145650004e0800b930602dc804e08001b7723918802a,
  0x80224b05e224805608009c70022588012080183700d58c80063e76e800d804c868004008224b90006d88050081d5210001a88028080421900eec88048d03518006e343ce4018401f1c400fe10f3180048084487f00008880100802da903dab880300807ea70005888002280b2c00220dbfc00050080aa950063a08012ba6a240046080037731e630803e080640300df94806408035dd00ee8c80126ebcf8002a08302ad0001d48018080269b0238a480200325b40018095c8400120806d390092b0804208000c1080043f01560502ca01b158022c080f5fb001c80807e08000b502424c810e0802923000f188152045d34003c08a86c007608099f10023a081d4081f00d0004f88096084665d0004448006111180003808000e50770b0800a08051490006cc802a02185800080d0d18006c083f48100004080240eef880010075cd800480800a9f13ca888002c16244003c,
  0x133da800c408004ff08ff40826008009770fa18080e208008a5105bc4802c08265f9000284807003990c0038080009501eba4800a07e900006632d9b400f8080018d0354bc80041261a4003008006ad15c66c80666d1790003c62be18006c080cdf1001740801405fd58002e6034ec000c0804a8902d30c8048caa2d4008c90a46c006c01d81c00cc0801ff3005164802408079ab0003ac80400805afb0141b4809c0800107012264805008cc61d000014805a0c0d28023a080c8db000bcc817408046c9001304810008028bb00234c80384c468c00e208007c9607bd8803c080490303435083980801f51029180800cc5ec58003c0a639000ca0596c4002402fe2c002c08059d1000a6c8004020cf400500e27e4006608759e90000c8800a094f5c008a2c39a0007e080080f0c693c822e1878a801f22feb6c001208002b33b82c0801e,
  0x261dcc00061c4120004e080134508554480700f71ac001e08ffe8000c0800e57007e30803e0cb42430000048058027ad4003c080356f003aec800608036bb001b60800c08006fd0730c8802a81542400ba0800989068f40805008001f3065aa0803408000611c35188012083813d0000fc8006d09998001a08082490008fc802283ab10010402b348007c08017a50041d080fe06b884012408001b718c35480ea41b3f8000c7a30a000fe080239500092c802408003a1008854843608008f5004f508006080c3c70001ec801208008292a9480806c084db1500007880b4030fc00080034340005a08028c102bde48042080e0e300416880303da4e800ac43af70000608026290f675c805c08689b90000948006080944f0009808018022390004c080430f00292880aa08196ab0000ec800a283cb000240800c5b002a488042080023b009d44806608166db000288807a048374037e,
  0x81876f000094808e0804d2f016848800e080030500dfe480900e512c00100212f40090080149f03cf9c8006080006d2ed760803608001f300ae3c809208005950ab8f0819c10b73805be0800161076ee480080807b19008c6c80422d4d18001c08cfe5d000030803808e4343000020806a08000299262a4c00e08000a3080015d113b11002e6fb3c400422c367000800823b3f0009d08054b13718001e197d34000a0805e730051a88032511bbc00700800167032a548042080009508004a9039d51000e0800551024a94802e0b0b0800080f45e8008408001bb009b00802808000350485d0802a08026ad0380ac803c080634f001224806e05bd18002a0800de7237af48024c44474001213c418001e082f19b0007848010169584005008058ff004afc81200554bc036c085624900025c8070193d7c000e20d538001e08337df0005fc802809381c01860802e1f0004e080260224440354,
  0x8000b308008530177e1002408017c90146188030d73968007c0447c00062081f83b0001f4810e08006df06a22080460801e71006504805a0802fcf021de0802a3e03f400060474c0006e08196d3001a14800a0348900068080031302c180814a5325bc03f410000e32a113480b008251401f20804b0d0009408016080188f0039e48002080006503751081246250c80036080426101cf1480240800b51b18e1480300330fc002608c80ad000028807608474830000848054080521f0020348006080ff2b005088802c0834b0001215c14c000a19ce1801d622c34c00c015364c007608011690058208086080076103dafc82520800c2f0024b08262127eb401d606cf80000608036b900d27c802e08000d308000e34f2c49000e08008e10118548006080065b16a990800404abf8001e08014bd01fb3c8006080a86d0001e08014080002b08003fb1557e900400801c1900658880326457f4000440dcdc00a4,
  0x80071f152e6c82e226b00002c80813ab7000ff08068021c20016209d4bc027c0815e3b0001b4801c08021dd06a2248024c5c06400361e10980024125af0000208047ed00b50480180801d99004f94805808000650800977026935004208001fd0bd8e8805a47319c000c080006d080017b05c635000208073e5001f28800a0815ac3001f5c80840826c930001bc80420802cdb01baf880020801343000fbc800c080337f00151c803a03b9b80024080004908002c5165c01003c08004c10076c8802a085bf6f0001a4808a01b960015008000bf06a080801a0805093000d348012080534500e5e880280bc0b8002c08033f1001880807e64edfc00e20801e8908154080120aa02d500000c82b208ba20b0000488524149cf0002208024c501574480240c42e400382165d40012034b10005808128a10005a0805c081d0030009c88012c213d4000c0800e2f00b14c80120800c5f05b6a8801e0526fc000a0800515094188802c,
  0x203e5c00380349240040a2281400060802fdd064ff8806e0802abb004b1c80361fb1a0002401d738004e08006cd06e67480100801a7b000e04801408001e701638480460801c33002e0880740eb300004208127b7003fd4801e08009ad2d26c08012080169701f02480423c6968001808002f500de688004080011b0fcd20800caf690800300800b9900d968822803d0980032087dfb100014c804208008c3056450803c0801459071f9880180801e4d002f7880120801f91079034804208020470077e08036151a540010080257305199c801e08034d303c58881040800fbb44225080900805a2f00f1f08106827334009201b940029e080803f000b7c802c080217d007154800a09388e7000018803808003df004768801201aa3400ac0800d0f67b54c806c1da7ec0032080049d02d0d080040800c2f001998801e081ec3100093c804e028f500002125974005a07b9280088332cb80002,
  0x84016f00045c800202336000180800c61868790800c08004190938c880a008000950e49a8800c080c461000600810e0803b5306da1c801a238bd0045c080042d02e08880120e051c000608006411f3748801808008bd0d27b8801c169fe000360800ae501bb04809c08006079c91a480a8080014b080021d00e3c5000608869c300006080240ab9780014080d6870041f0807808032f300320080ea3667f4003c7943b400c408000e923c814800e08042230003b08346084f039000144801e0802d070006d88024080004f080018d17b501001e09e3ae100000c801e08016af000ee8803e33269c002a0800cc7004928801c08023f9098580804e2296d400181cddb4001402698c002e080283f0007b0809008000e3034410803008110830000f0803ed75724002408055f300209c81780ba804012623049000ae08036f7056d54813e080041b01e70880265525a400fa080458f02f0b8800e08011fb048c1480300802e1f001aa4801c,
  0x81c9e7000b94801a7a1ef8000c0817cdd00013080a80802ac50424a0836008005fb00886080780800251006050802416ded80034081a8f700030080061f4e1400de08002336893b88012081975f00249c807e0806521007248819411cef000be08003ad0172ec80140be8e91000004802808009070040a480600807de90004148090080a5c50013d4802a022218005c080026b0b6410803a6e8b9c00720800a8b00256880c80a3c77300000881688ebbc8004c08000c5c01d4080360321e4001e0801fe1000948809e04681c026e08076b700030080fe080038b00d6548084412cc400787bd1bc00162e7820009808014e3196c10802401f79800c008046250003b8805a082d121000124802ea3a6e800c00800ab5008598803008a44a9000018801a080c3670015d4800a35301000363a851c0038cce4f400ee2ac31802a00802c5902d1c8801abe9a74003c0800f7f00715c8034,
  0xc9890800fc0800d85022d308270080150501a4b080d05946300230923bd0012085291000d6080007f080009d4e33e5007208059bd004140802a3c2db4003603bb8000060804273003b4c801208016250068708018080517901f920800ccb2ba8001a08000838b13d4801208004c1007f9080220804549023acc80240800a63001dac80ba1dad50004e0800fe90027fc801e08051a7000d68802424b190003e08001250aafb4807808177010003d48186517a980084020a10004208000fb03ed4480b408075d101225c801608004ffd94ce8806c081f58500102080740806a07001238803008012cd1feb0880e8080224b0006a880c801b8d800760285e400de0833fad00015082ba38d82400d0080eb9d00012c800e092da00010080021d00ac80800c0704e800200800503010418803a028044000c080035f091f448080086447d000194800a179568001a080028306bcb4805478c2d401d8,
  0x821a3f00039480820803df301b9d8800608081c70017ac8048080c0bb006da4808408bf4c500009c802608d788000c080003b1f940080242deb78004008005d144a9d880066c456c002a080c99d002118802003a2380042080220913d0bc805a8b7720003a08145210003548098080d43b006d24801e058e800162080033701c49c80880b5f2c0192c1ccc803140803fe9001d608082104d0c012c0801a110cb64c819e27400800c61b25bc008a080df1f0043f88050080127d00e128802a080103d4c2014804208002692182d0800a09ebbc00140800ffd015ca48034025a1c001e08000d340a79080081d9a40001e08025f700361c809a0800bf504f5f08020097535d0000108096080059302b6e4800608001b705ab18800c0a09400042080a535001b7c8028423bf400020804fcf0237f880046949e0000873b5b0001013f8f00056025bdc01bc0ae46c00d2,
  0x993cc002608003fb009728804608018eb0082ec803603d3e0000608003f1039bf480021036f0001808001c1080023b02552100b408036bb002db8806c09225d5000020806a02a0b4002a260fe804b008001fd0316c880660800fb5057e4c8336080004f06ace0801808075d9000330802c08012293a5038803c08027d10258e080160801fff0172bc80120b7ab000060838189000114802a114810003ec8654c004ed101c8000c0801c33019e8080060800be10090dc8096081dd5f000cb880540be76000240dcd78000c717dc000d02a59a000320863d400220801ecb000768801214454c00500801c3d0414c480ca563ca0005c0813f2b0000e88054092bc0003ca791880052080359b001cd480da01dbd0019c0811c23000f7882a80800611004c18839608082b10045048010040794001eb73c600060080139f04236080180357900024023f28000e,
  0x6b6df4001c080001f080011b17c3dd0036ce21d0000813600000840800565025d1880f62ba04403c61c8980018c3c27880034034e00018208000ef03ba7c804008004552d450c808a091578017408003c703708080785f391000060b4984003e0800241017908802202d36c000e483098004254d67c0006089dc7b0000c880280b4bb8002c5af95000360805d050003c480480aab0400400800935cc37d48038080009d04b80c80040804ee9002dfc800e0800f43011de08016b14a04000e12c518002890a1b8005a383a3c014a0803653008580877403b1a8006601983c000608012df186b408008035cb0004208752890000c48012043bf8005a08001cf344a5c804c08013df006a5c80380801d5304859c80100800f0b00f6548002080862f00404880580d8e28004a080703900032c8012080c2cf001ac080e20289a4000c,
  0x808f2300229c805a116cf000520802e3f000d14806276e5a8002a03fcc402e68c8b7800e46890a000921a699c00a208045c70003e880400805fc5003288801802689800b608009237835fc80961443d00018080534100074080d20944e9b0000348060080003d080011b4ca325007008004d500621c8218084dae50000bc80f6215da000120800905559994802808072670038c4804208004bd7b7e788042080132d1a9c7c8060080068520709c801e255fa8005a9176ac00448a75ac001808389f30001ac80880c7824039e028070030a080037105976c802a080575f001398807208005bf00510c81140803fcd0018e480080bf1571000004803a08003cb869a4880262e13bc0052080baa300106880b41a496000aa08002a101769c801208ab68000a08004ff4f4634802c02139400584d60ac001408b4fc000c0805053001ba4800a0800a931b943880500f55180012,
  0x4569800340593d0019e7f0e3c00140dd65c003a0e5b480014463ab0000c083260f000098801c082a40005608013ed04c76c802a080051730124080840800ed100c658803408016eb000c90802408008db002418801e080e351000384800e08005c9252d108010024f90002c08d05800fa05e554001e084a2f30001c88074080066503c32080dc087f3090000788200080010d08001bb026f3903a201cfcc01f00806c19000b64801e0880f230000a8801a8ec804001e0800fbb0bf3a8801c0809ded001ce0801e08b69050000248026089e1e3000028804e06e60c004c0e250c000602f8c8001808024c5037e78802c080201d005930800a02ffdc001e0818041000fc0803c057768004208000b50da97c801e89da38009cc3ef10009616bb4c006e082d4bd0000c88016c7d1e4002636f5b0003a081dabb00090c8006080402500039080120814287000c248044,
  0x80031d1059b0801c0246780012080094903537c80bc0802d490021c4807841a214000c09242af000014803c5ee0ac001208011ab00e5488028080044f0f5088800608006fb02f3c4804a0508a80084080028300c260801c3e26380032934654000a081bb590014d08050080180701baf0802e13265400c6466a28018619a9f4005c11a64c001e30c4e8000608915c0048080144506db5c80b4d373bc004e0437d80334080003b080015b2fefe102940806997000528800208083e900046c800c08010f1221d7480042b4c1c0006080e1f7005448808658795c00420800971c5793880360800c0701cf6c801008020b90108b480f043323c00c60802b310006c080080800097827030801c0800067040d88801a0804205015bd48060080a40f000514801c08024df0041c4835c0811cbd0004e4800c08094e70002bc800c0820eb70001248046324e58003208013c3002fd4806a080e95f0017a083d4,
  0x5614c01e05fce8402b60800cfb02fe80801e130824003c08008db0179648006080010f08001f304ee41001a0801951001a2c804608051f5001e008014033fb80016029e740012080509f000348807a08064f9006f6480dc07e29400f80bd5ec000a07339800a8326c2800060801763003684805a080082300a0f880320811b6f0000ec802208002dd0af1a080740d1078008a0a783400b413474c00120805e1b000e3884a4095d2df00001081360801ac9028f4480600801d7d0052d480120a0e000078086c871000030804e08008dd1823c4802c080dbc7000764800a8a8058000801f348001253f05c00120492b000540809c110001d880300d80b801ea0887b2f0000b480a40857f7d0000448024080026b0b22dc80040800059080008357fb050042123018008a0801fe1001ca4805408311fb0007a4810213d7d800cc0808495000ea084686099f000120801e1705fb2c800e,
  0x277180000c02300800160ca89c00240806dc300120c803c2d0474002a08003d7011478805c0949f0009a0732fc00720a11180030199128002a080028d08004ff010e6d007408596f90000f481e459c8a400260801cf90bbc8880300805fe7000598806011a268002803feb8005691fe4c0076080010d283920804204f2b400080800d1f00182c811e080dd69000750829009c550022e0803a310011ec80be08117ef0003a880061246ec00f00801b37018c3c805a133038003c0800d01002f40809813c63000480d580000c694bd6c004008000a7bc093480420800833048d50803c08041ab027768805ab90a3c0002c5ee40002a080010f080015d22372d004e17df1000120801247012124802808000df6cea6c804a07a5b80196080016f00bf7c80023251a8000a0d6944004e05c508000808001f300ddd880be08006c50034ec8218,
  0x8093ef006180800c080073700256880060800805d27b9c809208272e10000988012080b3ed000854801208d668d0000508058080259704a34080e00802209003f80821004286000b208150e3000b1c80c008001fd00774c815e080723b0017c0807c08354af0007988014526ba000120801ba700383c801c05337c002a0800a7500aa70800808002a50984e0803408013d900c1688050281d980336123f94015c093c94001c0800209080023b00bcad0066080001d860d9080560b328400467c7d18004a10bf7400640738b4000c08013493c762c806208002f905f740804c080357d0006a8801a083d4b3000284803663a778006408017410098408188080208900e15080540802a6d000a48802808000bf071358804e03504c0030770b14024208021af008918803c08001332e124080181283f0000a080156b00399c800210e63800820800a9f702f6c8030487b6c0014080247f00100c827402af6c0302,
  0x80ede3000580806008037750016c0802e1721dc002408092c3010a7c801409149c005403b4440076089d60000608068d7000c54803c3a9e84005a08005bf00634880fe0c070400580801d1b000a8c881608000c10170708018080c51d00042080c6cd776c00482a51240012c1e360000801e7d0002a4c844c001280b0880064080010185e7b0803c02bdb8001401b2b000340824b690003a8800208000e908001b1130b2d0006029ab8001c08000c7011dc080500833547000160807c0e1b58004408005930d75a0808a524404004008001390afbfc803ec2479000ae38796401c208008a51505308130080026500c390823008019fd007bd0841226c6ac004e082913d000150800c080006d080011b0ee669002408003295c2290801403a6d8001c08000df080017f020731006625dab4000c050f1c003e0ab5b0000a08041bd00054c806e0807e4700d2e08010,
  0x800685002c10825208006ad03ac2c800808039a700337481721c70e802280805a2f01bca8818c080009d04b0f08026b0a8a400060820bc9000878802408008ef01b8f0800a08045f7003d2c80300442a4000e0800cf1028ba0801e0425b40030080955d0029a48012040120003408023c5000ac8800e0829255000274807808f4fc700001c809ac807d8020a080047f00549c832a0800851003cf0808c080083f04652880de080fa51002584804608000830fe8b0c014080091d30e188800608038d7005b6c801e8260000064080051b01a8c880b6160f1c017e08006cd03f2708008020440006c08008ad10ee08806408000b308000d31b9f61000e08006550c116c802e08064db004f088042080b111007adc800e0800029632af8801608209cf0002948054080705100399c801808004e1080089f003ec50344063b44013c080009d08c1548134083949d0002b481e408016eb01dacc802a0800035087d80800e02179c000c0800c5f001bbc800c081fa6b000c14805a,
  0x18d404033203ce80002e0804a8701e4a4804a2b67b00040081012d00021083127d8ecc001e0845a43000450829008072d9003170802226bfd40038081ba3d0004fc801208009350028b8803a08000670c932480080807bfd01939c8036081394f000f38816808063f5017f78800c08051f7000a608046036a140014080521302ec6c801008001f3162a748026080037700cac080360800133092b84800a08003d1003cc0802608150c1000884805408019970047e480ee081da7d000630806e08000a703df3480ca040e00033c0800d2b00b118803875a118000608018df00457c807c08009eb00240c800e08002930082b880100800ae700bbc8800202812c002a086a3250000808166083d4b70001a48036080065b0a47d882884944a80098119458002201ebc400200806341016f1c8156288ed800b2218a5400020a46b0003002ff3000220800abd026e14800e0878d190000d0801e1ec8cc0052,
  0xa13e98000819797800469967bc002a0d8798007a080089f052dbc803abe7580003c080134502767880321054dc01805beacc000608000670800161280e390022080566b000cb480500807d3300abd4804c1546a400840800b2d0065dc800204e730002208006d3007b3c809608001b700efa0800c080115f013e4880020833a0d000074808e9e8ea8003805322800c008000ad080034706203904f60564cc01e2080038b03363882740821a0002008000d3034de0804008140e90001208038080276b0334d0802208068d1004824802a08016130e56c88018080078d00c978801a0800b1b0822448058c23f6400240800c31002d24802c080329f0085f480360d2f68001e080864100dc6c80b42291fc004802376400fa0802f05002eb0800e08050ed003cd4801058071c00080808ab5000764804604735800240800599153db0801408008f9017218802ed5feac000e08005cb0768108016,
  0x8005cb012e4080501bff2000e208007b500549c802a08001f70074888032082e5a30005bc803c08077210016dc802e0800a13072d50805a08014bd0027e4800e08068ff00a700804e08006d3002224800c331b2c008804364400ae08001cd1a502080083e8370009002a1f00036080f6530006ac806017cd040010063f9c001e0803b5f0062e88098082bf810002d8801c080014b0120c080c844273004e4080410b0526f881f208023630624e480020801b73000e80803c08005bf0e7a28802451b0c0000c08002592fed388064080319100a6e08018297b7000360804c7f00c27c80060a3e7800320931e40010080247900362480680803b2100149c807c01ae44001e0439500020080474b000730800a04b564005c3317d400821000025075ea080380812ff50008b0804208017230815b4803c9a5f6405c8733d64003002b2e4009e08075f500093880cc566270004c,
  0x346fc0007045f360001408004a92de978821008003cb36fbc8804008003c720ea288006080f59900459c80a208001f30952f8815c21b3d0004e080664d004adc80de08000c1080040702857901d608002e304969c81d47e161c002a027dd0002202eca4004208481c30004388032095ca4003025ff4c0010086ccd90000548042a1856001225881e4003c36a5c400580800c6d005304801a34a0c000a86c5270001c88b73800145c19d00016081f78700018c8012081411f000b4080180800fef2b9b30804e080529300615c80b008d3e1100001c800c08005030acae480c60800089080018d165a110046080027702109c807206c600004808f71bf0000308018080003b0c87c08038080020b007150807c0800f43041598847a05ff04019a0807e29002ed081ea608dfc004a17ca980034080041900df20801e081e6970017348002081624900026080060718c400060800e4b00aa988064,
  0x2545c02760dc04001fe01a06c00040800ab55f5bb48014188c8c00b8080204d0011648002079fa0009422f098003c08006ad008880803c080009d017a18803206a46c002808008ef244bfc80380800ae744732c800412ad1c0044080075100f6f480780a06cf3000014800a0802717000e10800c0ad35800de997ddc004e0800f31027c608006080a9930001bc8006080ede5001fc8800608008151755fc802a0800cb300f2888014080004f08000e90b86c10046080229d007e0c80f20da71000be295d94060e081dae9000568825e080823100238c802a08000a3080014b330a290070080544100da8880121f1fac002408001c9076f148036080023b016770c01e08030c700360c803e08024fb0425f880cc08536000220800a3d003564800608025f703e0108002080062f075cc4801e0800a750e4bb0800a51ae3c0012081cd830001f8800e08001b74811b4802e0806d9900e3a0800c0800f0d000f7880e40800cb90657008020,
  0x2080bc00b0080049d46c304800629a838022602f6ac04a607a26000122f2064007c11ceec000208022ed02b180800a08271a90000e4802408001cd14b11c801e0307c8004a16fe4c03060800d792efe9881001d13a8000808000d3256af880160804ce100048c80080808411001a24804c0801c45025a4c80063f93d800320b33fc00b408000e308001f3013e8d004008173ed00150c800e09d2f67000010806a501b640074080055d080071f002b25011203207001880776000102092d0400a05a8f9401b0080037738bc74802608006834cc970800604235c003657666800600d011800e4080081554c5f08028080384b0101408044020c38002ad7a6bc00ca0800061080019104f59100680801b25012b8080340839bd700025880120800b51008ab48042248d90009208eb58b0000148388080188500186c8018082c98300006c80020801ca3001e28803408029e90017a0807a,
  0x801e2f02ff0084d201debc017c08f794001e0800737025c7880160f2a6c007208000b30529088026ae951400340404f4001208004550084c080629036ac000a20d528003003c648006ec82aa4001008010f318474c80060f780000a40dda2800600677c80004129e7000f808000ef07b400812c0800373016868808407fde00006034684000a080033d0bbf80803c1e6018004808006d3020cb88096080090525c974802aade0c8018606b52c00da0824bf50003c88148247cc8033e0889ce1000104803408002b3cd5c9c80021afb4000181a8fd0000a0843f390003e48036045f30014c080fbc5004478816e0820f5f00076c807c080048b0d239c807204be40001e080031303954c8002080386f0039808028080139d0031b0804802fd6000060800577064be4800e0830ae700015880460800db702891480200b6adc0004,
  0x82ddc3000258800c08041f9006b7080020801ad50ac1e48054080135d00172c802205af6000a8080266500465080800802755003af0802208211a900053480e4080114700542480020f70000016378834004e1724b805163974c4002627274003ca0800223390924804e08030fb02139080540d5288000e05416c00060df9c0000a0584f4000e080349d0151108024054ba8004002c2080032b7ee4c001614944800448f9270002a0809a5500141480460cea9000320800fd1005f8c803c0cc31c0018d86ac4006a0805c2f009ab0805a028bcc006e0804393036e208034080acd900079880200800a63004fe880421cad04000a08053990010e080c04d26e000480809caf006cf0801406bac8004e080008b08000ad01ca2d011e591330000c5378e8002608000e3040da48048080025f06ddbc812608023dd0069d0815408556870000d88014,
  0x8000b508001df0606cd005c04345401363ded200198080110b00237083080251600040485ca00014083e3cf0000588084080156b038ef080040803c4f000a98801808108c700013880140800bcb00ed708022080074b00348c8056080364f014fe0804608009350095ac8006080824f0003d880600800cb5001248811c02cb10001c05848800240b6070000e08049b50007fc8030080170900c47c80b420e5a4000a080650b00034881563a4e8c00143c7994004cc552cc007e2a09f000261fa54c000c0800a7b03eccc8072275d28000a0803c17000f24805c08327dd0001048016080084106f1b080200940ccf00001086d2080485900161c80c608001af08001f7097b41000a0800f31019914804808019a901f6bc814a08015f700d368800e01f18401020801ad7001f78807e080055d0127f4801e49ba30000639043c004608001a30b6e08807808007cd018fa8802648410c002e08085eb014580800c,
  0x80095f00458480420c8af00078080006508000970848a100020800409062ce48024211f64000608057a101c808803c0802735015e30801e080591b01b76480100800359067d04803208063d90059b0804803dc40003a861c6c00084b0f0400600671140012080cf19006a8882e60801d89028a048012080385300097880083842a800360ff02c002e08011a5006f908018220e6000f808005ad003850808275672c00380f43040084080a3a9000424830c0808ff90021ac805208030a90030188002353e7c007c14fa54005c08011a700544c803434565400446869ec008e08001c101bd988006080385f00158480360801fd31692008078093510006e367a8c0024080035900695c801e08025cf00331080160815d2b00290480c628792800ceae01e4008a0e97880138059a58002e08001a500b0f4801e340440000c08006df01b8b8800c08023530095d08126,
  0x806737007bb880160800a490121ec80a80204b403c008000ef01856482ee08017c9031b908084080e819000168801e03cb7c00146533e4008a08105e300025080540800ac100c17880d8080221b008c98801006f408000870bf08007613284c0026087279d000070802a34bee4005e08001eb00c9c0807e67f41c00320800685021ca0803a0e14bc00860de860001208425f50001cc801c4b3f9c000e080f5db0001d880600812fe50009588072a4e7e40010080164f0293f4800c0800e35045894803e080e42b000470806c0800089399ce8800a03843c007808016e50dc53c803c080002b0e739c810e0800cf725f62080140802b7b00b428800a162204009e0801e8f001d08802408036000600800469008a20800a08034a502b494802008038ff00e50c800c334b74001048bdcc0002080384701d95080609021b00048080028d006f40861c0a88880018081a93f0000d88042,
  0x2461400602ccb6c0054080025f898bdc809a080071f00a6088036081360700336c800c08032150005ac81c20805fe700fd8082a8740710003608003d70152ec800a0800cbb05c9d0802a08011d700189c816208000610997f8806e08016d90025ac801202d9580024081fc4f000070801e0801a3502bdbc801e0800b9900bb28800c08002230346c0802808000ad334b90800c080170f0060a8803c0800b230058e0804237b8ac00b40a6880500000c80141b1ef4002e01eb7000b062c0f000660800377008924813e77814802a6086e7e3000164837e08113db000e8081920800e8f004ff480040801d7511a53480022f8370003411c3e8002608031a9015af4801c08006d900278480320800035346100810e06e5e40034091e2400120800e2700ae788054080491f0009f0801404f1a8000a08006851ae0ec8084059cac001e08000894c1c7080123e4b4c000608157a9000c00803c0fba780050,
  0x801069089208806e0bf44400048407d4009008e6740050153d24052e0800f47001d4880101c9218000808af147000068800a080074561410c80c001bd5c017a0807895018d2082542bdd0800060b263400580808eeb00e304807e1839c0001e0800df35994b480540804e9b000cb48008aa1004000c080492b00598c8010080047f4092248006080a70f007278800608002930cd53c804a0fe8e800180f3938003c0800fe9076040800c0800805087e38801e39d7bc006c08001fd178a5c80100800347032d2480b418524401b205a5d8038a08004cf04556c802e087177f000078802c0800923060a6080045fecc8003c08000e9ca7b20802a08006a304572c80b60805aa1001120807822e710006c03c2a800c60833d9f00014c80a00800f590055d4830e098170000c0802c17014e78803a02925c000c098994003008000a73a0584808a0803e57004c98801a,
  0x8000bf24852c803c12d4940006080247d00dd40800e08067850005a480361097780066088d5b70000dc802a080035f126cf885880ba99800220800293009fe480f20800283042da080180800a93006f50800c01d588000a09969c002a956d90004e080222b03fe1c8014080529d01a324807c04ff14002639c578002e066714001e080285d00ebb0802a0801597027ccc803c043ecc003c080014b01a25c813a16143800780804a390034b880a009237010000488032080adc300032c803a0800f170ffe70801208066c50241448062085ee5b0000e880284d239803480806467000648810a734294014809db65d00000c82cc086566f0001c4803618f220000a081125d0000e480080801d5d000fdc801c0800aab4aa84c803809110c010c0804f2d00216c806e0801c4f196d20803008003df04bdc0801c2362c8000ca6f770001e080b7050006cc80140811365002e048064080010f080016f0a3f5d0036,
  0x80552700b70c832a0800551002aa880ae08002570ebd94824c080358d00600c82061ac818007c08001cd4ddb7080503092300004080e5a30063a8801aa66f5400120808d0004c0814dcd0004c8806808031d5001f88808808009a9739ed88002623cfc00cc0800aab2e9f6c81022edf08008e080042d091c8c8026080040758df5080100802a8300963080180872f23000060802015a7600082b49e0400602c561400c224d0b80010029478022a08004bd003e1480ee0800b8d00487884580c91b8000608614110000dc8070080739300cdec801408001fd03f5e48094080637d000d5c800216aca8001c080194518cae081020342e40032025b08004021a608002a080115f03e42480e0347864002208034f1014520803001f68000304d74e0004a01f7e4000c01b8bc0180748cc4032e0fece80008080006546b478800a0851fd900003c8018,
  0x105348001808045770067388030b20278000208024a1002974800ab735a0001205256c00d4029efc00340801db7077034808612a6a000280802987000db080cc0ecc280128080302903d58884ba0800b7b004f8c807e0800f59004908804205eefc0002080850d00fdd080340803e41014388810a080048105f30c800a0800257afc6208008d78090001e6a30ac02dc94f55c00484cfde4003c0844e37000094809401ba44003c0800abd04ccd480020803c85002e30802a087d9c300013c800a0802405003d388072083048d0000548036082b7c50006a8805c21d5800028080024b0f3ab08006080004f080018d1681a500140805d55001004806401b774002c08903cd00005c804c0801b3b00111c800e05627800460829f9300093c803208048f7002f9880781667d8003a08006a3003864803843fc54004608000490396d88060080096b042678805a1f3a7c003843c27c00dc,
  0x869d0d00004c802e08003fd0bac48801426471000180802717025dc0801206dfe40282080d7110002d880100802c87023c58804808061130002888042080413302b6a4805a080078b0e4bd0802402bc38002c0822cd30000b0810808003290a3a00826408000b508002e305739900040814539002b508060082b11d000270804e081d2cf000b94800c31a60400b41cbb7c02540f1cfc00e41006c400c001f8ec004005cf04000e27ff68003408001cd0113a0802a14883c0066080157d022bc08024442488000c080654d0008a080060809b2f0073bc80205dfee4005e2cae28008c7bf040001e01ae1c00180e143c000a086aca50000c080180a65f0008a0800313008f348212994d78017408075d100025080c00802359003e5082c40801c2b00375880d81ef448023e09f578500000c801408006b9761b94800c0803d85004f7c803c050234000485b354005a,
  0x6f3fc0012080051503f0788012080be7f00558c803214adc0003401cb48001e08004eb00c00c80140434b400460800283019a8880060802e5b06681c800208081590004d8803604b43c004c198e1c001e08114d3004218802a14856c00f0080023901eb4c803e08069e50218c8800630da54003658f7b000360800151158014807008007bb0707c48014080027703378480c052004c0028080bd67000444805a0810d27003d38804e080038f04185c81020800241080047f012fa9045c130b6000260800fd9025c0c80120f5c3000f008001b7012d9080a20802327105d8480c47890fc005a0800d69015b7080cc080001f359ef8803006f798005a085c84900003c804e0808fad00244880ae0ad57400920b5248f00000880de08028d506cb9c808a9d5ba8001e080341b00bd8c80420802b8d0061d88024080768500f050800ca5c99800464b4f5c015201a1f803709d9338004a,
  0x80061f14be3880d203a63c001208016130016d080a802aa4000240802e1f00c208804c08013070578a080440b09180018087982f000188800c080010d38fa1080400800335041f10800e45f1cc0006656f68004848fc8800300801505079a9880660800f4f0150a4801c080154900beec80187be754001208006cddb8b208012080026941a39c801e7b4740002cd9fd48002a9d2e9c0010080163d1472c480620859e97000290802805f9a0006e296c540018081167d002c3c80300800b3f02f3b4805a08001d3007e408004409788006008029230a88b880080a687f90000088036080221b0ac04c80060620900034080277305665880e408000ad08000df0a83c1003e080bd590012ac8094080058102c2d48020081074008462da94001c080023b0168b4883c04d6e400060800985004d78806c0805a7f00044080a6080020b009354804808050830003fc815206064000407935c0002a,
  0x805d6500087880300805c0f0010588010a9e5b8002408036e3002310800608000670a54ec805a3e9e5000089ddae0001e08020c3001204802808164750002ac801e08046c90084488090d5d698010436d250000a080062b4d9124808401cc44004aa14b80001608002e31a8b3c8014030944001273ef5800360804c2d00059c802401a54c008806024c001a02b57001de0814e8b0024b481c203a0b0038603eb0c0084a128ac02fe081573d000240806e0239b400180c20f4d00000480160847a170000a8801a08a5fc001c08281ab000714802a0bb1e80002054b0c000602d1280024080d70b0019d0801008023ad0b775080020b8e8c002834ef6c005c02a85c000a089f631000030803c1eaf3800aa17c59c002e0828b7d00007880a20338dc05ac08007f700333c803c0af374018c1000025a5e04c8002,
  0x8019b1000940817408006a3003bf880280949557000018803c13ca70001a080280d00611c803408976c003c0800469020c3480242d7ca4000608002870059b880306f1f68003e08c92bd00002c80420800971bdf128803c01abd000e808006f1039f0081e2337bd400ba089a67f00002880e80800097080010103e62901a0024898006a08016eb07908c813e9a9b18006c320190018008041e7001710817c0811237005228803a080d4e100027c80320807af90016c0801c080202d0137b8800e22ca14006005f8fc005a0800119021728804e1df134001e0801ef7004520800404dad8001e08000ef24312c800c08206f300062480c2396f400046080056501952480aa0801421112be0807e080be9300038c80309cb7ac0070080069d02892c80749b704401b017adb400580807dcb008a0c80800429ec052018108c00ea049ed8017a08018d9007a0480aa9a1bf0000c,
  0x4203c001a08110bd000be080b408992b100002880a011cbc801340801169010ab080040808335004668808408000c114058080720800e59003eac807e372d20000e080a9eb0018d4800c081068b0000dc80040802eb100acd480da092f523000010803415cb28006201f12c00c0084fb290000d480180e3cd400045933c4005c089ee6300005c80c401be0402c61de70000be080057706c624802a0801567007a1081a40ae708015e08838f700001c80480c87d40054061574000a0802f81007f2080207f31e00054061c18001c0edcc00020039c80005e04e294006e021208004608001371cf164805a08004ff00ae188074084905b000040803a69a044006601a880000805bbb0003a080aefd0038f4808a8866c8001e0804e8500f11480ec080b9030005fc81d22a03f0013a0830e0900005c82440800eb10c5bec80080806467011b6c82b2,
  0x754b000180800851910020808a08002bd24a284804e0273f0000e2e77ec00600806c730028ac80102a78840014080235300110c80400801223008c04800e0804aef00b35080125fa064030c0802fd100d73c852c08005271e86f480149e7194000a080e5450004e0800896eb7000120803a6d00071c806c51f59c002a08354000466084fc003e01dff8010e08001a50205548028080035b01527c804208034a5000b2880840297c000841d69b800e402ab700026034a24000c09a5dc50000148016080357d000ea0800608297a1000174805404fd04003008040a301a07c800c081ca7100059480060816a89000138802ab5a52c00080802c4100197c8042522bc001f20416840064080b0b100066c84ac2f430400160806c5f008f70800c0c7db8004e01f284002a5ba71800300804c07009ee8808c033ef000283878400036,
  0x2bcfd800c0a4477800700925d350000188012080055d1fd574802a08036d1050fd080120800a97029964801408019450141a4801c0808a7700054c800c080146b2533d480e408001b7028ddc8164080177700fac4840202daa003ac080026900fac88018080297501c7e880140d3190004e0800097080056501bf1500ac08043b5003ce4802c1707ac00520800049080004f159f01003c2fcf880026100003d2bb5fc801e0a8a00001808166bd000310804c0801b2f000858800e093874000c0800fe90014cc801008003130fcbac8018039cb400360800239080038f02e399005408000350542a0800632ac540162080184d00ba3080080d37c00156466904004e08210850002a8842402f2b0000e08010af007ec480100800c2535109c800c68f09400664de710016e0801471004b3c816a08008e1001a6080100800de7002ac0803607589400324ee1d0002e08010a3060f9c807a080014b1c4c608084085254100038880c4,
  0x80d7cb003bdc800c08000b30800161046f8d0002457f70002e08007c3004bfc800208a2f0005217e6140032080486b00038883480b2b07500000881c0080c77f0038b8804a522ae4004208005573e40e080b808015b5000b1080ba17091c02a2aa88e800d00804369004ba880260800b5100b8c4801608003e50fc66080080ac67000480806295001300801205e72c005403895c00227f9dd0012602d6b4003c2eb9b4002608001cf822260801208071f501396480400c3ad4002408047b1006bc4807e08020ab0766f8807290f87c00140800eef0cbc748024080016f080030503bc8500540800bb91d73bc8016080004708000b50d7551035408000c108002e7056f29011015faa8014419ce80033009b3085000020804002a960002a02871c003008096d100027c803808006853bd944801e283240002e0800a310ae894800c0803e6500063c8020080006d0a5cd480180824b870011d4804c1c4334000e,
  0x8502db000060800c1e1c08003c06b370000e3c34cc00601444b4005a0800edb02ac8080a80839209000110804603ad3400064faaa8001e0803c7100096c806608001a312c870800c080319104f0988038080120d079e988036082905d0000ec809c0aa9e40042081352f0027e08010134340006e08002ab0a5e74806c080173300287c807c080029300e544807805b88403c62701380456087178500011480320818197001fa8800608000a341afec801c08023a7007b6c8038299a04009601c0b8000c08017bf01be9080048d4d280026081165f003b0c80066661900036080139f009514804c3bc904005c086aec700008c8022963d50003208187d90000c480283023c40006080a51100af508026080401b003d94800c080016f34c5ec807608000493ab2a0801a075a54006408141d90001d48038097cfc0018080856f001474801e41a92800240809881003700803a,
  0x8021a10035748010080142f005e8c807a080219513e8e08018080cd090003d0802e084c8d90001a4801e0802681000708800808015410118888084655f4000e80805d4100cdb0810ac4bfa400c412b334003c08003d14299b480720d0758005c01bbc003520dd694020c08cdc401c20447800076080069d07f14c8026080148d005c0880480802b3d054aa8801e711a0c001204a5d8000408009231668f0801e6e21f40008080a5c10001fc80640801e6d00b82c805a080266f003978804408002812729008034080094f00d9c880785d4b78005a296e5c001e7f79580080538a6800700d0ab8008c766cc00010084a90b000060800c2a6a98001808000ef080033701bdf9006219f6b40010080014b0316748072091bf001a6609c0403160823f5d0001c880569484b40058080cf1900048c802007c934016612a83000980cd2800070,
  0x378b00007c08021fb103c0880140894d4700002080a00245a0007e28b8f40038081eb7d000cd483c4080037100c3848146100001f080013d0cc0a10006080ac3900017c80282e6a9400185f934c00ea09e9400006038f1c0042a2f210002c080018508003c700f7d90006080121d27338c800a080074b0025f88020080207d00c5d8800608272e30009d480480800251093134802242550800b001e488008203da7c0048c49554002408045410012b481b80801ee3000a348060080097101bc8c842a050f2801260801f51002fdc810a1f42a80124080010d0800241014bb10050081be15000310800a20199c007e0487800074345f68001008002e7249618806e2a94dc003a080570500433880320aced4001008049550012e4801408015f7002f9c805e0800a758cf340801a08103ed001d2c821c080363b00178c80ba17d8600040080037107212080c60539640026021458002a,
  0x801349067368802c598f60001201a804002a06c7e8005408000c506a28080400800d4f1e27008002080669b00d01c80ae08002650868608340080528100096081b6081fff700063c803c080268300c084816808004a3009e7c832a035ce8000208012c100c8b4803c0802f7500134c805a184048003c0278300018045f40001215a77400280233dc00020474580036082d6f70001b48052080095900a1b88020080033d02135880283499f8001a0800dff01a30c80160800c732e49888002089fd4000a0804ded001f508080c6ccd0028c06ed1801b6080386f001194823a086d1e7000078811a0800f9501f5b4805008002771b2b3480480ca9cfb0000048006080038b016b98801c2da1d0002a080538f01458c802c11095c00fa080046900729081d60804c07002b54800608006fb150608800a0817edb0001a48080374bc4005213b000003e0801a6b0f2194801208ff200030,
  0x8238c3000444805a080cc91000e28801808012c100292880f0080098f2b5678805a0254ac00e0080780700253c80ac0801b2f001a948540080550d002eec8048aee19c000e0800a3101e740804013c8c00104084e2db00009880361ed9fc004208028c1000e08802e0800cb50a01dc803811452c000c05b8a4004208f7e00010080358f02cdc0808c0800abd00a6d8809ca890d0000a0801183004e0c80d20800da3003228804e0801a17122b74815e0e0de000060811ec900069480183623b400a60806641014e98801a1148ec000a0801e13005af080120372cc0066067020008c99fea800de0665ec05f80f8124000c08003fdacc7ac8006dbb808000601994400361f65c000063f13a4001208006fb005b508062db2dc40040080087135b85480e60800fad0051808018080009d42bc30802e0825f6d0000e48042080671300087080260eaf640016,
  0x33cf0006e080969d0001b480c41a5734000c0a1f5b900000c806c051a2c000e080184d000ca0803a0e2e0c001e086c9bf00009086540802b8d000ee8811a3b39ac009208008f93353b080160245c40050081b3d900091c805a0801b2512fef0800c2acdd8002808009e30022688014165ca000060803bb7004b6480dc0809c7f00470480360806cc7000cf0806e21ef5c001e0800d3f03624880060ea394002208000a7080022d032ad9008c0b4e50007846144000b8054870001a6fc5a400109d1fac003c0800f4f00371482c60865d801b00800a85005a68840e08023630b965480c608007db022cf0801003fc300008b0854000640800599620748805a0541d400062ecb78003c08003550d98c08002d117e400be167c40000e07de840090028cdc0046028278000e040ef400060e93f0004c27b8f8001e,
  0x80045d0052b08020080188f0016d0803408054130089288012130f74007808001d3019e9c800e2118380012054724003a0800a85004740800808313970006d080a201bd6403cc2586c40024086b27300004c80360804a810005608010175f80000e0610c4000a080011901287080aa9d06e400c0176f8c001c08008cb133c2c804802550c002408012290083f4802a05e968003c083fe6b0002a0809285a834015a02d37801a0080055105a4888144080ee7b000e00805e032f7c0014081ef1300013c80360800647002450802e080041b46e9e48048062fac004e08000b56236e8805406ee8000d206e45403f203ac1800a2080016f1a6da48006303518003c2ae81000465bda9c00140801607017674807c72ca44000e02cc08009a02462400080803f3b001504801c1da1d400c2059ca8007808004c1029b488034,
  0x4e12cc022a094024b00001080069ad0e400c61fc558005e0b930400380d2fac0006080607300e320802808000e302fd30804a033854007001a784009802ebf401781fd3ac00723cce2800203bd8a80060091fa1300002880b808052130080b880540800067080011911970100320805b2b00fb3c832e08001bb4809c08192080c69100483c801a080ce510002f8800a15203400660826f0f0002288024080006104224080326a5fec00363286f000c438bdb80002080986f000adc801e08000830827f88004063120009208004090270c4801e08003fd00514080a0080015b092b8080320800e3500231480780770ec0124b3b77c01f42a6484008e08000c508001330247e100540806d61000a38804a0801d53004a14810e08069bb015218842a08034970009fc803259d4300004080275f0971e8803207e76400a2080d7bd003da0806a0dd4b4000c0520ec0042,
  0x801d6300252c842c66e25c003e0802a1d00119880880800cb905a048803e08001eb00e09c80224bf648000608015f7001914806208041bd01f4f88040068ef800bc0831013000050802a0aae9400101aa7bc003e080554f0017c081300800269027a2080240800377107868800e0a457c001808017b900163c8018020084007e0800a3d002f2080a20811a4d001e14819c080269f0008048008080260f0019b4856e0802351000d98801401c75000220800c7703e0348024081a95700012c804a1fe0b0000601e3d400a88127040024080227500124480100801f3904e264804408000c70a2164803c0808a5f01400c80240800167014e8480040800f0b226b9c8032057ab8001eac811c001008000295e06ec801e77d2a00026080981500028c8064080097106d3ec8042080d2a3007158800631a904004a3cd9e8004208008530068cc801203c580018408242e10002588098092ae4100003881a2,
  0x800565009e5080245bf77800040b6460004208019b115f4d480780a8cfc00082f57d400700281dc00061693b0000e081fac003683eee80004080239503bd608114080007108000a707b0a9002a0214bc001e0232f8007a0806d0d00104c8048080170f058fcc803a147930008a1ffeb400540992d4300000c80e43c06fc01c408017c90054048270080399500048480520230a00104080033d039008810c57834001b80d1ed0000c080d7b1000f2880125da04c000a08001e725ba80802008005d1011440800408033c1000978809269fbcc0028080007f15f9b480680489dc009617ebc80024080cb09000c8080f004ef200028019f50004e0e2f14001a01cb800010149e2000720805aef0025ec80140801c990014848006080017b03a9a88016151a4c008a250d280002a30e04007608004cd004f3882be,
  0x7397880390080016710c81880b6080194517bf54801c08c87d700003c83540d161c015e0800ac1008560800a0800c31001614803e08010fd07a4d0809c080c7fd002dc8803408000c708001b702feb1002a0804645001e54807801995c000e089650002a0824dcd0001cc8004080120d003abc8036080127d185418801e080160f09c15c805407a73c001a0806f17000bf0801e0803fd300556c800608008e1002608803c080246b0465708010089ba170000f0800e249904002e080097100214880540802501022f50801a080031300dfac808a03f788004c080c02900207080e671320401504f829c00e40220cc04483300fc00ce080006d0a0a50818608071c3004bdc801c09a09e900000c800c158a9c005a0803c1f05dde0802a0800047054a8c8024080230909ad4c80540801c090229ec802008021b500644c801c0e0d3c001a0805e85000430806008001c91687f0803c086b78b000038804c0800a7f002ee080549af9c800a4,
  0x80f697000768806ed93f1c0006080a88f001b70800605d6dc003c08004e10050248010081857d00012c80500800ffb0bf2ac800401a33400320800c41200d20804e080017f08002f500998d0024464884001e2126c0002a02da64001c0860b0b000084801a038a8000060800d850eda1c802808006d9093abc805c03076c003c08004c70197248082080061100a530804e085b3310001a4816808001075684ac81741294bc010208003d700a57880a8100005317eb1883804e177800d8030ae800780805ae500c5088030079bc80048080a7c9002378802a087710b0000a4803a0801bd706dbf08012082379b0001bc804864970400148020640022826a70002c3875c8004608230bf00018c803c0eb404007a0800ad913808080300800b9b1220e0800608005f32e38d4803c05c5c400720803c1105a478801608020ef0ce3c4803c080048b20f274805a0800a3106dce0805010c0c0001c,
  0x9bc8d4006c0803745010ddc80080800ed5303464801e0e7bf800f0080c7730007a8808a043894002a05e15000400800053042570815c0801acf001038805a235af4002008157a900262c802808009eb056034808c08111fb003634801e0800371060b0086e403ea8800ac0466e000086529f0001039e61000064aa09c00680800a5702a89c8004080fe09004ee480b608010f30c7a60809a21caec001e0bfd3000083dd0e000760800cf101962c800cc082740080080425b003c6480163b30700020054a3000100932100032b4529400040807b2b002154801e0800d214a51e880a40802831001b20802a73990c0130080023b152bd480a425972c00061a7ab8002e08003b900783c803c08003018df054822e0801f1b0436c8805a2d5cc403120501f00380082f5970000508028c1020000507ad6e000280801723043cb0800c,
  0x80b107000c4480040824c170010bc801a05a0a000fa09db0c008caf4bb400a212df3001de08024a10044ac8086ac3d38008808022db083fb88026085200700013c80a208000c5062188800c08001330190d08564083b101000158813e08039af002e54801808016eb00100c80240358540070082d137000084802408017c9034e3c80540801d3f0ec4fc802a45a3b0003608004550098f48002080276b00dac0801c08003cb028f9880180e9268002008f12dd0000388004080343700567080180800fd327d0e0806002b860011a4d5f4401da025f38008602799400221fad18003c0803b7b04839080021c65a40024080149f0b912c80768ffa78023a9b9ab403b60800925d232d8802a080223902c7f48030080062b01669c800c02dbcc011808b86c001e0806f4d0014a080140401c800120801a0300a81c802a0801d9505ac80801c08000490a91b88002082c6a70000dc8004,
  0x800e71498e2880720805fe300824480120bf3d0004e080008328080c80080830c490002fc807004554c0014080f60b0002e4805a080015b01bff88076080109104f5cc8182113d38007e080876b0001cc80b208001c90098e8803c0800029080022d0e8741002c08101ff0052b883483e40e802c40ae9700046041514005408005771b92f4802c2e6aa4002801b0cc009608909af0000488002080018d0dfebc80161e92280030b72b68000c0b4420000608004090133d480726363f0002408343430007c881ce08001c903a94480440f9694002e08005cf0accc8813a913f54000c07718c0046086b50000808007450043408084025b9801ce080b005001214811e4b8b20033001b9000096080037100e304804e24ee68001e10fddc003e0a0880003a02e92c000208002dd03fb488058080d3a5002718804408021f501cb10804608005d502f88c8014,
  0xbf7a74000c08001c10adc3480500992e400580609cc035c090044021a8bc15801c2be1d240072080081503225080ba1a061c00681f69c4000608001a58c91a08048be0d900006bad7440270060724000c159f1c0028081a47f0001d4802608007c901819080100800949062af080900800aab03729080020801c2709e4dc800608000bf08c96080040740e800180d2018001ed7fff4000e080022d04ec70800c03eac8000436f99000960a6259d00000c801a0800ffb1617708654083d537000248802e0838bc70005dc8078080010f0472d48008d7b0ac000408029f3080784806c08a1ad70000b480020816c99001d18808eac5c54001205fa480024080000d1931a080a4037b8800100800595006738800c08000a7094f2080120801297002cf4801a0801eef00074881b6081fbfb000194800a10000296dcb48807854bb38001408012bf001150801c,
  0x2ee54400062c9390001c08055a900058880862481ac00f62150e00324082b7f9000058843801cc8800640800b8d463fe08002086f34300014c80460800d4f0efc10801a083464b0002bc80220809f6d0079c8801a080060d06fc348018086759b00016c800408125f500045c8054045d1400300800c3186b80c8014080229f09e804808208000fb016788800c0ea8a0002a08026b306ad1c80960581a0005626f944009413bf54002032583400760800f4f000f60803c9d21680006080100f05207480500cc6b3b000004801008004ff382f5c8048081b937001c14806ec242300058080195b1bb340806c373ed8000608017b9008934803c7a24f4006c08010e7101f3480a208091bb0011b880c6c8924400420f27a8002a0803d3f00297c8032080021d13ee8080048160d8010a8f2dfc00ac08001b1080038f01b75d009c0818e030001d4802a0800c831f1580800208007450044a48028,
  0x6106cc0010287c7c0090582174002408010c1001a4c800208031390008c0800c0859c870000f8801009262800180256c8002a080268f0442a480060b2cc8000e080075100be2480241b4e8c001c080134f0e87ac80182f0ff4007a08871210000988018080388f0015e8803c1a83f00070084122d0002d0804808000b506e9a080060800e3b143b8c8020a7a404002a080010703ec8082440802e3902df48829a24dfd403de08044ab0028f8809608030fb04230c80d812b85c00560800bcb021e80800a080035f00b52c802008000e527505c8048096c63100002c80247003dc000a0802ae30963c0806e121eac001e0818c8900020880306f3b9800160609b4007808005db0a7094800e057bf0000608007bb763a5480580802e9d0848c4800e6cc18800300806553009f88804e087ee17000074805a080f1af000458801008013c30019f8802c085fe13000110805208026270021fc8068,
  0x801ff3013668801a08ecc400c6080010f01ee98807e080c55f0046c4800a08006f1d1d88880500800d03569e48804008020fb00ac98800c0804111016ad08012050184001e0801549005c70800c04fd5800620800239006e54807204e5f000342d031800384191c8000a0954fc00260808ad7000ef88006019fcc00a0088a9401400436dc073608000290a82a0803e19a0ec003408050b70006248032080085315bc7880061efd0c00160801fff0029a0803839e9b000240276f8002209ef7c001455ccfc008e0800097080009d0184210002080022d00e3b48006befd30006a1625f4000808067bd000f34806c080004308000678f18e50016080187100c018804808396230000d880245e0dd0007a979b1c001e08005bf058c60807002bec000bc0a722806060807d530040f482ee0847aa70000e0801c0800d2d083c88803cc6ef7000080806109008a20802a,
  0x8026c30048748030097b4400c00f151c003408014e72b0a64801803666c000e08023ef00ba08849e0cbfb17000004846e08022db007b1080244d8288006a0847bab00012c800e080292303bed8800607673c003a100006128dbf8803c0595200006903b6400540aac39500000c803e704db00028080011b01ffe0800c081131d000108803208783c0034244c7400180806e17001a64801e0801b3100c39080068ba4540018c39294004808007ed41067c80480803e1100330c804208002410391b080482eda60000810fc9000600817527000790802407f6480034abc8a000302ecd40003268ba8c000a080028d080041b0073c9001e2f4414000208006850378c88058084dd79000168802c08005b32eac80801c2274d800425be3cc02fc08005c901de6c822606d98002a0080153d000fc080e4d84278006e0d5a54000c080042700985c8046,
  0x8055fd00494c817208050ef00dde8807206c1bc0068037a2400120803517020cb08034c090a800c6053fac00f2026ee8011e08043eb04eaec80c88d75bc003c3c1804007e1f3e68001e9a8304002408011fb055e4c800a08006c590dda0802008003a900eb60803404ed380024080195100915080860e756c00100800f170f17ac800eb4f1d80064044e20055808e3309000030821c0fbc88004408715b700005080640806a7b0038b8800e0a43b400120800de50751d8808203ad640062080003b0aae60804608000b308000f1466cd5003e1ecba800a203df0c00886bcfc4004e05e63800480273a800140803d750302508084d84498003408037f3000540803c0cf708003808051df013948801e1d55ec002208078e500bb388068082de0500060880420803d0300541c8096080114500f238801003f6d8002c0800b93779e608012,
  0xd692c00360800be900411080aa1a06cc00760800b2d05bd1080324219f401080826fc30003f480f4abc294023a0800301263ca080180802c1700057080f61d502c0042ccb580000e73a23c003608010bb0032388006301eec002293a6380026065fa4004008001fd02316c803808008ad03549480360d640000a00805507002340805605cc24006c08001cd0084c482c80802383122e74819a0395f80028a23f7800203c317800060809fa3000194802a10b69800e40802bcd00e14081961b7a1c002c1c5eb400fc08009770017d4802208079670060008072080125f39aee48032d30708006a0802581000c24807235af00000e0f15bc0060420254007c1bcb34001e080341b02fa9080484b3c600012080026906f5ac803c08dd1d300002480080800cf7008354800a080006708001c906ebe1002618f1ac017208000a74997708272,
  0x2b0e0c000ebc5bb8000a08025cd0015e4807813056c010450bd4400480801eef000a648090122d7400460800407005310802408021d70181c8803278ab2c001c0ab198300000c80202f9edc005a0806155026818805208003f50bc3348044082a0a7000974802a402448001208009fdd26dc480662b13c8015425446002c455be28032a08004930095c4800c080af3300098480020a731af0000088028080011500da888014080025701a530801c08196f30013c8801a0801afb0010c4835e080003b062868801e3a6a4c000e080052f0053908022080bfe30015b48020080092b001a54805a086c847000028803c5977c0009611f77400480800511051b84801004803c00420800eef000f60802608343f90008448012019ff000668d0a3c00340801b41010254830008001d337725c8020080013d708b0c80360801a6b00623080480800427013600806c0809a4b001f48802a0800191029414801c,
  0x9f9b2400160805123001b18804e0800dfd022c2c80440809b9f000274804604ab68002c08099d700173080d80ad740004c3fe478001e0801181002664801a0806c7300020880480824d2b0003b883c608025d9000674827a0804f630009a880260876b9500008c805e23a36000261c7df4004e08005d1058ef881bc047240002e080026b00b2d480120806745006240803e9071bc0040a2e214003613d658001e9b4c84007a028438007c0abd500014060ad800220800f5900204c8054306aa4007a0806a87004d48802e05058c00e00c13ae5000004802208006a3008c5880240800c91041d008056bc553400700801f0f008f9482cc087044004c54eb5c011c1c5e5400040ea77400020f350000102b4ee00098afe410001203712c00280848cd900012c84b2080c12b000f68801c2468a0001e080007108001670bf9650018,
  0xa789cc00100a10c4001408120e900079c8018405a04002e081dff5000180803808000b301b2b080f408116ab0000d8817a08002c508004d500d86d00ec0806d2b00aad4819e382ea00364080605f003228821208022210012ac804e0800e71008698803408389770002d08066c76464002a080319101e7b0804a070444003408220670000b480020f4630006408027af005dd8801408006d9002fe0800c0b8ca8009a18ef1c00544a2794001416ac84003c08001a300dd448076081c265001860803001fbc0001a0803b23000464802203cf4800027a00e400160806179004848801ea670040012080871f007f088084080157f145dd08134084153d0000c881420806db700219c81a0c79ba401240803c530003fc801817634c000608035c300ca80800c0841f6f000228810477fc200012080068500772480540800fbb008644800408001df01a72481409ed9a400340459fc0140,
  0x802a1d006abc80144c69c40012044fc00058792e7000320800d8d0143a482be0801a7b002e908144080531d01c7f88010081d1cb00133880120800115a5153c80665687b800120a04ac001e0800fa124c64880320809275000e548022090330f00003080780800223013860806208003a1da20dc80a008075b5002184800801d74c003408196d500038480f20809cf10001c0819851f3b00012080004910715c807c080040f08007b500516d000201c3d0000408029f30382388066080015b00dd7c81080808281001434809e08089d10002b080dc082f34d000228800c08fa00003c080684500535880304dee4800ce08070ff00398c809a081626b001a58842c4b5a00014a08002a13fc5dc80de179610006008012d1047970802c16aab8002808007730027488008080269b020b48804e078fc4000c0800b650051f4800404b7d4007408006f109c0f4805a08029d500122080120801a2f012c74801e08033250006808096,
  0x80370700045480a00802d4907a4fc80382df4340402080723b0013a88060080397d04a0d8800c0fe810001602e4f4012c49347c000e0802add001e10802408020110f12c880181e8ca800160800259c6960c803c0800257030da48086085bd45000278810c0807c1b0065108030080004f0363308020082ddaf000a9080dc08042cb000f488060085adc7000108812208018d100adcc8046080040f006ee8806808024790007b8819c14886002400800013080019124a86100020811f330008e4801e08d2c13000020801608000490ddc7c807e08025970769f8800e052d5c002855ca7c0012038118008021c208001e02752404127d932801388cad0800060809b93001a7c803208006c50f0d4880660801ec5003a1c800c08011691367cc806a08004d502a210801801b000001408001df080044500e01900b40837141000110801808000671799c0803608030010007cc8010080856d000f84800655e5b8000808002c50059988046,
  0xb9bc4003a12bd000272108f440010085a773000084804208000df0800493031f390014080008b03eb70800a0803ff1025d648018049fbc00265d43c0039a73971c004e082d56f000090804e0802335000e4c801461a38c000c0837c3900020c8094170c64000e1d0e1002160800593016f848016023118008c0807aed0004608004103548007202f57400061762080054080003d041c4080387d881000240804c15002eb88004080161b04ef00802c082166d00014880c44b102000e6080111500dec483641922040024080074f5a246c81be15c038010c05d510001e08ef185000054801a043f40002a0ea66400127e4b88000a90d80c00240800ddb003f9c804e080259d007230801408004e10061d8802a0c64cc002208038210144f08006193164006806499400a008020ef06a224802031df6c0220080062b0038dc80bc,
  0xfa36c000a080074f014388809608013bb0165b4803806226c004c08002d7007fd48096037a5801f208002a1069eac814008014210de85c80241b4c9404ba08458090000d8805411abd0000c082b04f0004088008b70ad8000a0208a40020081ceb900027480a0080432704caac800808008a50022dc801608f668b00001880560801db70207c480300800119080028301c36d001e5fd5b0000c3112a8001c08000970315c080060528fc00cc080226300255c803852c0fc0010080025102d03c80c2cab148008201ae4400f8179aec00064b498800600841257000148801e08035c307ef1c80284e75e4009c027f9c005a0827b950000f08176073b74025201db4002583d28f000060811c770002ec803c0af7840076080015d08001df022621001e10b08400060a85880078080038b094d88803c0802947023c108078034200002008000e908001f70107c10126,
  0x80160f002fe0800a081e23900009c8024a7d5640020a06f9400420c89c0010808058550143f0826e439164038a080033b8433c08054080cfa90017888164046550014408483c1000188800a0801a030017948008471844001c0803979000744801408006111a58c4803a021a50003e0c349c000a1bfe400026080b04b0001e4801608065fb00bec880442485c0009c104e58009608077410083248028081e6910000cc80a8080564b007ee48006377730000237ac44000a9707e8003c0800fb319dca0800e3f752c04de08021410d65d880bc707410002202f3c4002608019ab002bc0801c08005b3003d0880c0080032b0f9ee8804e084433900041481ce6328b0021e094186300001c8010026b44006e0802ce3001a78802a2656c4006c08b749d00007c802a0802e0102258880460801aa702d744814c91262c00521a55f0000e080062f9ebe448054,
  0x8015b5008268800c4530c000680802ae3000ad081620800fa71e7edc8096160180002408002bd5944e8802ad3dfec00220834d09000060806c04d748003c0e3d3000263ce9fc002a08005650042b0803488b8b80012080017b08006cd00b2bd00240800101080016f05eced001a0800d0112461880d609fffc00f09a9a0401bc0807e05005ed4801e08004a900a638807a08182330001b4803c972044004602cc10003202c0540082139668025e1b6bc402be081fb6d000f9080840800959001c6880e60801e010013f4801e0800b119e63c0803018e9200024051038000410ff500014080006b0800097035849001208013450881e480368e0bb800601b30c8005e080062300f8c4803808009a9bf2a0c803a080170f15ceb880140815c8f000790805e082031500017480801064a4000c08012cd00278c803a4106b8000e39923c005a64ce5800420810b25000e9c80ea,
  0x80173300ef2883e0cdaea8004208089cf000c1c8046033d3800206f2d5800100802345002ef880240804c7f00a9e080620cbf66b000004802e080002b57db0080200833b230001408022080093500ebbc800830e7a4000a0801381014238807a08042cb046bc4803001c0b40016080429d01ce788086092294039408007cf002a3c81043ae6f400c608012df1b809080280b40c000060a4634001e080011908002dd020749000608146cf000b94801a08014e70dfd1880b24b29dc000c0803109033aa4803e08059570163c0817808111790003f08036649d4c001a0802029020b30805e080263b000bc48026080ba5f0001b88046080386501d844821c08002a101a9dc80860adeea500000880640812ae7000390807808002bd2a76208146081e30d00123480f408004cd03be148074080015d01ab1c80362573c800540800709005cb080041ded58007e6a5dbc00023e5cd8013e0803c170105bc83580804c0d0075848012,
  0x5dca3c0012080122b00489880160800647003264805a0801a69003318800e08024cd01cedc801e58f8700036080193106214480180802cb7005fe4803c08002ef0333f48078994fb40012082a7c100011882880b218c50000088084080273703d27084c25233cc014a082ad8000a01ce54003e08019b103608880960800c5f0033a480040800d4f001b54802431923c000c080a423000894802408008ad003864803808d3e6700003480220807d4d001008802a08007eb398604800c080055705b344806608000b508004bd0194410152080177700452c802808007133a236c80f816844c016c37eb4c0032080465d013de08046081a6e700009c80c2080022d212a7080100563d0005608023f90006a480220800751b79480801a0360c4001c080c0b5000c54804a078f8000a608003ad0229ec84a6023338009c08188b90004d0801808002390d80808034080061145ae48800c080023b06d500800808037010329b0803a1c533c0072,
  0x8af3c00e063bb940034295e3c003e08183110001d0804c0800a2100a4288002080045d205954801c0e4aec002a080251307d4d8803c08002bd0069f0823c09ea5800eea3eef400b4080bb43001be4802a080052f9e5c808002057b2400100d5e1c0002080b69b0020d88102659f8c00d22c1b900148c90d20017c08002cf3a7df8802e080279d0064d4807843ca94001414db4400063da5180048840f88002a0809c35000614804607f18802100800cb98ca13882fa0801357003aa481080814bf3001a1c8002b40af0000413399800260800cfb005cec800c0801349244ffc800a027f3000a856e440001a02304400482aaf1c003c1c4bfc001844c084004608025f700f0d88036151b5400060800a5700aa7080ec0802c93043f5880182bbef80024080092b002f8080121d09b4000a087bc1f0000d8803e,
  0x80765500f0cc80560488a800480bfe2800820800119080026b06e245006e0800061215d6880720bc68c007c6708e4003808028df0081dc807ca1aa14001e09628f5000018801a0800f0b32ee7c801e08003d700a4a880602ff55801980215a80318080045503144881180800b151696f880120820a400200802113002224801c080124700363c80500803f0b022e94801e7011a000040e9118000644ee24005c11059400040a5bdc001e08001d3008910804a7880ec002a0803d03067318819e4d927c01b6080003d0800151073b81001c080d891001068808c080004f06dc908030080017f00d5b0802e08087a900296480387671a400b8412d4c00061fcae80030080276d000a68801e19f5e4003205b44800660803623000d8481900de8dc00180860a6f000054802c162a3c040020a7bc021c5d0c0c003822d4340006043e200046,
  0x11eb50002a906e4400ae08007f702b00080060800d55237b24821c0c0a60300000482800800d0100579c82b213cb78002c032b00000608063ef0030ec80043a5c0c002c03adec003a0807cdb0010e0803e0678bc008a05c5d00064080483d0081d8800808046d5000568809a0eb32c003c08083b101056c8024349d7c00360801c2b001488802408017e10045308218531820023a08000bf08007cd017a4d006a060a68006e08001fd0075448012080098f002458815008004b102bb9880cc0802cb303dbe081bc8ade6801e608013eb0dbb9c8046097a10004205f8440012199a28001a080033d05b484806aaba5600030022680003001b8a0001e080dff1000d5c8030ca2804006e027908005202952c001208001df049da0800c0514c800547a5320001208034a50030b482dc080592100987c803208053b9003fa0806408000b30ebe788012,
  0x5b8774015282910002d0033d6002ee08000b503ec9c802808000470b18dc803013a4e4000e0800dd5001c188084219410000408058a9002028803e035944003c080e1fd001f5480a2083bee5000290801c05d22800a808000c108000e97dbde9001a9337dc00283b8fa400180875d490000248024080085f01ddb48018027264012622f350000c0800f5b001f9880082b37f8000a07c62c0032085392f0000d080c01ae610031c055b1800180f1de805900800bcf046b0880880801537008aa8800618b58c001e0289b0002c080089f027f08800a0805eb7016704801402c05c0028383d8400120800d3d00baa88008980fa800340454500002084f96f00004c802408008e900b4dc8052080004f080008b0ff901007a0800175295154801e0c59f000e4375c88004606a974000847999c001e08010872e4410807015acb00050,
  0x80a5d3000730801c08004e1060c7880960852240002b4b978005e080540d0002f48042080033500a848803c0800de767e5d080900231f0005409d52bb000018800e080ad4500089c804e08309c500055080160d5e64000602ae28002c080da8d0006208010324300007e0ab51c00420801d53045d80800c080015d03d0c8804e0802af102ddd481e810798c076608dfc15000030800c08008f55bf038801a092c0c00160801fa5023d788014049e70006602f014007803a15c0028080faed0008c4801a3081d00004147c1800363bb5e4003208005276b030880164cc8540026031c00004201acb4000a097f08001a286d9c00221cd5b000127c1bd400240800b030073bc8006098688100001880080812d19000178806402d4e0000608001cd08006cd00b2a5002a0800125057e4080a208004435c31848012080004708000c506b50900b60624dc0064,
  0x801615030a38802678d01c001203ffe8001289a17c005208009eb00528080480800557059610808c0806b230004e8804c157a40000208003a9039404801208032b3000ec8801801e8080064546f60010e080006d02fdcc805c0806d5d00047c80e4081708f0010e482a008033cb00055482380198b40182080204d03d15080be105744002a0800617006900801208a20400329ab7e800520cfbac004e080712100b11880020772cc000a020b2000a4088d1800600801a230011a8810e08007c30a1fa480ac08006d31856ac80480800c7702759480361bf4f8005408008cb0180008044080543b015f6880180dfb58004c080006708000bf029a91001e13266c0020085cba300011c8016023178030208013df01b02c81320802f0b000aa082ee08015bb000eec804801ed1c0016080189d005bc88008d953580034080262905fa30809e0800abd00907c805a08014330337a080a8,
  0x8024bb00247080ba080079f1f93248010061e54003c03d20c001808025bd0134dc801225875000124feb4c002608062dd002f00803408000e5080012521667901d03c536800ae080042d0c57a4841e08086a700a020800cbc6a18003608002f906995481c86e889c0018080092f90a0a480b408068ed000504809c0efebc000618000057b10b0801402ab48002a080738d00b10480280280a40020054d3c0004b62cd400a43c1f24000a4e9c00009e080024b105d9c802ace22d000a808025b100532080903d48000006080b1e5001b1c804e080006b03ec088052241fbc00180838fc90001d48014021d3c00ae0803307004f0080408146800030c215a0027e08003cb009454835e080007101fab88014042a40000c9450c8000a27ee5c0056056c68002a16777c005e080044f015fd88222080184d09bd0c802005f3ec008e,
  0x8005b30323c08030051e60002a080011901951480720281a8007e0802069000cbc8030286c6c010005efa400620605d80060080184d000ce881720804d8300186c805a08090410006f0807803b04000780800529003330820c3811a8002802167800080800175942988801eb6326c004856ab7400160867e4d000060807e0800bf52965bc804a0870d001c0049410007a08026ef04447480540848a810000a4803c0eb7a4004608559c100015080902192d0005c0720e8009a0801a2300cf248056101128002802a2b800a81e7de800ec0800c0702b78082d4080661d0008588084080010d080017b23805100d808002ef03ab60802c08006530cd19880540aac20007e0f27140006099818002802d34800120800d6900993c806091dc04002c08171bb000134800a1387c802b40800de52131d0801e37d6ec00360800cb5893df880cc,
  0xe2c00002a08021f103c4c4800c0805a1300b32c804c0800d1f295c1480024bf2a8003a3ac8cc00b60800fb30abec8812408002a5005f7080a802b98001260801a7d01f88480fec26c6800ea0807b3b00f3448294260a64000c08017e906ab648006080026501ac988052467214002a08010a300a560806c080af7f00898880120800593003624807208020290009c08056133f1c00161d0058008408037c906b0a081860801d3f00f18c800e0821b5f000098803608010bb03f7c4801e1078100034080001f2c2098c03201acec0012089af55000020803431354802ac082f90300006080d808001a3507e7080744b840800340800ec300996080ba1aeb9c00ec0803bb9001814802e081f511000ac8800801a2d80070130a8801c20800b29084f6c8152080240b024ce0802e080141b0404c480088aa294001e0804541007f88807e08026cb03194c804c12651c0086080be090003b8800c,
  0x24e13c0056080023b9778a8804c080020b016c50801404e3980082027654002c03c0bc005e161af0001a080836900f194800a0800d2d32b0c8801a0809d270003f48036070a18000a9058a4025e020e380288079cc800ec1eb0b001600801db30112b0826c093c2df00002880040800017080006d348151000e080080500acb480540802a6d08575480300368e400941926240054080058f00897c80420844119000048800e077e6c000a080063d102f7880240dbae000380801a3f01e29080040a24f8003253ab0c000c08668c00120800cfb010aa880220822a87000b1c80080800059080009706cdcd006428000055704d4c19406550c053808018d10abcfc803008000e902b47c800608010f31e4578800e7a3ad4001003b25c00260800a6f01be20803c6da7980028082ba8000208004fd004e8c80cc93b5e401b4080149904164c802c023504001e,
  0x8008bf006b58803e2eab7c004e0800175080036d00e651026e08068710040d4803013ef84007a080006dd2760080ac080457f03ac3880620800c41049c24801208003f11cc640801603894c010a02338002d60801025008344816c09ab6c005a080043f673cc8809c0803d1b0010b0801a3376240028080048b08006f700558d00c2080059f00c66880420824a51000154801c75b8bc000e082058b000530803a080061f2f34248008080c70d007ed48016080018d94458080720800cf700534c80b408234b300039c8180094298500000c81be088dceb000068801c04728000020805a11000d24804e0837de90000e08046412f74001e0800133022f6880320876e8900005c804c080458f003b3480f208b95b7000028843008011a5175b18807a04e5cc00460347e800920825b5b00044c807c0801837279f54803008003052361248008189fd400220951c4900001880144f1ae0025e080035900ddcc800c0800509097a0c80b27753f8002a,
  0x4d5bc000e0808261003418806a0538a400480800dd304e99c8014080557900037481901262c4002a0804f0900e3e88054080015b08001c100d2310042080027701db2c8050146ad4001c41ba340008080623b000eec803008331750000ac80ba029390030a0a073402280b274c00b0080e70d003124802a0652d8009c08155830029c08046080243d03dc2c804a080cc0d004720801e0800b930637ac81320806d31000b00819208006fb03ae94804608001a50f8610801202658c00de0802e33000690809610d0c4002c0810a6f00013c801c3825cc001e08004cf00fb58803008000e918d5a8800e01ad440042080457d000b688202080037700b4fc803c0800f47007d7c807e0814287000f00808a0800a812e218c82160572400074020b58007808006d300b7f8801032902800740551e0002a1d032c00520818a9d0000d8808608002a104d164802807d8ec00386972d4006a,
  0x80eb3f004f98806e76157c001e08009a9b58ca0806a08005f30c4af4803c6c9774004a08005030e4d00807e325ec401560830ed70000988078081114700176882dc1096f002ee170b3c018008002e300acac80400800ab5223efc80246e9c640014375d7c00280804e37000ffc805408009e3064e3c800801ac0c0022050268003c29a420001403ae68004c08070ed0010e080f201b11c00702cff1c004a0230d8002a0fb93c00280fb34c003608015f7033d08801a0800871007594801201fca0001608003550516e4803c080010f080024102ff9500fc04c65c048e0997b803ea086f74b00008c805a0841f530000a0800a0800e9501fd4c8032081736b0016588030080b7800040800665003a80800c028878007e08001850725c4800824fed40004080055703428480427580d000720849f5d0000548026080701f004f60800408001a310bb588042,
  0x2c1a400100804b43000564805c08000e5080024b0f9d55000c8931d400761392d8005608bca3d0000ac802e0226b0006c08005031290488008080319f0953a880181b9f28000a0804dcf0028448032080015d00a72080600800b990567208036276194000608004c122edb880f008013691b4a68806408036e307f080800808000832c88d08066080f73100017c800a78c3f000c07467900222080753d000aa4830608001cf00f6c0847a08000c50268ec801a09081800127cf99c004608012df00439880561ddbcc0018080c3130002b480160801997000f60807e08003470983dc8054093518b00000c80080800fbb001474801c15cf0c0036034998005606a43c0028080163d008fac800830bddc00d808004cd1d50cc80241d5f4c0066372f98001c0802eb7001680803c0801297010338802611c21c0042080158f02def88046633aec000e080689f000bf0803c062b180010,
  0x1a8bc00140800241080026901d78d00dc13a49c0062074d28004c5702a0000e2288d4000a080009d01bcf0800c0800737034d888090080165503a0088054088bd2300003081a0718c900048080055d08c8c080d20800191043d8c802808038c90041dc800c45a2e401b6082393b00034883aa22cb2c010608007ed0101588020032c380042081500d0001fc80462ac468003e304ea400b408008bf0a95c4807208158e10025908010044070006c17c958001a080107b0057ec8004068784001e083219b0006608042080166900246c80bc080174101b46480281440e4001a43bc200024889e0800300804ce1039398800c08030bf086960801004998000540804b250003a88074c07d3000ac0800f5319fea8803ea05b3c00540d82240028080060d005454826408065f30078b4813e0800b511c0ce083a808000e50174f0802608002a5044a7480f00e18540048,
  0x8c618002807fc38006c08001252eda9080740d7ba801b601f76c0136080062f8dca50810e02b3ec004e08002239533288054080e6bd00135080420800e570487ec801419f12c016608007db02b99880020e1a3c01f60800029080018d070429023c08001af01b4d080a8834a4000a0453f00001a251014002a2b5598000a08058730006cc80360a28e800140814ad300013080100ffa50001837bd80002c033818001e080009d08000b3086d65001e0c8fb0002a097f2250000148300080016100d54c8178080018d64dde4803c08002e78670248060024234000c08000a3025344802004ab3400820800161080063d00d3c9000608000c701c764800826239c00661da470001298ab8c00060800199018140804c08218b7000ca88098080a9130006c8816808016c300441881d208c6f3700005480744ed13c001e02066000460344c4000ea29038002e,
  0x8007e1002a08801e08001850800455013f4d0012294f58000a39a494000602ee480092b10bfc000a080277708f250803c08008bd006798824e08023f30222f481060b11500020080832d000dd08058080c203000300802409c9d8005c08007135de800804008786f5000180805408005171d6838800c080326b0012c0800e0801bd9000854800604a6780004080001f08b890817a7c3a34006c08000e302268c800251c7c0000603110c000c092426d000014803616141000ea02818c002208007cd0037f880426c91a4002c03eadc017a0801b31014708805808618310000d882941b7950003217b66c00180800833005254817e022f2001940c52b801ce08083d500341c80300800b2d01a62c8034085065d0001a4804a86c6c000285a6a50000801a3e0000612987400d67a6f8800600804121042378804205fa0c005408076f100d4f48002,
  0x37ad2400300800d55032604808c37dffc001e03ccf8006412bd30005008001b1075cb08018531fe00024080ec29000c088054080004f194b70801213507c008e080094308af3080060d5f84003c08018c703b13c80083726a40022080ed55000108801a1e7034005480bacc0052080e869003f78809008067df01195880020335cc00640801951063024800828ac2c001e0419e0002e08090e90003b48036080085f012f18802c3a13c000a804b910004e099acc300001c80180800347006a3c81ce1bb4e80268067458005c4f65800444080015d8759788096230984003008001e704caec8046080007102d8a080240801069040ae8801803598800260807eb900ef748046032cd000180800755002820808a0800167020cac806238d3f8001c08325df0003f08018723de000240802a890015788006080090505bd7c80b002a4f400d2,
  0x800ceb21598480422132f0002e0801ae300234c800e8f6b5800160800ef9002db480120240d8001e04937400240632c400ae08003d7030e888066176484005008e8cb1000014801681a110004e03a94400721fdc70003665676c000e02a488005208043e7020ba4814a08003d10a0fb080120875ffb0000fc801a080364d009748802408007b5004eb08024080028d0249288022080056501e0fc833e033328023e080ebb700035482180801613001b0480ea06ec78001609025ef00003c800c01bec40050029f24002e080044f0107888020073ac800780800089cf3a28800c46df80002a08003e58c66a4804c16cac4001808002a1009c84801e080074b006d088008080018d046bf88046b6dad400b633d4e000760825dc90001bc801208009d901149082ac63f1680038080007f032348803a06c33c00743a7e84041e2031300162,
  0x8072550005c081ea9e2ac40002080b26900077880f608003970b8c54822e26876002aa0800557cd0884807a080035f1c29088070080dd35006c78801808031d500451880600811e73001c688024080000d080003d4fc2c100367d4b9400062a2538005c08038ff000c708048080eacb000100802408001cd0656f880700800833084d088032092785b00001c800a0801ac917b0e0802008001c905a2e0802e1b3bf4012e380db8005208287f500050480a802cfdc001408000b3081c1c8424080094d05cb2c8008026a5c003408023950ea5ac8048070494006c063e4c003c13368c00060800e870753608056858fdc00280593c4004a0802a5f0019d0805a0273d401aaadf038021c0800dc702d310805808001a3048960806c080004f08000ad08b039001408023d500da208012080191b062794805208001e70b7228817c08001613079608160080042d65a8a0800608002ef3fbe748014085c18300007c81140806971000c7c8288,
  0x4aaa0053a0383ec000a05c8c800200800eb743ffb8802408008bf00b4d080780802d0701fee080282ef8f000183e8c20001208044ad000a8c800e636520002e0803701003cb482660802eb7007fd880361f531c002e080438b0003f0800605420400300930a8700002480020803865002300801c08002690076c880180808233000828806208012970065a4800a08030a902f1c0806c0804d27009318801e0800071046464800e42e17003c6306ddc02802aa0740048070bfc0032080092f002e90801624a5e4003e080124722a408808808002bd3e36b8800e0a6a44002408014bd215c8c8034095364d00000c80800bf6bc00b816a99400540e96640018080349d01a1fc80020801279001c40806a0576fc00de2aeeb0003e03d40c00060e8fa8001608745c0030080844f00111c800c89712c00060800c9d02011880b60800469005a648066,
  0x801d4b011424800e580000284c7bec0040929ee7000018803c0809025000d808002137b24004e08000950e1c2080300803f37002080801c08018fd000d08813a08003df86b35481d4080326f00b02c81c6080026900c360810425f3d800960801777005944812c0801ca3002944808a0800a2106b600810008000430d7400803e08001a308004810098e5000c26d584001c0482c4000c39de6c002609086cb000050805a616b7400640807e41003e1c80840801e1300825c800c2a474c00082f6e4c006a01cdd00104d3d8880004a62e40004e21c4ec000801a804007c0a70d3700000c809cb72bd4007208002a5098e80807a0c5833f00000480ee08082f900aad0802a0a3f68300000c818c080153d00bcac828a080017f08002770136f100d003f270011a0800869035a84809602c01000120a16cb900000c80180cb6940008022f9c0030257564001808057c50008ec806608190970013f080a8,
  0x6ab7800bc080136906f8e0800c0fa828000408239270003008006080025f350de4805614acf800482099f8002a081958300032c815c08002b3008fa4808e02c8b000440ac2c3f000008804602efd4033c044cdc024208cf80000c08016b50179088012080878f0078f4803408550a300029480482f80ec003033ec94008c080108700562c8192081d5810002b0804e08000bf08001c9119f2d003cc1e6d4009a080210d05b21880240807e910014a080200807e430021e080a608023f30389f4809606c108002c08150a70004308030a8c5f0001810000470c2780800603334c02e21069d0002e08029e30b41d48030c6cda4000c1be8a4006c796adc00bc080110b001f54842602d4c0004cd6afe8001815379800020800a3d00311c802e080bc8f000438802608fa24100001c808e08021951385d080a2080f8a10009fc804e081489f0000f08102083bb4300008480d8,
  0x7c730002808002652a588080480800a850078f0835c02b40800906aeba800100c37f8001820dc78001a0ec234016008050e301790480380800067180e2480ac2596bc0050042004004679a9a0001207f1dc0036046fb0004e0898d0700003c8012081780d001e30800610a9c4005431ec84002a08302b30000788020082ce49000308804e02c6140030127b640010024bdc007206c3d800d86e2ab80212039cbc0342080091d0adad0806a080164500711c800e0810ec500010080182b2c10001c08006fd028de8802a0802c5901e5ac816813bbc4001e080010f00e658800202dbe4006c08019810ba7e4804e08023e30026c081e0109a00008204bc6c000c08247c003203b6800030080078d03aa2080a009312000080800469010cd080ac1072c8013e084d62100006c80a2027d080090,
  0x2be3700030020e90005a08068690006f4802a1c4588028202230400a80803275000614802e096d08000611e56c006820428c001606f4500030b6bbf000600800dff0049b0800e080871700088c801608227cf000708806c0800a210fe370802008d186f00005081ae3abf9c001408002ab04784c804008003cb00c534801808079c00480a31c4000e086552500013080a008040b1004170814a0802aeb05c70c807408d24370000148004080065313c25480a408461cb00005c803464c8b40048065c7c008a080821f000708840a27047c00121f2b200034085cf800120ade2c00440802593000884801e3b60f000c0080050b00427080a806568000840802b5501022880160801327098c94801219de3800381534b801b008000d308002a107b3690084061ed000423e2c24005a902dc800c4080096b81b43080b40c3a68002c,
  0x7b5090000a0801021002874801e20b740001e08001b1015474803008007cd20e764801e0850e0d0000a880125e13ac000e2c84480022089aeeb000024809c14889c000655cda000ae080052702889c80560804a390030988058c6edd800a4363160003a10110c002a0d678800420802ccf00dac4802c080319f009c44800604483000be0800581585b1c80240816ed7001b24803c080c31700036c806c059afc013202f62800481e54d80014989a4000460667ec009805da6c0136080018500b0e88102a71084005008000a70279d480040807d9f00057c809c084594003e09cbb93000008803a08235f7000b7c805457f78c00500255ec00400806fd300845480143d26ac0004068d0c005a0843cb700046884804826e800a408013f31753f0802e3493a400e4cbb5e40062080998500057880c610ff4c0036,
  0x86782800840801c730fb1c0802608d79c00605030540232083808f0002d081ec0801f0f043398811601d9fc00fa5c78580026378b8c000c0611fc005408212e90000f4803a9e782800ba08021f504e18c80023a14200030080071f00b080801008029c3001aa0806e21cf5c015a8e8e10007a080ba530004ac804e08000a30d44408034080006736f408830808117ef00030883b208021fb0054fc8042080003d2c68208008b09270002a08003b90bce1c808e08042f101c6e0806608002810e13b4801208000d3080016120f8b1009e03f1c4002a0800641003920804c44431800420ef184001408009c700980c80242b5b74003c0807a0f001bbc806404fe840120080acaf000504801408045ef00130480360806bff0054408076080438d0007bc80180801aad002f04804443bddc012c01ab840288080af8b000424815c33b05400d8233c2403d80813e0d00190c8006,
  0xce7b78004c0802543002910801a0a2be4007c059a54002027f2a4001c02052c003607a640001a3333340046080010d080014b068a0100e092a44000100335a0006001a2e00126082248100089480b60299c80174080008311a8c0807e128d7c01d808016eb00891c80120800dd5011af080360801b410013448006080214101eb2880540800977009630806c08000dfa4f9e880080b50e8000a08027c102fd248002719cb00036397e1c004e3e763800c00809b9f000658801c0803199000e70804208a2c9100008481e24a3af801a8080013d0111d880d208073e50019a4807e080009d0b4e88825a083d5610000ec804e08002512119488028080004303ff4880680805413001d68801e081a25b00010c819006105c0012080529d005ec880fc10000950280b0802608004a3005144804208ba4a3000020802208000b30acd4c805c437bc4009012ca34000408051a7000e7c805a,
  0x8001f700cce4802406be2c008a0805a0100a2f080c8083cd81000040815a0b6f64007808020c30074ac8162081e8ff0000a881ee08007c901c63480760800955024f90812008002a5042930803e0800e8f00242c801634c548006c080002b0cb07080486168c00002080031d00a7248018080041b1a715480ae0806b93008530806a01f8fc0098080125f03ba7480b808004fd25e3b4810808005954a7abc803807e82c0004080d01500042c80500499cc002a03bec000840a6514100000882b83b1d5801862704cc014208014bd020f58816a0801993003604802a6e711000180908d55000020800402161800a20800493219054802c7d3d5c000c082d5c000a08011c5002df0804a0844c3300031c802208006cd3ec7d88018080050b005148802a08008ad5e0b9c800e053948001809d3329000008801c080e29d000e10804eb0b88400420805b4b02a390827e07e134001c83b7c4007a,
  0x3cd18004c0858b85000090806208029c3034f34803a080574d0126d8805404f1d000620e51d400960800b47004360840c0801565003a688068080064d057bd880b408000e508e870817a0800bfb4314bc80400f7d7c000ed6208000404e6300003c0287880012080043f03e3dc802a08011a10242d0809c488268007a227be40016080038f03ffa88026039bfc003a081a6c90003a880180806cf5001308802605431c001c51080400242e5fb4000e051ca0004002ade0002a16cadc02a80bf76f100000481660514b0005002d010014a05095c00a212033801d4081313b002830805a33ae2c00427aeeb8000c08003f51dfd80800a0800e7500189c80300806571008ab4803e028cd0017e08187d90001748002091e147000010800a746de4006012f96c009863f38c001ca5b61c002a0841593000300802a,
  0x8002650098708032081e5bf00007c802a05729800300d4f48003a0f4fec00e6080024b030fe8801808036af0005088010080079d9d1c2880500821ad50000c880160800c5f1448f4806c080018d05ab04800238b9000024155648000622a15c00240800419005a64800c0264f40006449ec000900803ae100092080280810ba9000c90802608001070888c4800c0802185005b24804802585c00ae080069d01948080d6080603700042c800208003d102cf9080d69e3d3c0036147588001a0a4d4c00d223dfe001aa03b5f4034601dd00003208158401fc0aaba40020081188100142c8016851fe800380800557012f98800c08001f70549b0802a08062dd0054d4800606e690003a0821dbb0003b480026c9328000a01b5940054081480100114c8074099305100001480760805e69029e38802a0803ee10102fc8030083a85300006c803e0e61b800a8,
  0x2a4fa800700800cbb047598801a977b24002201cda000420800101015aa4802a157398001a084e001000044807c1e534c00a8046cbc00aa6a6dc8039c1d3ec00022071d9c048208026ad00d8f88042c38cec004608001bb08002d7059659002c080003b042790801c0351d80030025ea800320800c61003c7c800ac18a80007a08004cd00418c8034080385f01527c808a08001fd00a4108044068ed800220450fc00322070e0004c080dc9d00763880140800709095360800a080580f0118448006073200006008002a5013740805c87027800dc08068ed0003f080440800edb0ea128805a08035a106d0c4800c04403c0070a1f6ac007e7a8e60013e5b84a40132039240043208005150821ac81500801da504a4e4801208027e307b5b88032080122312c784800a08024cb013320801404eb1800fc09eb0000303abe600028,
  0x920314004808030df09e18c80240493f4001801c9dc00100b8254006608003fd1261e0800c030c48001808015111a36e8803ea5fdfc003aba3f48005a086645d000084803208056e7003a90800c08ac91f000028804e058744002a0800293012818806608f144700001c800a08047170005588114127d40003c048d08003c0536d000180803277006a20807846a2b0015208008210028b480784b1cac0720b6c1f400f608007611af090801c0805cc300079880683596d800240d65e0000408017f500418880240805b19019fb080780801bd9068ca0806008000830800653040e61000808008bd017ab0801ca20af8002c0803509030b008010081016b0041a08036081f3c00080800b2d008bcc80340800301161904801e080010d02de4080ce9e48b4003c08023530420f480288f1eac004e08008db0e964080060800a2100531c806025de7400120407d0002c,
  0x6da10008c08160b1002788802a08001a31a3654801271d860007c1325280026080022300b26480841118e4023a084a9d500016081b4080008b13ec788078081fc4f000078800208001c108004cd02497d006c044a5c001603114000d8080b747007c50804812b8800012081798300045c800c0800293066d8c800e217e580076080093503b4cc84e803c55400360800139080019903fe010030080006b3875208004261558002c057ac000723427840232080076118e7d88008082742700015880660800bb956f41c801808018e5005194804201dea8001c0804f3f004b30809e0a3dcc0048080123148eb3c8082080048b005520808a473b8c00960826ac700096080320800f4f1a368c800c08a783300002c80280801c4f00fef4806608004bd0032b8803608020e7141e04801805057400081798b4001c080010f0160d4807e0800fad00c138854e08039790039f481f60722a001863616ec0080,
  0x133c00011808011270372f0809c455ec800b4035eb0001e0800c9101380c802c08025f9006ebc800a08003d1004f08801408004cd003e6080180800101cee7b0800c080010726d98880300804513040168802808001df021b288122085b9d500023c8016246d980042080004f080010d12f17500321b7ab00066080166f004ce480b2080068501da60811c0800eb7483ce881c03ecec8009e0973b9d00001480960800fa10094c081de49fb6c008c52429c040c026ae40012024e1000300801607001590800e5720cc001001a5a4000e09174c1000038801c080003508001d34c83c100309adee0003208000df02c434800a08005f301213880180804ed102053880060805bf101be04803208000a3041ed88036031dd400a608006179213f08026080006d02cce4848c0df75c000a080291100fdc8801208004554910c4800c081e4e5000204808c0627ac003c3ec00c001e0800a1306a0d080a601ea2c002a,
  0x890b44003808009d904f3dc8004021024002408111bf00024c8180081ce7300027c820a0800a3d0029b881b6195dec005008007eb0e689c800608008cb00e0508012cae01c00160752400042088820500003c801208016af0033d880847a98b0006e08100790006f480180800a670046fc803a3ce610003208007d354a6ac805808001c112249c816208016091be14882a20ceca400180633a4003c080161504f7fc80120d8658005a080887b00049c8034d8a26c00385c737c000c091c7a1000014805e08001150257e880382b8fb8008a08006d31f344480723e9120006a0807fed001e84801a923d38009c04d62000360801db304a48c801c026f0400060829459000090805c08001bb0113c882ca3eb384017a08000830676d0801c080021d0800239027589000c08013491246e0801202c9ac0026080009d105710802e0a04f400140b396c00b2083bc80344,
  0x98ea1d000020800408001a308003d703aba9002a01d574003663253800360814b33002a3c80a21a7228001408015f70014008124080510d02f748800c08055e70026a0801e5277e4001208020c3009fc0803002a4e0001e0813bb30003fc802c080030133316c800acc40f8003c0805c2f00a2c081507c39e00062080554f000364810608008052a72908126027e640126084fd9f00031880ea0cea3c024643b978007e220fec003e080a2bb000260805a3e72740066021aa000180f44f0000c080006b08004c1053ae90004080b903000150809208004451790e4804ea5f530000a045edc00389c44fc011238ee1800423ee80c009e080cab5001e98809604bfec008208002571596d8802a0800e5768b98c8038038644005408000610a3e4c80100863d9300021c808a08028c100cb28802408000a708001e70e4ab1002c080064703c0f8800c08027ef0017208456080563f000e74801c,
  0x80bcb90071388046080275300816c800601e270002a08174970000b4804e080d60000c0850bfd000168806c977370005a08098f50003cc80aa6848a8000607304c0004080860f0002ac80a2106cb000020800a99045c1c803c1f05ec0024080adc300031480460801db3037080823605cdec01de08035ef0241c882b40319f0028e0803fe900c1cc80281a7204001808006d900530480aa0800175016100803403ee980024222810001801d3a000500881ce9000080800603ec74000c07661c00b408003d7007a9c8012080358d07af30802208004090149dc805402f8d400420808249000a208392080037702044c80fc08002b320092c80640886d5b00012c8030080657d00b544800e22fa00001c2051e8002a15380400d4672004000a080007f056da880188b2a080020153d58000a080051b6e3f3480120e3190000c8e3578002c,
  0x76bec0072080007f0a05108060117010009008029e3002830802eb22ec400980803373002384816608001a5090df8800c6b3ca0001e08017e9020484803208002c50800655005c01004213ae7c002a123428002a543794009c0800d3f010f4c84b6019fd0024c08041bd003518800c0800347011d8080364fd2b4000401ab740092080031d01e26880280f63480024080386500b0d080300800083436bf0802a0804b0d00294c804e0800287009000805a08027af000bac80060803191000e40800208002cf0800679009fc5001c0da814000c103e84000e0801ec700edb080b40800bfb001a0880960802441023084803a0955c80008080abbb0003e881f205ef1c00727b3eb006401672b0004408044650009388028023b68000c08002937972808012081638b000384803008000d308001330efbed0156081cf4b0011d080620cc0681000004800a051228001e08030d1000594801408008cb056e548036,
  0x8008dd0d053080385767a0000c0845c35000058801c033db00012080783500122480240886a4f0000fc808c0498c400120801f4b00c0c8807e0576040070058fd40282080110b001f9880c604c7ac00320758c8023208011ef0060248410080010706f524803008001c900a1cc80180805cc302078c806a08005cf05f910801e6eb374000e0810439000218804e01b604000a2ac01800247a5c2000980803e29001bd08012160304000c4678dc001227acf000241630e8001c080ef63001bf0800201badc00180bb723b0000048042080088303bd28811408004a30156d080460fe40c009001b08402ac0800b7b036e4c8462be714800120800565007ac4804a7be2d0000c080be5b0003c8803a08011270f9d8c801e0f2268006e080031308005ad00d0250058080568d00029480020a808e9000008801c028aa0002608016330016ac800c08001150758b480b4,
  0x800d2d009ea08006080018d40b78c80240800a75c36fcc80301c6fbc003224b81801a40832fed000340870e044ddc00ea0802e33005930802e080095fa47864809c3f20dc002c0936e4300001c80040800107080074b0174fd001801e204001e080680900b970806e08003d10ce26c801c08004a95c6b74804a5e11c80018081683d002a3880821f6974008c0802a8300af048022ba6e880012080020900af8c805404df340014250d5c00240804ed101dc54803a19a8c80054034ce000123292a4003604be700038080472900e4208018082d36500007080a0091394d000030800e08004a34f4e2480701bc7a401405e261c044e080013926f50880c0080022308003290086b9038010bb480016a7fb8c001e085ae570000308020131390003c0802d1f0271d8800a102ec4004a082577100007080104c6ef0004a1a6704004c08000c708001cd14e47d000801be140052,
  0x4a4bac0036028da00020094ae0005e01d97c001e01e318000e4f2fdc00524011a80054080e875000540805609896c001208008057790b08058080136715fcc080e0186880011236362400a2083a19900016880b4080005904ab50800e08055c900745c8024713d740018080010d04aedc8004080273500221480180800a21003d5c8050053cbc005808000ef032244802601c7180078080a0bd005c48800c0800aa98938c0800a1fd8bc00080800b2901c9cc806a0805ced01e3a8840a08006a103a41480ae08001f309f1a883b40800397019910801808003cb1a62c0804008000c11434c0800208020ed00c97c80163e39d000600803bb9006990802c0800611006b6880060beb517000004807c093470d00000c803e2b1428000a08004190f0804803004308c0006168fd8000227fe8400700815661000354805c08021f10057648004174d2c0006080187f0047588054,
  0x86ee850001708022083bf750004bc80120dc758000c4c3530005601f934000a0833de50005708048060360005a081b97300056480480802849003a4480427003f800540801511005e5080600800119018db08050080518f008c90802472c868004c080033b1452308068856ae000b80820753000210805408000530c2e68801a07e88400a2da7550004e154454030c082134d0007fc816ca24e24000608008f9032658807ebc5eb40014091e4400780800347a5712481200844051000284802a057cd0001208003c7014b3c801008006550075b4806608ef800078420db0003e0804c0700074c81680800907394304802e0e1a38002a08008bf00a35c80864e1eb8000a080139110e114800608004bd0452b8801802e578001808005fb547398804a06af6c017e086adad00004880387cc1a804f00806f0d002b68800808021c7000a88804e08018550018748058,
  0x2a0150001a10a0b4003c0806d2b005a94801021258c002608009710057b8805e79026c0024080035f00744c806e13cd680010080046900a5a88068080007f2933d88004025e600062606044000a083240d000168802aaf050c004e0800c0b1a2db8802a08009c7085d948002080136d001300800a037ddc00da623788003c289cc000120d3b940018020a7c00220800e950347e880740875faf00004080d80802acd02ac108028080003b098940805a080015108001fd0131dd00081452a4001e08000e908003b90130c1000c08000b3080058f014d9900640808fc9009f6080980297b002fa0814be100031c83de0800fb504f280800483482800140801a7b0af51080160800083022ca4802a21fd50000808002a1479b40800a080b3810012fc800842cb8c019c080914f00495c8012080002f08000d39d3bc1004208002655881148030d3797c000c0802fa5001014800e08069170002d880102f3358002c,
  0x80019906f420807203acec0008080011b1a4fdc802a080017fb42978803a060b94008c0d465c00dc255e04002a080067f002280808c08d3c510000588046150ce400140c2fbc008a08004072fc9208226080fde5004d94802a080008b08007c901bc01001a02527c000608008591792c081ea07a8ec010a0801e3d031a3880162232fc002608013bb0015e0804608003552768348048687a5c001a05ddf0003c0802ea3074ed8822808005cf1d6cf881ae0800665013bb480300639cc006e0812f77000bb0801e082fb810007348024082a197000344800403795c000208001850ed6208036084f72d000074805e080c4eb00031880140802f29000650802808003d10800409008581002a08a6aed00003c8066082619d0002a0801208000ad01926c804e080c6b3001920807424f30801da0823d770004b4808808009d9005afc813e080012508001df01306905b4501b90004c080044300a63880021723ac001c03a0bc0096,
  0x2ff4fc008cd237fc00820800025150a80800605619c00620801cb7004a9080120827a6d00080c80160804f49000ea08006303ce40018022044000808008e95d0a0c8064080020908002ef01244500440813c1b00052480340986ac000e080010d125240814808006f700435080ec076ee805fa01c52c006a0505b0003c080061118ae7881a00804d27000f28801c361b6000240812095000a988030080008901a7d88012584724002c34e1840024d0afd4002a3cf62000480802e57091010805808016f702bfe0800608001cf01956c801e1875d8001ea7da44002c082acdf00005c80520239a000ba01bb34000c01f9ec00205462840040080059f002ba4800c48d1040014080c6970027c4803a0867841000060835c0822b2b000098807008001670284888054080036d091f20806208799f700012480a208003b3042178800a081002d0009e48012b259600060,
  0x805cc902902480041c5504001e26bb180020080148d000db88004080001f08880080608a2c4000aa08007090580dc839408039ef0003fc800c02c0ac00320800047080006d0e1f99000c08010e708fd1080240800a49007eb88244d6b5a00062084575b00004c81746444340028181f8c00024ce7a0003a080429d0041dc800c17ffc4000665fd18005a080108500ae6c80420562b000125cc45400ba0800aed002e08803208002c53d2b5481180800d0100212480c81991ec00160acb480062c163cc00040332c4000801ca5c000a08754c1000078805c0802ed3001c00806608003e5166544811209819001b2080009d0b1644804e0800bdd001450802a256f7c056a82c798002e066d740012080003b080009d05d64900440800463125020801208029830a8ca48004080022d00d5548006a143180036022dc40006933cf0012e08002650800397009345001c,
  0xf99d8000c0b79600030034c8000d2062e14007e08003711948e08018249d500044080108500566880fc3c10d0000c8925f8003a084d51900039c802a085df3b000150801e080345701ef9c8018080085f0027e4801e080082753bf0880360805a67000714801209a5d800201a6c78006c082973d000500803c09e7c8002a100001fca72ac808408002ef02be7480e2080166f0978d880300800907007848823a0849e4014608000956e8268800408031390006008024d7b87801a403975000080803401017620803a08004193649bc80500813bdf001694808205a70802280800acf156d088174793cb0002c0a69b8001e08db0ef00002c80180800137162dc4801e0801537232d30804e0800a31049da480e408a054300001c80220358c8004e08003f100954c81160ddf2000fa2b538400b00a10840030080024b3f367480e20803aeb04e078812e0662740120,
  0x3c9b640036950340001e2d52d4000e0801127113878800608032b700bccc806a9d276800300800fa75352a8800ccb7c30002a0801d7b00a29c8044d556ec007c182a24000602da50000e0804f670005fc8004083b29900009c804808006a32bb2f4808017a284003402e64400c6d5a578003c4f1970001e01eb9400ce08002f502819880120e5724029e3103c8038c100006d34774083ba333194000a097dc7d00001880060836940008886c540046072db000240809737000b88800608000b56bad14802008002e73c88dc800a0807cd50013c8800252d824000429c9c4001e0559e000505333800004085e7800bc08003fb58b1008072080015d12d7548004080024139f0cc802a08001370800581024541006c080179b010b18805a125d6c00980846f6100044c8078928b64060c080016f2453cc81e0080663b0015dc8022,
  0x80149907bc58803c3abca000180802f0b000a10803610d6fc00280800d8b01850480060800be1007128812608007519ea774807ed2e3a0009816e8b0007627b904019208c820001e0320dc000e0801093001868803008000ad1a1f38802a081a4b300019c8030080017508003b90195ed0012080020903773082b6088caa10000fc81520800ce309be40820805ad50007e092184006e0809f23000338800c082335f0008c0800404ad18000e0a32bc0052081087d00043881b00804b590005e8806e04c6cc001008050a100246c80380c5c54004241ec18002a0cee6c00109efbd4001e08000a30490c8801e03fc54002009ef9f5000014805e0804e2b02c7c080c209dc7c00100802a9700330c805408030950028448002062570005409702800725bde6c02680819c9300069c84640800fe902f8e4811a0800ffd032d98801e249ab40106080d2610002708012,
  0x81dc8900129c81ac07a9a4002a080afa30001c080c0953840004c082f21b000078804a080123100400c808a4e248000429c2bf40070080003d06741c80540800025080023916601500440881a0300004c802e0936225000030802408008ef0ee998801817e75800ec0837ffd0004c0809407303802f4401e50007415e7980004080080f12d740803808028df0044f080423c3c6400520804db1002958801e0414e400440802335001324800a0202b0002a08005c90542dc802a0492a800c8062ab8000a02b7c400ce949148006c080035f0469908016085e6c03b008021dd001c3c804e153b38000a080032901158c80b408016e50542948110080017b00d89480c4080037100990c80840804e370352bc800c7c72a4004a0cd250000a080004308000b30f42fd0048080227f0007bc800208008dd16af6880c4080001d08000bf38b3e1014a0801b9d00131480a223f028012e21272c002a,
  0x8015cd00a8f4815424e1fc020608000c1024c808226080004908006530783cd0002028f70007e08ab60b000064803a0802353003540802a14b91400360802867003600801a080015103c88480040800d8500204c801a080028102df50806c0801a6b001648809a0800a851bab9c80200810a11002efc80100800c2f0024cc8096185088001808018d700a99880240c91800032080501b007abc81720802d4d017e08800208262c100059c814a080121d2b2c20844e0350640104080834d0004e4824a0d1f8800260805d6701672c8028576f3c0024080136d02fbec8018080050b02b89c801a031ca0002808010af011eb080b00801d530320f080161eab6c007ecd3518004808000b30f1608803c07bfc0005c9a8188004c08077f30088b08006209e5c002606e4b80024080006d0383f08046080552b002514807a0804ce100109083a0080031d0192f0801e080109300168c80384161ac0196080a7bf0023288066,
  0x8009eb1585b0804e08001eb34266c802a783a200090081c38d0009c080385e5dd00022080015b08001cd06e70d006805c104003c080020901c5bc83400807b010012fc811c01cf7c00d20800a39ba69e8814a0b0df40042882430007c08000fb0138d880180800925251c8880060ccb94006822aaf401007e2394017c08015c50012c48010080178d24ab6c800c0800b47016a4c801e08003ad0cae60804420406800400ae168000608394670000b4808c2550bc008a0800b150015a0801608fd27100003c808c0838da7000064836a33bc58015808018a7000f58806608004d51764d480820f84a80026080021d04fb3480480f5c44000c04c3dc00460806b3901a20880140af120001c0803b23000ac8800c0805897001050801ac3d064001e168ca000280663900018128e20019a0ce8ac004e182270004008001c12fe35080960802e25030f3c81b8,
  0x33c20000c08043270003c8803c08003b924a5508076080332f02ca9c8086090cc8003c0801f0d056c60816c03526801261eb3f400145b5c74004808004a30276448030080038f015254802a080253d000e50807e085e5d900006481205c138c04501bc0f4014208001d3089f70803008024bb007c50804408000492a5828800408003d7d8b400806808a41000060f014c000abdb8b0003c0800935383ce88018158ec80038080bd17009a588010080001f651dc8800e08003d100dd0c801801a584005e457350002a080146b00bae4801a063ad80180080017507752882108fe748006a0800665071c1c801e5d15a800b00800641009d28812608051a7009f8c811402f82400220804d05020a00800c08001390b0838802a08015bb32868c8006021888004808a8131000078801e08001670227f481f408004270051a480482787f4000aa4d390001eca66d40012,
  0x4aae040006170e38000e02fdac006608000b306a18084620746cc03ee0800c830dab20807a0289c4000a029838000803999800520800409005ba48030b88fcc003201a7e000b4071d980010080037313525880120da22c001227ef7000200800823004870802e081292f00059480140a6544002201fa2800140392e0004c1970b8003e08015110015a48028080058108f73c801408005cb038dc48046081d869000078803673d85c00a40806b930040dc80a682234800602c3f5800e02bb428003a0807d3b014694800808001fd09509c80341f941c00260800c5b00a550804808006a314900080a80847f2f00023086760e4e7c001208021950c6960805c049d78007c080055d002f108048080016100aaa0806c17da9800a4036340000a0809929002d24800208023510080a8800a08026530ea0e480180817e370016148002,
  0x68dff400420800d2d315788800408006079ea4b080e001db900084080015100d7a8815a0801393399414814408526c90003248072080085d0147d8801426e5e000060801cc90052ac803a037fe000202851600030080137b0b43408012080097768787480d2080019901e3e8803006b84800700820f6b0000788036080821f00048c80260800bfb08ec00801c080096b01f33880c008040b10009a8805c0d1f30017a5c1acc0010080398303c414863c82734c001ab3ecf00004209598000e51464c0048080e6b700611c803c0a2094012c07d384000c08012710df5c48010080a3a900087c803c213cb4000c53cb2c004a0356f0006413ca28003063f888000626d894003e080003b08000b5045c4100349a90680038080268f01022880180804a8700d118800c08001010261e08004c86b6800480b3ad80008079d48002a08088cf00071c8058,
  0x800685007458834e080289f04e62480260802581019c408066080062b01cf84806c0807735008bf480460c48900068080148d0608c08042090841f00001c80a608003b91ed8f0804a31655c00de4d17a0009a080028148921c80fe0934297000010809010ceb0001c07cf380008068bd800a008016bd008478801a0804bdf009a6c800a080ca01003f008006c12b04004a08362110007a080580800095045cf0802a080080f0079bc80b43b5adc001408010f300118480760494a00042080040f0097bc812208013ff038c688376080026b14865c814a081aadf000f18800e,
]

theorem S0 : RSFrame.seg 52065402000000 52065402998680 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414410100104514014515115505540011551504514544544144155455445154505105154555155145455555444154555114415555145545515551555555154115545444155545555555545555555555555144551555545555555155145555155155555555155555155555545115555155555555545555555545555555555555555555155555545555555555555555155555555555545555555155555555555555155555155555555545545555555155115555545555555515555145555555515555555555555555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065401991808 0x0 D0 7577 = true := by decide +kernel

theorem F : RSFrame.finOK 52065402000000 52065403000000 52065402998680 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414410100104514014515115505540011551504514544544144155455445154505105154555155145455555444154555114415555145545515551555555154115545444155545555555545555555555555144551555545555555155145555155155555555155555155555545115555155555555545555555545555555555555555555155555545555555555555555155555555555545555555155555555555555155555155555555545545555555155115555545555555515555145555555515555555555555555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065402 * 1000000 ≤ n → n < 52065403 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065402000000 52065401991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065402 <= b) (hhi : b < 52065403) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065402 52065403 RSData.cov b hb hlo hhi
