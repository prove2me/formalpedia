-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065259
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:34.861123+00:00
-- url     : https://prove2.me/submissions/721e0fe7-1453-4b01-bf58-f3979e56bc83

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065259. Every even n in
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
  0x142ea400660229400042be2cbc0016ae4a70003c0800eb901d8f88036328dc40060278c4c003008026290005f4809608004938b44608024019e48002409cf90004e080944f0068f4800e04a37800300a160802560800f47015594869e08010c1006c1080484ae640004608055b7009654806e204c88009603a8ec0046080067f0788a0801e0a6b84001e080277f0089288006080be7f008bec801201a6b8003e019dd400520801a23000dc8806208050e30048bc800c0800233a01b7c801c08031c3083d24804a0805aa90024d08036052d84002e08037a907cbd8804208046e5020ea4800e08040eb008b58800410a340003608364d300006c803208087170001d0802a6cbdc40010080177b0d24748012205de8003802a758007c08001391c97d0805008009f5001fd0803408003f50076988012082914700015c8050196d0c00be08052db0004989598,
  0x4f8cc000e07eaf0005e0800c73007ac480a80801b2303d46480c602c4d80014a11f500118080031301098083a208008530037a480680801da5000cdc802432be2c015608082f1001798805236e5ec0026042338003c0800259184f7080185d2f6000123ee3ac00ba08085eb0002388150055838002408000a7a7a9e0800c08001cd010d6880e8059b080054080007f02f9108014027e78001001c488001e3cec1c0060080094f01fc5c801e080042d006f90802a3c249c00260802a1d00497080484d51e0001208009070761ec801c0800c89001fbc801a08004c129c870801203d4440016085e9c90000c0802c080138700948880a60805527006bdc80240800293006b94812608019b500bb3882ea0800199028ce483960802b97002a8880720803f6700069480d2bbfe80001205f44c007208028490015c880cc0800af102bf60800408b1055000018801e080132d02d2c48008,
  0x3549f0001a02213c003473d484041008051470022e481ea1062c0002a0800283006b4c809c0800581046d34804e08005db00388882487c1eb8002849be28003e087384700002c801e080018542a480803a086acc00020e6e18003c0802e9300a0108004080de6d00640880420806a8d000ffc80360807d090001c8800c080001708000359f8581008c0d590800366c1ad401080790e40016080f1e70003c08014081bec30000c8800c083c20500008080ee0801e07069654800e51e09800be245cf400603ae42c002c1703840060b2e9a4004038cc1c01fa080031d02864080eeb921dc00d808001f39eb5848006c80f28003008018e501309880b008011d7004c4881bc080013702be1080900801915013ed080581a32e00228080ec5d0001b0800c082a9790003d88008c80e58000629a7cc0028083f21500009c8002080673700e12880480819c130015e88016,
  0x498f4001e0279e800220e99c4003208108c100548080a8054e50005a583ba4006c08005a706502c803c4f85e4009a024d08003c059e80007e08000f10800265021bc500de080249b0071588024080317f0079808036063f540030080068301200c810e100248001e077f4c003c080546b00639c804406736400548eff640088b1d11c020a080064d00447083d214187c00020827e8d0002088018125d98001202ad84019208034e106ad5080b209da40100000c800608002930b250080020800e1d0046dc803602f0b00042080045508008330037b5007c11dfe4000808070bb019bec803016efa400220800029080003d0a22a1003274ae24002e080004f17d72080c85c5d50002208006a10089ac80060800107083040800814beb0004808012b3000be08028077b5000680836a6100020080600800097d39b4080040802ce30017b880560804e0b00d4e4805e,
  0x8002cf11b81c804208007578633f08090040ff0027c08bb9a3000028817419cf90001e0801a4d000a4c806a0810c00200082d3cb000140812c4b2ff80064080022d03cd208008032bf0003cc424d800101078f80006c8add40036080001308002f910740100182edbb000d208238450001d4804808052c702ac24801e0e24a00032080392f001504800a0801aff002328801408b2400046080033d115404801208022ed000cf0802a0b20d400020800a7b0cd198801c09ee80006c08000e304879880aa080624100821c802e08f51a700004880303bf958006008008f9004698814a0803af30009e4828a080b23f000530806a0802b7b0304ec800e080033d017a4080f40803e0f01e04880560800265814c048078078a6c00228e3b7800080ea128000a080062f0034bc80120a60b000ea06627c01400804f4900a88c817e01ede00194917a2800180806b9f003bf88012,
  0x1b1f1400140800bfb0064e4800a0818d3100057080aa08001af00e674815a053ec8001e08076b700c27c8036080002b4e3b40802008f480003c03c6b8004e459eb4005212e4180050084c32b0002a88022850344007e0809ce9002f58807204cadc00e67246e8002e08003055b11848008080955700250c80168eba20006608051f7005db481d608011390180b8810208034ff00187480340815205001254801a0867c8018c0802831013b70833c30cf0800be08011a746c28480aa08817e10000b880100e6778002a12d5cc0012080201b002070809c080198108faa88008023ab8001001a418000251a7d4004601e618004e019b3c0014055cac005e08013eb003918817008082d5000208804801faf802f85dc5b800020908cc001c1f09440006badad0007e080160700df44801808704410000fc802a100000b08000d350edd1000e,
  0x2ee50c0042096d9b10000208016028a64004429558c0054d21b7c007803c23c002e080089f10efa8800c08038410320a0805a080010700ec04808401a19c001e08418db000498801408009890038c0806a08c30d900005481566651c001200a4b8002c60669ac00060802719062ac88024080071f0029e08004080aaab00088880ae080047f003114832a26c74800f0126ac8005c020f30005a08000bf2358d4800a0801b8310aec8801856a078004e080033501d1cc8012d85fb800080df7a8000c08019790b3fb08138080191b001d008066095dea300002c806c080bd0d0005bc80281454f4001408001673d970c805a0802e6f00761080a8080079d0083e08054080055101dc7881000809bf9005118820c080017f038de0832e08001eb00f5c4812208b7fb50000808004200000708000358c4b59000608094c00140295fc00240e3fcc00a6080b3030011d080c008069170030908042,
  0x8a8e9f00001c805402833c001c08024df01dd6c802001fcc400060a5380004c03e1d8008602f77c00481910cc01240800ec3003c5480140412cc0114080680300309480a6080024b2fe69881dc65d79004000801003021150800e08002ef08002f90110cd00040800377c2fc1c80480801069003aa4802408071950031ec800208028810e1490805a0463dc004208013270031788054081c50002808015c5000a8080b603550400e20818f590000f0808008005db009bb0806408023dd023238804a10e904003a08001f301f68080a8086c70d000030802c278c68002a0c01540022085c2090000c08092c19874006a3adb08028403de4001d40802b99001058824a044c7c0156073848001208009f7641f1c806e0800641022b888024080a4b90012508060226ff000400802e030061b08078080085d1562a0801a08009710080fc80040376ec003c080281b0050348044,
  0x8000df029fe080720804dc9020bdc80401ffefc0048080038f08007c90057e500360800f29003f00809c0802da90081d880809c56780010495108000808006c5038c088030080003d0ad09880180800d8b0065d8807c0800b9b038d90801801dd60002a0805c4b00131480681d788400180cd10c0226ac8fc002720e4eb40246087bfbf000050812c2043880186080521302560c802a080bd8f000688803408004190049b0801205430c000618d38000240800f530032b880240801df90649b0801e61d06400182b920c007801fe9c00262ae408000c24a73000180ff100007e080006108000df08674d00360805273000418800632aeb4002202c89800240801505002700803608013df0052ec816202d9900104070f1800a0080228500c85881680800e7d01b7688468080011b0aac58804a0802c57001ebc80220800b9901dfd0801a08000e550a784800a1b4728000e,
  0x80a079000cac801608011ab0501c08042080a1e30004ec80540800607052b54806820804c000a020cd000905c1030002608004a3b92b5c80040800c91002874800645f15000360fe88c003c0800aed00d59c804208005ad006018808c083db0003a0804e1900062481aa080040f7c903882f621acf4015c080033d5191f4800a33f6300012081201700054c80249cc2f40006080001332953880300800f17007f98800e08650ad00002c802e08463450002a0804808015cd06045080320863bc008e090a2a3000030800c08004a334fd88804a08771d100013480960802335048668803408006fd35e710810e08024bb00137480081171c40022085778700006081101d7b0000100800f0b00366080a40ea1a8007e3810bc00340803277090684859601f4d8000669ee4c001008003fb0072fc8044aa6ad400161d3838008c0800ec30ce710801008001cfcb697080a808002c52dd8608020,
  0x40d4c0008142c9c001c08116030001ec801e2a423000cc611238001e080444503b424802a027978003613344c0018031c1400a2448d280008080813b009ba8801c0800139054060800801c630000a09092400240802881057e6480320c9610004e080136d20c5f482743e394c013808004a3004c748290a9a49400f48b2d44000c0816853000b1c80260800455010f70801608036af00458480060801951036fd88032080006724e7bc800a7911c0002c09bfe0500000880dc263b50017608001b700c6ec823a082e5050000b080060298cc00283f45cc00240274d4000210c0a8000a044f040002082b10002230396c00684aebbc011a08005c906bb2883780b4cdcf000008812008005cb207ad8805e3824340018080351703453c80420630a8000806b4f8000a26a474003e0800c9d0038f8804e,
  0x497740001c08001c100e8f8803c080001f10509082c403db48006606804c008c080038b0e752c803a080229f04aeb080320ed25c000c080018d09bbf4800a0800515361e608008068cf0000c08001a51e3ef8810c9b4120007e08222c10000fc801436bb9c0018080565f00049480a616fd4000c275f26c007e08001a300a7c08208080032900d350801a08004930800641003765003a081e1510001f880720804417007e848044326324001e064be0003c03cfc8002a4e047c002a080485902a140800608027b30006f4800c08005cbbb9aec801c065f040084080601100444c8026080173300e29080ae08e0d8b000074801008062ff00de6c801208000a70460b08018318840000610cbe4005a0803e2f015600802a0803ebf02196c815e08aaf8f00005087920c6d8400baa4ed98003c096160001008016d9009240801457609800220803c1700888c80080805e070122fc8028,
  0x490b4801c40f9bf0005a08047bf009fc4801c084c66d000114801e080148d0a0788800e19ab9c003a09a9980008ad9278005e0801c990077dc801e080023b00d590801e08006a108007bb00285d007e4e08e800e6041f6c0018283cc4003a04b168006e4b45c4003c08002ab0066bc8022085d731000030800e08025bd01c8c4803c081247500025c84b00802fdd00088c80ae0801e890131c0806427d5180050020858001008008290028388018548928003008033c101e528805a080016107b714800c08235cf0001ec80060830911000510801a080a4ef00d334803a08003f10123d880b008054c50231588430080019908001f30a1fb90026080742d018cec800a820f08002c3a0630002808004430332a0802039db2000120a206400decc194000049b9508000e0f4d2c00280805dfd002694804801e534021808039ef01f7fc804008ac05b00002480180811f3300024c800e,
  0x80004f0b68a482640802ec1006dd483da2c58800048141110001008170e10007b080140813523000358802442ff20000608005778d089c804e19c9e8003610ceac004208003970cad9880960801421027adc8016830130008a3c54e400ba01cba8008a082393900020480600801307000edc8074111e7400180f3dfc0124080248500e40c807237deb0000e080129706ea4c801608026c900ead8801408026690073a081b603994c01e40800cf70990cc82c60567e0008e85ddcc001403a6cc000adbbbc8002608005930049b4801608f50f3000030800615f41400480274bc001a08000615c8d0080780800f5b0015b080520801a0503896480c808023590222a4808204b25800080b723800d83f0698003a3ef73c0006082d0fb0008b883440800ceb091b708036562c7c00de032708008219b48c027808018eb1b3824802e,
  0x84734d0002c080580801e0b000a5080e63220940012080871f0013a081aa1133b400e2080158f007968803c3448b000d208001a5130e84812e697c3001c80892723000080816208001eb008fec81020800bf5015f6880be025314002a1b760800060804ed702f34c800e7f09c00088037470003e4e55ac000a080035903066080a8100004703c7508050080484700121080e20800abd0030b4807e06333000306eb53001a6080004950a67c812c080ece90006a48022048d08006c74295000ec0806e950031b8800408041f3003ff0804208aea2500008480e0080139d18535c804808b9c4028e0802065018e8080700c6de00018075ff000180d9d4000a408018b30d133880940801ddb01ee10803636b184024c797a3c000c0800a31844e9c804408170530013cc801001eabc002c080028709e18c803001a3ec005a080146f006860800a080033b006cfc8048,
  0x2b96c006605e8e8001c0800239080037100645100020806e8900022480340800af1122694800602fb98003c080c7f900582080020801d5d000fac801001acdc005a02029800e6080019908004c701d315004608045a30047708048080263500762080121506fc0018080039700f5c4800608001a300e940803c08db280042080becf00054c80060811ce9003408800208000c508000e902e035401c0ff38400660e3e50000c0801d6913d9e8802c7b784000842159f80004084ab810003f080f0561270000e08913550000a4805408006fd39f07c803cc8731c002803d77c00a81ba1ac021c1a787c02e808002a503bdcc81fe080100f02b83080e411ab5800205e754800360b5a84002408090c10061248024080041b06acfc800cbf3e6c004c228ec4001a08083d700cb18806008021490d9508800a0800139080026507031500309c8ebc001a0807b350020608018764c500018,
  0x98fa3f00001880da080bbed000754802808004430599f4817c1800011550a54834808011fb08062c811e084d3d500003081640800d690043d881020808e7f000694800608018c71237788016080045d0033cc8096028320000c2185080006080005908000c70484d5001a08015c11e3f0880640a2f000036080235100fedc800c03e094005405925c001a0815ffb0006e080c6081217300013480f46efa9c001a05cfd80228088f70d00002883ac0801e2b001b30805a08004cf01719c80c208008e900380880460bd7bc0072080658f0221b8800ca4853000181183e0003603a6a40006080170f00c318801e05f2ec002c0800abd03e384800c080094f294f14805203f0d8000208009eb0019e4804637054800a875e8680026080266501930c80dc080003504c89c803e4bdaf80012080151f0155548030360d4c002803027c009006009c013487e68c015c08003fb01321c85e8,
  0xdf8b400560802735008ae8803a08214a900009c803c08005e70b2e54802408005dba3c0ec807408e974d0000148292080022d0146e8822a08a46db00005c804e161db800be08006cd10bbac80ea08000d3138258800805a3c800f0047cf80030080100f001108801e080002908003c70916f5000a03a458001406c9d0001208000ad0800313044d3500c4241cd4004e055d880066080585b000da4803803550c0142080007108003df07e0d900b008097f700ced8809c085cab3000070803a08039a101d6c4806017427c00c2301b98047413555000b2080074b14ab0480260804b43008b0081e00f634000107a0e2000380805623000410800a4d7c540008032d04000a021288003c08007f70ebe008098b3a29000aea4a7dc003008009e301915c800a0800b110bd90080062c715c0096066948006019c398004e0802327005a0c80060821c83000ae08020082f9cf0000a08004,
  0x17c5c400961fa020004010000139e9d6080360dfbb4000c08005a70049448096080022d0100b0809c08003cb2e90c8803604f5b400f6a786e0005c080187f002c6880760802b4b0233ac80140f60a4001608010390153a880420937a400b0080e34d001bf481f0080016120fae480860800b650ecb18801008018f501aa18800c4bf420003808007098a9050850a31b5fc00ba12aeb8001208c88f900007480a842e03c000a084348f0001e0800c0802d9d07d8c8806616aa5400240800eb9006b94800e374c98001e0801b4100502c817835a804003c95955c006cd8836400020200f8001c083005b0002a0804208010f300dc5c804a168608027c030f10014a2b83bc000408008211c029c80360800175080037301abc90012383b140012080002f0764408018080591b016fb080440803581002be88052080085900999c803c2d5cf4000c080629f0074348078,
  0x3bb218015e08007131d849c802e0800ab502acc0809208000a308000d302d905011e153ba00104080009d0401c8825208582fb00007480d20fa1f001b4ae832800187c5b58006008003ad00a2a8803e080b8400240fdff400ba0800eef04160080f609dd33d00001480344b714c002a07a1780012081723900009c8008ad616400462140f8006208033ad0009a4802208025ab016d1080480a4d00001e08002ef627e1c8026080405d0004b8802408000a302255080ca03591c01b20371a80130121fc8021e08004fd0797fc80280800757018b6480300809dc30004148066081ed8d0014a0802608057a9002e24845626607800ba0820cd7000214805808001a309c564800c670eb4001a080148d111a48806c0802e070009208018431db0000a080010f036d8c800c08016c300318c807e08000b5080012506fc49003c0802cef0069f0802c08004c7012f3880582b1fe8002a09b27a700000c8014,
  0x5c2da000080808b21011f5080340802b9900064880242d6ea000141a3498001c080201107068080360803661003f54803c9d6fbc000608001510216f08074649af800b42010400064c8d1f8002611401c00be082e477000330801a1120b40036080003508000a7086031001008003353cd3b080360815f6b0000fc808a140af000202195b000580800737007f80802a08001610405e48030080aa5900cfe480360800107024f6080ae08028970270cc810a080013708001eb0114d100a608018eb000ec483c20252a0035e0800d4f3764f48042080003509b0a0c00c08005111fd1a880382af098008e14768400300810e49000b34806883da84001208008e1002e1880040800bc300432080180917b71000030801808001371b438080440800a99002c38808218522c001471b54c000c0800e7100299c804661dc8800020803ae1001184805e080006708001f702abb90098d1337800361499ec003a,
  0x8006a10e8b0c82a203278800460800f0752d1fc80601559dc000c08009ef00aca4803829a4cc001608008f557f288804a0b560c003a0800da3055d10801e080465d000aa4805a2ecfe00014bc8bb8000a08001fdd3d274800801b31400162cf748009203450400ae080f2650020688070080199301ca2880ec0800265077ab081c004fe9002de0801bd1002c5c800c01c1a4005a08002cfa286f882584f1c98002408010390031108004080388f001368803855cbe8011807a8c80008080361105d538803c05614000360c4c9c01420516900030080007f080041b058231000808012c10deee080220800cfb45bb7480960802bbd044fd0801201a274002608002c5008c00803a0800aa901d4b4802aa38d380044080003b080059506c951000a83def40084080091d0643d4802a07aac000a2080038b080059f004d6500080800bc3020c8c85b20821563000668808a0804a8f001274806a,
  0x80f8dd00029c80247afdac00c0127ec40130080178d00e91c80cc90567c00480803aa900648c80180810967003c6c8090028644000e08001cd00d9c0800a082e06f00087c8020082b37b0000ec80540cc6f400240220dc003008025f902477c802a0a74e8002411d28000180800515012a3080be03300c006820c6bc01960800aed009618803c0805eaf01146080cc022ae801f8707e08002608120f50003d4806c21dad402be08004bd8ac66880520fa0740062052030003c05ddb8007608003f1040df480e608001154d4e2080d8080279d005210803a61a31c00a20804a890068588062080174100f89c80480809c2300023c80c608017330f063881180adb08004801d95800140813801000c10802e080247f008dcc803c08025e10009248014080132d1cf96c8078442424001c08018d10d7d3c8032080016f20a24880e20818a5d00216c8072027cc00372,
  0x80b0870003188050080013d01acf880c604cb94001608000e5037bc0800230e2ac001008003fb226884802c082c56700005c80e40e6c8400820c6ca802b80cb62802ea1093540004038d3c00060b42a0001816da90002c1bc6380016037e0c00060800029080002b9688e10008081aa55001190801e31f9b4002a08100a30008c0816c082775b0000a8821002335800500801bd9003b08807008001752a2c2880060800151dc1ff480120818d8b001908805008782f90000b880364a0e7c003013cdec00d2095d44100002880ee0801aad1d5a0481f808054e9011c348128084d8930000448048021ebc0022440da8004a174ee40036080143b002f78804c08039290741008092080028d00a6b4801208006653c4c5880342309d000d80804dfb006ea083660762b400f80d16cc002e36e56800440805c0900a40080160800a3d0039b480120801ee3014e50819a,
  0x517aa80042080008309202480a6236ec800fe080432504807c81e60800ed10dddb0813e0a35a400040a746c0026d7b040000a08014d5099624801248ee680006080007108000fb126bf500ae01b4200006081e2a10000e480260800f430040b8802e0804e530004bc80e6080022373c9a08370080030102a540807e8ff9f400360cd15800060800281008a54802408015290453e4800c080020908dabc81280805189003a548060080ed7900131c8024080052700bfcc80520800503d57c508024080119b0d4208806608001b703fad4800e04ce4000180998937000010805e0806d2b0004d48008082d7bd00008c809a0801bd700fd50816ebb1e44023c08005f3164e948060080b37700027481360ddbb0007e5abe4400140800cf108ee64804008001af06d49480180a51ec009c080035b00ca2c801e084816d0000a8800c080a70f0040b080b408000653ea91882c0635c7800300867f800065ed4ac0022,
  0x1401cc000c08016d300ee8c8038102e24004811fef4000cc6991c010c084584500021c84227066c000f6080065b0497fc814a08009fd1530408058080013704ee108024080326b001038804a0826527000a9c801c080371b000b7c800c0800313005a248006656d18001a7faa6400581b97a4006c3355a4000e3aeb000004080006d071568803e08008514788bc80520808ab50005b8802a5f4e04003208005f330f0e0802202affc011c644404006608009ad10ce88804e4dd8bc008a60222802aaadf3dc014002460401421dc19001c8080007f0297c0826c1a88f8003a080006708007cd02b795001e04e798005a01b054007808025930016ec8018429f54000208007090fdfa08046026f040062033470000c080bd8b000148803c080017b163700801204e85c012a080087102c8088014048da0006c1c94c800f0,
  0x803455000804802c01ecdc000c2bdaa400540806f11013a8c80941caf04001e10d68800f883ee38040021b4d800c60bf454006c2dd584020a08353bf0000608012179c4c00f80800e71001c248018080db3b0002ec805831ebc4003ecffd9000060ecda40048470cd4004e0800bb708e02880d210d03c005e0809cc1000978805c08034a50162a0809a080be09003edc80541a3c3400260eb168005808062db0004f8808c08004551c0f308042080158f0014e481628f44e801960712bc002c08071ad0083b480600801c8d0cb344805e0815dbd000738813a06588400282c4bdc01e6080014b0105d8802a08001df023c94823a2557b000320acef401360801837000b40803e08e484001601a77800120cc06c000832af14001808347450004b481181e0aec002c081ebe90000bc80420813cc90019a8802e,
  0x814a47000cf0806801f2a00016080107b01f3ec800208ecbf9000010801608039dd0010148030068cac008a20d870000207fdcc004e0804df900dcf0808a08092c3000ddc801e0800f0b096fe080060802cad00836c8060080f38f0002e480840f8cfc01ba0801ddb09f4f8815e080009508005ad01ab4d01840c50f402d808025430b20ac80542037a400a6081b8cb0000f0802008018d703adb080460800eef00c03c80080801d3f0029a4801c08016e1001a4c803e081702d00122080120801a7d11179c803c0800eed277c9c80100ab892500000c80300823a830000cc801e080071f003b58803208002dd9422d48046080011b24cf1882100801bc5015b588270080276b019ab880ec0800e871fc340800408167f9001c688068034628027cd4e6f0015a08014a100155480260a4a4b1000010800a098b77700002480547b2ff4004e0803215003138800e08064c9003e3c801c0800565002afc80380800757003bd4800c080395b044fd4802a08024a100d3288052,
  0x7a204003c18f55c0306080f455004900803a080139f00dd048050080010d080013304847d01fc0800b6f0119ac80360615d800de3a3614001208322b500013880080801d75091f28801c0af620007a065c84000a080155f001608800ecc64cc015a790338000c0813ee50001508260083b8f1000370802a1fc18c005a035dc8004808064490002d88010080014b040218800e08001b700a4b4803a08101ed000a0880f05c8ea800380a6f131000008803c0800abd011d2080a237786400bedb0420002001daa0000c0800a7f670058801c143730009c031668032004d048001016057802ba0802ec10080b48010080028d0cb184800c64dfac01102ab95c003c084887b00013480102e1874006008025ab00078c804a080be8b006b008024512e88018c100001108000533224e10004231138005408552a1000030800c08006070164b8805008161230001188004,
  0x80037300bdb4802417e8fc001e08009e3077220802a0599ac003c08002bd00db248026080b791000c68805e08339710006b4804417b39400040806b390114848026080181d26c8308012080a80500049c80161ac46000020800065080010d10e34500dc0802f5700360c802c0801d7b0505fc803608055f3004ae080165464a402700b7e64056012434c000402ee240054080384b00045c8012080263f0021c0808008089110025c0805a0800089801cac8016080035b034da081b608a38d900009c801e10a718001e080016100d4c48032080036d0080d8801e69863c000c0803c170099ac801e080006d080007f02fdc9000408001fd010080806e080b587006634803a080008b08b590800808009f70257608012b74b7c005e0246c00012080015d080016f07e57d005006b15c002208070f90002e88074080625f000730809408003cb1283e884268d39fc004802a71400423ad98800a438d280004808f81c70000108036,
  0x8000a30a6d888018021eb8001205151c0042afff80002a080509f000834805a0800097080023907ab9900cc080115f0be7a0803c0800115017cb880540800fd3344dc08060046b00003208115eb000224801c08070c70007ec80620e5420005a04022c001e088a97300005080e808013c30308a0803c082b495000b8880c802733800a802681800ac41a6f000e4d551d8019a01f2d40352080089b00a41081b2082077d00086c800a08035090210a880140b5e70004210c714003a08007370b4eb8801e08006fd0021e4c09c082bc9700035480260a82d8001c080019900d200803e080172300124c802e080327b0018a880ea0811359003834800608011c5005e088014080214900db2080485e3d50000a907af400b60356f0004e20e96400722b669005b88fcae002fa0625ac003008027af00137c801008285bf0009cc801a1722f8000a0f31ec00c0,
  0xf877c00600b1e5c00120834f1b000070805a08014e70328b4800608177d300215080784800002b2c60cc1a80806c730024f081e61187f4006e08056390011c8804224245c000a09ea90001808002dd62a240805c08000c503b67880520802f4b0176348002080189b0953e0800417f4d8007e240ffc004e135540000c08090b9000468802c080474d0003b0807208015c1000fa4803c2c26f400342ac1ec002623b4c0006a080011917f88c806e096b8a100001082460800b11006a04803408004fd031224804e08003fd144d8080c00800e2f004500841008003b32132e0803c08536f50000e88192080b963000134806c080172720677480340b730c00260812fc1000688806a38ea4c001e09618f10000188038b2d8e8004608009858c3e5c801e0801cb706c33080600211b000303123f0002401dc5800740323200004080006d03d038800808000a708000b512d8f9001208016e1001d748046,
  0x5ef884002c0856e450000748078083fdd90001dc80303c4024000c0827e17000224801647b830001a080002f7ad71c801e0801c8d00334080de0809f61000254802a072c10004243405400be080010f2a03f080980878e09000080813c0910f15000018828e080022300bb2c800208173210003888018c472d8008208000f108001eb01eead0032075310010834e4c0024601b8cc01ae592908007e080a9310001a48050080465d00193c800408040b10014ac808a0804f6d0170a080020914f9700001c803a08e94d1000048801a038c24000c11443c004608116b30046508084452c2800e62028dc0114488264016809fe54001001f2b400180f3684002a0f88e00002080092f02b9fc8034670614003c08012b9027f3c801a0800acf00f1b880a808008f9149ea8803408012b308e8f0801e5d6984000c081b865000114804e5609a001bc0d03c8040a,
  0x9a0ec002a0814d4100099080300800727041190808a395c64000e53ffe0006abd2fac00147d29dc000c0800d8d1d368480b2099eacd00001880180a06f80050020d9801cc0800a63060780828855389005f4047a48009605becc002c080316700282480220827769000840800806f6d0002a0831c610000c4801208079d50006b8802a086a4ef00002c801c0837e770000b4800c045594000208007796283f0801c08003f50266b8803e02f5cc001e08199bb0005e0804c5a3a98001408002dd007b20801e92ac5c000c45989c0046080139f00120080840802419017628805008015f70f546880a008174550003d882520800f5302e08c851ed0ecc8002a8942840052080042539bf40802a080a8fd00bfc480440804c5702e76c803c083339b000094804c0c3a7400a20826ca10002d0811a0800577080080f0041c5002608009e346d4d080280805fe3004ec0800c080ad530001988006,
  0x8132050002b480a2081a3b1000268801c0800925019590802a080281f019dc4806c0802527037ca480260800b6f001978800a080214f001b6c80fc080357701800c8074316a2c066a081ec0b0000f080a4c3ced8001c0800ac10405908024080011b01a9e88048084627300007880ea02db3400080eb7d400661139a80058030c48001a0807b2b00b27c80060800c110014a88028080042dc9b3e8800e081ca47001c9480160f21c000300803e1d052c20802008004a902e2208022080560f0006b4809e0800bc307b4a080280806be1000e70801a08b6597000044805208000ef018768801e08001610574a48002080009d647f68801c13b000003617c7840014080044900598c80a0083f93b00006c824e08002e70800425006371044a080277f00ef14814821c9240072080563f0031f8800602e4dc00020801615005a08800c0eab20001e01bfd40060cd885401061a82480002080062b002aec801c0800fe9051c24806c,
  0x8d0c2700004c802871f544003608076c300805880f6081045d0004d480860806fe9001420810008003e501fb608240187fe00482085743d0000ac80060800119055550804801c180004e080021d17bc5480f00800db70017d4801c9ba114000235eeb8002a08057af00167c800a12e0a0001e06162c009c31359c00249ec97c003c0809fdf000174800e07009000280800443a92b40805088ac60000441e248002004ab8800eea71c84006e08dcffd000020806008000ad078ce080a6080306700066c803208038dd000970866c080476f000b0880220800d3f003a74805c044f74016604c47000200800397068f50805a23e61c008a2c83580060403c58006408000290e6580800c2390880030092f6d9000018802425efc000320802795002444800a0801a21000fd8801e23ab4c00060804ffd001e00803c08004c700a75880021bf8bc003c,
  0x800329039084802621b6f8004e1bcefc009a037518014001cd78009a08078850002348192a66800000e03310400300800e0900b074808e0884db70000d8805008001919fa328802e0d7604006629da2000aa57581c001e0800a39015d90800c0563680010092388000e21f42400420466b80018080335f005788805808001cf06c94880d808006493781988042080159b00162c805608021b3002f0880ae08030a9002c4487d80800a57003654801e087b9f5000150802a0833643000054800eaf2140002a080003b08001df04306d00280473c4002c0800185021d4c804605c3e8001202145c003202e1b00010080322902d09080201c151000540800ce50274b8802420eae00064080013905098880b60804b31012b5c80584fd2ec001e0802d4902d3c080620802e010164b480180804a030033d4808202ddf800080803ba703d0b8805e08008f503cffc8014,
  0x800acf01f65c80123bd468000208384c50001648042080026b18b0c08054081de87000bd8803a5f8b24001808000a3080010f07293d001e08005d100277882481367480624034b200106080184308502c800c1421040072084e3e30002e880380800593003488807e08024af01f43c80040eef2c003c080beb5003ef4801817d7a4000c0800c2f06af2c8014080702700033480160573300038d8812000220807d1d00491480740800a6f1a848c804208164930000b08028081f9d9000360801808000c50cc57080188ed40000200f16400022200000b6942e4808402d99c000208ddce10000708102080b4e3001c8480360ae80000c406ac9803c21df9a4053e087c51300004880305a51780080081afe9000b18800c080564b0011008030080002b11bde08016184b54001a08079cf003ec08004536c2800247243b000020800fa30015f4800431863c001403b7640064,
  0x64e84005608533000b25ee15c002a0801997006fa88012a722240006db1f38007e25d7fc0038958f1c002203df38001a0836dcd0001cc810cb08df4015e03343000f0085278100013081f80804be9009d0082c4126038001c080155f01d340802008a70000160802eb1007194805a030f600060027c6000022a4c84001808001af01d74c808208008530acba88036051e9400f601d130004e08096d30020f4809844095c00b808b9bed00006c801e08050d500d248808c03b44000160801885000b7c800c0800b9b00aaac80a80809007012084803e08006a3143ad0803a08066d1010f2c82c0082fb190001c484240800dbd4d22848068087c9f900002c8010045f3c00300a77f5500000c802a108c300032a69844003a01e9a8001a912df40046080207701dfb8806843e78800068dd8dc0072080033b289ac88046,
  0x814cf5000b3c80ca0804291000e8880140800de503eb70800408000650d0c3880740800cfb0033e0802268c7cc00c8080127d099b0c800401a36400380355f400b217253003020802aeb025f7c80f6082cc17000380809006b420014a049acc001e08000bf136ed080580823f5d0001e0802a0800edb2f4f9c800c0817b8700032480420800685017430804a048adc0036080112d03b950802204b5c40032080050b032c3881a2119cac004e0248e8005c080071f84143080520d3494025a0b28ff1000008834e144fec00220472f80018081a07b001ea8802003ef080004080004f1c8c00805421e988002ac864b400120805ca701e2a0800608021850182c4808006351400e40800fad00f974800a08d67750000788080086332500003881240802fa5020df080c2080701f004a5c806a0807d8d000618813a11eb34003cc06b54011e08000ad01725080360939e0100000c8054,
  0x9bc910001a0900bb300001c805a080258d0a0bc880048d29400020080016700ea80803a0800cb5028e5480b670af200018080025901e3b08082083c6e900048c81c405bd2401300804d2900090c81940807f6d0016dc804c0800095080018d01b715003008013ed00daf480bc01a734002a188f98038a03ebf400601ad184000442b66400200abb4400be08000250b13008030080a6d5008460800c08093010043f8802c0800b5d458db0809604f66c00101226f4005a0809505004650803c08038650024188096029a54002c0800b894099f4805403658c00106fe4fc000608006a300492080200800c6100ec208448779b50003e080007f08002810db75500400801337141bf4801858d6dc00180800d2102e8fc802a0830c3d000660801424f3c8004c08000e308001370794a1002a08023bf016344801a499a4800820800e4b1492d4805408004d5045b348078080034702d4d4818838cdbc0090,
  0x1788900008080017f025840802e020d24007e71c6e8002c08008dd0040d08018080188f01762080120802395018d6c85020801105296868800ccaf02000600800167063ba0803e1c5e14001008045d900080480a2080001d55b180806e0fa604012007b93401180b5884016e080afd5000828801208001bb036da480560805b1f026b2880400a6a2800140e79e000700cb400002c69e1f80036022ea4003c0802653001bdc80ba273730000608064090014fc856a08c7d4d0000508064027948008a08009e3007c448002096cd0001c0800b890087d8800e0802ce302a55c802808004ff00423c802a31702800320800eed021d3c80283ae4ec002402c0c4002c2f7b9c0072d709e0008e0231cc00268a7838001e08072e300e8f4809621a45001aa057f5c00f404b5f400f01264140150056ae40012,
  0x347c8001008025f9001758802a0de15c0012080373f0004e080602239200032081afe70001b4803c344e7c07262708780094beea50000608002b301bf0c801464d27c000a08003a94098d8800e0a7024003a0801a7b01e6188018080187100b9588006080081504194c802a0800685004908807e0801c4b0224c4800c0c1d04001288b690003c080214f010638802c052420005811a210002a080429d015e348026080184d046c30803a376c74003608003f52fd330801479c6a80078021c98007009fb880056087646b00008c805a098d28014a6a7584052208034ff003d0081981000071979090804c088964b0001388006080099b00fd8c80440336c40042080030500bf20801608003f12c7b94803e0a1788002e75be2c003c0804bb30002f4800208005990231e08046080009d713a54802a083b3f50000c0801214ab7c0078080990d0004ec80ae,
  0xbefd8000624deac001e7dcc600058d6ff50002a080a469002d3c805a080055181b3e88014030980000405320800b02dc788024cb40b8000180a0aab10000108066080c6cd0031fc816208002b31cf4c080cad4c1b40012080017f0c79f8800c08169cf000e10800c08001b11272188048216fa8003808009770030e8805808020330383588050080085304c3b8801008033d3056fe880420800ceb001284800e2f3ff8004e04c2bc03c042b08400ee080473500cf3080480bb5c003980800815aa6470804e349dec00283d2f8400540805441000e94801e080280d0c00c08054a1c9280060080bc77009ac880185cf778001405d380004808026c9050f5080700806f0d013b908006080042d611a3c803ed893e8001808006f7260858802219518c00780816b3b00024c803e082f2800ea080050b027eec807e3b02b80078080016f01f0188138,
  0x221208002601f91c0064080c7630034d4803e085f25100002881b007b7a8000c082c423000170803a0800239080026b00f2ad00023c4fb8002e080c4a500111c803008004a301029c800206f8d8002a080538f0327d480480812f7900022c801c06909c0092083dc0900014880c401a0d0011c0196e8047a1af45c002e08025b10020588036080995300069c801a0829fab000578800408000711d44e0809608000475d011480129ac83000140a65c8002ea113cc003c08000b508000e3226fa50018080049302837480140810efb004544802e0806c5501ce60807e0872215000024800603d7e8006c080016701ad00803e08000fb08006fd013f4d008a495df00096080094d00272c80520b14e000480800b51001a1081d6669fec018409699c008c08004c7005794841e080013d05428880320800b2900403480dc0801d21051f24804208001e7014d48805c4c8890003c08172bb000698800a084d4730002f4803e,
  0x8152330000a882180804f09000458802a08032630005b480180f1b2c0064204834003c2ae54400061a8a8800780800f0706286880901ab068001405e2b00096083efe70002ec801c0dfefc0056023a80001008011c30607e080720801aab0c91a482d208a4b8d0000c88082965e74000831b59c004c07e0b4003806dc54003a08f45490000188086036e6c001604b45001400827be70003d082e24b118400660800d87268c00803641606c003c08024dd04fd14802833f744007e08000c7acaf70806c03e628008471c4f000620803f59000454800a0202080042080568300033c802a01a7c0002a081280b0006b4805a08050930005b8802608020a1001324814e040530009c08001bb660378811008027730162f8803408032a7013cb0804e0815c950001148012a9c77002d88dbf2000220310bc02b468d95c002e,
  0x804643002f7c8066080358f00105080a808000df314b8081aa08142bb0016ec8140084f9030000ac80c465802c014608000bf080017f2c99a9003008474fb00017881da080f69b0002cc8136082452f0003a880ce0800427005ac48066311f5000825857140014080cea70002448016082177f00019880480903d81000018801a05fa14001e6c8a6800ac080289f009c0080262f3a8c0048029564002e0802a65000af8801e054a44004a49ef9800340800199098cd08068080fa0d000340800cc99e38003408000fb51a8c080de14106c047a18015000ea08263a100084c80c608007e1078d5081700356b0009a0620f40068080690d014764803c0315940034081a5e70006548012b18c8800181771f800140818f110006b08096186bbc005a08042cb01f5b0805a079e5c002a37f2e80018668038009a0800fb3013c8c8008bb39c4006608047b100d0d88280,
  0x333af400280801aad001254805c0800f7f011e6c8012085344300004080281dcaf0003c05c028003801ea88006011553800ba080051b012c6480120833e150000d0806405afa800060888d7700002480320824d91000068803a0800e2f00303c8062080004308001a3606bc1001c080052708e9c8802c0811a950028108088080002b391260806e08509f900005c801614e4e8001408020270038908606080047f02dfac80a8029b9402520800fb30054d0800a0835cd50000fc80360803d73001170804a332f2c0082082af0100091880300801f0f087168800c080a1e30007208038080049d1811b080340801f9100f708800e280bbc000a31cde80078a6d8c8000e27fe5400c43dea2c00064a9ef80018080010d08001c90c7099002c038150000a0800b230077ac80020807ba9000b1880227bf984002c080051515770c80163651f0004a96a0cc002209a7e29000018809601e42c0018,
  0x8057230013a0800c08000e908002810598a900120800655023e54802808023dd029844800c08006fb04e174801e0807c07014a00808c0eeb88002a5d81dc00301c9c24006c02260c00ac025bfc000203a6000088022050003208005cb2155b4800a080028d12b958802a080085900272482b20800029080017b330cc1041408069c501f3088036428ea400fe0826e73000df0802808007cd068220803c080836500cdf880120804c9903c384808ca63a2400040802beb00078c8006080692f007b48802a0805567022e6c8008086b3c00d20800397059470800c606658012c581da0002808008bd002e50800c09b7d800140800287046ab08054559ac8000a83e41c002033ded40030077fd4009030a03c00f60800935004e08811e0809ebf00c57c857c0802e37000aec801a080624b01ec4080b808004d5017eb0811008044c9002d50805a01a1bc000a200000544a318c0181381f80026,
  0x801ec7001cc880361ad4ec005a0c8e98006608102ad0023dc8008b81dbc00180800727038164804809f7c40024080079f6cdcfc8018080134f006b7480586b6724000c031f1400080802a650007b480100c3b4c002c080060d1d1fa4801e080232f002cc8808e08001a300f8c485be0b283002c6081a5510000a4806c0804d8100061480601f918400ba080037708003d701bcb900126f63d4000a0e2140003e3ff9ac0024db482c003489fe740006080ab190095e880500308f8002a081316f003d048028080033d3521f480540800d2b029ebc8074080085317983c800424da0400060800a7f00d3e080180800301db81308012cf1dac00da02177802f208006a106b13c8108082edff000054803c0415d400a4a02f3400b208005ab4c1d00817a0800b9b32f04c83060804fa900fc00805009a360009c09bc180060080050b0a947880060898b4013e,
  0x31c7400200800137726e7480523f0b70000808005090035c080120807589004f6480100802a01004af4802403d644021202e45004f80bd320000acd2ad400209347bc000a08010a301eeb88054081410d003270803c0800665006bb88020080065b2fd8988054080042d0cead081860514e400540803edb001e1c80220c24d8002a089b2c003c0908f4003008016a900141c808402ec2c00620806b9501b5c0804e9060dc005808020e301f08c80180802089001d0480120500a00002094504f00002c8046080033b00939080120804fff00981c801e029a90005a080074f07830c80300803d9d006d5c80fc0800907002b5c82c6066c38002a023ddc0028044a540096021bb80344080041b080043f006d41016043da000008d8bab00010080017b05b230800e0901f4d00001c800c08da4790000148016080058100345080320800097080094901c985004602bf80000c,
  0x80037300a408800408005e75bdd008020081d9ef001540805263b2d400600829daf0002c4806e080159702a3808022080042700c894806e32ec6001500801327025cc080540b9468005208111d30004d48168080017b0292bcc1d008006110b0bac812609644801d408006f15776f08070080169700b370802408004cd00b718807e080144d2ee27c802c080023b0175dc80fa08001c10310e0805a0801a03012e4c803808533bf0001fc801c081c60f0003cc8012080011500f1e080260807efb001814802a50cf8000040803979007f38802408001917a3550800c080025900f138802617efe400d090b3dc005c37c60c04a80800a3d06231c800803974c000a0800025080002f630601002a05cd540020080ec4d00040c8004080c8110065c48048080033b01a004803e080b26d000158800c036d40000443d268007e0245c400bc0800edb0023a481660dc7580194045250007e0ff1cc007008402530001448060,
  0x135cbc007e08018eb056d7080a804aa4000c6080baa300053c81f60e8428016a0800c2501015c80a60800aedc88548800806e49800400801633021c18805a080089f0043d480b00801d8703044c8034080143b0d09bc8002086483b0000e8803a0387fc001209f480006e080010d08001df0ff3dd02e608de280032080042714792c81e4080a2af000c54800608012d1006720801e0ba2ac0002306c20002803dad000120803c6500cfe4804a080402b007ac88058520b1800844805a00062082808d0009d480c00ba28c3000004803030155c01e60bc5f00070080032900d8908036080013901527c8152080166f05aac080302b51600016080055701e00c801edae9f8000c080531501a16082180800bdd06c2f0805a0800bcb09518c809408c77b100006c808608000e5013c78806a0801a2d004cd4816208083b90001b0800808000d30d2be08034080013929c1a8804408060d900221080400699900014,
  0xf4b04017a080025f02ba8081020c2c2c00160801dd7000ab0804201a28c0056080005908000c70d84610208a614f00026562fc4001c14f424003608006f14052a0801808be547000030800e0a2a8401000c0eac001a2078e00010080000b08003d7465781003679ca7c002c08003e5263354804608002a5026a30804a33eb9c026205b48802d015c8e801740800c5f010dd080060bf34c0026aff148000c08003050258a0801e09034400f083d8bc007807c13c008e1bd518018c080823f000660800c080013d17f4a880360800071080009d3ce27500680800d55017b94802a0fd4f8004801a93800700807a5f001578809003f6a8000208055b100251c80c61418c800360805ba30002d4802a0265b8003c0800955034de080be01cb84006201ba6000120804dfb014794803c1ebc84008a03a21000360802fab0061ac809c,
  0xd014c006808008e10ec0e4801c0800b93001a64802adbe8c8003202ff5400b808025cf0179f480420801709034770809c080023b00fe888494080d09f002290800c63cf580006a5fc1c0016080010710c5608006a8741c001a0800a61005ba0809408003350504a8816e08000ef0178ec80480800f5312c56482d0080019901f19480147d5eec0072080015b1b84a0801813fdf00006080102b2dc2bc806c08049190016cc80107daf9c00180882cf1000024805a6ce658001a0d4eb4003403530400088d277c002208004bd00763880303a37e8004ed90794003c0804b0700b22c80140f9724003c0764b40006080be250001d8809008008ef002de8800a08150b900042c800208012bf01a540819e09440c005a41fdb0003008000fb017470801e0801fa50009ac803c86cbc40012067318002a02ce0400603edeb400fc080022ddc2044848c,
  0x96aa4004a08006fb004558805e02fa9c0080080c8dd000c4480542f97dc003008089570083ec81ba0800bdd065d008036080f475001614801e0aea08000608001cd021bdc8036050a60002a0800427007fbc802c0816c370002fc80281f749c00960800043080004f040a590134080096b34b59080c4dc204800605cc3280008095ff80052cb0b2c00c808001670231c4804208001d342374081f608007270073d4827c03428400320809085000ea88034080102508f61080480336000002080b4e5000b0c80101efdd4001e2182200014c9696800300800d03397dc88028080a9df000dc8807405696000240801279043828817208183a90012fc82b408010b1208d748082cdc09800600886c8000c0800dd5000ff0802cd736080036064e94007e02d1d000a008000670236708128080015d080019902c7e1033c08016cf009068800c083a643000050800cb80f28003a,
  0x5fad0002a08000b303ba14800a0e0b380008080148d035a388088080051b2c12e880020800d690a353480040800a810020ac803608002f901e8108078080e02d000360802a080021d0159b4802a2581f800fcd5dc8005b20802359000d7481b60813f2b0002d0802c09cfab9000008800622810c005aad2168001c08000a7054a20801e0803191001224804a440c90005a082dc4f0000f480ee0c6c000144a2fd38002c16d4a0000c3ae968002a08077410002a480100801391005a54805c08000df152c14803c01af2c000a08004ff520170806c310cc800140896b150000b0801601c854001429bc24004e08002cf1428e0807201ced4001e0802b270086c0801284f5e4001e84b0200112073ee4000e0800337009e60820a3d447401ec2a3b3c00a8080862f00044c819c0dd6ac00e6026e60009c0801e070c6d58802219db5c000c,
  0xf8304002a089eb0008c175588002e080310300078c8098080016f026174805202d40800da087f8c00ee080010d08004e10111d9022a083ffbf000274800c0801475000df480e20fff78002c083d627000070815a080032b05e4ac81f4080473900247c81260800329117b48807c08045c700351080b4099789f00001880240800265009e4080060801a871a679c8020241ab4000606938800b4080015d175100813008058a30004e081ca080007f10615c81184e9f6c000e08044650014c080120847b2d00010c806c027664008e0810da500022880380811d110000f8809603656c002e0431100036464f1c0060058fbc001808065ff00080480aa080080508b000801e089023500001c804c1cef3c010e06a17000ae049a0401d6105ae8018c08015bb001030812a08004250cfcfc80800247fc000433e274002c02f804009a082ad330007988098060c5800e4,
  0x44d6c0001e0800eb9002c0484d40823d3d000114802a08003550800407005e39002c0198d000060b479400520e82000008084b463000050801201c7fc004833d5740064a42b6c00f07e129c004e0801949068b68810808005fb71497880140800fef071bc08024050be8007207453c0048080074b10863482745afd44003e080138b009860801208018350248cc803c08031a9000bec801208019b11068a08048ba3ef000760590c400020232a0003c6f5c1800107aac4800380e30180018080b06900528881e615c01c0226080155f03e7f080780800133096ea080060abd7400120802cb3027ff080420800dd500b2a48008080014b026344801208005b3002f08807614700c0050095bfc04240800dc9002a248002080011506112080b8080565f0034508018080085f006fc0802c08017c90031a8803a080274d0199ec8026026a28004808004a3048f08800a,
  0x80096b28a348805e08004a9009354806c6fff840042080062f104940803c01d898002c080404300d69081b008dd881000010826808005db00d5c080e60e14c400c004499c008e080ac45004398810a08000351b772c80040815ae1002844803608005276f8cd0801a08005cf038524800a0718c8003008001eb1db038801e041214027e39599002705ddb50001c08002dd039318802608005930064dc800a1889b8000208054eb00300480100805399002784801a13ee20001c08000c708001af26acd9008408454490000608038bf74300288427760002a080265300346c8004021a7400300a0f5c00209c9c04006a0800c950031b0803e0197ec004c0800685020d84801a08001e722bdb8805809c198005008000d302cdb8810c08027170a60e080a20f537c014c17faa4008208205ff0013808024856038008c08003fb011da0803676060c002e0612d8000c,
  0xac358c001208090410002e080f408068ed001e488030080385305c5f8801808000c10800191016ed9002608003e500459482fa3d7f180004080dd6900252080c80824b650001d080160801069020db48054081dc9b00033c8006042810003e080009dba1da48016022ff8000e12685c001e08549190000b0802a08016af004a7480280d884c03660800b2d0099c082700817f09000120803c32632800241fd2e0008090caa0014237dc64000c577d340026080030502492880480801915004eb8808e082b8400140820bc10007248054031ab40006080e46d000a708036080160f0096d4802e08009556ea55880560801231017ad480180d2a4c003a08004fd308a78800c1951800038080a8c1000550806c08070ff0027c880220814705000a74820008544010000ac80300c63ff90000048034534fcc00c8083614500031c8168081f14500075480220db978003c038490003808012230050e08024,
  0x3ec04002a08001cd140f1080261bb63c020e08024d90094f88360080042502f1d8803203a38401423a09e000180804553000e70800e0800481005bfc803402d89400120800371ae79088098059b58011e01b24c00140800b9b00a6f4803c503d2c001208047c300ac1880ae05e1d4002a0890985000058809c4cbc10001208001cf080057700a6b500e8085f33b00003c802a0c4f98002a70fd94022a17fa80016046e9c0000e11df5c0006034738000c0800b47004e80805a434cec00de02ebb001a207cb6c00060807105000240803e02402c000a080064707a850800e0803c89000544804c080013701be7c802c04e58c038e0800e71071538800e0803a310008a48046080005912972080980801de1138c10801653e71c00840800283d03b3c80243eb05c006e08008e1002eb882620366b400a80cbab4000e6a1ab80012,
  0x801867001ca480241f971c000815d66c001e080041908005510048a1002a07277c005e042e70001402e1980004080041b06fd20800c080544101696880a402fcc0008a08016070133fc801208135e500156880640808923007440807808000e50aee70807208bcf4100005480622f1b7804080420e80312117d6c002823a5dc009608057230007f8806cae85e0009c08010fd0213d8800e81145c01c2122318000a0807019003ec4801a08001b75056008030080024100f620803080a5c0003a081851b00270c801e103590001a08017bf0107b4801c93641400122fd00000306646e0001e080383303d74c804808001af08002870125ad000c0eed34005c04e3c4000a080351d00ad1080540803dcf000df8800c0800277b2cd708054437928001e117c240054354eac0072034140013edb9e9400140827587000064806c2691f40040,
  0x8921a700005480560d776800f6082bcf10000bc851008006d9ba764c802a05c978002a64e52c00180726d4000408005d50097748042108048000608000a736084c80180801f9704e9fc8018080560b0081e480600801e0b00165c8032d4a8380096042a4c0018082ad49000bfc802e080006b26ce50825820a1e000f601c614001248ecd00066020964001211b860000c03c6d8001a21fa0c00283c477c00200801f4b066cdc8052668220002cba18b800b4080101f086ea080040318480030b29ff8003c080010d48e7c08030061c20007a0771640052022d280030069d980044081157f0003e0800a080184d06e304879a05036800c6951b4401ea080122301bb288002080428502617c800608839e7000028801c08e5057000030800213720c000c08189b300011c802473af4400161748a00036,
  0x8004b13f4dc4800c08006c500a9ec80020ed5f00060086e8c70000d081000800d2b2021d080f60803f0d0026ac812021095401a008002dd00a00480c40800aaba4dd14801e0802e9700780080980800bb7533650806c080058101c8b88022080752500219c801a0803dc1005780801808052930024d08064548ec8002c0800107080011b08e61100480800f4d00d8e085320b37540036217950000e080820700587c802e2324e8001464279000940ea078000803c84800400800e6b005e688026080223900c734801c11af6c01380801bd10b0ba4815c02385c000e085c77300011080225cba1c00423fb83800320803fdd0091cc808a072c50004c0800bb9a064b880c20d456400700804cf3000b4c803804a77c009a0dbe100008081177d000340803c080013d42ab888048314ac80018087c1cb0000688010c10ed8001203774c00144008dc010008000df0144848054,
  0x87df2100014c806a165600005c083eeff000118800ca40d700066042b8c004008194e90006fc80420800eef04a160804a080016100d2a4801e080f6370001708040084eb9b000210803e08004b119948c80040a5ad4001e08251d10001b0804801e3c0003c08348c70002588018048f48004279773c001e080004f14a348803002218800060801c99001fec8054043614002a9db5700096039a4400a263e28000320801dd7040a5c80ca080028d0239b881143728a002640801e07042d68827c08032d10020a08078038f70003202b8ac000a080002f06e448804a0801517121774805816f6d400620801c810800908048381760010e08f1cbd00001480284fb7bc00260809985004048802a2d99ac0004080045d010c14808c080465d015dac817a0801387002d8080e40651580070080078d002a788116090664000c0d7bfc00762f61d8004e,
  0x1150ac00cc9da89400a808018f514d4948058080011b08001a3026c35001408005fb00914c81ce56e7a8013e080b9f90014d48330085b8e90001948010b2eabc0036080aa8d0082b08006080557902d744801234b4e0000e0d6324000a0b6c70008a0800071021bc480fc78906c0056b91de8001608031a9003e1c8066046380007e0806bbd00024c806608007510028c8800e3cf94401b4080013d080026b02d925000e59b1a800061aea3c003a02851800b40f0bd0000c08000df3cac08806c080111506bdc0803647c7e4001a0800af302c6e081cc77e2d8002a1210ec00020801dc5026ab080100800e21413490803e0806ca90006f480586503dc006e080211300135885be0878b401da08002690110388006080116f09f19c8010080023b080064700e87500061f8ba0004e0823ab30001bc8054085477b0002348026080b377000230808202b674004808010930016d48014,
  0x2970f800540805d47001550802e080021d013df480025301b0003a0ac3cff00000c800e5139a0004e08000b36bdadc816612f1c801da1e5f7c01e8080035978166c804808ee4c0016081a9a70008b8802c08092d50020608042414f1400c60803cbf000bf08024080c1730061b8805201997400440802e03004afc8010080091d085e9c801a08006bb09729880dc080283d054330812e08013d5000b748246080b5ed000508801c064d1000c808002c5014da0806c0397d800225795340032021320000a082380900126c801228894800661f74b4006c41edc400e4095c0402280800af30096e481e010000536ed54c80125e2108000c2f0010007a08029a104927c80060802c0f08be70800a08012b908532c80260f10700100080016f01125080180808e790006608092063aac018a08006fbb302c880484c8b28004a02ccd4001208006490188e08006,
  0x80bee500302c811a0800c4100142080060861dc00161800011909288804250d27c0018075264002a080006b1f0ce08042483ce4009e040660003c0a2a8f1000008800608a6f8700004c80243cf154012a0800b6f00fc0080180801529002550806c0801d7b01cdb8800c08000e9031fe0801e0804a57032db482b41450fc00a0cfe12400c208344830001a880040800b93962af0809e08007cf01e71c8054080044f005674804c08001e7158b8c82a80800e750027c480340a4a13b00000c806c08004430196a480f23f0880000c080245f00bc68804008006a3009ca881100856beb0002f880d073a9e80096100005931e954801449de84008e01b288003008101c900022880e609415c0016d1fa60005a08010c9010c5c8116080160700ef808040080031d00570080260451b4004e08001b76bd1a8800421fab002c408070a50005288162081b5f900066c800e080138b214088803608007e11bea748042,
  0x801e2b06701c82100800a1331cb1c8066022508015c0b78e0000a0808cdd0005dc802a080189d000e58803008000470a69c8805a01c76400f87d38dc006a08010930278a080800379a0002ea9251c00981627040102067e700024080316d008018802804dbf8001a086690700008c800a08002a1014910820c080ac09003928802e080064d007d64800c0acbaf300000c805a0d059000560885f990000948016080050b039828802a0807e9d001764809e0800b2d8a2f7880ac08005950679b08066080040706b19c8240081d13100029481020800277009c60818203b47c0076080253d02fc70805a0801e491996bc80483dd52c00124cd41800080800a9f003818801608005d100405c80123342a80020d45868001208103a300206c80781591f4001e28c1980084046c700010471330001a9e4eec009c096f8c006c0420dc020a1b17780282,
  0x85fcbf000110800c08013c30dfa688042080169f0079f4802202055000380801741000fa0804057b3a00068030fb0000618401c00040bc274007e0801567058f80802607211c007608005090036d8804e01c4c4015608132ad003c00832406f0a8001e0802c2f00108c8038b835bc002a08002f9006118808a126b3c008439c85c009608107a500013080d8c6884001720230f4018c080af1300c5dc8006080811d0008e8807a0ad24c00100800cf10314c480140859dcd00014c801e0629c0004089b8c00020080008902f4808030419ea00012077dbc009602e8b00058080035f00f66080ec01fe98002407fd0000522fe0ec005608030c70013708004132b2800320c12267000004803c1a600c002e0805117024b10801a9dd38c008a0800cb900137880b40800b9b008e40801e58c414004804fd740198,
  0xe6718001230da4c004208011c5010b60800c0801b9d0009d88012083c34f00006c80549f8c9400ec11fe94016008126d70013ec8194421c640432151e28005a0800871223a848022080099b00a2608048329190003c08005e70103c880c241bd6c00464ff3c8005a67a49c0006b6998800740805d05000aa08016080260b00345c802a080010f064fe0c00e081c39d000844802e0800e2730fee8803c3acdd0000808100b70011e080060823e4009608035dd00cf988004080eacb000ae080fc091207f00001880140800137025c00800408000df0438d88018760d88000803e55800524e300c004208001193532b0800e038d8c0118059154032c42ce54031001ec0c00fc08008cb03b31c800e0804d2900123880283296b8002c080146f006cd0811a520f1c0076023b50004a295304005813c20c003c19e8940002,
  0x4188c00c60802737000e88813e081da4d000444810e06b640046a0801cc9000d0480220800bdd3d3db8809e052e7c021608000bf08001b1021141001c0800c9d4803a8802a06cb04000805e8f400a831531c00181387ac00180800641cbbeec801008041b7053094801e0800ddb002e08805408020c5051990800e0802905001a3c808a080008303ee40800a08002dd01e03c802608006fba9c8208006361e8c012ad4928000321fe394001c08033c1017b74806c2f676c00366767a000021ed784007e0801915000be0828e02453c03d8080848b00020c81b008115f9002ddc8102a27250001608000890488dc806801fd3c001208005cb01d2d0801c080004908001df0502f9003c080774b0014a08018080001f1a97f0803c0805c5100193880360800841002484800c22aa24008c0801ddb000a64800c0800949388c34805a46a51000162fd7d4004e0800649590568808a2365a40036,
  0x3df9880066704e3c02880878acf00005c80160800097080013d4aee31000e0800b9979615480060801237002e1880160855ae300005480d44bd8ac0028080161b28a09480060cc2b800e409cc900006083a87300006c803c08003f101f56c8032080028d08002cf01c0a90042530944007208032ed000f4080100bd7e00066081097f00267c80382c219c006a0800c3102cfd080c8084e80000408001b71808e880600dc1280030080612d01375880123f5994043261b0f000ae0d3e6c011c080607900841481b6083257b00005080665f5dec000a02a0f000bc110fa8004e08f0a4001008035ef001e54800677c13000448de78800401a98c80080080bd61001108801c082298d000390806e2f65540022080136901e0908020080474b0010f0806c039d48001609baa5100000c806c0802c410092c480081592e40072083966700034080722be874007c,
  0x245e800260e9ffc004808003b900587c837608000e904e51080360408b4000c01e35400600802f4100218481e002376c000e01b110000abbc3ec00080800a1301d11c805a5deee800a208086990001ac80c4790d4c006603966003020803d8500a16c80121806280096080166907ebe4804008048cd0232a480180b6de400600b1bf400140449a4011221ed90000208000fb08906c800a0a77d80068080138708e3d8801c9cb9700462080015b00ac748026080b65f003fe0809c080003b08002411668290010080226705bf388024a68240004e0800cb30011c4800c08152470000b4800e08005ad01963080301ea490000a0800371022914800c0bb14c001a372170006c08010392250f8800c969ec000726fb53400640800977114774805a0323a0041603e42c00820c6750001436aad800461a18640062,
  0x800de5016c848004080535d0065948066080006d08005cf032f110276080771d000ccc81020602a00006080f12100522c80540801ca5009f3c802a2f143800240804a81009c908032081e94d00008c80120800b7b34a2e88018186c88000667bbbc01cc4c0014051847ecac006603ea28000a0d1fdc000e1114d8005208001753336b480620ba020000ab4e694002ca7ecb4004e080013701db78802a0846ea900007480161f936800301bde4800380873b801c208412910000bc80a203ca00003c49b718002a080aceb00434c800a08219a700012080304b3840002c030388001c0d311000060800a99120f54800c0844035000294803208026b301344880660800d8b08584c81ce0800463a90fc0815408176f5000378806e11734c003610fff00004080543700538880303e0508003c08005931466d0802a0801ad5128034808a1ef4380048,
  0x2d77805b00f0dc8001808009ad0370088002080753d003c0480041e0324002a080013d0138a8800808007cd0027288070080074b003e58800c0800c410dcec08002033044004201f298023a08b279900001480181a92f40012080016716e3d0800a02e8b4009c7f800c00722eb0c000a2080023b0b8eb480260801a3f0701b0801c080006d08002810a2829006c01c560000c08000b3080015b064579002a0802ce3019b0c80321177300012a3febc01200e4efc00464fdfa0004202daa401343288dc018c0ee45c023a08007ed2ee518825e0806179001d2c804c4bd5fc0012080006104ce30805c39a828000a08f947300003c804e080891b004f98800c08007e13a89f0801e063204000c035ba4001e021060005c08005770176c8818a55e69c004a080dd390002008084080118100329880780383f8001006295800180803167025f38804a,
  0x2057d0000e02323c01d861bce400080819e31000404816808505a300002c81f608052db00b7a8802408000e304407080367f09ec002c08002a5199fe4802202968800b4698d00009e080a10500026c80a8d8997c00a20800f17488e1080b218e9640002080050b0800815004679001c490230001e2be54c00020846033000050801e08148d30009ec800c10a294015008009ad0126a480283aba5c05340803925006a2c800c158244001408103ed000b1480be0800133010878803e3a891c000601f9a0003608231cd00019c801e2ba39800100800e9b0024188066693a74006001d3ac00f208021c70723088084080006727686080c608059f5000604801c4bf45c00020819aef0005c8803a08188a50008c480320800e8f00c68080a20808eeb0039448004080ce6500042c801805fa540014080245f0028ac8070d94bbc00e60800233080052f01171100b8908dc00044,
  0x801945088fe080200561200030080296900320080409e5f8000440800e350091a8800a080100f09560480082f614c00300800eef004f1c801e07af3800ca08000e3080035502aa45008406dd64010e04338000d40e951800180807f1300551880dc087db000383db8800010080011907e7208012080097701b6cc807214dc48001a0ee684001047a8ac036e0807d8d000268812c4696d0000a0801357192f3c804e0806e81000960817c081b0e5000208801e15af54010c7410cc0158087184017a08050b702d050800a187fa4000c058614008c72d43c00940800869001a7c80480857a57000054803e0800bcf005e28802208373eb000084800608496270000488068901fb800a0080116902518880d204aa840018080169f05df5480f0080154307437c806034671c00e6082dd8b0000b8801008b8fc3000048801449d170001008000c5505d708030,
  0x8000d3080036d07decd001e3538c000280800a1f714a50803808000ad01dc00809608001c104bea480ca0803fe90003c080f208005f300d7a4801c2014bc006c03ba0c000e1007b00060022a50003408002d7005c5880780e251801020803565001ac4837408047bf00b0fc830008040df04c6e480125d3f88000a08044ad001aac801e080078d004ea88072080004f08001e7322e6d00029c4090000a0812aaf00066c801e08000133f1f80803808018b910ed70826a0805c51002854802856d57c00c808035b70010b480600d410400462a3f300072080010f03af1480180a6224001e0948c0006e080065b2b4f3c801c08015651d16cc8026081dfc30012e080e232b7040006075f30000208051f500061c806a0801ec702293880c002b1880192cafe6c00e408aa5db00003c806208632fb00017882aa08017f301442480360800a7500457880560489f4003408061b500036c8032052af00058,
  0x803095002fac81701b7b8c004608003cb03aa708044080063d4175d8802458c0c0004e08047fb00293c800c0801df900470c802e080001f08000712656b100c00906a3b00003084bc1793b80026080fd310023e4801eb2c8d00084264ce8002e080023902d03c8020056f8c000c0800b1b10be9c803c08006a300c44c802e080023347c520802026cc2000100802e57003e40805c08002dd08003e5017f99006c082538d0008f0801608008ef0428c4802002056400d00899a5b0000b4801e080052901876880360f1bfc00440814f47000de48006082072f0009088006356744001c0808d0d00125480440805ed90031248064611f34000e1f19080046a45c14006eadaa100010080264b0685b0807808000a35a3fc0808c08020ed000a2881da59eb140366db98d8026217f6f4009608005994c2b58801809c3511000018800e08000b516df448012080677900188880160dbbf4001e08006df056fa08032,
  0x178d3000100317d00024100004f058458803e09a6fc001e08000bf080021d0aaf91001c08205c300007880140805e0d00541080c027041002d6080204d05b1fc80e20800049077400804204effc00900801669004dac805003006400240805c2f0062d4803c1102c4003c08000e308002ef0130c5001e08000c10cba98808a0803f41000db480b402bb4400de9aabf0006c66468802aa03870c004e0801951017aa880ce50b474000408041f900b6c48036080b3450005b8803007cb7800300807039000eb8803c080001708005c90a5601002a080a30100b964806ebc9710007c2c69e80428080438b02331880241afbc0002208030cb00b604800608024cd0090f08036a63a3400e00814fe70012ec807e646bb8000c0844dcb0000508046080067f2a0a44802c073694003c022b94002208000ad0800107014bb1007408004fdd58818805e080094d0091448050080380500925c80f40801a931c991480b4,
  0x3543c00544c3a0400380202ac035e0861fa9000258807808000ef02668880da08000d30800281012f150066889438038e08000c50bd09c8002080649f0195b8800a097d040032ba1bb0004602b4f4003e235508003a043854003808100a500010c801e080ce990001288006028b5c0012080f3c100036880e80800a570765788018080033d4b45a8808c38f9200016082492b0001a48066140328000808001918e7c18844a26bb5c002870d4cc002a08002a150bc2080361f9b3c007e08064c9001068801808c850100001880a80802ac50291d8800802e0b8006c100002568453080220801b7f02d5f4805008055e70044748016080281f00e580802626716400c43c04d40252089413900004881aa09c72c00241a4f24001a4e6038001208000ef080030104a53d001808000d301bf64801208006111d5c40800a08318890000b48002029fa80048bab2e80054,
  0x80243d02058c805c08459bf0004b4807e277810012c0881f95000028800c0887fe900004080164f9a1c0044086dbb30000a480ac14eb5400a837b354022417f3cc03ea080035b089e2880761b4914004e08727250000c0800e232e1c001645bf88001a080004f036164800a01dd30001e31365c00300cda34006e0e6558028608004eb045d8c80680801b2f079d14801e0804223001420800408885a1000138803218bf2c001c49cdac000c0800f4004e08008a50a60688008080c8ed001aa882e608002d708550c800808000e908003d7058de5002208004195525b8802408012410092d0802a055f14005c04dfa402b20f16a0003a08005fbcdf53c80e011149c001c080099b0235bc805008043a50003dc8010080514900f984806e148ce8002a09ee5e5000014801649f4e80024a28310000c0800cf7173a1880120802275000edc8038295564007c,
  0x800e5d1c2fa0802808b0b000480800f0d06fa80815ca7d16800021cddac00be718ff800620589940528080d3210003d4803a080004f02ed40806e881d04009c08019ed22febc8088080211310a34c801e08017c9033ae080020a1804008a01d0d8000c3b3bf001b408000b308000ef4d8999001456e5e000700b4b4000080801d5300adb0800419a5f800300801f0d0b48e88032524504007817fc8c004608007272f8c08803c100d10000c0801ea110843880140de8b00024599438009a0872b1b00005480440800581a958e480f408006c50cdb24813a0fb390009608010932e39dc84246dc74c02fc02d7540030080111500440c800a08012bf091b90803608000e580e4ac806808001193de224802e08034ff0099a8800e080092f006ed480220801db7004b18803e1b046c000a07486800720803e2f00345c800c44c58c00660e36a0001e,
  0x8016150029308048085e1c900004080121bd46c00120da8b8008a080050b136cac802805943c000608146cf0028f88036082a03d0000548006a065f0005427ff48000e031004008410d9240288080085d056bfc81ae08003fd1cd0288084080005304a6d0834808009e30027c08006081ed3f00102c809608008530026e880081ca0c8005a0f469c005408098830006148100080038f0640d4806608000611ce3f080260801697023c0c802438f384006a0801e3d02de8880087e18880004082d4390000908014080359b01193880483146f8000a0801b550d095c80b405414400086d609c008ad9758802c805c5c801ca08007370063748030081a6ab0002ec802804d85c034411125c001c092e73100000c800c08027d100123c80540a5c0c0014025784000a967d8800380806b0f00f4b880c608005950153d4803aa4c7480062080164501e8ec802a,
  0x1df3800967efeb4000408001390e091c809201a0e0029408004b1c965f880a04598b8007808002830064c880980261f800e2a7bc74002408004cd59f97c805a08a2f5f0000188018080151f011c2880de0806b5700b34c80543738b4007404d06c002a0dd548003c0819d59000d1081aa0801e01002984819e559f40000a080010108001cd066b7d000c0802e2d01d6348026080080f08a218801c0800b472715f0811ab0535c001e081391300222080a808002d71a397080980803d1f004ca0802e08001c90218c480203de51400220800923009cc0808a100047f016df480f20803e41001d18804c570b70004ec6d85400140862dc00163d02c0005005546000840802ff90004e8834608008f9752ed48026252bc000ac1f0158006c080025711e530803c11e93800ea081bad30019bc80068311c80018019ea800020801ef7067ed4826808000bf08000ef03dd4d00f2,
  0x8094450007fc809008032770008cc8034087d2c001408000c7027b2c8018080d0ff00263c8054080085101630c800c035d8c005e07dfe80042144864009040fddc00ce080079f001f28814a02b6dc0364080316702b6a481b849a6bc00dc90821400025161a0000a58e66c001e08d724300003080120800107041c6480440802fcf023b54801e08006df0074188022080006d047e5c800e01ec38007e3fc05c011eac53f001340802a010007788010080413f0005b8802608003f1a8704c803a083b66f0000788036438abc001a08000710300e8801e62b6b40004150f240036080c8b70016c8800602a6b4001e0805d95003210801a0801c19016364805e08008a5019a4080b4080b791000138803808007dbcd101880b8081ed630004c880862103bc01500809eb300220480ee08717d900015081ec0a087800240800b5122ffb0802620293c004208434b90001008024,
  0x6ed70001603be440032019f6000a008083210038a0803808018491bb7708358080006b02f40082c00882ccd000080802820feb0001a08122ab0006ac80302622c400b4119bc400060800e870010888070085e445000168806c08009f70ab1b0801a18f87400408c736c000c089cc4001208016eb03bb80800c08045410153d880783b8d28004a080014b02cd7481b6080017500afa8803a080a52b00030c8012080006d080015104e361002008064010046a08022080088324bf7c80902ede140006080345500b1f0801208011ab03fb3480080800139080018504fa9d003c08001a3017d2c816008002f5045ef4854c080bd61000444810808068d70002648038122fbc000c0800125047cd4801e081da190005c8800c080055703f74080304bb4a0000401b16800260c7524f000004807e0557b000520800b15196284800211198800120800cf700b324803c080009710a75c80820800dd500106880120818340050,
  0xb6f7c00328017d00022b58d74004e087ff000440a5e98001608429f700003c804a73280800a8080046303c998804e06250c000a086f25d000168801408003e57f52608078023410000408000c12395f88096023d24001418508c00120d0af0006a0801f7b00162c8042080062b5acb58805001ed78000a0800a9300192c801265a0c0006e0244e4023a021df0001c17d1f800f008005ad0130388008158258002273074c00bc07e644005407444c020403b984013e08043a9008d208156099df40232080015d08003d100def1002467d178000c5c4810001e08003fb082bcc80182870c4000608006c51e7698807243b98400244899b40030ae6abc003208006fb1a90f8803c1e5750000c0801f670121d8826a0812f130000f480ba02f7d00004081557d002e08804205b974001a,
  0x8000b5080022302ed4d003c08012530094d4804e0804b0d03ddb8807a08006550054c480300802bcd0009d4802a24568000760801229006ad4809003756c000808010c12f644480a00802d1f050ab4804a28caf00082080afcf00060c80cc01c2cc000208012b3006a908018080163907f7c0808208003cb3dedec80e00802ed30060ec819e0fb740001208eefa5000014808a96b0f8002a0802a7300346c84aa080146f000c2080f608010730062fc800a080008308000e3ae0ba100080330500016153c5400301e68ac0042080009d051b408060080007f08002e3088e010098080c5ef001b10804c321048000e12662c002a03b9d8006c0800d2d52a0f0806404cbd8000c0802f290a53f08036121aac002408011470013bc8006080371b019f50810208004c101a724802a0468480008080329f00b7088048a5cf08000c08008f500734080ee0800aab3414e480024dda6007bc08023a7006b38801c08133cd0004b0804e,
  0xb12234007e04e2a8003408015f7003ed08078aaece0009015498002400809f91002d00805008003b900d2a0801e10afa400120800aa90034008010080438b00252080501f64c000ee9ba15c00cea82ba80028041ec80272081522100298480f40978b8b00000c803c01bd5c020a1e0960000e08015430031cc8018084efb50000ec800c08007790b0cfc802a4574a8001299fcdc007802f4a4000c0816cf30009dc803408092a100b3f48012063b1000028aa904009005f48c002a0800469179be88018cef3a800d003f528007e08024f500480c807e02b1d0004a0800cb9002a8c807c1eeafc01460e6f08001608001b16f947480020302d8001e2eab2400841f48f40060080229100d444808408017631934b484723800003daa278c06e08cc9970000148070060c3c00620bde480004080049313b75080ba,
  0x806faf000718803a03bacc00b606ec9801f20bb9e5100000480f608003010096e8805408014b10072e0804e1c9e7c000a080010fc38250801808b140004e0808ab300357c803808001334f2104800a1d796000380800c5f8adc90803a080015149c05c80020920a91000038803a6ca20c000ca385dc005a08014bd00640880182cb008002a080003b080017b36888d002a08e8af9000060806008181250002a08066080aee90019148036080022329cfb8801204968c001208034a50014a0802c09fd28036429b8c00032080112d0789648016080042700999080183351000024c5c86800aa55615c002e084bcbb000078804a03116c002e01c6380018080e1590061c880300800edb3f5028802a085fbd50000e48026752228006a080fb8f000174800e08001df08002650589e9001008003c7043848846e0801505010fd4803808069b50124548004086bfdd0000e4803801c07c00240800a9f03b044806c,
  0x336a0001c0800dab6ddf58801e5dd11c00660801d53000c608030081a7af00078080a408001150800829012c8900460800955026f94806e2fbc70000abd0834010216bf78006290c34c003007893400280811117004b84801ea07ce8003608078850011ac809c0803ae1042894800607117800720a4ff400a40800a8146898c86f008015bb00c41c805404b0d400b2105cc0002c0804ce1000c98801c322c500002080028709a6e4805a080027708003a100c2f9003c081cf4b0000808006080653f00026c80400814ad3000dbc8024081273f00030c804e08015432b7250808405d8b8002a080029311e614804826b47c004e259548002a08016f706b124808a080001f1d35e08032d52e7c004e12c8200028060090006202f0b40010080007f0c057c8036034c80007223d95400020800259021988801c20b920002a088a05500006c801a5083b80630,
  0x2b5f0009c08000e534447880a808017e900b8f883600803ed70431b8801a01a09c001e08003cb02bf18803c523b80001806845000340802be7000828800608015b502088c80c21156b80010080cb3b0039a8808c0802ee7069fa0800a080db8f0001a4801474ed5c001c08000c1a2dd7c80142eef4c00be0df338003e5874c4022808001df214d5c83120801f0d000c8880520801fa5006e64802a08195ef0004e080140a5257d0000088070080085900f0a8802408013270a36b0804423da78037208000a708000c5093d65004e142ca80022095953500000c8066080028304a418801a08003a1006d24800a0826c3300069080300803d33001dd0802403da58004208010a30016bc80021fcf4000281badd0006c08000bf136de880443ebb7001e401b76800b4c2ade000081013f0004e08009894e73f4801608003fb00d818806e0800283346c64823a08007370cc30880047012b00008,
  0x800be9a71490808a08009230361b4801c080f1d500039c80c2080a2d10007a0802e053c9403ea9d84b000080da360000c08000670800139048059015c0801529050db080060800bfb001abc8040080fe690014ac80020849c57000280800a08044a5005ba4801e08000e908002b30134710180080363500b0d080060801183007404800e2415c8002802dee8004e08002950800761009a2d00080a54c4001e1fc75000460800c89004344804a20bb50006c7e93380322080fe2f004af481dc080023300878c819035befc00ae0a5f6000e60800d69002f8c80042c5044006e052cd0005a08003550067dc80c02800005511afc8064084e03500012c800c08df7bf000054803808baa4000c3a1aec001c08054370009e4800c085d46d00003c803e3070a80010b75c8800cc080019900beb0808a0805777000744818808004630042ac814808001a308001eb051235000808ab14002e10e9f001400be5b000a0,
  0x80040901562c801e080387d0076d8818a1739ac022802334c03fc080002f08005cf09620500680817a4f00187c801608017a5137220809e0802d490012448036119138003a0800059030e94800e0800d3f00cdd88046082189900135c8080080031d010b7c80280801b6510b324809e08096ef0009b0804608001dfa9446c800e9285680040080191b0027188048080009d5b52e8803e07a0d4004c024e94002aa776f0003e127cf4003008001eb01d25480821f0b30000e080178d004814804208003050084d084c63f488401321db800001a08347170002548022024ee8001e08b6a40014931c040022030c60002a0801c4b000bac801a0802f6f02a50882d4082c83d00039080ae081e97f0001ec800e9b2a18001e2b5a04000c0ab3040010974b2c0014080411500579480124868380034080fe1d0004b0801878846000a408272a7000b7880360800fa304eddc801e,
  0x2dda40042080009d285c3080721945bc02c68a010000222e599c02ac0800b0305a44480060801df50050588084080011508001a501707100800800d81005650801e0809c3500c5148046080873500394880240802dc500054080180801003004d10808c08012410038c8803c0800ceb0305808052bc5f5c000e08032d1052640807808005d50054d080e47fb538000659318c003608019930010308066080a673008b64801e8654f8009008416830000688138080099b23ef888550080023b015d38802608074fb01a38480100802795000a2c804a064cb80114080160f048fb080420f15a4002a05af980082100001135a30c800608004cd082ff88006032724001e0738000108080016f048510805a07cbe4004208241e1000498802608002c501a3548024080553900031480428afa60005405bb980046080032b009e7c80200902f730000148016294600004e0880a40008080462500f55480f0,
  0x8125e7000a5c804e022818001402237000244b0ff8002808004190041e88048080044900e08880540800e6b00bbe080c234a7bc06e408acb1f00003480e40800095080017b0f6f2d00ae028e70000a27b544001a35d658001e0493040040080360700420c802c08001cd6853b480ca01fa4000181892d0006c3ab1f8002a080191500399c807e02f508001e083f23500003c80080802b4f02cbc4802e08008db00aec080180822741000570803e039314003a03b3a000360800a610a40f4808a08001cd1031a0803c080468b0499f8800216542400160800ef93aa418805408059b3000b10800608141a300027c8060123edc000c5628fc002a633d98001a01b6340016094d51500001880020abe84003c0462c40022322ab800d44c1ad000dc08001cf301a8881560800ce53e0d6c80602b2984002c02c714006c08007e10083548004,
  0x8036350079f4800c01c57400a80900c40028080016736072c8026289700001608003a104151480200800f59116e34800a042480002a08012cd0012b4809012eafc00d4d136840180080454900486480ba8329d0023a0812017000b5481eab264e80072080268302c85c818e0b31d2f000008815608022bd0ddb9c807208007d302b298800a08001c105ae64801e3ce6b8007208000350a4e7480742f13d4001008003372061b4802402187c001e08020770061f880aa0464740022081a2a300024080720808a6d004a94801e29be6000727dd18c001a056a38009a08273400143e6f3c006c0806b41000b2c81a80847111000144835a080463902685081020803c0d06032481b0081d71f0000fc8110c9c98c01080268dc0016080010139a530800e0804b0b00c50c80040802ce100b8a480380bb31c001e84934000180840171000070802a08000a70b33448004,
  0x30323c001008027370a01ac818c1649f4006e08036e9000da080120801945097b748006a441900070080004703f57080142646980054080008908001070383c104ba05519400a40dd4f4004208000b54feb80802808001f32c42d080141fba7801180803f8b000e5880060800b51021ffc806e01b49000120801d690164e480ac14af3c0120077e44002a01d6a0001e155c34009808507c01561526f80022084606f00008480060e6b98004a159b0c000419cd04001208004c10093a8803e080075509b2fc8046635f7000b40ceda800021b667c028807cb5c033a7122c0002a1cd2d4006c07dc0400c0b33c4c0192085f9ff00003081280802185018fe0800c0803925062db8800403eb800038081e83b000190800a08d546300003c801271ca18001a236c2c00d017835c002a08c3ab50000908056,
  0x800c6d04cd80821c11595800d208013f90023e4801659ce08000603b3940044135a0c000a0800e090015f0800c78f7f80096b96f7c00900809275008724806e080085100263081a40845f3700008880d01c76580084080246b006c60801817cf10009c080cce5000468804208000fb78fd5c808a080591b0004e080360806faf01b90c808c080094d00c22c80300911cc004e0802be7003620813008000b508001a31203c102ea210f04000a0804f07002fb880240801a2f000e708096029844002c0800ac1b63d74807c0ec8a4003e0800ed10019a8801008015670038b880140d1a10001e122b04002218e91000f8a324a0003a08037ab016a1c8162032748016805a76801b21607fc00ac28260c0032b8166800180aba78005e03261c002408001cf2baa3c806cade3a40006080867d00402080b008000b308000bf0482c1005a0800e210046f4806c,
  0x80364f0004a880ba1d7ba4002e211c6800540e36d000300fd35000060ee4c400184ce414001aab8bc000180800d3f0033508078388ea0000a0800f0d0053dc803c0889d2b000054800c0bb9bc008a0868680012081577b00189c813e08134d7002478802008053470101088054028a200226921a8c001a040ba0000c143068002e08005d5002b44801e0800119080026b0a4c710078081967b000540802c08005cf01658880480811a2300134883f008008a5c10f288148080004f06d0388002080160f000b3c803a4429b00066be73940024687bf4005a01d418005008038c50491a880720826dbf0004fc808a080166d00d43080460824c050001a4805408018eb219534803008019cf002ed4816825f08c00d21416480042c9e5a4000e7fd97800fc080097101e5b0801e080560f00dd44802e08000e9080011905cf590062080f70f000cd4808408061930009c48246,
  0x19b94007e0835cbf000188800604837c00460802f81007c5080080801369008420808208003c707e174805008005fba76aec805808003d7d62cfc801e89a9900008029c800006134d940018163c9c000c0804d1b003854809040c09c004c78909c00d44e490c00f60802abb04a960807e4d972c004edb3658003ada50d4000c06312c005a08020e7001188805a080319100867c80560806c6500026880b8080f3730032b880fc080078b0be740814608018d71ece54858e23742800100801ead0017b88036d2f51c00840806c77002b8c802405b914002a0377e80014330bc0001208000c508001e7019d8500461b1a70002c356798010e432a6400460804bd90007b080260865dc001c080298701c14c806e4f975000340cc3d8000c0941fdf000030801e02ce140050080f7bb004a54809c08079b10006a480480d7eac0402,
  0x8e5a7d00001c802e08030370023d080780ac7400132026de4001e08006d3021ae084aa11accc000c080013708001e7032c1d00261e13b800060844ce900023c8036082c383000070803c41e5b8002416bd70004c082c189000438800e0802b330046cc806036adbc001e01bd00000a080013d016ddc80c09b35bc00e40801f7b01da24800e0801e3d009aa88060081a2450000c880ee15ea84023c07cfc40046033a6800140800b47017d4080400802ecd000840805008002ab081160802e081a74000e1523980012082e24700016c801c080042d14bb6c80f20ee70800a2080f47f00658c801e03b528001001b1980020080037304e83880ac0812a370001b0812c08006a100532883424edb24009003282c0062272950006608083b9000a04801e02b798000a055ecc0098081002b000284816c28dcf4019406155c0084037a24006c,
  0xa3754018008469401fc080016158d4b48176080015b038ba08024080febd00417881bc0804bf10079a080102295c0000808bbb0003c08016f703bde880460802fab004f1480021360780004028b60012609cde6d00000c814c080006708001c11438cd00041fdcac005077ce1c003608002ab08645880040800a492d1920800c08018fd02ca48802408014b12afe408066084817b0002f480140800dab186fbc80460a2fc0008a42e58c002a080214f00b8c880240800359008e50836808001e700d34080e40d1e1801a40ce7d0019208dfd330000148064080335f00236480f808324e30005cc80060800bcb004648804e0800065b2f364802a72eb7800100803a5b06d998800c186a20004808720fd000030803c08001f300ffa880360872ecb00006c805c0800f0d0cdbf480721c8490005801a8e0001e0920c40132a9f8c002d008000c70800287063c61000e059b040010021894002c,
  0x2c12dc005a0802c8702a600801e05a39c006c1e4c8c028808a58ad00003c86420802d070007c8801e080043f649494803e0805f77002a2080240801fa5009d5880580800fef00a968800c063ab0002c08018b30030f8807c2ca540008c08010b1004d38800c0801b4f02daf08004231c780062a904ec000a08036cd002010802408020690307f880381ad5a8000605e9ac002a077c380030114b08000c080035935cea080280ad2b00038081d5390000e08048d0e53000ea3888ac03e2195918019e089a1510000cc81640ca81c003609e82510000088030080279b0090388004044820001a08003cb65174c80fc08543eb00019c82c80a0ca40012293700000805fd7000120800e27001e048016083af970005a08020a02860000c19b3580022080048175f984802408000970254dc801e081bfd3000d8080245c4a68004e02712c008c,
  0x332e8016808008690f3c7880d401a4b001684cd6e00006640bdc00521b693000a8080009508005e70332a1003e0800493025ef480906e5cc4016c05bbb40018080033b008cf480120800b23004b78802a01ca640278155e04015408023bf003a2c8042db2748003c0d773000080802fd10149e0805a08a5bfb0000948028080064701167c800227bbb8002833844801f408001d34bf6e084380801ddb002ad08036222604001e08104a10032a880100ab4c80014a742c0003cb321a80004080139f04e3c0801402477800103805680054081b98f000db0802408002ab4cd9e8800e03eb3c007e32d4d0000a08af5bf00003c804e08001010e874080380e01b000c4080312107b7c8805a09f7a40066779dd8004202a7d40086080011b03ff5880a20800c5f057874803a08002dd009480803c08ae917000018801e081dc5f000bac800c,
  0x801f0d0050f0800c0800a39001e58802e080029301350c800c08001b70800295039865001808003f51ac6ac80081c5dac000643df6800704b84a800d4080dbad00059083c0021910004e08036ad00071c801c080003b068f04803808001910095bc806408002d7947214806ca0371c002a43cd88004e0811a3b0049ec80320fc188003a0800c411a5cd4802a03abf00020080f8c90050b080584e9d80002408002e705faa8803e0866e6b00010480402049fc002606461000f008005a785681080e808004ff0a02c080300800133080015d2339a100420818f350001748014197d2c02be01cb380052085c999000264800609877cb000018802a0804b6d00300c80a27746f00042024864007a5224e80070080127d340a288102081b20f0019148072021a5002e40805bf100162880040800053049920800e080a64002423235400480800c83862e648012080b629000ef8802403b800004c,
  0xbbf23d000004801c2e1f1c003254cce8002a081830700025c81e004ff3c00109ca35c007283b1a0008a0814a2900092480260be18002f22d9d1400da0291f8026e08066f50020f48006080045d274e00807e11ad740032024a60006008079730029e080400800dfd004e60806e08037df0011b480b8080040908004550040d5000c08005ad1c526480360ab33000060806965010914802007bd3c00420801c7302144081f80800cf707f930805205037c0014062b6c0004106ee400500800a1f058004801e214fa0002e08000d3030c54801e0800eb74786f881043ef9800010080026b01ffe0803003bd000158080008b0800137034b1102e6080100f039a5c80aa126b30002809d560001e316f5c00540251dc003c2edb5c00f6080015d080044500c2e90018080028d026e9880d2080010d58697480322bea60038a37366c006c7e1f3c0012,
  0x223954005e0801ad7017bf8805008246550000888018d5f99800400b6ce800060a5ce7900000c80420804a810003d8810e09b901900000c80ba2c8968022a157b1403ee100002b08000ad0a1dd9003270a2c4002208047350006c0801e0856f1100008480140884bc00060655900094057048003e3bbfb4000a08004cd00cfa880c205910400a805d3940012080030508003c7007ee1000c021c08001601a54400c8080cbd100019c80220930289000018803c080016f2c4330801408007c907a49880100801f4b0a76288144080021d020ac082c608007eb284224802803dee40018081b1c0044080033701f50480842511bc016008005cf00606c83382d74ec002a080d021006fe0801e08003f500b414801c3e0acc0056080341901d500813608002e30800335011a0d001208003a9004cb0800c08003d70289c880180800c7307d3888020082618001c1940d0000608015c10b7a2c8008,
  0x80175d00ac3880121909ec000257e5d00028080007f080011909efa1002a13deec005a0803805076ff880bc0804751036f20803c080037757d718801208016ed1d6adc8058080010f08001c9017bd50024a20d5c001a08016e1001388808e0b612400480800d2b004d648060080d1d500099c807207e708004e08008bf00ab9c801e021810004e0806d3f00369c801808007450da1b48006030f48004e08048a1008d84802a080082906bc88807831e5e8006e0a20440066080a5a7002dd080940800107587b6880a408001151166e0800a2b30ec001ad1bd48009a08019930010bc824c080005906761481fa0800b570027b8816c025d4001fa0800a6f0a4eb4804808ddf05000014816808002f58ab7f4801e31c9f00022140c7c003c04a61c0072080044505a930801808d2e270000608056080083f0aa6d4803402ebe400500808663000f8c807cccdf74001e080b0150005b880080d9b280012,
  0x2c7c000483160b00030080009d08004cd04a251003e0800133043324802e9670f800265e49d400160803cf10007808062085f24000696a750002e0800b7b02bd7c8020080042d04da748060097594041208002e700c990827e07bbbc000a080006d0fc2a0812608224f50002f48050080008b080015b03a605001610336800260d400c0006080c51b00065081380251c0002a67480c0016080279b0a58408014642428002e080f66100120c806e09a420001670bf240044080059373f92480b2422fb80038080341300edc8805849e04800ce08001f3023ad4802a17bbc8002808081b3001ba8808022b3380064072ea0000c01a748003008043c700298880060aa88c003808002871013b4832402a35c019839e9bc03cc079ef400a8048cdc00100444fc001408108050004dc80040802467005f34808406b004004e,
  0x2307c80052558eac00140800161080031d02c945013e09a040008a0800b5702f224802a15d0e80124123ff000681093400034080098500a0c8804a0800d0303eb6c809a58f050003808070ff01cbe0813008028df014ac081be11c4f401eaae393001aa0800be90030fc8080083cbcb0002a480466dd1f0001409fea800521247c400780338c4000209ae8df000010804c2d10f8001e08010f31ccdf4805a090af800500807c9300af4880603b1428014e08260290001bc801a0813c7b003b0881e03ef1c80042120d5400220803263010350800e4cff9c00720800a57243b9080e2080082121234c81c40867e1d0001f4816c0800035080022d2e4785009e09c5300228080007f032c208028092c21100003080240800ce3001e78803c047e5000a40677f8001c080014b080015b02f9710048499a4000560845c3d0001cc80160803c0d000be880bc080457f000b9081d8,
  0x84b51b0001d4802a08215350003c0804a18098c00040e553c0042081f7e90002a08006a3203c00260ea0e8001608016a90095c4804e509e80001e66179400b4080258d055c14801e0870997000060814a0802969083994801e0dd9d00018080d8ad005b20802408000fb1864088038114a78008802b9f80062d03f34007c08072ef000ccc8012080005308001d3480af9005a0805a0d001a0480620800b3f00f98081aa0cd4b400240800ae7620944800a080033d329970806c45cc7800020db9340046786c4800840803c35047a60802402443800cc0806c2b009180803023a96000480821905000090806239ecd4016c083173500048c8158ceee9400360800abd1697c8803a08000950c3564805408002090075cc806ed85b600004d9c1b8006608000b5064b54822808bd04011608003370072b0801e02cdbc001618a36800060e32bc004a,
  0x793d400501910140034089fbf300003c809e08126670026f8807e0f44740024bdad6c0046159ca8000201adac000c04eb6c005a08025cd00222880240803e410019a0804e434f9c000a08004e10042f0801e08005bf8f9484806609f0d8000c08035d50255f0801e0808f71000cb4807e08000e90caf68808608003f5008b3c80b224b32804d068b0b801c214949400940804e7900030c800c08007cf004ecc801a514f90004613f19400022a10c000a8080055d0f62b080a00802581003e7080140803d1f022738807e733c9400b2a0ef780030080224b0153d8805035acc8001c7eed90002a080040931b30c800e90e18000a03510c00006080008b62da2c804e0800e75001d2880200800dab421be88396031c1c002a86ed6800fc0814a950026e0806c416a68032401a440001c8650f800960978c010000248024,
  0x2881c0000402c6880002080478900062c801608032a7042eb880668ad1f400185748e4008c0800c1115b72c802e08012df0141488026080050b0564ac803c080552b007e64802a08001bb132200800401c968000c080571f006ae080667fe294011a019b6000961e195c00300800d870011f48030080132735a0848066080069dae69a8826c081228f0018d08412080e3510068348044085cd8300014c809c0813e8b00011c809c08002a5369b8c80c408026cb05c97c819a0800c9d8c26e8800a1555a4000e080033500972880180800623002cf8800404d5b0000617121c0038086aa750001b4806ace6940004803c150002008002e708004fd014f310018abf14001300d1520001280c49c000c0aac4c004208006d90ae8a08018131c70025e9316d4052a08021b30c4ae0805808002b306cff080660802f83032604800e08001af2b54788012080a6bb001f6480280803e09000b4c8024,
  0x80010f15ac08800253b8bc000a0800115080046300e5b10036080254f0015b4803c080364d00054c800808062a50008b480a00786fc013e082aa0044a5c90ac03900807e0500056480540800167a92e1c801a02bed0000a037adc0002a92c3800de080f30500016c800428b77400060800eed00eb68800e600094003c0df094001862abe400c608004c7608b28800c36d88000120800e9b0d0cdc80120becd800240883f0001e0667dc00468fd4380056080169702deec80120808563004058804034abf800380801feb00d858807e503434002e02ad5000f80800a2100356080421efbb40082080026b09eb088012080319f006b64801a08001cd1d17c08100108840001a08051470117c4848608000c702e60082a0024a400034560b38004e08000b39d0404802c2a8a7c00400803c5b000e1c803e085cc890001b880400842afd0000a88014,
  0x80120d0012ec829808032cf00087c800c08007e1001d1c8008019e940016024d08002402df00001408002b3014b18800a43289400986ed62c00e208017a5011010821208005270272d48180089254b00004480e408000a73a6f4c802215786000420bca0c00fc08093ef00035480560e88b80022086b7710001d4805a1000167048480803e0802c9f00ad3c8078449284001003672c0014375604000c042c14004e086ad0f000028802808650110000788018024d980042080296501b42c812208005171053108094925b78010a5fe84c05ee081fa870008a8801608001f700daf4802408001af063f9c802c08075a70061f48040080ac3700045c801405200c00900b876e900000480ca98c6d0000608002413a6fec800c024d2c00263fd5e000300244c0005e0299c40056080041b014788805409053b9000010801c35ee18005408068710029108054,
  0x83acc9000170820e1800007842184832c0803847002044802a080004708005ad05e05900a008023ef02560880140802513082cc08082080010100e2ec806c0800dc7005154803e0234e800486f0cb8001c08f0a6d000060809608001cf021bdc80200cb72c001c61b21c0030080610f003bc4801e08000f1080042700f9610030790800005407a538007e080271909498c805a080026b412278801e080d29d000594803e9531700012080862f000ed4802e08001bb0131d0802c0800f31000f688018138b18002808005b3114498805030e1b8003007f738005a06b954037202ab0004740814c5f0010488070397ae80024094c5000a4080175d003c98817a095cf0d00001c801204691000161cb684006608022ed008328801e07d0ac0018528e34004202f448000e2b7ecc0004080b939000ad4800608018e501b888800c0800f47062160804e4fc79400140685040168,
  0x43eac0028080169f000ad480180bfa3c000608007570067f88036080130d30c774801a0368c800126523dc002e08022a3021288800c080026b028230805008041bf002530802a0800ae50080bc80060800a812d1c108016080657100083480140801d1b01a84c805e66b460003608001915f3dfc804808006177c9c148018029664006051c00c003e06e468005202ca54003008004273b36c4804408005fb007c4c819e080181d013870856e08005e700a0d4814608000e3015568800a0d1a9c000c080017f01a10c806c2e0464009e08016070052e8800a080064d002fac808608023f3008918801c1c0c5000840803091014ad880120806ac1020b5c808016f70c000c08000a708001fd1484bd002208010031b9f7880060800b6f04707c806601ff50004801b480002622d50400c60800059038018805808000f108003fb02b429004a340d9c003c08002696ad0bc8048080220f00241c8018241da4019e,
  0x80562f034378801c08002a100eb20805c0801a4d071048800c097a817000010800c9e19c80072080038f0ed70c803465c5d400140799dc004603d7e8000c0806d4f0092a08048080642b009930800608000d3b98df480fc0823e670002048020407974000608009f50be780803c0cafa800f461eba00120b75760005a12693c041a3969d8032c081af530006a080540245d800ac09c360003e67fdbc000c080013301344480120229a8003c0697f0003408390bf000498803608002bd00c384803e931660001c01aa48000e080143300c1dc804c080a4570020f4804a02e8a0006607352c002408000c548cefc80120d4bd80016080195b11e11c803008c5c09000084803c0810da500087c8006080359900a3f8802408000610267f08054080078b00aae880a80804faf02b788801a080166f003bcc807e0cd1c8008a0852cc10001b487da08088910052a08156,
  0x80025700e04c803c08000a3062e448050305bc4002a096118900002082ec9bbd8802e40823e0900014081da08006410087bc803a0800aab005718800c0802c2f001f808012082af400b4080b213003b7c8008080378d000b2c819e03b8e8009c0800b51073a5080522002bc000206c20800220aa8fcf00000c8020082347f00017c8046082d485000078800c0800281561a20802a85a9340026128000001c080004f65c2c880180800223080031d022f09004e08027d105e854801e32f4c000d40cb6f8005a91b77c001c08019c713f26c812e080631d00119080760c87cc009e08072e300b8d8844490cf2002fa080023b22774480a00c1adc000e04a990001608004450097a4803601df58000e0d24840016240f90003002697000d80e17200038080009708001cf072bf1001e0d834c0016a5229800d80494e801402080b8019c0fee200104,
  0x800b1b008f64809c7bc4ec001e0856035000078811a12c2dc001a024970076808058df0009208130080055d12c600803c04fcf80006085d391000114803c08012bf005ea4805005500c00120806343010dc08006080080500ebe480900800a1f004624800a080160703c9008008035890003c0aa2a8003c01ea00000408017330b5ae880060800edb02b8cc8018573864002608168dd0001d0804201e5fc004c06942c004e17bdb8003e28453c00420802027015ce8801c0801f67000a80804208004a30033e480260806023000bb0821407cf0802721ddb840072080217301e340823a091b8c0162080085d002d58812c162430002a19add400340800199080072700c54d0006080038b6f10988002082c01700008c803a28f4d00018b0ea40002408031ff004458803c09e40000200800ce30143c0807c413748001a080293f0b930c80580d6734000c,
  0x83030700009080ce7b0b9c002a064c4000100801c19014d608042244c740054081909700057c80180800e0900d65c800c080021d008d9c801808000b308000e50992c50014200bdc003608216490000b880429ff53c0036080142f1220d8800c01a660000a0801ead1030bc808a0801459001e18802608000471c46fc80dc08140e9000c6c80d2080065300fa5080180857929000060804e08047dd00039c86d2086fa002700800a9700e040800c0801ee302b0c8801a02c434001e0800cf1013a38800cb7b4a00028080068310587080062a4d040050d9af54003c69d5140018366ac40030080169f07e0048004080a00d004224806214f570004204af3c0042a778c800240801327001400801c294df8004a08000e304bb8c807609a4e80050080016f128978803c6512b000181393000036080139f2df524805440070c002a743e18003608029230121cc8010,
  0x4de700082081ec400480800f4f26022c80382f28bc00360815e21001f0080100805897000960805a081d3050002948044ccc1640024080820700b38c80065917d0001808008db43c3a080420801c8105e6b480829481080078167808001428d480004008001b1017a008026500074006a76c9e000fe37ce6401423c47a0045664331403060800329018528801806cee800202067380054080947b0004d0801e24e60c00160800dbd69c7388014041000000a080015d016314803603fd80000608005510229d4802c080160700d31c805408003d101a0bc800a206460000c0823ea30008e8802c08000c5080018d0137f100100cee5000120800fef008a3c804a01e778006c08055a900794080161c8da40026080075713f9e880cc08003734e739080c4080008362a22881860801a030010a4840a0811f75003d78831207dc4400664801a80034,
  0x801a7d003cd4802a0800a7f0ac65880880836233000438808a8ee24c003e080f2b3002788805414e8a0001c16b558000c0800ffb022b3080900800cc70590d080980820c450001408058c21ed0004205253c001808502a5000114803c03720c00ba04905000680dc120000c49f59800300802e07015958808853f65800c6080044304d604810a080059301e0988006399d04005a0bca580036b58c5c0246085fa0b000140830408a80130000488024050790009c08076330035888050c18f28002492c39000dc08b734d000078800802723800240803bd7001240805e0801541006f3c819a05b7900006083b6bf00010c8022080014b080015d092d01009c0812fc1000918804408003970800649009041000a080059300d8b4800c02d3240006bc30b800200540b800760dde8c0246828f9005d223a22c000c0493fc0010080023b080025100adad0002,
  0x83301f00023480440804be90043f480c0b4f3ec00580804955000bdc809608005810b22c085a808030910038908120080b567000a108006bd467c001808162a900160c806a17a12000ba0363e400024963e800d008023b10d57c88062cb4a7c00220f2e80001408173e3000bc8802e05bb24000cb23b6c006649771800020807e6b0011cc805e0803bf50005b8803623e3d4001204c24800269078d4000608002c5080036d007e510004073878005c080016f080017506be91003a08063b3001764800c0801b3100111c800808066610002a4802210000c77e92108032020b6400460800359871aa082600800c5f33ee608018468b90004c08000610969d8804a44b66c0358098a6c025a080014b01c1e0803a080005315660c802a032fb8003c0e8020000215a72c0078080031301a614802894971c00380c2d94007261f708000a080a3c00bc,
  0x8024671210448114080413500288c81f4080438b0012d48186080139f01f748808a0802c350027d4801008008bd00809480cc12a4ac000c0309e40048082c3590005f480140801a87000cac8010062ed400240803457001014800e08018d1025798800a090160b000024807a806420006608003a90419fc8030080122b053df4802808002a1131ab4805a081ef1f001590802608031ed00c3ec80041df7fc00740ac5dc00662f85c800b8080042519f128822a094b940100080d523006d44800e0802197007a48801e020f3c011803098400480800517003e94805468351401e83d789400be0e0ef8007e379af402161a6430001a0800c6d28190c802a025738007208889b500002c8006080a4ef006ab8802a08011ef00824c800c0801d71007334801002f9f4001e08000ad0800115036511003208d153f00008c8028080393d00102c803c0812eb3001a7c801e08000df08001c90182b90050083df510001188022,
  0xa7126c00a208001c108002e700e181002e0c3834001e243948006c0800d215fc190803808000df3c4160812a065994002402a66c006624da88009e2c18bc0034058674004420c75c002a08037010021e880303c987800249580f0003c0800f4d27020880784679c800c40a6c2000a808064c9006b108444085217d000078806801a2a80010080041909337880260397ac00a2080008b08000b51c3b59003c080591b002530808e080af9900a674802a0800dc704bea0800e0813af30000ec801e044e280084080a427000280805e01e174006e0800805001c7880b2073ee400f01645ec00440800175080028300a49d000c080406d00055480120810b7d0029e080903ac940004c1b2da8005c082e2050000b080460226a4006e0800ce3006328804c0805e13002010800e080fc9b0003948066080103f001148804c0801a7d03183080320807bc70002bc82b008000e528dae48204,
  0x803d79000c3c8030077f04002629ad88001e0a9c7c001c518d0c004a21f8c000120821bad0001f4802208003050f55f8807ea04b14008a0800281057138819a0800c610018a483debfd7580022081485d00225c80140c553b900000480a876d144001e0801d3f0015e080221db77c00123cd7880006082399b000234812608bda0006e04a49400ca8279100054080099b294fd8802407efc0017c08069f7019498803a13c31400a208001af08004b1011eb1006236771400067bac40001e0404bc0088278754001a2ba5c0003408007bb098178800601a184007487cde400d008b498b000024821e60219800fa2561f402ca0805da9004f8080ae04991400020806d250002e08042080033b004a24803408011ab0213fc80380802581000db4803c08023bf000944800c28c864000acc16e000aa08001e715863c8084,
  0xa291ad000010821c0d8878036c02ede0002801bab000d80804d29000ea080060800397009d4480020801f910fe230801c080089b003f48805408000d30488d0802451dc68002a0814a35000144802acb9ac0005a442f2c0036080022302cfa0803e08243050000dc8052116400015e08001a358d4ec80120803c71001d6080220ad69400c65d351000200803b590041b080ea0737fc00040b4fcc00240800b9300186c802c0d634c00060833ec500038880de080810500053c806c08014990af66c806a08001eb045de08096088f8d300002480240805c87000924813403d244014246884004b808088eb0034f080d84a25a0002e08a3a7100003c8012374220000e0800fa1004b5c801052f014002c08562f300004c80340585e40012080010d03f600800c0801e2501bb58800808013df00231880303bad580082080090503447c815808007bb04d4ec801c08003df01062c800c,
  0xed5a001641047380024080085187857080221320e400262194c0007603c29402580805071000744821c0800f0b04511481b27bba6800cc080166905bab081080801b25005720803008061b5003e80806c0801c810007e88004b3bce000200801345175f60805a081edbd0004cc804006f77400540808c3900405c8042c744000038080067f003910800408e188002408784002c00894385000040802a0882d4003a080a10b0051d880fc080006508000c525cb0100860806485006254802e0800f2501fe78804808021351194d8803c04f89000c00390f00108080094303ab0080180203d000020800a676c6cac815421c774003208010790a1fc0807c0804429000d08802a0833c71000384815e3288b80048085a00d000038808e02b7040008080055708894c800a8404c8003c6ea1b0003808002931eb30080060808cf300372480b2080348100051080920807c67000afc819e,
  0x804d1b00499881f408004451c20a0813008005d14df10080fe0331b4000c08000e901061c802a01e8a800280800305009cd8800c2194b00008743ea0003008005db0ab7c08072080006508000c7036f7d001e0800c61007ca08082c97c2c002408000e5072f24801208d6c69000030805c0800d2d002288802208001eb07cdc480380800115ab145480340789b4007428294c0112083340700009081042b62f8014a0ecf44061e022528005a0800925a19054800a080217d00165080660d965c000c074c94002474bd94002cab957400280cc84c002608000a708001d32203310040080062b00a17080600806ccb002850800205e88c002e029df0002c8a24f80016c773dc006008010a34b5a3c80a220a1f80020aada7800120800c2500e78c802a085602d0000708018bdf080003408008ef4444688012098d87700000c804a0800239080064100dd61001c03a72800e4,
  0x80082700233080dc029cb8024c24e22001b616047c00440801b9d07831c8112080187100e748805c0800083099b5080f408066b5001638810a12f5a4001208001f300c1d0806007ddb0002408011390048c880dc0b805000180802149100bc0801473f808004c08019db04c800807e080022d84510c80f20803bc3064ca0812a080085300378c80c2182368027a717ef4000607dc28001e03db54007e080001f08ff70804a2736940076080028108235081dc108508005a0875313000044801624f798008c0c18e0000a08004270129e4805c12c1e4000a07a7000026481fac002a097ee000b40a5188015a232434001a3926b000240800509006748800c174bf0001c84bd1800f8079028000a0800cb363138c8048080038f00eb8c805450970c004426da64017e081025900145881080807735005ef881b0,
  0x80002f28e1e48094863094001204917000060803feb02775c80300647c4001414e0f400161bf570004e080021d009e94800c09597c00300800e9b00c4bc80120aa6b8000c08029ab06762080600805e0702946080420800f4d1088dc8042080026508002690598090020026258008208107150001ec80149ccdc4002e037ef000504ed6100018080201b002180802a08018b3000fc4804002b224006608490690001e0802008008bf4e56208366080025906d96c817803b5440176080038b13fb58811e080016702318480ce1228a00006085443700026c800a020d0000500800b7b9932208016037584001e03f8e800301f4c5802122b366c0078080327503ba7480280801bef00201c80020dfcd0000a0801597000e1c801a2d036800b808004090c53e8802689dc44000a235a28006c08000ad08005fb029dc1008c053c6800542a4d800048,
  0x8002a508002ab00e45100fa0e868c005016bde40060677e0c00880800dd502d474803c08005f3139c8c800854ae8c0060057c940088080279d09207c80480800a9700f51c80020800101019b20800a5f40b40024020ae400860b7bc80012080133718e914822c6c6c6c00180806e030010d4801e06ed9000020813e6d0000c4809a0801f910122b88018080065b0786d8813e08070ab003804818847eacc02380800089080018d032c1d009e47d350017808357710000c0801808210f100099080024fb8d4002a080040703d588806c080bb4b0040608070066c0000924813fc009a08001f31102f88002080e4310002d4805e080159102c418805a03999c001a080017b06280080720526540082264b280018050e9800120802027070fbc80a80803b5900375c81a0162ba400d80800a935930bc8216790ef802d00802ac5000ec8807e080101f00283c8094064824002c,
  0x2500c003a080184d0308b8801208373db00042c80b40982bbb00000c800608017e10217e0800e08003fd00af7c802a08005cf00dd90808e03281400560803121001a08808204104c005a08001cf2685f080180800335017580c0061298f401da080148d00114080120800053044cdc80980800829015a84805207e1c8005011fac8013209d65030000148192080457d000620824404fab8004e0801b41000ec48044257ddc0138187d7400e4080c6cd00401c802a04a30800360ebc340040085fc930000e480ae2264a0000c08005ab0059288038080125f007148803a19b774006808007cd04ee7481020800133473ab080dc080033d013d58800801f71800160805c5101953c800c109824009c53ac5400180a1f4c00061ee4f000a2d17dec02c40800a2104a90480b023b4e4028811962c0124b023ec01be0800c6d7f8550802208136c90000cc800e,
  0x8005515d0be880380803571009c6880540824319000620817a0800d8b002c84808e08027b90cb91080360800b03010c148002080061100abe08018080247f0047b0818a077c94001e025020002c3119180150038528030c0804c7f0011f08160080a379002c10800c081b03b000498800c0800dab0613e0804420c8e8004c080220f000900807e02082c001207fc2000260801b4f005884808e2a7ba800080309f8001e083bf1700008c805a080094d06c6888040d8d6380006080130d01782c80d201cae8009e08004ff005944811412ea140004080b6b1001fec80206ac44400280801a6b01ad9c808aaa2818004202b1040134842b84012a0801945000f78801408001f3080058f0133d1000496cb58011c0801e49011510804808007c3033400809008d1a0010091cda0003008033a1020e808240080001712b4008272a7fb0c01020800bb90014f8801e080036d0127e48018,
  0x2e0cfc0012041f800048081857d000b9080ee08045c7011c1c814c08000610ae5ec8496080048b03d9b0804a0800dff0034348016357a50004e5af684009208006d9022c30801e196984003a080007f0434a080264409440004080010709255c80aa0b0ff8000a08001b10caa348042c6c96000080802d6106959080101593900038080074b2e66c081020834f400ae01c2e0003a107c64000e080298309253080222b2ad4002a082bcb5000078800e02ac8c001014eca4006631a1300030d65c9000863b741c00c4080011501604482ee08267250001e083ce08039230009a4804c08002bd10c32c804a08004eb00611880240c15700046083673d0000b4803004d694001e32cfe80050717808004608002e70640ec801e08000e9049bc0801a648c34009c080e7df00051480b83202d400080801ca303fa04806008085ff001184802e,
  0x80762d0009d88018833508002c3b779000ba0828ad5000194802408000c50fc10c80a008007e108073c80b410e65403fe0801b2f0011f0803408017f5000a0880680800dab001868801003dc680026125dec00346c6c0c00080802aeb00052c801c080004708001852cd6fd003201efc801380805e850046b881540801e1700bca08228080fff1002eb0801a1b1ad4001c08002d704d6c480320a7b400006089e640042086184f0000508030081be150001f0802e1cde4400c60dec48044a0693fc0032080045510a1d0801c0930d1b000018800c04fce00026080188f014594800c217a8c003a080045d00bd48800208001670686b4804608000df16a5f880440cadb00024080035b0107c88024080285d086ce080b20801b310cb394804a085215f000038801e0802d1f000634800c0800101017194803a08037f70059a080aa4523840052080107b00ce5880e0080260b0a9ef8816007c4e80122,
  0x4f5950005e59f96401400800af1005c5c8052080472300dc50812e0803e0500137c802485dfb400060800b9905b960802208001f70800233013be5011ad1f718015208009490022e480de0802f29045718800412ff000042080015b6b475c8014368c9c005a083b5c1000320805808000b512909080d20800599168c0c80065c2bc0008608166a300036480a60d2108007808000e501e22880ae0801fd300096c806652bed001da3087cc0026080042734421080ac0805e5701a89880c820cff8015a080010d10ab44804408027b30ad6fc804810003c703ec9c8216081cdc50001d082b60eac8400143da7f4005208010f33f20288026b23624000402c1cc002a078ab000380803469028be08084444538004610000492d83948060a5e7fc00140a688c001e023378007064fde8028a82ddf4017a1a6c000010085aa00012081085f0004a48012,
  0x800481004ab880a20800337041eec800c0813847000d4480801fb314010c8c2014000c02dd5c008c0800407003ee480040800ab529aec480300804fa90005048014080548f00043480100800557128ab480600809f7700033c801e0677e8000e1c18ac000a0801f0d001998804808280b7000438803c080312704bd20802a09767cd00000c8146041ec00112080c989001d1c806e2a1c4001b60802c23013b64804008001b731a73c805608001a500bc9880540800ae7002e008078027e900006266ccc00ee02a708000208038a701f7d480160804b1f00b178801204a7cc0018b82a74000608001e72938f88072080017b00a2b4803008007c33b21f48044345bfc00181c0ed4008801dc7c002608008db32f840855e4a0944001c080031d011544804808401fb00032480ba883cc800060802033126ef480060a5e100002080a5c500ca4c80700801885015a74801a0809a7f0004d88054,
  0x8016e1000ca080486c7690000c13eda800d2080115f0023e480420bad700018080033d00cd60803c0802ea300096880ba071dac0130080468d029db4800c0804b0d004e54806223f678001602e3a4004277e9f8004408000d3021b0080040800337009a98800c03096000081f73b000f01d6090050a080038f01a09c800a085f8c70000488030080f7630026e8804401d960007c2d9078001a054874002e0800a7f014a188056209fcc017a08018f5044f38802a0807dad000ba480040dbcb400ae355b0000060801433001bcc8096185ef8002c080191502525080400800ce5006150803c0800f0b00b0888012082b97f0005dc800c080103d000da480320800b2d003aa8801c0800293d1b6e080487c0050002a08000530f4ddc80ba0808fb90066a88078080024b0083b880a208000950a401c805c0809ca30012c4802408006fd009ca48078043b5c03b40800ceb001454800a,
  0x403c8000608008051463048038b6759c001e0806179000550803a082503300018c804a08021e90006f880240800223bb7d20819208014cb0be12c8720204a340150888e5c000c0800557006e84800a080040901b930801240ec3c001e080060d461e50803e6a9f6c01180801c2d03693c8006080a53b000228801a0800c2f005bc4801c1874f4000208000f108002390437090010080dfc3000618800c382050000c080025700685880060886bc004e232a700036099d4c700000c800c1fbda4004e0873cc3000030806e08012fd00217c80d008010870fbbbc8020b4ee24016009c18a500000c80ae03190801949e3cb002080d050000243bb728003e124f94007c080035f68e704810210b24001a603bd2c00a00c836400128d2130001a08184c900029c8024070afc004e080220f00ae588042080028d0224ec8010080085101b4ec8108080017b080025701fb250032,
  0x6ab42c000e13c718003a08007f70083ac8038286cb400100800841051c5480b020000073c70e4800a3c7da0003209737dd000014805e08003e5010bc080141955980018080d5910001e881da03a2ac024a0839ae500006080d4080017f172d98803c08007eb009100805e081193f000e1c8090312abc007808057af0020ac80240c02640038080245f001e64800a08012971e29b8801e45a86c006214f4f80024051b6000040800aed0146e88060bf16d800380802d71007b988054196fc00004080006d037ae8800c083e0f50001e0803c122c58007a08033b90165dc80a808003fd09d90480160afa8800a8080013901597880620c2194042008990c02a45acb3400c0080055d003294814a08123d3002688800619d04c000e080205115c5e08048045610001008001250ed21080540800f070c2c288018761988002008a270f000028802a080033706cd84802e,
  0x806cf5000be480700802b7b0085d480140800cfb37d6ec80700aae2c0012080003b177e88800c081ad710010b080060806b9f00060c806008038dd00384c80240801df500657c801208000e52a5748801ac0469c01720801ef70046808470089c600306080cab5003224805408016091595ec800a0829080020082dd9100020880300802f4b0007e88042080049388622c80240800acf00bc84803008047c30021f4806a0810b250004f88018117018003c7d169000360811f330001d4802a0802287001530804e080015b0487d480480806011000594803608012b30060a8801a0805afd001094800403990c001e08001cf080025f027cc10024080055d039018800809d6be100000882fe663f8400ec5bb97401a208045a30009f08080081dee7000410804008007090216f0804e08003f100473480120802ab909dcb080b408019b5000d98803608009a906d7dc807e0800511015540800c02ecf800749d7cc002640802605002dc88030080025906f0388052,
  0x80717c000a0808405004560803c12ef58003c081a0e700069080480812e6900066080ce080132d001f9480cc05edd4004608000f1505620801424a2b800e408e5951000050803c08002dd008bd882f2699e640078080078b13e75c8014080543b014684804e08014bd0071e080d0421bc000c60800ddb25f0a482bed0450800c035db8800ba5cfe740180086a855000024809808000a7043acc802408000490755e4800c080039703275c803a28cbc00054080316d00ed1880060800be1268d4c80440a1624000c08002b30d378480360800469003a00807208003fd00561480060801cc90069b0804e0898a4f0000c4804c080f2b1000264804a0803277039098802a08001d30562f4800a0804e850326a0803808019a901c25080ea31bfa402e80861add00010c82401bfac400f6080005906572080287cda30002c058be80010080363100115880022197b4007e0777f800160800653008d5480bc,
  0x8879af00013c8040517ecc003e089802f0000c88034080008308000ef03288100600800a2140f5c080060d3f5c00240805047023dfc80a2080843b001c08807a08074e7001844806c0802b3d07cd0c810c1948440066080125f00382880141a551000420800e1d12da4482500800d3d00549c81a60b0b6001908420400026148cb4014a102160019e01b8d40022081c69d000de0800e879454003a08081a7012ed0804a083e44d00007c800a1f58e800c60800d876eda8c801210a928007208084230066248014a3d9cc003a08334db0000a8805a08012b50f246c80120802ea50230a080c608005cf008bd4801e08001332b6848800c0800a7f0021c0806208f3e0f000034809c5415c40102083d68700004083be21672c000c080281f07776c8012081a023000348808c080b0530081108018080465d02014080ba020c7401da311fd800fa08006c500d47c800651ca980012080013901a8148020,
  0x802051007b488140080159b0a5ed88084019a20000a08001df0084b4803c0801aff0129cc80260802659051298800408046e500048080260800f430213448030080b2bd00305c8022080090500fb10804e101e1400020fb5f000420e30bc00a208210800340801ca50078c08014354178013c080015b0268e081da080076d00696c82c4080002b08003f50aa01d013208000c502838081e6080006d099414809201da1000304b7eb0009008003c70062908012080d709005d34800c2b288c003408002bd07ca0480064afa600032080025fd6162c803602f69000780800853007e2080045e1598002a08005ad1b3bf4802c0802c35001b348046a75b6000680a3e95d000010811408001d31cd3188108080e6090005388048080038f00773880360843c5d000164805875963c012e26fe9002d008002dd0255b0802e080007f08000bf93dcbd00da080892300062080a012a0e0000c080083f00fd9880ae080acf70004bc8104,
  0x439bdc001e099af0003a0800aa9006c848030081d74000208002bd08005d100b019006676afbc002a03cc980072080efdb000124800c9b729c002a0801ecb12005880d8080f035003898801e080495501af14800604c21000100800cc74ad5d0803208058a900d804801c080103d0348fc8006581ec8003c08103bb00021080f602b8cc00aa026a70028e0809ded00974c8012a06af001660803bb7001f2c806e08006070236688016080012501152c81380a8198d00000c8012080568f007ea88038091d031000038801008075f500b2688024051450015845b90000960800b6f63f3f480a806c65c003a24fbd000122139840054080044f01a334808a0801a2f14a0f08014160eb800b208075a1002fdc808420574c000208000591db1c880a03a4808008a081258d00012c80aab5e5f003d80800b03003bc080a80406900034080003d08004070cf679006c0801c8b09f93080e4,
  0x5fea0004e08bde400220800c5b01e480801808a9ccf0000308032081341d00119c8042876d58004c08077f300c9908080080175d002050810642633c001e0615a8000c07e150006208831f700008c80120808dd90014d8801604e5ac00480800cb332af0c806c080505300ba5480da080010f00e6c0800c16014801ba11c49c02880828d5d0001a4833e080176303306880a8026308001e05c494006a19f5d8001ac6f49400402fda740014080016700ce3c804c08204850006cc802a080043fc5b800809217e7b4000a08058f9000a38807808000fb08001190fa7b9000c08015670a1040800e01d924002889b20c0018892c8c00143b4f94010ec61760002a519adc023270d1d802e207d3340062267d6000b8080037104d43081140801e9506eb9880860befe400a2d7dbf800460197dc00060500a0007a,
  0x83f7970000a88836048364001e08001df09d580801832ac5000280804db100060080240b2728001208010af30d0bc80320224b00048080b6b1000aa0807c0802af103acf8801404e580001e080476f0077b480100f7a1c000256eb20000a02b0440044109e74003403d6ec006611a570005608490401ec031e1c002e088530006e0d1d8c000c08004ff6eca94802804923c0054080403f016fa4800e050f680004082ce0001208044f902664c804401be0c002a464ce000342e8e28006c10002650139208102aad59400240287ac006cd579a4003e080112703a180804c0ae2b803a408081890016a083160800bb71a5f8c81ce0800f530cbd48802419a370001403af48001e081004900035c801801db4c00180802dd30027d48036,
]

theorem S0 : RSFrame.seg 52065259000000 52065259998616 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514504004544144145115045555501155515555554555555515155555555555515555515551555555145155555545555555554545545555555555555555555555555555555555545155555555555555555155555555555555555555555555555545555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065258991808 0x0 D0 7494 = true := by decide +kernel

theorem F : RSFrame.finOK 52065259000000 52065260000000 52065259998616 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514504004544144145115045555501155515555554555555515155555555555515555515551555555145155555545555555554545545555555555555555555555555555555555545155555555555555555155555555555555555555555555555545555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065259 * 1000000 ≤ n → n < 52065260 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065259000000 52065258991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065259 <= b) (hhi : b < 52065260) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065259 52065260 RSData.cov b hb hlo hhi
