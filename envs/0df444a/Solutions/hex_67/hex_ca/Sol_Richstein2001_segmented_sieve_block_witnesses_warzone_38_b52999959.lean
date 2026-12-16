-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999959
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:10.205734+00:00
-- url     : https://prove2.me/submissions/f8fdd260-a332-4621-b12e-f625b9cbb1dc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999959. Every even n in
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
  0x20f40000c131808001e086d9f300018c808611ae60004208053fb0004cc806a17a3180018080020b1191488018db8da800242768a0001808029e30bfb5080380d0cc000120800503024cdc806a1bb5f80032080033538d194800c08041350004c480640802ec3000d5c80080350a401da213c40055019176000060ac2baf00000c826408022310134348050262d5c001c080392f00e3dc80060e15e8000e0800971001ec480422f31c80010080332b00b0b880180803c290022f8806e3f910400780cbe7010000048054c53344004801d9fc000c08001f36517cc800a08006f100bc58809c0c11d000386d82e0000408017f5000be8800e1bac04000c58fc1c004006d74c000c080113905cae480661b2700000c080efc300139880ec083fed7000550803032cf90001614fba400080806fbb0034ac80d236d9f015ac,
  0x800bcb109b54802a095c880020101c98000608bab6f000064804608001af316aa0801e082b177000834801808004b10036fc8014083cb41000544801c080b11d00042c801a0341e0003408002e70800355004d590122b85d6c019c080007f30e1cc83320800d13005ed884082d7708004202afac00b812098400442edeac000a083fe8100043880440e1a10002808001eb2d34e0800c08001b101dbc880026fb5fc000c0dbcbc001c04ecfc0012082036b0002d0800205c02c0046080099b0183008026080305b03a444804e09fd453000008801022add8001e08041930086dc801e4fea8000080a8550004c0810c8d004a58805408049ab0027f0807806dbc00084204a380074108b5000ca071f94067806d6d4014c04368400ae0801d3f0015288018080050908006490045c9001072d3f8006209b86c001c2501340020466e4c0046,
  0x80300108541c803008016d306e31c80560807aed000388802405b9a0015608449dd000074801208002b3187bd0801249f2f4003c1da9bc004808ea80b00001480a0080004308000491c776d008608001c13fa7a8802801eb580042082cd91000b7c803c1676dc0002080049d01d4b88034080014b5230e08050ca688002220800053776dd4812a09b4ea3000018803606b664008a01c0980086528824010804d1ec00724d3ea8012c3cf7700064081538f0000a8803e0821bc50003ec8028933fe4010a08017ff0045388184080240b00d9e080060800e2705d594803c080856d00da0480ba053e08001e448b6c002c08bc21f00005c806011c2f4022e0e2cd8018c080b309001a60800608043ed00ee84802211a87000ea08031b100ec34801e0800059a62cc0800c080026b029748801e046a64001808008e1001fbc803c0800bc3030aa480180305f40068322d0c001c,
  0x249e34007e7a4720000e023ad4000414333400020801d95000c58803c080029502fbc0802a624f5c00a80801349006554803a020ce800240805171001020800e14de9c00600800da30ad0b480ea080002b07865080a60802c0909e49c808c83cf240006197e40003408004930b5938800602a99c00a236f2b800660800a7f0727bc804e01d2e0051606c48c023c080455500d40c80a80a1aec000a08013f300cc7880320810873000364801001eb4c00720c3db000300800e2100cf3080080802dc7030ec0803408001750df548803e873644000c1706b4005a0801a051bbdd0802251378c0032080003b08d1788022080543501821c80d40800977129884805e08004b10231c08014692d38000a610f8c000e32b2b8002a6a6a14002e1510f80032080001d6d62bc808e41ffb80168080446f000fa880e608018670045d48094,
  0x216b80040080361100a9c88006098de4004e08000530386a0803208003f504174c807e08013ed02e580802208002f900582c804213a568003205d824004c09b99400300808ed300123c804808000c72aa26c80381512ec000ad63ff8000e4b296c001e08015912817d0802201bc6c001808672e300024c80b4080016100a47c812c06f834013409d2740514035afc000c0802f810227948002060f50004e3de224006408026c302dedc8024082162f0000cc8060080886100603c801e08090c50002b880080a2688004805a6f80036685544001808007bb002b7c810008053150019ec8002856df8001e082bec500006480be050190001e0813b6d0001a4802c203e7c00820800b03003ac880a4080058f002c5080520f6324003c080e6f3000384803e080125f11b648805a0275bc016e292618053e2327c4005c081e0cb0001fc80ac,
  0x2cb8a0007ed0b4fc001208046a9001dc080061ccafc0006028528003008018c1001cd8802a08002870098bc80729c82d0001224af2400460544e00008080637d001f908070080050b8f00d0803218ec6c00b408c86ff00005c82323c3540005608009f709b01480580806871006f0c804202ad20000e0805a5b00254c81064ea368004a01bbbc02a408000950dde1483a404e8bc001202edb000282025600050023f00000a59b8fc003208001b79e9fa8801c080038f246570801e0abfe400740802be700523480240821e8d00008c8012022b40003499838800500800b3f001748801ed13ecc00040811f330013bc804a214720002e09523c300000c802c0808b5700b62c801608017d502d000800c18d93800c008002a5044208843408f200000c080021d244e28804808003d702beb8807c5b85a0028408670130000888228,
  0x11e2d8002409cc00004202b47c002409f54c0068080151100604481b40800b03021da4809808005f300b404804204e8d801f808a2fef000058827c080722500092081c208bf41300007c806a6492a8001a08172bb000154801c94a9ac000e27f28000300663a0001c402eb8005ac36774001e0872979000198801a1454bc011846041c00140e161c00940803c010218ac803c08007090045e4808008dfaa1000014800a0828f61000d988008080023b43788880460808a4100e1fc800c0bbfbc007809630c0030080c487009d5c815608004070e710880fc187650046804bb400192041a5400268d4730001e08286f10005b48090080018d01208c800408f31f9000024800642d6e00030138c00005019b160000604c8a4000c3b702c004808018b90147c4801c47985c00260815b57001918800a0658d4001a,
  0x9567c801422a4e6c0018070df400a41b7bec00060800a13313730802e08002f587aaf480120d4d900024d1d0180048711b2800de06bd9c0030045c5400301e0bac003c269304000208005290d3d6080760803c430679ec802a0802f750299a080260805fe301358c800a01b60000200800443009ec0804603a3a4002a08012cd382fe080e6051cf402be0800e59165578822208001752a812c81de4eec280146359264005808591b300014480300803d3f02763c8036201c30003c080044f06e95880081727d8000c0c43d000100801d0900249080ae08033cb003564802608000610800305066b09001c080125f1567b080200800581002ef0803a02475c000c080065b00717c801e0521580044080349702eae080be0299dc002054b78c00b22afe4000120801835028074801a0827c170002d88054080022d006ac0802a087682900008c8052,
  0x41e58005a05bfc40084080901700044c803461079400e6082b9370000e880a808010250fed588094081539b0000c0803208022bd00298c8084108fc400280800329362e14801208019b1002220806e0801607000cf480ae415268019208d04c500001c815c0244fc02920800a85223878806e08733730000dc80406e226c001e0800a8b2743508012080e8e50009b480246df3a400021df060000408001610165d8801e08003371566548092080108700165881727e552c005a08030e50023a080020805c4d00443c8070080006106909c807e4860c0000208001f708002230090d5000a080169f1a98f8810a083a19900005c80880802bf9000774801e080006d06f708802c080055d0029f0800a10a034005408001510270fc8080273fbc0058080332f017b2c808408013f301df4c8014082f1d30000dc803c080a5dd0057bc803608022030eb030848663e7ec00d008005110800599005eed006205d580007c0801433013de880c8,
  0x80ac61000c3c8012080db1d00070880f208010c90018d4801e080274d018c08820803241802225dd3d400020800a4907ae40802a0800f0b008734804214a178002e4436ac0024a98e0403aa0aeeb0008884afe0005008006a31033c080066b948c0064080023904c98c800c08132f7000114805c01c97c00060340d000700801aa700a2f08024080a11b00dd88801a12a564014a080460304262080b4037d68001e0a617400580269f400ba08467ff0003a8817408003a101833080022dbbdc000a3e16780002080fbe30048f4803a0806fbb0077a0802005872000420812b57000dfc80c60801e07019990806071663005080840f2b0002408174080008b03a6c88014080043f02e870801008001a50a4d308014080602f0020f8801e0800e8700305c801c0801cf305586c800601df2800060998f4006209d688000607d224005e09c5d00014,
  0x75dbfc004a090d1530000108016080091d0038f4801e08001b78648b8805a080123101b864811633f50801f807fb38003cbaf76003e8023e50004402f008001e080328d06208480eaac19d8001e06b5c4003a9a77180030080045d03694880aa08000fb0154b4800a080a6f7000b4080089f16f0001008000ad08001b1025a11003cb025d800180800191022278805c18ecf0001e07817c001e0809f9100075880be08063f5008a84807218421801260334a40188080316d00143c816c08018d704739480060800b5103dc98807a52ae6c0016080006d042eb8802c9bebe0007ea3bf7c01fc9b6e5c01f40800d876498348006080025195a05880520bbb840020309c7c00be021eb8002608f2b4005e01ff5000180831bc10008a0803208017f51693cc801e10002ef00d880802a180001d1ef24480480800bcf00ed04802aae2dc80076,
  0x800c1101ad4c80842db3a4002a02681000046ea288008408006830772e0800e0805689003b5c8036056878007208116e7001424801e33ea08006008065a1005ab880ba0803bcb002f748018309a04001e0800aa900338883c0080815f012928829440921000420803e870004ac809c080116f08b54c80b42bfda4005808081bb00063c801e080033b00b1608020080092b010720808a366e2c0006029980004c02140800a8bfa0d8003804f3b8001008245bf000078804e19ebf4005408279ad0000e4805a214e30003e964b4c01841c54ec0026080127d000dc081d808011a53919b081f2080046904b8348014080065b78f424814ea022580242719114002a041290000a08006d397c044804a01edb8000675f7b400284593fc00780800b570253bc802409d134004e02ab28013a5cc8b4001208004ff02dfa0805e,
  0x84464b00004080462a0b64002a080ba550001e081d00bccc00102080cb170014d4801c0cd10406080e48840010a0fdac0018080028d3e292c804a0951d0002808030b90024c0801e081b181000084801808089c300d0ec808a08011470828c0803c080013363c1f8c068080008308000c705c7090004080077336db9080141145c800100801bd7020d48802c08005155db530800408009430193f880a823f8980050080a3310004d88016081e9c7000d74801a0801343020e7880040401700020080100f005510808204f29c001448257c00580805a2f01d5448050035abc0016085fac70001c88056080029313f3948040923214012c04f8fc05e208191170003c08120543f00000c020418007208052ab000c248018266964002008039b300071c803402f57400121ada3800b43971a00014049318002a080003b080004710f28d002a11ee1000400803d030009f08002,
  0x75ae8001c0801b6b0350d0801208009f77ce2648054080325d003bf48032082c6030003a0803ad309a4005a0479e80008042a1800ca1e0d44000274a050002208111a300150c801a082467f000c38802430f6b0001e0802c9308a994801e0800fb5004498805808004a3031ba88014029b40002a08139b500067c885e0801a11002e1080843e5f88001c1c9950004269c534004a35922800300800b1100a8988022080065b342e948036123168002c0303b0003481ee98001a0800f3100a74480220808dd900255080aa289f1c000a02f898001e254274004ea25130000608007cf00f6b4800c0802bcd0077c480d4030d3c0010078b34000c05f9c4004e08003d71a7bd080020bbc9c0022080033b0ff6488006030f0c00140864d4001c0803ec90126e4802a0676380026080160f30f3ec80a20f86d8006c,
  0x4d26400400389f4006e0232b800ac08196f70003c0800808002e308006f100887100e25dd6ec001a6170d8005a022ccc005e02efc800c80800301022108803a0808c9f0018b48060084a6e300009c80023f3e00004e0806ff500fa4c8064148e24007e163860033e0dfcc4018a0816fff000390801a080064700721c807c09261db000024804a01aad00394080127d0c5628800c14811000023d5f140012140a28001e084ae400300800397080048100b4d5009a38410800080802669006f6880a0080d4c500043880140800ae7017a20806c8456d8002a08023950014b48070085464001e17fdd8001ec6d1ac0008513f74001e15595000160810a33000a7480265eb398002808012fd003e5880c22985dc00a04ea28401040803b2300c40c834292e928044e08011a7012cb480180eab7c000608001750691e0802c,
  0x394580000a082757d00006c80720288a80020057248000a080033d0084b4801ea9087800d22e001400627ed190012c95e298000a08005570033fc80260812d9d000b1880820808951001734806e080026501a518805808001c100b68880d808006530827b880926b894c01300800fbb0059dc800e16cfb8023e0802b3d03ecf482d82c41c4000c157ae40030080467b00c0448064a1f694002c0c40b4001c02b71c000802478400ac3f36b4002a3f81c000320803a1f0055c480608b22fc0096080ac45000730801608003a1016d34806ca3140c00320800b6f00390880289087d800c2080052700c1b480b8080eec90036fc814a226a1001b829a14003ee08011d1004734801a9f05b00004665a78003814fe88002a0800029147664804e124a080034140d600012080041b21a32c80660801d390018f0803e,
  0x26674001c08e55400241431e400060800595003660801408022bd001a1880c608051f70041fc800608016390262608010080084116ad00803c080067f5f9178813408006bb004460817e04c73400d246a28002dc8a68b803fe24b84c0046080538f0009c08032080804b00089c801c069eac00240803f0d00543c805c082e16b00044c800ac972f0003231327400183e238400120b65e190000088010089840100001880482fec98002c093e38300001080607d1b300054080cc4100042880060411a400520815f9b000678800c08000df01056080262c5a8400640802875009dd4806002fcac003e085481b00005080ca03114c01d66357d002a0080061787be10815a080210d00ac4480800801b47004c94801603633000304cb33000f20804dcf00175c82a0085d2a70000948042349cb8004001b9d8004e1ae08c001e080004f07daf08008,
  0x28626c003008001f748cc54800e0801a8900111880100803103003318802a08001a53d7814809e2227e800168d2acc00080802b8d00debc801e11abc0000a08437e100012c80bc0e6e1c0034021e1c005419bfe401c807da3c01f430b98400181e46e400b80804e0b00824480561a8460001050d0c00072080099b0024e480ba657a9800080803b210004a880100800565004b18807401e55000464a3c4c000207f040002437f41800040820e19000270801eaf5264010272a830034a080142f0015ac81f20800107131a2882be0219d400100802b33029ea480fe4aebe000240910753000038809c804a60007c23fe68004808137050007f88036091d4c00141600840006080142100269880300b68b8004024b6b800088d1328001c0801a7b0016b080ae0818fb900014480120800251015f908032,
  0x2175c4002808002c5557ba4806c0802e6f00adac85040800ceb34b2c480120808cc500b4a8801408001c102d4a0801e08bc185000034803a08007373cde3080b602af7c002401a614000c0800d3d013c0480120821fbf00020080183ed5b0004e673f7c017e04f42800ce08411bb000184800a691548000e0800a631a5ffc805231e9d800361ca814002008046b103e6d48052686088018e0800dc90a83a4808a080074b00998880220800cf700a68c805a08102fd001890800c0301c80044080040f014630801608591ef00006c801808009f7003bf4812805eacc01980814f470011ec8426088a37300006880060800469026f8480820b92f8006c0868200020080c3e3000460800a024c0c00c0088ffef00006c80300800a210030fc801208ad0f90000188048386c88006c08066f500ca2081dc080094d0044088054080085916bc8080b818375000080800af1005f00805e0721440030,
  0x2055800124b618400a02882f402f401bec400b008071d101331c80220804a450323588026080756b001774801603f7e00014491168006a080058131f7f480121e9f00001454a078000633608c009608008e11a56a0809c2cfe48003a080d0ff005724803608009a912a8d8802a08475c02b82273c4000e0e0e2800180804393000fe8804c026760003c080240b024e88802c5fd1f0005a03f484016808007c902ea9c819e08008f50399d0802e62321400de0801253010248800e77ca1c022011220c00f248a23800e824f738007e06a71c000e0947451000010800cc3ad38001c08003c70057c080c07cb840003602cf64028e0810fa30001f88002081bbd5000164801c0800125012ef4801e281c4000023f5194007809faac007e0417d00054080368b002728804208002ef00c6348084,
  0xbf478000c0800a9987966080421da7140020081a5790003d480a80800cf10cd93c822c51d98c00120812fd70003f080b608b56c700001c8028080269f007f5c8054080fc61000c84816e043d7000e008003fd0073108004080405d00a908802a0802b4b03c53480065f16a80026080624b016964803408ea58f00003c800e02585800420801d9901c2648112080079f0068d08044826fa80030727ec800460808ac7005604804e05b7a00002080155f00184c812c085994007809e76404bc0802605081a84811a08005090187a8813c0eb5f000180741c0000e03aa14000a122670004a0801051430154806a240258002a998f04001202fc700006798d74000e080b7d3000148800408004e1590b80801e72b9ac00440800db70c344c80ac2e2504029039095c0034080048b00855c800208136250008f88034651870001e10000497d93348056,
  0xfa6c8001a080052f008b0480840804d2900062c8022339b580008a30a0800780803e2f00042880c40800ffb0045908018080074f008d00802408173800680806caf001c78800608033a100893c80cc902084003407959c0044080006b080040909c315000ccc8734001039b034002c08006831014ac804e8950e80070080040715c2e88018080041b28e0488006080d2a30064d4808a04e76800b419419001e0080e96300081080d282f134022e0801087012750832408011d70d3ff88086993f640046080690d0003f0806e080e83d0001248006a40c38001c08045ef0006308024080096b02599880380343b80004083044f00033080321b398c000a0800d2d8893c8803809ff4bf000008800615719c001c08000ad08006df0193a5003208025cd06e980804224599c00602763d400de080281301d7808138080202d00fa70833c08043bd00c3e8808a273b84000408058150002ac8042,
  0x80045500e388801a08004fd01aa04805a3d03600016080139300414c801215009000965ad7dc001408001fd009b8c807c08030ef016ca48008516964001e8315c8003a080384702f3648062084c8410004008046080f517000174801e0a65a8000e08026d5081784809c01ecac02e608003130c712885b805f32800180c490800240801a2d006750800608034f105c54480680802e930692a4806008006fb6217f4805a0805aa900b7208066029eac0006069b38007c2e18b0004401bf08002a0806ddb0005e4803a0800ed55c2ec0804421c3280024080041b39dc90802405c378008e080006102d8dc803208121a50010a88034080015d0800359041341001a047eb4005e0801a6907539080aa215eb4019e080b7a90005c0803408149270029b8862c0800be9001b808040c8d900006208006c500250480100a059c00184a0bbc0030025314001808407470002dc8012,
  0x42129000981d39000046b6091c002c080058f12176c801608030590179d0802c8e8e4800c4080006709de908084100001f547638803e259714001c1a745c0030091b8dd00003c812e0800329006f0881f208025cf000ab482880800281056494839c0fdba4011e04db5000245f48b8001e08e37a70000248014d41724001c0bcc1c00aa1027a80016080033d09f7d4800e09c7d00034080003d1de908800eb0956c0004080009d08001070ee08d002a0a05f0000e0800a6397f5148018028ea4004008000293d44e480480800679139e24804208000c709cbd080120800301224a24822a0800c5b4636788058080051b004998807a080855d00afc480460800137630798818e080357b00c544809a08178c30002b8811c022f40010008000350bf4c0803c55beb80068475868003c02d100040006b70000b60803d6f000e4480120364d0002e0297b40006,
  0xba580b000004802e0803a67003af880140836bc50003e08040087a82b000060802a08215ad000084801e08060df012c30800e0800eef0a489c8016a214580032080102100385480dc08003e50933b4803c03080403000800e8701f1048342080332b001e9081a00fdc9000dc0800281005bf88006080d5c70049bc80621dfd680030055d9800be604104000813b05c00360816d3f000e50801208000251fda7480340ad67c004e1541b8007a08012bf0fe9e48076080102b0514c8800e080103920b83480a61a2b60000c08038b702ad98807e080051b0033b480b00f03dc00ae08011e7004df0821c08082cf00cea8800604fbf4049205fba8002e03186c000c080025710f1ac8006080319101ebe8803e0a765c01ea0811593000bb8801e086b20900003c802c08007d300f404803a08009d96a1970801a07c87c000c0802363000dfc801262eea00052266844002ad1c988003c,
  0x8011d1021344800a02bfb0003608002950280d4801e080d6ed0002b8801245395400440808641001cdc80360800de7029e10804ebee22c006c081ccb10004cc827c03647c020e080033701cdb880120802275009f84803202a320000a1845b4002a31df58005a0330540036080021d0659e8801808000ef020ef8801e085ab7500006c803207791801a408000c50efe00808e0800fd90061bc80368b68a800120800de500285c800620f59800740801ef7001fa080940806bdb0008b88014098150002e0801c19018e0480a415616c0012080003508000bf0a32c900de08023b10048d48120095d9401f808040db00490483600821085000ff4804857acc400160286200008080004908002d7156ad1004008005153bbe9080420800abd00297c80181bbfc4001a08077ad01736880e808009f5004ab880981fb898022c080003d07d5508036080a65d00cb7c8068048ca400060822ce7000d888012,
  0x80582b00207480ea08019b500630880160800fa7317604823072ba5c03a208016f70018c8800401bab000062e40f4004208060110005a0802c0801aad101cf88004d98d80005a08061cd003c6c800e080015d04c490801c08100150025f88030080143300d308801e0800751027054808c0edb6c0016080089f0662888002080247f024ddc8012080049d00ca30801e08000831be4dc80584bed0c002404022400a408074890014e485a41bb67c0050080195b004444805805afb4000e4f01c0000408004490057d880200801a93006ba880460800a7b00ef4c802a08bab80174080279d0017d082947eb9e8001a08006490141f4800c0803bc3001ccc801e4b008000f008044bd0238a0803408018ad0013f8803691899c000c081cf370016bc801408043f10014b4805e0800fd3013710805670ed2400d0b81f7c0002080008308004250af28101620800c5b39005c81c808000b5080011b13685d019808017cb020aa4803c,
  0x800191013f388026154c3c008e08002dd006540804408035a100a13880820dc4340098095a4c005408005d103a1b4804e0802ccb0947c080460a4bcad00000c8056080041b006d488046080309500096c801408014cb06521c80e8024f5400bc302144001609c36001e2088e8c7000034806408007b506a1348362be6c3000520803e050175d4801208000530db738803201d20c0052080079f0cf6c0824e080003b080015105d8cd001c0800c31004b248014080e0b90003bc80545e525c00061124b0007210e4cc003a985a5800d442e15000340800119080044f038269001a7d8bec00040ccc9c001e036f30001a0df8f400b80a6e6c006c036bc4007e08000a30800101113e9900060800b65043a648086081268b0009a080de3c402402621f5ea000da08012290064f4800608006fb00aea0800a082d2ed000bc480f60806ff1002b20802c8363d8002809abd8000e,
  0x8011a517ae4480641892dc00320ce2480004080037706fde0808a08007c930b5bc800c0823d0d00008480b0080010f7cebec807c0800c0b1fd514805a84ba18001808010873bc268804a15551c011a082cc650000b080b808024f508a240806602b05c044608029830dfa38808a0803db50039ec82da0803aa9000a20801a085215f0003a480400806a3700033c80e431eda4001208009fd0c79808020080d939000640803c08002699d9fb880540815d450000e0801208004eb3505e480102e3d34002a08521f5000078801271eefc001e6a2378000e080b8f900325480640801ca309e8148038095b7e500001c80540800bdd40a80c80b20801d390027d880300800aa90099d881b208025130006bc81240808bf700935481a0042284005e080142f0642c080143ad828009c0800067611660801229d50c001e0801d6902e300804c080119b1a3b3881be08018ad0361648154080090701bfe48036081127f000a6880bc3c6f20001c,
  0x800b03109740801208160b10016d4805c0801139227b3c804c080258d00099c802608009a9002680801e026b54008e08018df0187688008080c2a700099882260971c2900000c81d0080156b0010b481d808006fb0644dc8072a12e18002a0573b4006e0802a2f005ac8801201a2f4000a0812125000150803e08001610d95bc811208009f50a0dd0804208018350c939c8264080061f00504c804e080c7670016f8804a0801d21046a5c8018080011b086fd480a00810a8f00086480600800883c2297480380801aab04d60c807c05466c0008d9da5c00060800b8931da208060080004f08001af084f21003a0f5844000271b8e8001e0809ce3000464805a0ec55804ba08120f50003e480bc08270bb0000ac801e098cafd000010805a61e5bc01de0801cf30956a0808a2010e400a408004550a7a3480120800107025120802216dcdc000e0805341029fc0803c1d3278002a08c90cb00008c80540800b3f010f948058080021d0155ac8044,
  0x8119ed00013480360801115006f988012080e4e9005f8c80042dba0c006207d408008a0a3ffc000a0801edd02b7a0802008a0b6700002080dc03364805fc080e3630048b0810208006cd6b2a8c804e08001f7080035500b631007c08000430358c8800608019cf1a421c80720fc708002c02dbf000520800b1b00d7dc806e08f2f00022080036d58b6cc80600800125080023b0d4c4d002008001dfaee044803a08002f9080066500aed90012243f3c000e08001150d10988010099558003c2805c0005c087860b00002880347151a00030080060d03d2c0800e0800823024434810041d3cc00360800e95175f0880262e286c0076072600006e0801ca5001cfc832e3cae4801d6429934010c0800b6f00a224826c066784002808d5b3f000054802a0800e71028ba880140246e0004c0921a80008080944b0048988024080052f01b97080900805c4b02d0b0800a080078bcaaa2480541b0534002a,
  0x18719805140a65300108064020002c086d5a30001e8804632a8dc0024080045d0e9334803208002690173f0806067dff0000a0561cc011c0800c5b15969480a207210001080f08500040080011b5d3d50801e082b9b100015c80200800fd1005a8c80040831a2d00039c802c080004908006df0369a5008e08003df3ad478802c08009c70cef608096d8e4a4003a09eb80006021abc0002a642abc0054080bc03002cdc803608431630001f880060801cf900363c803628872000a40b71b8000a22dfdc02ee3d57c800fc08006470044d082e8080029508002d7024121010e052c440042031d400038a6ed70004e0681040046568a5800140c3080008208287590004d4804a0ff60800300944a8004e0325c40010111a74001e08005810dcd10806c080743f0054a880140801b231ca990806c01e578002a0800233129acc8060,
  0x80006b08000f1174a810012086f7eb00006c80900818b150000fc80622c2388033c0800e09252d008042381a04007e0a7080007c08c45b9000048807e5e5a74003021198c005408005272fa72c802a0816add000270803c0801ca50041888050080094f1dca98816e08018550128cc800c30ad9c001c0308f400c80817cdd0009c480e408362110002b48004030aa40006152880000c08000ef0441d880ae02c4b400120803871009e28801e09f7df100000c800c08002650141e4806208000650962508184080013d07ed38820012a7a8013e08028d902515c802203a60800060800d8d46f4c4802a097cbbb00001880480807ca30059e8801e0b0604008c0801f67002da4803a1cddf0004208003f100b814802a0800be10016f880d20c042c0066080376101129880d80815daf0003d8801e080040955fa94800e0806faf013000807e08270c10000ec804808012b3001784803c08037f102d3348034080fadf001944803e,
  0x22edcc0028080bd4f00738c802a433d58000c0800137092c4080260976bf100002c80280802291000f0c802a1efd500006107214002c0800bfb01568c805408016f901b6f4809c153d0c0022080d957000408800c0a45b0000e080275f0614e480ea8ffb400024085e4f90000388288080ba650002788418080010f06d3f8802023f048025e080015d17342c8010098521f00000c800658fc50002a4482e4001e084a84f00018080240459a8000608004490164348038080047f013f4c804e08000ad080064701bf2100ac286f68002a081028300383480500805f3b00055c8052075570001e0cf654005608617a700002880169b592c00a84ceec4002008004e1005dbc82d60800acf01d8a08048061c1000460ccc54000c0864f6f00002480a80833ceb00012c80120800757002e0880020820cd700017c807c080055701deec81200800971001b54812203ec98000a033e1c0012,
  0x80b50100b690801e08160f70020cc804008018f501ee7c803e0a00c0300000880f47bb850002a0812e6900281482a208009eb041098807e6803e4003c0423c40040081a66b0006fc800e0418a800408bd2c8000c02b9b0002608019cf007ad48088080838f00057c8024125a24030008004ff0039fc8026464ba002bc0802fcf093a0880626cb9ec003c0800c112dd694802408036110036348076084f3f100004880da080020b0402f4806c0800823003d8480040801ba7002b4480028940a0001208003b92e323480160800e1700c81081dc100005304751880160803aeb0072b4801a08007cf05be68800c080026b01d420805211544c005608000716d9db080663db8b4003a08005f300f21080140800755002d88805a080049d23c53c800a080ca550002a08048237d50001e080b2a90068c480da080062f0900a081622e57dc003a08000675cfe6880ea08004cf6f09cc816e52c8a802f608005030307048048,
  0x8c5a800060804a23008f5c801608005ab038e208120080e0050005a080e60d954402b632ed28009e56ca7400580801b91016b848066c7be70001e080015d05d3b4806e01d7f8000a083c7bb00006c802408060370012b480500805a7700056c814a0800c890c5db8805e3a7f4c003e042f10002217c13c001e08000f108001f700f031000e02809c021004388c0096080041b0cccb88004449e2000088fc350006c5c1368008407b97002221e9f2c021c5afdb400040811d3b000144801a24d95800602abbe800040802a890009908018080002f0e70008066081d11d0001d48030085b2310000e480e4076d7c003c08008691a64cc806c0d152c003e08056ff006f40800c4b52d80016080a85f00cedc80302660ac023008093ef00d2f482ec067b9c000e080a6d50015f8800608350dd00006480183a80ec0082086dd290000d8802c,
  0x8087f7002ed0816c08020ab0011b885f4094a0ad000030800c08002690111d8803c080095900b2808050bf31e0001c0c8fb8002608006530e248c802808002830627b4802a150e88001a12421c000c0804fcf005e9c800c080311902a76c80240eb6dc0028085f40d000114802a0801669032208800803668800060843bf500023c809a080289f095148803e0d285c0012051ef80018085088003a0805cc3022efc810201a37003e404c1b800620800d03005f9c8084080035902413480060800cb3006770801808001eb0508008058b3f5500050bedab0000608003a908003e5009c7500529a920000c20309d401f20817c63000338800a2e7424006604add8002c08000d3427ee080ba0800ac102ae5c809a08345f500040881fa0800f4736dedc807608016db205f98805610465c001e3284f000281855e000660803379000fb48018b32e84007e13c3380068,
  0x929b1d000044802e08004ff0e080880080a8b0802080c05b8014008086e900dcd8800a0801faf0064bc80600d923c00386e52bc0036081db25000ad88018082e87f0001488066080078d060694804614e0b00072080045514f4fc808620234000781136f0013002223001520b2d2c01f25e24b800340802363000780804e09cf69300000c805a150b700066088b5c500012c80b60805a29001718800a080089b0029348026081cc970002a8844a9c9e44000608005030203f8800a0800b5702e0bc808a54b8b0002608002cf0800377005b55001e08031a9002e188012cd7c0c0046086ceb10001c8807403e4b000400800e950058b0807e0e4c24000e3c76d8000c0fc800001c08002dd006ac880f0075df8007208018a700dcec80ced45d0800d6080b14d0006fc803e0593c000102000007600ea0806c0810cff00436880060808f59000414806c0800a31279edc834a,
  0x80006b080022d26b6cd00c408002830066b4814608359c3000530805ecb801400b40800d810125c4800202f198000a08219a1000a148012080010f06d2f0800208034130004c4801e037550007267016c0006043580010c0805ae5000dc8814601d974030a080d7fb0086e88080080fa3f0033688294dbea20010c031e78000c08045ad00dc50801e08008ad02dce480c216e23000108065b00014080103d08d9c88016080c54100518480500800b230087bc803a080079d040f3880020ced1c00880806947002afc802c0800e2f04d1bc80120801e2f00656880165e5654004208003470169f880180801885000918808c08005771b48e0800c7d39c8005a9ebd2c0030025f9c000a0800cbb04dd6080b48a868803f0193ae8007a0802fcf0012a4803c063e4400dc2dbd54006c6f58ec00120e31d8009208011590183ac801e5dfc88004608000a707df048014,
  0x8037a90007b0800e0803b590005d4800a08001cf00804080380800f43060190800c080e125001388800c01da20007802e370003c08005cf0f39e8804817df980078081cc3300023880c60800d85005d4480e80801c13001f14806e080402b000400819e08001331cdb2481ec0d47ec00220ec41800120988b0f00000c803c08001c11068fc801a08006df002248804c0800b8d02dcc08014580ac8003050e8b80282188674005a085afe5000100803606ffdc001808000830a522c801c97eb040084080038f262eb4802a080013702efb0800637c56c013808057e50003cc801208064010002d0821e0844ac014208001eb01839082b80801675003c00800c03f378004e080254f0114cc802c080bb430001fc8024082b51900008c802a039d88004201aefc018a080035f01fec081203f0480002008054c50121c0801c0803469004f388020080119b3c8c6880280808f3f0002b8800820a8c800a2,
  0x800295080041901d3a1002ab050440030083fccb0003e4800c080410b008934801a0804e8b0260208018080051500499080180aa2c001a8080010101533080420800a392b5e64818c0800305025944802c6e9b9400064cb950006a827ea4001294f99800c208b817500001c812a08001377dfbe08192080158f00303c801a0814603000c3880064315540006080043f0133d0801e0800b8d00346c8048144d9c004608c8f8003008002d70075a882d208396050000c482680803ebd0393cc8042080149f204300801409efa800360800233080023b0067cd005e08a5449000030802680375c0030080397d023b2480060801625002d3880361bc2ec0136024c60004804a5b0007a0d17ac026208002e7005448812c27c480000808017e904f8d0801e4e208c007c08060e900d224804a086103d00018880220801237000e04802046891400402dc5f4001808001911c59cc803808060d9000f34800a,
  0x805411026de881d8081b90d001b1880a8123648003e08001bb02a3ec816c30d47c004204c0500068080021d00bc80802a082b9a90000dc8036080199300dc40805e0812f7900087c800c23b4dc00c008001b701a33480083d0d2400120d917800060800d13131054803c081e7e1001244802208000e308000e902505100368c925c009c080c0110020f4809270baa8001cd001d005c03bcad00018080135700124080820804c3300e7fc800208c23c5000028801c0803d4305b0808056023aac00184c9ad4000a087354f0001b080060f9234001208000533c89a080ce08008e902428c8024082b297000554801c080011b06d9148026318aa80004080001d14eb3080120805f950027b4806c043f44008045c79402760800653537448801608006172339948050080025701122480280801d090356c4801814b494004a329018002e08000a307e54c80260801b7f073b80812a080048b037bcc8246,
  0x2899800180813d1500265880320800de514bc6480540800b51018f7c801e08008c302723080a6080178d0105fc802a080006b206430805008038c9005870800405b5a80026041594001209a62800ac0800dbd005160808c01af9800060818c7d0003bc803425ec8401f8551a2400ba0800067080008903ca51000e08017bf00109c8024221564000408003d7092424800e088553d00006880180260c80030080042d901ca8c1720801a03002184803e05391800a80869c290000288118080008306cc78826a08a89c50000248158080161b00442480460802ea50005e88038029ee800040702900030080005908007cd03435100200801d3f0472d08096081fcdb00095c80240d41c4004008368570003b4801e080051133c060801a063874007808482110000bc805e0800407103f80803803fbf0013c9faba800ae08003970063b481f4034dbc017802724c00320a0300005a0885dc0012,
  0x1732d400da3ed7c0005208041b701b0e4803c0800419018aec80180865cc30001d48032080f6eb000610802405a4d800180225980012080028700be34801e0801da7030808801c0822391000780800c0800d79019f688006dceb1c0018085e84007e03ae90016e267984009c081738300012c8536091b1000dc0801ec501d838813e09f38400200804e9500be4c80360ec7d0000c696bf8002a828db40028080af8b00039c800605596800360829f9300006c80840801069025aac80bc080025900834480160800aa905f4f0800801c4e0000c0801039022fe880280562c80006026124001408c4fc9000014801608029d701c7e880624b867400b4080312d00062c801c080008308005bf04b11500140807a050003f480f608001c9080028701016100a60662c4022e0b347801a00aad2804f0080169301b9a88038080095519eed8802e03c564005a083114d0004388018,
  0x8fbd17000018816e1cd8bc005a08b5b2f0000188048080b93b0007f880f00800c1100ceb880020800f0b0197b4803c039b9c007e080161302a52080060800137024bec8054022edc0048080850d000604809a080001d194b38801237b774008408001cf08002a10081fd01260800ed10117308050c7a63000400849c6d000150800208001cd08001df00f2cd001e0843aa50002f080060801b0505259482c4080042700c60481ec080024111e8c481bc01c14401c80be74400400826245000144801a08016af0020a88036080ab0100040c804604daf0001a37ffdc003a03ee08002a081a9bf0001a4801e020c8800720806f4d00333c80541f33ec0014081cb710000948022080006508000e9065881009c0ccaf80038080195b004a18801c08005170070208002c0d174000a08004eb01fcc8801e08027d1006594809606fba0009294a26404b01ce2ec003a0800aed02f958801808000a308000ef091a5900f808016191ffa68800a,
  0x2109c003e03e738004e081116d000134803411d65400320802bf90005f0800a082bbe50004ec808c27c52c000a094a70003e9b6954000cb9920c002e080042d120a2080800c45a00054838c280094080085f0eb0508048080c93d0018c080c8080016f14975081ba01d2440006080047f0548d080080800ae5052160802a080050b84010c806620060002440806d99000918821e837c7401e6080026918493080960802c6900125c80400800b29847d64803808cf767000014803c05e40c007208121b10019a88010080004f0ae85880020c9d540064080059f07dc7c80328914b8001008017f3017e9880420800d8100249c802408005ab091a64808c1fd3bc0028080169f000a1480c20807159000a1080420e2b94003a0800b4700c138800c082a7630003c0805c0804fd90064b885320801021006534800607c1e8005a081330100041480741828b4007c080028315a9ec8036,
  0x41a78005c03523000dc3abe88003c080031d012720800208002f50800515009e3d0064080159103fc24801a08003010564a08004080543b0003a8801e080068305e8cc803608a7479000030805408000b5080016f02a8b9001e0800239041f1c80240800595702a5c806e0808003000ad8806a156f9c004238031000905b1190001a08012471723ac825c0802cb30b550c8272573e60026a09d04c003c0806e450036ac803c080135d0261148004681aa4008441c06400300803277000aa48014080a4b900dbac80dc33a134000c08021b3000cfc8036080010f01b7688032080103f016bdc80061a6a6800728c9d5c00ac08000fb0d2a8c801819d45400e6093f2ad000020802802ea700008080013301f1c0802e20988c00180e4924002a080552b0004e080500800097113740c0760a35e40038028f9400360a33f03000008809c080051b00544086d608feec00d2026d30001e,
  0x8bb114003e170120001e07fc6c000608005c907aeb880780801639000cf881da04dedc0100080090500819c809e0801c4515dca880962799dc054608016d300358080284c1d90001a080004913c60480102f45040086080059955c630803608080a5001cf48004c8e89c0006a7c610000c104f2800020411bc000a080018d0d2c60802a0b14d40062082fa410001488078065948008808066b90023588024417b4000300801bd9005520800c0810033003d988006080486b006504801808382490000e4809608015bb000c6080360802f4102a83481861aa0480002081d49b0002bc803439918c00200800fef0da864809608053450013d080cc09ec38036608005ad003334830682f2e00058201ed000d20800f292733b48048080eac700072c801e08000977758008002b7f0dc0024080886100b0a48028081ac1500021c80300e4e640002080108702030080dc,
  0x80023bdbb3e8801811cfe800241bcba00014b02d1800545de870008208021f505c58c8216178560001e1e0d14005608072cd00116880060800e1d0382fc80720800b8d022f58800403aa4000020800a6f1f714c80180800d0f58e3bc807e080005308006d30464b103ea089f45100005c80e8080276d0009fc80180800b150224f4801a0fd25800105938c8002c2b3930002808001f70900c08006541884002a1d6e20000c080017f0800191090e2900d201f53c004208006ad955920804408003fd0041a88174ababd000365915d4018449377c01fa08016f7010598801e08051970012948034080026525a6ac80b47d8e6c005a45df08003e01dd640100080035501b75c8168080401b0062f480060b0c10001a08000a75a06f480220e8c9800240801b230b26b080500afcd0009008012d1002c30807e080033d01b83c807608441190000d8800c080076d677eb0802a,
  0x8001f70200488078080092b014d2880460a9ddc005608032290032f0815420000052d16688086080103d00307480d22d689800f4322e3000de080c51b007ecc8044080170900163c80601b82540204086b153000104810808152ef001bdc811e08001c901f06880022d16cc00300807d0300026c806408013d9003f84801208000bf11d4c8807207127400c608273e3000078800c05d9c0001401b9e8001064bfd800140802ce90bc810805e08008a5c949bc807e0812715000738834ea982040026033470008e0ebe0c000606af68003c595650003c01bcd8006c1c08c00092a9d2cc006c0806227018bbc80c40818955000624803208ece1300005880ac080001308000531ffe01011c081104d000d78811e08009070804e48066081a4c5000540810208088d300198c802a08005cf45b1a8805a18b0f40008058da400300802d9d05d9a4807008019b501cfd481d60800095080017f0180890190,
  0x393b0002210cb84002a08042d300250881560d13ac01ce0e4a50004446dd88001208038cf000c94805a34cb5000c0080014b0b8e5080660801ddb001114823e0801a8900dc9880ea0826a5f00009c8080088fcc00cc2b60e4003a0800287251748802a08019b102706c8006080356f000e888066053cac001e0c6360001a3dcdb4007e080588d0024b0801c033d680038180000d805328804608012711cf044802c59303c00307af1ac007c0801345054354807208002b30428e88014080246b0aaa40819e080013d01bb7485b608000bf0286f8815208013df24d8dc801603fd98000808007c9002b8880121b1034007009cd8c002608000430407688036080047f0036a480a6080e6c5001b30803008005650b6f10801a0812aff00158c802e04c2c000480887f8b000030805c6455680042123fa400640802c77000fb480720800c5b009f78800e080d8ad00013481aa,
  0x8070790017b880540809d1500048080141841080058080010d045858808a08004cf8841848068084070500004c80480803c350003f4802809646fb00000c8032080048b00728081e00800a570236c081cc080043f0dc8a880180810e53000c18803808002a10a841881000c514801ec0a7550007806894000060987f2d00000c800e08003470088e880ba08002f9006584802e34a74800680801aad118fa88018080f9a30040e8802408025010f9c8080fa0803aa5000624804207c27800260828ad100028c8096038b100084374408016208414f70001b4824a080003b0800047138c91002608153a7002e34804c09c349300000c80cc4e5e2c00ba141e400038037c1003e8080010108002ab018001006c129258008c0802a13025c9080240800b990039b8801609b49c0044104a1c00162a3078002c0800f951e6a70800608000890faec480305a77e400340854d330000b4800e069760000a0800371012834806e,
  0x34c30c002a08000a305cf80801e0c91e4002808000b508002a502bfd5000208002830887f0804202f014019c0471e400de08076030003a8825808053e9004788802a080e66f000d74809e0256a8001e01beec00060361700022083be9f0001bc80240800af10017dc801402bf2400420a8968000606a874004e10f8d000605c8070004e098bdc002a082d4cf000a608024315e48001e0e6ec40046080078d039b708012080d2e90002dc8068071eac003a0800fa702659880205efb380024080233302ae60801e1cfc540054080005343903c8160080102101d154808c08986c90000a483b203e1c002ee080002508000653ea9cd000808004250b6dec8024675ff40004080824900188480020800295011300803a0ae0cc00487a6124006e0828b250004608036059b0400c40800397012534804e080f2b300141080868560940012020da0001c,
  0x87d731000108800208241510000948012080d9b5000710807608192a700012c80120806dcd00f900800c935d7800024bccd4000a0e54d000029303c400400802033066f5481623053580290080050b003c988010080163d008c8880440801d230047c0801e21d64c0250035c4c006208153490006a0808a0804243003fd48070056b8c01f2029fb800de0802ee7031f2c806208c6d6f000028801208000f108008bd011f8d005a05ffb000221fdfdc00120800239651eb8807a0803067014a2c804c080428900642c8048020f1c01089d89fc00681382e40006814180003c0b05add00000880240698c001680edfd00270080092f02815081a40800e950cfe3880220800b032a096c803c1a3bbc00140819d290007dc8028080156b001f14807e0458e800c210539402083ec7b402f40844d4d000174800603e670004a6bfb1c004208010c90593f88012,
  0x3b60d0000806ef000004dd6c58002c08006d9005c6080241ad81800180800853096a18803608035ef000b0c80100800a8500153c81e6080001d080013d0841510008038bc0002415de080108baff580154024240036c175fc80024045c60004408043af0004b8801208019db00f604803c0802f41001054803c9d6534003409a023f000024803e760d60001e903304011841bd7c003008035c3016524803e7ce068022c0800d3d007f8080080e3c9000360801bbf001904801c06219c00c608007131155c0804abb468c00166eef800014d07558002e08001df325dac809e08002ab0221c08424080810500f76881aa16500c0014080118d002ad4805a95be98006401ff8000449557380136080026900ac7482040800175080058f00a83d00021ce080003c080151f001bf8805408008ad010ba0807e0807a5f0043e480120800eb7175f408004,
  0x80098504f5c081c8522330020c082b33700051884029fe87c000402d2f40032169e6800cc1005b000100f1e90001232397c00240802653002d6c800609bb3800440a4ff0001008049e102ac90806808002e75cbd80805a11bfcc006a0803aa9035898801e0800cc705f40c801a08032f3015c2880a0041c8800ce413944002aac581802322b1d2400b40800aa907581c801e2fc73000120800a2110adfc800227cfe801020a7074003c080701f019cc480d0080022d00b96480180c91140222aa0e38006c08000710410408138723d5000086358400006080315d05bf3c8078025b44017a0800a931578d080c4754b18000c0800293080049d01b031001e080455305058c8026338ba8005a635f0c00dc095d240186076b3000fe08033c102a53c805856537400e03507ec001208003970072e08208,
  0xaa69c001e08000a7228100802e899a2400d208012c11b9f0084b0037020015e080034701970c802e08ada95000078800c0b3c10002608019150c23e4800c08001750800251036e7500282a8cf40042728e0800240b3bb000a81768e0001a08b120300007c8036087f97f0001008034036e88004a080141b00ce3c8022080004f163440801ed9e03c0014077b54009c31825c006650a758000a080119b002544802c1e87d40042080e7df0059d886de0803b1103d954801808000ef6a118c810ea6f7e00034080283d006078801a0571340064080ff9d000ec48062080004708001fd0b2fa900100826623000108804208045770007bc801e02dbb8001208082d500f59480cc242c940024da81f4000e0215a80024080043f00b2f0801808004fd484c40801008042f1012ea0801a0811a5f0006148054080092502965480160805e9f0092b881ca080007f03529c80842da4ec005e,
  0x8032770441c080f0083dea1000060805408391d30002b88062302104000a08000e508001f302b7a1003008000b3080026902c701007e0800c890278ac800e3c77c80034d6f380000808021b50bc590804008006558a06f0800c080285b0038e8801a0800071352d5c80123c7780002a0801a050158ec807c0a137c00b00800935004dbc80220800dc901da90802c071a2800340bc43000180215a0000808663b30000d081485c1c00005a428c04033e7f003001300800b51001a7083440801ce1048e68803608608a70000748064080373f0510fc8144080013300cdbc800e99d670003a08000df02ad8c80120801231017da8800c17b920000808b0ef90000b0802a080018d0165bc802a080047f0fe848804e1b202400a80800b2990c0c480522dc918007808000ad0800469014e390036d855d4000605bef0003608001a3d97d3c8038025e7c01c0080d8f50002f4803608086d700a998800808010f102bb38804e,
  0x6e124002608280070002a8804e3f3e2400a64a88300024086dbc100007880120800bf502f37c805008061ff0005a48054081e67f00040480ee08e440002a08064930047948008080046915313c80a801c8140054083c2e100012480420567a0016808009c7010010839abdf6b4007208e12800145ed770001c76b468011408058b500165081680800955002d6081d6084690f000034801009d90f300000c806008affc004e080624b012a08803609bdfc900000c808c080088301b8bc8058080106902dd5c8050a7d1540012080ba2500658080600800af100ae40801e0800b7b02e184801c080025f080046301302d00020ef2e800240801537093d00804808007d300293080fa08020470156b4804e01a2200044080313903db2884500d5d78030c083d0ab000220801602b3bc002c03845c0040598f1400120800115080017f059629000c08094c300d6208026068d1c00fab6b7a00030,
  0x5b6a040098080f80b0040dc8018d8158c000602a0b800b2ac077c030004aed400087c8584000608303f50001e8800608155c3000154801808015cd04c634800602f8f00028217c800018080326f015cf0802405ec68004e080bb1f00024c809808009231d059c800c368aac004209098c7000020800a08007b50053f4810471a964003c675ddc02140802ed30742d4803e0940b8004e0858f8100008c8052080170f05cfe8801204a5ec006c28cefc025a08000b508002b303e91901e4082692f0000908302080694300c464801c080083f02334c80120812f010000f080080a994000360800e17001eac8034080101f37a55c8008080403f0075ac802e08003594ef0008038082425d00011080240816cdf001b0880a202bf3c006a0865bb500003080a2dc8444002c0845c7f000044810c08009350d01dc81b80c7e8c01c2080166d10a0d8802eb69e5c005008600eb00002c8004,
  0xaed3401da0800905032bf080a2063ca4001c0a5643b00000c8006042258001e0b9ed400360800137080035b0147c100020d7b04002808013bb002db480260802c2f0141a0825e0815ad90000ec81d4087af5f000164802a0800eb702862880121e812c00120800e750026208106072b7c000c0807ba9004d0480f808000a708000e90171950058078a14002a08005090042788038024fe800480801327002c38804008029690054a8801a2c467400280801c73132aa4802a08042970270f08006081d8e700051c803c67d60400367a85c0002604cbbc000a0871e000300c84000048169ef0006c0800167098f2881ee0c2630d00000480340806989009d2c8012080017b2f7750804e01ab4400143b8db4002808011ef00297c80441e42ec000a0d4b8006001d4180000e0801f7500179c80284d2e54000c080232700be14800c080b6570002f480560800eb1030788809a,
  0x802881000dc88012080305b0707948002080457701c4f0800a27c5dc001aa33888005808031670620888014076150000a5c1b7c009645b790003608000836f85d4801208018b908e080800c96efe8007401c280000c088ee97000028803008001cd08002e30491c900181c26e80042085f55700013c8042081143d0007f08022080274d0105b4800e08014cb00b890801e0801837000f948028cf3cb4009206ac4002da08042b500e10c819a0807dbf000b088492080043f0296848004080010f02c07c802008009ad3ccdf4801001f98c003608000c19a4e2080180804505000e70801e191a240018082dbf300009c802a0802e3f008a908014080adf90012c880283ff6a8008c9bcba00024373ef8004e0807f130025ac802240db08016408008bf003490800c08ab3800a00800c6d001608802a30674400b608015d7004a68800a080176303b8ec800e0802ec100069880163d6314002c,
  0xadb104000201c8200078082a61f000670803c5f47780078081244f00294880c6080148d053b7c803ab9a8e80168080214100160880660800ac102096481ec33ccfc0026c29008001602502c0024080001108000711a3e5d007a081f6b50004a0804c0800107080031d04d1d900720800bcb05d6cc8056064f5800780805deb006a8880360574e401900b1cb403980801fb500089c800c08002ab83e0ac801e0a18b6100000880640800bdd0d28d0803815c980005e1260fc004a08043e10020b08054080632f0092d88010307f38006e12377c0106080006d02aa80815208011591bf1dc8024080bf710001fc804e0f69b800349389d000420b520c0080025e64002469ded400123ca9a000340b3838009e080025f00753480100890b530000248038b746cc00280808f4500090c80240475a402fa08031990035a084c208185890008ac802001b8740142,
  0x8000b308cfdc81ec080371b01b32482580802e2d00cfb48198081e1210005dc800cb67e1c009208017f3000b80807062bce0004a33b614001e08005f301b11080d8130a60000a08001e705abf4808a17db2800028bdd8c00540dfe5c001808247f300061c80f608176e3001f7080100807f6300e1f08090095d4c900003080063d31dc00807df4ac00180813b110000c4803c114614000c01a894004202cba0007208345d30001dc804608000597186b0801a28fb2c004808004a300a81c803a7c33c8005008002230bd17880a208058bd0079c4815a08006d307ce60810e1045a40042081b8cb000240800808021730013d08006aec53c00c40800af300e18480080ab434008e08003a160d3b0843e0479dc00a81a8764007a0800eef001130808a301094000c0810e49001bbc80ca672e70006208099c70001f480dc080ee63001f2c800e0800e27001a08803a,
  0x80065b0163808008081304500053080580800139043440803e081c7390014fc804208236c3000740804603141c008cc1535c000a5da93800720808d0b0002f4807e08138110015a8801e01ccec002c519784005a4b4c600058080003504d8508014080100f021188804058b43800802abed80010036bb80006080094d295a6480301eda1c0066080cf3b002a9080ba0801c1900209482b20800397346908802008000e300fc68800a053a6c006008021f50008c4806e0437080016159a140068080205100225480d60803dc90414c083de1afd84013a080018d080043f00b35100be08000e9098e8c8008080049d008d2c801e0801f1b075d28803408e068f00006080200800b0300692080300801d63001c40801e08009233ab4e4808a080a0df0097908004080a4d10001c8801e08c0ac00e0025d6c0024080138b009d0480720800511004b4081f67257cc005c08000c10a8dfc804c097f94100000c8048,
  0xe32bc000e084836b000110801608005290065f480320815805000320800c02304800661e8d74003c0804b6d0003f48130080e9ef00027c80240800d7900ff9c800e22900000600250c00028959fd000083816e000840887793000158804e1bb0140084080366d000f7c801208077a701729080120807dbd0006a4805e08013bb0b9f70806e091eecb000044812a08000c108001255bf80104e00846c000081d8730002a08006bb02e0548030080b8eb00013c803407568400260336e800180849261000058800a080006108000bf032275001a0802ea30047508004880458001a080337f0012bc80240800d4f04e2e480120850641000038802a080059f42013c80820804e8b018bd0801808006b9002ca080ae078684013e080076d38ac48840a08041cb01b3a480d2084f4e700007080040801181068b98807813af28006e3fc214005411c2c400346d730400186d4a9c000e080075500cf208070,
  0xa154a00012081948100078c80060800a9f001ad080542f00e8000c01e0f0002603989c002e0809581000be8812c17d1b0001e045fcc0030628314007a8de92000182a32b000661d5a9c000c0805345000c2c805a09b888004e0803bff001c848072026f380240c10c2802ac080d34b007c4080103ec2e0010411de3800780816727002698811a0815eef00316c803c080018500babc802e0278a0001e0801d89004824807208004bd664f80800601f25400180824fb500069c802a2cb6b0007408097870001b8800a0803d7301b51c802002f20c00dc08001af008cf4815e1117c0006a080032901023c8068080018d03da14805236994800180800fd9047688801a0808b5d00574c803c08022e50050fc8010084a94b0000b480da080092f0041088046056754002062479c01240800e212ae0c4832a0bd360020401d4a80006,
  0x4d1cc00924f52680018080078d0f92a880360dfc7c000a03436800ae080299b020c348020074bb401480555240008096ab4001e450ce0000c0a5060f000008803a08211ed000294800219607000480800335079e80802408025cf000898801e01b634003a08001f703b1a8802a13ae5c035a28548004a6080241900091c80340da82c00967180e000023584bc001228000052d7828c0281f6a580012080c953000144801808402400f8096d84014a044cf0003005d190001e08044c9000854802e1674a800380801a690861c88052080bb5b00207c80021e7dc0001008009e30b72a0800246991c000c085fc690000448010311ba400b408000975ea6dc806c021dbc01640ff14c03f00c29440238080008302d384801285f3f8003620511c0012080004308001b70855490012028e54002a,
  0xcc8cc400b6080065b0029608034080222b002a48808a01d45400986b881401500a3d54012a05b44000600eb080000803b8900048080a0ab0069e080361439240016080161300c0a88168080a7bf0036d8802003a988002a080020b0160c483e2080205f0037e081e608135c500216c806c08001df0204fc809c080ae710012b4800e08017d5001df8801e97840400120807bfd0005c8802a08000a706ddb48012080fd9f000370803001fd9000400834bad000510801408003590241d8813c08039ef00a77080021da75400542e5ba4004e0618e800d00807fb500ecb880a4c05c2000a6208c4400440b0aac003408003a90c1b9c80c01abf740026080610f00683880a075ab48005c08001cf01672081c019dca000681dc4b0031c175cc80138825f48006c180000508001673732310036065dcc000e22f708002a083b1f10006048004,
  0x8cd3c00ba146ad8006832d0c800ee0800d3d38e79480ae604950006c080014b04fc9881320834cc300026480424bbfd000081047a0001c080006124d3088014d744c0003c080094d014f788156080169f0043648016086f87500003080ae51ba0c0338083dfcd000284807643f5a8015c08003df051780802a02646c002c08009770047848054a21a440006080009d200720800602ae2c00b4612a24003404731c00e61eb438003408007cf028c50800e080017f080019900a57d00540800257207244801c080021d01ea8c836009f8f4003008000b308005cf020e1500f80e36d4005208086750008a08138080022300f570802c0801fd3005648807208049e7005ccc805a221b000066080605f01bb14805a0832dd1000580829808006bb4c2d50810a085f8db0000ec8024080041b02ca4c8004082b72100057c805a08046c7001cf880120802033155f4c8026756e0800360df8740088,
  0xc7b5c0001e08001b100cebc801e03e5180022080006d055a4c803c0800977001c44800c08000c5080049301bb4d001208008e90ff3908050080031d00fe30802e080374501c9ec803806e554001e038fc80040617dd8002a08068ef00920480d422fd8c008e0b223000bc0842ecb00044883220802c77000ccc8056030458012a16af3400f2080092329171080c0121af000281ea3e000bc08040db006ab880340435c000a808000e50dd31080500833dc300005080b408067e50014c8803c08000ad07d2d080220837f450002648030080cb6500557480322f7118002e08211c70008dc80c00801741014e7481ac0c11a40036080af2b005d388012080065b0085ac80760800125ccc3a880f6082c94100087c82de7d74d000724637e40012080039734d9d88016080123104629c80845787cc00fe0a776bd00000881861fa17c0018084c2c0048080096b005ef480c60800269009200800a,
  0x8000b50800293058aa1006e08001c104885c8010081d41f0002ac80720800053080006526cc410006050874008c086255100002c800615743000b814796000a80812c77000b70801403c06800821bd0a4049e05c898002443ba200062b6d3dc00a608004690039f081580c982001ba08095cf0001a4800e0800373005390801808003b909b4e08042087c87f000044804016da24003e08000890474a0800a08005ab1a915480080235e4003c08001a32dad9c80420800137039b0080061706ec003408002a107b03c80444ba5140054082cab90001ac804608006b90071108080081f23500025080060805093000b84807032c4cc0014d95f1c004008034bb0007d48078824124008608000fb08001cf06ddc1005408428c500056882e6080010d080024103e6c501ee08000a30d451080060c33f4004208000b508003a101b261007008058f9000480801e0800ffd00d44c800c080460900054c801e08002e70052b082b85296800260,
  0x40d55801de083bbfd0000fc82de0ee220001601d19c000e0800d791c8998800408682eb00009080305dbd3000146e1928001813f89801de26af24003c300aa400780387b40008082b6f300042480224db9e0000e06eb34008208005db15ba0081740800511009498807a0bd245100000480060800fd3001088805a0800259011534801694a688002a03318c01167f8c58005808011f503a488800e21c5fc00060803c0d015e60814a080044503b26c808e0801aff0246308080081f5c10013d080600801e490015b08448080ad3f009f60800808004d50049108048080116f3f91c0801e08058030028dc80221b3240001e08014990048b48012080abfd000360800881d3f00078080177722006080160801a7b01509c80060367f800e0049eb802800c79f8015c080470f001ef0800e0802a730071b4805a080267b0048208120080045d0ef4a080f60819c3d0001e4800a,
  0x43894c00d07b5b44005c0802029051eb480220cc648001e080011539363c80ae080098524c5a080a4080854b0003f8804c08001b701b24080600aba8000240800133026d1880502d2c38002a080017500df3c803c055934002471ccfc0036053a68006a2a00840038080292105c14482ec0801933002154804e080570101ed2080180811ce300015080ae11937c00ec9c2bfc0042226168003a9ddb5c004808000e58d435c80089a47f4007e09c34f90000088166045f0c003208057e50006c880ba0800aed0b637480a628a838004a47b83401ba0800fa103f93080500a2e9000160800f0d00534c80d2026d00002a08052e50029948062080080f003268812c027e90012008042c5000eb0801c08092750090488042080003d40a3ac800608001150dc57880140a6ae000a80792b00016420f540096557238000808213a30000b88048,
  0x8192580032081ab6f0000ec800a0464d0002c077e18000a6f73ec000208033ad003100805a08003f53644248046086ac0006807d950000c0801c4f0015b8805808000710fbb68800e045794002a080b53f001f4880300b783eb00000880c08becb8008808001f7361de8803213d74c00360b9558000a344a84001aabc6b002ca0800241080035b015f75043e0330e0009433931800a408046030004f0804c080013905710880b00bc6f8001c080b49d0039008002082d8450006bc806a080165503bcb8803c02661000122b34c4000c044fac0020021eb4002e05cec80068080015b3d9f5880d00800841b741e8801806859800060804639004524800808012fd000ddc802e100001f6504c0803c08015f703b2f88038098a5800b803e928000e044654014e0b11b002d01b753003f8080598900cbe0805a1a2004000c,
  0x6545c002427a604004c04728c001e24f1b000080515600006234a3400280bb584001e0800049067698805a3a5c6c00b6080038b005618804e0800409412d7482f40840c7500010c832a032bd001360801567004d04801208024fb00570080a86bf67000a408034d3005fd880120bdacc00162a3a98001e081631500014480360800c41199f5080ae311094004408093010002bc80280805a67010af4804e08008a5010ce0806808001f3007390802e08d5dc1000084800e0827b95000238801c08013274084e0805408146e9000408801a0845f530003d4800a024450000e84e0fc007e080092b00309880400246d806f008023290298388186080000d513aec80a80800ae50123b4801e0d3920001e078ccc005605880800368175c400a008011d700a9d4802c0800dd500419c801c0800abd00765c804a6415a80018058d48000605950c0022,
  0x31bb1c002608149ef000c4080c608146f50012d480120802ecd02e7b080ac080427d0036d880cc3434a000d20800fa1004944821008346d5000054824008015910061ec833608001a3378ed0802029aad0001e0860ed500027480241872dc001e08019cf0d3f1080d8041740001c269b38006201b81400303559b400160866280008080020b04efb8800606d24c004c0219e40002049100012c09f0080042829bf4002a0b4050001c089068b0001088024080881f0031508026d600b400120f3ca0003c01b698001c0800095ab7dd08098080008908000a301e50100300800c110018e0800a080013721264c801e0bacf007820804d2f000424800c08008a50117a481b002018c002e080002508002510fe089002a08ead87000024805a021db00084080944b00178880440801a050376a0801e080076d001dfc801c0802e0d01584c8096080f5f9001a4080260800dc9022cb48054,
  0x8006df039568800a0fe5140056354a28005231b30c000e0800265064b888012080040700568c8016080e1ad0005588006024504001802022c00a801b21c021808009ef2b5be4806408005ad08007b5003a8d000c01da9c005408acfc00085d779c003058995400300c3db15000004800a08068e100024080dea9dd3c001813902c00aa04fb8003a0080033bd2bac0821251e63c00060ab830001e080014b07e15480b8082965100024c804208001af080045d00c961003c080020912bf2880200800955006c98803016ee68002a08028db002b84801c02bbfc002408016bd0027fc80360805cf90057d8801a0801de108188c80880ab66c008408000bf10d76c80c63815d0022a03a4b40012153ab8001e080016f08002d70246c5004806a10c01da020c780018947098000a0800c9548b3ac8008083e5150002e4802208021f108a960809c03649800ae,
  0x84b6d70000e8803a0800a67b7546c800e033638002251e88c000e666128003a08370f30001a480de0a7448001408002a5016d60801e0824a4b000cc480160fa51800440800ec30b0930802a08068870087ec807e0800c61029fe0814e080085f001f7481f4080026b015bd4807c0309840048080051101c2b4808c02312c00160800025142230806e102dac00061d55b800eacebcb4015615f3c8029208072fd00543c800608c08dd0000188024080263f001a10804460a538001e0804067002fec80a2080298f0705e8801c08002ab08004930067b100a80800e270090608012080191b110acc800608001511bfed08026080ff0d004e74801608020a1000c78802c08007270027a080884496100006080166d00911480260803bad057608802801f4580014081cd11000080817808003133f963080620340c4004208f25803a809aa98004e31d114007002223c00601526c40002,
  0x8011c5002d64801e08004cd24d51080040801e0b000a98800e0823aad0001648018083e7e90000d4806409d3c9300000c8006cddf88005a31c44c005608a0a3f00009880244dc420006402587806ba08026b300b37c80b4080364002a080181d012af88056201afc00ee1000029388260805a0ad664000e5ff830003c08058c100252880303a6358001c080010703894080020810ba90000dc8018209d94001e0806a2b001150804e3d2ecc0016280000308000534eb2d9000e08053fb01519c806a0cc88800380800c070322a8801e0821a0f000dac80640800c9d2a56ac802c0801d7d024f4480cc0801d3500198480041800011200bec810e0801645005f108006080dab30001ec83060f1b18008c08095b90002208442080095f009b3480263aa57000220809e5300066c80080246ec003c0803b1b00331480660806c91004eb88006080737f000bcc808404a57c001203034000047903f80008,
  0x1fe288003803dce8007205deb4008a2e21f0004c01e4080032080063d0023ec838e02968800981d9818000a08001b703582c8078082b60f0004ec80120800083d8f30080a408003fb006548807696d05c0032080051100ed58801c8c7150005a04e75c01c808024170036cc803808023510390bc8030080022d0c74ec8084080020900832c80584237d400aa03037000600802a8b000bb0801c080029300cbb88002053b34001e080004f03cf5880a809f63f3000008805a08056330003bc80300ba194005203e1f0003c08141110006488030080229f007a58800ca34460007a039e24009403f24c007a0800c0b068a70860a080e8a5003f0c8020929ffc002a0800ae7001bb8806a080036d1a41a4800249d350002e0806053004af48054080099b04f9bc808c080072703205481060b5ea801980801a2f00253880020801a1102b4d4801208008bd0825d08012,
  0x805315001434802a080227300bcb8801e080564d00525c800ebc3b90002e0bd774001a02062000c608002cf08004cf008235016c35ba34026a080771d00afc880c008008713fde1880b40809e8100d74080200809feb009c80801008005b310d6a080080800ab500a790802a0dce740028085963500003c800e804970003c4286480040080d013006588804808007c90047b88044080177b058b8080061714e4001c08001b706cb94804e06b3a000140394b8004608003050c5e2c84ec0801877012ad4800c1b2214007a080438b01e3c880040803f3d00150080140803f59004658803c0800949056f20805a080023300aebc80de1a35100012677be400f40379bc039008006d900912c803645349800140809acf005e30800408c609b00004880440841a0b0003208072065984003003236c003c050734000a14b830006088c170002c08018431fe2d8805a08001c902effc8016,
  0x80004f02fb4080223876b4009e0802ec101acc080b8114c9000260802b9703a364804608002d70140588080c8d188005a08b9da10000148012080430f0264a08010108f00002c082a4ed00018880040dad60029c4c146802a00801bc51e00f882265746d4009808d72c7000034802e080649300c5d08050080c013002030801c08e66e3000018803808017f5001678800a0801c8b0065dc80448514a4002e08001a50efc7080841070e8003ec4de04001c080189b01863c803c08005db02996480e0444cd400120276e8000c078ee0003a080413b00156c803e0896745000110804e08123190000d480d094df7c00620804bad032dd0805e0546e4009c1e32ac02d202ae18003a13445400383b6c54004003cc9c008608019790605f8815608001bb080038f02b10d01e697fe5000c0982610012c0a2118003408010c1016650805a1e0a5c0030,
  0x803745003030803608002650800397021c0d001e080175d005418802008035c300179880160802a8b07062c808a01d358000e10b51400d00806f850043ec80267ead6000120dbd6401aa0805c090121b8822008000a311e30880b609b08c01420e2f380050082b3eb000508809602090c000a0351780066080062b01b0b4804a080359b000b9880c0080023b2263488064080141b008610801408005d10f3458800a524e8c003c043f4400e0a495b4004208038570007a88022bd384c001203a05000bc01db78005801df280138037758016803040802fa09b384b00000c806e067d38002e46200c00140d1c7400660801d3f0aca08804808004ff019d78808208009f5005e14801a0802e37008f8080420ac9ac004c0804e53011ea4800c089dd210000fc80c80804be301088c801608669dd000030801402ab380018100002f2a1ca88022080017b080022d00a68d001a,
  0xac8f0000216e92c00280627e4002a229c38002c0807e9d012ef0801008024df013c5080720801f750050f4801a23bfd8000a02a8ac004ea7cd48000c30b67001e8c1202000b4cb67f802d6080beb500155c80160274200032080828501462c802208004cf6daaa88036081d66b0002ac809027f0fc001208005171894f8801e080179f21c6cc801e0a9650005408006235ae0b88030258fd8003808657800240803e8700bc90801005799000c003f21000024c0a740028317634001a0800c9d4ed888804e080042d024934804c8b1964002c06e7ac00d628fa100140263a70004c080988700ebf882ea08011fb00554c80060828ecb00020881b009047800300802dc50011f88022095619100000c801e080435700a368810e08007ed074e74807ea849e00264080c6650001f880023ffca4001e0a90a80064,
  0x8002330434948006080a44d00100880360850f5900006c80382bd4a4023e34c500011608013f335df04803a1abce0005c08031910165088004080015d02c3a0804a1591ac00049e4654002408002590cf4bc803e3c0640001c085494f000198802c19247000ba0807f430013b4804608011fb030d5082d62848a40132cc38a000840418f80008089cd800540800851045fa0805429f638002824a57800021b09a400520363c000b608046270005e4810c0801f010010ec80920800fa304365880340ea33002e40800dcd029c988012082a1e5000394802a1e45b0003c08003550232a8802a080169701874c802e431448004a09b5fc000a117ae0001e08003d10296ac800655a1a8002c085f4d700008080a00800b1b056c4080380805fc5000dd0804c0301f800f60800b570079a48224310b7c027c03eaf40012080f773000e18801c,
  0x802ff504f41080063c9654002422f404012c08005d1040dc480142b56a4001002c4fc00660800a9f00b010809e08072250063ec839a0801ec5074ee0805c11dcb80012429994001005988c000c08108c10030fc8008023224002e0804eb30012608080602ba000b20806371010f2c808c080bb3d0015a48030081bb5d0003ec80460e059800c20800329005dc4808e08008db022ea8801808010212e657880ce08020110624dc80ea08196e100045880364b7d0c0076bdff60001808d99000541b63d8003e08003f1024af4802a0c3d88001e08006df014cd4800a19c03800a80801ca50712c8805a05ac6c002c080235301af9c80b8080024101c80c81ee2cfbc002882db090018a42d3d40026130e1000a80804229001b808046047bbc000e0801bf7000f388004080275f08ca30800e0848a4000a08047e1000ea0800c08107630004088012,
  0x8000c10938b480123641c0000408007e1001de8807e105d44004208042f1000b28802c57c82000180844abf0001108030080019103b83082da1b5db40404080cdf1001aec803c05555c000a0800e090067f88002023834008202c10000c203f7ac000a080010d010ae88014080100f05a4408028080026906c6f0802c0800815008f68800c0803c43046280805e03441c00060821c4f000168802a02ba4c005c080e73d00094480040800d551e3f9c800e0bc348000c0805a4d0012d0801e08cad1700002c803a5a2640005a0490bc01500863d8b000084800e080ba790009508016b86344010a9ccd90014e03a5e400b0080143b00751c83d8080015b03553c80100800335034b84804408011e700f7848042087755d00012880120fcb44001208018c126ad908070044f10023c08005813f4568806402955000300800257383c1080120a7a6c00141916e400ca,
  0x3dc0c0048073894025608024d700078080d447ddd8006c080004305780081a8081190b001a70803280413c006408043a500039c801a0f0b90001c08079c900022880cc080013d033a808006080218502c604802a07e7200014377288000a080380b0004ec8002081a9930006a080481000013080006537a8d1009408000a308000a7058c6901dc0256d0004c080013906b628813e077f34008408001c900d35c82ee08008691709b8808c0846da10000e0800a0802c0f060204800808e44400d808001990f6bcc8138b3d01c003a0fd24800020804031006e14801e0803feb01fb5880a20800827006e5c800c22e8d4005801ab2c007e649b60000caac418020c085b2ef000170804e08003590059cc800a08006bb324180802413a478002c25e56000d0080007f031ec080bc0ce07801140802f41006e6080067b64fc005210125000e408000831cedc8810808007cf7324f8801a,
  0x80015b00bbbc800e0800df3015bc08004157f38003c080044f005ac081f408366f700030880ca08007e12f5fbc800c0805293016c5c803008007cf00b004802032b3e4004608003c701020080122572a400f00809203006edc801e080035f34cec0802005ea80001608137050017648014080bee70078c4801c080041b0048b48092af4d5000700812a4f00393080d2080130d33fd7481805a3b1c017c0ca64c00ee0801c8b01db3881223b362c00305d4d14002a080753d00d780808a080152903bccc8120080739300239c81ec080042783b9f48226080f4db005118800808006fb39b67880220801d7b043614800608000170fd7e8805a01ec0c003c080166d008934801408036cd00058480100804813008c1c801a022100001c059ec800208a0e08000a0801ee3000f3c802076a81c00528df3300036080835700b10c8020031ed400d608028210020b881043732d00054073ec80066,
  0xe63b8000626ca3c002a08049e100b14880e40800d553a8ea0804a05c59c00180800a2100415480164c77f00090087161d00003080540801163014268800c080082902c79080440811ce9000b98809a08020ab02e29c819a08060730007a0801008046d303b340800c0800c8906628880300817e430004088014080040f008120803c08020270055d8802810a6e800b40801a1722adf0800c0702d8002a041e44005008004e109cc448030080122b35438c805208003370800821005161001a7d593c00d808005cb69ac34805e334a4000186a43d0002a0737f4024e1d2b2004b608451f100008c800a60cde00020080035500e2a08012090a131000014800a080921500d5488012080df3700036c802c04b70c008a08000658b02b8803a080371b0047948066120c78004e080411500180c80980802755006964801892716400042d408c00424a18d0001e080031d00cf0c806008b0d5900003c803c,
  0x815f850000d0801029b71001401276900012080158300131c879e08123e9000130800a088e6b700009c80540a97f7100000c80061a82a8000e081c32b0003dc8048217e0400220800af1201f18805470c2f0000c072138002c0340400004a491a800564ac4d4002e0800ddb09da70807205d5040014a58edc001001de440012d99f20000802a5300082abf6e4003008000df022f2c803862101c031e0800de70014c082d0089485b0000208052080028356f9f4802407ecfc002a2318a00006080de3d00084c801809b812300000c80200804643000404804206eaa000d001fbc000500800239022d60800a08009d9007d1c800e080078b0022308046080008308000b599fb950006350f28000e215fbc000a29c0b800d8037f98001e1ba7dc001811b71c005c080d5970009d4800407e2f4002a0386580018,
  0x5e840006a079b54002c08009354434d48322080206500663080da0800a81017bcc824a6bd1f800c2042a840082081c6df0010808132080157f003ec4801a0800ce30246f8803c08016550938f0800c088548d0000b88016c4742400625086480184080438b0032a0803208001c900b84c805a02dc5800043702c000240e797800180870dfb0000a8801808002a1009918800e0800c31593e8480300801f4b003b748226081db210000f080bc23c6780492d68244005e76ce4800380236080090138028008808035810004c8804808005ab00acf880620801bef00617c800a3c0810011c08002e3005d28804619578c00300802479030e1c80084325fc0016080010101ae5080360800b110b295c804e741c180032091adc100002c80120802ce901a1808040080943f000600800626288400800802b4f002b04802a08002d70092e0805e6ea9fc0006080007f208c0880a4,
  0x8000e534ee40804a0800b110e368c81b0080221b001c6c800a080d29d0016388012080016705ea64806e08002ab0062a8801c0800ae50e8f80800cb2c6c800440801a030357a080045c0178007e080023302fe2c80c208193b5000178804c08003e5003fc0800c0492d80078155778003c1d97c000e40802c8102f1488026080087110f6f480040800335b34f3c8006080cb87000e288020080059f27378880667dd62c00d0080055d1d5704824608027550008a0803c08056f30011b880061b1374000ec526c0000608006530e1b24803c086449f00002c8280057a8c02d2080cae50011a880460800b7b0035ac809e0adc9000421fb2fc00040800e8703ff9c80900810e7f00207c80500800e351909f4800a087c37f000090805a0801ff31617cc80620800ffd00cb9880169ea684007a19cd18000a08007b520ce44800e08017bf015238802a88f2d4003c71cf8c002a8d0268000c0801df90698508018,
  0x82c22b00014c814a71234005be0811117001bec80d8023b1c006a78954000061de14c00300800065080014b15f625000c4b86c40062081fdf90006588046448bcc0096080fe270002408020026480000c534518001208024f700bdec801e0801aff0158d8803413692000140800b1b0069b8802e339d2c001e0e1ba0004866003000aa1b3ab400640811953000f3c812208135fd002990808204059c000c08691150000cc80244283c400020862b8002808002d708006b9006b59003e080076d008bf481d80800f95002574816408272b90001f4828c0603cc009805c57c003a08000291f60c8801a0805615022abc80669274a80046080149f002c4c80980816f930002d4809c080127d000f34804608012230634c88006081500b00081c804a313e38001e0fd85c002e7180b000360803347000c24802c13178c0028226a7c001414372c006a,
  0x869ee10001388036080047f0200348020080020900e90c80480804c9303806c80060bcda00060a91ba000180bb9d00096080cb290024448004080019100c93c80240806b5700a074802003299c00b20858cfd000150832a0801b65076014802c0803bff0004b48042077aa00006478a3c0024084da1f000064802a31637800060804b2500d5448018080101f2929c4803a080006106a068802c87b410037608396e90006548186262b18014c080470f0134e0803a02c484005c08150730002b4808e5b744800360d78bc000e4effb0004808001a50d0f40801e08006c50048f4801c088d1a5000054800c080032b03540c801208000c70ba930803224ab4c001208013eb028898803a0800c5f0a794c803808001af031c4c80960803541005a388012080112703ddb48046080041b0058f88116080944f0033f4813038a0b4005003854c000a4b8fb800261e1ec4001021491400a4,
  0x8015650218048062a55bf00036080817f001a7480603ac7b4002208000710784e08192c3194404b004362c00300800397017e2c80a8089879b0000b4801803542400140829d3500034c806c084c3e10000bc80c601e73001ae03da0400202f6eac000c0800dc906ca6c801e39dc40001e035adc00044db20c00200801511000dac800c0801931023464801208001bb20fa8080280800bf50013b080664cf224005c0812c77000874804608093d70076e0809c035ef8001408016192c5240804608006fd01476c8170aebe84009c080130d16ab9c801e0800ed100dba08346bfb7dc0056a126b800b487e840006a03e154000e51e2f000220800da3014e448012547d8800360805c6f0141e480180456fc01c2d9b468010808000e308d85880020693bc00101800007c6393c802a081bfb500054080bc08000e50bcea88040080016f03364880f0,
  0x804adb02f200808e0803fbf04c6448072080139f000c0080180806d99000990801a0800083080052f020b9d001c4a0c64003e089adff000098806408005d5727b6080a408000a307dee88084108f1000280801d3904308080260800d1304138c8048357e24001c0a04e7500000c80020b3f38000a080f9b90004ec8020080ce47001bd4807e040b08002809c76800200803445000668800a080064d00a17c808c0957dc500001480940308c40018038a24001a08da10004608013ff0082a480ec8c4fa401f20800959402e98851c04dad0001208003a9007aa480060800e270125e0803a080030115993c804483217400580a16cf700000c802c08056ff00bbc4803408055a90082ec801e26890800600800067080012504a719002610dc74000a03d6380042080102b01394480363914b80072080625f0073a480a2080008934d340802c0802f51038858804c089514900003080240b66e8000c4448d0004e,
  0x136d7c00502d07f4009c088f4e50000348096080008b080018d029ba10034350868003208016691457bc800a08001fd5b914080aaaf47f40166093060003c01b1c8000c0803cbf001ef0802a10e15c0012080092f5fa528800851f148001608111df00021c802a0800133061848c0140805873004c60801608049df03291c801e0800e71025668807808008714a1cd8814007de18004c082f4430002d0800c38d8e8001a3db9bc00fa0801051003e7084dc0800469950798803c126700001c080006d34a418806227667400067f2fc800543cce50007004dfd00032100002f81289c80280802353000dd4801e82398000e60800b9900d21480160e3ad8006208059f5029dec80c6119708003c083a4750000408028036db000540803bad002cb880080818c890009888004268170000808038470008e0801609e8fdb00000c82600568ac042406dd640236,
  0x816d33000120805a65cd9c00425a91c800124e02f4002408005c900507c803002f31c001e08002cf00efa08002080477d00ef3c804e71be40001c4f04e8005a04c6bc005a1a36a0003e083cf4700043480461154880096100d1c00020a04bb3000008809c1f37900084081514f0002c88402206ec4024408183d900203481c820af8400061cf98000d2080896300030c801249357800140802e93039a9080428fcc240036080006b0d042080ae0cf24400102541b400921fe400003a080be7500018c802a267dc80078080f65b0010988008087a1490000388006080006d02d1b4802ac0ce9800160800161072c84801208007790180d880aa05df34007606ca080162080083f014cdc8026025558021c08009e3002800852205fb1c004e08073e5002a208016152a9c000e218468002e08a9b0700006c806c,
  0x66c880004127380008c069368006a1051bc001208008e101ca1080146155c8006a080024b080033b00a7ad00920800241080028d05f871006c080615700027880160803e1102ae0481b20807e4700171881aa2911fc00dc2865cc004e05874000500800abd00f6208034080062b60a068801e01b60c004a08ad8b7000098805e080b999001014802a081b2050010688054080296f097830807e0802b130894cc814c080024b08004b10175dd0042082e1bf0008a882ee0803af300c8ec806008024df036554802e0794a0000c466938003e035dd40030080156700304c80160801af3003180805a569ebc003c0822a5300054c80f8109bdc00100f627c00c8080028d00955480d8080c3a7000644810008004a3015a2c801208407c9000060805a59976c003e5f8070003c262708001601ebdc000c0803ebd00d4c48038080e72f0001f482b24fd4e000120806a8d00989c80160800d81002df08018,
  0x80003d08001a512d7010018214c90005a0d2f4c001c265764000e080026904f7f8801808054a900d7d880069b863c0006080052701978080840b6be550000088028081b953001998803808197270003b880040805683019770800213418c0042080065500eb788058080b947003ac8801a065f74009a23133000c03d653000020f9f04002e080394d00e430805a1171ec002c3a9f04000a0803fe900ca50805a08615400741ef3f4005402dbfc000c34cafc003a19e0c0005c0806df7002488811407d6e0003008458ff000200801e081ed0300037480180800065662a148064080115905cc04809e080aa71000d7080e8c909c0007a0ab37c00ba2fdb18015c0e3ce000cc08007e1053de880a008058d5000d688024080154300c480823608045d90005d481da08d91c9000020811a08078790136dc801c0f23f40084031254002a08054eb003e288008,
  0x8052c7002948801c177c3000da080028301dbf4800407dfac001a0803aa900106080ae080b4e50024c4800a087010f00015080440800edb003ae8826e080033700561c80500800e1d4f3834803a1a69b8006622ef9c021808007131b1d3c857c080102b00da6c805a96dc70000c080044f094208800a08242e90000fc80360244380006080154100cc3c801406b1dc0042223a800012080321d00b32c80100e80ec00080801c130f4bc4801c08008830055148018080017b00e334808a0801efd00f030800615fa14000c08005fb18c2ac80180358bc001a85c168003a082bced0002f4807e638598000e080d7bd0001dc80100800eb70027fc801208000ad019338802049cc48009a2b098c0114086e9a500008482d60e8ad0048608000e30180e481801e3aec005c2e8194002e0800065040290800e2d4a2c0040082a155000324804a0800223047240804264cf04001e,
  0x3d6ab800c808184c90000f880de06287c00e8b2bd2c05c60800611017a208108426bf0005e08517fd0000548056080f45500036880940814f15000180803c0804d9b000f1880060801d35000804800608008ef23a51080148ba10800300323a8000a081784b0003e480ba02baa000780800425245790800233656c003c0a4a7400046ff36c00621428f80088307788001e118ecc000c08002bd050c1c80180785040008d2e0fc00120802f7d000820803a080098916ba8c8050736dcc002a32dcc8003a3d77240002663a00004008000e3013080803c3329e801ca080adf90002848214080186700b0dc8168080443f0017dc82dedb7240008e332cdc012208000c56e0aa08058027390000e18e65400340dee6400360800a6319be408098080040f00f190802a24793400120808b0d011918802208aa59d0000848026,
  0x80384b00075083300803c35000e708446ab068c003401d07c0014080017b041bb480400f0c0c001a0cad800018080d99f000290806a080008b3e71ec806e1f7ae0004608031270353dc8014b35424006002402c0058080727700851480380801b6500a2c4800608112f9003200800401e3d8001e06bb14000608009430b44b0800808009050e2820805279aacc002008026c90074bc80301147fc007c080244100105c80ae0800119015078818608024af00bdfc82f4080467b001c8c84b85f654c001c080008b138e048032671c68004010db38004a081e17b00072480102996dc00380804e3d000514803a080026b9644108060080564b000330800610cd0400020289a0002a14695c00188e19b400160809c7f000e10802a0804613013fd4804e0810e1f000780800c034c6800020812175001c7c80180805d3d01afec803608012df01fa388012094bec00ee,
  0x8084f100157880060802359002874803e7c3ee0004019b5a00006080064925b96c80a20800eb700ebb080120800047288264801805bcec002c081ed3100133c80720802861052e8080c402d2880002a61684000a2ad6e0001e0800101080028707ea2d017c08040f7054b3c8028080dc9f0001a481920803ea102a978801e08002952e830c808c041d44008a08dd10004008002f9022ef0807e08022e10008ac800e080daf5000d78806c08004d5006820804601d4e4006208001f700acd0810c080071300625880740805437029e10806a080021d02673c80980801ac9039b6c8282165ae800908f3f08002234200c000829b90400040af6ec00562dfaa000fc0803ebd0102f880460800dd3005574812e083b0000dc081d8130017888012080005308000b5181fa500801483cc008a0805f27000770800c080017b016418803aca80240084052404000808008e987a8a4800a0cd3f80054,
  0x1c19a800280a879800120800a6f00515480e00810f510000d48060266894000c159e2c00a20801d89007838802e0800125010194801208028d900b898803e080017b059984801608001c908002a10094e1007808015d70106b08008049de000120d847c01504c3e44004227c74800dc080e73d006ae08048080327703cb7080c00800a391143308162217be401b003cd5c03001d7354009037ccd400623e0e1800180800f170424b8804c0800f4f0297c0808a080beb70078fc801406c4dc00220801a9302f4c0800cd2d7e8005607d62c00128e9a38002a08002ab00b89c8046080429d0038b8801403ad90006406f5b8007a26e9b40006080102b1ba1688072080795d003f2c800613fc28009c08000e304cfa0802803fa500018080c1030061e081220800e8f01fbf4803606a1f005e80800a1f76406081da0800a392d371c80100800cb90029ac8012,
  0x8006410324f081a608000fb024e14804819a54c0012069eb0005269c96c008a2c0268003c06f180002a080370100081c803ea966f0000440cf3800a20800293016b84805a04eed0017608001d301574c801275b9e0004e0803cc02883a0f4c02440ae00c0014080a187005284800c6bf51c01120805fa1003a088030080bacb008748803e0805363004994813020a9e400f2080007f0c69f88160080094949a658806c0800419ae9930803c031128005a08007cd0f1cd4802a0801fe7045db0805c308c68000a080129707625480680808a5f008d1c804208033a100289080f06275900112ad52e402840825f45000194812a080e71f0002d0800e08fc80900005c80607d6b9400180802113037664800a07041000b002fb700018026ce0001c16381800300805c0f0034f880a2080020b007bcc80800974ffb000014812c050294002a,
  0x85402f000120803208004ff005d2c80480853e270002bc8070080010106c18c806c08005bf091c448026042c68000c08010913510b0800c3a1368001c080095f469ec081880801af304af9081b6024644000a08001a30091508728c35020000a072ef400240801c8d06759c802a080033d0150908030080082304377080243cbd780024161ac0002c01b2a8002208005db00d5b4806e0a2a7bb0000088042080013727969480062661c80022080972500f114800e21c598005a065d7c00220b8da000420802e2d02559c804a2b8e6800a241b72c00940800305024ad48020080cd5b001bc4802808005b309921c807405d14c00724000002abbf72c00a080132701808480440801faf018544812c08004a30b93b482761f38e002803ad2e00066080080f006ef4800e08008ad002548807e0800c9102dbec8028d3bedc00360802507008b80808c028ad8008e08009f79aae5c804e,
  0x8000bf0be9fc800a022ab80072089026500005480667c432800860800cb93f557c8082a288680020080002b1cc348c00c0b00c0008808006d9007a10802a0801855071ebc808a08183070002888014058960006a04da24001e08023a7001650803c0fb7d8018261da14001e1d8fa8008a55af84008e4eaf98000e08005090072bc80120803581000a58803a080007102790c8030080266f0006b4803208001a50843d08054098a38006c04a8d0007c0355c806e4161cd000e60616040034080327b07d3ac807201a268000e0802abb003344803608008ef007090801008000590310508042080079d123ce4800e080060d2cd4f0802a0361b4008208009fd5e6578806cb4216000b4302868000e080158f009e8c805a813a8800060b423c001620a7b000024e605c006c198c8c000a0800c9104e480800e0800c115b96948022,
  0x8002a102f77080c024ac90009408249b3000138803c08001610b1ed08026080058f11f404803c080033714c9a4800a023988007201f2240024080033500e934802a9ef62800320802185035aec80120800a81095a10805208127c9000774805002dddc001e08024f506311080422397bc0046080013d032ca0818c048a3801d4080017f3d93e0821842ed5002f81cff80007a08038c9020e7c801c08000d3080011515780d00c808009a900d67c802e08005bf01b4f880260800f074d9d64801e4bc8e000244d70c8001608039ef024edc803e3c9050000a080253d00d4ac806e0800e1759cf00801017af60002a3d7e44004e088884f0001508038080574700a4808010080c4f10001e0805027704001fe0800d1302c5c482bc5a8a84005a080399b07609882ee080a29b00099c80ae08b8600026080c12b00079c803c5c300c001208001fd00ed588018080b9a700b288808808c05ab0000788026,
  0x8014bd1299288022084a0270002ac800208018070e3360801e14f2c4000a0800b2901b8d0804a093e8c001018347400180800f5b0069cc8002080011509f358805e08a4bd300006c804e080359902b5f08024611478003c08335e100027080c803d340022202f3bc0082d4afd8020608006fb0b46dc8312b910580004080475d001d408012051144005008004090800529003e6d00fa0806d310016f88090358ae80050081d1310002d8801c0806ef90028b080420800b2d08061c8090055554002016ba04002208027ef058ab880020800e710015f480940259bc00aeceb1a0002a08b129f0000248024081b4750000b480300804771000e04807208010f322938080d8080044f00c9f080b030c79000ea0809bdd00022c80240800c5f00f58480060825cf9000398806408000530800061281b810014260458003693cdb4024009d623100001481842dba84005408003f101929c801408029030c20a480d2,
  0x800d81018900802a0963b8f00000c8006080003b080021d077e21000208013f905a0bc803408127390000fc8030027924003c080004708002094bc7a5003c081302b001fd486680828747000e8480120805639000d708040080130706d050805a0803e2902975480aebf2c20000208011c30f47cc805e0801da5047ca0800e58a1a400e808099910016bc8036081dda70002e88024080006b06720081440805c87000a9880360800b4710aae4800e08071e1000ad0803a080033d08003a900e6dd004a526058005e08060790121d4802c0801c8100cfec801207a990008408444130000b8801090307800380257780024080098f004510808aa2d40c02204e8b5c029a080047fb0bcc882a80809c350054e880060b26f40004080015b0143dc802a080056501aa908014467c38004e1f26a4000a8d1638007a0800a6342e9248066081b5c5000b08803008009f7172258801c080012508001d300d6e1002008aeb3b0000a0804e080a8970002148090bcc6d4007e,
  0x8b623900005c82c4adc35c00fc0847cc0076080045d25ec4880a8080476f00d21880900367080038080fef50004e880dc25e480001808001e7066cf0801a0800233007ccc80220800e95108b58803087c55800320800d0186b30c815408003134925648018080e6f3001524802602311000464f1544006c080856f00380482840800a6f06ecd48012080b6e3000da08034061cc8003c080007f04b48080260801e170ad4148070cfd8240072080cd97000e70802a020814001208001bb4e46f88050080079d105c68801008300650000d8801802da080038082960b000568810202a8ec0198080018d00b554813e086f39b00006880780eead803849ee57002dc080222b0096c88018625f28001c685e90002009291670000108010080006104c770804a02d8ec002e0dbd80000c3d1748003eab5abc00223fbb680018084dced000048800c0ac4a00030,
  0x25af8003c085a185000050808e1513740008080569b00049c80047b0c9c008a02f9e800485d6318033e110b04025e05d340000420f8080042081e6fd0014dc80b609cb5a7000008812008019310275d88040080007f01fcf880ec4a0c9000e408007ed0c7d7880fa03dd9400aa3abb20002e369a440026022468001209f0abf000014803a08011050d596080060800161674fac803601e468005a2b4cdc000c062f34011a46a808001e080f04f00405c808c0838c0b0003f480e20800737053010821e08034d302a65c802808000bf066d8c800e468e6801da03733c0048081104d0030ac800a31515001040352280216080d6af001334809a7948f80018080b7050003a88002d8ccc4004c0800199034bfc8032442d4800220800053182a84808078ebe40010080041b01fee4801e080170910735880381a8d480012,
  0x239ff8002408002ab00c440801c0800359184128805c0800bdd00389081480368400048083af210000f080020801e3d0051ec8030dbf7f400220800ae7018228804e08058c100d3bc8020031654003c0806b270018d48012086a70001c6f5ce8002608091f1007ec4801008020330013448026080083f866560806a0802ac5001a4c80b0080f2f900556c80040844440014080e04500064c828e08d16006001a07e0004808004490181f08016a2a89c0044027b1400b2080074f007a888024023d900036080013d04773c80060803481002f8880567c9d2c005a0800b9b34afa8801e32db74000a1821a8003c1918b0002a7b1824002a1ba1b8000e09a054001006c47400260813d0b0009e0802802c5500006046ee4002c080100f1c15b4803408d1b6d0000548042080008b0452408078118b9000a40800d8100401880280803497000a388038,
  0xca3e80004080ae6100aa1080084de7c00072186914004c080048b7c077c809813e194001608039b30004f880ce097c2f700001480f408000ef5d1f5c802c09ab5e300001c8010cd5eac0012080bf89000138803004b168001e0803cd1053fac8002080028d039bd8842c5766b000520815ad9000e7c806c08001390c17dc808a6209400002038c5c017a036208005e3dcac4013e080059fa0c71080c80801d41020a80801c0239280050728a28002e052674004a042c28003c080240b00bfc0801e13d2b4005e080064900e1a8803c380610003801b6a000160805e13007e54803e08004fd0063e880c40800335079b90802a0287940012081c843000a688048241e18002a08002a100d88480080e9e94002a080087101a4b08166a666d4018e047de8048a0816d350003fc802a080032b2c9e20810e0800fd90031a48008080998500d9e48036,
  0x804541000eb080221f3adc001a0805381002198804e08000c508001df12735500601b87a40018080004312609480160cd8c0005a0806ccb00029480126ab8b801260832c7d00027c80560801675001990814a08386590001b480520800593189b88804a08001cd008a94807c2037fc00b608020b100e740816c18868800320b72e4001c08012fd00203480661296000054080035b01a2f881ee164c2c00e40801343027ac4800a08000ad6ee56080364f75440006080032b11b638800e0d2fc4004c08019ed00bf7c80bc080d15d000a1c803402bdf4005a08003139e97608086427c0c0064215634035608002e70de6a0814408000c70391888028080033b004a288060080017f08003f50336d9002408574f3000180803c080026917f268800808011d703f08880ca08019a30299ac800608000c51d78888078db10c80032081bf230000dc801608000590a08d880560800c2f00200c80a0048a2c00180802b55008ae48272,
  0x80006d04ad6080b013aa80005e080051b00564c804208006070204c080020f247c00760800acf002130800215b83c0004ace00c00081454fc00300802089007ae481a80d19c4001e08011392548f8808c080891b013e50801c68aa68000208057ef00d2a480f40b9ae4007808a4cfb00009c830ec62f0001ae0800335b30c7c82283c228c004808033830821c4804a842390000a08002f502beb4805412dfec000805380400ae070ec800880806e950027d8800c080025f3727e08050080227f02cd40802402d56800b40803f37000710801ebeb50c00c408002231805ac80320801607071b78804c31a5b0001408005f302307880540855cc3000100802e082141f0001a48102086d6002d0080014b080019107d10100023361fc000408017bf006dd48078047e44002c4b57f40006080d5c1000920808a0fb1ec020408001af01717c81ea08251c30000908020,
  0x801a5112df748014080463900909480540800a972358c4801208020c5156580800a01fd4c00200800d0100ee5480281058640008186604000c23cd74006c084ee1d00008c8076080177b0bc3108050080333502359080340432d8007801d718005c08009590eec4080122cc504001808000f1080014b03bffd03a8080d4e300033480940800463018a8c80a40ffdf402ee0de31002380800b2d021660800805a1f00004034ba8002a0800d8500ef7c801a080669b0071c0807c3acae800120cacbc000c58329c001e0824b390008d0801a0a68ec00300804fb7000ae480a60800c25006150801e05aa5c000e0801549049b58809a23a27c0026080f0ad0023788034080042507197080620709040016080008b1dab408084080253d002dd8805405d510020c04d15800d835318800e8080179502aeb88212081538b00355c819e080052738265880060801d3f0524cc8016,
  0x800ac1008318804808001cd27110880280803be305c7a8800210000291b3e84803a08093a70109e0804e0805f470003fc803e080023b936308801627d7940012455598000c916b6000082bfbd0002e08001af080020b059e7500020496100046080082914ea4c801e08001a3057918807208050ef0140c480121f1e20009648fd74007a0301c00006080004f080027715bb8500289eab4c002a08002f5015b1080a269c804003c02dc0c0042255d50001e080074f0f7bfc80545ff4540038080048b0b45b4803a0801fd3038e38808408020110016808012080292307d5bc804808045bb023ba4800c43cdf4003c1b90fc0084085d9e300009c81e0080404303552c82fc080202d08fc8480520800049080083303c8e9001eacc68c001e08018eb104be0803c080238f000e8880260248bc00662b66f00064080051b0360d8810217f97c031808037d5000ce4801401a98c000ab188980012,
  0x80051500879080bc48402800a8080952d0013d880460809b59001374805c081b9a7000344822c080187f0119dc832c621a24002808000e5080011b014c95002a08001a30c0ed0800c08020e70132d88056023c44001617d8400032080329f07564c803c080b5870027648042080649f00ed20804c04fc98005008ceb8001008009590407b8807a0805e85000284803432ab640008d5c74c00483a3e5c002e080010105db10801808001df05e680811c080033b4facc8800a08002a10b2bfc80200a11b95000014804e080cc610008a8803468b7d0001e096fb401860b308800a80810a1100463883381b705804b610bbe40028080181d0021b4800c0206340018125ff4006c0800a3d007b3c8012080047f00ac08806208115450001b4801808001a300a22c80100214d400382d4e64000601dfd800040800ed50797d0803826d860005808001d3056490800c08009ef020e688050,
  0x63b73401900243cc00c053c10c0014d30fdc0036c2779000180b83c0004e040aec004e1433f8000412e100002a0800c9d003a44802c082be650001e4802a080006d0b860080c02556800196088f8c00060800257079e488014ca9120004c0809c11005b68802a08023bf00b4548062d30630001c0800bcb002538805604783c0328080353b000dec80980805e310005cc801819f37c00a008052450086648024080c98900405c805608006bb0519c8805808001750110e8823008012df00473881000807e5500427880f6080031d01f7ac80124097b8001408009a908a5e080220a6c8c000808007e101129c80782bf6c400960800067a1635080300801ee3003670805e40f83c00c608006551106e8801e02ebe400126db1c800200804b590195c8801208000c1080045d034f3d00524bdb60002c0806c830004a8805e0801835003eac81b808007b500bb5480a6,
  0x24204c022a080083f041a70809c146288037608014cb012444800e0ed1d00004080110b0a6ed8802a3d2ffc000813b4940060047764002e080157d006f1880780e71f8005417c8b0008c08000a701cf8880127395f400060804e2b0037d88018080e2fd000ec8802e557dfc007e2a744000061ddf6c0080081caa50000d4807e0817cdd0001d880763928ec002004ea24005e0801afb01a19080240801115001968806e0fb654012a08073c100ac68801a08608c01922f0800000c0315f8002e0852e9100018c800e08052ab00e5908010371490001e080078d2a7014805c083047f00008c80526b8998000c099720007e080006b031c2c810e01add800660860d4b000114805c0800065080017f0c0f65001e080026b080044f0136d9005435096000281bd1d0006601cfd400a40a7fec0022081004900178885e208043bd000bc48008,
  0x804c0700b43c800c0800de550861480020801813064fd880060281cc001208001df2b73a8801e02995c000a0803ebf0006d880364ea4f4002408004810888cc8002024220004e04d63c0096a84678005a12b05c00341908840048080643900039c80aa0804f090233c880821de224031408051c100af3c8094462b0400503bc1f4004608005290accc880140813435002e308178080031d01524081b8080017b02491082021764b400500805e57000f4c804008147a1000174801e06baf0009806ba40002208035ef07e12c801a08871e700003880429071e400400800ce504ebdc8072080022d020be08086080006707675c8010080455500e4e480240800c5b53f40c8008038d1c007808010bb193f94802808ee1ad00006c8024093abc1000024805a8cd4e0003e7b9b5c00a2080052f01dd20806a0806d3900bd8481bc06630c005608009430349a8806a04272c0168,
  0x801a6b003708801a73efec00340206f4008c0a6c0400b49c9a9402620835d8f000198800c083edb3000090801203822c0084099cc6700000c802c0809ac3000524802e08022090017d080560653240070082b50100087c8020082060b0007848024158ac400460804b49004650800e08492b500007c800a0800011080006b910801003c080017b019f3880ec171dd00124585af80050080728f00044880dc080008308000c705409102a851494000e207224c007e7b5d00000e080282100102480a6080022d00c6d880560a8d7c00122c86b8000c8a90d0001c08384350004c880387d2c280042081981f00071c800408012290037d480420802905003e58802c08022390a9760806408011f5228f18800e73af2c0070080006502f5bc804e0e3f4001a4080539500bc8881b008000fb00f258837a0813a3f00076c807c0850b43000114800e5a44300010222c30002c08008a50133e88052,
  0x13242c00cc0800133080022d02175d006e08001d3012f50809a080762d006fb480960801ec7056190806c0800edb03c078800c038c40000276b244005802e794005a09bd507000018808408043f9026010815e0ae53c00ee090febb000018800201cdbc00be080025f02d1388018758c8800060800cb561217480269abdf000ba08009ef001f948190a34d84003c0800989006b4c802c4c762c001608011a10262208024051c48001408000e9179b70800a08007790085d4814c028d74004e5af028005803700804200800ceb0325988006080097700b07c800e080364d066bf0804c08000ef57154880140800fb35f1e50801604e21c00080d5c140046079ab8005c08001e711c930802a02785c00120821b450000e880b252f1ac00c0080285b00606c81f4080004708001a505131d017401b3c400d6043608011c0b1a000012028e4c006c0803571064fcc802e,
  0x8195df0000a880663e679c0092039e18000a02b1c400261f6108002408003a1508a60801c3ef4a80020080009501db5880040800d792097608024749fb8001a6e16940012080006d08000970254c100040fd66800560800df309594480cc02f02c035ac72040048a08008ef0074ac80560812157000680803c08004ff007598804c03c6f0000e024d84001006cd8c0026080026514f3f8801c08008710e05b080023f991400100801b9d198fe4807a03e69800b202dc3c00500800f0d0027ac804c034e9c0014080e7e90003048076080025702434880300800eb70015188018082697d000468800e08047e100e714801008021b30a1214809601f5f000120eb5e4005003196c015603bc80018c0800b5d0199d880900800977a260888072080046307a3d480524ead40001808049690030f0804a0810321004d0c80060398b000100c9db00126,
  0x80d603005eb0804808009775b08008014080062b035a888048085348005a0831b95000824802e03b26800e447dd5000c8095c0af0000208022080002b73b8dc80121f7778002c080074f035860801e1023ac00a00805fd50032f480cc0800ae5022e6c802c87ea34002412f62c00720aecda100000880e4076340002894d8b000304e1f50002c082477b0008c880300a8598000a07c95c0014a80c14005a81c7480324080059909d4608300081eb0b0002e08024080151700140880340802eb7002850803038fd9000600debd0001201d0f400b4873a4400120832bfd0001e08008081545d000790801808007450caea080b23cc33c000c08002930aef3c802a08016d32f53b0803c45577800600800b6500fac8800ebf8aa4002e25dbe00036096dc11000024801e08000a708004cd03ae490096753dbc00180bdef4005411499c001e,
  0x8021410bfaf481440b689401da080c6550011e0857a0801f9d013704800c08011f502f754800801b47c00043266340018081147100020480060813000024b3b0c8004a0806901000c5c80060327f8001608008bf0099e480aa081d1590000b880e808009e3026148800801bec8002a091c8400760eadc800323df81c00100802c0902265c80540800cfb00302481320a4148003204398400a00800a99001ecc8122080025f00b600861c88def80032023ee400101304f40054080238f076134805c080013d748274800a7431900008080457703dc40804208096e50007c48052d44d38003c08002d704ae208012021bdc0018647604008a025878001408002ab030f7080340476b800020804dd7000cc4803008001a300ef3c813c02ed7c00984f388c01e0083d3610000dc83280800e8700a0d4828e0800815015a50801e100003d088b9cc012,
  0x8007db040efc80080801223004154806a080060712a620830c36e5c8001808029210009a8801abf6894001897e5840052082a9790000f0807a81bb9c0066348e30006c080157d02cf0880fc02450000760800ad9003bdc80260313a80040af3e18001211366400020812b110008608058c2c79000920800c4183a17c812c0800a9703632c818a0803fdd031020818c080024b0128288110080016f63134882160801a230622c4801c0800445017e74802462508c005a0800aa9002c588014100ca0003408001a50740b8800c01a3a0000c397698001e027fcc009c08072b3010be4808c0806a3d02220480be08003a12a0a80801e08001f7084684800e99210800120bfd14003c071dac003a08446770005288002080135d049934802a080f37300134080280801393167f7080ba0805f35006f54808c0dfcb4002808080c900a5b4802a05cdc000a808000df27c27080aa,
  0x750ba4021c03f3d401fc081a7ad001fbc8014082bc9700034480160815787001ad0801e080279b0083dc8036224c88010403ce00009a0e8df400440f74cc001c2eed8c00660747c000c25a622400b40807a930010b4826a08051a70009808094080037303130880900801807006a38802c427a600028984510000208034c9017b2480220800a3900e5988042080002b1d2a7c80f20815db10003a080284b21f000121e9ccc002a081573d00094880660cad0400960b652000b0080427d0008c080040800061034278801a020224018a0e991001b80801b3104df0080180944f0009008070ff010d9080580fff00006e116c1401660803ee7003e2883080801183000dd8802e080010f08001f30b304d006203abb800a6221b140006080148d051810806208080ff0007b48046080019903fd808038080101f003ad080041abc980066080006d03e724803c,
  0x8016a90cdbe0807208093a700253c801c0868315000024801e08011810a3a58805c01d570009608463f30003f4805a0467b00018080170900538083220a09ec006e08000491c1420802205a84c000e0801eef14a1008004081bc9b00031880420845f0d000084805406966c012c08008a5002d6c80084737f4001608077b30004988114080006b0800151023431002008033a3000af081c00b535002be082596100012c80722f69100008c5c5a0001e047a9400060800463003ba8805a0803c6500298c80360f8e7800060305540054081be150000a480ee04e6d80036090b0ef000054803608003cb00f9f0803c469848000214f47400300817e450004ac80640bbdc403062c81a000980800de72a3170801808034a5004700802a080016f0b98ac80300b54540078080356f00aed480100220bc001a044e58004e080010d0555448024080183701195c801008262d30001a48068,
  0x113390012c7fb9e8024c51c880002408040db0054c880dc0803611000480801e086dcc000c054894009023f22c00740800985090a24802a44ebd00016140c7c00180810e4000cc088d4005a151e1800020c13e4002e0817a35000318809cc0a23000300802abb007890801e72f594000634954800200800e1d0022d880280272b8000c542c400006080011b00e88c8018085ad03000054809c08010b115a6a4806608001c111aa80804a2e66f4001c0b300400802f1a84003a0802f05000fc0804aaee884013cb9dd8c014408006a10034d4815c0eb9740012081d6ed00063080980f4ba00012c6bbfc00f609c6b003e88265c00036093f0c00180548f40078080025f030f9c80e4080006d0800097671de5002a14d588003875e0980048ca28a8002808045490201488014,
  0x34c98002005de08003a080c00500096c803c7bf8c400660801b91006270807a080051509a4a480ac049d94001e353fe80036080563f02c3c4828208005290075a880cc080091d767d60805a086b7ef00006c818008007b5313bb483ce02e7900006145f2400229c750000489b6790001a0cbb4c0030089b64000c0802b4f0334dc8022080011b080020900d081003202e814001e08006d9007de080900ca8400036020b6c0048525eec006a0800347006f908036085809100009c80060811389000438808c0825bcb0000a08030156a00000608280150008cc801c0803d0d026a3c805607759000162b2bf4001408002c50123f4808ac35ea8000c08038a70066d0803408006df836a78807408005c902eb40813008000e501f6e0809e08003c74fb6a4807206bfc0009a08001a30087e4801e037ad0001e080125f006c6c802408002bd03b1fc806e08006790310d083c0,
  0x81f62700046c805232aeb8006008007cd00a5788032a11d3c01da080281307349080b290047400f208f6a804680af0e03000008801c4e3720000208006f133482c80109c9d140024080050300f594804a143260007e0803d210150c4803665a6c8004ca94e20000808000f108003a902c3b1001e01bc64001c08184c90001a4800c1dd53400123bf6a0000c72aea8007408005170071e080640803dbb000588802a08006b913a574806c080232900126c819408090e900ef6c81b62262f801680806c8f0007a8851c3cead0002e08008bd00f63c802c0588d40016cc8fd0005008793e10000508016080cd930001ec803c01c86c0006080003d06f960801a470b0c001008039af024d74805007939c000a0801b41000d98800e080ca39000394803c0a3ab400280809ef500135c801e0800551019338805008985b1000098803c08004e113922080105a2d00006c,
  0x8032f907577c8010371094024008009850b40cc81d6081dd800101118b8000c08007db010050805a1237ec004e080006d08001910d8cc10014080089f0f39f88048087088000c08002dd004db0807c0800fa321c228810a0961c400a0080a55b00a89c80500800c6105fccc804e710fa8004216861c0018082767f00005c800a0896851000060801e080022d00ae3c802603a228003abd7df4001408e0f400220800b1500613880c60846a8900003c801450e09c00b808034a500075c80ae0800a21003df880cc08f901700006082a80801a4d0a9c7080102d59d0049408002230606088076032994001e021c600024080038f01f4b880300f4968000608009fd0db954800c0937c2d00003c80541a0274003c08016eb000f6c806e0801c33001a4880040800463008010804a08065c5000c7c807608034d301c2f0802a08000e316b294804401f39c0018080e40100022c805410e11c0018,
  0xcbc190004408007db003808801608004fd01e21c80020320f800b40800b510c7a90803a135984006e08003b303098080a008002771728c08054085239900010880420801433087834803c01dfc4006636da10010a0800fb30351348060033b0c005a080b7c1001678804012ead8062c153b90009a0805045014754802004122400d64005900032d6756c001608000ad138e4080020829b310000c4803a86ca1800c207c294009a0d605000363f00e400f00814d55000ad48044080b0bf006b448016080124100b5b080ec04b9b80022081aad3000fe48062083b98d00005080046421c80080208ce80016080813b0083348054085394b000174804204a9d0014008271a30006708040080377f0369f080f208001eb8b90ac812a080277302830881140800b6f0030f082a8080b0b10078e0806a34f31400023fcea80016421c5c0026081d111000110801e,
  0x800b9b00281480020800ae7301ee08030077b00004601c76400860807a0f004d7880a00800295009168805a06b6dc003c0bd3fc003031eabc0008ca6304003c1ac69c00dc08080db0068c48032080101f0014c8800a080532301181480660801da7007818800630c5c4003c34e3fc00ea08013450090c080600800685169200800c2c5f38019e0c2acc018c31124402120800f53007b70808e15819c002609210800a8110488000a6c0a44001808008ad0350c480f009defab00000c829a08af8c1000060805608029c3002bdc807c68c334001a55a9c8004e0cd114003008031c700170c80044d2194001e081205f0038e8800e043a5c00c0080821f000794848a16dd78005c08a261d000020807602a804002026b12400282bbdec003c7e2b5c001a0800df34910d8800c0800455b130e0804c08067e5000e58800c,
  0x800c2f01bff080747698c80004031e60001a080618b00044c80300800a8b006fc4800a02f44800180800a6f1e94f880620800ce3004e5c81920801675007a2082a00876b2500016080400806c8301ce6080a20804dcf025d64804455043c006a080152903d20080240826f8f000348800c0801c19009660800c0800fd3001098804a05460400822c66d0030c08010c1003fa8814429f7f0002a3f3dbc000e0286600004603828005a0800e350a8b0480240803dc905b41c800c08011a1006c84800e51d318004c08014a1020fd0800808338ff000100800a08012710113f4802c0800d3f099364803c0e857c00a00811ca70016d4803c08001390ab27c80b41a91b400202138bc005408018d101f894801e6c0838007808000c708004270228c90100b82ca8005620be4400a2257a98010e08042cb00da9c8492119fc800a86b83e8000c0803571000e90801203d1440064,
  0x80006d08000a7053b15007408077cf00cd6c8036080274d069560802a08005fb05396c8130080015d080037701fe5500c60800053080026503f7e1009e0800065080006d0516bd03c0081bdf700035c807819c1d4005828653c0018080356f0010748014463b940006100001d5d136080100802e97067680804a080e4e90001b480220858c9d0002e8800c080003507e3f0801201e1140062149c6800280d47d803c202701400160800071af5948803067546800124565dc000808e71400668b88c800040815e470009c080240802897001f6880080475e800460ab18f100000c80320806155000b98806450f8b000fc0800191426dc88186418df402e208001390e73a8812e080206301b9a48036214520006403bc8800241b52b000080576800018415810000a0a3314003e0b1340001806f0b000900508300268083a8eb0006608002080008907d83481b608028d902d8308010,
  0x80bf930032f0802a08059f50004ac807e080067f0e0440807c08019c7004e78804e0364d4003022803c00540812475000bdc817008000ef08004bd01214d00b2083767900036080963f050401080800a7b0e1894800833188c00287e714c000e080c719000f08801c6349b000020807277000664808a130c880042092078d000034803c041da4005a0800d2b004118801608015b5000d5c829408000b50439a482be08001cd01c428801204c914036608000c10800209039be90030080891b001c08803c82f590001e2018c4002c100009d3abecc802a01a87800ae087a0a700011c80242258cc00180293d400180697b400060824fcb000338804846719800540804f750003a0804008000bf0800509018c61000e031b44003a08230290000f080020820cc300034c802a080078d4b7f8880a008065a1000fd88038227018001e080047f0122148040080025f12d9d480240801a2d005d8480680806439008ca48040,
  0x8006a100de6c8050080006d08751480662f34b8006408008db006240800c080033501ff988096b15afc00180817ab900009c802a080047f2688d880840b5d70018619854c00484a460c00620816763001390801e23ad04001003fa440024cf2b2c00504e7aec026208007c9006ca880680819841000128805a3f8d2c000a24e5b000920801d630049b480b40825e73000484816208000a30463a080d60805c1d0002dc81640804e5f001574807008030fd001374816858eb34002c12b14400ba34003000780472c000e80803bd1067fb0800603d9a4004864d73c00620b5cf0005e12363c008008167690001cc803a041760007401a7680046ab477c006c0e8b3c012c619d7c03a40800d790013cc807cc40c8c000208004ff01ed4880188296580022080031d00d314803c28e6e40020080156704dddc801e,
  0x801f75002288800c8f366000a639f62400020802e0702a17080180db0200028080025f00dcb080420800b3f00459c8012080015d0b0c8880020b947400ae08086f5000338807849c3b805ce08116a10004ec8002022798001c080004307800080180800b8900d530801a081e7eb000d84803a080621700e47880b60a4d1c00de080003508000c1642401011e08002d70097bc802a0816cf30004b0808a1d4414001830635400060800c61059760803c080052f00f978802a08006170545c4804a087440002e08005950d97c4803c080007f026bec80320803f5903e288802a0800c836bec64803c0544540034082434f00020480c808001fd080028701012d01da080375d0372708150080010f080017f0a6551005808009fd006b40800608017f5002d248002080076d055870808404ddb8006a0806e7700c8c4811a080030101b1208072080138b000f8483500398ec0016023df0001a0800185050b7c801808001c107550c80360801acf00ec208016,
  0x80012502ab58804a8775ac001e569198001e080bab5000194800a080021d92ef988092024d64034221f440025e0801849005c9c805ad23eb0000604ce64008e3554e8001eb46f9c00080801e95086c54801809c41c002e01f950000208001379348ac803a08015250174a880140603b0003414443800060b2a6400360774f00050080060d031e50802863cba00050080005908001670bd1c10034080009d06b7a88030a5b148004e086484003208001cf014398805a0803b2101831c80b808025cd06b5ec85ae08047510018f883100371e80012080371b05a8ac80360800a9f6f406880120800853004adc803849382c002a0801c4f061c60801c0ba828003208006b90ec794800408008f503c504802608000c5080049304d35100c0b2bc50007608038e30312cc803c080a7d70013ec801808003d7011e44804e08007511a724080081ca6b0001c0801091008bc88020,
  0xa639cb00000880060bfbe400d0080045503984c802a41ae8800127fa1cc00a40800a9705485c80120801a1703ba38800408272570000c0801e0573fc01e80b0d0401743ac6e4001c08044db006ccc800603c2e8001e08289f90007d4802008bbe2900006480fa05f5c80336081173b00020481e2266338002e0840ceb0003848032080029508003f50088b900283dc81800140800373007c10802290945c003202ffc800240805147021d40810208008530025fc801e08045f5004900806a09f5340006183120002a05d9240024080d44b00039c802a0800653118f50803c08015910066a88386080a75900598480a20ef198005a0648c4030a08007c302c520800603a1dc008402d21c00c6bd2d00002c080098f0782d88066752b4c00b8080663b008bd480ba08148d5000a0880121ed4ac00120800e1d09c81080021000047aaf0bc8006107120004c,
  0x8011810440f0800c0800fa10a0fd8814808066890015d8860018046801ec080610f000a50800208000a3038fbc800c08122f900128c80042bff44001a18000117a6e1880063ebf0c0004098d84003c080195100186c802c5dacc40004583164002a080465d00a9c880140803299013690805e08121eb000144802c7135340012080ce7d001018800c021d60004208076210003c48048080078d002d6480580824e8100009c801a0c4f480046cf3bc400b4080064d06573c803601efd80066080ae130089948026024c10001e08f0ee300001c8204080f67f000bd480ae08086870002b0827c08001b10514b8801e08067e5017e84818c42f89c028203f380009608024d7000e5c80580211ec003c08016090581c4800cce1cfc001e01bfd8000608013ff002d8480060801051002ac0801e04afdc00560808405000de880b2030c24001808000e501fdac802a29bdd0008c,
  0x80e3570008708002080f8d70002548012080003b2449d880128739f40088080010f0a707c801e1800017294588804a08006c5020e948024c7486c019e4ff90000c00802d9d00578080302c8ea0004203bb3400460806a930010b080080807a11000200820a08001d38664ac803a08000e3080057701d3290026127a3c000c1049e400780d9dd400a808027370109b480b208042d3005010800c100000b793e48c04a08021b50b7374802808000c701ec8480420800e27681690801808016a900d8c080248fcc5801021fc08c00d2197d3002e48238f802ca124b2c00a21f49300010080251900be5080660804b4000602c208002c01b2200082080038b00edcc801208001990cded88050c021c8002835761800265279ec006a7db6380060080c2800d201f02c00b6c18538001045f6a8001e7a213400380825d110005d4804e,
  0x1b5f700026080b249002224803008003c701018c80461045f800180c6ac8003e36cecc001c1b3ccc00300264e40012080004772171080b40d7688005a09b7fcd00000c803e3c3548001c022320006808032e9018670802e0800a2101b3e480660512e800320800e350e4674801803c3ec008808227d50000b480146d7a7c0028b0142c003c4bea24000e0806b390039988024080006b26633080820239c40002080151701b2f8801e488d4400460c6d2000241516f8002c082a71b00034080160800f3100158480540802653001cbc800608000a70a93e0815cc11028014c0800dab00331081fc11e54800d808bb66d000048801a0c99dad0000048018083d8850004b4816c117804010e01d9100246081eeff00009c801ac25970002a04a4c4001c080112d0013ec802c08340400e2080033d61a7d8801e0808e63002b5c801e,
  0x2741000ac08008bd4684f88026090bac900004c80340f981c01520227200016466f2c00200805b3d0031348028bba13c00424609200038237650008208003130054fc807e08025130096f08050080037708003a9005f51023e0800b2d037284805a0802383000660804208059ff00047480201fde3c003c0805e8b00038c8024080035f00426480640801c8105153481e008008a51d9c4c827c08002dd23c0dc81b608254930005708002068e0400720800b9b0b1578804002b068006c0800df3029e508050080141b006c70801221bfb4001e08000df080065b01e4310048080079f02a62080520801f9100c6b4801a0800b5d0024c8804008c778007aa65a9400040220a400488b2aa400141090dc001e080003b080023b2f951900283c0078005c093f7e9000010804c3f75a800200768b8001207c6c4003608000c1090c3880780815b690009b88660025e080042080041b0b4bcc8052,
  0x4dbd4009008001d31b203480120806d39003d08800c0800b8d2d282080060800d7905157c808608024bb0262d8807e0517fc003c3111a4007c025c14008c08a9f0300001c800a6be350001e0512c400560f06b8005404ece0002806345000060810d9b00198c800c19ef6c00080800907028dfc8004100001dda793c8044080b82d0096ec80462cf7c0004805d6f00068a440a0013008000654950008140080786d00a480826a0807e4100033480d008000c72cd4d4804890801c0026315050008e0800d2d007b0c8116080058f014198829e0803d7501379480840802597006e64802c075a4c00068850400016080014b08005ad010e25001408167cf00121480065b50a000fa080a59700357c80020809fdf000fc880040807577000420807e08110c90003fc80a8031f2c00549182f400120800133190938803c02d870000c14eae80134d965700120,
  0x15e19c002a08001b72f2c988018188ce8000c0800fb303c78080200861400016081c931001b248042080001d349b308032397f24001808028bd0537c4804c0804ed10057e481980f4fbc0078787284002c08013d90b70f48066280760006a5786f4000e0800971011290806a7a74d400900809cc100531c80420800b030026e88018080b52d002718802602467c00241400bc000a080297500a620804a15f6040042397ac800600d4db803e202aa2c0122081e84b000200802216dafc002a05d9d80012080955f000eac8032080059f24db20806c9eb768003008005fb36af4880be18bdb400f2087e9c5000118817e5f8884015e131890003008078fb0007d0805a04e0ac000a0801145006e288048087d4d70000a8800c08013ff045cc080620423ac00e23681d8021e08001f7a5e9d480120801475000ea881443bbfd0012a,
  0x8000e587a5b080649ba858000c0800ffd0264f0808c08006c57849a8801c1000025080008311b80100bc080043f222158808a0814be100096480400800b650a209c8098b45fa4012a0b9a30002a100004318c06c8042340a58008426e29000500befd002880803841005aa084624b766c005208001511026488012b3574c002058651400402ac474000205b13000180339e00010357b400050080205f001ea08018068d50001c709d28006c08003df00672080300809589001b00807e045f84001e5e96f8003c0831900126093f45300000c807a02b570006415bd78001e2388cc003e08044bf00da90808487810800040802800024bf55d800e009a508024001e26800ea60a85c01cc1d79540018080694900dac484882dced400489b3b84004e08000df03cc20805a080116302d0a48028,
  0x80096b006e94810208013df2437b08396080014b01b60c806c48609c004a082344300122880420cda240042272e7000060801645005c4480121a0e600004080219504132880128c69dc002009a4b4006630a798001e1cc1d4004208a2cc500002880340801619011c4080a82b40d0009808029110028c08214080037714e638809e080128f0057d4803c080242903b9b4802a081ee530010f0807e48d8d400cc080ed8b002f748076084d72b000210812c738918003e08545bd00025c80280800fa101e4a48012aa857800420802f7d01c86c80060800a3d002ce88182080ebab0002bc824c08038e300091480b40801e89000b24816c138b4c00a87fbf840086259700000408071c900a7e880f03e4ca8000e08b97cd000074800c1e754c003a0801f0d00129081b0080001f5e2690809601a904003209f08000060309bc00840801807011dd480060943cc50000208018,
  0x1d8c70006c08016390012988052040584007e08020b100fcd880248b9950001837cc80010801bcf0000c0816a750001988038080006d02a4b88102080da510020848018080297503ebf4804608000d30159d8801e12b15400b40800e5d45d53c80c6346368004a0334c400400505ec001818318c00782b5744001a01ba10005203b2a4004a2a05d8006c0800ed502db80807008057ef0152a08212bbef5c00be08010e700f30080ea0800ce301db2c834a0800b51008408806c33f94000063927ec006a1a4d2000aa089563f000104801e0802b6d0c2330801c113c280018081bc130001f8807407ac0000400827ba7000d80801e1b4d64000c0802cb3003fcc801401a67400060801387162cb8801e08072950006a4801e0638800004080043f00448880260800a3d002bdc8070080029320a7a4808008013f303bbcc84181c6f740054,
  0x801a6b046e108280b17830017c082cedf0001b880de08031f70004b4805822ceb4004408022f7035dbc82f208033f10005408092d2aebc00a20fea38003a04f764000c08019ab06327c80120803c8900b628802c08101a500089080528968d4001808001b7080024b0188c50038081f7cb000914808808003e50088a4803e080031315e300802e09dbb4002a2e8c900018064620005607f33c001e086bde500002881120827cd30002f480e05af4f400546e2a3c003408001af025cd48026b017a8051608009ad001f6c80f608016092ed7e0808a0802b7b0006bc8022080605f0022f8802a08147400240902f4000c080130d0664148032,
]

theorem S0 : RSFrame.seg 52999959000000 52999959997964 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104541140410015054111400011410004441545511441010510404414011100501104410414154400400010451100050440511411114510504115041154110440415414014511505515445014550455010454514545504415555054510551400554454555504515055550555544514514514511555515554550411055510515554555540415555514555554414415154541545514515410555554415555154551544515555554515415415554154514555505454554551505515454114550555555555455551515514555554455545455555555554555415555515555545510554514554555515555551554555555555555555555555555555551515555555155555555455555555555554555554555555555555555555555555555555554554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999958991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52999959000000 52999960000000 52999959997964 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104541140410015054111400011410004441545511441010510404414011100501104410414154400400010451100050440511411114510504115041154110440415414014511505515445014550455010454514545504415555054510551400554454555504515055550555544514514514511555515554550411055510515554555540415555514555554414415154541545514515410555554415555154551544515555554515415415554154514555505454554551505515454114550555555555455551515514555554455545455555555554555415555515555545510554514554555515555551554555555555555555555555555555551515555555155555555455555555555554555554555555555555555555555555555555554554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999959 * 1000000 ≤ n → n < 52999960 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999959000000 52999958991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999959 <= b) (hhi : b < 52999960) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999959 52999960 RSData.cov b hb hlo hhi
