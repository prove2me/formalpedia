-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999952
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:58.292533+00:00
-- url     : https://prove2.me/submissions/288ae1cd-8b25-4c88-9e31-cd52f84935c5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999952. Every even n in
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
  0x80229d02082c80260a501000060da9cc000c2a1994001c08001d35dcfe4803261e41000be08000530e3e4480060800c4100ad28805653ab24005a08059bd0002a8802808233ab000078800e0801993003a1c80a00396b40162d25f580114080145902f5b0805609329c000a080010728bbd080800802cb30301f080e8080050b18024084bc05e908006c0800061067c5080260801d7d1035f480224b3ea0006627fedc00680800d13430d74801004cb84000e032ae800426c293c0078283bac00069ec438007008040f9050148802005ae08001e04dd2c001e080dd7d006250801e080159b050fcc80420834483000050804008012cd00ac5080420803b9f0020948014080010f5b6ae4803c08ca68d000014804e080170f002e70800a626634006e92df80001808049690004d08012048cec001e08001b70b14908030084bed50000d0802e080e1e500045c961e,
  0x24774005c80ee3400220803d9d001c6880200803f67035188803a2d563400720801c73001500803808ba37100007081bc08003b33336e881363a08b400305e0614018608193ff0003c0805c08016e50fc09880ca08001c9b1ae6c82f6c301e8018408000b508002231cb601001e08034c904d184804869cd44001a052900000a08124130004bc800c080008b4661948002080095f0c90b08030080006d080036d060951005422f1a80022093bfc500000c804208001eb7bb700805008232bd0001a0807e07a044027a080065322e4b08018461c4000ce1a4f1c003608001bb080051b00f1d9004008054fd02002880060800581154e0c8006080100f001b60804e54a1f4001e080081513fbd881a4080059901878080740ff47801ae0a9643d00000c8068080035b022fb4801608141af0000c08068139310002408002dd013fe881080809c2f000748803c08054190009a0813008069430096c08200080004f08000e324adc1016c9d16b80006,
  0xb891800223542f4001208009c7019050802608019b1002d7480160800fb3354fa8801e2d7e54003608c52bd0000308024020d78002a08003018140148002023e700006b14054001830ea6400100801bf701f19480a22d6d50007e0abee1b00000c8002192a30000408009551093c88006081d2850016bc801208000a70190f880600ffee8001a080116300157c801c0a36b1300000c803c08008233c1ac4804808001d30c015c80780803f7d030714807208007610076b0819e080f55100072c8174080c96b001f2c812608000590ad400857808004250044b0804208b9c81000014804608012971ba800804802187000320805539002a148042087d3e70000f8800a0292ec00360486d800201307c8004201c82c001c01dbec0014060cbc000a0ab3f000140809e470051f8801e2eeeb4000608003d701a9608036087810d000044802e2860980026080010d2649ec80dc,
  0x8000972e0d34800644b29000440800fad037ad880360ba44c0178042cb4002a08006c501588880200800c250129c8805a04f1bc0006066f98002a0803901001ff48070322cbc00201abd2401900801bd70036cc80e4080006b080027708edc500620801aab00098882080801e95000ac8830203ca6401620803f3d001ee082da080086903828c80240800071047b448020080625100f0c4801e080169322af98805a08008e100c91c801c6b5ecc00020826de90007788024082c3270000708034080161b0d2618804e04b2c400020a7a08000ac41274000e080069d007c18809a08004550800815004285002a08001b1163050801808002cf00bdc0801208012d105421c80480800139030924802602e0c00064217008007e01ca7c001e080673100024080fe4e17fc000a0807dfb0013508224555668060c080008b03b4d0800408007b50131e8804e080366d07272c801e0820a3b0004b080200800e21006c50809c,
  0x8033ad00e948805a0800a490a687480400215c40024080933d000ce4805a0802da10008e8803208005a70027c4831e0247b800100800e5d00676880360817c630003e480180803f37011c7c805a14fdd8010a0801ca3000bd482b2080722500670080061b280c000a0806bbf000a2080ae080ab9d003b04800208006792c4e80801c443aa8009008001751adb58809c08033a3000ab080cc94df280042080021d019404800c079194002008061570003bc80d0080089b00ee5c800208028bd00b7088006080fb2f000d9c80240808329001e7480220805fb3007a408020260200003a0e394c000c08000d3a3e6fc8096080742d00025880081e3d780018072aa8002a08005cb27353c801c0fd0bc032a4b3738012e7428440102080024b23907880520805d3100032480d82b4bd400a408008bf0144dc803610a240001607614c018e17b838000408000f10800209010a71002008021c70a36d0800a,
  0x44d94004608064a30098b8803c08008530151e0800e0801fbb00ae7c847a08078dd002e7081ae080204d167c4c819414066c008e08001910575d080300803ebd0102f080fc080064dcc4458800807b248000a5708f400685c1d0c003c0804a0f005f5c80280800445005cac8042080101f28e13880600800bb9014c288012085404000c0830767000054800ebd36400028394e30001aa924e40042080ae71009268809008002cf07d948802e2712e400200bfb0d7000004806c080004f2160ec80ac08011d100204c803012a5fc00f25298980178446e08013a6726c400c408005b33182ac800611ae1000cc3b1468005a08026ad033b7c81b8061f7c02ca080830b00afc0800c0801271167258801c080062326be9080440dce8800220809d61002fc4800e0812eb1000cc8804208010c100a5ec80120811e5d002de080100800851001d40800c0800df358cb18812e0803c5300050c808a,
  0x800b8d007b108178080001308000a34ce781023c8f5eb8000c260290002e080bd0d0053ac8002aeebf000280800d790024c0801e05813400323a83e0002a0843d9f0004cc804029274c001808000c70141e4803e080011500ede0801c0802c6903e6b88020085055d0000888010080060d183198801e08021c70507e480900a5b4c300000c80320800ffd1ecd88806008002dd149e4880348e692000e63db35c001e080254300a3d8811a0802bcd004d84805e43a598005608009770e8c1c8012080127903282880521528bc00c60832953000048834408000a7091f60803c080fbb1002678822008000f108001850a279941ca082d1490000dc801e6edfe80036072644001e08053db0005b0804c03b53800360d37dc0072089658d0000188014049820005a080067900380c800c94503400049132e40006172500002008122b30020c080584a88f00030080660700171080f608358af0001ec8050,
  0x800cb9001214801608010030019b080c2ca07cc018a15b4a8016a45adcc0042084ac2100046080a80800fd9105a7080360800a5701b58c8006029678004010000a30c0888809c08001f70374a080381c111000280801e2f0029a080060802c5900099c800e08f0f800360800833005e3c806a08000a702362880240800d0305541080500800281661ed0806408005171f975881408ab4980066120bd4005a08169e10015c880a001bbb8000cc9cff0014408145c9000c1882e408dce001ce02029c014e03193800605e918800080756c800360800e71001bd480a2080059f88b8f8801037dc2800020db124000a080b27b000330803008113bd0011d080080299c0002e08037c900059480ce080366b00098880be67616401040802b9701066c81ea0800f310d2c30802c0213c8000a080259f04afac80120d0320003c083451900010880c60345e40176,
  0x780e4000208006bb092ea880a808025b1009cc8825608170ff00099c819e080017b00c0c0800e3435740046080091d010ff8805c080983b000320804e0802ccf06c9d48006099c0800280800fd1093a388072a5686400500805b490029e4807e5a2ab80012b57a64002a08037ab0042d08078080132d0d05808012080c2530026bc8078033344005a0880780052183a8c00060280c8008a58ebf4007205a030006e0802f4b068b9480523b85900026098bb400300204a4001e0b7bd8003005c8d800a203f91c0138082a49900066483b4080095f0a46b480bea72a10009608029650079a4809008000fb6527f4806e0800a61005008806008061c7005c08801c0b66d00074080f70900551880a0080032b010968800807ffb8003c05b4e0003a02934c002a0808f71000c488044081bdf100019080960819fd5001324803a0804d81017a90831a,
  0x2473801349503c00070091560028e02a2f40006bf9bc80012080f941000234801408010f100dbd48082962118001a0805eb70046848048080144500391c80b28502c0001a08016b5025894801820665c0018da7554004e05c0300168920540003a080018d00c1a4802c6c10fc001c080012569fe4c802019eaf4012c08013f901dc3c8024032234000a022158002008501ad0002f8827651d3940442080ca69000d98802008059890063b880460855eb90001d4800c0801e71006474806008010215e3b848012080017f03f990805001cc90002419a9c8001c080118105e890804e6a3164002a063540001e0b6694003c3256d4002004058c00c60804dc900a6c08010080161327d320808608031430749a4807819385c01788753dc0032080016f1403f08028b5cc8000ea0827b6f000edc8218082bf670002d48040,
  0x802b6f00ee80808008000fb5430808018080ff0d002d108268080005308000e59d4b8101a60822b110001948114080010f08005d10289dd0124169554003003cc9c0020080020bdcba048054080289708af4c801c080139f196fd480060a5048003609b096700000c804e606d50000802f560004c080022300cb8880260802bbd006c64803a86611800201330480060080f2ef001a3881b06ec2d801a2080220300135c830c0800313dd646c82d2080946d00d228807c080ea89003e10807201f9d4005402625c005a0801fff079d70801408079010045f880600801a050040188010233bf8001e12696c0008d72c940030cc3cec003606fa7000428cd3f400580806193000c54807204aaa8000c0805297000420802c080044f1e6e68802408006fd002cc0805a0802c69054fd4800a080bf8008a08a2c67000024803264d500004e0800b930229fc80340807b1d000c8483e6080458f04fb508004,
  0x800f4d01fb00807e05c69400020802e0100140080340800359042fa880560801ae30030a48010b5499401f40966ec700001c82920801c4b00594080f00451e0014007046000340809f5300a0f8800e12b56400060604d0007201bc94000a13a4d8000c08006b901914081b6158e74011c6a664c00060800b1b0020f0800c93acd8004608009e33ae1d48032026b88000a08114c50025bc817608127f70040a880226831240042214d40006815d030007003ca50045e08006a10066f48046080187f0010088024080027700ea008030080136d0145e0801a06c464004c3a28c401460800b6f174698822608008411a0d24801403a034000c080c367002534805a086b093000058803a06d0740054126ffc002c0800265080032901bcd5000c08010870018ec807208f098f000038803a16f104004e63a218002008000c50ade488034452be00030,
  0x8019811bf378808a0801387005d54802008000ef173c5c80823ade50000c083a2a7000558801e080079dd31c648078061bcc004e020490001208001c1045e0480540c23340006381a6800245376f0000603861c00485beaec0026080005308000ad034fa900340800fd9004fe0803e7147040054b0319400047ab86c000808009eb42449c801e9487e8002a0800cf7108bbc801c0800199a13c04800c081b82f0000fc801a5fcb10009a3175bc004402501c01441c7624081a08011a532d7688014080005308001cf39e4d100160800757038b44800203cac0000a0811abf00026480240805f770020c48018cb53bc002a08013453c3d2080da0806c590165ac80fc0b134c001208010790227b0800a080161503fcfc801408020b10facf48028080085d4738ec800608d2b8000656808c00560800de70166c080ac081228f00178880383f8948001808000d3033f088064,
  0x911640002080042719b1a880be5f3a0c001245d75800141c7d80001808006b906331081680803e63000f8082c8080011b080022d031771002c08004c123ce78800a08114890008048002080006708001e7026481002a179174000a56cdd8005c2126600028215790004a34c49c00d2084584d000058804008041f90381188074097330015009a2da10000108040080064900279080026a02ac013008100e10013bc807e0800293086b508054081de790000d8802408020b901c20080fe08098cf0011b48046094338003c50bb000018496b9000f604b14400ae1ee7d8005c080078bd52ff081085af2c0001008021730e196080480800427005e508044343f78000c08001b703431081a41000011610028803a0804e4f014d0c800eb4dd4800d20801d53016cfc859a081e5bf0002c08006080195b003c2c80c608005b31e51e88034080009d0cffc0807e08003590454d4801813f6a40006,
  0x260fc01060800035783cc0801e01c4dc004e080045d0183a8803c840b7000aa080017b01afa4801830640400720801acf020cc8801e47f614013807ff6c00ea0b684800420854b99000104801c08037070768b4802a080170901b64880360242c40050080021d0093048076080011b081c0081dc036c58020a02586402260801a3523ce6880180804cfd000d3880420807d8f00576c803005d48c005a23c52000380981f33000010804e07456c00b20800fe903d1d0810e080e6d5001374817a0801d39001b608014080d493000e48805e080015d00b4fc80b608013f9006a70803008406c9000110804808017410023e0805809fcf0005608019a30052848022080062b003b40802408030950158e88086c67e34007626d180005c08e81a5000038800c08039ef000fd081721c287c03a20802cef019008809e0804c610004b4800a1fe0a800920800cb9005f74801808001076d9054804c,
  0x3d91000102634300008080b8210009a0801c0be1b800020802911007424806a0825ae30001b0805608325400be080018d31996880060a0a640008080b6090018dc800a080259f1048c8800cbe77600050080575f000dc0801857041000bea69d4c00620805d130075b0804c0803a51000a988420080120d014328803c080023300858080120801cb701e6848014057e8c000c06455c0012080154302fc18800c0736a00162089117b00010c809c092ff410000448172080010d01080080300559e00020080011b02086080242dd04800040d0e9000bc02643800120800bc3002d64801e080feb30011f880ac08008dd31d6a080120802335008d54804a01ad6800ee0805815011d248060055a4c05100802ea30a1a0c80081427fc001201ff18002a05cf84001c083b68f0000b480260804f75000ee080220541ec0008029aa400dc08015c5001dc48104,
  0x2c6d48006208002e302300c805408001f701636c801608bf023000060805a10f134000e01e0b000cc150128027c10cd0000100338a000060800209567a5c808603ba580058082ed5d00046880243e35b0003c0667f8002c080be79000200801020f8200006664e840050080206911539c800408031430204e480f09a2abc005a0b485804da01e3fc004a08005f340b070804e11eda4000c04939c002e080147101f2c08044080bedb000278809c0800107080029506698100421bc8e40316080bf89009e70816a5771e4002e05d7200002080031d08003fd015375000408032cb005b5c800e0801877000f388004130170001a064a0c002a04f1c8001608202930003e48024178df4007208a4e13000030802008058d501b470805403d23800dc02d15001a0027df0012a08035e700077481a60eed5001840d5fa803bc,
  0x804a81002f7c801810eccc01440802b2700957c80fc0800f47001fec81500872fd100003c824c0807c67002334805c035c8c00a2401a08002e18e61c000e8c7bb0006608211a900032c8060081178b00015480540802fdb003a9480220803ee701d0b88078021c48001a08840c0004156e940020093bd4005e0828da1000150802c080141b00213880fc080036d053de081c061f7a0014608008270c665c80420800c910124308046053bec0044082eebb0006ac800a46b3480020080085900a2f8800c08004930e0590801609e73bd00000c80380800599002abc80dc08004252a37bc801e06cc00003eab22fc00780802db5006afc813c080224f00f894818c34fdc400c218c280001808004d50071b08058080034708003ad0196e1402613050400ba082cf170000e084020801a2f0013c48052045f78000c0802eeb00a56080360800ac10044c480020800083080016f1eaaf1006c0801d4b00a5f88070,
  0x8016d3000f1c81ec2c85bc00221a84100044080179b20229880884940e8009c080001f1ddc008060080071f8b16408014080578900ad98806c0803037025f4080640803cc7002ce8805c03df4000c60800d0300b1ec80220801d5d02f1f0808408002f51a6868801408c35e70000408028047f100030caa5b0007463c988002208000b5080028d10ab15007e0267d8059c028790005a08746ef00002c80248ca08c001c2c4234003c080079f16077c8002029e00001608001c108004bd00cda500b0884e8400360801f6700dfd8800a2065bc00066fa9f80056052c540060080085f182194801c0818067000114807801b744009c08020fb00f90c8060080337900de6c802a080760f000228803826b7a800164d6afc0036034e00002cc2bfe800dc08176b9000db0802005acd00078080783d0008c081d8024c30014c08010e70059188024080004f080024b03e3510022,
  0x80015b03cabc8014080796700412c805e0800151030300802c080065b0047f8803a080045d4223f4807208002e30194d0800608c34d900003c80300b508c003c08084f1005b148054249e1c0012080004708002ef050be10200081cb9b00016080420883afd000134808212e958008c112f0000640e6bf8001a08001f703e45c8268b3dfe4035c906cbc009008043ed000f34800a28b4080096080b993002bec804e053580000608007cf3916bc8038adfdd4004e080082715e18880602e040800ba08196210000f4803a080b3770042c080300f0d2000900800053080018d06174101222e3c9c006a16c7b80050080035b03a958801e0800b570402f48040080187d10f47c802c080009508000e9038a5d000c1548ac016011af84003e2b05e002c40802da1024fe880241f85f00034080130d1a164880120801069005cf4802a023eb0001806c540008c080063d0a10088072055934012c,
  0x8031ed003b3080100264f000420806253000654825208060bf005538809e080022d06a00c821c08002d700b49483844fac0c01147a3eb4002a08000e503a1b0807008385cf0001508012080ce990051548008088378f00002c80660805f5d001e5080343801780012035cdc00442c8f7c003404d5bc00080800bcf002d7c80460804c9300d9c8805c080003508000ad062d41000422cff8001808043cf007638801e95da14003608004450ff2a0801e08f9397000054800c97c0bc0024b01954006817425400cc08029ed0743d481aa99497801500984f67000028802a08018ad01fc6c858e3f43e8015c0800c952da34080460800d851c72ec804e08006a186a3a88008495a88000a09f464b00000c802a01f4a0001808004b1025a1080120cb0f40008080ede5000104802271869800180800be1999678801e081064300063c805469599400300802285029f7c808c02d0640004,
  0x800551003de080cc080146f097e18803c080062f0a62908072081405300203480ae2ec410024008016f70144308068080004f040cc0802a03277c007897a14c0006080013d0126b081660800a971e507c803e03b2b8002a1d512c000c027914003a092ce930000188066080049d04b39c80f0080010760cedc808a0800115049fc8813e668d84017424a4c400260928f83000028805a42359c000c31cc6c001e799310000a030c6c003802d07c0066085a8c300028080901239e0003c5355080538101aa8000c080184d09f4e08006080be8b0001bc80323a33f0003608033fd01bb5480280acaf400140b1f040100080a6d5004af4800c08003a901343480181244c4007408147b300247c804e085468b000040801e679a3c0088080007103c68480300604a401681c55c400626db50000540800b990237b8800608002ef008ffc804e,
  0x7232c0030827c74002808000ef08001f302ea7d00540853cc50000fc800608001759a5510803c0800de706538880aa0802dd300067c80120804a0f0011e080480804b1f0005f0801601a904003008004bd08004fd00486d004e02db2800600804771015288805a302b5c0060a5e6dc000e026bb801ae218fdc031408044fb001ebc8048021d6c002e080690100c37880260800abd0026a481782e91c400420801e010ef71880120800e170071dc80180823d0d00006c801e0800eed02bba88030088058d000078800e6510f400400802f57007b3c80142feec4015a0303c000120800d79023694801e153a2001e208055fd00287c800608012d1002cb080342d05b80026097a14b0000148090080047f0053e480540800fad00124480d20800d3f04313082e80403a001900801b9d0cd3808084a9ffc8008c080026938ed6080100800d4f0b694080440801f390415488070084fd5700007880020802f51004cb4803a,
  0x700f98000c68f5b0001e08000470751d4800807a72c0042084005700056080ba08000bf28418c8138081ad430003dc804608096fb0023d0805601ae6c0084b8f7540106080120d12d4d0854e29a20c002808006492cea348048024f9c002611f1980012080dc3100032c804279c9c00058080009d01c2308084959d7800080802507008ed8804c0ee320006608010af005e74802a07adc001a034a60000340eeae801e006b8c8006c036300000e4b370c00120940c0000c0535d80120080f23b000a28800c0800935002270800a1124c40042080c8930001c88032080028100aebc8010045c3c006222471000be0a6524025a0923dd500004082582afb3003460808f15003654800c0801d710021cc803803cab4000a08003cb03d6f8805a0fce7c000e17a51800040805db9021db0812e080003d42791c80c0,
  0x800851010c84808e0a512004b808410390000508012401f84002a1d7b0800666c43840012139f48005e08001af00ae3c803608000e3011820804808000b508000c1061351002014a7f000420802a01000b448064685dc401740800469004254801422ed0400120800a1f004c10802406b8e800060800e1701492480781ac944003002828c00540c8621d00000480d808072550088248022081e8b30000908038036620000a0804d9b00101480980805209015af4802a0ba268001015cac8002a33921c01c434ae4c00b46bc42c03b208018d700420082a816af900034139278000c0c3570004808190f70012608006080007f043a1c8012081471900075080380800463035f00801e48aa7400101cce9c001808000e308003b30185ad003c08018ad07664480c808365d70005d4806c22dd1c000a108a8000240803aa90251b8801e0966e7300000c805a,
  0x24f34001c080680300ec4c801e18b5980002206ca4002408277ed0000dc803c0634ac0036080065b002848805a0819eb300059c80c63a017800f608173ed0028948240088c19b00005c820408024f5002b348064895fbc003c08004a994d694808a0803565038c10802cc377c80042080e177006ab480de080357b000e38821008010690234f8800a1bcf0c001808021850008048042dcae50001405b988002854511800200805245032f78805808030fd0254e8802423808000240802a8b046de8800c258de0001208003711669448030080345500e7e4807e080008908001c104faa100120801a87003744804808037f700053480120ca7b8005c08172450001308012080630d00112c80e204c2d802ca08109b700156c81f258ef30004e08032b700a5e4802a0800f4f445d40802662c224003408000fb081894802c08048470006d480760803c710008588002083a7b30000ac801203f6e00012,
  0x802bcd00760480ac029d24006201ee80002a34ac74000a07e1f800aa0800f0b004934803c0800c73001d2480460802287005dc0803e14192c00640801741020f4c806e040ee000480804613047ab0804208039e50012d4801e08007370106d0805aa72f2400d2072268058c080005908000d303e761000208047390106fc80109b181c00140203cc000602c578004c08021f5108c9080020804417000bbc80d282d7080066080205f005e04800608007550133d0804623d87c0036080006544878880740800469010090800c08c469f0000888064416430002a0807207001bb48096352e9000060800c5b0772a480186640ec003208216230001d0806a08006a30fa08c81080801867001a1c80fe1190f0016001d010017a03b4cc009209f47800f40802ccf03357081aa080771b0105e481c8080151702108480360801565007020808a080319900078c809206c2a80006,
  0x281ea0000405d4c8004a0649f4002eb513e8003023d94801e0099cb3500001880d84f37e803b00800c410018f8801c08000c50429008032aba784003cc8986c00cc08004a300e0e4802e1d3fd00014080dfb7000d48801683c0f4004422656400220391b0000608316a300074480120827ba70002a0802a08016e100a26c8026615140002a094214006602b4200138083306500017081aebe52f400147a62e4006a0800d01003e588050107db800663471ac003c254804008a059ce001420820c7700023483c008012fd0a3404819803000c000c4640f4001e080041bcf0ac8800808002b35e4db880d60878bb7000024805608009d901d0b0803012385000c00800095c6e210800a08383530003fc80320800623002738800a080066529ee9c80360807b4f000288800e027b5400160370500044038bd80096,
  0x6343a80040080130716dec8800808006f7169b08801c0800b1b5c29808050081b4d3000a6080cc084bd130000688052080e44700095480122b698000624f24dc008208001f714b6f88162046bb4000e06b488003604f37c00b4080033500b2c480e2080019908002590177c1002a0ee2b40090080026900711c81f810d3ac00600c4e5400140b5cc400a808eb0400060feaf8007e14c80c004c201714012208028bb06874082f2067c7401320800b99021b88802a0800a7b029d8480140f155c00163535b000241a4f78000e02b81c00a6080016f5f5aa08062084b78100007480341436c400440808baf001d5480a2080059f69ba6880400268c8001a08015110045c4802a080078d0081a080420806f53007a8480a2299c08002a03b2dc001e0825831000098825e14d7fc000c09004c00dc080dc490004ec801408d6075000014805a,
  0xa59c00020080013d10d180802e08001c103b22c8032080be7f002e40801e08000b301bbd480be080013986ac18802608001f701abcc8040921f540192020478001a05080c0052081cf010000c081380801ec5002370832408a1369000018801a0804f3f00091c801806f094003c5406bc00f09070b40034089c21d0000b4800e237ed8003c02d7f000060ff76c001e0808207002f088070082fb4f000498801a0800067062fec8234080176302c55480463e8f8000120800287ce618480c20fe81800366e8dec00820ff49801880800c9d0020a88028b9bd88003e080930b009acc802e08011e72addd0800208004a908005fb008df5001c0677c400600808fad000ccc806204c510004608023ad0aa124801e0811f8700136881ac13fb50043ca1a76801b2a73abc0004025d340030080092302592c800e02cbd0001e08010fd27e89c802e0406c80008,
  0x80564d00053c801808082b500095c804208002950523a080ac92f1d80008be1c9800340803d9d000b1080482e3bc0001403944800300805261000e68806c080082703b1a0808408100f1000ad88124045390022ad4ed6c001608002e31796708066083e59700009c8062035c000070080013d00c660806208f35ad00001480580801981044b2c8020045cf40126a5c52001c601eedc002052a1340076023448001a0f2d2c0082080003b08000a717cb51019a4ac1a4004c08febc005a0800acf025170804405df08000c0516d0003a080044300ce64800e080009d0ad7808010080047f0077a0804a7286cc02a40800c9112abfc831a0803383072eb0809403e8c8006e0252c400ee0802e070005d08084080e25b003c788008490a68007c04e7200014b55b7800480d5da8001e04bbec007c0800c0b1eccfc80fc08000470800295037f1500de,
  0x81e4a3000384802a080154300327080140800301009e38808208016d90644dc801e08047350010388038080024b225ef8806a08012bf0017948080080766301bf14803c39f0140370114e04016a08006790138e8832e0801087006f3c803e0875101000140802208115cf0007a480060200d0006219c25c00d208001b7009ba8801e0803cbf001514806608051df009100800a144c54000808e9b9300001c80666dbcd000280801db3000b40804a21b0440018774ed4004008002cf05a72c804808001150b39f480608e5e04003cd2c33c002c437f5c000a062da800c20e5c9c00e8080591b003264820c0801085005584808206f70800180867b410000d8804a08003ad005e64800a20c7000546080095505039480aa035060003034d8c000540809d2d002158800408003710800755005d310098063560004608004c10b7d2c8072070230003c09884550000188006103ac4008c,
  0x800cf102438c803a08000b508000c50fe089002686fd040046054ed0045c6a030802e82b7e98002a300bc4003e25c01800240804d3302e2108018086449f0001a080300a4b0000160999fb100000c8008080279d004a24803a082cb0000e318604006a1378e000420805077001434800e08002ef007ac0801e0800bcb25daac806a080023b0134d08078080ba5500594080c80442d00018042100007c080756b0043c88002c9d904001211d760021a08046030120fc81b29e2d68052e11d9ec0036952e800006080420500dcdc801c080fe41003ef48018080010701b384803c0804eb50141fc806c01ec6c003c08015d71bacec803208039290006e0801e8961c40052097800002608310430003d4810c08021410a518c802a01c9080008049c88000a4974cc00c008eb84000820abb400223990f0006208001df04ca2c8064,
  0x800aed001be48018dd79840012081436f000738805a081cafb00179480261000095032a2881b04642480118080023b006708805a080032903221480080b3e34001c08b104002c29177c006c08b34cb00001480b40805dfd00611c81bc0b98411000004842c6bebdc001c08005290030fc802a08003c700f3a88056027bd4001608565750000f08054057ca800120800985001b0c804e0800443149088801e08023c5081ccc80d20803bff001ab8804403b360000a08001e7080020b02d235000c0ad8a4001e0800043b81f28802a08007db009e7c80e4080028308007130058d5007208004a92086f88006045e34001208005ab003af8800c3e5e900014088b1d1000028805202e8cc00082cfc5400726c00b0003a08037c907286481f41122c4001608020270011888018027138002404e6f0001408114c50042c88012082c4d100007c800a080351d003990803808013df001d2080160800191091f14805c,
  0x2a13080006080055763f0cc800e1e3fd0002440a27800c00802780070080025f080048b00d7b900a238129400c208002bd0cc860817e08006bb463a3483324543c0000c0666e800183fb5280012d5a834003a08523f70001e080e608001b7315f7480180826783000914803a08003010286508038080078b018500800408011450087a8802a0824faf00015c803206d7c0001203fa7c00c4706b3c00de08378d1000078801e08003c765ebcc80320804115001ce8803008002e70e74d880be04d6dc004a031d380028080391d050448803e4113f4003c0805e0d0021dc80040821f73000984801a080556f0027c880060801e0100229c80b2080a6cd000b2880c81de2e8000a08000e3080051502928d007a0803dbb006f4080900802089000ee083ba2d1f6400640809c7f00171c800c02bd040020087e55d00014c81ba0801163006af8800e08020e700086c8006080446f0004908042080136900d46c8028,
  0x287cd8003408012df02f070803c0421c8005062d26800460813fbd0009cc805c1c95dc005a144a4000b8080e27500015080201ef5f0001c02833800860915c400782ca994000a0803215018318809608076b700ebd4803e213020024a082f207000a8c8020304dbc011830a13403e6080062b017390801801d12000a80802777010f7080420800e355f0b84800a08084110005b8801e08e0e67000054804294ab080018163ae80006080006502c79c8024080100f003174801849ade40266063ae8000a080fe9300611480203c4a74009a08061550003f0801a078dfc00041cc9d400440dab04020a08020c300b69880be08004930040d4800e11c9000006262c9c00ee080015d0189a8803809d70800488a75c800163cc0cc0170096a88100001481de08135530017d0802408014e3001308803c08000dfd29b10806c,
  0x21276c006c2222dc009c22ccec04ec08003a907178481b60801b73000a20822e0811227000384800208da2e7000040802408013f301ef5880700800cfb0027d8800e54754c004e0803229029aa0800a10000134bb99480260800a3d002f80801c0806e1700181880320801cf300212c803c1a3a2c001e056d5000240800241013838801c3a39b0001a03941c0024c67e4400ae080102b006878800c080298f0058c0803a03810c001808002d700f1d4800667d1f0002008008230158b0802a08f8dc100004480dc150e04008cbe303c002808d138900006c81ac0d6f9c0094026f640018cdf29c02400801073004194801a0808d9b0001d8806c081eb2f000560802408002dd00b318c0ca0465b401ce08605890002288146085dcc10001e4815a07de980036731634005408001cd3752ac801208010a307aa308098029500003002f620001c09175b90000188098,
  0x37f6c004818079400c608008f5022a20832a57d48c01b60800b990c0760801608016bd00423c80240874b75000024800c080139d002634802a080179b0580808096081b52f00063c80385ab2040088080055700408c801809da04000ea0b7580034084e3c100012080240d8d38006c080062bac7a0080600802653002040808a080cf9d00045c80c65654a0007a0956d4005ab69f38002e040a1c001e0800853008ee0800c08287590000788030080dbeb0034c88054020c4000420986adf00000c801a080e7f10016d880460239ac001808011fb2f1f24805002ded4000c388d6c007608491350000488018080022db6c7a8800c08004cf0085e0802c0801d39014ff8807008032b7015978801e08007db001dc4814a080059f0115f880327103cc000420a8c40012084f41d0000a8808c01d2d0004608002a1bfa2f4806c0dc9ec00480800d55103e9c806e0800047033ee08076,
  0x800bb9048d388024199260002413da7800383c9308007008009437f7c288002257444004e474778002808038d704e468803c9c34e0000c08000e9191fe8809c0cb7f000de41e734028a019fc002100800aed00a0a0808a38b61c000601eb800028080004f08001d30c1ef1001818db0000140adf371000008802869ef58009c080087100e4f08024080015b0800239064489014c08076db00e9f0801608013f301cb3c805a08239ef000810800e08036110070ac8024058c1c0042a6a7e8001c08768290001508074080020b025a6880100800a67002b98805a0800e8f08576480660801615001a88817401ad0000d803ac5001d008071210010f082da081e69700011480322d69e8005a0804aef00191c801c0d350c000601c1a0002008097d300a460803408017a5001a2880a83a234800140800d01043a808028025350003203a084003c10cafc000c,
  0x2af64000820800cb90154d4800e0800f070026e0804808b9ae500005081080800397004e80807e080463300e114801e0800b9b03789880b4d472e0045a034fa4006e0801d2100f25081a4080b58700014881b6080035f030de480460688b00084080008908000970240790012697b6c000208e5e55000020808a0e2eac000a9be368000854c338001cba28b000421f245c003c0800115025cd480420802629059970802a08000c101ccd4808a01fc9800980c1a7800a6606dec01ec08091850002948126080094f0040688056080069d00b3ec80220800683733f388024080295d0ccab08098c27c8002043712b800ae25c96c028808545e900006480ae08000d3027cb080c608419e90004b4800c08565af00028c802e0850f450000f08018080085fb90880800608516790000b4804ed62168002c08023830c0b80803405d85801a0080232f000d48819201a96c00160810073003c188030,
  0x6f258003e08010f30026a48040080091d543a74803e38000020800095d59e55405e36003c00ea0807bd3000390805c0935abd000028800c081ebe7000220801607a334013e0800a7b176d4882d20d9ad4026a056480009608082fd005b34800c086d96700007481440808a7900ae8c80de09f80800180801bef038db880400811cc50005e8804808001af00d188800c42e2e00060080116f0127e0800c0800359021408801801b43800180804801000cd88002091a14002a08fb12500001080640d486800260800b1b088784804822091c007004a9dc00360800515081ea0806e8a566c002e06b38800c64a6f7c02880808e730016bc849a1bc1d8001e080350900499c80521d67a8002c08005990175a0807c08028070013988006095fac0120080786d00aa7c801448095c003401f26c005402d6240006080007f06fa9880440803497000dd080460299ac0002,
  0x80fd99001ae88048080079f0ae948800e031f7c005e081cbe300135080200a4830005843bc60000685f2e400064c4e380014404b60003004c28000240b7c98002248e0ac005c0800b2312d3c48076080013708001d301c3510050080018517eb10809a42a88401be0806da500f700856e0def0c00180388d4001202481000120dfe0c001e08054fd000330800ca132680098541588001e080f08f00012480160321c00078258270008c080052f07b158805a1bcd3c0010080a7e30001a480d40262fc00a25925c800ba0811d65000a64803c089e2d30000dc80465c328000a808002f9bcbd70809206ebac00c40278940018019fa40012100009d147c908056082590f000164804c137c4c016e080094d0e295080900800cb300e190802c01e908027a08002330466bc808a080015d0cf2108002089c7af00002c800a,
  0x803c530005f4808c0800b93563ffc8010081a44f0000b4800c10508400300811ef3004c2c80860802755015fb080c40800f31089238800e0805fcf01168c804227d9b8012a08007e107046481e290f790000c709fe800306ecb480066080052f003844802e08046c7001b90803c080014b028f388002080006706e7bc8118089dfa90000b4803c08048130013ec804a0803ab70030c880c60800089028db4800a03a60800b40a4130006209797f5000014803cb7c71c001c08038b702412c800c0800a9f02484c803017f01c0032022a80002209e258d00000c81dc0803e090008bc8130141bf40524027d540064dc7b8c0002080079d0127f08064080688000808017d5003448807e0804fa5003af48006108a100022089c2710000cc806008123e900065480200801f0d0f302c8066080080500266080d2039064000a080bdbb000498806208011a700890c80580f5dfc008608023dd002d6880b8,
  0x8053f3037140806c0835ff5000228803208006070fe93c80d60800a210e2368817c08002cf0c23e081d21a41740278080096b8755b4815408002cf0076d481ca10000252b5050802e088a63100002480120d5ff0003c080067f797028803c080833301092080448a13a800720800ab51617048018080051b8bd90c80960af221100000880240800a6f0075b0803a08003d702e6d4801a0808e7900527880341b6c0000182c70f0002408003fb286338803c086a71d0000f080aa0801db300e09c80900d498c00f40807bb30003b4803c037614007408a3397000044834e080398301466881f811d308000433da4000840800d1f03ed78801e4879d4000c0f9a5c009e083319f0003e8805217e7340042080259d02f10080480800bf5001d10800c080065500c5288024080065b26d1b080860814bff00038c81b0020794008808000c708003df0276b5001415feb40102d7df2800be08031270085748020080d6c3001c348040,
  0x800f0b027b78803008ff883000058834008003f1023f28808c08001cf0114e0807208000bf080021d012c750006048350000a08028bb0015cc80320d9af800121d230c000a03924000420979d35000024803001a28c006086529c003e870e60001e080016708003fd02239500163b4618008a08388b70000b4804801e8f400b00800a8b20e834801806b84c0082a50900015e6f968c038a080003da93c30831208382f90000948042080887b000e38803a0966b400240f4a1c002c085c47d00002c801024f2dc0030080082101830c800c080033dda691c80065a339000182578e00060073e60002a0c8c640014082d5e7000814800a150e100066080926b00ae8480060800e2f0bb008801208030d100986480b608032f900fe38800a085ffe30000b4801e0817d2f00025880d208002810140dc800c080017508003b9020e5d0026064910000c5a92780012219f44000a,
  0x80375d00183c8008ab9fdc00340807f150062f4808a080085d006720800201ba4c000c0800b5d05083c800a0800c7302ead0803c08010030a2c1880060810e65000c6c80180801e131a220c8026cba6500064093aad70000188050086ed80006b2831c00a208015830067e8806408073f30004b0800c1a545800d2080003b19580480120645f0007a08317c05a6096df0003640c5d400286742bc00060801ff3001de880a4080013908007b5014fc10016080c3ef0001d4814424447c002013e23c00285530d4003009ed6c00380cc1b49000004807c080019100ee44803e080d4050029188066080013323fb3c804603dda0002a080067f8d97a4804a08005d1007df88042080417b008f9c8060080090502623c804e1ccdf801120875e2d000054806c02ca240078080089b00f0b4801e656a3000f2872d0402ce08018710020d0801e5406b4000c0800bcf006bf48062,
  0x18b8180076c20a24000e08001373c4900801cade63800fc0800935003210800e653bac001e01e958000a02151c00422306a0005a02322c0092080fb17000de8814a0d3b1c00a008009d902e89c80f808bd18d00001c811e080006d080009504f969000e25697c002e5bf2f000142e59980094080486b00d2c080200800827001c008568049050001a03643c003a06acc8000208108f5003314800408000c71386cc807209505b1000018807e0800cc705bd7c80360804b43000390803288de3c0006080064d009040800a0800d8d00c1ec80500c126db000004806a0cd4e80080047bb8008208064c100ebbc800803acb4004e033e18008e0c284400687f4a5c00940803e65000984805a1dba400098081e517001910801808016d3000b6080720c2c14013210b06805f49d4830001c05ff28000e08006a10268848058,
  0x802a130005e880bc882550030c0b09d803a816e6b8004208152b70000f4800408076db01914c8002571048000470eb7000140e5b68002e08005655305d4800c08008330273b4803e1788f8002808027190062b880060800dff00a44c80cc08003052fac3c80060801f9d006978803c0802543001a4080c608607a5000234809c080069d007c2c82300801d9f00470c806c08005030a3fcc80700804bd900a70481228700200018133a90000a08015430014948018080004f08001990d635d0024080007f08001010d7fc5003c122fac00e6bf1ce0001e0812d2d0002d48022080521b00cea080564e599c01c80801cb700362c802804cf8c007e0803d4300caf8835404d7300042083bdbf0001ec800c659d0c0020b49f440006716788002a15c37c00226431d0006222b55c00a6087b04700006081ce02ea0400120802f110017a0809608000ef01fdf4803e08795ad0000288138,
  0x8004933760348046080303b0917b880900605e800620800bb90296e4821a6b4e4001c408144800900800e1d1daa288022190f74002c07dcfc0058080166f002454809611fb20000c06f19800022df56c001e042b48003008002f5019588808204b78c014a0802027000b10804808148d3000e40800e727ba400421df7a00024216a88001601d03400380810d53001e7c80600ab844006008b0fff00008c85b629e770001a0a86dc00240895b400a60802b8d0ac698813a0faa4400b8080183700216c800e1b00680028097cf8009c080011b7f0e0080fc140e380008be52c8002e0809cf1000f9c801808003f50076ec805a0800a6710e85880567d1f140042077b78000c08023b106d670801063dc50002c08004c70798f8806005a268000a2993dc004a083e88100025080e454d7d80040,
  0x55bc800ba080d97900819480220206400002080015101d95c80041bb6ac000e086a6870000b880ac081de6d0003c0800c7ad498008c084a6590000b08178022e6001ec04c8d800cc084b5c9000390808c08004c10137d880400800833038868805c03e120000c01e628000cddc99000ba080267b05c404802a0d0f28005208287e100036c8032080074514e720801c080addb000e288044080142f01f5e080180800dc90212b0801e37744c00120889d00030080094f06685080c60800251075fec81500800cf78b9834822e01fee800de228efc005831ec2400421aed58003e08042d300cf1c80180bf0815000004803a080189d000c78806608006cd00a674809c05f244009008772c006c01f674003837363c019e63d1f001a205733c018608009c7003de0802004a6e000120800e3502f29c800c14339c002a0850beb0001708036,
  0x1a644003455584c0078080681700051c80aa0800c610039b88076097464004e0800e2f003120855e4eee44001e077bf8009e08019cf000c1c800c0845f9b0000f4805a0cde20001c080116300133880140aca80001809a9d0000608625490000dc80700370d40026766fd8003601c52c0012080348b001528808893fc78009c0800f53010bc0815c13a418003ccb96d0001a0801ecb000e8c804808057e50009c480360816c610000e0801e477be4009cc0236c000a0c7f3801620273fc0056080469d001ec881ea080163319aba480260f3d28004208060f5005914808a082bc570000b08012080152b02443c801e08088ed006770803c08001eb01065882ec08002e329aa8082f4561d9800140338f000280802063011ca08060080029309e5208044084ca35000308805403bb700012080121d0359e48048042b3c001618db90002c,
  0x9580c0007609033d900003c804408082850003c4806a08000e508002ef06085900080800e3b6b44a88016080107300f93c80325553b8002e080078b6744cc807208005db08ddc882b20aca93100000c812c08079cd00351c854008017d500d11c802a08006a18ac168805c08006d9002ff080069a5b240034080204d00f924800ec5efc00006080010108001d304c7d5000c9a34fc0064adafcc004209d6b0001806e5200032080ee6300022c800a031ab8003849421800180a595800420e7bfc000c08042dd0011e4801808006fd002354803008021e90187dc8012080017f2186f8804008001eb0800335010e19008608011a105f11c8622377f28002a03b9340014080202701d63c80040801d21015354804201c3e000200806c3500166080060801367019784807c080277700063c803808047bf04957c802a768e78006c905a8000ba080238f02c584808208000fb040d2881dc4ef110001c080025701c9c88002,
  0x801b3101329c80380800ae7068ce4800a1ab1d00074082b7930000588012067e64001e08004a9006218801208009076c1f9c803032419c000c01c6240016ad184000260bb79c009008013af0096bc8042049b10001c18e8c8002c080120d00964080280801a9303e6d0801a0447c400282e25f40072080a5c1000d088024080004308000a3322741000c08011d70064c880260847a6b000284802a08007d300d9a8802808005d1059bc8800c60d6e00012080006754900c802a08001150800167062509001401a38000660801e2b003a94805808006cd00bb5c80621e974000180810363000430866c1a6d580192523c9400de977558000a2c7f0c0008033b6c001c080011b080038f03243d000637455000240801127232878801e0800cfb0012fc80a40803d430257148072332740000a0801aab00adf4800608007370a80608056080217d009b8c80a00802969000a8c80620804bdf006b908018,
  0x8195bb0000f0801236d7f400245b5174009250a500001608d22ff000024807e08001c909c0a880a4781490010e13934c004817476c0030048484006c081001b0002bc800408000f1713f1c802c08002f5029a1c80f401a9f4003e0a48ac700000881960800059029b44824840c78c009a170c5800180804f670005b8808006ca48007c05b8f000a808033a303af80802008000c10277c080821c2dbc006c02582401be023378008208262d300009c811a45a83000020820ce1000fd4800c13927400220827a6d000510808c01d638006a12dfec000858b244000608004a30252f8803604bc4c0024d9632400042adc2c0042dc4d48001868da68003e0bcf4400300863abb00023c801c080722f00245480080da894000c2eb65c0030c1cbc400d608000650800419069c91027c08002e7016c088522,
  0x800a310138fc8084084d3cb000084800808156c700028c8042081e1ab000098800a080079f02679c81e008005170602dc826408000c110200c8008041c8c001608029e9014550804408063e9000298802e077034003c08010f335a894802621d438000a0e976c000c01cefc002c0818613000dc48078081563d0000ac802a1fca2001606740a001ce9e4384005404afac002034081400721c49d8007208001b700f32c800402d39c00c008018a71463f480260800269925c0080662b1c740042080011b2d5230800c08d50ad000038800c0820929000f8080361e7f6400240b88c40022027c78007e08000890fb2a4802c02d124018602297803401a39e800022cab54001c08128bf00102c813a0800067043df880124b95a4000c1552c4004c01f4dc0050080012509347c802a08000a7080031301b891003c20f12800760800d0336c93c801e,
  0x8003a1005fb4801e05c8a00048080092500b8f08042080f305001bac800608058c700184080fa0809463002ab4800e226ed0075c2c5748001e946bac002808007f74832dc809e0802be701c9d0800408003c700e868807836052800060800059351b6480360813d1d0000c0801824681000185a2820002a1789bc003021a38c0008080b1b3000154802208006c500a42880181d3e08002008008bd04dcd8800a093228f00003c805a0801675003660803208182b100080c80120803ebd003808800408070330094b0800601ac94001a389b1001020801f97003c748262266ec80024c899400002303874003042c6dc00040802b31005a54801214bef00078080011900ec408012080c9bf00041480182ec59c0044080a2f70011bc812c080077396689c801c0807b17000e94804208002bd0091b080c808062950019c080cc8e020800480803533012cc8823e0d6f14006c,
  0x80e2d900035c8054080327b00065c82c208012b5080ef881f4080002bddea0080220801147003fe4800801d6ec0006081b7bb000160802473517800d0364338001e080f4c3000114801a344e88017e0803979020b5c80120801fa50040c880321ae43c009a080783d0142b08002031f6c005e0800bcb038b50816e098d7f500000c81980800355013bfc800272fbc0001e0c6e140018a96c5400520801ec11187d0803003c09000960805e31001ddc80360b3bf800b62688440006076fc000160800a2100333c80780801e4f010c2c81a00774bc049208063f501b8c0806608be5c002208086c50072908018024d80004a080187f004f1c80a6080049d232320802c2f39680124080001f08000ad0ab001003208005a700308c80a608000f112cc3080720801f4b0097d4802c08050c9004184800a080c54700030080540801229006cd880420750cc003e080006b3a90a8801c01cda00002,
  0x9f01fc0186034d60021608004bdb6bc04804c0d08fc0012080026bd1c2688012080009d0800607033c85008a0824143000300800208002dd01fd24802810c0d4005416f1f40024080028301d844803c4b335400141f0cac003a0804ded00e778802405766000240827e090004388032541e4c018a0806d0d00732080e0da992000720a897c01740b8654002e0828fb7000078802664d4ac00040801003005fc4806c3c17ac004808000ad0aa9ac806c080024b01334480b608043f90061d8818440a3d002ee4017e40012ce9070001877a4800048027090004a0245140006b642900012057b8c00c408021e90af3ec820408067c1003abc81d465a984002608001370c1d1880120806d61001264807c3005c400020800b9309e60880060a922c003c0801ead101d64800c082b7b7000364801e0255500046080269b02d2048008,
  0x8101ff000904809c2d762401f608000b52d4a108152b93734006a08007cf00d0f88026080b7cb00056c804e0801ca5115990806c0806dcf0012b880040817a8b0008108092c3fb9c00042b32e40026080011508002770e6439005e080a11b0059ac805608000c1415370801c0818ed50000a8801808001fd080047f008359007809640800500800c890223188034080465d00711082b80802ff90846c0845808002ef6cc4708016080055d00e25c800e320318002843c878003e086805d000064803010c094000428000035a0f74805a02d36000029849f4007c080cb09000804807487a2ec000a0804043000a68800e02476400065f4640004e0802987003b0c80240800cf102ab7480280888d1b00009c81760842e0025e0800c310017a48258080a0db000af4809c08048b9029a5c8006080146f08d6d0801608e8fc0026100002b985148803421c45000122068a400360800709012a80804e0ec19c005c,
  0x80119b00dbb0809a1992b4006e046540001e0800665006494801001c5840014044a5c00220801f510ebc68803823ab680058083efef000048802a12b6dc003c0800751003e1c805c0800d0104147c8240080f50300390482260c268800140800cfb01ace080ac080fa430001688032080043f00b84c8142080166d1f82a0818e507e2c00846f88c40046c73ef00002080011502959c809608005810e9ec080f42ffa78007204b0540026023578001c0800665016650802a0802d07009bdc802098ade40096051ad00010080022d024b108072080788b004a94804201e10801440800bcfa17f60829a09a05c001e080033d00b49080840808837004038805c0e7830001204e8cc003608028970033a0807e0800d79004114809633051802da0fd7dc0008080033707157c80420d4570002406cf98001208020c3013fb4801008006d9077eec8008,
  0x84a1bf000068811a046f9c004c08bf58500003c802a08000350909a8803c08002398807408290ae4ea0005408012bf00132880f608001fd0800551009885000403fb6400a20b1540001e08000b503c2c4804226e080000e080dd39000d7c80280908ff70000548012044310005a0876e650000e48026080a5a300ac308096080139f00107c809405e98c0020083e8b500008c80188594b400060fbea000d0080035b08fb80806601a4b4038636c26800e4080560b01dce08028080179b003750801e0806f6501f4648030080011b08003b9010b9d0018080184300d68c80121fda6000ae2da02c00242eece4006c01e81c02c0080591b00077c8082023b2000300800b29015cc0801e58eabc00180800101aa1bc480122f7f90000208001eb04cf84806004c14400f408009f5012f5480620800fb304f34080064ae10c007e0804807003c58800ab987940288080060d38bee48062,
  0x800b9301f3bc80605021ac000c549cfc006c46ca1c0018206ea400380d127c0016080296f0bb338800208016d901cd9c80221b9e40005a080033741e83c8014133b0400243a83340042087d239000028801607caac0042a4fa78000e6aaadc0016080040750aba080180814f39000150805608d71c0054c4b11c0010080899500036c8018601e6c002a164a18000e23e4ec004c080012502c934804e08c09df0000a8800e0918af900001c8070080063d10c194803c02043c0078080035b0044dc80360804561000588801408f230005e0703ec001245399000fc05ef9800380836427000548800a4bb64c00a2080078b00267081862f196c048819551400043bb41c004a080ff07000458802e08070cf00044480920800355028d48805e46fcd400360800029150e708002c1d9b4000c085ed77000214801e,
  0x801bf70662b8806808549470002c8807c0803c1100a620806c02d52800480806c910203588026080280700107c80280803ba7004ac4801208110c3000498801a315ab400240800115021a3481560800e570039b084a8080152b0564c0800e0802ff9000d3c800a0802bf30addf0806808010870862c0801603381c009c229fd401340803a7900263c80f40805ea5001bfc80d25c97a80032ba7f3c0084aff1e40024080021d00e95c800408002f900c474802408015bb0a260c801808003ad0428348026041a68000a0800859007eb480ba082750f000720804a76f66400240806fd300127c80340800fa100b9dc805a08a4d3d000078802c132350001808005c91796608028139950001e08000f13e733c801a08a47e9000020801008000bfb8fb00806e59f2f400820800c0b00bd60808c08003f500575886540efba001d40671080040306828001208b86f90000b4801e08ab27700007880da08299e90003dc8010,
  0x4be19c004413964c008424997c00a808042530060048016080024108005db008fb900561acb5401ba0807faf00bce880ae080009d08000df02e855000e0800fa100ede0802a3f992c001611f0a000081000029080003d0feab10016082c00f0009fc80300803f910048e4802c0a70a4008208002d7006ca8800e081027d00598c8016080201d16cce08050080006508000df1a7d41005a080285101d1dc803c080002508002bd0e4afd002a29efc0001c08451d5000438805a0800b9b0015cc803c0806e1701532480540808ab30032c480120803455025ef0806c0807dfb000f78860237ce4c00109c45e4001a0801f9700a820800c077b5800167025340014080687100829c80d2080134f0ce570800a222174008008029d500055c80642686d400d2976c5000120302dc001403f3f4001208019fd06d460810e5bccfc00281ebc4c005405a9cc00b0082dcf700031c8022355ff800b008010a502efa88010,
  0x84390300006c8002d5e840001e18f4940004098d0c00ba0806f1f015738805a0319ec004ecb0e3800e6081304500068c805208019450c3cd8803664ff7400180800f7f0336fc80aa4a3a980010080392f03394880f014038800847df91000481afac000800ab2c0001808009fd008d70801011d870003e3c68d400760800089483078803c54d3500026083e56100005c800a08047b101b930803808177dd0028c084c008007793887408086161dbc00e4080e9a10002cc80ac0800595002ed481b80800bfb00176c801c080082191403480320643b8001c0800ce30411908012193a1c00020a502800120806c590002fc82a00800ed1043d3c8016075e580024080009d2be75080560804b3100c244800408004a907167c801e08bf3e100006080240802ec1009378800801fe58004c080e95f0006f0825408015371a74b882f20ef964006e080b69f004ce88022,
  0x8032cf000b4c800c3d1a8400800c14fcb00000480600469fc000a0800409004788800c08000b508000bf0186f1006e047f5400a0094aac00500800ffb5b1e54809a4c95600072080159b001fd48056080500300f2908012683edc0042080476f0009f8800408002f5005220803e0811851000764836c256b4c021008012bf00479c82dc02bbec0022082a155000990800609cf5400020a82e000160801aab0934ec803c04d1b400060800251139e30803041c550003603df44001208004cf7fecc080b6020f0c0010080018d191364803c01d7fc00b0080d4930003ec80b2b30e6801fecda7840164c4685c000c3821ec00041e08f400140f1594006a0f08e8008403a05000262236fc02820800ddb0ac0c0803a0802581109cbc820602494001140812d510000f8807e08008cb005ec480040814cc900011480360806c67016d888072,
  0x967bfd0000108004080b28b000888801a08313690005e4804008030df0a463480086a4f3c001208045af0297e0809c0fb758000a054d2c002619b68800520411840096080082313afb8801808005e75e09c8805608026b3018184806008006d9b4f334801207b7b8001608027730f0744805404cecc00ea081295b000330805a0800209912f2481bc70c50c04ee314f6800d2800aec000a080045502f430802c529508001008001336bea28801a153e0c00d0021aa4012c0800cbb22d34c804208002650090488044080080f001ca0804e0831c79000154801e297cc800540843601000560801c088db090000488014107e40003a08004190c597c805a0800d556569b8803e39d214002a0803ec30004b8806408019b1000a80809208c4a9b00006481d8080b92f0001d4824608002570800481013b6102300810903000ec0807e01fa2c0040079aac0006080217d000ac88014084cce7000050817e,
  0x47d91c000a08001cd08003a900e07100c8080c8db007640806c080031d00b63881a429b220008404a66801266f0a1c018608138eb00184082940800977157f78802e033f3c003c337734007e98aaf80084bdef4000060801c4f000b1c80200925b4b000014805401ffb4002e08000b320c5b0800c0800b570014e8803e06ae04004c080016701acac800c0800abd001c8c805a02cce8000608003c700606c8048080011b07461c80fe068de00024080135d021868809408001991151d0807a68d29c0034080064d02c9dc803c08013f32179a4804808002a50978e4804e0d233000246aeee8001808034af0026b88048685428001809f2880084080232f01a8b08032083baef0000dc8004035b14001ad43230006408002337140a880120bb2e4007a0723d0002a05cb4c001c085af1f00012c819208001e704530085a20827fa900011c803006aa9c0006,
  0x8079d5007b5485121a35880028080006b166bd8802c0800061036cb080120800cb90011ec804e08069b500037080d0085398d00003080240805cd7004c088032080016101801c801c080328d00840c81820803e2904d3988070080069d43fe188020081721b0000f881143e2e4000540809c11004508801c08000c70140a08032080161501034c804e0d89e0001808043ed00487080640804a23008c58811a0940bc004a08003f116c1e0800a08110bd00135c80420800aed006588800808000e5743548806a08065fb00566480200800f5901313c809408023e300b01c81ce572a6004ec3ca938004e082ceab00054c806e08478f30001308052080009508002510735b5003608008057ea440806e0834e4100005c80060805da3024c98801e0808df500959c800a0809e87004b78806e0800161028ec48040080919d00d404800e08027c5000670800c120368008a3d22a4001012ca44007860000c001e08173d50000a880362c3b14012c0800bfb0157748038,
  0x1349c402900c406a7000004800686dc88000408041770246c0803c08022210982f88042080103f000ec4802a026790008a6566ac00de05f9a000d408009c73fbbd8803608ca74004c032d5400c841445400220802be7071e208020080015d1625608040080f4ed000720804aaa1224012c0802ab900374c81da0842dd900004080b40800a57028738802804c2a800200797d8004c080008308003010b48710030080705101749083fc0800ed501717881a00800be9002b58806a080048101f20c80d2080138100b9a0801e02169c000e0804f7b002998800408002a50d01408056dde39c002808009f71563fc80ce0b02e80004080ff5b0004e0801408013d92d1bb88036080100f010e7c8004080006135994cc006080024b7fa478802a1c122c00d2080007f08000e9421801015208003fb15c014807e03542000240438c8000c08005d587440080700801da50d9fe080060821bc3000654804e038bc800ae,
  0x8029ed0036b8800a0af494002001b1340018035bb4002e08002c5011f5880360806ae100786c804a0a214910000088118080139d2274d8803e08adcc02340b6b7c003abe1700000c14c838001408017ff02eac0802e080e4310002948066080ceed0001f88092080015d08002c500ceed005a02d7400016080010708a0fc808a11c58000aa080150b018dac81c6080109d3769e0807426cf08002835c8c8003808c5e80028772a8800240229200044131048005e0865e0d000054806c7fc2cc0050084101d00044c803c41be6401840610a400140b24840004584dfc007a080016137c60081fca81a2800600801915001ed880140801433000ca081740809737000e38815692920c004608005cf15030080301e6ea000c8c7cf900058072d200036080553902dad4804e0acf080044307f7000480ace400166,
  0x8f4d7c000608057e50036f880400809aff00019880f6080470503633c80366392d000360860ac00020801499002a408040028740002a080156702eb6c81680807a5f011e2c80202770c40012080072700fd4880180803afd004688805a080046304373c80f608003cb5a4768830c08045bb001e508186080098f0457cc8054579c8c00a04dfe74004a7d21d8022214458c001c0802a250012e48006301bc00018087284d0000908048080001d080080f081f0100260800acf01ae0c8082080238f007f50801208079690040ec803e080077300757080340800ec3157a88800895024801480801a170113288008a0800800044f91d00042080855d003abc80fc07e05401381000035ad472c801e093a647000018805c080236b024e308184080244307039880080800f170032c8801808024dd002f78809a08005d1005cdc802a02274003fe0803637028cdc810001d304000608009230b8ea88026aea21c0042,
  0x81ad070005c08072067bbc00600abebc004eb0d080015408095750002b881c20808321001134801a08023090408208048082f5930005f0803608002230800517017615006a0730500030b7fc30000c08016970009d880500801c2d009cb880460800c91001c5c8030c5aaa4001808005c9046b84800808035650065a4808a0800683011e78804820af08000c08d010002408010b14d1ba883220898b6300003c80b40801ee3005a3c81880800a7f2fb39c80ee6ab7b001ce0800b233445ec800249301000d208004a30127f480040208d40014080033b00faac80a202db68000403fff000aa4c85b4002208ec08001a020b4c00120850e45000040800648e3140022080084153d030803e0805bb10005a482d404685401948f2a9c003a07a850003c08001fd048fa8817008073df01940881ea0800061026b2c8132080052707b1e08032cfe444004248bdb80012,
  0xff28000a8333370000408007270027a8800c080008b0209d0807e04e62400080bea74001608070570056b8805c03c520006c0861a890000c880126e1e6c00480801ab1077eac80120a25f0005e65de9400f20c659001300801d9f000cf080420801079023b74809c883ac4000e098438000408042cb00aad0801402480800160808bfd000294821e0800dff00c40081560804e2b0052dc80240801471002e7c80b20800049080010f0cfac9005c08017c9005d70809ab285ac01580803f91000c14808e08087c500069080122a089400680277e4000a44ff2800f208aa65100003481840a61340084080010f126e64807408003a115f07c81ba0800d81023a18801208000530ac92c803c2dc51c001408037a301a11c8016084828f0001988062080071300661c800c160aec00ac0800907284334827e0845c0b000038800c08002f500aea0804672ee5c0240780a8c004a,
  0x3fb38804f208e828f000024802408004b115ba6c806208002cf0135c88304638a3000c005cd9000320d543c00340802b4b001d34804208002ab07dbe08020080007f08000df025ae100600936de1000020802408003b901ee1880a00800419003c18804e06e9ac00200c162c300000480240809527004ed4805a080038f018380801810e1f000300801e2f001390804e29f82401840801e13029a0c80c208234b30008f885bc01e2d0001ec71c9400d208035990413708062080067f5d872c800408002870149dc8042080024b016ce0800e08003297d06bc801c0973ec002c0c7a54015a08000df01c5c0804808000590321f0805610a074000c0800e5d0b368c8070081cf0f0016a4800608005ab13e780806608250330000b480140800f7f0480bc804e0801e17000f7080180289c0003c047d28000603a1bc004004bc9c00240a3d1c00480a1d9c00860802597000b9880dc0d33e00650,
  0x800407030ed8800c0801475043bb0800a081593b00015c805008016070396ec81da088c9d500005880ea081270700365c81ec1f43b4019e216d4000040802e790015a8800645ba0c003608001b7008640801a3c113c005e17bef0003205fcfc003008005cf0027c480fa17c988001e0801da500bd2480bc080043f00e8f4800a080279b001b90804208001076fa80c8008080cf7900347c801c0a90740014080062f078a3c80a0081bc130005dc80721966380326080a32b000974800408004cd08006f10041ad0012080014b3d32c080240800a63bd15a8803808000470729588136042d1401820275d80294080aefd0004108036080055da843f4800a080038b3c5fd0800e0800199029bac805413198c000a08002e700eec88012041154006608008e90273d8803215738400420800bcb11ee4080180800d0100b650801c080013302aa088002080e95100010c801201b8f00018039b8001660a1cf40006,
  0x96c73900002c801216ece800040800329a2d950801408005d5679988806a0e507400b6080035b02e8e88082cdece4003eced5a8006c505d5000e8080161b04c38081e683e794013e0800be1002da8800e16a894000c0891e4d00001c800608002930107488046086459700003c800e0c6fd0005a081106900012480d8301a2400360800281106e8080400809539006f00803e1cce740052044be00528181fb000380803c6b0191208052b98ee400180801c730e5d34801a081732d00084880480804fa9000ad88006044d5c00066c9310000a91266c00ce1c174000180802b270298f08004080c4bb000cd8806e0a0f0400360688c0003a0802a8b0053ac822e34f830010e08001b70615b4806ebd9d48002e0801a870023ac801e0802047002820801459f1b800a0049f0800b02b9dc8008a0800d2d036bcc8078081a45900074c8036,
  0x9de84006c17a6b40050239f14003c3baa6c002408a17c0070052f44001e01af4000020a025c0076080017b080018500a0510050080004703d6d0802a0800509008fa4808a08001b700b7e88052084f9030002ac805008000ef01053483ae080f74f000158800408151bd001560800e080094d454bbc80ee0800a3d3b57b8809611781c0012041f58002463753000560803659003994804608011d11aab58801805ad68001a080029501cafc80401bdf5c0096080055d015dc8805008cf6f1000088800608017b90174448016080004f08009d9031171003208046030103dc803a080023335c208808a84acd4003e08005cb002698802a087ec8500002c801c2a35dc001e1e7bc000900806401001b60801808002ab006570809c0816343001c3880180245280104026a8002202c0dc001c20807019009ce4806c0af3d4002603ac88001610980c006812cbec0030,
  0x8519d900019c80120d22300030162c5000160801885000ec4804808027a700089481a6579ad8023e080ae2300017480f00800c9d02bf148014498e2c005408111670001e480ee08008e1002b20800c0dada8004e108ccc001414f99c016808f87c00961ad2680154080138b005fa08008080082908f41082680800be91477808012081e76100035480320803d1b00d0d8804805a8c8009a080007f102564803888f2bc002e08018eb0146b8800e486eec0010088879900003c80660800617449ca080320902cdd00005c8034082e57f000054842c08000a308001d306851501500e94240002080011b01a06880180aeb68300000880a80807f6300e408800c02d100003c0800a990029f8806c0211d000125330a400540802e5b0534ec807e08005b3006c98801801dae800880800b57004218804807957800929b470c0064080e44900105c803c05b61400720859c9b00003080de,
  0x8043a50031ec842c080004f080010f07b21d01b0080040700a8fc800206d318000c0800059039dc08030b2ebe0000a0800ed50034ec801a0761c8000c054b00001604e6fc000602d828002c0801ca300a3308048067060008292eb840008ab139c009c080006156cccc80420805d5b0006b0803609ddd400160801421000bb8805c2692400010080202700bfa080680803217000e90802839d6800008080116f0025d0810c0824e803080eab6800be02aad400069ae8400054098748900001881b806e79801b40800a8b132cc080200800cb546a30080166996e4006e036028000a25dbbc005a08ded00008d864a00024080070900e968810e08000ef566c2c801809c5bc009c0e308c00f008063ef0005bc805a08002830727c08016080283d001464800c08038e100a68c80243d077c0072041d900014081c4a50013a8805a,
  0x1a209c007e0800815532348803a0c0c6c0066080733d0008e8805a08003e51926fc8032080112d0019a0800c2eed5800be6ad9c400e6080022d61dfc0800a080718700024c80560801bef1b7900806408004696d2f788158c35c48020e08001190144e480240aebf4000e080028706b3a8800608049e1001274804232a988007c0800443005e80811408000df080010f0153d9004e09a23c017c1c5c4c002250da8000440800b1b3e5558816608016930049ec81f409b115300001c8006912fc800301907c8004e10165c001808029bf00055480123ecd38001c0801de10147308086080021d080022d035a45001c04a0dc00ba1f3c9800a2080010708003df05a835000e04d2b80028080b9a1000df880300482b8000c080002b1ee670803c05cb380182080092305620c82da0800841005be080022ac6ac001c080033d1fae8c803608059210005e8801a080041b0b930c80540802ae309b25480c4,
  0x80062b02f9e8806e02ac8c0046081dcc3000090801e08000c70800551017ba5001a266260001e1541bc000677a088007607ca1c003c24be44008c089434041e61e2a001160f32140016031848000c0802b4f00495080ae08047a500966c806ea53b08002e080118d12adac801a081c1450001b8803c10eb900022092f73300000c80ba0800dd303b538805c02348000a24fe4c400601fb97c019808795c0016080566b00366080546989b8001e08001af01fb9c800608028d5000e10804a080dfb70003f480be083a85f00006080180800061080009d0a0351002a080090502018480189fac8c001808023f3019524800e080134f2b46e0805208005b300444c823a44bab802341c5ea0010a080230900266c80d802bfac0046082a41f0002d0803008002230285908122155b9c002e074f10000e36895c001002546400445b292c000c,
  0x80016f04dc34800208003974eff68803c1dbb10001c08017b3003af880240805117001890806608017c9005d8480801b292c01a40ad75c01c278d648020e080654b0037bc811608008530b13b0814808001c113ce0080360803631000f6c801208cf57700003080a8080135d061da0802a0363cc0128080025f00b1c48024080ac61001c1c801e2dc80800780800a9f0029a8805808000f10b0a78803e08007790026bc801c08b08ed000084803e08031a901199880400800dd50018a880a4ad116000240803c4f0203d8800601e19c001e049270002808002f501b480801e0a6b0c00780803f8b0045b4803015722400aa235360000608008ef04204c827a080018508001b1133e6100de02b74c01b640b738030e0a8bd4000408000fb0538d480e00800649006c1c80a8081a69f00125c8016080085d3bf3b8800c0800107547b008030080015b1655a08092086f03500002c80420810b55000aa8803c0254800004,
  0x8067510092a8803c082634d0001c08204080008904a30883f609d0cc00060f1f400030080092b002b608034080e44700052880200800c7305aaa8800c08009590069e080280802e2d0005708006838614000c08098dd000e64801a4eca48003406da1000540811e87000108807408038e1008c00803408042b5036e28803c0801b4f0152a0801257fb34000c1bdd9400261777a800283b6e38001e08000c10247d480680404ec002204138800cc0994e0017c08006c5020ab88166080128f011544824c13c944002a0814ddd000690806c023778002008434c30001188346044c1c0002080102b0067e880f00775d8004008000ef11c3888006080800f0002948036044d30000ebf3b0c00180807bb30011548016061b18001a080120d056d7480a8c9fcc40112080613900b9d08020496fd00042080010100e27c801808009a300b44c802e080d9f7000b40802a,
  0xa75e0004e08004cd1886f4802a0801a23004530801ac0295c000a08000350c6b88800e080370700243480120800ce504dcc8804e08121b7002f6c80b80800a3900843c80260807861001df080424b74fc000a0800bcb006ac8809c1bdd4000605523000020083fa8b000040801c18d5a8009633057c014a0868def00007880a835cad804f20800191070b2482ac08000c1017f94801407a4740006080033703294880044c6e000060080158f158dc0800e08002a102ee34804818fb3c000a08030cb0025808014390ff8008a080193300173c803606be2800120a53d40048243364000c081d12f0013f4803a09b6cd9000018801a0c66bd300000480780330d4001608307090007f8800823ac9800220800107158e8c801a0806f61013640807208072c701da34802a0664580036058334005e1ccda003540800e3b0d2798806e970bc4001e563f2000b4,
  0x802cb3000850801c0800a9f00ff488056080011b0cc8748096054aa000de081d98d000974805e0800f950220c880540813ad7000300802a08000df13ca048008022414002a5cb0e8003c0806f83000370807c212238026c183e000348080029305b0d08088080355100942080120208440018080178d03351c815208031730348c8803408023d50ce10080060800305115524801a44e04000226771e400200800eb701165c801208030800643d26900006080074f09b4fc804e08023950a26d8801a05eb3401300420e400aa08009a3021040801c08049730238988020080463902cdc880700df758004a06d684003c0801697000efc801027c4d4006002fe2c00540800c6d10332c8042080028dd25190806608008ef00f66c804808011e7042264801201dcd0023c019e58041408167d7000a90814a080040700f8e480a0069d2c00140800cb3018cc4804208005510037908028,
  0x178b68002e0800cb300e79c8024040e84001808001c900827480c60844cc5000108803e0801c090019fc829826ea640254080465d000ea48010080244d0143ac802a080026b0b5b0080200815d370005c08090080013721a8208042089614003a080006721b5f880c8041f68008e1d08ec0044082211b00091c803a0800029579900803e080842500099480165e6ab8001a17f50c0004920cf400180432e40072127248001e0bb284015602b920001a02f4a40048adcaf400b408001fd080021d00a4a5003408b5309000084800608013493202808014080a53500561880780800c9520e1f8800c0944f0005808029c30041a08018080a83b001410818c08009f5346278856c08027c1001280800a080017b080090700c415001e1a9fd000f061803000f077a21000020800c0b3d91a4801802239c003c0ebeac0004080020908003a10131350006087fc570000908026080632f01702c811a,
  0x28195c02380801241008bec812c080033db995ec808a0c8748001e02bcbc00180800443010d6480140806db7001264804c08011ef006ad4802408057ef00b40c800e359f98003615cb2c021c08019a313d0cc803a08010730083408012027a8c00423128e800a412adf000f608101bd003634805e0414180014080059303d88082dc08002e70248d880040800a5718a140800e0bf584002a0800dcd07fd508058082bab900042080ce2b95ac01980a85bc000c080ace10001dc805e363c000018080038f0107108006080b5a30037d4800c080187f058674804a080020b364348801008006f129e48880480801c190146e88204080277f01e42082f0031880001e0803745033824800408001cd05358c8024080009d10bd8c800c01c8b4004e7560c0005c082189300036880100801567130c98808c7a60f000ae08deea700003480a808121750016e4807851719c00720809b6f004b708054,
  0x80074fcbd654800297f558002421d5e0001c080098f0f0f488024341820001a021b9c0036080035f0054408168080028108002e7035531014a56a2ec011e080046308f16081441382b8001a08018d9061d8c800c0cfa24000a0800c5b001f98805a34250400ec0806713002114802408128cf000a4c805e080ac450001f8801e02a1ec007858e1740348047b14003c798bc4002c102fc400100ae00c003e0818a4f00140080300803d7b000b20801e081a94500087480dc021fb401380815e210003848276080041b24b490801408000fb147e18803c080170f03f4d08004d84e480044080451102f7a0809c080344502dce8805aad82ec005a0369800034b73f18000c52f2000032064db40078646a0c00d2070ad8006408002dd0063c0819212522c00fe0874e670001608024080116f000fb88022080022d01a274801a7d9de0004e,
  0xc5264004c0800a930b8ddc802404d97c00780af88400320805a7f008ae881d409095610000108040151110003e08018d102212c804c0745a40012080ad810002e8802a08002e3006234805001c46c00300813c990000bc80340e0754006203524800100ed888006c08040eb0042608006088195500009c801e22ba98006008f570100001884b608015b50298ec813aad730800240803491001bd080120803d91012fec8010141b6400e45c0a9c003201afc0002408001b7015db880280402a801380868f5700007881b2080033b0f20ec8028080097741979c8080522f64001c5baff40014091b3390000148090083bc0b000664807827f74c0022137b50001808000c701ec608006080b8390002ac8018080091d007284806c080430f0006cc843a905c480046080010f05dc84809e7ab610001c52504800180f4fc8001477edc0000a,
  0x8006b904a4b0800a0453fc00622f2b88002e0800115041a5480200a0fb4000c0800f2900ab5c80700eb6bc001a85df9000a816fe2000480833ebf0007d0804e0881607000044801e08030670066b883c6177c5c00240800815007bac80160801ad7000b2880b61e4cc40010086445d00003c80c002955c001e8a9e10002608685af00017c828e08115550005f8806c0804633007f708034080071f3a4e38801e080078d014e5c81ca37a36800780800199220f5880160800bcf12768c8068170efc005e0801591000bd080123a6efc000c0832d4f0000e4807e01ad180072080015108001af0bd57d00981c95d400460802b8d001a8884700473380016080c2e300071480120804d05009d08805408015d72bc92080242f3028001e0809faf00972c8014054ac4003419c25400660828b8f0000c0806208013690011ec8048080279d019bdc816257105800100811767002538800e,
  0x38a56c0030080c45500035c80226e4ca8006250876c00a209b522b000020803022810000160800e950076148012080230303357080020800281009794800608319a5000320801c212298007a4cc19c019c0876759000024806e2f186000160800c25026334802404fd1c004e080229d000f908020140b90003a0594cc00d408002c51e053c80220bfbb0018e0800ed5001b14851a0808d790020a08230080011500ec00802438ecd800040fc69000741a09d800060802e7f0059ec801e0802635003e8080049788880032027f040004080009506d92c8048080775d000654800c02784c001208052450003c0807a082134d0000c4801208002a12cdd2880a008064090007f8806c0f76b001382923e0012608016ed2b7d248102bc8fb00210081f09d0000f080440638980010188a78004a08007c30b945c8066087173b0000288040083b73d0000a8808c,
  0x6909c00300800cb352c49480443b73ec001c087db3900002480200a927c007013e03c007403ca4c02fe0802c0903e43081700801aab012f5083dc0853e310000788032091882b000014805806a56c0042080092300f4e0803c08018f5004848804e10ddb400980814c7500207480241352cc003c08012af1277bc80361c79f0001008011630013b0800207355c0082092418000663b88c0098037f6400642684dc001e080c3ef00a0c88050032488004e08538af00007c800c1e1edc0012027df000042143f80288080020943f1e8806c08034af0111608038097f7a900001080120804ab101586c802808109f700162c8002092d25500003880045a309000500800af19040f0800a32b5240066d213b00390652fb002c6a9deac018c08190d30000bc80045bda3c002a08018710108f08014080358d00a238803a08000c1080027703d41d0014,
  0x8007eb19dcdc804808bf827000054802a063ea0001813a85000b608032750009c48018080813b00a9f4819e0801b7304061880ca031f7402300801253001edc80580807c1900072c819a080a5d3001c00800c022df800780800581003cc8802208008e108fd9c801e08000b5044f28800608001a34211ac806e099610017a01a45c004c18e5140024302dfc002a09106800da0983a57000014817a08000a308001b701c3c1007e27a244003a260190003c082df830006d8800608009f511b91480420803edb018b58803289789c03d208009d925534080d813b6700010080808f01587080420801ec10007bc814a282468010411ee50007c0800bc301cb18807e080045d0093e48020080067f0eb24c80760800833005cd0801e0800a630463d4802601b488000408008210799208030080033703c3c080505749a0000c153608001c08017f501df10803cc1e288002c0687800046,
  0xcbec400361689d00028080031d030cc08002080645d006c1c802e0804ded00096080120a3b8c100000c8086035d7000d8089000016801f5100330039eb000f6080003519e4ac801c134fdc000c08c502700003c8030080049d12e1b480566196d8000a0801945000e0481ac08003b300befc8244bcc8440026087435d0000288040080041959dbb8804208090fd0013ec8066080988003843d728002208001cf00e25c80120801e010e3b20800e08078070002cc801ea9b188000a0810c8700063c8018080b9dd00023480c80f284c000c080006b080008b0f16e500401d0dcc0032274eb8002808002ef05c3b8804408005572f386082e2080028103e5948202081e769001398803c08a3e25000060804e080030507827c806003e2bc000676bd68008c0800043080015b0685a10088080006508002b302ffd1003c08002ab03946880262faa34000c027484005408012fd1d641c802427077c00a0,
  0x800335106738802a80207c0088036f6c00141149ac004221a858003a08057890006b4802608b50730000288048080577702e2b8802e10001b100c74480020acb98015c0801d21000d1080180800af300188080844324a8005e08008ad0807fc814a08c9de10000188018080187d00268885ee080022d1833b48020059b0c004208092e7000638801e02abec002e049440004408011e7172b0880120804ecd008bc4805808002930f4ddc805a248df000566856340036080011b03cba880a6877d1c002608000b5895400801c08014cb00250880bc0801ba7000bf08016141fcc00020800ac11aeca08124080149f001578801408006f100371080580834897000300801a4e7cc4002203e5c80008b29af80022080e9d700720c80060800f1722954880020af7cc001c082e1a10000b480620352a8000c08000ad080021d030f710016080d247000324802a082f43d000330800e080052f00448c803c,
  0x3f8e1c000408001b10df8248042080143b00ee80800c0802e0700223880d208085e1001c5c80fc0810e1f004bfc801e08090df0001b0806608029c3004fd480245632a40026090e0d90000108028080025910a6a0800e08028030352cc80160a858800080804ac50046d8800a0804f07000f9c802406c45c0042664b18000608001c90f7fbc803e0800e1d0219e0800a08c364003c027dd40024087465700017480b4081c4a100009c807808041ef001bb4809c03bebc03563d1e3002e62180f400cc082cea3000054803c02db1c00a4644d340048084f6df000064800c03871c002a0c4e700012080616f0002a4802a062258004e047564003c082a5b30009dc80dc0802cdb05ae64808c989e0c003032c774002808003fd194f4c800887e6240022080049d008cd080c81726000024020638000c0c94a0001c03ac98000206160c001e,
  0x8046810211a8805408003d708004fd00d2810078123fd0001e080046904e47c803c0800257036e7480120803bd1004f8880040b835000421696bc003e3cf830004c08008531279c880180800a49009108804808015110067f88012082bf810002dc80060387d800060804fbb001a4c80620bf5280244180000d55563080800800679011ad080a0147f300188080030166628080fa080d23500048c803c08022f703a37480a208004e100fab0801408001153e09c8802e080094d00c06c8026087eefb000100802a08037f7000adc801c08024430a5b64802a08007ed00e2e0803e2a575c032a0805abb0017f08006060bcc000a08003d1085d7080662b221c001802b2e4002c0801445002204805a080064106ea3886008be17801262eea84001e087fb290000208046a38ffc00020800a6700f4108016080f25f00207c80120a97400030083e25d000420804852a49000140800d4f0c6ae8800c0800b1b003fb08042,
  0x8006ad00409c803055bc4400102ff04c00060801e2b0057a8800e080346306aad4802208140170023e8802a0a9ca4003e0802e93001ef8802e080031300816c80a407292c006a081a70d000570815e236e1c0018b47dfc02563f72a803fc02904000149f3aa80078080142f16cf88803c08011a101a450803008000fb03de7080be080023303221480ce08008c3007658801c08000350ae90080aa081cedd000734802a3e69d80010aafe38003003fee8004208016d900ea3c808c02a424000a08002b300b4d8801e34647c00600800edb0031ec807a0802fdb001e98801e0b6674004237a5d800c407e9900012080004f03fccc80ec0806fe900ab44802408047c3000ae4821c080047f00a004803c0805d050270f4833a01b0a8002a0809da9007794804408000c505c65c8016080006d0ea78081820800c0b0015dc814a0a093b3000008814a0800a13042ac48004080041907734c8092,
  0x80047f00a1a081da080315d02465480740a5fbc00060801fb50085e8804eb3b48c0042558b180004406650001811b9e000f8080032904ed908270080a7ed00a330811810fda000f80800599191410802416031800460c12cc00020800a938f0b888034d93dd000380875587000040801809b9a19000010806a17384400180747e400f608086410008a080560813f550000ec8004024b7c000c08005e70d52dc802a0808491000a80801409e6eef00000880a23973540058080090702f3c4809258ed40011208035d502346c826a082c89f0004388062081e0c500043481302dcdec02d21625800042080183700bfcc8090196e74000a196728003603e61c005c08000650a1be4805208008bd479100808c0800779006d48801208005b301b724801c08004d51b74c4802a08002d715a60880680d56f800180806857022918804208001a500908c809c080238302eedc803c,
  0x86791f00011880220800d690174fc801208000c708001a317eb3100480807b37002dc08024107a480032080e8bd0003d4808e08001c1110ad88026080074500501482500af0bc00782120ac00d408009fd1c6edc81662a7278009e080045d021944801608008dd0108c0801a6d2e5c000408000bf08001f7033e950026604028003a0809a4f0005ac8042080040784dec0801203e7e400481374e40008082e25b00016c805208014d501e5e8804e05be9c0030075e040014080550701507c802a0b8fa000700802ba3025b00800e112aa400c41bf5dc0134b93774002408001f308c114802a08040a3001b088004a77870010818abc000140800223014a58802a0800a6100e90c80223b8c8002900399e0003a0fb2ec019eb7b2b00020088b50000608080f5001b1c8034120bf4004408022210064b480467a6598002612e3a40034080076d00e9ac80ea,
  0x2efe80280080e3750001c8840e08000ef010eb4800e080051b00ee00801e4650a40010088e7f500003c80bc02be640136080006b5253c0802a08015290024548002080013908001610571a9000a09c27c00242499fc003eb290d00012080f661000d04800c0ca42c001201c27000420308ec003c080055d16cdcc8036080045d02a578804803d108000a086f9fd00003c80620e0020007c04c7b800386a3c78001602b584006e8e5fd001e0be97900090051370004016f1d000ea08004695cc4b481a0a5beac03041d1ce402000800eb103158c804c0808e79000d8c8020080914f0071848016042e10007e01a93400060800977010188800802d1d80006080169f000a6c802e0818d5b000cf08006084ffdf00003c8014080015103238480c62b2fb000820804d810007ec81642b033c02580800b5d0832cc803a1056c00044,
  0x5e13a000421e42fc00120800a5701e19880d808d25800b40809af70077a0800233287c002a08308b900068880300840c1f0002a8804e0805c390008248016080f8770005a08032080022d008a5c806c5336840018080095f06b534806a1835a000840876f2b00007881ac080038f08f800800a149c4c00e006c1cc043005cfdc0230089204003a0905feb000048800642db24002c3e24ec004207c0d0001008024670ddf70802c0c2048002a7e476c0004045e04000601fb30000268062c004608b971d00006080780f2f10008c08062ff002818804c08004e1011400813820eb30000e08046090155fc800a0802d43079020801203e0ac00080805c1d01f66c807008023bf0d11fc8026080095900a0008058092d9d90000308014068cc80036080021d69262c80968333900016080016f08001af00dd1d001408055790004fc802408371c500006480de,
  0xca506c000e08005a704c1188022080041902105480242526e4001a08254e90000c88034096d500026cb55ac00402cf5bc001294c38000060815907000324800e0caa98000611422c002e08000ef018810808c0816cdf002038803a16ba14009c080094900410481380800c5f0401dc821c4ff074024e32d81800cc0804a4501213080760a889401e80247fc01660801d99016548802a080653f00740480020788f0000611a884000a08030d1001050804a1ac7c40028080366103e3ac8026080229d023d20800ca1976800120802add0010cc807c0804d290002f4802608ee2000ee08000d303690c81ce22a1d80012180d44002c022a14003c19753c055608019cf0010688014315920004008007bb048ae0808a21db240008080258d00ccec80220800d014c2a68800608004bdc7a484808a0800c0b009078800e053bcc002e,
  0x801de10691b88028084217f000078802a080028d00fe1c806c10c32c000208036af0754a8802a080205f026234801e08001b702aae88004080453100b340803c080eb010002b88020080008b01d0d8808e087ff4300015c807a3797d8006a08afc750000b482342c38d4023601adb0004610890c0032080803f00082080965f6b94000a4e58e0001e0681b4005c035bfc003a080088300dbd8807a042b5c005808001e7022254800e2bcc7800100802267006018801e082dd910006cc800e0800a970ff8808040082ea5f000300805c08000c101b4b8800c080f223001d3080100801a93001350803e0800dff00611c8052080b311000810804204625400067b16e00060085eac50001e0807a080e79100028c815a0809401010848802008004cd00a3e880ae080ad81002a7482880803b9b0006148174080065503e8f481500a59ec007601e5b8006e03c14c002864df4c006008777e90000cc809c,
  0x8042c500d20c804402d374003428dc340120083e39f00005480120800b570960f0800c08001cf03f0d880a8c0e838005413e4e000080d2130007e28a54c001e08974f30000b880c408001e7055770801a09417400220fa21800780801e8f00847881760800cb937192c8018080062ba7e594803a08002650e9688806c02afc000a404fd38004243901c001644c3e8023c2af95001de2230bc01ce02008800205764b80024080235301bcb0809a0850a5b00009c804421337c0010080374501059c8084080368f003714807a080241700693880300801565006f688016080005308002870f150d005008005a7004ec480340c94d400300806ff500321c8038080026900b3e4800c10f57c00580b9dcc026cb609ec002a0800c61009740804805c4d001860800fa151c89c81ea08005bf0050d083da31a594001003bf040024cc2e8c006e,
  0x5e14c00241dd234000808010a500195480fca18cac00be039a6802a208006a1206b7c80220284a0004e08003f102e3ec806208031a90142008042297cec00121c90280076080889100021c808a01fbd80056becd9c006cb6b054001c05f3ac00f0091e68100003c835608002cf02f5908088080001108000136aa4014002080004703e8248016080d12d0058b0806808003f100b50080180800eed0f337080280800059080006bbb428100480819ab7000090816454b438019c0933d5700003080b629f26400040800eb91a328c80900809b7701005c80140b0b34005a080823300148080ac08b81c9000018801a542e3c002a0837b730004a0801cbc95f80036080721700a2b4803801d45c00b2313b18000208002dd0055dc848a0800d8127a590834a081244f000d1c8046080258d0043b0803808000ef0165808012080326301cc9c800c08032f900ef24801c084f40b0000e4800e8004100016,
  0x8066310011f0800408010f30c2b68806e090f33700002c81240800f59001fd4801e4457b800600a4ad80030080026500f3d8803c080024b113250800612272400900a8dfd100000c823c04426402c40810ab900022c806a0801e4f11d570803008001f70154b08008080144d06f0e0804612bc7c00080800209032944800c080487900bc84801c0801615000b4c803804c5940036081b133000148806455f11001be08003b3009d0c81ea0802ab9018e4080243d3b78006206220c007c02aa14001a08001f3009aa8802808000970510d8801a080013308001c901378d012a080d715000bd080b60800a93006104800408026c90a742480860817d490000d08010080155f007f50800c0803b1100052880840809cbb00021080aa0800515003664801c71ab4c005a08000490a27b0801e080082103cce482ba080f8f900010080ca08004fd3c42548044728a8c001e01d168004c08007d3d5ae908018080039711b1a08060028ce00036,
  0xe75c40024080078d00c264802408453bf00003c80788eedec028230c5b8001e093668500000c80201840b4008208039bb0030788042080b9930017348062094145b000020806608024d700fa3c805e19c368004e2f481c0002080049dc64888807e216e5c001c8727fc0128608734007208018b3004eb083b808000494439a08008080028d6799108004080166f0013088060544e48002c0800281119030812a44675400842eff440008080016f00d64c8018510c8c00460800b8d0015a8800e8dbe2400480807eb90003ac801608050ef01a9d080b608bd5400c4080648d005c1c826a09da21100001880b60800fb507c0248112047cb8006208064930003c48132082033b0001f0819e184fe400121422100130164df0008c0b0938003c080a9a3005c6080821c29540032080083389d2d8801e08476770002b48010d4c574000804858c001e,
  0x2887001540800fd30f4a88859408011ef1bbf408074083daad000278804630e8a400680804faf0007cc801608000e50707108026085d1bd000214800603e998001808006072e13088016080292302d8ac804a050fa8001008000a708006fd02c71900125f85cc005c1016840018bbdb840024080d8d70065a4806c4e90a400280801d3f00699c809008008bd0a7dcc800804eb9c002208534310001c880360800125019fbc800e51241001b078f2f000e42a64e8006608188330025fc815405880c00f8081397b003c3480300800665004f9c807217bea0006c080020b021cb8815004bd8801aa080074b007cb4806434b7ec00300801e89000a5c801e0d275000440f55280034044580005009a8a000340801c2d0abac8803c080004708000597b00010042c1c17c0002080c80300026880a018ece800300801d230160f880300803fad044328805a08012470013a4812c,
  0x144970002a21e4ec01861e9f5000280803121036a20800c080c58001e100002f080017f04d0c50014024f440022080013907d76080380831f3900017080040f4ae8004808ee18005408004bd090f9080c20b7c71b000004824a080153d00145880361000071649c44800e07ecd0001010b2d0003c828df8005c081380005803a3b0007217bbfc000c080128f00d40480560803d79004b2881cc08004090d3d10836e083f92300004481380288340016080470f0006d8809e02cac40066080887b004d5080100801b4f01731080cc282ac80074435250007808001010ad3808078080055717f170800c27e638001808002e70055188004080004708000495d594100540807fcd0002b8804808004070047e880320802d0700055c805401bfac002e1d17e0001808016db0536d080360800a49007b9c800803361c003046e97400103d51d400361d6b08023c,
  0x8001850d0860803e0564f4002202b620003e02d62c008e0376f8003008002870b524880800aff88000a0b8a7c002c080088388fa3c80d20800bdd0032d88012bd27d4009640b988002a08066e3017b54805804572c00a808020c315060c8036080015b044dd8817a08144e90001a48020080e4170001fc855c0523ec00bc0800d81001f4c803c1175d4000cccb044002806cc6c0038c06fd4000a080064d02db40800cc45648004e08000df015aa480140ffb540052080020900f24080a206b94c006c5b2cfc007e0800b47004878804a5743b4001e067dc8000c08002f90a6640800608147910009748036054188009608021f5001ccc80180f5f5c003c3de21402320804fb700e790803c08000111afce8806c08038b701adc0800e093323700003480d804dca4028e0800c6101986880100800427399eb880a408074dd0001f08030,
  0x8005db5d1f44809801e3ec00a873772c00d26ebbe001560c7c24002208069e3001290812e2b271c000a08001010f2d0081ee080b0fb0001ac80180800089021224803c0800283080030100860d0054085493500025c804608008510151c880aa082e4b1000274802808001371484ac80a20a0c20000801c490016608005950fdc8c810208003fd03e880815608001750152ac803e085211d0001d880281961b8000208002f5a6a6a480a82da054000ad59420008a3f483c00481f9b3c001a02d7d80004025a400062080181d00a33480540e2e5c007c08011f50c43d480180a2d74003e0800aed0d7ab080a808762c500002080a601ca6400540800aab00174c8056080016f06ddc080d605ab1c00960c8598004408009c73435a0803a3400ec019486b5d403f401bda40036d019d000320801231039bec802a4b89a80066d0bfdc0046,
  0x8000ef016e1881100813607000458801e4b7384021008015f700382c80e4869bcc009c39fe8c000a1d85d800061b1fd400181c4c0400ea08002a5088cf880a2080748d00e04c80e008007c370c244800a03fbd0006008001eb08002ab02b2f1003621fa8c0126080d34b00037882962ad56400f008004cfb0c49481a204e618001e02a474000e0800b110da45080ee08001611ed41c80620880d0000408001b7016818800c020a90001e08003710049ec803208005277bc6d0807e2914f4001256d910016006a590010e0820d710000b4800e08013ed01827880040803700048544f2000201d2f6000780a8af000300c46d0029268dc84018c0809a9d00051c803225e190001874d70000341888c8006880f798008204b2ac008c3cafc40040c2f2d4003c0905f40014046e040004,
  0x1c02c009608035330414c0802a0800b6506a89c8050026174001810955c006a0800e5d0016f8806c1610d0009608134d70000e4803c080009d14ab94803e27d990000a0808b9300210c8200150b2401b00da704007c0806d93000b3480660801c190133f88018080008b01e1f880569e794c005e080006703bb80807e08001c102d03c80483a086c00082975d40034080010d0227c48008064514001e0800d81008ed0813e12529c002408017f500308c8018081898b001c0480600805c2901720480105f373c00a23fa008065408a885d00009080b408088cf00526880440800a75003e80804ea02af400f408007c91a38ec8042080080f044628801e080204d0006e4809808071fb00553c80540803b2300088c8010a0538400d2080a349000d20802608038210587d4807e0800b650027f880240802f750046f0802208001f30800469009e4d002608005bf0041808006dcf43c00100807f610088d48006,
  0x87e144003008197b100026c802a12cd1000c6113b7c005409c614000a08038d50014b8801e1aa1d400300800c950713ac81ec0801da7001cec814401f5b405c4c8fea4001a258190003403e0e800200800821122f188024080118100b4a080040802077002b38802626d38c0024048254000c173aa4000c3ebae4000c080082701b05c8022080f847002088800c080004f2ef860801e080041900af148078081b3830001a4807a0c3e80000a02e77c00ce08014211115f08018043820007e1c8d54013c08008e100b06480da2189480442080259f00447c8080080077922072c80ca080089f00a260830e5a41bc002408009ef011594803008001b108001c900de4d00060d559000220801bbf001b54802a08002cf00acf88008117ec8001801d2e8002a7cff0c000a08007db130cb080181ce9600002198e44000a0835cc5000078804e,
  0x2ce6c0036081466b00305880060b5f6c00465d7cb0003e08008530084bc8064080002b08002690635c501920356e804ee08054fd0034cc819e98f690000636475c001208001850131808058080236b001590803001a490001a240e74005a0802b4f000fb880dc1307d000a8181f80000208146c5002dd4802807193400140800989bf56fc806ab58e7000120801051000fcc800295e7c8006c08090230005b08018125e000094046de8003608192b50000cc8026093a99b000020801c0808ca700151880020547c4001008005e70dc1ac808c03115c00160804c0100168082de187f9c040c352dac01340e74e400169b6bf8000e08009f59cb6cc8082080e045001848804a0844fbf0000948024080729b018f3480c42793cc0030080326b00066c801808101a5000444806616cf68001a08fd4fb00001480640941c4003e08002410800347006d41001e,
  0x800161084f4080b208009d930e5bc81d6295090001208049df009be48180080d4401600cc05400900800281010884802a0ce568002608002d702b5a4808e1095f00168080164f011760819e0e43fc01201f5804002a08006f10034b0800808016f7002a40803c347d68003c04241000700801db303d47080120555e4007e0800f25034c50801a03bd64001e08009255b3be080240583b800720e5994001c08000e508003fb01d58d0444360abc01500800f4f5a5e748012080010d080031304bc910006b8ec9c004a08000fb2104f0805a080036d07befc802a08023e3019bb880307e80f8001e220924000c08145d9000d84801c080017501a4cc81fe050ee001740814a2b000258803e0801d890f0ea4804c4f919400847e7c8c000e0adc80006008196210008c0800c08035b70007e8801c080187f001950800208006530298ac80661ca4e0003017bcc00006,
  0x8000d318031880420866f4d0000b4804e0802bbd0080b88084133bc00170a35e60016e0cac7c00280cc4740054080a07500e2148054643fa4000608009070a5a6880382bf9d801e4080b3030002a0801808008ad3081f080500802755067990803016477000d008038c5000b7080c8080134f07b440805e080443b004cd4814a08001cf02649080060808b0d0020ac80500d2e440040080c7670066b4809e08006bb014bb8807008005cb06a008802a08221db0000848008229f7c00781b22fc011e0815f85000858826c081a6b90002c0814208069d3011b5c80020d5fc80070ca76e8000809bd35d000008808225b06c00080800e2f71e59480042c895c002608015d70027a0804808003e5004f9080b8080004908000651f7821007408002f904461883dc08086ef0087c08032463a6c000a08041ab026358804808431c900013880380800509006298806408000712e77008008087db0f000070800c0b0d38000c,
  0x3e3fc008a084535f0001188064080025700c8a080020819d590001e480100802afb00bcc4807401e79c02440800071026ed480c2080098f01f5988010080943f003708801e080bdb300071480540230f40032080050b006fa0802a0803703024e8c8022080018525b828813e0802ddf0b06dc807a06f5f8012a0800edb0d431c836220bf000060082491f000ac08024080103d003e08801852ce68000608007ed42c4e48022067f0800440d957000160ebe3c004208003b30083408072058254004208241310000788084080a6e7002eb080260802c0f0054c4805a038f9000820a2d8c024208018e5002098808496014002d00267a000220efbec006c0dce3c00140487fc00700801bef017f7c8006080059500a230803e0802635007fac80300801051001c0c802ab41840000a08024f70020dc803208000df014e78803408006110e68e08012037cd400060808e01001fb08024,
  0x40d818019e2cd854007e04ade00046080143b38334c801e08210b9000948802a0803cc7001644802008034010147f48154080b33f0001d4815026330400b6080d50d005a50803a03324c002c080003d08005cb04b6bd001c18aac400540be404015e0801c090183688418039c48000c08003a90409e080920803761038af4801208023c9027b48805e08016e500546c808a0801025011d78808a093256900000c802094b6dc000c3c2384001c08025f7000b7c8068dd3174018c059aec0064033b940174066f0c00300842a6900003c800c0805ced0105b48032080cc230008b080780803ba5017b008006083670f00010c801608003fb005b68804a02d94400240800fad00466480b2080044f425358831a08009a905488c803401d10c036c080501d009d4480501dbfb4003a08002a501c800801a080977f003d64801e08044a5000f108030080aac5000bb0802e08014b1024084802a100000b57fa808002,
  0x816e070000b0801c1914a800560800b6501e61480f6155e60002455494800340800503085710802408029690017b880061489ec000e08031c30006808034080013dcb7f7880a2080a3a9000c0c82363669e801ea08179e1000894805c0f823c005e14c6a002fc20e9d800160516e4000e2133200028194670005008002e3082030804c08001af116d18806cae0780003c080f499000318801808008dd02a9d8806e031964017e0811eff0006008012c8ce1400600a296c00022883b8004e080074500febc803c080c2e30001e4802a8950d000961f5ff400d6080a135007b1880322c690c0132080008b032d70815408114010009d880f80807d1d00413881305084b8018814d3e800040fcc00005a08072c70070d4802c0881dcf00004480940803d43000ce480320800c2f085ef8800a1d7414002a08000130c57008038086faa5000110803c,
  0x806ef901eff88046a3743c007a080006511b7c880040800c2f02f0a0801809a230001808013452cb6808026022de400303855ec001e0910b800100b48b80042088546b00003c80c6080006d080008991c6f9000e05bf6c001e84a51000dc090e2803e610c1ec0336080010f045aa0803a0800f290201848030081000f00036c800c080009d335784800c080928d00152480a808002330af8fc80321477d8005419e94000300801ab90008e0801e0804f6d009c34803402841c000608008270040b0806e0b58c40022080028702499080060482c4002a0800623004cb080020804255007ed480a008007e100228c807e08002a5284d30802c175708003a21aadc025a080346d003bf0839cd01f6800600822e7900006880401749a8004204449c001e0800a8500775880bc0cd540001cc49758000e3c626c00820809c67000888802c04db100150,
  0x8007dbc08d6c815cb85c9c003e03e95000c61a90840052080019100c0c080c2080872f00104c800c09b922700001480408af3fc0042021660003c031308000e082c3e30000ac80060800167080049d026201002a34bd9c003a08005cb0193988014053e3000180800d3d0122e08100080010f017160821c080006708003b903dba90188080264b0bf4f8821008ac280190d10808004808008713e95f8800c1d9af000ae02d11400564fe388007c755bb000a2080024101442480a208062dd01657880380800ab50066c8802a08a82c001e047b5800120c0c340028b4915c00860326c8001c0805261009c90805a083f97300003c8002466e680010080a53b00db4880060dd454000e74c71000f003bdb003e22a120c021001fa0401b20be4f8004e0800f0721c47c800c05c5f401b60807925019568800a02e1c40056,
  0xe406c00660800469009ab08048cb6fa0029c080378d000b18837e0207a400100950c40036080193126c520803601f2e4003808002b35722948004037464004a506b88000a07ff740012964a10000858f22001fe085293700003481d808024af007314811c0800d0300515c80221a53680002080059900ebb481480800557034584802008024f7073dd4800a08003732c8cb080320806785005fb48028082a23500065482ac0800757105ec48090080013306f2c4818604822800060800a49029b8c800eb34e5000180806a87001dc0803a080ff8f00047480200a9414004e190ff0001c085ff8008c0f2c20003603ecbc003a08001fd07b0c0800e0807e2b004a44802813302c009e02cf98004e080510b00187480b80802a1d0005ac815819c20403ca0800f07001a588192053f3400682ec4740090031dfc002e14ee18005a,
  0x2827c000820800277009f0c801a08069c501b8c880a80853735000188800c08598ed0000a08046269e2c005408011a5001bb48006d0bba0001e080006b0499bc8084081e1c01980800dcd003ffc82d808004932a6adc822008034550010448006080a4b90001b0800c08002d7814bd88036b352fc00140893fb300011c80040cff9c000208009e306bb488058573048002008003ad003d18805a08022b7005a8c8058a6302c002a0802bfd0c5c108026080448300194c82e80800bb70af78c801c080103d0666fc801437193c0090174f4c0046027f48001e071c7c0222080065b709248805c644b30032a52ca6c00340800053080025f0778a5007408008c30041b480760800c83055da08006574e0c00540801675008724801a0812b3b002798801e080041b2e597c805e08026b30009c0803c0594d8007a11f9cc001608005d15010d8801a23ba9c00240e4bbc002e08009a9083c70808a,
  0x59ff8007c080221b0333f0800c11a4c800120238bc01e0022a7c03c60800db70033a880320843440018080051b002e0c8012080672700a73080180800dab022e4080280800d850705f080080807cd500886080060805e850078c480f64daab800220800257927cfc8014080224f0cb29c807017ff3400f826e1e4014e08085d5010650805a05a1ec008a080346908c2f88032081aff50009c480b208002ef3ceb8080200822dc3000140801e67ed3c0054160604002408042c500152c80280800779008214800c08015d7003834806208004cd002eb88012080a3490003c4807809e53c009c81b1340132080215b001fb88216080064d00cf7481c8129c74002208002c50d49e8807208029a1000864800c0809c2b000294801e080009708000a717e8010096081156f0001a4806208065390005b0800a0801039377c94807e34830000ae27cd8c0002080004908007c3049a21002abca97401ce259e100078,
  0x800e9b00e268803c08004c109b550803e0224e400420e62900040080035b0346b08026080031d0800427012c6500460800265080028d00a48900862e46e4001cb0b02c0002080059f020150802208ef149000024801a0802c09003e48801c080010d01a7008042080846500389480d20955561000018803e080279d00312482b21c40080054590630009c0929c8005a080035b0a148c80160c0df8000c08006418038e080ba080095912ca8c80da082155d001228841a0804a41002a8c80a015827400181eb6ac00322101d000067e5794001002202c0032370d600012052d440016080228501c53080420bacfc003009b454000c1cba7400186bb0ec0018084453100006c807e080025708003d70095e900b4080007108004cd0336f10398c47260004608001b117cd248008069b74002808121eb000624801a080028302140080700800fa3188ee08020040220007680e3140026,
  0x800c1105f6c0801e080900d000e8c804208000533c6100801008045ad04ea208062080285b0043dc800c08009a9070bd480ca08000e909fff080240a204800320b68c4001808029f3064c8480700802f4b000c2480385e07cc00ca08001f308003b9029a31006628d49c009c080052f0176c4801e2a6cf0000e119084005e08005292ce338827c888ae00104070ec802e0080276b0eb84880800461a8004c080048b275f40804e08010913a1c4c800801e85c001208013df0321b0800c080098f06b0a8802a080585b00bf8c803a08000df0de210800208007b503fb84807855b44c01a471b564017a08000a7125660806c0800bb700dc588066079a54001e0656800004084f2df00013880182a2688002408005d52aa2008030087491d0000608002080fd9f0000f4801c5ed12400380801073000d9480a00800469023ebc802a08630670001e0845830d2b000709b8fb00182080135732e0c48082,
  0x80062b1e88d08010049c50003c080276d000bb880540800b891966b0800e08008f50071b48150080a76500a2d4804e0800e1d0027288012039f4402aa4869c0000609cd40700000c8626080064701b998806681c704000a344bc80014080006b0800529029061008a041ffc002e080d171005e508036080017f493b5480380803659002bcc8022591ab00008080032b06eb40801845cbf00022080b4c1004cec80240803c6b01c1dc801e0857e8001e7862dc005408000f108880c802a0801c8b038a908044197348000c0869383000230800408061390054188080ad98b8001c0800089bc7a50806650d5040038035234006401eedc00480a0e2400022066a8001c8dd1a0008a147b1c00180d6aac004e080028727a380804808005a73f0510806c080007f03c8e8819a3c97f401f6203778052e06c03c001e0800293018d20801a3b2ebc0036,
  0x6c12c002a318e8800240800095080023b01df11001408074b70003e8804e0800305b14ebc801008011150ac2fc80f60963c0005c08045f5000bc882580ac348006a08002513af5b481440805c1d007be4805a39b148001a084d2b70001ac80600b42cc009c05470402ee1deac001740ab50c7000008809c08003fb99ca6080040a8af80042080158f13236c80421b0ab0003808178d5000320800a03cfb4006808043e10003ec8010080011b04a04c800ec8288000fa080022d027e4c829008032e9017b4c801203f4b80040080b6e1000dc88030084ead500007880840800449080092b003961008c08405b9000448802e08005bf06cdbc805408008cb0043148012080ea6d001c2080080800923d4b49080640a0a5800f00801247003d3883de42a6d400de0801633002670800892c7e000360828313000074807e02b41800187628f800340800fb30ffa20808c08097c30073e880064bd6240036,
  0x2ccd4004e1676e0000ccf5498001e0802275001b4c8036080483101d620817e08006b9044cdc823cc8c76400660800a6101a660841a080594b0003bc800a096d38001402e0300042020c74002a08000c108003b901748900e2082b87100027c807a080109326d4a08028100001d3a11f0803e068ad4004686ca78001e082a64f00081c8048080058f02e01480180867505000084801a080010d080077300fae900220803a8700180c805a080010f08001b7032221002a05904c006207f2e800646faf80007e080008b01c71c800602aaf800501d8e6802aa03ec3400ec0386fc00400800d0f411774802408002690ce97c800c080124101011c804e072210000617ae3400a401f4fc0016080042501aa90806610337401684ce09c024216bd9000a808039cd06ac4080100801f01000ba08024080760f000348800e0aa894006408019b5004cbc80320819f5b000c5080b2,
  0x8004b12575d8801628c53c000c080732b00e79c804e03ec28006e22f6f4002e08003350a0e90811008308a700005080a0080035f7698f0812e0a2b540024083d5970000ec80067c8400003a3d3d7c0020a8aed4001e080501b000430800ac6d6ec0050080044900aa9c802e08001991f0e00806c080008b087a98802008d039100002880360807b5f00052482d4080033d04faf4823402e68c009803697c001e0800329004d00801c0802773002e988012065c340002032de0001c36d69800a2080657d00599484262f69e8004a07c4bc00100801a11012894801a47ba30001e09d4185000014803a0802203000e40800e0862c1b00002c80240803a5b059374802217c8c8002460e250000c1a93e800320824727000e7480120903355000010802a080f35b000104801263ec6800de080692900c0948054026e7c002e0830b8700007880c0080044f006b28803e,
  0x8001154569c0803001d9a0000c73d5f8001239b6040008c5cbdc0012083b0d100011080660bbd8c01fc227b740054223adc00120800397a53de0801e080241907b624801e151f0800148203c000e41b0128000408005d50049b080020800f4314f39c800a081eb5d0001c8801a0802b990030ac8058080729b0022bc80ec080035901a32c84f609252f3000030808c12f328001c0826c8f000c6080060804ea1009b7c808c08027c10005e4801608000ef02ad50809e389f0c0202080142f006c30817008719000280800da3076f20805a084dbc300003c8032080079d0197f8800408000fb15b700806808030ef002e108018080014b01c40080160804be901e69c803c01b4ec000808174a90001b480241940e4000c0800329010c0c80be56cf70003e23b5c4008a081d9ff000fa0823e08025e101ee6482400801343005c948080020074000408015670185ac80c80bf00c0012,
  0x1df40001e0800853005b74801208033c1001da0800c083e7e90000a88006039774003067584c0020080252700076c807c08000b508004a3017cf500d20818aff000a80822e61c104015601c338000e0800fad5aa23480180806f530044cc807e0801ec1039650804639e85c0096080763f0012d88078026f5804ca080059f0189f480062549c80018815a98001008001bb345648801e080017f080019107fbfd006290afa800520800035080004f04d79d000c09267c0014092eb5500003480123baa10004808093e5005800808a097a6d10000148046031ce0003c01b468000210cd5c002a0801ca300251080040800e1d0bc898802a0800a75007fbc805c081be690018d4803a080000d1405c8802c0800eed2bbe30808a086083b000034801e4d2fa00078096f3f7000010823208001a3464ab4801408127a3000574805e02d3a8003608002ef0110ac825a3dfef8037801da58005240b8f4005a,
  0x3e6bf800240801e4f0c20a080027ce32c015c0800ab507421c847408011d102762c800437320c00c6130d58000c5bcef0006608010f3007554801e121f6800080800581004328801c01f2c00026080163d00d99c803c08068d7010744804608018b9052470800c029b080066080659300a5cc802416a7cc00382f794c0078080010f0b93b48036080016f2b0d78808e08a1a5f00003c802a0d2018001e08022850104ac8030020f1c002a080c5fb003e8880c608010c1031efc80de7d049000da080014b01958c8450080292301c7cc805a0802f6f006028806408000c104728080060800581006504806c087d9d7000054800c02414401a66a0d48008432bcd0004e9c56d4000608006ad06bc088034ca3aa000b47f1c280054080035918027080140803e8101a46880b4037180004008013f9156c008014080551b0022b8800a0804ad500429c803618fe88000c,
  0xb1f58005e02517c027e080079dc2da4080fa184ca40308111eb4006a035bf8007e083c9230003fc804408020c503691c80ea080132d00a4308028081b9530000c0803c08001370800185039f4900063d7fdc005a08346f30004688066088194007a147038005a10a4a4006c035c3c00464f1550003c10000fb3ec5388032091fc81000014801208768e90000b080400801f39004350806c0802a9d000bb8806e080135d26b394806c0801bbf003d9485f2080101f0102c080200800ffd023e0080580802777004dd0800c08694e100019880600613f8001e080153700822c800221e3c8002a5c6fbc001c088c5c016a0a841dd00000880583d74a8001408000e50800653017c01005844e2300050cc88d00036353084001620db58006203068c0006219f880046081698d000b948164080149f001d5c806c860864004e08003f1003e808022086fdeb000114808a,
  0x1dc280042080c5750045b480240802065000b7c805408007c310afdc806814975c0016080110b2221f8801e08002a522acf480b43800003ccb21c8062088dbff0000e0800a08001b708003d10234e50020080042701c0fc8012080610f002038802448c3a0009c080006b025aa8800a20001c001813aff4007e0801183001608813e0873dfb00002480c23eafb8000c0ebf10005a080016103469c80540802ce30071ec8268bd32f405960816c91002908803c0812761001300801c0200e8004808002e3080059500fa390054082110002c317818000608ffec002208008a5001b48800608091c100ac2c805608033790030d0803608001d302cec48016080041b414fd88054084db150001b080120da93400740b2f2400601cb9f400180ece9c009a12edc00066b99cac00084a44ac00280800aab00957c8012023af0000c475a880098098228003c080160f003170809c,
  0x74f7c00480810f19001a1c809e08121d500163080540aec2ad0000088046022a1c001e0800293080066500d1a100a8082393b00045080a832fa00037804aaf0001e098d5400200800cf100940c803a08011a52602208056080071f002adc800608059030003e880766af5e4006830fff40042080015109e93880600800e27001da8802408081c70006e080160803e0500c894806608d716b00001880c806f93800b201ba5c02f62686a80004080058f3a89c0808050ef4000d84d6e1000340419880030180a68001e0800af3004bcc801e0800bcf84dd10800e08009fd00653c801e076648001e1a44cc004c080a855003b7c807808007d300483c806e0330f8000c081ff01000140804e03100c002e332b68004a08009a90151f480460ffb8800e66f5da4046208013eb00345880220b022c0042652110005a08000a707031480084048e4000a,
  0x80a5a30006c8815c0800eef0071808006080510d00eb4c8010081c7390018fc8018600864000c08000a334b624800e08004b105c570800a04e06c001208001eb1fa02880662247e400060800d853988208030065280010408e241b00006880460674ac00920618f804785bdfb8001401c2b0000a1342bc00060803eef00147080060800293009a74800208005c90daf808058063e70004408012d105ec888010080087100a0388006080f667001dc4800897c43c004c08000f102e044800608003a911569880aa0aebb4005a0800ec300fe60803c080078bbd7658805808001c98cbde880b44581f0024e0800d2d01c3c480fc080266900152c80a006291c001233feb800200800a97007378804608039a10085d480360395a0007e02d834004a080f5510033108090077110019e11fe94025608000970a9308801e0c222c00260c5380002808001cf282c30802a,
  0x19c0540046aae338004a08003d171e9e4801808016e1000a04808843c014027c2fd39c010408006f712142c8202080460900057080aa08056d50004cc80d83197d4003a112488003033af68007253d03c01080800bdd205284816ab9eb50003a0806c910007d4801424832c00183b58d4004c08003b908005d100749500060802861000720801a02c164000c08010b1093efc803008044bf0038cc800c0822df900011c80600327dc00340f4d1c003e3ff9c80028161088008c070ff00238080061f0032a08048087f1e700009081a6080538f00040c80ee08034c90298c8808c875d10000c3701a8007201bbbc000c082ab8f000064802a01e2780070080bd6b000d08802408016af00294082300815073000320807808346c90002308028bf9be0000c09909f9000018801408059e90298a08088084784500009080240800859038a78810abc3b6c019e,
  0x7f74400160c9270000808087cb007d60800c083c9eb0001b8808a1d10ac007c0800851034a7c815c08002ab006f548018ce1eac0030551cc4051602e8a8027601a90400328effd8003c0801feb002b008042029d4c000c42482c00100802d8901c34480420bd0c000da08000c71d7df4804c038fac003208e969900001080421f92d4001c0ec934002a081d539000600801a04469c00300c02ba1000004800a08019a90257e88032080002b08000fb1c7c2501180a839c00c80801ca3021c4481ae0804207004e18806e9acd3c000c0801c9913112c8090142e1c008a5474b001b00478300040080052925d850801a082171f00007c80cc04f0f401ae080058f0065888018080012510e5888008080149f00c9b8800a7aff1c00500cfddc000a080037301e1e0800c1abde800f0081dfa5000138807401afc0008208031b102c2148074,
  0x837d1d000044800a1fb408001208064c100c15c800e1d561800e20800e710024cc81e208008330096408030621a60000a08002d701a9dc808a5ebb580020181e38000c08c7f4900002083f4516b580018911628019a022dfc000c080434f0066448046857af00002080c6eb007f9c80347c4514000e0802b6f003aa8804008f7015000018802a0800f0d010134800e09e1df500000880400cf01800260801cf9017674801c48f714005c08018c103b0ec805a15d9e80280080015b0de0a88030080535d0024a8805a022e3c000e0800943010828805208601ff00009c80783c543c005405289c0054080018d08008db00c71500080813c43000424804020502c000608003290cc2b8800201df3c00940802429113ba4808c087999900008c809a31d2e0001e021c0c004407eefc00062d7ed00174080121f0b4cf880760e3de4000c080033d0113dc8044,
  0x801e0b05d30c80061afe2000560ef97400ae141ef800640834eb900015081ee3f57c4001008028bd00341484e6080556f032fb88044080004f2d2a80803a08047c3002afc801e02b2300086080243d0302a4803a08002c51b05d0808c08019cf0197a8807c08009d9003e40808c134c68004c73659000080800f4727568080424fdf7400180bbbf6f00000480420419180006034724008e085b7f3000060802408006b90326888036196e9c0002062348000408002d71070a0809608002cf00b0dc80188b005c003209448f500002080d00800061080018507e901006635805c001401ffe4004e211010001806224000b40801e3d000ab8800a0398ac0068029aec00be57dc9802ae2bae2402b8080011b01659480ee03c3f0005408001b1044538807a0462dc00125c6bf000280802f6f0a0bc080b0080872b011b60811e5fd09c0044,
  0x80275f001234803408000ad0a650c80661710c000240801b65008a4880500a8c2800ca1cf71c001208005db006720800808edf41000010802a081eb750001f48018080038b08004eb00988d002e027e7000e0080ea19001990808801bc600036968cac004208000ad02f2b08026080076d04b874809c7e155c002e080e3d100087080b615a00c00280800a85001ddc80140804df9005d948016080390100a8008050021620000a027dec001a080130704cdd88036032b8400f60b9140065408063430030988036080055716fbec80220803c53001db880ae0207cc01400b28c40046080018d5cc70080200883039000040806a02691c005c080cb35004c4c80163774a8001ac220cc00768a0ac800143db640001008035ef008820801e0800175307f44800608003f5035b388078084ed9300034880302f8f38001a0802b4b000ca4804e086ba8002e06060c0018,
  0x82399f0002ac806c080025f0e6ea48006076c9801be080a5dd0006448054063224037e0805171015268802a080089bd11cd4800408001cf04737c800c01a70c001e074dd800840803bb70016e0807e549abc00b065d46c028e0800bdd006698805e080112d106c8c8014023374001c04f86c003208009a30025a880b20803feb0005ac80c00801b5905e2cc804e0377280014661dc00004080759d006288805050088800280801e89175878805a1bf50400060806f8f003ca8803608615dd0000e48062ae1988004086c05800966280bc003002118c0032080ad81003b48802808022b70150d8800c47e2000024084918004e0800685029c94800208027ef001928805e08001510d80fc80120bed88006208097b1004c04802a1d05a000100800923c0ff00803c080156b241ea8808608e22cb00001c801c7fdf6400621000029cda380802e087b1c05d8,
  0x9dea80078080014b036cd8801a65db6c00820334200024272ad80014084cb110000d0801c08024c5007f988030406cf8037a364a5c00ac080296501664480800800287084c7483dc07341c006607ea680062081c3ed001e04803c047a5c001008038570004d480420a6ab8002a1a81c40030080042500b70c80508d71240012ad8d5000220800d4f02febc810e082fb0d000150800c08005576eac1880140800eb103adb0805a1eb06c00120800de5021a5880300803b9b000a288004080019105f01081f40814e87000c388112cd18440446080017508001af0f8cd9017e0d7fac00141a0bf4009a0800d01001560802c0800f0b01c118800603a6f400349d96bc0066090f007000018813419f1e0001239398c00180bb6b5500000480287ae86c000c080059303b1848008bee53c000610908800400326e800aa0800b8900464c80ac,
  0x85e7b100002880b40800b6f0084d08064080fb930035e88066080e5750006b4804808043a9001ac48012080a0db0003d88122080025708004a900d7a5001e080023900c5188058080685d00859880080802719018578802e08a8455000024804e08026530a48508084472428004e0896f401382293d401d006e45c005e0694800044db33c800720803cdd027d7c8054c615f40232080e2d90016f880c801d4e802080802a83000d98813a080013d080017b0164bd001055e54c00180800923043ca480140bdeb4003a0a1c28001a08038d500f1dc803c08e1fef0000448042080739f005d3880720800463143d5c8028027bac001eb5d7a80002c1be5c00520808bff0117c080569c0a84000a08001fd85bc008104bd77780070083bbcf00007881340281500270080219700187080600811f6f0002b0806008d870d00007080d808001eb0074e0805808011050050708018080015b00c0c0801208043690005dc802a,
  0x8001cf10bc848008080102b03d904800a08007eb1006c880420f6b7c000e0800337367738804e054e0c00ac08002f920163c803c08001754c2b7c808a031e48008c25b20000820800e8700c8dc80980800acf02e2648232080cff1000a3883c00928f80018080020b0db6d8807a08001372f740c81ea0e5bf001ec080587b00dcf8803208272fb00019c8012080017f01a45080120800fa312571c800608e360004008002dd08004e100d9210018080071f009f90801a3b506c000a2d6f4800140819303000f4080281da63000660806901000474800808033a300064c805208011c305cdf08026052b14002a080e4b5004f1080583e0d6000ea1ca67c012e08161710011f0805e04079403060851a330000a880020801fd300748c8018080045d00f124801e080011ba6d10880600800a7b001c7880045d9ab00038080018d031b8080364c26ac01c204151000540812fb30009c8815a0e1a2c012e,
  0xf07ec00300253ec000615d500007e4ec264007e0801f510714a880780800065944508806881eff8003a24fb640002919270001008000a308003df0476d100bc0863a9f000238802208aefcb000024807a08000c501ac0080d808078d900587080b4157778004e080089b004a148010080323504b93c8006080007f02fb20802a25fefc000c08025cd002004801e080303700f97881080800b23a3d2c8801a580ef402f40801acf0054c4808a01acd800286072a8001e3ccb9400060803b530159608044cca258003a0801319012534801e01ebb8003005134800a2083d4ed00003c80260805395000458810e082d6430001b484960804bdf015f3080b6855364006c080f4af0009bc803a15ae78001808001a500cd38806e08013070e83c4801c21e7cc001208000d30800137061351002a08010931a202c8066080276d00099080860800b65008ac480663b85f8001c08032d10008a08042,
  0x639594002a082e3270008d0800808014b10645e0804658098c000c51000c0038080650b00044c80466b8140000c080480b0011e8809808045050008f8823e080062f0b9d24811c093c6401ec04189c025604d7c0012802999000340800067080011ba7a3790018208518005a08121930000cc805011d46400240800aa916df3c80be080035b2b94408014080366100eb7880040800b1507713080300e62500008081e049000e60803a0663cc0038066f34007208008530052e8809c19e160004603ddac00260af6f7700000881aa08004e103e7bc8034080181d2533d4806c085281d00006c803c5426640020241c2402be0800133041c00842008ee9d900004080ba080eadf0040fc802e0801cf30179d0806608c58f3000084801e5c8ba8001e134de4000608001754a4c60800e596bfc0058083bb0d00003c80120dd670003e080a88f00058c815c05bf940088,
  0x8002ef080066500b12d0040080006d07edbc802a0648c000141a19680004041670003cb4f6780006084da0700021c801408140770010548018a6cb040012094940d000010801c0804aef002328803608006fb31a6f4803255d398006c08cab00042080563900322480400847b8d00006c80d44f23440112080012501aca0802ab763e40036080166906cf608006102da4000e0800c5f1b7a188054c357700010080033502f5b08006ae70a4007a08020270a6b70805208003131b834c8036085d053000060812c01a41804dc5d90b00138080094d1dc5a08078080090505ce70804e76dcec001215577000402baaf00036098721d00000c80748c10c40028080fe1d0002ac806e090e90001014e830002c0803b5901b178809408004499d00b0801408004a3047788804e0802047002d6480046c29ac00540cc8340054081cd6f000084800808000c5080011b3ea9050070,
  0x3d7b8c002008423e5000074802408020b1000eec80160800029080002b0b8e01006011d0c000060803e4100389480800840f6d0003c4801608018c7001548802c0805827005c50802a1b4fcc00340ea5ac00d808052ab001b5480660800be907fb48816acde89c007038676c028a08031670015b0850808015830a13a0806208e868500001480581e84540060080013700d26c801a47a1a8001e09ff5d70000148022109f3800180fdd88009c2ca99000180800709438a20801a01f1cc001c081cbe30003cc802001b87400280210e4000e08021af10302880840203000022080051b0b32ec811c080078b0296b4800c05a26c0028100014b010a0480021b2528001c0805aef0014a0805a0af9ec005c5a4d2400241c68c4003402d564003c2f9acc00e0039fec0040122a84019a082395f0000688180080033b4f673883ea01e14c0078,
  0x5794f8005a08016d3001d6480080a9f54006a080029315d2008020080357b01a2c0808e0800b0329cf648032a40e400666080092fd319a4803008005ab10240c80040848a1f000114801208010c91a1558804abec76c005e27e7d800060800f7f1c38cc803008003010f96cc80080eee94001c080477d04c9d480240800fa3008acc80560800565003110803a080028102151c804808199f3000654806c904a1c00c80b9dc4018609c367500000880701cd298002a1ef324001e6cd84800304e5b38002a01ec54000c081c675000174804e0827575000120801e08002dd062784800608026c9008d788024114390003208001cd0d312c800a0800a931f1a18806808868d9000068807c021b700050099e50000619f1bc067608aa7c7000018801404883000120800c9100ebb4805a08004274a9cc8801c08183a9002100805c5e1578001c0800935001b90806806f4400046,
  0x8003cb061b84800c086b68d00002480062032680068080151f000c98803a08001b100bf7c800e080783500f4b883c6074a0401da3ea6c8004252bc8c001820284c00100800167080035b00dc15000c080006708001611dad2d00565f59f0002408023c9001c28804c0800e270022b080183bdcc0000604518c0090029a0c001206d2f00084080988700493881b657a014002009c8cc005a0484a8000408001af08001e7053401006601a5a4002c0809bbd00da8c8046175bf0001a0ed7240064080fe4100021c800e08064ab005d588040080014b7c5c48802a05c88c00320805e5700500080529882fc05760802c3901d1f080b408004a3009858804a080058f0ca1b4800a08075a1006960806e0801c0900103c8030080425500e29c80120800eb9004100804e0800a8114ca148018080c09b00130c800a08b4e3b000060814669fcf401fe081967b0008c880780cb2e800700802507028a288018,
  0x14a870027e1f108c003c08036ad0014a481b4081576700066c8134025f34036c0a8524000605b078002e080b5bb005eec802a0801c4f02c05880140806e9f009cd0800c080c49d0006588004080629b002790807208a5f4700009c80f60801a050039c08006126fe40050080394d000df4800a2bec00006e07496c002201e120000c080010708004d50251e9000e0a1c24003a0468d8009e0803259001144808408122750002d4804e02a7880090083e4dd00005882ec080041b02b0e081280806c35000650811408005db5581a8803002837802a6080038b6ad3e480280805d95007ecc804eb6aff00024080160f0444188012d37cc4014608002d70973188016,
]

theorem S0 : RSFrame.seg 52999952000000 52999952997724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504100410044144145500045054144545504555144051145104415144141145105051454155005401051554141111501505144115550105014144145151510414144144555105554544555155115555544551544505155154154504505401544155554104505150155545154055554445555505155144555514145155014514154105545505551555155055544115545111545145115455101445454115514155455554545455155555155155115505555554551150144515545041550115104154551545545554014155455505545154154545145455545555555540555555455555554545555555555555555555555155555555555555545555155555155555555555555555555555455555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999951991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52999952000000 52999953000000 52999952997724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504100410044144145500045054144545504555144051145104415144141145105051454155005401051554141111501505144115550105014144145151510414144144555105554544555155115555544551544505155154154504505401544155554104505150155545154055554445555505155144555514145155014514154105545505551555155055544115545111545145115455101445454115514155455554545455155555155155115505555554551150144515545041550115104154551545545554014155455505545154154545145455545555555540555555455555554545555555555555555555555155555555555555545555155555155555555555555555555555455555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999952 * 1000000 ≤ n → n < 52999953 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999952000000 52999951991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999952 <= b) (hhi : b < 52999953) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999952 52999953 RSData.cov b hb hlo hhi
