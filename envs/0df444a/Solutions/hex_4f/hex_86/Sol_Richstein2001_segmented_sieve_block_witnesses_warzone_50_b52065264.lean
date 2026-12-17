-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065264
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:46:48.763736+00:00
-- url     : https://prove2.me/submissions/69453f71-6dcf-48f7-8ec9-dfbca63b5a49

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065264. Every even n in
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
  0x8004091747bc803c1a23d4001a080078dd4c908802a08022b7048ae480189f45bc004020f49c00541c2774002a08010391b0858800e044e34002a080675b0002a88030081378d0004188028080a86d00d8a8803c322ec0003c0807d530008b8805408492070000608078a451d000200831b000420805e49018d1c80f40f162c005608025270386f88076178d1c00fc080065500be1480da080026b08004e1014fc1066a0802f4b001464803c081d429000834800e0800d0100da1880120637e4001c7568f40044af720400040805189009bc480060800b8d0ffde0800208001f7029aa4805e0802c9f06c4e0802c2ae00800ae124c1c00160800025080003b071f410006080013d2e3074801401ec94005419673c0030411fdc0012080003d08000950762a1005e103a94002c0801e2b00371c801e0800d1f1b04308090cc5c30000a0805c7d007554807810e84c00d20803a79000c7895a8,
  0x8054350101d0800208691fd00005c8006081a50f000340801898a9700066082efaf00012480401069d40066080062f184098804a0800c5b8271c4802801b474000608069e501a658800e08002410bcfbc8046080480100de6080300806421003600800c0852b670000a8815c080187100213080087de06000a211beac015004a99c02fe081e9670000c0842c080014b0a501880206be7c80010080011b194718800825d3680022050bec000608051f5028b78802c01d11000060801979004c0c8022346680004408015b50376b8804008006230344588042080143b00a26c80020800aabbc58d0800c080166d001688806408000e5028cb08026080977f000194802e080268f071808801a0601b4007c6cafbc002005797c0052362b38002013349800d808000bf0a40d883ea109f54038a50288001869105c4002e0313980036085fbf1000054802a0209b8002a,
  0x155d84000e0802173028748805408000430800833052f6102a60828af30000648274080b1bf00048c812802857c00229ee33800fe08064c1000e8c804c0231fc003609165af00001880440fe0b000704c1310001a04735c005e8d1500011ab94c3c00123bb54800a20bb7040038080078d0124e480220365d00062649304003a08000e5861438802608017b900258480ba080aa6b001ee8822c08022e1000d20830e0800a97084f5c800689c6680022080085d00267c8030080463300f294800808116f50036ac80220399c0001e0bc184000208009e300440080229329dc006631fdd0002008018fd0e00f0804e065e3c003c080022306782c805a2ee118001c08d0735000030800e082f8d300014c8058080049365bcec83f22eb80003227921a400440802905000c448046080017f01a388800e41f47c005e080472900165080b4080044300d428800c,
  0xcde6e401a008011ef005f14801c0813e7700105c801807fb240020292e14006a0851880020c154e8001008caf5b00001880140245c000600800f29020900800408077b3002d48801e080a4c30006b48002a44188002a080050b13562c80240802c9f0042ac804c08003b9541fec80140800a4900304c80540850dcd0000348064080031d4fa544847408005ad047bec82820802bf900960080f8080008908002411f5b910016280014000c0801ea1000d2c800c080037103abcc802ccd05bc00160cd050003208002570086ec802808000e90d2924805c6799840030080153d114554801c080280d00138c806e080c39d0003b080604222d00018039ca0009c0800c7701e718801e08052810084748036085c53300008080b80800347596b5081700801c271063f08034d011d8001a083648b00074c80100803ba500c5dc801a0801591012ac0804e032254011408054e90009dc816e08006410037a080540802b4b0bb0d8800a,
  0x30c6e4007808027af02c15480360802c59000fa88036043344003c8ebf540002080dfb700124080c40ccd08005a08000fb6f0f5480200671fc001e08091f900e758801e0304b40024080139f067b1c8004084204006c080116903bfc4802608001e702bb98804c22c44002b808000e501059082de080758900195480f611c0d80036080151702d47c80040801cf905fc04817c14a1fc0196107a9000120dc8e4000c080049d0035dc81160800943001ef8808209decbb00000c8006430908000e08182530023748012045e98003608159130004b4803c6a75e400060801ab9001748800a09cc0c000e08002e311255880044d295000320805c8702668c80280800ffb0054cc806608013ff179a308032080d1d50002bc80aca94acc002408000e9080016f01e27d003c080425300240c808602030800780809ebd0008a8821406eb50043808011f50064208062aae0ac00ac,
  0xc779800462c4a2c00ea088eae1000048825e080b3c5001314830806e014008208004c1005b68800c0808e1f000540800c0803a1f025c08801478cc800054054748005abd2e0400240b77c090000048006080094fc08a5080401521900194080008305f8b880520800a3102538c80124799a000140a18eb500000881c8081afa50000b8801008003c700a848805a08b482d00003c800210be30003c027b38008a89ca4c003a0803b89002730812e0801f99036d1c809a080251300804080fed217bc000438b62c00a8080009d25c2cc801e6870900020080020b01ee90800a0801e7100087c806c4d781c00022f9c80006c0721780096080283100aba48252d7a0f803100800f4f0084d880a40935fbb000010805808206030003c08018083610000e080785300020c800651c3e8001008001c100eda880c2080085d0e90cc8088080c3d30001a4801205e5f00006,
  0x8007e12295ec85160973a00120042620004e08015f70584e4804613819800080a1ed8001026cb0800b408c8d3d0000608074080052f006dd880f05192a800221a1c540006080385f005a788018080016f08001f7083089000e158f0c00040808df7000954801a08000710800119046fc100ca08036e3004d94801218b4a8004808027ef0597188054033c90001a085326f000244800a0800c07008598802a0801bf700faa4806e2f4538007e03c91c01560800ef9002ad083220800115070c5c80120801b6b0028c8805475942000240800565002f58803c1c0f20003c086016d000078804a08003cb0178dc806a080c0f100078081860801afb0026ac80020ebbd0011817c340020608007c929b1d480360c9f3800360802f41000de4807036bfdc000e17b960000a08096a90001d4808c2dfecc001212cc1000280805a110060c0801e5eb96c00020800355014980803c,
  0x8a734004e7e78a0000a047de4004408000950672dc80a852cd8c0016081596b0029b880080aaf380006163c9c003c08051c1002c2c800a080794b001e608008bef810004e08002c5063d6c805a080a6d500b90080040802a5f006d6880380801867017138806605ef1c0028080acbd00cd74826a080035fa754b8802c2167c000100812125003a20801e0801741011ae4803601ae3800141bb830009017783000dc080082100a728800e080aa950003ec801e0f12a000760806ccb008f348014080013954e4bc8084080e593001cb4806ccd7224032a080358100179881d80800107011d48816a54415c00880dab74004a0837d000400832bd9000810800208000a3080035b0843dd001c0448ec0048080092b00b25c8066080b9390013f880080800f6b016a08801c08000430699308056080fb3f00257c806008021b500071c8004080184d002f34801a1b276800e810bc7800e6,
  0x5a3bc0042080b9ef0001d0803408000e906ac98802008000c76accb8800c08ea0a3000070801c1b8a18003030dba800182376780024080ab1900a3208014081a4650003e880462b72bc00260800f0d0828e0800408000591825f8800c0802f8102370080120809d310028a4804e08035d50074408078042f900102a2890400d208007d307d7d8802a0a7cc40014080076d004fc48022080025905eab8809c0c83700008021620012412eaa8048c0803b1b00084081a002350000fa08016f7000b7c813e0800161087ab0800e15475c001c081d56300012c80260839ddb0002b08018092f8c9000040801e0c4544002a08001f70236f0801808152050007008006080201d000e6c80400dea74004a858160007608eb4d100003c80e07e925c00b2080a09d00063080080736400034022248004e0800e6b0a745481b014e044020408018d700212482be081bcef0007f8800e,
  0x37899c00028fe120000a09077e500003c802035820400520801297002ef8801e0caa3400380880a3d00008c803acf0d38014608052bb00d0c481f20806c55014698800a08000b308004eb01545d003208007b50c84a0800609878c006408566fb00018c8006080187f0051c080180800ab504941080544266d8006e0813e0d0001b480120807075001658803a084a97100011485f6086ed230000588072081e5bf00007c80400808021000f6c8012080010f574e00801408253d30004888046083db2900029480020803f80024080188521230080ca0c72cc00320894271000028805808001fdc753188006080009708002570194ad40269a3600002808000a330a77080660801391002d9c805a08002ef016ef0804e0800fa7003e04802a08004bd0e8a4080181a81d000e01cd330003a08adc1d00003c8072c20ec800180299b8009c0803b030024f0800e05975c0174080004708008830472ad02761668e0018608005290b269c8390,
  0x325c54005e0804603025188800c0800a81098760801e08003b90080ac802c088e55f00001c80187f228c0084080044f004d6c80188d682400360bad580010080e521000228801a059c2c02a0080353302261c81e60853515000058809a08029e302a924800808f1c400ac06fa74008a080041b02fd78807815763800180803e57001398803603d4f4000608006650f1830802c174ba8005a01e1dc00060994180088080004f1b9a688096080109d0099848032081bbb70000c8801806354800220bc1b400020806ff7000460808a3a5064006618000050800065378401006c7abbe8000408006ad1646a0833008003551f92c084fa08021e50015bc8006021f40005a080d2f10022fc802a01b148000c080238f030ee080280801591003870802a436914010a0800167142508805208017270ceb8c8024a85cac0014080202901de54807821e41c00522d5dc0004e,
  0x8001a501796481320d942801e8036028008a0800ffd008b9c849008025810109ec80241000089508c44808c081a6c900184480040cb94c00ba0806e950005b8801808010e70e41688014155600000c08000832173488018080021d22b8788036be432c000c164b940034081c2c700081c803008016ed00d0d4803603600000240800683055de880022c912c0042080c1ff0002b0803608008230d94b480660684b8004c3b286000140801f1b000a288004080385302be9080cc080045d025db880020800c0700314c80941967f4005c08004eb008f5c80280989f400020e1c200028080224b0050d0807a4ba15c073008005271d382c800e212ae000180801b0500c9b0802a080033535e4748022047ef8000e08044d7004174801c07bb4c000c0800b6f006534805c41efcc003a080152502e44080a80802225000690801408041770193e8800ab681f400a4373fb4003c,
  0x8000d308001e7013e4900f2539234002872ddf4006c0800cfb0cc36c80c6390c30000208010b101d95c802804502400140838d7300042480040800c9100213c802c080136d0016b480660800c2f01b2d880340863fad0000608002080112730908c8004892ddc000608005813ef7a8801408033eb000560804008001c108004c1009361000208039b3006eb4803010000972ba2ac814401aec40084061e8c03be02415003aada8784001c08003ad021a2c8006145f6800aa081ddbb000694807c039b9400a4080eadf00010c8024868d2400280800b5d14eb24803808002cf00ac248072080928d001688803c045fa0005e08016d3023bec80b6083cf8003a3ac2fc00080803e0903947c8004035574003c031104001e18a428001803b4d8001809984e7000018809e328994004e08026dd000880802a2a4e14008203a09800300481680078024f48001e,
  0x658bc022e6b4bd0000e0804d9b000c34809a0803055004200804a0803e81002254804e08001af1337b0806c25d9c80034080009708001010a0d71000c597d68002608002650c405480120800de50335f88018080169f0068c880c60991c401420813ee500031883140800977123fe080584ef030001813b240001a08001190586dc8048080553901147c809a080267b0095e8801408156a9001660801e080cec90002848064080022d0ab78c802608002775cd350801e2ce3b4002a0800061045ac0804c080094f0292988054536580000e6ec97400ae225c3800469fc30c003e080001d0fd000813c3c3c78041c080048bc1fb50803a8585f4000208086ef000598800a08007b54f01f480260986cbb00002880480199e8002e0800779001efc802a0803437026ef8804ac149d4002e0801f0f04bca88032080675100b6448022050520000e1f588c0082080269f000a80801a070a5c00e2,
  0x800c6d00a1e0805a019d0c0022080044fb08398802c08005c900475080103b12100008111320000a3a8f3c007a102dd8005850794800080800c9519e99880580845841000468808408000ad10932080628da88c002e0800c2f02514080fe08003475fd3748100044e5c0102080096b0cccc08288080ac8b002c10804e07a424001408008ef9c70f4804808000ad049da48028080083f00f5648032673298003008001910133b8800a1aed4c002008008bf0059ec80ee083c247000318803c30f1e001d60803c5b04c0248088d1f6ac01f4019f6c008a8f98d8000c08ddfa1000010805e0874c8f000114807208000a71a5b908038468dc00034080187713c8d883420809883000534808c0806f4d0067dc8040043cbc001446f6940108081fd770000ec809604b47800100800cbb00631880480f1248005c1ad55000460800a63001d7c81ce4c03f8004e,
  0xbfb3b300000480c66ca678012c18ac1000700f25b0000608002ef00c774809635c2f8002a0804aef024ce48008080420700071c801c0802c690130d48002189bd800168f8d940152180000d08000672b13a9054414c460002a08016bd00387c80120809f77008e388038085951b0001e88024189e30000a080008b08001eb074e15001e207f60010e0800bb770f134801e080281f03f13880360858901000114801a9ef4f8006c586b70002a08005ab0948f48154091b540036098020f000018806804c37800346b4810000e08016ed009044800a6cc2400050d287e00088d7b5900036080674500063c803608006cd015048800c01d2e00030056640001804581000140b6027500000880c4abb0a0000c08015c1000d9881ca0801655059c8482d60800335005f1880d80804643027bc880ac0800029c4b780803c2ed1d8003c080030508005ab006cf10122082b0330000a481b6,
  0x80917b007ee0826a080074f01f6c480481a82f40022621168002c0450a0007208001cf3dc9b481c00800125080023b0c114d001408141f500062c802a03da00000c08048b900713880100800f31233e08801208c61c0048100005910f8248008081d0230000f480401126a400148e5694000a0fe8c8001ea570ec00780801b4704083c806607e990002408029750152e8802008000c508002d7058019014264f56c018e7e5d2801d405bb80031e08009d900517481ec0800347015b448022080009d08001f702c0e9000e347bfc0018080340f067cac801c2ea694001208045d903a380800c02ec98003009f79800328072a40028123bf40036080564b004a28800c0604b0001a03a0ac005e08006230043e0804a093f2c04062d84c0000e080036d009944809403a7dc00366f8910007e08000bf080010f0808a5006608004550055f8805008006ad06c578802a,
  0x8017d508cb90802817bce0000c08b6ca7000048805a05952c000c0e77bc002c180000d447e2c805a09cd09900001080180809ebf006980805810ae50004e080d7d100015c80e60805cd1001c2880ac080006d08000711bea9101bc38f80800189a4cb8003636e094004402293400280808dcb0004ec80302386bc003669a188001408089ff00059080c60296bc016c08003c70a91c4843808009a900a074801408009a304127c80040b513400421475280006080900d00030c8066133050003808023f90937a08024080041908004cf006f0900300804e5f01e5f88012082b987000b2c8046080003b080007f21766900365a417c00081b6664000602f480000c14c648001e2b40bc000c08053e9000c4c802a080554f00c6408078080bc77006cb0803c080038f0426e8804206a1e40016080204700649880021cdcec002208e664d0000608020317fe004ae08004550038ac80f2,
  0x818d31000fd48078080011b44914480f405457c00da080e3c5001fb881480800fd90010988092080238f0023bc80c6035e1801aa080bbf700205c80040801d950bfed48002046c2800460df9a400ae08000ad026280802a12a2b40014ae7c0c02a003c9a401560902a8002e08001b10263048008081672f0005cc805e057f90000608021dd00b154807e2090880050084f47d0000e8805a1e9854007c080040900a68c801e0805a7f0073e0800c080ba65000258805408011831ce360804e1aaad4000208019db05d500801e087e4400a60801e25044c28803008da5d3000018804214a51c00060769f80062115dcc0156080064100b88882500801723002f28804289bdc4003208eeb0047a255ebc000608001390183d080222efb3c0024080044f00d67480120800419362be0801e2142e4002009db3400160800aed21ba48808c08124130000e08198,
  0x80ad0500058c808441cb4c01cc0800f0700b13c803808005cb004f6c8016035250027e01bde4019008003d704d22c82a0080110b07524c801e0803161005208803e692b54009601d59000340859bc9000048802c08054f7000a10802a019ce4002a080cc4d0006c8803a0818c2b00012c805008013ed001f048022080014b1bbd308072138294003240aa5800040800977016c8080803f1d8000580504300014641b78005e080026b0436148156675b4001dc080a3010004d880360399640040042f9c048e023a800072181c4c00180814cc00822e6de8009815e49800580800097270af8801e080038b08d9e48006082d6430000c0803605ba1c00380809ef5006bb4803c0800c31009d64800607c6600004080819b000378803c0c3120001a0801fa50019f4803603104000480d01b0002202dccc001e01ab50000e,
  0x8010f302b8f4804608018350049988026080abfb0003648048398adc000a07bf48003281518c017a094ce5b0000208318080003bb0aef0809a020c04003c080052901d8148006080019972be38803e0802329000afc82e20800eb9029a68804843a4e8003c25a870019234075c005e1ba4700002082e59b00017c807202cf08004c8e6e300008080139101e4c0803408392cb0000788048879bb8003008000bf08000c706619900360800c893e462480544ac184003c37b1ec000c0800c7700486c80b4080efb3000d5c801808002a10800907006355027672e9400038108bf0001c080118d0030a8805c04cae0037c0820d11000be8808a080009501b2c4800208378bf000130801296887c00ac08005ad3b4aec807a080013d07f06080b40808e75007858803608010bb0019fc802e4291b000300803d33000510800c080013701a4d8801207215c000c08050ed001b0c80121751580026,
  0x7e67400360828acb0001d8802a080003d08000e907aecd004e082bf550005a88046d458e40098083dfb700044c801e080366b001e5080362eddc40006080069d4f5038801c50af6000a20f6f54002c0827a55000a4c802407579c001c08008ef1abdac801a03c4d0002408001fd0ea9e8803008009550176a8800c0390d0006c2f06c801cc028fe000420806aa301e00c80060802831000e10800808002f50293c0807c0ef868003804e7a801080846b6500029880e407a8000310080040900eee080ba79a43c001817192400124a629801640800a4900c37080063a6a5c00542a544c00d21a0fd8007c080003506ba008050a6be60001008023c50228c0800e08075eb000374808e081eeff0000a881b20954c6100001c80640817e9700057c800c0808e8d0025bc802a0f5d900012c64cec0054080021d0392ac8006080a0010004388020080b2490004288012,
  0x80079d09fee8803e080170f000d94808209f526500001880301eca080054101910001a080a535005dd4809003a0b40012393808006403b6d00032086be40088080134900daf481fe082e1b90000c084be08083a700ee94800603c7b8001608001fdbdcc84802c0800427030e5c800608007bbd6bb68800c0b0a70008a108d6c0054080146f00a2c4801e080011b220d48809c08020470204e0805e02f7fc001808e4dcd000024803e080245f0a2e188070081151900085880300805aa3000d98804808008290bb24880380546b800520821cdd0000b480840811a5500129c8078088355500006c80080809bcf0026fc806401971c00080269a40006080570500035880cc15ea10005a06f664017e08010f1064aa0833c080077910117883eab1c72c00121be73000200821a4b00023080040800d4f2bfe18800808263b9000358801c08ade000200800443011ce0809c539c480042,
  0x80380b026660801e083454f0002e48022cc72600030080457f00be80803007a760002c08365b30003c88076d70e2c00780fc9b400c60801ab100762080f00800e7503d6808194137f38003008038e3005a9880300386a8002208000470de4448030024fb400d43cc3d40064d2660c00360805437005f58802a831b34001e01e258000e081280b00036480760801367049c80803272f6f400420800fd129c968808243c79404c42232f402ee183c7000167c56b400080bbaa1b000004802808025e107b024800e08001eb0195e8802e080025708002f900ff9d004a100002b377398803a080028719332c80501df4ac00bea7ccb80122037e7400120800dcd01852080040800a31060048809862df8800104b4d5800120800c9d0032f4800c0801eef0d104c804e0803ec900d3b08042081dd610002dc80180800419018da480380800371091634804e098a50001c,
  0x175f3000cc088f580118080360500064880bc0808acb0057d080900801d7d00fdd0827409a57803d4080155f02204080124b3f5c00c005248c004608024050fc150806c028ed8001e081342d001284800e085413300016080404e9ea000420800f7f001b9c80126b02c80030188148000816aca8008208005fb0187bc809c0802b3f04cd94802434f314003c0804fb7000474806246d8a800060be6e4300000480100802af10022ec8014075e54000aa303e0009e080067900a964812c0800b3f0199fc8492082f4803241425a0018663e4340030260494000a0800fef1f22a0800c0669480060080098f44f02880360800e5700d3148042080011b080019901a8c90006080022d026f64801e08006bb1017f0800608001f300945c803208003cb1f0d60802a091df6500001c801e2a7f70001c02aaf80048219f48000c08000e3275e50806e02c82400ba,
  0xa9384002208001fd04c4d080aa080a5a3002ac4811e262e0004500889a77000060801a080144d07341480420a30e55000008804c0800a7f00807080480803127082680809808033b9000e9080d20b87840088080014b080017f00d6ed000e08005090db68080060801f0f006c34800a081023d0005a08026082667b000be4805a024020008e080006d06372c8012080022d031fe080ae74b974002007343c000a0800265080035b00beb1004201997400ae08005bf3fc090802404d5f8007808328e7000168805c7e79a00058081db150002d0810408002950063388354318ec0021c09ee345000008800c08c530000408001c9080038b01ae39000c992cd0000c036af80066080c7fd0018b48024047e140030d58f9400180816e830011ac80c0b570c4005628ead8001c0800043d4a690800208008f96dd0e480163cb280003c1da048001404bb20005808001a300fe10805403e598002c,
  0x6fd8000740804f3f003038806c0e714000a60801d99000bc4803e068d080072081f4350002d481c80800ce5006fa482920403200032080476f0429a48028b32e9c003e7e7250003408556850000a8800208001e725094c80362801380060080259f0056c8800406da70000e080785900199c80340802d1f000c0c807e080006508002ab1eab9100080805d17000d00800c080002b0dcf788028080009708002930fa39900180b36e800e404dfa001142d7068005c3c35c000360804b0d00a2d4814e49af28037a080031347e1b480241efa54004c0801843003444800e2bad58004c629c10005c08028bd000878808e09bbb2700000c803835ed14003647e18000580817141001e3080440801e07001658812008004ff00626880343fe760005032230000d6080901700066c811c0801ad70045d480c0080253d01345c803a081c5bf000198801808007370e8d88803008370490002588062,
  0x8004c7003270802004d3f000ac633f48000c0809aeb00210080960644ac00c84dfdec003602ebe8001e4e2ccc003697d2300028080637f000c6080f62b629c01220803d0d003d7086640805e2d018288800e08047fb000914800c6e44fc0028087fa0500012c801409865c003408008e900a47c80140f916c001c08001f7080033500c42d0048080443f0005c48062109960005a0800bdd005dac800408157d300042c80121014c000ba58b9e400560203e0003a08007cd0a728c802008081bb004624803a0800e35016d5880240803cbf001b90800c2cfcb80098080332f000bf8805a08000bf01b08c801208008ad005ff080180524600004066798002a080003b13d10c802a0d5450006c4241b80018081d6db001b7880380800dfd01ef288004656eb0003208a085b00007c80220813fcd002928801a0815f6b0000c480d60819481000558826408000d301ffe08030,
  0x27115c007c08034570005ac81320b0118005a0a5ad4011c0da254000a080016701d8c880360db93c005a0800ffd01981880120800337578d8480b60882b4100005880a80800ec30022d880d602061c02b808003c702727c822a080091d61ddf880100801fb5038ec8804a081148900034c8058c9153c00120802a5f001fe0803008001cf025980800e1f244c00121976c000b208001b1009804801404ef7c000a0800047038b2080b6025e2c015c023ddc00180801d7101eb8c815001ebfc006008004eb00653c801c08a15c00a209e4f0001e08000a306ab3c803011ce2c00240275ac00425ca6180080304ee801b4080015b88296080f2cd55b400d0080450501251c80f20816bcd001bf88264081a353000fb0816008005b300e13080140826005000748802e0801327128d9c8048080006538c1cc80020822643000e6880a60819e310006cc80261231000028,
  0x80421f053dcc80200837f930003bc80467383a800120800e210b0784800c2d617400020819b970002d88022080015b37ffbc805c0ce11c003c082d11f0006f4806408006d9081aec80440801e0b000ecc805a08023c90b074080482aa85000300808003012230800a080319f09b394800674b6b000b0055ff000760d6c5c012e080640101f83884d2020eec00420800665050fa08030080bb9700198080505ae4e0002e02e2cc002c08418cd0000448004080029504b66c800208004c7002fe0807c08028bb004f98801e081a35d000234800e081c70001008009559742b080144a91e800400814c2d0001f880300800745001e78800c0800a614938f0807a4fc46c007601c1d001a008005bfbf8cf0813213f2d4025e0800257007c108076363504002a6fe91000680800551c0df408054058888006a08004190fb31c803008439b700015c8012820140003e7392dc0048,
  0x94bac003a08ae0cd00001880441aad60000a080184d1769ac800802b9540010cb55e401f20816f61000f188222080018d0a4f1c837e03caf8004421b470003a52e444001a08001cf0576b88010080016102d168807202375400560875780142080040f004f2c808a080004308001152d5281001408011451b3028803605d1dc0010032424009808085fd00db4480462f0bb0001a0809631003e5c8034085727d00030c8008181b3400180800f313171ec80425664b0004c395fb800500829c4500026880180b13ff7000008801808002e700e378810e0f01b4002408e27c069c080077978abf4800a08003970a9218804e08006a30051fc803c467844000e116c08002e080132d000e1c8006080059502bfb08006080006511835c800e080343700a53881b4080295d02f940804a08002a51510fc800a61c0c8001208748c7000024800cd3cd1c006208058f1002e58812a,
  0x8a1a7f00006480180ac744001008001df970be4804a1d37c80022080a83b001c7480180802b13038ed4803e0344f800460800b3f00735c800e073bd000de53f14c02140801a0504d514800604bea00002066224003a08018b326c5f8800c0800035080009d13a5b100181430a0002cc52f5800481528b8002a08146990032ec8028179fc40002058310015005e1f000d208003050a696482a6020c8002fa0267dc003a251ad80042080055108ecbc804208007db029e508030080122901eb70804228e51c0006081f8490001e0800e08639c0010804774000c067c4400060805afd009fc0809c07af28000e080030100e8fc804019ed5c006027ba8400860aa4e000700354c00044a6833800946d3710014009f0b0000c0803e5701f7c8800a080120d01581c8078080587b00051c812808672070000748024,
  0x8052c90067fc80701000043080007f0778d50192061c0800aa0811767003a4c802e0800df30055c88026035d8c005a08002ef59a72880280800e6b051c78800e116a940006080215b0163108034080010f4c015880322b774400660721a8002806a03801e802c5d802b0082a4a3000978800c0800175209b808048080426100c69082ae3ce76400d20800ac1001c90804008001bb030ff08020080007f08001b71709f1002208000d314d57c818012263400aa080026b080076d00654900066551cc006a085ff80014033470003c080021d18bea8801c0392a0001401cd78008a0d2dac001c924b34002a6d6c08020604b37400c408f9dc000e0af498004c080139d004110809076323000689ada2000100800233009b40802408099410005588072080296900063c83bc1a30b40346060ed000120800115080045d00efc5000e0801169056cb08024080010d08002f5018ad9001e,
  0x800095080010d04701100b608036cd00826c80cc34bdfc002a080e08f001dd8802808018e515df38821c5c8230033c08234c70000a880d808018d1008dd88014bf90e000302a59c0000c080163306fcf8804e5e4834004e0800595011210800c02af28003a32c90401ec0eeb3c0006164700020a08001c91ea53c804a988b38001c08023d50013208008064c30002a087fcc300001c802a0800b03030b688090048608001e0800a6700db5c80244b000400b813eedc0002080099b05f690800c55c43800a208045bb0011ec801c081c6bb000084810a022ac8031008008150034c88032d9208c006c080394d02a01c802808002653e2d94802a084863d000048809e66ab34008a085846900003880880800a4902077880420684fc00b41c0df40026089d7b900007080520804dd701c5fc800205243800300800907414cb8804e0800acf00904480043f05dc0044,
  0x5451a400240252ec021a08018fd00c330807a64d9bc003608000a3330970803008028db0013908082067f44028a2f8928001c08004631492e08018080156506d9b0800e0802653036464809a080078b096f608024080348100538880240802ff5000750801e0804679000bdc805008032cb000d54803608068b1002f78801e0eb1b400720807f5b000b4880be080116f000f248104604bc40034048414003c3f0edc005408000a708000c70700d500202b201403109711e40008532a74011a0aac265000008802e08004090facbc80021bb218001c1bfc60000e080183700095c8022081cba90009c080c208008831cbd24800c0802065000f348028080119b01bda4805a080ad050022e08014080ebdf0001e8815008011d1002468806c0800f31472a8080248fa56801963f8e1400360800419123a208024080013302cad880360675cc001e0800b8d022d7080140e2bb800106edb88000c,
  0xa772c000a0800aab0017d0801213c4dc004a189ed8005a5162a4008a08001c91d749084c204dc9c00545860b40022080d1590004e080720800259080029504401d0032080058f13e538802e0800fef3143ac80544ba0a400120800049045510803c0800be9048af88050020558008adb1fc400526e9e2000cc08023c9032418801407856000420802b6f05b57c80ac0ba0b400ba282630008408024af0017e880e00666c8000408005950054c080246eaeb8006c0c7fe000980803aa90021508198080e5070001c0806008022a3004a808142080290500486c81581993540244082c6710003248030080017f080025100fc2500260804c990007a8800c82420000120800d010195dc803c020b84005e39dcc8001202f964001208074b7002b2080320800be178242c81c6080062f07bc30824c736758001e0800779005814804408002c502254c80221631100032,
  0x66ef940026043910006608031ff02f25480f60803d1b001f1882522ee5440126239dc80108bc22c8001208c323b000014800a08002810794a08080272da00016080150b061a1c800208e99bd000070815c05b74800047dfe500024897d08001203282c001e390ee8003c04bd50000c0318a8006c0809b9300222080140a26409000008813c03c6000030080012500ed608008100003b26f4d0812c1c2de80034466b90012208713bf00013c80a21047b8049c095b9ad00003080b09c1d5000ca1364f4003002439c0018080142f12f654802c08002dd080044f0156050046283e78000e08002c50b19748030053494008219264800260349c4003606edb0002a0811fed00010c809608c1bd90000708028100620003808024850013108064080015d7f087880840810b7d0035a082ae08021c703c434806a1a56500026,
  0x3c43d00174087ac2300009880b2b880e40036262cc801a4a3f830023604bab4000aa45a10001808004490138c080120800a39002394802408024c511d48c805445cffc005023e2c400660800ce31aaac08168025bd00004080026b0aa2c880500486f8009a080404504c43481a601d018002e25380c007a01d518009cd454c0000a11861400542be36c005a0807a5f000330805c48210800428fbaec0076080135734cae8803c0290d000480800527031ce080a20b204403c60800065042210819e080022308b35c8014024cf4003c025a5c005802e64400a80800edb001764806e080903b003158800c105b8000540802ecd007228832e08001850b910c802a0820c6300007880260e64f4000c0401b4001e0800137169b08801e0800f293c8944805e0804be5022c50800808003d1d32080801608001eb02dcb4803c,
  0xc21bb5000004801808fc64f00004c802413ba840004080456100b6dc805a10000fb019380806e06bcbc01ea08005b341e2f08096080163d0011dc82b263a5c0015611cdb400b4623f4c000608085cd0001e0803e766b04000c080016f016a24802e0802849035d908008080e6f3001a60807e08051110151fc8082080116f292c208060080008308002a50c0c61003c080030100f708801808023c508fd78802c2709e0002a1ff3240016a6d8e000f2080049302f87c8010080021dbfdf2480321956b8005ab19fa4003694be78003615fd1c00360f548004b60c33157000004804808017c90786a480040f41f4001a02bc78000408000c76c8dc08024080017f0344b8802a1517f4001e0801727003018804e080037700477c802c080804700d7fc807c08062ff00e3dc802008000df09e14c81e0467ecc007608001c9623c10802a080014b08001f30160450002080064d0094d8805a087d137000074808a,
  0x80017f00c77480a40801003027ab482084222a4001a08003e508004b100b59100f0080013703971080ac080074b004c3881be898f04007e0801475004b80801c0800b3f029aa8800c08002f5037290800e425f9c01ea080159b007740817608009c7329804802a19b700003c02315800606f0ba8001e08000830acf948004080187f094224803008372bf00009c80b0085398d0000a48022024d80008ad021a4003e08014210139108016b7006c002408000bf08001070dc53d002c08016c302c0bc8024080496d001e14804608000e5015bd080540290e800b41ead4002900e876003d808188950005b08010bb9b30008a44c394000608036230023108032aa6d5c002e08005d50c00308002080a9fd001ccc804c0803e0502eecc8254080e61d006c74800ab897880042080b69f00657c803e0603b8000a08005e7b8d73c8030039594001808010bb002de4801e080021d024c1880a4034b10001e,
  0x8000ad080010d0394e100082034500024bf039800040805461009c00801e0428340006080201b0063a8801208023590148bc809677f9580014ce6d40000a23798400060800175009c6080201a46e00076080048101869c809c0819e7d0001d480080800f6b0016c480480c1ab4009c79d1dc010e080ab0b000b68822008009eb0392b8807819aa48003c080c8030011a080aa02189c0108080086901591c804808004090080d48046080041b080092b003a21008608001610a23f480a808011810037fc805208018f50031208062080050b0252f4828008003df03e3948012080035f00787880480814e73000cd880300800b0300fac8802624d8d40082130cf8001a121b9402560346c802d81a1d7800760a7d9b700000c804808006fb0103ec807a0804679000f68800a3ce79c007e23a108001408001cf40fac080b401fa78002e08019a300f894800e048be0000603c41c004c,
  0x80156b053184800e08008bf0044c8804c0857ef50000c0800e0800f7f001ec480360800e6b0354e8801e0801aff003f9481a208369bf00034880980800dbd405d7880f0564c38000605f59c005e03a320004e0308f400864becc8001c0800419078600805a2a5394000218a4080004496d4000500525e0001e083106700032c8006080031d14db9881c60807b3b00b2748074022b740130267cfc012e42353800f405fac000fe080340f0028cc801801dadc0034080454900273c801a08012cd203ac8800c0216e0003a04851c00360800a99001c8080e408013bb04924881460800b89187bac800498964c005008033fd01c664805a08064390009508010091770016a20fef400be9ac4a002a203b06c001e0f8720007c0357a800200c5a5800583b5c38016203fedc00564d4968013269eb8400e2,
  0x7f02a000105cc1c0000c080055706853880540817fad00180081620819dc9000c0c807208f6ab1000018815c08001670178e080320806f1f00035c80ae5ac5e004fe080259705edb481840be9740012080808f000b88803255c604002208392e9000390809825eaa0001e033dfc00183a1fd4001804901c0030080026502e054800a080050300f2d0802c080c473006278800a0295bc0056080ca73000578809a08014cb00323480500293cc0018080e6e30001c480221dcfd000480800b5d003c608038025df000582ada40039008096310088e080cc08002d72a5358806c091afb300003081920801b7f1944e4846407b8e40018789a6400069f6da8000408014b1113d0080500804d650254208012080e683000c44801608013d5010e9080200802a5f0248f0804c076098001408009050054b0804808077a7000380800a0804a1d002574801e0800529004b3080b40811b210009a8802a,
  0x80020b080067f00ce4d00300812aff00012c80ae080048101f48884140800869bc1ed08180080ad3f0048f0805c0800dff0d875880360800eb100a814801e080056508a8f080460803059003bdc800208000c5316a00805e233a3c000e07b6f800421d732c008207b96000600801fd3045ba080361aa8940008083949d00023c80064aaf2800640800823001b90800208018e500391c80d01d922c00c808018df0111dc8036053b9000a6080a7d10047dc808405c88c00140810e1f001edc802a08004eb209de080781ae5b0007809274000c608017ff0056a482ca08044bf006ee0800483d9a800389f7dc80270b2cb08023409839ad00002080340800287016068804208004eb00666c80c833e30c00580f27840032096e047000010802a0800b57073514808208001850bd0d880183ba7c80060030d68000e3ff1e4001c0d31f4003e0a77c8001c199c800050,
  0x8003df080040f006f6100fc467b08004e4d997c00c004ebdc000e033ad0000a01fbb4002a082b20b0000788002080025903b624801e0801bd9093f38807e081e62b0007cc807202baa8003008ccbc90000288022080adf30063cc8072080bf930004208110811dc0003a08005ad25f3ec801a9e06a8005408023d5000fd080ca116dcc003c0ae4d4001208cac0001808038d5015570801424f9980030080f425000a28800c092448d000010801e45d2f400de0802d1f001af88510080074b025f5882a6081348d0011848018261aac001c08011fb2826fc8032080018501d74080c008001c90136c0800a0800e7d01ce3c80240821157000e34805a0801639002d90800e091aa40016370038003209b5c9b00001c802e0800c9d4e44b8800c03bbb0006605a78c003806a23400d6081a6a10009788032c07b440178080a3e10088a4806c08b0e1300009c801e0801163002f408036,
  0x46362c000e0802d4900c6c8803025b368005425c460000408003715147b880060800d8b08fcf4801216c788000208000ef080063d0227e5003602be88004c0801511083ee0801a08001912ea0a4801c022d7c000e376da8002e08497a700006c80560800c2500155082f4b9a2f80102637574018608012290a0a688270037da8008e062b8c0104843164004c080175d2822c4801208004d5050628802008022750c62c880849f6890001208075d100a424801610fbc0005a80c6c400c607008000140801ad7000898800a080016101539c808a1c48b0001406d238000a08000a335bbfc801403dc1c006acf4e48001803be680018080009d0800685020ad900247e1b9000181fafa0001ec064a400303175a4002ab2a2b00084080250700604885940800151010b00807a080187d0e9dac803608022e500202080240807883004208801c,
  0xcb45800d67855d401a009b2940040081ba0f0004148626080f6eb00020080be01c77c005c0800a3da6f504803a08ad38001a0f16cc005e93682800183db048003081b89800320803071005e24801208009c700b5f0802408002590800265016fe900220351e4000e086f680030080050306bdc8807208001bb080029301519d001e0800935021cb8800408008e90184e080500221800024569d28002211604c001819e2ac01ce5828b80038264e1800b80a04b80014080008bd1726080040a3338000c08000fb97e00080024e953c0060080044f006a3c800c0815c950006f48046080063d740dd8850a0878f3d00003c83fe080477d0340d8804e0481ac002806615c000e08000e503c08080760aa35ab00000c803e08033a100cf3880101e74b800c60a3f7400329e4908000c0806779002f3080281829a0001208000df07ffd4803c,
  0x800cb5083514800227b00000660803bcb002fb480ee067cc8013408a49000f414050801520c155c001e0d518800b44351c0007008006d900d8608042a8c33c000609f75000445ecbc8004208008277ebdc4802e08032c90139c88024a6752000300801b550141c080980805c1d00ded0801c080df3d00175880488f8518002c07c810002204de44002c08026ef00086c867208251810000b08132226f9c00f00800ceb423e748070080003d080015b0acd65006801fa44004c08f21400027926a0006408016f70590b880600800191183048801e08434050000548020080005908000ef16583d0036681650003c08090c5006ed8805e633a5c00360811a1f000bd0801e0801a1100d0bc809608007090242888048080017500d2a88018095ae850000188006080405d035bd4801a08024d7016378801e08004eb022de480640bfc34007208024f7001c8080ce080110b05297c8096,
  0x80402500089c8142080914f0054c0819808127850003f08020267a100010b81190003206a43c005a080997d00665880540c259000420800c8905b93c800408035e70704348014080189b013624805402b934014408108cd00171480060800371a86980801601a8ec003c0802b6d011634800c0704ac001208000c708001a30203a1000e0800d4f1b980c804c54f6b400860804e3500f76080120800dab00126480663d6b50003c71eac8007c080009d01de80801a0802ab9000a9c80127e13b801ba6ba6cc00680801ead039e8c814e08004814ea938801208000bf014b2c8008062b7c0052593df001fe4eff8401f227d1100056030484015c05227c0190096aa4000825c31c002a20d2d800460801f910043ec8098d48fcc00128b1f08000c01bdd00022080032b06e73c80204df6840016080017b4c410080260801cb515197c8058,
  0x961897000024801e0803dab01038080380800c5f002590803c63911800400800581364938805c08344ad000760801e08067df000664808802441401940dfb140076083100015008001a500c1e0801a0b7fd6900000480180800cbb001c54805a08011a1001738802453510000422a14440040080ceed00458480080805a3b00506c84bc680f3c0040063bac01100801633001f0480460800dfd0088688012327b4c006603a09800180800151899778803c080010f00db30801e0801aad00e6c4804211661000320a425402c414e6f4008e0801acf005988802c099ffdf0000108076080013d035f7c802006374c000670bf98001608045ad013bfc80120cc858000c03e3d0006208081af00454c806656512000de07831c00ee089dc7f00001880080800be12b01d88064080009d07aa30816808050530058208086080368b02c654806a0e574000a207f2cc035c,
  0x99ae8c0042128fe00040080360503a920801e08165950009e48012080c767000180801408003b900c628801c0de1200008042b5000280ad640000c0380b800b4080139d3ea6c080480800871005c7080600c59d0002a0817dfd00083480bc034054004c080147100192c801a08f9689000028804001b438001a0e1fdc00780b1b5c027003647c00d80802eb101fd74805808003b911e104807a9b9d80020a08018c705a87481783008c40068084e77500038c8076080026b016bc0802a080337f01743c80b6091d000024087d69b00002880be110904002a080079f011e08801e0832db500039c808408005e76f6dec800e088028002808176f3000af8803208020770069a4805208158b10000f08072080ab19006e7c83d80800e210016d481689dee4c002c080862101229c801e063338001607ef3c0074081070b00204480120803bd10179008018086d2f1000070800a,
  0x4ec6c000c095916700000c804208020ab0224e8800c1dbce000261a264c00ac0a1822b00000c800c22e324001a08005153bfe708030080313900545080cc711ec8021436f21001760b6be405dc08007c30d77a48040080511100a7348008a6a414000a080391d0020588014080290504e52080160a697400bc229534000447cbd4004a0a29a000640a6c08003c0c6c6000200800161022e20800c080976f000ec88028081bef3000228802a080008b0fc65480240808717002f1c803c1000013872a6c80660806dcf000a688042081758d00174c804a14ef4001f207c9fc00040804a8f000324800808008e100ca248010080002b0800581092a9d00600800e7d0fb3f4802408001fd00cbac8018085ae810000548006080115f001c2080c822bf500022076a0400a80800e2f03237c8060081b5bd00039c80540b1c8400446c8fcc02ec080659301982481be6f30f8014a,
  0x8010b10435bc80c608004a900bc188034080022342e37083ce1807dc00040801229018abc812609ed00001a02a124033416ca34011408c1843000084801a08bee8000a08001bb65aaa48054254b8c00320800269052088806008068ef001978805e0803b7102829c80aa0831bc100018880060802605000eec800c0261040016141378001e01c3d4006808016e10ea1ac80040f73ec001218000074069b0801805a2a00014080122b02e628803c082577d000340804e080271703702480640807577010164801a083bc2d000268801e08002e3007b4c8018035f440066080481903391081a40802ccb017ca88072053a94007c01eb6401a008e40c0540093c36100002c805a0a3dc010000088084080676f001ed0802227e8bc0018082089d00015c808a52096800120e37e400600a1034002c080146f00ed74800c080531d0007e480160800607007db8800804cc480052,
  0x802e57017ad485c8080686900021c8002080050319e7a0806c0800c11009f38802208049d3019b0c801a08015b5000f5080581409a000846d0c680030080092b029ef8800c0800c89002760800208062dd005714801003015c002c0227bc005a16a110002a0800d0300196c804608a294300003080142c18d80018023b28001807d818003a08045a30005dc8068033aac012008207610001ac801606ae1802d0b25648002408000970816f085a208005d105bd14800a080019100e59880560800b5101ad8c800c090730f000014800c01a294001208024dd0032c8805e61bb3400060197d000080801d7d0086c08046d0bf6c000c01f82401088f9f4c006808040a30054a4807c0800fa10223a48038080014b0800287037b4d000608044ad0005688012288f1c00240800b1b5c1e5c801e0802aeb007960800a039744002408030bf005f34800e0800cb5001358809a023f1c0008,
  0x1da29c00120808d5f00050080340c4f0800080a45880084035180001065d4e0003c09a0867000018800c5390d0000c019788006c4e606000128f50a4006808038050004ac801c053ebc001820a6cc003602e4e80014400430000c08001f70b78188064a106d0003604122c002c0805a7f0167cc80f408007552da0748132080068505d60087b60298d4003c1636bc0038080026900e674800c99f0ac00160800529004968801208639730000b480681079a400120803a13019a30802891d400001a33cd1c000c02527400820271500002080398b000484806cd6ca5400820807efb000ff08020036310000a086b5190001d48008081d94001c087bd0d0000fc80500811e93000d6c80340e34cc006c7f5f84002c050404004e086511d0000a0803008000c1105b00816c611bf802ba,
  0x800373008fac800e0686c00018080025737dad0803602fd740030080179b007d14804012f03c00240ed51c00081d61d4001e0a495f30000108004080160f008358803e06f434001e080f1b7001ff08088080b6e10001e0816274d8dc000e08002837cf280801e086a087000074807e0800f310291b8807202ee1c005448ee0400520801951039438802c08654e5000040801887545000109f4dd001b208034af02166480241cb41c00700800425014514805c08052b1030554822c08328bd000054833608008230a98a8801809ee8b1000018805016c4f800360800955317b7c8004081474001a12aab0000405314800e403eb20003e32a674000c0802b4b00a0e480600807e3500341c80707057a40012100000b9e65388036080022d0c4b0c806801f8dc054c16901c00f00db11c0204080050b03cc9481083fcc2c0010205bfc005c,
  0x80003d0683408006083bdb500003c80660d03f80012080015ba5cd8c8020082bebb00014c802e90d428000e02da4c016008008ad03dd7c80c80800fad4c4dbc811ec58500002a08002a5005e5c835a080012500d36880120809409002e14801a082411f000f2080180810e1d000d908034080008b05269880aa0804a230014b480f0082261f00008c814e08001cd02d198800e08032f308710c8082080110b05563881da1626fc00380806697006094807208eb2a900001080240801edd1613c8802a080365907f01c80189ff3d4004c0801f39025c74803006863400420800a635469a880800281d8001c0800f5901c2f080480800b65013500800c0800cb90024d8826a08015f717ab0481aa08046df0359408020080033d06e78084c62477c400020805ffb0184d080540800161013d188016c2999400e6c8ab9000123392a400180805e21005cfc800608007bb01aa10802e09120c000e0800425330db8801e08004930bd34c8070,
  0x8000532000f48056618328016c080ca690001b0802a5b06bc00085d86b400240805a1f0007dc83c4c610a4019408b51fb00001c80467bdff8003c1b78f000440800ad907a00880040733e000500ff4000010082847b0001e0801e0802a01001b6c804e08213c5000888800c0800bb717fbb0806e08001cf080047f01642d02ca7c7c8000940801b4f00349880620808ac7004cf4803008023090786d4807208034c9001f70804c106ed8000c44cfa00012148ddc0006188eb0004e0c74f400a8103b3c00c00854afd0001d481a03994fc001e034838006427f3c0001808027a70007b080083b5880000408d70800423f825c008c2293f4020a021d4804bc04cd50000608018b300305c8004082239f001164802c2dffec00600981e2500001c801e1882480004025fe0010e714ccc003c0802903042abc8006,
  0xb342140016083260f000270803c113e98006c0800053080005902dd21000e08006fb105f1480586b7ce4001408003f500b00c80467bc420004452bef8003423f1f0006606729c000e053d58001808003b30f978880a688527c007e0238b000800fb51000b2080006b08000c7848ab500020801f990040a881740800e1d2cef408754080314b07d6b8808c0800a2106950080300810ab70003e080040803c3502152880320826aeb0006d4802408019cf00382480640809d0100996c80600800067027cb4805a0995d0000608001a300a08c802608095cf003938800408001850508b08012080363703bb8c8036080010743d7c0802c081ba3d0000e88018080127300384880520801afb003384800e0801bf7027478802eb4f39c00541106dc002408025d9001e54803207d5e800361924dc0042966e48001e0818d3d0004e4801e0807957016d6080d09dc2c001040803f3d029828804e080089f1efeec8184,
  0x808bfd0004d8809a9aeb0400061116d80008082388b000248809c0800649b2aba0803c1e7b28001e0806ff500082c816c03d9d4000201e7d0005e048444003004e59400120800665003750812c08026350082c8803e3cd144000604a990001808000e304258080121fc174001e0800611740360800c0800d8b009748875009c848001c03c6f000240802753046ff88036080018d08001cd03b63500300828dd500099c808c01ec94006c080136d0194cc8006023a200058080008908002f9057cf10042086ea4001404771c013208781ed00002080043ac09800023b4cdc00160800e59003ac8800615ecac002a0803a310007f8805408011690035a08072137ae4001a080ef930000f8802e080283f003534804e080002f8d9c9080a40804f630004a8801608002a50b076c80ea0800dbd0349f8853c08b850016e033c04002e02f238006e080017f00a6cc80f0,
  0x80020920eb78801208017a52271b4803025065c000c9ed54c00440802ea500116c800a0808ad1000f00800e0809bf900214c80d253194000220803127000ffc80029f29c8007603fef4002a08009430af0c8802c08012af0126e0801c01e4f801a43e0be00366080792b00027c8002064330004008012bf027f90804a0801867014f2c800a25f39800020800cfb03d5dc80220802947022da080e02a27200012080275500bc5c829208010a50010c880ea024684004408b09c005a0b41b80004080011b00f1808012bb6c5c006008019ed000e7c803204b05800060373e4002820d0fc004408797ab00003480a608053950021d88032080125f006f948048080011b011fbc80be08017cb0bfbf8833c08001eb5ce02082720c67587000004804607fd10001a08001330aee0c80300b2d0c0024065e54000a09144000360879c5b000024806e08076db000b388048,
  0x805d31002d78801808000b509121880620800b3f01ab3c80b2074b80009818b3f000e8028980018208b705b00001481c608068bd0119d08024080281300c378803008078d9004c98800e06ae5c006a09cbb8002c080060d080080f0038010042080148d0911bc800410905c0348080127d00545481be08001cf00ce08801016dd1800540803cf7016ce08002080007f4233bc80540884ec30000bc801208005150800949002cf1006a080b053000444804a0b1d90b00000880780d5f88001008024cd009798806810f7680016966dbc0026088769100013080109abbd0001409e47510000088018345da8004c080229f140d008038321070001c053898007e0c8e14003c25059c01ee09024800d80c28d8000402bcb0004209381c003c106d7c001e04c848003e080319f0004c480180803c6b000f3480540800e2103a90482321a496004100804b3b000dc08004,
  0x1ee100014b8b2a800580807f870012a88024082e5fb0002708012166f2c00560801a4d028ee080e208000fb08001cd01adcd000e0814cc9001e4081bcc2a77800fc08095b70005b082e808306fd00080080d222450400245714cc00a004c5e4001a096aa0002803fb100008033ac0002e0807cf700519c8024080005908001a50ad37d00780fa794002a0812f4f00019880246a56f0002a0815f910000b4801208017232af138805a0800c8900a8e4800e0800c6100ddd8801001dec8002a080033d0d922480aa08004190bb3008058080a52b000b10831808008ef00bd60803005e5c0005008072ef0018e0807c08175e10022f8803e13ad64006425fcbc009c080aa95002c4c82de17f99000d804d6c00078080010f3298d0804008000ad0a1af080300800c4107a1f08182080045504567c803605110000160800b110fa38c803008001af03174c8002044b700042080009708001d302ee65000a,
  0x80da1500048c80320882fd3000070808209b44a100000c809208036e300d118804008019db0245e8802411ca000024080b387001518806802844800100800e9508b3f880c008a9d800480b797800140ab7d00010082571b0000f0800e03cf0400400801a21010974809208012fd01c870829e06384c00d808038c502eb6c807a08017d50bec908030217a50002804506000a40803145003748804c080af57000b4080fe0801357024c1c81140800347004a24801c094ca4003ecc5948004e11758c00e80251ac0176a4c210001c08000e30111a8810a080edf50015c48010062f7c001222ab8000080800a7b05fd70801c0800335204828802c8add2000e41e8138046c080245f098340801e09cb0400660778c8000e0800305030ab4801008c0ac002424fdec00140800d8b004de48022c8c2f800560801f750d681c80220800b51107f288024,
  0xdc2aec00ba044160016a8507ec00f0c5686401140c08ec0022109800004e0800f170085d48066080006d06aed8801ec0045c01f2080003b1074a880660cf84c0080991934002865da74000e08003974e0bc0805a08044a101132c8036083281f000920805412bff80034080091d043d70818c2affa800845b2e1000660804289000594802c0603bc001e0804ccd024d70801e0800c5f006f8c814e0b4e580096020424010a03b3d8004608107c30000fc80aa08000e30800511035bb9008808017ff047508808008008ad05a6288096081fd5f0000bc81420281580090080061f00a608802a0837bb90001a4814c08002813b5b4c804809889400460594300012080ecd7000d1480c00801d890f9144800e069c50005408007c960d5c881aa080059302d28c80caaebfa000260801343001654806068b594008a0faf4002103663200166,
  0xaa61b1000008809c41ea20004808001e7080036d0164910030ae12b00078a54e8001da0c0844040c081a80d0006fc8072080151104c0b0807e087909d0000fc800e01f6e800100802cad002da880360800a1f3065ac8012080045501abf8800e08000ef01afe480367ead800004080015d01e558801225388400320800fd30181f080a80691a0015005cb00006a6f24e400143008cc001c1ba1940002176d58002808011fb00ff78803e0809c230053b482104b916403b4430eac01501fdf540018023fec003c17dbb401ae04afd0001a392d14000a08b3d7f000048801208019b50009b48078056b74001e02638800120801387002364802a0800dc70015c08006080029308003ad01f08d00020804c7301e9b0800c0e6678013605523c00567aa380001608058a3000ec4807a08216070013a080300c6200014a08970d3000104816c,
  0x6a4d400060b9c48002e08000611479cc800e1749d00004259278000ed5deac00100801877007d34806608001bb00ce40801223b92c001408088fd0001fc8016080008b1136b8802a0801e4f19ff5c80960d73b80024080015b1daa80805a3bd99c005c7033340070080013d020e8c8084479ae40072196ed800021025d4007056316c0134600e3c02140801795012b94809621c19800f60b86ec03e404101c001a0824d3f0006408046080064902f274801861f44c001aaf64500012080a943004594801e2924500060435af0008208033a1041db4802408000498c373c80260f74c8000408249d1000150800c100002908000470c8c2900aa4edcc400120801e71173980802a6d9e4c001e0802b3d0201b080280807ef7000ba0804408001c103e048802e029eec011420042400a40800c7706713c817ea54650005c,
  0x8000952a7fbc807e0802e970163c880120f0e1c004a0800305031f4080102b3620001403d8e800a008003cb004de881640656f000b41800007daf3d8803a03e21400c00800f0d00b6dc84d6080744100329881ec08007d357421080123db244001208350510001188034b1fae0001247ae6400020856cab0001e8802a082337d0000bc80280804c3300063c807e0813adb00034880480c3a3800241533c000c008023350297c080140806ac100e768808e081fd210000fc800c0803f0b00093c80740871c39000064805e081540004e1fb144001208005db0a7d00806c0802821003f788024083bbe70002a0801801fe300020081badb00023080660800af30044ec803a040bf0005a08000c1066abc806e08006a386632080c6850c6c00040825349000e3483620fe48801b00802dd308f9a8839a0803d3f000a748002020bf0001e0804be500262c80180800cb30a366c802220d3000056,
  0x8001bb03f2808114081bf370000c8808208006cd005d0c800c08000ef08003b302928d00020802f51094558801c08000b55d12008032080eaf50001fc804202a51800820ce9c4039e80b3d805560db90c0012080043f009018801408011d70018a080540b6fc8001e080244d0099f48010a021bc00140a906400100804ded0016a4801e080477d00e3e880960808231006b04807408052eb001414801c0801edd033684802401c2240008cca1bc000a080b9a10007e0800c0525d8000e08003df04305480100803e0500fbac80560801ab900f46080040801d09011298810e030204005065a7f401080802bf3000724800a06de18009c0800283038280800e08017a5006c448052080002908002870dd7c1028a08020b900a6048264080b82b0002ec802808008cb9d863c80303165b40018aeb3dc003c0d11cc0218541fb40004366d2c000e04cd98002e0cfb640042081045d0010688072,
  0x13d58c010a083525b000080811e14049c001e0650b80002083f2f300004c802e080046300d33880060804b490004bc804e46dd000030080003508003b30e1d210080025ea002c208001bb00dcbc80d80812e23000a14804e04da90007a08005ab0053d4801208485f900005880a008004c10922f8802c3fefe000101e8d0000420be7dc002c63bef403e2080051504dbe0812e08076b50147a4801c12d56c00320888ba700006880240802597011fe0802808006a31bad10800c10c63800661d070c00260708a0002a1c4f9c004c080017b00b13c800e1f4dc8001e892fb4047e291a20003ea18264001008001d3592d4c8030080496904605c801447c8940006080028700eb308022134a6c004808000d304518c805c083dffd0000ec80061c53e8007e08099ad00131c80760826dd7000db0805608036230005d480165e5948000c0800241b6d6c08020,
  0x81c0190001248012197ca8000c6bc1e000640807087010728807206fcb400960801c8b0fab78802c091b70002e0d556401aa0800f59003b408014080008b0800527060c39002e08149a5000474802613085000344d3c58003e0800d3f00ae44806c0800e3b24e0b4800c080035900a50481a23e7b28004e08028df00c084837ed84d4002f40803e57037f08800208035a10045ec803a0527a0003802e370000603401c005208013911032c080240800fad0228188060080fa0700022881b2080089f012a54800c0800a210024a4801c8a8d54003e02a148001816c6b8002e04520400260801271199990800c08000a708000ad2add990036082534500037480461c6aa0003808408a10000508036ae5824000608005a7007eb880c602572c00c0081b0b30003d4803c02d51402280a7554016e064328008e0fe664000e080bcab002450800447a7f8005a,
  0x12f3140006022268001608001e700c9fc804e080116f0fd5c0800e02df340046028c680008055378010c080015d0584d0800e0800b65028ccc8004080097700464480060408c000740806037011ff88028139f98002a080ec5d001c8c8014080020b00b08480165a92a000060800bb704a2a48078cff15c000c02742c006e080090700ccd08010080006d08001cf1e7a71003c08090530003d8801e0bd57c002a08014b10080e8800e08001151c4f8c800a08181d5000888809c0805fe7019e6081040800053080006b063269004608df45100003c803c22bdd4003608e6ab50000488006080377500b25c80d208001d301e7f880020800125013a0c80520800dcd002730802408006ad03f9a88032084018d00026c802208006170025e0803201c77400883dd39402060e546001740348c80382080afcf001614802a086deaf0001e0802aa0d00400120800d0112a818800e04e8fc005e08610b5000030801a,
  0x80014b010c80800235cb84003c0671e4008804d9f4000e8228a800b42ad8b0004e0801b7f01234c80780801e17003d2480480801159116f548082031c5000060e82240048083008f000054803e08001eb00d2e880040223b000d205a3cc002009ec3c001c0811e9900024c80ce01a18800d608003cb32e97480065c664006d40858a33000088808402ecf000646df968001a08034e1007e7c80c00832bd900007c80161cc3c8001408002dd0731c0800608001eb0f7184803c08000c1023d5c8016080c01300a0b0801208000a76798b4801e0559b0000808004690177e0804c08006bb004758800e07463c0052c16038000c02793000142e9da8007e08006a3020e248016d91160001202229c005408066f500939c802a08000c50b2bc08018729690002c2b47e8011408ff46700001082bc398b08003c0804ab10012608506,
  0x25bac001805998c000a3a8f7800b0082348003c2fb700005e021f2401fa08050b7000b9080220811da1000f84805008001670271f480180fe41c00fc04bcbc00300baa3c05500800fef002c7c80560800e8f030838801208b7473000034800a46dfa000240800107018288800c16e900003608044ab001704804e3cf0d800f60800f5b0ac824802c0aa2ac0028080047f016f74809e081e2e30001b88058080804b00a8188032080cb6500331480b4083606100004c80102aefdc005608002ab080060d00a46100e4134fa8003408002e3009e708066bbfe2400085e3b34000a080016108002c500a141001e080038f2ad80c800208000e50800281091e810102737a94000a08151cd0034088054080281f004d40826a0800455060dd4830e1dca5000a8080055d0215808042080100f002444810e080358f00112080340cf7380008080017f010bc8801608010212f95a4805ad88bc80084,
  0x801fe70331f8801808005770a171880240801241330bd0802c080006d0462c880304848e8004605c9dc00302a4be4032c08008ad1ff6f4841a08d46470000208012044df4000a093af800021c853c00100800a6702e494802a080247d0006908044042098001041d3d8002c43a470002a0800dab003c64805802d69c01100a328c001c08007d3012aa4808402d92400480800377084a74801a080015b010ef880360801b6b0023bc80820806e8001208016e5000dd4802c0807b370070ac80760800fbb147150803008238b5000ff08102bcde4c00c8080035f5d6a94c14e0373e00260081a53f0000a0801e16646c0030080144d00109c800a0803e41013710804221b304021006ddac02c43da52c000c080078d010884805c0800a1300180480122aabb0002a08006f7007084804609305a7000030802c055048002a080037700535c8076025668003e,
  0xcca9400dc080307d003a8c809604fed800320804be301cf6c803008001eb08a9ec818408020e301d9348018081eef900081c80302549c4000808000c10800101070abd003c08a8a400280804ed10049d480c23c12e0009c080010701e6b883ca0800709011ae480aa0801d1b001540801809ab667000010800408e8d800840ea60000020812f770033bc801c0800e7568bcbc802c08000c708006fb018a05008203c738006c088f9cf00009080086a1f800016376ecc0078080ba5300027c809803440c001202d4f0008a10f34c03ac08001eb4dae0480f832101400640808eeb0005c480060800be9004aa0800e29f6cc00280234fc001a0802683003640806407ae08010e25e0fc002608047bf03ff10809c08017bf2a2d88807c080019900ac20801e0800cb3001e6c801a0cd7f00036021bfc0048c61e4c0058080056502433c81324523a001d675de1c0016,
  0x8000d3b25b14805a0801bbf00572880421403540006080655f0025a881c23957c4023a1cceb001720800655dabefc803c088434300003c80541dc45400140800e9503bc14802ebb42980012080efc3003204803c403e8400680802c3900ed8c80100806ca100042c80060be950004a8d94cc00d8ce45bc001c080098f0038dc810408067910006ac800c0c002c04560800c9d60d88880582bd208002a081a6b300027c804e141468000c0ca4d0003810000711cb100803c080002908efa8800406c180002408027a70e0268801e0800fb500891c801853f9ac01322698c80014080a0f3001f4081cc0800ed50144d8800e057f8c002208003fd0dad7880180827c17000a68800c0d5f00000e7986bc003608026b309948880167b858c003c0800db7001adc801e08001bb227028805a08001b1010c8c80ec080006b08000e5416f2d008e080099b004110803e081719d000194803c,
  0x80b3c50001d0803a0e6d6c00a80800061045eac803c080024b080033b01719d008c38e29400d201ad8801fe1a647c000408453d700009c804e08007b523065880560800493042cdc807e08004cd1dd95080a88208400046124e2400020b9dd0005e17a4ec0006b750b8007e080074f00b70c80a20804847001ae880e63caa2c0030779e1c01b08ca3a4001c08002bd019d348012080bc770024c0800c08018d900c648805a802cbc0036080032b0075d88558080080518fac8813808004eb0089b8804e080139f008b8c8020081626b00021480120804c570114088006473a8c005adb38a8000a7839b4001e050598002a0809221000834803eb0f638004e0821c6100008c8004048f3c000e252db8000c082d133000050801e0802e390006a48046afb3d800a808001910b6fb883386ad348003c080acbd0071b080ca1bb814000e080115900ec80805a,
  0x47328002a08d234005405ecd40078080028d00a41c82ba08146e9000148843e31ab24000608046df000830800a080085d01751480180803d730261cc80140816b770004ac805e080588d02b3f8802408029210a524080183c55b000240800f4f01a988801808070bb00a188807801ee280152058a8401360622c800cc338700004a0be364002e0800dc7002910802608006df192764808a0800a99c28210802a0801e1300388c80a81e706c003a08004813b8ba8808c080035f2e0d8083c408000e503c2b880262c92b4001207d468000a263484004808001330c3a8c8020081b65f00172c8046026c58004e04c5cc004a080422f00065880820805cbf00177c801a082496b000190828e0801f751161dc8024080c635001874804008000c7080025f04094500d2080089f072108801403680000be01fb9c0036080f7630009188090083326f0007c880aa0b8bc030000048010b84754001a,
  0x80079d001f708006b59db4001c3e7f3c0006a43640006008006490f0c00800808007cd017bd080580807925001a408054057bb8021808000fb030f988270081ed80030082384f000458802808efb3100001880020804b13001ad4806a08089b300f000800c08001c9a3a358807a745c4c003c080050900482c806a080016f77e6388044080052900506080420804b1f00368c802e080041b0972c0807210a4fc00cc080cca3000624820c080014b080025f09ec2d000a083f1750000a8802602506c002a32d5c80016080002508004a30a07ad00d808014b701dc04807201acb8012008002bd0cce2885ba08001190248e480160800bdd0ad0e8802627dd84003c08020c302780c801608072e3018fd8800e03a52c00062993c0002a0803aeb0010648096082785700044080462c352c008c081041b00468480a80802d650011bc811208006a3003fa8800e08039e503abdc80226f703800140801e4f001120802a5a953c009a,
  0x1b9c80003008025cd0a47e0827a03bf1c002c0807c1b000274801608018d1072c18801e0802e7902b05c80020800773095728803a02ac9c003c0ca56c003e19e80000461f3aac002077bffc00180808d910002ec814e08350802c4acaee003980352f00036080510b01175c801c080050b060bac803207ca98004e2d8e1c0004080039702ddec801e080016101bf18801808006cd004338800e6a7a2c00160800283d5ed90803c08004270bdc7880141ceeb00024456c580090080215b000788803a02250c002a0805903000d80800e080166901f13c804208000b327f4a080040800f53005a1881e00356e80014109b50000a080128f00431481b008003d171064c800204fa18000608049e500efcc800608008710be7e0803c08046810004288118080062b002bf8806808210b900012880a2080075104cbbc829408c9305000014818a0802a2500cd08800808018550040588024,
  0x800f590e2ee480606e44ec00c205d58000121a15bc003a080189b007db8801408064a3002a40804008013453729c0805a1bd9a403f20805071003dd8800697765400960801a690011f080dc0800a7b06f5e88024080a86d000d50844c628a98000476fd100018100000da1ca6080920800755004c6c800a0800b4700199880060800cc73e9afc8014cb91f4005a080510d00088080280810073005a30801e1b59c4000e918148000c08005110b4dc080460df7dc0026080164f00ab988036080bf5f001384800a3bc778001a22b7dc004608192d3000b58801e19884c03bc084bfef0001c4804e19bc08004c248dc000021a6b84001c080163d00c69c802a080015b84d5f08032086614000c080cd510006ec80420800c77123d708018c68f00006a2b50cc001a5c91c8007201a89400229a4a3000f8080008940cd6081a208000ad103014800e,
  0x8005ab087c488494083fa010000d0803a08002f50e63dc8042459648000609666c001e1c017000366d16ac009c080685d013b2480b409fabc008a08004ff01737080060800c41058ac48090090ed6300002480200804bd90076e4802e080017b03c528806e3509bc003c0807f6100035c800c23089c003427b844008c0c995c00101ee6dc00f0080135d000e4c80fc7fd094000808009d9022a9c80ae081c9870019e8809455c5f000080c878000d60803ee1002f6483de080010f08001f70747d9024c0817015001980801a2e23ac00240800359018284802458a87c004e0817ff90000e0800a080153705756480320809da500252880422b7f5c003c081e4b70002a48060080317301390c801e0864987000050803a0807ded0019bc80960907b0008c035ed8001608022a30024cc8008cbbf6c000a0f493800380644f8001208005db09337c801e08087470006f8800a,
  0x42b4400222b8240003c0830cd10006a8801899ce2800180259f80038080078b1b4da8801608002e301656c80863ee9400046080017508001c900d795003608002f97ee6e8800208001cf01007c8028d2486c0012084e6a900033080740801e07000c88800a9abb34001a0271a0003008022911183408078072df0000c0800f0700539880de02837c0184080914f00abcc80cc08004459ddb8c80060801b83001b3080320805a01011e04803a08016d3034d58802c01e4a000fc0801acf072968843e0805f0900a654800c0a8ddc029402d0c4001c080008308000d3cc9175000212b710000c080119b001c1880360801d89114c1c801608000bf080016704650100483ba6300020052690004028d130001a08671a70000bc801008187af00047480180280d400ce0808f9900631080900256100004095ce8d000018800618dbb4005a080625f00cfd88012322584009208a71830000208004,
  0x80457f0054c4801808026ef0039c480580f02ac0042080011b0f1c50802a08009ef002ea481d6b443d00048291fa0001209f4333000014802208c7783000018806c84bd60004e049c14005a4d02b0003e0801a3f00306481d40ff35c033c0802ccb02dd9c811e04a5f80014588350002e080085f126ccc803e08008710058788034080021d2b8690804e081387f0023ac80f8676d4400a818c2cc00361b3b4800164d3844001208020ff003cd8801e4452e400261a35100046080003d0cf6fc802a0867639000150802a08001918d81fc8006080051500933080365774dc00421d3940003605787c000e0b2ce75000008806a4c689c00a8080015b00bdb480b009167e500001c80060800b2d0563688090081641b000788800a08001851cbb04803208005bf00a09080d60800d8d00149488480c0dac003041512c003a080bc5d000d808018080003b0800133431df10026,
  0x80a45900015c800c0800e7d10ee3480d808002f906d1dc806e459a70000a1e4b3c001202fa18007ec5d81c001a0619b8002a08020ab022ab4800a08020ef011a608030bd7a400030583da00050080043fbddc4081ae0ab4ddd00000c83b62872180096080034718568481ea080963b0004c8807a0222f400047049040006080028305d39080020802a6d01d6cc80102d0504002a080001f0fe088806603089400120800ceb0b3da88014080b263003ca0805a0577c400660816b41001c60800c8d75680132080025900a58c807c08482a7000084802c157394004608a6c3f0000488020080763f00f0c88028859f080068081486300036880cc33679001c206c77c03b20800829005e0880740215c0003a448df400200c9914001639f1e0006c0801b3b0059888020080af27005128805827c6a80036080076d9d6f8c801a0802069004da880d2,
  0x215f400320234e80006080023301a234802a08006850223e8803a8a195c0096080112d00ceb8813401f790002a0800971394f0480660ea5f000788cb340003008511730000a0828c08127d3001938800c2345700114080007192eb188104080098f108b008052081c5130000e482600a5f8c00c6080bae3006910800a080028d9269c4805c08036530043e480b2080398b0106208042080229f0954b4802608059ff001f30804c08028ed0008b8801408126890002f0805a05b9e4001e720be00034080006b0899b8808a0800c95028cd48036080285b028f3880b008036e900f3388024cb47d0015c1d5838014a08028c10008b48240080194500d9048016422d18001202b0a400242896ec001e0839289000150806c0c1878011a16493400d20805c87002880800672aa4c008c0c5fbc00180893cd900001c808a899a08002a0801597000fc4802e0800097062868802a,
  0x80d117007a508042080103f02e99c80520c2ad8003c12c870006eb807a4000c08038dd00077c80160802531000b10806008001a300c03080a401db5800a60801aad0b90dc80e4abeb7405ca080026500ec40801451e2580016080205f0fca2c8060080260f066a2c80322383d8007c197610001a080091d002d7c80666bd5f000780802b6f0015e080120800e2f01456c801608003c74a0d308020080188f012530806c5ad22800721af114009a744f60001a653a340024080016fb4574480041f1a84000813ff0c01960800833ae8a60816e0cdd0400060b94d80002023ad400480801c990013fc80240800f25034954800a141108010405c6c000580800a498a80d08098080015d16ac6080ac080022d009bb8816a604ea40010080082900ffb4803e12cf980016080004f1152e4808c0801ea10305b4804c0804a8f001464804a0aafd1b0000088046,
  0x8021e90e4cf0802c08009c7005a6880400808cab0002e8801a08001df0403dc805e0804d05006858802a08003fd01953c8050d5c62c00d2083b7f700005081a8080254b0007e0800e08004e108007c9003a4d01140c587c0046327c90001e25953c003c080085f00d164804e29d540007e15dbcc00f0087d7910000cc80020836f41000460800c0800b5100144880120802b4f002fe48016aff21800560808675002e9c83ac0804b0b02e884800c038e14006e0b10800048d0cc1002c80802bf90c4f2081b2080089b0239b48040080060705f2ec807e0800d8b48408080500806cc7002ae0800c971c3800700256380020080857b0001d8802e7f4964007806048c005a08019a9223788801405528000160b79fc005c0b3bcc00a8afefdc00060801ae3019cc0800c080279b0011f88076088924500009c802a082e5b500007880140a2bc0003c070cd80004080058f0aaac08008,
  0x94e61400a808008233077248396080124101637880820805453004614813a0853e7300004081020800d8537db64801c9166bc001e17b7b8000c08f36d900003080120803bb702f4cc80620a6f85100000880340800067039c6080480806bff0043b0805609e1440052080002b080002f0870010068080202d000a308072d96c94001608bce0000c080b080006021e3400180802221073cd4802007e22c01367f6e60011c08395d10001a880240829bff0008e080221439dc033808003d7011c448102080089f01182881080800d2d36f29881483482b8001408001cd0331a080281eebb0006008001990dfe9080060a02b400420801a7b009d80812c030e5800b60d8044002e2a79e00020080026b1f9960800c0809221003d488094080106908f160801801f230008a13f5e4000205505800d2080657100653c80284fd2a4008c08fd93300001c80ee08004551680908210,
  0x41ae2801040907ced00002081d40800fad001028817408099d7000b3080400de4b00014080134f01c0b880062f1464005e08039eb001da0802a02295c004e080fef5000150803608001196d811480245bf80c004208016eb020268806c080017b080021d0382e10092063fbc000a080058f140358800608003b3007f8c8026080157d005ad080e801c68000500dd1e000cc18cef802d00805957000ec8812c080092b23ef90823e5bf32c01525103b0001c080770300088880060800029100ee4806e72e0b00046080317300096c801e0372180014081ed210002e080100800029080067905be0100126b5fa400421851d8001abdae34000c33fee4000a08091db0004c8800c0841ac500006080f09e8500016408000ad0800239037e3900d608053830003b48080cbade40046080049d029700803e0800581003ba48078080011508e87c800a1dd180001222b27c004212d5780092,
  0x1d6f4000e0289c0000c08008e12a0ff88054080001f0f1100802277f8ec005a0213d8000e31be8c001e0e077000640800c4101a7d880020800ad901418c80400800a3902927480aa080028d4db130808e01ee4c026c081c03d0001f4804e0802b3100d580844808139bd00033080cc0799f80014086230001e057cac008226f9100020203050001e100002924217480acba492c000608aae3f0000308038080047f02222080044c3398002008000672b5098800c0803f91000bc0804c3fba4800540802329001b00800210000ad08219c8028a5d80c0030034014001208000c5080015b0eaee90384ad9b2000f008205bd0003c08014080036d013fd8803a09a56c003e080020b0177c8803a080028303894c800e082a9010004288082080c401004eb4802608005cb00822880300804a03025c4880360e4c94000c96877c001e08016d30055d880360c9dbc3000004806a,
  0x800dc90512dc800e02fdd0000a0934740086137f5000d80934c0002aa7c8e400040c80c4002402673c000e0800ae50050808022080063d00dbb4805c08069bb005c6c801e455a88008a096326d00001c8022034a10010202108401862279a001980c15f00278d8f040017a08012af0b402c800423741401200801b7303b8bc80c6080019102d288801435d7d0002e0801fff0078fc80540800fa7007bcc8002080033b1a9a28800c022f7000ca04b324001a01b238001e080028d01a824800c080143b00587c804214999000240287d8004c080002f07d550802a08001cf08005770172ed0032081604f0014d880603864580178080011526ea88831e08038ff041d9c835a080017506bc8882820801c8b06cb1c8012081bacd00087080200858091000290803c080af570053c8801208000f10409348030045e6c002e08005150cf018801a61ccf40004,
  0x1d8acc00160801f39128568803002aa68000659d53401440802a13002cf480060b99b8000e08177b30005d48004062964009667ada800420fb84400de08006cd014b68815c08000b508001bb035c4100c208cb94000a081273f000558809801a03800461176fc03442db46400ac0f1fbc010a2c271800480800955004538802205a5c40102080045d12fc6080b608000a3080015d083ddd004608027c500274880060af2e4005029f84c000c08050b70074d480060801979002cf8807208004e100df6c801c080091d001fa480480800a21c65eec803802435c0018085e23700023c80be080058f3d3d70805a080565d00072c809e08000c108001071848e1043608682c0372080004909de9080c805b0400030080044f447ee0804c11c748001e93fce400260805b1f000c4080120801393002bac8052807c7800500332780006029d64000a08008050118388006,
  0x503b0002408002330320c8801e08b272100008c807608018eb1805a0805405bfc800140801c550050b080120806ccb01d61480400800551bc3544807808160730006fc80540800dcd0267848072060d50002a083472100042c803012750c00140800649005e1c813c0803d1f0075b48066080006507071080623cdcac04d205884800803cdc280018981d78001c01f200011a9fd7940042080006702587880c208963c008a080413300ea708066af377400220801d4b005b208018b3d0900020080349d081d708022038cdc00900804771029cf480560800679208ea0801e0806c6700a19c80040803235000b4c803e8136a0001e95e3fc00280801acf00a344804409179c00e23706c800b00deae80198336bc8042c08028130145a0804802e5d0008a0800071080042d0350d500520817c800301a191800140801f7b005c308048080020b0282408006,
  0x801307009a988090199d88003c2eea80001801e51000080800443045740801c08001fd080023b08eb190036034cd40038322124029a0a3db59000008804c080006b0d00208020043ea0004e13af2400340802b4f01fadc8024647034000c08005a700936c80480250ec001a042da80540328378001008035b70055f8800c6eb2c0000804c7f000165c05bc00480cdb24009608473750000d88032080045d0038b4804c7f422c000c0695dc002c08b3cc0004023c4c002a08000a797ab8080180805c33002910805a0cd404001e085b33900006080060800fa3005244805a08000b502166080182dd710001208003370304a4803286df9800640800d85273de08042149a8400541361ac005a08006bb00e7c0802008010212ba000800408002f502b1e880a201d9340110021104004e080037700651880521c48ec0002,
  0x27723c010a0e0a6800cc0846f330001f080a25ed9fc002808001c908001eb01bb1d000e0800eb10043408088080135d127e3080543274f8003e02c09c009611e5e0001c01d38800020299140078080465d01327c80400801ab900c7bc80e622a138002e06c3cc012008004b1066b7c80d20836b800560829cc00fa080102b00172882521672d400c008002390b5464822808035330027fc8038209534004808009f51986ec802a0802b7b01214080b20800de725e39c80440f6ddc002ea5b238001e08050830021e481680a32fc00f00800115016cbc813e08215990003f0801a0a22fc000c08001df00bd7480120801d410062e0800c9faf88001e0812ac700094c80c6080036d00d540801e01fea40016173928002c08001eb0c550080060801867000d34801271b4b0007008018710b793080020801537020adc86180800fd10597ec80069e6d10004c,
  0x800e75001580805215461400181d77440014031e94000608b13e90000b8801208720c50000a4806c100002b803d4c801e080017508002a500a641001c080092b00a608800e2165bc018408000b508000e902268d004a0800e870637308012080b25b00048480d83d7dec006439ef34001a08013930b1b8080067ca68c003a0800c41007b008002202114005e6cf9c0003608000ef074d5482b40c7f9c0306080e68300542081aa0cf1ac000403b52c0018b8137c002a08001cd306d80802a68f88c00023cf2d8004c040fb0001ed1a11400300801a11001224801e0c72a8003e0800c1103715480ae0800061a721e080540808dd3011668801608000d3015fcc80b634c3a000f60818d5700022c8430080068508abc4801e08bb97300007880486616c80006a0c3740018080ccd10006b4802608012af00b900807c080461303a9c880127f8c54005008001b1080025f04ba050154,
  0x80c50004e08057a1011a4c80101922f400181e43a4006e06df480018080127d0155a880700800dd3005298801808002c5505f98807808120950009a8801408002770192b0800a3b7a7400860285d0002808006a12da860809c083abd700019880f608008ad2fcacc800e080045500452080ae73267400b42aa33405a0052fac00a80a15d25000014800c03641c0030080928700ee0c803c0801f9d02f6fc803aba3eb8009c0804a5d001110808c023d5800060800761001ff480220804a2302998880060337d400480802cad00144c805a592638001a04bf94005e04342800bc3e0e90003a02577c0006113a30000e0801d690019fc805a08072cd00598080224fe6e4000c0ea834008a0811501000930802a08012b5004c74860008005c901a9648174019d7c000251ff700042080185500a5dc8016080534500fba0802a01ba8c0026,
  0xb5c28006408005cf00597080120800dfd0057e4806611c52000060879fc002008020fb0008848012c9a510003c0279680042cc826c003c08001990180f480fa08012730037f880600e5128006604085400ec025e34062808002510800761006d15011417415c003e6c1f70004c0b9958003e08434a700035c805a082708003c839d7000180807019000340804e080041b080064700802d004602b398000808008e900dd6880720800dcd0fd45c815a08027d1010590801808003cba0ca40801a080314502ef5480460800095080017f0ff001000808080ff003d30800608324e300020c80180cc98c004001973400260729e8004008007d321ac98804e080139300248480120819b3d000d98802a08048cd001b0c801204a1f000c2080059504214c85daba2cb8008c5819e00052080032900960c804a03fb18002208009ad2a3894808401beac003208005ad0793788024,
  0x1fdc1c002c081167d000584805410583c001e327728000a09572400080803dc100058c800a0800e271b7b00802c2abf0800729e2fe400160809e6f00bce8802cb15140013e091fac00061605b8000c53246000480800265080080f0088d100d008006fdb1e13082782829800082076e9c000808022e10bcd7c802213ca88001a08191ad000424804e0a46859000008802a080015b08001c904bf15001e0cbc7800b40801d350407e0800c7fed2800060e416c002e100014b0101a080ae18921c01040b7a1c00041bd464002449b9e4000e030d100028330fc0000808c9b004ba0804bdd0131dc83984b8c8c00d008d42c006608058f9000d20802c7e17c8001c080006b080009710b8d1000c08003ad021198805a18a0140038080115f05855c802a089236b00008080061a9da4002eb18cb800500802e070004e88030,
  0x82ea71000300807e8b305c01f808002f900503480180a488c001a0800a8b7afab080100c327000260c4fb4011e01d568001a02419c001e143f68008a0800d69005534801e08003a91083e88012047b94000c080155f0042dc8048210dfc003c33028c007811d124004c0f9b640176080059f0a1c90819008005290bceb081f4080023b01a3788030080b28100068880480a0d029000008800a080024100a11c8030472d34000808010af2a2f24800a0800061143700804a030b84004608019db0046e0801e9a60ec0042080010f014fa0802c08006b927603880a8bd6158011e0801565005fc4805c08002c508003f100c8b503d6081246d000198803c080b52d000360803008003a9014a008014080032b00c508800a080017f059b8c802a18dc50002608000b314099c802a38c27000120801741036b8c80a805896400340800a9701208480140801b410035d4805e080b30900033084ce,
  0x889b79000024807e1cf2f0000210a24c00462000007a172408080080018506784081660800355128b5c80663789a800620b890400280800eb123df54803e01bb4800c09fc53800a0080201b00397882f008069e30041f8822c3a8360000c08048e50004f880080899680096081557d0030ac800a1b0dc8001208015cd16b0cc8020098a940034d52a2400020800e09019d78807e0828bfd000d848066611ae0004e080061fa1b18480040800cb912dc14804e08003a1902ca0800808030df0007d080280801ee3005a008030da6ee0000208138a7001dec80121a478800180346d801c8081a53d000518833a0810a33001c2c80080800ac1008f9c80520e8bf000128cfe8c001e080f95f000750805008de8ed000070802e08114f5001df48018d5f24c001e08004c19615d88048081ca1500190880920800e4b017da48226ad5ae8003c080389907431080800c93500028,
  0x4ba094003a01ad60019e080186700276c81fa080176300109080be02bc1400201b7d0c00109850a40006083eda700019880621771dc000c129afc0064080cce900609c80ea04c890010a033cf401a408000c501a2948088080095f054024805c314efc0046b88d20000c0800e7d00b6b8801a03477400667fc2c8001626078400f608108b3000ff0800e1553bc002408003375bd9fc8148112f5c00a208000590800161164a190014291cb00016028224016413bdcc00902ff9fc01f2b0cf48001693546c00060801d53027a20805408046810007c88030080089f018b28801403eb7001848723e800240265e0013408104f9000d88813c0807e55009840828208000650f515480440801ab103a474803c08004456f676c802e085f55b000060808c0262a800180800043035248800c043580005a1451cc0040,
  0x2b8f400acc78aa4003810ddd402460800b99003278802808c3e800020802113000854805a0492b0008873d28002c0080035f01fa00800a67674c0012086cb8003010000673e962880a40aeca000461c26b4005a080edfb003d208134080111501268881a208003d10a1664801a0800dab01ab0080100809c650005a0802c08071f5006398814e1fa3dc0002563128000a08092b900290480120802267023c70802404d988006e08017cb0062ec8010080082326f6c480de081716100051081040ba538011408001a33a5680823a8af4b400220800905007b188134080017f0800199019961015c02d4b800520805b0f000b0480140800a6f0281cc8034080d09900078c8056080340f000db88034058f20002001fee0000c081692b00026880a0080a43b003ca8802408007b50034808002b4e99c001608000a34eee50805a080585d00e2ec8024116e44001e17b0380002,
  0x8115780374080add5000b5081200800e17015470803a08100330002948002026d08001cd2906000020803e5700089c803408002dd15765c800e3fa168004608002d7030bdc803e0800ffb0010908034242718003e0857fc700031c80e4080894500a52c81fe080bbdb004418820e08000e301545c80180beecc002608046c70018b080480800eb7016900804c01ad48002c08031990025f080280802ce30006c0803008006536f0ea0800e08017b91117ac80d619d148001a091c90b000034800603ef080016315624002a081fd5f0001c8802c080034700568080e829c250011a0801ec700ea0c832c080a28b00016483c004c6f4001208000830800089024f81002a080003b5e8dac800409357c002a08000f116e81080500847a4d00023080fa0800aab009aec803e61d540008e08112f900035480360484980006080955f002154803808111d30017d4803a08041330127388086080013711c29480340800d850131f48074,
  0xc5b20c00487a1354001402fa94006c1cbab4016804bbec034c01e7ec01b809224c000a08135f5000390803c5738b8003c18c1e002f603a2dc006410a16c00f822bb14001e0804d0f00bc8080100800b99001ce0801e0801f6700327c800e08000b301878880360803217000674800c0419fc0040031cec007403fa1c002208006410229f8801a08006070123ec80100800a618bf344801e08033070005288168080a17d00106880bc445900010608004a9d07604808c08013070011e48046391e30001208039cd00f8c481e290f6c8004e082197900022c8078080058f00370480040801349023694805c4c70e400100522240180337d6400b45f4b040050099a6c0022019a7001aa04f7dc0044081d7fd00034c806608125650006c880c4416b800018080189d00c45080682b918000de0800455009cf48046,
  0x836dc006e02c828002a0816d390010b4804e84ba08003cbc8430000a09951c002402d78c006808007737c866480421ce74001d83db5d000260800e350014fc809c0839755000134808a0a88bdb00000880d22634bc01cc0801cb500e7b4815601c8f0006c33b7a8003e06fd640024611f8400123221f0000c0809feb000c0880701c3368000c4098c000360800ae503e58c804894f23c0002081be7b000c40806608000d30ae964807202719000e80af8c0026601c9ac002e68f178059608a26cd0000648046412da000801ea8a0002e0800d3f0358ec806c080015b0c6d8c8030080004708000b37b6aed00200800a7f035d4c801c444e7c002a080062b048c00803c08000fb17a168807848a188001a3e398c0066032528000c0800af3039880806c02997800340802acd014c40808c08029470027c8802e,
  0x8c1640018080316d02099c805a080067f0800709003b210016080006508007cf02d57d00429244b0007808091c10003c0802608024d701bcd4800c1e02e400220800e3501bd3880143aba3000106c5610005407a11803c6080049d0ad91c83fc0800059080092f02916d400e2dfa18000606ca34006c0803659000854804c0801c19002f0480080863d5b0000bc801608004cd0064b0806208001cd01ab0c806a08000a75ea2c880fc459fc000ae0340a4001202a0c0004808002691c8c90800e090f1c0060086f709000034801e0c7cd8001e09bd93900001c8060080013d080071301299500040622a4001a080006d38fea0802ad7b59400660810223000440812c080c6590073d880967d153c014e08002413979e0809c0807b17005b0880ce080205f02704c806608000f1011380806a0805f7b015ad482046ebb3c0014bff13400760806efb000ab080a208001250133d481f2101d48001a0800a392e0e2c8040,
  0x796d54024a08049e5000510822a0817e8b000184840e0362e0012c155018005e080110b0261fc808c08035c300365c80ea0842d370001608040019fe00006081b27d0001448018908154002609c158000a6617dc001e080026900d5488002085a86900019c8052080004f0460e0801808005990029d08086080066502d494802802ed7c0096080007108000d30470590014087e161000100802a6e44e4000a0802ea5000c788062085c2400642fe674004e0807e67002490802a6236ac010e08002e304440087681a9e5000200ebff0000406433800380f1838001208163db000f04803651f6c800a801aab8004e08033f1005824802e081dc210007e08044022aa80046080100f1c59b48024261bac00201cc154005e08001a34978f8801a0812b57000104804808016f908a044802401a72c001008d28bf00006c800e08004a3011200800c080a295000c088012,
  0x33df0002808004818c760080540949dbb00001880785b2ca80014080fdc90038c08250160c2001d008003e550a80080880803edb011250800602db7c00c2418ae00018adff30003c554f68000a66735c00361013e8000c08001b1010560807e21a9bc006c0800bdd2f34b4803ed378900046080f865000ce4800808028bb06595c8040080011b080044901317d00560366f80028080079d1cf5a8802a1d8cec0020080c311000724802808005932d386480240805fbd000264820c57677c0396b9967801ea0421bc0002052d9000480adda000824fd9c400f608275170000f0809e2e3774007e0806887009d18800a8cec74001408038ff00cc64808a0803fad023c98804e0800e9b01f70c801c080b4670001bc802006278c001c0a88dc002a08001df11b9f8801208003593e1c0c809c089cf370000848006080045d1852e0800c063ac80032,
  0xc370f8000c041e80007a08001eb00a93480a808192830013cc80124020b800166b910c0002087b533000038808a60628c00100800dab08e194802008042050146a4809a20b440003209616c00280800407009ad4804222d1480054080d42f0007208074080006102eec880c00816a150001588106d0d58c0026058060001e27cb84003c080165500e1d482040800de700c88480281c461c007a08001df00e920808e021b3402940690fc0218089f19300009480600818f610000f4801e4d9bf0003a09942d500000c80a80808d5f01181480140805c7701b79c801608007cd0e4e28801208029690079a480023a3a30001208003d7022394801802c3b40028080026900879c80b008022210013c480b803507c00d808001cf00b9dc805a0800c5f3f01388098080042700528884b00800e6b00459880300492c80016080275500714c80060800fa70231f0802a7707cc0026,
  0x36b18009408009f700291080ce036c9403a60802e97000d088008081a93f0000c88046080176313626c805a6696a80066080004708000fb38e5e500120801c2b0183a8802a68993400300800653a19a3c80020801345255a70801e0803f0d0007ac800c0801a6b06b54c80a60d64700032210ebc001c08012df014a84800e08009f5001d78809407689000a8dc2c0002c008004bd237880809c11e6180052080077304007480b40d90bc006608004d51a6730804e08003fbaa355c813408034570012ec8052061e18000c2b84b000207f0c30004c08286f1000bb8801411b43000c6080003508000f180a40d002208007370025e0800c08001190fe4d880060fb8ec00bc391ea400180800dcd17f4d48078080110b0a618c8052020b8000e6032234019802ab2c002808013bb1ec5648038ae1634002a08164ad00073080a0080150b032eb083188e2f00033209fc2c0082,
  0x80862f00ab1c8036553cc000100802f4d002be0803601ed2c007a4153c00022aa1f9c00b0080b0e90001f4805a0a99e80028080010d0502f8800e082b5c000638a590001608002a50169448098080ab050049e48004080207d0016d4809605eb60007254d98c001e080159100f0c0801208002a1018a7480860800cbb034330805a0808edb0012f4805e08258290008a08096080f70f0002ac831208041e702a690818e08003e51acefc801c0c91bc0426081012f000c9080d408026b301301880244973c0000c08069a3000a88803c049ab0001601c7940068080022d013514803608001fd080026b007889002a081a693001f6480220814cff000390801819bf000002080043f0094548010080089f26279480140810675002bfc80460800509003d6880320800f170092cc802803b4fc002649ff18002e09dd02f00000c80e003f6dc00480f09ec00360806ffd000830804c0812f3100043881d0,
  0x7a1f8009624fc940034080046900369c8012080006708001c916ab810084080130d01399880200963f8002a25d6d4000408096e50005ac803609c4b000480805c4700d1a080ae20a024000c0ecacc00680d8ab4006a0d2438020a080064901ab8c80ce0853ba500024883426f0424001c130b3c0036020f70002c080296908db988084081653d002ad080340801bef00415880b4080404500084080b6019e04005408064c70009048010307b24000608002a500d980808c0803121011d28801c080d531001c508002080010101007c800c080016108004d5012135002a0800e5707f240804c0533b800720800d3d1ad38480380802abb02cf9c806c14ab5c000a086e99f0000d8800e08016ed27dda480b40632e4026201d3a0003204aa1c0634080030108003a9008c65001e028a280032536d1c00040ee884008a0805f8005c08061550157a0803a086ae590000e48020,
  0x801f75013a0080040ee008003e080092f0072ec80160806085007110802608152f3000cbc8004082fc7100036c802c0a3b7c0028026e8c0066aaf89800020804b1f0032cc8016080028708002dd008089004e084be9300027c8014185b0402b208009430021b0817a080003b08001191385e5000a08005a740a44880121d085c003e062a980028080051b0b11988014109c300004082ebb50000a8805a0ffad4007e08000250aa7a8800e081244500011c800408009e35d3d2c809630f7f800c808002390097a8809a13b5ac002608004a900d3b88004160c5001f41d081802b608002775aaa9480180800ab5047514801208001d3029a1880540801d710046e0807208005e7025d4c802029651c0004080099b2ff94c80aa3a166000120800305009cec809602e85001d4080641500075880b20302c401be01bc28004c9efbb0005c0197480006080552b0083b480103c3c0c004a,
  0xca99800a808cc929000018802a18b2ec00ce01e2f8001c48e6a0007e08038c902c60480080a7d1c0094080071f00396c803e0800815006830804cd2de18000208000e5012d548036086978004e47a8a40016080038f02cca0807ea12c1400bc080293f02741c80220800e17001d28809c081e2c90003f0802a11943c01d0671834006c080067f0800a31002255032a080e1cb001390816e081f6570000bc816008008e104fac4803c0ada84005008df2c00280817ab90000b4803208001e708739880de0b7884002a079d0800241437500028082a52d0003c08072691e24001e080052704e960801808004a30df47080ea035fdc027c37974c003601aef8002408000d302a090801404aa580006080307106dcc480940802203001df480320e7f7000960800a7b07cb1c8082080094f07bd80801e1e78540012080007f1393e0808c080063d0086388504,
  0x8a5e1b000020801808053e90336b0800a01f44c00444dfddc00725dbed000240800167080026b022ad900340d0c8000060714b4001e08011a7001ed880ae0ad814003c0803095023b8c803008000b5058d04800c11fc94006602fd6000300800cbb2c91c0844008019db00ba40800c08015f700c398801008005fb2a45a8804a080281b008914801608007db05a108806c22cbf000ec09ed55500000881c2b61554004601cff8003c0800b99039bd0801a0800175009e3c8094089c0af00008480840b81c4000e9101f00024082d4390000f8810c08019c71a2cb08014b7b3c8001e129fac0016080010dc2e560805a080021d08002410094bd01080988c0300002480560800cc700641080c408003fb1082b884be384a94001e4bf1f0005405eb980028cc6af8000c07f260007a044a4c000608029a10013a08004080032b091068804e0371040020080ffa90027dc8052,
  0x932a8006408001a5071b20808c138c5800ac071fd000ec01ea2803002b733800480810d930002a880700220f8005c9538100010319c500170080016108005f300ea51007208b6c400480b357c000a0266280042080118102c9348048081f85900039c801e080002b0565c880482167f8009c0802197003cf0806208388fd00005c80c4081410d0008048420c0d08c003008019930027fc8024080d6d900348c80ae080b54b00990080020800a9f1c3d74805a0800e8700a3488028080059fac9ba8800e080011503a60480100800dab08684480483240cc00b402240400320b16a00006080072701630c805a080062322d920806008006f1018f20801e0ad0bc005408059f5005d1c804808004ff16a86480de4784b000fc580a6801e608003056f17248048089ba0700002c80483ebcc400c49c2f34002a022530000803232002620801337030c3c809e,
  0x381bec00460800e8f13d658807208001d33cebbc809608004090c2d48810408193db0002e083c630e564010202899000160453fc005608016eb0552f881081e97a800ea08021f50908a4804608000c101ca888092080296f09b9fc803a0801105019830803ca7b0080050071c38001c03d860002a55ac34003e5ddf10004c08015c11dff888012102e640020084a1bb000104800c0410d400100804997012204805c08005cf15dd44800a0800161014910809608001913a0c1480b4080132700425481d4080130d010b24833608216af000ca881220803cbf000adc800c085c5a500028480120800907003db88022080032b0049ec80080806ee3007b8c801c684e1c005003212c00180806719000544805e080127d009b708024066d3800e0177e180028080568d002ad8810808054d1018618817404cd400018d074f0004817bb00011608034190239148034080025f0910148002,
  0x80018d021790804c03dc98005c01baa0003008258770001408070080059f093060832c080046959c2b8806c08007b5019e50801c08004bd018d088066182d3c00320807e61006fe8801608002bd009834804e0800cb3004980806008019b508334080547d7f1800480801bf70098e880360851f4003e044020006c51a32800101be41800a89aa95800260466cc00305c482c002408007db0045448046205b18008008c038001c0804df9000d20809e080015d01c5c480f6039c6807a20802b7b001674800c0800251008dcc81026de82800ae09d0f9300000c801a0e9f08001e038654000a04c1880002080276b0134fc802ac0a0600096080028d005f5c802a08007c3003a608024080020b0303b8805e01be9400180802e6f004fd48006086888700012080d2080131900831c80240802e030014dc8032045470005e1df0040014080dd9b002ce480b4,
  0x80008b08000a701d22d029cd7489c03ca0809b6300be20802c1023080060080028d010f5880280800359009798807256664c0078084bef300006c800808002411e7db48096280000732502880040800dff088e6080780800a818465d080da03ca4c002e08025bd006a2080ba36635400140800107021efc80428da9000034080010db34fd8800c080cb17000480806208007130800827002e9d00160800ad900219080300802cdb003b7080380800b571cc04080180827c410000b0802e080074b002cac807408858f500001c831e02bf1001ea0851dc01560800ac105d5d0827c3b5c68003212d414000c1672c4002a08d81800ae0801b0500a634804808010c900148c8036080040f08407080900800c3103e270803c080ee4f001b2880460800b5d0018848024080281f007854801e08006f700391880062bf5fc000c057e1c0024317d0c0048080d7d1000ec480180814aa9002de4800e0801145033f808228884a500360,
  0x8209ff001608805a2f72f4008c08001d305ccec838e16f080007808024af030ed0802639b59c00b8080c8ef0095348038080052907f31c80523744c00020044d80000613ff3c0016b5420800260868f4b0000c480660806b870009b0800c0ad9cdf000008801c15dce0003c0800b996bb368800e46165401481810bc00ba0b3898003608009ef144dd4809e08002a58e13e080400801cf9002e20802c0808cad0003b8800a080480101f62c8092111170038808007c9511c808264080cc410046c880ae080061724bff4803802e52c017a08015bb01f688802e2a9ce4014402a9b4000e0828b430000e880701abe48000e0802a890014cc800608012530017f08010080433701bb70803c05f028002c5c7400001ed0b64c001208004e1029de080307489c0003a08005ab062a3c805004285400525e9368002c3b9ab000c408006c53de528801e,
  0x12ac8400604027840112080028109e7a88132080487900738c811a0824e33000060800c08121cd000b88802617272c002a33f81800548769800006071e04004e19b938002a02eeac00360802d61000bc8800a0807f4300063c804ad14310004808017e12040a0800a0800815007b24800807d6e400240a2dc4000608003370e0548804c092e5000cc080092b004db880800801127044608828c080404304b720818e084db3f000044802a019d900040030d50005428e9d8009e07ca24001e3eb75000363f3f4c001289cc80001c08001eb744ac880360804cfd000c9c801a080195b001a1880cc3783d0005a3d46fc004208017c9003d1880040772b0006c0814e7b0001388186080001f0800175920755003e080138b00cf50813e0785cc00600844393000094800a08104b3003720818c0803379019a5880bc0801e2b003970808808000e3010980800c,
  0x8016d900dd18803402a84000020804f07003064838e053e200122b6207c002e0800c77114900803e071144000608187610009f880820800e5d005bbc80362434c80042080015d01e4a4802c47db6c00c40816ef1000114821e080fe5f000a28800c0802c3500967080460800dab0ec754808008033eb000794803a0802f270314d0807e22edbc00060802f750007088014054a600070c72e400024080585d004cf8824812fc88025e08168dd0006d4802e08002f51e4590805a0f1cbc0050179e3400043de7d400381439840054082bfa900011c81a82aa95c000608002690f288080020310c40018081a90300064c801c0804be3017184803c045aa40002a9aea800720bd177d000004801608129d9000258800e080107300359c809a08009a300709884202377c8000e06884c0010080524b008964806c080007f08001cd04e0e50150080033700ff5480546f855c0020,
  0x81cab700114c81b022224c00060b32680458364058007608020fb043b0c80020335980034080002908005290f55e1001a080277f007364800c080462500050c801c0800c5f023f6480320804ce10016a8801608036ad00044480020800167045c2880240d048000a03ab24000540801f9d0017588018081bc37001818805c08022b701c25080300800859005c9081380554600016080bc2300329480060802dd3009a6880c80236780046080011903d68c801408089db00209c800c07a29c005a08171770000c880ea93a19c038208005990078c080262484ac004608028ed0405d8802a0d98e400620805aa100c8f08082bbb78c00728a7098006e0dbc4c00dc8d9a5c00182830ec00f207e7c000221f788c01e8080035502776c8058358a040014080078b08a4e4803408003475220fc8026cc84e0000c0800925002f78800608016eb0090dc80040810da700075c8026,
  0x8257b90001c8801a080003b080006b041dd5001c080052901524c80c0080042d04374c80a20808243003fd880a208007d3015354802408197cf000bf4804e080002f0f00608020082308f001360807229a4c40060080025734c63c825202798800ba059a7401440815c41000a1c800a08020c50010c8801e0b6f34001a16c35800282c2ba80030292398000c080009708003e5089671000c080024b08003f500f73900080adcc800e4b9bfa00126080058100d24c8408080033507abe4800a08031670703b0801a0800b29009ac4800c08016c309e5b48082750d20004e08004bd02b32c80120b59e0001808001f7031050806604f6d4008a04185000a2025644003236c45800220804ec1000c5480ae0801433052fc8800608000ef0363b4800c4b5a3c00360800f171d3b3880680d7b58000a6bdbc4008c11439400463c29d00086081689700148480c60859c2f000028815c08d46001c6,
  0x9478c0052199a4000140289580012048a1c000a0802405066120805007f9400022080332505cff48008080aca90001648024081b8db00055c805e0a1ef800ba0803f0b006d44800202ca10000408011390cf3d8802408004190547e081220800d8b00f62c8340020ba4007e08637e700006080c20800c0b0e7a64800c080157f001294802808003f5054b94805601f9280048081ec800840affd000180800025080033b1add010040080468d006a80803c08001a30133c8801e2e47b4003c287664003e084db190000b880fa0801849001c44802c0231940016578820005a0800a930014dc800e08207000d6080094d419274822a080033d085370808e08001df0075b482300f052401020840a530002b0827604501c001e0809445005ab88052028c8c001808544690000fc80020800469831fd08058080083f0068a0805a081a63900060c80060800107062220804e0804819006fb48066,
  0x1e280003408001390645a88074039cd000460377ac003c0803b4500108c8050306adc0046201900013808000e908002870c3691023c7c5d2800881097e800202547e8001e080813b00aba4806c082b1400660349b803240802861038c60801008000b57c128080020968b4003c0805f0900037480160800443080045d00b71901081cff68009c080028307ee70801808000c108005cb02b0e1001e123444008c08013d9025e64800c02dcbc00a2087490002808000df0c2d608096034824000c02199c00060801c19022bf0801808004e100312080380c49f000a80800259080036d0075e1003c030c6801b40803e23033b4085a81107d0001e0801b6500164c802808d44400263351f80084aa14d0001c080033b027d0880ae03a92c0024087d2f900012c801435465c0034080012508002950bdf6d001a0807ed3001e7080524b990c00d21488180122,
  0x29a01c0024b15884001e081000300022080466fa17c002008005c9004664801c02919c001e041a6000142dd3d80036bf6474000a9de34800140802fb304507080fc0801dc50009e8800a8caffc003c01bb640038080084120bf3481ce95c7400174050dc800540b191000826e3514003608008151c86c08152080375d00175c824605c6f00010080ce9900381080320860540040080024b007284801407ebfc0006087e38b0000588010104bc8005a08066290026f48030080cb9900659480600800be90122ac801e01c06800660800edb0cef7c80cc0802b27000eac80a403ef84034cc8277c0102836b2000021bb06c004e1f0cc0000408712ab0001088018258a08002a0800ac104e78c80149d0d14001e0264d00022b2aa6c00720800029080009d0d90390092086d3d300018480040807af5016854803e,
  0x8001e7014db48014080904f001dfc800a2814a8002a080430f005b44804a080142f00952080160556a4000252b490001c3a144800320a657c00160800047080037310a419002a0ec5bc0054080b1d300077480980801159001504800446221c00420801d530487b0842606c03c004423c86400540801d7d00863c804008002b3117c6c80c83ff70c0018080348100097c802a12c86000f6049ffc00ae0804a4504529881d405f15000100f975000020d357c00dc0805abb008124805a028e600030080062b0150c0801e0c8274005408008bf0028d480240800eed242b44801a080d02100022080421b50e40030083f4550005bc803408000bf8cccc480087e78ac003c08097a5000b44802e0e7d50014a1bafec027e01b560031e4c133c000408c6f8f000024801e080017b070aa0805602bb74008e080d84d0001c88300080f08f0009d8807a,
  0x80011b08001cd035c910214047d1802664453fc032467f45400521a88f0001e0815ec5000a5c801a07ae40003408334d3000138809c1e426000200696e0000a0800277080051700f7bd006e0808cf3005f50805a9518fc004608020ff000c308036127c14006c08000650282fc800634f7a0005a08a9cab000024804208002f5007728800e080035507dd2c8016214620006c87f64800d2251394004a030eb0003409c70ad000018800e51fa9c002a142fa8001608006a304890c801421710c004c4f76ac006008003059611dc808008002ab02efac80c4080a45700027c8024900cb40018053f7c00cc080116300e55c820608012cd004da88168081c40f0016a8812c0802921000c8081ba3e5374012844f47400b84c9d040002082e3c10002c880040807a05005c40807e4a943c002608003cb055ec8801015b38800d20800bcf0038dc8018,
  0x80165500308c81140800653007274800a0230a0006e02d26c0004133be4004e080076d010ce0808a0800f0d014a3c803c08bf74001e059268006c0806c05008580801408093ef00f72880de04c9b40028042f54018e7ff97003e808008bd00e8e080c208004ff05a2d480349548dc0006399e2800200820197000b08803403e7c001281ecdf00028080013d080028105b861002008008a500a42080ac0951f39000018817a76b7d4004e021d68004a080109301fc04802406e7bc00480802c9f02dfc48028192ce4001208a1cb90000788002021fa400300803277012b74801c423384003208008ef0dbb988046113c7c002c0800e0969041c8012080098f0ca0d0817a024afc00460800ce30013508002025abc004e080de59000110800c365d58001e100d2400181391cc001e08037f7028130809414a0480032929e0c014a,
  0x29ef8007e08000892b81448030086f6d3000024800201a4c8001632eb24000c081e121000414803c090cbcb0000548030080118d271d7c802a0f6948001808000e30800347012859007e08006ad2c2614801e0a485000600c0f3000203e5d30004e0842d6d00008c804608000a370a6e8803c182e50025a0812c9500074c80fa0802c810006a8806c080002b080032b0f609100f00ccab001da08f964010a0803ec3000b68803c3ebb10000c08000fb08002870238190028039d08003e08001bb017bfc80280801f9700105c802611dad000fa898914003208013d9391898802408029c3001070800c0822f800160816025002fc4803819f52c00400802f510310d48012080012508004b1010f69002001ba78031e0508ac03cc6444bc00164b4cc80012080b0cb00275480c608000710c2cb8800e01a1c4002e081794b0000f081040c735800700800aa90158e8804808048b901afe8806e,
  0x8003a116fff8804a08e0b3900004c8054080094d004b4c8010424e54001a0800c7714a89880160884fd700008480320803cc700927880100800175027408801a63fdac006408019ed019494805008008330190f480e412043c001008021e5002a9c800e0485480120d3457800460be1f403f6083ac6300009080360380c402286ab86400da0801087071ea0800404ef1800ce081eaf70001dc800408000e303201c800c0811d250003248074080a2f700161c800c023c2c008e068940005017e6a000b80800a9f1ad270803e08005d507079c80185dc21400400800e7d3d590c80c8080159b04172c800c01bb5c001c08bc8fd00009c805408002952fc1fc809e0801ebb0d9e40804608006cd07641c8068080017b080036d00b0ed00c6053af80186081f7cb0000748394081235b00240c821e044f98002a08022f704e20c807e44c0d80022080101f000f2480260807a1b0020a880180c4d980028,
  0x25650c0018080008b099864806262759800340800257650e20802408005cf4da9188002080042d050fa4804e0803cdd0288e8801e025724007201a438004c080097109dbc0809608008cb1d121c80260ad07800060825601000164803a02cc880044bfa2c00054081fe79000ef880422a31540004085e3c005608285350000a080780800d87011e908054127b5801fe08001191ce8cc8022080ed41000af88068080221b02b168802a0800e270eeae480d808142330001cc84320802353014e308222034b5c001cadd78c000e0201580016123a44005405fa0c002c0806187000eb480280800119080033b01245d0012080007102c628805a08000f1080010d02a955000208009a30027e0806a080628d00114c805a08016f7006a98800608453610000cc80300884f4003c0cb9f4002608004c100a7a88016080e9e7006924803008073c1000294801808030b9000a74808a080020955d7a880a2080f69b000e9480f6,
  0x8004b10065648020080110b00417480280802b4f000da48074131924005491e134004c08001a3012624801e08000973c7c38801e082e04b000564802a0800d4f0023b880662657ac0044080016f08c7f4800a2b6b9000420767ac004210b2e80030105e5800b0381c28002408008ef05198080300800ab553036080760801b3701dc0480e00608fc049c244e0c022e080065b05c0a080c686e5fc0012080bb69001830800c02299800080c8df8005a0801051062324804808015170022c480162eada800025b18ac00baa32aa0007008004490609c08008023690000c080e81b002978803a0803b1b000834802c0929f0100003480240800a31002b84800a080006d08001250b775100080802cdb0188e080ba0802275001e2c801c100003d2752bc807e02ba8800140a12f000540e682800ac19161000180817e870008a0853407870800025cdf2c001c,
  0x6d85c01de08001f705b77080260207440004080016f08005e701043500622c2388001208108f5001b7c801802fdbc001008019150012e4803c0800d690073ec8108174bdc000608068ed000330803c08000c121e44880980802ac504ee088028084fee9000078803c5c97c0000e0800bc3001ef48010080130d21d3ec813423635c002808003a1299214800e08000c7080013d2ba711008a0804e3700bc8480040805b9700b40c870e080107b0314e8803c08000250c3000804e564bac00140804c0700a8948004078354000252e0d0000602b69c00161f59d800d2081190b00011480622dc17000720800be113c634800a080f4ed0041b88008080094d79cc1881501a1298004802a7d800ee08a1ef10000248018086cf7d00015c803808001070837a4800c08030cb03a00c806616b2d8007e401fe400cc0808eaf00037486840800a13006bbc80040976845000024802c080281b003b8480360ed910000a,
  0x80013707de648024082242d0012d48036080170f001c408078041e3000582f6220001208002a1033504804e08014d500d6e080480805ea500d890811c0800623007ee8811207f464014a08013ff001620800e08036cd00280c801c75ff6c000808003ad003d248046249f3000060800f6700a7f4800808002ef006e248082081165f003450808408001df04423880260800cc706ce8c82d00808ad1003f04839a09dae8002c10181000640802b3f05eb48805403fd20000c082c2870000d880a8080146f002e38803e258fbc0006081889f0005508066080210d03ea34807658a0e8003221cd3400040a254c0006080003b68ed40805408005290266b880380803d97002b48806408001510800427022ce100020fa09c00700802ce100135c803808002570e47dc80b80df53c000e08003a90df40080a208002410748248040080109d198aa48018081f60700044480d40837340202083367d00006080860802753006e9c8324,
  0x86ec0b00012c804e0805209001aa08014178d18000c31042000160842253000324806c0c7ac4004e01b9000002052b5c000a0805cdd028a28804e0c9aec0036c74be0002a05792401227bde3800644e348000aa0814cff0001b480ee080032b01cd70830ea701c4004227bd70014e095d54007808157c70005c48030080405d01431c801208014bd005be08030080036d0042c080140802033001318802202bcd40044033cac008a0800a75107be880b40800a991ecf5082c2080003b080010f04fa7d000808001a550ea44803c0ca3407000004809408054fd00567c80fc091c2730000248042c0e52000363330cc0026120ae8003408003fd5d900080260f8584001c3931140014080739f009a04803c0801a93000d9c85100801e95029df4800402f304002a080010700f960802a0809aeb003f548066080044304a94080080800199028e5080a60800bdd01956c8038,
  0x801c73004350800201d35c001c080139111e2548060033024000c080062b0026ac80180818bdd0000cc804e0800fa70057f08084bc8488009e0800b574456f4802408497c5000184834e2d85a802221a7d7c00640de06c000c087178900017480060804031023538800c080025912b6a0803e0210a4000ad7b7d0002a080094f08eca48080080148d0050ec800a2a4b78000c03ee50000e0801d09000e848004080281f026a9c800c9d29b4004208003b90395d080c608a9ad7000084803e2088980036082bd9300095c802e3c5280004e3133bc003605bde800060b580c00e60faea000240800137022cd8806412b0d000e403bb680030080015d080033700fac9009e0801093002b24812601b86001142388080660080554f00f898801c080043f018b408006080f4030045b480244b0c6c001e081fe5b0000f08020080067f0f5bf0802a087310300002c8010,
  0x80002b0800067beed21005a276714000202e478011a4a15e4007e03939801780800419581bf8800ec02ddc00423b7db80004080b6ef00126080380802d1d006190805e9f4a4c00200802eeb01421c800a0807c730079e0804e1ef00c00560806b110009c88040080205f02ab28805a08002c5080045500f7a5023a082457d000330800e090bec002a068c00003c4a29a801e40771c00048080092f45d7108018069900001e064f5c00e0147614034839421c00960490d8001808b8e4f00005880880b011800ea0349740048080091d5fe20c80120826bb70001808032080df33003d9c8012080033508fd68803a0919440042080069d0bd000801208000b5024654806c0801a23002274802018bbfc012008017e100cea483cc0801b3700362c80280800233011964804206c078001409dee4100001080160800b650576848002074440000a080705700ca2c801e,
  0x8001cf00c36880e2080015100cf6c8104080118315f55481d403a97c00520340800030080005903c7e0801841fb5000080366a0001c0a4c280066abea3c0026080c577000850800a0e051400202204fc000c0800223080052900bbb5000c329d140082124e4800140800fb505ebe0803c0800107080038b02d86900d6066ce40132080c4570071588036a0ea44007e10869000a44d4e4801ce048cec01cc1b885c00c2091f7002620811fcf000144805a080038f009318801a0809f91002a1c806c1a132c001602a6c0002c080035932b53880300810b5f000278805802f9b8003c3791a000da080026519698481a802118c00062ebab0005c72c92800ea0895db500001c812a2e6b9003540269e8007424a220003c143278003408016e112ff0080c843d47000640801cb5003738801e0833c0b0000fc8006,
  0x1bee40066b7ca10021acdf3a4006008007f726469c8014061d6c0006080eaeb000298802e08005cb0026ac8032080022d104ca8800a08029ed01316480aa042f4000ae520054004e08062ad0009b88150080a28b0085588010080c97d000498803009a0980012080020b1babfc8054279f9c00060800083402bd0801e080da8d000564802a386f40006c02bae8026c0903acb00005081b00801b550029f0815a0648b40342123f48000c08581f3000060801805e410000208009ad0130c4800c0800905405dac802842738c0006080033700b26880420800a6302948480180801b910b4954805008045c700144480420801091002560807e314e1c003614f318000a063c84001e05e638004a08007ed2f83e4803c254524006017967400b20b8098003c0c0d8001640450580066080538301165c8028080b22d001eb483140be9fc016e,
  0x80202701d46c801a0d39a8000609b384001e05dac0003ab8569c000c08d399300003c803c0568ec00120e10a8000c04e48000629ddeb40024155c140010064cbc002a185d00002a089796d000054801a0972dfb000028826a0802f2904337c8160ca667404a0080024b06aeac80100389dc005a080025f1c629080140800377006298805808048590008888002080006708000fb02948d00de176de80010019d580032080b26900a87c801e1c7c480022087024000c0801d3500b51480440802da90006ac800a17da800008080038b463bb0801608195830000cc802007ab7c0004080159702525480d208599c9000228803c08002f5d3656081f408130cf00062880902662a8001208001cf94bf748028d6caf40014080002f08000b50bf7ad00ea080139302094883b408000f10caf00801001dd60002a0203dc003c0803be3000a8c8018081fa030003e48044,
  0x801c0903e8c0801c16fe78005008011451453188012080da7d00010480040800fbb315d1480422178480054aaacf00158080862f000260800608214910002ec80100800d550376a480142a207400220800d8111ee48804e08012bf00132c801a081222f000ad880c0131708015605885c00fc0805f6500266c81780b61fc00860801b3b088a7882e2123754005a04a0e001b00c488000400801391004200801e7317e4006e08086c50001e8805e095e440096080006d38790080489f7d700024042798000804308800340804771000870803008065710006f0802c02b80801321664ec006461c104002c079ab401ae080008908002770654d900f20b714a900000484424622700164069cf8001c8cb6500056053e340036080f7550009b8803c2563a0003c0801a6900177880880800059036ac880440d48d000101aa7b0005a,
  0x80391d001b84805c47b684002a0800c07013f0080fc0800a3db19f0880f608007db26d00480166ea570000602b88400021f64e0000a0804409000564801e0800f47004fb0806208001fd05d1048070080143b00a80c82a80800ae701c30482380d3014001a0801d890018088046080062b0034a48068875134001008003d716a28c80687c147c001e080043f0034f080100f3f9000a80822acf000900801e05e4f4001408000ad08003c703aa6d0096080928300025080dc0e63b802a008026050efd48801a082b0db00008c8030080358d008564801851e044001e080013d00d73880160861d0b0001d48036080118d06456080ae03f0e400240801a6b0024e4800208002812bcd48801c0804e79007b0085160821d5100137481440805713002d9c803c4c2c0c00084a4644000c0800ceb00b7c480420800779a68cb8808a081f29b0001e4802408006230181f480220851dc300019880b60800d2b0159dc807c08080db014de48032,
  0x80004721f690805a080078b46967480440911b400420803bcb004d908010501990004e02154c026c080a5fb00083c82860adeb0005c080085f0086d880400462d8000e0a2944001e11db6000d60800dc725341c8024080096b01578c8036096e40005a080366b00273c80c0608ff40018080ada10004a48054157be400320801f4b03b63080060801d230018ac80484b6a7c000c3b6024007008089db01008c803c021294055408007610020d4803c084a707000194807e08012bf17cc18801c0800595080069d00381100b01b2990016c2b585800ec080b7a9000160807ebc2b1c002e17e4b8003e0a3c24003a55534800440803c65000890802203360c000c080777100090c80380835df70000dc800a08009ada8ac50800c08024dd0068288008080214f003638801827a86800100802fd10075a880620801a210b1acc80521367d0005008000c10872308292,
  0x8087400e0085ed40070080141b018834801e04d6280024080134f0d06b08080086523d000070805a08011d1000db4800a0800139025e48805c080011b0ffaf080220368f4015cd9df0400023269300120080051b10c2b0806a08001611bb694815e0856321000040800c0803d43017908806410b4e000184cd67000ec0eef48019e041f0c006008191170008d4803008004b10eb01c8016080177b01923080260bc2c4000a08090c100039080382e840001d408002b323475881c0080041b006b58c00c0800c310c294080600805ca7000c00803c08000c1104d7880323ca5d4015a08010030790b0811c08039e5003dd8802a0800e2f10f2d48004080664d00039c801225e28800980aa82800d608351430002c4813815defc000808034e10012bc801e022d20003408005770c95b880b67a1b6c01b4434db40086254f0800ee0808c1d006cfc8032080099b05ceb88004,
  0x800805006fc082220802777000aec800e1129a000160803cdf000744804806c6cc00c808020ff0c48ac80600376240052100015d01df10801e08003350259a480b608038710519e8801c080109d32163080440801f0100455880600803feb0006e88004080f1e700030080f21b41e40018080103f00d5a4840c050dfc0054377d6c008a080029584a6f8807e08057a9006d44800202433800728c0eb40096084f2230002688054082a8e70000e080ae243b44020401c54400102f46b4004a0c6358008408105e9000640803a5a41c40006082988b0000c0801408046b10008d8806a0804d290075e48008025c04002808056ad022a1c80240802a890ce4cc801e08000ad080025901dbe1003808002830140f080ca085100100011481b01e7efc043e080007f0ac800802a1a4d44000608006a1257ee0801a022094000a080179f0089e880c831ec0800180800b0322734880f60822d0f0004fc807c,
  0x853ae900009c807e0804c55000d08803e3bc11c003a2579880042080014b01d97c8038081a70d00008c803408001330ededc80060805f11001d7080c00b3d30005a1efa8c0002080222b0091b88028532c3800a21e3dbc0060080232f00111c802c0803e0f02971c80c4041b2c013a08061e10017f0803621d99c02be0c23f802a60800c0b918ba480d608005271fe27080480812323002ac0806e08000d30215a482020805dd300696080720828bc5000c3c80081734dc003008004eb0700cc80040800aab0181a4801238b9e0003008003a100cf008024127428000e035e540018095a2c00645b5b64006c0b28540096080079d2765a08012080007f0dd6c4801a080004f1c767880043b7840007a67de3c004808002bd2179dc80fa08001cf01e3d884100800cb5169fe8804e0819fc90001048058043d1c0048148c8c000c08003b93f7d0480564f4a380064,
  0x167fa0000e039a0c00100916323000024806808a7ac004867e54400120800a9701a620802a0f5974003408005cb00266480d8080057722526480c80845037000034805a0802ba30034708004841338004e080003d89d1a4802c784e74002e081646b002238812c080135d151080812e0cc08c50000048046080094d002298847a0800e4b001ca4802a080016fa59e70807a0801ab9006794800c0801b7f0255c4800408008dd003dec8002080089b012278802a08009770376c480480b7ed0100000481fe0800bc307b388818a997df400141e85e40052080af990001688030081ed03000df8801e19e4bc000e080092b2392c0803c15ee18001c122370001806df20005a08003fd00d7ac804211a64800206195c8004e54fac40288b163dc029a0857a9d0000588012080bed9001c1c816e5aeff8000a1c87a4003608021b307b858804808092c30090488038086d1bd0000288052,
  0x81fddb0000d8805c0821dbb001270800c084473500009880240802807004a90801e08274c90000bc80240801b6b04e7cc802e0800be1012cf08020083165700077080300800e1d2861308090080d50b00259080641d87b8001e0295d4004a08029d706ce18805e0803661006f3c80200473e4009c0805d79001004834c04d61c01640221b4016608003b9021df8801e4b3c84002008006a1037ba4801e09470000cc65af88012c0800c77004ff0802205c4b400148bba6c002e119e38003c08006bb12c9f08030019890006c2052d800027402b400b20249f000f2149b0c00e20490f8000e084f45100004c800a3e6bc8004e1460f400a80814783000114803e080259f02ff30800c0ca178010608000e5026b5c8030080016711dc2483320a688800e8c28848024e0800029080002f06e87d00ee11f1c00002082cbdf000b3c802408000b301beb4806a,
  0x8004930833548028080004f051114803e083bff90006b8807008001a5010b78803c328440001208001cf00c33c808a08002ef08003d10056e900200851ded0002a880b209ac05900000c801e10ea98004a0800923004364808a0809c9700f2808036088bb4f00001c8030080608501eb5c80ee0800f4d01042880a80808cf30001c885721428a4000ca88aec001c08044c900110481200cdf8c000e0805ea50050f880420800b110091648034074d8400060801091211200802a080052f026a0c80080b9dc3d000004803c11ae9c002a0613f0001e07bc8c00cc02c03c0058080e61b000144804408000430800061682b45008208000e302db4081ac0802e57001c188054080100f1e93408006089d5010000448022482df000a21f137c0054080a55b004e24800c13949402be080064d71793083c0087dc5100003080380800d55008b00801e1847e400060750e800a0081d53900154880902fe788004a5fd44c002e,
  0x8003fd458094800e080fa51000380802e080788b0018248054219d44005a0415f80068080032b462c98804608145390009cc8042136368004a020aa4000a080cdd9000240802401f7b8003802735800040852d3f000180803c080006104e4c8811408000250691e0807808023c9000ff080aa0800515004664805a081610b0006b88250080c8e700082883d411ff2000940270d800020884c5300002c8070dacd54005608001af079108804805c52800820805363018a2c800c08055e701eb1c80867dcbd000488e8320000405c4a800240806d25006bd0801408a1573000028800c0800b5d14f710802408001a3080025103c6f900180800ce30070d8801c5e6aa000660802eb108100c80c808000a312097c80e208000c5019d40803cd8d368001418b920000663394c001019878c002a08001f70238e08012085f4df00003c834a0800d8101770882a60801a8901519480640a880400f8,
  0x220624038808000350a4d2480206eea740028867dec004808012fd007374805008798cb00016c82c27af250013a080259d097774805831b03c005c02555c0048248f14004c08808c300003c804469d834007c084ae330000fc80c0022e3c00120803e09001ed8802608010c100ea74805808009357b37a48060080472f03200480b00800a57983c6c804e080092503425080fa080273500114c8180729e0400da08018370098f882340810bbf0011c082e80801541000fb0819e04c46c001008001c900f90c801e0800595004cf8802c080014b19070080b2,
]

theorem S0 : RSFrame.seg 52065264000000 52065264998150 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104051454114411450011551551514411555551555455414415451555515451415514555551155555515514455414455554511515555414154555545451455554555555555551515551555515555455515555555155554551511555555155554551454455510555514544455555514515510545555555451555515455455555550550411555555455555550515555555515555450554415555545415411514515555551555555551555555454555455555515555514454455555555555555555515555555555455555555515455415515555555155555555555555555554555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065263991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065264000000 52065265000000 52065264998150 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104051454114411450011551551514411555551555455414415451555515451415514555551155555515514455414455554511515555414154555545451455554555555555551515551555515555455515555555155554551511555555155554551454455510555514544455555514515510545555555451555515455455555550550411555555455555550515555555515555450554415555545415411514515555551555555551555555454555455555515555514454455555555555555555515555555555455555555515455415515555555155555555555555555554555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065264 * 1000000 ≤ n → n < 52065265 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065264000000 52065263991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065264 <= b) (hhi : b < 52065265) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065264 52065265 RSData.cov b hb hlo hhi
