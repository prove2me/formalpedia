-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999887
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:09.943626+00:00
-- url     : https://prove2.me/submissions/42cba4e4-9ea4-4e8e-8cda-0dd12eb2336b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999887. Every even n in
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
  0x86fd80022dd784c00420800089080010f1a9cd1007a24549400a6100d7003ec1b930800ca0818c5b00243c81dc09d90400040815a1f00077480061af388004e0bfa84001a06e5b800360807219001fc4800a06a9f800381c376800b80800185072108805aa86864001422a4dc005234d4d8004a782ce400760828e2f0007c880780803aa5003d08801212474c005c0820bc900164c801208000a7080030101f0b900660800ed1007f3c8370111d8c021e080478301c69081981fa0c00160041d0000920801d1b0bacd4809608035710135b0800a045a7400a208062170003a880028d1d44004c080019908002a501f0a50054080396b03911480060801609050898802008001c140b7e8801c062d900050080013700d9d0801c245088000608041cb001584804408020ab01d2b4804608006b9bf72b880200800599003c08804e0e24ec009c08014cb06f83c9606,
  0x800257080025f072fc1001808002230417f0803c081d4290001c8800608011c31c9c44811c080090504a00c800a08002ab00f0c080360800a9765cb5c803e025138002427e110001c0835af10005e880ce0858f7b00023c802e2160600018080159b006e1080960800955022d648032037660015c08058f100270880520805f350003548030080028101b2ac80a208000170e1c60805008073e5000580803008044d701ec208204059fa8009c054aa0042c08008c301df78808e08155110000cc803008008f508117480080763cc0034080949f0021cc803e08006119082a880220571bc003c7d6094001e31b4e0002a08000470800053097f2d00300802b3f00180c806684a2600054daa828002c180320006a080071f00363c80121a2cf800380805dd3025798803608059db0006bc811851f96c0242082b67b0000c880580801d39030c18800c0801b3b000e10801e080486b0003fc8026080055708006cd0039c90018080582d0018688030,
  0x813af50003b0802408027d1000788806a0801a2100ecf4802c026a74001cbe1a3c00420803209000840804218eacc001ea56000005413cc38000c08014a100dd40808631ae240004192174005003ca6c007e0809d2d001510800a1dc8d4006c063d5c0020080b8f900129481ae0836451000228814a2abf0402045305d4008608006851671e08022067434000206b91800fc08016390072e082041a120800720802fc300275c80300803a790122b4803a13a8200138063e70007208257530003548054080658f0091ec8036081e60d0001c880080824a25000398801e1794f4002208012730011e8800e2af16c005ebc3250000801d380000a522eac004a10acc8001c0800611007ce0807e0803d970028a483440871c0b00009480120800a7b002cf8804e02f04400961c4ad0005a080575f015d9c83ae081073f0005608070,
  0x800e592f21d880060283dc003608034130341508064094a4b100001880920867c4f00002c80180809343005d9480183a5dfc000c081267f00047c801c08005b307346480120827c83000c30803003b2b0018c080015110d598867a0809025004fe48016080137b000c788026084d72b00004c8042b1eaf8002a0801d35015dc4800a080008908000df0bf9a100200801ad5001f60802e082218f000084802a32cdf00002080044509154c80de9e82d000240808c9f000668804608004270bf61c80300a077c003c0801cf901578c810a0e0bd0000a080611b00f8dc800ea4aac0001e026c540022043d40001e080457d001a1c8042080033d00f300800e8dd12400100a5247900000c803e08000a318f448800a080014b00c51c809e0804c21001dc88022cba99c004408052ff004aec80840803c7100539c80b442154c057064b7e40004086acfd0000fc8006255c48008609a7fc03241b10dc0042,
  0x9a20e10000108046066ec400a808001250138e4808c095c2c00d0080c5a7000e1c8494083d57f0000dc803a080be9300732080020800223008714802219f2780030093b0e50000188056080247d0011d480a6080c3d1000cc0801e1e57b400363ec4a800e6080020b04235c80420812d610029c8808a08020b901d17c80468eb6a8005c08004071e0d9080a8080230901e4a0812c0b6d68000c0802ce900acf080880805abb0088e0803648b0dc002446cfbc001202f62800380801a510131188190542f88000808009c71e90288028c6049800023482b4004c0824a2d00012c80c609a2f0000e92cbdc06ac08003558f76cc8008a0e01c00220800b47b5b888802a080e4b500045c80300916d40026082bba7000118808e10fe0c001e08007b5011a90803e1720340024080922f00d64c801c0800823085554802a080094f63eac0800e2bac2401903f49bc000e,
  0x8005ab008f08802a08005bf0240a4801808016f7290b54801866217c0010708b34001e08000c1023ce88014080061f002480800a0800935018fe4801e08003019a70108056082566700053c801608016b51d80c880ce14082400d608001857b1d10804444a598007c08007450108908008aab580000c0800dfd10d0a8803a0e7da400a210d370006213267401b60800bcf0b7e808028147b70000e08009f7098a0480100800049080004f068ed50162848f10036e0815ed1000ff4815c0800107a537dc803a080618b0025c880960800821003ccc804a0812f31001f788028080051b0054a8802001c918009a0a5c24000c54a59c0054080062f00252c809e0203080046081d2430008648060080092b0029dc800c3211bc00a2a10a0000304f1fa000183ad430005605be8c00120828ccf00052080a208025e10c0f44800c080250700065c80121c6ba0001845cd700030,
  0x881e8002601c91c00be9acef0002c08055a902315880282a8e680162259a1c000c08003cb13c73480c00826f65000114803008000fb6275dc800e08377690000b0807235ad0c00061591a0003007ba00001c0428880054080103f0a5f60801a08001a5010bbc8004bb314c00061aaf18002c0800b8900658080d008bbb6500006082a6080686300ad348212171650008e06096c016e0801337029a48802a229df400260816f610002c880040328b0005c080078b285e6880600800e2100395880ac08000a308000e521c60100320b43f400660806b0f00c1d0802281b124012c08015cd00d9a480480800095b69d9c810e083d9c7000078802608f6bfb00001c802a0805d47010bf880123b1ebc000c08512c900024480b40804a810010f4802a08006a1008d5080fa08018d100bc4c863c98e77c0048cd404c004a0800ce300152080360287a40010987bc4000e,
  0x80f0d300490080460800115080075501a19d00b408030d1005274805408000df371f4c8008080193301804c801c080b2fd0024fc80b00c787410000048018080702701762c84b408007571187c482c6081d7730017088012080008304c1e4803008003b357da5c802e08001cf2fbc688050d986380024080062b06667080d6100006b6e1c6c800602e6f8004a13264c005a08017f50abdf080040d5eb8002a0276b4001208001af0481b0800c080aec5004998802a0802b33039bc4805c08113ab003224806079f75c009a0800043119cb8817a08009e300d08c81280800c8300179c803412ba24001e100001d5743b08050080a6ff00023080360801459001ea480120800679247420802e436be4009208004c70091608058081f55f000090803c0812e6b002f28800c080005308000e31018e1003615ec34007e71ba28012808ce023000028804e068b7c023e080084100543080aab760bc01de080032918ee808044044588009c0800419007dc08094,
  0x80329f036e3482fc05686c0132bb857802b2087bdb100010481b634fe8800b8926ad8003c01d820004401cc78006c0800373d114408018088ab000121ce5e4003408bcb390000848050080db170003048070080006702e6d4804e08227fb00013880500818e870006988012699a9c00340587ac000c080692900093c802601b158001c136e60008a02c49c00720800bc3012be88044080016700c6208022c40704004e083ed5b0000c08030658920002c0803605001328811e0806e810005dc882422dbf400465c60580008080020b36df88801008016ed00fc7880140be9a0000c0802e9d011378801201fd5c000a686250000202437400540802f75003044813c08018d9001e3c802a0800ab50072a880065da7f400020818afd0007a8800c080008b0884b0803a083f8a70001a4802a080093518f88880020807d3f00043c80120828f810007408060,
  0x802737053534805a080043f080050b005bb900840a6535700001087d20673bc003c01d97c0014086c35b00004c807608000fb4768e08056067dbc005a603700000a08011fb01e39c801e0802c1706a4d0801e080020900c5f48020099ee4004e08358eb000068801e35d46c002acf924800040826f33000300803208015cd04a6e48024083b8c70000dc805a9f8da0005e080c01300251480a81000013100001d164a6d003008c785500003c803e3d9a38000643e1cc0088080336b0008dc800e08002652be68080b80800883002250801e28e8f4021242e830029e080026b02a0fc806e1cce9801ce08103cd0037cc81aa038d88003008016f92cfd888040025998006c0802cff003b10801e07ba5c000801a5640046248e08000608005f3008664801a080f91d0021e8801c080002b09ab6080c808097330006b080280800107019d4080ec080098900daf88088083ea4300007880120801f0d011d2480c0,
  0x80ffa90004a0800449b198001a0800e8741872c800408004630037bc803808351c003a023568007401fa5000a002ea70001e0801bf701470c80a2080006708001b103f57100620fbc7400160801c8b06e460801408001df0292488046841c1400362be780000808006cd725e9080164fe024000e106778007008062fb003408802c0806443002fb0809a175e0c007e1341c0001e1d6964000e7e8248069c0800053dd71108052080268f000da4801a055f8800040802b4f001110802008002a50703d08030692050001e0811f75000464802a08160870009e08036086dab300004480720800d8701a9908016047c4c0006442a2800a8404ec8001491bce000788e35d0005208001bb27063c802c1ba07c003c058b7c00b804959c0054201f3c010a08002a16370108016080093503ff848002bcace0001008009f5003b40807a,
  0x812b6b00102c80300801db7005b14801a0808335007f88803a1a77ec00b4085689d000054800c080016f16110c80085057ec00300800067080007109b745005208001f714ebc0809204b4cc00240faf4c00cc0815bd1002734800601b770004c0f313800b47305f00152094dbc063c0418f4000a2e4100003808022bd0244f080160801a7b0130bc8024080006108001c9072fcd003e0800e7101d06080280800b9b00591080d4035e48000a080089b0285e480262159a8001e02420c009a08236470000a8803008001670762d8800606ff84005a038e98001808003d10043988038080150508aba8800408002e3044190801404cbb8010c080019100cd50805c080010d055918801c071ca000440801cb70072b8804c080045d006840805a08ad17d000084806c47817c0150667fbc04e608059e9028e78802608008db0c556c804e026920009008003294d39c08184080016f00ead8802c,
  0xb4522c007404cd7403f00f29b400781d354c000a08012cd003690806e2992c40070081118300279c80680414ac0012081cc97000ee0801c199f38004aacbc7400240800db76d65dc8052080034701951880420837a0900006c8020696b6c00580800c0ba8189c800208007d3003a7080fa08160f1001554801201ef18007808012b5058ab8803208026ad008d5c804008002ab04ad54802014e7fc00b808000a717ce5c803c03e064002c08006c50dea34802a6c4e50007208005ab06a04c83e20800083080067902a88900020e9d14006008025cd00071c800c0bbd13300000480060800133080015b1197e100408ca2a0000c0800cfb0be90880a808106c700010880e6080215b0049c485ce08000ef01e09080060802263019524803c080017f2e425c80060801c33005640803c728148000e081abff001724802e024810008c0801dc506afb88030211c480066a8d70c00f4080059584d4f48024,
  0x8002bd0224d8809c0800af3005960809a4039bc0116024dc0037005b920017004768000b8080017f1f7550800e0806fe3012a24801e01acd80018021508000a080123101509c800208006a3009a70805a0800eef00129480280806179026484807235d2b8005408123dd00072080300800d8d035e808020080044fb717c0800c087e947000038809608b0ac00220830d570003a8803604eb04013e01fef005de17a01c00521f53f0001408014b73296d880100800a990170e8800e9fc85c0018080d7db00110c805402ca5c00160804f75017ce880382101d80046081125d00030c82c00800869bb33dc80360801a93025960803c08000e5080010f0474b90004080077396d620802014a6a0004c080f8a1002508812e413fcc000a068058005c0802519002ae080a63771fc002a080153707bf008066027234000e6675280066085da4500006480220800acf0017288276,
  0x8a62b90000b8802a082467700044c830a080109300cdb0816e080107b05ac848132653d30006c913e18006e086e46b00014c800a5e57f8009c080019900ca5080083180e00058080026501833080205371100006a650dc007803f6bc00649a61640074c98c8c0010091ffb100003c805c080e243000ff48024094341d00001c808e0f10680044737200002e0803d43042da481821059a000a808018771cc9908214024a6801880334e8010008024f50226f8833ecc337c001608008e9006f908014080015d00a7a8801c08040a9009bd080060807baf00d71c80060800295009d0880722ddd34001449687400900817c950003c4802e0510300074ca67c8001852a4f800287741080038080110b3d0b08801603b2d4001a744a880070392f88009e94d5fc00e20289f800da08200f5000a5480300e3a440036,
  0x800cb5308aa482e2080045d01a6c8823408006f10d15f08198a97180005462e8980040094c77f000018802c10000ef265100803a19c83c001e080003d080008b0c3691002a08e44c001e080d7b3000e40802a4a4c8400320803139025fd88010080006102c80880120801ea10141b480723808e001740800b110c6cd8801208055630007148056071b7800600b6df80018080aa83000428807c3d71c000a819e8d000b6080037138d824802a08225490002508004084ae0d000288827008035c3000768827c037a7000ba085622d00009c804e080010d0377408062080025700a6cc80c608002a5010e108018893d400046080722f0012e4800208028310017308028080413b00042080923d3c7c000c080051b00bbf4804e23ff78003c08025b1028e108048080035903470081385a053000288d9cc000b0080335b004060801c08256c7000318801e044ed4001408030d7000c74802a2d8cf0006c,
  0x80da5f00020c80101ac6dc000609e040001a282b0c00f008000970350d480042b443c001e7e6528000e08030b90009a4804002c67c001a50c9d8001e0bbc39300000480840800fb311470c800c08037d500088c80760802ed3000c30804e0423b40018103cbc005a0800dc7003d50810408069290067a8808807fc6801be1eec74008a08036cd009a5885b20881b3500008c8012080028d5c906080240801c330ae6f8809a0c2514001e046188001416ffc0005e13454400660806be100076880300840d5f000228800c0801bd90ddc40801e080c019001b54800608003fb1802b8800e2968ac00b805091c004adba028007e5e7dd4006409c4fbf00000c8078045744002408002f90093fc8030031cec003c2ac4740012080013d084120803c0c18180098affda800520762540060080374f00297c80a8080594b00b99480d4,
  0x800a751a7034800c0800f17055204806013a0cc00c00800e7500655481c2060158055e080551b015d3c81444683dc00100800c5b005f1c80441435cc004608003ad7d7d80802431f0c80048038568002a0c34a400140801319002d94800c080de830043fc8004201054007e3e91f0002408000e9080016f018679007201a22c003208004c101fe808010080009d053ca0801e080e34d002c4c801260ff000084080275f0888d8800e04bd1c005e086fd2b000060806808001e7020cf0801e0800977006334804c0c449400d80800d030027cc803c080052900b40c80444a2c7c003c080377f053ccc8070082ffe300009c80380800107080015101a235009408003e5bf9a248036080025700aa708032245fec002808005b3003f24806e08011c5004de0812a3d5c0c00fc0817185001134846803bd6c028401a9fc001e0802333029c8080060808dd900026c805a0800a6700ba40802202c6940008,
  0x80069d78852080a20800f0b3801fc8012080009d0c57d8803605f28c00600800977524cac81380813d8100098480420d50d801d60261f40190a1013c01b00806f9d00029480a2080017f0166c880ce0802c2f00112c8006080035f0275c0802e08000e908001d3051415007a0489500006080ecad00020c805a08006550088d0804808008a50021208040b64de00050494000000601a11c000c0800b3f004cac800a080139f0014b880380e9858004208016d9000b24800a08004fd02c9408024080001725ad7880c8aa2af8007628e08400de08000290800065065f41051626ba1c012e0809c67005368803c0800d3f00fbc0816608011fb002b44806c9692f40012080b21500019880c0081d4130001688018d10568004213ce3c0014286504002808006a10e8e548020064e3400160807d09006120802c081198d004e5880820807d1d00e4cc803217efa00042616d2400060801c2d14e970801e,
  0x8016f700549c81940803a13002f5c82bc08002590a84ec80b49f72b4000806bbf40016080391d03e970805630dc0c000c087b73f0000c48076080006b08000df034da1004a098f5c001c48c59400425fc9d0006808018ad033b008442a4eb6c012e23e760006008005771dd620800a080141b02853c8054b67fe40044080252703551c804c08018d900645c805c080582b00044c806c01a5ac0112309930002a844974006208000e9080050b03af79004608003290e43b4803e07595000360801867000cac808e0806ebd000bb8811008003a105dd28804c081f73f0001b08036063384004e0e6988009e080028d8484f48588080019905a5fc8028082c13b0000fc8018080d141004a9480a401f31c004e080122901e02880361677c4001e08003b9080047f00a091007e02bb74003a080f8dd0013e080181cfd1000e602197c001c0805d6d0005648008050da4010808196610000bc8076,
  0x803e8705ab08802e04869c002007727c002a08010f10d0478802a082791f00010c804209ede0019c08000e301ba68803e01b8240090080476f00344c8442080184300bef88146479f44021008008a500499c808e0800cbb023340808073aec0001c080092f010c98801e06228c000c08020b1006aec802a02d2a000421000059621f9c803c2800005334a7c800c1ab2b4003208006830cf2f880060b79a40018080d1870003f4801c080032b0189fc803c080cd3f0002948032080026b006f688004080394d00945080060802b4f0aa76c800c080cb9900015c800c08010510039b4804204d2b0001e08000c702a594809001bc0c0008080322906770c80be0800161080038f00da59001a08004cd02315c81960801a4d08695880320c6dc40004080671901a6ac80724d17080060084ac21000138803208003a10901c4813008014e31aa6248008028a3c009008009f5049e5c80cc1d650c0064285bac0048,
  0x5cf640018cc3504003208140090002e081ba1a160c039608002d72625c080140800a7b683e78804c080a6df00048080080a4c3000d008053950002d0800209daa4009c080023301888c800a6ea48000201a48c000040817087001548805a2161d40050361dbc00a001aa24000e0802a2f0022b880400804dc900079880080561080096080202700256c803a3671e80060080642b014e9880080fed98005209804c002c080b11f0005748048080d99f0006f4806c6c017c001e197128009a1b7e24016a08005110147e0807804b67000061780040112083ed7f0000c0825e100001197acac83480818a2b0001a48014080006108004cf03729500d00800049055f5c809256dfe80094038ca0001a0801183004d2c80340800125080048101fc5d004e0800aa9023718807e08939bb0000e480120802e0d001cc88056080edd7005024811208037490006a8807a218a74004e,
  0x81884100011c807eaffc2800280808945001488801a080303b000f34802e080006195cb08800e08014b1002764806a0c5b98001408000a3c17e10808e0800167116274800608011d1001368802c3f2450008802130000500806949006620803601c774000a0a0f20003036768000260377fc03c00802a830686fc819e206a6802380801da508ae58801e080c893001be4802608002a1012b8081aa08744f70001c480600533a400580802737001d94800e0880cc5000020807608068d101fa7c8012251fd000180800269006d20804208003b9007af4807a0803367002fa880360818daf0000c48064080ef9f00126c8036b915e80006056034001a06b5a8001608038a701a76c804e08000f100fb408090080b015001aa0803c0800827003288801805fbf80096080366d01d18480984e2e9c00fa0802f51020e6880de08008157a346c801a080772100470880782157080054081878d001a608016,
  0x50ee6c00a2100bf000900802065001dd08048080002b080006707788100544cc518003c02a1e0001a08000e32048ec8022339dc8000eaea334001844e66c008842afbc02be080154100d89080e00a0270026809a3800276080020b008b748020080819b00870480460800649026bf8800c08002090f71d0800e0807be90031e4800c080024b01309c8012080013724b888800608014e32f8de4801e87afd00090091ab0000a098a38d000024801a0800829912ec880300849843000058801c080045d0ff2d08062601b44000a0bf9b8001ad6fb44009a082a98500057080b00debb0007e0f373c004e606bc8009a02c3640060080976f000ffc8050080b62900110c8172080a1e3001aa08342484e9c04986d55f40014524ecc00367fd908003a080013908006f100de6d00140c946400780812371000e748046080021d1cc5008032025634000c,
  0x1458a0015a080512500074481c208012bf3a9ff880262d852400220801a7d01dc58803c08008ef02dba0809c61204800ba0801e13000954837e08008bd01ecd88176c3412c00c6081246d000280800425c06800080374c800701ed038004a08004bd0800617004a0d00047ef11400429b08080020080c6a900066880180808021000268805414a3b000540801a05013898800a0802f4b016dc4807e0806dcf000b888014080109d0024d081540834763000288801a0804369000c1480be0815b80128040df800a0178338004408006d3002b00807012fde000860800dc7006224845a080c289000f608042229c7400080968b1100002c802408371b900030480160801949018b28804e0806ca90002348018706bb4006c01d5ec005408004690034148044024e44001e080060d00a80880844d50c000d808aa77f000050805401d3380010080399b000ac880080800b931f4b788022,
  0x80789500021c800e2c4320006a080156b0035ac800201e178000608366c100004c800684b3500076095decd00002480920ef660005a083814f0001fc80460855691000120800e0800a6f086bcc802e0802e5701b108805a091b9c00aaa12220008e08095890097a4817a06e1f000c8188240004c320748004435ae2000240e7178004059560803da02a254019208003134aec008082080006b080008b0edabd00440805b2b0050548024080017501959480f40801511001adc801a0800265008b9080540777380022080094d250fd4802408011a1122544802a390cd8008c0b383000180800d4f030bc0801e080239500073c8010080026b080038b008ebd00ae084940b0002b88044bf1700009408014e30191b8808a16bc24002c080d4e7000124803a08000b5080046901a749001808015d700fb8880240800c070e9e80805008006d90536608022083d18d000084803c060e1c00e6238238003c,
  0x84a617000040801608004090ae48c80a8796674001408058bd01076c8024080808d00043c800c091c2e1000014802a061978002408926e70000208004020da800120800eb1001464807a08a080002a36bbb400906d73440052082f2730000788086081ea4004208005d50066f881f80c6f58014e0833d030001ec8338081c6df0013648178080329900381c815e080e831003790802e08049d30098dc8018080665b013e9c800e0802db5014d28801c4ba5f00020081e107000130800a08000bf0ad10c801414f61400825d861000261c3b44000a0cc1500050080015b098d508004040db8004a08017cb00131c80660803ec900912880e40800e210160a08052080bd5900056480800c1edc004808024dd11c614800a080004f08001010938290048215bc80044080026b08002dd00a3c1077e080074fbf61cc8002052940001208395630002fc80220c9af80020080279d01ba188012040d9c001c,
  0x19611c006608194bd000090801a080260505ad7c818a0805fcf0004f880ba0809095000c9c84640800eef4ad764807010000256ad544807e834e1000180b238000f6080015103744c80180c47dc009003629400d8080392301bd2c8026080078b01bcc8804e422d7c001cb0e0a4002a026520000202774c00a808118130007e48030080892d003f04800c3a604c000c554794007608006f7cfea90813408006b900324880240826fdb0006208004080001f1fa508802401a490001a08006170071d4804608210350000f0802c07f678000608005cf022f9c80b2d24e1801a625d35c00ea040258019608006df05c09485a20810651000338802e071f7c001803486c001a0cf188001e080005308000830ea785004c080033d4977848060080028d2cdef48002cc746000840851131000278807658d2a4006602f8e001203d0560001401b1a8003c,
  0x8004cd006c6080ec0801241081448843608006d900ff9c8162080b8eb0078a880922dd12c006a0208e000140803daf003ba880242f2510005e08018c10054fc80ce01a3d8007008042f10116b8802045aca80006023564008a080c5770008a8809a0f1b2400480c4df4002628f5f800420809c5f000a54801e19e68800220801e4f001d7c8096033228008a1baddc009e0800cfb027728802a0809f730003348016bc47c8008408061ff003e4080ae080003b080003d0eee9d00c808018e5003c4483ae08030b900c00880220803f9100f57c8018080570100048c80fc0876ae700003c802a04912800420801d631c5a4480f2080016706de70807c08104890030a880e6087eddb0000d4814a0ed268002208008ada5d95c800216a530002208008bf347cdc800868618c003008000e308004e103a19d002a122108003a08553cd000294808408004490089ac80120802da9000ca880660804e9500696c8030,
  0x19480c00700801fe10026648108080359902c79c803608009f700940882ee0801d5300291c829a0801871002fb880248ad320001408580bd000328802408007730045b0801207af14004804dfe400040801b5503222c80e008032750145548066827dc8000c137e10003408002570392288044094a3dd000020809c07e7a8002a08001cd0157fc802a080121d03bd408034135fa8002608000c7069274807e22c9d0003408000a308001d304f999001e08003d79f8bd4800808003cb00507480100801693236c64801a085b3f9000028802802014800680832e31000418801208074dd00bffc808a0800161013ab0803007d9f0004202187400824923a800140404e00036080026504e9ec800cdd7854003c0800c9d015374804608001a502c088816a08b78cf00001c800c10036c002801f3a4009201be680036829774001e1dba3000600802cb3045dd0803601a0840082,
  0x830a7900065480084bb264005a0803ebf006328802e08827230000248044080049d089bb483900801307010ae4807c10dd3c000209bd98010205b4d4000406b49c00500800b1100cc04805808010a3004074807803d7ac004e080019100ef40800619c86c0024dbdd6400022e341800de08008e913123c801829c46400640aa4e40050087cdc002e0adb98001a39df640004080079f4e837c800808004cf042a6480160800eb1020f40804eb2aba400d40800a6317955482861a5d10004e39f174002a2fb980003e0863df900002c8034080176307b5048096080072702025080ba08001cf04671c814c1b9e5c01ae07369800121795440032974c800166081fc19000f0c805404ca940038035b340006080a4e1003e508088080004f080024b052081000e5a550c001802120c000608008cb4458f880600800cf10014c8802a,
  0xd0740c0078059814000e080038b016108801e25921c001e0813b290020e0804808010f30f66d08084080038f008c98806a06c3240024da531400121ab8a8004e0800a49001a04813a0808a6d008b488046036f3c00360800713026b8081b808089c30015b08034064938001e08083dd00b874800e0dc15000060801ff302fabc804e170d98011a08497c03ca08003010212a080b60230ec0006063ce8002e080079d0149dc801a35af98026e0805fb30282b4805c1029f40006080115f003db8803401abb0005a0801bef006d5c81200800d55020544803051b28c001e23bec000e61ff0ac001608001c109e1d8801408052e5001720800a2cc52c00260807aa50002c080366899cc00240808f71004fac804008018b3048174806008032ed0235d4805008049b50004fc80540f683c000a08005db08c9d0815208000bf97ae64835e0204f00012,
  0x222200156048214000a0800c61040620804e3e898c0048080015b01e0fc8060080002908000530aaba5000ec95228000a080151f001f8c8030080d24000847c0d4008208000e9015bd080e008028490c6fb083f612593c000a080018d26f6d0804808005d1024900800214697400060c3a3000045460a8000c08001fd082830803007725000425ff034003601ae80004209848400aa083c7d900017883ca095b83900000c80c20803fbf0004d080064f5b2c00040801de1000804802a02ae5800180428b8000c0800d2d015ea0800eaf3dd4007e0800469166a4880180800959004be8801c08005570865e0809808046c900d550804c08000c10a8f48805a1b40a40018080727100069c807876c314007e08001c9100f6881a605241403463f3090001808011a7001d40800801edd00042089bf8900001c81b0080023b05a06480a0080028701101c8054,
  0x8070390003488080080065503fc588024b97ec00004080ae2b00c6d8800608b5fc00060820e330001e0801e080037715e94c80d227aec000200800d2b008900804208010b10037ac809608002c500845081600804f67003ed0804808003b307b60080960801df512830480200802203000efc800a080b495000d80801208001eb0572dc8026520990006443cb7800021279b40046837d08000608008f90078cc813821fe1c0062204e6800901579d801f6080193100420c805603dcc00004080112d171a088008080715900d2988078090ed8062474b8700006080004708000610484cd001e080119b00179880220805c6f0002ac80060803a63000bb88072d3221c0036183c78001e0a18bc00020724e8000a08009c74326b480440800529005224802a1bb72800a00807393009ee8804e080b7ef0066b4801e0801a4d007740800c080006bc9cf48801224cd44003e080cb3b0001b88174,
  0x13ecb4000e0800a3d00c4a880720a40b4004208001f7201850803c497c3800184de8e800067c20940042028f2800182410e8015a08e9e5b00003c8018080de3d003a4480e00802b4b01b76480cc0b0c6c0240503b0c04d40802c5701fd3c803a9ffdb000840b85480014074b000018bd06100006069acc00a058412400120803bad0118e0801e42f3cc004208006f701362080560802b4f00223c8004d8cc6c00141ecb14000a201330001a89573c007808002c5080060d008d95005a0d151800be08000c73c20f480e609889000880800017502f8080020802e97000afc81ea08003f102edb8801a08003df00437c816c08001c10b694c800c04ed8c0024080029301efb480140809a610004c48030080009706a3ac80a2080682d00c53085b6113874000208000c10800107054501002808019330010b080263c27ac00a60a44a80048,
  0x62f368002a049bf400461c0d88004208010f100c294801408010a3159a7c8004684f5400a208038a70140d0804408027b301ff78800ab37024006e080061109ddd8806a0808e8d00d8fc80480800c3104da6c82000e675c0244080585b011f64808c0806ceb000fec82e00801b7f001014801e0807d1b005f5880c0ac1c2800720962dc00c87394b4001e081d7bb0000e8801c0816741000270802001a87000241418380030107d88000a0504fc003e574b58003a080bd8f0002f480c2081f2df000260806408005d100a4b8803803f038013208013ff04efec802e08024410c8208800e080ba7d007d5480100d05fc002a02f29805ca1e85ec00540800b6f00fb4c80960804021000b108054cd2348015618534c000808a3ed300002c80283f8814004e7efae0002608000b38cfc54800c080387101843480460800287020a3080140819ce5000d48800a,
  0x1e13000640816543000dc8800e045e240046080003d08b20085cc080006b02381880300974f0100002880180dead80054c46c700016080004908000e50dde150054080043f9235a48006080055d0a7df0800e080025117f8ac80400800805060aec800605857800540802c8700d5008128080b8c1003fd080880800517014820800c0874e070000d8804e23e9d40020082378300064c80062657200048080018d01081080640800dc7004d5880e60524a4001e080021d045740803a080f48b0035c4805608001eb0a04e0816e080663101106c8352080220300ae60801808bfdd7000030803803e800003a08020ab004b24808c080fc2900032c834c03a5b4001e080448f000c60802608e41c700001480580800d03019644805a08023dd0009908060085822b000030801403755800544112e000520811171001f2c807208000650753a880a40802beb000c10800c08003590b4fc8801e08015250011e4800c0802b97013d2c8006774f380048,
  0x63eb8037815f7c800380b5738000c080026b68ddf0805223cb8c00742755cc001802e45c002e0805999001728809808019331c194880b808001bb015eb880b0080061f01db788004082a209000510806e080058100a81c80100804c57004f74801e0812125000bb8800e01e4e4003a097dc5b00001881dc78fd300028778e60020c080e0e300753884800800b3f0031a8810208186530000ec802e74455800c00800e871ba2d8803c6b2fb0005001f8b0000c4a8cb8004e0f440c001c338c4c003ea70e1800400da028000608003c70bd7a4805a080013301a65880660800fbb13c35c80920800d3f02378880fc080172301e5008094080059510b4c88002081762f0005b4807844cb7c00d6081c2250000a8802605df8c001208000590f7648809a08004b1109f74804408008e10024c481020879771000028803a087f177000114802a082027b0003c0806608005a70091ec8002,
  0x4990c002e076c98003e09e3a400040cff5400121d03400012080f0170004ec80021ea958002e02e1c40086158e30000c48d9e8002206a92c00e00809631000f74800a080001f24df80803808008c30034108046089903d000054802a08006bb3b72708014951b680036088bca500011c801e080adf9001a208018080011922a950802434e7d8003ac92c04006e080914f003d288066080082106fd0c81aa080085f003cc8828e5b960c038a0b08880102083a45100070c804608056b100a158805617b37c00040866f4001e57a128000c080010100ef1080180eb0800026604ef400941496dc0002a0b21800a2342584002ec28008003c08001611fdd308012a763dc00f608001510124e08012b0f10c015e01d80002260805ebb01965c805c04ac74005e08001a5122340805c8736380040,
  0x80a5a3000f10808e08012af01e7bc80620a1487f00001080163bf40c001e08003dfd9a5088008080041901ad2880a00800f4d10d4d88050059cc80138080023b205e6880e403aa80002216ab14001e815d00001a0848773000314800c08021b5006c5c804082695c00420803865033450806c0290880020080be5b006388800a03cdd401c2080004951bd0080020803e4100040c81b61b2c900346103ddc000c080010147b4f48072030918001208005ad162474803c080030500518480aa080215f000e688132c5d55c01bc0801a2302b85c804e03b5600004a205e8001e08043f9005394801403d28c00763f8c2800240800b5738ca00802432e938001408001373a90f0805402d0980010080235109e9b8802c077d100016254c34002c080248500088c813c080045d0062ac839c6e898c03c006f9fc00600d974c001e0802ba9001a40803e,
  0xb3817c017006af64003a08000ad08002a1037321000e05506c003a080026b03b190801e0d689c002408321d3000054800c222c8400140811cff000c1c80480803dc900e21c800c07befc007808cd303000094807208000e92463b0803601bd24001c08000670345e4803e01e4f0006a01a2ec07c20803c5b001f08800608163c9000564807a088d4150000e880240807973002a5080169361740002080021d008e60802408057af00a8b8800408006d90052b0801a0bc74c002466f5b400a608b5d8000e0c22e3900000480540c46651000004800c41fbf4001205f45800160803437018eac807a084e907000058801c15dbf0003c080004908000890adb394096080078d2a2b1480020801319001fd8800605a2d4000c0808cc50096dc803a0800445017eb0800203cc440052060e88002a0804dc900440480a8134f7c02c608004817ebb7882dc08e8f1b00002081c808011690902908030,
  0x1a3880048080078d159858828a59e474006c0802063015e1480160800e3b21e2508038577120002e08f31c001e5f16180068027068006409c990009202a66400f4087888d00017480b001e1b404a208001f708003c701734100020261d40010c84ad40024a3ade4008a080cc59001ec0806e08016cf013b4c80063c43d800281bf9a8000c080008b25a0d080020a1efc0102675188008a11e01c03600800b2d0bf43480100921eef000024803608046cf0434e880020807c3700115c800a0800c11066a50803c0800199036168c0cc0802c59000660802c08020ef000fb8801e088f15300001c801c11529c00c205dc7004963e0bbc002486fcc4001a08bfe0100002880040368a000242214d80002253f1c00343753cc00a8080061f0070ec800659ab70005a0805ad3010d7c8074080008b04866482402ba32c0040,
  0x40d4bc000a080da050051c08020080295d002c80802208005c9190dc4809c080094d01914c808c6cd4fc027c0a31a9300001482880800bc3006ed480703fe09400860803cf7024ea88150080056506e488801c8bd2e0003247f53c00520c68b800180dfd880068083ee870004e8801608003cb0070bc804a080035f2040c8800408000a70743d080362f8e8400a2cfdf20001401c568003a40c7c4007e080023b1ea9688006080425300a29c80080d2c5c002e076e9000aeda01b40002080062b03757080ae08b606500002c873e08071d1000218803408004fd068550800e01d7640046080749b0004f8806802b708008a080d70b002224805453d3f4001e080933d000980802e2676cc00500690dc001c08046e500692480de08005db002a308008766b80002808554db0000308038080042d1352c0800a1397c4000608212270001e080147a375800a0,
  0x9acfa100001c8030080e08f000ab480162b8f00001e0819d650000cc800c080010f0800175025c1500180a642e100000c80660803afd00483080260a98f4008208007f7b5cfe080200801b0517b060807c080103d1ea9c88074080018d08001a315004100540801f010019e8806a18000058b8c9c808a066c3000360800f95003dbc816e7ee56800200804f490008488744080015d00f0a0802807bb10001e080006d0b4c6c800c03ea3c003c1415c40012082a7fd0001e08020080246b034ca08070db7740009c05fe380086093d57900002c8006b7197000306ee690001e08010bb0027dc8024080043f009b6c80b40801163027b54800608004b1731d8880180808c6f000268800602e66c000a088b52b000078802c0a43f0007c14e75800380febe8000406ac80001405f278007c290b20003c080166d0091088066080db170008c4813408003fd06a564802819f2540098b8d18c0030,
  0x8011a106469c801010674c004434ec6400960801d2101e5c0801809c42310000108012acd3fc001e0b2610000408001250ad17880a801d898021208f18c03d00804c1b0005c48032081dbbb000bf08024080058f02cbe880105111e8001406e9600076065d0c00240659ac0018451044000e08010254cb820801008008532fa0008018ae0390002677a1b4023a0808bff00131080280846c0004408b0a0b0000588010020f280072a0c86c003208000490455f0805a0be2fe5000004800a08039e5042be88036080429705145c800c0815515002fdc803c080080f04cc148158085aa790002d4857c08001eb0fcfdc80888a27b400240b373c00240800e57002724801e0800bdd0037c8801408096e50083e0801608033c1014a6c803e0240f8004e080108703227c81600804ccd00e67c8036080417b007230806608002a5024d7480bc067d9c003c04ab240054,
  0x800b5d00328c82a00553e40084031ae401140810e4d000adc8084033ebc002e080a11b000420801808b116f00009080120808bdb00756c803c02358c001808020470107dc801e08002930adaa880060800f59002d3c80a40802d9d042db480be3f04980150080134f045858806202879c00060b6458002202958c00b0080059303d06c80580804c210337748012080026b018330800e2316a400224f4d300024080042d0150a8803813fda8000a01b24c007208003df016020805a080007f080020926043d0198ac4574000c08003972ec134800804754c000c0801f91002074802e080000b169c208054029628009e1688a402620a0c3800f60800305bd68c4805c394bbc003c0804b430144c480720520180082029124003808000f1017ee48022047280011c095158017e087b7390000b4809e080545f0005b0804614550c00020801e0706bf808036,
  0x29c3d0039860316001380800755024ef0803a080977f004be4802a2873280072080062300656480920800a1f004ba080300801bef00ea40800608010af21a8c480a02fe4f4000808011fb0017a480280804be500426c800208000b3052070805e08041590010bc80f2083a5e9000410804607b69c005c39167c0076080003b0efc4080444871f8009a0c6a14000c089cc6d0000fc801e08001df08002410189f1003c0811aa1000558806e02b61c00be08d832f00006080680d8c50017213c26c011408006853faf74803608011a1001038829a058af402663d5ea802021b29c400081f052c001c1015a4000608010e7060840802408005990e85a880140800c5b4361b0801801b3e0001008052c30061808068076e100010033f9000140818de7000668803a1a136c00a208000431d67308098080035b0c39808048db3af0003c104e280010026a480212,
  0x8003fd080092b00430100340800b03026538804e2da7c400c069ea8400240801df9007e548020080ab110083ec82c8050454004a0803a51007e10805482c4c800c4592ce0003e02b5d4001e08000b320d5788520084d1b5000408804e7772340026080006d04964080100800f670380a08060080007f080025123bc21003026208000660cd8fc00126807f0000c0805ffb00d818802c0800c77002920801e6c47bc0042089c60001c08036f7000fa8801e081b6d1000444800222ab28003408068d1002b8080560800e5d002cbc809c08027370bc34481a801d3ac0084192fe400020c4fc0000608017f50027ac8016080146b00106880261c0d5c00ca0800a616a975880360846f67000054802629d9b0006c113168028e02417c012a1b8f88007e180bac0014080cf650026a4802e4674a8004208001df11583c8066080de190001088012081bec900030c8012,
  0x80062b0515f48014021124000c080c6cb0037cc819208013370066e8820408001cd040d80800c08012bf007858808220a894000c8915c40360080263f0034d4816a080011910281880580567d800fe0208340088080091d004f14800e0800c2f0111e080283110d00056036374003408010851908fc800e0806485000f20801c099a3e700001880c608e678300003c803e081fac90002e08030080033d03afc0804608003d10850d4809e784238007c0800527012000801238886c007a08033730088e8801608002e753bc748026213550006a038034002008000656d33b4804604f290001e19c38c006201a69001ea0829c9f00033c820008101890006f483ae080001308000f13a29e100ba0818d3d000184800c0800fb5031e5c800a080006d09e70080780811b370002d0800874de0000284859d0002408001e700e1a8800608000b5080020b02dec500ae08009f5001800801e0800d13005db4801a08001af01c7508048,
  0x1c374001808017230218ac8090080790100036c802415bd0c003608000ad06330080f20802501045244829a080092f0091788450033ae800060806e7b008d2c805e080003d0f2280801219a004000c0c477c0026070838001c08001fd3843c0805a051cfc005a6b7d080066156bf4001e1d96d0004e08003050074048050436f0c000a12a200002a2b1bec00420812f4900031880060801bd9006e7c80aa080760f006148805e080077900adf4806008000e901842c801227ed48001e08000a70463bc80140800eb704b5e48024068d34002e0801d6302a96080060800199082d348020271cac007e0f957801d8177bb8004416e9200028661650002c08016690319d8817a08005650110e4808e097bf49000018806e080005902dfc4815a080008b0783a880ba080025701f50c8194369ba4001e08001511a3c80808808001af1fd910801208002e300e6048030,
  0x8001e7080044900fae900040930ff900003080360800a2104c1c4800c080591b000f6c8050082174001c03264c036c080005308000ef03866502300808fb70006bc80242ff87c007208e6f0000c1916f800580800e173d0458801acd62dc00180c91917000004802e0d5d08026a080060d022044800c05bd0400369662d000d808336650000c080a8080970001a849f64007204cd48000a0a5aec0026044f4800483d47c8002a08005d5003ddc80243e024c00280841b8500003c8108080baf100156c8194080e6d5005b1c801e3ea0b800280806a67013ba88050055d7800ac08002c50747c083d406b648003c033c20004804ccd00024089b7800b805a7c8005c0803127000520814a260e8400c62e7000000c25cd1800102ce9f8004e0800359237ec4800c080048b005604807201bcf00068080c8ed000760802e,
  0x8007e1017a0c80500815da900035c803aba6fd800604b6d6800180c8fe800380831a4d000788802805a94800140800c8900628080dc01e5e801980d9ab802b8080013901285883ea0802f7d002cc480080469fc00a20800de5001400804e080174101abc48010037e3c000808024c50d1b9480060800bdd005018803c080bc830071908004033288004801d778008a58f7c4003c08007ed020964800634e780007a08567730000dc803c08001b1b14f7c805a080159717a3e08036048604001e081e3b5000cc880460cb154003008021970029c4806e08017d50152f0803c5de668002a080722f00061c809608cf0800d20800427ac4c74856e080033b00c01880ea0279cc02a208038990289a0800a06fc9c001a0432f8005408339f10007f08076080035b1aae648018080146f00381c80620d7710000c5e2788007c080109d00318080320808cb1005a2c8042,
  0x19ca2c00520800851003ba080a8080128f01d8508024087f60f00013880540ab120002a08028510049ec805a081563d0009a88026080351700374c801c0800fa10079a4803c08046130029f480120800409004f688108755b68037808009770353b880bc035e000048080149f0bd7908012029744000a03be68001e5ec7dc00560802ba9007a90806c042238001e080019995de74802a0804f85001a088064080038f080045d0057610008080146f000c708034cb12e8003c01f2f00014081e44f0000e8803601aa74002eda7e400050080064d04ece0804c037b180054080602301fda0806e028d6c00180800595028534811e4cc12807a45e191000441e81280028030e280090080006108001cf4291c90002384704000608a3405000028801208000fb080010f00e4ed000a1705500050086fcb90000b0801847854000a80800dfd0336d0800a08006a3003444801207ae980066,
  0x71db400500bcdf510000048006080002f1004008022094adc0006649830002c3c41a80010b96bf8003c0813fb70003c08002036914002e0805fb3001320800c1db2a8001e081060100012c805c33988c062a17c500001c97d0e8002a08003df0a1acc802a030ae0005008000df02f480803c0801eef02c5b8826e081b5e1000864818e0800bcb004990801c0af398003619e2340036080b27b002a008038080009708001f701d8f1001008004430087f0800e08018430025dc802428000058f410c801c080038f010a9480020801b55002ad0801ec2a254005808070870070748024043d9400720800517da0aa8800c0800641005820820c0e315803e2080277f018fe48248080132d07eb0c803a02bd4000260334fc002414f114003c082b0af0003ec802402f65c00360802a5f005c0080120805aa10039ec804c08004a9015474806e30477800240802a830090a0804e,
  0x281a0002a08006fb00a02c80380801b3b14ed6c805a56ce5800484695e800281ea6f80030080001d8067188014081d86d00014080c6203d940070043d64001408004ff1fbe2c805408092a100031480a0080708d014664803c052f740030080016f2be7bc80d8080035500a9bc80b608002c502e31080161286340002114aa00064036af8000e4647440226080385f0008108018080c7630054c0802408786a300010880ce45a054031e4e622000be08b794001a080629f01ff30817408000b3021778800a1da18c005c08026f5036634805a080158f0092f8801c0804273002670807803b6a000206b5ca0000a081dcc3000624803c033e7c0012080003b10000470f9511005a08030d101e8348002080442900a7788010080205f148d2880420803623002844809e6122d8013202e48401cc01e87c00380800067022dfc800408007db464964806e080149905fdb8802e,
  0x80002f08002a10d2601016e08006f7153ffc8006080335b004f388062b9b6b4000c07493c001808008530940f4808a0806f8f00e798803a2b4724005a080ca9d001ef0800e75739c03d0080003b08004c106318d0098515c2c004cbf687400862cc84000d00800e3b002b20805a08020ed0c849c800208003ad4763a8802802f3b80084022d100038080013d030b60800a4a0fc4000c141ffc001408002d7c4000c801208003051020e88018080038f015698806c08068ed001c60801c080029300b658806e0c380c00485a7ff4008808002950523ec802a0803cd1000d98812251df4c00120800905005110800a080671f000a5c8020080c72d0002e48004020a9c008a08004eb86c340801a0a483c005e01a3d000600801a9300f15080ea081315d0043a4816408271f300010c839a080036d91f14082a20802f410037fc8012194b48006608136f100221c804608001f308003290094810012081069f00033c801e,
  0x802d3b00d59c8006080118d0030c08032033824005208034970004f880240809bbd000390800e081512700023c80120801c331651708018080010d2cc000800a20f60400128e0ea80006080010740ef54803c4ef3e40036080d9d30001f8800c68a0c0005a0800a5701b81c800e08005cf003590802805c1600018021c90003e389fe400a00801b6b0143f48018b73e040032080629b0054e0800a080004909bbbc803c0624b40060080133700a5248224080102106470c8084080015b5a5dbc803c0808ab5000fec8082092cb8048603e6c40272080136d00108880a00806a8d004f98800e2fb45c001208025f7024ba880583c93780054050f4000080817281000230801208002cf02636c800a0800dff09b7d8803c825180000602b88400080801271195a84802a01ae3000300800d3f001df080129dd80c002208a180d000018803808003d10b123881e00800b8900a028810c,
  0x80080f003ee880200801c550020f8815405e0b000120801bef00303c80200a0b7c006c70e9f400182d902c00100807075002304812608030d702b33880240800f470ab150801458e7e8006445e40000020801cc90053fc803636aeb0001207252c00340801e2f01d7848356080064907dbd8821408010791860f082660800883ab268c80766cc828001401ba70002e26ee2400de080065304b078806e484874000a055fc800da0807f8d007604800c1b9a7c00120800755002228802a08038dd0153c480180844aa10000bc807c023484000e08001bb0322c080ca3e0cf4003605ed400042ab360c002412816c000209c4dad00001080580800e71167c40802a08011d703129c8002080c51b0001a8840e87fa040034080b3270038948074080690b0002bc800c02689c05be0a0568005808003370125e8801e0caa94000c080006b387294800c,
  0x800089d7a1b0804208049ab0008948012084e82100028880480e5848003c080033b0ae5a0806008017a514f820804808001910d75b0804808103db002c4080360804e79003024801e0342a8002c0803173001240804ed47344006cbf9114000408042d3001d348048081886b0000e480562b0c28006401eb40011608003350b96ec823208005032d28508422080033d35a3ec815008000970e55dc80e2080050908cc5880c0080545f0049f880b0ab4858004008005d5054f188026080028101d98480120d05880006081f69700013c80280be224003608096a70001b0801e1e944400680820ab30000f480120204400052080184d0114e480c608000590289b0801808004250134a080380802c810014508078acb200003a2fda5c000e04c4b00472960fb4001204f8780020a99688004808000ef015908800a08019ab004df482a816d444003a8145c0003c08018df06b7d880a8,
  0x1042fc0106081ffff000090823601d68c0136020328001e4b8214010e08004490056408020082700000a9ccf9c0218080030101351c801e03a1800072426764004686a3900020337e100022082855b00006c800e08000b508000e340da71003008003e557f670809a080442900408c8026457d90037631e02400c008000d3080017b17b615012608000b30dd6b88080be932800124f3814001c083b5b10002ac805a080091d0018788014080d36900092080281800007080006b2939d10002150acc001801b8540028193d4c002c2b0fe401120888900024080096b018288800c0258f0006e0a0ce4003018f82c00160802f110007f8803208036e3005cbc801e08024670015b88004086ca0004a0800e750031548048080005302bbc480fc08014bd0df9cc862401c0240030083602300064c804e0801d9f002080801809a630000a08011a100ec4c8036,
  0x800acf001bf880460802a6d073f14803020cdfc005c0634840046081a177001ab88036081170d003dbc80e08daef400040849a69000054824207ea400076047424014a080009d0bcf408014080144d0980d880066acd5c002e04c590000e08022e104109c801c080187f19fa048012080006508000890271c9001208196ab0000fc800e48e78800120803c7100501480b408011690c326c807208000ef03fb48861808000c7047e1880580d138800260cc4fc0096110d50001c080098900be9880ae081cce500081c805a0804ab1005058803009efe8005008002f917ef5881a40eaa60001c133f68000c0800647ac14308008293fc000040273d8001a50840c005406a6dc001c080cd1f00468c80660802285012a68800c035640001e0808ec700048c804208000ad0276008090082324b000120809c1526880192080049d006b04801a0805705012670803c0803c110026c880ae,
  0x80c473000cb480c60838ab50003c080080a26d000040800b1b049a28801402c4800058080032b049a7080200804bb300727080765c1a5c00a257eca0003c08196b70000a880260800bcb01aa2c8022080041b4f0368836c1498800110080df85000ca0801e08007c91653048046080025101e1c8802a08001b1757dc48006080fdb7001608802c0d666000603e3aa000a8081092b0009d0829a080642700e944814e08007bb06c300802c08111800461f7274006c08135fd000b7c80126f8ee0001e0805ba3017f4c806008041ef009f3c8068084eabd0002cc80ba8ebb20024008004194eade081080800133011090805e15aadc00240800611002a24800842858400a6154dd00042049b6c00120e13a80014080653f008120801e0803dab0010dc808e06511800240800cc70106808018080073701305080800da4b001981063a0022811a730013c0bd1f80098,
  0x8015650f494080249504f80024080095f0058d080420806997000d84807224e0f8001e986a1c01ae08107a5000330802c8a7b380402080cd9f003ba4800a0204c000060800d551746fc8048080043f866724805a08b530003203a4d4005a0b50c6b000008805208008db01b00c81b8020adc01200bd4cc003c08130d9000134801c0805fd50008348012080101f0071d080860bcc79f000004802e081052500013881a4032e80000e080022300e7dc801e2b7ae8004e0bdd6c0016081c30300012080120800dab0015cc804810b204003003a14c004e0800409084150801aaa18840018080758b000554804208035b7014378801008e3cb700007883b01d67b8036a05edf401860803cf7044c888014080177b004fc0805e01b4d4001a08000d30925f0809a032d6c003e0929151000020804e0800dfd013bc4800c2251e4003c09b48c006c0df8340028,
  0xad793c008a63b1d8021e0825c6300020c80cc0a26a405407b1a54002e381d9800480731b800620819c87000274800601f708000608011d10882ac8118080003b080084104f52500026a9eb80024080015b049c6080e20800ffd00d68c802c03e41c006408018df0009e4802008013ff0042f4801c080bce1000d14801826ee9c007e097e15100001880849c225000c208345250000ec80820802513079c6880180842b8002a0804115000474801808158ad00333c800e031058002e080015d00b4fc803c084800b00005480362f3568006e080334700097c80f6042050001001e0f0010e05616c01340800af300be1c806a0800d133f3a3881e608000e30184d482b4082bccf000c2c81540a2b0fd00000c800630fe7000c2080448f00158c8066081192f001a008010485b200036080103d1490dc800e8868e8005e13137c0042205c08002409b0d00008,
  0x803ca701782c800c0807eb90130a48078080465d00e334802a06be20000e0a97ec006acf0450008c0affa8036408038e1055170804223e17c007e0800dd300f27080120800463006dd4806e0800b15037bb080300807151000410805a0805d310002e4803a080def1000558805c08b92a900005080280800095080025f0d7a01002008001df0349c0803a435d14006cb815740452085e5000060802eeb027b3c80402297f4000826b51400420805419003f10801003a8f0003008187750006f080380800f17023bc080220612cc00b00e7d8400ea424f48022e080b2fd00bf2c82449731dc000855fc04000a08000a7399b408048281310000e1fe61c0042038b30002a5d1dd4003008006b914c6fc80760897900066080050901188c807208003f50d4dc0809c08007450433c8800c0801541014310806208003470a53ac80ea0802807070e9880402e33380006,
  0x806fcd0109e08006080831b0165e4800c1b2eec001208003351ce738808408071e100e4f0800651be7400240800cbb00204c80120d8648001e081cf2b000144800809a6d610000148004080581500573c80780800dff00402c810a0ee3400120060c8004140801d390022e8807833dd78001c080017500a410806e08063ef006d9c800483e56c0060726a14000e081082300149080040bc6b8001801cd5800060de4ec000c074b44006c357cfc000c02b1c4003208211e100104081a20804ac5042474812e08005c90132e082340d0cb8000a0801511019c5c80121bfd80004402406800b408000290789b081d40800fb30049888048093e5ab000028803608017bf00267480540b7d8030000048022a8db0000aa0803d3f00629c806a029f88000c08002ef057e40802a134184001a0801b31004fa880700803b210106f88066080289f00309c809608101c90022e08012,
  0x80390103045080b6078604020827789c003ea33f4800820800959189fb4800810cfac00362ff5e8000a0807edf00d65c800e4041f8004027901800b08be7b80006088989f0000a4802208003a967ab0880060a2238500000c850a045d68007e08000ef2a608480081979b400b828d4fc002099bd7400460805a7f00153080120255fc003e0802f11013b1080962ef3b4002e080003508004450797e900620800c83018e8c800a08baa2b000030800c080110501b37880a4dc0d50002208026f5005bec808453a4bc008c35f05c000a08035c3066be8800208025130072d480a8081cba90000dc802808018350973ec800e08750bb000038801e0836f770001c480ba08103e1000208805a08011c300b194809008079b10014ec8072094c3f9000010827614e694038a2ac7f00012056884001008261eb000414807408013931b7c94830c0cca1c001208016ed0523888034,
  0x1570c800200804eb301cac8804608013d50070ec803008007c924c8948044042af4000a080151f2e3dd0802601ed24003401c6ec00120868fa70000d880064cbb94001a080026927fbc8806c06670000400800101080020b02fe8100f208032cf008234804608051a70023d080c6080069d07fcbc80420800c912b9e00801a13abf4012a08023b10095b88014028150000608007cf02c13480103b44a400a41904e4002803d32c007e0801777001830803cba4cc8006008000df173ce880968dfaa4003008037c9007dc4816201d65804c208003e5003d2c800e080094f01fcb8800a08181ab0000cc800e08006a301b9088036080020906f724801ed4e97000880805afd001080800208005ad0e1c1c803439dfec005c0be274001e08042890148a0807808004cd2e02d08006082518100006480b4080024b00e114801c02115c00860801ad5040b3880120b9bcc007c08002bd2b99d48036,
  0x808cdd0093fc801a0cdc6000040800bb7a27ed880660931d40026080a40f0007c08004080051108005bf003769006c082b8490005a0806e080970f0002bc801c087e6f5000054803e2a3b90000a100002f4360d4802c080236b03f734807e0801951009bc8807c0800a5701e9f081340803f0b01ac6881b6906424035e080075751c120822833939000a4080032b01499880240aa80000466e6db40092b09f5000120845d5b0000448006080017b030da080362275e4000a0804c93000a20805a01c97400020f4628000a080bc450016bc803008000b508005f301ae4500c0a9ceb4001408011d70060048022040bd80008081e2a10010a8804c08026cb001b6080321fbc1c015a076698023016b158006020cfd800121898e400181a39e40010169e6c0048080028122ba148194080cc43000f348330033e8c01c20800dab00a708804008013f31219c880060806b27000654802a,
  0x51f05401d008116a1001fe4802eafb630000e08002a50066dc8042080649f00b77080ca08005cf545d54801e08000bf17e980800207d06c006c157acc003a0800aab1eaf50802008006d301751080520801bd70019d4800e08005bf083c308034080018522e8b8802c080263f08eed0841e027b7c017c080011b024ba480700870edd00003c800e0806ff70031c0802208071c300069c805a080254f01a9888050080002b11612880960f1474002e080010702b26080d2080004f080010d02fed5001e081b8170000c080440afa48001208038e100085c801806860c000608626bd000028806c08314d1000580800a08003c70cf1a480480800347034cec800e082068d000c408012023d1c003a0836c2f00007880a8c76338002002a698014408079ab0056b080ee1442640308080025f009b9c81ae080064700256881400838b800d80804cfd00095880be0374dc003808064db004d6c800c08608a50000ec800a2b008000f6,
  0x807fc9013704800820503c00720800cf703e390814a0802d3b0005e481560708b0000612bc54005a02afd000be57e70c007808001eb0964ec80aa0801445013010810808050290007c080041fc5d8002a0802969058a3481160803bf50003b8802e08014b701257c8050132aac00d205c4c8016eb1b23c000401c88400bc080016f00a8448016080017f1939b0806c0802d1d04e5b8801e8a7f5c00240c0edc0006b9752800780832d950000488162571b8401440800f2500360c80240800a850064ec802a0800a7f2f4090800208005db019f8480e408032b7002cec800a0809bc5005550804402c9f8002a080619100f6f4805408007730bb2bc807e0257b0022e0cb585500000482440808ac1000abc80180800e4b016d04801a0227480130080088301552880ec08b136b0000b080460800e5d0fc69c802c05babc000c2d3adc001037ef24006e0800c61036cb88046,
  0x8036ad009108800c01aca0006805fab000880429c0006e25ea6c002e08002d70f38b8806e080092b02df8c81bc0807dcb0016f4835803519c0066087568f000048801e081806b00009c801408003730106048010081b41500075c80683566fc001c0803d19000a8c800e080010d026f30804e5358dc003a0803c65010680815c080059300709882a026c3e800a208000fb080025900e67d001a09043fb000010801808000e50a9b208030beb6800004080c3010013c88026039484004e080049d06f6d080180800035080008b97ba610040080083306d320806e33e3cc001008002330183fc80080801cc9000d948006080732b00a9488024021280004e32e834000c08006650a4cbc807c0960a8900000c805c0807087005a64801c0800e7d02331c831208667f3000240800e080bd1d0007b4802a24c430003c022088004e8a83a400d6080c72d001110806c0800283906ca8800e084e5b9000124801205c068003a,
  0xc41d7800020b96e05000004800612396800220dadb40008687ff40012080019100f890803c535558010e080cfc500031480960446f0000c080002909de688016080152b0135cc807808457c00300e2d4c000e3bc96000300800bfb003740806402c2f800249414f000d20801c730ab38482fa082737d000078800809771800720802b6f00d27c800a0f4530006664c254001e1eac380032bca0a4003c08000c708001990945ed00120800a8101158880a20803a6d002bdc80d024a8cc047098677c003608005d10332a88010c0d51800c20204bc0030060e8c00224dc3700018082df7900006080780800059431370800e08000b31a10dc800c080131900833c8012272b28009c028de0008e4b5a3c01220ae880008a0800c7353d814800403399c00321ad200003a0ae6b400120803afd0008b88018,
  0x806781017254802408004092eb16c8016080015b080033501f771006c4cde38001e01c254003202fe280028cc6af8004a52c12c00100287f40036080041b003bb8801a08092bf00023c80162a8f28017408008e90c3e40806208001071a50f4803408000c508001a5021e7d00560662780516253b04001c4880ac0002080018d036b00800408020690134288024080047f0086108012037ee4004208008db00a248800608141d300182480860e0750002e0803745019e9c80e008005db19c00480f008e7a3f000074809c08072770002e480d003addc001427481c00043c957c00420800049033c18801e08006df0cd914803e080052f006310807c0885d2f0001388024205e9000846a195800243104a000180adc700030081b2710000f080080801ad702d58080ba148894036a0800089039018829602554400b40800da30bdd9480160ef778000608001df018c3c802a,
  0x8299570001c8801a080007f2add5c80300d4264000c07d104003a080521b00fe28802c428bc0004e08009890b55f4808408004a3030314803408000c108004d502543500560800409839c088624366440010208163810009c480c620e030001008504b3000090806c0437b80060093de79000018801e14d21c004a0800c254aa118801e10f40c0010082f42500011480200805d4100df0c803a08e3d7900001880de8a618c00200857f2900032c80701a28b400060800301011fd08018021d80004a4ebedc002808000b397c3bc803208d9380070080e1710036d8802a0a65b400f0080384b000c2480c00a6bb400ce08005a708005ad007059043c080fe950006308032081ba090006d4809a0802753000768800c0800581027ba0804e0a5f540014080033d1d0764800a0801517007428801e02805c001a08034af000b9880d83b4458019e16b13c009a6848e80002da569c0048,
  0x91e300294080017f00cb5885a00801ec701fd588008080049309deb8801e08008bf004c04802840a7cc000202cb880006080774100034480060a313000ae08327310008ec80460803d970344e8802c09d289d0000108084586f58001e080032b1e7f8480062fb8e0000401ea68002408003a1028050801e08003550cf594803e0d7ae8001e01ea1c0042080202700afe881ea2f4174013808003d7070b0c804aa0cdc000280800071080050902aed1000e0808e6300022c8060053fe40030056294004208009fd06625081c208008f52b2fec835e08228d9000ff0801e08000e508001c10cdcbd002624ea68001e080145910699480700800377006a2c800e080003d080008974cd710030080022d00781080c008002e7473c50802e0912e400300811e150026048020080251908785c80520381f0001e08000ad3a9d7c801a9bc9c0002257a86c0014080068330aa9c80160806bbf00b4488024080006503a0208054,
  0x80049d038b98800c08003470851d0802c63a208000c0802e5b01d7e0801e080011b08001372759fd001215e6000034044b38000ed8a1d4007203eb8800040802573001d70800c08042910486188026080038b01069c8142080074f1c41d880140369800024031b28000a0800cc7125994800e0801369056a5880b2084d07d00009c8030080019100d14c80e672f8f80046081005d00021c805c0800a7f0f353c80a20800283056b708270080027704d69082dc0865aeb000028829403af7000040807bc70002b8802401ad60000c0802b270090488008081f1ff000208800a20dce400120cc780004a0800ae5008ef48030080ce650009ec800a0805341020aa8804a0815b1d0005e4800a0804555011430807e080038b02e89c80e088d6d400880800a8b34998c80aa084a18900023080361c866400100808c3b0056f480020219a00010046b000018080122b030270803ecf7334001c0efe440186,
  0x800419096e88800808008530024c880101ad648002c7e5ce000108e6140005008062d5024ce080220800d21009f0c80380800e8f05612c8004080215900be2c8092080006508c6c0801e023f2400780eca140006083f9e50005c88126cb602c006a19e588000e09dbbc002e078870006e0802f410096648160906ffc01fa080040703f56080f4083148007a0c15dad00000481f063b3ac01ee0807a05012008800408009a300c84080200802a65003e80803c08002b3039e688004080031d45ea00801a08067ab02290c80360800eb100ae20801c08003a1bafcd8803c7e8070005c10000590fce48807c182d000084080048b00d45880500801b47016af880223e168400561fcd1800e4080026b019420802a0c7894008402e7b4002408070c70002548010156714001e08000670532e080265652dc00a80801cf90098e484300800cb9006ef4811a06945002c4,
  0x80006b0e6e38803c0441600012080018d08001b101065d002cc6dfdc008208000431f7a608030056400000ccaf2a8001a2dea7c0022086102700003080a81fcb60001408c248f0000288030582ff800280801fb51496588006081d93f000324807e080035f017ac080c007c2c000de08003f500a9a480ce0800151012c2880acc0345000d802e26001500803085010740851e08005a703d06480062fb2c80058080af09000af8801808000c1020bc88032028c34000608160b1000328807c080011500ff90800c0804fd90016c88026547fe40024d6d264002a0b6170001c5006880014080031d012d30807c080078d01ae08800808000c502ba48801c0800067130110803e0802d1f04edcc8292080667d0029108090080326f009990807e08080cb0080f48138080107300245480780819e0d0000b48098c898b40136080dc9f0001c881280800cb9046dc881c60ade5c006e326da0001c,
  0x8014590091d8800409040ab000030805a0800eb700324c801a08ba61f000038800608001b1021b24807608001bb00dd108066020274007a1e9610003c080222b0f5198805208006470e7ccc8140080004f08000d3a82aa5036a0837b6b0000c0830e097f8a5000014800a080e2bb004fb08048080004f080008b0c780100440800257024a188036117514006c08236ed0000a480065575b80084080033d006fe08034080116f12dd58805008040a30062c88084081d02f0004f08036080136d047e4c8004080c12b00311480020809e5f00db28802853b7e8009c080078b5a3b108020080016f0303108046080015108004490117cd003c080121f22d76c8066080048b53790080142a53a8005855cab800300800fb5000e888032080014b080063d0117750084166bd4011e0802a73013b6080020378ac0036082acc7000110803c081fa030000e8801278b09c05704efefc00060800a7f00480883240801391005f20809008013df0d60c0800c1475a8001c080814300ac50800c,
  0x85903f000068804c08008691335c080c07533c0002a086718f000054801e085411b000090804219d7e400020805a67005ac88004080010f080014b0e93a10008080040912c3b0801c0804d270017e8804a0800aed01ce5c80360891b8f0000388064080051bb51bb0801a0819f7b00016c80040817d4d0000e480380803a27000434806a18411000361bc60c00262976280016081104d00024c8006080008b08000e96842a1000c2335f800488e95d8002408054fd000690802c080303b007798806c080243d001600803a0800dcd1562c480840806845014964803c080092300dbcc8006080cc1900180080de080025705391c8090394e9c0036030bb8001e0a697a300000c8048785514004e93fff005d608946f70000cc821e126a78001c08007ed54741080260800e9508a05c80360809113000818800a080016108002b3051ccd000e0a0a3800888666e800320bc8ac003a0805eb701c920814046612000460800d3d29d30c803e,
  0x80864d00d2a080046b94a8000e07c5d400640b4dec00360800b89039e28806608076c300c87c803c080539500138c81040808a23002884807608001b100c330800832a640005a6eeb8c000c1e3724003408170bf001a4c81b805c074000a08000c715a21880e0080cad9004168804808f95f500002880ac1ad1e001380f1dd0044a069aec006c08001b11f46f4802008002e70800371014bb500d20800e8f00e260801e08047a50077d4800c26217400180801a17000f74802a591e38009078e04800040813811000120802408000c1088b48801202bc2c001a0801951008f00802e080052f026ff4804a08075eb001df080040803a1504dce88002080128f00451c809c9def7c000c080055712c934800a0d5120005a02f52c0008080033707aecc80902297a400540800a9301175c8034085f84f00029481ac141b54005e9baa68007a080405d00245c83d208001610101008294,
  0x7b9ab001342a9ed8002440c12000d80803e330003b0806a081c8bb00030c804e080eb390009c0835c0801b050056c880480802ea50013d880043e25900072080004708001c15395ed00420f97f8003c03447002520800c5b0020c4813a054cc801c0087f1b9000078800c09c0600048abdad000120860f5f00018c80620831cd5000488800a0aca94006e08001070121d8801208acf400180802c39002f5c8012080041b132b80800c048748001208077f900097480ac16a49c009e080187f0b2f70800405cda800e006e30800a0080100f27cb288110080050babb19880362057cc00a62a1890025a02f9fc013c081ee35000e0483420802f110678608042c4ac940020100002bda86948022080261500067880420855c7f00012c800e0c21880054dde0d0000c1ae2f80022080259300384c8038080562f00a21c800c0803f79017e2480a8772f7c001e,
  0x44d3f400ee1e870000f808001b7027a9083c415a09800980ddea800040805f1101cd10803607b7bc00780d8ccc0066081f2fb000198801a6910f4000c0271ac000608165b30001f0801008002f9010e9080b00800b8915635080c06a2010001e0360f4005a22a1e000a2bf2ec400060805107001130808e0800dd500123c800c0ba4d4000e08039790617c08036b1e5dc00600807e5500047c81180802983032cc48006125da8001208003ad004b84817a080002f395940801202cf940114080431f003ec48344083baf700062c838833ca8c001401f3b400220800b7b00d4108006081365b0018cc804408002410175cc80421712f8001606b01c00320800a9f003c288036081a09900019c8006080020b08003d70082f10048080008b0c3c4080660857401000044803c0823cab00021480580803daf001bb4806e08000fb01b010800a133b3c00240800d2b0011348042,
  0x1b547c00a04f7f0400d20801087136c8083c003c0000062a1ca140024080283f012c44808a08024fb0318e0806a5129ac002a02eba800ea1bb70c008caaa914010c0ecf3400aad4abe0000c0800c070445a880ba0733ac001808023dd003784800462856c001408164fb000dc4800c326a04000a2fbbd8008615eccc005404d39c000a0803c3500588080421cbbf4004a3471e802be0838f510001f483ea1dfff800160800089080018501e93d001e080d3550004508060080002ba4f5b08012080244d001adc805a0825bdf0000d88020c50878006408006cd92ed7080980230e0004809ea97500001080a67a871c00c6080079d13d0e880320802ba9000b5c802a080136d0265c0801601dd3c0002060f50003c08002a106e78880046eba100114080045d07bd9880060828243000a148002db89c80052559f8c01ac,
  0x800305034b80817808011450028508002080065bb8213c803c054784004c0801421000c9c80320806e15003f88808e08000890ee7dc8134081cc4900022c803c0800dd5024bb481a408004fd09f31480cc0b8fdc009c08014450acf2480340800dbd1e9894801208066e300040880240800ef90f4350801886310000683ddb90000abc2b9c006608092bf00c9f080544243f8003208017c9002264826e0802da10403f8800c01e990000246beec009a0805d5500046880cc3ed180006c948108002a0800e7d61464c8044c34a24030c080076d008714800c098be4001008007790075cc804808000b508000d32d01a5001e02cf10001e08023d50023dc800e0e7c68000a091b840012057de00078080006704a91080060cfc6c004a0800dff0c4510804ccb926800c2080042d04735c81780a2e19900000c807e1a9418000829ad280012811ab4006c25246c000c,
  0x801b05001590805008044f90034d080647e0b580044098740014e2b134c000208022910562a08060253460009a02b74c0170024dcc01c82f938400e834d424000c080733d000bac80aa087b56300008080120815c230018c480b2080f7eb00316880e602e12401786680c4005a08010e7006e88810403a28000221db50c00020800f170594e8805a0800c2f04d4a4800a0800107015f9080660801c4f003cfc80560ee1c8001608008050d6ca4803e08022e500c3b0808401c528004c692fd0006808001fd080026b007a6100c60d1ef4006002368c00700800269cca7f480a20800e3500b5b083e608a994003c08094c300454c801c01bcb4005c4e102400fc422c74002e08003593cff4880180800c61011da8802a836fac001e2e9b48001208016f7000c0c803e47a5c800ba02527400b80ed57c01682ec01400aa,
  0xe9334000c29e26c00140807d4d0040248004065f1c01160800449584b1880242acb80000c08001bb08004c100a8e90102080262700b3d4826208e650d0000608018188af00096031794002021814c004201ce8000165e6b24002a08012bf33030080061320cc00300675e40002083e3a700005080dc08004a90086888002089c8bd00004480580801163000dd480da080bb2700077080462b583401b2b7298000660808249001a9c800683993800485043b8007e08013ed000c34839004d8dc00281e774c007811772c003c0a664400720825f3300006080800833bd70000e08046080085f04c25480fc083b9ad0000548162731868003e08443390000dc801e080336b077ba0801e2663e4007cac34ac00140824de100009480ae0528f8000a0832e0700009c80320803925042f70820208092150001ec80f20801727013048803a7ab4c40012,
  0x80010d0cc2008028094c609000030803c105f78004408419d700037080520804643004b5480660815233000fc0822e080006b02a5ac85b2080082106c48080c008010f100660080500b80a000241a4a48002a5b804c001221f0e000100800b5d003780804a080004908002a103fb3d001e04b2f000062eb6dc00100813649000744802608008150a2e98804828016800780800641058598801208aecc00341f74e4000814c10400160802b3d002df080140a03e8003005ff180024069d60001c258a0800260ad7dc00126266d80016080dda1003cb480300285e4001808001a305ff048012035a48000808007f70113d881320800f29001574803a0801a7d00333080060802027009504803208001150755c0800c0800bf50023c880229666540096021588009e04b07c000a0f25c80066080391d0009fc82660800c5f02437083a8d089800022,
  0x8f90e9000040809c4b30f800120f829c03665c38a800280800313036af8802ac3219c0038991dbc00483b245c00640800959002664803e098466d00001080466fba0c00240800f7f0d24ec803085c254003e104c80003a03783c004a21ed68008808001f3216cd8807e080fc0100039c80141f30e401680803cd100203c80c4080007108000a74ed98d000c0803d91011c7c800c5c8cd400c80831fcd0002cc81c201c898013c4d58f0004e08001cd01de74805c080243d0988b480dc964fec020608047170018c8801ec2aa540016349b3000a2080098f031914801401f37c002e0592980006080122b0011ac805412558c0054080014b033cb4807402c2b4001601a0b80012b1ac14000c1e42cc0026081c54f000250804606cdd4003c5d6f8400aa0800139056468804808007ed01173880660802bbd0014cc801e,
  0x80758b0002b0801020c4f0003e6f50cc004e0800cfb0a8478800402c070006608089270010bc803015ae6c0020370004000408002590f8f1c8006080030501a670801805fee00048091d7000480800af35dcfc08008082ccd500023080960837d2700024480043bd144001e080005304d3408044080174108dbc883a808235b10001a882acc07f30019608000a7016a4c80320800347ac9280808e08ae940084080063d002b8c809e254fe000280808675014190800e09a444002e1306c8001e296c4c001408a6ec003c08004cf005834808e0800c0b01b2a080624c71c400546f2ddc005e21f7f8000608014e302679c800e02ce900024080121d000ea880a02116f8005406132000180280b0008ac0411c013e1508a002164658dc009c08003cb00d104803808f289700001c80f00d694c00240599fc01f2,
  0x8013d500e0588038028168000c0800ce33794b08088258cc0001a0802479109004806408003b901c13481ee06377802680805f3b003af883da0814aa9000154807208001eb030400801002d1e0003c0495480018daec68008a02d32400305be3fc001408181010002e4800408013eb03a4dc800e0800209040378805466abb0004204407400061238c00054080266f02f21880340800c2f01e2d0802a097e687000024801a0499d8000a080024108005150069e5000c01e564007897c50c002a19f21800020807c690070fc80289ee674003c03b52c00a414f894009a0800bcb0641708080080006b080015b1adfb1020808000b5080028d037e610170080005308000bf22fa0104bc1668b8000408473e900048080242180b800680d2f08005e08000ad080010d133105000608015110357608018080002908002ab06b1910036405a2c000208387b3000200808a09b361700001c806611a6a000a8,
  0x80122300aca4804a082a17b0004d08046080bb4b0011648050c45ea4000a0801327023a90800c8f63e800502a0268004c08012d1014460811008013c302be4080fa56ccac015608035c30026a0847a23931c00c0830b1400e40818f49000834800c0802a1d0346148030080e68f0015cc802c240d0c00060810f51000398803c084780f000050800c27c69800520800ad953d0e480381e5c6c003c6c71a4008a080305500a838801003e5680026aabbec004c0466ec001a08091030111a0801201edc4000c4786ac00062ea338003c080068303cfa0801e35852c00487709440024080043f02194c801ed528f00066023f14004e0800977001dc880ba02f71c001e08004490052288030080975d000e0881380871e8024a0802773048594808016aa740036080a3e1002858804c0800bcf004a70800c0804dcf000bb88018080570b01a1488078,
  0x4ba70001605685c009e08042e302157880100802a8b00f858800c0800755028b90804808024d7056e20806e080213500136c80c608030bf0027888298080438b000eb8809008006fb009fa880662584ec000804aa440046080003b080004310a701005a08022210913ec803c0800611003edc801808001cf0a0a9480627298e00054bca8980042080105105538480401b537c0078080069d8ff1e480500802e0703e8ac801808009a901d284807e0822ad700060880100801c4f012318800c0800655868740805c080789500bc78800a8e68fc006008003470d8edc80540800685013b0c81620803d370007988380080440900099882741936e0021802f3b00048080020b08002390248610016080013d10c38c8030033f5400c80800a6100669480a208007ed017b408016a22064002c10355c001803a6dc000a080b2a90006788006096733900000c800e098db0001e08000ef13de0c800c0800dd3214a14801e2959c0005e,
  0x42be2800180804819015e08813c0801db30142e080c0024720028a099b67900001480280800d8d71ea1c802608013af2366b0806405bae8009814516800180817a4f0000f880760800751024f0c80a8080495500b7fc804a09d108008a09e45c021049cfdc033c0e66240082079278000c0800233006f90802a86d66c004808013c3001a348018020dcc003e0800d3f001ae0800a837cb40026085c6d70000408004063378005a05b05c000808650a700008c847808036310010d48018080020b26b3d4801808881e1000024800208fea00006041654005a0800abd4c2f20804628521c009e0800751002278802e296e740006080006b08000c70add91001ecc82ec00082b940c0028082661b00008480660a1ce800260801f7b01e784800a66c4c800780800de5014f58803802dad8002e080061f03b48480bc35fa64014a0645e002e8,
  0x8000c50800359018739006804ff4800180800cbb015ef880de991f84003c0801999000f34810e0826b63000298823e08157c700017480180441b4001408aa6ff00005c80660a1d00700000880309bf0080150080024b00729880640804627000cc08006080044307ed14800608001150415c88090089e98003018000131605188030183eb8001e04518c00180801951000d8c802c8c1d04008414961404b00244b4000c0801021001114801c0d3644002a093048002a082315f00033c8014a42e74001240cf88001c02b7a000302e8b40007a081bd7900051482620800515399e28802c06247000060800a63007f1c80700bd1d4005c2b340c0004067d64011c088d01700002c80122b6d080004080009d08003ad034561002c080028712d468809a5145fc00b631d278011208162ef0024e481140801da700516c801a0802029004768801602d24c001a,
  0x802345035fc0803a6a157400020800511002cd8805e093754300000c80320a55d75000008801c08041e7000f3080320a4b34001c0c257400c208078d9001b5081300806b2d000ab082a8b87de001300483c0015e0803f370009a480c03d89440060025bac004008145b7000234801a080112d00401080f4080075102c898800e054f1400340800b570151bc80208dbb3c00160355f8010e080397d027c3c81320804dc9019b18803c080d6d90012c0800c770b9800d208003a950fde4806e2d8068015408000b3027f00804408002f5048f08810631fdac00ba0801e170b0bc880542ad89000840803a6d0023e88018080064d019818807e58ffec006008083ff008b74800208002c501067880160824f9b0004bc800e08012710060708004020718008008006df016be8804608014cb000fb48008082823d00028c801e077ed0009c0523580076080103f002c94820608003cb063b008004,
  0x80033d3c1248800e0800dab06f79c800a6bb6f8005602a1fc009632203000120806ef3002144803403c744000208003a107b440801e0803d33007c6480488340f4000a1864e000567b7564004608000ad034f08803c0806b230002d080683ac3a001de08002e3517b3c818e09c068007039823800de08407c500006c8038032564000a0804e1d000348803e08062fb000544803c021a6c004e0800c1104134880b8026b0800140801d69000ec081a2080266502e6d480120800347071688801e0809de7000bf480544e2fac00500a617401ea3b1c00000677013c00140800ae517cec480c0081e7610006d4802a15fa28001209e014001e02192800de080d7090009948102080689f0132f881a20800035080008b06b27501b050e0bc00ba0be2c00066020db4007a080139f066400801e60a1a40034c269ac007e0c8fa00050,
  0x3861c4000408002ef0b47d480920d8538000a04eb94008a08490000302b3c20003c5ad548002ccc6ef0004c04ee580018709b18006c080040f006c308006267aec000c0800709041eec8054080efc500063c801a6c3ef0005432d33800221a510401042193bc007e0802e01001240800408000b5041ef8803608034c900e55c80480800e0901581c80260800083080009d439eb1013c9d228800fc02148001ac080040905e2f880360803139069004800c08061870043dc80061349f8002a08aa6c500007480a608003b908006df004cc9000cce7de0005a08009f50ab5048008157a24000409d515300000c804809cd93300000c80082767340046080019902fce8818208001e700f38c81a8059ea40114555d8c009608074b9002c40807401e4b8005e093234001a08083a7000ce880c608031450623b4802a086101900006880466794340312,
  0x807303009de480706e9214002606f590043808072ef00596084c20804c930004e480060800e2f1b99d0804e0800b3f00c86c8046080006d0c751880062dfdbc002c070dbc007608001cd011b9880020800bb9021164800c4b90940064082d4c004208002e74076d080d20bec44000c156d44001e356d48001a08006650072f480280800cf100366c805a08012730012008072082b01f00015c800608024f70008d0810e08085e1003dd480740800dd500319480cc0800a49094f6481440c47e4027609f50000340801271021018804e081861f0000cc8096080109d002c70800c08287e10000a8803804fa38000a1d4cb4001e08242e9000f78824e805e44012c05727400220800071367ec0801e0800a81635f348038080202701b83c80480802f750006c4803a08174d10000f0802c080354108b138802482073000ca080042747ae4c800c737d5400ae111fa800540800089028ec080b6,
  0x800907417d388006080d51f006e64802a29530800062dcec4002a1c3ab80036505b0c006c09e1fc002a0801877078c608014419048001e080033502e30c805e08001255832008018046e300008080a8550008c0803acd590c016e0801675095c108032080118d1ce99480464f1b8000623430fc002408009ef002fb48004080dd5f00033c800808144410028dc8048080023b284f5c8016080028701f56080baaf599c002608005db002ae080486fc11000364b3f04003c393634027c4f57f40396080374f0024c8804827e7c8005a0818c9b00076c808208007d3af6e00807a01b37c0046080406d00d680801a080004318539c80a00f22a4000e08028df0794908088080a0bd000ba0806008572d70000608006080071f00783c80f208047bf023b7080160836f400361f996800d80802a7309b7488024080009d60fea0800c16bdc800140801e7105f9208012,
  0x9ef7c000608008bf01465880387fdde8061c0806fa30002a080ce080c2b30027c48090080020b007c94803008004d5182b24800a0804b49000cf080080807beb001220803a40ed14000612d0200014080067f0144288012346ae40064080ae6b00032480a808003470d6254801e7e8c40002a0800301a84dac8002080233301f1c880280801ebb07894881e65fa30c00620800f1701a5888004151c80003e08071ef0003dc80060802b3f00732880180a63edb000008804608008c3054b34806808002dd03f9ac80d80800ad93bd76c8004080094313547480ae08003050384a880320800a9f00775480640801f4900e3f480020800b9909983880960807f31006ecc802e0800175080027707cce100a208001399186cc8092083b6270000988018080635f000ab8800608010931f0cc48070119e8c018e0800d87001a00810808015490b7230813c08261e30002e884be080232900b494806008079a300043c806a0810e8b000948803608062dd000b6480380800d030025fc800a,
  0x1c3380000c0800abd4040e88096084e8f300003c80629223e802280800fd10020a88120081666900038881c8c2f97801e6b8d65c001c0800821b67e1c8054080986f000ad48042080010108002f904231900680802ce104487880340800d691e66f08006b07c3c000c0805347000bc480a20800c89026f28802c08228c50002908004080077301618880b40801357000fc080922f5a5400180809cd700045480160cb6400018051cf000ae0379d400ba080008308f04080983d2c50001c08089230015a8802a081825f000b7c80123434a000c008003fb0b892081100849a7100004083640ea1c80194080a7d70062b08054da6c080022080006108007d3034a05000208064930010608012080d7b30029fc8012087c94f0000c880160a6fec008a080348b004308803c80e260001e080138700e22c804808014d500929481a0095f3c003631cb38004801b7a801cc0800013188c40801a0811f59003afc801c,
  0x80025f038cb480c409668830000248006080003d0800047070bc1002a08046f900d20c801208029a7018fd8802a06843c000c08003b311ea1c800608000c50159f0802008297d1000070801016c05000242b17d8003c0801567296bb08042049aac006814408c01a808006d3004af482f008020c300880480340800e751111bc8084183ad400306eae34003e0b70e001a402bc1800720800fd9010934813634c9c8009208030cb063d9c80640802ddf000594800e080b5ab0001c080341e06180008080067908009250029d90048082eca90000c8802208008dd00611480060800337018b28800c08083cb001a10809e0803dc100247c8124080763f000c0c80560800eed0075e0827a08032cb00a56c827c488184015805f87c003408033a102b3bc8044078824001c107994003208000f108004a9037529002808071fb004c688014080048b07c600803c0803c17032168808a0558dc0052080068301b990804a040814005e,
  0xb23d400d40802335000bb482200815a690000e485cc0802795006aac80ba08712fd00006880044adc90000808012970087a080120684dc000c0800017165044802832292c000e02231800d60215c4002430837c005608014cb00c5f88004080373f02e8f0803808422a50000a0803626b714000a01b060003608006832f1dbc80060c7068008a5e290c002660d0d8000404398000260800e21022cb4802401ba640016080062385b9c080cc03b118000634211400308b50cc008c4afb24001e28edb80052269544000c24f24c002a1b6ac800780ff5b8002c209d70002e280cd4004461d34403a2080155f00df88819208526130001c4808208001eb025d40804201dfc4003208089b3000b18819833a68800540800c2522d90081d40800397707768801e22711c003c023f3c00a8,
  0x8010730059a0806808b6300076080e053001b6c838c08006d901460c81780a0de3b00000c805a02bb180036219edc017608015d70024b080e2054834000208025b100656881080800377049d78800a080be75000894817607db58000c080089b00226080162bb69c00600e550c002a080b56f0001e0800e086f3950000a4800452571400c002295c0032197ff8005428a7100178111480001e07263c029c082f84009c0800d4f001e5c83585917bc002a164670001e64a43c001408013f300130c800c0805903014e34801c080067f00237c8026080a58b00c530801c0560580024db561000380801093295720800c080fc610000f880c6082255300008c800c2af46400303a9c4c002208087a1002b8080680d6c700106194a9c00680c5d4c002234b5100018cbbfe00026080144d02fa1c80040805da90002648030,
  0x809241000aec80668aadb800181655b800300800a1f0024a8801a039254002a08123cb000550803a0287c4003808205ed00022480360809c230008e0804c08099c7002778813407eda00058035d90001408006555be2f8801e42331c0064b47c7401ac0800cfb00217482280868257000064805e56b020000608000c5110ae4800e235508001e081f6f900028c802e259860001803375000c808024a105b5a0803c161fa800220803623045e04807a08043f1016a30837c080018d00b3b881ce0aae96500000c80560804dfb01aef08004080e0d70001c8806c08087770131d080c80899c5300008080be080377f00051c8002691c000054080384b075748802e0811d650002dc800e0800fa70063e0805e08004c1089d548006a777c800200802fe704e908811208012df007a7c813a0800f5905f9c08084080446f0033b88040095817f000018804e0b964c00140801b7f000a94805a0dc9400010,
  0x803611000e1c804208091c900048080240811c23000288809c0a14000026080083332e654804608023ad0c9a98805480f580006235e094000a8c6478000e1e2d94004e995a500024080085106d5c88042038fe4000ac38fd0001a366334002202107800c608242b900006c800c0801e8910a304809c08d459300003c85d2080134f00804881b039164800d00d3d88003c02a8a000720802f8300e6f480120862d5b0001088012080197901c674803e0813e8000691c4b400603d0ce400420801391015dd8807ca912b000380800e9b194ec0808a0d1714009008000e53926e48052086154d000108802c080049d225b3080040804fcf00541880d22e3f2c005c35bf84008a08001d322bef880700d669800e40800035080025705133100a81834e0009897e2b00274c4a388023c0265d000dc080204d004c3880200de3580022,
  0x800049080040903604d000a5d9cd8002c4aa520000401ce180054383910001a1e9c44000c027f4c0076080a5e3001218803c08001cd1902008020131b40002a0856ac008a08ce57f0000288012080378d01a08c801623c508003e2d20b4004208019930011988024080594b001fc0804008052bb009840807208368330005ac804203be0801dc1cdb60016c27925802ae08036cd000434805a16bba8015a080014b35ea9481e0080576d0026ac800808008db01e004806699e378003c082daf300005080340800f59002388804e21c294000e08007e103c8f080220be98c00180804207002004801a4363d8005e082e04b00009c80260800dcd404a20803c080e34d0002f880be17fcdc00540800a390016a4832408002510253bc8032080100f029708801e26cbe400900932d7500002c80520802197010fc880da1c60f403d20800035080018507df01014a08ad89d0000648034,
  0x800445006960804e02df9c007a080356f000a90800a0801ae3000e6480181c70f400140d80140018080f55100016c80300800b6f0d4a448016029f58006008053b90050888014085940002a08044a10023b480c0080092300fd6c840c08003132fd69c803608003f12010d880060802ec1017b2c8038081761d001804802808001370800481023275001808b6f8d0000248020715f0c00ee0803cdf034b308240080085f0dd2b080380800b290a00a0803a08000c701734c80b071da9400060800071079b80805208000291892948014b1877c005a08004a9998600800c080089b02bb588058080d3970009a8808a0797ac0062080599901a5608082086bbc100018c8084080017b13158c80140832279000104801e6c89f0007008004fd003e108276080047f003a4482d00801da70189b4831e3ce35801c208001250f6cfc802622160800722747fc0012080010f2ebe90803c068948000c0818e710002e0801e08006d90c83bc806c,
  0x8194570007c0810608000d30cb19c803e37a5880172197d54001e01b168000c081858100060080600800089080016114c941001e0803d79026bec803608030590058f8802408127130000f0805008bb1f5000050805a079bbc00ae080524b01a1208028080044300b49080a4b4d0d80006028234007c476a54038408001f308003b302652d00380801b41003c4c80cc027a0c01c20851f7f0002b0820e08000f1080026508ff050024080022d172c44803e0801d99000c5080249a06b80024080046900b30080060803ed70019dc8028080607901cdf4800c080320900a31480660800cc706b7c0803208059ff001cdc802e0e79000078c2fd30006808003cb0079c0803c0800977017af8804c0800eb90098d082ac24f70800500813cbb000748812a08061e10017dc81ac04cfcc001608074a7003f60801a080006510d1a480180806e290003ec806a34387800fe0c2944025e08004cf38fed0801608f3f400020805e390003408070,
  0x23100001e0817263000a4480780380dc000c0800ed5005b2c80660800025080003d168091006e082242d0002ec801e9316180010080160701831880aa0801af3001304801606e118000c036120005a080070929b6ec800cd788840012ac16d0005008017a5005390801c0602e80138231a3805ca993b64001a08012230cbb608012265ec4000a082aec30000a8803807bf6800040801fa5001410801a07a794003a72964800240a3c8000023152cc011a0800151012178806a08cff550000248234029fac00260fd8400048096f1000301f88300022080013903545480506a168c002201bf18003e080215f052c4c80780532dc00040805e9f00741c8008080d7ad00065c80480ac3e4008216707000560a47a4007202f600018c08001e708504881420245dc01822335a0013c0805cc9008ad88194,
  0x228ce4001e0800815002a9080360800a97368a548006082b35d0000d8801401f03000402389b000a40805a9d01b9f88028080035b15fdc8801a0e972c0048020fe400b808010251973348026220fa8001218676c00340a5ef40008081799b00042480780803347000e7481b00804a81000d9c820a08001514527688616080092557b0c480060801df9001740806608000c108004270537b5004409a3f40028080fb2f00195c80180802a2500bcc48006081f67500036080c208071ad000554800a0b45b8001a08001bb080061f01706d000401eb340012032b68000c08005290036308002145b5c00220850c57000138802a8de6f400202c8b1c0148080031d1380e4801208105f500534080b6c684640078650b1c0030ce3b94029a08038e3068f50829a0b1e5401b60800dff2158d0802808001cf072ae0800208025cf005e4c804608001a5ae19b080500800f0701c250801608000e50468b48042,
  0x804dd7002e1880c007103800160800a21068d84801896930c007e24057000360805c2f006d5c81e208000fb4a9c0080540a10d79000008801804b508037201c73c00ee02d1980086090331300001c8042020258001605a7440084080f06b00033c80121baf80001e1502ac008a790ad0015e080281f061174802e08069710179e88024080689f00177080d4080026505fcc8801209a618f00001480780800c310027748118080bec000e503c98001c080ecdd0005d0801e6ecc1c006c02de4c0018080004703e1b4803608278b90004e080560801d5d000cac8004024f3c000e08017ff02fe30806a0829677000b3480fe080271904ebc0860a0810e4900264c80020ccbc802280800c771af8a88042080432501ab3c801608015c504c8d8802a080e5850059f48048106b3c0060080006783ff0480840801aad07c5fc800208043c7005fd88006044d7c000a08034010007088036,
  0xa6590005a0468fc0078032eec002a03a998000c0800bc3013f808024080a32b007a5880ae2de25c05cc0800a6320d7cc80240802203003a1c805e0800a3d021cc0807e08000f1034ee4801276f6200038227ff000221208ac003c08008cb044064800c08000e918bd6c8072080227f049608805008065ff000248810e0257b40070a31ed40014132734001c0f3bf400c07bf71400540202a400443e852c002e0213f000489227a0004407139800525e31ac003208021950052d0801e08061ff00079480be028b18006c08000ef08002810177c1024e095b9ad000034817201f74003200800fad03398080bad6be14002840d82c001210000178b609880620dff0c001608038ff000af880a225214400ae0af8a8008404920000140800407061918801e109f6400661672f0003c61313800a8,
  0x80454100fd3c800c3e7ed400222209c8002605fb4c002a0801709006098808208259210003e48026080015d020668808a0803ae100071c80340800595ac17fc8038cf30c4000605833000100800ec3003cf0800208981a1000044803008163750014b4801e3decd000d0080080f008b50809008016eb003990818c0801b6b000a988074080033b04ae9084fe28e73c01ec0800e7d65d124803a57cfa8003053cf280066594f6c00500806fb5010484803010b044002a0800679003c38807011e6c80032023a5c000604fd0800167a7474007408f6fd700001c80280801fc001e08002c5183798806608014b10430bc804e08503cb0001b080660800089080048b063d45002008021730049cc802408001af0619c4802e0800d01012c60806014bc20000ecfd81c000a0800b5716dc1080065bbe7c008608242bd00078880100610080096080026908334c8002037138001c,
  0x812b87001a38813602c904000604cad0005c080003d080004703d0b900122cc95400160800a9f00e178808c080072701d470803c06452801988b14b8022c0e59b0000e31907c000c438c44007601c830005ad265c4000e01c060000a30c9b40006080a651000300800c022c68003e0809f6d00070c816802d66403ac08725350000fc80441d91ec00400800d8b00d884800808005cf008404806c082042900062c801e080993d0043588022b47e840024080042d007a948044369e8c008e080191b004a888102080be8b000cfc808688bf88015c0800d2d00122080042131c8004a08c8fc500004c80880802141101994801408e3e7900005c807c0800071080044f08f185001e0b70780060196c6805f00851d2d000088802408008230061308016080065503b73c802a0804b130003f080060803e7700cbac808471075400080800cb30cfa9480181823a40054,
  0x800a7b0016a48020aed6ac007684ef70001403cdd80048080247d017638804e2dabc400ae08002ef69844080b20801877101454858408ba8c0016080050b0437b88012085063300006c804e641298000c021ff00008080008905e4c0802a08004bd063824801c0567fc007a08006c50023c080607d1f80001008050ed000de0801a81c9dc00347382f400960b9da8011a087002700011481940801afb000f7c80043bee2400300800115067ee4802a0815e39000180803c080163d026a1880920fdcac000c07e16c00040807685010a9480500800b290088648004080187101860c8018081821500078c8044080dcd3001fcc808e080025148724880e63cc37c055c0818be3001044803c080139f066e6480080800e171487e480c40800e75019b9c80020324b00012081a97b0000d48010080e8330001d480080800fa7072674800a0ef1d800080809bcb001a68803c080214f0008c0800c,
  0x3e5300000a080010d0800161019bcd004808001993262a480629c542805c245f6e4003208064750012d08012080008b08000c702d9f500a28ba19800be080338304173c8026055a80005202d4d40050039a04002235c658001a080007f02f2cc80121c99a0004608003ad0086ac802408001a5080022d00d17d001a36f7a8005e08125a10001d481d66da21000fc08001a5080031d02a969000a08003c70b9a3c806608001d3958cf8815c03a7a00072bccbd4023a4213f802720800fd90ed314805827a13400840827f9100012c8080080143300598c80100800d6900822c800604d58000200800b151c4740801e026564003a08007e100b8b0800e080b119001b8c804e081325b001a088030068b78001c19ddc000980800a3dba9af080c0080069d027130801c1c0ea800120d58ac002a797ca00008099a30003c08098c900128880240801f01025630825c08026c30025c8801e,
  0xc58f400c008577390000748088080041b00ee5c822407430c03a601c9b000142388f8004e69aab40016276d800002056b040006493270003c0494a8033c080060d331b8080167c923c011a0b15a000261262cc0040030a44001808002ab0348fc802a080008b080015d0813310002155b840012080144502c858800c0800167080018d02e491001c02a918001e081dc350007bc800e0800313147e00800408000c702ce08802a080c2930005dc8008080e717004a8c80a608013f901e1c88018082b4c30005b8809208164e70005d4819e1ff9a8034e08313750000a480b22586d8009208005cf174d0c823e0805c7d0053b8800c08024c500c6008014020d68004c08023b10a44c0800e10072c000a02b1d0002c2c0f680028080078b859c98806008108ad003828817a615aec00620800ad905b090803a32982c000cb1f864000e080294701f2388024,
  0x8496c30002c4802c080153d08feac805a2205b80480253d9801b60bb64c004808006d30842ec8004b72214002408000d3080022d07d9c500120803865054828800e080c14500a35480280809007000a5c800c080097100ff9c8044098c5c001e080b069004f30803a02da8c003c0807c370021fc804e08000fb1d3dd88006080013d080017504178500260801ea100911080580551400096021624015e174b9801c2080010708006df01958d011208000f10800301036bd1000801e5600124021a68001e08000e30303b480cc08037f1003f54802cc1da4c00820801c4f0130f88030363378004a334de4008a08325670000e0804808021f504e590806406112800d2080007f104bec800608004bd00b388804abc068400dc080062309dadc818018d6a4000c080060d002f94800c08004eb2d6c3c800208041f9000d5880120801999156d6c801e08002d704d848806a0e50d4000e150268005808037070205f88002,
  0x25290012819298001d8080dbc70011d081a40817c150001688126081b9110001ec80d80806d73006edc800e17ddf0001816b740001813ea10004c0800eb11026a880200e4bd8002a0824e750005fc80700800d21310cec815808104090011d482a00803139007f6c803c08fda9900001480a25902280048449978000408005cf0b2140806808064f9000710804608073e7000414808408037ab003054827008032d1004944814a080042728c09880de080ce4d000dd48002044e2800160802d61005c64805608011f50987108030080240b060a30800408005f30265388048bd8c28008a182484003838ba840010a010340044113644001e1160900058080e5cf0003c0809e18256c000a05e890001a90e12c00fa3931c8004e5f74bc00b6080082905d94080ee48ce9401140801319018dec802c08026c300077c8060083010900005c800c084c40b0003d4807c,
  0x21631800320801ddb018f7c804c0800233080035f0070450260080083f06edc48048081bab100051482a005224400762058f001f80741c0008c0802185009d78802809ccccd000018801202f55c0014097fe4000697300000425514d4001c1f713c004828e75c001201f9b00038039aa0002e954e3400269ad768000a0803bd1009624801e08000e30e5f08813e080bef90008348026b7ad60008208055a9003c0c8038094487500001c803a0801ef7014c8880742cd1f002a0081125d00109082e608040a900ce3480120801607001860805408149170031c88030080033d01a328802408065a1000b7080c808008270026808042088ec0300002c83340801feb0b622c802605b498001208114dd00067c80360804e1d0003888010080051b1b028880780322080080080588d0003b8807227a5f40046082853d0002888024080074fd8b6d0803c05f328002a0800b99121434802a,
  0x839c1d00007c83900987e43000014812447814c000229d58000e2481aac00e60801bc5067b10800c1a11b8003a0807e5500bd9c800cceae94007808000e351900c801a08002b30170a880ea080904300c59c802e5ac9480042086a69100008480060800071080060704e139000208000c1068414802e08018fd002bc880060800a8102fb44805602bb10007008018770e68b0805c080a1fb001c7880cc02036000d81edab0005e080038b2461148096091b47d0000188038081bcb3000f5880a8080406700e8288318171e38012608001a3d6f21c802e176df000060800ad9089724801e08001070e4138807808030a9023b68804e082fd890004148090083904001221f408002c0822009000080802e08003a1a054ec80124dcd0000660f0a8c003e08004bd009458802821c01800d2091f263000024801e0e38f8002a0806901006bdc803823961400e44f129c001604bc300054,
  0xdd27f8000a29d9b4001e0800593006468802c080399b0451d0800a5c1f3c001240f7b8001e37ebdc0096080025106ff90830c080041b08b03881ec0cf1800048080023b0114f080bc0882c6f0000b880280d40e8006c08001a30c2d30806208003590cae5c802a08002e306b8788072bdb324010008020ff00387c80e6080019108003550581390036081436f00057480be05d720000e080017f00a31c805a084edc10001d0809a084c52b0001ec809e08024d90173e0808e0800481080077900386500f80801093033f04814ea53ca8007e0806f7d01f20c802c3ffeec002e023208000e0803e290003bc80a808432c0070080563f004e3c8036427350024834d840003408004e10112c88026023abc001605856000ce08010c9009934808408053fb000cdc8190b2698c002608e219f000050801c080007f173718801e02157c002a0873d87000168808009facff0000088088d1bba80086,
  0x8053e90004d480f82fa09400520803121053d308014468658000608007b5032f84805e699c60007e69c624000650653800140aa3f00042539c24002a0800653006e0880d2019ff4002a0228200022143cf4010833ef9400de08018f500147081404e92f0004293fae400c008004450183dc82a410c47c003e080011b03d4788012b5e7ac0006020c7800ae7a3bc4004208008533d3468800a0800abd02a7a48006081ea45000078805408aa7970000908242080890900077c80be08057c50173708056099e7400041ab5fc00305493cc003c2ee21c009e3e71b8003c08006df13085081c8080017b11d260813e0802c69000de48172080094304cd4081160800067080013d1f4b0500460800097080017501e169002a085e74b00006c80020801a4d015550804c0801de10007f8803c10d6a000b40800a395d5fe88062056434000c37639c0012,
  0x80084100414c8074080d96f006acc80521b06600008083b3bd0003708004080a4ad0039188056080025700d5ac805e08116e70001208074020698003408a510000802080000520d6fa4000c0482640062082663b00008080461368540042558e10001e036fb4005402841c00ce081e661001390800401c6c8005673c28c000a027438009c0203d0001a08056d501618481560808893001a3081980800c250ddae080703966000174c78b2803f2088e66f0000948064080013d00f8f48080080933b00115c802e0806bbf00b0708014021c08002e0862f0500006c80122abd78003e01a35c0036877280006404d53800320ddb5400460801867019b4880848505c002be2b9554001a080004908001fd2af89100720805e9f00c32c8030a3314400e40a0fe4014208005db2587808176080074f00412c82080800d4f024ffc8030,
  0x8015c10046b08050082bb2b0001f080300be190000c08004930118d880483f5608002e080184d0958bc801e0afd700002082b2a90000748028080046301e8f480320809f050069588030219e18002805bc98001e0800dab02547c8002d7a338006008186430015f880cc08011273314f080160854ead0000848006080b7d1001428802008005d105f338805808000615205a8806c2aced000de371874031a08010a50029c0826808001f3080028d021ed10276d8435c0008a16be40042c10f1000040808df500c0d8806e174034002e080155f22abb0801a080797300067c801e0822045000140800c083acab00014880460802345001ee480060801aab009f30801e128c64007208039e5000bd08056080029507043c80a2080028701798080125972a4002e24d20000265fe43c00120f57d000280815aa50012c0804408007550568e887f201f99c00103a52f4002006d40c0004,
  0x288a0007e080038b02eb14800a0801f51004b90800c08004d507d3e880b406bc10002601e43c0016080011908de28806e080529d0017d4808424f01400660806ee3004868802e08011c509b154806c0805e57002e448018a889340222722c4001a40800ffd193428856a92d774001e08009eb00d128800839d888003408017ff00f6f080424155b4000208003e5226868801c0647d000020a82ec00ba064fd800aeb54ef400120c528800340806d39013590801a0818f6b00023c8048c3c74c00367feb2000300302c0001c08015250420188026084915f00022c806047469400ee080b2000c00800e4b02ffa08006105a2c000208000d368eb7081360809c5f0066cc85a208000a301ace0810c080018d041298801e0956de700000c8026080009508000bf0a0dc1003c1086c80030089a9c7000058800496e7600032080082756c1d480124cecf80034,
  0x817b870004e080f214546c002412b36c0048080035b010544800608002e3016f288006cdd2240004080f8d70000fc800608002570b93b880ae0f048c003602dab000f2082494d0002148064081d27b001974804404716400580800b2300b16c81f8080089f06696c836e080121f074440810ccb3bf8017603691c00b8084d7eb000054801e084c393000090800c08001df013e4880202f67e8002a08059db00296c8024226474001c93705c0020082bcd300026c8078080163d2efbbc8046080071300769880b6184ec4003002fbac005e4d89e000560800ae744cd34808e0802bcd006558807e0801d7d015e34815e09446000cca55c7803c01bfa7801ce08008510ab64c806008249f10000dc80160801795001080807408004a9005e48804202318c00046e1d8c0006080019903d8008036104874004208031f70091b080504cb6500064025cf80044,
  0xa1fe000300800c4100130080be04d51400780801ead00b79c801e0801b830015788104080c8cf001d50800c08000b308000ef11c219028c0800a813305a0809608021c10013d4804e1244b8000e0803b9b00088c800a08001610707e880080f7b880034080080f5ddc508080cf33b001980800cb30eb280811808000c701df1080e4082650d00082881820c5b54004608033cb0102d880860f1564002a01e66800460801807043cec802003040c00ba0800ae546e7a8803c1a58e002e073aa60001e069a2c006e08052c9010ef880120807beb01280c803a0804219005af08014031858005808010c100a6088060097844700001880440f2c30006413e7680102080078d048f6c8044080094d00b92480fa080011508002f90140e9002a08004ff096a14804460349c003c04080400f608009ad0f85588024080800b00028080520803eef0021b4806208004cf045da88190029ce8008c08009c77fbb608160,
  0x366380002e4398b400423d842000ea04f5cc0024080359903cb7c802a0844eaf00021080a8b62ce00200080441700b1a0800620317405e82e41f40016080050b539e38802aab30b400063fa1880090081489f0015488024038a900068080010700e4408004080014b026ec88014ad215000281515c000601971000024cf9c480014080040f00d07080a80803853000a40801e0803aeb002d9480a00cec1c0048080694901557c805a045d800050080079f08f02080180801fbb0031d0803008051c1026230800a2b0be4000c51af5c0054081cc13000324804208a65bb000018803c08003b9008580836c14e8a80210d4c02803668782a400201d419c0036b70cd0002408004a30c30288004121440004a0d79e400063ca9a0001008002950b7c0080120d761c000e2540c0000c1154380024,
  0x80085f1d5d4081920814cdd0029f4800e03400000300800cf715cfa081aa302a3400160807fcf00d3e0801e0800a9704572c80500802029002c9c8052087ae0006eab517c00760801cb5054d088032080015d00e3bc80480811ba50001dc8046080021d0c70c880485cb75800aab3eb640042178a9000c028ea90000608008c31252348016080086900f3488012080020b01770c80204daf94003a0800269183a20800e080008b08001f702aa85003ca06d6c002e080172301983080540826347000c7880c0ca6c98023608247a90002e4810e08000a70d084084ec0806727000398803008007cdc808288022080048b635874804208003b335cac080381462f000221e6ce400f21c4fa8001c027a5000140803c35014788800408181990002408006040a64000e0800f0d02a17880600805c05013bb88004038850001e080346d02343c80320805a170011b0802e080931f001944801e2a69d8008c,
  0x8177110011dc80c80658b400586c567c001a1dd7f000fa0fd04400aa0274b800ca0800d2105b194802cbca7240054080030508005ab004f95004c0b6d0c038008009071529bc80e806d6a4001a682fd8011a08003df008d2c804622459800e0080041900ae98801e1a693c0022080280300538880200800727003ef880120f9ea40042547b50016c0808ab500532882460e0b140026080017b08b900803408007370414d880201093880046080004f0b2e3c8026594980000a08aa35d00003c807820000057b794480a80372540294080123700278481dc0665a4002e08003ad0a45b080c221dccc00f607a080002a12e17400064b4b20000c081aed30011f8805808156f5000138806601dde4001401a1bc00340807af9000684806217da180028055b18003c08061e10096f0804a036e740018089881b00001c8136,
  0x800b5105985481540800d1303e0dc802008001bb009fec805e203e980060a8cf7800fc08003a900510080ce080dd5f000214801e0804f1900bcf8807849ba180096d4d874003c08297d7000494802e080f6cb0001f8806208008ef0141ac808e577488017022b748021a082332700030c82b4080028100833c80880839b2900005480c00af88400121454b800660801c8d034404800808115d90015d4800608894df000040803a25e42c008c08005d14410ac800c08070f9003bb4804208000530b466880220a2384010810b6b4000e080f071000478804c0817f9f0009f0807a08002f506197c8096360010025608004e1012a8c801a05f950007e05189c007608009f71c2a68810a17a8fc01b4080031d00eb8c812e08017e1004bd0801608058c00861f4f38011a6673e40064080031307c344802a08b4bcf000048801e080990d00441c800c9c666c00260800e5705ae788052,
  0x82b337000300803602c2d4004e084add30001688012371bec000e08020a10dd27880129ac6e40082080a229007e90801e02d744005a08010792923e0805c0b6172300000880641a47e0003e08005c913cc4c81ea08001010e3b5080180801b650031208048151710000c0800853013248800808068e1002c38803c26def0001e0cdce4003607c2e800f408004d5389b2080500237400052080010f02187c800c081c30d00035481820833b2300008082dc2af6e8001608ab373000024800612795000207f00d0000c08001bb080078b00f1a900760822e7900012c807a08004a3082da883a00806343000bb880c009d368001a0816a890001e48070080008908000c7048775000e080878f00dad8802201d01c00d4047f5400d6080065500ca50801e4ef504000e0ad798002213ff5c00020825d930001308036461c4400060d4758003a2d2c3400120809c2f00c1208062,
  0x801e130301488010036d6802c645c01c020e319f2001220808bbb006644807c08001510392f481200803139000bc4827c080059513c25480020801f990028788018020ed8009a0807faf00048c800213cf4000368d9ae40022080078bc121b080020e89f4001e4b5410007c0808447000b58802c080006dd10000802a08052930027748076a0f5c000680c2170001e11806c007e08001a30411c8800601ab840082080084102e1e8809e68e7e4016604aa6000140851b6b0000c880946c027002b80de7e00032080036d00c704803abe00680006064af40020080043f003aac803c0850e49000064813e177298000a072b940068d8f53c002491ca8400e202ff2801e80466d8015697f8040060080033b02be1c807208022e500729880b2146c040012080022300ab9080141765d8007608100b70003b4810e,
  0x70d388000c08043ed0004b08030da7090009601b75c002a08051f7021390803c08017e101cdb88008080b43d000298801e0801073015a9c8010080c2cf0011ac8036171780021212fdb40090026aec01240811f8d0008dc806e082ffe700008880240fc490002841118000140870d770000288066240cf4000a08098e3010b4880bc13330001361408d40104080022d008f5c802808001c100b1e4800e0294e0006a4421f400360801d4b16cc208090089c40005452a9e8015c080032b8071e0835402e2d8000827a858003c08668e900023080fc2150d8002a087f9c100001c80960464f8005408005c901e11080341962480020080248000a0812a010000cc80386472fc000a4f6a700024080006b08001d304fc990024080007f04ca40800e0fa9840030080cc410026cc808e1825c800560b74e400040803f5902dd8c8086,
  0x8009230cdb7880b408005570d5db080f8068500000a0800b2d1c18148006080108500fba0803c265008001a0807b9b0024dc8010114edc004a0801ec7094d80801c0800233006e8883c6042d14001a0801c5500159882e808655c300006880c0022df801660801a3f001bfc80ae02a0900044054d5800180801253000e088010081df80008c0b888002a0fdb4c003008096fd00374c80160809c490029b880360941940018080006d058344801a0386680004089549b00003080360813f250019ec800c2f3f9400124c73e8013e08002a55620d4804a08042c50508b880240800e753d51d082b62ceca401e826a8440012209590036a08048cd000f54819402ed840090080d4b1004a44800a1148a0004e0801271000e4c80020800be173b34080060800083023344806408002c5047a2480429711d80006c5a3b400260828eef000a708048080002f452e00801c,
  0x808f4b001c8880120804b3b000824802408019a301dec48024080a53b0007dc812008011ef218e548024081853b000184802e0805e73000720803c81ce8800ce0805b9701363c819e19a710056a091e40b00001480c608006b98a25d08006081428b00226c800408058bd017cac802408014e312408c80064e47880048084be690003d880060800161c5d8f4800608004eb2f6be080240802141008e088012080015d212454801a081f9db000340804e080203300a1e480300719bc00167c8a68000610bbdc00ba0916887000018801e08101bd0002ac8024080429700c42c802a080364f0540c0800644b50c006e080049d00d5f880040816900102080980b00047480e60800f4d00cd0080160351e406600a16dc00743a611400580f444c006e07c9a000b40cef48008e088be4002c0801c8d000b0c800a054b7000120802e5b04a37c803e082f501000170809a314154000ea5e1400034,
  0x1f08dc00240800d3f00ba7c805a08000e3080047f026db900ca10c6bc003c2ec65c002008005510974a4808208113dd0003a8806808609804d8883158019a6562cc015005050c00d80802f810212b4809012d304001c080122b0720cc801e080a6b50045f0803848c16000640638b8001e0a9b84000c7014e400984a489c001e06d1d8001c080013703d86080961a39ac0062081f6ab000170802208008dd0091a48008080017f080038b021c15004008007f70aec3c806ea8b20001b6087ee2100011c808a081e8bf00028080400800a7f27cf00803c039c18008a0816d2700024c8528080154101251c80f001a3340026080ad81009538803a0809cbf0006fc80603d47cc001e02ca480050086f2450001888018ab3838002a0800f170021d4800a080077901ca70800e0345d4008a08017f30a0b2080940806c550008e8804801d7d8000602580c0092,
  0x809a4b002bb880040800cfb0576f080546920b8000815a6a8004608006d302835c80140801aab0a308480161b5e08003808043b500107880fa15663c00720827d370003908062080281301e44c80c6083820900008080be08004a9005ed4800c02790c000c08485b900006c804e088f6800680800a21003208800408152c90002a0802a04743c000e0802d6500b050805408002bd094538806608021d7000c1c806408001c10439a4803e10be980084380510022e0800eed44e85c800a1320c0000c08008cb007458839e0802777005e2482ca080026900684880042861700050080b8d50042b080acbe0848001e08006fb0094d480300885c31000024800e0800aa92883a080ca08004e1008574801207b8e8000603e154005a0806ef30021188014080b0cb00278080108288a000360801cf902228480900bb02c001408cdccd00004c80a0080392903099c80300802c3502457c802a080384b040f088002,
  0x83430003031f050000208044a500b494802e080139d005190802c1087d8005a2c767c0012080017502d0e0801608005d5027564809002aec4000c0358a400a808007510046d4800608038dd009ea080320806e17000434819833c6d4003a08009770f4e4881acc490c000a00804de100060084a608594b30002b4803c08454e100009480220464e8000c03a9e00026080ba6100199c802808129b50000cc804803cc0c006e0b468800224d95ec011408026dd03b16c8006054f60003008003e5108f0080481666b000c20dbb74009a0fb1480002080914f0072ec801222dbf0003c0801f85029bd88010080011b0800337016819008c080db730006a080bea82a84008c1ecf7400060ff8c00016393bac005c05aa84000a08280b70001f880a496e30001fe0325940414081014015a0800d0f0053b8800c0800ddb054510802c,
  0x3a17000b40371580014088600008251801c003801e88400b214bc08035c053990017e080005908000b50cfe7d0008080ad5d00063480180804e5f002dec801c080413f0008ac8014270ca4001c08001cf080042d01e085007e0802987087c60817c080010708005bf014c49000636536c019e08001cf08003df00e0e10072080887b001d2c802808008cb001a94802a03b44800840858e5f000270800c072438003208012970fd01c803cc189f400580aabbc001208005c910e61880681c80e8010e8a33440036080b5a3000c1081122a22bc003c084805f0000cc80a2080150b09e6d0809208003590af6f48130080098f0101648116037360010e0807b3b0064848034080169f08621480260807db70076d0810208018ad1c9ae4833408004c702cde4803c03cd5c00120649c8000e080018d012f4c8006a693a0000a08006230072e480540c183c01140b2ddc002006cb2400d6,
  0x800fa30038c080100c6660006608130cf000a4480120800107cef310803c0a2468000e08020e712d6c48040080028dc81f6c803659f85000ce081f2b50002ec802408010b10029e4804608000c5b7e4c0801209343dd0000248048080016f0128948008802c64002a0803dbb00050881d22d0b0400320801021002120801608221b70002348012080018d080067901671100080800d816bd44080460354540002101030000408010f10030d880120800b110097ec803ca6974c0050082966f0007fc801e1cbe9000880804327026ee0804a7385b4000c0a34a400ee17a498008a080009503797480da0801a6b053d70827008008832158f0822608004ff193a1c801eb32a880066037ee4007e080002f0a1220805c096908000c0800cb9008170806c0b617db00000880460800727035d6c808c2f971c00e202775000ce9443240042a6a3b00082082bf550003848014081b497001b1c809a,
  0x81432900247c801c080059f01e5ac800c01d394000c0743f4002028f0cc006a080061701f7e8800e0807f3300527c8042095eb6f00002880180bde08002897c0080060082c569000078804a08021af0082cc801c01db44005001e404002808eefc00bc0831d830006a4800408041f900048c803c01cf14029a08003010270608248320fb001360800b2300513c810ac2c45001ae080037100560480fc0801c4500be2c800c0800493023b5c800808021dd02f1a4808408050d500aa6c80220510780002080259f000884808a30b9500028456360011c08020690025e8800609f674001608001918cca308002053914001254a768002a0800e71242144800a2e1a600030080007117ebc080360800985004014802c08000b50542748006b6ecd0016c080520902356880e6080096b3205cc80ae1d95d0000c67ba48067231a89c002808359cf00081c8032,
  0x80095f00a794802608001254e8020800a08003710854dc8006080009d080016109d98100361987ec0018035b8c000879e6f400a208023f900c8308226080431f00944480080807d0900341c804e08121eb0004b8809c08012bf153220811208becc002008004c7020d6480d2081cc7b0002f8807c083192b0008a0839c08000a70510d8819208002b30d0494801e339078011cbb4ad00040080452b00fbd0800c229458006208174bb0028ac809a4b72000030030a2000b408003cb00ade8800c04aee00030080187701cd4080142c2dd8004e0469e4001808003b34d80f4801e1308b0003c08002230096e8801608001010b0a24802608a242d000020803c0843f800280800d6900196881b8080183b001be8807614346c0440111e3c0234080b87500014c804c0800ed141eb0c80f0c64674002c080b53f00478480be58d508009e0a2f1c001802f72c007c1e042c0020,
  0x3f11c003a0800223080029501569100020800a390f98548042080010d3660c8800c9dc870001608068990064a480240800955321a2c80320806079016cd8803c83f0e000160807807000dec80ce12809800280ff04805d2087103500003480ca0800773027ab0807a1e7c6400589855e4017017ddcc004c101f34006c66452400560803b2d0015b0801027e2b000240801105002418808a0800c61003954800208004695bef50801808002e3012a00800a080139d17f01c8086194da000100801087004bc08018080510d004f50802423221800740800bdd366aa0801679322400086de6c4002208000b30218a0816e584ea4042e08015110048088364080158305592080662c85e400080808a23000584803c090a1eb00001c8006103e800094080003d055c38801e080025103bdfc8074222664006608025cd00ce68804008003a900a068800e0abbb400543ca1b4001c,
  0x350a400100e53ec0024081eeef001344802408001c909f204801e24bdf00030025c5000480800239017ca0802cc121280010669f18006813b1d8000602501c004608003a9027240808603281c002e20faa8008a64ab8c002c08005fb019a0c8006c1d320006a08003fd008acc8062080ba07000658803a080006d080036d0893650062022730003608300a10002148084080e1c1005a3480780ee9f4008210b258006858ea480072609b9c001602d2e8000e0804f0701672c800608058030054a0801e080346d00e8dc803030d33c00ba0802afb003e5082e8420ec005f80800061025530802a049074003e080004fb704008022080102b0638f4801e08040b1001f8080187a32b00002080009708000d3049fb5002e0800551008f70801e01a61c000e38d6f8001e08156d700028c8088080a4cb000564804a0838177000058801c04ab80003e,
  0x1ad99000ae0a6913100000c803cd7b1c4004208000e98cddc880420803c850007bc813401dc4400c00817549000e24808adc8668027c0800a75002380818a080009528967480240ad1a3500000c8006046ed8003603c17400321c5ec8000a0801d99027444809608000530971b88032080068500842c801c0575f4007e08031d5006930800601a9c4001826556c00020bf450005e0800de50205a4814a082bfa90000608134063cf80060361e080070141108020008001df0a0a48801c08003c70c6a20805002f300007c080402b00a81880421bb46c001e0800c89837f48800e0943b4001806559400bed11480008c080224b112238823a17d404019076214400181cf92c00260803aa500089880ee3426e400c236695800120801931003a3480780616ac005802f73c04620800a39486570803e0886f75000034803c,
  0x80033d1c2000802a080096b03ee1480380807957013e1c80700814e5d0003fc8008672f94002a0eb8980084080109d037e508024101fd800166f320400960809d0032c080003d1d91b8803c0834127000680807e5c2e14000c340ae4002a080353b013ca8835e08003350c5a9c8006080100f01a310802a083705d00035481340800f7f001ff4816cdcf944009209413fd0000288034080ab9d000db08008080010d0800185181d210070bc7cc0002604444400186984d40022080134303df808072089ff4007a0801c33004fa88058080468d02890880120800bcf002a6c80981a9aec001c080228506192c802007aedc003410c3d4004e027d6800b60826a3500023c81a404eb44004222b91004680801609079060812c08010fd021e188004080ebd5000cc0809c0735d8002408001d370ca40800649884c002a080be750004e0800254d7cc001208098410033388034,
  0xd1eb0005408b17390000a880180800b2d908ce880a2080062f00b664804e22c0f802b4080ec51000130860c4534a80010080010d01a208804a0803e2f0004e4803a4e3bd0004e090437700005480189f8c94001280ca00000207955c00240800e9b0043348048100003b58b934806408000890563c48020080012508001df03d13d004e08008290020808016146e5c000806c73c002808003b90cf0e4800e0248f80028595bd8007808057af0051d8810203750c0062080017b0da93080a2916ec400460800dc918d500808a08000c5132cfc800c093984008004b2e401f60800101080010f06b2c902dc02397000f008011452a29d0812008000c7013710801202333400320808131001ec8801205a9f400360800611005e48806606608c0076d683c0000224b294000636af10002a11b84c0052080014b00bd788026159934000cd3d62c006a,
  0x80007f06636080b65753b4002839123c00080cb864002804fbcc0096080146f0015a882c008002dd02f3388268080527300ac3880240801a6b229b00800e080019108001d301de7d0022391da001b81d87f0014802efe000480ec070000661d3c4003e0805e4902a5f8801e08030010074cc809a08000c105f298806c127a400044034a0800e4080062f28e350807048675000080800377021a00802a080092500463c807208099950062f88010080065b3313c886080801ab10067a88030099398004c4b1020001a0239bc0054bef2dc001003a98c0078080a9a30015e4803c08120e90014ac805004d704003c0806c290175f480060800371004cb880040802ea30606908024085074f000078800c081997b002250803803cc40003608004ff01aaac8012080f2bf0068b080840805a0d007778801678ce3400620801a93002128801608005db0056dc800808003cb0189748016,
  0x2533ac01c60802fdd00082880d2080161908088c80120813f870006f0800c0d88580018418a2800180803fe90009488042277ac400240803ec3000a74809ed87630000a059334005a0349c800ec08005ab00731080e208212f90000e481d0080484700043480460800859087a8080603902400036409bcc00562379e800ea75136400242b3a44005a0804423000c6880d00fbb38001401a6f0001c8463180044045430002208003d71846d48032080076188d828803408008bd01f1408018084b26f000030804a080b1bf0001b480340805aa10010d4804e099d98046a080979300383c80e80abcf6300000c830204a0f00076953ebc003e081649b001d7880e40800af100cfe0801608006830045e48014062044006a8a9eb800a40809e870001f08006165a1c0004080ae8b0003e480681d34ac001608003b34b6720806e1da1dc00b2,
  0x803b710196608166080626500030c80b603afb8001615fdd4001e0800c310bbb00813208001250800191032e75007808024d70023dc81020800a2120968880f20de90403ea09a9917000010807e08a3429000034800a1d9d60000e0d250c00061d45f800060800cf701bb9c800a080004f0800209036439001e069c0c001806770400140808c8f00027481da030df001b6,
]

theorem S0 : RSFrame.seg 52999887000000 52999887997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510001441404010551404550000450410501155440051140510414415151550555555410555551551414415455550555545411455550514550014155151515415410554550515451455555551455551451551410551555451555551554454455555551455555455555541555451415455550451441455554541515555455455551455415451555541555550454555551555451455551450515555455555455555555055555511511455554555551055455554555515551555555551511555455454455551555451555555451555555455555551555555455551555514555555451455515555415555551555555455551551555455154555551555554555551555555555551455555551451455555455415455454555555555555555555555554555455555555555555555555555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999886991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52999887000000 52999888000000 52999887997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510001441404010551404550000450410501155440051140510414415151550555555410555551551414415455550555545411455550514550014155151515415410554550515451455555551455551451551410551555451555551554454455555551455555455555541555451415455550451441455554541515555455455551455415451555541555550454555551555451455551450515555455555455555555055555511511455554555551055455554555515551555555551511555455454455551555451555555451555555455555551555555455551555514555555451455515555415555551555555455551551555455154555551555554555551555555555551455555551451455555455415455454555555555555555555555554555455555555555555555555555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999887 * 1000000 ≤ n → n < 52999888 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999887000000 52999886991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999887 <= b) (hhi : b < 52999888) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999887 52999888 RSData.cov b hb hlo hhi
