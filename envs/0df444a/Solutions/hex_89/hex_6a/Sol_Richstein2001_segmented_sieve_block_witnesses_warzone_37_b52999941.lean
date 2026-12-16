-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999941
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:28.087938+00:00
-- url     : https://prove2.me/submissions/f577769a-47eb-4b4f-8e17-b11290dd9cc9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999941. Every even n in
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
  0x80011508001a31aa559001208040df004074802c080baa30011b480280307d400a42409c4002e1ae72801020707dc00ce08094e1002c9881a808d198001a08030fd06a7bc800c213eb4001e0800013080017f1c697100ae3366bc0118083d975000144802409045c001408004c7004754802831a04c007208000bf02a06080120800089080071302df8500140d3f0c002a0881d7900008080f66efa64023e0801ec700e56880320376ac002248e490005c246238021c08000a70327808090081de130011e0801e08006fb6b74f480220c41a0003c08001671f348880600800c6d001ff8801249827c000c0802a1300d25480600801f750008ac801405198c001c1a6c94006e1ef2f00082099504000e0ed070000a03ff9c002a0801f0d0297d88008140f38000a080346d001b0c800ca3c9bc00360800b8996d8c0800c083b93500034881e0415c081578,
  0x1a7cc000c08006ad9a5dbc802a058830001408006fb073388800a08669a7000024800c080c5fb00449480f00976e85000024807e21c5a000a408302110006e8805808006831428a881e009d6c800b473b240049408016d303fc08809c0804b6d0172a0807c020b0800560801c190e3e548052d3351800380800407014c48802808001391a31d8801a02d374004208003f116d5a080c00800cb900722080343bbb78000e1e86a4002e0801d9f081cc0803c080048100ab78801a41d6ec007208004d50040d0806a08001e7010eb48036096c9000ba080c03700030c816a1c718800d208020fb06e48c801e06359800460801fff046824800c0800ec3001944800e084a1800520800043047cac803c080100303618c80fe08002b3075cd0805e08001b70585e4806e388dc8016c0806fcd01350082ba059c540004088454b000054809608015b5001e1880720800f2505889c80fe02342800a0,
  0x801d230d7f0480600800119b1c7a4800808031ed00b56c80160263b800360804e5301e81c806e080007190f76080601bfee00004080089b002ce88036036bc4000c02cfc4000e080025100c868800401ad900002080050b065edc8046080002f0800151055aa1004806f87000140a9eddd000008803c02d070008e0a0ad1300000c8006080d8a100016880cc57edf0004e08093dd00cb048056138c5800fa080101f0531fc800608002ab04663880247472a000660a2d6db00000c8254080266f006074818c1b9bec02d68c016801809529e8000a07f5540056080a83b004c18803a080cad900924c800e0803c29000a188048080010701a1388012080438d0286c48082086b20006c095718005c0803e5702d970801c0800fad0035e880de1df01c001208064c901dad880120280ec0006ace6d8001a3ccdb4005808024b501758c803853cefc0042080016f080023b052b71003a,
  0x800065027fd880188008f800ea08033c100d224803208010a3001880801008043f9015960801a0800083023b7c80520801a2f0026888002080100301b44c80600801e0703f944801608c29e9000018802408104bf002610803e698cb4005821c45c00240803e2f0421a4801a12e008003408040f9002340800608022f705da74801e0842f3d0001988042080037308004fd00462d00ec6c4f1c00640801eef000c6c83421eb61000c6080ddfb0075fc834a080ae4d0010308018080018501e4008042086c8400300362bc008a0802a73000c58801e2096440016080390100306080440800b99004f8880d008aa585000018805416d070006211dab400b804bd440062d59428003a17ef440012c804c000380801763027f5080241075480046082625d000c6c8026165070023a081f14500011c801e080143b0e590080464373ac015808009c78e0d6c83360528b8025c08026810e93a0807e,
  0x91f29c00260831e4f0005f080040800d0f255a3880140810339000520802ed7094c0698249e1400241762640010080006b080048102880d001240114800026fb29c001808000b3080018d085ef500280f54b40026707e58001c2fd3c000140e35a8000c080010d0ce480800a0845b1d00006c80805289740048acd78c001e0805a7702ba6082e6574f5c00440dc004000a05abe8001e0234e4003c20796c001a080032900a5d080100fc570005408048070041e88018ba68e80044080206500c350807021693001340322a8001c0967f11000030805c080591b001978808a08000c508003f103bbfd004608002a111a9a880cc0801d09013fe0809e2c70a4023e080a5a30048d88038080040f02c5d8804808125d700105880580a3ea800bc0800b7b02b7808276080061101434481e060c6ac00340801e1308b86c808608070c7000da081080967700034,
  0x803037028914802a080d973000cf0804408003a901b9c8804e08008150065cc826408029210074d4806a10cfb002c008006bb00ac70801c0800065080010703874900960800425a966a4800e08006ad1582d080e4195a580094132ae00020080538101eb60805808545230000f0806cc76308000208011e7003584804008012fd01d2bc802c080280d000bb48034080613900c95481741817f400501d43dc00e20804d80042162b04006003d4dc003212f520003010000fb14db00806a01eb4c0006081b4d500186085640805047005a7880144c08b00048080c3650022a0803a8d5b4400a805e314002c0813f3f001c3c800ca47794001808005cf945f2c80660a1770001808c4f3f000040800a58f92c007808ae3b5000054802c08462cd00022480960801d7b00083880c40809e81006c30806820e12000a02e25a0003c08033a1027a988074080017f0198408064080d4ab008268804e,
  0x800a75004c1480120800011080001d1d9bb10036080ef4d000f54803601e0a8000232c29c002a538d2000280931d37000030807e0f027c00560a32f9d000008802406a220000a08019ed01da9c80260800a57004940805a033c7c019c23fba4019e08016eb18b478814a0bf4cc008008010bb092f3c805a080077900241080303c61d0008a1367cc001808006fd053c0c804e1edb10000c28eab8006a099af27000024803e0800f07014bb88144032260005e080283f000bdc81580801499210cd4800a08000c1ae4e60800c080a81d000288802454dbc0005001bb20000ccb4478001cd413900026080faed000c7480d60801ad7000888807e0801c8b0036cc834808030d1002afc8042080427302b0c88014083660000408008c3014658802003ebe8005a0907743000014805808211c003208033fd0004d08042080f227000814806c08000bf0800133016e65000a0828b7d000120801e,
  0x80044508599880240800c410a1880803c080038f08003970059e9001a7de77400040365f4002008024b5006acc807608013ff0442e0801e08003fd0503f4807e024378006e5edc8c03c00802581001d0c8060093e0a1000014808a08022e50494d88154087a6330000308014080211300c65880160802573007404806e0800119080019104dc610030020e0000be0805f47001ac480020800f95150b8082ee2f597c007cb32044000801d50c002a081140b000458801c0805da90223b0802408012b300cd68803602511c00240806b050004bc8006043668002486a9c0002a08059b30003cc800608005b30712e0803c08000c7091ae8802c3c4610008a0685c401302f2ee40276b03310000e68882c000c0815da9001cac805a36d468000c019e500010080097700f99080cc0b9da800421426ec01760800119447c3884ea031524002cc34654003c091b440058,
  0x80017b080050b00b6810198821c30000a080422f00f44480140843d8f000124800c0a625c002a0804801001148801c08004090ff870801e0800f4d0318e4800c08003134bdcbc8074080563900a8dc8078d7d8e40004080842500054c800c0c91ec003811c114001e028e88000a080467b01109480300800fd9066a5c803613ac58000c107280000693420c0018080f925004f4480babcfd90005a197e2c003e01da20016808db9001d40800623002dc880b2080160922c8cc81d008009256b22948006058288043882680800220805e0d0003cc80020809103001ba080d0044dc00032081165100368c803a1371a800023bcefc003408419b9000114801e3d8b40004208000d305a7bc800e52a920005e080a5f7005b44801402a6c400044ca7b4006020f3c4002a080037746e7e080187caf700092036ac400b808013193c1314808a,
  0x89596f0000a8801e021fe4003c3ca584004a01aad0007008002cf3e40308008080015b32d44080ee0800347375dd48014080fd55002d8c80461e0ff000303aff5001c4cfe3d8002aa0b56c00246ff5d40022080095904af58807e09a577700000c80920800e090ccdb8809c084f3ab000230800a080149902376c8002080ca370007e880160828cc00780807d5901149c845c0800977031e0c831808003e563857480264e3ba8003008000ef016bb880400809b8d007ab880740a4de0000c08004070da54880180808441000518801e19de54009c0811d11000244803a0800107080015d2e7eb1002a03ebd4005c27ced400280833d9f00041480260802231004bc8804e08010b1005bfc805e062cd00030080023b0125708086083851b0000bc802e0de828006e05e984004608005db014a00803c08002bd005c5880d40581e001f20ce84c02ee08002e301ac20816608012730054fc816a,
  0x3edc8000a0806e750023dc804e0800bb70053b8805c03f6b0000a0800d690d21a4824c79e84c00180f519c0006080160f01996880325f0bdc003c4391540034110184003e05db78000a04557c003e0b829800220801d99000ef4800e86f488001e27e44c00120800b3f0b475880640801345118410838c0be358035e0800e2f003bc480a40cb30c0060979294014a045c40007008008c3002e208060dce2a00018080120d001fb0802a02445c0014080ae9b0002ec803a08013df0dd280801a0314e4004009447ab00000c803c08156f10034ec809e08005990600b8800c02c20000160805db9004914805a0297600044b57f18002e080028d00a314800e2da76000300808da70051408016081262b001b3c8114080393d0142a4808608028ed0015a08510026bc00024a520d80028080a649001668800808003131447588010,
  0xd0a340012020310000e0807e010005bc800675e37800102dd3f8004208018e500155481a40801c270029048110080016104e9dc80ba0804453016178803c029cf0005401f7c800700806571003678805684df3c0016059190006c0800acf38bf08801408053fb009dd083e202bcec023008043370007cc81dadd0d98002227ed0c0020051134001201b4f000580396c0000c0804fa90022688006080222108af9c801e0801aab05df60803646e75c01c8082f011000084801e080012502b5a880688e4ff80006081413d003d1c80529f652800961cf584002a0800b47527958802008a569b0000b8803c080b9ad0004d0805e0807a1500435c800e0815f23002e8880060803eef000cdc801608c0a000660800191071634845e0806a93000848829e080124100657c800e080254b0092008090080def10077e080040800185082368801a0803b8904828c800c130c7c005a,
  0x8fbe4f000020804008002090109208002094454008204d388001a11542c031001e6b4020608001f324fd4880d0a5d7280008440578009a085da1f0000cc80140800067042a9c803a080036d004998803220f60c016611b5a802a80800eed020b78807c316080004e0806b9f000294804402017c00220a3f380002080683f0199f4809c021df40034035bbc002a0febe0017a16a15400c0080051702becc800e0800107011750803c0802c930006f8807eb3401c005828e384001a06f35800540800fe92d9bb0801c5aac08000e6d7654004009a014001a0800c1100e608829a0803e290039bc801c2ca69c00380c7d84016c06678c001e8c4e880006080dcbd0001d4801420e4a400b40800b9302f69c8078251e24040e30d85000160810e8f004b248006080006d08004270cc58900a4027770002e,
  0x800c07003dec804408002cf08004550064e500887b99fc00b00a7c54000a093840002408002ef080044301b2890002115f0c005808009ef0031ec806c172074000e080049d72b63080105fb9b000480358e0000808094690023908022084cc7b0001d480961bbfa0018808000b3017590807609d215900000c807801ee34045e08002810be8e88004121d10001402a6680006080f9410001cc801e0800779011800801e71375c02f805c094001808012b9002d6c802403e45400260e05900040080ba65000150819a0848a1f00013c8084040a14012a061200001408616af000068802408005770177d0800a08005a7015ce480240801e07000da48018080001f08003ad0bf125000e9f282800480802f4b01d518805e48bde400480814c630001a481880808f65000214826484a994001c0470c4003c0800067181efc804415e35c00221a0aa80006968c640026,
  0x1ef768004408002f5a04680802a0800581008b0480881fc674001208001193c4908802c080310301016080a808024d70b423081fc02e87805d8811bc800360febfc001e08003d1043a0080520800dc70017ac801e08008db7a30a080500803c5b001180803a42f2dc00f0115644005a08006d90b656880923fb2b40012081767d000290803c1001c8002a08995e100003480468115a8001208000c70160148014080c07f001684801608023f3046620801e0789540038081673f000154800c04f85c001c092bbc0018056184002c080e08f00029c802a080177702451880300803ab704506880c40800a7b00cea080380803ae50241308076070be40042080bae30006c0803801e2300384ae0f380246cf50ec0246080038f018c50801c08257a70006d8800c025560003088b780004808568f9000030800e0800409008a048028080044f0101ac800e08005e7003398808e,
  0x2a8b74002a20f2200060099de00030138c00032a2041a401f4080186710d4c4806a080064109ad708044080917b001c1880be0837b7f00033c8006080015b05e860800c0800abd5601a880180a45080086040fcc00600801acf1e65d4805e080e6d500015080680808cc5000f40804e105d9c00ac0b1a2c00c002a39c014408005bf002d0c8032080563f0006a0800608380ab00041c804e03cbf800300807ba9014348811a048e74058e0776a8005a1ffffc0006099fe80040216348001a108de40028073f8c00180801669000aa4804e080063d01a028806c080329f097c20806c080fadf00040880320faff400169e8248002a08000a7015c9c803c08001390800373012fb50050080775d0002a480120f77d8000403756000324383c400b40817f9f000c74801c0874f2f0000cc808c06623c00fa081014b001a70806c080044f0299288018,
  0x8207df0000ac800a080010dc18768802403f2a0002c044d0800423af00c003a12f6f0000c0aec180066080015b62dc54800c08040210006e48042080595d00d4d080aa9ab6a4004095181c014a080047f08007ed0040f9000634af1c000808009a3074c3c807208008276e19e880340807063005c40805626c99c047e0805a85006d38800c08000711d92808030645960000e0803bd70051bc80180a9774004207c4500006080d661006a54807614ab8800380c5d980076080c9050009548044179fe402ca057560001e489c7c002e080a0b7000168801208085e1005904802403acec001e080080502dba0802408000355759b8804a080b16500061c8036080486b00134880460826ad30000e48056080083f1097208010080c0ef009600805008002d7ad87208054250f8800108487a80018080201b057a68807e1214340036080048b044d008032aad6a40094,
  0x6f7ee0008e08000e304716c805c080004f08001b70c077d0066080227f003c40800408009070078d8802408003f103c210802c08005c930f7a886722fb40c0004059d2400086236bc001c08002870098f48054080bcf3003fe480440a218af000014803c0800fb50054c4805a0801b23018628807c0890feb000030804e5d774c000601b8b800060cd0bc004e08011fb000e40800c1b27d8003609248400201b75ec001608006832849d0800608010a513c1c4817605e98800582238780054080004708001c939c30100140800a9f001bb880105b47a8005c039e00002e0803139004a04800e0802f27004658803a08000c5022a4c804817fae4008006fbe4001c0800cf106ba0c804208e0e51000048801eaa3604001a080022d089f0880ac08007cd0045008024080386f000918809c14fb8001580800e710056b0810608025f708208c82e44cde3400ac08006f7003ec480380809275006e84827c,
  0x804be5000998800a08015c101a40c807a080097101ad40806ab07da4004a0800c070084c8801008000d3020d7880088e28380042080609d0145f48042064820000c08014e716ae48811808001cf036d68816a084fa05000124840215478000280800329006270809002dcf0009c0809ebf000bb880140800b2d001630805808030b9000c0080860b8f6db000004805a8581c0001c591f7801220814ecf00358480702324c400ec081787900262480ba5ecc5800281ef0a8002c5515d0000a081cc3300062480240800e71003e6480304ab7340032081825100013083de0800ceb586d74800a0fc600003c080009508001854248a90048104b38001e0802737011484807e080143300ce4081d00282a001480807f310181b0803e1a4ecc001c03237c004e08082310065408008335b10000a0f087c000c080101f00120c804a032450006a080021d05a5dc80367f7c700068,
  0x8023b105b2208118080008308000890a5c3100020801f8501e27480760800137017ac080680800151013bd0816608000c1b3f73c802a0825987000390828e0804d8d002ff480020800095080030101d8d1002a4c846c0016080022d30171080080246a0002a0800cc705c73480363ced20003408020fb055ed8803c07878000fe0800b5d00415c824a01bb70000808005d1073ea0804c11b698001401fbe0003c2ae34800c6080049d0067e4801c080134f0042cc80361df05800540800071080020b03c75100b60805a4d018934802208021d7027ea0805a0ab5ad500000c80320803b5f00729880cc16bdd000e23b91fc027004dc1c000e0cb9b00042090e6370000348052080427d02d1688050084b1e700011880f0080df330001b8818a01df7c00060800599003408801408008690332c0800c0ecac800a60801951000c3c802a08075b500250880d408054b300e0e080880800ffd00315080180d63e002300d4ec0003c,
  0x7643e0031e064e7c001c08007137ecf0c8020717ca4008e080307101e5d0802408000e9042a68802a08000df2720ac8050080293f0010ac804601f2a800240e3f40001e08021dd000cfc801408012cd01fdd480220848aa9000138803e080274d03424481660808e510001b0801a01e9a4028e5a5b000240081827b000380801e031154002e0800757001ea880445689a0006a1b5e8c007208002570070388012100003538313c806c03fccc00020800b930028288040572dd800060e289c02340830505000084803c08526c016e3683a000120800a212307848038080026901002480d6080121d069660809861cab0001e08006bb0243c480901d542400ee09373e900001881ec0801b4f092460825e0801a050efed4800e040838000a03f48c001a5be140003a080402500054c800208003a9056798803c026cf0000c082aa19000878804208044fb001ffc802a,
  0x80427300b904802a1f0ab8005008000c702ab98803a10770c009608174d300082880f202e2ac02342662340078caba54004ca89f6c003608df9330000188006aa2fbc003c08069470025bc802008031190162bc806c031a9c00280801079003da480140809cd7003494801c0cd05c00966bfbe0002a7ebb5c00200800a1f118c6480d008001a31668cc80ea08004fd019e48807e0802fdb0212dc800244a7e8002e080017b11241c808c14b21400d802cc2402d021a8dc0040080052736f8c480540660b400b0082a07300007c800608000d3080018d022701002e080013732fb2c8392080023b04e6808018080016f035c90802e086aa4b00018c8086022598001608220030003fc80c80800c5f76078c800a080012501330880d2080221b06e58c803654e6280024080016712ad40803008006231a1ae0800608096e5000774800e080124141a3f8802208003d715087c806e0802903080c6880fc,
  0x80065b01d5f48046250d880060a7c56800960aeb4c02de741b60011803537003c2081fac00427bee1800640800305009060801808033cb000570803c01ea3800c80801aad006b48800a0830e9f000054802609c31e3000008802e5eebf4000e9b4eb0004801a3000082080026b0091ec8074a5ff640012080b963000770802a20dfdc001e0800095128c20800a08082150039e4801e080001708001c9114db1005a0800d2d02862c802a17aa38002408000e526c7c080380800fd900f8f0805e08010b105dccc80420801bc50b4e708060080983b000a5080360800061033a5c81ca080037765b4b082461ef25402ac08051490005e4800a08004091400b88020034c88004808253790003c882b2082bdc0058080016f1b3474800e028c18000408006df1fad9080061a59d4000e131b880016080065b004d9480480ef184002a080e0950001388024158f100012,
  0x80034700a7ac802a0806c55011d78801208019ab021fcc81ce081656b0007f8808c4821a0000a9ea26400180c009c00060802c81059b50802c080009d03ef1880180f5b280052080011900fdd480b4387354003c08012bf00120c8036090a08001419f250005e080438d000984802c080041b04010c806008007d303e2fc81000835e2500009c801a080144d0ba7e8802a0809d2700129481540b51c4001a080b0bf005188802a6d94e40022080205f054960808c0806a6701bb38805a0e78fc030a080003b080003d08aa8102360800bfb01f60483a651c43800080c3b1800780801459006388803a0800dc9002e5c8024080e761005f0480120801aff001308806203b4d4003a08006c505ff708024023d1800140801f97000f40802e08624770000b4801208029110006c08038080d63100095080240844f7d0002a8805e08004551178ac8060080064d0047f4802c0444c400102b07dc0008081087300145c8018,
  0x8013eb011490805416a4480012080017f019494802a03a7d00006080c51b00012c807a080043f003730800a1c6a1c00e4080007103d464c00e0804a03001288806a068d6c003c19d55c00900800e5900c99c8072038178018c08007cd005610800608003b9027eac803270fd0000180289700022080380b00117c806842be34006006206c00a2403cd800e8495588013208000ad01dba483060801d3f0a1ad88008080cd15000118806608004553cb21c808e080696b001980803c0800b1100427881a4080013923b1408008080061f738c108088080084100b520801a080492b00b54c806402d57c001e89a888004a80635c007809641f100001c8006080288100f838803c08757cf0000208004db7cc8001e1f9344007a7dceb800a80802d0700671880462566bc00328c27c800cc08002cf3f51d0802e08050a1000a5c81f4080204d176abc832408935c013c,
  0x73a7801de15954c003c08136f1002214801a0363e0004203c3ac002808006d300d32c80860823f59000ac080461ae29c006c0b024400200800f47011204804c09720c004e06d15800d4080624b000640805e216bf4025808042b5024c54800e08089270083088018080e449000148801c0800137032eb0801404797800460801639001644807a5afb38019808006b905331882160dfc040112080df730020b8810408004e100422080063d231c002e08010c10093a8806c080009d080010d03ea61002408003b309f738801a02669c000a3448b000120baabc000e0800fbb014db0809c080387d002a88819e0800eb94dc1c48240183ac4002a08007570dfe08803a08328b500006c8002080098941ce90801658350c001e984b280030080058101114880660817d2f000624825a0807c49006f08830610000533dbc9480b4080353301883c8022080042d04d430800808005950b57c08028,
  0x6b238400b20efca000060808cc50067ec8032036f5000060802fe70005848018a6654c002808003fb48f45c80481bd53c0050080232f016b5c802a080068500cce0802a0877c3500004c8042080004f1ad9e882100803ebf0009c880601499d8022608035b7025794802c02277400ba0800bb916e010802208053e900b72480e0080061727515c80880800fbb005b14800c0800b15245cac806c08350f500006c8092080041b0540f882b0080a4b90007388044021700003055d0e00016182f040036080090704d5c8800802cc3802ec080096b3818a0801e2f2d1c00320802f5100848080409b4900001a0800ad925619c809a0cc738001a0800c611d810c80940e03ac014a080044300c88880ec0390b0003a0800283043074801e082dff70007e0803e080f835005a4c80600800b8d0016e4805a03cb90003a0800c2f3ba77481e20392d800180834e0100018880188a82a80048,
  0xce32ec03a8080061f0046d4801e08006d9012078802608008c300976c801608064390114608050c06440003ca9398800a8b16c080012080019901a7d48022083910000ebcd19c00ac5a2c4c00020e6f18002e0a8414005c0800233121dbc804e02bec80036081d4ad000094801207532800302a47d800100627a8003c0800a2100396080242ce278003c080025f0187e0802c08004a30dedb88054080025902aa6080de1097bc015409377403a20857df9000258803222f1b403701710240054082929900036c8026100002f2e03408006024764000a0803e05004f208050d36b80002251297c00140814155000c748012d65dd0002a843784005a0800a99004fb88006628de4000c08015c500805c807818469c000c08d2e4001608015d700aa7080140803199020498805e080a9fd005574802c411f440048,
  0x12a4bc000c0802ae3026384801c0ae02400440800d3d0023ec804c08019c70bbc14800e080194513d048800c08013af02ada08064934e7800260804ea100055c801e0822bf70006d080900800757003d70800c0441c8000a7f93440012080007f030ae08032080747b00fb5c8028080c55100027c80324ce6e800160aea2c0014c852a4014a08016f7002c20821a0800e7d004b548116cc4340033c4c34080240080089f011588802e7c79640002082fff5000058803008006bb0665a880640adac0008c04b2a8001c0858fb700003080780800043080032b060781000e0817bcf000914803a0803ffd000870806c0800335755b68800608303dd0001bc80180800611003abc800c81c66c0030080019909a14c80480800e1d0b0004828808003b30cbd84800208000c503a3408012463564000a6e722800020814c810019b480220803d1b00204080bc1175a8009cc340d0007c0811989002e38829a,
  0x12918c0048081139500486c802078695c007808183cd0000c48012151328004808044170015f880340d689001980816d27000120804e4e3edc003208034bb0022608030080023b01c64080ac080315d0005288026985b1c00240802e1f00bd7c8592080139f000c30806c08042cb01b9a8801408003ad801230801808000ad08001750c088100586d155000140802c090201e8802a0a1e4c0010cbe3d4002069b0cc0030080251300061c809c15a264004008016a90e547c803c05dcfc00060801ae300aff880080ad53b7000008806a0801d69000bac800c101f940054080052f080060700333d0018370074000c58e95400f81007e4004608014d50174f0805a0801247002ff48338082dfe50006348526080009d0a1b80800c080026501acb880f808005c9006ab88036080107b419c8c800a080069d0187c880c20fb51c001008053ff0030e480f80420340012479b40000a080b4b50009248014,
  0x87a51b000134806c0847c6f00004480aca0c3bc0018217494000634003800440800665bb60d0800c080098f003e6881da08018550cbf74865a600910002808031ed03c540801e0801ecb113a9c803201a92000a67a2ac400960803d91006c488002080577700694c801008c566f0000248054080401b01b1bc800808008ef01ba94803a0833f2900049880540821385000bd0808408076f1002358801a0b35240048080346900c01480120a0dc000040802bf30ad5f880360800c91004d7c8048080cb63002c4c800c0804c93000354805608010c9129218800c0802f4d001360806602744c000a080c911002700802408000c59083b8805abfa03c00ec2be3040090022bbc062e080105101df1081b8085ca19000140801602ef14003e681ce80046b3913c001a080094909aee880160800f0b0017c481c2080065508ca488012080004708003290df5fd000281c800002e023124002012cadc001c,
  0x4e454006a080075100b74880e601fc84001e0294a0000a08113ad0017ac805c0bf2640010080020b080022d03d23d003e080490d0096c880640800b1b060630801e01bbac00500800685076bec80162c6dd80020bdf6580022950f34000c08004a3b2488c80140a44340012080026504b98080340800481093378802a027174002602834800520de87c00d20800e1d77bad0801208002ef1f8aec80361466a005820811da7002a9c8024043314004a080023301fc408010080f38f0005a081740807b17001de880e40d24b0004a08003472e047480060842ab1000370803c0800f0b002be88016082626d00071480380801f0f00160c8072137098004e100001d92e3ac803608161f900097080f69d73e4006613ea18004e080a5850007e480160ba6f000746029680034080013d08001c9053e81003207d62c002a50d48800420804cf3000374800a0800d790148b08056,
  0x269d8006a0dd49c00720805c7500093080140800f430e9498801608000c7057abc801201e9180042080f20f00098480800800e170c2354804608019a3005e088120063a3801e29e16ac0010027f3c05040f3294002054c3940078039f7c0072081173b002a3880100922f8001808cec1700001880740808c6f0096d08054080023301383880180804b31008af880060818f350003dc805e0833c8300015080560800c41021be480241253bc00646162fc00780800a57517bb48006080238f0012488014814750005e023364013e08bf08003c080014b96090080020802275002adc80ee080402105b02080440cb1880030ce2af800240800eb10049f08006081c62d0004c4801cca701c000e0a71a3300001080a205aa6c01300804561008c4c82480802add01408480a0080b0ed0002ac800208000e30800161022af9004c0801bd70025808068081a74700011082160800241110f748204,
  0x80065b046ed080280800cb50ecee0802a08011ef45bfdc815608001b704c020810e021e640066078738003208016e5001dfc802408024c500196480122076080024080a8c7000220806008005030ac120800c08004bd209e5880a6082584001ad52ab8001e1405cc0058093dd402000808d41002b2483b40800829003dc48084030c5c007205c0d80028092418002a08013c302b05c801e08c11800540ab9c000367348140048080023b011f1c802a08d2d0006c080808d0002588122080e969004024803c08003a10a42f4812c331a6c0012254ba00028080110b0b73308014080060d0722d88004080040700ca2080420800c6d0117fc802a330888002c080612d009a90804003beb0000c0818d0900016880180800949002fe88042310a4c0012b58e400084080b07b000258800808008f501c11880ac080075500e7908032070b5c0090080022302c6ec8072,
  0x8019db0a986c800808009e3259eac80a2730898005a080092501246c8052084aa770003308048080179b01a340804a2169440016026700000808008db7032b08010080010d014fd0806e08023090008b48064080279d001fbc80324ea208007e080010f017d2c800a08000591d86988014069cd0003609049400d60e8398003e08bcfe70000648142080129701bd68819202ed7c00680842fb50000d480f015c8440066080007102a0088130080286702a1f8817c122d800040080001f08001fd349801003208018d10094e48078130b04014e0800b3f002c70802a080d3a500036c801e080006b080015d031c81003018a4a00002080037322406c80901bcf94005a081400900080880100804897005aa8808c7e82f0003a16824c005cd800d4000a0947d0027ed0bf2c008a04bdc000be0800c77006b94811a321030001408003b30277e8804274bc3400280804451001d7c8032,
  0x2d7728003e0800a67003434807283b298005a087b15d00011c80f03d5e6c03b8080169f013f74815e2cffd8017404c370000a7efbc40038078d24000a08005cf00aea880208c6798007095a04800600801f5108b158807e0a791c00a80309fc00568dc8600034b9548800780845f7d000168803035c2c8003e08016c30015f480180803bb70597d4806c08024fb0a57b4804808001cf00d4a480040a7fdc0018080004f08000ef04902d006e0800dfd0d9cc0802408002e329c69880400800529004c988020080013900c458802e083ee970003848030b4a1c400aa04ce0801609d14a803b4080016105e68080cc0812e1b000fa882ee080927d00116480020d6c2800d20800fb303ec84800a08001e705409080143fc5d8001013d50800140804fdb0235a0805a08089cf010e14801603d50000082485100012080224f035b7c80480803e11001cac80a0,
  0x2ef088000608085d5000244804e8ba300002e0646bc0012084e19900018080320950c1f00001c80c608003ad1f3790800a0810f1900065480cc3f07440074084ae010002e48030080352d0009a4802827cbf4011a02c718040a082481100112c82d40801b31075b648168765aa4000e0a1470006a76f2fc000e08004c77106808042124e94001008b9af100006c802c0802333016244800626e9e8001c080057700cb4080620cc4840036d72bb00094035f280002080007106538480820edf60001a0800b5d00d03480780802dc700187480160801f49000b70800608012290096548018086f265000084811008003fb03275c83f003fecc006a02a4800024080151f05d798801208002e7092f94806c080004f195564805415993c009c0801837081f9c800c2252dc00020806109003040805470850800040bb290001a0800599079024800c1ee4340016,
  0x29ae4002605f7e003902d6ac004b0080008b01a4e0803613bb74001008005ab02948480c20905d490000108028080016708001c10136810020080028d0094c080700826a130007e0803808000a71d6570807008016b50e1ff0801204f0bc00420229380026161f3c001235e148000409ca50004e08001610acb54804e080159b0090d8802008040df000c388070080011b19c6f880120800de50045e480380804be50058b4800a081d8e700027080240d9278000e092cb40016080020b389be0803e08011ab03a7a480160800185069a6880780801f9d0076688008081460300065882dc08000c5a9db00836455c48801dc0800bf50b6480805208030a902fa6c800208018d900201881200816ceb0001b880160800335012c9c80080800097045254801e701b60003c192e18000a0801c13040e0c8018080002f46761c807208000c119cc808020027c4000340800af30015a880300871027000078803c08028d5005a00802c,
  0x39f4804980ecc8803a807cc68005a14b5540032170a20001c04e9180002080187700d174801c08007eb2c4c54800e081196b003e90802e02a69c005a08013d901920080200cae400012108634001e1dc26000de0bd7f4006c266294001808001c10157dc801208487d9000118800a08003350102fc800206ede0004e0800827003944807c0c9a8c00ea0805bb100e7a880740800f2904f5508036081db57000454802eb4880800a48dd000017e7b168c008a01f110055a08027af0008ec80100ca9bc001e01ab200050080029301894080600804a89001180803636fb2c0024022934001c131a240018026274004ea7dca8000208263030004e480100800bdd2432948084081667b00012c803e7bf8600046081f5370001d480e6074968000c051170000a146b2c006808038b70126048010,
  0x801a2100135480640800709002214803c0810805005874800e08006df002870800c12f1e800dc032700000608001eb080020b00c595007a080124706e80081e0083140024ccd16a8008a1475a400180818c9b00011c800a0802d4302dd50804e0e040c0054080060d77d75c809c0846fc900003c80200807f610045a4800c0d821400100808c170002948026067730004011cfd0001e020c64003e5a339800280201a80074080136d02b16081060802b7b001cec82a00893da300002481621930b003d8080028d086220808008010c100596080300801079072e808024ad54d8004c08003131573e0800e084c5df00014c803609a238002414de90006c080024b023798800c0b8b20003680a044000ca636b4000408000b50dd6048042080a46300555080260800f5b0032d4802e5e81f800c206317c0022080006d0aa520800228793c00541854f400be,
  0x80018d0554b0804663e03400723d50c0007e080caed004c2c80a20800cbb0015008390080201102e620800801bf500016b3f2140026080427d04205880340803347000ab081d608005db01e13480245f9204005808d6c21000024802c080d159000194801615fcd800a803655801aa08005515b893c80020801f5112c3208078080b7c100023080b20be1ac009c02c964002c08044a1002434805402ca1c000a08009ef384a8080080822fb700019080480802fcf00176080460802597000774803e30f838000408006bb01f470801a01b67c009c075274003475099c02966ea2500300080e1ad0075b080760800a8b07e75c803e619ef800100800a31060588800608000e908003710512dd001467027c002e01df88000803ca5800160822e40036850830000e0800e2f00268c802a8a07a0007c4b1788007208030c70016ec807e08001c1080041b009d3903ce,
  0x804483000708803208000a722188480340a425c00c0299e5c047a080098502bdb88366080009708000ef08c1550078cbe314003e8bfee000120800a970089bc8072080020b1bab28805a08009051940bc80120807d4d000e008058026430002a08485b9000264801a080071f00f5988004080067900324080080812487000af0801c8ab7a80068080156b186098802a483904004208008ef141ef0801e1bf6ac001608da797000018806e0c4bffd0000048006d25a8000780801bf701a6f08006080a87d003734800a08178bb0006f0804e06182402a801f6cc01c2a43b00006402818801160c48c400169c5520004e0800b4704c284800e0803cdd0009c8802206420c0056067d080012080cc6100162480a208011590026b080d606a1640038080057700481482d0096cdc001223eb100012b3f54c0070080464503e1e48066083d057000060803001f5c00008,
  0x80040909f09c801e0827b9500007880a2710364005a6a4d00003808079ab0047b08010034290002652ccfc00304341940016080473500dfc8801a080dc85000574807009e8a4003e08016d91d60a8800608010af15493c802e08371210002a08036080049d02193c800608004c1010b7880240800d13498ae080300800b1b0baa80809608079d90186cc821802c42c00402c376c06c608093c70021a8802008005fb1446b8801c08049370152a0803008032590030c0800c080076d187668801408019ed0e5000803a33dc2c00320842d8004001bee8001e080127900a524803808000df3e74ac801208097d9008428804c7e6540001a313814000408001c1080028307a49d0036102c18002a0800b5700459c803e01fb68001c0badb00008080016f08001df016481000608038e1001064805a52b14000820800493080052f00a85500e6092fac30000108028080074f8b5d20800e08b5a93000034800a2f21d0000c,
  0x80a2b3006cb4811408390c5000204805a8cde100006080858700585c803e080457d00e8b880160804c79001f748006080055d003ed0802602b5dc0018332fb4000c08001610228ac816e05a32004f008000a302d1808014080371b011f9880041022d00066081de8500012c80680801c73000f04831008013bb003b1c8032037130002e080003b080004307f26d002405dbc4001461c7cc009a18c330000808004d5d8e02080460800e2700ec648080080011907ac7480220800d1f0d0dd0801208013d903bd3c804208056390110e88014080033b065f8080ea08003130dfdb4804c23d12c003c0800f7f0f0b1c802a080042d04d7d880081172c8004612caec00aa080015b080018d14dab90174045dd001f60bb7f4000208016e1011480800aa5512400061f6620001216652400b608015910025d083f6080074b02d994827c7edaec000a080015d080017f02c17900260c7541500000480889195b40024,
  0x2b0a400502045bc014831b51c003249767801b40800a7b0d1430810a31de94010016bda4008a087ce470001388054080108504020081e6547df400cc039564004419549c000a080002508005090b7c01006e080044f0456148072080118301474080600800a1301e28080121ab264000a08009231a410880022ebf4400181f87b4000608080ab0016a88048080058f47520881ba080410b00036c81b608000a708003550cdbd9025808003d784aed880c804d608006c080470f0011808046080035f14d264802c17f9b4000a182988001a0d145c0012080015d222f50806009aba9b000010802e0802831000dd4814c0593ec02080f18fc001a08004c1029d688052294c6c011a08001f701dd60807e087b6a900015c803e0800425020dc8801e080062f219b5c80227f46e8001e27e2ec000e080048b04f450800608001c9031c3c806c08075fb000fac820408006a1015dac80dc,
  0xae128007cbc4b100042030e9400c001a5ec026c3f716c00280800977005664802a021210001e0800443004884806e374e8800540822e5b000130802a0800dbd00797c80cc3cc0c4013e1a8af8006a0f5e1400200802c87005e9c80a005319c004a0820381000080816c08be1800c00352c8000e023254000a0e5878001a0801b2f001324802a080296906bed08028084b179000420808c27446801200800b2d014398813043c728023408007570a0b0080de08021b3057d1481740800eb1038a84812e08002a102b400801208012fd00494c8096080ecad0025f0800c0802b4b09c4d880300801de102378880a2023ee4001016acc4002a080042db3a18080440ef8a800f008019db007d78806608032f301220c804c67d67c000c0f459c00025eb428002e080548f014afc801a021aa8007608012cd298b6c8032032e7801f6,
  0x819bdd000138806208000d308000e52e0b4500d20803f670206c0800a07c0ec000e064d30002808010e7002f40803004f6e0003259f1bc00de08f0a67000040801e080139f025dd480040800209757dc48048067b240018084a2c01f401e20c00d01987a4003e220d38007e080663b001d2481bc66b0e40370100001d9cf594802403611400360803eef0214508026080e7e900190480640999fc0026080052f0049708004082265d0000a88006080385f04932c800c327384003008543eb0000b480200800ac10507ac806608000fb080035507301901bc08001bb028cc0825808004cd157270806a0851fbf0000cc801401b9d400040808641001b9c8002040268003408000d308000f17064a1005a080125f2c2764803c92b44c00bc19562c04ea04bd6800020800abd08b18c801c181d4c006e0800337009a70801e54ef24000c0801b5505305c800a080071f1a83f8801208019fd001e84803e,
  0xad2104000ecee2e8000608007c30045c4802208000fb017478802402ac60006c08e41730000188090080026930b298803202278c011e045ac801b80804db302b348829abb83dc01b60818c9d00018880100e9f2800360801d1b000ccc805a33e0e80066083ee9900032480120835f830000a8802a0f93b4008c080958f0004b482d00e862400068baa100016134514000c0803ab70003cc800e75f77000360351a4002499049c000416818c001208005bf00e97080300809ac700027081800832485000990804408001f7123b08800a08ea19d00003c803e2cafe8003a04da6c00260801a7d0fb318822602e944039e04d050006a08000b3025d64c00c08019db14718c801201c0200002080ab71000194804606e3d0009208001cd00f7ac812c080033b08005cf00b9ed0052080020b5cd2d080540800f17002028800e08820cf00001c800a03bd180018,
  0x825c800ea6aceec0022aa59800048100008b14d1b080981b4fc0002808000a7088410c06c03739800300802b27003c1881040853c7b0002f080ac08075d10003488198042ac80036086c2b30000fc807e080055d17cf4081c4085d9c50001b882ec8ac060000208011e7009a9c800c0874fe90000bc80240b50dc00160a0b90004a02f2dc003c354974004c11a33c010e0200d0000eb9145400b2872010001a0800fad003784802e0808ddf001f80800e08023dd0038fc83e493ac6c0060083afc100008c806c67808c00040811167001b3c80126e4588001803682800500ac5e800180801aad07f85880221eb91c003c0828dd500033c803808014e3002b9480c408012230bffac808a1fc590009e0817d0b00017c82640800115080029503da3d002e0be710000212ec24006609c5600096080af8b001dfc801c1efce400b4,
  0x1e1f380036080042d0079448026da3a40003c08054d100b6088094023160009808020470136f0808a08016b509f4c4818632f1100016080097113c2fc803e914f78002a081df1d00010c80b4813d0c005411c5fc011a08022db008b108064080046301fc9880840311400012080366b001fa480c608b1e99000090809c080026500f37880bc08298ff000da0807e3b3da40042611f600112300744003c082af9100063c818c028d1c0024194394003ea04f68004c08261d7000ab080380ee060004c080c27b000d98830008000f10473e88002403d3c006c080518f000fec8036c26a80005a0805a0100239c82220800f7f32b7c8821608bb0d9000034803a0a129800140800737074cc0806408038ff01baf880360800623220b84807208010af004f68800208df63f000014803a080051117097080860807b8b005fe48064080049d29f13c8026a90010001e0ab02c001e,
  0x97040007608003290104ac8390aa3c6400de5efcc800320cb7bc00060813523003668803408014b7023460802622f5a400ba080ae0003046ea0000b4034e9802c8080013708002510809e901340804a570090a08012083a9ab0002448004754254004a03df600096080694901747c8004080004908005d108961d00480800b6504c08c806008002810356c480503988ac003a0815b33001a28802a080003b05de1c8030266fac001a111aa0006496bb3801e6080033d08008210049d50044164584002e0801ec50099a880a40806ffd0009e08006084c4170000ec8166080085300262880440800095080014b16e2c10244080ac61000618803c080025f05eec083f60800bb900912c8044042ecc00a8080d50d002f44802a0805035001da8801c08302570000f08054c2b998001208000dfdb98ac80120814d37002d00801808003d101c2308038080016f08002a101ee61002a01f3f4007e28dfb000ba081a0290013848112,
  0x37fec40034080033d08009ef0049ed008a8cebf000367f31dc01400808ed300af548004080143301cd6480505666cc004c080042d38aec4828a90337000043d1658003c080021d0a1eb080181fea80004408024b501b238801e039a6c00820805dc70007f8826602e9c400c608001cd080028702956100e489be580252c4a4f4004e18f48800460800f6b011a5480120bd4980026081ed0f000fc4802e06a500001a0ae0c400840bdea5700000480160dd4a8001e080574d00a11c803008016d90db96c807e1812000018c7b270002408004c1181e7880c0084a3db000078800c0598b0003804688000220805bfd0144b4805608002c508b25082588ea36000880ddb50009686880c002417901c01620800ae735386880360826555000aec803e080062f412670800a0973ec0002080d04b0009f8801608007d3031fbc80320b4a480024,
  0x835d00480086aa15000070803a08054b3000b1c8002081d581000128800a11d33c0012052b6000b40800c890031688044080013d063f10803c02073800220814d530001bc80560818b290004d88058023ef8001e0806fbf0004a4800226d068007008004a3290778807e028ddc005408004d51b4ee48062081b61900145080ac08043af001bd8809e0801b4709fed4820808013570560f4806e08001eb00ea108028080003b0972c0800c10b8880002083440f000374803c08f34400580800d8b0011048026086ff4d0001908258080004908001d303c2810186d02154003008006410149a48028652a7c00a234ff8000480803db50243f08024080002b08000a70620890068276ad800be066a8c00f8073244001801f27400642eb144000e08173a700042880040420f0007e080db8f00258c8018035ab4003c0802f7505595c80420801d7b040ed88050081fb0b000bc880d60800455003d5c80f8,
  0x4520580024080040f1d61f08212080398b010dbc80be037110001808005db081180809841c7d0002214838c005c0801223411a04809a080021d0571e0806208022910007fc80100a1e9a500000c8048027d440032285e38007228000072924d480100800dff00c954805408002e70055ec80b00800a5741111c80dc08056330057e4806e086319d000028807229768c02fe0803b9b000ca88152088164f00004c82c208052a502f52080680fa4f0002804cc800036080335f09486c801e0800b65002e9880380800cc702aea88046085ae4b000054807218d75800389cb07800720800a8b0221cc805a080060d00f610804cc64098000c080028700834080c6080015d12237c800c08001cd0e2b6c81760800a1f0019708012080003508002573cb95d00340800ac1006354805408531400147bd10c001802fd5c005a06e1100184054b2800aa51f0a4001663df98003e0800335008fec804e,
  0x948c94008208b59fd000060849408d8485000068806c080091db96b60801c0801fff07ec4880440808d290048a08004080021d08002dd011bf9002a50469c000e32e6a80040080a0d90031c8801a0800de50014cc80160b56f8006c1701300128080ecf3001ee080cc0813eef0007d88024b336800076ab852c00c00c93b400ea100003587c540813808004b108005e7005731001408083290034588126080b94700636480b40801aad00172c809a0800119080024b018541000208054eb0186dc805a0f10b8002201bb64003c03d614001a0802ff5006ab880fa78b34c0090080144d0a53b4806e030fb8000664a6cc00b4052cc4001c0ef54400c2080023b0585c883a2042e9c00a0080024100d4c48044c5c2cc001e080380501a27080400801343122010803808003ad0fc94080540802c2f022028805e08007c907dd9c80540e0904002403cc540014082d3dd0000d4807005751c0066,
  0x53e6e40072090e73d00003880040800463054a20803208304c70003bc8024041764000608021dd059708801c0304b000560bc0cc003c4c5fac00c40a9b57300000c802c0800287008eac80220b9b38000818fcb80052a2288c006213fd300048080396b000560820a081171d00097c81484095540314080024100f9c4817a06a160000c0800347d53ab8805a5cb3f40084081152700082c801008001fd02e854800c02628c000c11756400c0080d09f00018c806c038f6400060ecaa80014020e7000220801aff0164dc803005aa8c00cc09a1bdd00000c80d2745a100008076f00001c080cdd90066a880021f411400a031a81400060800f2500736880d22af74400f0024fb400140805ba3004f0c800c08006ad00c5e4808e08057ef000a6880a265e22400bc63a75c01fc052ddc0018988ecc0008,
  0x161f1c002a7c6fb0007ed9a1fc00e00800c95017cbc802e076cc8003609357c0012080003d0675d8808408025b10d5a8082220803599071994802a39fa98034a08013670c241c80060800c89004c1880840800f072e90c082d6030f8c00c06002d40004083131500033c80320800bcb1520d8804c587370002a08d1ec003202eb98003a4c4a3c00149b49ac00540800e350024bc801027027c003c08295b700012c80c6080b71d000270803e08055790197bc80a20802b7b01417080886e41e002be5af7bc000c0c846c000c54ac440060080085fb2785c8090bedc4c000808006a120b184807e02850801600803c9700043883d202efd401140801aab00ad7c800e3020600004082bced000be88014db8ed0003a08002e3040344802c0ef684004c1911e4001405ee5c0016080006d0aff9880560800f9501922c8060,
  0x7eb0000765074ec005c039764003608001c911cd50800a4789ec000e080e0950002c08048632d7000d22ce0dc003a08028d9003948805608114dd00025480180802c230301048034080071f732e34802c03422c000c23cddc005408081590005d480120cd95800129a15dc0054b85854000a0800bf50026b8800e33088400ea080114700842880b2080001f0f882c80320fb9000294080a3730010b8839008060110082d88204297cb0001061b8700006080038b00567c803c0865a070001a480120800ffd012eb8801806c3d8000c2600a0007808013d900c69080303a5630000c0c673800140874c8700013080b2080267b0112d4800208284b9000188809608037ab0130fc805e08015430ec6408006098f27100000c80126a3ad000263d79bc007208095ad001960804c080078d063c188020084fc2d0000888016041b74006007eedc000c,
  0x8035330144fc80180cae24001e0800a49009288802a351a740026086e8bd000178807208015cd0934b480b20806c770187e080a80800b651188308006080577d00090c801e08092410095588092081744f0015f4806418342c00300803afd0034ec801adc7ac800243d4140000a080186700bf7c83721a134800e6118f1c03660551f0010c079ab800486a7748000808000b3043aa88004080541303687080080801df9033520801008016cf00cfc0803e0802b6f00256c8030080322903e12c808408005950ad32c803a08007cd00229880142c7740001808073810003b0800c0802fab027ea88028080769f0007c8802408001e7a6bc60800e0497bc003a08005bf31b390803008001a50b649080ea08002b3009c84804a09e245b000008807014a7080108080049300d60882ac0800d8d4d55c084c80800eed1bf6f08014038638001614069400063570f0003c08002a5946b7880200e8ad8000c,
  0x83ad8300039c80300800a7f00783c8026059ea8000c0b91e0001208005db553c7c8034080281b0008348030545ab4006e0540e80114807130019605a8ac016a2e75d0002a080bcab00068c802e9ca68000c808aba9700005081624d6b1c02522036d8001e080051b00f66480540854e830002fc8046a423c8006008002cf01c3c8807e04b174001e0842a000ae20096400c815a7e401620801915002ef0805a080d8bf0002b48082080094d5637a8806c0800a750097e080260a23d4000a08003f1038e80802a08027ef00b07c800c081b5ef001014800c4a574c00380221b4015408069d3000474801e08002d704ed68803012f1f800144cade0002e0a2d74006201a600001c0810499001158807808014d50ace1885182702d802580ab218001c0803d850039c080260800b472d6004800408005cf0073d4801e084db27000390801e,
  0x8001c900b5688012080040704814480320ff6800004080035f00607880441db910006406ef28011a0800dc76ef4fc801e02fa18001a061d2c0090080d21100113c807e0800f530048c8800c100002b08000bf0eeb1100400800b57007a708036080191b00093c800609f798008a08086c5002cf48042c85d40001e0815c23000c0c803e026548005e29fdb400260e570002be08008a5003bfc80cc2b66ac016808005f321fc348036081c1390019d081fe08007f7001bec82a6332db8006612f404000c7141040004080025900689480063e37f000a8139aa0003c0803f7d000c78801e05c9c4003c08006a31dfba48042080bf87000f30800e08069a3000a0c800c08e664000a0801d990014888042080373f046adc80e417ca84018c088ccf5000054809c0874ec001e08000490800647036151005402d4680198d14ca80096080df4b000f248020332a2c0094,
  0x1df48003c0800dc7073b70800a08059d1000d74805408003c7019dc480123db9900032086458500006480940223ec003c08003d1006084815e0fe2700004045318000ccc8a900054456c1800842b21e001ca03511404b0083b54300040480100801ae300fb4c805608004d546aaa0802a08bee5f00001c800c0800e8f00a5c4803a08000133663008048087e037000090806e5a844c01028576300084080158f025a7880400800a9f06f19880662548ec000895347400424d7968004c08106eb0004b080180809953000720801203ca5c00421871b8005c08021f500d4808082aaaec4003001ea4401be020060001c08054eb000978801a08f4740024080038b0097ac80ee50e530001e11e3bc00120800d0f03ca50804e337fec00020813c99000b90801c080099b01066880de08002770ed774811008002f505bfb4833602bdf000c4,
  0x445c8400124e6e380016085119300009c807e0d02f0008c08007db00db88800a0800869d4e0a48096080007f078528803208007cd061abc80340800dab002124802a037bd8001246a79c001408683a500010c81200801d9902614c80fa08001af165198814007ece8061893a828000c071710003a0800eb7209e8c803c9a7acc004a0801f9d042cd0800408007ed012a688060237258003c0a3f50006033c75000680800c0b092480801208004930355e4803a0800089263478800204fd8c001c12618c00020802e03002308806608072b30004fc8040080085903b904809608006a10893d08018767d00002a124f74003208002ab08005ab009a5900100803eb9002148809008006b900f018802608003e501ac2480760800db70e3c1080123af7c40024034e9c00e02b75fc000431d8740020080f34100596c806a0800115080036d01b199002c0803103089050803c032e180018,
  0x8034ff0008588008083aa2d0001188028080223104d6e881080800427378378801e08ca840030325af4001a0824ca9000ba8802808350dd0000a8806e08000a302da9c80de306a1000043b24580006080349707ddfc80b40edef4000c080413300eae48012072c18005c01fc60007008000830800511044941013a3d04ec02c85e78ec001808003d7080058f0051b5004208021c70461b880020cded4001c080102102c5ec801404f024000a07c470002008019b5001ed080480800137094cc0808a080cc4300665c808808142750006e4801e043ce000241bfca8004a0804fb700ed048036030808004806b9c80076080a3c0006c2ab10003e082d6b50001f480ca26ce800188022c7002f8061c800026128fbc021408001910463bc80680c49f8d000004825e202e800076083e2a300006c8014086984b00004480060d31e0000408002b30dfa88803e,
  0x8000bf0272f4804e03b55000187de080001a08003a9989c5480464fc4400068081495d0033b080643ed9a80008080015103e698802a082b0c900040c8082080dcf90015c08032054eb4004808042190429a4808a40919800060801aab1c4824802818d68c00020800b7b01b5f88016089fa7f00006c801e08003f50074d0808a17370c0048d8549c00d20809d010001f8830c08000e3045f30c33e080137b099a6c803407cf5c004a11d518000408017f5008fd08024080a58b008f5880666212040050080501b001c0c80781d5484001803986c002408016ed002134805808fbd400360801d3501210880129bbaf4000e532e68015c080022343a1a08010080078b0dac40801eb1c39c000c082d5e90000b48158149744015409f87c002c0800c25002d44800a2367d800b0080cdfd001fa88378080080f00abc8808208620b90000e4801a1977a000f4,
  0x800277007820803602d23c00700815d2500092480300821a8b0006fc805408004bd01781480202826f40046080037332634081640800c5f8a248881f20806a2b00f554800a08000c10dd10080020739c40016745b9000120c0bac01d0080146f0283dc82a608133690019c080de080909b00263c80641db74c00300801051064f74802437ae5c00960818ce30000a880540357c0003c08032f30011888002199b94000408007c310f3d4803c08312eb00039c80180800823051e1c802a080015b06dd40802c08003970088788016080017502c4fc8044072734002808001b100903c801e082dabb000408800c0359d0001202271c0018080177b00225c804e08005db004560801208039230010148018080275304ebdc8014081e79700166480343c6f2400d82510ac037a3a41e800300a7eb99000008804c3fb5e0004a0c98b401b010000254661448310080040f00dd348012327df8004e,
  0xf29b8024208045bb0038248504080179b00365c800c0826333000124806a0800161045600801808006852244f0801a0806e9301893480044392e4001e0ed138003c0361e00056080564b00503c803c08005091dcdec801e08003710723808018080059901a8d080887b00c001560809fc700018c80080800241056144803a1e1b900068648040001c0e5218002c22fed0006c081cb07001c188078080098900a748801001c7e8002c0800e4b0399d0804616f50c013808136e50011c48078081d4d1000174801e0809bb70064688042259b6c001e2311f8005a080078d00495c816808046d3000b7c819409c0740030085e5c013608be83700003083a808000b303a2c081b20413cc003a0801b25003c788020199e88006608006c505abbc8030064f3400ac3f8c4c000608000e50f499880360800737006564801208e1b6b000048803e57c35c00068066000090,
  0xb4a70000c080269b0011a881f62800003c100bc803c08035170008f480840802f51010f7482300800c610bf42c83de51cfd000a8085622d0002008042080f5d10055848018d8b8e40058080006508000ad0a09ed001e0855e770001e0805403d21800d8080130710bbe8803008000b33f3258800c080017f00be508044080359b015f3880b40801fe10390e080540802173001e08806608001f30a3c84809a08019b50096488036032c4c0062679fa800040801915056c408054080035f006b88804a1000025131d14847205c76000a805e7d001384c8ba0006c08006f1004ab8805607be3c005a081551b0001a88018294958009007adb800f603bdc40048517ebc00820a8318006c08004fd177600816a57a88c000c080e6210008148016080042d6bd9a88014080001d3158c080044530d80048020c8800360ea57c002c04df7400700807ef700030c804e02d7980138,
  0x90f361000048801e040e6c000c32d2f4005404dfc4000c01f5cc00120801105003bd0801a0800a6300589c801c16221c00060814543000678803c080013903012080200213e000d2081044500051480a83cc89c001008014990040d48054082fbd500075c80380ad6fc004201bad0000c5567d801d4080112d0c3b90815cb83948014e08000c70800295083c65005608519ef0000d08078080215b00464080160808d5f008fac85220800be1017eb0800803e2c00118081a3cb001e908002081cec001808033fd0547ac805e325ce0005c71d848004608011c51be6f48036028110000c080006b1762688008b21ba800340800f674bb9a080500802285088f4080e4080b9890003b880420848e69000224803008000df154324800c089c3d700001c804c118bcc00320800083080009d849e0100180f5350009a0800e950329ac804a0806bef00582880340801af309d860802c0491c8012c,
  0x80d6c70008748274398b14002635bdf8001c0835503000240802403118800180242b80020025418003411e3e0001e088f9630000cc801a0b381001000801517124ef0802c08002b3022e2881ce08c07af000014804804c664021c522c7400a80808a77010874802801ff2c000e08014450017f8800608009ef009074800408590cb0000cc8036137d4800182125f800840c9f00001808164e90005d080360800b93190a94802a0d9230006c080f0a9001d588066089fe5300005480ba080178d00e628801e08007f7010e3c80202646740366a4cab000126d345400160487200006080368f00234c804208014d500783080560f98bc008208000bf1ecc60800c09c57fd00001880620838c03000104802a080ee0f00457085800546f0004a0456ec00c4080521f00da34800e76e90800186f01780010be13b8001a2e74bc0016,
  0x1d7300098080154300442080a831b7f0001008005db0233108072080fd19005a0c8020082528b0003ac800417f81400740898e9d00008c810e0811dad00028080cc0804ed70112288058080006b12ceb8801e032b14001e08007610cdec0804403ad68000a054ccc00ae080ec6f006d08808608004250c44ec829e082820500048082a2033f5c001c08001cf08001df02ac25000c12588c002008026290160fc80280a47e4004a3c306800100801eef005cb880126cd3bc00423f4b00002a086d9eb00003c80360e27400014be4638008841cc880012080049354bbbc806608000614c7b3880541738500026080727f00b74c804e0812b350001b8802808002ef005a7880de06f02401be0509000048080005366d69080480803cdd016f60801666110400260811b80016080017f24069c807408006fd93b444807c0aa22c0146083cd0f00055080660802c81049ba481ec,
  0xa136400c808003a90415c4801e08348710003d0801c08000c502ed88802608c54c002a0804e4f003fe8802a054a34003a0801645008f70805c063b1800240800bb906005081c61da4ec00d801a42401743878f40126089e4bb00006080bc0b1920d000008807816a1f80010084d98000624cfcc000e0800463154a30802408003d1119998801003cca80090085877b00013880ba0813ea1001824803005dbac002034fcc4013e0800f4f00162880ac08000b3a1cac0801408003470ce2488052080067f01fe0c80c8081f4350007c4804c08009354628ac803e080048108005270075d100c6080307103a5bc801e8f62880078098fc804ec08010c10066408016d207bc00a4144a1c0004080038b021384807a145cd0000a080109d2811e4801408025310029a480829802b0003c0801d950034f880120800c7308b6ec800249075000340aeca8004e08003e5861b7c804e,
  0x827131000618802c0807d030003e080040800a8b559908801a01c63c000a289b900024028848001e100004f826dc480081fecd400ae08005db00d1e080700812f8f003180803608000df08001eb016e0d003208020330201b0809a6f870c000c0815151002bbc80aa6930b0014a1bba44041408a3d750000c480d808e690900004c802819839c0006244ed800861f2e2400280f42240096080065b0042c0803c080438d0115c8803620f07c0018238cd4003c2179a400060f6d6800147eda0002500800b1100852080201263a0000a0e868c00504d92b400100806157001b3c802c084b94300004c806a5b48e0001408f82800880801ebb006558815c2fe11001220648a4024c11470c00ea08008c3029080801008012b9255120806c3a5648004201d10c002c0226ac002208024850013c8806c08029d5000690802a,
  0x1bd3780046aa23d400060800f0d39f510804408001cf35a0b88070155c5800aa0d4d5c00400808483000414800608016390010388006080001f41cdb4800e0800e3509328080060c9b44001c0816f510000cc8002084f15d0000c8800c67e22000300800bcb003ac0858608004090128c4824206ed10000a0803bb7025a4c806c080049d00486c802008516e3000034806a081285d0019b08024082292d0001988024080012582e060800208001af08004bd013c6d002806c024004e0a749000de1365cc0008805cdc001e341c7800120801a69004c24801e0801d3910a098800c080031331097080b208003df026934803e080eccf000410804e08002e38bdc3c80362548280064656e80006c08034570035e881b8afc238018442525000ec08058a900498881d401f55002d608019cf122cec807e0528980018136ec800240ade90000a080990d00098480062e1c10003c,
  0x80292107ed1880300816a41002038803a0839be70001a4801e08000a73c43f880200828cbb0005f8802e08059db001e6c809c2076cc004a02d680009628b25400ac0808411004ca4806c083c27700018c810a2acc1000ae08002a1022e1480520801e2f01f770838c080075700aad883f601f5d4000605b10000288c097000240802bbd0047e8801431aa400004080028d0176b8800c454b6000543708a800080cf578001208065ff0006f4809008001fd00b5ac8046080a04f004a2880060f5eec0032109b6800820802b31007cec8080080a5a700164c809a1a8530025a08001f708003b900c0c5005e0a6c8000540736c8015c4b8520038c08025130009f88028aaf6580048080019101c458800c078bd000200804b6d00229080469ab26400a40803e1d0038bc809c0af2ac00d808000a3015ff4801e0812cf10001b8808a08160c90003a480160800e7d047b088008,
  0x7d5d880014080f3d10003e081363a2174029009307c04380be82c018c0800851180df48078080217314494c803a1e5e98009258e064000a0801faf0009f0800c0800ec30cc768801e080017b0e59d48050a7c8e4001c08006f100906c8032080217d08306080220801591007fec8024080103d00abe4807408009710c4afc80220803865008358805403834000b00803c85001fa0802a0800493006eb4800408004fd2d5ea4801e08030ef029208803c0803cf101b090805ab3ae94002421546c001808059bd00183c8032047140004629ff340032cce3500040080058100513080200800dfd01e19080580800745002be0803e02b00c01c23c46a001cc8fc8980068852068056808001eb080045d02a04900f6032e440042080ab19000708800c40e1e0005068f200004208335c000a0801efd004c98800e0384c4001c25902c000808006f75d0cac8006,
  0x80c173000208800a080169300a9ec800e0800b9b005d388040121728000c1caac000f204625c00160801b47181470802608002dd0292948082363f60003008001e708b3808032d11974008e73830000660f24b400427cba500008722aa0004c08027170188b8801a03c06400161d5938069c080f4250012f0802c085c7c500006880ea0800cbb2673a4800c7b2a9400285d2cc400381775b400a808029bf01cf3c806424c5c400980802b4b06ad2480123d7f0000344d32080012080094f259e248002b3baf00054080189b007f28808801abf800121c24bc0002080357b004d30803408002230091088080080ba1700764880280579180018080399107498880121b053400ce08030d7000f08803c080aced000770800a49f65c00480800463344cac8020081b4a50007dc801208013af019d48801c08002bd12393080320377cc0022,
  0x8a948008c0800a6101208080d2082a88d0000ac80342617a4003c13412400bc082c92100041c8010082190b00081c80320814e75000d00800603406c004681ea4800d203a764022a0800dd500277080be5e4ae403b6080078b002848801c080363b043d1080060ccb340014039dc40066898a500094080016f5ce5d8804808017a50019c8806c0a8b40000202d7e400180cc3c400942cd3fc002402b3bc0156080161b01923080b40800fad0101588002084f9c3000034804e042e7800040287a000f60b65bc000e02be980006080071f0027c4803a0826b75000cd8809c08002cf07b5a081040800061080014b3588e9054a08a177d000024801408024d707924c8028080065b99944480600c912c01040807a57001bf480181d701400040753fc000c0a0f6a500000c801e092b98002602181401b608006bb4bde80802201e6e4001a,
  0x1ccfc800261e42c4002e08029e3000810802408004c13dd17880264db88c00fc0b8eac002206a3200416080050901a39c81fc146cdc0104080671900444480420ad6500042633cec000408001a51bfcb48042080015d02f3a0803208002a101192c800a0cb1d80026081572d0000d480540802f41000d9c8046311aa8004e0800407343e2480780800b29012a5c801e0800c410277e0802a08000591e58a48024080badd000a2c807a43265000480804b59001480801e08006bb004964800a084bcaf000390803c0800d691a473880d4080b9990002b0802808009ef69e1c0809283999c036a080005905a6d88056064dd401d80802135010e54802073e52c004c08000610269948050084af0500035c80580831e8b00080480c00800f4300a44c813e05d34800b06e4988007e01f2ac000a064668002a090fe4000c09696c006e0805c0f0003b0804c08011fb004a888030,
  0xcf020c00280800b5712f39c81ce080ab730003c083721a550c03f2080f223000a48802a0f3844001c08003b305c43c808408000b3134c34807e3867d800080ed3f800180800e710015c8802e15290400020800455009d588054080266500496080104d4900001808008e9012f30806e150a0c002408018c10228bc800c95f594003a080727f004920804a08004fd017fe48004023754000202198000ea08106af002da480b861aacc00500bbf4b3000004807e080153d013520801202879c006408164710005f481700800de70575e481380408a4025e083d52b00050882040813a4100026080066fc9940076093e68f00001880f60c0894003808fe5b1000014801611c3a00006049d64002a080008908004eb0461410030033f60000eb87e84001008015f707c944803e083392f0001b8814275a614006008100c0054080396b0014f480020281d80010,
  0x800a39016ff0808a0db484005201f128010e08011a700453c80621e93f8008201c2b400ae3ad6b800120816cbb0021cc8014d084fc002408ea54005a0419300082080017501497c802408000e50800119015a1500a4080095f561df4802a08000bf080024b042ec900460800035065694804809cf28b00000c813e1c3ef00014a52d28003408001cd991200805030abe0008494c598003646739c0354080159b06c55c82340809c9d0033948078265b4400f60800e215fe6008028b2abb0004408018c700e578801063e8f80036080027700915c804808002a5026bec80660801271265a40805a0800679064be480aa0896380010dda49800e0176b580052102c9c0006657408005c05db5000880805e31004aa08054b97b88003e01af3c007e080027700c4408034702f180006087098700014480142424a4000419cf740038,
  0x802a890009cc80080451640018176b4c00900813621000c8c802e0800d8b807ba080240800241358248802c35ba80004e01a5dc01000850bdf000144806e3233f8001608002dd305b74801e08004a303c1e0804e469b5400360800c2f114ac8803e084b94f0000f4803a6714d8001402e48000ee0807a930006cc83cc03fd8c01c80801a2122fd04802a076368005a08018a70068c4816808008dd001fa4805c0801ad700613c801e7450f0000c08c188001c08000fb08001151ebb21001a11aa84002a0801b3b005c0880900821c0b000548805e0805abb012774803e08005ab23ac80801e5900240030080446500ded48054b3be0400d20801e49067448802e0600b4009c2697b40062080569b008ec0804c057f180158080084113c168808a05797c021006a5340226080287500c3d880c0166f98000e08049e70026ec8022080083f050358803e18ebc40066,
  0x3acf0007204341400060b4140000c0803edb001b98809c2c357002da042d440020080635f00080c8004081a91b00116480429f7770001e6d19c40048cebd9400c801e86c00a80800a6f682c0c80343b10fc0002080139d005b2881b60b0ecc01200800ac10075948180080031d00b7ec805408010af09de94800a08c921700009080240785b8004208024670008ac806c151fec002a0803a5b0074b880cc1d982001982947b000380ee2400010080002f080019968016100260c97e93000004801c091e1d700003c802acc0bb800142529a0003c080092b001be8800a3fde0c006e197228000a08026dd00375c801e4a7ee8001208092470003fc8398091a140372080007f891770802e15b70c0066020d7800260800d1f02d37c8052044b38001405ee70000c0426380010080062f2be438807e08002d70648e48030,
  0x80c1090001a480620d686800106766f8004402d2c00006080448f01723480de793358010808016f7003dd8802e0809b9f000474803c16227c001802981400360800133080017b0bf3e90002144c7c000a08002a10556e0800e0819bb5001e5c80400800de73a233c80aa08527ad0001108064080035f0c2748801833a3c8002a080010d10f92c8012283c80009c3f6b88040808000954232b8800811f06800ae089b471000034829a0800ce50874a88142080019109d1ac80660801a2d00166880080802a9d001d38805a08533dd000064802a022c30002a09eeb4001804bfac004c0d57d400300800425003b3480780801727098f34800c0802bf300066c809c01a3c4002a08021f5000ae0806226cbf4009067880c00640800d13005694845caf55dc0212080746b00d6d88004080094f28b570800e0294ac00180804e35012a9c802e036138001a4469740042,
  0x2388fc008a080009d08000e310ea51006e1aec94000a2981a0000801e2b0002408227f5000188801008038c9001338801e08001851029e4803208008cb002e188046143afc0048080030107c0d48044074284001e8c8d180036082345f0004cc80040bc16c0036081ec910000a8806c064d70000e81d5ec00580c5ebc0006080634300dc9880988cd63801c60851a9d00006c83660863e410000308224082ab530006c8801e08ccc730000348082d63a88008a08003350c7434805a08021d70693c08078080b8cd00465081200a97d000665cc484000c046fa400146fc38c000ca228ac001e080f0770008908030169d300030080424304501080460803e1100102c80360883863000048801a0915dc0054080010f75ff1480280c2ba4003889be9403fc8c623401ba08029e9000b7080d40802e970017f88126276964008208002d70976688066,
  0x47010001e08002d7080036d00f325000208003ad083a50800408f5380024080008b0239a080602ffb20003608003a11107e480720800175030210805c1fd218002a08001a500c73c804c0432e40092062068003005af6800584089180080080035b044b78832ec8e83c012008003c701de5c814a042888004e080203300318c8336063240007a086fe57000034800608027af033dc0800c01c2c8001269f43c000c8963a4003a0762a800060bd92400320338780010080413f0059888054050c40001808003970094b0801a03eb3c0088080b4f70005648026217880000c08012af00d77880542e45c0003608006b9159c8c802e0801583214db880e00807f63001c8882b8081b1810006f884f201e4c400280c6084001e0800f310012488078129be80036063b34000e95992000044af41800443872500016,
  0x80121f0ef158800c7e8410005e62ca24010a0be4e00004034ae8006ea223b400fa080071f00433884880800b7b185648804c082e37b0004e0807402663800b40807e29000550804072bdf0001a03d5040022081a37100031880320427f4000a50a420000e0801459038884800669a2380010080018d01a0b8800e080094f04097c80969cd030009a02f394002404259400a82e0a64001e0801871000a68810e06b60400263fb0600030039c400090147ce0002a08023f3060e5480d2071d38006a08a166900003c84140269640006d21fe003d4150f68000408001c10f4b30803607dc4c00020800565007a80801e0807bd3000ba4804e094328001e101c2c009a0800347006df8800c080139f0055e0800e3cf65c0006084c1ef000098806a5752ec005a08286930000f0802608008830396f4809a,
  0x8002c52d35ec80460811a3b000a0880202244f8001207ff8400c05b67240052cc31e0002408002dd009078808c0dea00002e02f75400920800c73014780838e08007731c5264802c25c38400782977fc003a080042703c94880124b8994000c080035b00aca480320809f0500276880c6080009708000f1063c7d002209044fd000048801e08039ef000cb481da8da398000e0c061c00240cb3b71000004801e080038f01a04880600803a2701dde8809aa963bc014a089ca005b80432f000260420a4003408030ef001a4c806c0815adf0000b48086083525100005880185293b8003c08981a90000d080ba07fa5c0012064bc800240808b91007ff08016187734000e0ab4a800120800cfb002a5c802a435f7000a80800d7942bc80800a0809a4b005b5c800c080312700066c8024080015b080019100a71d001e18d710002012fd300150dd44300054,
  0x802b330012d086a00801fb5020970804208033830012e480720800515045468800cd57b90003208017b91c451c801290b8a8000408014210a392080020802543000a248018080947b0015ac801001c7c400c629cd0000a20a3cd40014082968700083c807e0815203000a788034080c0bb0066f0803c429b88011a0801f49006294800e192a48001601b06c002c080c149001394803a0801c451c49708032950234002e0d3650000e086d340006082c941000ad880706bc9e800200803f8b037bf880842a2da0004e2cb0e4014808003470325148158040064026a0800f47315e5083480801337001be08010080020b00fc0080560801b5900185c800a5bddc0002c08009f51aefa880220860535000114800808005ab00c224808e0d06c80060080307d000738800e0801d21006e248030084c8a3000064801c385254003c0800139015b4c8042080040908004c1004ae90036082b93700075c8014,
  0x2d034800020c39340058a3f494002641925800b8041958000c01fa70003208002ef04e2fc808a0817d970000b880840d41100010080028700ba90803231bdac01080801bd1076ec48022080a4d5006a388006080015b080084100c39d001e0800c6d001c50807808028970006008038081fb7f00131080a211b79c00be08004c70669f08012080094f00594c8030080045502424c80480800bb901e7bc80120768a8001a08078fb002ac48004080f859004b9c8084418a34002a08002c5018c0081fa25a7f4038416ff9c00340804b1f00335481262bcad0004e0809103000714806208cb34b0000508054431e88005e08006551286dc807e080f5950001b0801a084428500008c80ac08008ef06306c80080805aef01fe14804e06a2f8010608e1ac002c0812fe900013c811801eb64001a13d3f000125697ec00160362400020510d0000d02882a00098,
  0x675f48002c21b960001008000710800151020581002a079efc003e08250eb000fb08088080562f010fe0803210084c04aa080010d01616880ae0800b650207d48222080183502531880ae0816ec005e250650001e3daa6c009c03cb1c001e08000670edd80801808004a9800910807e04035c0018b903c4007e080b993000558802a1c82340002291ef0003c0bade8002808023e3015498800c08017b9113670802c0d52180234080b82d000a9082f40800c952905a8803408006471ff0e080500800107064640803a08002a50f34ec80740804255005054801c08056f3000dec804801d85c00f60669900054046368020408003c700438080f818ee100016080003d080006d0470f5005010672400220809b1d0013808024080035b0097688002096d640052080763300acb08072080406701c4c480c804d104046208000e301e3e8806c080015d024f80801e0801813002eac8016,
  0x8079d5000204801a0800d8700b590803c080e01d0049e8801e08035710059748078081cfe500008c80040805f65002de48030080b44008008000c701983480780803085010f5481f8080166f0030c481e435993400140801a11004a8c800a08009a902f220801a041c140076080035b2145c0801208000670ce07c805c18566c00340801a35123d8c801a090b917000028803a372054003c080bc99005a9c807a0800cf70014c8807001b5b8000c038730030008c5171000090808c1dc93804560dfd0c006c03631c000a08000353a9440808409b6f7100001880660800c251a27948008086d10b000044802a08035d5007d38801808001df08003ad015729000c080acab000dc08078081a771001f9080ac080014b080044900aea9008008012410071988028080093528e0d88044080052f01fe20804c0800577004ab880380a098800523e8e84006c03b5ec000e0800283053c80802810adf00008080032b50216080780801b2f039650801c,
  0x8735400064860480020080006508005cf02cca900246316c0007c08009710058c88002080017f0f373485500800209080031300876d00300801eef06af5c801208002f500cc60804a25783c0006081380007208001250284548006080732b00ded0807608026830028d4803e0800ae5007eb8800c036e30000c08d3a5d000038801208531fd00023c801c0840d4500003c8002080004303a89880663a6d14006c0803401000d1c806a08000df08000e3098be100180813e0100033080da0858ffd0000648118371004017608dce00244139488030c080074b00f4808080da488000840a9f18001e080202d00218c8004b1da94002006ea14001c094b0c003c085e68100009c80020256c0006608003ad006fec800a08007cd01ba20802001be60007208009c700ca8480480800fef02533c80300880c51000044814a0b1b380022087821b000024802a1f6920005422849800aa03f5cc0010,
  0x80020900e920800401c518000e081c46f0001ac80100cb57400120801a110728b8800810524800961a633c001c080811900b58c802a080474d000a50805a087251d00012c80e41d2e2400a23a1b50005a0ee0d400981ccae400580d256400780800419500f648090080767300a41c801a080004f0800233032619030c0825b3100014082880800d6937e1d080b408003df06dca8801601cb24003e0801777008620801008002cf02fe80805a08c8440042080035b00445880180801f0f00157880840802033030930802a0800071080049d022cbd001e92b380005c029008007e08004a900422c802a080030100c518801e12315400640d728c003008002a196f8ac80020800191040850801c08ba3610000788090cdc218009e27c1f40016848430008a428d840012c1b2b80078080008903e7d880260806e8101b0ac804c16c44c012608005ab00cb88830e4a87740004,
  0x8002f50200c082140800097137838813a0c69640060080064102b8a480180806943000364801c08005ab006b4c801e08003772db3408044080440b003368803406fe100014881948001208001df03495480300810ff70030bc8016080e6c50008e8808408011c3298a70802a092476900002482c00e6aec033001de9c001c080183b001d1c800c0764dc002401abbc00363c5fe800540800be921a1d08018080004318c420804208003a9a0e39c803608016e10144308006040ee400060800b7b00349880307fc9f8000c0802a010511e080327c442c003c0a1a64005e28b2b800b60800607016c24800408047cb04a814807e16b9a8005408002f9080038b0216310030b28cf0006c2205d8000c313fe0001e08017cb06738c803cb9accc001a04db1800f4081889f000630803030e490001808005cf041400801a08f5b37000014806608000a30379008010082a8590001208020,
  0x80f2a7005c7c80180849925000114807227e8b00044081d04d0003e880460822ffd00047480800804eaf000ed480105ea004005a08009e30123d8801a080dbcb000154831e13322801141947700040080ff1d0009308038052780001c0487980048046f680072ae32f4000c080003d0e36ac801e08007371d808080c008013bb00150080020804253000e3c806008001b70278bc803caa2c4c0070080028701c04480480aa936b00000c805a7a18a0012c837588031a08020e70230fc8036080c95300353880646e8c20007ec94c5c00380803f370457248108080e97b0003dc8004080061706f204800c1a1e340056088cbed0000c8801e0a4114000a08065b90037c88018081f00d000b5880500800abd00cae8800401c0b00104140fa800f67ffb1c00e2081013b0009d881b00845337000048813208025430009fc80680866af700004c8094034ddc0096080f5470000f08008,
  0x8be5e300001480180641e40054080023911a9c4805406617c00280801b910009e48006080041900507080500c6b300036067a8c026e51f61800c81b9ae800540800acf0bc8d080a20813c210003d480fa08023450246a88104328d90010808000a374efc083100801f1b0902a080600256e000180801ddb0030f0802c080017f01bcb88058080156b03b178803e48d22c001c08004e1045c548008080125f001a0c800c0805ae500562c801c01c2fc000c0800b3f0050648084089680f00002480ba08001cf01938080fe0806d6100249481c00800e1d0024cc8228bb75d4006c080007106d344808c5a06f4001e0804ed1004808800c08017f30110908010051510000256f93c0096177fa0001802bcd003845c54980054206540004608030d701413c800205a910001635349c002a08006cd01f530801e044fdc004e5d6708001a9e49dc0010,
  0x80033711636c81f20805fd5003b38816229ba8c045608056f30008d880223796bc004804a04c001e08046c70016f880621235e4001009480c000e057f880016084415f00003c804816947c004e0800d8d022fb0802a5420c400140804bf702ab5480160dd4d80014080032b0055408040561840000c08005e70a2288803e6526ac00340807ead00032480125410e0003808008c31b0230801608005ab083a54802608003d1a440c88064020430002c0827fa90002988010084528004202ed34002c080287507096c805210c368000c8c3e20003c08001a51435c8832a082f9a10000cc806008014bd118efc8186080025701561883120800751895adc804208011a111ec20808639d80400066ea6b8005808000535d5d48808c080169728f7c080ac08005cf019488800e0804e5f002d448006080045d08005ad0067c1001608000c70f4fa4800c0265bc002603a5500012,
  0x41d0d00006080a1b70001f48120d38bec005e0806bff012df880120801d75002454800802ca8c0066d27198001eaf0654004004800c000608012c103ab60800ca73da8001a7e06c400180812b2300068c80940799140018037d1c002c07ecdc004608030c7003168802a0800b1b001d4c801e06c2280036081ea43000aa480ec080bd5f00a58c8568080080f00c294809e090ff800a80802c9300bf18837e080279d00ab4c80400a45fe700000c8050080489700fc748028038ebc000c66c4d40018415ee4002c01b13c000a2b0b480072080092f005bec80020808bf7011bf080040800b470149588032226f2400281d082c00180802f6f0076ec8012080018d080029501b8a1001208027ef04218c80560252d00010080224f0824108152084728100023c80405cbb84007e080051102cdf0804806a68000f8080282100c6d08064041bf800fe,
  0x81e5bf0000f8801c24dbf000120e700c0020020fbc00220800f31002ec880180877e8d000048805408019a900135080a849962000200804165009da08012080201100431c800a08000e908001e70aca59006e080139100292c801608093a700a4a080e40802f0b002d78804e058554024601e69000f808000291f640083ac4f825801fa0805beb00425c800a02c76000420801c99007ecc801408ccce90000148054080058f00db0480600800c252d481c803a08002950d53a880322097dc00840880201000064801203afb8000c084471f00005080220800a970027e4800e080de0b0002b080421de6840022357be8002c08212e70004d0803408054c50079c88038080c365000208803408000a3065010802608008410bb4a481ba11f6d000b6080023b00ce3c80100815677002cc4803c06b2ec00a24000003aa5e1880420a0261500000c82220800101057660822a14a82c01b00803f650019dc81800303ec001e,
  0x250240001e080a535005e6c804e195bc8002408002f9239e60802a082afd900008c812a08006f103b778803e1c95440046199fb0001283463c000c08a76810000b4808420b254003042174c00020801d710022b8802402e000007e080e8e500407c806c2f0e6400a6520fe0074a0604d40108080660100b40c811408000c525b024800e080116f061d08800408000250800089064ef1000801d060001204cd0c005e080006d0e4900800808078dd00451080360896b6f0000a480120ff1a0001212b254009a082035d000978805a0815ad90005ac80241065e400202131040042117e18000401b3c0002601a7ac0070080ea710002348014080199924a30c813c0801c3d01d94c814602c488000690928c000a08050b7029838808c080069d008b10840808123d3002de081ea08086c30003e4801a0b0a6cd000008800481c7500002023b940012,
  0x14aa18003408008a5222ae0805a31fd94000c08653ef0001ec80200811baf003074805808070cf0086f480c608021fb0ff348817408003d1016e30827808008ef003c8080240954dad000028805408001190800277010e1100040800241469338803e41b52c000408031c300618c80541f301400503d6bbc002208601f1000138804e080023900adac800c29e91400060800d217fc008801808047fb001668803e1166540004080f4bd000a4480aa0eb43001e60800139014dec815060c5fc067203f8e0004608036b9008c6480120e913000363c644400aa080206301e470800a0d944c0012afa118001e4b8a84002a08009a329f9e8802a080208900b9c480365b5138002a083c6e900003c8012025410002408091f9000888800608001b708004a900d1c5003e08011ab118520803008022a3007e4080ca08028db000e3480140f48640048c2cc4400280800c07001a1c801e0984780014,
  0x340624000c0dd4ec002208112f9002400803207955c00340800acf008a0c8338080401b0052dc807e835b08001c08002bd0076b0800c081244b000258800c0808dcb001ce08014085325d0000e8800aacbec400c6082ae8d000168800808214c90008788004028680000c99f5b8008008747dd0000b8854c080e7e9000310804608028670a3ac4800606ad280036080326f0005348036108960000810865000ee0800f4f1fa484800e0804e8b000fb88030080d5ef0002f880160800d13033b7c807e080585b001ad080840801cb5043ff8822a08137e30009ac81145cdab40016080013908e3e0805a08001bb0b9634800c02382c00060801655260fe88020080042d64c808804608023c9002514805ad44f78000c13e2d0003804a24000460e676c006e080016f0cb278800a080033b25083c802c04c28c02400547f4012008004e10d5f14805a0fc1d80028863b380050,
  0x80050b18027c8032080fd6d000c80804808038410040f0801208001b708005ad00f53d0004097ecc00060800a1f054858804e0270cc021cd0e62401b208000fbab4b80801e080028701e3dc8048080024157dabc801008fe8bb00003c800e0800b03031598803c08005cb002e00801008296770001e0802a080258d005484801e080019109e1308198081359b0001e0832c08012b30084b88082050afc01920801d4103bd608056023884001605fbf8003e0befcc0022080ba650002b88002080298700f51480700804adb0007d4806608008bf863f88803608014591e2334809004212c001a8ecc5800780812095000418800408077050080a0800c0965abd000018804a04a2b4005e01af58008c08049ab002c20806008000f10135e080069cd6f4000a080189d018fc0801e1bfe94002608016ed0423c8804208013c3004334818cbd738400ae05f540031c0808d5f0001f880f80801e1304eab8800a08038d5004df48014,
  0x8001af4c52c0802a0800f4f010f94806c02bbec00a053e47c000c0819ab1000c2480060872100014029db8002a08000a7080019904b9c5008a1b02e0003c080025796c638800638dc440030080eab30007dc829a0502d800f6027964009c08039eb007b5c855803c64c009c08000e9016a24803605bc900004080bce100a9688012b4ef4c000e059758005a27eb640022080013308001af045ed1000c080023900d638800c081b4070002a0800609f9ff300000c80ea08001bb1a6c40800c08001cf00d7e8803c62b7d000240a94e8000208013490aba4c8058050f64003001c704002a023a000032be8ebc00462b42b0001807ed2000ba080070902a7ec821e02a070042a05e3d400020803307002af88016081c5ad000084801a01b5680048080d0210072888022080058f45156c8006080004f1cbb28803c0800a6f214620800e08092ad0053748010,
  0x8004250065f0806608233c300017c808a0833fa70002b080240800ab501ceb8803a080215f055b8480660802b31002628801874ad0800067c731c000e56e150005203339c01d606d06003dc08311cb000108816a0800b3f05f474802a6edc80001c080298300b748805408052c9016e6080d208001b112c62480326ffa48003a0800083033cb4800c080116301e414804e08001613c35108048082ebd900012080bc08011d7002588801c125070000208000b3080011b02d705004208007610028a8804c08003d7880470801a08007510089448048c5c6bc003a7754e8002c01cb80002e7cfc2c001e052698003008966e90000488042020a0c05280803f7900057c81f86ba50400f008023ad0180fc807eb9650800080803c8500f99880b45ec37000480839c130000e0803a076e3c003801c7cc0016131190006208092870073248006080476f016600802e0e6dfc0032,
  0x80050300358881e60800a1300654c80c20e8a3800dc14efe0029a0800aa9054834803036aa7c0044482894003008387d300022c800408010a3004dc480480800455189c248032046f58001e099d6c005a08001e759b62880420558d4003c9c9c1c000a0c7f3800720969cc00560800fd930ac28801808000b309b768801047fb08002a0b637c003208080ab0003d0800a057f840062204658020a080179f002a7480483dd84c007608008e1006588800208406930000bc80420800ffd0033e080e43b7b98000c081991300014080e8080098f00c9f080120800a3154908480181e8cc4025e08000610c486082e4080274d00d0e8800c088aa8b0000808058d0e030002a08014b70013d4808c130594003c020b3c006c0268f400d60809bcb002f8880e448d9e001829fb264001660fbd0001408015c5031448800a0800fb500fb048062,
  0x800ae5005cdc806c0800c3129b91480241788fc0024021ce4005403012c002c0db2e40030aa47cc0012a3c4f0008202d8c400fe093be6b00001080163e3d3c009e08110bd00018880b42a3c40002e08038d7000b948048192594005008008bd00c56c81c007f01401f408071cb00046c801e06e29003f42a94c80002620b3c008a08b788f000050802a07ff0c005808014bd003174802a5ee888003c0caa40002a08080db006bac8068038a5c000a0285480024082a8390000c0803008fb51b00006080060a605c000e08cb7b500009880244cb4d0019e080a6ff001c3c8030082c5e100026c805208431ff000270807aa1bd6c0046081268b002d3080140801c33059158801c01b2d0000c044478004e08003df6d088480440709cc00fa08001fd0bbda080b608006ad01873c80120800eb93b4c50802a072244024a,
  0x8004191a3c40804401e9280042080002b06b8fc801c087eaed00006c801a620668003c1dd7300022a27e3c001a080224b00dfb8805a08005519edb848024078194002408016af010b9480460b38f8011a080230b123e3481160803e0f004f8880e40802c17001160809a0802263004fa481c245e5c80024084b5e9000060800e140d64009c2d23240100042a5c0018080e453004c7480c8025c6c00349fccfc00c608005d1311658800c0802e57004ec081a671a3bc001cab67ec0008abbd4c00040805f63000f6c803e1327d8007e080013d2f00bc804e7eebd00022137304009e163af002e89b1ec002203f3300018841c1700058080134f044940804a2db2640060cdef9400040380340032234980000a08006072b02fc80120800e87048cd880360800ec307aacc806008000c702097c807a1bacb80016,
  0x80d2a70004fc801c0806791000f3c8008080be75000db480180824d3f000d54804e0e9b6000760800e1d00261c801e08006d31ded28803e0800eb70085ac822607689000980932c00060080032b10c880822c08012af0c65b88356038854002e232c20004e080191b0166ec800c080071f00432c80320f42f8004c0801bbf00267080800805cd7004f90814a0805a3b001dd4807001d7cc000e08619ab00026080040805da3001cf8800c45024000c808000e908001b102d7d100480840b850002e081380832b690001d0803008004eb073630801e13fcc400485f6abc002e0df278002c143590002e08000fb27fccc806c03054c00e008058bd002704803a0800ad903031880a808058a300256880c008002a503f7c881fe08176cb0000b480720804d050035888054027f900182020d5c00060800013a8f980802a14ed8c0046081858700012080420800287085dac82960803fd30007d08096080010108001331181a50082,
  0x8000c508005cf01e0f100b4080059f035b3880782a0eb80008120e98005208024bb0547a4806c054ec400020802eb103e918800c080010d10b650801e0c64deb00000480640800f3100785481a0094dee700001c8252080166900111880a84a4a48009a0802c770018fc8024a5812400ae01b96000a40839ce500041881b40fecd001808b4970001801e48000440800397cebdc8800a0816e170001a480980eee5c002a0853a77000220802e100002b1fedd4806e080240b079e288036080ae2b002c54807c921eac000608018710f5bc8808c080290509d2e08040080266f0290a080200800125080028708bba1000a08008270038f4803008000890a2744805c080e9ef001d9c80160801c8102db88803e080033746d18c801e26c390007e8e810403d804a7c4021c08001df03c13480a0080011908001a3019285015208c9305000058800a0276fc006c080198100c6fc803c079b6c006c10374c00140801115001e448018,
  0x80023301f520800a1d87ac00180805c0b0005ac80f208018d10968a88184955b90004253e35c000615b160001a0808a19008d7c80345831340012c701a000020800fa30625b480a6080521b0005d08090080079f0074d080121308e400540808dad00450c80384628b401ec08015cd0011b4801212b6c80070066708005a080009d032d2480a813c02c01700801d7b0073c482469da87801c01f4d78002c04a45000580809751005fa080540800dff07ae988042081381d0002948036080002508001190d07b9004a08007553ae98c805e3746b8003e8fec3400060815fd7000d70801c080dd5f001008800660ed9c00420309a800a80ecf28002a0800b6513e96c814404cbb4010a0ceba800182d4d68001025bf48003008001c901afe8820c08002a1535760801c080003ba194d8803008004a30038e880ce08001c106614c80d208001eb08002f904a8d9004c,
  0x8046e500561c800e5a15a0003406a8a80078080353b0010f8817023726801b006f20802162978ec000c08028970ed7c480363ba0b8001c08435b9000360805a2e1ebc001e08005a7005f70800c080138101ce7880180800e350d4dd8802c080cf61003a308034080012501bf788038080005908001a504b0c9001208000950854b4800acc504003ec0c9e9802042241e0000c0403a80004032c4000080800239043c90802e32b614000c08004931182e480501a40dc003a08033a3004638804207ef9c001808054e902d114802408070270017f480260805323005f20809c083bb0d0000e880400800dab0098888012080014b08001a301098d0002208b80003c053a28000abaaee4003c3b3c04004808004cf0602dc8068080132d000c8c80b8082bdb100057c810a0805dc70005188222364c34050a08000e93cb5c0801e0801b4101ea24801019637400300807be90020348032,
  0x8016d91f69cc801e0b1d2800a8603e3800480808d2300656880460320dc004e222f000014089bd800b80a44a800609a645801b86fba9802a408019930091b08218504ec0011208004079e00648012a4ba58007a2f0584002208004b10264c0800608004eb00a614802c080af09004ad4801e27d2a0004c01ed38007e0806fbb000f3c801234b2e800ce080023306e0a48004180000b41460c801e2817d8000e0855e6b00002c80ee08004c140e750803e869abc00a808005d14fcb94802810000c7053994804e080094d122e688066080118300e0c4806e0803edb02201081440e7c08003c09139e3000010812c08029870218d884860801f4b003364804c0855a2f000174804a08008bf025420801c080da7d000438802a02d0540012080035908003cb01d97100140802d71062f48801c6a845000cc08012470d5708800c080107905c9a0801808000e500fd50804808000df0230a08012,
  0x8001a5080083300c52100a6080017b05d9e480c002e07402a074c9f4001e08412cd00004880920803b030171ec80180803e770009f4801c080676f006564801e0fb3d0008c07d9c8009c0804c67000e8081da080247d04c8f480de080151111e4308010077970004a22dd2c00360800ce50086f080d8890cc0013c080071f015d38800208000df0342d480120353e0003a0b3dcc000608198e90015608006084120f00003c805408012d1010d948050bdb85401481c86fc00240c8afc003c0cad34000e080003d08000e32f2821000a14fa8400420804e0b0130988032080112d0dfa4481360801ac9001e1882ac1a51a002c608005cf004f1c81140826ddf00023c80481a05f4000a080028100a0c8800e08015b502122480540498c4008808cb74005a1aafc0004a080010f08001610127ad000608005fb0057a0800608002ef00b0cc80227d9a3000320800c1100167c806a691e7800aa,
  0xeac3800ae0bc550300000482f2080f86500055881404f6a68002802d5e800081195b8004e0804f81012344802a080089b00c3c881860800581002e54828859f974000c935d1400a863976c0010083ce9f00066c8042080016701fc20808a1641240002092798003a080009708000bf01fb9d00060800139015fa88042031254001881459c00540800dab197124803e08001c1c1d95080760807f33013d348006082c7550004f8804237ca1c0036a4eff800da081153900038c806c080024102b71480ac08003d10096e4802a0802cef0029d080c21f8f7c00640801ce1002f3480e00806f4d005a7c80960805b67009958812c080014b0c9f808372adbc3c002208005d5070ba88002082d2e100071c80040800eb90528cc802c028ad4004049ed44003008000a7177f3c8020081001500012480583274a400f808730f10000d4806a0803b210013e08030080001d08001a316c801002a0d236c00e6,
  0x2b968002a080e3c900390c80860830b630001a8802e0805cd7001ddc80180800aa92ab0f4804a0800815696628804c22ec900024080358f0014588062097b02100001c8102080001d0cc1a080160800191279384801224eaf0000c0800b897f777880020c33e6b00000480640800853002acc806008000ad23a30c80360800859060300803208038d70005748064080f2ef0040148038080acf900033480280800083096a8c80180be7340008080c0d300437c802808059b1000684805a0801df504089080620800e75006af481200804c9300655c809a085569100022880fc0802afb000ba0818203cc9403a035f81402280801d7b00369c8026048a400006082ee2500005c801c0801367006aec80260800a57003f70803008091db006170803c0804b43005a388016080045d004bb480260802803007460801e04a6cc00640801d8900084c8006085fb6100021080140813c4300053880180ba4a8007258dd04000a080240b001c80804208479390000cc8092,
  0x800c411250c0803c080cf5500011880640800a9f016800804a0dc3240006334d2000160a3e9c013e1761780020400018001240cf7c001208003cb00a09080960802e97003884802e84409801520800dab00f364800c0813ad7002354803c080121f0dda4c80b402126c00a608016af19884082280815fc5001bf080a80800125113fa08468087bfb3000150801806f2a00002da43bc004608277eb0000908044246c980066055ef4000408872d7000084807e0ee7e8001a080030107849c801257abe0000c0804799022498804058afb800e608041ef0003bc8150080219700305c810208303070000e88022080010708001eb0c5d5501160800101036128802808012b9016a5880200800757021808801c08147650010e0802004aa20005a118d240624c34a0c001008007bb0473c4800ca31034003c0987b4002a232860002608000ef080014b124dd500160800061080020b056f290030,
  0x8009c70b4ef480061af388002c08020e7065d70824c4af0c8010eba611c008e0800c110f2f40801e080037708007610040a50014028c3c006a0e23380018080014b08005fb0131e9007813d898022a0b1a34021408401f300003c817408004c7031a9480242f424c001e6c798000500e22a0004808000bf01dab0800408000e501ba388006031f74005a08010a3042e2880506d445800701bc708000216e1cc003c02e54c001c0804c990008f480380800b650463cc81722a9000014425114800a8051888000208002230156748006080049d04eda8800c274c0000360801cb500577481c008043f90276e483364e9138001a08020690f178480c0057f7c00a22b0c30001c080003d056808808008006850d4ff88028028cf8000e088b64000608008bd10e50080520804fdb000e3480de021c60003608b1197000054806601b8280014,
  0xc635c00040821d9700018c810203363000140800f9501cd188190083810700007881ee080ddcf003a5480fa0801537021978805410b2d000e008001a508008e9008ab100de080335b00054480be0d85580036093a61b000024800e0806c5b005ab0806408005098572388020047188004008002570b368880840800a85589260803e10890400120802a6b00b2c0805e0828cc900015c804a094e4e9000010809a054c3c00621002e800460800b99002a6c8020c222ec004e15757000d00f5430014c08003d1003bd883c008020c30db998828e01dbfc003608033410005b0802e0838fbf00006c80080805bb101966c801c080061f004704803c143dcc002c0800f6701853c806408003d1003b1c804403653c001c0806c4008408002332b3efc801e1d2290000c125e6800d208006531ac754800e0801813001178806402bad0003208602c000c74b864003a080079f04b6008006,
  0x8001cd0800761009c910008048a0000226d4154000655fa700006518b74001808035bd01341c807a3d1080001c08005ab247ab88024080010d0b4c0080260a2f2c00602148bc0006053a580010080396b05a168819e080011902ef148006080357d000780802a080056503e43c80244a4294000e080f17b000188801208001fd06b47c802808011e723805c802a0800d2102be008096081c2a100008480060800a7b036018805008047b100fe688004080063d0037e0805a02a264002624356000525d198c001a1cf9e8000408003ad06bc40803007c560000208003f51810c480280c791400b4245f1c00ba080006108001fd03cc91026c2599b800a208156f50011e4801e084b199000118804608005990a2bac80122ac8b8000c52bb1000120b94540054161184011608054910002f881a24fefe400201b95a4002a0c2d40002408039410424b8801e,
  0xcc0c900002082ce8d0001e480340802b2702c01c806c0805a9d00230480441d248c002a175c10001604ae2c0050082ae1100016c800a08077590024308054080096b010a5880380801ebb03e6c8806c03a7800066990f14001808070790038b481080806f1f00142c828c0de75c03c808004630057d4803a1c9ff800084df67800160802e3707e7d4802c1bd3040076080af33007848802011f4380036080183729f10480180800eef0071ec80160807e9b00051080800a43f0000a023904001225e4c800a2058734002a08000fb181e0081760d0fc401e40257f400065bbfc00020080268f00af008004097548002447e2300098086349100008080301889e0000a08004a347322c801e025530003c484518006208021b3004f348636080d68500369880060a4d74014a0467c800c408009ad078f008020080064d4bdb408058,
  0x800af3026950805802c3400014080240500554880423e450c003c082d86500034c80640800b1500be44803c03dc8c00c80966bc002a0c276800160378e4002a14d7f8001e0823e2700018c80423a9788030608001370215c48176080e183001640800608011450db3ec809a080019900cd8080b00810e470001a0827c029068003405c340018c0832ea90001c8800c0b53b0001e080ae9b002b5c801e08002e30643988020080bd1d005be8802a0f78d4002e0800823003138802a08155e300024c80060ec2c8004a08011ab0011b480340806f6500306c800e0815a57000d1080420c250c0036080a7650001c080364add0c00ac08000670300b4804402b5c40462ce8a30038a6341240208080038f08007c90049d5000e1f5830004c347718001827c5580024080457d0261608008080452b000950802206c27c00060800151a6e300804208002bd8f48f48006,
  0x8000a704547480360801297015708801a7c7e34003422151400320d7b18004e0bd32c008e08000e90800233016531032a957b9402c0331a14005a083b1ad0005d8811808049450008588008a288d800280803b590217f88042080357b033e1c80aa3649a0012c0804ea101037881544700a0005c30ce38000c9be7f0003c7550c800784e45b800062e75cc000407f71c00266871a8002837237800b4037f50004808013ff08ec80805a08030bf00186c800630b340005408082b1002b6880aa9a26ac00421d66c006580800e2f45b8b0803008001510584d08020080371b011ed08064024ee800020cdfcc00462f2668001e1a17bc004204a358008408007e1004e9080086a9dc0003a0801d5300231c802c0836e3f000074808a49f2a000b4080325d02f788801c08001b702bbc0800c1ca1d8011c,
  0x8054d1025f748030175914006208003d7023ff0803c08012291fb4b881980a38c45000008839c080a82b000ef081c808dfa0500002081360803aa903fc0c801e080008b109008803e08003010308cc803c080281b08d64480ac080091d10c9748096080002b0d578080028e738c003a022fc8004202f9c4000235728000160259d4003008148630007bc80080800a130016f4805a0643d00046748dc400b6080142124bdc88022d31b44000608013870119b8801808010fd00ae188042593ae4004e081d49b0000d8823a080013700fe7c805c0806217001acc800a080817f004f38812202a5e400941296cc00420824f07000228805408001253d6d408128036490001c01e768000802ad780030080184300f1d8806408001bb67ef0080604d124000e008004c101028080169b768400f80801d870021f480723cba80006a05730c016a080103d0086d88090080013d03bbb88022,
  0x80b9b700055081544186380086091f65300001c809a125628000c08003f54cf590801e083425f0001a480aa6573e000661a0d7c0118228e6400da08000650800653040f11006408004cd33f01880de080050b01452c811008054190005fc8024b0f57c0004080260b00dcbc805404a91c00420800151080048b0117910038081c88300046080520802861017c048008333664005408010851a7de481003fa58401ec0b60f400620800043080031d046f79003008d5f8004c0890acd0000308056029e64002a0846a510002f0801e08010f303713c80b43124840046080f08f000600833008003a99175e081220801505005da4800609334a1000010800608009e301b184803a09ba90005c08009eb002d2880ac033b40000808003558867b08016083d9b50001d480060800a750570d88036093318300000c8098080a56d000de4801801d8840084c9007c00180802527002644801c2947a4004808066b5009b34803c,
  0x801a3f000bbc801c01eec4000808091c900028c802208000e50282f0801a08714830001e480101ee9940006080395b05d750800e21bc6c00462b0308005008104530036e8804c775290005a6e7c9c009e0eda0000c40803f41000c4882b22e5dbc005008018b300140c85f4874cfc00182653dc003a1e93a8003034939800240d0a40003008000ef0218a0801edc650c00080803565005294801c081b96500024c801a080152923bee8804608002511038848014081103b0023a480060805381003868805a08237e500062c802a566920002e0800aab05022c800c0deef4001e01c6b000362efd1c005608007b54c7368801808075890028488012079e04002e080008306310880f00841873000198801402e820021608190bb0005d481560800df30372b8801e0800059080023b033cf5003a080386f00c228801e478c8c002a0800cb9018258808008a7b7b0000b8806c,
  0x807993013560801e31ac7c005008023ad015f7c80c01b7d74006c03030406481cb53c0052080421f039468801428eb5000161ae4dc012c0801307052884801a03c268000a08002b3080032902ba1d000608024d7004c3880600ab978001e080006b08003e502619d003e09a4800010080151f0121e080aa01f5ec00ca083854900016880d2080017f0850d4803e0893b450000f8802a0332bc001e08030bf029698802e021e94001e080051103f5708026082846300007c80100804e17002b4480260b8958000ccd6be0000602676401724d391005540800a13012118805e080fe2f000144802a08001b100bbf8800e080074f00de4c801e0800c2f182260800a104bbc00421e80e8000808003ad468148803c1d42c00016080fae7000bf4803005e2fc0032082a23f0009d080d20805a2f007c8480ca0800d212413c8808c1e5000003a0596ac003e0801877010630802a,
  0x91c7c009608000ad0a94c880baba7934000c09adb71000014803a0b27e8000c0800be90050a080180802c57004b90807208009f7001c8c8036081762d000120804e08ceef700003c829c08bb4b100002c82ee0691100010080006758617080121459bc006608037a90011a0804408002390189b8800a0800c89099fe4803e0d44e8000a080366b0201b480c8080f5b10006c480be080474d00088881faa6048c01b003cf4c0010093fa4100000c8036080071301d3e8808c08001a3193f308082083d5d30000e480320809ea1000c6880524f4c34001808013ff00183c80980802a5f005a6480469d17780068379258010e2798fc01fe0818fdf00241081300800b990283508018080082700d140800c01e738004e04d28c00024104680036b74da40064425cdc006838f6b4013c07337400f20800fad01e848803408041f3002040800608003710f0024800e81a228001c,
  0x808357004fd480261d33c80012089b74d00002c801857beac002a0800025080002f0c89f100f401c3f802c608004690141d4827607ee3000be23e29c004a080016106476080520331ec00380b822c0072046ce8004203f28c0016083b711000048801e08010f100a0448008072434000a0801c45003d6881ec22080000784b3450001a083dafb0006148016879c9000205dda50001e19efa4004208006231a3cf0808444f36800be0803c9700819c80c0080d7ad00041480201b0844003c0fe41c007c0800eb9008b5c806608002b31d2ef080506e50f0014e080052f00708c80503baa6400e2080044f215070825abb98ac02f40800d8d01099480a60801e01017988803008012fd1325e8802615601c002808008214cded4801803e154000e08115cf0003a0802a2067dc001c33953400962c9aa80056080ed41005524824c,
  0x81e41300012080862617c400060805e39001c1880c40a92000032095744016eb629c00354081543f000188801232189c003a0801f4b160c80806007d1c000320758bc0040038b2c00780800f0700135c80067ddd20006008003973476a080300813b11000240801e0806caf0106a480361e0af80008231a180022074fdc00501c5cf40058054c6c009e08058bd005ac8808249a28c02940800af13afa34804e0800683023d9080020ada5c0018221f6c003a06d638001e04a88c00122d5a78005cc3835000840810c1f000128811e080497300b34c82be08000491ef630808021b830001c080282100c34880182a706800240800185015840803e4cb92c008a03937000180dd0800060079e40004008015370d074080240801d0900fc1880c008000d308001150641b90086552b4400181d8964007c,
  0x499ec00060845b51000468800c08060bb00672080a408090e9000958804e2eee3c00306d522c000c0dcfe4006c0409ac01a408002e73d744481544f98540032c866a8000a080337901953c8068080307902028483b408012b50020a480e4952234008201ef0000120801ee302bbe480183d298400082637d4001805e234002e086483d0000f0804e080089f0130bc80b61ba508003a0834a8900005480c8081563d00081480400800f470073bc80020800f7f00268081020eb864002e0802acd0274e080060810540060d604ac00b63bd4a801cc08012230ede1084e20801f9d0007f4804e080032b28dc508058080b15b00ad40801a1194f4004cb9283c00480806c0500027c80440807c3700157c801810001bb0140cc801808091330010e4804c88bfb4009c1078a4006c08298490002f4800c080ac15005c9480121000011d9be28801801ef480024,
  0xcad7000201d7bf000240800529006ec8807c0801297064cb08266080083302853480ea081c8df0000b0826a2d1694001201cb08002e080e97b0004a4800e492b6000520800f7f0093e4802a0800ddb008dd8804e0802e0300783c8072080045500892880180802ccf03aff880180800cf10503588026c2ff7400160899d0012e08000b3125efc805a08090410034c0814a0219040036074fc0001608020c3004c2c804808013d5034164808a0476d000080802f57000560805a09ad8c0070080009708001d308073d00120e9aa8002a0800e173dd31c804a2a85c0044214bf8c001811cc94002a251d1800da080438d0017a480180802ae30039ac817e0fed18002408008bd030cf08030184ef000060807e6100e0f4800e08006bb006f088084080018507a080805204c70400240802ed308f0f480ae78fc78006c08000d389a120803e0b653c003408000b389dccc815c,
  0x8085b7000b2c85d408000f10800161047395001ac728a8026208016eb000abc80860800a67062498800a730584001404de0c001c080a43b0086c4802c0ce5503000004801e080017501a2a080760801f5100bdb48012020df000981236e0002e08001cf0800469026c4d00321206a0001608a4d290000b4806e08038b700a9d8802215312c000e0814e090005f880ba0804025030db48042080004f02d28080940800cb305d498800c58d7c0003c0f0e8800186c53580018318e28003c0801697249cf0800e0802a4f008024801208041ef0007d0802807c1a0001e05580c00300a8225f00000c8002080026500a640800a0b6f1c002c0804c670051dc80104d1a5c00025779f000120800c310036c48030080177713ddf480e2024df8008c17b57001bc02ec88017e08005e76953ac8044020f2c002e02ca48000e08004931adb2c800a0860037000048803e3c0604008e,
  0x800e210ed040804c080c3b5005238805044849801e6aa380404ba08013df0c9018802c080713300ed508162042b14003c08250400060851c800400800d55326e6880060800c89008424800608008cb513330802a0801ecb00537c80060927aab0000308002080143b01967c8018080ebc1002b9c801e06e440007e0800d8500292c800a08005a7033450800ea03634006408019810377dc803608001510292e0802015662001cc08004630036d88120088225500004882a0b30da802d224073c02aa080035b089bb080060d758c000e0800bdd435ad880284a3a48001a18d15c003a03b8b0001a0d7c2c00420803c1f04c0b88016080021d065a248050112ba40058080181d03cdd480620778e8001808015831e7ee8801e080229f00133c80d8255e2400a0113ed4001e0800b932042a080386c23500060080264b096050800a0800df3001b6c808608014e31fb610807e,
  0x38b5800c0249248003c0816ba9000260809c08036530094b880ea1d88d402c8080005903947481ca069bf0018483f658000e10001510d65d4804648cfc0011408002cf02b81880e4080c3e3000270802a1091f4003008015c500e4248068080d12d003274800a080063d00fdf8801a5f941c0006080bab5003c08801e080010f0800397024add007808043a90109048036407d2000062da5ac00180fc7540070db94bc008a04509002e84a2aa002d60806f0d001fbc812803b31400280800dfd1798d48074066a6c001e019e1000300428f0008e946ca400081ee5fc006608033f1002e18807608024f70127ec80020804f81004d08800c17c2f0001610000494707e48090c05ab4000201c8400004085d1c1000138801a1cecec001c080006705735480c06fdd1c01b04603440002080023900f998803608023dd0045dc801e,
  0x4bb1c00ec0801c1900a3fc808e080116f084f908012085691500003c80680802a890008ec800a8302c80026080483100045480e408000ef080041901061d0016080359b00c2e88092cd0274002e26a1f8001e0800e35003654801e08054df0003f0802c0800f0708a328800c0452e00082080187706cb4c800808005110145f480160835ca70005a08062c6010c007e7c76600060080048100776080beccdcec01c2035520000c768348015c0805ba300d4d0803cdd7f4802660804d8300079c801e0802c0f016c7080a816f100000a6758dc015008024cd0031a4821608069c1000ba0804808008830b439080740800737008bd880480873705000148800c08003d700d6008024080024b2a7858802808002abbc68f880080800da30021c8804008099af000318807e2122ec0014d4519c00dc0d2ccc00186fddac005008036c00420801ab9101a38802408002ef52162080101cc1400014,
  0x2206d4004a080065b08007cf002841009c0b229800186fb34800581c414800020748ac000a08018e516aa90818c824ce803a847bb78011c080e351001190810608018fd032c9481b008062ad000a2c808c03553c002a22877800100ccc18002c2d3e20000a09e184001a08148d3000208803009bf101000008802401ae300036080083f129ac4801004beac0014080c301002b24806023baa4005408574f3000254805e08000a70212b8811008001fd0e1488805e080187f00174c80560800469006a908028080004f08004cd034801002014dc4000fc0800185022e28807c0803b1b017a90800c0801d3f0016f880360b1fb4007806db9c00860800ae70fafd08048080895100154083609de7000028081c8bf00009082940800eef06d4588024080064d7c1640804436ccc800368edbfc001206cef800349a9ec0000c080102b0083e8805a3b85b40078,
  0x3e690006a02e7c4004203c7f8005abeb48c00860803d3700fc38801018e3b8004408000bf08001d30519110018080128f02812082ee1e4c0c0124083111d00045c80ba0804db1000e888086081f86700040c815a080076114bf68803c080188f06cb10800c08085a9001b4880080801c8d0174588012079714002a08028df0009b0803a1641fc001a080075700d298801e080319f025c7c8054080e2c90006448048080021d03ba4c827a01e4e000ae66989400145742bc00be08063050004e0806608001610f03fc81ce080031300892880aa0806ae7005504806008001670a48fc80060341f8002e483b04001408d1695000014803408005270a8474800808100c30001048004028c1400500800b89001f2480760804717019e48802a09cc2403006e469c005a166740001a98dafc0036096e047000020800608037ab00187c804608006df0e17388002081459d0002e480122939e00046,
  0x803497011ab4809629a8b800d481aee00042080ca09000f1480640809ab70004ec8036080006b88def88012080005992c57480d208002ef8465a081980801a9300e1f081f208372b900045c82de79703001e60801f91000bb4801e585b98000a0802f41082c1480e0080020b080025f06794d00120816a8900055080467bac8c0036299268007409c31000340849dfb0000a880023acbc40064077d9c001a13f628000c080079d001f10808a0800083350e6c802a080074f366f388006080e423004cdc800a6611e80050562348001608002f5024c848008116adc001673c9e000a489d7e8016c0805b790045c081620801b05000c9c838ca4699c014e55ef480012085314005008174370002fc800a0372f0004e17cc94004a0632c0003c08fc457000038808808015bb0074b8806808066890086c8803601bd7c000c01afcc001c17d4bc006e,
  0x80103901989c80f218ebf001a208021b5007cbc803808005e717f25480160800283b968b0800c0820a250000d8800608010e7001ee480249ff3fc009e01c1f8002a08034e1027e6c802e081c901000f78800801b0b800160f23640014236d740004080205f005afc80e4080491900081c80240817f21000444800c08000a308001511af07d00200bedbc003a01d79000964e242400c006243c00200524fc028005499c02ea0802405000af0835a0716cc00540c26227000004801606e6280014080375d000a60804c0b3e98002c18a9100030080b9f90029b08016081104d0035c4806e084449b000068803a0e5f5c00da080e61d0006e0800a080008b01a784802a6be368004e0373d4001e4c2a20004e08d834001a2eaab0000a08001c9067ca4800608001af33e55080080dc720000408022250db5288014080022d02081080640cdc38005a,
  0xf6c3000300866b95000030803206347c003c02f7d40006080adf5000c3880226138cc00020803a31002e608058083b7170001b0801413dc78002a08674390000ec801808149e90003dc80f4308184009843a4bc04720800d79021978801e08004a905ee6c80081b3b2c002a080a5df004148807e0801f850054d480181e0b4400582aecac001208353030000a88006080b27b00018c801802274c003c08008dd1812cc843a08000f11e0640809a080038b016d9480246958d400021c1d400006080031d00b9cc802a0800355006fe0802a0801b911ec2a4802e153b70007a0805803010e8c801c08005ab033e34808c34447c001e08001df032570800a07a91c003808d8d2d00007c80580895c33000054803c0faf74004e0811cf5000168804e08019510111b48014080b2c700140c8070413dcc003004b00c00e0080093565eb64826a08004bd0036108336086b2e100014c8118,
  0x21303000aa080013d06ed14811808000fb0499a4800c52748400140f535c00300800a9f0284b48262092b755000018817608002cf0d2de4801c098454003c0802b2700369c800211abc8004e081c00100166c8048080022d058e8c82aa0642780218080006b0c5fa8801c126e4000560ee7bc001804c02400100814ea500018c80242000003613884803c080b1110001a4808408017b9006624804210db98007808006a101f968803e0808ab5004a24801273b35800240806f4d0010a08030983cc000340800d870747d880540800a9300189081740800b8d9286c880620800d6902b234801808062950090bc805a098b60003008013f90042408118080f455001b3080e02b5c1000be080032b047bd480bc0800551b2a0cc80d0080bbcf0022ec81680c7ca4000e080010f08002570b8bb1009c0803feb025418801e020044001c06900c00a2080566b0005a0808004b9e00154259db80024,
  0x8011a10146ac80020495a0006c2fbb98003c14b1900060c2c4b001bc08003350de068803007b9f8004e0d34fc002208066e300040880060800a3d0054e480f004fb540002038428007635871c00320859fd5000038806436237000240834ce100004880300823d4f0001c8800c08000c1080033d04749100060800e350957cc800c079a34001e0819f75000090805a08019cf133e84802a08fc13f000018802c5e7350034815a6400108055c1000be071db4002a08006d907c620806808005c9002cf08054080469d00054883960805aa1002314802a08004810a78b8801608169a50000fc80123e1b58000c0800455009780807e0800fa708e224801214ac60004a080a6ab00281c8268086b3170001d480022031b80078084625f00039880400801183017d48801a083059f00044c808211049000a20801df9002e8c80c00806d0f00162c80120c24d8004808030850079f88054,
  0x3ed0300012080009509f09c80360800107026400817a08001a3080031d0253d50062a2ff08002a22321c00120800fd930be7080400803c35001e9080722046cc002c043ab4007001ca64022e08006df03baa8803222de3c07180e22b4004820bb24001408051f5001d748054080241909970c801c9ea6cc00320802aeb001a38803a0314ac000c080021d1d22e4805c08034bb000e5c8006bcc348000a08085d50004ec801808000d317178c80740800f290010f480040800305140124800e08002093d4bd88018080993b00eab8802e23f0c40024080038f00615c800e0834580006592ea4001c08000a71673ac80507b0ddc003c04d644002a40c9580054599c6000108853c0008605e3f4001808000b3be81b4800a080083352b030806e08204890000a48156299228049c08008f50042f0802c05a2180018080010d1fc5f8803c03f1d00046,
  0x8000c50800251074881001a0800e4b0083a4802a038d08002431e3d000780d84c0003c3cd898000a080055db6ab04802c0f881c0034080244301185c806c06aa1c043e0298200218139df000964f91e4000a0804a8f017eb08072369d440024cabec4001a0800241426490805a072ca400160802be703a470803008201230002d08068020a40003a0edaec005c08015650020fc80120a588530000108034080068500364880440fe5000276236f84003a08043cf003de08080080122b00ae20805a200c1406601acda4002a080b82b0092c880960824faf0008bc80160800949014e80801e08002e71327a48014081d72f0011fc80760858abf000090802a0800af3002964804e2c9dc0009c0801741036978800629a5640018080015b01a4e48002035e5800221bae3c00240837db90000b48062066928002a082715d00097480c008292e10000c4800a,
  0x802a4f03263480442fa46c005a2154b8006a0816af9001ee4807e08005276a7478801242adf400600800f25060a7483240806e77007e8480120800611274cc8802c080a83700067081200807d770001d0801208011a10051f480120331e800a00812ec9000b88801808007ed00922880200806f61000608802405113000840814aa900173880a292d034008808001b70800335014b2d011a08030ef01800080ba8ab28c006e08006850ca970808e08043a901020c800808002330507dc8024080201d037f9c80781e8e8400d203204800242f576000340586c8002608012370028dc803c080040902c4d4802808005fb07d67c803608092800b00807d33016b9885b8650858000408011c300d56080ae0800053080043f09b4cd00560803e63000ae8802208003fb00498c804e080009708000d3055669001e080135716efcc802608001fd015a30804008001df0105f0810204c55401ee022eb0001808036e3013220800a1bd3740006,
  0x80153d05274080380800b7b8548f0801ec2f5c4001e044ea800940808369001110803803544000100d3860004e0800241079a9480240807e710029dc810a0803a6d00f668802808000b5080015d0ddce9006c02550000724d99ac00c8059b9c01f203e78801a2080765500045c806608001390372a880a40e1c50000608001eb0c5044800a080e837004dd0805c7be858001202428400340800649c834fc80b008082430039a480420809f2f000718802208000356a781480861ad9b8004e0813751000424806c349da4039a08004d500c21080080800cf1007600804642decc0066080038b03d15880080fb7280016101814009009bc12700000c805608062db00172080220249cc00ce08003d1005140800408004630723488008705ad8001e0232b4002a11e268039c0589a00100294720008cba8d880004080548f000fc0803c08105830009188042,
  0x8002a500e93c8028080011b2fa8ac8038d1278c005e0804bad000378802407095000548c140800063ca8540018144b1c01105c8b9403a81dacf400d202e1a801380800b990571a8802e0800c83001254800639e160003808005d10441b0804608190f30000b4801208003b30c2e80806604ffec00e0080368b006b0c800a859e60001808000e308001e7019b3100920d17bc00420813c9300089880160807b8b00330c807801c284003808001fd0bc83c800ab292780014085119f0000408024080b32700404882700810811000da8801e08019ed000cec804c0266ac00060796f8000c08009e300d260804201a5440054080094f07ce54805c08e763d00002c801c02bac400de0804b13028c6881ac0803e23001cf0812c07a2b800428134dc0124c30d5c00bc05a46400f40810f730037a48050021a2400343b9694004204d7600090,
  0x801ca3000b30801e0800cfb00e42c80f602bda800d208344e300037c80a008000fb17816480ae083ba5900004880420802ce104f19480aa18d070019e080061fdc995480643624cc052808079a301407c804e08039cd002580800e0813ed30000ec80460803659000558801208000f152b8dc8030080c7e10005dc803208002a5132ef08036080aa3b0002cc814a093cd000040800095052f388006c354e4001a9e53180048080024b08005150092a9001c01da60000208001bb361954800c0597740042080008b0283c080900306a001da080050901a0d482aa01e528009045c6780080102ff800eedc01f401704ea48400a208008ef1338c880521160dc0002bd4e5000a6080036d06a98c806e808018001e080205102038c80045d1ecc00125163c0000608044530004a480020801ee30280f0809001d53000f602586401120828e05000480801a71014c000c,
  0x810523000dbc801a022dd8000c0802c170115d0807c06a72801320722f401c2082dccd0004b0805c02c8880012080080500661c80ac080003b1d7b348044080067f03dd74812c6f80ec00ca0801c7304d9e880ba08000e5080025702ef1500f008063c10016d48126080041b005ef88032080dea100031c801603544801e8080157f08fc18800c0800047065bf0801201c10c001c0802923040bb4802c080041901bb74803c2a23b4004608e42ef000018804a0800c410a91d48084080015b029f2c804635b650005a1211dc00c813570400a2080577d003d4883280804045002328827e080099b0018d480220800a673582188096033a44011a0801df900544881020800971003c6c80080dc67c0072080c70d004e4080b2080015d088ddc801e08003a19490e08042080d013007c5c803808003d700d3dc8030733564004e0800fb509bff0800408342df0003a88036c68574002001d68c004008001cf00804c8026,
  0x265740014226d3c003a3347b800200cc60800120827b2900016c801009ccbdf00000c802c20a1b4004608004d56b8e0080020703840022080089b04a988807208001b111af24801a021920000c01f1080162103364014e0f1c68004895ab28001408012bf0e3d50801208008f5041f84800408008bf001fd4804408003d1003e44805a0805d4f01f79883ba08010bb1e5fbc81f2080002508001bb3f4bb1003a5dd55400784e654c00020e76e800280808c53001de8802a0806f790031bc8018080666100141c80600801b7f00554480243b77d400660815703002be0807ac49c34029207d9b8004401a9000030032a20006008086a5001420802e082aab500056480140a24f8f000014805e08014450623a080080530b00006081fe850000f4805216602000181424d000a8063ea0002a0f3684013a08016bd1f5628811829aa380036,
  0x80007f089424803608000c108001a301cf81000c580db80072064b24000812592c000608000ad014a68802a08012b30018c480220751b0003008019810b8ef080200ac130005a080396b02521480460800a31049fb081460800e7112f0ac801e0807ded00020880a20840cb7000044826401b934003a081d18b00013881820801fb50038d4812c080083300b1d48046081f8fd0008408042080016f014fac801202bf68004e080568900288c80860800ffd001eb081d2080125f02df3c808002323c008e0800239b4b3108030091130b00003080140c9968004008004c1005268802007c3d8001e0806a8d00061c801c086b22d00018c8012521f700032080030500d5ac8096080035b0fa640811208134350015fc8054080763d00381c809008111df001f148050080188f14ffe4805808e049700003c802a4bb9100098080012508fc8080280800101014c1081a40ae46804a4138a200116b9819c001e8ddc18009a,
  0x24ee68001e0800f250180848008080f18d00029c80160481b0004a02f3d400165bc2f0000803de40003c03b2480054080035503eae0803c039688007e0b12e4003c406e340022212d90010402b1c802ec0800d550c9090809e02c7440220081589300011480020862285000070806c0803a6300932881e6be892c00de080169f017570800c035c3800460805cbf00be2c80440800241007594802214d6c0000608004c107fc748080b3fb3400ca0800b230187e080360804e1d004764800e080329f0008388022021594001e1456c80020083bc2d000068809a080006708002b30c2215000c0800065054984815e080010d0194b082b086ffd00282081905100155481560800e570035408192080022300de848056670930004802a860006008012410183e08006107794003087f46c003c0800e8f034804807e022b4000600800e3b3c6a00800a,
  0x8004a9050c8080960804d1b0003d4804805633c00ac080cec9000144810408027c1000c5c803a080655700e6d081829220940016080010105c9408018080064d0353d0802608058b5002a2c809c544ed4001608000ef080010d0f8521006c081ba2500097880020580fc001c0a725c0038080a0fd0003c480189c987400fc080ae61005b5483d214065003b8080002f2c6820800c09865cb00001880120807703006414801841b884005608caef1000028800cad01d0003a0801b2f003e1c808408154d500339c8032097ad2b0000108102085a48100017c80ee080060d00bd3080380800047080037313bd41004608306c1000084802603cb080006080006b06037c801608001370e6190801802868000302f8fe0007a1c516c0090080157d06fa9481c81ad9ec0148080021d0a3cec82c40800aed0304448014080025f047284811803c21c008a2000007b4bf88c18608043eb00aac4807808001cd0d76c48086081db6f0019d08034,
  0x80394d0072f882b8080059f1e2e18802820faa80012c2316c007a08044a100b9f0801e3da39c00cc853ef40102080136900d378802e06ea9c005a034308000c70a2b0003208078c009409583cf00000c8054049914003244ee3800be02a984002a08001df07b2b880120816abf00084c802408021410036fc80060803c17032a30805a08041150003e4801e0807019000240804e01a0c4004ed2a0c802940800b8900ea60801801bc3000325cd044007634bd20006e08000a70800139026255000608029c3001058808823032801ee20d64c002e0800abd1d82f080060824ac9000564806e6b3f7800a86a75a8000401f410005006cdf000420894c5100004c807c0800cf702de34823c0806c970120748040080016f126a14800e080076d014a40800a0800c2f00c9b480061c42e000720820a4002a3c817800620801ac90020b48012,
  0x80012505767c824408fabbb000024801a0802275004f40804c478a88001805761800140d66d00040650670015611a06c00b608020510009588030466928005a0fe25400160804f0900ca6880060810f1b00393c8036080003b080009dcb460100b40800b290088f8800c0800cb90a8d8080420809f8f000474805a08001d30512e880da0800281011834800c0824481000d0c807808001c90b12ec801c0803db5002a84801a14cf20003c237a48007c70b450000e0538c400e40251d40070020c3400420807967000768806e05ffa4009008014cb00827c81680801391111cec840e0801a690fcf808022080077304a85c801a1a52e800040800b9341160080060a169400022726b0003a0801597001af4800c080023901cbb4801e077f280020,
]

theorem S0 : RSFrame.seg 52999941000000 52999941997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110451044510411154515514415515045545441451551455514554515551455545455554551554550514555555554155450511411115514455555151555515455455150554515445555545555550455514555454555455451555545555515554455455555455515415555555515555555555555555555555555555555555555555555555555555555551551555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999940991808 0x0 D0 7686 = true := by decide +kernel

theorem F : RSFrame.finOK 52999941000000 52999942000000 52999941997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110451044510411154515514415515045545441451551455514554515551455545455554551554550514555555554155450511411115514455555151555515455455150554515445555545555550455514555454555455451555545555515554455455555455515415555555515555555555555555555555555555555555555555555555555555555551551555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999941 * 1000000 ≤ n → n < 52999942 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999941000000 52999940991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999941 <= b) (hhi : b < 52999942) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999941 52999942 RSData.cov b hb hlo hhi
