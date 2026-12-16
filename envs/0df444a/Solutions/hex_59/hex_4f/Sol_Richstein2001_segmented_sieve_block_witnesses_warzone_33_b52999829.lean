-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999829
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:50.932626+00:00
-- url     : https://prove2.me/submissions/14b6fed4-5710-4023-a19a-f190ee4f6afa

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999829. Every even n in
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
  0x80749b0165f88046080161900774c80660fa470002608005931cafd48082080018d088fe08018080296900b7308012080137b131a0c80060cb5800060080065b0087c0802c7b263800ca080150b008214803c1918ec0012022188002a080007101fd4c801208165470000c0802a084d9a10000b48032124dc80036080cdbb002aec80a81141040354080059534ad2c84f60de7c8006c3230a000e408001b700c468803208004a9015dc4800a01ffe0000c10000350a65a880140874a7f00002080060807b4f00196c801008fa3c001e0804c330055f8803039baa8001491d3b000f00857a4300007080460807e4100dcd4800c33285c00123049f8000812ac2800120d5c7c00040800209007fd48014bf162c00100800cfb528a2c80240315e400360800fef1372b0801808028db001ce080740222f8001e08028bb0006dc8088d76e74002c01fbf4162e,
  0x272f7c00260800059086b10803c08007610021c8806603721c005a080160902cb7880123404b4000a08003fb017d008014584df8002403a4f0006a080051b009bdc818e08028d5002f6081f6080aa35000f3c80180f93b4005608013070030e880040800805012510801aa8307c01480801f67007f5c8020080036d49d6bc801e080026b286810800c08026f50090988100173d48015e06fc94013c08e3d8b000024815208004a9198920800a0a0a1c008408084770002c480cc08002f914c334808c080283104a8248006531f280010080098f032e38800801f5e8001602b3a4006808057010058c480240427840034080512300defc800c08006492ab5748074086320b000244801608a4c110000c08060080063d00630083206fbfc002dc43d708003c094d90021c2c04e800ac111f00000c0aad180012080022d0c4f5c806e0800f4d001528801c2a89100014,
  0x1537b800640804b6d01f9508170080397d0049d08010aadab0002470e1f8008a08019970259d4800c0803a6d004ca4802008000358c7de4805a08057770056c8806a0800c73003b64805408080bd0062c480128297b8013a080aca90011cc804c080011914024480fc7ce84c00560d5308002808008ad09b71880c24818ec0064029c9400b008000df01907c808e080006712b88081806c5b8000e0080011b0734c0802408069df01d138801e081dc510006ac80420463e800821410cc035c8da43c011808005653e49b480540802cdb00f6e4804a0382100006082faf70003c48028080002b080006d19a4cd003c08098c9001314801a080005914f848805208000bf080011902447500142073f40096080078d30b230800a6278f40074091f3400240bacbc00460801aad0147c0809c08022b7001158808008a4d25000038800c121790004e059fe4000c08bfbbd000014800c0286340094,
  0x505218001208001c13325d48014082b80b00024480c08a074c04d8060aec001208003fb0651a8804a06f2bc00c401f37400180815f9100039c80181fc2cc002a0801a050208c8805c22390000520803347000804804a474b0800240814db50003808010080017b0302a083209678a0005e5b5684002c0ff2ec001e2c03900018100009d660ce080827dbd1c002408017b300c75c80aa0800773d8dd00804c10837800128993ac03808066ec00100800e2701df94802c27560c00fa080045d903d0880660800b1100765c801828c50c00560813b6d000230803a4c5c6c000c04af4c000208011c30200e0802e08002a500cd5c809208001a30090e0801008004ff006900808c080022d00d778800408003d7080057700c1e1008002126000dc08f818900001882000802da90017c880900837bb900018883a208068ef00772c804208915d30000408088275d30008c,
  0x8000ef011eb0801a02c734004008025f7007194800c083675700021c802c53818400c6130ca00070c5dfc0000e0800d6900b254800ac03c90002408e165b0000488012064f5c0060080047f00e5bc803eddafb8002a2edd2c004801c454007e08228550002a8800a0800679d893fc804808015d700681c8098b1a5f400780808f2d004b34800a0814ad30009f0808a080010f027e94803e043a20001208000d32e18248826080078b6a78b0802c029c68001c0800d8b013ce0802a08522c10000e480020811c3f00017880222ec6d40050080127305c8ac8052080a3e10012c0801808000491ec6f0802c328b98010618bfdc003008001e7060e7c800619efc0003801a090005a0802e33077614803c06584c000c404cbc004e0804ed101829080160802fcf00f624803208001c907dba0801c080b8130058988014401c800012ac847c0084080092b83d7f48016,
  0x8097d3002d3c80201258b4000a080014b095e80801408002690122a880765d779400300800751007434802a0f52f80012080181d01356c802007aa44001808230350000c4801208e60000dc0800d69127308800c01acd0021c020fb8023608f371500001483c40514d4024808052bb000cf4806008018a700211c80180801bd102fd4c800c08089510008d4801c080085f007fd4800e08002cf023d38800c08000b5102e00802201c04400542036ac004e08014a1038bf880140806bef000cd08034438738001e08001b10441b48062080020901aba8803c080001f13993080161eda7c003c0a1999700000c802a080014b1a5f388012023c04003e0b59d80028094a9f700001880060800e8f1d5b3c803c0801f850015cc803601def8003208008e900aa9c80540802a830c6794805a274cb8007c470b2000625b82a40886451b30003008000a302da50801209819c001e,
  0x8001df0cf7608148568e300072084daaf0000fc813201d7a800240ad1c000740878233000028802a0b8bbc000a0ee05000660803c530536ac804ab0f330028608008e106647480a408003d10128ec80220804a5700067880d2d5030c00b0080036d86648c80cc1a6dbc014aba0ed801ec0265f0003c3f30e8000408001e708002a5020cd1003c2800007216d38801a086fffb00010c809c080710501d7f480ae08020a10009508004080061f0316f8802402cbe0006008011ab084c6080de080210d003a14804238b4a00006080013301ec9c8024080263f02916c803c08013451b7fec801ed6f12800440840e8f00031081ce0908bc021608002dd0b23e8802808011c303f0a880bc04d5c000582991900078084e04f0001e080020351ac006c08000fb4e005c803a129ed00018080189b07c86080e40253c800180800665004cc8804a08005950122548088618d4400d8,
  0x800fd302330080a60800b9b317a5482f608019ed0f6d488204080919d000ac082c40805c7d00a568802801abc800301e5e38004e080615b00041480320700b800a2afb70c000c0807e9b0002b480300801eef0ed2248034080026b0bcc7c801222d94000542d2748000e029ac40010069b64010209fb28900001880660544ec000e25a230006622c9b4011208000e501e180803808003470252b080702cb71002dc084089d000048803c0807c73000600816258eb1c01040450a4000a080060713a82080d2aeb3c400020801c131f0dd880e445e99000240800a6300d388803008014d500294880f611537c0022080150500640880080591280022080103d0e1b648008080f3d70009f48010088a21b00008480b0080013708001750173150006301fd800ac0801e9500117080a80808ee70003c080e00804fd9012c80802e0383c4004a15e7700096dded9c0042,
  0x2a927000320803f9100597482bc08000c51cdcac80c0072654003c0a21bc002006d78400a0080325902121c80860800b23008230839c0801acf00d648802410a8300168080055d0a7c808004083e31b000468801e080102557558c8024320d9c000609c0d800260800c5b04c88c80101a53140018093e1c006c08006070062ac808008009ef1e15148064080018d039f9c804a62d4b8002a0806d3900121c81a2080067f07ae808044126268013008033ad0343f88312500c1c0030024f0c000c0800b2d4e609c80323cee4800a209250c02562cab2800b4a413c0003e0800a1f006ee480062c3368000a09ef7c00740805363000484805408024df001214806a15c9c0000e08003a1006fd4800608032e9011a3880581a4f18002a0801af30990cc801e0c0a38004e0809991000b94801e080f4ed001b0080fc01e4080038081d69900020880cc,
  0x8130b700059c804c080003b080018505177500480a574400180807d390093548012109db8001a0801981000a4c802808002d701d58c80200806227000ab48018556da4001808018431c639c800a080224f12dad080060801ad5006f0c8012085f06f000060801a080260b041a1c80600800a67001d0c80402f981400060b706000720800a1f2ddb5480380800115066dfc80060800c9500adc0817408007090a6b3881fe030bfc03d208000e928aa2881f2080076d15715c809a08001332d3f60802a0f4e9c0044024f9400160801297002658808a08004a300d5b48044083704500008c800a07762800ae0d50b40018080044500c9fc803c080068500ea6c80360800407023508803e0719a400280817d110005ac8080081bc3500038c8060406f94007059ca54003008011d700153c8006080191b000f608056080a3fd00224c802806ee7400660800b891f9c688014cda810011a085dd6700021480647193040042,
  0xf3e1c000e127120001c080112d02e758805a03abcc016a05062000284d05b0001a246134007008027530bf8a480a2042ac8002608011d12200dc802a08192b30007d8805e0494040002080107b0735288012080044f01d0448018080303b093284804605251800502a3878004e32295400dc2729dc00503fe7ec00be12c528063e0806b270032bc802a418ef8006c080244300ef8080160800bdd0196a480180a46a4b00000c80140b47dc004008002cf01ef84802408000c50a488c80447a94bc00a6080064d0275a080420800611017f7c80140658dc01440584cc00062fae200024080028d00b248803a08000fb074eec807e019f38002403b2e0004a08009d91e275c806c2ba434001608010c10962288018c61a5800ba08082b5002f34801a0974f0014205c15404920821c530000d880a801d268025a,
  0xd25628004408013af00da508048087d6a10000208010a80480003608033f1004eb4808c080055701c12c8004080807700456c80ae0804ad50102a880080804bf1000b1880220801ec5008a6c8060941a9c004808003e5012b1c806e08054e90035d885c403df70002a08020290008d480280800745514b5481020800abd0434588006080051b003ccc810403c0f400280805347002a0c8030081018700372c8008080091d001cac805e063618004206a374003002fa2400f20803991000730805408137e3000128804223ae9c00b8080161b06bdcc8032080009701f150c0106027f00018080078b0186c0801e086622d0001bc805408024d9002b2c802c8c6174000a01bab00002439d2c00220800713011e98802a086227b00003c803608ab2801c8481458006c01c08000780802921004d70809046a130036e0800065048f948154080141b001b6c80021ff02800300801feb0e1b188046,
  0x1befd8015408003970043e0800c08000f108001a501390900689137d800062b1cd4001e43ceb0003c0800b1123e0b8800608200470000dc800a080ad3f0004388008080018d080029301ebf90034080004f090ba0808008001857e2960817208009232f469c8006621b70001408001d30800251008be9002e080685901836c80987b026c00160afb30003608001992df7d4804208006fb342a20806e80615c007e8f91e8001c08004190102308014081c631001348820e02d20402d0081bf2f0009cc8024078bf4001e08014bd00aa288030080136d00e23880560800f17006d0c8006100003d0b81508108080076108920080180804229054af0816c2299680102080109305580c80140648ac006608000b302500081900800a31002fa0812c080013301660880da60a9b400c008005ad0138c4807e0816769002398809001f9a801020d83ec01e408003053b1e7c80240800191128f04801808035ef00c144801a0f3ac00004,
  0x8654e5000120800e0800d81011644801208004a305e06080120395540004080076d005a24801a08015bb003f40807801f01000640486180146080169f001b2c80d20812cf70003288024081007300113081d836bd6000084353500232075e4c004e080183702f67080620801025003dfc8096096760002456ad58003aa2384c00da08026ef015e508040080448300189080540810159000828800e08147bf00040480340801e4f0010148116183268019c3914a002e8080096b3549f0804ac15fbc003a0863ce300007880365380ec0026094fbf3000010800c207208008811e158001808002e30800985005689002c0e6560004604e504007808041590398c481be03c4b8004e18e43400300800be11c1dbc800a08003fd103d58800e080010f24ef5c806008004cf3b9e1c801205d6e80040206d78018c08009fd077700821e080c1db00017c81369a8af80188,
  0x100008b0fda1082d225d99c0030080109300221c80642df204003e0809787000ed88022081bf73000114801a080007f023690803c0800d8b220678806408140770000f0813a06a2bc001c0ce51400323eca8000160884c2b000054804a08044450020c080423d597c017208042c500d2188032495d1c002e87d0980408080044f07ac28806201c55c003402043c00080312a4000c08190cf0007048078170d6400e409991c0058600a5c01266ed18001f20808dd300828c80080803e770010248024080135d0039dc801028959c001808005fb00aa9480620800191c17630800cb90f38001010fab8000208038e3005684801e08221bd000148804208002d78f6ef480720800185153cd0807608114490002948120050544003e08001bb014f78803008011e700621880060e813c013e08019ab00b44080fa080427d006c5480bc3dc64c00360a17280004,
  0x11a044010c0800fd1010d94809008005cf1f8dec807e0812bed0001b0802410b228003008003f104edc880060808335000b1c816a08005117170c8819201e0d400240e31c4005208001a308002d70112390036081f8a9000144801e0801df50072f08036080138b013884809017d6cc01c4080051500be7c803012360400160829b6900039080c20801a691434f482b608005db176e8080920660ac00520c0288002608148fd0013348082080187712c5b8802a3360e401c40800c5f08c6b480286536ac00b40223a4002a677b8000420802221066fe4821c080044500f744807a082ac6b0000708064080146b0175c8800c02c610001a080151f000c4480360800dd3008b3080300a3fc3b000010802a0800b03084a7c804208018fd0020a8801c0865c710000608072098d84009608033730015f082760387cc00ba581370001448a528005a67c984000c8175040048080e755000a6c802e,
  0x8003b3889a60801c0467580018089958008c01a9e0007608016750b44bc80380220fc00360acce80058189f48004408000e308002ef06c82100240470a8019e080046903ab3480c012dc0c003c08269390002bc806608072fd0018c881420a86b400061132f80062080c18d006934807e08019490009c8809c28d110034208002cf005434819604b96000265a9dcc0046170508002a0801f6706f8c480c0080035904494c801e0804ed100202880123151140036a4365800ec08024c50066d0807066e1f000440a93a8025214ec3c00a019f7ac003055722c001e080021d067848800c9b2890000808007c9001e80800608000530c2c24805208000430a61d0808407fdb800bc08e1a7b000050821608000674b7154803c0a5454006a08021c1000d98800c0249c00026100fcc004008024850008dc801aa9eac0001e,
  0x29b7b8002a0801a3500486c8036228528003c555cc000121b9e9400b6488810003c41a038003c0800301013640818a01d07c003e09ddf000460802f27001374809e16a61801bc0807771012a3083960296e4021043a3bc00100803445004044802408023ad00bd2480300805fa102a96c800c080881b0003fc800c0801faf027edc805a08038c50004c8803e08a85c00a6953df00090080026906d2f08062023b0c00a808006f11c43b480ae2174e000780808a7900619080603cf23000460800071080033b06507d0062080013d0f31a08040080486d011a60803c1ff698004e08017cb021a5c80c608000a3088980800c0813d5100025880260804465001394809a229d5801409fafe8001608004451fda6c81c808020ef015a2c8066620760001427bf08001083e0f8041a0beac400666908e80044587d50000a178104000e,
  0x4814d00090080004305f850801208014e705c784809208006f100c578807c03c390002a0849b0700008481c80800067029ff4811c08010a301c6dc80940763ec03c008005cbb31e04806c08000175393648030084ff810000cc80a201aa90004a081316f00046c80300dd41c0078081ac990000f4804208003b31cf76880640800a670d84e08048a6b030002608015290014748042b9dc800112080024b08004550086ad001451dc64001008006bb018bac8006082daa9000258800245242c00a89fa894003c0812ca10001548174a35e54001008003d70b7114801a080021d080032b009d0100be08002ef5b2b6480860281f800cc1c9060000a0899f310000cc809c082b7b700069c803204f2b00444080e4af000208802a080247f0034c4807008017d506257480c8081bae70000ac806a0800a6101167080482f4480003008000d301536080e40ebdb800500bbe2800060800d870021f4800a6883f80090,
  0x80d29d0002f080360802fab002be480345a4e0c002a08035dd0606d88038080033501df48806408032ad00693080f2080064900fbcc84e4080057700ce4c805a574710005c080123100df88807201b2fc00dc02b1ac001e9dce600020081925f000820800c080065b00b5588052461064002c0803347001f9c80ea0808dcb0008c8803c080013d0d8580801c0800a213b8968805408001c902b26080562fd9ec00280800c91063c54801808adec000e080314b0381b8801098ba280086080003508001a50945ed007e043790004008003297e1110867408005ab080081500336901da080153d10325c8028080325d01f83c80120801615002ca0809808059b301217080280cd26000ba080025907d9c4800c42a1dc000c08001a308005f301152d00780802af10079748056dcb5e000360c74b40036080043f036788801e080003b1e61dc801e2947f000160800125093f6c800c0801ac9000e648006080004f0455408018080007f08001b1214f510030,
  0x33fd140026080ac63002360801c080044900b1a88012080163907baec800c0685ec01d00800d8d1069348126032f800208080159b0026d0808c0349e80004080071f007c508032080089b3013dc808e0800eb700f7b0801a080038b009ac4800a08012372c56c880020300a4000c083b74d000194802402dd3400b434a5e400400d8534007e0801445130740804808040bd0005108012080006d0f9eac80800804a81002bf481c64d52000198322710002008184fd000b50801c0802135000ac8800c080013319a7c080980825e11000710805408002090506a880ae0be91c00f008072c7004174812c03a6ac01de109938008408010851233f0814603c93400660800cb3002f08800a0bca840012235080003c08012b90479e8801a083339b00029c80be08011150010c880560800c5b4b6914803c0800b47006cac807208007b503a3d0802808006ad040200804e8c2d34003c08004a3080052f005c35003e,
  0x34d28002c08eb75100001080240844c890000c88016070f14002608004e13522d08034089028000c0b415000120267e40020c25b5c0010080013d78371480cc08085a5006c9c83c6081bc550009d8815cbbb630015008023950048908288023a60007e080dca900060c803608002c51a27b8801208004eb01269c8014080016fa7d24480720832d95000098801e08064f1000d048036081392d00326080164d2d940030b24bec00029f6370003c095e6650000288030292bf800060d2ac40042034a08003a080214f000a2c8002080173300aeb0800c03372800420801ec5002804803c20035c0028043e2400200803095038b94800a0804b49000ac880140889a9d000050804e1d8dbc009008003b9048c4481060801e9502539880862192d4001808250b100037c80a204b5a8009c186050021c094a89f00002881ea08047ed0024548012081b71300042080ba,
  0x8ff100038614cc0000410000299aea68802408014210717f0802c8a9c58017a0370ac041a080063d0676d0800608041e7001454804c08038e1044fc4801e085d1ff00003080ea7efb6403d4133a24003401c41c002008385690001b4801c5ca06c0020081a05f001b34800c0803fbf002f2c8010181adc00322df578005208b7f59000024803c9cce340042034b78002c08017770a4fe080060800a31002c3c803c080ac610098a480348c9de400184fc74c00b408001eb096ffc80500e31a400400801a211b999c800e080134f01be608030080085d004c4084c20800b2d00d30c836c08101810001e4801c03a344000c08001c130e0dc80443dea84001c08171b90008348020710dec0010080a11b0011c480360806c5b00103880247ce54000ec0a56080012080008b08001750417ed002a080467f000770807605e7c4003008000b36d149c808c08009eb0036748082,
  0x232a6800c0080052701ffb8800c080020b014ba0804c09eec7500001880182c6748002a2224bc007408015c50056a4831608196e10000f0804e1b7884005c0e5b8c051c088f34004243b9a000c60803f3b042aac80420802b690005b08004102dc8002608016af008fd4801c08000df01b21c800601b76800180af3f8003608031db003b6480260857961000050805e024ad400262a4ac80016037674000e0802a650b7b808034085aa9f00016880c00931a6b000018802a5612ac001a2e26b000300805c2900c0b0807c2881f8027c0801ec70015c0846415440802f80800611016d5880240804f190018c0800608028490028d48014046ff4000a819eb80008080220901d06880100389b8002c7ddf10002a1821f4006020006c00120800a750a9be880409fc8b800260800293006a0480220f8da80018080094d0490388024,
  0x7c22400d20915180050a6dfa8009c93dff0046c0800ab50016c8821e6ef5f4003608052c300887080343c8fe80096081763900012c80300dd514001e08004cf056d00805008005e76c1d20800a08009fd02da2c800e022ff0004608032ed061a04800209331e9000020809008020e7001580800417e098004237bb04001e145bd8007e080003b19fd1c80620800fa100c938800c0804d51038ce08010080005902db4080a8084f5b300003080de08012b90a7c4c8020080205f003514807e02789802dc20a940047443f5f8000a04266c002001dd6400700805f99016bcc803c081048900552c8062bd87e800281306f80026080063d00f244804608000c51ac34080a408064f900dcd88046080083f0051248080479714002e08013af005b5080240339d801760817c2f0001948004089b4400320957aef000010806408005092644c880060d68540032,
  0x802c0f02eaa082ba5c52ec000a070968000c41de40000202792c000408002ab134b2c805a08003d1231f00802a0e64240048162b04005a2c758800060803ebd006e7c800e083a0fd000040806634bb2c01e008349370003a481aa0420e000a22061f400480c1c389000004807608016f90022e0802402a8e800661f37f40066080031391f44080140801675022e8880580807edf00160880200867e8300018881360804801000864811608000c10800101200031003a080017b191364809c1e3b1c0116081fe1300135882ce08008bd008bec805a080444501d71880300d92780054080030500c7e0800c080244d001f3880180800f0d0097c88014080031d09eef081da08021dd002a34801608020ff0be29080300801aab007b908056081ebed000254804208001cd3aae0080220919a6b000024801414ae0c000409c12c002624874000761af0ac0002023a5000900a79500082,
  0x58200003c05bc98002608001b100b174802e26cb20001408008151eb55880580230580066080317300435c81760a0b2bf0000108028080009572e400802466ad580006203604000c0822967000a448008080130d0354bc8016072708007a08002ab24330480b423728c003a08013bb008148800c08066070027308006200000531380cc036080058f02d198801a160c4c00460808eab003138829c0810bd7000200816060edc0003ea176dc006a0800e27007fb081500461d0004a080c857001c64800a0800a318e8c48803e08003b34233bc80a00c2b1400e608038c50407e080d00800e6b319680803e08005d54673b4800a08020fb00087080507a82d00048113bc000480dd1b001b408013930064c8804806fdc80008084a3a7000118800408012c106816080362bd5ec000e08001e79353d88048087924100012880be08030df03dd3481d005d434018002a9dc0046,
  0x8000c52c11ec801e088f3e30000308042080031d18fb0480321a5e38003c082ec5b0000d0811801b5a000420ba14401b0093eac00aa10908800ca39aadc0086023c48009aa083240488085ae1100011c800c08099410003bc803a080c253006e58805c08124bd0026008030869060004c0802593007f988084180000308000e5618001002001aec0004c080782b018a08801ad9102400060804333033428800c080079f0075b0800c0a4825d000008800408009a30017d0807408018e5242878804008472150000a8824e086cdf10000d4805e438d500006052254004256bce00012462d5c0060103c14007830b61c000e08325c10000d0802a0fd384001208000fb0800503033489002a0800bc3050eac8058ca2a8c0254a95db4018608001e7019ac0816e0800a1f00dd6c825e033b0800280723a8009008008c353e0c8801a09da4e5000014807c32196c0006,
  0x96617b000018803008008bf17dd9880d20806065000abc80200800b57002164806a08001bb38c7f0828208003051f2b7c802a36a0c8024013e7c8003055bd0800ec08280d9000200800608072cb0019648078086a7770001cc80780800cfb00616c80c60fd7d800b8b5ae98017071bb28002a116e34007802a40c000a5ca1e0003808021490016f08004081a65f00088880805d5818001c080018d1e7a70801e49128c004202ae70001808666eb0000c0800e2634740010088ca4001a080130719c33080f0021770004c627078015201a26c00c0411c5c06600804409004874801e081a02d0010288052080a759006f6c802401c944003608043a50155a0804208002ef2edc7c800837a504002204e8880014089c83b0000208016093b3cb00002480361bef5800680806b930003f8802803b6e8004208002a5cc63b48018080253100bdb48024,
  0xae374c007c080610900057c80061b613800440b4110002849314002e408045f70011d88208080010708003b9024a09039008000c508001190dac29019e01d30400901a28b400060800da3001b608008818930001e080048b080078b003165000a0800de7016380801ec41394001a0800269022690803605123c000a0e0eb0003c7415b800300801727137a18800e080088341cf8c803c022a8c00180847d53000034803c13c4a4000c080059f051acc80ae4175d8005824b3880332080025f00bc84812601d0c801c80800551141e7880540800c8900a330800a0803a63013584802c0b01ec002239b6400008084f4ad000050801c0800a210057d880600801a17000c488026088067d00007c800c0d21b400dc080ba410027b480ae080cb09000cc080140d6fa8000408007730798f0804476743800340805345008fa0804808001250800139023fd10062027374002a043bf80028,
  0x800ec3006be883860802ec1091c94804e061af0000408a3ff10000a8803854eb28002a03163c0076c11778000c08004cd35a840802c080062b020b888018794d3800040b82f0009608012bf00324c815e080356501eb38809c0802acd008cb08060080026502471081841a4d3800740c38e000360808e7f00d484801208000f101a3b080ca051f0c00666efbb000426fdf74004e08001a51dfa90801e08005931ecec4800c080184904c11c803e0800cc703668080d2080518900ab8c83724adf3802ee080501b038344804e080676f00058080760802b990016bc804e08030a9001cf880480800e7501e25880140846a6500014080aec9253c00366cb6f8003467ed50003e0801c33000994801002a63c000201ef5000f00800b2d9a8170811808004930616208030080022d021f00805470e8b80002729cac0004080343700aac4802a30eaa8000c08009430031e08062,
  0x35e64002e0800f4d04a25080b4083ee5b000048803e4d2c540154084c17d0001a4801808283c00147d456c008208001391b6618808c09c9c75000010800a11c0640062081548d00015880962580ac002e2d4b30015e08018b3002ec4811a1136e002d406211800bc696d400088080049d014130800c033798024e01acd40012081f8a30001a88004080094f02cfd0803c0277f8003816c0a80018c0510801ec029d200046b5c1f4006008025f900102c805a03fa20000e49a83c004608018c1013938804e08011c503228c80060800035047070805002d1d000160cb3f40008080029528f7a480f4080067f016a64807e0c5d3002b2080188500489c800e0dd0b0002a080b05100133c80220800c89005cb88138a0da4800c2082ca1300005c8054b2dd7c0022024e58007808011470010f88014080ba2b0002c080c4,
  0x12329c00060805b1f001f8880221fc17c003e93e10800282974f800026313c4003a0f87000032672064005a14c0a800280800175256bd8800e0df81400f003ca840060047af4003417dd5c009c0802aeb006264800208c554b00002880467eccb402f602cd40004641c8bc0434080092303fbbc822c05049c000c149cc4000808007c9003f5c801604e960000c0800071080060705fd19000e0cbc6c004808002a502ecac8022068298001208033cb00c99c804856f544001405c564002808090410029c48026080038f40cde0803c45a7780096cefbf402f408045c700a8148070100002b3e3ab480ae24bf2800ce080d0cd000604801801e404000624b30000d00800125c82560801e0800e5d1766c48380080037100820481b4081ba150000b480180804b85002514800e08004a90de01080061094a4006c,
  0x80091d00acd480320d8550002e080d99100270c807208008830eaff08056080010d0127048006080028d007be88012080b947006b14802a0802fb300fdc08072369104005407f93c01120806f9b00327080381518e000720801f0d00d5148016081b27d00009080085ae78001b4041c88009803afe804860b9c9e500000481900801d0900162c801e05fb8000b01a40e0002e08009e32e3434802cbb80f4000a05608801500800355a50348800c0835da30007e0800c09d160b00001880686819e800160800313733854802ac1c068000208012c100f43c80180218d40004080032b00f66c811008017e1002984802e0800d3d01158080a44c18880006ae847c004808006a33b2d6c805808006d300300c801808181990000fc81a40817387002124866c08004a303459c800606aa100008080883700c3808028026850001a0800c4102f69c807808030ef002884801e080016700a010801e,
  0x80170f12e9348084057e1c005a08005fb0054f080aa080b38100109c801e0800151013be0802e080a141004d948002080d0ab0021808024080049d010fe8802e08106730004d48026084f4cb00007080880b0580002008008a5119a40809624200c00be080050b027ee88438080fe27000528832c09595ad000010804603089400260800ceb002d28807c080008b08001392cf401000e5b0b7c00180801f39014554804c15bafc007a081fc4f0000c880f40801d1b0035408036080024b1a2404800213bb90000c0800e75085858801e5d4994000a08052e500e508800611bcd4004208000c5032ce880360801c2d0426cc808c04e9ec009a0801241004c208020d95920002401f5b8005417ce300358080141b001a40804809f1b00192217aac03f6289aa000922e39dc0024081f12d00157c80180804d9b017a8c8022080017b0108c0803608000f101eb4c8026080038f02ed3880340800083080009d2197e10006,
  0xff60c0024271ecc00563b292800480801ab90f9b6880ba083a08b000074809a94c1a0000c080002f2ffd488096080010f080050b01c86d00440d0c0401fc080d5df001c5c81220804e1d0100b8800408005ab096210803c0a4208004a080085d03109480ba028b70019808040250044e082aa0801b83021f3c801e08031ed019830804208027e3030cb4806601e840013860a530000e0fb04400401a376c00020806fb50026f0804208e74a9000014801208023090032f8805e080069d0808bc805021e83400780800b0300533c804c0801741037a9480327ea9c000ae08000a32270fc80fa0ca230007a0810aff000134803a01fea8002604829c003c0325b40046068f8803f008043cf01aa7881f4080025f025a50800c083ff770002a88022080008b08001fd0af435001e08c9af10000188290080028306461880280800581066558802005b2c8007808001150974d88016080d2470011dc8030,
  0x8728870001e0803008004c1004800801a080475100c0648028080165502c55c822a08001391c66d882ee0831d690001dc80187dbf6c0064080004f039aa48024cdf854004208e3f8002c08018c7000fd08042080065500388c82d6080509f0113008030133e20002808000a7080019908c611002ab448e4008c090e349000014800a080229f00a230803006ba900042080149f01578c801e0be35000421dfa24000c01cd640006083af970002b8807e119754001a080044521ca7880280271c800660802f2900e19c80120801e25002d7880a808007c98c23f880140e6a200022080012508001eb074215004409723400e80801df519a784805c0bf992b000004806c0800c8389552c80120801bf70019f0815c3a6af801a80382380074027620018a08026270009b480780588fc024608001a30a4a3080420801a2d01200c8050043c9c002ab98208004c63edc0003e072a4c001c,
  0x83523d000158802e080038b019704801a08016d90262788160352bd80140080078b003128803001be680180120248031c2abbb000180800649002fa0801803f09000180801db7097200801a02f5dc003c0803ee70474bc80100802ec102396480680803fd30025b480f008d9fa900001c815002e45c00d8040c7c004e026f3800069c379c002e3c6450003e0802a25003224802a080189d02b7e0801c1dd01800120800fb500a8848090093024004208000f148e2208078080006506cb1081800805f35000ab080a40365a803d80213080148291558002a0ca4640006669dc800600801de10094c880261c549c006a34021802480816bcd0000f881c8080219500e7c8801019a238004e5cedac0012020148000e08004490149e48012080ce0b0002d8800c01b13000a0092d255000030800e10db1c004601ef480084,
  0x8001e7065fb8801208153a70001bc800208008236a1030806c1bcc9800ca6d374c00141b92d400360da0b00004080742d0001f8800279c5d40096080317f004bc8802202eb54006043641c000e0521f802f8086fb270001c8802608001752c021c808e062e2000240800b6f008c28800c0809a1b00390080241e89b8001419aa1000160c5ea4002c08093ef00052c814e08000715196f0835417db580276080002f1251248008082fa5b0003c480180815fd900074c801608166a3000bd0801e7361f4006e18dd68001202845c003a08190d30021c0805008000d301bda0805216b6b40002080bcb9008fa880240800be900f9b0801c0802443029b3880062587ec004a0801d9500216880181f91d8007e4d42e402140805a3b0134ac80180b0de40062081d66b00067080123a7974000a0800ed1001608802c4bc88000060246bc013e,
  0x8755c9000028800a08006fb0033548002114020000c08e16801d4743aa0000a0c1a7c00261790800066180000d1baf9c800a08220ed000f60804e0803ae101b8dc80a808013df0a8864810a4283e001e602a01c000a0800115018240802a08005570079ec809201d5b801300e66e8015c2960d0014401afe801702542d8006a17862c00060689b800360676bc006617e710004e23370c0066080017500e71880360275ac0056d65d300066041bac002a0a43b00018722aa000340800955025968804a0801aab1410d480541066e4007813d1a400d208160250004b88046080008b16f9bc801408e5ead00005c802e08026830017b8803c080039701d3a082a809276a3000010862a08037f300461c800a0b5038003e28840c001c0846469000234802a0fe0a000360800f5903c1bc8042051930009c,
  0x4c2bf4006042da04003e0800c61376c48805e080bb9d00090c80ba5adae801941f5790021c0a5d28007c08008bf0c25808024081450700028882700221b80014080814300ee1080e808003fd06dce08212cc679401421d5cf800140809575004fd0801267406c001c30e754007a1b1fc00028449fd0000e04fe44000a0800935002ac08074080033d007b9880180289a8004008003d7401b08802a091ebf700003c800e080097701a0a880060822fe100105480540800b03001a448072113c6000b806a110021208001cd080023b00d0b501ec2000007577f7c801c080016f0b712c8056db24b00010082d5e70001b0801a08001cf0156bc80ac08027d100ab24800cc2b404000ece89100034080061f0afc08801ea238ac00cc08024a1029604833208042f1000e90803a08191150003848008b83304000c08ec9c007004d46c003001c14c015e,
  0x34592400982e520c00be080123139307881d0082957b0000e8814a362bfc004608001fd029778800e029564009601d4b000700800fb300e1f080f00800da30cdf50803208010a303965c80520324a8006c0800029412350808408002a508005e70055990380027a1800405f2218000202b72c003c228e440040086b5c90000548002085c90b00002880160809b4501032c809e080326b0064a0800a081a95d0005dc80c005385c000c205a4c012c081c3c90006b480260354700024026218005e08212f9000864818223e46801c208029ab00313c802807428c001a7e74c00094081485b0004c880020bda5400640bbe9c00f834d7dc012c082b73b00028c80e404009c003001f7ec0124080198100c0e480a813f50c001e08000970962e880020802051051ff4806608013ff000d88802a08013f300e044806a023cd0002a081278500327c803c,
  0x3c477800220a8eac0012180000508000535bc201411008007130381a0800c08025f70098488006084b0d1000244802808000b301953c80661859a00006076f2c00500803a2700dabc800a1f8720005c07b2c80012a95c5c00700805189002904802608002593160a8806a0a038c006053e92c002a08000490efa3080c808003b9134920800c42eb4800180802cb700c51880b40800d0f0039b083a808097b7001520804015c8a0002c26eec8000c08001f7080022d0378b10010459ed00050080160f0706708046080107b0ba0cc80480821c310003b4800c2f90940086d7b510005a22dd94049c0800bcf01095c802a080219500339080180805d41000300800eba0d0c005208002571188c0806e080332f005e4c800402274c001821ee14002a0801025002328803001c9c8005408006b90021f0804449004800040b5bc0001408471d70000688012080c4990001648088,
  0x1664cc0022080644f003a08802a08005c91fd0ac803208043e103df10801c08010f3005bf8802403d8f000920d30dc008a0332f8000a081674100027c83684a0f0c0004080658d0108cc80720806fe30002e881d608077b900115c81f2080259f0229e880a804104800460802d3b000edc8036080c03100a1d080f0080086900327080440800cfb008408801c08008210142508002080cac900152c80287e723c00540805e3900a2fc801875684c000608a250b000018800e165b2c000a08000e545aed880d47af8a000c60801bbf0d052c80160ba97800129808a400184343940002080055d9d8d90801c08008bd00a36880267908c400a0082a31d000924804441665c00c47b23f400561b553001a8080630d005c40863c080092b13b7f880260805e7500368c800408001b7009264805a0803161067a4080780d7a3000140800a13004a68801608002f503042c80060836f6d0000f08044,
  0x1171b0001e0800d8b061d7c806e150ef8000608016f9070ea4808a0819f7f00029880ea080444b0084dc8012080077300212080e408ea4800820938ebf00000c82be08001990556688518183b18001201be8c0010081d6f9000c3c80ae080015b016428800601dae40072081963d0001388066259884000e0a1dde300001080107f5ff0000e1756dc00220632700006652bcc003243e280000a0723fc00d408000b515cf5c802a08011ab0385d0800aaa3964003e08021fb053fe0801c0c49f80024080091d00216080ae0800167080017f026a3d0050082e459000214801247734000f00804ce1030ca0830a3b3514008c080260f000a9c802208a9e5b0000908012226dac010408167d7000d8481562522480198080023b01934880e4080a5df0004a080be0cbf1c005408000df080052f0384fd001280293800188f22d800b034da28001c0acd100032,
  0x75a5980042466c64002208000830a1c108020081c703000ef080220800529168a7480aa0818c650023d880a0080002f78ac38813808007ed02e8d88084082c0d50000608062093cec00160801d3f0321f080060801b410e028c800e0805f65000aa8802a22f53400060801597019f78801c0803b1b026190805c08008533cf57880dc0800a990087008210080017f112860824604fa4c00140801ea1002f448030080f7630010dc802205c7780014040de0004e6402440072080428300f3a0804e08032990074e48046080090781a1b882a808001612df8f8807008003d13736f880069ddfdc00200800d8101630c80066dd330000cd818c800d60803f370218dc801e062e50004a08451e7000374801e0800d5501906080100804b77000540802602efe400160806b39001ea880360800347080064100872500c808005e73b8144801608026270320a0806e245b6c000c3fd924001608003b903cd8080600812400018,
  0x18ae6c001a0821bcf0004d08028081d33b000180801a210e9c00420824d8009408000a30800161199fe1000c0800bfb52d3e88002072b6c00c001b32c001808011831084dc800608002e7c877e8801e07a81c00060800ae511c380802a08010510f10b4802a14fd38009ab41404020c080b6ef00031c81660800a49d005c0801808018e51f7df082480800a9700490080160c473400123d6bf0000e18efec002a0802f450745c0803c084c1ef000188801e900f8c00642260bc003208008bf18c32080b40809ac3000c388252080737f00073c80900739ac001208001f708003b9025d51003c2a32f8001c08005a702b26080722f9c6400a208002ab062088802482ec9000260800185028e6480d60800773017b68804e3fa764005408004b100311480141a0b0c0064061734040a0803ea10025108298407e8000660804609000e1c8006080048b14d8b8804a08046d3000ae4804e,
  0x476280012081d6db0018e4804e0800af10035e88008080524b00cf388018080035b0052e880060805a110074fc80883414cc001a0d59f8000a080491f0031ec8072080187d01749081da08ced400fc0802e6f000f3c84aa171e10008a0831ddb0008c4805c23df64002808044d70231848050080289f035734801c7f169400263f223000703890100014080970d0013188066081740100013c80d8079324004e21655000183c18a0003c021d48002a1dcd640112b00df000de0457a401049017bc00468642a0013849a6d0001408010af021268806c585d9000220801f9d017784805405861400021b38c00012123adc00060f83f000b459d02801ae0841ce30001bc83c0080021d02a00c800897daac000ca6f94c004e642b78001608009ad017e2c801208036cd019ab88186080048b9f2d848294,
  0x68d6340036023650000408000e3080017f057c7900420ab73ad00000c8008172f1c003a2af4e0003009d500004209b634002c0809d9700043c8096085eb890001e8825008001df85d74883b4080188f02b170808604618c00ac154aac00860803b5f017c80800c08005cf0b70e8813007e8e800680800293007598800a0856f930002f48002080015d01c8e0804802fff0008408006d30112a88004080006d08001fd10f081001a080538100680c8006080079f0026c0813608005b3005e7480080813d8d0011d4805210d2e0000c0ceef800200800347021a58805e08043bd014e2c803c0801b8300915c802a0800089080040707b0c100d2080037122239c854608231470011d08026080fb2d0006d48130020c9400565cae48002a20739400760803995007218811002af08003a080830b00044480500800eed00cd0c80461dc598006808c2b8015c0800067050870801820090000180802531013c10804c,
  0x80039708003d1010dd900a8080403105c858801042070800ba059f4c000208005f300752080063cbe04007208004cf1097b0814808001a301c7a0816a964dfc0010115254000e01aff0012a04ee9400200432d40012048a5800180801b550d2658802808047890379c88008064e68001c080006d08001750379b1003008005930244b0801e080241901a64c80480800c9d0014648086ce35e802ca0804be5037cb4806608614150001188004028d10005a080005308003290aa01d00140808f1d00aa44801008030bf01c6ec8210080004f08005f307ddb501100801ec700adfc84680602cc00462285b800183071e8003e0803bb70676b48012dce458000c199930001c08009ad150d08801e08007c900735c802a751d880032080204d008554803c080137b089dac801e0801d5d003590802e080010d01c764802a0805eb700c42080260811f7d000d0c81d408040a900228480a6401ca001143aeeb8006e,
  0x3582c00263ce708000c0801837020a8080280800493dc41f0803208027ef04fdbc80341abb3c01ce09c82800ce45d97c02321e51d800f00bfa4800089ce16800760246240050081cab30000bc802408041ef01b004800aabce10000806ea20005a02d6d4003c888bcc0460178a94000801a0a40030039ca400161665480018089868004239b6c400c6087319b00004881580816255002518802a033dfc007608b388d0000488002080543500febc8030080241700256480fa080021d037d1080060613bc006608001cd0c78a8805a2928cc00140800dd300fe24811aa1f8b80114080cf07001c40817e08066070004ec802c08468550004ac803a08d3acf00001880840e3eb0025402d4d802aa080146f04203c800c0a2e58700000c800608003fb0d3770806c0387a800600807735002d1880320816c4300257c8006,
  0xc9c4c000a0800cc74f27688006056b8c0012080634f008d78800c080566b004c20801801dd90002a0800b6f00c8dc801e08003b901d2e08044061678023a08014e3002c6c8408aa70bc005e08003b3046b7880065fd96c002608009eb9e30c0804c080121d0092e8805a12213c001208000ad080018501c351006c0800c0764624880364bf8c4001e56a210007808000d3373320801408030d102426880360c19fc004808003fd016594808a08009fd0107c88040779bc8010208001f7445494804a082d27d000070801c080092b008148801265d7a4000e01d318002208025270031a48074413b0c015472d3ec006e080048b0050d880a608003d10ea4d480b438e35c02a23b345000a00fa35001860802f4b0157a481da088b0e50000908038080096b011000801e0cb57c006c08019fd07cfb480fa0800cf111a168804e1111ec0008080075100d6b48018080b11d00bc24801c,
  0x6d08c000240800a9f0f4308803c0800443009d80802c08004552a798880244137a00004080238f030468800eb56dfc002e08077b900e8e0802c0800f53033908800c086634d000050809a02d9cc001a0800161073ca8803a08119390004bc8048080cff100099c81ee9817d8020e08aac470000b4814001fff4001e08003290058708028080f1d500078080620833e1b0002248010080358d0333b480500800dfd0018648022bf7df80014080055704e410807c0b7d380024cac710003202b79c002a08084a9001018807208016e114205480b808019a900177c80f00800fd13bfd0c805401c194008a08004c100b74880720800611064a0480f8080560b00032c836405222401520801c990010288124b01c60001208099c700fa2c800290b3480004082481d00123080920800be9179bfc81200801ac900bda480cc0804a450009948102080128f0d61f080a008008531747b0807a08003df0498dc80520a3ba8000e,
  0x8001fd31ba50801e0e04fc000c0e1264001a03296800240b3e000010080819b00b2208072080003ddadc5480800805b1f00c32c843e08000a708002e3015881052818cad000280800095088620801a1e98ec000a04fab8008a036ce4002a080a3a900057080142b0088000622ae34001e2fd8c000a80804bad031f9080340ae1c8005a68202c006c080014b0cd95c801e0800a7f277ec08014997b28000a0800f430db294801808096a100062480120357f0005065f630001802192000106813c0000c0800935152928807e080040f00801c807408008710061cc801c8c196c00980d8104047e08028970086a0804216902c00624e3e68005a092ce2100002c800a08002f9663c9080e692936c001608000130e6b68809e31d654001608014a100843080cc0239b802420801fe1031124809608049b5000e0880160807dad0014ac801e,
  0x8ad9fb00005880300800151080015b0347a900c404389002a811132000a2080cf9d003d5480640800b4738f0f4801e0800511003c78801e080d37b002a6c802c085eea900010c80240800db702420c800aaafe38005a08009f501db8c81d008009e30050a48118269f3402f63d6a78002e7b5a3c00180800295057b4c801a038318000c08058f1002260800a43dba4005c10a7640024088a14f00001c8010080038bb56df48032032a58001811af28002808000ef015d08806e11293c0028080010701413c80b402568c003208085eb006f50807e070ba4001c4cca0400da0800a49d8123881b605572c02e008047ed0003cc837e0801bbf13d100800608011e70036b4801a21304000120ab80c00181b9b0c00426db238002414b8a0001e5c26f4005e080009d08000a3272ef9002a03d82400c208615f1000070805a08028490049dc80460247b00060,
  0x8007e111718c800e036ea800600803001013088801608037070082bc804e05fdc000184a1ed00092080d5350001f4800a080015b080015d027859004415cef000100800067027e10801e0801475017e1480780830b4100087c801e0c1398007410bee000f0025d00023417738802ca081428100013c815a08ac9b700003080a404101800283bed28006008007cd0a7ec8807808010510141d880061a78040044080199301d734805408001cf00b314801c080065b06bb5c804e08008e9009eb8805c222f4000664726f4002ad1de6000045ea98800ba01da0c003c0800e1d1466c480680b8b74016c085615900020480606a28dc01d60663e80118028bd8000e02b204005a0803401001648803003f6380058080035b011838810e0831ec70000cc8006080151700156080380b801000165e5ec4001a080749b013f30805208003f1065694804a,
  0x820fc004c0801c1300138c80e60800089080014b0dd48100c00800e2702d50080040808c1d004d8880380801d3503699880a2020794003c089626b00001c84d408c54c00de080002b301768812408000bf4ee22080f002f34000240327180096044514000c082f50100099c8018080134f01731c804a096cce700001080240855c800642935e0001203abe4007a0f21680028452da8008a036e94001408178af001b148066082156f0000d080a005e53000740805e45006ec8806c509390001e081f4ef0009bc806025a2cc002408008f5076214803608001b70f32c08028087002d000030807438b468007c0804a0300051080e6020ee402bc22e75c010403598c005419ad2c00102557bc001a08207af00066880bea125fc000e0a8470016c08072110009a8802c08000e5102c80815c0801a930f5d9880ae038bcc004c0800107017cdc8078,
  0x800f5900193c8016080006116a0b88044080dc31000280810e081c67f001964803c24abbc009a1fd778006e43339c02e008007f7011f9482160514b0001a08000c108001610268f50016080005908005b303b551002a0ac831b00000c8050080017500e3cc801e08424030001a0801e0bd341d00000480061ba8c800120800b9922a044801e080280d03a5088024056ad0002401a068004e0803d2d00349c80dc42acec001e08009c7019b48800e08001b70c021480060a0ae0b00001080362aff7400120800557007760807c0932215000018802c08002ef0c31d080461655f4009609bf8cb00001880c80be01800f4057ae006c0082450b0005a0800220e1cc005a319448003a080025916fcec807a0800d21480d40802a0800be10a54f4806c0809151007da4801c0805d95003e9480f20f91a80042080085f05ddc480704108d40012090390005408019a301ba6880020fd1bc0004028c8c002c,
  0x81d1e300116080d20bc8c400660800e8703d67080ea080e1ef00014c81e084b92400100800bcb0069e4809e0800805001f0081de080023b080078d0083f502f00801db300200c80120715c0002208019db001b24802c080095f02a484806608003ad020288803a08003df020c7c800c08039b30068c480aa080089b001e28802808009a3023208802a05342400020809bf9009d70807c081ed19001488801a080792b0004b4802e08051df000438802a08005fb3b634c8030080f8210026ac802a08061ff0015c0804208017b302cacc806e080448f03a46080480444d000fc0d6ce8037225b3dc01fc0a1658700000c8230080018500ab44803a08000d3016b48800c08047a5001350800608180bb00093c800c08001a508001b710bbad008c080406100143c80040b5f440006c7ca40006c08031db000d6880606b03b8008608010c1454f1c800653257000180800b51136ae080f02be5000016080125f0153248032080068301eb90801c0800599005d188002,
  0x805563000504800c1e4ddc007408010f10033a4805e0849a800542684d0004208000b3080023304a275002608b6af1000040803408150b90005588044080013d0b71f0818408076690073c88030259ed8003c093bc6d0000308036da73b40080293f2400dc0800b2913061480cccb77a40026070d08004c028a700074021068000a993ccc000e081b3950000e880060801297007f7c802808ba6dd00009c801e082ec31000660801a08002b35b6c4c8036a68d00000a0800fb52cb05c865a080a11b0045d8821c0804dfb001e0080080ac3d0000608011f500ade48130213e4c003c080398b00f3e4803c10086c00325641d000240802f5105bb88803008993bb0000f8800608000df08004e10155d50042080152b003cf880129708dc002a02b78000820472ec003c770e440038080027724836c8034080fef3000f6c804408058a900076c801c474264000623a0600080,
  0x39dec004e0f76500038219fa0050e08186d1001344806025041c001a080040f0dea908018080067f008ba0802a0801f991752dc8046080046300ff00802a58260c001e08014752df750800c08420d3000048801208004cd0482ac804229115000840482880048080010dbdaea880a22c2aac00440809b93009b5c80ba080017f00be8882d4080191501c4708026080b449003fd4800a02571000080800337024c408016080641500a014805008135cd0002bc801890e2c40006125ae80094089eaf100009080b60889b400a214f0e000c0029120015002e7c000b80800c5f002cd080c20818b590004b48240d3d0d4002462ff8400160c781800020804357001aec8024080bb6d0002bc804608000e3a6ef00804a083511300009480105ae9340030081ff9d0000cc801e0800f0d001b908018084de51000180802a081a3b10003e4802403ab2404ee0802f7d02e738800a,
  0x5e77c008c0802ccf07c04c8028088dcc700012c800e0800869001be080220800a310090e480205ded8c00720a01607000008808aaaffec0178080044917358c812603a30800980801ad511342880dc058bc00060050a0000e60800e8f06af5480700efae4001219a91001340808aa30131988006081ecdd0000748076092fa8d000030824c08002337f4dd8810408012cd0016308046080229d00111c800e08034e101b598800608005bf55d764805803d2b4001a032998000408001f317fdf0801a080e1bf0006c4801e080b07d0004a081320801ca50c9ff480540cc87400780332cc002408000ef080016719b7ad031e08002230d19608016082e25b00021c805a080122303a5c080a20809b270005c4801e080682d0005408002080025f06f2ec801c0803d85001884800c1b891c006010c0d400121fc008001a028c34008208001c9058b30804208002a500bcac8002163a08002808001b70fd9988066,
  0x80ba0d00044c803c0d6c7c00b241c77800b0a1b26800042748c000d40803ae10008488156080815300f29c81d8081546d000f6c80e08834a4003420259c0012080157f000e70802a300bc4000c0804e350116c4808c0c417c900000480480800683055acc81de082998f0003608008461270004e0801d7b0074bc8244c792e4010e4ecbd0001408f878002a49e47c002218711000e4052ab800387fc4f80016451e9c008c06df2403a0080130700cf0c800c080973900fbf48098165b8c001e080563900247080100800d4f0018f080020592f4000ab814d800026a35a400760342d801b806d448040e72ae1c000410305c004408b3b3d000014801608011a1009ea080240807f3d00b5f8803818758800540a88000006053914003a0812d2d002280801e08009894dc304800c11b3d40024,
  0x801931009d88800c0808563001570805801f3e0004401f798007208034a50024ec80282048f4001a080020b037190803a0326640020063ca4007008096e5006fb480e6080227f006e9080ee080258d000b0482b2038130058a080474d0008ec800a17b818004a28618c00b40a0e34000608005c90027a0807e595afc000607a698001c08000491f0ce0800208024dd00328c801e0800f6b020620801215dea4000a774678006008006a1bcb278805608000530557448012081d63300027880ae0c0a077000004802403f62c0024024994000a217368008008014cb007838801e0802d71000be480160800a6f0086d0803622a61c00421525800012082719f000534803e0803a150011608058b9ca9000422bb3240056045500013c08003052f9838819e8e997400cc080040f50cc04804a08004272a2360801008226270003008020086da6b000140801e,
  0x807b2b00256883de088c7c70000248008080a8e5001504804603b880000229acec004c27a4640024267ef40006208d70001408011a1092888803003ea38002a0806079000334801e080e4cd00476880122c0b7c011408110d7000124802408113c017e0894a4b00001881f29d37940018080185500174c8018080d0cd000fcc800e080059382bf38805a4d7dfc003c1a5bd400f6081c79f0012d0805a08127a9002024805e08002f501fb0080380bc83000541c8de8004208019c700dcf4853801a73c00386a8de4000a0d2690004808001af01602080380803eef001b10802801eae0001a08057a100d97c804c08080a500b34c804808000430800071080155009808004eb1edfb480540850dfb0000ec82c840e2dc00aa080022d141928800a080279b000834802601e068002a080a6f1001d2480462000003738318804a080023904ba04800a28aca0001808002c500597080a4,
  0xa0fe000f008010fd021b40801a023d7c003a10d5f80002048a340178080044901b15c814c027034019847a7fc01a4020ecc0004080cdf70001d4804e08008f53141308066080116f1853dc8008080ecd7000124805a08131630002e0800c080092f0034d880be08009ef02cb2c8054099ec9700000c809c080ea35000774803208088190014188028080802100031880f00274c801e8a4e3d8002804f068001e04c52400620800a6706182880780800c2521329880d20aa79400d00831a8100023481460802f830140088010080020934ff08802c08007790760008088081514f002df080440806fbb00047880820814e5d001a3481fa080f8e70006b0800a0800089d8fc9c80180800b1100501c8042080032b073998803c096431b000030800e0806caf00041c802208023ef017790802008001a55c8bd080180806d7f000fe0802e39753c000e0800935b81f38800ad78b3c0114c2d1440104cb13ac0166,
  0x25bb40176080ba1700ae0880460801e8900087c80984c534c0526080ace1000180806008000c70135c080602000003ca9900808c0823b7b000938805a08002ef0326cc801c34f7dc001408a5c4d00004c801808122f900031c80ca08202210014d080060809f95002a6c80440251bc00100fe5d4003008070e501796480065795d0001a0f36f400720d5478002e4a9c9400684539740036082aa51000ac080481a91b0002208008a5016bcc800267d7e800960800259009de4806606367000a8b555e003de080589700a1a483180807ba10003c481f208020ff001bd0800a2489340002080031327efc8801007e8580006dd65a4005a251c580018038b6800360370d4014c080652f00a844802e0800c890062e8806c0800d55003bd0800e0c755c001c0502bc002a080010708001a3011b39005a0822ed7000414804e08090410007f8800808072d90034b88064,
  0x89f7d90000a0806c080300d008c388018080084101a3a88006080014b00d4d48018032b34003a14ee4800020820969000394801e080cce9000ba8803008000f1167c188018daad7800460801fbb000a7480080801e6d0d3da4804c08077ad0033e4800c089094000e0806c31004b708030080139100d010806c0861fff000028800a0a03d4007808009f7c5f364801e1e6d38000e08ca12100003480d808b6801000014850a74c8180370081dd97000078805c08004192953c080d22fb6540064baf7ec002a14ac00005a08d0e4001408514670001c480102c8224006e0cc9e8000c1ad9b00010080010d01971080320802149001a6c8018083e0ff00025c802e080071f01d700802a63a434000c094695900000c80240935aed00000c800e08f0ca900001080600a1e1b300001080246108e80040170bc800602f176800540802d61003cc080c80800175080022d0137f1003c30eb2800e2,
  0x80010d08002930620ad000e08003f50800427003a19002e08013d900a2e4800808297b9000d548078081439f00020c8018080365900509c802808070bb0002ac803208061c900bf388028080075108009eb001f3900f80328480022033ffc00787b047400b40801025003ec4818c01d484029438924404b2083bd5f0005d8802a590da4001e080758b005d388040080a0f3002e3880365c2f5c0006089f2dd000030800cbfbc380072d3680c006082e90c000229845000120804fa500fb548070080052fc25d4c8014083479f00073c800608005a7015e9880249ce1700090032b10001e848f5c00180800cb502e4cc801c0d5624002a036978003e01d0cc016647b0b00026080112d0011bc801846e124005ad50a0002b00811b550002a085e80803a67000e708030063450003808026cb0124008022082e17700015c811a7d4108001e0808dd90024e48026083d4570001008030,
  0x80003bd04bb4804202e31000160812d510008c4802a04e8d000725883e4011c4d1b54034e0abfbb90000088028080010d02bed8800e080349d03676480c44696d400d404c61c002808000f1011544800c0dd13c00080802267073ba480520783600008080016700b810807c0802a650025c8813e080d013001d04803e0802aeb0021a080240c1598003049d67800101dbbd800063c030c00140674bc004612eaa80054c3fed00008a954a0004c08018fd0382088048080013d03ce888018080038f05daf881040c2e000492020a340240080dabd00204481f80fd394001895b87400400a96ec000601ed50009633393c002a0803707001b308014080049300426880a80800f59056d588004080ad810003908012080335f00b0048050082b2c003a080881f0059b8802a0b65bc00440698540010b624940024,
  0x808ba90045e880106ad1d80024941550009e08ab0c0012080048b00a4b08076029d8400980800abd00e16480760800ac1133cf880200801253002fa88040080036d080044f00f8b9005009cff55000008800602d62c001c08011590016d4801808004cf04e09c808c083264000c0806f7d007174802208001f302ffa0802a080131908db1c800c08003350a5a4480420801fe102bfb0801801d7c00020075200021c99bbe804e60670e401500804801000cf4803a080004903826880600fd5180006080ae130007ec801a0803a3100b4c8801e080018d05f5b4802808002a105b554803c080008b635e5c800808014d50118fc802a0800943d74380801e081127f0051f4800403494400540a90d4f00000c803c086a35d00017480c818d5dc000c01e58c0016a90a580030086a5bf00007880360802b4b0009e4809c5c900400da59cdd002ac23bac8010c0801fd3001c2080200804ad50016a08066,
  0x800067036da080041f9608001e08012cd020b8c80c2191fc800061115ec007808006fb1267b48042b4c92800420802ba3019f648136664248000e031f7c0004080c7cf006bac801a0800ffb35c89080a8080015d08a400817aa5c72401a2080009d052218811c4e88f001f2080118300472c8288142d74002848a80c000c083dd5900003c806c082b60f0000e4800c05553c0044d3d87c00340801b410947dc800e08337150001d8804e19bd040034651324002458f2b400687bcfa4007c084ff37000054801e081e60b001398801896970800028617ac0010080144d00684c80720800ed53ce13080080801e3d0359e08058080166901ce3080b611e3b400460811f63000be8807a08889e700004480100e52cc006c0800833005f3480d2080877f0030d880ea0a96f5900000c804e080016f00a75884ee08041cb0062bc803a08009070056b88054080004708001d30678010044,
  0x2a966800641b2af0005608021b50061b4804006c5c400922d3380001008004c70a64a0803206061c0370080063d014fdc80720800eef1bacf880620830c490000a481180bfdfc020014f61400d0023724010a0800407254750807201c894002408ccfb900001c80220814c110034e0802a317c4c002608d71df000080800c159728009a08003f5009b34801a080328d014800804e4525c400066aedd800ac02ee00000c080006b08006f7027be9000c0803af300315080620a47c4004c3d482c011a0805117000b4081867f119c0054287c6402161e6a2004502a0cc0003208002a500f1348046247a100008086f2ef000140800c080026502e628800a08002cf00a31480503e5ccc00060aa7c33000008805402fa400070080141b00c7e080080240500066080cfcd00055c802e0800107073668807a080048b0a2fd48010034b6c001a,
  0x4284c8000a496794001808009c70020dc80800800269008fd4807608002ef0800425005389004a2f5c6c00644c5a8c003c08145c7000f0c8348d7ddec02d6080d45900199880200809995001dd8819c132690001408001af013a18801604f764001444da3c000a08006bb4c9fe080140804bcb000728802808003a9174fd880080ea508001e026f7400480801b7f06a19c800a08296ed0005b880263fbaac002a07fcb80024081c8af00023080ea56eb8c004c0800f5b007314809608aa98003608028130d565483e608001df014e4081980b969000040801951004968804e08058a90117e480b4080045500392480d20595e000ec1b4a780154080009d0f2a60801a08021af0063d4802208000c708002230570d90032a93a9c00605ca484006a08461530000f0802c080bc330005a8804c080006b09240080080803aeb0135d08004080332b00af68805c08000a3020f50804658f83c0086,
  0x33ce20012a0800509a6ed5c80480808f6500348c809c08011a10073bc8032080007f02dce0804c552d08001e01b87c00360800a39255660800c08cf280044080036d20a7c0802a080009708000bf02d49d001e08001a503d310803667c864000608001fd011be8800408002c504a4f080960800e3564976480140802ec1002ce480d0087159900009c81dc27841c014a08000ad06f9108048080015d014e60803c08da8670000288046335acc00501f1b340348026804002a080629f001e38802808374b30002288030bd2dd80020295138001008000e3019f98801a6015040010080178d00102c809610b64800721b91a400380a2634000a08000a7134ca0801e1129d4001202e2000054098b99b00001880c808004630139288012050654001c8bcc2c00660805beb0027608002080034703abbc801c042fcc001e08086800480efc28002a5d2c7c000e,
  0x49cfc03dc29e6a4020693fdd800a008009850db2e880060f266400720803e63001788805c08012fd001d60803c28a7f8009038bd4800280801d5301e5e880440805827001fd0802e08043a50042fc800c35df5400549d409400680b82c40010082214d0003b480320801181002e00807c092118004208011473287ac80a86b78f4000214ac50005808009350b8f80802a12d3bc01640845bc03d801eacc00040800f5900284480980e45d4000c08329c50002cc807e0807c81000cb880040800233b5dca0804e0a17fc000c2309dc000c0800c5f009cfc811408122c900012c80500804b4300777481fc08003d108bd64804a260a40001c08362170001688018083d8f700022880140355f0002408004cf0033b8800a081947d0012fc801e44ea58000e085965d0000ec800a0f4008005a080016712fa2c808c067d3c01a807188c0356,
  0x8003cb080f8480be1e985800180815797001548801246794c00440800b57383d1c81de080006b080039703fbd10252abf9e402540803cf7007a2c800c080202d0201ac801c042f8400e008131b3003f94800624ff98002809b44390000188020712bb8008208000c14ac784804a0804135007700800a0837fe700033c8030205e840050215cec00060773e0005a06907c002e080475d007a10805a08003c7a972bc80e00800509008b34825e0850b5b0001a081d40801b37011d9880121f714c0022080b2130007508024090c18002a0837c9d00009c803c0801d63003bac80d8260c340036080005908000e51c6f210012bdf18c00184d56bc004a08001df06b5888010080099b02b9388008bf60c8003a0800a7f17de64800ed5cce8002e080333504f254801408002238c6914801c08018d9002064809008066eb003294816a0804bb301c8f8804c05a870003006d2300020ab121000a2,
  0x8006b901a7c482160800ae500bc90803a08028f700a4c4802c021d6400401068cc002019a08c002808001011a6274802cc6f2a400a62000005dab350c048080285d09dec0807a080062f01cd8c802447543c0028080014b04fefc80500803bb700652c8058080075703d7c4800c6af73400184e4bcc005452a6dc000608046b1002a1881f4080079f08a080824adac51402280809113006a8c8008082be89000ba48030082b26500016480607e1a74001c07d904002a080298f002d60800eab961c00fc08047ed032294801c047de402d6082c96f0000a8806e1655a400543caccc002e0814c1d0005b8802c0800301058cd0800c07b9f80004045ff000b01042d0000a074e8c008c0204f4001e08437a50000c88004073bc0000e080026b00ce14803608001f708002e7041e2900640e02b0008c0802c2f001198800c0800175532fc080c60a9d140288,
  0xc3a30002401a42800306229e8000608858c002e04c4a0006e89bafc03a2084f237000140800c0800277832928801c08004a903cff080180b7b4000444e6878004651f63c007e085dccb000090802c7b9998001635abf400a408001bb00d9dc80420801b050422e080e20800611b23eb48026085b56b000290803408000bfd17018806c080137b0015f0802c080bed90001d8800c0801069000fe0809645baac014a2f0f20033a0806ee9001c5c8180023f4c009e0800f6b088d50808e07500c00240800481c2a4d4802c080033d3e294c800408322f10002348018190ddc002008074ab0004dc80a60803533000a50802008020c5004f90800c080b46b00257880060e761c002a0c1ce8006a2468f4002a0802527000870807a0807f1900040c8106080020904c8f080ae01af4c00180804dfb000504801404cb2c00f00800287085b6483cc0801dc500196c8054,
  0x8100b70014648066080327b022a40802a081830700069c8038080a65d001144802292a198001a0800199009664825808051a300439480b4afec2c00461478a000020800a752152e480160d0cb000c81edae00046080013d1b705c80920802501001090800c535a68002e1d0064000e080404300b7e08048303670006c08005a7108f588354080041900475081620800223006b74800a0801c3d05c92880660807897000294801e0386d0006e08003290593bc803a08129e5002d60808415bb9800e008002cf01c9b880041223100024830da8007e08525a100030c8048080bfa10009cc80061b3db0000c08012970280c8801e0803437000a8c803608011d1006390808a08008e90c0384803c0803bcb00ae84800c09b2df700000c8026080074f003a40801c0800fa71ed45880123d9c740066bca9a8002008014990010e8801c23b860001e350a0c0084685974004e08004cf2001c08068,
  0x42c04004008002c5020dfc80026f0338000c2829b000460822ddb00063c80ce083121f00005880340800edb120de08018081bdf700075080ba09351c0098b39ccc04fc03adac0104080037702daf48034080023b007404805408205c00380801bd700260c805408003131779a48012711800003c04f928004212b56c000a08007d30443d0810a0803d37001ab4801edb6b6000f60ebc1c00280800d3d075e04800c19830c005c01a1040196545cb8004a0d423c002e0dedc800020a24c400a80800c11045e0c801c24b9dc0018083279d00011480322bde58005a080460100abac802e0c06d80018080f44b0002e88080080bae30003e8808ea4817c002002153c00240826e37000c44802a1bbfe000b203c654048c08001c10146ac805008005fb16244c802e0800f0b05b518802008032f900df28806c02e6d00082,
  0xc158f4006691f8f0006c0c0468000c0800071080008b1ddb4102d84c1f3001d8089af37000060803e084a3bf0000bc80281b0e4c00720882f00038080150b3607c08058041850004e1000869069564c0260816c670004488142080057705427c8098080017b03a69480600805e1b0011b48048045cf40022080dc93000660815008000e901eb408120b71680000c0800d69154ed880181349880062081979b000094805a0214c00006080181d0033948006082f4410004188078019f1800644e5cd0016208ba8890000848480080007f1ace44802a080160f13681880b010d138000c04a9200030030d00007e05dd3c000673a578001808004fd00ef7880063a1704004e32ab6000702ca240001408031c700e7b88052c1211400ce08001f70a2a8880d80805e3900767880a09e965801d401d9400056080146b082abc802208001190247508002,
  0x8002573f0bdc802a080684d002ee080440800e6b0ffea881c205626c002e05cd48029c08002dd008000801208006f102a9a4803408002650ad58c80620b5bd0027403ad88001416c8200048076f70004607f9a4006e080074f00d3b8801e0870e2900015480220c4548010432dfe0003a080cc9b0049748042a6aaa8006608000e905114480540ee0a4006cab881401ca080025136ea98801e02ce0c00041aabc400060800125080041b017ef9000e08005770fdb8c80ee8ea40000240800a81a9f668812809b2d8017a0398fc003c8d7604035a080ba790019288072080813b00041c8060d0424c001c5d84fc00020935f80028080015b01dbc88012081f3c00060807091001ff8805a05be9c00560800859064708805a847a2401de080358f015408806608009070e0b8c800e06065000a63000005350ebc802007a66c0094,
  0x80384b0056dc8066080001778cd2080e042aca00090707c0001a4066158006a08002e708005510094bd012e082fd43000398822615b364001e039300007807f350004e059d8400928a20b001c88023c000126c7e44000a07a5980048058bd800620802ccf000d6480ac7e9e4c00080ffd240018080110500124c8012128108002208185b10004d4805a080046913338080300544e0009609058590000548110034f34004c8c1b940198080457f004c74803808006cd0031fc80040cad1c00320800655019d908226551cdc01b291108000880849f7b0003308014021058002abd1a8c00300b5eec0010080013701860c801e0801039001848809c17bb0000660841bb500009c81f404ef1400d0554e5c0014868ae400fc82820c001c5453940008080042d2850f480188437540010,
  0x2f81dc005a06c76801820802a4f028514809a13296002de071b6c008408045770065cc804e08021c1000ac0801608003df11d834807a081bda9001420800a04ad84005c07d86c00f6080aeb9000fc8800c21ee30004c080017f0d88b8803808006a100227880882f3e3800440d6eb00024c4d9d8002209f06c00a403169c020e08005150039c0810832d870008a0c6f0c000213b7e8002a024664013c08017f300119484040ff3c4006a086789b000090805008002a5007250801c08208010003a880660802fed00081c80420801ab1030d6880080802e0102abd8805a080033501636c8036026608005a0800fa3028c5480420813991000d60808201a244000c9836f4002c1607a4002222f96800ec09c7f00112080161b006c6c80ec0b617c001008122ad000384802a080020908005e7006de1000c17aee8001a18b26c0034,
  0x80be5b001de880da08020fb00dd5c801608004cf06847880362dcdec0014083a1c000a08049ab013d10805008002ef008d708048080067f4df9e0801c536aa8011402ba400116118d2c0030080b6630030d4800a2e31a00020166ae001a2047cac011604e730018a08004a307068c80b40800f0d018e0483b4cb28840026021740005a03c76400540c64a5500000480161485d8000e05849c005408033ad0723ec800c080143321b3b480460802b310565b0805605008c0090080bf930003dc804609f3d800560800c070029a4808e080042d146bb0805604f1e4005208002e3107520800e080c7fd00028480601684c40012a05ca00010080008902ff40800802cd50005208002f501c65c8038080132d002954802208001b109fc4880c81963e8003608002c5080035500fc5d00ca1337880018082c2ab00010880540800c5b0085b0805c05679800d6,
  0x8185ef000210800659bf5c00aa23f6500004123078000601e33c00660800dab0020d0800c0446e8004808205ab0005e8802c218990001e0769cc00640803a13002ebc80f608000bf08000c10f1d4100ba080041907e48c804e0802653008e50801a70690401b608d0a9b0000708034080116f00c8b880e00e3578006408011f503f42081040800d0101421880880883a6500013880181c9938015e0800f7f0092fc808e0800607016f8080261f5a3400400f321c00080801297003e6c80b808000c711dd14807408018a72312fc81720807703000bb8800e24965c00ea0f2488001837062800960800e6b00329c8070712c5c00bcc35a2c00c401d94c00420800ddb010f08806c03f1e0013408005db00efd880be080071f132c848104080131901ec94814808060df016efc817c0800cb90340b4817808000bf04b5ac800608003e50138308030080020900e490801a08001a301888c8082,
  0xc85e000200800c4105b9a080840846c610000b8806a06dbcc008c08056e701fe0480a608008230daa6081700801591037540801208c7fe50000148012080037301e03880664f3364000404548c00f6088f680086080325900541480543b977c002e08001e708001f701bc79016208079c900246c82a0041eec011008006b9a6132c81480801cf314eb3c800802b76c007c080148d02c76c800c0808f45002334801208004b1007d108044080064704341880cc02e19000040588a80036080a3e50002f4800208005cf0e62b880360801f9d04448c808808009d93e172c80680800de7029a1c8018080011b08004e102232505dc08000a701f0e4806c0804f8500b1448034063804005c08004b135ea248022080001d080001f80d04900f20800065080023302795d00702f06f400660807895000c78803008000e9052ea8800c080446502856080060803bad001464802608030230175b8800a18960c002a01de2000620363640052080002514b9c88084,
  0x110764003c08000c101cde48010080094365c55c80084e38a400040724a400980732d4001202e6c0003c09c238002808000c708000fb03bce900980802875000f0880180809509000e488066045d6c004816c4a4002a02a518004e08016f900173c804e08146b700055081624aebd4011e0800083072e70804a080036d03086c80540800dbd01187c805a08001b119f0c08078080159b0053b082500805bf30011d0805a09b49c0002091e9800f60801b310604e4800608015d7036700804e080ac37001c3c802a27431000040233880060080283d002d488056096a6830000148034080082904adcc80da080127d009380804e0414dc001e080434f01035880280836f2b0001f880b60800713a4df448022048a68018203f8a4013837a96c01d824fabc02de0801d2100aef880dc4beaf0001875b6a000320c789df000004800a027708001e6cb5bc0006,
  0x2d930008a2b6344005408004c101d70c805a08cb8000d821fed0001e9dd1cc008a0b4480000233e3fc00180d8254000601c0c0004e080027701103c800409653a100000c80d80808ff900020480ba2af0d804d60888dff00002c806608009eb0509008006080089b0225c480c6174b3800c408053ff015a2080300800301047280815e0256e400120800097080015b23c4e100361adb5c003601d66800348d1260005a082e44d000474802a08042b50342488002478f1c0004081fb7f00096c81400987dc00e8079d4c00120810d27005358800c01d4c00014b161d8000c0802ddf0056808064a29eb8003001d088004a0db90400ae882ab8006a667c8c03060807d1b00db1883124fc94402b2080003b0800151114c010012082dbcb0000fc803808002810ed13c8022080017f08002cf00aea9008a080013d080068500dd05001411939c0054,
  0x24600004a0d3e1c00302403ec00120800557082b28804808006f102235880220820267000084802608002e701892880060800ae7003db48046666a50000e0801a4d02237c802a08cba530000408022099fe1d00000c809c080364f07824c837e08002093ef9888056053ec400060800281012070808ac26c74002a0376b8003a02328c001e1b1fc800500800e4b02fee8810016549801161e78ac00d814253402e83f72340016225f00000608006a1a82064801208093e5004410801402a668004219682c002e08004cf0a0cf88078625818001443549000281040a000501705c00324081cfdf0000f880dc0802d1f0294c0806e08003fb080058100536d019e082a4790000f8806a0855eb9000084806008006c50a887c805a048c60002c4998f800220802add00183c802008273430002bc80220801a210141c0801808003fd91f7108072148074001e,
  0x8b34c007c0371dc0104081c5d10001fc81a808008ef0a319481500800751612b7c801402a94400180802fdd00295c80100805071002ff4805a03b778003c08013bb021cc0801808040a30507f0807e0800f6b0011c480b0037c0c001c333264001e083b7850000c08014065648000c090800006c9d8098002444056000725c9ccc001e08007cd00c140800608007130ab04c828c042aa402240ef56c000c08103cd005834800c08009ad00ecec8034141e04002c0801e89004424800c0709cc00161043a00008080d9d3001810800a0801d890d06ec803e0506800094080ef1b00052881f4c59950020208000c10d2d2c810e68c5b0000e022bac005a244a800040077a00003c08003590e9ec882540803e65001de0802808010f100105082403ea69000360801b5502a75c800208013eb00442080340211980020373508007c,
  0x824d0d000228805a4cf9740014764bb40078082702b00005c8010a67a840068080179b1801c481780800503010fa48468bd7224000208006530212788030034958005492a010007608002a500f744800e0c33c8004003ca68003e080188501246c8016080005908005d1028d4100080800d0107da50804601ea8c0288080e63900051c81328f853000380812271000640801e080123100134c800c0800e3b03ebc48046085aa0006c08037f1062868803630792c003208009a300f518808a08002570067dc801e99d418007e6e5eac00a20804fdb00372880366a5c1403e20863880018090a74100001880140b6fe0007808000c13320f080d00800805002a30802c01bad80040066fd8001aa272c4006ac502b0014a080010f077de48096080016704f47083360810ec10003548026080a0e5001108800c08000df080016f0a95e1004c635e08000e403d0c000c,
  0x804be9002418803625536c001e080183b19e6c080540800d69001308805a01c79400d20801459027e40800c03478800780801bbf043008801221275400f01a56d40006081e4f90002b8801408002f900f58080ee0d898400a823d9e4005c080044f003434805a2264180016b5472400680801ec5003b54806a08b3bf900004880923bf114002a087bda5000160817808094b500ce10803c080156706631881bc08000ad48dd4080260ba914009a0800097019bc0800e08060f5002ca480340da37c000808001cf5ad42480de08f37f900005080d00804bdd00213081fa0804c6103d3cc8270ab8bf4000a08105cd0024a88060080554f002fe880740800a7b03a340803008023e30214608022080983b003e34804e080010108001af090d81003204e28c000c679714018c08a1131000034807c0804897044bbc806012d104000e0825b850000688034080013700ca50810e6a5a5c004e08042f1017a7880c0,
  0x80009d0745a4800c0583740230086e4f70000348192080044f006eb081180f49e000e6067d74006a02418000120801ac9002fdc800c080032b004a4c8012cc4620000c11bcc8004808001b10a429880260804a890090748058080d7db00033c8006080021d0e409080080802029000920802a08009430a6dfc804208000fb026cc880c62154ec00960800eb7186ef081fe10dc2402e67c7478003c08002dd0883b08170080050900a250800a1fb744003c0800755004a7c800e08000c54afe2880104fde98002a3b27ac001e117948001807d778002609da8c0088080008308001b703cabd005a09109800b0080098f03cc3881aa9c8f2401742d3acc00120849af500048880be0801c73000b04807a0802ccf000ab8807e054f34001001fc8c00182beb94002c08057c500032c800a080dccf007890800608000e92116d4803c0329640078080083f00b034802a,
  0x800a3124096c82a608022bd000d9880440834741000070801e0806ee9011c3c800abbae20003c0809199006348814c0803d030007308004081066d0010c880240800c5f004740803208070ab00d7b480180817d970001dc80180802cb700877c80ba0800a39001ca880e24e3dec00200cefd4020a08004072fe75081e00219b000580800049080022d05a301002a13f8cc0056065e00007608048ef0003cc801a080cbd100346080040803ea103a9c880c21dd25c0082468e100038096bbf5000020800a0674dc0036080048b0092a0814a3eb92c00ce08000d3195c1082040800a67030508821a08002a5017e74800808001010130248028080094d170c648054080028102372480562821c001f2543104011408000f10fc584800a46ba200006a0fcbc001e04954800500803fe90011a880360800ffd328384802801c53c002420b9bc00501ff9640036028b38005e38670c00c0,
  0x800125018bd4808a093b200136159dd4002a0800a6717e6e0801206264c00bc08000e9b3fb84800612cb480166067644002a08002cf5bef48802608135d7001594801608002690263a080500d6480005803249000502f2c10002e0827e95000984800e177718001c45858000260c959c058608001bb1e6648802434aa60000608000c13650dc80320d2bf000405a7dd0007208011151a8bcc815c0800e274851fc80140809f3b00d6c4804ebc6cb0000c0890b090000c880120b90e400600802a130cbe8480240801ce113a7a48112080014b00c04880140801f7b059800802e06d254001e080310305f89880800840e8000408003a9039660801e0802a9d00203480ec06c2cc00cc02ad5401b40800239080032b0261fd020c0c6364900000480460709980008478448002a08190c10017bc803a8034f0003c08018a701b288812251fc3400e8,
  0xf9d000018d2cdd000120815c790002bc801e173d1000344ff098006004a898005c0807e350005f082d48d469801dc0809b93001c70800a0e847c004a091b3800040802867004c8081680822f070003f08018080085f001c8080c603b4fc00c80e2b1c01240800d790071dc81ec081169f00033c8008cf2cfc000603263800780800a99038368805a2c4664000a0e9670002c08004070d07488010081d8cf000408807a08d194008a08111fd0009d080e80812b7b00456082e208004b10164ac800208000b5143638804632c904000208001b10a3a188048025e080036080188f001d84820e12b130000e6d74f4026848e3f4001408287750000a480180803b59006b1480340fb70c000e080013905c678805a08003290079fc803cd9d3540078170e3400960910be1000020803a081e35300009c80480803991010044801208015410015488122,
  0xb0730c00060804bf702421080023180940034b3f124003e089f5d7000088800659207c002208d62d300001880065d41ac006852f124001c8f379c005c12eb640018080169f000c348042687c38003c08002b302254080a80801a230182f0803c0800e170120388474094518d00001081b608aff7b0000648022d75c20001e01d2ec005008008db00d924800a0805777000330801a02be1c0096236270000408015b5000b58805002bca800420802b990018c48016477888001e080006508001bb06e91d403e080375d007180801c1f86180008080005308006b9040e9900be08000d3080038b0515050096048b70005a0800db7160b84869c45c81c0138080020b0b6fac8026036b38008808003cb065628801408051170037d08016080078b246684806c38553c006e0827b450000d0801e08010c108001480420801c4b005a70800a0803457058cbc80c608005db0403b08002083e0a700005c8036,
  0x800f67147d1482c60800295382250804e080b105000dcc8006080b1b90064b8802e080166d19a0dc807208013930931688108080015b0b5bd8800c12e760000c36d30800f204ff94004c08011a1064dac808a0802b7b00358880600830265000678802608005bf031ebc802408129610023cc800408032f900162c803e081af9b00022083840803b23003178810008020630017e8801408042530007d080943d50a80068092648002a21a8bc0036042d78002e041bbc007808020e7000eac80720bfd48009008004ff4dbd88833608085e1011fc481024dbf38001a1b359c005425a96c006a0803dab037518803c0804e190016b0806e1000065c1200480100804a4502f3348008038ddc001ed7be5800060800f4f00352c804208005510073b881c0080716900049881ce081d4f10000fc80ce08016db00be00803c5cf4b80036cd4b7c000608006410039d0801823612000606a4aa00052,
  0x5115000f6090a73500003c81f4296c74001201c02800423a830400a00846ad100008480086ccc74012c0c4244002408012b90153d4811e0800a9900d2d880447f5dc0004e0800af3026354807008018f51e4eb480ba080013d020310807a08a12400a0306b6402e20807c190025688050080857b000328805e0800449023afc8012080296500ebc880480802e57006c18800c080019109ab3080140800d8d016088812a3cb37c02d80800529045b8c807c01dc340030080085d6a5b6480380800b230030dc80540804643004fdc801208004550d98508052039654006208022f70554d88040071d4800da02f374004209553d5000010801e3e18fc0022080010f00d710800c0800eb10136988116680df40312076588003420c100003008014bd06ee20801a09ee5400281ab9bc00302c871c000c0800b5713f98c8006083aaf300007880867b013c0088,
  0x800bc300289080be0800679007a64803e0822b4d00069880402d4c980018146ad800140b28a000644ebc88001a08066b9000a6c812408003b308005ad003ffd000c01b90c001a08e1a8b00001080040803899000498803e2a1e7c0018080111502cb54811a0a061800ea08a5acf00001c817a1e752000480938fb300001081205c82b001b60800737619d7480a82803f4000a08000294ebdc08024080050bbc164880240805897000e10802a4ac99400f0080316100063c8066169650000608006412d693c807208002e30057c08132124fbc011a0210a800f021ec2800502750f80070bad6f8006288f9ac00061bfad8001608000a70390e48096575760009e080025708002590067e50042ba94a0002204320c002a08017cb29e758801208009d9005bec8020080010f183094805e0e0958001a048c4c0066086d22b00009880c402976000d8,
  0x8000c7035bb080ae09c084001408003b3530f2c803606d0a0001008031c300240080ba086199100003c8162d0390800300800337114be8800209d624002e30793800de0800283051a7481c8090b9bf00002480b6d24510004817d340004e08026c30018ec8052080164f049f808362080e38300130480280804fbb013e9c801a4afff800a8085d2db000098803008001f3028c58803611b7fc003a0847d6700031880140803bcb00068082f87b9330000c08003d7040008803c080080fbc9a00801a080015108001eb014e2500040804a810065ac800e50cdf800400529c80038080534b000b388064144990009208026f5019864809a023298006808253c7000218802a08002cf0064e4807e080036d03c988c03c08001390235008034032c8800800800d030021e8821ad9aa3c019e080064d05b2d8803c080181d040d10805a084441f000114808c226c5401ba08659f9000030803601afc4004a,
  0x42a3800320a779400820831c79000090804e01a0dc0032080f763000490804e0800097080051502e1bd000c0806a7b000394804608000950297308060080a213000270809c0802e9d006a0887e808077a70173f880220800e3b05e134809254bc00002413e8d80094080555b0030308098080474b009620802408001d308003f1015a1900280800dc70143e8800809da780034a5fc30003e0823f53000464800c080076d17f1dc801e217880000608018d905c314800480be6c003808004cf01dd1c803a02c8c8001ec1b8ac005408238b5000084802a086550006c024168005c2cfa4003f608016eb05b954811a01cde0008e08000ef0129b480260801de103194882b618f0b40006080082303e94080960800907006504804e1fc5a8002a070cec00320215c0001208008cb0022cc80182615cc00340800125016f748056080465d008b88804e080980b00203c800a2d9e88000c,
  0x1102bc004e08ecb570000188020080bb6d000ae880300800757149168803c337ab00070a4b890001aa9930400220801849001968800e0263ec000a0b3b3800380804b77015c28801c6174600038082f8a9000170810029b5f0005431efd80128100094d0024e8801c08005cf1aa00080560b203c001e145b2800d60800161010efc804201b588004808005090126d880181cfc380014080017502b4008252083b5af00022c837e0977a8d0000208012082980700008c80300801a210a08dc81e40800373bc32ec80620617b0000c0804cf100324880060583e4001009ffdd700000c800608012df13830080fc08000b5037c68805a02622c001a01e7a000360800a7502761c802a080018508002bd05d22100a8d0d1b00010084be270001b0801881fcc0000c089bb79000048809c0800a3d0cc330803e0800d210031cc800a080166f001260800208005cb004c6c806a3d69680018,
  0x68638006a0a21d400840803dc902b98c802408001bb0dd22c8098122ce40012af7890001608002d703e5bc803285e3a00046084363300012c815888148c008208001a3080032901e2a10062084504300005c805208010854fb22880260808e25000be48012080175d01aba880300a13d55000008805a08079ff0003f480be0804d270342a8806608007cd002f1c802008091bb00962c858c33da340020119ac401124ad0f000140809da900095880347072e000140806ca90015b8801c2fe140002008031610200808012079b14000407c9bc0012030cf0002c16a0d8009a045264002c0828e7100005c809c08000ef08006a30204d50070080155f00639c80a201f1700030080016708007f700fc3100181b456000b4047e68004a08003d11330fc800ca3008400cc08006d31b1e2c810008003d75b1cc4817c0801741002d8c83b808007c30077f481ac080023b00ddcc802208093950003308096,
  0x100002b1c77fc817c039c2c02080bf67c000e0575e002d402326800b6081e83b00036480ae0c2d5000a65574b4003808005db00305c800c082a9790001e480460838f8300075080120801231086de4800808000470800259053cd50054080028d0630f4801c080017508002b3016ddd01ce080003b0725a0806e08161b300146c801008000d30438848018208fec001e08030df01b7f88390080001f0d96c88038a963e800b4080149f001f40814e08002830677ac8012080008308000bf8b9e01003e07af2c00766b49480020284cd80078086e58001e09b9e40004080af75003dbc81ee12ec08003c025a50001208002cf033b6c80220800c950d37888086080006d0b92348048082c7c100010480ac0837add0000e4800c42bc04000e090140001e08046c90277e4804c080071f01d6f4801a02118800b8037ff8009c0800e9506cb10848016d430007a08008c30fec1480060403d00054,
  0x15b60c0492080006508001d302e40101b69f2d34004208009770084508018117460000a0ec55c00ae080055d1076d0803808007f700da0080161388dc00124389f0000e080012521bc4480640a3d94003008006072d2d3c800e080061100a45080a0080030507cd7080720800137061734800c080023900740480180b93040012080888500d440806c08021b50705a880986b487800340502b0019407752801264b626c000c080353306215c805e08007cd11c7a880060800c0b131b74801a080023b0132b8803a080649f00e814808445e82c003008015370017dc8018c78234017a0800241259248805c1c0c9001f01043d000f0080179f019ad08014799aa800b43593c0000c080033bcf3ed8800c08034af0004d0802e01f40400960803a3100f2288002080442302c344809a080210d002f708012080092311e1f480f25991b800460800067590f64801402e87c0028,
  0x802eb7051d1080123427340088080f233000fe4803809838c003c08267d1000c44805e02b7b800120800fef001a3480021f8e5000300801aab00205081180233a00014082e3570000e8803401e8d0003c08060df01b6d880420842eb7000384802c08071330009f482f8143664001801b21c002008018eb010ff4805a08190cf0000c882be0801d210306d4842a080059f55a9e8800ea09c94000a7e5e980024123120002a027bdc003ec72bb000423e01a400a0080082700879c807461520c001218ef00002a903bbc00280800e35001e54800e080144d011840801e081653d00012480220447c0004e080114701feb4800c081656b0009fc803eae3d70008808004eb004380800c15dea80026082a4cf00008c80b40d66b400161673e8003c05625000240812cf7001788801e0801e4908247c804a40509801aa09aa4400c0,
  0x8000bf08001c1053a9101100818a310002f0800a080004f71ec14806008ca0c700003c80b60268f000f00800bdd6b705080d00755d002a808000951149a08030080181d066b8081da21679c00788370bc000c0d912c001208030fd00076080ba03748c00160d2f00001e49947c006608002410400f8804e080083f0033cc8002080151f002ca8800a01cf2c000c080005308005ab074575006c0800925097d048020100f4c005e080082914509880960800089c687e48084080189d27f09c80860808fb7000cc880880875e15000078804e080592101c26c805c06322c00340800dab1fdf7c80261b530001740800623015058800a13a87400800800b510095ec82560808c9f000588840205351400540c801c002018336400180800b57056f8c800a0800fbb128d78808a15171c0092129b30000a08023b10057cc80020800b2d0256488012590884005e218868003808003773cc2a8800c,
  0x824f890003c08032667f2400162691f00014321328000631ddc4000c081139500184c807243ec80014a0417a403b29655c80036ab2a6c0038a9bf6400820a49e800444ae420001e497d7400de960b680198080457f0019a8806004cee8001c0800305039c0080420b0d3c0032423a4801f808190fd000298803a080384b044c64800c041dcc00781764540006021060004202f064001254f138001a08017a509781c80820bb2c0007408017090319a8802e08006bb03b5ec80480425dc01700800d210042f48396022820008808005cf00b25080d808003a91301a080480edc30002608000830a6144801c08004c1023364803608065a101fe60805c08025ab0283288012080564d0008b48042080041b2350c0802a100020b0563ec804e08056710008508028425100001e08334430006e481b2080019108008ad00a8e10028,
  0x1051680026080056508007db003b2500162e61100026051a0400d6836b0800ce08a14530000dc84960800959020070836224db8c001608023330f9cc080508a4be0001c0802c81050a78800e5452c400125bf91800160803c4f0163bc801a083cbcf0005c8802808a6d80026080ab0b000394806608000c7080087101b9e1003a027744007a084633d000208803a080055db9052c803626a34800da0239ec00040802e57078ad4800808014bd128d8c8028080d4f50004a48056080030500e5f080700801c2712bb50817608539b1000134802e08043f900b38882281d173802d808e6e800be021b4c006e0800a3103c41080580800c2f024c6080600804f750037e0807201b3fc00e008121b7000124801608006fb086490802c0800bfb2decf8804802cee8000c2344d0006c080009d018bc8805a027e0c000a5084d00048080003d04ed20815029c0400090080223903d9e08030,
  0x80a535001288803a0802d4d0004ec804805253c00240803bb900327c808c0815f4300025481bc0801a3f0ab8a480ee05bd1000120811fc900336c8096129ea00074041768007e08004fd03ed14800a0800b03049bd8802a08000a7ac1f7c800c08043bd00450c80080802ba9005b9c808e7c0170001a277f7c05ee080065b0f8e4080d81a1e300046024e340006084409f000258804e0803ed700513c805008086e9000d6c802a0832db5000898801608449dd00039c802a08006fd007c08805408039cd01fd40801408032a700126880340fab9001d008f3f000cc77e858002e08010f303d074801208031c705b278803c080538f00b580801236fe3400623e0128000c08000b3080028307cd8100160883b8d00002480660c41b80026d19a4c000a080020b03cd0880120cfe04000e3dbe4800823f6c8400084a921c007e024118000c080811d004c4080040817bd900040880a8,
  0x800ab5001d60802a0800c41638e2480c620000054e104081721af25c03ec08006230871fc804ed9cb38002808000950800139065f290012080006545bf6480326b9bd001180804255009ba0802c03db2800766f195c0084080010f0800191041d6d00560802159000b1880ac080002f076ad080020805d1900d9cc800a08007d30064688014031db0003008121e10027508028080023b16a9a0803ed7974c002e0b95c8000c08017d500e43080b008006fd02623080360802ed300649c8084123b3c00b80c155404ca081400b000718801c02e620003206670c003c0804fb70169ac8006080a9d9000608800a0809f8900264c803e0801c8103ea08806c02e4b0029eb5dd9c006e0801997001858805e080dff300066c80b608021b50039708022029bec000c08023e3001c5c801e0803637007a588014025b70009408005f300b898804808000c501fc98800e06c8fc001008307ed00021c800e0800685712c40806c,
  0x8006f770d79481480611dc00180801e9508c2d48032c1087000700800233006ff0804208004ff04a04c80c0081227b0011ac812ed207100094a75668017406966001a4080485b002da880c60293dc00020dd5a8003c0800577013f70801c082fd1700010880502f56a8001e080064d0210dc800606c9b000820805527003234802ccbb684003a08001cd0c13e08048082ae6f000270800808002871aa040808218e0ac00800808c4700af0483ea080002b0800359067d690046c88c140458080044f051bfc80280252fc0002a2d468001c0eca600024052ba8000c0803b9f02ea40800c3e95f80014080008901b380806a083a9af0002ac803813f7fc000427d9bc000e081402f003ad8804c3640800042030aec008c08005ab00e564803a080059916e150806c080004908000df395509006c048fc00072094f53d00000c8048183744000e080b93b0005b08048,
  0xc04da0007e08000490645b48054040824009c08008c369882c801203a6e00098443db00004080349d0010c8801208706310001ec8038080040704c8bc800a25f74000320e04ec01180cbde4000c01f6440012080187100381080724d7414000c08087bb006f6c803818734c000c080aef500442480b208001fd102228816284569400800777bc008a054a1000820f35ac00680cbae07000004805a0803e1d0004b88012080016701e7ac801608033d3005b38800602dec4005408001a5080050901e96d004e0724f80602214a4400c6089fabb000038800a08007bb0075fc8018080743f00090c80382d874c0042071e40005808006851b77d08012a89ef40014080af7f0001cc81060801d3f1b8268801e080b1bf000594803c09c1d9b00000c800250ed000040080326302fe80800e5f6984000a01e810002408010210010f88014da22a00066,
  0x326f1000266436c40018b6557400220801855186810801a083a7c50001e4803a0a3248008c0aab70003a080002f080022d47ecbd403ed1ef00002a056d8c0006080003b08002ab1223210036055fe4003a08132d90000c0803008018d7027060800808067bd000bf080240f3038005408021950117a0805e080f3d1001314838002b45c03de084cde30000e8800c08083ed0070d0800415184800ba0800043080004f03bd6d00180807de90019448036024528007808004a95cba288020d7c3c8001e0800083080009d02cc2d0046080fe2f0003c0802a0773040006080026b080040f02406100020800a81002e04805413628c000402d864007e081f55500027080120800d693645cc80267bc140001c0a267801100800f5b038978804608008279444cc800208055e70020c8804e0802f0b0006a4804808048f7006fac82820805d410035a8856a0d7cbc00660795280016080408700141c801404f2c4000a,
  0x800c6d05cd18807a0800a9f00845c810e08b92e700003887540800b3f1d53808036080986b00375c80080cc8eff00000480340be1c4002c01f29400280564540122080224f028090803c581248001e2d991c004c080326b010794801e093a6ed00001880301804f80026080035f0c623c800a49ac28002090d9d8002801e0d800bc0830c7f000820800c03e608002884448800121edd040054082241d0003b4801e0800c9100de9080440800c5f01bf688046080ac15002a9c808a080d01f002d78807208b3f230000248068063ee4002413bcac00180800dd5023d74803432076c0080031a3c004008067510006fc806c1000107076494800c0b097c002a0801997001110801809144000484706d0003667926c00f01d172c077427dc440074080108701fb8c805208003df040bf080300804b770010508014025d1800360f3d840046,
  0x801c2d07d2e4802207182000540810223003be880c23bf78c020a938360028e08001b1100a0c80ac02e824002c08037f3033b2c802208661f10001b0805a08009eb4d481c80061833900008080024100814080108941e000980dd9500028080102b017160806c119c88002408004b11188008042080e9d70026ac801e0cc240002a080d8fb0003cc800808013af01345c800408154b7000114804a0802309030ec0802e27fb04001e080199315d27880621bb02400a6080033d07fe4880c816821801a802c68800d4505df0013c080002f08000ad119fb901d4032c1001fe080109100c98482166fe4a8006c08022030011d08002080037300ce748010080146f01428c800c080259f00db248044087dcdd00004480101f122c003208002ab02ce7880120800aab0d28b4801e080018d0d57e88010080044915f768800208dc17d0000648048a93dd40132100001f36553080405d2f10003c,
  0x2443c005808102790052a480d403b09c000c0801d35004e8c8010600f0c0098091bf4000a1c188000440867f800245a8150004208000ad080014b031f9d002a080296f003518800a080acbd001ecc828208000653e66408078082519f00033080f694fa3400a8165ce4000e0802605004e58802808016c300a698807e080125f002334809004dfdc01b608000bf2012a0830008008e90031208024206568001426db5000360803b5f0004b48042032ec000129e7a9400660804bf103e75080240ee318003c0800e2f09bc30807202a46400300efb9c001604e720003208008bf76f364804e065ce000d00800035080009528578100320359e4002a08027d10056a880240806b8900c880806008003fd0046c081b4080008308003a907f3c9007a09006cd000044801c080267b0479648020080051b0045d4804c08000b347130c806008010210483248006080102504738880204543280012,
  0x803941001a58801a080020908002230122a5001e081d33b000788801848dec80048080b2a9007918803608036af0198148018cea48400ae0802a730104e0803a60faa400541a0d3c004201a4000036080bd41000d8c81020800e714ff770870e02364c016808579290000fc803e080353307f32880180d0e980024080836f004ab080120801dc508b52c804c087d575000024801403416c0006174940000a080477d02d384800e0832ef700007080182e89a0003c0800a930192b8805a09122c006a08025cf015d20802c86dd5800040801d21033c00800c08013c300103880140801ddb01c3c08030c16d6000a22a208c00b86b3d5400d8065d84008a056e08021e02e21c02380807cd50002ac810408013571222dc80a803212c0118080007f08005cb021bc50014080011b0c41e480ac1aa1ec0008020044005e080079f7e33d8804a0807e7d0007b480160802a13003c7880aa,
  0x800871002abc808e0806949002ac0800608044a50224c4803c0801f490110dc800230c028005e08012b9001e84800e080ad53002920802a0803f6700422c8054080062f09c66480ba0b6030007808000bf2756008136080105157132c851c06cedc0018021f3c00a226bed8005a0800aab01d3048074039134000c08138a7000a4c804803199c000a08005173daaf0800e080051b5027a480be080009d08000ef0cc97900020802e6f00067c80161a92380032187b1400103c357c002aacf170008a080189d01e54c802c0814855002e9c800c043d54005e089ae35000030811c089f5c300003883b80815a4b0001f8808c0805e2d00085083a0951db0002602ecac005208001df08002f502c941000208003f501a8b4801806b1bc0042080307907af18805e0808dc5011e5c80900c291c001208011a11f4118801810cc380032080c7c10015c48004082087900009c8014080039707a5ac80840803659000eec803a,
  0x8047c300afc8802098088800fa0800ffd044a9c804209fcc0018808000a708003fd040ab1011802df0001fe081056b000654826c01c19c0318080617900159480280d80e400384432dc000a0971e0300001880026f43fc001c08000a7016d34804a08185cb0002488042080202d00548c800402573400561058e0004c08004e10bfef8800e080005302c1bc80040858d3500018c80b40805a0100e94c80060801db70d7d90801a0803a030071b480540ec18c002208001195921708012080003dac3bcc80541f1e8c00260777f80058026c28006c8e63b000b008001e7009bb0802808000d3080025703a38105780901e37000010816c0801d35101e388002227c84002a0b7620001008039bb00084080540800ad980f178826c080313906e84080be0800515052854800814440c00540800e590de7e480400808d23003fe4800608000ad050700806808295010000d08018080017b08001c900c401000a64845c0008,
  0x8023f9002b14802012302c001608000e909f690805a08033a306fe34801a9bb9a8003c08001d3080040900be31000a1532dc00b63207d00012133114001e848a70002408000b5080026b040e69001c080011b514470805a0801ad50024e480140801613004124802808009052ea8a4801e0f4428005c08045130003b0801c095e38003260d07c001e08004fd013528803c080013700f4c0801208001f30800233016685001611b650003e081574f002d04804c04f86c0048097665d00000c804211ebd80014081b52f00052080b4ad69f8001e81911c008410acfc007854205401e02924e405d6838ac800240defd000364623ec0144053bf4001e08105670001a0800408002e701e2b88012142224005408589310000848032080085f01c768804001a448003c0800e59002d90802c08000df0330888028602bf8007a362aec00220800a632bfad0800c,
  0x8086f50018cc840a0803d03004cd8822e0968fc003401c56c002a0800a49001d40803020c460007e08010c100fd2c8186254148000c080011b04ca40803004c7a000920a12cc001004bb04005c080083300296c807e9f01e80052028adc000e08011272ab288801817e168007205f38c0192051f7001fc080017f6caba881dc084b6730000408024080089b0043b8801e06ebac00640e99ac0212080015b2bb7d080240847e4f0000c880180471e80018080963100b8788016080116928538480661125300024092d48008cda8bb0001e08016070b087c80283a42bc000e2c5a18007608002a504293c801e057a80003008639730000608024080753d008b688092080900d00026c80341fd64c01aa0b6b0804440ba630003e0375040016d50d38001a080f40900035c8070082d1f70003cc809c0a39d402d0,
  0xcd8c4c006016a71c02e2080047f01b758805a86a694000a0246c0002a0800239080030500c14500540800649002664801a6b40d000b80808cc50002a080ec04f1d8014e6c62ac009c8458a400060800ddb002c88801e08a4bc000e0800aab038f30804c08008dd034a58802a08067130009e480141b7b44002ab0b4c8001c0820e1900081080da6b7e840082080253d0c4ba880260d702400720908d800fa08032990004a4842208020630e80d0810e08cb4790000148226052a5800262556c400460801f1b07a5b0800e0e33d4001201a63000180300e000580c1830000608001e7048984801428beec00040e895c00265780c8001208001f700cbbc8052080181d0041a0801e0800185009c54800296436000b4084118001c080078b012fc081ec515e68001a0470d4001006c56400180801c4f087894803c,
  0x80a9bb000158805401c8a0001608008cb05be3c8036359178005abf17a400aa080131902a68080d80800d85011f3080780800c2f003f20808a5af28401c80a4674002e08018d1000d20802a08197830000fc818805fb940268080127107d334806216a2e8000601e6dc0030cc2bfc005205f418004a080c3a7000d3c80b8080205f00105c809c0800bcf01a88c8060029574001a0817e31000c088012080057764a11c802808002ef0233c48038028b74000a0805c2f000b7080240801a050a8e5880445ceee0011808000e5050e508104080019903bbe880400da448016a0d3b34003a0800517252960804208001c9032cf480860c84700034112158002408000710ab720802008887210000208030080006b08002dd0d070103408341800008080293f004330800a0cc09c00980801b7f180eec800c080004303ed5c804e8a8008008406be3000280807fcd0017a0804a,
  0x81b92b000e9c80400803143000d748006883560003c080033b027678802017a038004806cc380010080aa8300a4888048a109e80066205fec005a6c1cc8048eba5cfc01260887cd3000100801c0838d2f00010880240802681000a80806008bbc0000608019510d1c0480840801867000d4480920834721000568801022fc98001e01d4b400060801f67131be080020dcbd400b2080283f02de8880aa416d7400040800509007a7c804e080001f09684080f60918e400380804445003724813e0802a6b0006c8810c0800293008070800e0817437000f1c80422cd8f000d00802335011d9080ba02e92c00500804c990005d4810047f34c02a2032038001cb4db00002a0654fc001802f04c0002132dd80004b33790009c080079f9102a880da050b64014e08206e100028880ba0801f0d136074800c080215900189c8014081a70500116c8036,
  0x807d75000abc801277fb20000603d8fc003c0959df3000024801808034370005ac8078080107b00636c80480801159018e1c8074080044f015374800403b61c007408bbef500008c800403bc4c001e082017900063080b014659000280803445005fa0804e8212a401c811cdfc003818d10c000a08016d9000c3080681ee4e0004001b2a0003803df7000760516cc001a13a8900054115948000a08172a900053480740800b150b7a94858cd339a4012e08016450195c8805224c75c000208032e9005390800604b8d4001641e788003c08002b30082e080380803f3b000bb080060b6cbc00101c5e940044025a0c00049c7d1c00020292d0006c085af7f0000888064cd2f90003004a1f0005a23607c000c0800665711654802001c63c001e08162df00062881c8085a3ad00002880820810dcb0049d48014,
  0x16accc009c08010790affc48132080055108005d5005759016c0803a5b07290080f008003fb70b9608030080351d00084080240801d870074e8800c08006654711208032080153d0bbb5c8004134fdc0026080085900587880060757540144080357d00b47c8334080375d00d7f480b60e7ac00078080177b09db508076080dd5f0003e4800c3e979c003876c8ac002a0800ffd0a4648800608005e72b2cc4801679c6b0008035af100006022ad4001e08041ef000e78802208002a182569c800608000c54cb0d880141f41b0029444367800c60800bb9034e7480d00800d69007f44803008045130011f4803e080059f1fa4a08022081c4410009b48012020ad800604753f8017c080055700574084f602add400207cb1cc000c10d7340034170ab4003c08200f500035480300800d8b1a3bec80200806c290004b480420809d010009888004080002f08002650d16d1001ecf73ec004408007bb2d4c0c8034,
  0x8007d34b43748002082f10d0000988010080050b0066a8800e08018350779cc806a0800e2f00ade880c8080035903ae588046220d94001e083d4b10000f0802a3b367c008a0803e0f0261d88008444518003c08055b7001a2080106892800042080006bc24ad4801e1e12c000440be298005a0804e1900f8748070041064002669e54800161aca0c005003814400ca08001190213a8801a080032900bd6480708ba22c007a08514df00025080ca029c1c001438239c004208024a1000af0805e971d8401f833f27c01ec08000e508000e90474b50320080005304de54802a0f35180060080565d0158c8802e05a45c001e08002dd1155c0801e10956c003607f0c8000c0804357015180804403a1080018081159d00380880060810efb003e2480a210407800301e4e080046080025f1829f480326aa378002a0808c27001b1c801c08029c30032ac8014,
  0x80150b22e0388058085ff800060803ec903693c8014083e56100050c8054048c1c001e080042d0563e0810008000b312396080320800161015d54809c08b32f300001c803c081399f00073c80420800e4b029e78808a2c31bc026e08011ab006798818ebddfb4016208035170667188136080157d0022a480745dd444000ac4da300108221ac000960a6b9c0006057f1800020800dc700a744801808001af00d48480300c34c15000004805a0800745002cc080061a14ac00465af3780018080033b080808802a05925c00120800b6f109800804208022f700d8e480920809ebd001ee8802808004d5008e98804408000e9033380804609b83cb00000c801a084416b0001c0804c333408004408001bb33cbe080a0080089f46e5a0883608009591279cc800608029ab001d3880280876f0f000078802008f518008208004bd0072cc802401b714005408001af08002770113c500421ced2000020291940070,
  0x63f6c005c080b2c70079ac857c0805c290053e481aa2c1998003c3c6f80001c0802231001e188030080048b02c538802c0804937001df0804e574b04001ca60194004e0800b2d008e20805408004433efb38802408059b3003330803c0820cdb001188808605fe04003a0818eb70009d8807a0ebacc00102ba61c004a0800f4f3cc610801e08003d70a5d04803a081c4330001e080120803f3d0056dc800608036e30312f0806203c4ac004608046270011a0803c09523800321c5b8c00100833985000624801a08000f1080038b024651002815c420001408063b300038880887dcd7801a608006170168ac801c04d4540432080195b017dc0825e080007f08000a3027985006e3a66780048080128f043e9880522a5844006006d4ac005c085489500031c802408b78e100001c8010080062f002c0480b0087529f0001548018080341901e8ec809a95aed0001801a3a0000c08028bb0028088050,
  0x800cb929b878800eb6525c002e0800265019410806208be8d300003480100f80c400145b364c0064080099b06fd4480127c9ed8000c0612c000f860703000f05a7a9001f60803dc100096c83da0802ddf007210803408083570032888006080018d014cdc802a08000ef1ac2c88086080078b005bfc80760809ce90036f080602bc170002c080317f001238800a05c3c4008a43a670001808006410038a08012062a9c0020080169321263c80f0080056509c80c801c028a7c00260833f850001b8800a08005fb12f5ac80201506ec000a080273700d950802008096a90001d0801c08003a10ae978806008000e50800191103429000c5717a0004a080328d00310c801c052fd4001e08030670188e880b46698d0006c082681900016880d40800097080058f032ab100069b531c0040080684500900c8002081905100016080120800d130056e4802808018d100366c804401b5bc00a864c024016c,
  0x81fb6d00053880c006b018000aa19034001a08000fb0800269022971001e080033b0ea8bc803a080017502100080180809bcf00093080560383140178080467900116481e808003550130ac80821f9b6000200a8d6000040801d21000d08805c081d9230006e084ce080892300026c808a119b900052080011b03ab9c80840eef8c000608035b7000828803e08000e308001510a3fad001c01e8f400aa0806713000790808e02b67400080800e7505749c801e11b8e8005e0806a9100903c80240802e5702193c800e0803659004dc880060d11340010042eac0018080005306e73c800608002391683008054080207701c128804208023d5123894804e080269f00067880d80800427003648805c9eaf700348080052700424081720827e09000564803008915a3000024800e04e920003ab3c2d40036100001f274e0080080800b57004550809c084597900003881fe81460400a0080044910fe2481083794940012,
  0x8e8fe400149b85f4001c27c11400146dbb3c003a35df90002a080715d000264801e838a400050091cff5000020803a080580d0044ac80c008001f301b80484e0080015b04518c81e00803119001fa481f808034bb00096c8012023a1800081af79800361e454400040802bf300b3648050081975900250480be080134f0019388072080130703f33c8038082893f0005d4800c0800167410014802a08017630286288006020e0c000a07ec18001a01a8ac006c079624002a148b28000a0804b7700ca2c801a084928500023080c008002650074308030080009508007d301f8b1004e8b8f340022080062b00c930805c05c9a801c00801ebb0039d884e8080374f008c68803655bed4000a08003290318188074036ac0002a04db8400760800c31136380804a080049d04624c80340801471032b8c810408808690000d48022080433901b6a880960800d03002d0c801806f27c0032,
  0x8fe7003220801387001f44842c50c61c0002080198100277080425a2ecc00a808008690e777c80043c105c003c03b30400322e1728005a08000e5020164801208017b91b65c080545332b801541614f000380800071380e00800a080018514292c800e819d70000408ab09b0000a8804a148e6400340f3e64003608033a3014a60802408114b90010f88074080303b00a190803407d5f8006207268c017a020f5000d8b0ff20027008013373837808036176594029a08090af0001a08054083e58004e1708cc004603075000680803cbf0004c080d6080534b011b7480540663e400a8199344001807386c0032040198001802ce880028080112704aef8803cce5410001408009890436d8802e0801a2d01265480124a6688005a080ad3f000e7c801e080091d0024a880c60800fd10029048072083c05b000048801e,
  0x39d40001609d0ec0012028a700030080067f03e0d0807a06835c00e408020e30009ec801803505400900804bbf00653c804002613c0002080006710cd008004094428002a0c5184007a12e41001d40801ef70123b8800a08000fb02b94480180800acf002c7c801e0800511073f08801e08012c100cfb4803608000891a3460810e081aeb5000264800c671f4c001e08000a308000df028b9100540800955025ea88012080728f003ce480120800f4f0124808206080082104ecec82b6080074509952881280802ccf000c98800c0300200022839d24004a08001d300c898808208010bb0010ec80720801e250115e08008080028d0153108048080013d01afc080240b621800be082a3df00006c8036081c6210001b0801e283c440026080014b2bc9d880fc08007db77fd50808801d580002c4d969800161a5764004e0805455029820806608034690075b480f68f99b8001e080050b004344803e,
  0xb02fa7000008801c032700000208071ef0005ec80240583540106080051702d4c8809604011c052441911c000408019a900156c80380332b400109da2a40014080d721007514800437e9cc003cbf2bcc00d408018550058ac800a517728003c080004f08001070837c101e220c9a40076054510003608021b3011cac80440994b0900001c80760298b00054080007f08003cb04e91900c8080024b011ba8802401f9f00018080016706cb80801248041c009608220c30000708030042310010808e19a900004082080ba1b0003c080062b0ac068801408030c700065080d2080326f047204802808024f7001164803c080002b09fcfc802404a934005a0827e4100016880f0080cbd70046c880fc295dd0004431d878000c07bef0001e5511d40006cfd478002218ed9c009606c0d8001ad6a054033619dbd80162081825f000584826a,
  0x12a52c0048086afbb00005c8064080017b00f6248212080867d001eb084d81dfd60004a08023a705fda4803c0800c3190b824805205145000323494140016083d71d000060806c0800053d3420880a2080051b04dc3481220800617309d40801208003b90c0c4c801e080051710e820803a08005cb0c1c74803c7125cc000e0eafc8004c08012cd02034080140885f800600fda78005e081af6900159c80480209f40134080970f0063f4814e530238026c080baa1005b708258082100001008010c93882608060080110b285a208012080c1c0026292f700028080002508001670695a10008080461302e0f080ca080011505e4ac8050080221b025864800a1ccc0800868f70f4018c187f040028080160f06edfc804e08002bd0a1ad88066081cbf70000b480145f100400de1cade800c4080016100a2c0805a079b0c01820800b9b18e15880d0080735b0002288024080060d1423208074,
  0x83fe510004bc803672ed3000140804409001918800a081f59b000edc802a08005090b3100820c080058f8a0ed8806407452000ba0820095000e4c80d4080131920a61480761216c80044384a100118080024b00c1e08014080b8c1000a8882a408030230039f082303bd650004e23b3b4001099e73c003287d15000720812dc1001c94803008006a33cc38c805a0883021000028804008007c300559880320800e710018ac804c0801733000f3c80362f56b000b0080092f040c90803a0808bd5003954802003c5b40046088590006c06a21802e41f7090000405fef8005a08001f3635d0c810a01b68000700edc60008c0803f8b0003e8817208004b1130efc8180525a2c01bc0800ceb0012b480900801d4103fd5c80080800397024a5480120800611bd1ec8803408085eb000ff0802008015c1022af080820b68bc000803e2c4001809cc8c00240273bc000c,
  0xba29d400dc8b809c0012471468003c0801997000b40804e08950ef0000e481b208003590304c08024c7f7f8001e080055d0335bc801e08008c301f7008034b392c8004e1269e4008445fccc004e08012c110a98880547eec7000b00800191236510802821a800002004664000fca2adf800fa0801f970151a480b60801a03006778803a31c65c0042080125f222ed0809c050448028a04f32401e0020d04002208b3e0007a04606401b0081ad490003148024080101f006584802208001cf0141c08056083d6270003bc8022519390004e0215ac001e0223f800661c7f9400a20810aff0001c88024080009d025620802626488400f6082d673000748828e8ad2ec009a266c28000c13ed800006080035b91800c803208010a3002d5080221a64fc0038080c5fb0008d4801c43206c005a080317f005c1080ba,
  0x80a213005e5c8030987984007228d730004a0b1d5401680801d3904e42481e40b6a9c001e026b68000c0bc970008a08002d75d0b7c8186033b1003b422f308004408881110000808028381510006608053fb00102c806e0800de5006478801c075c90003201a794000c0e7cd400a20803a67013c30801c08659f3000078802c08003fb140e00806a0800acf0d0df48002083227300006880665783cc003c08026c900a91c8012080534b0032c080300b1260000c0253d8002a80a6d40042080049d0522b080120acd0c0028080722f0045b4801e06d2c0000208008270026fc8018a32c14019e969610000408002f5891cd8803e080224f0060ec806c04e314007008108a700048c8312088a10f0000f0800e5fc78c004008401b70001ec804808011a1020814800e062d5800ee080037730072c8014191e0401026603a00246,
  0x8007c901494080248c4858006c154020001801d370020008001a503bed08376080093503152480360811129001e4880540801b23114690802c01a7b800d208006a300430c803405f7fc00060800b15223800807a2cde8400780de5cc005808020fb15ac5c8030095210d00000c806e08006490838d0803c8f7bc8000c0549200028080e2790013b0804808611b90002408038080058f00b0b0800a0803b7b00156c803e01c0c00046083461f0000b4802a0855243000060804208039e500342c8014229b6400a6246a6804dc080a03f000650821608007370a14ac81e60824cfb001148800c080387d007120807008039dd0690c080140800107129f8880880800d21005748803611d60c0044025a6c003a08005fb011220803e08055c902c164801e080d5ef006608802808356f9000168801839cdc80006080005303a2b48012080bf6b000a38804a5420ec00102514cc000c208974000c,
  0x3d9d04005c080050b0040c480fc2ac91c000c01ea4c0180080276b05965c8024c826dc00060800565be0988801608036ad03098480021055f8000a01fd640042048030000c0800b03323a7880121865dc000cbd73a4017a080d17d006018800814b3780016080006b06ea3c801e08016e5022a108018080036d0048c0810e0705fc0018100008321a614805a02cac0000c2e876800aa08344830001f4830a1d6ac000240ac6c8003806f9c8005a0a1f13f00001480a082215c004808a42c02000c849400ae08082b50094b8801808051a10006e8801c080004708000c7399cc10012080118300a5848024199ee400060848c1d0000788032080002b0c937480520441c002a80987ae9000010800620732c00240de23c007e3468e00016080035f009a8c805008058a90008bc802e0800745002958803e0802a9d0be30c803c067dcc0022,
  0x6e51400020516400024080d6310002c8807e0801b2300442c80060802c5700055083be080146b003c548054080fe09004c8c806e082ca05000530802e047cf400200800edb00355c80183dee2c00220334e0005c5a0a78002a0c99df90000048174081116d00013480825b3c38022408b0495000020813c080015b080026b02eb79000608003771bce4c8012080018d06a81880561070cc0048080416b003854805e11d300004a08062ff00f634822c02bf8c005408062dd01107c80860472a00208079e300098080089b14e66080240527d8004e08015c1004f3c805a0804bd90067588016045a7400320e3fa8003c0801655024680802864c35000185ac00000080814dc70009508076452784014408013d9001fd482b882a7e4003cba1d64001208889d3000030801a08041770027bc804e080062b00bb6080fc080031d236fa880f60800233017e6c806c21e11c0028,
  0x2b70c8037e080007f03383c81b60800eef002140800a1ded4c000608002cf264420800c080a4570010688030063dc80066058d7c001e0b14e00072082c0bd000054801e08003730b9700800e08009774605ec8010253d6400441a3834001608009c70077d0802607d8c4001c08006410044ac806604e3c0004e08013eb23f7e4800c135c3c001a0800161075748803c08009eb002b6081140800d850098788004173d3000140615280010030798003008009f7d1bcc8805608671db00013c80e808168cb002c4c800208002e7007bc8822c0508b0020ad5dcd400fc03684c0120080007f59a81c828e4dcaa8001208072cd00975c802003eadc00422180e000ac080d12d0004988012080125f1aa32480620bd4a0000c2f4248006c01c3700022229fec00080803d75006f7c80b4084e80b0000dc8066081087d002b1880a6143ed4000c,
  0x11d55c003408048a100048c803603a4b8001806eb08000c152af0004e0800443005bd4c00805260c000ab12790000c01c578006c0bfb8000140ec1080034080022d0143d0803c387018001a03d2940004080059f09ae6c801e080e94b0003008060080247d01cec08192080b875000ec482ba08148d5001dc881a808000b313b2b8836c0800a316bf2808032074c54005a370808003c19f61000040839ac70002b8800c0800883217ad080567288dc0094cded5c005604d9300042350b24000a01d178004408141b90003b0800a0801cc9076644803c0801ce1038afc80020989e000220800aab00537c80324339e8001c0800af10315c0803e08906fb00002c80943f684c0030147d8c00480800c89020ff4802612a660001810cdb0009a0915fc011c08001d302c5dc81d2080003d08952081dc080e17f0001888060,
  0x803c8500636c804413c84c02be6e74100034084ab07000408804e0808dd300084c800663b8e0009c1b39180006774cb4006cac1eec0066750af8013408002f561d3908202080264b0489e480bc43c39400406f9ccc001e3d29d8002408188290000f08008080010108001b70ed341007e0908fc00dc080236b01770c801e08025bd0008d0800e080020901012c8004080771b0068948026130f60000a08093550003fc80360800e955815208024080025700ccd8802c11a340000a0808675009fb480560804c61028a00804002b68000b40e683800fe080025101217c83c067567c000a5cf658002493f8400018060c9000742790f80024080006d0708a0801e08012b300ace4801c0958cff00000c809208002410125f8837808053f3000358800c0ab14000640228480030080013d05f538803e0800aed002b5480780a93ac001ea7e0700012,
  0x17086400400448bc007e0800a9f02fc7080200800469127cd0801608069a300884480aa08009895021b0804c095b545000018803e4c98d4005808100010000fc801a08001af0e3308801c0800257031a408038080032901a0b08004069af80062133ea40066120898012c584aa0067204cd5c00e4080189d000a648028045f240054311574001e137100001a080146b006a548016080141b063ae0800c06d9680030b31d08000208010e707a1448012080217d003a00809408000d31ecbe880c00818c7d000288802a01dbd4009008000430466bc803c01f3bc0060080035f0060e4801408008418ab23c800a08007cd249210803808001a3a03c00807c0d59d8001201af1c00a8038bbc004a13b10000280800779011f1080060800cb94dba348014080489b0206d4801c080bcd10003e480602d73a400124c0ce0001a3e98e40004113ed40078,
  0x180464001619b900012ed5e2f405383b7b7c00fe6c2c3800c008008e10d6a0880060802d650016e480a80800fd900534480720802cef00a5888034080392f0442b08012080008308003f501c105003e0800347052b508004080017b08002c5009e29009c583e30004e034df4007a080010d01192080580801073281070802008055fd0083b080040806731009d6880724ff944001a08051df0005908028081e40000c051d38002a2456ac007e080074f21d1e8800208059f300eb3c81da080166900206081b61f9d240532082be19000510801417d728000a1146540024080337f006e94801a60431800040a56f0007239c144004e0bdab0005a08000b5080019910c4950072080742d00f6d88078794148006008014cb007698801e058e6c0002080015101f768803a0c2b14008c18ba64002a08000c702741880280804f7501eee88020928408001c080b2a9000360801a,
  0x8047e1048bec807610000ef035a9081fa08003f507700c80e80800a7f0994bc815c08003df004e54805c08016d317f6ec80400876bb9000054800e0800fa71fcfa08036bfa0ec000c1259cc002e03e580000e981b5c006c113134001c06642c002c08066b9016d0c81080f9634001008000df08002ab05f9dd0134bd7bc400100803fe90012b482840800a13048b6c801c0811953000834801808007cf004e24800608029a10150188090b86548012c05c790024e026af40004085c6e1000204803608009d900174080800802b9900064080302edde0002208009430287c48038083e6ff00011c807008000f1080018505ae4d016a08018f50829b88148080002908000713c0e89006203483400420803c01000520801008001a500f780813e0800329080061700708d001e0800f5300832880b00da8280114032140002808010a500d6b0800c06db18001a08187c9000754800a08006a300543080240800f2503b3b880088932880006,
  0x803b390025f080b2028bcc020c31976c000a88782000fead1a3c000c30389c005e06edf00074080281b001b58801826bce8000606d7cc00cc1e24ac00cc08002cf080060700642500ae08004c700aa60800a17ad4400bc080020902ca4c8028080321d09b7e4817c09128c700001482520801445001fd8805a080454900142c80100ac6d4003208017e901a0908052064d9400243d3bfc0006080004908000716c44e9001465f5700022061d4c00980802d9d0031c480960890509000050801c08145c70020888042082ad8b0003cc8026807388006a08011ef17072482468e7808002a020664005a0801e950027c0802608cc8ff0000648166047538002a0804b0d00dd7c801e3c9a38000208001070ac514801e3588c80058080055d009858814a080ca73000fb4823a080b71d0041a0805002f300000a0800cb52d4fec802008001c11eb884801e274970002a,
  0x85b9cf00012c800e0800175080032b03bb310004038628005c042590009608006ada76b24801895ef64002208176d7000c908072079d04010a116758010608084af013614811c0dd09c006c1afc3c029e082d01f000120805a090e7d3000024807e051990014a080f1fd0047ac80de0800373024ae0813808058d30003f080260807973002864801c0800ce575de6c802c08019cf00f5848024356df40090080491900fa1c801c049fd400f818c91c00782f5cfc00ca0800a63124bc0819a0805e850006a48168020ddc013e021f4000180a66f000165e986c001401cf54001c080009d01704c800209db8000100817daf0005a0808029ba60035208e974016e080128f26c760800859e6d000760802fc3046bcc80c008011830050c48014266ecc000a0803b5f055c38803c0c40b0006c0800049080013d4a46d9003008d0c130000488032080079d0153648072,
  0x811be7000294801803ee8c002601cf3000d20bd57ff000004800c259b4c000a0836400014080e7cd0005a88024275830005808006650dd52081ee0806fbf000df4802a07fd90004c08044f901e348804808000c11ba158803e06523c001808003a1178a3c80540806217004f8480ca080061f0026a0827008046f902370080ce6d064c0006082e0a30002a880280804e4f011d78800e22390c01022e96a8004e0800761003a8482da1602d800080801e4d001648806a077a84000610000297de3f8802002016800580532c801d421969000140a6aaa500000880100812175000228801e12002400ec2e76ec0064,
]

theorem S0 : RSFrame.seg 52999829000000 52999829997514 0x410400410510500114500114144154555410455450114515104105114045151004114144515415505145555145551545555555155554555555455555555545554545555555155555455554555555554555155551105555545544115555555455554551555515144555555505555545515555555155555555555555555555555555555555555154555555555555555555545455555555555555555555555555555505555555555555555555555555545515555155555555555555555555555545555545555555555555555555555555555555555555555555155555555555555545555555555555555555555555555555555555515555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999828991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52999829000000 52999830000000 52999829997514 0x410400410510500114500114144154555410455450114515104105114045151004114144515415505145555145551545555555155554555555455555555545554545555555155555455554555555554555155551105555545544115555555455554551555515144555555505555545515555555155555555555555555555555555555555555154555555555555555555545455555555555555555555555555555505555555555555555555555555545515555155555555555555555555555545555545555555555555555555555555555555555555555555155555555555555545555555555555555555555555555555555555515555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999829 * 1000000 ≤ n → n < 52999830 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999829000000 52999828991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999829 <= b) (hhi : b < 52999830) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999829 52999830 RSData.cov b hb hlo hhi
