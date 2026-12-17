-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065496
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:16:12.145487+00:00
-- url     : https://prove2.me/submissions/c8becc13-25aa-4906-b2d9-d3e38f55c3b6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065496. Every even n in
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
  0x803a6702e7b0805e01d034016eaa5ba8000e080014b080020b04a6ed00162c30d000480824389000540801208064c00140801efd02c34480121c38700004a32cd800500951e8002e263b74000c01e5640002080069d003fd080340412c8006808007510135c880521f712400aa080059f283e80802a1c0184001208012790095388090081485b00081880c408002a104902082780939b0022e083175f00008c8214086c1a50000fc80b60c9080005801be10007a0801e950702bc80ba08153af00179880160800c4100269480128c05c80026082a83f000a3480100802c8702837480180802c9300adc48006081646b001710800e72849400640819e7d00009c8050be0354003c0817bd90001b480242cb004003a080314303f7388006080757700276c8060d814ac0036080062b870d80802408001390d2d08803208e43c001e07d7980054019b1015fc,
  0x3722c003613b51800060800727073aa4801e67b5e00060080715f001060803a0801e890009cc8026019fa00048080016702c8f0803a08000c50800653014b2d00b408005bf0c47ac805008012b501345c803a250c20001411f39800160800101170d54809ea0a0b00042072e4400720801505001208802a080024b207ed486244658cc0024097a44004208008e90038c0804008007db00354080843c35e80018080a7d100064880420916a40036080875900f228800e072f5c000408006cd1b6204800c0a175bf00000c802608143450001f0803008004d5005f5080b208004cd003b64807a0809037003458804e02207c001672e610000808138430001008016080999100882c80440801625061fc4807c080663b0005c4805a0863d8b00012081680bba100006080c6b3003d44801e03523802a86518f8056808013ed0714d88012087040f00003c800e01e0f8001830fbf80024,
  0x26e30003408005fb004458805621806c000c080095500adfc800408bca37000084809e081d4ef0004a080162515a4008a080102b02cd60807e1046ac00140b84ca100000480dec5f44000360800b6f005dbc804604d7a8037408000a30800139080fe100c408028c100064883b6443c9c0012124078004e08007cd053f84800c082c239000344801c249bf40066080006d52a6d0801208096d3000fb48048631f7400620801ca5054e98805e0622d400c803a36c007807aeac00040800713002cac800e2869a8002812334800122bc4c4002648a70800340301b0000c08092cb000a68803808005999961e880ac08002bdb5851082fa0800a3d0052d48096081cb0d0009f0840808003fd020880805408000c50800101013f0940321e60ec006608036370156f880b20800481005f4c80b4080189b003ec4800c1751c400440898bdb0000c4804208001991df1b880100aae380062,
  0x8004fd024ca08028083920900015080060800425007a3480780cd77c000c0800bcf00bc34805a082b1990000788044080247f04ae00800c032ca8007608001b10484d480d808154ab000204860808010a30026cc8010080631d002ed4801a4c2458002808004a3374e98801808028bd0332b8800801b7b8004220aab4001806154c001c080015d075fe480fc1dbb9c00121412700014cc60c8001c08003b306f870801a9a19cc004208030bf04dff8803a0815d57000f54804a080072703e47080460800313010efc8006080f9a90002b88056080092f4aaff482440801acf00d80c804208000293da22080029f819401020802c2f0046288154080008b06cb108288085e68100006083cc080062bd262e8802664b5e400060800dab005110801c0800e2f1721e88020080041b097228807c08001a30d98c080540817e310000a880800801cb5015068802a028de4001e5565e8006421114000d2080082723fc348026,
  0x179b400076756174027810fc4c0118080007f08295c800208010a500643080220805c090008f480180cad340032623738001044cb38001a08ae5c003033667c002819a4cc000c092910900000c803209386800820801aa7000a74804a2228c00046385f4400180800be1286014803e080085f0023d880242704c000220974b7d00000c80fe08001af009f80843e08420bf000224836c080055d0042f480161110000030781c20017008000f11c52c0802e080021d008f64803023fc7c0008080143b01d5c4801c03d95c00180a128c00024927b8007808004a9317918802208018d71eab84807e156a6800360805d05000a44808608116000940814d850027d8800c310f200030851c40003245667c00fc01c74400c00801dd7000bfc801c08004550086048012080281b00070880cc146550001a08023b1080ffc81ce,
  0x888d3f000124802208006df2d54a8801a0803e41007dd480d803af6c00420800e3b001b80802a03efd4000c8008fc0004080076d0803c4805021683c002408027730484c4804c44334c00140ed2ec014e080010747f2f880e008005655575d8807e0826a35000a9c803a08009fd0a342880c60801d41006edc84760800d1300d960802e0bf7540086080094f00ad18804220ba44005e925d5800020816fc7000734802208002510060f0800e08021c709089c801c08003cb134b7482ee0800277203a00810208a9df900002480a40ffd64000619862800107f4e08000e080b0bf000214800c080881900067c8036080109d00ef68805e08001af31073480422d9d98004a02827400ac0ad28c00bc08031ed0092fc80544b5af4009c08018770062bc800676b27800c6080159b01132c801e25ebb00012082d60d000424801c0b1e4c0078080082912039c8060080006d09a5fc8422,
  0x12c2940096100000d08000a33ce88100660c89ac02cc064b5c026202cfe800600805723003168806e08fa94003c080044f05ac2c805e0dc9c80024081c58b0000c0803002af60006c080006b05dc78800808b93cb000038800c08004bd094160807008000c12a4800803e0811b55000184802808004c12c540480321bbb9000303d165000a80e52e0031e1811e40016acd5c8003c08003fb08b740800e0800cc7593e94801e1dfc38004603209400783e97b400060a42e0003c080e557000258800808013d5009f088006082069b0003f4805a68a6b800040805c4d0075f0803cd18c98006635a714000e08017f500445080100800d81287c108012080026902681480360800443679b008012080a6ab0012fc83360800c5f0028b08080080049d010db0800c08c0f950000388082080175d00c7a4831832f81402d02bf9d40014212d7400100801b370056048008,
  0x800067080006d05cc710018554280009e2c2f04001c0c7cec00b6080011b08003ad0332210730080016f080ac0816808001a308d270800e05f11c000402886c001a100000b6dbae8804c080006102c880802a08000df0b39f480060801549000f6080020800e7d0010cc800c0803f5f0261dc800cbad4ec005e08002ab03f2d0804a3b18a4001e07dda0006464b9a800920802f57006c7480040802cb305ddd4807a08018df001bb880423f8464001c08000fb09c96c804208764890001088116080b5730020ec8102aa83b80076080dcbd002d0c80ec08083ff0004f4806408003971494248036643ad000240822705000f48802ccb92d000280800805061ce08002b8d60c0120023134023208009ad00c558815221d96c0016aac7d80008080e383005698802408001c9021fd080300803e23000a70804c08aa08002408037a3000db080140801ac9005f68805a08006170082f480be0816c670001388006,
  0x66de803f408001af00bd00818e08010f1002a34813e0b4c08001619d13c001e0800d0f7d4f00803003f660000e0802fc3001544804202300000524da35400200be9ac003c19b134004c077b14006602dcc000ec0804ad503e3f88034080045d48d500803249afd400460a2990002c080b281000ae880061aefb400580840faf00027c803809505c005808259370004bc804208005e701e5e8800c080268f07134082940801349015c488206081ffe1000b1482b2085d9800a202964400d6a1c23800920800ad907a6fc801c02eac4002414ae94005002bd6c001c1ee6c400202f05dc000a04ac580026080d2f1000c74809408009fd2f565c80720801613024b70803612909c0068ad024c001008a148b000024800e077db8000608257b10000ec80720801597000c28808a0571ac00640800b51004614804e,
  0x793c5c000c080020b006c0c80980800c9d1bd984800a52683000062445e4002c524984001c01faf40098080a5d9000bd4819008049e10056dc837808006bb00c864802c08052c300d8ac80b85001b400500803d73001a0c80060801e1701382080366876a4016e34a7b8004609a50c002c0bdb6e500000480220d3530002008387a30001108094080de5b0003188302944614003c0911ec002a08002230378c8800a0800bcf00aa048072187bc0006608018df122f64803608000b504c698806e1d1c3400f45c307c024808020ed09ceec803008efe400520802285002af0803814684000280800a97035eb0806e0801da5000b0c810608016c31e6c48808608503830000a480d00801a89013cec80080970cc0004080035f211884803608001cf0f6528802008074a700246880c00809b17001f58804c13b30000060aab1400866953f800520c36cc012e,
  0x80006b85a64080360c3f6c015203877000ca24a3a401d408507f500012c802cbd1c5400180800d3f18a504800a08019a309f8888032057b2c0022038bb000b0021ef000900574d001500805ebb01b1f0815a0843d350002f480c20801ca300d9488028042fd8003808038050432e880d83ac5c8000a080033723e434803e5e29e800960807dbf000a9c804c0b0fac0006bceae802040802c870a1400808c0808963000de88262089077f00003c807a0801a0500173080ca1a775c00180807d8f00383480025e1618000c0808c5d0012108070080f74f00381080321e5f74001c080122301473c80147a653c046c03147c000e05f78800281f306800146365c0007e03fd84007c0244ec015e080d42700185080280c92400054388d8801b89a41c800ee896b74004401bfdc00d2241660000a,
  0x8001e70a11d0800a083c08b00030c802a0802795002f2880f60ff7ec0078080033d34646481aa080430f018318803009352ff000018803c12bd6000b66555940036135e08009c08e790007c08008f90ee518807a0800115109d0c8072bf08c000040801e2b001668803208539c005425c70c002820dda40014525a9c0024183d7c006011debc0006295d60005ea82ea40014067ec401980808af100052c804608019150a4d0080660746f40018090c84003e084989b0000c880d2080015b080067f01654504261eec98008e08031db000a4480300936c9700000c800c080007108000f11ee305006c9eaaa400740801f6700097c8088132204007208000c7238650801a0801e2500773c80360800823d67350801e28adf4019c081a2bd000a1480621b0298004c080393d0323a08012410b5c001e08002394a6880802608036d100a5dc8036080a60d0024588004,
  0x80082900239480a808016a90f61bc800224fce0001c0802861000f78800268867c001c2306040036080d4a5001740801e086b3f9000054800602ff58001246af94007e080004f080008b056f290042080011b08002a5057d15003c05c184004a67760800a6080166900f294824e0800a970038e085ac080165502f21880c00806b390153688028080091d04c81880cc14b6e0003808041f90006d0803a08000d30f2574800c083f545000084804a08008210020f080180809d15000a6080160494c40036089a15d000018805a09dd0400020802ba30a40b0807609366c000c37d7b400080800d010084a480100efa6c006007ac4c000e084617500010080060624940016022f08002008019b10027288028034578003c08019a91dd24080d21c464c003c08026cb001c448006081eb0f000078801e080245f00189c8036088b829000090807e440d54000c200000b842fac800208005bf02cfc88024,
  0x8002f9021e9480b418b7e4002c080023b01ab7c852608046c70004c880c66b64e4015e0814b5b000140800c08086090005988094080049d019c8080360806a750035c480900d0374000208107cb000190801208016750016fc805a01d488009c04e260001010d4c000500800269015c208004019b48003601b8ac004a0823911000068800a0805d4700f27c80560801105201f38802e030fcc00382eba6c005e0812b1100345080180cff60002a0800049080014b08201500ae086476f00003080080802029002aa080302d2080005e13d31c00e4081851b00009c803206ca1804ec0b71c00228080cbd100899080d20820dc10010ac81020aac180082d5b88c001208027e30005a0801e083b7f700003c800801e04400101b66cc004a0800de702ebe0802408037f700861880040800bc36a32f0802a080f925002bd480500800fd100215c800ad3d088000e08084230014d4801c,
  0x2d228071c0800d3f0054a0801c081d81f000258800c01b750000808000896f74808058048270002408005fb69de4880140802b3f0035e0802808009770c3510800e21532400066b5ce8000405f6a0004208000893ea654c01a0800b3f661228800a08000e5051504c01208729ef000030800e19971400427e5c5000340800685042018801808002cf007248804202a51c0036080582d0005e88050501fc8007e06bbac002a0815c19000da88064cf21900084028d88001a08011f5000dfc801823164c002e0804f3f0352c8800e0807e2f0003dc804e08074b9002150806a080c66500018c80a402e114000c03626c002e08017f5026700804a0a507c003009297400100823dfd0002f4803c2040e4002a0800b890187e0801e08044ab0070bc804a085d5f900025080c62798d4001e042de8000608082b5000e0c800605b990001e080010108006a101f0e50010,
  0x8001f30d6ad88294080045d0311f082bc08001b706d6c881740813caf00033080020801efd005df480128641e8002a08046e5005b348010080036d006cfc804e081a91b00049880aa0816a770014d4801e0806011000e1880184461e80058117b28005a14f76c0002124d90002a01af24009432622c000608004cf080067f005cb900680801b41128fd8814a144e8c019008000e9040cd48336081470700022880ce0cd474020808004a915f9b4804a0483e80126028acc000c138ae40048223b6400100800083080016f04683d0014080088300e44c80a003f5c40002081f2770012e88028085e355000258800c0800c9505d210802a086172d0001ec8018080d7a100081c8036892140007a01edb4004201fb5800940b0e2000141a6888001e091ea4000c030aac00dc02e5cc008003c1840006080085d054fe0804c080696b003228826096581800b8,
  0x7f0b6801e62ccec4000a0832cb9000138801a0800c070a4d94800c01de7c0006314a5000a085659000060800095924b6480122136c000200d5b00000a1af73c002431d3dc0068ca2fbc0040080b41700039c80480cddac00360801bbf022fc8801e40677c001ab270780082080146f022ac480ea0800f7f3104d08014084b323000068800411112000e6080032b0059fc842a100001708000df2df84103741cc8f8002a0807f6300404c8004068634003808656f5000154800a0803fe9005988803c3b8080001e089776900003c808abc6610001e080280300609c803e0dae58005432d1d00022082a4ed00018c801e3cdad0005608043f10008a48010cfe964004a025bd0007808000bf2ec900802e02475c007a085a8c300007080e208f574001e0844cef00027080487c6aa000c808008339bb9f080ca08e608f00006c8062,
  0x3e46c038a080205f000c60811048b480000a0802285000b7c803622b60000140800a3d05f098806404935000320800337328e0480a04bceac00140808d790003c480120804bdf03742080880800d0101a730806821934000160808d0d005274801a080042d014aa080821d4174010208071e10010c8806e080384100046480220807eb90004f88002080044900d09c809c080046900a384802a08009a92315a88012184ad400ae49de88070808003b328fd6880100800709001f68800e05f48c002e34ad00003c023118001201d6ac00360802897019818802608477c1000424801e920ef0005e080148d1a154c80a4561d6c0142337188007a477484001c080067f1b1aac8002080103f001178800a081c9010000fc8002080eae5000b20805808002330350d0800c080075500649880381308580040090b9df000018803c2ff610000e08003a10581448064094294900002485d2,
  0x800b7b0b47088050142c8801180b79a8032c080095f0c2620802a0819fd5000c4c8022083096d0009a8800c08000b5080044301e0f1000812bf200022080012500c9e4806e080061f00428080d808003b901dcf08034080a22f00061880e0080244301c82882ce0c43440096333ea0001e2f2f5c00b601cb58005a080185500f91c800a080de6d002e508012081196f0004d48026080003d23f000803c080546d000b68805a82bc5c009a0827a9300042084b60805aa101773c80180802a010517a4802607fa98005a0804a1d0092248024080484700581c80d8257f6c000408052090007748006d8e628006201fe2c0030073c9400365764b8002408001cd00a820806c08050ed013028804c0879f03000030804a091d540016080040f1a22f080d4077f0800460804ce7001c7481e8083214900062c80120801525001538800c0831931000550803a080333500843c80500bdc6fd000004800a080033719d2f880ea,
  0x80146b008e2c803c0800b230128c480140801cb701a96c801203bda0000c3ee358003aa94f1c0020080335b000b7480180929dc9000044800c0804723005e9c8012080019108001eb00f9b900420800c83070f34808208011e7035ee08080080025100986082f408007e10430e8805208006f100b70c80181d1eac00060806b93002d7880180800f17091728802602d1e4001008014212722a4801e080020b080051b007d4100540801169011b3880080808f9900020880fc080570101b5908552080316701483c80540d2bb4000a0984f000500806727000430804c080207d06c0d881da23a1740032082dd8b00016080060806689000e0c80465c9b9800686de1180040a9d658009608003f10d84a4803205369800580862d53000078803608002231166ac80240366b4002c217d6c002e21ae3000c60221f4000208178cd00014080280800aab008430801e08007371e0bf4800808007270098cc807008017b30056f4801e,
  0x8005c900427c800c2b9ebc00a2087688f000020803a082150f00071480060880a0b00012080b4080052930c108837a0807d1d003c5c80540a04fc039a080928300c0d8802c03f3500046c1eb1c001a080201d011a5080284cd28000f80802e0300169080062ea1d4002e0848a81000048801208162d1002ed480e4056d9c000e080348b002e60801005dc00000802a410000426bc9800122b7424002c08012fd02f8fc811e0800bb7008070802008010b10040908372022c840010396f0c004808000df118e3c801a081948100195880165470a40008021a94002a0800427086b2880580800b2900bc888002080018500959c806408001c9080029306d345012c08016d9047b448258168924000c432684005c80cf6c001c08008ad2b3c14803c033354002680121803e80812f2b0021488192082e4d50001bc80f6024858003208017b91522ac80060a2758000a,
  0x91d22900001080be080008908002e70729e5001e080326b01378880020800eb7013f24805e080d3a5000dc8803808000b308002dd0cec99001c080132d027750809c080cae5000138806e080cb17000364800608019810291d0800c384ab8006c0801a7b005320802a080010f16cec48060080035f01edf4816c4cbeac000256b810004208000250ac774800a05d048012c08101bf0012c081f86b0430001a0803bd70007948040100fd400260800e272ce4b0802a082b8b9000bb4807c8b0c140006080100f001cf88080080754d000278800c08000837956a08006b0cbc400124f5530002e0808e63000d448014080db8f00028c80941824540044080155f081cf48442080279b03c168814408021f10b9490805408003713eed28805c080052f09b0f08198d2d0a0005203339c00080801cf3005c5480cc2b729c0010056afc00ba2c9100005a038b1400ce4b1810000a02c04c00260812931000830802a,
  0x8000972ec73480b6023528002a023b2400160cb7a80044080729b007610800c0a3d131000008803a08003fb10e63c80020197c0009606793400880850f1700012c818e01ecc8007c086de4100003085b44bcd8801cc204b100020330b90003a300594008a08013692e5978801801b3a8002c0800059176aa0804608063c100039c800e0801f4b030698804c08010af0011a0801a082360300007c801e0800b990048b0805a41746c00220800e170c4878806008001990800257078cd9001a3bc84c00820b5e00002a081a99f0002dc800c0833ceb0000cc801a08085b7000460800a0800761025b0c80d24489c80032db121c005a96695000a0080e705007170808029afb000420813a3f002e0c804602eec00164087b7270000c8835e080010106b3c480060b07f0013808016b5043bc080200820c3f00070080840800e8f011ed88028080003d0d2138800e08053f3000584801e,
  0x80041b079534801e09eef00054053a08000c080352d001d9080a808009d90025008034ab1218005a08003ad00894c8032082d69700008080640801b650262f8804a2f23b4000c0250e4002833cd2c00180804c6700411c801804a124001a5be328003a04eabc00ce0800679009a58802a080a7bf00053c801244e2a000600804dfb02056080b40803995001b688088ce9f28033208007db001c24850208014b100ff00801e080006d08000a314ab05000e080134f1643f8801c3274500038080082706f200808e0801105008a0c800208004c10030e0800a08000a73df53c80600800305029574800208007f70481e8802a081d3cf0002148076021e58006c080d5b9000db0800202a65c000a91b1f8008408004e10033f080200818c9d000170801c080332b00b8088006094d5c900002480320804b490012c8804008003fd08007d3003979002605b0540018085024f00003480f01df0fc00d00800b1101c8248114,
  0x800a8b003d1080220a36d2500000c80720800a9770210880140401c0002e1043dc00024a7fe0001c13ff08005445258000920800761003b84813602aed000742795a800100800029110508c07808e4b80012086b01d00006c8056080501d005df8802808021c7041298803202d094007608074fb0004f88038268778000408001cd080031d0178b1002632e114004008009893e4594801405704c01a808003d1023214807204ec1800080800f17001f18801614fa9c00b41faae4011a08001190800133065071006e23d92c002408077d5005f148076081065500390081da04d40c00501ac344000621ae2000640846f250000d8802408115f90038d0800e874274009c080025f01c9848010080358f000564810edae80000144661a8003c0802221001220800c0fcd58006cd7c990040608004430170ac831e08000890800185072349006008001fd048d68800e,
  0x8115e7000174816a080004f0d8a4081bc681b48003cd10230003a0800313054aa4805a080067906ffd8800c028170000e072b24007c080021d01b6b4806208000610800095050de9003a08d9027000024802c0800e0900d694800a08002690183d8804208001af0135fc805a15786000020803ca7001054805e28000038feba0c030080015d06b880802a0802da102774480140820e850014d482e802f41c01b4080ccd1003ccc806043cf7401446efb7401ac153b540010099724f00000c800208001c908001f3041b19000401cb0000248a7488005a080007185bbdc803608019fd002f8881760d518400e20801fe7170b08802c080f293004610800c08007bb0088b880280889171000078803004fb48007814a588005408043270043b08006039234001a2430d0000421787800380809e17005ea8803c080006704f9008010080075703e3a082f62b666c048c0a112c001c08000c101d2a4804a,
  0xb93a810000048102080da05004cd880100828363000378800e0987a400345515740158419f0c007213cfc001b608002a10087dc826a08000890800119025601008e082e240030085fce700006c807208002e7005160801401a4980012080927500044c809608000ef083e288034080374900bc40810408132e90018688058ab4de800180808261002da8802408001fd04a970804816f200003202fdf400460800d134c94d080560b3a640204080690100163481d2028ed800a20800f0d2a537c80aa08123e90000e0807003a14001dc0834a0b00011880f4081075d00036080440522280030080047f005398804601a16c001e071610004a0e8ff4001e13e620006006df60005808001073463b0806020a6f0004e082792b0006fc8060095c64002a080003d950c40800217be7400de080002908003b31f4f81005e0cc87c04b20827f2b0000a0815c080df85000358800a,
  0x822967000fb880dc080002f10bae0808a08193e10001a4800c1b7b6c00441782ac004e84cf50004c080074b8093b8801820ab880024080025740f800800e98e3f40036db6908004807a3d8008a2a661c000c0800f31092674809c080d12d000d848004038a0c00ea5b1e080060042858001408036590005c081e00804897003e0080dc0802ba9000a0881dc01c1b0021c2d764802341ce4d0000ac3a314003c2ea184000e0607b80070080097101a748800c080892300dfb08030085664d0000f080320473ec00520c11e800206a52680042080083f00b284806c080074b001ec480d80206bc002210c39800c0080050b0052088066080220307e99c801e0292b00038033b20009608013bb0a188480d208009c70e2510801e08006bba0930480e80801c3d000b04803c0eb80c009e06b51000780800239008ea08132,
  0x5e25840070080222b003e3480060d711800480800d030046988026080016f16fae4803408095bd000fe48092201f10009a01c314007a08004b1003988822018ab48001a3374140046080394d0169f880780801499000f48802c0546e0004c0821049000378807e08001eb2a420c804e01dbb001be0adeac007e22a3a80064021930002608000c7080014b0ca63d0064080bbdb0005ac80060800ce50118b080380cd82000220814dcd000f9c801e0ac02001c8171ab000aa0826b930002bc801c235374003e08000b308004e1057009007c0808909001bf080a47849a8005a09217c020e0800a5700e7a880180268c80024080164f1b16808086100004307057c80242411cc00d008099cb00045c80bc080163300616c80300aafbc000a04cce00068585e50004208024fb03be3c816c08009ad00de2482580827343000084815e028718003c01cf30003c,
  0x402bc0042080362303269080222bb29400309a9b3c001208003b903b448806607101c000c080565f018954806e0386c800060812a3700242c808a08016cf1f35c880f645988c00f0ba9a8401b6100001d2b537080940289380086081d96500031c8468082afd10000c4802e08001671019d0800236adbc00280814ce700012c80482de0ac0012256ea8005081fe9800840828caf0000808016159f0c00240800bfb00747c802a0803ec5013cf8803c08579dd0000c080082ec1b0001c043e48008408002e700eb5080d40b181800160806f7900d8e480361c5510008608018490116a480160ed3180014af295000ba08f32c021c0811e7300017c8028080011915dac48158084172500034c81300810a030029348290ce5844004c0801d4b02fea4802a082fc4b0000d8801407745000100804307002250800c80a6d8004810abc80032,
  0x342dc4004e100002566d46080820808c47003f0c80320802bbd002558816c19a1600030080002506750080b4080041925e22880c821669800d80801af30b7ab881f683843400862b29e00088026f70002a063084006632d990004e080099b008664802008041bf001d2c80ba288020010e082579b0004c480ae0a2ec2f00000882b2080d2a300064480f42e74b4000e0800fa11d7200806a3ba06c002a08368690000788032080061708f1c4800a9bc76000020802c570025cc80160800e27027b10801201cecc005002c9bc000a08025b1005928845e080217d0f4b1480d6af2b100006080049d53a1ec800208000e363ab20801008005f3004440801e0802e570075fc8056292978003002fc78002e08000df08007570190a5000eaf85000064080052f0610688186080033b066114836e080208903c190801c08004e10800617003df900320245bc00240f1d1400100670d4002c,
  0x1a94c009802af34010e08000d308001b102150101da080574d000664806038812c000a66bce8007809cf4800600805aef00e44880c00800137111fd8801a0801e07009fdc84c63b26f8003608018e51f7bd4801a0800f0b013768807808000c734091880ae0e0edc00184ad944000c08010870a184c805207ab500024080051b006d08803c080747b013710805421ba48001e0801db70207cc80a808e008100003c800c08000a3080025107e445008008583030002e480c0080158f06ef2480280811cb3000c9c80a80666840050b56fe400dc064e9c0036080003d08002410acec10014b00d5800600802903039d7882bc08001510800377015ea102a8077dd0000c370a18002408397b10001d080100801433009090801808000df07d7608032077b4c006a080003b145098802408001a3720f60804808102bf0003f08192081b1330014348062112c4800480800af30dad98803001a848001668ed640008,
  0xd1cac01400802cff00086c80e208016e10204d8802a07a79c00120803db50270f080200808eff002170840008015910016b080c20828ccd000314802201f278000c08004190395708006080010104446c800e72e6f80028616968006e0801a2f079dcc813608019b1000ed0802407b13800a808011f5011fb88086081c8610015ac801c08004c76802a4803e0a4b65d000008804e0198ac005a08189290000c880be080024b007a1c803648942000b0080017f9e1ec081ce0800283065fec800c080026904a404809a082982d000b888038080a9b10029988082d5caec001e10c158002608014e301925c802803957c00b6080ddbf0013a0801008000e5013380849a1aac2c01ec08076b700053c80660451e800340225c000320801345017734802ec30780000232a4dc000a081d9e100019880060801f9700096c8014403ce4000a08026830f1320807e080120d0575dc8036579f780036,
  0x1233d8000e875504003601da40003c0800dbd0ed898802408002ab005480803654f9a40042093f0f900001080229e7aa4000208024f7000e388034082190b0004e080140564b8006a08032590229448032080065b025e80800c029e2801f80801655008f3880423c260c00460800fb50070f880360427ec000e08006fba7ab6080460fdadc009c0817671002994802c080feb30018d48394080ac4500084c8030c73be403da8e6478000c658790004e08013ff000f4c800a19d940006869c370003a0800185a2498c801208003b9125c88801e084d94d000084805adafc5800660297fc001e080a6930005a08014080429d00bb58803a33b34c00d2080019125d2e0800697f08c00ec080435702c90c80540806ccb01880c810e089098014a080002f080050312b375002e08036d1006978801e080411503afd480360226e0001a08010f1001144805e0800b9b098f108012,
  0x29f9403a2172ce001020804045005c7c803e035ae000040dbf78001a112dd4002e5fe6c80026082750f0000d480060806f2f01a3f08018080094d05f0c0803619e914004e08013af00f93880184762480028619578008001e62800423f0c7c001603b80800180f2658004408cb08f00007080a00801999003d5080ec07fe8801720801d1b008bd482ea08000e5029200839c08057230057b8806023454800588cb69800320b4a24003a2dd9800030021360000c8a9378002008093190001d8802a45269c0060080062f009754803408011ab040404805a14afd8008a08049450119f4802c0801c4f001804806008121a50006a480ca08002ab16dfe8801e04b60c002408419e30002c4800c08011a10380048072151ea80168081ee23000be880b4080011508001cf00d9e1015cb9923800e408016150c35a0848c080226711db888060,
  0x801127063bd0819e08e914006809ae94008e08d5cdd0000188114080085d25116080a80800a3116a55082d608044ad029ae4804a646d30001e08021850a888c80240802c9f000ca4801e080016145aff0801c080058f0098e8c01e080c365001434801ac600f8006608000b3080029503e0bd003a08140db00013884087dfc580062080059909002c8064084320d00018c806008004690e10cc804ad877f8002426c210000a097901b00002480080804c0d03103c80241c22b4001e085d379000038802a0800773025b3480180802c8708b61c805a140bd000826f88a40122515a3800540801a05211220809c080138b0297b880300d12e80024080038f08005510046c100222bad3c002610b2b0002a0867063000094800a0857b8f0000d880080884c8003c059240000c0a7cd090000088066080a24d00091c802e025080003e0802861000e6c805a0824b1b0000b08046080078b060abc80a808006fd002d3c82e8,
  0x80a289000b64801a044750005408032f300126880040800a75004f80803809a85e300001080761197cc01f2080008b08004090936c1002008033fd000800802a02668c001208068d10041d8802e0805d6d00255c803809c094005a080065b0fa1d8805a0c7e64002808b8115000054801854440400060802ea3051bb880180914e8002c08109790001c08196ae61bc01080800e8f0081fc8008080115f00490c8018020294004e0d6208002e052fec002c082c6030000ac80de1f8b9800a002ad98013a08114710001248022039840000c0801c19021ee8807208005b376e0cc808c0800ae7005e0480de0271f000e8083027b00036081280592f0019e2e5214008208092f300033080628a2e2400181729f401f01a2944005a0802dd30163c88008aea97800820803d3706501c801e0802da1001578803e03472400960800e5900451080d208017c901160c805e,
  0x213edc005c01eb6c0028176e14003e092ff8007c4bb940000e339a0c01ba08013af0320d080126f37bc0062080006720bd68801e081fcdb000244803c0801b7f00501480227d3df000f00201300042412ddc005abd7f6800aa087de03000064805e6c769802d81cab4801b40800b51015a50827001aaf000b0080002f182290800a01acdc0014d4c224001808795d700005c803453103c0060080365300065480120800aed96532880b604720c0012af6738016c0596d0002608043930003d48012033c400064655c680038905a98002e020e2c015e08009f5760930803408012410251288218080077300819880ac080040f00690080fc0800de734ba68833c0d7190004a07dabc00ea08020c30055b8803c1c8250000a080071f0dc0a480020805ba30199d8800c0800a49024e808088080015d0271b08006,
  0x2e4580014080eb31005e90801608086b300168c807e085812d0002588054260ee0001a080090509b2e48036080e42b0007c0801c08003a100448880240862cd50000c080780cca50000e092f0c00c604da580022098edf100000c813a06b690026804e720023602128c00cc0800175014e84802408206830012ac803a4cbae0001e33c14400b42c490c00740800b51007ba4805a24cfe0026a08021af04edfc80060ca540005a11c0fc002e08017ff079290801408002b308e498802208014bd00f1ec802a0800773002fd0800c08000b5031db8801208006ad002f9480360801e3d0025988054080229f0b9ca080320d8b240016033450004802988000f8abb7100174ca5cb8024a01c25400180499a40096080245f002448801212d28400360812f79000a68808c0d86b0001c18844800240de690000c0816bf1000168801e,
  0x827db100006c8302742c3000780800b23030100804c08002a5167388801e2676e400360800e4b0ca8c0802c0808c0b0002c8803408142db003900801a0abd24003c0e2324002208002f502145083d470eef8004c8c1bd00002086c06500004c80420819e67000ce880700802bcd0044e88084026b20003c11cfb8003c212d300014081d9230019e880ca60612c001a08037f702c380805ac77d4c000a1d8a58005a02bf5c008603267800460802a1d0005f480240808357001af48008080078d011af4802a080002f080007141cbc100043e3e9800500803cbf0071f8804c01c9800044080078b0022a884b40800b9306fb1083cc0619c8002c080946d00076080240845b0b000218801c080013d011820801a01fb74004219d498005a080667300e6bc800a08009fd003360801a08000e50b16d4805e091018b000030801e0bf5d4002c12d9f4000a0a2a680018,
  0x80258108f2f481c80800e872b0e44802a081365b000c40803a54719400120f4b48000608004bd1101b48032083071b0000e8801c0808bd9000300805a08001b19034148014080109d008974807e081a42b000c98802a37e0c4006456796c007ad5408800420815df700151480660802a4f0031d8801c08025310365d0802c4c14e8026a080189d001874819e7a547800120800a39034324803408004c100ed3c80120801a690349c8806208021e900670c80283565ec001222194000180ef190000209571c00762299e0011a0f4fd4033c051aec00c0326fc400080808f9f0014448034a35894009208158050002088066735dcc00060815e47003080801608006551244f481620b6070017c16c058005e03b2ec01ce08006f7106bc0804a0abcf40018080289f008d148006080bfe10043108088080012522cfe080020800c9d00181c804e0805d55028dc08166,
  0x2ae53c005a0800dc9002a50800a08002bd18257480449ed9a40010080c39500095480200e962400720816c91000110801e081cf5b00052c8090034ed4002a6cd9a0004e07150400365f34b8001208002e701023480222800003b7cfd080562759fc0036057a4800cc119c80004208011051f2c048090989ee400820800277080035501fc3902dc08059db01482082c60800b7b16867c804e0801f390007788022085579f000084805a08027ef0d8300801e1e8274007a0800049221510803a1c6cec004408010210252748036080010d2976e8804c0815fcb0002d0804812ccc0001a085f36500007480d808007bb1ec35c8072401cd800d6643be400c808a50cb000044800c0801591000d4c80220801aab002d608014136508000c08002410245e080480a733000420815c73000124801008047cb00212480a808243bb0000fc802a42a1e80180080ca2500037882a0080002f080010151c13901b2,
  0x80235300266c806a0801ca303c78080a208003350324cc80080802a73004e34802a05f408000c092790f00004080a0080020b01e480806c58a3280030080014b290a188492080001108000a74f4ebd002608005d118fd28802a6fd81c007208021130049a080122d91e400d208206ff00009880820a3ddc028209be5000500802a9d000cb080180800665088d008078030730001e080268f0160fc8016080075705e8a8801820b0080008082d4c300006880100800175080049300c709010e0800565002c7c8038d585dc003a080032b010e188008218428000402cfd000260823ecf000224808246f3e0003208002330afeac800608043eb00061080189ee3c000e80bbc5000741a0e28004e0800f310026e480060800a850ebee0804e0aff840006812e5800180800e0905f558802e0800dd305ca3c80020802e25022e9880960817ce7001bbc801808044d700b9248006080ae710017c080a80822ddb000a308006,
  0x4006c0006080b6d70001d88028080356f001578802608032630008148058081395100029486de01a670003208190fd001754818a0807dad0002e8803002fd780002080033d0112dc80840801aab069e0c804e09ed70001e080434f01d02c80100801e8f0cd614801a080075704d1a0805808042430080d0803001ac70000e1687f40046490d8800c20803b3900d6ac8078ca796c004201a390000419a59800540805a01007b008014081e743000f68804209bf2400520800f3127123082c6080014b04962483280800137157cd48092080089f007630800a080030508003370154a500300807fb5003a2c803e0b41c00054080016107be68817408690c5000190801c080004708db8880ec0800da31060a0801c0ee7e8001a15112c009a08096e5000a808012b10bac007208043f10014b880240801d7b01f950800e0603040042055e10003a0694bc007808003a903d40480b6080033700e9c08036,
  0x800d1f336c0c8084032454001a080bef90016d084000c78f000ec0827ba70000c880528fe674002a045b40001e08003a922e24c808c0443ec005a03fd2800100800f6b0d7c58808008a4545000038800c08000d31b0800801c07a958000616e45c0032094858001c080003d080012509156100300639c0006808291c70001d080880801e0b1663e080a20844df10000fc82120801c4b003bc8804c547f20002a08002a50fea9c80260800443023540800a0800be1007344802c08043370010b48010081b9fd0000fc80020e1050000a0802f0908d414813a0cb37801a2071c340200081396f0009d481bc33452c00840adcb4007608001f700aa58801a04a56400420804ecd008fc0801c9260e8007e084436500006c807e036ab0007808096a7000960804e21d584001a0bcab00012080044924c97c805202ab28000e01fa840046081c6ed0002a0806e,
  0x939a8001a01fd240022683970004208005f3b7942c804e043290001e0801db7000e3480980800a1f0ceeb4806608011a5001538800c08019fd0eef608004116508001a024e84000407a8ec0092080df73001e588088080c289000258805a08004930052bc801409cbc8300001480401302e40056080055102602081f608013d9002c3482b20800043080027708a45100c60801369098b5c83600800071080020905d15d0050081213f0002d4802411da64004e3eb180000608011833af6b48024080013320a31480400806ee90050c48060d14c3c0008086247700007c80280a00c2d00000c808604f280007e7a8dbc0010080003b062a3c8036350568002c675d60001241ccec002a0d0348004c080103903555080c25d482c0012080020b579b08803a36bb7401580d2bec01020cb5c000701d9be000420b6d0c00c208004a303f038802a0886f3500001c801c,
  0xd7fd6c001401fb5c001c026a0c0030047c0400c2080015b016df88088080095f0062b880660800c41238fd480fe0f6700020e100c5c017408019310907d4812e01aba0039c0800517005d2880360835f0500020c803c98558c002a08281c30000708022080980500c564801814c67c001e080d98b004f80802608c221900008c805a0800fd3250a80814a08003c7003a8480120de1a800340802c3500df20801e0e61cc001e080004908001a50b1a0900180884b8002c0872a550001a0800404e2b8004e08008690caecc82e408839c02e823251400040f39fc00f6080035b0776108008046e20001c08024bb0029b880a80800e6b2bc788803208002f903fb0c8004080d7110018e480240818ded00033c800618829800ae3b54c4004808003d1a682f48134080044900d48c808e08003a1136b18807a026e34007e194be800f60807a2300061c8414d12514002e,
  0x3f410022608021dd03a98c80f608004490ae8e8806e07369c000c080025f080048100f245001208350450001608042080090505d77c801806f85400460d98600018041e500020081d3050003d0801808029e30c68c080060804a5d0064ac80460800e71009318800e08007f700bad48010081ff6f00063c80441f59a40016080259d01d0b880bc14b6400006080a1c3006844802442c8fc011e0852d830000f0801e08298490000b4820008007c3005dbc84081bf88400420801609000aa080661b09640006086168005e081ed0f000084800608051110084c08068085b89b0000b0801608015bb0e75ac80561182f8008a065a44028208001d3057580801606bc04000608031430369a8803203fbe40070080009d0194c48012bfd1e000140ae4880042059044001056b1ac001408096fd0006a4805e0800b89159030802408000670800107029a19000c08992b7000030800608037070061a48054,
  0xa67ec800200805683020b28805e0815d2500270c82ca0801f0f098b3881a6081663f001a6c801208003b31feb0880060800119080025108f865001608000650310b08068080083f56b46080d83bd4900076030c6c003c047f640056080b827001d20806019b860003a0805ebb01afdc802a04d7d8002c080008b0800101031f01006a080280d0024548008080474d006014806a0800dff1a9dd881b8a2f56800360806bbf00048480880800035080004f06144d03780804fdb001134811401bb7c0200766d440004b51484006208023950029c8800c0902d9d000020812a080cd67000da4802a08006a1090f1880262baeb400d8080033d5b57f4803408000d341e68c800c080a6ff00620480443d6bac001613d838000808041b700df488028d89528002008026b3081ec8805808008410afed880140820a4f0005f0824408000bf08005e701f7e900b6d37abc002a081723300119881de080a5a90022a481d40905d5700003c8054d747bc0026,
  0x31deb8003c7cd5d000700989d0005c065b8800cc080aa470089c0814a0800665003fdc81a844fba4004401cad4004602e248008408000c1154a40829008150730018e082d608011c50010fc80289fbd3c0018081af9b0009cc805c1e3c8c000c080548f01076c8034080021d00a0d4807e08017271aa540802008008c3076b8080de080032b01bcd480760cdff800069e12c4003e0800a57001db0801806f820002e0800713054eac800e0891f8005e0800a75004c74802c04d41c00282871540240080279b00075c800c4927bc008c08002c5010fcc817e0b8ba803906ba3a8002603655c00ba080243d008a58802a0808477015f2c805a0853f53000050803608002810800293014bb500220800e95015300804808042970004b0807a0802b3102cb6c801e080ed550002c0802801fbf0006208008cb089d8c8004075a14007e05296800805992880040,
  0x9d7074009008003fd00450480ea0800e351388388034080031d05af00802604914404921c21d0013002e47000440808eab0002f880180808d0b000f88804c045f600066023f7c00264e6cb80058175e4800201947b8000a617934003208167930000a0801679fb9c0006097e6c100001880240857461000060800808151ed000a708024055b580022080609d00743480f23912e0016e3351bc003c1000035d0a674801e08000a30a82f0800a02e734004a14e14801dac5744c00162b44180032080281f05710c808e0806079027f18800c08057b5000630809249b31c027008044a100f284820e3d2ed0000c086fe8003e0800ed50022b4807e08008dd003700804605454c008a080048114b92080060803ee1000c84801808032d105ae1c800c080110b018eac802c17835400409f2184011408004432b040480624930e80030,
  0x2f37c400660819a0b00011880c0083791300012880660a54cc05ee08004ff0471a08042523bdc0028085da7b000054808403a944000c0ac7f40026080425300cda0800a080040f00a2e4804e08170870012f0802a03b484004e020400000608050a100fedc801a08000c130bec0800a078f3c000808001a54bf7ac821c128a8c00221fb960003808007eb05b730816205b304007011456400d808002c501ba44809e319120017e027c540246080286100415880260800841053d7c805a080387d01b14880525fca54005c09feb4007e0800223af7bc0804e080025700e7d480ae0800d790079a88010080041b004cc88018153168005a03d6a4002a080085f322b30803c0800a63060078800e082db1b00014c805208070c3008c2880720800aa901ed448054214554004a0a912890000088006d5acac002ad2318801a202f64c012809f1840024,
  0x2fb1f800b80800fd90a399881860c5d6c008449724403cc081aa40012080142f0390a880360803b39006b4c800e080079f002d108004974238008c71a73000600806871001550803c0a0040700000880423d8f34003c08001cd022b94801c0ad3dc0032080038b090fa08012080d89100049c8072bd66f800360800bcf037a448060080cedd000454801e08020c3009710804e01e0c4034e0800bdd0527c880be085d4c000652e0300006a7b764002a08003e5188970807e080004f11181c81260249a800e60803c35023b6480a20801efd00bb28800a1857b4008c082e8f700023c8006080df4b00014080827b3dec000e1a72e000885ec950005408004fd00418880d201e0fc01700801c190009dc800c6aa534004c3fbed4005a9a2900003c01a92800122b782c002a080037100b8b0805008000bf04beb08040bbd4f0000e,
  0x8110c50001448006080021d00f9d88018080ae05004ed8800e03eec4009c080109131b57480a808001df0fd6348348d670bc00dc0804a8f01f8e48012080024102e8d880507e1be80174a77bb0001608010a305211c805408000e919b80480840ca38c00181800007d230e4835c0802135000a34800608815570000a0803a5ad53c002c086b94100009480109c222c000208005a700749080300800a750287b08046080e53700321c8002154280005e0800107080015d25637500ba28aeb0022408024850024c882940670a000100821b5d00024080140808c6f001cd8805a049334006c5ddb640006080808d007c00802a122f14014e08001bb00a2f080c608009a30025a4800608000c508000e50151690002080179500cf44801c08055f3004f14800e08003710459e0800c0a28180078085c7a90000888004080222b053d30805408043bd01708881b608004cf38d6b4813e080370301d58080060805e2d008514803608004e1a180688038,
  0x800d2b0430f8806c08193db000120800e038b240058521034003c025bfc000e01be0000720d4cb4000c08002ab01c00c80400818ba700048c80740a01cc001e0800833189ca080e808001df0503d080a20802eb100081c81c80800c2f0132cc81ce04d9a0023a08071630013448026130420002208000c502c52c807e080e2ab0005a080200800665062360801e0803fcd0199dc800607133800789a167800340800e7101554080020800de5011eb4804e0801aff021b60803c01a978000a080062b00288c80020802e9d0100f0800c080194902ca08806408047b10009908060080010f08001f310c2f10134322bb802160809343005a4480f608027ef0030108024080191b0219e8809a01d0f40020083342700006480a8080031d022d54800c08076210003ac804624b1c0000c08016b50266e8803008998530000788014080059f004f6080221a1a2c007e0f8ca000300a4400000e08013f30011248070,
  0x8035a100e094802011072c000660ce800012742f7c00100874e2b00002480563bc1d0000a080052f2635a482b232fd4802b4046450006406559800141e29c00034080a7150002b8801a083676f0003d48090080037100a4b48172049860022a02818c00220805ddd007cc88008080176300fc088078c52f88007208025430ef0bc801899fcac0066080f0d30026488046080076d150054806c0287f4005a08001af045630800c01ef78000cdaa420001e0e778c00266c851800182cf368001c1b9ed000780c048000021a89b4006008052a502bb748028080158f001e3c80140432740252044e600306080134f00289483a808026590009ac8004080739f004ddc802a08008ad009b288048028c980024040230002015f8b000520800f4313137c801a03719800466db6fc00202eac5c00fa,
  0x21b30400500812c25001e04804e080055700f148801e0872d1900005c822235049807c2291fac00127f0510000a369684000c080116901f434808a082355b00039080200330d0001002cf100018dc2fc000ae6d08b4003e08090af000a2880160800d7956180480243d32e4000cd4e644000e0801acf00b3c0807e08002697f97fc8004080046901de148026080cd3f0001d080460802ac50ca19480842965ec0056080007f060e50808417fbb8000608198eb001ab4804602bd10002a08008bd008fac804e08071fb002e20805a0802969002ff480862a03e003ae08097a500075480b4126ea40394080c5d70003fc801408053e902ed9c80126e57d8002a0800d8506c0ac805408051c10284fc802808016970d0bb480360800337301e3080ae08024190012e480080e7964001e080438d0003e8805217db040030033b94002a0806e290070b080960a2d3db00000c803c,
  0x1ae9e400420806c29000ce88184080a2d1000180805c0801951075a18804e72587c000c080b43d002da48004158634003e0800b8d0f43d08190080002b080005313ddf10530080df67007750800c0800de5008db880160657cc00500800fd304831c802809405e500000c805608045e300e93080460809a7500063c800206e1e001a8080002f08004c10684f1003608009ef03e84480140827dff000a4c8064513da4001e01a9e8000e12655c003421561c003233c8500010029e50003034eed0001a05e634001015813c003e0800425141980852e14f59c01f848cf9400e408106c9002594814801d16c002008b6b4001803d73c004008137530000e48032aecf980016025e54002a08004430520c88024080001f080094907bb4100720808fb9000fe480124e9a0800780800b9907b408808408024f5093cc0803c080770300022880020272740010755cc40018,
  0x26f0e80002080321d000cdc80be713358000c027a50001e08000ef023de4800601a568006805eb98002e080a373000474801e080032b08004a30079e1001e083d4ed0000b4800c915f0c002a4a8a8800420801df9126ccc801216ca700018103620003e73bdb4008808013ff03f69c802c2ff714000a0804d410011b8801e084fe190000848026080068500c8e0807083bd4000080808a190001d080d011f0d002fa4d318401a0082b81f00009480ae08b176d000080801c63c4c8001405546002bc968e08015c7469d0000c01dbc8000c01b540007e0947b4700000c800e1e77a800600a4a90d000008802a0810c4b0002448066080006b18c8688012082f03b00062c802808007d300a2e4804804e6b40032bf6a20000c0812c71000688809c0cc5b0003c042748007c760860000e080005308006a1037e5d002a09ae700012,
  0x8001df0460288084026300001e183ab4029a3ce930000608007270084a48010080144d2c33648012080c0f1003cc0814a1159bc00664066e0000e088b04900011c80103e1f840018080002f080007f756bdd00140bb00c00baa576e800b20a540ad00000c80180800eb900147c801208025d900096080de08009a95c2b0c80e60801d53006538830a080d17d00729c800e08020290018e8800601b9040022080217d001fc8808c0825e23000b00802e8d8d6c001808493af0002c48024084a4ad00003c8030080556f0009cc801a0507c80004080b3810053d080185be7e0002008001c108002ab0392210006080d88f000e24805e082ba690003d880bc080443b0027e0836c13b8c803c00812157002b888004063a800026080092301e1cc801c080010712ec1c800208006c5005bb8807008000e3080010f06fa99006c0802f81008ac0802c08000b3068af8801c0457b0001208023830014dc804e071b50002a08003a10068c4805a,
  0x803a4b0017708008080001d080007f2321010010080553d0002a080120800ae701e6e4800608738c70000908018055980000808007cf011e90802a080079d003694803437cfec00083dc76c002457d20400ba08009250472a8801802d778000c0595600046080416b00f0b4805a07a76003ba5837c406140802e1f0180ec801c10baa4001428c48c00160801147022e488062081a95100031480060800139133978801e037b4c002e084d6770002d080f80809a1b003aa08046080030188a514801e080020902e8a8802c0802afb038ec0800a0c49bc0056083ee3700010080668e8974000a080410b00a6e080025712c4001e08135af000ca08012080008308000e996049d0012089bec700003880181023580010080021d206c5881d05726f8008209c747700000c82c62083a8008a0800ad90038cc804623ae88002c098a20000608001cf0125fc800a269d0001620a8654001a,
  0x80013d08002d700e6c10096080986b00d5c480cc0fbc4400beb4f600015e0239140322080002f08000ad31dd01003609d254002c23743c001804480c00a017e61400620dbf88003c087465700005080c6080032b00cfa480be8b6c68023c0b59f0004608021b313877480500a056400180809e6f00a8f48010080040f167844802a566ac0003e08002650690ec803a0839a79000510800c080035f026f58801e080438d000bdc800e1454200024036cf800121bbf740034080018d016b3c801407b97400421473a000900801bd101bf4080462102c4000e38760800700800c61002238810e080151100722480080800239080030501006500a20801a2111e798814a01ff0400760801d7d00112881e00ab61800f2ce2fac050208318050002a0809608012c104f94480020800ceb003d10804e08018b321b2dc807808008bf0d1104803a080068504a5b0800820252000e8,
  0x80010d08005db00fc01000c08338ff0001c8801209608400560800a2100446880529578c400b608014450883b88052080016102582480060800d87214b4880500800233d111b8801c081361300048080c0080e753001e00818008000610800071060301000636e8a40002080e8a9003f50801e083543b000214800609cd1800182784c800780801c27087f88801e080083f036b5c80700801b83002fc48060080c0d3000744810e0801ac91367d084da08004c70d40648024083e6630004d480320ad150001e0801169002744808201da90003808546fd00008080549bd3f800240800e09003290807e0523640048076724000a5a021000422a1104000e1593b000120341d4002a08017a505c39880240803367002630801e08002334807cc800c08467b90002e480300230ec000a08156590008b880780803d9d000c7880d808069f7009c4880bc0811bfd0000d08058080002b15180080a830b6700018080152b01e4808020,
  0x81328f0004ec81d0081cc97000094806a06844802520803cbf008754802602f10800520828bc10006fc802c10000c721cd5480660800599007d5080345e1a18000869b5b80066080011b01933c80121b6ef8006408001e7007bc0803c61186800e609ef25900001480deb3be400208173f70006e86121400c02fb54c00220815b6900171080360958c83000024800608001fd1bfa38803c4dece000b015a9c005883b2630001208001c1023254800408003015b25948002083c76300008080300803d2d002b60800c17d3b8002e080049d0041dc803608000e508002950a67410006413dcc0066080008b08001a30566b9000c3ae930005a0be41c019e6f4ce0026c0826a5f0000f8800a0803c1f004aac803208036af0038b0804208210c001c0800d8d05385c806c62e83c00c608053e90042f0807401d81800a0083d3e50002b880c805f0f800101fcae8000c,
  0x80067f0501a8808a080176318f204806e1f6d7800a0080002b508db8807a08178d500010c836606b4f8002e0800d3d0136d4804808043e7043bfc806208073c1006188800a080109108c19c8038049d9c000a0800da300e1908030080096b005a3080249fc738000e02ac1404d4083c1c900058480463441180020368008002807b7c8001e67b90c00a201c96800620802ba3022e5c8022053d0000422acc54011c060cf40018055a6c00101374540030080e6210003e4804e0800ad900304880022226c400b2086a9010000f0801265e16400cc080003b0ed4bc80800812ca10000dc81920820f690007f08030086ed8f000050803a01cf4400f6080003523da5083060800a6100ec64808c57692c00fa17fd78003c082141f000120803808006bb02245080040800a85117528801e08004d505fcf480140809efb00019480064fb3380010d59828001e,
  0x5cecc00360578b000600798b0003c7c107800725be9dc011e0bbe18006205eea4006a03aa40009e080648d003a9482f4082ca4900019c81ba03112800483fd668003c0800407011d608002080006d066ebc801e1827a0002e080023b1222bc810202bc80002008000c5080012548a1c1003c8f35180180d9ddb801fc08001c1070f508006084056d0001ec803c5559fc00900fc1a4005605b780001808007bb2b7db080e80800f59013980806e080002b08002d71b395d013c64268402be108e10006008084130094b080780804bbb000300803e08001330fe7a4801e09cbf8002a0808a5f00ccdc803a1a478000200801cc9069f4080e808001af01ba5080ce36e084014a080023901ff40820808000c113a3d08018080a4690003008018081eff10012908014051a8800220801e010046748008467684004e08003051640d880600ad8bf90000088058,
  0x9d66410000088022085e1d500015c800831d7c4009008001b71aab14808a9d108000121a8d4400160801c4b02f3108002080315d0018bc801eb8a770007e08016b50d3784801e2b70c8005e1c973400060800167080034700c5d100da0b8e02500000480840801505005c4480fc09b0240174080014b01a084800608073f30025a880d00807f430045a8801e31001400020800617009f38805e080a0e500527480720805471000c1881d608203cf001094802812911402f02cb4ec0120741ba400182358f4004c377424000202792000341e74e8007a08000ef1674648042080002b080009d0ded01003408014cb0384d8800c080733d013080803c415b4800aa0801a3f00167c80240364fc0022877368006008013af0291a8807815e208003e466264001611c850014008004ff036190804c0802335000ca880a81c1778015006d9080054084fba70000608002,
  0x8013f900616480cc556b7c01420d1af000441ed6480046057f9c008a0809fe50009d886800275a800281c91b800267947a4000c080018dc6e44c806008136c700049c80160fcc18001e080024b080042d018fe50002398f38003a0801ec1006cb48008080177b07943c807602c748000c08016930a0c80808c7afdc80052028f74008a0800101080037302f0d1005480afd800129094d400208534fc005403d42400ca3360a8004808002830453d881980821b0f000348801407058007243603d8002a6c1efc001406c5fc0030045884000c06a2340012080335f00f7a080520802b6d0113dc80120b3898002cbb3d00001c0801f99124d28805a08023f30010a4802a13b2400056074014002a0805b79007e4080720800269019b94803a080041b005298800c080033d0800779005fd10026086101900002c805808001bb0132cc8026,
  0x8004690a9a08804201d9d400540802d430007248006080006b080008b322df100280800053080022d0b3a61001408008ad013f888138080179b0187a88076080023300783c8108080330700e9f480f0080202d00b9c4808a11f7a8000608011a700e514800e06d61000d00802fed0004b0803208020890508ac804e2d331000060801025001754803c10b0ec00467f9740005604f13c03be080a1ab001488832008b928003608014b701f0fc802418f3a4007c019c5c000c08013490094a480740ab5cc00ae080303b023bf0801802a4a0008208067c10010ec806801f44400420a60e1f000008811208090af000324804e08001e7080039701fc9900300800047080006bbea809000e17a064005808034c901863c803c0801231455c7c802cdb5684003a067d5800060803d9700233480843d0fa4005c08003c7004c4c801208012d1018218805a0802f2902b304802a046ae0002808002e7344850806c08011c500fca88026,
  0x800469010cfc800a080782b008e808008a3fdf0002a1516fc0022080038f14cbc881aadaf99400d40803edb0075dc830008028d50262b4803a08032c9000fd88050081afdd0008d8807c70fb900074080082306d6d881780807baf001ea88008112388001c0800653611070805432bff8004e0275dc001a0a8a58009c9ff500004e0802135009cac80b4057f2c0030034db4008a1aca08000a040bcc002a34ba200026227f7400c0025d8c007088c6d4020008022ed0eb0c480ae08037a9000478800a033e4c0006090db15000018800e080337f0015ec8064082106d00057c800c088992f00003c800c0805ad301ab74801a0800419007690800a0476c4004208004bd1ade8880a4092e789000010802a08378d10000dc80520800281030d9881e671e2cc02ca028098027602648400020804e530007e8802e0800a8b01dfc48050b0cc140072,
  0x240710007c0801d3500451880020802a89000b2480ae0801df5143518846208001990b4d848004754df400c28ad0880048080a561002198821c080774b00028080840802e5706a8c8802a60b5ac001c0803611008ed48080085714000a082270b00007880ea082c35f0000cc80540eb89c005a021a0800ea0800bdd1046dc801a040d600004032478001206fe64004e08017630ef148803608001df015e4c801e08001cf5d1c50803c0800edb00136880240806b8700b5b08002842bb400a80f552400660805e0d001a9080160800fd35fb044809c08022b704a61c800c7d418c002a08009551cd880806e08009ef0eb6e480701900a4003c0f965401940805579000c7c824a08003c7021f90816208009fd2cc2748036099ae00150080033d024fc080a208001cf0711248008088d6d700001c8006035260014a085c24001e04c73000360449cc000c0228bc003c,
  0x8007b5064efc801a1bd388008e62280c00c608061cd001650801a081a1d1000314801c080055d003e7c804808007f7002cf48050d4c0d400d803a26400b80801597026b4480060806fe300f7088068080285b001c888028b06a7800307f6128003c08004090119708020085252500007080900800449003af0805208000290a51a485040802e2d0008f480a8080078b019fec808003091c001805c45c00120800a3d5df9408010080004f1589a0802a113d0c0008029d140018764a04007e084aa4f0000b08036d337e400a208006f7003c2080540535880006080ce8f006394802808016e10471b4801a04b898001c7ad390009c088eb91000048800823e6a800a8091e8800580f7c68006e08053410006c480460615c0006e01e89c000a0cb010005a08afe4000e08100a5001e8080a2067c2400361553f000280800af31b768080c8,
  0xece9c0034080008308000b512f7a5004208000d31263a880440a2e60004208832f300001c801c08040670005948038081ab5500040c801806360400760f74b80002085dfc004e080a6ab003f98801c08000df3c2a00800e08012712eac6c807827a994001c080036d1868348012021d0804aa055b3c00840d23cc002426eb84036608065e3007e18814401eea0003803a9d000180800a1f153800800a082119d00017480084e1564003a0794280062036fdc00160aba68000e080055101a6148006080ed6b0005f0803c04fcb80040a7de2800323f4a24001e08027c1005128800a3694a400560801c81029ab8800c0813d2f0005e0804c08001f3008268801a08004ff002c1480300800b650c274c8024083e73b0000c4809c6ea964015402e7f401f808005e700cd44803e080090732bae0801e085f93f00008c82dc0805e6900031c812c1a1af40064,
  0x5a49e40022080081526c2b0802a0a4b3f900000c8038509d9400520802ccf01a778801a080658f000614805e79be28004e0853edb00003c80140874303000104801e08002a100f848805208231350000cc8044080064929ef3c8022080adcb000198803665cea40002066b98010601ab5c0008080b81900959c822e080316d005d80828c500c58013401a50000ac01ab08009808072d700ce48807608019331a886c80500800c830011e4807c080013708003fd043735001208002a11eae908038080024b0800259020b6100fa05dec400780803275061e9c803c5fb95c002c5d1814005803ff0c000893962c0010080056595f2bc80260808f530012808228102850061808002f5017e008018170510000a088794003c080021da7ea1c8018080019903d7dc8012083b1f10000f0800c08002f90067c880423bcab4001e3cae78000c080001308000250ec401003c100001f8fe2d880540682200026,
  0x361f8000964e2cf40044081edbd000b54810c087b4db000024801a08000e9055d808204080254b040e988028080a53b00106880180817131000768804a0abd9400520288c0005406cd3800067dfeec001e0800047246b708158080051b0539e0804246ec04002a1a0348001c080746b0011d0805a0800a81006c0c800808c380f000044857a080021d007d28801208096d300165c80500807e2f00e4dc8016083cd91000258805a079a04002a07a6a000140800d69016fd8800608002bd02ee9480540818ca1000c2c8034087c043000024804e1924800044080a0fd007648804e08008cb020c14802e080067f2424008012080009741fcdc80300804a3900030c803e3f0b0000602d0440000a061b9c02ae08006ad0476b08442080e4cd00011480804d84a4001c080149f026ebc805a08000a37969e0801e080031302360480a408046390031648198080156700140c803a080095f006c4880120800ac10019748050,
  0x800dab00de84803e687d88004870ade8002a7b1744001cbc86ec00060811b37002190806e638a2c008e0801b651b7c68804408000c7080019909c411004c080e80f0009788068080034702e46882940c8a80007008021e50659a0806808006a3002d708130393cf000600803f65027c308006080930b0003fc80260820bcd0009c8802408008bf0106f0801c08000e50450788002080314b00208c804208002097fc5108028080001717bb0080140ebbb80106054f3c0368360acc0028080bf330099e481b6081eb390000c080140800bdd71a96880480805f0900072880280da328009601d01c0038080cdc1002a4480124ae58800181ca5a800d8082351b000068800c080236b00f280804008000fb064b00806035fac00012055134003801b50c0082594ca800ea192c3c015ece9e78004008002e701cff880843dbdb00218b0da60001c080197912cfa88054,
  0x80025700c1e0802608002a100ff1480cc0809fb300034480240807f430003d4801e0805d65001658804008006f72af2e88062373684001208006bb1f3b5080040802f4d028b788008610fe80016080e95f0020ac813a0829c47000058804c0801cb700b64082f60800119080014b1406ed04cc286284002608014590706d0805208007cf0e829c803208004c70212c8801c057ab0000227446c00180801c3d092a5c801e0292400042055e4c002202d5e8006202e18c00822227500020080037101e0d0800a08410cf00045c8042080062301957880080804a0301f9888028084018001e01a0640096087b28d000030803e0801369010e14800a08009590c738080442a0218002208000df031c14807e0859bf3000048814a080c82900123c805c0415b400780cefcc00d00969f8700000c806808077cf00249480462f268004c21f386c0066066a5000300803f59025ad080080861400046,
  0x6c140400141b90d4000a082cd9b000138801406e0c0005a0562dc008414ee0400040819cff0010bc80140805179003adc809613208800c050fbb804f0041bc802ea23206c00184d134c003ad554f00008080b377004c4080160800bf5057a2c8060080c623000aa4802c025fdc00421559d80036080138b2e5104800a0804b3b00c40880f2080022d00a81c800a08002c51c8780801e0411b4001401efd4004c08001f708002bd00c2c500320bb8a0004827acf00052bc9d9c000679c7a0003c0801777059358803c0b2e30003609bcedb00000c806008000670628a4809608001e704cba8813a0800ac1002984800403c69c014063703401301459a401a604e23003963a33fc003a181d70003208e92d30000648028099da4002a0800551072378803008001610333d88030019ea8004208004cd136a7c8012,
  0x82478004815ecf8000a08043390269948014055fb400460801fff0201c080a48a1ef800ee0872bdb0000fc81e208112b70000e8800a0b8d4c001202ef2001740805c4b004cc8829c080009708000b30d4c0100e8064710011609b18c00fc08001cd2fd5cc80ea0801fa5000c98803c30d640000404c9f8001226271c00620a02a9f0000108024564f680076080f8c9005c6480b0082557f0000d4800a0b6e3800c0080283f0015188072080052723ac3c8006080029305f9888002087b5d50000ac806abf39a0002c03e0c8003c0800c0b4114d0805a08005cf018b2480060387d0013c08545ad00013882f4080065516c29081f808001bb00c900814414e3c80074080033b97ead0800608012b903ed1480f0080120d1c62f4801e08003c70bb828812408030fb00d62080020db194006444121c006e0804d29011368804c08002950736e0808a089607f000024801a048838003a,
  0x64ce400b208062210022c8803e08001df1c2a64836018d99c00541aa50c037c7b3144001408001190917bc8016144348003c0804115000840802a0b9364001208004ff0aace8804e08001c912591c80360810c4b0035408032080064900f9648058080013709fcfc8056080cd49000400805a0800cf709937480520800f310e4e58802a6358d40024080058f004fd4802c080040f05c6bc8070080010d0f74ac80380d361c00540803605006ed48060081ad5f000884806c2b5554002e080e3830003a8805608006d302acec80fc0800eef013aa4801e40c26801060801c4f0013d484fa28f238006a3a539c00d20800d79002f7080260d01b40006a594d800880892cfb0000188080628ac80006080045d0037c4800408000e302fed4803c0801c8b00b21480d2081607f0003a8801a0802443022abc8018080f87b004c248030280000546afe4806409996c0062080dc9300053880220a929f700000c8056,
  0x80000d12e1fc80180816c2d00150c801808000c708001bb0b6a25003807a1dc003a08007b509ca3881283239980004080538f00fba08030080058f0387c081b205b6f4006a1fcbd8002005d2f80198733138000c0ddf00002a08fa3a300004480f40881ac003c0800eb90301d4805c03767c000a08008e901e780804808003736d1a90801e080014b0151a480300285b4000c08008271a29748030086618d0000b480801f532c00d845d144006a080026936fdf880620806e810179ec809a080028700a9e0812e08000a30e88bc80822115000396080011b3d9044815c070bfc00d208010f106c5e880440803e410026f0804208170150000ac811208504550001c880021cb844000c08043bd001dbc8048080602300298c8040081e6110016a48072131148004403aed00034080038f0081a880120800097232044813402b0f40034139b9c003e0d406800a66790d40020,
  0x800f53000edc80380800b9b6fac94803610a620004c080943f0004f88014080359b001f6080360800d85286184801e0822b4d0007888016769e3c015c080325901e084863e4b31d800d239fb0c006c07a44c0010081f7db000a74800808003f100f364800c01c6f4000a02e8c0000e02c7d4006064b94c00100800755a5f384800c0801867000c5480060800b1b3538e08048022a100002080094d00763c80100803347037bfc80500800593b6dd64801e08018c1006c10800623a72400eeb4df38003047452800020814dcd0005cc80b41112d400482bc8a4001008000a7080029301abbd000808003b3077cec802e0429c0008a08001391e789c8024080669701ed74805c080116306f52c805208007c3025e48803008012bf00ff78832c080264b05c41080b4038438035441894001b408004eb08006790055c9000828a6f8002e08027770974948072028c98002c0812ccb0001f0803a,
  0x18dbc0003c0806f4d00c918801e14d1ec006e0802e970018b0817e08002392a522c80ce08011d706666880100a30c8036ca78aa0002c027478001c080015104a130802026c770004208081df0003d4803a40eca8002a3c990c00480b38d4003801deb40046250278003e080298700436c813607a490000e05d95c003c0716e4001802e3f403f4080059302001c82e2c517e00032080041b080092f003bcd0024080448f01015c8006156c880004080006b0a81208018197250001a02563c00940801b650118ec8044045fec000a080008b01ed98806206fe2c004604a598008c0801c990028308034080b327000168800cce38b000960893a1900002480c0c83a240012080008308000950d470100500336a0005208001a504c8cc80a4080081500a0e480420a1858500001080b80fc180010801bc90002624494c0034,
  0x802e6f0008f8816020f988004a080041901692480400800e6b010f5c8020081a22d0000bc801008001c908005bf017f3500a2034aa0008008000d307486083d87135700060080052711b390810609f144001e080bdef0001388050081be5d0008688048176608002e042b1c0078080041b007ddc803e09396d5000010804808001bb08002b301f06100240318f8001808112b10004e88042080022da5efec80820800d0f62c0a0805a0802f6f002a6c800262c2d80046080ba250009cc8096080bd410003f080de0d709400123e8e30006001e6f0002a0800c0702538c805a2e8df8005c0800a970076908276d3e04403a208007cf0098e0821a3622d40008080534b0002ec802808001614f24ec801a08005291192a8802808001c146d628805608015c5011bac80700ca4c4002a08314b70003d8801a081b38900008c8012080181d011690801e080b07d005abc8040080f067000ad48006081ed850001c88054cf07e00030,
  0x291cbc0034802e24001eda0700009038a5a0000e0a12dc02bc080703900147c81bc096ba6700002480800933543000014801c0812b110000cc804826b4ac004e080018d0c22b08054068238003008005651ca0e880200acad630000088006478ad400280800611004f1480480800089133fbc807a0807ea7000248803a080005908001f320cb1500f0080045509126c806c3292ec009c080160703bf1c80960804dcf0028388134080074b0053308006082f8570000ec8018081610b0003dc804e080245f06263880a20969a400a6062388000c0802cef04cd1080aa044fd4007208001b100cf9882f409fd30002804e660007208001bb567edc8068102f8c00ba0fe7c800a80800209011e888106be6b24011403dfa4000c080006d08001253f37750060080143300a23c801e429ea00054080004f112c38805608003292a4a8c80d60e0d6000420804d29000cfc8054080010702e26c806e,
  0x80bf9300046080542b1b48000a080e7d70005f48014080038b01496c808208065390132d8805004c2b80028082955b000b2880360809ebd00b06480381fb43400580201e400c093b2a40032082acdf00074880040803001002550802a04d10c0026080050b0042b082641201d8021c0801b73000b90819e0800c07077dec802246a310004208001a30193a48018041bec000c08000df1d9a0c80363a177800c20800cb301aabc80344b8fac003204ed18000408297d1000120807e0804963000d5c80509bf26c01d40801d87001f84809608005573b0a708016080109334ad3c801e06aba800540801ee3002fa080540803c650011288002134ad400760800a974da8e8800608127c900014480060d5cf0004408083e70105988034320dc0003208002954d2574804e080346d00b0c080461000013139f44800c023dfc004408007cf00291480400edd740030080b7130008ac8008,
  0x4aea000780800043080004f03dd31003c157ac8000c030ca000d2608fec0096081286b000190801209b4dc00460240600024080da8000808041110018c880780805dd701284880101b44880036251e5c003208006bb00ba58801cbab670001208002931bcce480720800b5100559880120805a1f02097c8036089241d0000a8803c5231a00024d2f25800664c2b04006608030df01e1808006acf13400200800fa12a299c808e0802dc508b3c880240800a61002490800c123c18001408260c90002508058373f20002008076b5007520800a080359b00069c807e03207000ae0857ae10000e483c6095d99700001881089804d8006608005cb03e1e480140809007008c84802808002870c363c800e232d680072081627d0005a4801c05bdc4005c08176ad001a24800a08335e30008108074080044f0cc148804201f3fc005408029f30059b4820859dd4401a6,
  0x8002ab018858825a081304b0002d4801c08002ef03f804802c080358d008104801c08007e1973b0c802408012af168d1480a40805d4700c55c804e080135d016a8081b608001cf0dc544838a0800481003d008010080689901d2e0800c0cefe800065687ac00362430f000024d280400540881b510000a48052100000b08000293345010072080a72d00051c80441014c4000a08007cd004c80809e0801f9706d8bc8030255f4c03100349ec027c08009eb00e1e4803c0802b13011754805006804400060c0b08009a08129e3000144802c15a00c005270d6580044080017508002c50236f100e408f185f000028803c0803dc105e6f081022733bc007e08010a3002f508036080024b02c9e4804608000352bb078805002577800460c732c007e08008dd01d6108072080038b01203c80200833aa300049c80160b64c00008080727700767080220862e2d0000248006081604f00096080860ee34c056a0802f5704ab008210,
  0x800151a5be10801008000c7080010115ae31006c01b948001e080b25b00078c80120804d9b02f9b88018049f380006cd2f6c0008080778100dbbc8064080546b001c14802a0882a3b0000f0800c0800869009cd880426ca46400cc08966cb0000e4803008315250000b48008495e9c00a60800b9b00864080420800e5701368c803c3b5c2c002a029850000208336a7000074838e24993000080803c43018f408010080136d0017a0805012c7000024080af99000328805a3ec744003a08353e3000450800c26974800060800517005154802a2f3508007a0be50405c28123a0004a080051b028b9480a80800191057ddc80340812d250004a48012080993b002fd08062080095f30951480183e8034002415c7cc00660821721000118800a66de240048081b07700045c80241d52fc0042080085d00b268806e080f27700013480040800397032afc8038082cc570000ac8102100002b62c920801c,
  0xf7e48001408004eb00d4e0800a080130d020ab4801408093c70036f48046218d18010a7af04402a00f3e8c0070080166d00659480787089b4009e0646a800160800097080015d1356fd003c0af734004e08007cf694ae88102c42174006e0e9098000432e3500096080127d006c9c816e08000670949f880620803f0b0004ac80fa080586f003090811a0800ce3078fb480620804c790118488060080017505e598801c0a43a0000208003fd017b848046043b90003c08002570800265017a79008cd9628000060802b5509ba8c805808098c900d7f4801a88a6f00004080147103fbe8801e0802a55017b8c80ce106730016e080161b05d03484ce081dbbd000938800a08000c708000f10dac650062a717600022d608fc001a391c58003404128000e0080475d0090408186619654007e0803ee70379d8801cd1b98000060801d09006864804e17da080062717c1c0012,
  0x5741c001208001370800565023981000a3187a400320809c490082a88010080f5fb002ec8802408007611a83e080e41fce7802280804c2100091882940845a0043208000290800199211e6d000e026aa0002808012bf05bdd080b43672780038c714c80004080ab8900b670803e01b4e4003c08004b105c37480300800a3100202c806c08006473fed1480121366600028080026500f030802098f530002206d83c00420801c190d82e8805408007510b7060811c080ee73000d18800a0a660d700000c800e04afc8003c08069e300e68081000808077000a808072080af9f00018c81b64f899002e20801837002994832a08002690076c8800e08036d100b53c801c08132970001a480d4309f4c002a0808785000e988024080009d9d8c80803c08025d9028438802a088c7c001e08320b3000728801008086a700028880020811cf50003ac802a0bff00005808dbd0000e081c3b50009ac801803be4c011e,
  0x801a510010bc807e080a3550044e88036080a10b00e0948024071994006841e1a4026a324580012a08097b100623480da08c64801ce0284ec00160800a67020790800c0c97c80042080015b45b1cc806608000b323443880421218cc002a08360d100069081da0813b95001bfc801208ea889000048801e18ff0c004440d47c0058506f64003208004a349c7c08066a90c7c00540800859004234801065eb5400201fb59c001e0742d000462023ec036c080e1b5000234800e07c43000060821d010000ec801e08623f30000388090194078003a08001991af78480260805beb002c18805208016092478cc842e2a24980054080cb030013a0801808dff45000010806408031a9000e58805031dd98003c0802e390105d080a678ec3400aa08005cf002b90806c080d7ad0075e8806009d268002e083e75f00015c801a08002f900eb288070083f9dd0005e88002,
  0x1ebd8004608017090052a48096080013304b750800e08000adb21f0c807208004190067d0803404df8800122cd7bc01046f014c03ee0db4e0000608966d9000084801e08012cd07bdf880380fe498001c0800301049a10800e08004b100734c800c080831b001b4c807c080211300cdbc809608010c103418880240800c250d263081040806f3d002de880588006b8000c08055070093008128084db01000050830c083dac300048880482a6698002a0800e2700450480104ae50c016a080f3af000c4080e4089afed00002881683dc22800720800ddb0261a4802e7f267800ea1b5b440026080f805000e0880100cb26800c008003fb01fab880120215dc00a409fd0c00100803ad5006354800618039000ae1e9bac0048080013302162480c8080037103ed6480fc02705c004e08005ab00848080340800d1f036dc8802a181a04000ebefdc8004c080187f002190801e,
  0x80074b01a0d0802a04ceb4002603d0f0000a080733d019f44803e0c4ae0011a14008401a446886c03be0697080018080239501792880920804aed0098448012080078b018af0800a081ea1f0001bc802a080006108001a52d66a9400808015b52b32c8800402b5f000480809557005a60803808004d5006a908028080006b12b2e08048080944f001a70800808136db001400806c8e50c8005e08013f9055c2c80620800fd90159c880ac0801a05004950805c0812cd900108880103b90e8009e0802ec100223480046e38bc003e2edde8019e2b5a4c0214080677901be04847c0825079000944800a08020e7033fa880180800b2d0122588020080821f001418802403d8100040073650007208a7455000024804a034e38006613979c00040cb79c002c08004073a64548028922fec001e0801a2d000de0801216c3bc008403c1ec005004090401fe080100f1eca288048,
  0x82a6d3000210803c080356f067c68802015146800540806fb5000fd0807808000ad021ee08072080076100799480d8083c6290001fc811808002d70149dc80f00800083080033b07866d001a080035f1e04d880540552e000940ad9b8000808003f50067e880280b0ec800c20801087529744800602109801bc08375d10001308094080014b03c858823c080136d2c84b08024080feb3000208804802c1e8002819393800240800acf039f0080246d363801321c454401ac081f3130000f4801608002810800355023af100020801835004004800c080202d04601c804c0801c3d04da6c805c68ccb40256461b080048080017f08003d700dd8900da083dc400400811da70000fc839c01d82c001e080002f69858080c2080a2bb00091480061b6d30004c0800ec302f9288008034c58004c6c25b00074080252707e728800a62be54001408001fd26cd7c80220885d2f0000d882000804c33009da880184a11e80004,
  0x8004bd1447ac8016080055d0700f88050080052700971880d6257604017c080b17900203c81360803acd00073881b80800b1136623880460c38c4018608a66c900006081020803229004a1c810a08051df0155d8801e080444500d8d4802208006c5060c78800642e5ec0014031a44001ebc1418000a0803bd1001a948018530c04021c0802f1101bfcc81340806aa3000d348064100004713ccd48050080a5a7000794800c0b0c8c00341a9814002c084ccd500004c80360802159000788804c0407d001ec080480700a48881040750d0001202d8cc000c08020270457cc808408002391049d4813c080c95f00246c80061b9a08000808015c1084fc88064083a30002001c97000300800305004990802a08005cb0236bc80e2080568d000348823a08017e9009114804e080008905ebd88282080035b22752c8080080dc9900069480068811c8003cb3f3e00028080a855001bf0802c080a11b0005088064,
  0x870fe0003c05ce28003408087c500870080204e8fc000c60810e1f000cbc82ca0807151008fe0802e081fd3f00038480aa080003d08000a7d4ca11005e045e94001e080c065007a2880180e76d800ba08012c100177c81be08001cf09b848809a08019810075cc83060286380038054f580088080004f080006b54a219000e0813991000134800405d864003802cc9c004c021d2c0002080299b0017c88030080cfcd004cb8801e08006fd02f6fc80220a77a8007e08003b907e48c803008000fb016fec8002a8c2a800540800b29023b00811e0800fa30014648392048a600010080013344ef808084081656500067880080800f17018a8880160801b250039fc803e08052eb00ebc0809c210d18004e04dbb4002a080004308001a503a2c9002804549800e0081d18b000ba88072097c33500001c800c09e5340064a1d9fc003e1ff868001608029690595a480121a992800060851d910001148014,
  0xc41bc03a20800647002558805e0800aab009354802c08640e70000348064140f04000c08148c30002948026080010d02aba880781532980016220fec0014048cec001211d88000540b07b8001c080025f1a2f20804809f09000120802c090158c480480800a39068c9480b003283c018a21a2a800203cf9080022080e63900033c80ae2b471800020802309000c2c804c0800089080082302592d004808005574be01c82822e8d980114080002907d550807a08007270d2ecc801e0800241011980806a080302300071480060804c7f01b2a0800e08075d9000404805493ae940006080085925223080725f311c001c223ecc00c8080044f252d9481f608b5f550000a882f0080028707d678802408007eb013970807c310e180042438a1400080800a6100f3f480067f9078000408013eb2721f08032763274003c06883c000408084230037d4800c080394d000c0c804a,
  0x8000f108001af024181002ad74c24006e04c8d001e0d9a270012aa06d4c0120080023b00c14480ec08fa74001e08002e31a7ad8801ebb667c003a0800287007398800c08040df000420801e0521c40026080881f012398800c78ec80001c08111bf000198803010e25801201b757803ae079a7c0002039598004608001c9080022300e4e5007a03abf800180800241080033d0075690004080258d0479d0808401acb8000e05257c003608032cb081a008262080c8cf0019bc823c0800cf711934480580eefa40014cf0e8c00060800ce500c560803cd05418000c0858609000230803408005ab009708805608080a50001fc801e419200000a080010d08001eb01a6dd0096033fc000600800d1f03240080e008001911c3ac0800c0818c170003e8802a0ba247300000480580801639000d5c800e5dd738004008900310000a8802a08008cb02b944801e08012d1013d58804a08032c90771c4827c,
  0x83a6850001c080040800503ce2a588006080017b54ba2480a208164ad000708802608871e700001c819202f73800dc0804b070003c0804e080016100a07480180803c650011f48026034198000a080370700092480b40800409055d34800e080035b098c5080100e0f1000e00800b5d0b20f0801208434750004fc80ca098538001a080413300d55c801603ded8017c0f7ba00030086f52900014080222290ec00062e21b00050d94810000a080a6f700d944803207230800c694317403f6081b20001008000b303d740800ccf3bb8003608005b312129c80e0080038f02df748016212730003006e5b0002408475f7000288804a6d54f4000a0800853d3488080500332e00040041ca0003e0800713005b9c81a801a81400840800e5903da7c80c8080078b0130c4805808003ad0063fc80060800c9518ec40803c0808609001728800808011c303c088801008d4f8000c,
  0x855c1b00018c8008080662900045480640836bc500041480140e4c5c000608036110038988070080188f001f688050b72168005803b9b803181416a802580802f090354a8819208021410d4de480140803199001c2480be091a100038037d80007e08007c90056fc807c08077d500125480ae089eb00008035a20003ac892bc0020d7fdd4006608003b92932608070080109100d740801410cf28003008001e76855b8800608627a300004c800c08119990003ac800a0e8800001e080150500c33c80200806ff1000b248016081cf9900046880fe08000e9648454801e0859657000160820817271002520803c1700053483bc068174000408003970800509006355007e0800de5008a3080483e9d60001423228800780802c7700d958801821c958004e0800f17003284803c08006fd00fb74801c08000710800685030175002a9f23580026023cbc00c00806c9b00029c8034080f5f90008c480c2,
  0x8539d4007e0800af10d0038801208005cf044d0c801433c5a400160a04400012a491e400020837dfb000088800408bad49000090800c0c3d98002c0805ebb0098e080601df560000a080db11000384806803f4dc001e9c0bc0000a01ed2c00068de820005423f748005a08001190174cc801208000670c2fa080480800665caad9080140f6e080004270ea00066314afc002c11bb14000608196e100131080280804c790010e080a208014b704df7c803e8690600088a3cb90005c899e58008a15460401c06c9f84069056fea400ba740c100044085b2800600802ac50c62a8807809ce38002a08064c900053c801602dfa80020149468000603ba740090027c740006080e2fd000280801825e370002e080690b0012fc801406f70c00169244e00060080bd61001da08006,
  0x8b1984001808029870271cc801608001cd178ba8802008018df001a98802808082c700427880d2025a4c0012080152b2d3de082640245580408080035b0169c880a801b0180006984294001aa1729800121000ac00429c9010000c0d11c8002809229800080800071080010f06633900045c0f700020771e300096080006b09896c801e082aee30000e8816e0858f870002bc80b80d2ffc0146852730001c15a818001808004d5199578802008064210027f880400800107015b28806833e03801140802333073ed0801008008f901605084820b923c00a0095acc009c080071f3221048006058f98003c0800fef2e941080f0081f2b50002d0804e0317ac0090021d1400021bb590007810fb40002e088af400800808335002bcc801e08005930767188046083aff300027c800e0ca180004e080013702ea54803a080189d000e70801e,
  0x8ce2ac00066c2320000c2efaf80070059a78001808275450004c88248080075500f3f8803a0beb54005006d7a400180befc4000629f978001601d07c001e0f165000080800b15002260802aafd924001674c2e00014c78218002208007d30329ac8048080338307ed748054048bdc007405cabc00be02d61800de0298d4024e080d50b000f40822e43a65c0004a2000c00924d0788000a0802f050096b480de0800e7107fae88080080ee490013d8800c8ede9001e60805ba30158fc8004080184d0069fc8030b8c02c001816844400080cc51e5000004806a08027a700b208805408006236767a080080834c0700005080046c92e800380817d47000898802a02734c01f608007db00c438800670d7e4002a46c6c800420800a3902d1d4801858fddc002a08078790023d080120c4d7c005c,
  0x42138000e08000d301150c806c019e740082926d0000aa0800dab09acf4801e08001f30432b08022080028708005d100ac8d001e56b1d0000e517894002a0800061298d808012080089b150b548042393428000427c1b0000e03dc54004e206458002a0800529038fb480124762600036081fe7f00019c80120803263000970829e0800a674050fc803c28f2fc02e430d5d4015a0800373477ea0801a0c226c001008002ab0ea36c80080806fcd00775c800c08039ef004c54801e0247e800042d04e00014080064d0040588028356a48001408026270047808040080004f0800199061201001a08698d100020c80fa1cdf280006080008b08000b3105415002632be8000cc13cfe80016080013902298c80f8080189b06302c8436080009d080010708232100120888fc00fc01f7ac0014379e5c00d20739d800780801d7100f848802a08006f1004ab480300de0bc0054,
  0x800bcf0053dc808073df5c007c083b4b30004d4801eb84da800bc26aaa0006a10218c02302dd43c0016080020b58cc8080120d449c0032080dd390022e88016080011b0358a480cc08001b736f99c80c25feed0000c080d7fb0012e8800408000c508002b304dd91006cb6f988005c08074e1000200802402bb38001e08255eb00094c801e04b8c000701c8a20002a08038990049ec83f80801ca5005f8c805803300c001a0802d9d002578817a0815f4300022c8136080015113a4d8811008006d97f9b8880e40231b000123ebafc0004080010d05886c80aa08008237d7b3080040800e27031bd8802c1f9db000b4029cf80024080009708000e32f28210010080229f0075c080126f4aac006c080044500cef480120800f5b0c95a08066080a111002904803c0801f010425f4807830c30c001e08005bf003b108474100001d080007f0e66b9000808012b51a74b8805a080183b0013e4816c08032a7001a4c829a,
  0xaba3c03be080092367494080aa099f8c7000014802a080029308005e700d1990024080b495001990806a080064d04560c80c21bb00800f4239e5000420800c0b0044948056080013300b7a080462326740032080016702d530802208003d700b364801a08020c50148588130023bc80114d45dd000bc0831f130003c880520809a7f0039b4807e080034710d5388066080075100a07482f40801795003a1481a6063c68004e02728c005e08086cf002400806c087708002007fe38000631f41400240811713000194807e235bb800040537300008704c8000340800b65004e188054019ad0018808000bf0332208004080220f01ac288032141fdc0012032710006c04bb18003608197750004e480120810523000658802a082563f00040c828e0813fcd0000e881ba08005a7004524802a416730000c0801b6b001818803c080024b2953e0802608207ef000cf4801619cae8004e,
  0x80ebdf00483c809e411cf8002e01a97c000c08004ff12537c802c437e240006d52690000a080005918bdfc80080eb22c006608011270a6d60801c01a028002a024aa4005a0f5fa0005408058f902aa38807269e5bc0006081242d000c1880140de6e0000608015371bf634803a2fd7200014072d8801742c3210051408004c7231c4880443c6b60002e08075910004148024080258100b34c808a080002f08000430505f900d4080010f201ac080460805c77000b048008082957f000074801802423c0096022b88006a153d74000c036024002c01a5b40006b2a9080058080151101a2f8803608008bd4aca6c80300800cb500803481080800815129c84813a080222500227880340808b93000a5080183a9fe0005008016ed01ffc08006080047f00490c802a08005510d88e0800c02441800401a3a4800060b991c0074570634000c,
  0x8003f1006a8080260801ae30cb94480ee08106510045a8802a080a0c003208014e7125660800a14616c000808004b100b77481120801091213c1880440800067048ad0808e0f6654003c08d000300002480325f48680042085441500025c812408047a5000e4c81e8080b3030028fc810e08052ab00d3a08190a36800000609fc9c0086083dc990002d881aa0800d85006a9480cc08000e308001a3017c8500540801ead028e648034080ec510001bc80123a07880006cc3f24002a29344800b4080159701950080143b0b78001e238e94001c08003ad080050b00438d000e162e3800b408005cb0841a0805808d810024e99023c03fa08320e70000608006086d1270001bc8018065b2c0036332ce80006080060d00afd4802c08003d10bda1c8034080258d0af20c804a08006170273b880ba03c79c0024174e54002808046d500198c80260884f0100004080be6748bc008c0801b3b00216482a4,
  0x3422cc00902416cc00120838ab500017880a25131ac00c68837980052080047f15aa34809c9b0514001e080955d00186081da217ee402d808008150825048268080569b00039c807401ab3c0010a16cc4006801b964002e92d588006e105b6c005a080a71500066880280815f2b000618800885b848000c02b1b0008408b10a70000b88010083aa83000048801e0800287008d3c801420d404000c080704f0007e480f008003f50cc40c818a08001070691f8807e0800f0708af0c802c36530c0046080059f22a1d8803222213c02b00563ac00d40528ec01c601dac002dc04210800080805045003b9880280803109013578800c08024b50013b0806808000611795408024911d38002a080015106ada48030080136d01471c800a08007e10d4670800809c520002a01c00c01540800115389514811c09fcd400220d06f80054,
  0x800257016c5080c0080205f00b910806001d3d0020a0baf2400ba411c780272080161b001c6c80102d120c0048098b22700000c802a19db20003203c5e400a60810823000c3080440aeec800240807225004c60801c038208001e484524005061aaac0048080149f00302c804c082de1700030c8002032060001e10180c00b2080139100168080080805d470029308022084f51900015c81280801dc50033d4802a08049e100b1f8808408003971fa38080f64a4094058c0cb4cc001808002b308008bf005305001e0b13900012447f3c004e02847000360806f4d000954801a08051b900065080100801de10009f080140812c47000e18809c0804b6500ec90801c8d4248003261ab3c0060080207d00076480120830bf9000430802808000ad5db5e080380e89d000520801445038a54804a1fdc08002e28be64006e080a7590002808040080002f0800251276601001a,
  0x8069490154d08160024f9002e8329dc000360802d0703cc24801a088154d0000e080180800cbb02ab50805e05474400260801bd71437c88018bf7748004c120de0000e24f56c001814cee4006008010af066824806a0800095028140806208470ab00007c800c03d34c008414cb54000a08003df005ec8805a08003a90072e4815e0321c80076080078b26460c80fe0265f000b231014c01dc087de6d0000ac8036080037108004eb011609040e24ebf4006608003b30b4d0080de19321c005408218e30002cc801808016eb13654c800a21c19800480802eb10156788006080002981f18c800e59b8a0002804f8f0002606f06400100800fe92b7c4c807e081c4390005e88012080218504bedc801e08012cd0012a880500221f80204080571f000b6080040803bad00244880080815aeb000f28804608004eb004a4c80622012480048080041933e398805e080222b0028a4804e,
  0x80071fd9d7f8800c0800a6300adb0801208e5045000014809a080130d3f4c68802c0800251cc7dc080fa05f364008c12f9d4008e08211b70008e8800c705600002a08131630009e480240800a3900db24800e08005090066e880a00802e79005328842008000d308001990236b900f20800c91032c54802e03e11800600b32f80126080817f00e304802008003fd0e81fc80120816211000478809608068d1014e6c803608008ef03a780800c07acc800040800fbb076da08018082934d000090806e0da20c00466c697800c60803481008a8481a669cc70013e0800ad900fd3481a802346c0014080037300cb748046064a100068080013d02f5a08042081873900070c80a8080035f150b3c80a0b13204003008039bf00ea248332d2ad3800460808cc50020f4807e08f1c001080eef50001a080551b026d1c803608000b3017590800a0803dbb04656c800e0802da900c520801c0882f030000788078080002b08000e50e7f190134,
  0x6fed000440800269055be8818408007370f6180814008188a700050081480800c9d01dfd0800609278ad00000c804202b3e000120800fb3001fec800e091ae0004ecca9fc00be080003b0435a880de28f9a403b40801615000e4c8018080796700b7cc802c29b52c000c080ba25009d1c809a0805035000f90800809608000063a7984004808006fd00ddcc8018088c35100001c8022080026505655080ea9f00fc040829aa8c01440803121065154800e08c7129000038800a08036f7025a7c802008006d90042d480100803be30012fc8008080127d00a28c808e059268000e620bac001208016db019828804208040bd0015ac804808001070e5844803604002800040eec80003875eff0001e08006f760d50480240802b4f001f0480300800af10016c480de080064714a91080d008008cb029eb0805004ead00298029d00018694a84402ae08e938d000038802a08000d36e5f64801e,
  0x8000f10d8c4884b80813c750033e8804c08003978cebc0803207417c00bebd3ba0001425b3f8006c080fcb5002e6081ea0800175038de4801a0b068bd00000880043decf00204034368002013f4480034542ca0004265565c002a080594500052880020807277003c2c800c0ab85c001e0bd05000762a6e640032125f60006408a24df0000a8801408055d902719080b269378c0020b0c90c00120805a4d002e18805808072cb003bb8842e08fc85300005c8150703324002808000a72de19c804e130b30005c0800a8100195880124773bc017a0800a970190008136080030501fbe480360800161c80b088008080e131000298802aad9d44004608000a308000ad08de89004e380a84003e0802a6d0272608060443c20000a815fc4005c0803611000ed480160924d800380800043039c38801c08002ef0101408038033b50002808010251008008078,
  0x8006bb00b690806a08005270116c4805a08011fb1062a88042080017f056cac80a20806b5f0142e080300818d570003c0805c0803ee10179c8801ed5865c000c0801d7d00755c80a03a8b6400540818d9d001e6c8092083423100053880100800611d5bad880c608031b10495e4802a0363a800180800c31002088803223a98c00460491b8004e082bcfd00063c80020801d4b000f688004080353b005a6080b439e058002a08000d308004a90399cd00a4026f8c00220d32a80042080390101d6948032081bacd0000b081020800aed002a1482c43cadd401a468b154000a08000b51886e8805cc140f0000a080464300132c801242d12800180800db76cf858801841785800cc08085e10012608026080399b00e5c4803a081d297000120805608196d5000e5480040817cf3000c3c80240809af30025d4800e7eb068001e05a91c002820778c000c86e41c0030081144900018c8042080045502c580809c,
  0x8059f500cdc08084080355100077881f20801a3f006e8481a4168b140030126cf4003408002a50188c480961393380050080010f034d388046081ebc900032480082283dc00fa01c098002c0800233031070803c0ed2980006bf3a4c001c6cfe34005c080ecd70016e4801608007d35db07080d2a1a8940002080019908e56880a008140650001988024080006105a3c0806c11abb8000241f0b4031009b517300000c818008030bf002d84800c08007b5004bb480183b1084001a0801871001978803496af2001c808000b33ea81083440df288002e38393400ae076b900008697000003a15570c002008293410001fc807e08016b5000df0800408038dd008da8802008009c701e17880128e24640064b36f4c003014579400020800d790268a8806008189850011188006136da401da08007093caa0880360800c890f4dec8378044ad401b6,
  0x4bbc4001e20cfa0003808001613de19080520831a63000054803e090c433000010802e080028d1192d480080870f510001c480060800829007978801c0800ac100d560802004486000c601de9c005203f3f001d408013f9052d88807a08054b3000cdc801e0801b8305a908800a08091f3007efc8044595fac014234414800fe100015b026e04801e08014e301e74080fc02618800160800c4131dba4810e0803ec9002a0080147f2608004c2e77c0001a088a9c007e080038b03c41080beb0598c002c085501f00002c80585e344c002408142db0000cc806008008530072fc81fa0811da700037081ba080f8f90022a4804e08002f9007f8082fc080112d07964880120572cc002a080131907ceb0806a082cf7b00099c803207320802260800f4f0a797c80182097b400123b4ac8003008001fd080026504594901040800d8707c6f080120809f7d00d564800a0802ccf0acd58801808b40dd0000488014,
  0x80068301ec8c8016129468000e080026b04109c802208002090329e880481bac3800180800133080089f00e8c9004a0800ddb00a9dc8004089e8c01d6080cdf70051b080ee03ebd402529ad3d000ea77bb2401380864bf700003c800e0802be70935f0807264d1ac00400801d9502a2f4801e2095500012082a9bf00038480ea4690f8006008000b503d5188020022a6800420801565002354805a081bab1001f0080340eda08006e0844ccb00008c803a0801b3b014ef880380803cd1000db88054082134d000b30801808008711da800803a080062f1031dc809803632c015602153000ae76005400d808287400a8096554025e08c075d000068810805ba9800b2080003d173e8c801812c8dc004e373e4800085becf8000408010af0195c0801208060850003e480140d97cc01f008003010074dc802c49f4cc03ee080156b003ae080325121d40010,
  0x862687000118800c080a39f0002c0801e7aed0c000a6d0050004231f64400b023a0740196080044f021a20864a56c69c003c080006b08000c1153ca5002a0fd400006008246970007408024080753b00311880180809a75008cd880821ffaac002a6efaf000121fde2c00365ed0a0001e080067f2caec48038086b29d0000c480901f0ebc001c080bf7100459c802c080220f0098748028026ba4004435af1c006a080052f00ed78800e03a6b400100217a4001e12e0a0001e08217ed0003e480020800de70861a0802a15fed4002408010790022cc80060270e8004208000294bf53c808e08008ef004d2880ba080024101542c820a0801c1318f33083ec281548040208d2349000014801e04f2b8005204640400480800b29065cdc80123816600002379dd400280816b7d0000cc801a02a96800300801f75001858803c0848a33000080801e,
  0x800b894836d0802461e298003402e5c00042080a20700719480240823561000cb4801a1115c00094080006705959880140999bef000010805e08003714dba7c802003f02c0030123ee4000a0801dd7003300800c0809aff001638801a385414004808003376f628c806445c0fc005c0ffcec007601a6e8008a0804c0d00111c800c080dd870029c480f86809fc007213b508007246466c00de0800359007dc8807c0801159000f6080bc0800a8b065168802a0802db50050ec81800974a4048a080008b08002d70a08c100120800eef0017f4802c0ee8c4000a0801e4d04d9d08012362f0400b40802309004d1c808a08009f500f270809008000c701f6508020080478903b3508030080440b00fcb08058149a60002c056d280028080064700cd088060080003d08001992b00990030055f080114356a300008a26320006601c2bc001e114c580046081a02900045c801a,
  0x806e75002120800c08005cb00aa68801202d8840016080049d019e488044022f10008208145390004ec800c0800e2f0273cc80449bb3c40046080006b2e770080c008001d308002830079810020080032b005840801c0705d8000667eda400389e872400103b211c001e08000f1027150806608006ad6ab4d4805c080263f084dcc81e60802ac50038e083ae04ab0c02d002b3dc00a8091dbdd000014804e08078830004a88010080ee630003a880060802f2704025480200802195001ad4801608002a108004eb0064e1003c05695800560901b4001c080490d0017c4804a082fd970009708030a539d00022a0dcf400240800fb30c1854803004bd8c00364d68f80074080095500b7108078080016700f5e0800a080169700ca5c800205066800280a5618003008001e724c378884c0800c891c7e80801208003f10120fc8026080006d08001910412f10024080035f00bf38805e080f881000c0c80a20809941009768802c,
  0x803b71001e848140080085f28b35c802a0196f00022080491900ffcc806e034f1000780800a8500dd20800a0819c130003b48114080fd0d00036c805408004bd00305480866ae590007003d6b005e208aad4008c080055701d074804637c1e8000ed35bcc000a07c51800140ddd50002229613c0006226680000e7308c40022082d22f0004e08014080bd9b0020c880be032bbc00b003e9e4008453af3400840801da70032fc801e08a730006004cd90001808c8437000020801c062ef8003e2dee1c00a00866a0100006c80064cf7a000020813cbb000ba4800a0802bfd01e258807a3c48140064080267b00b2ec8006019b00001a02d96400280685d402047fe66c02d0d58f7c003e05b9e8006a01dd3c0264109e2401340802359000e5480f0080262904a7bc800c0708dc001e,
  0xd1d7800860802c39000a7c80be08218930007b0809c4758a80036082603300057c805a0800e8f02c7d8824e08008bf01f6ac80a808047fb00d73c819808000ad08001c901a0d500f4b34aa400120800565040470805c08175eb0012b8812c0292a000120805d9501ba6c8084080166900c4dc801208009430054108076044eec0024080015107d18480382a10ac002208236ad000288811408006d935070080f0331da000b4068e980080c8bd68005a157f94015a080078d004410817008001eb04139081fc0c47e8003208011632f236c8016080329f020a78805c02d430005a0807a110008e4801e04a44000b808001370689d0802c0c0748002a1a1aac02fe035868002a08021a100a7ac800c6554ac004a080128f0cfd488046080addb0040d480a2046398003e07663c002419aaac00ba5beee0005a080232900543480060802f7d005e60808417a668000a,
  0x80004f08d4688012080100f003dbc809c0d800c006e0a63a00040080325d0008a0801408050c9015d4881540859f3b000030803c600eb8011a08018370023ac800e0a56580028b333b800960800e7525b744821208269330003c88018080abaf00527880300e45480054aed73000886b166000c208034d300dbf481cc08002dd0050f4810a0800455182d108046080051100a62c801208000d30a8900802a080669b000294802c080015b08001c906943500420b5f90010c08021410009a881140800b510030f0806e08a8fc001c72189c001402f94400e4080042700832c800a0809e0b007d2880367b6f6c000e0c7090004c74e03801140807a1b0004b08002086c01f00004c8076aca94003023ac5dc01fcac4ed400180850f110002048030c386c4004a25df2001e63b8a6c000c08af67900001c80420803c290034e8808e4dd0b400080800e2f003efc800a,
  0x80064d00d09880620822031000ddc80520800b1106d380801203c144005a08007bb018e2880602ee018004e024aec00d40a4e2400e421c73c01140d2814023404700c00300800509509fec80dc0800dff00288c8212080017f41b6d08034080092b007d88802408001e705a6608138080031d08004e1004bf1002a08007e13cdf8c801a0800199257a68800a06de24002479e78c00cc01e4a4000ed185b80034080f7a500057080d808000250666c0800c0800191080568803808050b70118a880100800727014b08804401ea70005a3419fc001c08280c001403b36c00120b1110d0000088024278f50005a2679dc002e0800083541c8082d202ca1c016e080406100ec0080a606c0e4003c038cdc001a37bc9800480a761790000088030032938007098386800800805e2b0011a8810201a6fc01c80c07e9700000480240465140022,
  0x8004a31141c0802e08034af03546c80680800a6107c46c80120802263006d30804808011ef004660804e080254308e25c801008002f5018ffc8006154998003c945420001e080f1370011f48038095916f000014808401c5f400ca17b548003c081cf4b0002a082480803cbf00c5b08136086f30d0000cc802c080060701e12483040d64f40062080036d0097c08058069ff00026108284008808021950b17d4801a080016f0a460080907e5da0000a03963c000864a41400280800e1d0270fc80120800a6703973880ae080094f007e24807e08044fb03e0d08014080363b000898801c027390001401a2a801ce130ccc00460803dbb0003c0801455ac0800d208006f76ea8fc8264d083ac002ea8ba3000022919f4002a67b0e8008e698eec012c238c2c0012022260017a080082901217480cc09a6ec001413b6c400720800eef00de388070,
  0x80020b016d508154052b480050350f480004082e9670000c0800e0800397010b04804808006a1078334820208002dd016f50804e084a843000084800208193a50002b080122bd41c00280807c19001ddc803001babc00f808029110037fc82e8cc3a24038e3000003631cc0c12e0807ef7000574804e16e9880024080002908000c52c140100040bdcd800083c278800280809287005b6880120801e070476dc8006098ea770000188006080058f0069b48012021918009608013af19f464803c173ba400180807721009d8c803c08000c54ed1dc80021c7638001e080103d00271c80180814b4b002b648126080735b0001f080160805e7500048c805608003371b8f7881c6081d25d0002dc81224dac2800820802a9d0007748252080043f406b6084160803b2d000634803c08032cf0004fc801c092b74009e08003a1052c88803a4029fc000e0878be100009880420810c810005ec801615b238003008087a1000fa88074,
  0x81157f0000dc80829e46c0006204145c0022080051500991880020800071027a0c800a025ce0000e18d0c4002a0999d000340817d4900013880600800dcd005d7880320805fcf0055c48028092611b00000c80020800eb9023870802804a88000680874700088080015b03e76083240de6a8013a08f9bbf00003480a208001eb01b26080b87f25d000682a2a2001860808411009d4c802e08022b7040ed880fe080d95100088c800408027b903819c80060801a23153558800e3b026c00640800c1100f66c80121289a000020740e4002808002bd06bd0c80260800d2b2df8c080360824ecb00019480302c2864000a082c20003c2e1448023a9d415403c2082f4fd00059081360a581c003c080010f0800283046b85000808023bf0014cc802a0800907004508801008002650139988012080ac15000da480c0087f4b100012c801208001a3ba2c40801a0801c090012ec80120809299002368806c,
  0x8002b30bc000800c08013f9004558806481e6a0002408130190019c8804a031b7c003a06be5002960810a6f001ab4812a08038470245d0817c03dd08004c12e040005409b65d7000018804402d050004e08026d50048348004080023355ae2c8048081482b0022448044082d9f70001dc803c142e9400425f16b80034080f4130004b0805c08009ef002b58801c080061106f18080f808007375b6430807008007c334107083c80800d8700d42080c4080aee90007c88038080004f183d7880340800409012e40800808003e52a7ab080220800a7504d3f4808c080023317985480940800a570057548044047054003650e8b8001211666c006003a484000604e6e800240802149080c00800a022c2c005408005ab020424807e33c4f800662f559c02a8080143300da54804cbed7540018080f2330034d480f238fd8000463fe31c017c082c07b000074840c14b98c0050,
  0x37174001008b549500002480087c166c001c080189b17f3f480f2083b70000c28c7a800e4080205f0008f080ac6785880168344c88011c0803e2900cb3081001ccfb0028e0869cd900015c800e08019510028d8803013f0d800120805bb101433c8054081fbaf00038c8070080055d8da1348026080a2c5000200801008000590836a0802a080185506327c802608000714907c08082063ef400200e7af4000c08001670ae76c8042081a50f00016080361e0e3c0076080240b03f9a881f2020d8400d204b480001e099dea900000c8078078504001a0800493292060805a0bc9ec00184c9ed40100050d540062084c7d5000068824c0800a1f0d1420839009d8400010080026987bb2080481e375000320800c91003df4801c0800223080033501497d002c1e8f3c0058080188f07524c80360800e87094500801e8f0c04001809b921d00000c801a0c32200030,
  0x84ed370001e8819c0d23c0004808000ad01d490835a0800053795b1c812c06f48c00022ca02000c422fc38003e080051b1b2704813087489c001218e53800080806e17000a2880163fd26c00081078f400b40805453009574804e032c68000a426ce4001a08002410096808022080033b00600c805a8133480002080008b08004450608ed016863fd1c026407877c006608100510003a080400843c2d00006080320800751017b3c80821bb3e80024041e5000d208009a300996c80540800089080035f032d2500200811cb9001784801201bc40001008006fb0d1160808c2d38f8001c3d1f7002580c77a001c2095872b00002482100803d1b0022ec804a11f608000a071094003c0800f4f00225c803040a0ac0056080a723005b70803c0b63775000008801613707c006e9cf59000c00800cfb0017f080ba0800137080027706968d01ba13a3580026,
  0x8162d100310c807c0804d6b00decc839e6431e0000c08001eb00e6c880e4b28d0000280815bab00045080980800101080015b06a18101a2167b74000c080089f00378c80aaa29ef00016020334007a87c3b000241000083032078801603330c00980801b050079ac804605658001d6080028102ecc480d2307db00004161838000c080095501e4b080080800097231200800a02663400480a896c003208ac0090000288028c3d1880026080e8a500310480840802c09009c04825c625a040090081b49d00020481ec0d6c2c01ce256ed8005c1b889000300801f99008510804e117c2c002a0ab800008a1cb4ac003c080051103686c806603f8a8004c0806e890025b080c2080064d00632c80dc080013d103014806c2d102c00b42a1fd4006c08001cf00dd348014082ec3f000184801e08017f50042988036059a44009c08083330016f4801e,
  0x9869b001d40800c5f050a8882460801087003794806408002691b9ccc804453eebc002e01d670000c080001d080005923f3e9007234f1c400780e895c001216bba0001a080bb61000ddc801617cdc0006e01bbfc013e0805363000508802a3b3d64002868e944002a080071f010410807e18e2ec00360328c800fc085985500003081d61b30ac001c0803bc300141c80560819def001d80801608000ef04671c80f8082218f00020c808e0dbb2800200800647063608808a080160701769c801c2ae94c014409b29b700000c819a33640001186609f002069068d40130140e8c01161022a800600807a23016a6880062a895400ee571fb0000c02fbc8000e0802dc70005d4800c0800db70024a4800a0801777000c30805a5721b400540806b2300c7a4802402e284001206cd080038080f72d0008f8806c08008c3008e608006,
  0x804a450007f0810c08000c102d0788020084f2cd00006880240804159027d1080189664c0000a46c5b4001208005810071e88084080043f13f080801a0804423001424802e0813621000150805a0f1224008c08007f700770c80c4226c44006e0806a7b00064080e8312e7000381395800004080b495006a3880c6bcd66c0050080091d04200480fc08016bd001634807024cf6c03300e784c01c248a3500014863d28001c1e6750005a3cbebc006e2106e000a206b4f4005814f3dc0060080019900d56c80f6080070908f700803001dfa0001408005650395788042080099b0d63b48018080e01d000c4c803c080247f01405c804c0807d7700dd6480b01278d400b2080013708001e7019351000e080046300546480120800287089210826aaa8054002a091e4cf000028801c126810001acd29c400c43a569c00024e3190001e1bd9fc00a2,
  0x8005651fadd8807829ca48042c0800043080006d62508100f00803f650161a0800e1fc67c00340cc8c4000603e85000980800c83001520800c0822a750003b8806008065ad0004d8801202e354000c3bacf4003001fe94006a0800a99138e888026061e34002e0b1c30000e0800a7b0292548060090d52700002c814a0fe08000c408058df00f58880bc08003b9005a80807e08002ef0800425008c5d002e0476b800ce08010b1003f5c805a289fd800b2080092500621c803e042dd8009408009a90ce790803c467d180042080cabb0012b4801208121e100489080383fa240024a093972700000c8122080051b125f18802808001750195d8802c0673c000040409f8002008001a30800463013469002408011151409b08118080011502760080480805d1900a83081fa08972fd00005c8304080052903cf3c8020089e1c004603e65800060875d63000024800e0d2b80000a265e0c006e,
  0x80090700feac837402e8f400340dcf2c006208001378ba800801e080f0f700078480520825e9b00006081586ddc90004c2f8f08007408013670ee070801808d629d000040803a08001b700b85c803803772c001002301c005611689000163cc6e400080811aaf0002e48064051b1c006605d2400146080035908003ad00430d012c081e151000e6c819e082b23b0000e0806408054a901dd48801208002d72bd96482de072fc801985e7ee8000a043f2c0006086badd000138809c080002f08000471f1b510036080008902886c8048080505300be8c801441d82c001c281484002a08000592f97c0803008000e501a0a0801802b7d000080800ffb0051e080161e32f4009808167930000bc8006081403500174880d008009ad002c28801a0800eef00938c800a080157f005bb080900800167aaddb0804a08705c0118c72294021c6e72f4010418a8f40082346a880030,
  0x83d043000670808a08047510017bc8012435f0800b8954af80086080044960f494805e080281b0036c08032075c940088463464000e0804f85000770802e08115390009fc805a080eee100396080140802203092f78805408003cb03fc10802a08002c50050a4803c14c744000a080a2a90001b0802cc0963800a2080071f8e1d7c81180824d5500021c845608021af0232f880fcc465000366080742d01932c8014080016184424c801042cb040038082ba830002ec800608003df09ba5080160818707001704801e03a1e800ce1a100400240800fb522af1480360800b5d0e8628803c08c3ab5000040800408023b10c5ef880020c1b44002e3bd9180044080356f006890801026c6d0000e0800ec31fcfdc80160842a5500007880020bd61bf000004809445225c0012c30738002c0804e0500a0c0809c08007d3007888800c294410003c085b95100002880120804fdb0030ec802213a670007e,
  0x800f95001630805a08016a9004b64800a1dd288001808001a5031c988090081378d0002e8811408004630045f0800e1db5bc0004080050b022f2c800808001f3059dbc805a4ef2780126080028d0d99c4802408004ff990cdc802a0804c67007d20801208004e11179ac800c03931c00102d18b4002c08129c70014548030922534037803226400d85ffcec008208000c7080031d018bb9005408012790044408014080078d02eac88108080018504772882280803bc3010448803a081f373000114800808001bb058994807043fd9400082c68fc000a08002a114f910805c08338990000b88030081fed1000de8801e329efc00400bfa9c0006080259f0275108048054fc000428775fc0066080487900069080360554f400380959793000014801208063710002508034aca6e80048080062b01bc48802608005657f259c80400800fd3382b3c84b6074f4001f208002ef006f3c804a845a38000c,
  0x12afbc014001df1400fac0a410002a0800dbd01d13c805c0800329644b1c801c0800313022d9480020cc368004601d304003c4c66a40008a7452c001c854934001e08007eb002640805c6c7d98000c0801993000c50842c2764d80108032458023a08002230fde348162080069d005ef0800c0800c9d0e5d088016214a04002a08000ad0344e8803607b18c00720800ddb00d8a8801adb0db4004605a948000e05e5d400c608006072242008022080e6150005ac800e0383200016080016f010554807877c8ec0048221184003c08000bf20343c80660800cfb37c65080320800f2500ff94804c080a5e9000e4c8012080b6a5000150805408017f3129a68800cba6cf0003c4e85c8001265f934002a0804d29000de08042cf6b4c006c0800397080074f00582d01f808a7d8b0000248300046f1400180832a7700006c80080218ec0012,
  0x1916dc03800fd8c400f08c9cbc001e08004450800907003fa1000a08015910018b480240800fe9214b54804e080003508000656b4619003e0cbc31f00000480a84a09e400ee080001308002c549200100a808000a701ab5080140829cc3000308809c08df1000640817407000a38801e0801073008eec801808083d7004c7480020802ea30052a8802a0800577004a2c811a08001cf01cd30805404b038006a0fd9d4014a080550d02ad80846e02ef7400360d54c8000c0ab420001e0646ec0032080007f1b0980807e080c77f000154810e0433780048080078b02a3e8811808009a9001cc880480800aa901e978800808f72d1000038800689bf1c00360838e7b000710801601eabc00560825def00011880b2159ffc01742dfce4000808000f101c814801014ea0400c802875c004018914400380502c4004e080109d0013a081a20801b73000dd4802a092ea5b000018803875c658000a,
  0x800c910eb69c804c08037f70702fc800e0805a110059a8802808000ef080037702f02900668cdaec005059354c001e0800551003710801e5eecc4000608055ed001a68801e080023900fd34802a080bd4f000ab8803008025bd09ed6880d207bd0400ae08023c90040a88120080c311008128803408121f7001a70804a083d59700022c80520801c450362b880780331f800c634e564006009276c010a087c7fb0000288246080972b000784832a0806d5d0045b880340801e2b000a80801a080003508005db08410d00a812fcec001608014e7009330802a0ce2140044081645d001dec80280808af5000bf480d2080004f08000a706ea01002c01d878001c01fdd0000208b03c004c0aa334025a3310a000168ca95401800904bf3000024801e0806bbd000888801e4eb82c00020d9a08005202a09c006008028d501a10c8050080130d1fb6c480060647480072080013903cfd480640257340180,
  0x7863a0000a1d954400e636dc0000de6db3c4004e08030bf001eb8801608024a1008de4803039ddc4006c080b015005a3c802a080281f06c87080740824f7f00009880dc080026b080038f025fb105a208762c000c123b8c002a046d60003a02a4440002029a5800820802ddf0015e4807408006f7039e548022080a913000858804e2754540134051464010e01f8380028113988001e6ef424002c082bdcb0000d4801008001a51df13c8002080bc99000170802a080394d03c6148058082801f00081c8024088234f000084800e152e480046020784005c01bdac0012034600000c05204800b21257e4001e0811c9b002268809c0c25500096080ba4100048c8066080051104030881da101f4c00ba0822ce7000e108408083e465000060808408061f10067688204064230000208004c10d41f48024080020b011adc8016080032b1c36f8803e,
  0x8246430000fc80060814d31001b30803208014cb0020448076080e525002c40812e0809a9d00422c81601d816400480dd24400269b96a80124095b80009204af74000c080bc330006dc8010181e6c00321e74c0000cb0c4f8001e080563f01fc84815611aa40000a3f29ac006c080089b05aa148168092228b00003c8282751500004245963c001a080161921da4880400800139014688801808000a78c1198808c0800f59002380802a417bec0010080065b160134800218f72800a83ed4880040080038b45a5a884320c30e400b6091bd7b000028804608001cd018204802c080010108003350112e5009008086a70006d4800c0805db90006048018cacc84001201f678000c7db660004e01b304006c0896a9f000064808a032c380036087694001c08a144300003c803208021590009b08096080e717002864803c037f64001608000a308000d32923810050,
  0x80003599c528800202d86c006a046080000e09de4c00420809aff0085a0804027b6a00002082ddd50001ac8060080020b0b4b5480840c841c003c0800fb5002944803408058f100359481a0082ef8700006480340800f5b007a348012080015b050f2880a49a63a001d20800853961d4c800eda17a0002e08015490927fc804e08008693e8158800e080166f001c1c806c10e44c003c080332502176480182fa064000608003d10125c083d80800097020090828e0804c0d0018dc8034d969bc0048d3f8fc000c2a6fb4001e0804b59013f98800e080032900a73c804cae965400540836cc10000e4804222fe18006c0809c9d0001b0803062acf0014c28289800280803a4b02d6d880080f78c80016082a91f0000fc80060802a13000660802008090410037a0804e3a3ea4019e022ce8036406bd000020029bc0000a080015d0ac41c803e09b530000a,
  0x8005277fddf08056ae9e44001808025cd0b632c804208103e1000370802a2636b40010422154000c259dc400780e22fc004e08012c10136f880ba080003d0800907046bfd0026080076102fd58801c1be9a0004a0803fcd00065c80e405d184008208000df06c78081ce06188402fc0800107080061f02656d0016080000d1b3b4080080864d0000c0800c0700b6f8801608006070ca08c810401de0400161fae980030147e88001415587000c433631800380808843000dd88012a0b6a400fa083d59b0002a080960806b2d00440481380801ab9063da4800e081a30f00018880ac080010f62985080080800e1700178080e83099900032080112d031ccc801808007e1032bdc801006db3c00022a96b8000a7be40c00b0b20244062e7221a800082c47a80024894a300040190650003803b1e000040846105000108807804b1c80048,
  0x451500068080277300250080b436ced8003008164930021c8806c0352a0003c0800d3f11055880040801319000c6080a82eca1001b80821e2f000b20853208001cd06933c809c094e1bd00000c803e5e0718003403966000440802a65044098801c152fa0000208003970058ac80300802c17015844807008023a70023dc80a208035b703f558812e08004c184fe5c800a08025130006d8800e155d34000a0800a576647288006081744001a04a858004008130eb0031c88008080871f001d688058392358000c0800043080010758512100300801349093e40806e08122ad0004c4806c044c6c00c408000fb011d24816e08002e30a2dc8802009df18058e79ce7c0010083ddff00030c804808098830002c4804208017bf001308800e08ba6c004208007eb0b198882160beb79900000480160e38200036399a740032336830003c1045b80052080059908007450032dd001e04a9e80054,
  0x18922c003a0801393000e88805c01c850004c080049d030be8818c074dc00008146ff000dca62978003816709800060f278c00242d8ad400225e0cb000360802ce303846c80060410880008334978004e185d94003c089954000c0827f950004b4804c4006740050275404005208012733fba60803e0802ba300061480be0802bf3000888803808225310002688010080d06f001788802c2d98000112080061f00caec8012302898036e08553cd00011c8456a5b41000781c29400034080aee3000168802a7a47bc00300800527006fcc8002045f200010080091d002400800c123d380096080ce4d001cd4802c08053f501168c802892f1840030081095d003a2c802609791550000288028100002fb33d78801808007b51987f880060802b27024fcc8014082678300085c807c08171df0000e48042086bffb000168809808024c5109bf8801c,
  0x800ed10349c480a6097c5000260828b530002ec804608051e301d0e8803811dd5802523c4e7400520800f0b4401c0807408001bb080025101d0d9000a08bd940026080122b01d4b8803408004ff032af08012702f54001a083a0d500012880eeaa2c8c004208000c5722e0880180800e5d31a11880301062d80048080082700418881b008be04f000048814a0800137034fa4809e2c52c80076ae683400aeab9e40017c0800f430ec438834608021e500084c808a08033730194888086023c140022080166d0059b880060800b572ab0c4800e9d23100018058580001e08001a52afd34801208003ad211ba0801808005090e0690801008000f105c2b0802a08001af08002770581ad000808024f500ee34803c0801615112d6c801c0800a971ad00c80363d9ad00006080464300761480360d7328007a214a1400122e69c00238058a7000680805d31001480807e0673f400580818569001b9c84dc,
  0x5c61240002080e7f10001e880482a7298029a0858b890002bc80040c88ec00a8026f0400f0080033500b2148006080586d000900802c082f8cf0002d88034080002b09a2c080125db58c019208054110002b8803c08080e7005e8080800801b590083808058080009708003df03b97101229f275c00de39fbf0022e37eac4000406540c001a08000b508001910b1879000408047870006f0801a0800edb042c348066096530002808b1f8900006080241dae28001e34044c008c0960ad700001c8004030c24001a06f1d800be08083a7001794812c0825cc7000144810405aaf4007008024d700387c821c080022d02d12c801e080973900025880f221a34c008808b01400ae085397500004880146d0820002840c2f0010e83ff94010a089d20000c08001b7279ae8805a0809a6100d73c806c080083f00296c802e08039b300dc2080080803f910026b080840802e1900f6388216,
  0x8003b300fa78825883d35802c82d1c6800a8080d1e30025088008080a3a50006f8801e0800df30035e4803c08041e7000464806402c94c000c0818ccd0023dc8030ac5f5400f0851bd400a4454dd4022c08007790025d480024bd66000040ea348000e081e3550003f4808e08066010005a0800c08000a3040e78800208044170020cc8022abef40000e88da2c001208007515294008160a1e7400134081f43500048881ce080240b01858c810c0cde9c0018021e640018080078bc922a4803c04c10400560804285006b208186095b67100001c82ac053c44005206eb6800501000047a87708800a0804ffd0013ec80908bee7c0026083b9ad00005880a808278b30003e88058088e18f0000488036080090715d0a480500800e4b00c80c803008dcec500001480040801541000a7480120800ed11e86a0807e0803d4300ca74801e0806989002838811c0800463252a90804e0832ca500008c8064,
  0x8118a9004274814e0810e1d000228802408001afa355108018d243e0000808005c904f6f080760d04f4002a080754d004470805c080041b17d4b8802a3f698c002267c980000c083040f00025880080800f4f03b0a8802a02586400b45be104001c08003fb03dcec807a0800f29002b70800c4c16a8000a032b740080080fb93000e9c80360800337004c58806009b938001c6eb26000320f46f40070080a26b0003fc80620800655014d8882f4080358d000c50808282bb64034e08006fb00f870824c08020a105d1c8804aac310c00060cc77800ae0800185648274800a080025900fb58800c09082e3000030801a08003d7046ce4801604da90005a08016cf0028ec8002080089b00ee58804604ec6c006008029a70148d48008080152b00137c80280821227000dec802404d82c00180808acd003054805c080014b14d494805a0801357019ac8805408020ef1557408022bfb7640002,
  0x80008302ba108002082a1fd000b448018071c44006677a7900012030b0c00240b8a4150000048010025d64000208038e103190080120800d85002ecc8034098e19d0000248050083b7830002cc80121e05500082080217302eeb4804a405758002404dad00018951da0001e0801675005c5c8004080094f09a2fc8050080079f4110748064080bb430009b481da048cc001400499c0024428768800f8080038f0598a880780803a1f00e678807608000fb00f6248048081fd99000564800e08019c7015940801e08058c700b92480d0242004001e2af9a800300e6f2800bc080477100289080cc082fdd30009e8803c08009250a214080660508240042a4c6300054080e5570012b8804008018d7057c188006080161901d2d4803c100004f4bbfc4800e08024d7042cb8807006b7d8006e080404300f2bc800c08023a700077c801204fab0007c0800ef9003f1881c8080008b0aa118867a,
  0x800ffd0b926880321934a40024048d1c00160804faf012fc080623fd5c4004c080032900f1ec8092083ee87000140800a2d1eb4004a0a04c8003008022e1003ba881e60804339033b3c82e809179c001c301f74001808168bb002c7c8006080015108002d7040039001e423ccc003608043af005880801805eb30009808607a50000a082341b4a38002808001d30556c8803c01f2f000240804fcf000438800896515800400803437005778806602c0dc016e080003b124ad0801e08017d50123548012080010fccfbd0802a0800fd3002f1c80082318e400060a0160004e080dfc7003d9c8048080badd0005d4800a0801039008fa0802c080328d000fb880167691ac001e080002b08001330bd7e100120804bf103b244800c0800d8d00873c804a0803491001a508004080035b4d02c883180cc2b805400805281023838816e08526af00021c80e4080744100162c802003c1f4003406ee14001e,
  0x8024dd02cf54807e486cb8016e08035dd011084804e0803cf1009df0804c080093502266880420a66a4004e0843763000048803008009ef0018d8804804165800240275a0003c2415180024080669701fda08068b4643002f20838f8d00063c81101d233c003c08074e7009bd4801c0802bcd009324807e2adda0003e080019902bc6480780811f33001144801c0802ba30115a4800608004c722a6d080240800a937e33a880a40800a2100ce608024086309b000118808a08001eb024574804808000ef48cac4802208f67f3000030801202a80400300800071080022d03ff0d001203d7880192955bb400de08008add4fb3883e447dae000560803afd0003ec80229a6fb0007a08036af001a548012cf79b80022081257d00051c8008080007f08000830c0c4d010e22a99800900800d7900a748820e2f2efc00ae08015c50753308026080025702ffec802a08005dbcb7d90807e080538f01db3c80842d854c000a,
  0x39c1300136095047f00000c802c082fa410009f480d02a8064000808007370649b4802202743800300801bd7019758802a031cd400140953d4000a080a3e7001668800c0800107014fd080d262ac24000601b6c0003e080173301daac803a0771f0000e0211040088080025113700480180805671002acc806807b9a400040b4d74004e072d80002008005adbc8240813e02ae54000a08023450b4690807a71972c00d20a4f137000008832a,
]

theorem S0 : RSFrame.seg 52065496000000 52065496998236 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510451410454014554404501055554451550514410510504544114055155410105555554554515555555405155551451551555555555555555415555555554555455555555555555555555451555455555555455551551555555555455555555555555555555555555555555555555455555555555555551555555555455555555455555555555554555555455555555555555555555555555555555555455555551555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065495991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52065496000000 52065497000000 52065496998236 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510451410454014554404501055554451550514410510504544114055155410105555554554515555555405155551451551555555555555555415555555554555455555555555555555555451555455555555455551551555555555455555555555555555555555555555555555555455555555555555551555555555455555555455555555555554555555455555555555555555555555555555555555455555551555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065496 * 1000000 ≤ n → n < 52065497 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065496000000 52065495991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065496 <= b) (hhi : b < 52065497) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065496 52065497 RSData.cov b hb hlo hhi
