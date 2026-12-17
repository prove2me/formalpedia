-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065438
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:52.909557+00:00
-- url     : https://prove2.me/submissions/9763aaab-2dfc-4127-8895-fc6248a35155

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065438. Every even n in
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
  0x2b031000880804c3301f92080c2080c49d00028481ec080283f0be0e4804608000b308001b70176e9001e0e610c004208049e7038658802a080011b1067048030071fac00085ebee400340858a3300012c8014056234001e080031d700eb880b409e5c0004e0803d1900e5f4804611a3d8002a08003b3080050900567d0018c271ec004208045ef015450805008813001fc0800acf1febe8837a08401f300022480180800f1705dc5c80120897523000050809408002810bf1d8809c080024b0068d08168086f869000180803c02a79800449e9780009407e2e8001e0801c2b00396c80bc08016692f1c1c80160802d4900a758801e080125f024b94803208001330186c8804e26969c007808189cb000704807c081bae7000084800209c737700001080542081a80016678c0c005a08049ab00052880860802c6900253c801808002a127290c801001f4c40008415e1c002809b64c00321562781558,
  0x85d84b00006083da0803703007624816c0800209007614804a033d0000120800bdd1a6ecc8022080d6d90001988030056ad800560802cb3002534800a0801c55057ac8801e083853f00033c801e08010250231008018112410002a4fa45400620444980012097753900001480180882040018800ca401000827d7f00009c82c61eeea8007817f078002e08006f7a3c884801e1a6ee00080080b32700586080180803b2d000f10801c01b558001e091771b00003c803e080009d035000808e08000a3c3767480ce0804e170024b88234080052700aa608022080394d028a4c803209cc4b300000880820829ad300048c8128080974300d7ec80460803001009af8800608000bf01f20c80085b29140004080116f02a1bc80aa0594a0001c080006105a4388078080425b018fd88020344b1800103ba9180078643488006608000c76ab33c8044351a5400ca0800e3557eb8080da0ba49400ae,
  0x69cb4001208010b1007470806c1138980032423a4c02800800edb001eb4802a080006708000a704bea100080800107022510803408000a308000b513cea9003e74159c003613ae400088080035508008410054f100900db450046264c74c008c08005277b15c480660d2bd8001c08005e70717f0800808440510000e0800c068a38001c08065fb002c708054082e151000378804e08000c147f3c4800ebf24b0004e03227c008a080c55f001cc0804002d84001ee080076100333481ea08019c704e150802c09d1007000008804808073f30003b8806c03f410001c1740a8001401da10000a0795cc000808405c500020c802a0a09880030057f68000c01f90000340fcc4800a808047fb0028c88066080026b164664803e10640000c60808c9f000cdc803a08002dd1b8a00801802739000360801a230422dc80740801d710054d481da08007f7003aa880900853c990000f880c4,
  0x8018eb064df4821608000df7fb180801a028bac001803cde400400801d230012b4802008026d5001fdc813008050fb005c34823008307670000c48010ccb54400081b496c003004117c00642fced4001403b2cc021c180002b0cde4c808a0803a15024410802a08009d976da04804608009715e38f0800e03ba8c003a0449a00096081b49700174c80d80adf94026411d1a40020080b16500247480280c531c0002034f48001201f654004c080092500840c80361000007732c0080a8080490300069080303071700140080006d331130807808004cf5027e080480802065001c708064080052989c35880ea08049e5001bb4819a080521f00128082c4080366105a44880c60f7c9c00de08031ff0008f080104fcbf000240813265000fd8807e20000130d4454803208003c7008ae8806c080025704889080160802bf3002ea48050083c49d0003d4802808000a703c834804808219e3000ad48048,
  0x80015b029fac83860800be90437308234274df8002208064c9000f9c80120800065050dc0801294941c004208000590458b8801a080f19300134c800a080061701419080020888b9d0000ac803a0803b2103559880020800d2b18529480300800a1301ad74812608027a70014f880040809f91000720803208110830015bc8004086784001208019a302661080365a1ee400901df3340032033ca00046083f1850000fc803618f7f80078270288004e1052ac005008007c90051a4826a84e9d80496080015108002bd01358500060463b00018080032b17964080320be31c001c0803ae5014dfc804e080035b42ac6880ae08058b500f054802a08003c7003f18801aa3c2940018bef42c009a080088343e6c08050170aa00034080006708001330b4ca900a4d2c290004e080014b8a9d24803a04d3a000a8438510002c08008414b9518800c0342e00090080187d0086808028080028700e3108042,
  0x34364002a1063e800d002ce98005008000ef0328e8801e08b754001208005b34e29a8800402db7000240800abd046188805a080eaad001f4480386399a4004c081fff300074480440822219000f94800a0800e9b039e708024080353b0015a880c60800125060f8480da08001390320c8809a8a0ef4002c0809ded00019c80100800b47001e84800e085d2000840f3e08003602d40c00760ed9c0003c04b6d80056083563500013c802e05c040006c0801da504c90882f00800c5f029cd88094080094f00cd20815008000f1032c40807a02731c018608025f90008c081cc194628000e0213bc00640802419002d9c80141ad0f4001808006a100ad9c801608000c101b6c080500267a000222f3cdc0062080a81d0063e8801608008db02105480060805e490088e080120800c734337f480aa0801d1b001ef8804009c9a47000018806e07066c00060813fed00110082f2,
  0x8022390a7564800a27a3200062080017b0189bc81c80802aeb00a21482820801bc500e678800a17a8f400360f148800b02bf68800160806191006a14800c083e40b00026480240816af900021c80180b790c00389e0084000c0363340006458408001601caac001e080059f0c05d08012080236302567480cc6a461c00140c00b29000004800608039af000ec08192098b11f00001480a2080607900026881927e84f40042080050300b1d0800401ac280030092948d00001880480804369004bd880388f2e8800340a1460003008008bf07bc0080500844a670003208034080018d0117788030080052f0112388036080015b96e34c80b00801855004984807208035e7001bb880f401aa0000540802d4d0470e880420804a570012b4802a62a480000c0802da90006788056142b44009aa010e8014c27e990046639f7ec003204d440003c080022d0546c8801e,
  0x8097cd00ab008200062500056e75351c009619f2480018068d48001e080364f000bac807a304418001806431800060968a27000014801c08026ef000d1480365fc4d800140af450003008013eb002170801c0813e7d00013880146dacf0008e0800b03025b84803e08004b100d5288028080428902590880062287bc00ce080059911bb40800404e46800c27e835c00067fb21801cc0229b000c2094fc401ce08008ef0494b08210332a1000ac0804b0d000af880084ad098004208219790000bc8004080027700a044801e08045f70298e080560ebb94002a080078d005320801c0899fa10000a88038080177b000ff8804c080008324efa081080412b000142548780090057de8002e08031ff000c0c80060800d85023fa080480800443023b50805a34e54c009808005570c2774800416692c0074526d84033408022bd0807fc8050,
  0x64ce00014524a380028596bf800202276a8005208001e701932c8042080235910b3c0801408012b5001b98800c12188000400802d89053d00803054dc20000c082beef000738803c1782f00036163a7c001a0290b0008208003ad0a2a74802401980c002a055b3000a2080003d0c7884805a080151100dcf8803008038650014e8804208005cf029c6480540801867015ccc800226f78800be09d2b4001e080790100171080603fe670058a45a864027a0800c89005598806201bddc0040b1504c00080845c3d0000ec80300857d9d0002448030aae5340022080215911d6f0801208003fb01c9bc8026161300004608010c104989c802a080015d02a4e080d4080909d01172880100800b8d33499880ea0801529015d2c8002019d8000220803761001224801808002ab573b34803008008ef050fdc800c080017b0800223012235004230f7b0000e08083a7001cc480fa,
  0x80030101cda480180e23fc004c0800f3100f5dc8014080d8f50002e4803a080215b001260803c08e5165000048804208002934c4c4c8054055c8c00020840def0001b8803408003c7139830801e30b124008c08032a700851c800608001eb01a1b080a0084b1570000908068396760011e081444f001c1480fe08022e10013188354025c000006080022309dfe4803c34504402a61f6c30006a9b84040078080044509fe648038089f23f00008c80181f9bbc0006033040003408020ef01c2a8803c379860002a08011a100777c807e08003550059108050679f30001605d1a4001a01d410004616c29c0006068208001808000ef08001d304dd1900182e0728001e08006b906816c805608023530a4f908052476a6c00b60801acf0063e08186023a7c05fa4677a000123dfb1c00160801afb011f108024089e72900001880920826d2900050c800a080041922ce908018,
  0x61068c001a08006650755f8805e376aac006208e778023279704c004a024be0002a18b1f400040801741003b94803808e404f0000648030080629f000b9c8082040d70001e080b50d000a448056493f88000a023db4003601cd58005007f3a8005a44a58c03580800a49043be48008080e7050016fc8006080a39700b45880106d59180054080010708002c503fae100e0080037300ce2080520802cff051a5c800834df8400524304e8000e08161fb0004dc80880800d850413dc804e0621c0010a117fac0034080083305616c80c802de7400b20800cb300129080ce081ba15000274803cbe556c005820058c0030030714020610a5a004e40890c6b00007880aa0fd82c0064080030503a2b4802a080017b038cb8801a08009e305615c8022236d90002653ad7c002808018b905607c802a0802195003f00809c08f7180002,
  0x10775800404202b8000e7b5dc400b20503e8004816f03800500807f61015ea880b208000c108002cf048abd006808013d5000b7481660801bef1431a880b6082445d000e14805a0a1cf8000a140724000e18ca480048080061f04f808805e04407c001847af24006e08001f304072080641d9d48009008410d10001c88026690f6400221e460800141000029299f80804c080229f037758800e081921300043c80900807aa50178948276080050309824081720807e4100267c800e080074b005440802a14ab84007607e4800084080044900a9688018ad2518006001a5080008068db8003c679000001ea89214047a080cc1d0007f0809a9bf43c000808054130014b48022063dc800d8039918001e08013ed002724806c080582b003abc8042158a00000608008a5131b2c803608011f543c938801408001cf00ede0800408058a90172688006,
  0x4843400e20800cfb0023b8801208000c702082c807a0804c6102090080a60284c4016a0805e2b0005e081ec08107e7000268804608045bb046c5c8074080045525a83c847e1f6008003601a28c003607e9c000ec04df18001e227834001e0801b310055908010cfc8d000188585a000120c04ec000804fbdc001c46307400180809b59000234801e10000175b34288008a9d288005408000c1b136108058080107b24f2a0808c080b28b0018588082080044300525c807a235bd0003001b8b0024c0841ddf0002a886b8080a76b0009d8801408101590006408004030ca8006208008e100ebe4801e2d9518004c0850bc1000060801a081831f0000948036247300000a067ecc000e081b217002050801c6927d800181b6648000e080871d0096bc8052080189b00142880720805ffb01a76c8012082b0af00012080b00800b1b0025c0800a0ad1b4001a,
  0x3bf94c006e0d09a000940eaa08003014db88000808003b307a9c8807c3d27b0003e6ecf14003c0bb534002e08003fd0cfe40800e080ad65002dac801808000a301f0e48036d830980046231654004e083f2350005a080e608020e300b89c819003f3cc00960806bff001428800e38ce54001807a4ec0016080031d3bc8b080a808005a705fe80800e080100301664c800608026d500a148803c0603e000362c5fcc00100818b1d00009c8038081d9b30000ec804002136c00141a724400b408004270cab1481a4028dbc025016e234015208004452215e880f6080d96f0052cc801c08000478bd37c805a159390006008002a50b18d080d4080085900bf188112249aec00360863233000228801a08005771ab00c80940ac254001a08035410018e8809aa3ea740008082ef5b000064805414d97c005e081d7850000c0801808005cf004890801a,
  0x328980152080a8550005fc8016080448300df98800e080019104516c80460804e35003510805a08135530015b4800e0805e0d001820802a0800f2500a58c801208052a5000e68800408001bb0598208024bfde58000208000e508002bd0d134500820d7190005a067494025a35dbc8003a08001cd068e5c80a408004c10118348010080051708fd54803208004276371a880220802b69000bdc8012279240000c0800dbd1d80c8805428ba80002c98b898023810000470d3ba881a4080082900d6b080320807ded0001cc800c18a1fc00d24b8a10002808000250800133339901004408034bb002288801e08439b70002bc807008017cb02822481b02d081c0036080ea7d0005d0803c080025f008538801a7edec4001e0801d87041e28805472e60000481b2830003a080043f011514801e08000ad0252c0802408020b1001c3880180807ced0165d880b61115d400120806493005828807e080314500d72480b808002c5007e6c83a8,
  0x802a130097cc8034080bdcd000d8c8006080058174b9c8805608017771ad44c8042341458003a080007f14412c8050080279500e1348064080019105460c81be0804b4900062080a6080e40100047481ce0814a1700067880120801afb15fc848008081adc10014fc801e1300b8009aa95bc40012136050002002d7f0002a08017e1001b2c805408007e105f684800a15462000480e01f000cc0800089105ac880cc080648d0151e0801a0f1064006008051c100b554803c5248c4003608564a3000068801c1e495000aa0801f39000c7481e60802fdd02ce908246080010f0351c4805e1140d8001a0335cc00b2080028300c39080ae06ebd400b002f41c004865629c00720a2fe00010080016f214800801801a3d0004e0805a77009924804801e984000e0800fb3003c58800438d48000323028b4008208031210005e880bc02c1a0015c0848e5d0000988340,
  0x4d736000240800883032ce8802482ccb0000e08022e5025acc80121c5230001c656e68001e0800e950e6154818602b4d00054088051900004882ae08d21f7000014832e385e900008080c1970005e08042c1859c000a0801567008748804a0800209b5117c80b208000c10800161169ef10012b6703c002008083210004c4803c7a6c3c004e070bf80024083f6bb00049080107ceb1000200915271000010803a0813153000b0480840801b3718b784806e026f08002e0804b430064bc80660811a790002d0801808000a3080015d0ec941002c08008f9623738814e08048b9041afc80f0180000b4d61cc80507da7fc005a1981480030080187d001568804603e4cc00d408008f50c4934801c08001f7848ab482660804325000d0083281230f000c0080199701f29080240806f170038b88026d77a64000c0800c9d159c94801e01b14800180214e8006414e4d0000e0313f4000c,
  0x236ac00665260c80026d6a5e402b08c2fbc0032080060702181880340800449075600803e062c9c002866915c00320809de7003a90806a080022d0170ac80364f46d001ca04ac24012a0ee548001204dfdc010a09e9f000d06388b000480816c4f000fc0800e03989c0006cae4e8001c628f20007808232a50001508050042a1000240823c950001588006080a42700098c80046492fc009c495e4c00e028762c032a0894d39000038802ebcd56400b408c155b0000248062dbe5600042085f5570001ac801e08264f10009a080700ceb80000c3b4a08005a119c64007e08037a30005b88084080102b00bc70804e08002690167648002a2215002260392c4008c9e6e0c001605ad80006e082a8fb00011c801e144f28008808001e700dfc880141a9cf000060801a69005e6c8022,
  0x80992900022c8034080e01d0034bc80a20c498003680808aa30001d080c40800ed10362b880da080044500dbac800a10000613e1ba0800e080003b080018d0dd5e5007e2ae818001e080123100a864803c0801517019f54802a08a3400016080089f003f54815261af3000a2082b8dd0005e481360800059080008303f3c100380c1e70007e0803fad00416c805a1f2220007c138a380002080127d064d0c801c08238fd0009fc80420800409019638804a0215b40034100001d08000b32405f500620915f8000a059ab4003c048894004a4fb8c80016080159b02e0d480360800fef02bef080060800e5700188480a882f524005613eab801440800e6b001a208058027510006c08ccb800ec0801ecb00bc8083f60807f13000374801e045458006a0800a3dc4409480320627e00006080454100bcfc80340801ead0020dc80665b6560002408db58000c080446501ea80801a39e8fc0004,
  0x81916b0000dc8018081e0d3001a44806008035e70155cc80304aff8c00060523d000a6092539900003c802a0800757002d908020757a3000040800599063f78805609f194006c43e31c028c080b82d00069c804e0811645002730806c080011508001df012a9901f45d89f003ae17164c010c080074b0178a4800e04c5a0003608c054000a08002b302f5e08042086a72d0001ec8014080f9410028fc8010080049303258c8002080305b0063d0800a04041c001e744cc0000261f57c005e080c307003a80805608077f9000d3c80ae0800527007f2880040802e9d001c50800867d720003a4c9044006036d05c007e081306d0000f0803253050c00d230ab380166080009713218c805a3ef3e8003c2a7590004a0870ec10000ac8046084ed55000030804e2fb67400120db870008c047de80040120168000c0241e0002408004c10d7d488116,
  0x8013c3027bf080360805a290005d4806c08077b9003694800a048f48005c18acc0001803337000840803eb9000fc880044564800050042820009410001390a0158803c23dcc0005008004270741a080ba10d6a4009a074fe802be080dbf7006ce4811c080049d014c5c80160803925000618815609a2c0d00000c805a08006f705c4a880c00800f29046c38804a03bcd4007008002e308003b90071ad0002080dbaf005a408102084a6d100042480d608000970800125070f5100e008000c7026bf08034080018d04675880140800c0b09fec080540802285001178807ecc15dc00180800dbd00298c804640d46000300801253125a0081042ada98019c11304000f8080315d003cd081de0956dc001e08005c908f688802c08002d70de68080d0380a6001c80251d000d801d22000a40e2aa800280800fb500be688036019be400140ae7e400280811435000444808c0848eb900040c8030,
  0x8002951328808010080eb3f0023a0801e0800dd303ac14800c0ae5f4004e080b387008f708008c77f20002e080055100315c8036080268f06b358800e023d4c009401efb4000801db5400340800cb510386c80120807bfd003c488024093d60b000030800e0604ac002e0a5108001e081c5c700129c802c0800f6b0018bc802e080156b03a0088026080016108001af084b8d0006098e6e1000010801e035114002811241c000204f06000647078080018080027712115880e40803be3000ae0804448636800580802e03006cd8805408034f1002e80869808611b900005080820d61dc00f093db540018032cc400141a61640018080a6c1000394804275e6e0001007e54000181a2dd0001e9d7b440062080094f00af90800601fb14002a08008bf0853908018a58d80001c13ced800200800b89051c68802801daa8002c0438200048,
  0x2f92c00540852e0b00023c80240ac4cc003603ad200022080d17700489c8018094404013e08011a1012390801874370000140824b9f000a88802808004072119c8811c07abf000b8024a2001a60aef8c05080800517ca428c805a080597b00639080123301bc00203014ec0016c3bdc0000e087f69900002c805a22af30001608020ed000924802a08057af01755080027fb59c006c08000df7b35fc802e0801163052128800c0800dfd015ae0800220b72c005a08003370058788084080121d00a3608036080433901d41480540df0b4003a191ec8001e08007090029048002676fb8003c0f32600030021d400172080014b00bb448026561c50001e0cbfbc001e2b1078000a08006fd019dc480068652a8004208065570008ac800c08001fd01694480500801ddb03be1c80fc088652d00003481e608009050097188570080944f000e08800c,
  0x80fc61000330800e08787ff00002c816e0800377080089f005ba9004608bc67100005480620dd0f806840802e5b000820803c02bb38001623f6340062080e4d3000118800c4262e00012c4d3e4001608000f117e4d080021af254004608037f1012cc0801a0801b830053d48034097ac400421b52e00060081ee1b0007e0801808049550325b08006ad31fc0072048240000c059f880012030c84000c11bfd40054080037110866c80380672140028080008908000e901b9cd0096080f667000bb8802c08000ef01768080100801a8900b9a080200804dcf0155208046080138700204c800c0801b5915c30c8044080b46b005bdc88587b26e4000a0802fed0009f0800c01f33800320800ae540400c8046166908001e08000fb034cec80305d8f1c00180800a31442cec804e08018f51287c0803e08319090002a480340800a8104178480140811317004afc803a2c9940002011e6000042,
  0x82f55b000844809a08016cf0048f08038085dbb3000080805e08020e300246c831ab8487002883afe800022080011b00e5148050671ec4005e08012b5006960800e0cd7a4005a06f650001c1b94c8002c080115f0014808024021278000a132dec007837f26c006855e3f4005e0c187800b4080015b01a340807e0801a93072774802686cdc800840210d0001c08083cb0063a8805a044814000604000800021fb6ac002a080d83700016080760643d401c40800cb31f8bd480a6089fa001fe080083f0026c4836808000e358bac4800a080001d639c0080184241100038084760000c9a145800340238e0008c05add8005a030cac001c08011ab000dec80567e0f70001808004d510d8008030080293f0037a0801c08012410fc2288038080032b0800665005a6900766c651c001e298890013808006fd010aa08078,
  0x8006830025bc8002651838004e0864f5d00006484e6029de000b204de8c0048080d71100168c80a80804a7d00498c803808748ff000044801e080beb7007e10800c0ae80800048badf00042129c24004e22b330003e473bb40046180000bc798188008a136a8002e080275300a4648042ade96800080821cc1000b4880de0801b7300125c80280800c0b0015548062081244f0016888022080092b003aa480308b5e3400ae3ca87800f806ae68000608028ed000ebc800a080155f05bb4880240c888000300800b290146a08096080587b007eb48666081fbfb0001688044080a7ed0001608040021ea0004208043330010bc807a087cdff0000c8803003b668001e4a077400ae100001150ad9080064d7544008e080183b00151880540886be7000060809247ad24003408128a10004bc801408031030081dc804c08007db01c734801a08000b50153a0801c080263b0067c88002,
  0x31014003e537fa000be08001df36aac480b6080e14f0010e880060500440004080f76900114c803208325a90001c0804c0800623006fa88036081c9af00084c80384e7d74000c08010b10012d480400801d87002c648026097d48002a080147100160c80ae021148015033fc5802860801c81097a7c8050a411cc013608000b3080038b0a668100302c30a0000e56b264006a14adb0002c0800509017a3880460841c4100039c80440803cf7030cdc82320629a00002434114003a5412d800061a3bd4010e0800517002f408018317df0007e1be49c000e0c2de800160571a40006080035508fac0805a08015bb028f8c80fc3715ec001a2514e000360800ef9007cdc803abe8480008a3d8c9c006808003b300f184813e992d2000fc0801915003838801e080152900227c802a42abb8001e04ae7c005e11c520002a,
  0x8000fb024c0081b20801cb700a234817808079cf000d8c81d40c6fb4001408461510001b480308628c400180805a010178fc802e02c7900002081e6710002a4800c8697c40004bbc4dc005a082090f0004c8800208000890585ac80b238a4b000a201ded4002c1745cc0102080675100067080b40800a75068168806c1b319000dc080c2d500151882a00806f61003e8880da0809a75000adc80b8083d6190005f4813210000a301a6d0806608001cd1543ec807a080510b002f90804204a20400d05f44a400b605ff00001c51a36800720806fcd00348c803eb184280150246f58000c082fdd30000b080581000005922e00806861d6b0000408003cb01b948801408013df074f00800408006d9004b48804408006652fd230806cb087c8007c0800071080011b129a2102046a0a28009208048470060ec842a02d5a0005007b980001c0800065080017f083c89002a3e1b4c006c,
  0xb96b5c00cc8f09c404fa08003d70c4a48809c0803d850214f08004372a38001a0801ba7000824800c080dab300100480160800a9911a690802610b13400520804db3016aa080480800edb00ad10801201ce24001e77fc10002a0809ba100216c806e081afcf000bc0800a0802bbd004a348032080817f0013e8800408151970000c080027a7cf4001607a79000061ca1cc005c08001391c357c80361ea420024a080016701c76481c40801ec1000e5481321040e0014a08e90ff00005c83a205f9f80004283380004808038d5000750803608069710058bc80180800f4d009684802a08005512697008006c25e0c000c22dc9400323377d8004e080103900490c800a1d84b8008a0806a3d000894800e08001d3027fc8802a0801feb00c44c8058be9d040044087c60900008c80d608046a90011a080c6082262500015c804e080001110579880260801bef03601c80820cd09802f4,
  0x3a49f4000e08000ef01a5a880580820d6b0008b8828808000e5080022303d429019a08010f11f9e4c80ae9cd9a80090be2d88005a464e24000c3c9a4c00580805f63025cd4806e080051102045080fc743c68004e0800a1f00787c80100fcedc0008080e7f10001b480820801511003ac8803e5ff0e40028080a8c700174c8036084f87300003080140830d61000058803608019db002d94803a0804ac3000438804808018d1001638834e080281b04f64482a8080917b000fec80520a8b88001e04ba14001808113330003e4806e5232e0004c0801253029ce8804e080033d069c248228cc01140008080878f00778c80540800e2100816480463cdff8004408092bf00479080280800185a170c080262595bc002409092d100001c80120453680006029ec400be0ded8000b60449440072223bb000d86f8d8000fa4565dc015e087a3bf0000508034080028305da08802a,
  0x80222500087080bc823ac80100080051553b3c881be080032bc84e8480229392b8002c036580000622cc4c00223fa050002c081fe8b000148802e0800c2500a9bc80200945b71000014802a0c77d80154080047f0315c0811a042b4c0006080d951005a00800808000e3080033b0a35b1003c347fa8000a0834bfd0005f4800ea436c8001e08000f11777dc800c01a1740082158af000380809ce90002808034023688066666af44003e0807dd5002e70805a080630d00908c8048ab23d400400800eb1005b5c8018080d081000e7c8062b31f28000c0804eaf000700803010946000be453864016208000890d2720800e025a2c004227d540004602a2f40014080771d00031c801208007c300a568803a019d3400540800bfb0038dc8036080247900e0a0801e08000addb3714800208015c501f72080340fa548009e080564d004114805408008e90070fc8010,
  0x21369c007e856d40005c079d3801e407a7c0006003a200005008008e102a3a0819e0801e250523ac80d808e1fc0070080051b0117fc8030080563f00765c824e08001c90114b8800a0809e81003bc4806845f3ec0028080431f00207c8030080048b88fddc800c21ad64000678c4e000260805d19005bb4800402b95c0020090405700001c80c608884290000408150080120d11a4a0828c8d31c8003c180000708000954c03b140ae0806c8f007974801a080050301270080220538ec00800fb9bc002434b7fc0022299f70008c42144800160a095c00540ad964004219a0400044080050b00b2b8807008035d501e3a880423849240062054cd00006080087102587480467e046800b00ccf38011a09271c000601d698000a080733d0008dc80d208003370802208092080395b00056c8268cdb054003007f28400de,
  0x80092501a83880cc9a25a0002608018eb03b6448030080356500229c80b8046494002608828800c40845a850003f0814c02b2c8003a080be8b000abc804a10bc50001608000c102163c80e404a96400a80800a9705d354809e6da1100124088097d00016880c258330c00b48094640010080955d000b7c8002080ca390096e8801e1d3854004e08001cf35e8a0802a0df0f4006a080085958a6e8807808001df080037100b869003c08016a9006ed080fc0800d3d16276883b01aad18001201e9ac02fa028760001c080e73d00265880080418e80030123db80024080047f114bf0800443ee580036329eec00084de0cc005e080069d013f508012a707540012bb18680048467bf8000204660c00420801e1704a830803c080191b0a485880b4a2d55000a80800cf1003620806004bda0008808016af01eff0801202d81c0018,
  0xd43c30001e08050a1005c6c800a0a42e0001404580800520a8d74003001d574004e158928006008009490a7ec880724c9284001467c2dc002e08025f70006308018264540001808025070a8ab0808a080159100819c80660249900032033d1c01d408021130076fc815c02a2a400640800e5d1afeec80060800463007f68801408028f70470b0801c08002f9005cb880320812365000bfc80a201e830009408000ef73f60880240e69a0000c081c39d000528803098c89800061acf1c0024080032b0db09c8026124888013003e02800023b1e140010589d64002a04953000a8080006b16f620811c08050d500ff988030045598023808017c91905788080080649f014648804c0c204000cc091ecb5000018801409c70000f42d0e280122080037700897480306193c40076080081500ad58802a080800b00021c801e,
  0x805a95003e70808408000c78176f880860327c400c60800ab500b350802807b1e000d820f19000022905cc002a08062dd001b28803409c6f00042080016f0b384480180800955003fcc802694f73000b40504b80042080033b0145548118028c8c01c808018b9004f2c810408001678408e4800608010853e2c90800a08000bf080019101d6dd0050b82d9c001e0813dcf00050080be080004f3921b4800e08021fb03b0a8806a9450fc000c08037d5000ef4801208111b30026e8802c08007d30f5c008240224480030608006d3002d4c802408000890ce5f4805e080001f080013d2c307100b40d654800800801b2f00a448802e088e95b0000e480020a41c800340800fef00d8c0803c0800053cab528800c01f8f0001808000a3015a80808408015cd095358800830d718005201c8cc005a080006103ac5080180800aed01db2080500809469000ac081fc0b068800660802803078e0481340805d0500ee9481f2,
  0x801021022e8080a8088c2d900005081263363c400a60788e800fc67086000aa96ac24011eae8370008c466988002a0804de10045c4804e058ad80010808e48001206e6c40030080234501f6bc8012080000739aa40800c081d3db0008e8803c0800241006810802c080ae8b00303880301d46e80058080015b080018d13a629024e0829cf500024480900801f8500340c80a6080247d0adac0837402dba800b2223d4c01a00803fe9002d94802a08027af000be080300d4600002408000df04b808802408002dd00587080040dc3f8001403cbc0005e2310e400061460e800240801c2b001ef080200a35c4b000010808860132000360807ded0001ec801e0802197046788808016b548005a080091d013574816c070a7c00d2080078b24ae188006026214026644a71000241adf3800a208004fd00eb1c822e0805d6d00eb78800a0801607113c1c8012,
  0x9c5b0000c0800b57051e48800a080051b084c0c8030028dc400240803c1f0004a480060813b61000330801a04c57c0016806d9000061be85c001801e264004802d624001808011810055ec80ea08026ef01f140803003c9600002080335b0269a4800607039000a23634f4001c36bf34031a06062000580800dff0496b080140800745002788800404aac0003209773c0208081f36900081c814a307128016408030590022108028ab73e0006e0935bc005408006c503dc548036080094d015cb0800c083e1e50005c880361171fc002e08004a900fff0801e0800cb90023648050080033d0045ec801c078054009220f218001c082e1ab0004e0806e08009fd0560bc8060080152900254c8004080197923b0d4804e08064c100366080ae080d2b30024b4817608005ad316858800c3037c0008ea71d44015614875800b008001b70c0d78800c,
  0x4ee62800021a49ec001c08369290005ac807408002cf080059f0084f5003c080002508000c7082035001e083616d00029080120939d400520800af30a81c8802608012970029e4802808012cd02b614800801d11400ac08048ef0057fc801208000a70800751020d010026026c5400240800eb70019c480187abe7400b40800dc905944480484fabb4011a0359b000280e3640023613e2fc04500c4a6c000608006dfd2e7888024080a1290026e0808a08033c1026aa48058042144006808eb751000034801c0800551005afc80062a88c800920802593044b7c801c03819c0008080111509bf8c800a0818f6b001d8880a8080671300b9b88048080094303d8d8800202e9ac0016080023308005d500be99005a08024b5005bec802420f72400140885a290000648022070110004221a6740066085a4f9000240813408c3aed00002880d602b01400804b8f2c059408044290009ec803608001fd06f54880e4,
  0x81f1ab000124807009e6dc001e0610c8001e019dc400d2080026508005f3007579010a04d7c4008e080008909c1c8809e08008cb00ae4c805e08000d3011dc0813e0aee64004e08002590a2dc880a20800b5100cdbc806eb78d98004808bd29300003880720b786c00160806317002d7880d2083ed290002948002080394101eec0802a14ca740450085fd53000184814424f614003c49f66c002e13ec3000240724f8004a2589dc002208013ff005df0802004ef100010083856f0000f08080080e83d0008b080160800f47004e0c80d20803605002ee0811c080122914a328801008002e3044688805004afd8003a8aac5c002a0800c41007260802c08189290000f8801c080ebed002a90800605e83c002c08003b900847c809408004fd050eec86fc618e1c0024080044916052480081ab294009619d1f800120800049070ea48046375e8800780804dc9006f188030,
  0x800449003c3c804e08021fb06fe40803e0527ec0036080dded005cc8804e08003d100649c806008018850022548070021f8402e208474ef000048803601e6fc0080070ae400b40350fc003408003d731d28c8336179910005410001bb4a476880201fd7b8005a080468b00ace48028572934002608005fb01fd78800401b150001a221e0c0034080634300065480624d1850009c0800481003c98805e2fac0c00aa80cb5800aec9f2e4001e080319f00dab0803c1250a8001c080036d071e80812e90bc54011a0897c990000b0801c01fc38007e080f40d002cdc802a019cf80078080266904585880800800a93381958805e0a8e44500000c80da74a56801800807295007df8810e0808fe1002674817a1a94c8003a08015c50012fc802c0801ac90a6904804002f6f40036080001708000c71c8e41000c080754d001a58800608004e1003bc4805408c6dc0008,
  0x8002870468848012080085137f33882a8080024b79fd68824a080833f000504800e07496800600808687003b98811208013f90081b480140f3bbc002a080b65700b108801e08125cb00035c801c08002810141248128022e94000608016e102a9b8800c3600a00034082943b0000a880120818d45000b4c80420804723005d30801e01e594002087fdac009a17b4a00014080065b00d65880360805eb700682c801e08008e10f78d0800408017230071b8800c080080517bb9080a80800b5d52002080622bec4c007273685803d008001612f983883380a280800220800f9500aecc806616a7d80008d39718002e06f45c0006080001f0956a0802a0802e7f019cec8062080020901d12880d648b04c0030080283d016b24800601e150003c0816d80090080fbf3000e5880200803cb5000418807e08c0ddb000014801601b6300032142c0c00a80802c770101bc80ee0801ba70dffe080a2,
  0x8b95df00009481da080467b00d9a0812a05c2ec001408051a100049c804608631cf000078800e066fd40022463e180086036b9c00762abac0000203cff4002e080105100f8a0807e08004bd28587c80360800d8b0079c880ea08005ab02778c8012080008b0a3200808a0813d83000f6c80c2d773b80228022dd8001e0ff2d4004608033c100cab080b00802a97013d30800408008530030d8806008005fb0c00a88054080363103ee808060080002b23fdc082940809053001ba8800e08001af00bef4803608001517042f0800c0800a9f0c32f880b40801cb50007d080942be6a800b608012b500bcfc80521b9ca80080080157d004d0880400235f80006041f64000208003a9004258802e178cec0014101804003c416c3c00a608026f5003d80802602c974005a0800aed01198080ca084a93f0001748092080043f00809881cc095010004808011810016e08008080035f2666508082,
  0x8098b100049c801c09a89c00ce0809d9f000b20814808000ad08001af1580d100445ca0580190091b18000e15fc14004205d728008e7b4c8c0024080250702f154801e5aba4800860819c37001844800a0809a1300022880200712e8003656cabc008e080008308000bf094d4100a29c1d4c00440b9e24008a080026b010120807054330000f208054e900481481d43fe404017408015830011d481aa176f08004c080094f04f8608012155214006c08024dd00dee4800c871a6400563a1de0002255dff402b80d080c005008057a101108c8010b6a744000601b4e000680800581066110800a0800bcb00ce9480366cacb000481000017314e808026080d979001e5c80c00800ae70693ac80580a4b24500000c80480803e6505f49c80624446b000161b489c003e0808b57000cb8801c024f9000960823f770001a4802c08006bb07abe481bc,
  0xdb78ac007241dcb0004669cd74020a080496300da1081b806a840003c08004cf1cadc8802808000bf080045d02dfd9000682727400140800e71001bbc801e08d2b0b000028801808000df07ae5880f0019f4800900800e270021b8800cc69bc0005a08041b70051f4801208104cb000ce8810608001b70f0474837a03dec8001c080263b008fd08014080025708003df014949001803e8d8002e0801105001314802c08025d908e214801c08009c7047ff4805c0218bc000a213c60002aac440c005608146a5002c60810681561c00062f32c800204b20a8001608001510c8d2481f2099138024cd458600032080419301f13c803c99b2c400242f3b640096080020900d97081800805a2900abb080e80f6180011608010934a50e4800c3f7e74001608039bf0021f0801e08060530005c4808ab1bac0001e08025f7003444805408026ad003ce4801a0589a8005a,
  0x9930c002008008ef00440c808e424068002001b42800363a3f6c00c008006790056a481626971f8038408111fb0002b08270080813100185081742c79c8005801e94800066591fc00360d4220000c0cf0a8001eb3df6c00361ee8e00006552c24000c01d5bc002a6c93d8004e080f1370005348006078480000e46a5940010094e18f000024800c90cc840020081093d00050c80a6a68960005008006ad4e8800800c080105101c13880220800d6900420c801e0d0e7800321be95c0012ba9ce0004202014c00b8080028300725481a04aad6401ea27dd88007e4623e401da0813bb30001388156088465b00003c80c20816d17000268801c1206c0006e9b2cfc0030080215901dd44800c08003b30d241c8012080161922643880122c38fc002e0807e670011b8803608001df0077648014,
  0x8003c70101008136080003515780c814a08002b3586e00811c023a8800b2d12914006c9be2fc008408556df00003c81bc080427d04953c81440ec6f40048080028100c6fc8104080756b019604805a08280850001b8800402d5700062081037f004474800c025da400a6080244106d6c8800e0803c53000c7c8024080312d06a14480120d238000820345fc002c08023c500857c8030082f591000104804606b23800bc151b400034337638009e22ac5c0006082d3b3000250801e038aec005a080094d4385e0805e0fbc64001a58105001720802ba3026cc480060800295035ac08390080001708000fb478b6100088eda50003607b15400100800bb704b99c807a316ab000460e2e5400d208052090164a0801a080023b008554804808011e700169480280802b7b029bbc800218ed38002a027014000a080254f00bb20807201fee4003e08262d300028080ee,
  0x82d92f0006888024135c40000c0a15dbb000008803c08000df079610802a0803d97011a4c803a080a7fb006f78802408063770181208024083ef810005b8805602740c0076080010f25fec0802a076e6c00f26eb43800100808893003798805a104904000e08034570022e880be08000259c21b480de02df60005408002ef080030500b9e900200ded280012169564004c08b314f00006c80fe080033b0d2f408006080157d046844800638628800820800805032ab48012080d597002400803e080187d0019648058083a1210004bc814a465cc002f429b9c801220890ee100011c80ae02afc80018080092f01686880a668be3c0002080010d00ed088046026e44017c0844d4d00008c80ac082f7df0004d480483cf1440008091f1d700001c802a0802acd00360880540800d8d00b440806008002596e1200802808001e701857080127987d400800c5774005e0851d910001b0801408003fd092e188054,
  0x8003c70571b88012ccae04004c0800b9b0044dc801a0424b8001c080025131ff80813e03a3a400c8080045d7171cc828e0801df5007838838a0802e01011134800407e80400183ab06c000601ec0000240847939000078801217c0ac0018aa67b400660579a800260801a3f001c24804e065950000a1cc9ec00183bebcc002603d660001008002dd04890080b40801633022818810a33277c00a6080055d02bae8806e0802597003584808239e928000c08009a9008dc0800c0802291027bb8806808007db0033f8801008005b302f5c88042080025105454c800c22485c0006074550006008001bb38835080800a5b12d0000108096469ebc0058032d0c014011c3bc01209754fc03c401fe5402220800665012a08804808594cd00007880080498580004c6f54000382f3710000606671c0004080220300108c801a,
  0x80368f01366480a802ff5c0004c90624001208059e300124880080821497001358802e083a2400360bc040006808011a7029990807e0801e491720e48040b4e154002a08000c11ea620801a08c1847000014807208004250623488046080315d001b3c8036068af0000e53d764001204aa100018495e60003635cb0c005a082a2b1000100800a0819fab001fec806608018d7004ce0807206a0ec000801fe4400160800d8b0801008050080e94b001760803a080882101116c803221f48800f6066c1c03840800f4d2ab68480c4066c6c009607ad6000420b688c01407c25a4015c85317402a0093a63b000014800c10595c004c346a940024147e940012080019914bdb880300fd818000e085162500007c800aa7e0f80012080ab190071c48030615ef4000e7a5ad8004606c684001a080ba550004d88018,
  0xfbee8003c10000170aaa10800a020d5400060800bdd088f50801401d6480054080011903844080460803af30019d4800c0802acd050604804e0813c7b000600800213917400a004895400300295ec002a0810a2d0008e88026080081500d60c8046b4d29000060377f40006080017b5d4a58801e0800119080024103744d001e08002655f5e60802a0802159009e94809c85f88400320803995001330800c0812b7b00075880d6080096b0d7ae480e6080538701472082c2080009701c5fc80083f790c00160800d2b005be0808471a2b8007408f231700001082aa08000bf8d912c822e0bf64000321c0bd40016080014b151ad0804e08347d100005480020800337016f30802a01c6fc000c25c85c00040802ae30032048024081251d00023480a808001190a8b9480142da1b4002808027ef0005ac801e080569b0144908002571dd40114080115902b73c80820800b6f02076082a00800a1f0022e083e6,
  0x807ef7002b6c801008024d901ed5c800c088458300005480745f621c00420801ead0672b0801c08020690050b880660f513c0044080637d00023c800a0800b9b004d1080920800c2500ae14805a08055ed00767880c408011a50d2b10800808001a5014fc0813c08004ff028458809c0416100006080a129000d5c800e22e4b8002e0805d3100279c8084477a7400440801a2d18b26c80706e3094006e0800a8b9089c08160080076d00498082ba0816315000194820829b77c003e0800dd5050d808024333268001c0800047237000801a0800295c467a4807848d5c400360800abd00d15080420802063000c5c80040611c4001408001df8462448010080e6e9000a44801a949eb800940805fe300084080b027a4e0003a08245e100024c8002d3b8a8002408002e3043c6080347116180114080f7ff0015f0802a0828e71000564804e445320008402b27801a60951ac06ba09e2d770000088018,
  0x863b6b00004c80062518a000180c1730000c0836e5f0000b880240830ed1000050802a08019cf000a1c80161791f000244767d800620806c5b007754801801bb9c001c08092c3001a7c80140805a2f01606c80120800b93006bf080461ac9ac000c080078b3a695c806c0800b6f0bd8dc801ab430e0013c080033794fae8827e061804046c028884003e08016f700a10880480253d800b2080f8ff00017480320815a5b001d80801608007cd00759c802c1719440046039c3000182f37c00024080724300a8188054080337300dd1080bc024e78000c08130270001c080961bb5dc003408093c70056dc800608002b3080061100d3e1000e10e32c00c408014e70093e480440881d400040880ccb000054839e080061f006e308312c15d340222081e39b0000c8804808082f90035a88016080289700579c80120803e41001488803008016f900322880121650fc000c08000d31c7d0c802c,
  0x36a78001608001cd6a57a4800608017950cc6f080480801a7b111cc0807805e6b0002a045f3c0012026298000208065f3018fdc802271d8d0011c0800755034d3880e4087e265000050814a01999c0168080300d0006a480be08020470195f0800804b9e0000c7ee2a800700cb748000608023590071c4800e761980001c08007b501beb8801808003059b6118807e086c83900003c801203a0380072080080f00a73480480807b19000bac8290035e94001c0806401001bb4802a08002ef0056b8800c08000e504a1c080aa08043930011cc8028073e0c00242ce86c00380800359080050300649d001e0804723043f48809c0802ce3000af0801c030ee8003c080008963bf40805a0dabbc000e08001f7080030101067100644575a8005608016b5011074813008d9dc500006c82b815759c005c0800977002044808e0841baf00022883e431d61001a408001fd062718800608004ff00669c8008,
  0x8018c700a578805008205ed000208807c080221b0007e0801215f21c00f6127710010e15a1dc008605b86801ba09dcab500000c822208024af1142708026116b1c000c09d57dd000014803c080431f052fe4804e080610f002318800a080433700080480ce1f4c7800822ddcd4004a053c9000be02214c01da08144ad0000c08020080134905ea00802e08004a9031ca4802008002a102050480ee080033501cea8802608020690038e48010081470700033c80a8b05f5c0032138388017206d6d4001e03ecb8001a01a6fc0004126fcc001a080bd9d001a0880660802ff509df6c80360802d3b033be080360808acb00282481c221481000be0801021131274800e088611d000068801e025f3c0078080037101e5ec806606e9e000402b7520005624569c002208016d90190b080a208068570033cc8020499c6c001e080f9a300581080241b5e780450,
  0x3711d800380810e49001e08803c08001cd1dbe8080061168fc006a2a5760009e0800d0353167c801e08000830308f880362501bc000c22c54c0010080003b08000b50766ed0020080028300725c806ca67ffc009a08003d100d7e8801861d41800740661a0001e4484fc001208000b308001bb026ec1002a416794000a1129c8001a080040732a4c480120d5b00008408002e70537c88102789cd40016124f0800a2080189b01698c8044cf961c019e2913400510081909f000be0802a080659300022c803a0802afb000e8880080293f800521ced8c007208001c91e00c080060802ec1000bf4803e080141b00365880e24e91bc0042080014b08004fd00fb110012080337f069f6c8096bcdd20003008004c10855c080500802b550191e0801c6eae58002c0acbb0003c08004b104b23880c4075c300128080422f0029c080360c71d40024080800b000574806a,
  0x800acfc9fb80800403520800060d5a5c00320811fdd0024b880960880875000064802a0800727002cf88556082889b0006e480ce530e4001e408000c701cb18801a2af8840010b8c73400ae0da988004a08000fb080047f018bd50036080118100686880100846c330000a88084080279b0131a080120279b400140a0f4c002a08001b100eb00802815f81000022bd8cc004e08111eb0005f0800a08008514cf6bc802a08001af0800313034ab9000c093c90000e0397dc00960fb3180036080795d004aa480300801ea102a184802a0597c8009401fe00000ca569a8010e034c44076e4378b00032026374001208037ab000f088034080009508000b5426c0100624a606c0042081fd030000e8800c080096b0064a08022080081505946c800604f0b0002a080077327e40c807401a62400162fbcc800181188780014033f50000608067810044d4808e,
  0x800e7d0fb3ac81ca080005308001e73a68a1037073644000200808243001c00801208003b921798480ee08018550492008048189b70008a08c85c000288ea58002a02692c00224286400032056d94000608172e500065080240801777003958804e9468640004bd49a4000208009e300716080301e2e00001c05b2480008080290500198880340800805005af080fe08042f10011748010080565f020274800c0802fb30487bc803e09910d5000020801e080404300508480f60800c6d1979188220080006108003f103e74901c80a4358028403fda0010808000830be4f0804808006f702b70080040f6a38009008002d7071808803e0801f750019dc80161ef930003838f1400016080031d183e7c800208541b1000130806c085df3b0000c880b8080051520fd48800ec903f4003408005d5006cfc804e03a668005a080251300d9a4801e08062db00e9b88006950dcc004439bd5c0012,
  0x5db40000e086c4d30000ac800c1c2a34000601cc00002a0800c830875fc814a0800e8f2def68802e080037705367c8084080169304e4448030080006108003f503c93d00140807e79000f4c80060881ed7000020803c10238800060801db301d894800a024e28000c0736b000143e49b8003c10a5f00030080611b001310802a0800137039b2480a20802a83006e188018217f480006082ce6d000274801008164e70004ec80ae0807a11001aa081460800305025634802a12b54001ba080d29d00036c824e080665b000790811203bf1c00200800f7f00b4dc8048171634003c4175d400ac0807c31003abc80e018eaa40214080079f015a2c800204aa80000c0800f950078f8805889e638001e2267f4005c080927d006db4801e23cb78006aa367f4003e081196b0006988010d0add8007809468f9000018803808874fd000058801e080085d0035b48054254a5c0010,
  0x293b20003c063708003608ab0df000024802a01b0180026a22da4005208000bf08000c70b5369002c0802bfd06346088c2080009d080055702b5fd00480801e2f03c5f480020ee2b800060800025063d948046024270002608029bf00228480400ee284000c5c3934007e080269b0080708014080032b0a13d8800a5619cc0020091becd0000448016080204d032958800608110e3003534803208fe8a5000028801e08026050b9a14801e0834cc7000140804e65969c002e08001010800161054f19001208015bb06e6348084080033d0800581009d5d00a8081259f00123c81f2080011b83d49880180804393000738858808028bb001518802008007bb003c08802e58c8240056096ba69000020804058c5600020021b60005a08019810046b4802ac6ef4800120d27e400be080004f080075503e8c900020802a55043f9c801e080089f059c48800c6d29e0004608001d33d4094803603d7b8003c08000ad08001013519f1003e0abcac003a,
  0x80074f00a258803403dbc0002a0251f40030057c6c000607d880000208022b70157848046080326b002c10805a30735c002a0801d630240a8803eacd9a4005e080014b01a2b08020b3ecf0002208000830b5dac805444e49400420800167016200809008001e708003010276610006a1478c001eb0cc880030084d8630000d88014080059522465080100827dbb0000908072083c017000084802008303df000094801c20d2ac001e06d4b8006017f478001e081c30d00009c80d80800cb5019f2c801e25dfd000626ed7c4004612e520003058a340006e080079d7be0e480dc08041bf008cdc83ea95104801a01a0af800b84c6cf801520800239152c148030567c7c000c0807aa100265c802a0800eef2ef7c8801034db980006087bc1300002480ba038bf8008c08004692fd28080a2068134001c03d734000e1b89680004,
  0x7e1cc004248598000480807885000370802a037d2c007607f530001e04ab8c004e0800d132feb1880387c8e78022616c49400b037e93405761cba9000660800eb9003944804626a9a80012ad8e840086080be5d0007e8802a0800097b2117c800a08001250967208060059a60000208058f101d3cc801c312c84001208845a70000c0802a08006fd00297c800c0800655061aac805008024a100f9bc8016080017508001d300c0d900180801537004d88807a02065c00ac081172f0001d481220ad2b801b0081cab700159880100804207044a48804a0824db1000c4c802808005950079bc80120802b6f02de408060081fee300018080ea19cca400060802ba9069ae0802a080666100030c8018080195100c9248036306f90002a08007db02a51c80120804633004f08803c08152a1001140807808018eb01ad3080e09d43300372567f14001208079af008608800c0f40d00024,
  0x239cbc001e080071f0040f0806c123bf800760e07b40032080963b0002c8816e0beb74038e080051700c6308038080001d274e8080343bd8b8001ebcab1c00660804bdd000cf0803605b3d4001a03e410001012e490004ad377bc010202bb68006c0800455055820803403cee80044081f745000f5080484b8560000a08002ab005f34802a0800aed34bdc8801e0800f47026d24811c08075d10068bc80fc0803383003aac803408016f701cefc80420802897003f6080726562d4000c05abdc0072080004322b6c0801e0800fd100708c8066080f241000168823c04a5c002b00fc12000020804db3000ae480421235d8001005a918002c0802c93000a6080be08034f1027b94803e06a5680034080006b08000b510d281016a080035bc9e9a4807e0c58f0000c08091c900189880520801a69000cfc8006080074507f968801e6996b4000c08d87c00c8,
  0x1f7008001c080415903cde080980a6c1000460800053065cdc800808062210109cc804e6ea2a8001cd8d98000182496f00024080244d0309788002080164502db548142080005308006ad05cb81005008005a70027208058081d9c30002d080e402446800200889ff5000118801e08026650175ac800a080160700499880c208025cf00068c80b2039930019a4132ac013808bb63d00001c802e0803dc1014910800808026dd03c2e0803c08003fd80186880240800493cd9ea0801037d700000c080c829000468800656c5a400600572dc0050086498100002c80d8080110b064f3c8120080669b00523c81ec092c1c9000014812ca8f14c000a0800223339078802a47f544003c08065530072fc8002080095501467880820fe8ec001e1123980024086b5000181bec400042020c4c00cc08000c708003fb06863500c20800b152f5ae0805408023f902b0888028195c7800085a9b780066,
  0xb408e4001c0808f830002948008080043f0505c4802a024c98006c02ede000c408000b3024ca88030080139d057c18800c6364e0007205cc7c0018058ddc00120800c31048af8800c03ccf0004e0ca8b4020a080229f00e8e0836818c85000240801d1b012cc8800a0a85ac0090080132700771c800e2a57b8004c211f20003808006fd00feb0801808016f7001000800a080771b018dd480380800a930c9874807033c39c000801e94c00162ca2a0000c080d69d0021a88024080040f04ce008044077518004801f888002a080d4f9000fd480e40800a2100233c80486fbbcc006008011450094cc80e20800ed100b80881e0badcf800a424803000ac17770804d0080100f03ba98807e08011270104e48034d647b4000c0ace9c300000c801e0fba00005a058ecc00080800fbb001964801608000650800301025b91000c0805b190104e88050,
  0xbc0468000c0a5433f000010804c2d1ba8002a0803f0d00110481705f1a540102081141f002780803c024e480054037420017a0804451000a3c80cc082bd5d0000f48216080279d042b98809a080be0900036c804231ce30002a6212f4004e0504000084080076105d9a8801221120c00e6b7c598004c08121cd0026d08006b2a8a4003e33f4b800580197580018614d7800126a329c000c01a0c400a81c72d401b8100010d046a5c801c0242ac0018080719501275c806208019ed030a60806c08054e9002968803a080555b000804803e5795680004080015d20d930805608000a30939a48036082c48b000188804261bebc0082080009d7d12708020081a25d000650835808000bf058f808098426670000a08003f5006dec802004c46c0210087224700008c80180803263006854802e161f70001401f0b800a8080011914cd388162,
  0x8318eb00045c802458aafc002a07ab5000c61c587c003008003f100d8b4801408004ff0047b4805240ea980014100004f294f50800c08000d306203881840802861001950802a080045508eaac800208002696d5b1880045513d0003c08000e35d10f8800e080033b068d34802e2f08800084ab4cf8000e0805e57000454802808261cd00024c8054a829040084080008303ad0480443a13a4002a0803f41046780800a0808cf30001a480c6080b4430055e081ee01a1a4001208053db000aa08030080001f08003d70dfd81002e081d56700018c808c08032ad021644805407898c010e080014b011c08821408001af222ae082a660a0bc002a025f80008a080166f029d0c8020080040f1afaf4800c0cfd6c003a0801ad7002b208014080010101790880be080026514b7ac8108080163900456c8078080009577b9bc805a2a0a6800240803b2300a50080145c73f8011a082c07b0000ac800c37dd940012,
  0x80396b00c03c800608000e5080010f1f2f7900142a3b6000220c76440096034b9000140800e9b0a829881e6256a1400e246f0c80018027b88000804bae8000a02ff3400200cd9ae9000004803606b138001065a1c8047a08000bf1707b48072d68900019e1f66bc000c0842f3d00021c8008150b9c002a224368000a250e5400a408000c12abfb480720800713731ff88046084fe5300039c800e080a463000b60802e09a26c007a08001b700e150801e08011830019dc804e31302800040800eb70403b080c0080179b045450804a0800ce300ba4480ae1e01c000fa080103900930c807a02414800600800649123d88803c08000d30240e080180804b0700d870803a0800449003eac80441bf13400d609538801b27972cc037208005b30cb480803a084180900036c801e080467b000750805008004c109d430805e29ec2c005c01bf2c0028,
  0x8000c14b964080100769e00014080d50b000958800687f76c0076463e00008c0e3f1800285070d800201f84e8003c082b26b0000a0800a0ff3fc0030046944002c089fc9b00001c80ee08000c175a00880aa08011d741e13c8112080062f22dc4080e408014e703b598804408026b3018290800c080314b000998807808004630800581004c8900100edf180042081907b00057c80320800d2d0301a080729c1ec4002e080a41d000de0801a084a6c00c004077402b8080b64700175482b2049e88002a15e5b400460832075000168801202eb24001e086388003cbb1b200024026448006c0804bad01adc08030080090700c8a0801e08f3df100003c8018037d7c008c0803a63000b44802e29bf800018080335b0016508042080571f00335480d437a46400f008cb09f00001c80c43ac434000c08001c90159b4802cac2dcc003008003290800977004d85004c,
  0x8002b308c064802a080de770006f08002025b740012080118d070598806c0d25f0001608002510800265019c75005a0800a8b001830803009b550000e080322900056c802ecbd2e80018080006508002870400f900300805c89000318800803699800160dffbc002a04b408003c080480703a44080504f4d20007e0800139080023301a39d00dc080020b2c1b7c800c0819dc9000594803e1311380094080210d00a6b0828a1cca84008a0802cb702870884b0085df8b00011880302b3fd8002a09610bd00001480040800fbb002b2c80423216a80030082f2b10006a880141d37a0002a0806db70016e4801c0cb85c002402073c0006080552b000f0080080347f000229d70ac000268de7800181bbc08016e080514900874480f4080083305d75c80cc53223c004e08001f715e28080781a19900014036f380094080013d4b5040810e080127d00153c80ea5f1f300308,
  0x8012bf04426c802e167a60003008021130a8d80802a1a2ee400320815335002a58802a08005150d5c4c80840803db500725c8094082ecdb0005ac80200e9cfc004e0801e010043b8801ea6ef04003408032990005f480c871a934000408001c904c5848020080017f00b3ec800c0804bdf00199c8030134b9c00b2077310001a08025bd002a2c80be082fcc5000060842e25a194001010352400ae2d71b800120800f47007df480300c9054001e0812fe500043881260804a4500f6b480ce080071fd6d620815608001b109baa480060243f8000c082db4b0007d0802a080bedb0015148016090772f000030800e08064a301116480401382ac001e0800805004e18800c477360009c1d5d5801940803dc904dec080240818abb0004d8817408000830ac13082580825dc9000260824a080b8c10009548002c9c958001c2548500084080187f1bf828803208002e302948c8070080202d0011348030,
  0x5a52800900800025074da880141f2fb0001811a7a0007213aa1c000a0277f8001e0821cc10000848032209df8001e08002d7080033d00d51d000c81410c0006080003d90bc08802a71e714006c080402b0089bc80780824d3100049c80166a03e0001410f7380006547354007e0f8bd0005808003ad009540813808003c700b7f0800e080490301307c803c0800bb902a0d4800a08164050002b880600804ad5024ee880d8080024b0247988158080139d048848820856b09800260807a6500050c806611df2000364797d4008808038990066b4801a08039910144b0803a081286b0008dc800c451f14003e16b758005a104fbc004824f4c4002874fea400920806ae100947080be080003512d6bc813a030d0001de0800133080049d027ffd0030080b91b000fb48002d3e2600030080d9f1006b808028080041b012b10802a096cfc04b008011ef00420c8020,
  0x4e7c0004601e714002008068d100022480b81d7684002a33d83000021347c4002a0802dc5008df880a80800dc72215b8800c08005d502b790802e0802209020d3c80442dba4c000a08000df08005bf017cb9002c08045530120a080ca080006b080015103c09d001a7c9318020a080422300ed6481fc08021e505ee84801e330bd0000c7674180014080efc30001f080240817a7d0001588010401aa800360cdefc006608001379066908066080092b01041c80060800af1bf101880320809f91000fd480880800a39313ee48186080545f000d088218a33798001802031800723dce4c007c08b0e5700006c80923cc248004608642cd00006c80a414702c001e08000fb080077300f089000c652ab00018157960002a0bfdec008208000f1014b68804408001750667408004125118001a0804aef0005cc806608f674b000028801c77958002fa080090500dd0480c0034cbc035a,
  0x3e6570000c08195a3000268800a8d8c4c00f60803209034db8800208006bb0095ec8016080539f00a8a880662ac0b4003240c44801200869d150000b8828201fe3400ee08005d51615388024054ff0003c080042500a098829a0e36f402c00816d7500119c80220802d61057d208012080007f08006f102f275001402d3d40018720f04000608002e3016aa8805e080029501968c805608003f500b7708078019f00000a080022d02d9248018080164f154c5c800e81a0a000163df55400300801ce11193dc802c0230d400600b98a17000004802e20c3a0005408235f7000d388066300e1c00201e4474006c0800eb10e73ec801e0801eef0022d880e8d870c8008a45bdfc000e080631700c5788064086126100009080320805297006c6480b817315401f80800e8700180c81b008002573b53ec812208310a50006888082080a76f00024c812809c43c02020803599000ed08008,
  0xcf81c006e080017500b6e080420801b3100dcdc802a08016550035c8813c03de90003e08017231b35b480dc0800e4b002b5c83fc0800fe9020f1c808a08012af0f6330803604089c0092077080000a08002f50800305022c8d0056080037100484080b40ae5b5700000880ee29acb4007406b6140006049f7800ba0801b59014744800a080009d13ce00803c08012fd0035e8804e080099b001974803254a5e800061ddadc000408000a3432f54803c07ef8400960823d590003f0800208000d308007db01895d006c01a99c000c329704004008009c70d179c811476e68401e20625d0046808000e9080033d02c92101420999fc00122648280008082c5690006388024081825f0005608040080031d0046e080900800175013200806008003130800595005041001e0800ad90b136c8018080006d080007126679d001a0c1b20008408005cb046f78803088868800160802a65000d5c80320838597000488803a08012bf001c8c8002,
  0xc6208002a08032d10012ac805a08b150017208000b58b68fc80120800d3f00166880b40801faf008c408006060b3400b053968400840800dd30016b4807808005650a68bc80780800edb3e54bc80ca0801c4b000c4881680a000800ea080109d00375c80a262205002480822da70000e0807608014a100132c801a080050b24d1c080180ba830001e340784002a08017f300b5008028336090000602448c001808002930f7e9c80080627f4000a08021fb110d908044aa4628004e082e477000b24802408013071ad98c80040801e49008ff480680800e7d002ccc806c080010d01084c84920800e9b02c83081a8080035f0a6740801402b9b80010080833f000618802c095d9d300002080289247b00078085e9f90001208072083e5150000548048080a02100030c804a0803857001088800408001196c6bd0807a0801c8100337c80040a6bb4001808287c900006c80ce08002810800419020499001c080120d0c10b0802a,
  0x83883900019480180800f17003bd480640fac8c000c080042d004f14800605dd680020080011b04424880c40819025000c908084080c59b000d98802c08645dd000110808a08005b300520c866606d15000120d2ea4002ec86c10002c03d0e8000c08006c50f9880806408002a5028848802c0809c2f000ee0810e0827265000e5c80282e9a94002602cd280012243fc4000a08004630136508078080058f0124808012187a1c00241ac4cc004e353bc8004e0429b400c0080a81d00aefc8138097baad00000c800608000b3080013d09d2610014081272100089880480800557002a88800a10d5d400ec0825ac00ae39736000820800641006ce4814c79b98c0514080142f001e0c801402491c002e080009d025878802a081ef13000a2c80020801d530438408082080167500156c8024035034000e080244d009b18800408003010ae030805c0801c99017bd880040d5a50002c,
  0x8045bb01aaa081b0030dc0004008009ad008040802a0801d99003e1c803c0800851019adc8008078df40010120a8c003c0297b4000e0805383000670802808001f3024420803608003a9017e2c80840ea15c000e08022250008b0800c085ec7300002880e411a4d000880800c0b001920806e8bbb6c00a60800b03006018800e29dd9c002808771400720800a99024288819e0821bc300006c800808004c10030ac80120803d4303b2588040079698017a08001b10123cc8012081447300036080de08024bb08639480fc0213e402a008020110afbb4801a28827800480803e5702510880345775c000120821fa90000fc80623b5718002a1cac44005a08dcd0002a20ded4007e0800943003980803604ea1c02bc0804087001a4c801a0801d7b0fe678803a08009e300306c8086080052700666880b447528000461afcc40042028b3000500414d0001e,
  0x150970000608040a30035d480cc0c9704000a080dd8001a08071f500094c800c0801e89035e5481360800301118e0080e62609840276080a057001028815a3f0ef400b00800c2f033f8c8010264bac000e69bee800040820177000510801a6fe56c000a08000df01b048807e10e21c00180800eed0523ec801a01ee3800340809bcb0002a08030080383500078080e007ff40031c0802a9700994880e60808131005a8c806c77fcd4002e0800d87001f0880500801c091206e8804c02f49000de0c453c004e080004914e308800e1080a4006409c6b400680f653c001e445928000408126ef0018008008085a33d00005080b8098e8000064d67b4004a493c6000c40800a9f367248800e0806f830087ec802408039bf00044c807c09e664003205843800940808843002070805c36ce9800f61df434010608017950015c08410,
  0x80002b08003f50a938100a808212d500063080b479291800920800cf70117f481660faff8005c0800119ac68a080c664e2fc005208025d9023b5080360800e2f29475c802a17b290002608023ef0059d480160809d3d0007f88066080038b008844802062579c0054027c74002802787c0006080565f0013688042080012508002a1030b4d000c0803b5f0011c4806616e0c0002608d08c012c84cc8c02d608e6d000422d9a1c001c06846c005a1fa580001446014800160844c2f0000cc80541e1c44000c080036d1afc34804a029de8002e398064017acd1e0801e6080f1e700572481760804d9b001550802ec5672400060814281000d98808008031ff0081b8800c6869b0004e0800df322fa3c8028080336b01985480480800305014ab480140f58ac001608000ef01f380803e081ec4f0005a4801e639788001090b4d800d208006fd007d64804a,
  0xa9148023a0241fc014202e2c00020080040903b48080f008003730621a0804608024dd017d248020080051b004a8c805a0249e0001008019c70276008068bece10000605a1cc00824880a0001e83025c02c40817ed90000cc8020080575f0038a48018d52eac007e08236e10001908004080f93b0005b8801808001750b4a68807405fd10001c01e0a800fc0d8a200056080215f00436c809a08140210000c082d808051170368b08016049194001a1969f0018408012230078a8802035522800640808047015ea0800e03bd7c00300828c870004f480240801567004ad4800408005cb3452ac80201000115020adc800455c55400020807859001388806603421c0418080105100189c806808e629d000044801c02bf74003e1e86f8000408001e71fda00800e080867d00037c8058082075900012c8012c79d10002c08004fd29882880100807c37002d48800c,
  0xc18d80050080018501679880a05d5538007a0804fa90025348006160328005a080017fb65904800a0224700026080add500178c8028080021d08003fd007bb5005025859c005e08079cd000828806085627801500800a6128249881dc08008210e8760803ab0d00c00a202adc80020026af8002a09d07c006c0850bbb0001dc80ee08000bf5b8420806c0800049080009d260e39006646215c009e0800265080081500728103a808065930003b080640a9ff80006303dec002603e8d0000408007097fa8388006093234004a08009a380d6c8802a03058c0022a50f3000861e74bc00a8098044034008069c10025ec806ea4ebf8004c06558000200ee840002233162c000e0391a00022090949b00002480441d8a44000a080628d000f0080200800a851c4240800a08267250000cc808a080015d0124f8801e06912c001e0801a4d0c40e08134,
  0x80243d0157c880780802ff500235880500807c690010d880280800443003a3880481077180012081ac99000e7c80380b15b4000a0806fb5000930800c143c280012240594006e08000fb1373688162080051702384c811e02cce8055e080049d0e082c8032128638004208368ed00009480180a6ea400243a1444000a0832a6d0001c8801a2b0eec000a01ec60004a080710500163480223ad508002a322adc0092258730003a08001070324e480840b8d1c006e047a680084080026907feb0817e083fc97000054808a080016f075ea08080080018d022ba080469bfb2c002c597b14002e08419ed0005a08044080568f0022a88060085b2c70000b88294094788d00001083120806e7b00afb4803408b5b4001e083df51000048800201dee4000415f954001803fc6c003008011830013ec804807f5fc00509f5b6c003a9a6de80048,
  0x80312d007fd8802808001af0b0ad8809204e67c02a401f64400de08002c548708081400800125d2ac00802e04c3d40032080038f03d240802e543474000608004ebb399588080080441700072880fc08001510ff8208072c2726c00c608513430001308064080493d002298802608007c9003a84801801d6d4001e2e6c7000a035d6f0007806b64000d2080c5770006fc80360306f000b68c792c0046080032900a9388002080023b209474800c14f1640042020738009a01d28c003c10dcac0014187654001c080d48d002484849a080363b05db38802208444010002dc801208000c7061890801493fc98010e2692f400c608c026b0000a080045164f8001e0808143000ef4802c0803ee700076480c008015171f84fc81b61d0188007c0803235016fe0801408134b70016d8803008026dd000c58805e080271906747c8008080143300ab5c804c0856b1b00015c8036,
  0x91110001e0800d1329820c804a083dff1000080800403b1a8003008000e586b84880680ac2e8001c0800ec3000f90800208011fb327584804608000e3076c8080900c19e001f4276d58047e08002b30b2f448074357aac009a08005cb06c360806808016ed0015508052316fbc0014082e49900038c800a3df170003005a210000c080556f010a28801a080cbff002a1c8070080164f001e84802a08000a36c399080c60833cad00008480785262840020088913500001c80360801b7f025ad880545ca200007008114b90011a080080ad270000608033ad008f3c802e08002e7036558800e8ed09c00100799a4006008001150192e4804a296b28010893ca4800220a62e401040800089080024b0af875019827a98400ae0802c5700061081de08012d10a3d6480200805c2f00172c80280a794c004a3b0a70008808003979f8ac08054037428000e0b9043f0000048042,
  0x8024a10034bc820c3d318406824acbf800120800565003abc800c0cd35c00660e63d000080802d1f000be080189e9630004e0801871038f6c80060804b130004e880360804f19000e2c808e46dc40001205fdb4001201ef780002105d3400460800ce30030788002080b1110013b48040080009501d4b480140841fe3000464805404abac000c499a8c007e080001d8980008066093794005808688d900021c804e0a117800180801bd9003bb8806007e048003e945e6c001e02c740002a0800257086b84808a048b98019205ab8402260bda68006002bb4800540805b0f0012008152069ab401ce080010d0b0b4080b4080743f0003c880ac100000d7a0700807408085a50008488064080a4b900087080120800dd3002a0c801a0fa6d800120822df90004cc80a20805eaf007f10802846b3c0002c093cb80022220cec002a,
  0x8009a30029948006080006b08001bb0c9db1008008024fb0008508004157128006c08000b3094e308014080d82300020880e414ede0008208132d90000fc81560df110006c083059f0000d8810a0801df5000944824a080183b038310803c080e61b000ac88048080142100c3488050135bd8016e1814bc00b4080028d08c4bc82820800119080011b0724c1005e0803209000a748030080037153df9c800c080829300039c80140801319016d5c806a080004f0647d081940802e3300b18880cc08010c100a750802208070bb01d25c801e04d070003c35f388000808005ab0ead58801e03d1440030c21284009608034c9001d808082080359900924c805a02e7b800021866f4001c080074b008a24804208b5d9b0000488006080092b0051cc80480805f3b0003e48002080187f003418802e0801d4116f6d48072080bedb001ff88060080210d0008e8802608166a5000cc480040bf10c002408023c901f2cc802a087573f000078805008192290001188082,
  0x80018550423882520bab13f000004802e1619880014098fcf1000010800410726800120ce9dc003ed1d62800acb675d001b608465bf0000fc80b6122b480004080430701e030807a087eaff00008c8082080520900e7188062080485b0004dc8006215e18004234ec34005a02a8f00004080599f00190880f6083bbc0066080392f01a7f08084201378027c080834d000870823c0804e91000ae880160800b8d0c18fc8008080160904f43c80300801b9d0053d4800a08000b508001af0572890050080085f002788804009105370000188014079700007208003a1004d848004080c81d000b9480240936c3300000c8020019ce4005a02be08005408047fb00d4b08058080006d07de80807a08150910000ac81d4080058f09fc4c81cc080025100d28480425765580074772c60001c6b8ae80104035da000fc08c0f8007801ae18004652a5ec0068472db40010,
  0x805f11000508806002e38800760802089015744800c0801bc50008ac80081ebc9c0004339c9c001208002d73d21388048080e94b001818806286179404240cd8fc00fc8fcd24000203adb0010c080c18b0011e8803032cd78003208001511c6394806608080d7000958808208002771c57d4821091eccc016204f3e00038694c90000a0802b9900693c800e080059f099f80803c29ec18003008002690adf18802a081b8750006d4800a1ea740000808052bb0088d0801008074150017d08002080276b00bedc80480c2abc004208001b10108b880720803cf7023984807e08000970b753880100ee1e801a023124800481eb848002a0916e3d00001c802841757c00320802ab903496080600861c190000a0800a080003504536c80980807441000f1c80164e0e10017a080009d08006d9026c3500ba0e80c800560475840012aba7f8006a080094d8630c481d6,
  0xf0bf400c008040a300671480440312f4008a0804f2d0012e0800c5e39b8003a080f13d00294c803c08001610733ec806653ff70002a0576540012080050b006a68803c024ea0003018fe40003e0800a2100481c804e08004a3006ad880340b9dc000860845cf10000ec807e01dd5800842556b00280083d9e700021081700b149001a40802add06f568807c08000a708001370153f100e0d4633000fa080913d0006b4801408002590092b480fc094e9a5000014801e152c00000a080003b0800097057685002a08004c70539b8801e08bf2c002aa3051800320800301008c748046080970f010ae8801e080021d08004070217d5009004ea44002401a4cc000808061910038bc8006080013705b3e8807803dfd800420794e4000a08038c5021330804408009a901043880bec7ccec017c120af40114081316f0007048028023d3c001e0e1c600032080027703efec80ba,
  0x80017508006d9014531008873cc20006e0800161080061f00ebc5005a5fe4f000400819643001cb0807e0a7f7c00ae37006800ce081c97500040c804806188c013808001c1075f4c8030154d5c00040806227006ccc801808008dd1b84cc800608018fd000af8801803f0a8005697f0e4030c081b29500144482ce15b2c8001e100000dc565bc802408002a512d23c803202d0400016080801d0004ec80440836a0f000164804cd31ed40054081c90100048c80180b7474015c0800443005f64800e084f03f000088816c08015f7012150801a10a77400a008048b90163d4800e02fce000160555b4001404121c0012028e280016080010d08001c911f9f5001409ac7c00220800199394c50801e084bf400560800833006ce88004080beb70008a0801a088672300006480400871ebb000084800e08000fb02b8b080e243556400620737c804800812d802560867b6b0000548030,
  0x80023b008770802803ae6000f008027a7077d0080b40597480006080183701107c80660800fb50092408014080034700813880365dddcc00281b7ecc000e080f3670004c080280831f370005d080320800617021404800a6d6ea8000c080005340902080440b4bd800880295080006692cc40068295dbc019608361d50003c080540877cc9000048823676300402d00808c1d000a3c80580ec04c0006081230b000210800608004b116595480080a8a940016531498005a08df43b00003c803c08005bf17ba4c8080289e1c0010081942100018c80063bc31000080228e00016278274001e0800061331968800e0800e273e4dfc80a6647670000206065c002417441c005a0800c3103083081382c4020001c08062e901edc8808c23a310004c0803109004158801a1320a40004083013f00005480a8080003b5c2f148084028fbc02ba,
  0x83e9d700025c812a943d10000c0c7c98008008017f50089f8800408017cb008d30803c8cbd580078089c2800540810ae90003008180080101f30060080b001ace000060801855006d84803a0801567136ce0800208006d900abd4800a04e6a800320800acf07d714803004f0cc001c0800b99004b3c8072080042d08d918803618c4740006080002f080008b317191000e08002bd360fbc802e0cb53800ba08520ed00003c82d2080ca7f00016082fe08153c50010bc80ea3c0b700030081e03b0000f080260b78077000004801e0800065233fa880ae08070f9000224806603a240007208016132cd64c80160801615005af0803c6594d80002087f7f500003480820800161bad71080120806f3d005514801809132c00120800175080017f086b69008a14a3fc000208000970a6660800a0818b57000204804865daa4006e3d132001bc0c5ac803f64ce5d400de08005fb00f680801003e3a00098,
  0xb1bafc001208000a7080015d015fc10090080199702ece0804410baa800642476b00264080637d01ea3880200800f4f0014a88042080555b00238c80540813d51000e8c805808020270d98e4803e080028115dd50812a08369c10000fc8012080007108000a310e439005a080042d006a2c804e0803215001938801e11946c00c808263470001ac823a0801b25003e18804c1d66d000b0080af57006d1080e808002a10310e08020080c95f0012a0803008011a500110080760bdc54009e2b4c98030647915c00c608005813aebc080283c7e90001e0800409004e84805a1c3e00007a0806511012b5c800a0806ebf009978801e04b774000823fd5c000a055398002a0796ec001224d56000185aacb0000e08002dd0354a4804009bca9300000c809c080189b00177c81eea26f40024c08001af9b1ce8808a0de25c00ba65a6a00028084ee4d000270801208376c000601d460000e,
  0x723f1800d805731800a40ea6800040080010f016b00808c081227b003ba8801e0800239011fd48124080036d0996e4805a0851ddb000090802c100009d100a0880060806c9700043480100f3e1c00b615b2c0001660e4b400360800e17045f18809c08038dd020310808a096d2ab00000c842002dad4003208008bd0b85c8800608032b30005448072aeeab8000c064eb000580803b5f001f80800c080061f00d368803c3d12b000aa504614001c0800871001bb4816a12be7001b09a3f700058080085f004380800808054df033bb0804c080131903e3b8800625461c003e026c30003461ab08000608049e701109480b60c72d0002828db20002a0804ed1001ca4809c0810111002db480fe0519380060082c97d0000c8822e080101f14174c82020829731000288800808003a91fcf48800c080074f15d61080160c311400360826fb7000408800608004a30410948024,
  0xb09c4010e0a26f0009002577000cc081714f0001f8807a08087cb001dbc8010111cb400140800c419b6af4807c0474fc001e051f480026274294007008010c9014f04805008513b90000bc832e0800a21002460805c172f2800121321f4008831a8a40014714acc00640800377105dd481140d1d6c01b20f7e88005a080059f18901c815a08002abab58b0804e08046c701be64806008005a700f0e480420800c5f0d8f908036408e34000e082484b00012880040de7e0006208002a50a8afc801e03a2a0004008122470038a0805a04f4c4004e11295000740800137078f88800c08006851e90b080460800e7505b914828a081bf230009108186061e7c001c12b19c000c0833d130003fc801e0800185362bf8801e0800119342204800e2962400028083ae610001b080320801ec70090dc804c080044900b07c806e0800ab500b42880cc080044300b4808004,
  0x8068710048b0800a02841c0048021ad4000e13e2b0030c0801c3d005bd88012af280c007008000c5019d04801a0a6400003c181bb8001e0800305023f3c80820800fbb01ee88801808002ab027648809006922800840800a4905b1d08066601b54015e0813ceb00090882c8024438003008031d5001cc880ba0800e2121b214803608008efc3df38801208017e903cb04801e0800119014f28801e695e740008091ed4002e0803db500e55080180801085384de080380800b1500f1f08012022f3400521232280054080109d01128080a204c28400c808128390019b4806408035ef00099c80080dcb94008e08002dd03e508808008000e3048db8c052080031309270c80c877f2cc017a02c71000a26c2a14004e08e0e99000010807008002a104317081ca080d04b00190c809691205000a001c950000e4dac64001c0800ec321906c801208016c30085688006,
  0x80e447000738801e0801b83000c54800e380750006a08051230028a48038365104001808b49c002a081de8700093880cc0800445007930801ca948c8006c02c880002a080083385e894806c08001bb012ad480260802ba90005a880100805243001b488018080045d10b4c8800c0827ccb0005a0800eb1a7bc005a09e23001bc0859c5300003880d80c6fb803c408006850193e080360800b6501824c808c0801c99001d5c80460807663012d50809c0801fd30020b880320c969ff00000480040a2f3c002457f6cc002a58cb90001848ae6000300cb040005a0800d0f01860c801e05d2d000ce0830e890001fc80c4080026503f5f48012448128002630cf64003608048cd0367f08022397fd400180829dd100018c80420811767004b4880720804d6b0280d480d4078194008a080015b0132e88084021dd0007e0e967400cab0c7600258080a76b0024f080b0,
  0x300d900004080074b031578801208004433241a48084025d04000ebe5f200070080000d08000971e0001003c0804b59008d1880121f1844000602e5a80054085bcbd00021080680808923000ca08046082a18b0000cc81f4acfa3c00e208022b71021c880ce0803c4f00662c83e8080076d02d08480568cf41000160800b9904f3d4805a8d7230005c08008332978c88060080d68002a08097a50031b48016080524b012f18804e02043c005a08016f90bd288802a085f72f0002348086081f55b000548804c375e700014089e48003c02f47000180ec120004087c66000320800f5b06125c80167d52900012080058100c99c800605436000201248a00034a68378000208002511e727c804055b5dc0158573a9407c2080729500160080240823b8001026491800441c15900004300d38001e0801f9d00110480300804eb30007448012,
  0x36d6801e008241ed00010880600800bcb001a58843e080002b08001cd0b5bb500260800f4d008c80802a08012414062ac805a080a691000bd880040ff390001a08006cd00890c80a65d1a10001405be28001e08bb57f000014803c0809dc300242c803a0811333000420800207d8ac001e08006fd09d8a0801208015f714531c80520800c6d04c60880a8045558000e08057890060d48016769b00001a153de4000ac6400800087508a8009c497fb00054085099b0000688096078dc40006712cf0005a08016b50cff34802e802c8001340a10a80048092e17300002882e208000df13da4c80de0543080066080021d00ef6c811808053230002f48026080737f00154080ee274fbc005409833400120800b297f7808800c8dba0000240819c2d000468808408032290040b080148d5c48006c0809527003170800c0aafc80064080042d0b8fb080480546c00008,
  0x8494f5000088804e0858b050001f4801608002dd446220802ad72b54001a080b37700101880120803085045f8c801e0802263001208801e01a31401143cdcf4000a0800be10e2f80808c08003371205c8801c086314300003080bc019ac800160801b7f0177e48002080017516469880280801d53004ae8806808008e9003938801e05353c0018087afef0000f4800c080429d0342dc802e080258d07a5f880fe08011e70a0c8483f008073610008ec801202efb800400bdb88003604ac94013220f028006e0379b4002474908c00043608ac0006080024b32640080c8bc1790002a08653b300020c80160801d990018f08042c113940008080df3d0007b4801008209dd0011f4805a080135d0013c8803616babc000213e818006608208010000ac803408000a70782c48006259608005a080006b04662c800883585c0024080289f0048ac80a008005cf003c248042080de8300034882a0,
  0xeb30800440480a00028033990005a23becc003201b9380060042a58005408002ef0252d083b80bdc60000607fc740072080006d028cb0801a0812c2f001ff4800a08035dd0037c8803008005572cb5d8808404074000b40689e800260809b6300a61c802207312800240801a2300ae0080322e56ec00ae090ae99000040802e097d7c00200804db3009434800a0812785002a30801e0801b2f1abecc800208000c1080025f0249d100d21343d4003c08fe15b00002c80fabe8b4000023b55dc00a018c3e4004a04d5e80070080003d23917880b40802069113460802c0805cd102747880a834cbe8001210e35c00167895b800121216140008080534500ef14803c080179f1e8e9c80660f5c300018080003b078880807e1d770c005803f12c04f812d7ac020a08b543900003080060367ec0006080501b001f388008,
  0x8020330528f0803c5fa25800121716fc0042023fd00030080024b00b2508080084015900023080e40366f8004208008db3750748010082598d00012c80d2badb00003608003f10745748090080030100c27c80c21034f000100802f2700351080180800107025e60809c08004ff077e08801e0a0cd1d00000c805408d2835000024802408025810352ec80560800a39003410833a46cbfc024e2f1e80000c08285df0003b8800c266b1000940803335040638809808da2800107f4fb800320800607aa1f7c801e08000f108001df09099900049cdc5000320259ac00760cefa000061d073c001e17a0a800600800b8d002b38801a081302b0038a4807641170800481904880002da0314000aa9c890000c080009d0fd1b8800608010f1009aec806c08016e500e76c801801a7e40110032894001c080071f002cac830e07d11000281084e0003c,
  0x1a408000626223400240c6afa70000048022323fa0007a0800dd302de74800c0245ec00580800aa910200c802c507c1400221f6578001e12a224003e03d0900040080061700b370800633408c00800d8b5400400800ec35bbe3480a808004192e406480441747fc051a7416a8004e0801a51040a04806202177800220800137036fcc801a080031d0087a080820800239010d4c806c08006bb0092ac8018080035516fd7c81ac17cbf400220369d8005009f6633000008800a08001bb079e548008080319f001b34804c08012230dcf44803208002bd00cb18800a08002cf03978c802008032f9094afc80900ada7400124448e00046080d199007ca4804208005f305c1f0807a159884005a0800241080025902690902e60a28ac01820a2838011408011270814d080a008007db052b9080c208008f502f4948222080397d028be8800608000892286ac803608015d70014908010,
  0x80089f0a416480480806187000964800a12046801320293dc0006a11a3800cc3f8490007a08005e7077c548018080082718826c80fa0811129000198809c10000a7065f4080360813873000534826a08009e318450080d80802ae302a750807401b89800540800fa30068c0802a4e1f4c001c081e86500117c807a0801843022240806650a934011807b66c029a081f5b50008d08002080359900530c8036030560005a0b3cb4004e0821d3f0001d0801208001f30a09c4801e08005990405b08048080009708000a7045fa100067106a4002407fb8c0036080474b0024208010054480001808004d55c451080545a7ba8005a08020ff05c8448062081adef000eb08004080adf500ba48807e0844ae50003fc8476080016108002e30383c101f6080c6b300336c80b40800ac10015fc80062c02e00032080035505788c80d604e630009208001259eb2f480cc08055a900d0dc800a080071f002a0080305b5c600014,
  0x80018d01d330807c080025f1909f88018298bd8002008100030002a880180800b932e8db8800a08031db0045548042d3b6c0003002a060003e080314b07ee3c8064080c96b00047480a2080166f010c68806208000e501142c80de03dfe8020a080154102f93c81263cec98000ac0b2440002080004908002a5032961003408003f12459b8801208000b30aa1cc808a1416c00048080033b1454108012080c4d30001ec80720800581008f28809203bad4013649a418011009dbe8007c08018b306f300809c100ba801740801ab100afe08026080f04f00042480163f175800440802467000be080de01cfdc00d0080051700dfd481580cc23c019e08005d50038a8818c01da8000240802c170387988012095adc000408019b1048b1c803833a10c007c08043e7003f6c80420800083034560802c080011b1e33f8802a547744001c05dfb40042037038000c03b2e00032,
  0x5de58000ea8a834005e4d0070005630781c014e97e0d802dc080f70022e08000df08004a9028f5d01ce03e328006c4f74c0000208162b3000604805e081fe3d00030080380800481005ff0805e085905300006c8012080067f0025b080140248f80028084cee50000a8803808058ff000ff880061063540054191ce400420a37b0001209d58c0016080008b08000d32a39c1006802ad3000ae08001150184c480de0802beb001e3884d46d80d0005807dd00001e7681ec009608005650189a880200804e05002e1880340800061080008908a511006e0800eb90580dc8012080071f05749080220ac4c40006080557900d3e08036080015b080027700ce65002c1fcd6c001e08006bb0057e0802208028bd00fd2c800608012970a1790804209774c700000c801208021f5038598808008000890656a880300da82800880803c290004c8808c080050b0077208450080009d0a5f8080400351000008,
  0x800c1116d99c814e095d780194673ba0004608011a10014ac803808000e90800313022a6d005e08125ad0010c8806859c4f8022c73ac4000360801b4f001df4802602b7c8001c090d50001a66b9ec006a41a078002a0841c770000e48002080150b01489080ae081d41f000c1480240994bc900001c80ae295030001608005930384b4804a080377f000b50805ed7069400360803bcb018408807808019cf006d688042dc2fcc001a0382a0001ca1e6c8001408026b300670081e0233bc003b27b987c001801a30400f208023c9011068804213dd64003a08fdf0006e6f064c004cb8992c0062080ed3d000518800a08000651ab704802a73b69001140800647018ee8809e0a47c40090157aec00060800e5716f9a0807205a52c008208004a3059e38800c01e4e00056080052707696c800a08012bf1f1ee080120809caf000174802a,
  0x44f9c017a26d70000f6080075701ee8c802204ce90004e2155d4003208464bd0002308018039e2000040801f51004f6880481896d8004e080009d03e31c80cc14589c030008461b700029480720801dd70285308068055e20000a18c00c0060080079f087864801e080006508000670c01b1000826fe00000a0f668400321c7c680028025d580020080157f06e468804e081c5ad000d3c800a03d3080008080f2a7000b18804611e55400ae2212b0004e08002c506ed9c81dc10003df006994819c0803c430114cc807a0807883002a5080240805e1b000268802a073e74000a1870e0012608274d5000a5c801408e3ac000a3e1948000e0b7d36f000004802408b1ec00a0328f44005a08013c31a91c08008100002b8df7f0801e080d2b300151c80ee34f968000eb235bc007e0800c8900f500803a080151700e3dc807a081ba87000c58805a,
  0x81a8cf0000a880ae0465fc013e6f8d3000fe74f77400b808004fd0740ac81b81859a401ea96cd200002080187d0434cc80180800c83125c8480300b5a8c00580801e2b011d3c805a0215e8001e0659dc00020865bb50000b880120ef9d400a81ad53c00281ee72400140cf6bc00100800265027a5c802c0800bb74448a480220800ad9032940805009af429000020804209025c00d80801feb020b6c81840800d2d0010bc800c0807159006654812608004a30b5b00800e08011c300318480760808f4b0107e88050080746b001b5880820827f95000d5c83de080629500ceb880ea02b71c00084285dc008476123400060399e000d6080089b002ed480080807e43009afc8070090eafd000054802c080033b058864808206cb2800960803509081f84805c080250106eb7c804608005d509bc58806601ca640020080127900a274801e0800c9d7e87b0804611192401b8,
  0xcd6ec00846e5e9c003ebf9cd8003409546001e00800409009de080ea5c3d6c014608004cd038c80801004c0e00020a90a20000c0806c83011e58806004d198003c1896b0003a0d01dc001403ff040042091bd0008a02361400287167fc0062289808002802adc8008c5c67a001267a9ef402b208009fd00b87080060871dc5000064800a386df0006c1cb138000c08064c7000d20801e08001a5080078b00f56500360801693000dc8803c21fe40004408005c903bbd88012088504014a68ba000198303a1000c0080173301d6f080163a161c00060800acf29971880020805a3b00071c8022081fcdb000ed0804408000c7080016f0a83e9008812394800e008014bd00233880122c67940094845124007e0841f95000270804e0800ffd0107dc801208002a5134bb08054080079d161c58808608722c3000094800a,
  0x82422c033616fa28000c900ea0003808042c5000af08048080032909f3e080280801877035130801408003ad395c68802e01b0fc0018a10c64002a080364d006f4880361304f4008c2149ac002433c16c00100804e67035034802c08097b70003f480722cd9a00078b3a4100066080046300c3648072080021d00928080dc08003370183d88062028a7401f608000653e3f8882fc090a5bb00002080160802e39053fac80501d0e34001608008c300b98880ce080295d0107ec80220800425015d988006166dac005615571000280c99c0010e080c72d000cfc802c0819fc90000d4811808001a50191ac801e08004bd006d20800e0800dbd339134800614d74800160800665004254806615dbc000020802e0300065c80cc07b25c0036345fb800060809073001d0c809a080047f03a75880325f4124004e01e3e8001e081f27700071c823e0800bdd60a74081da,
  0x8b5a6b000080801e106fcc002203c300004203f8ac000c3e74d400080445f400060806401005ff880360801139003dc4802e0800d2d004f8080cc2246b800360bed64000c085b6ab0001bc8032080024b128500802408033a30034588054080089b3adcf0804e04fcdc006a204a200048081f34b0000f080500800c2f51077081181d5ec0002c0800259080047f00d1c900f00f48980082080325901e6e48018080177b001b8480aa080023908002d700bd8100180fdff000c608018a700134c8130080a51100ba24801a08369290000508288095ae000725ddde4001205b4c800940800a8bd27a10803c08180550001988050094abbf000038808208017c900f2f4801e08001990acab8805a08a0be300002480b00947e400120803605009ee0800610234c001645b7a800ae0801fb50046bc802408000a7021b4c801823d9240008c3f5d400ee0800fad2091a8806808068bd0162f8833a,
  0x8001cd08005cb011cd1000608333400500801c09000854806c0802ce1036214802808271010000e4804208033fd026a788018080006b14e158802004232800220802231027b7c806e085f79b00009880b83b185800a201ce0c004a08004270f3b808054b37f0804387e3788043801da08003408181430001b080083b27800010d5a9e000600801517224be08006080977f0100a4800e08006a3470138800a086c7b70001ec80360765d800503080080028043218000c1d4570001208000df02d0e48036adc2e0005608098c90058b4800a08000e90f64e0808c080269f000638805a04d5c4000a7446c0000c0800a61da2c088030029ef800420a2a29d00000c804a108070003c5d5668004c080260b052e6080323ce08c0022041f5800141e94f0014e08002093df8fc80f001ecfc016a71360000880800b3f017f7084500554d00068,
  0xd2421001c20800fb30cb3ec80a6067b00001808070bb004170805604eb6c006a0801de101bb7080360c55ec000e080a7650008c88064019800002008006490058c08004832a5800300f763800a80802c930043f8805c053dd000640802e0100127880080800935001ce8821c0247c000761d82b4001804a49c000c07613400180805a1f002124807a12afe800cc03bd500198080063d037a60817424b1c80018130568000630214400d60c0510000c081da5f0000788072050b44000608000c747704880300800c5f07a1188038080028d224ab880f608e2e1f00006480be080150516b5708062942f3400061a4440003a080fd6d0002f48006080ca09001ec0805408002f502080880660b75f404161392a000780803bb704295080ac3d069800b6298e04001008000ad43e75c8012080030100fd6880060808c170002348036,
  0x2da3a4003e3aadb80124080d397003f30805c080062300653882b808c461300002882580800469043c888028080003b04675880180ea708003006f9d8009c0808143005b8080ae11bfbc003c0800b89001704801a08001071cec08815a092b56700002480680802aeb00392c8060080160f15071c8088080010f0800527027ccd00080ecf8c00163261a8000806fcf800ae08009770070dc81feb6fc800034026ad803980b8508003a087485d000024803c08035a10020dc800808013190d370c80160516c0000608c378700008480ce03ee4802380a46e8003808001af0557d880a60801ca304f944800866db94000a35fda800240811ccb002b80800627a824003c08005810a443c80446c439c016e680e78000a03606c00b03b4b14001e0802597007e58803a08003130e5b54802a908ca0006c080014b01039880320800bcf002704807608030950008e88314,
  0x801df9012314802204bfa800600804d6b000d68802c081dc510001608010034500001803dad00002080911300088c80364a8fa000660810e8b0000dc800a580980002019b440001c0800683015b5880120f890400725f3a000030659460002c34a8880036080068503a9fc8084080c5770001cc82e201a7b0004002db10004408021e9026188809a0800101080011513fb55005a08067030148e081080801fe10203108072080438d0003b482760800dc900cb40805643f444003608066c501611880760800151080098f00c15d0012080011b08003a1061939002a099e94009e082b60f000278801e0256b4002a6024580054053bf00042aa5c6c00724b6c2800280817d73002208809e080d44b0055048084080103d0481c4801203bc5000660870e65000184801808023c9001f94801608000fb2c8f08810e08009a30d2ec480360800a8101698080f00800dcd0f7e60800e088ad430001348028,
  0x8034ff00051c80320800a21003148800614db8c008808010af1ac22c802408244e700012c80360933d5700001880ea08019b10517a4825891301400600800053067bcc814a08003cb040b6080420800061080051b0404ad00360874bf700009080064b783c000808030790066dc800c0819a3b00062c80300223fc0072bfdc08002a11d9ac003008005fb00ba348118085c20300006c8080056144038816dd5400320237e0001807c810003408009ef08ffe8808c18925000540ae96eb000008802408000c104574080700821d510007e0806c7add98002c08021d70c6010802e083900500065480020853f0f000250800c021aa8001caaf58000124959e40066042c30007410c25800720b8031d000004802a08005db01e5b0802e0e1ce400180814d0b0027cc805617f228001c0800d810060008164452438006431107000ba0801609001a0482c60805cc9000550817a,
  0x80134300a2d880544b7590007e09d7f4002408010c100a314800608000ef03eee0801406d6280004080043f03c090800e5c04d4001608d14f5000078802c080a3730098908064072258017007cbf8001e08087c500100c8006459920005a0829065000724800a080092f36289882300801f39034598804816eba80018080387d0757188022080fe9b00020480241abd1c0062080ab710001d88058042e2802064a35cc01ce5d42b0017408000f189dfb8802e08254cf00063c80ae072f90005a326d0c0008080015b08003ad00cced000c08002a500b59c80a822cb1c000c9535ac0016c43a400078028a100030082330b000090801e063ce40030053bec002a516600002427997800aa295e0400221207e000060329f400020813fcd000230807c0805273000d6880ec08002ab046640800aa16b5c005c080035900a9348064,
  0xcbcf2c002e080001d080004f079801006008064210005408006080d88f004efc802a083260b0001208030080269f00528080620801f9101c67c80660820c8f000550800c04d6c80076080003504617c805093c344001e08001250dca50808a1dd884014e083797b0002a0831208038710064d480500c13669000004802a03824800900b233c30000088012057cdc0028080ec5d000d1480261a10f800900d97080040080a13500037880de0800d3f001a0481c20800355007a588048177a9800140800e2100139080600827e230001308006307f6c0054081d3410011a480727fd6780012099dd410000148036080137b1112d880060765340012087fb8008e0800a1f01e03c803c0a5294000e08003ad082318800aaef2340038075a9400040801e7100720c805424b1cc001a02ce6000ee0d8d4403540458640320080033b36f49480064251d0001808008bf0025608004,
  0x8ef0390000188050b686d8011e0698f4006208115ff000218806a0801a0311672480200800af300418c803a08023030db960808608007b502212c800c08002dd00efcc800a093c18001208004a9012e0480660801979000b2880aa082e5a30002ec8036080d19900272880b8129ee8004e08008a5a4903481f8080169f2c1ad4849808080950010a480141c84dc000c6adc8c0006080abf10005c0804008080ff00f6c08080081b2e90001408016559f2c00ba034aa0002c8e51d800a208011831cee44807e080052f02ac8880580813a2d001458802a0800515011544801e0803119000528800e08215210001fc803c127c9c00540805c0f00335c8028054da4002408007550186fc800808003138eb11c8046099245b0000188030081215d000618829408021dd023af08324089470b00001882e20801567003bdc80380810b25000c8c802408008cb001d5c801e08002930ca570807e080229d003c64803601d2e800ae092ca330000348018,
  0x840b2f000048803c053580013e554754001e0800373004308803608001f70800377017845007284556800c80802ea300bb18806608ca1c3000014803408009055691b480b4080208901043480027d1ef8005404a0e00018054eb001320800c2f1cc51c80542227b400880801b55035e2c823a08000fb0982e0805608001255d51dc80c601c07801aa090fd4d00002c80c4080009708000b599648d006e0800e57009910802e080154900120c8066080ae59002f288038733b280084607070002a08004eb00b83c801c0801349035dcc8162080058f012600800608009490152ac80e4080101f0027e4807a02be5800ac3fbca000080803b2d0005f08142088167900006c8042080019108003a9010099001401b520002e3d44840092080771d003160807c077658015008000bf0d1cb880980801b2500b28881d20800259044b2c80320819fd30003d081a80802197001500803e2461040012097f60002a0800e09007cb48022,
  0x800529008df480a0080051102079c807a1dd980003a08000c701ac3484621b5f88030c081630007856ae40008a03780c005a05c5f80014210610001c08008f9038da8807a8f72bc00120800d8b13ac008042080138b00100c808208001cf1f12c88008020138002e08069d300174c80020230c8002853e3c800261fe65c000601dd200036080085100334c80600823d590004e4803008002590e40bc801e08004a300dfa8806a080033b741c848054a81a94001a66d0d8008208002878a5d0c802c080f40d00287c817a08002d704f94880b466ffd00396021d34013808992c0096062ae80012080015d064fcc801016806c00cc08004192427fc805602fae00112081fd3f0002dc802424d01400120ab69000a808005ad16cb00803e0825b37000314800a08007550063f0800835eb20001c497238001408373a90002008004,
  0x80071f002af88190673e78003002560800322967dc0042080da5d003310800608030cb03bc2c807008017b3002de4802608928ff0000288064080164f0568b0820aa40e2c0048234f0c00441234c400640800c07368b74801a080edf700132880180809e3300749880523c6d2c001a1bc1a0003402f868014602194c000a080862f000798806019a35800c208005fb003a94830408001af150edc81ec08017b9017e748008085b1db00008c8036663e6800780646780022311fc400860b29a23000008802404e65000ae0800287007bc4802e1000013d425a8803c08009eb01c3808114082250500076880e0243788002e16cb0c0072080007102bc9880200800a7502f6488066142e14005a0dae28002408002cf00bbf0801608242cb000b04804e34f7e8004808090730009d8803e04a644000608020110079f080063411f4005a08011e7021cd0807e,
  0x800d03014ee880c408019fd012c908066b1acec01740803e7700219c804e2b9080001408126800d60803f410008c4800821988400240c1e2c0042450c5000300800293057d908154080040902467882ae08018a709af0c8324080610900068c8028019a7c00020582d000240bc27800640811aa10030c0801e486ffc0054104ebc00360800097043bf0800e0801f9d00fdb480160803bc305f92880080802717000ff88012080b58700080c801e05b478000a0800083080083f02b23d008c08323d7000244801208058c7012d5880521b941400f808001370179748084080022d080051500805d02e26f0fc8008240715400063255a8003c0433800036080359b0065648002080095506de7080280800d4f00834080c008000e301bb40828a08029c3008d74801e0802c0901ee90801c0912a800b6080044305770c80ca080014b0187f8803008006f10feb68805c370520003008011a100614080e4,
  0x313e9000360800f4f002fdc81ac094a8c008259f0e8023a42dfa402100783fc005c0238b400308690fc003608010a5007e70800a12021c000e080001d08002dd19b201007e0803173000bd48022080005903bac0801e039b1c0084080044f01bf6c802617e9300006084622f0004dc801e08014a101883880180b9db8002a084ed550000dc801208005bf068e40801e6d357c00dc080354107da24834218739800060816ec5000b1c800e08001d31d28e0806a087308b00009c806ecdeb90001808003a9432d408030055d200040b5ef60000e080033d7435e4807cc3bd0c000808019b50020e480c00bb81c003c0801a51002494810e970c58001c0808a490002d082a2088459f000074803c08022310166b4808a08023c90010a0800c024de8007607122c00260266b0006c201238004608047b100edb480060800565614820802c70fd680018,
  0x90e44400ca7a007001200800b290112b0817433e388006e0401ec012408008cb023e8c84040cdf040012023668001c032e20001831a850005c39dbc800420801541177154806409e55c006208027d100513880400800b230124c8805c4e37f000a6100000d77c07c80083b1f2c002208046130221d0801a0803923001c248006031f70002408057e50068d88012d3eafc00820877e9f00006080381932b000f40818c07000c4881562d70440048047e4403a2046b7802240a244001600800a39001f80806c080026b018df880140821c47000280801208006550cc904801808bc3c00120803941002eb8804e0800277080035f00a0ad004c401c3400964102c8001e02580c0026082d7630000e0810008d3ec1000060801478de3800240846d8d0000b0801008019ed10ea508030080169f208b30809c0805dd3000738804a083bf7b00007482aa,
  0x8013370124888040080005308000e509ca3900561e4a0c016c51d1ac016808035b704d6c480020b45c0000a080028d0e47bc805401dfdc005685e24800ae0d577c001e080052f76a240805257678c008a082f9d5000378806e17045c003c088f30300002c80600800959001e2c801008b253500003c800c080089f010ddc800808189a10018ec80460277e0000e29f3b4012c08005cb01289c80960a6880061e9efe6c00d60803fe900607880060808b130006cc806604e54000320808207009604816e0800829017080803408002b300bdd8804808023b10070c8800c0905d000240808ab30053e88012035dfc001e0800af1080748800208000e302231c807060ed54000c21b54400320655780018080e880004080385f068130807e05865c001e06ebf800200809c230002f88046080606b0007bc80aa08018130a1f68801e08cda9900001480340800ef900435c8008,
  0x81520300012c808406456c0146089a20b0000b0828e031c34007008074a701afc4804e05f0e8000208023e30a992480220c5190001a03f6f400baa4dd78007c0e55f0001a02c8e40012081596b000b78802408013eb008030805e4b108c00020807e9b010810803a080026505352c805a080109100baa88078080002f080006d3dbf1900980801d71024ba88186098ecc00660806c550044b0807002a9300030082b12f000210802a241e8400420e39b800180800fbb32dd98801e0801a69003b64800608005930c1b60832a0807151000384801e10ce30000c3fc228010aa88f5c000a039810003c08005cb018078801a04ecac00640800b571b7404803801c9940036032b0000121de7bc007008006f70ed92480900840b4004a082fba50001888006080755f001a8c80060f7d90001c0b698800300800b5107eb58800c02ef800074,
  0x80014b08001e70a7999029202c0c400480203040278d26d0c0004bb31c40014166ccc003406b72403d20800251015f788096080037300c09c8050cb657c00160b0b80002608007131fba4c80185fa3a4001c080081500d4948008030a640006080abc50008f0803c08dadc10000388064081a9ed000090806201fcc4008a0640280052097fff500000c809e080085f748f88805e080481d00321c802451e85c00200807589006d64808e08000894058e882ea140794013608002650185888002080187f00d0f4801c0842c4100003c805a0803929062958801408061870005008018042cd0000a0800a8100fffc800e0e53a000187bd790008a080082757bdf4808e080085d0081c0836c1e0408001406afc00046121f14000e0801105005948803c3c616000420841f6f00020c800c060734001c080887b001584803825a144003608129430000d08016,
  0x805435000368816e0c41bc0642080289f00d828804808058a9001be8801213438c0046080011b0125b8800c087a99b000150801408016330062f880a00811bf10003d8805622a90c0004923f7c00420800d811b747080260804273031a5480100813c7b00222c801a1930700004032fb800060807859001cd48030081e84b0001bc800c02ca24002022a66c001c0800a8b0ad64c8044080386f0008ec806a054ff0001a080010f029144801c08952c0042080006708002a102e441000654c6e40086080052f20a248801048d1b8005c1df1b0029208023dd000a1481b608002f5040a40828208006d3008a0c813a08008dd0eab088036303904000462c00400b0022c9c000a08014750cd9e08074203638007e0800f17007f6c80a009414c0018080011522b2dc803c08026b301cb54804a0800185080061701240100062edc8c000a080ba070008a080380a48d000040ab2280008,
  0x84415300003484ae081ca80206221b5400120aa9f8001003994800a80808cad00046880020801a6b1be494815a08000c70202b0800e08001750162bc80240800dbd3e6d2c804808001eb446b94803a0800a9f016c388030080051b4c8cd88014093ae3d0000208022080050b00363c8014083b10100013c801008002dd0c1a4c804a080031305ef4080281678b00042080fee90002348068080047f101a14802e0806341008040809808035d5004150805a02d44c01920800a8b00491885801c7e38001e080028711484c800804a3cc00220802d65007e48801a390d9c001e080f44500060880541a657000160800e7d05bbfc801e08f1a17000018800e08016f910f8d48010986eec0056080004930e440800c08014590e5eb880101f897800f0080266f01f9688002059f24004608001511afce880840802285003e10800c219f18001208001cf00c3e48030080c02900855c807a085d80004208c3ec00ba,
  0x8002653e6280813e085721d00003c805adc3110000e08c6e5f00007480040570b400145a973c00780a7e4c00520800f5940a1f0800c8ee4f80060045078001a06f6c40064088a50f0000fc8062405818000c4a71c0002208078850003cc801a08018fd001418802403b600001e0807ba9001d74804e080c89300047886182943b8007224317c0028038c64004e35c02800c22977ac004208010b10064a0801271cd9400a6399870008a081d3dd00078c8044080004f080011b0d7a6540720809d5b0012d080120801b3b013694800a08005d50d5bb8803c08010250ee680805a079b0c00120800c0b047298800c0801cb702feb080484c8900001808001bb5b39b080180819ab1001f20800601ca4c0060041e2c000853e8d4007e0802fdb005ea8800a03075c005a471000000c080006bc73008802a080823f013a6480b00503cc00d8,
  0x2b757400d408cc09500001482a60801247001058834e38b52c00241f1a94012c06d20400349d73dc00060801f1b002f88806007f3980104080059500d6c080120800c5f04cd2c8028080028713ce84808a026b38000c15e8e000148dfdb800460a6660b00000c802a0896125000018805639ffbc002808011f533e7e480202c556400a6037a100048073c8000b401d26802d80856515000058800a2f3bbc0060084d5bb0001d480360800bf58c680880020fd87c01440800dab64884480c408003ad00a26c824e08007e11a957880580802fc3002fb8801a04fe94012c0c5b4d1000004801222c1380066081a4a7000224801009f02400080621dc00105e0e5400722a02b8002c0f6640002e080048b2da92c802a080d8110064508068080b309001fc0807208001c1023d8c825c0802cb7007a7c81dc256bbc00ca036fd801ec,
  0x801a2f00dfc0800a091b36700003c80080800641002be480060802363002a1080367af5240052034080002c0804c99000658801008008f5035c2880080b2719700000880727c633c000c09cd7c00720869cb900009880280845a75000138801408111470007608018080538701f61080d20801b831a3c5c801008011d1008394800608004073b586080360800de70c546c802c0849ae10000ec80420aeb480054c014b0002e36a584014c08019c7005a14800c08006bb0022e480420820ad3000160803c08086210013e8804c089501700003081160800a3131389484c003d79400660800641a01928803c08006f15a096081f808f5b0005020d350005401c19800040823f83000420801e69327c001208001fd0800293007f810032a80944000408002690095f4806208003774264708030080027700aeb0800a0c6534002c0805bb1005f6c80720801bd7001c60805e080020b206ab4801a918d700052cc38dc0030,
  0x99a4400087010bc000a0802d07001170804e081375100111c804408069a3004f0c804208030cb0047988072388ef400460801fa50140e880660809c65001eb4806c08378a100005482fa080003504a880803e03feb400660800aed216e188010080015d5be7f882701ba54803ba08d1d4002008157b700033480460800f472b9878800e08c380f00002c80180800bfb00e71c801e3387d00036089003100001c803041e4d400161800007a4dc18803e0729940030081907b00013c803a6593e8000c0800fad00489080dad6fa240030080040f2227f480a00ddfdc003809dcdc00881b4eb40066080004f050d308056089dd9500004480c0080122900404c800c080052708e2048058080062f03861c80fc08006fd4f974c8404080854b005c44823208016d900dc98800c04260000a8080b5790013508038243f400006528f2c0010082728d000e4c800823635c002802bfbc007a,
  0x800af39f467c80061bbc20009008006fb8d6d40805208006a100fc54813405a7cc012a08001a502a120800c035f280024083afff000480800e06f53c006403992400123ba588000c4ab860025816077000080800dab002620805a08023090008d48022080d48d0019f881f408001df080044f011d41008208014e7022a0481bc0fd7f4000c080028304b03c8072080808f00073880680aa97f1000008802e08003f501350c800e052700003c1c92c80048484108005808000d3080018d2bce79003c044850026c080072700cf9880060b9ddc009008000ef0a9a54807208006ad577cd8804c084967b0003908002081937900170c80dc634df4009808004fd003b2c83480800eed017d648082080c301000510807e04e7a400240800059659c6480600874740068047aac007801a81c002e0496b0000223299c001208dbd9f000028805471d2e00030080058f1e59808016,
  0x156dbc001e080380b00b1c0800e91c91c001c22d544001401bf1c001c0c42540056080007f12aa60806408009eb868d58803c080817f000de0807408003d11446c880583958f8001e65d084002010e51401ae1716f00572080045506aad48030411c7c003a1988b8001408c56e70000508048080029302e9c0801c0805b01009df88036080b6ef0002dc80a408049df03482c807003276c00440800d1f5a6dac80420822b5900026880d0092f06d0000188074275ea0002e0807807001c1480240511bc003608008dd80a7b080321a789c0028080312d001314802408064a301b15c80f228ff100088080569b0043e0828a03565c00840485440022bc6b800012035b14006c01a694003c0814a6d0005dc82ca20d3780014080035f0278f0807e0804f6d00085c800c0802cb30008148016080b477001290808ab064b4005c08c7af3000034806c,
  0x7d4e4c003015e99400120800e5d048b70801408019990040d880520803b21004a1c801405474c002e080044900714080388104f000540aba9e300000881c608101ff00015c81fe097f2004620800a991c06bc80420801bd7105a6880660501b400326fe198000608004fd52a87c8016080040704b0f0800219fe94004e080205106be9080184b2de000bab557fc0064d9a904002c0800b470b223480100800959002814802a100f38006e4264fc00b46bc234002a083178300008080040e104800ba080425300456c8150082997b0000b4813a08091f3002c508030080049d009e508150099437d000010843008116e70000f0800e0806b57007034801e086fabb000188802e513024003e0720a0012c081aadf001ef88064848340000c0814137000198800e0610fc0066080033528a8c0801608001a50800241009b35006c080010707af94802a65c0b800ba080187d001e84803c,
  0x98e32c00060800259019e60803008016cf00120080205765c0003a08017410499748018b104140098abd0cc069a04d598003208030a3007e8c801c0bea94003008000e30474b4802608041ef000e50803601d864003008cdf43000014805a379c9000120800b5d0475ac801608007e100b5e08012080002f08000f108fb2d0002084968001c06d2c0002a080f7f100012c801e081533b002850808008001f3014470803c9a7048001008010e7000df88012270b1c000c08004cf00804c805408001190b510480920800b23003530813c07fc38002c08002330803c080120806efb003be480dc0881fb3000114801e0800b9b006fa8810a02020c048c080b26d00046c80d043c2cc001808018070524c4801a0ccda800041000a57007c50803c0811d3b00292880322f7004006410788c002c0509d4009a08003011dd5408044080032b08007ed004d090004085ecd900021080b0080059f040ab0805e,
  0x8020e301d0f4801a1e446800520802329020724807808551ab0000b48008362ddc000401f10400442cef84002a72df00033655cb74012c083447d00013c81a20b13a80038080122300114881d80807c730073c880fe080b5d5002f0c812c15397c004002a56400360887761000048802606403c001c84525c00240800e8f0c1c74801e0840f00074201f980016080667d0010bc80060804417000b7080180b60400008025f30005a3ee70c0028080017f017e44803e1e4e50012c080669b006128821a12c6cc005a0e10f0044604546c000608006655c5378803a08018ad007434805ace10900006ae7a940026080051700a138802e0805dd700090c801e08056d50051c0800ea35454002e46867800143d06a0002408005810132288006080006b0e1dac805e290910001a082e2470001cc804e0632c0006a,
  0x8086e9004c388050080009708e3a8801207d33c0078098344024008059ff01bb14823a058b80002208000bf0d0554803c081611d001614802619a61800960269e40186563740008408077a7006e18800a088486f00006c801201ef00004a08120d300452c801208054370050a8800a383a0c005a08001376e6580806609d746d00000c804a24b1e0001627e19c0030047d84001a032f200118312150008c081bd310000b88010191928003c01e780012619f7f400240800d8b008a0c81980afa340324182b1401b62fbf98003247057c0054ce2c6c003008195130000ac80b417c8cc001254f970002208019990023ac80620805f650048c880422eb98c0090080e47100052c801e559778002a713fe40010080052707605c8084232a7c0020082223700059c800a38000034a85e8801808a8cfb0000188036,
  0x800de501446c80740806d390130fc8048247a0c0048052534000a08000df051a2080060cbdfc007408008e904db64804e73d6300096081e5bd0000f4802e08001514f14a8802a0809a250001a48030080048103b16c800602ae5800b40802947007320800608004a34995e480860864b97000068816c100002f91845080ea307644049e5db22000b051a040000a08003ad8f3acc801e080017f0629d0800290a07c004253bfa800240800c733ddd2080c6261c440048080181d036f7c80600801a170017d480820e13c00008029710005e0808f53002d24805a08000f108002e3011041003e0bef831000004801c05442c00020510c8004c08001f31b2d3080080925a000040800eed186b58801409e974b000010809c0820ab3000158800c735460000c080492b007c78800c70a1b0002205be240002080128f3a8f68802a080ff2b00064480760800be101402880c60800a9354ee8c80ba,
  0x9514ec000865f2dc004808001d310da4c806408005e7014154817a0a7ad800182de7a80138958098029408000292d94e0802c0804307004898803c064c70002459af28008808310c300034880203bbb9800a89a9138000a0822f25000b7c80bc0802f09002324805a0824f2b000218807208317ab00086c801c0802875004d1c80200801d7b00301c800c08028d50020fc806a080004f08002230faaa100720a5afef00000c81940812f5b000f9480d80800925038ac481da053510001005d8d000241886e8001808000b507c458800605d264000e4a30b0004006a470016a19a8fc01980800be11b1e64810601cf20000c0819c250011b8800c08186430005708090094e90001802d12000600b0ee0003c080a11b000738802a180000d77cc34802c08107690001ac801e08003b9020b00807813ae1001800808ba300251080dc0800d1f044dd88036080b62900015c8078,
  0x81fff700119880220306e4000608010910a144880500819db3000f08804e0800dd3431ef482c80bebfc005a114df801820737bc009a080035b007f208198b0fc10001a29f4ac000a08006d900e118801a08004d5ac642c807c4539fc004a0342f802ec0fab9000080800209034100800c0800083043b988016080452b01b0b480a20802da9000dc88050080127d000c98804002db8801be0d2e2c00429ac568022e08aec2f000074811402d3c4000425b84c00180800f4d001704802a4a95f8000e5793f400180800581026924809602c2f0007663441c003207f580008e080037708031c80060800773005a188042080916100123c801a1210600076080102501adb4810e9178f8003e01f93c005e0804243000c6080360804613022884808408022910a9f7480080d6bbc00ca08000b52feab880cc0800eb900147080e607b7940010,
  0x5253c0026b6262800e8080235300199881221ae2c400b20803e41014910824804c8e00082a813a40092063718003a08002dd046b0c80480800047100006706426d005007b82c001c08090070036fc803812259400581b918c00d2c957180038080084100ee7880be25d84400fe590c30003c5b5b780088080d9b5001698802a0800b1b005424802a210e40000208026810b2d248006081210f000370805e03cc0c006e08005bf0ada58816c08001070266408084575c8800c8262258044eac923c00140c6bd21000004801612ead8003008028db021ca8800208011e711a23c80180800cfb001d5c807808638f9000124804608006bb02f088806e5a89ec0016dba920001401e898005e0845dc00ae0800295aab0208086101a8c00060d83080016080643901eb7c80da08024f501e1d8800a2ee3b4001a0444e0003c,
  0x80013d03555880066efb6c00060801307002410801e100003d3228f480460800761294b88805601f2ac004002a3fc0006082c6cf0000f08008080715f01bd4080180800313015bf0800c04890800100b425800180807bfd00082880380800943002fa8803c080005905ce4081122158d403c608021850020d0802a52a484006e3a7060004c0f1db80050080224f00597880182d5a08010c08002dd37fe60813a1aa9a4009c0807441003c14802a01ace000420804e91000cdc802a652c7800c6083ad2f00007c8010080079f003aa480e4080022d1e9714803c080b8c7000ad48080080148d00439480780800b89674bac807608000a7080042503f3c1000208113dd0009ec803a0805efd002ce880c8020c18002a082156f001144801e0800ceb64f5c8803c0802225039c1080a21aa50c003a08001c90381a880087be7f8007c03b910003015d29000f86ff2600088080955d000810804e,
  0x8022b7001a54800a1fa8b0002a5d2a6c005008018d91012ac802abfd5c8001208011fb00182c804c14b9a40020a1406400460801b91058b608018932cd0002408000c17a3d48803c08034970069f0801e0a3c8c010408059e90019b483ac12cdd4006609296a1000018823a3a8da400ec0803d7b00c25c8106549750000254fd0c007004f914002c08013d900147480ac5634fc002c269674006008019db04199c801cdc3224002c03304c00240800ce5026d5c80220816ae300058880c008012df11d948803227891400040801ab900429c800e080006b08000b3027fa1000c080044f08005650085b900540dd4e0004608091c9000bdc838408005c902d90c80ec162b5c036408d7bc01022e4d48009008001cd0095588054081d13b000ba0807a080063d15e564800c1739fc00300802a2f0699c4804008090fd000354801808005e70c2cdc800c115a1c0002,
  0x801d5d003e34801a8d2f380034080002b0a9ce0800208001f32cb754804808000e508000fb04b97d004c08014cb008cdc802a08000a30f3d208078bfdd50001a28e82c0322080040700d81884801fbd680006067a940072080493700f9788024080025705f100805608063e900300480ba1235e0007808031090005f0808202cb140020043b7c003c080152b2e6a8c8030080058f60aedc802808003710c3f3c803e08002f5028558805a0b88be3000004800608100a50005d8807e080682d0076cc800608000c70800133024f41002a0800577009184802a0874aa100009880723a694c0172080079f0d12b080b0049310005a1492e4000a0801efd00256880060800cb30c759c80bc0803c43000f5c80240805df100bec4823808000b508000ef4b6bdd00440303040004080b2630003b4802c08ebe4d00005c8034080041b0ac5e4801e08002e3009f608020080affd0009e08132081abc30010ac80180284fc001c5957f4009808054110004e48030,
  0x800e17295bbc80f4080838f0005348032043640001008018d90041a08048299250003c081280b000798812e0923ddb00001c82c233e7a8000e080e43b00061c8094c93954008a08035c30169e0812009a260014c89c3a8004603b754019a080011908004bd02ba490070083bbbd00004880080800e2f09fe48801c0820b5d0007e08020901fa0000a0801d1b0332ac80e408c4f010000248086081ddd300008880300887329000028803652acbc001e08018e500d910803a08043e100612c8038080348b01df4480220811dad00028880e4632b8000863fb8c401b61a64880006037f7c06dc2ee36c001a085d01d000050801c0803b1b003738800e080a74500065c801c1492a4002c080beb50016f4800411d57c0036080046317bc38807a25b6ac0046286398000e4751d400220273d8006e08020b10bae6c806606b0b000065b6814003008182c500052c8004,
  0x9173b8004208004d520d5dc80141b6afc0084033064004c9da16c00021268a8003008045550011c8804206eaac007608046c902392880c008b678f00001882900885753000118832246dc1c001e08016db032bf88008043558003c08042b5020d5080462c1564004e01ae98008430f0c00096052f44007a07f520005a080010701696480480801d890517c48024080c997006d9c802808001990196a480120a58a0002c080490d000f08801604017c00180831bfd000084804a081b4a3000218803c0800af318b020818c1a306800a20802467000c1c81b608010a50012b8815407bf900042080073708008f50028ed015208019cf04853883a808009f748f158807c0800527069a8080024d4d3c003a0805e2d005bf8803e0863ca7000044804c08005b304e0fc8018080011b080016f0e05bd003c0a0e1ff00000c803c080c4eb00237c80441323a4009629492000605b20a0002a,
  0xb3ec98003e0a84ac005a080116f02d56880b838b8480038083663500032880b408085a50006b0801005efb0004e2d2f640042080044906291080140220b8005e06492c005608009c760df40804608003c704218c80360800199080028105f299002a0801d5315d3bc802a080009d04cce080127e0aa400aa080123100318880a803c3b8004c08006a3008f40800808eaa09000010800c080e34d006d7880461ee63400505ca0ec00780307f4008a644b1800240822a6b000160806a08047cb002f648042082e1090000788080080059900b90880ca080007f08002f903b04d001e03f6d8035a04c92c027808006471655bc803023faa4002a062660005408015490017a8803008000e30251a88024023390001e80c3bc00ac200000579845c806c217a1c0006080009501f00880800802db300e258807623814c008008020a1000d3c809a3117d800980255b80028,
  0x8003a9006954802008013af005384803ab062f8002411cbb000380f65e0002808003df02a990816a74929c005808001c9d887cc80300800dfd1b6b0481aa0800c730285a880e00b3ab8004c0805c0b002dc0800e080030527f964805a0925d00024080085d28e4288040080252700fc18805604885c00f028cdec001005364c006e080d2a30028a080c00450e0005808369910000f0807a06d384002408317fb00007480a208005b32c641081d4ccbf080180085aeb1000178804c08004d5195c90805a0944bed00000c8006080a40f00b01080180800115071640800608080ff00105c8006129af80048080134f0081a880441c3a900064080022d1d3b988072080055d0036cc8038080044914d7dc803408005fb00332482ea0a98b80022088ffb900006c805a0800557051240803c097f38d0000188002080602300d384804008014210028ec80b402a75c002a048468000e78ddd400b2,
  0x800397042588806202d2e40052100001133aad08032083285b000094816004512c005a080260f00a0988018081c2010000a880601e4cc800380801ab1001bf8807c0804d65009cc080b00800e8f004ba081a2083410f00008480b00800f4310f564802408005930266ec805e080019104a1d8802c01cc60013c3802c80092080a4b900017c8112080074b05502082d8043ff000480808ee700aa20801c4c00980056080305b01bbbc8006645f1000301b9b50002889cdc0003c08072ef00049880200226a8007c0800c6120cc708048217c8000de0800b510033b480c055499401b208008db0c51e0807c3fa3f8001230c6cc01220d2c80008209c5f40002080127301124880ba0800cbb04570c8016080121d001d888026019dbc000a08004fd00dc9880b4c26f70005608001b1da0c748018268544018a6ebda000c002e1a0021205f87c00b8,
  0x801039012950806a09f5e8d00000c802a100001d080005954931900721fb27c010408012b50981ec8006133a3001ae2120dc016a0801f4b00ed20810c0892ccb00007880a4ad3300006a0801c8d001644807808013ff12735c833c080189b0024e48098080019161ef7c8046080010d32764880020801b25000a7c802a6cf3b000040a996800c8080004f0368d880240802a5502a7d0802231dc94001442e0ec0010080305904971c80540803419006684801e0802593001620803e080cb3500157c803a0800bb90016508278082147f000280806602afac002e1636f80006056bd400560800053043ee08052020214017a08b1e3f000078803c081a6810004b080300800da305d87082a00bef5000620803d43003cd48142080d1570074b8802a03fd8c0012080014b080022301fef1001e080811d001464806e10e208000c0aa3000012080028d080043f01fb9500c00808477001b04804808023dd00f1fc801073d19c002a,
  0xcd5ab400120804d95005c208154084a6ad0003d8803224cfa400181e359c0024080240b007414801e0800cc70090208004070db8006208d7bf700006480760804f2d000858802a02b41c002a080017f00d140800204957400181b6dc40004082194001e08956890000188024b887800002081f2d70001f481062ac1b00006084cb1900009c814aa55850002099f070008a03059c05ca08038c500a7f881800598d8001e080024b619a74805e08016090041708024090e28006808000bf08000e50240290016080bb5b00030c804a637a38000a06fb04001208002ef00e9a080062795f4002a0804d6b017e80800c05d6a8005a083f3a10000cc805c0a0e8c004e08006f72fc120803a0800d2d0d7d8480720900a0f000018801e080035f01d364800608007097e324080626edd3c0064080107302d24c803208029ed0b69508034081ba1300025880120808d5b0045b4804a,
  0x800ce500212080460802a9d0013748012089227b00003080a208001251296848002085680d0000988058090768011608001e7065314819c0804609008a84809059e52402ae08017b911c858804008005fb07db08805608016150074cc80363ed7400030080c221000520803a04bdd4000808001f308005170085b5000c08001f772b26c80340800db7023f34806c066abc000e03bf980058080008308b2a8806e083c07900005c82ce08001df02ae408044057f380010080c37f003d388042333bdc0072080118307ee70808001b3d000160839bb700006c809008014e30151a48018081005d0000e480020805ca7000b30802e08003010800355024415004a0807159000ac08028088a100042080002f04bfb4809e08014a10017f0801e0d5bfc000c0916843000014801e080028300cee0805a0fc904007c046e8400780804f85005a5480b00800175015194804608008216592f8820097e638017a10c1ec004008401770002f48290,
  0x12fac00082081275b0015548072080098902fa188012099234035006836c025008001d3080023b090abd00a80f4fec005c0c6b3110000048172080ff2f004cf880802a4298004e080066507facc803408000b306113480509bf17c001208083dd000ac080340807e61000e88806e08016bd0ade1c802808631c002c081021700029c801020d744006c0806179010e24806e08000c7080015d011f0100a008000ef0c39c0802a080e56d0005dc800e47cf30001c08000971f26a8806208000c14662348040080aa6b00aaf4805a0807be9004320813a0802cef0008bc81a417d4ac052c0800af1009c3c80240801471001c8c8006080a5df0037988008a5e1b8002a08c821b00001c809c15aff4000c08001a508003a902905d002a0a5e5000a6080025f00864c806e08003fb08005a7007fa900460801bd100e484802c0800d1f003a7c8022080007108001330896a1005408005170218e880600800e4b002e3880c801da9800220288e4004e08002cf046de88014,
  0x28db2c000807498c009646bd8800120809f95000db48006080033512b078801808000b30885f88046bca9840002080472900192880dc0800cf70207608068132b90007801f7e0001875ee30001808d2437000040801e400fac007604a268004e01dcdc024e0eb120002a080019100a8ac84aa21f84800220a4b35d00000c8002080c51b002cb0803a080baa100282c803e241d0000122ca24400100800b1101b5c4803025f194006608001df09a7708036109ac4000202aee0005808007b50044d08002080127d0dbf74800a0803c5b0290b8804e12f5c400141142cc001608083690048a8800203a2940012085065d000140801e0802aeb0b377c800a0800017080013318d711003c080202d0dc488800c3d72e0007e01ec0c00720800fe9002e8080144fe2a8003ab039ac001e034b48019808017e10623e8801e09b47fb00000c803e,
  0x850f59000084803c321a7400420fad88000e3741ac007804aa1c0078101a7400300802c1700832c800c080179b04709c807e08000e5932ab8865e08260ef000c5480240b202c001402c71c003a08000b5080025107bd09003e080c9d9000cc48046080051b0166e0802608178510001dc80480952b6700002c803c05900c00188a1bac001e0802fcf0112a080cc063758008e080a0d9004f1480360800b99193800800c0800d0f0534a8801e08232a5000924801e0800e5700be50802c435208001c16f4a000080891925000050804008007370029d0802c0800265801bd8807003b17800a80814be700085881d602fa74001008014cb0ce79c804a01e7d80028986628000e3e4dcc002a080121d07d9988508bd4c080102080c7bb0007bc811a083431f00006080320803cc7049e5c8042023548003408010790e7810801e080015100c33c8002082e95b000350802808091bd001f80801e,
  0x8024fb0b9570806408011c3000d388048080040906b2c88062080d9a50002848006024218008415f4a001fc1ace98008c0802905004ed0803c080340f0189c880361c909c003a08008bfd633c8806c0ac4a0009802855000c638685402da31b0900050080c313008030800c0bdb78009a09ac740038021b2400e8080080514a1ec8050081260d000b24806c080bc1d000e748004044754004a0198d0007c08056710008b880b60800ffd00a45c801c080aea7007614801a30e2a0000a080041b00b214801a080277f095758804201f0f40034080f18d006654802408075eb0032ac802441958c0026087a5cd00007080d87f23a004ba08305530004a48006261ea000080813171000970811a0821a2b000c5c807e59cea0001c0811645000dc8805408012fd057f0080123c84e400143371ec00040837c010000fc80720801337001668804822f8a800a2,
  0x8033ad002af4803c0535dc005a080157f0062808040080002f080052907b0010056080358d05df2c80282a1fbc002602a5c8006a080b3e1000444800c08000e3016b8480140800a7b002224801e0869b53000028802a0806c5b0203bc82bc020f7c03a208007eb1bf04880080800a5726be98810846f3b8007e07e82400d00801f4901a03480480bba1c002a0819eb30001088006054e04005a0805323000d38800e06974c001002eb0c0032082d180016080153d00218480320832b69000118800408002c5076bc08092080373f0186dc8018083e96b000044808a34a3980006080183b00e8cc802e08008e9081db08054080083302fb38803614717401d477ba6400fe05a5d80036080269f09592c800a08014990054a880921a347c000409a093500000c82c00801e4d0298ac815c2da94c007c08063ef0002c480ae10e30000de081e58f0001a4801e087e88003c0800e270291308020,
  0x80b50d0011a4802a0c2b780034080064d079080804208028ed01aba4801a08059f500171880a80800d8d0d76c88318080052902e208800a080074b25e06c801205e590000835a70000700804adb00c2a08038035ff0000c50354800d2080db3b003584810204883003ae2a5774003002648c005408000c103492480840800e1d00b0b4804c080c39d001b6c802008005b3030e5c8028045c6c0038100033700fa54802e0801acf116b50801808006c50149a0800e02963c00160800925002838805a08a241b00006c805a08005510172b08050060550001c08566e70001f8801e01a81400480802f5108f8bc842208089110015f88148080007f11e608803208001a500fd84802a080007103308080280804e79010d7080066eac0c004a8f2f900076082bbc7000924800201b820001c10c0980050080083f008048819009aa88006c08006bbc5577080420803ec9002a9c80140800ef9002f3c803c,
  0x8002ab00b63c802a080028d1996008034080042d06a008801208223cd000294800e0a5efe30000088042306bb4000c080d9b5005a748012080f93b001d38803a10bf8400740804e6700c644801e080384100dd008010080003d08000431960e100262bb184009c288e9c004c0800089080047f020905001e08008c3090498818e08001670800455021fbd0048080009505196480360803d1b001d308012081f2710015bc802408011ef053ec4823208000471447e080c6080017b0243cc83cc080180703e454804408085eb000944805e080259d017028807e37a4e40018337614005a0800a81299ef8808c08b725d000040802802457000020539140064080931f004d34802c022abc000a08001cd0251288054082431900021080080801afb002800803408045050032e8808c047a8000600800517003dc0806a01e66c001a080ad5f007238801e94f26400360800b1100aa90804c0800737855a9880020800a6f001b14800a1921e0002608002a1036164806c,
  0x800745092e68824c080b951000c90803c2b07b800de08016af00147c801e085500013a021f2c005a24b818007e6e12b40042080018d27a08880660f401c004208145f90006c88004027300003e0808f990098b48006080049d1723488012,
]

theorem S0 : RSFrame.seg 52065438000000 52065438997000 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500514410114114500514410114514504514510014510104114414104110514114414514514514504514414514514500514414514514104514410514510514514114514104514514514514514554554545514555554514515515515554555555514504554515554155555555555555155555555555155155555555555155554555555555555515555155555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065437991808 0x0 D0 8002 = true := by decide +kernel

theorem F : RSFrame.finOK 52065438000000 52065439000000 52065438997000 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500514410114114500514410114514504514510014510104114414104110514114414514514514504514414514514500514414514514104514410514510514514114514104514514514514514554554545514555554514515515515554555555514504554515554155555555555555155555555555155155555555555155554555555555555515555155555155155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065438 * 1000000 ≤ n → n < 52065439 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065438000000 52065437991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065438 <= b) (hhi : b < 52065439) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065438 52065439 RSData.cov b hb hlo hhi
